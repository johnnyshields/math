/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RankDivisor.lean (cited tensor)
import SkewRestorationTensor.WindowFlags
import SkewRestorationTensor.EndWindowRank
import SkewRestorationTensor.ChartWordBounds

/-!
# Rank-test transport between blocks

The positive-row dependence transport in `lem:divisor-test`, expressed using the actual
restricted row spans of `WindowFlags`.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

variable {K : Type*} [Field K] {n : ℕ}

/-- Earlier positive rows, restricted to the columns at and after the tested row. -/
def positivePriorRows (P : Matrix (Fin n) (Fin n) K) (i : Fin n) : Submodule K (Fin n → K) :=
  Submodule.span K {r | ∃ j : Fin n, 0 < j.val ∧ j < i ∧ r = rowSuffix i (P j)}

/-- Translate a vector to the right by `a` columns, filling the preceding columns with zero. -/
def shiftColumns (a : ℕ) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun v j := if h : a ≤ j.val then v ⟨j.val - a, by omega⟩ else 0
  map_add' v w := by
    ext j
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- If row zero is invisible to the suffix, all earlier-row dependence uses positive rows. -/
theorem priorRows_le_positive {P : Matrix (Fin n) (Fin n) K} {i : Fin n}
    (hzero : ∀ j : Fin n, j.val = 0 → rowSuffix i (P j) = 0) :
    priorRows P i ≤ positivePriorRows P i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hji, rfl⟩
  by_cases hj : 0 < j.val
  · exact Submodule.subset_span ⟨j, hj, hji, rfl⟩
  · rw [hzero j (by omega)]
    exact Submodule.zero_mem _

/-- A base positive-row dependence is transported by the actual zero-padded block rows. -/
theorem row_dependence_repeats {P : Matrix (Fin n) (Fin n) K}
    {g a : ℕ} {i : Fin n} (hi0 : 0 < i.val) (hig : i.val < g) (hab : a + g ≤ n)
    (hbase : ∀ r : Fin n, 0 < r.val → r.val < g → ∀ c : Fin n,
      g ≤ c.val → P r c = 0)
    (hcopy : ∀ r : Fin n, (hr0 : 0 < r.val) → (hrg : r.val < g) →
      ∀ c : Fin n, (hc0 : a ≤ c.val) → c.val < a + g → r.val ≤ c.val - a →
        P ⟨a + r.val, by omega⟩ c = P r ⟨c.val - a, by omega⟩)
    (htail : ∀ r : Fin n, (hr0 : 0 < r.val) → (hrg : r.val < g) →
      ∀ c : Fin n, a + g ≤ c.val → P ⟨a + r.val, by omega⟩ c = 0)
    (hzero : ∀ j : Fin n, j.val = 0 → rowSuffix i (P j) = 0)
    (hdep : rowSuffix i (P i) ∈ priorRows P i) :
    rowSuffix ⟨a + i.val, by omega⟩ (P ⟨a + i.val, by omega⟩) ∈
      priorRows P ⟨a + i.val, by omega⟩ := by
  let ii : Fin n := ⟨a + i.val, by omega⟩
  have move {r : Fin n} (hr0 : 0 < r.val) (hrg : r.val < g) (hri : r ≤ i) :
      shiftColumns a (rowSuffix i (P r)) =
        rowSuffix ii (P ⟨a + r.val, by omega⟩) := by
    ext c
    by_cases hc0 : a ≤ c.val
    · by_cases hc1 : ii ≤ c
      · by_cases hc2 : c.val < a + g
        · have hbaseidx : i ≤ (⟨c.val - a, by omega⟩ : Fin n) := by
            change i.val ≤ c.val - a
            change a + i.val ≤ c.val at hc1
            omega
          have hcopy' := hcopy r hr0 hrg c hc0 hc2 (by
            change r.val ≤ i.val at hri
            change i.val ≤ c.val - a at hbaseidx
            omega)
          simp only [shiftColumns, LinearMap.coe_mk, AddHom.coe_mk, hc0, ↓reduceDIte,
            rowSuffix, hc1, hbaseidx, ↓reduceIte]
          exact hcopy'.symm
        · have ht := htail r hr0 hrg c (by omega)
          have hb := hbase r hr0 hrg ⟨c.val - a, by omega⟩ (by
            change g ≤ c.val - a
            omega)
          simp [shiftColumns, hc0, rowSuffix, hc1, ht, hb]
      · have hbaseidx : ¬ i ≤ (⟨c.val - a, by omega⟩ : Fin n) := by
          change ¬ i.val ≤ c.val - a
          change ¬ a + i.val ≤ c.val at hc1
          omega
        simp [shiftColumns, hc0, rowSuffix, hc1, hbaseidx]
    · have hc1 : ¬ ii ≤ c := by
        change ¬ a + i.val ≤ c.val
        omega
      simp [shiftColumns, hc0, rowSuffix, hc1]
  have hbaseDep := priorRows_le_positive hzero hdep
  have hle : positivePriorRows P i ≤ (priorRows P ii).comap (shiftColumns a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj0, hji, rfl⟩
    change shiftColumns a (rowSuffix i (P j)) ∈ priorRows P ii
    rw [move hj0 (by have := hji; omega) (le_of_lt hji)]
    apply Submodule.subset_span
    refine ⟨⟨a + j.val, by have := hji; omega⟩, ?_, rfl⟩
    change a + j.val < a + i.val
    have := hji
    omega
  have ht := hle hbaseDep
  change shiftColumns a (rowSuffix i (P i)) ∈ priorRows P ii at ht
  rw [move hi0 hig le_rfl] at ht
  exact ht

/-- The positive rows repeat on complete ordered blocks and vanish beyond their own block. -/
structure OrderedBlockRows (P : Matrix (Fin n) (Fin n) K) (g : ℕ) : Prop where
  /-- Row zero contributes nothing to positive columns. -/
  row_zero : ∀ r c : Fin n, r.val = 0 → 0 < c.val → P r c = 0
  /-- The positive rows of each block repeat the first block. -/
  copy : ∀ a : ℕ, (ha : a % g = 0) → (hab : a + g ≤ n) →
    ∀ r : Fin n, (hr0 : 0 < r.val) → (hrg : r.val < g) →
      ∀ c : Fin n, (hc0 : a ≤ c.val) → c.val < a + g → r.val ≤ c.val - a →
        P ⟨a + r.val, by omega⟩ c = P r ⟨c.val - a, by omega⟩
  /-- Positive rows of a block have no entries beyond that block. -/
  tail : ∀ a : ℕ, (ha : a % g = 0) → (hab : a + g ≤ n) →
    ∀ r : Fin n, (hr0 : 0 < r.val) → (hrg : r.val < g) →
      ∀ c : Fin n, a + g ≤ c.val → P ⟨a + r.val, by omega⟩ c = 0

/-- A missing positive phase stays missing in every later complete block. -/
theorem ordered_blocks_row_dependence {P : Matrix (Fin n) (Fin n) K} {g : ℕ}
    (hg : 0 < g) (hgn : g ∣ n) (hrows : OrderedBlockRows P g)
    (k : Fin n) (hk : 0 < k.val % g)
    (hdep : rowSuffix ⟨k.val % g, by have := Nat.mod_le k.val g; omega⟩
      (P ⟨k.val % g, by have := Nat.mod_le k.val g; omega⟩) ∈
        priorRows P ⟨k.val % g, by have := Nat.mod_le k.val g; omega⟩) :
    rowSuffix k (P k) ∈ priorRows P k := by
  let r : Fin n := ⟨k.val % g, by have := Nat.mod_le k.val g; omega⟩
  let a := (k.val / g) * g
  have hrg : r.val < g := Nat.mod_lt _ hg
  have hr0 : 0 < r.val := hk
  have hq : k.val / g < n / g := (Nat.div_lt_iff_lt_mul hg).2 (by
    rw [Nat.div_mul_cancel hgn]
    exact k.isLt)
  have hab : a + g ≤ n := by
    have hm := Nat.mul_le_mul_right g (show k.val / g + 1 ≤ n / g by omega)
    rw [Nat.add_mul, one_mul, Nat.div_mul_cancel hgn] at hm
    exact hm
  have hmod : a % g = 0 := by simp [a]
  have hzero : ∀ j : Fin n, j.val = 0 → rowSuffix r (P j) = 0 := by
    intro j hj
    ext c
    by_cases hc : r ≤ c
    · have hc0 : 0 < c.val := by change r.val ≤ c.val at hc; omega
      simp [rowSuffix, hc, hrows.row_zero j c hj hc0]
    · simp [rowSuffix, hc]
  have hbase : ∀ j : Fin n, 0 < j.val → j.val < g → ∀ c : Fin n,
      g ≤ c.val → P j c = 0 := by
    intro j hj hjg c hc
    simpa using hrows.tail 0 (by simp) (by omega) j hj hjg c (by omega)
  have hcopy := hrows.copy a hmod hab
  have htail := hrows.tail a hmod hab
  have hmove := row_dependence_repeats hr0 hrg hab hbase hcopy htail hzero hdep
  have hindex : (⟨a + r.val, by omega⟩ : Fin n) = k := by
    apply Fin.ext
    change (k.val / g) * g + k.val % g = k.val
    simpa [Nat.mul_comm] using Nat.div_add_mod k.val g
  simpa only [hindex] using hmove

/-- The lower-gauge data used by the row-span flag test at positive indices. -/
structure RowFlagGauge (P G U : Matrix (Fin n) (Fin n) K) (seats : Set (Fin n)) : Prop where
  /-- The ungauging matrix is lower triangular. -/
  ungauge_lower : ∀ i j, 0 < i.val → i < j → U i j = 0
  /-- Its diagonal is nonzero. -/
  ungauge_diag : ∀ i, 0 < i.val → U i i ≠ 0
  /-- The gauge matrix is lower triangular. -/
  gauge_lower : ∀ i j, 0 < i.val → j < i → G j i = 0
  /-- The gauged column is nonzero at an occupied seat. -/
  gauge_diag : ∀ i, 0 < i.val → i ∈ seats → G i i ≠ 0
  /-- A missing seat has zero ungauged row. -/
  missing_zero : ∀ i, 0 < i.val → i ∉ seats → ∀ c, (U * P) i c = 0
  /-- An occupied seat has the fixed gauged column. -/
  occupied_fixed : ∀ i, 0 < i.val → i ∈ seats → ∀ j, (P * G) j i = G j i

/-- The two complementary projection matrices, indexed by the closed-word labels. -/
def complementaryRows (Q : Matrix (Fin n) (Fin n) K) : Label → Matrix (Fin n) (Fin n) K
  | .X => Q
  | .Y => 1 - Q

/-- A positive row adds a restricted span direction exactly at its labeled support seat. -/
theorem row_jump_iff_support {B : Diagram} {P G U : Matrix (Fin n) (Fin n) K}
    {seats : Set (Fin n)} (hflag : RowFlagGauge P G U seats) (l : Label) (i : Fin n)
    (hi : 0 < i.val)
    (hseat : i ∈ seats ↔ support (wordX B) (wordY B) l i.val = 1) :
    rowSuffix i (P i) ∉ priorRows P i ↔ support (wordX B) (wordY B) l i.val = 1 := by
  exact (row_not_mem_priorRows_iff_seat seats i
    (fun j hj => hflag.ungauge_lower i j hi hj) (hflag.ungauge_diag i hi)
    (fun j hj => hflag.gauge_lower i j hi hj) (hflag.gauge_diag i hi)
    (hflag.missing_zero i hi) (hflag.occupied_fixed i hi)).trans hseat

/-- Ordered complementary blocks and the genuine gauge flags give the first-period word bound. -/
theorem firstPeriodTest_of_complementary_blocks {B : Diagram} {p g : ℕ}
    (hB : IsConnectedSkew B) (hg : 0 < g) (hdiv : g ∣ p)
    (Q : Matrix (Fin p) (Fin p) K)
    (G U : Label → Matrix (Fin p) (Fin p) K) (seats : Label → Set (Fin p))
    (hblocks : ∀ l, OrderedBlockRows (complementaryRows Q l) g)
    (hflags : ∀ l, RowFlagGauge (complementaryRows Q l) (G l) (U l) (seats l))
    (hseat : ∀ l (i : Fin p), 0 < i.val →
      (i ∈ seats l ↔ support (wordX B) (wordY B) l i.val = 1)) :
    FirstPeriodTest B p g := by
  intro l k hk hkB
  let ki : Fin p := ⟨k, hk⟩
  have hrp : k % g < p := lt_of_le_of_lt (Nat.mod_le k g) hk
  let ri : Fin p := ⟨k % g, hrp⟩
  have hbin := support_binary (closedWord_wordX_wordY hB) l hkB
  by_cases hr0 : k % g = 0
  · have hcap : support (wordX B) (wordY B) l (k % g) = 1 := by
      rw [hr0]
      cases l <;> simp [support, wordX_zero, wordY_zero]
    omega
  · have hrpos : 0 < ri.val := by dsimp [ri]; omega
    have hrB : ri.val ≤ span B := by dsimp [ri]; have := Nat.mod_le k g; omega
    have hrbin := support_binary (closedWord_wordX_wordY hB) l hrB
    rcases hrbin with hrzero | hrone
    · change support (wordX B) (wordY B) l (k % g) = 0 at hrzero
      have hbase : rowSuffix ri (complementaryRows Q l ri) ∈
          priorRows (complementaryRows Q l) ri := by
        by_contra hdep
        have h := (row_jump_iff_support (hflags l) l ri hrpos (hseat l ri hrpos)).mp hdep
        change support (wordX B) (wordY B) l (k % g) = 1 at h
        omega
      have hshift : rowSuffix ki (complementaryRows Q l ki) ∈
          priorRows (complementaryRows Q l) ki := by
        apply ordered_blocks_row_dependence hg hdiv (hblocks l) ki (by simpa [ki, ri] using hrpos)
        simpa [ki, ri] using hbase
      have hkpos : 0 < ki.val := by dsimp [ki]; have := Nat.mod_le k g; omega
      have hn : support (wordX B) (wordY B) l k ≠ 1 := by
        intro hone
        have hjump := (row_jump_iff_support (hflags l) l ki hkpos (hseat l ki hkpos)).mpr hone
        exact hjump hshift
      omega
    · change support (wordX B) (wordY B) l (k % g) = 1 at hrone
      omega

/-- Coordinate projection to the first `g` positions. -/
def coordinatePrefix {p g : ℕ} (hgp : g ≤ p) : (Fin p → K) →ₗ[K] (Fin g → K) where
  toFun v i := v ⟨i.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every prefix vector has a zero-padded lift. -/
theorem coordinatePrefix_surjective {p g : ℕ} (hgp : g ≤ p) :
    Function.Surjective (coordinatePrefix (K := K) hgp) := by
  intro v
  refine ⟨fun j => if h : j.val < g then v ⟨j.val, h⟩ else 0, ?_⟩
  ext i
  simp [coordinatePrefix, i.isLt]

/-- The first block's vanishing upper-right rows make the prefix cross map zero. -/
theorem prefix_cross_zero {p g : ℕ} (hg : 0 < g) (hgp : g ≤ p)
    (Q : Matrix (Fin p) (Fin p) K) (hrows : OrderedBlockRows Q g) :
    (LinearMap.ker (coordinatePrefix (K := K) hgp)).map
      ((coordinatePrefix (K := K) hgp).comp (Matrix.toLin' Q)) = ⊥ := by
  apply le_antisymm _ bot_le
  rintro _ ⟨v, hv, rfl⟩
  change coordinatePrefix hgp (Matrix.toLin' Q v) = 0
  have hvzero : ∀ j : Fin p, j.val < g → v j = 0 := by
    intro j hj
    have h := congrFun hv ⟨j.val, hj⟩
    simpa [coordinatePrefix] using h
  ext i
  change (∑ j : Fin p, Q ⟨i.val, by omega⟩ j * v j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val < g
  · rw [hvzero j hj, mul_zero]
  · by_cases hi : i.val = 0
    · rw [hrows.row_zero _ j hi (by omega), zero_mul]
    · have h := hrows.tail 0 (by simp) (by omega)
        (⟨i.val, by omega⟩ : Fin p) (by change 0 < i.val; omega)
        (by change i.val < g; exact i.isLt) j (by omega)
      simpa using congrArg (fun z : K => z * v j) h

/-- The prefix rank identity yields the first-seat count once prefix dimensions count seats. -/
theorem firstSeats_card_of_prefix_zero {B : Diagram} {p g : ℕ}
    (hg : 0 < g) (hgp : g ≤ p) (Q : Matrix (Fin p) (Fin p) K)
    (hrows : OrderedBlockRows Q g)
    (hproj : ∀ x, Matrix.toLin' Q (Matrix.toLin' Q x) = Matrix.toLin' Q x)
    (hseatdim : (firstSeats B g).card =
      Module.finrank K ((LinearMap.range (Matrix.toLin' Q)).map (coordinatePrefix hgp)) +
      Module.finrank K ((LinearMap.range (LinearMap.id - Matrix.toLin' Q)).map
        (coordinatePrefix hgp)) + 1) :
    (firstSeats B g).card = g + 1 := by
  have hsum := prefix_finrank_add (coordinatePrefix hgp) (Matrix.toLin' Q)
    (coordinatePrefix_surjective hgp) hproj
  rw [prefix_cross_zero hg hgp Q hrows] at hsum
  have hdim : Module.finrank K (Fin g → K) = g := by simp
  simp only [hdim, finrank_bot, add_zero] at hsum
  omega

/-- The projection, its two gauges, and their seat identifications in one reading. -/
structure RankReading (K : Type*) [Field K] (B : Diagram) (p g : ℕ) (hgp : g ≤ p) where
  /-- The projection matrix. -/
  projection : Matrix (Fin p) (Fin p) K
  /-- The lower gauges for the projection and its complement. -/
  gauges : Label → Matrix (Fin p) (Fin p) K
  /-- The inverse lower gauges. -/
  ungauges : Label → Matrix (Fin p) (Fin p) K
  /-- Seats of the two gauges, before their identification with the boundary words. -/
  seats : Label → Set (Fin p)
  /-- The positive rows satisfy the repeated-block and zero-tail condition. -/
  blocks : ∀ l, OrderedBlockRows (complementaryRows projection l) g
  /-- The two matrices have the stated lower-gauge flag properties. -/
  flags : ∀ l, RowFlagGauge (complementaryRows projection l) (gauges l) (ungauges l) (seats l)
  /-- Gauge-to-seat identification at every positive position. -/
  seatCorrespondence : ∀ l (i : Fin p), 0 < i.val →
    (i ∈ seats l ↔ support (wordX B) (wordY B) l i.val = 1)
  /-- The matrix acts as a projection. -/
  idempotent : ∀ x, Matrix.toLin' projection (Matrix.toLin' projection x) =
    Matrix.toLin' projection x
  /-- Prefix-range dimensions count the two seats, with the missing initial seat restored. -/
  prefixSeatDimensions : (firstSeats B g).card =
    Module.finrank K ((LinearMap.range (Matrix.toLin' projection)).map (coordinatePrefix hgp)) +
    Module.finrank K ((LinearMap.range (LinearMap.id - Matrix.toLin' projection)).map
      (coordinatePrefix hgp)) + 1

/-- The rank data produce the occupied first-`g` seat count in this reading. -/
theorem RankReading.firstSeats_card {B : Diagram} {p g : ℕ} {hgp : g ≤ p}
    (R : RankReading K B p g hgp) (hg : 0 < g) :
    (firstSeats B g).card = g + 1 := by
  apply firstSeats_card_of_prefix_zero hg hgp R.projection
  · exact R.blocks .X
  · exact R.idempotent
  · exact R.prefixSeatDimensions

/-- The rank data transport all missing positive seats through the first `p` sites. -/
theorem RankReading.firstPeriodTest {B : Diagram} {p g : ℕ} {hgp : g ≤ p}
    (R : RankReading K B p g hgp) (hB : IsConnectedSkew B)
    (hg : 0 < g) (hdiv : g ∣ p) : FirstPeriodTest B p g :=
  firstPeriodTest_of_complementary_blocks hB hg hdiv R.projection R.gauges R.ungauges R.seats
    R.blocks R.flags R.seatCorrespondence

/-- The rank conditions in both readings imply the actual divisor word criterion. -/
theorem divisorWindowTest_of_rankReadings {B : Diagram} {p g : ℕ} {hgp : g ≤ p}
    (hB : IsConnectedSkew B) (hg : 0 < g) (hdiv : g ∣ p)
    (R : RankReading K B p g hgp) (Rrev : RankReading K (rotate B) p g hgp) :
    DivisorWindowTest B p g :=
  ⟨R.firstSeats_card hg, Rrev.firstSeats_card hg, R.firstPeriodTest hB hg hdiv,
    Rrev.firstPeriodTest (isConnectedSkew_rotate hB) hg hdiv⟩

/-- Rank-test data in both readings give the divisor charts and their common smaller inner. -/
theorem divisor_charts_of_rankReadings {B : Diagram} {χ : Chart} {p g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hg : 2 ≤ g) (hgp : g < p) (hdiv : g ∣ p)
    (R : RankReading K B p g (by omega))
    (Rrev : RankReading K (rotate B) p g (by omega)) :
    HasProperPitch B g ∧ HasProperPitch χ.ω.E g ∧
      (∀ ψ ξ : Chart, ψ.IsProperLegal → ψ.IsChartOf B → ψ.period = g →
        ξ.IsProperLegal → ξ.IsChartOf χ.ω.E → ξ.period = g →
        ∃ v, ξ.ω.E = translate v ψ.ω.E) := by
  have htest := divisorWindowTest_of_rankReadings hB (by omega : 0 < g) hdiv R Rrev
  have hwords := divisor_test_words hB hχ hch hper hg hgp hdiv
  have hBpitch := hwords.1.mpr htest
  exact ⟨hBpitch, hwords.2.1.mp hBpitch, hwords.2.2⟩

end SkewRestorationTensor
