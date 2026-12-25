/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutChild
import SkewExistenceAyb.DescLoad.PriorPeriodPhysical

/-!
# The kernel dictionary of the prior transfer

The lists of `eq:column-lists` are read from the difference `Y` of the two individual kernels of a
facing comparison: `P_u(h) = [Y]_{h+u, h+e}` at fitting exponents. The address `-l` is read at the
exponents `(b+k, b-p)` and the address `A-l` at `(A+k, A-p)`, where `p = l - e` and
`k = g - l` at the grade `g`. Neither is the singular address of the lists below `b`. At reach `0`
the period used here is `ListsAt`.

`eq:incoming-functional` is then taken with the inclusion of `eq:ending-inclusion` in place of equal
windows: the labels of the terminal window lie among those of the initial one, and the tests of the
initial window among those of the terminal one.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Slab SkewExistenceAyb.ForceInputs SkewExistenceAyb.ClosingColumn
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
open PowerSeries (coeff)

/-! ### The lists on `Y` -/

section Profile

variable {K : Type*} {b : ℕ} [NeZero b]

/-- **`eq:column-lists`**, read at the representative of the address in `[b, 2b)`. -/
def columnProfile (Y : ℕ → ℕ → K) (b e u : ℕ) (s : ZMod b) : K :=
  Y (b + s.val + u) (b + s.val + e)

/-- The period `b` of the positive lists below `b`: two fitting positive exponents of one grade with
congruent addresses carry the same value of `Y`, except at the grade `b - (c - e)` on the address
`c - e`. -/
def PeriodicBelow (Y : ℕ → ℕ → K) (N b c e : ℕ) : Prop :=
  ∀ u s s' : ℕ, 0 < u → u < b → (s : ZMod b) = s' →
    0 < s + e → 0 < s' + e → s + u ≤ N → s' + u ≤ N → s + e ≤ N → s' + e ≤ N →
    ¬(u = b - (c - e) ∧ (s : ZMod b) = ((c - e : ℕ) : ZMod b)) →
    Y (s + u) (s + e) = Y (s' + u) (s' + e)

/-- The list takes the value of `Y` at every fitting representative of a regular address. -/
theorem columnProfile_natCast {Y : ℕ → ℕ → K} {N c e u s : ℕ} (per : PeriodicBelow Y N b c e)
    (eb : e < b) (long : 3 * b ≤ N) (u0 : 0 < u) (ub : u < b) (pos : 0 < s + e)
    (xN : s + u ≤ N) (yN : s + e ≤ N)
    (regular : ¬(u = b - (c - e) ∧ (s : ZMod b) = ((c - e : ℕ) : ZMod b))) :
    columnProfile Y b e u (s : ZMod b) = Y (s + u) (s + e) := by
  have v := ZMod.val_lt (s : ZMod b)
  have cast : ((b + (s : ZMod b).val : ℕ) : ZMod b) = (s : ZMod b) := by
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  exact per u _ s u0 ub cast (by omega) pos (by omega) xN (by omega) yN (by rwa [cast])

end Profile

/-! ### The two tested placements -/

variable {F G : Diagram} {N b c e i n : ℕ}

/-- `Y = C_G - C_F` in exponent coordinates. -/
noncomputable def facingY (h : Coequal F G N) (x y : ℕ) : HField :=
  kernelEntry h.right h.span_right x y - kernelEntry h.left h.span_left x y

/-- `facingY` is the matrix `Y` of the comparison. -/
theorem facingY_eq_ent (h : Coequal F G N) {x y : ℕ} (xN : x ≤ N) (yN : y ≤ N) :
    facingY h x y = SkewExistenceAyb.ent h.xM x (N - y) := by
  have xl : x < N + 1 := by omega
  have yl : N - y < N + 1 := by omega
  unfold facingY kernelEntry
  rw [ent_of_lt _ xl yl, ent_of_lt _ xl yl, ent_of_lt _ xl yl]
  rfl

/-- **The exponent-to-kernel map at the two tested placements.** With `l = p + e` and
`g = p + e + k` the list at `A - l` is read at `(A+k, A-p)`, and the list at `-l` at
`(b+k, b-p)`. -/
theorem columnProfile_tested [NeZero b] {Y : ℕ → ℕ → HField} (per : PeriodicBelow Y N b c e)
    (ec : e ≤ c) (cb : c < b) (eb : e < b) (long : 3 * b ≤ N) {A R g p k : ℕ} (row : A + R = c)
    (room : p + e < A) (gb : g < b) (p0 : 0 < p) (k0 : 0 < k) (sum : p + e + k = g) :
    columnProfile Y b e g ((A : ZMod b) - (p + e : ℕ)) = Y (A + k) (A - p) ∧
      columnProfile Y b e g (-((p + e : ℕ) : ZMod b)) = Y (b + k) (b - p) := by
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have small : ∀ m : ℕ, 0 < m → m < b → (m : ZMod b) ≠ 0 := fun m m0 mb h => by
    have := Nat.le_of_dvd m0 ((ZMod.natCast_eq_zero_iff m b).1 h)
    omega
  constructor
  · have cast : (A : ZMod b) - (p + e : ℕ) = ((A - (p + e) : ℕ) : ZMod b) := by
      rw [Nat.cast_sub (by omega)]
    rw [cast, columnProfile_natCast per eb long (by omega) gb (by omega) (by omega) (by omega),
      show A - (p + e) + g = A + k by omega, show A - (p + e) + e = A - p by omega]
    rintro ⟨_, at_⟩
    refine small (R + p) (by omega) (by omega) ?_
    have hc : (A : ZMod b) + R = c := by rw [← Nat.cast_add, row]
    rw [← cast, Nat.cast_sub ec, Nat.cast_add] at at_
    rw [Nat.cast_add]
    linear_combination hc - at_
  · have cast : -((p + e : ℕ) : ZMod b) = ((b - (p + e) : ℕ) : ZMod b) := by
      rw [Nat.cast_sub (by omega), self, zero_sub]
    rw [cast, columnProfile_natCast per eb long (by omega) gb (by omega) (by omega) (by omega),
      show b - (p + e) + g = b + k by omega, show b - (p + e) + e = b - p by omega]
    rintro ⟨grade, at_⟩
    refine small (p + e + (c - e)) (by omega) (by omega) ?_
    rw [← cast] at at_
    rw [Nat.cast_add]
    linear_combination -at_

/-- **`ReadsFacing` from the period of `Y`.** The words are those of the comparison, in the order
`G, F` of `Y = C_G - C_F`. -/
theorem readsFacing_columnProfile [NeZero b] (h : Coequal F G N)
    (per : PeriodicBelow (facingY h) N b c e) (ec : e ≤ c) (cb : c < b) (eb : e < b)
    (long : 3 * b ≤ N) (top : c + n + i < b) {J : Finset ℕ} {A R : ℕ → ℕ} (w : ℕ → HField)
    (row : ∀ j ∈ J, A j + R j = c) (room : ∀ j ∈ J, n + e ≤ A j) :
    ReadsFacing h.right h.span_right h.left h.span_left (columnProfile (facingY h) b e) w J A R
      e n i := by
  intro j hj _ p k p0 pn k0 sum
  have rj := row j hj
  have := room j hj
  exact columnProfile_tested per ec cb eb long rj (by omega) (by omega) p0 k0 sum

/-- At reach `0` the period of `Y` is what `ListsAt` records. -/
theorem periodicBelow_of_listsAt (h : Coequal F G N) {Φ : ℕ → ZMod b → HField}
    (lists : Boxes.ListsAt h b c Φ) : PeriodicBelow (facingY h) N b c 0 := by
  intro u s s' u0 ub same _ _ xN xN' yN yN' regular
  have value : ∀ t : ℕ, (t : ZMod b) = s → t + u ≤ N → t ≤ N →
      facingY h (t + u) (t + 0) = Φ u (s + u : ℕ) := by
    intro t ts tN tN'
    have keep : ¬Boxes.Excluded N b c u (t + u) := by
      rintro (⟨zero, -⟩ | ⟨c0, grade, dvd⟩)
      · omega
      · refine regular ⟨by omega, ?_⟩
        have z := (ZMod.natCast_eq_zero_iff _ _).2 dvd
        rw [grade, Nat.cast_add, Nat.cast_sub (show c ≤ b by omega), ZMod.natCast_self, ts] at z
        rw [Nat.sub_zero]
        linear_combination z
    have v := lists u ub (t + u) (by omega) tN keep
    rw [show N + u - (t + u) = N - t by omega, show ((t + u : ℕ) : ZMod b) = (s + u : ℕ) by
      rw [Nat.cast_add, Nat.cast_add, ts]] at v
    rw [add_zero, facingY_eq_ent h tN tN', v]
  rw [value s rfl xN (by omega), value s' same.symm xN' (by omega)]

/-! ### `eq:incoming-functional` with the inclusion of windows -/

/-- Two placements preceded by equal blocks, cut off on both sides, and followed by windows of
length `m` of which the first is included in the second (`eq:ending-inclusion`): the second has
total excess one, is weak and carries the left unit. -/
structure Included {X : Diagram} {N : ℕ} (hX : IsConnectedSkew X) (s₁ s₂ q m : ℕ) : Prop where
  room₁ : q + 1 < s₁
  room₂ : q + 1 < s₂
  cut₁₀ : IsCut X (s₁ - q - 2)
  cut₁₁ : IsCut X (s₁ - 1)
  cut₂₀ : IsCut X (s₂ - q - 2)
  cut₂₁ : IsCut X (s₂ - 1)
  blockS : gapS X (s₁ - q - 1) q = gapS X (s₂ - q - 1) q
  blockP : gapP X (s₁ - q - 1) q = gapP X (s₂ - q - 1) q
  windowS : gapS X s₁ m ⊆ gapS X s₂ m
  windowP : gapP X s₂ m ⊆ gapP X s₁ m
  total : (gapS X s₂ m).card = (gapP X s₂ m).card + 1
  weak : ∀ k, ((gapP X s₂ m).filter (· ≤ k)).card ≤ ((gapS X s₂ m).filter (· ≤ k)).card
  unit : SkewExistenceAyb.vec m (uS hX) ∈ homog (gapS X s₂ m) (gapP X s₂ m)
  end₁ : s₁ + m < N
  end₂ : s₂ + m < N

/-- Equal windows are included. -/
theorem Placed.included {X : Diagram} {N s₁ s₂ q m : ℕ} {hX : IsConnectedSkew X}
    (P : Placed (N := N) hX s₁ s₂ q m) : Included (N := N) hX s₁ s₂ q m where
  room₁ := P.room₁
  room₂ := P.room₂
  cut₁₀ := P.cut₁₀
  cut₁₁ := P.cut₁₁
  cut₂₀ := P.cut₂₀
  cut₂₁ := P.cut₂₁
  blockS := P.blockS
  blockP := P.blockP
  windowS := P.windowS ▸ Subset.rfl
  windowP := P.windowP ▸ Subset.rfl
  total := P.windowS ▸ P.windowP ▸ P.total
  weak := P.windowS ▸ P.windowP ▸ P.weak
  unit := P.windowS ▸ P.windowP ▸ P.unit
  end₁ := P.end₁
  end₂ := P.end₂

/-- **`eq:incoming-functional` with included windows.** -/
theorem Included.entry_eq {X : Diagram} {N s₁ s₂ q m k p : ℕ} {hX : IsConnectedSkew X}
    (P : Included (N := N) hX s₁ s₂ q m) (hN : span X = N) (k0 : 0 < k) (km : k ≤ m)
    (p0 : 0 < p) (pq : p ≤ q + 1) :
    kernelEntry hX hN (s₁ + k) (s₁ - p) = kernelEntry hX hN (s₂ + k) (s₂ - p) := by
  obtain ⟨t₁, rfl⟩ : ∃ t, s₁ = t + q + 1 := ⟨s₁ - q - 1, by have := P.room₁; omega⟩
  obtain ⟨t₂, rfl⟩ : ∃ t, s₂ = t + q + 1 := ⟨s₂ - q - 1, by have := P.room₂; omega⟩
  have r₁ := P.room₁
  have r₂ := P.room₂
  have end₁ := P.end₁
  have end₂ := P.end₂
  have t₁0 : 0 < t₁ := by omega
  have t₂0 : 0 < t₂ := by omega
  have e₁ : t₁ + q + 1 - q - 1 = t₁ := by omega
  have e₂ : t₂ + q + 1 - q - 1 = t₂ := by omega
  have cut₁₀ : IsCut X (t₁ - 1) := by
    have h := P.cut₁₀
    rwa [show t₁ + q + 1 - q - 2 = t₁ - 1 by omega] at h
  have cut₂₀ : IsCut X (t₂ - 1) := by
    have h := P.cut₂₀
    rwa [show t₂ + q + 1 - q - 2 = t₂ - 1 by omega] at h
  have cut₁₁ : IsCut X (t₁ + q) := by simpa using P.cut₁₁
  have cut₂₁ : IsCut X (t₂ + q) := by simpa using P.cut₂₁
  have blockS : gapS X t₁ q = gapS X t₂ q := by simpa only [e₁, e₂] using P.blockS
  have blockP : gapP X t₁ q = gapP X t₂ q := by simpa only [e₁, e₂] using P.blockP
  -- the solutions as sequences
  set z : ℕ → ℕ → HField := fun t r =>
    if h : r < N + 1 then colSol hX hN (t + q + 1 - p) ⟨r, h⟩ else 0 with hz
  have zv : ∀ t r (h : r < N + 1), colSol hX hN (t + q + 1 - p) ⟨r, h⟩ = z t r := fun t r h => by
    simp only [hz]
    rw [dite_eq_left h]
  have zf : ∀ t, colSol hX hN (t + q + 1 - p) = fun j : Fin (N + 1) => z t j.val :=
    fun t => funext fun j => zv t j.val j.isLt
  -- the negative parts
  have zero : ∀ t, 0 < t → IsCut X (t - 1) → t < N → ∀ r, r < t → z t r = 0 :=
    fun t t0 cut tN r rt => by
      rw [← zv t r (by omega)]
      exact colSol_eq_zero_of_cut hX hN cut (by omega) _ (show r ≤ t - 1 by omega)
  have neg : ∀ r, 1 ≤ r → r ≤ q + 1 → z t₁ (t₁ + q + 1 - r) = z t₂ (t₂ + q + 1 - r) := by
    intro r r1 rn
    have h1 := colSol_block hX hN t₁0 cut₁₀ cut₁₁ (by omega) pq ⟨q + 1 - r, by omega⟩
    have h2 := colSol_block hX hN t₂0 cut₂₀ cut₂₁ (by omega) pq ⟨q + 1 - r, by omega⟩
    rw [inverse_congr (W := gapMask hX t₁0 cut₁₀ cut₁₁) (W' := gapMask hX t₂0 cut₂₀ cut₂₁)
      blockS blockP, ← h2, zv, zv] at h1
    simpa only [show t₁ + (q + 1 - r) = t₁ + q + 1 - r by omega,
      show t₂ + (q + 1 - r) = t₂ + q + 1 - r by omega] using h1
  have past : ∀ (f : PowerSeries HField) (j : ℕ) (t), 0 < t → IsCut X (t - 1) → t < N →
      (∑ r ∈ Icc 1 (t + q + 1), coeff (j + r) f * z t (t + q + 1 - r))
        = ∑ r ∈ Icc 1 (q + 1), coeff (j + r) f * z t (t + q + 1 - r) := by
    intro f j t t0 cut tN
    refine (sum_subset (Icc_subset_Icc le_rfl (by omega)) fun r hr hr' => ?_).symm
    rw [mem_Icc] at hr hr'
    rw [zero t t0 cut tN _ (by omega), mul_zero]
  have pasteq : ∀ (f : PowerSeries HField) (j : ℕ),
      (∑ r ∈ Icc 1 (t₁ + q + 1), coeff (j + r) f * z t₁ (t₁ + q + 1 - r))
        = ∑ r ∈ Icc 1 (t₂ + q + 1), coeff (j + r) f * z t₂ (t₂ + q + 1 - r) := by
    intro f j
    rw [past f j t₁ t₁0 cut₁₀ (by omega), past f j t₂ t₂0 cut₂₀ (by omega)]
    refine sum_congr rfl fun r hr => ?_
    have := mem_Icc.1 hr
    rw [neg r this.1 this.2]
  -- the windows
  set v : ℕ → Fin (m + 1) → HField := fun t r => z t (t + q + 1 + r.val) with hv
  have supp : ∀ t, t + q + 1 + m < N → ∀ x, x ∉ gapS X (t + q + 1) m → v t x = 0 := by
    intro t h x hx
    have := x.isLt
    simp only [hv]
    rw [← zv t _ (by omega)]
    exact colSol_support hX hN _ _ fun c => hx (mem_filter.2 ⟨mem_univ _, c⟩)
  have load : ∀ t, p ≤ t + q + 1 → t + q + 1 + m < N → ∀ a ∈ gapP X (t + q + 1) m,
      (heatSquare m *ᵥ v t) a = coeff (a.val + p) (rightUnit hX)⁻¹
        - ∑ r ∈ Icc 1 (t + q + 1), coeff (a.val + r) hS * z t (t + q + 1 - r) := by
    intro t pt h a ha
    have al := a.isLt
    have test := colSol_test hX hN (t + q + 1 - p) ⟨t + q + 1 + a.val, by omega⟩
      (mem_filter.1 ha).2 (show t + q + 1 + a.val ≠ N by omega)
    rw [zf t, toep_split _ _ (show t + q + 1 + m ≤ N by omega) a, ← heatSquare_eq_toep] at test
    have value : coeff (t + q + 1 + a.val) ((rightUnit hX)⁻¹ * PowerSeries.X ^ (t + q + 1 - p))
        = coeff (a.val + p) (rightUnit hX)⁻¹ := by
      rw [show t + q + 1 + a.val = (a.val + p) + (t + q + 1 - p) by omega,
        PowerSeries.coeff_mul_X_pow]
    rw [value] at test
    rw [← test, add_sub_cancel_left]
  have loads : ∀ a ∈ gapP X (t₂ + q + 1) m,
      (heatSquare m *ᵥ v t₁) a = (heatSquare m *ᵥ v t₂) a := by
    intro a ha
    rw [load t₁ (by omega) end₁ a (P.windowP ha), load t₂ (by omega) end₂ a ha, pasteq]
  have u0 : coeff 0 (uS hX) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have key := History.incoming_of_same_load P.total P.weak (uS hX) u0 P.unit (v t₁) (v t₂)
    (fun x hx => supp t₁ end₁ x fun c => hx (P.windowS c)) (supp t₂ end₂) loads
    ⟨k, by omega⟩ (fun h => k0.ne' (congrArg Fin.val h))
  rw [kernelEntry_eq hX hN (by omega) (by omega), kernelEntry_eq hX hN (by omega) (by omega),
    zf t₁, zf t₂, neg_inj,
    toep_split _ _ (show t₁ + q + 1 + m ≤ N by omega) ⟨k, by omega⟩,
    toep_split _ _ (show t₂ + q + 1 + m ≤ N by omega) ⟨k, by omega⟩, pasteq, key]

/-! ### The prior transfer -/

variable [NeZero b] {Q : ℕ → ZMod b → HField} {w : ℕ → HField} {d z D a q : ℕ} {m : ℕ → ℕ}
  {J : Finset ℕ} {A R : ℕ → ℕ}

omit [NeZero b] in
/-- The visible sum vanishes where both offsets are negative. The window of the row `A_j` is only
needed through `R_j + n - 1`. -/
theorem visible_inner_of_included {hF : IsConnectedSkew F} {hFN : span F = N}
    {hG : IsConnectedSkew G} {hGN : span G = N}
    (reads : ReadsFacing hF hFN hG hGN Q w J A R e n i)
    (placedF : ∀ j ∈ J, w (A j) ≠ 0 → Included (N := N) hF (A j) b q (m j))
    (placedG : ∀ j ∈ J, w (A j) ≠ 0 → Included (N := N) hG (A j) b q (m j))
    (block : n ≤ q + 2) (window : ∀ j ∈ J, R j + n ≤ m j + 1)
    {l : ℕ} (el : e < l) (il : i < l) (le : l < n + e) (li : l < n + i) (T : ℕ) :
    visiblePart Q w J A R T n i (-(l : ZMod b)) = 0 := by
  refine sum_eq_zero fun j hj => ?_
  by_cases wj : w (A j) = 0
  · simp [wj]
  have win := window j hj
  obtain ⟨p, rfl⟩ : ∃ p, l = p + e := ⟨l - e, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, p + e + k = R j + n + i := ⟨R j + n + i - (p + e), by omega⟩
  have r := reads j hj wj p k (by omega) (by omega) (by omega) hk
  unfold delta
  rw [neg_add_eq_sub, r.1, r.2,
    (placedF j hj wj).entry_eq hFN (k := k) (by omega) (by omega) (by omega) (by omega),
    (placedG j hj wj).entry_eq hGN (k := k) (by omega) (by omega) (by omega) (by omega),
    sub_self, mul_zero]

/-- **The prior transfer of `subsec:charge-derivative` on the lists of a facing comparison.** The
lists are those of `Y`, and the windows are included as in `eq:ending-inclusion`. The visible losses
still assumed are at `e < l < i` with an offset off the `z`-grid. -/
theorem prior_period_of_facing (h : Coequal F G N) (per : PeriodicBelow (facingY h) N b c e)
    (long : 3 * b ≤ N) (cb : c < b) (eb : e < b)
    (lists : SlabLists b d c e (columnProfile (facingY h) b e)) (site : PostSite w c n J A R)
    (room : ∀ j ∈ J, n + e ≤ A j)
    (placedG : ∀ j ∈ J, w (A j) ≠ 0 → Included (N := N) h.right (A j) b q (m j))
    (placedF : ∀ j ∈ J, w (A j) ≠ 0 → Included (N := N) h.left (A j) b q (m j))
    (block : n ≤ q + 2) (window : ∀ j ∈ J, R j + n ≤ m j + 1)
    (hec : e ≤ c) (hex : e < a) (ca : c = a + c % D)
    (below : c % D + n + i < D) (top : c + n + i < b) (fit : e + (c % D + n + i) < b)
    (dirs : ColumnDirections b c e D a (columnProfile (facingY h) b e) w)
    (ends : closingSum (columnProfile (facingY h) b e) w (c + n + i) (-(e : ZMod b)) = 0)
    (quiet : closingSum (columnProfile (facingY h) b e) w (c + n + i)
      ((c - e : ℕ) : ZMod b) = 0)
    (zD : z ∣ D) (Db : D ∣ b) (Db' : D < b) (zT : z ∣ c + n)
    (shift : (z : ZMod b) - (c + n : ℕ) ∈ Slab.H b D) (dz : d ∣ z) (ipos : 0 < i)
    (zero : ∀ j, 0 < j → j < i → w (c + n + j) = 0)
    (last : w (c + n + i) = 0 ∨ d ∣ i)
    (period : Preserves c e D (columnProfile (facingY h) b e) (D : ZMod b))
    (visible : ∀ l ∈ J, w (A l) ≠ 0 → (A l : ZMod b) ∈ Slab.H b D)
    (low : ∀ l, e < l → l < i → l ≠ n + e →
      (i : ZMod b) - l ∉ Slab.H b z ∨ (l : ZMod b) - n - e ∉ Slab.H b z →
      visiblePart (columnProfile (facingY h) b e) w J A R (c + n) n i (-(l : ZMod b)) = 0)
    {x : ZMod b}
    (off : ¬((z : ℤ) ∣ (c : ℤ) - e + i ∧
      x - (((c : ℤ) - e : ℤ) : ZMod b) ∈ Slab.H b z)) :
    columnProfile (facingY h) b e i (x + z) = columnProfile (facingY h) b e i x := by
  have reads := readsFacing_columnProfile h per hec cb eb long top w site.row room
  have zb : z ∣ b := zD.trans Db
  have iD : i < D := by omega
  have short : n + i ≤ e + 1 + D := by omega
  refine prior_period lists ipos (by omega) zb (fun y privateOut => ?_) off
  refine prior_period_off_grid lists zD Db Db' zT shift dz iD site.nonzero zero last
    period visible privateOut short (fun s hs bad =>
      post_failure_in_arc lists site hec hex ca below top fit dirs ends quiet zb zT privateOut
        s hs bad) ?_
  exact visible_loss_of_ranges lists site top (fun l el il le li =>
    visible_inner_of_included reads placedG placedF block window el il le li _) low

end SkewExistenceAyb.DescLoad
