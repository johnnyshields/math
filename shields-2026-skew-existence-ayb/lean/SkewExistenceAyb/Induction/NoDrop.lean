/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Consequences
import SkewExistenceAyb.Algebra.Flags
import SkewExistenceAyb.Boundary.Kernel

/-!
# The two-loss exits of `subsec:no-drop` and of the other full total

If the visible part of the first matrix, after a unit lower triangular change on both axes, is
its first nonzero diagonal alone, then `lem:visible` bounds the losses by the number of active
positions on that diagonal.  So two active positions are `lem:losses`, and the case
`ShorterNoDropStatement` reduces to the vanishing of the positive layers (the first alternative
of `lem:whole-layer`, not proved here) and to the case of an interior active pair.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification Matrix Finset
open PowerSeries (constantCoeff)

variable {F B : Diagram} {N m : ℕ}

private theorem toep_lower (f : PowerSeries HField) (i j : Fin (N + 1)) (h : i < j) :
    toep N f i j = 0 := by
  rw [toep, of_apply, ite_eq_right (not_le.mpr h)]

private theorem toep_diag (f : PowerSeries HField) (i : Fin (N + 1)) :
    toep N f i i = constantCoeff f := by
  rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem lower_mul {L M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField}
    (hL : ∀ i j, i < j → L i j = 0) (hM : ∀ i j, i < j → M i j = 0) :
    (∀ i j, i < j → (L * M) i j = 0) ∧ ∀ i, (L * M) i i = L i i * M i i := by
  constructor
  · intro i j h
    rw [mul_apply]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_or_ge i k with c | c
    · rw [hL i k c, zero_mul]
    · rw [hM k j (c.trans_lt h), mul_zero]
  · intro i
    rw [mul_apply]
    refine sum_eq_single i (fun k _ hk => ?_) (fun c => absurd (mem_univ _) c)
    rcases lt_or_gt_of_ne hk with c | c
    · rw [hM k i c, mul_zero]
    · rw [hL i k c, zero_mul]

/-- The kernel of one word in the convention `[C] = C J`: `-M_{1/U} L_A M_{1/U*}`. -/
private theorem cM_reflect {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    (cM hA hN).submatrix id Fin.rev
      = -(toep N (uS hA)⁻¹ * lM hA hN * toep N (uS (isConnectedSkew_rotate hA))⁻¹) := by
  have c0 : ∀ {E : Diagram} (hE : IsConnectedSkew E), constantCoeff (uS hE) = 1 := fun hE => by
    rw [uS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, uA_zero]
  have e : (hankelInv N (wS hA)).submatrix id Fin.rev = toep N (wS hA)⁻¹ := by
    ext i j
    simp [hankelInv]
  have w : uS hA * (wS hA)⁻¹ = (uS (isConnectedSkew_rotate hA))⁻¹ := by
    rw [wS, PowerSeries.mul_inv_rev, mul_left_comm,
      PowerSeries.mul_inv_cancel _ (by rw [c0]; exact one_ne_zero), mul_one]
  have prod : (qM hA hN * hankelInv N (wS hA)).submatrix id Fin.rev
      = qM hA hN * (hankelInv N (wS hA)).submatrix id Fin.rev := by
    ext i j
    simp [mul_apply]
  rw [cM, prod, e, qM, Matrix.neg_mul, Matrix.mul_assoc, toep_mul, w]

/-- **`lem:visible` at a single visible diagonal**: if after a unit lower triangular change on
both axes the entries of total in `(m, N]` vanish, the losses are at most the number of active
positions on the first diagonal. -/
theorem losses_le_active (h : Coequal F B N) (hm : m ≤ N) (vX : VanishesBelow (ent h.xM) N m)
    (Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (hΦ : ∀ i j, i < j → Φ i j = 0)
    (hΦ1 : ∀ i, Φ i i = 1)
    (vis : ∀ i j : Fin (N + 1), m < i.val + j.val → i.val + j.val ≤ N →
      (Φ * h.xM * Φᵀ) i j = 0) :
    (losses F B).card
      ≤ ((range (m + 1)).filter fun a => diagList (ent h.xM) m a ≠ 0).card := by
  classical
  set act := (range (m + 1)).filter fun a => diagList (ent h.xM) m a ≠ 0 with hact
  set Z : Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
    of fun i c => if c.val = i.val + (N - m) then -(ent h.xM i.val (m - i.val)) else 0 with hZ
  have entE : ∀ i j : Fin (N + 1), ent h.xM i.val j.val = h.xM i j := fun i j => by
    rw [ent_of_lt _ i.isLt j.isLt]
  -- the rank of the single diagonal
  have rankZ : Z.rank ≤ act.card := by
    set S : Finset (Fin (N + 1)) := univ.filter fun i => i.val ∈ act with hS'
    have fac : Z = (of fun (i : Fin (N + 1)) (a : S) => if i = a.1 then (1 : HField) else 0)
        * Z.submatrix (Subtype.val : S → Fin (N + 1)) id := by
      ext i c
      rw [mul_apply]
      by_cases hi : i ∈ S
      · rw [sum_eq_single ⟨i, hi⟩]
        · simp
        · intro a _ ha
          rw [of_apply, ite_eq_right fun e => ha (Subtype.ext e.symm), zero_mul]
        · exact fun c => absurd (mem_univ _) c
      rw [sum_eq_zero fun a _ => ?_]
      swap
      · rw [of_apply, ite_eq_right fun e : i = a.1 => hi (e ▸ a.2), zero_mul]
      rw [hZ, of_apply]
      split_ifs with e
      swap
      · rfl
      have im : i.val ≤ m := by have := c.isLt; omega
      rw [neg_eq_zero]
      by_contra ne
      refine hi (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩)
      rwa [diagList, ite_eq_left im]
    have cardS : S.card ≤ act.card :=
      card_le_card_of_injOn Fin.val (fun i hi => (mem_filter.mp hi).2)
        Fin.val_injective.injOn
    rw [fac]
    refine (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans ?_)
    simpa using cardS
  -- the two weak squares
  set sIn : Diagram → Finset (Fin (N + 1)) := fun A =>
    univ.filter fun y => y.val ∈ boundaryY A ∧ y.val ≠ 0 with hsIn
  set sTest : Diagram → Finset (Fin (N + 1)) := fun A =>
    univ.filter fun x => x.val ∈ boundaryX A ∧ x.val ≠ N with hsTest
  have square : ∀ (A : Diagram) (hA : IsConnectedSkew A) (hN : span A = N),
      IsPaddedInverse (toep N hS) (sIn A) (sTest A) (lM hA hN) := by
    intro A hA hN
    have P := isProperInv_lM hA hN
    refine ⟨fun x y ne => ?_, fun x hx x' hx' => ?_, fun y hy y' hy' => ?_⟩
    · have := P.support x y ne
      exact ⟨mem_filter.mpr ⟨mem_univ _, this.1⟩, mem_filter.mpr ⟨mem_univ _, this.2⟩⟩
    · obtain ⟨-, a⟩ := mem_filter.mp hx
      obtain ⟨-, b⟩ := mem_filter.mp hx'
      rw [P.left x x' a.1 a.2 b.1 b.2, one_apply]
    · obtain ⟨-, a⟩ := mem_filter.mp hy
      obtain ⟨-, b⟩ := mem_filter.mp hy'
      rw [P.right y y' a.1 a.2 b.1 b.2, one_apply]
  set Ψ := Φᵀ.submatrix Fin.rev Fin.rev with hΨ
  have Ψlow : ∀ i j, i < j → Ψ i j = 0 := fun i j c => hΦ _ _ (Fin.rev_lt_rev.mpr c)
  have Ψ1 : ∀ i, Ψ i i = 1 := fun i => hΦ1 _
  have unit : ∀ {E : Diagram} (hE : IsConnectedSkew E), constantCoeff (uS hE)⁻¹ ≠ 0 :=
    fun hE => by
      rw [PowerSeries.constantCoeff_inv, uS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_mk, uA_zero, inv_one]
      exact one_ne_zero
  have dLow : ∀ (f : PowerSeries HField), constantCoeff f ≠ 0 →
      (∀ i j, i < j → (Φ * toep N f) i j = 0) ∧ (∀ i, (Φ * toep N f) i i ≠ 0) ∧
      (∀ i j, i < j → (toep N f * Ψ) i j = 0) ∧ ∀ i, (toep N f * Ψ) i i ≠ 0 := by
    intro f hf
    have a := lower_mul hΦ (toep_lower (N := N) f)
    have b := lower_mul (toep_lower (N := N) f) Ψlow
    refine ⟨a.1, fun i => ?_, b.1, fun i => ?_⟩
    · rw [a.2, hΦ1, one_mul, toep_diag]; exact hf
    · rw [b.2, Ψ1, mul_one, toep_diag]; exact hf
  have TL : ∀ p s : Fin (N + 1), p < s → toep N hS p s = 0 := toep_lower hS
  have dF := dLow _ (unit h.left)
  have dB := dLow _ (unit h.right)
  have eF := dLow _ (unit (isConnectedSkew_rotate h.left))
  have eB := dLow _ (unit (isConnectedSkew_rotate h.right))
  -- the visible entries
  have X' : (Φ * h.xM * Φᵀ).submatrix id Fin.rev = Φ * h.xM.submatrix id Fin.rev * Ψ := by
    ext i j
    simp only [submatrix_apply, id_eq, mul_apply, hΨ, transpose_apply]
    rw [← Equiv.sum_comp Fin.revPerm]
    simp
  have two : -((Φ * h.xM * Φᵀ).submatrix id Fin.rev)
      = (Φ * toep N (uS h.right)⁻¹) * lM h.right h.span_right
          * (toep N (uS (isConnectedSkew_rotate h.right))⁻¹ * Ψ)
        - (Φ * toep N (uS h.left)⁻¹) * lM h.left h.span_left
          * (toep N (uS (isConnectedSkew_rotate h.left))⁻¹ * Ψ) := by
    have s : h.xM.submatrix id Fin.rev
        = (cM h.right h.span_right).submatrix id Fin.rev
          - (cM h.left h.span_left).submatrix id Fin.rev := rfl
    rw [X', s, cM_reflect, cM_reflect]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have visible : VisiblyEq Z
      ((Φ * toep N (uS h.right)⁻¹) * lM h.right h.span_right
          * (toep N (uS (isConnectedSkew_rotate h.right))⁻¹ * Ψ)
        - (Φ * toep N (uS h.left)⁻¹) * lM h.left h.span_left
          * (toep N (uS (isConnectedSkew_rotate h.left))⁻¹ * Ψ)) := by
    intro i c ic
    rw [← two, Matrix.neg_apply, submatrix_apply, id_eq, hZ, of_apply]
    have iv : i.val ≤ c.val := ic
    have cN := c.isLt
    have rv : (Fin.rev c).val = N - c.val := by rw [Fin.val_rev]; omega
    have low : ∀ k l : Fin (N + 1), k.val + l.val < m → h.xM k l = 0 := fun k l c' => by
      rw [← entE]; exact vX _ _ (by omega) (by omega) c'
    have expand : (Φ * h.xM * Φᵀ) i (Fin.rev c)
        = ∑ l, ∑ k, Φ i k * h.xM k l * Φ (Fin.rev c) l := by
      rw [mul_apply]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_apply, sum_mul, transpose_apply]
    have term : ∀ k l : Fin (N + 1), Φ i k * h.xM k l * Φ (Fin.rev c) l ≠ 0 →
        k ≤ i ∧ l ≤ Fin.rev c ∧ m ≤ k.val + l.val := by
      intro k l ne
      refine ⟨?_, ?_, ?_⟩
      · exact not_lt.mp fun c' => ne (by rw [hΦ i k c', zero_mul, zero_mul])
      · exact not_lt.mp fun c' => ne (by rw [hΦ _ l c', mul_zero])
      · exact not_lt.mp fun c' => ne (by rw [low k l c', mul_zero, zero_mul])
    split_ifs with e
    · have mi : m - i.val = (Fin.rev c).val := by omega
      rw [neg_inj, mi, entE, expand, sum_eq_single (Fin.rev c), sum_eq_single i,
        hΦ1, hΦ1, one_mul, mul_one]
      · intro k _ hk
        by_contra ne
        obtain ⟨a, -, b⟩ := term _ _ ne
        have : k.val < i.val := lt_of_le_of_ne a fun c' => hk (Fin.ext c')
        omega
      · exact fun c' => absurd (mem_univ _) c'
      · intro l _ hl
        refine sum_eq_zero fun k _ => ?_
        by_contra ne
        obtain ⟨a, b, d⟩ := term _ _ ne
        have : l.val < (Fin.rev c).val := lt_of_le_of_ne b fun c' => hl (Fin.ext c')
        have : k.val ≤ i.val := a
        omega
      · exact fun c' => absurd (mem_univ _) c'
    · symm
      rw [neg_eq_zero]
      rcases lt_or_ge m (i.val + (Fin.rev c).val) with big | small
      · exact vis _ _ big (by omega)
      rw [expand]
      refine sum_eq_zero fun l _ => sum_eq_zero fun k _ => ?_
      by_contra ne
      obtain ⟨a, b, d⟩ := term _ _ ne
      have : k.val ≤ i.val := a
      have : l.val ≤ (Fin.rev c).val := b
      omega
  have bound := losses_le_rank (T₁ := toep N hS) (T₂ := toep N hS) TL TL
    (square F h.left h.span_left) (square B h.right h.span_right)
    dF.1 dF.2.1 dB.1 dB.2.1 eF.2.2.1 eF.2.2.2 eB.2.2.1 eB.2.2.2 visible
  refine le_trans ?_ (bound.trans rankZ)
  -- a loss is an input lost or a test gained
  have sub : losses F B ⊆ (sIn F \ sIn B).image (fun y => (Label.Y, y.val))
      ∪ (sTest B \ sTest F).image (fun x => (Label.X, x.val)) := by
    rintro ⟨l, k⟩ hv
    rw [losses, mem_filter, mem_product, mem_range, h.span_left] at hv
    obtain ⟨⟨-, hk⟩, hF, hB⟩ := hv
    change k < N + 1 at hk
    have xF := wordX_span h.left
    have yF := wordY_span h.left
    have xB := wordX_span h.right
    have yB := wordY_span h.right
    rw [h.span_left] at xF yF
    rw [h.span_right] at xB yB
    have inY : ∀ A : Diagram, span A = N → (k ∈ boundaryY A ↔ wordY A k = 1) := fun A sA => by
      rw [boundaryY, mem_filter, mem_range, sA]
      exact and_iff_right hk
    have inX : ∀ A : Diagram, span A = N → (k ∈ boundaryX A ↔ wordX A k = 1) := fun A sA => by
      rw [boundaryX, mem_filter, mem_range, sA]
      exact and_iff_right hk
    rw [mem_union]
    cases l <;> simp only [SkewRestorationClock.Words.support] at hF hB
    · have b1 : wordX B k = 1 := by omega
      have f0 : wordX F k = 0 := by omega
      have kN : k ≠ N := by
        rintro rfl
        rw [xF] at f0
        exact one_ne_zero f0
      refine Or.inr (mem_image.mpr ⟨⟨k, hk⟩, mem_sdiff.mpr ⟨?_, fun c' => ?_⟩, rfl⟩)
      · exact mem_filter.mpr ⟨mem_univ _, (inX B h.span_right).mpr b1, kN⟩
      · have := (inX F h.span_left).mp (mem_filter.mp c').2.1
        omega
    · have k0 : k ≠ 0 := by
        rintro rfl
        rw [wordY_zero] at hB
        exact one_ne_zero hB
      refine Or.inl (mem_image.mpr ⟨⟨k, hk⟩, mem_sdiff.mpr ⟨?_, fun c' => ?_⟩, rfl⟩)
      · exact mem_filter.mpr ⟨mem_univ _, (inY F h.span_left).mpr hF, k0⟩
      · have := (inY B h.span_right).mp (mem_filter.mp c').2.1
        omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add card_image_le card_image_le))

/-! ## The reduction of `ShorterNoDropStatement` -/

/-- A unit lower triangular change on both axes leaving no entry of total in `(m, N]`. -/
def SingleVisibleDiagonal (h : Coequal F B N) (m : ℕ) : Prop :=
  ∃ Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) HField, (∀ i j, i < j → Φ i j = 0) ∧
    (∀ i, Φ i i = 1) ∧ ∀ i j : Fin (N + 1), m < i.val + j.val → i.val + j.val ≤ N →
      (Φ * h.xM * Φᵀ) i j = 0

/-- `lem:whole-layer`, first alternative, as `subsec:no-drop` uses it: at `D = Q` every positive
layer through cost `N - m` vanishes after the common change of variable.  Not proved here. -/
def WholeLayerNoDropStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < N → n ≤ m → D = Q → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      SingleVisibleDiagonal h m

/-- `subsec:no-drop` after its two-site exit: the single visible diagonal carries an interior
active pair (`lem:two-offsets`, `subsec:later-full`, `lem:stopped-power`).  Not proved here. -/
def NoDropInteriorStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < N → n ≤ m → D = Q → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      SingleVisibleDiagonal h m →
      (∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0) →
      ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- **The two-site exit of `subsec:no-drop`**: a single visible diagonal and more than two losses
give an interior active pair. -/
theorem exists_interior_of_noDrop {n Q t D q₀ : ℕ} {h : Coequal F B N}
    (lose : TwoReadingsLose F B) (data : Entry h m n Q t D q₀)
    (single : SingleVisibleDiagonal h m) :
    ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0 := by
  obtain ⟨Φ, hΦ, hΦ1, vis⟩ := single
  by_contra c
  push Not at c
  have le := losses_le_active h data.mN data.vX Φ hΦ hΦ1 vis
  have sub : ((range (m + 1)).filter fun a => diagList (ent h.xM) m a ≠ 0) ⊆ {Q, m - Q} := by
    intro a ha
    obtain ⟨am, ne⟩ := mem_filter.mp ha
    rw [mem_range] at am
    have h1 : ¬ a < Q := fun c' => ne (by
      rw [diagList, ite_eq_left (by omega : a ≤ m)]
      exact data.minX a c')
    have h2 : ¬ m - Q < a := fun c' => by
      have odd := h.diagList_odd (m := m) (i := a) (by omega)
      rw [diagList, ite_eq_left (Nat.sub_le m a), data.minX (m - a) (by omega)] at odd
      exact ne (neg_eq_zero.mp odd.symm)
    rw [mem_insert, mem_singleton]
    rcases eq_or_lt_of_le (not_lt.mp h1) with e | h3
    · exact Or.inl e.symm
    rcases eq_or_lt_of_le (not_lt.mp h2) with e | h4
    · exact Or.inr e
    exact absurd (c a h3 h4) ne
  have := (le.trans (card_le_card sub)).trans card_le_two
  exact absurd lose.1 (not_lt.mpr this)

/-- **`ShorterNoDropStatement`** from the vanishing of the positive layers and the case of an
interior active pair. -/
theorem shorterNoDrop_of (hW : WholeLayerNoDropStatement) (hI : NoDropInteriorStatement) :
    ShorterNoDropStatement := by
  intro N FM EB F B pair h m n Q t D q₀ hc lose data
  obtain ⟨hm, hn, hD⟩ := hc
  have single := hW N FM EB F B pair h m n Q t D q₀ hm hn hD lose data
  exact hI N FM EB F B pair h m n Q t D q₀ hm hn hD lose data single
    (exists_interior_of_noDrop lose data single)

/-! ## The other full total -/

/-- **The two-loss exit at `n = N`**: the second diagonal, being full, has an interior active
pair, or the turned reading has at most two losses. -/
theorem exists_interior_of_full_opposite {Q t D q₀ : ℕ} {h : Coequal F B N}
    (lose : TwoReadingsLose F B) (data : Entry h m N Q t D q₀) :
    ∃ a, t < a ∧ a < N - t ∧ diagList (ent h.turn.xM) N a ≠ 0 := by
  by_contra c
  push Not at c
  have hmin : ∀ i < t, diagList (ent h.turn.xM) N i = 0 := fun i hi => by
    unfold diagList
    split_ifs
    exacts [data.minY i hi, rfl]
  exact absurd (Top.losses_le_two h.turn data.vY hmin c) (not_le.mpr lose.2)

/-- `sec:departures`, `sec:one-short` and `sec:last-column` after the two-loss exit: the second
diagonal is full and carries an interior active pair.  Not proved here. -/
def FullOppositeInteriorStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < N → n = N → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      (∃ a, t < a ∧ a < N - t ∧ diagList (ent h.turn.xM) N a ≠ 0) →
      ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

theorem fullOpposite_of (hI : FullOppositeInteriorStatement) : FullOppositeStatement := by
  intro N FM EB F B pair h m n Q t D q₀ hc lose data
  obtain ⟨hm, rfl⟩ := hc
  exact hI n FM EB F B pair h m n Q t D q₀ hm rfl lose data
    (exists_interior_of_full_opposite lose data)

end SkewExistenceAyb.Induction
