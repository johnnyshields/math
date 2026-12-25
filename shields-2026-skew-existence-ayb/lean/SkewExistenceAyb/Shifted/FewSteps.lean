/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Prepared
import SkewExistenceAyb.Induction.NoDrop
import SkewExistenceAyb.Algebra.Dyad
import SkewExistenceAyb.FullDiagonal.GridRanges

/-!
# Three and four leading periods on a grid through the span

`subsec:shifted-axis` uses `eq:dyad` at `m = 3 p` and `m = 4 p`.  If the normalized array has both
indices on `p ℤ` through the span, its visible triangle has a completion of rank two at `m = 3 p`,
`N < 7 p`, and at `m = 4 p`, `N < 6 p`.  By `lem:visible` the first reading then loses at most two
labels, so under two losing readings these parameters do not occur.

**Differs from the paper's route.**  The paper takes the two-loss statement `lem:losses`; here the
case is empty because `TwoReadingsLose` is part of the hypotheses of the four ranges.
-/

namespace SkewExistenceAyb.Shifted

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Boxes
open PowerSeries (constantCoeff coeff)

variable {F B : Diagram} {N m n Q t D q₀ p : ℕ}

/-- A change of variable `z + ...` acts on the arrays through the span by a unit lower
triangular matrix on both axes. -/
theorem exists_unit_lower_of_changed {X Y X' Y' : ℕ → ℕ → HField}
    (c : Layers.Changed X Y X' Y') (N : ℕ) :
    ∃ Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) HField, (∀ i j, i < j → Φ i j = 0) ∧
      (∀ i, Φ i i = 1) ∧
      (of fun i j : Fin (N + 1) => X' i j) = Φ * (of fun i j : Fin (N + 1) => X i j) * Φᵀ := by
  induction c with
  | refl => exact ⟨1, fun i j h => one_apply_ne h.ne, fun i => one_apply_eq i, by simp⟩
  | @step X' Y' θ r hr _ ih =>
    obtain ⟨Φ, low, one, e⟩ := ih
    have c0 := Layers.constantCoeff_shift θ r
    have c1 := Layers.coeff_one_shift θ hr
    set Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
      of fun i k => powC (Layers.shift θ r) i k with hΨ
    have Ψlow : ∀ i j : Fin (N + 1), i < j → Ψ i j = 0 := fun i j h => powC_of_lt c0 h
    have Ψ1 : ∀ i : Fin (N + 1), Ψ i i = 1 := fun i => powC_self c0 c1 _
    have range_eq : ∀ (i : Fin (N + 1)) (f : ℕ → HField), (∀ k, i.val < k → f k = 0) →
        ∑ k ∈ range (i.val + 1), f k = ∑ k : Fin (N + 1), f k := by
      intro i f hf
      rw [Fin.sum_univ_eq_sum_range]
      refine sum_subset (range_mono (by omega)) fun k _ hk => hf k ?_
      rw [mem_range] at hk
      omega
    have step : (of fun i j : Fin (N + 1) => substXY (Layers.shift θ r) X' i j)
        = Ψ * (of fun i j : Fin (N + 1) => X' i j) * Ψᵀ := by
      ext i j
      have zi : ∀ k : ℕ, i.val < k → powC (Layers.shift θ r) i.val k = 0 := fun k h =>
        powC_of_lt c0 h
      have zj : ∀ k : ℕ, j.val < k → powC (Layers.shift θ r) j.val k = 0 := fun k h =>
        powC_of_lt c0 h
      have rhs : (Ψ * (of fun i j : Fin (N + 1) => X' i j) * Ψᵀ) i j
          = ∑ l : Fin (N + 1), ∑ k : Fin (N + 1),
            powC (Layers.shift θ r) i k * powC (Layers.shift θ r) j l * X' k l := by
        rw [mul_apply]
        refine sum_congr rfl fun l _ => ?_
        rw [mul_apply, sum_mul]
        refine sum_congr rfl fun k _ => ?_
        simp only [hΨ, of_apply, transpose_apply]
        ring
      rw [rhs, of_apply, substXY, sum_comm,
        range_eq j (fun l => ∑ k ∈ range (i.val + 1),
          powC (Layers.shift θ r) i k * powC (Layers.shift θ r) j l * X' k l)
          (fun l h => sum_eq_zero fun k _ => by rw [zj l h, mul_zero, zero_mul])]
      refine sum_congr rfl fun l _ => ?_
      exact range_eq i (fun k => powC (Layers.shift θ r) i k * powC (Layers.shift θ r) j l * X' k l)
        (fun k h => by rw [zi k h, zero_mul, zero_mul])
    have mulLow : ∀ i j : Fin (N + 1), i < j → (Ψ * Φ) i j = 0 := by
      intro i j h
      rw [mul_apply]
      refine sum_eq_zero fun k _ => ?_
      rcases lt_or_ge i k with c | c
      · rw [Ψlow i k c, zero_mul]
      · rw [low k j (c.trans_lt h), mul_zero]
    have mulOne : ∀ i : Fin (N + 1), (Ψ * Φ) i i = 1 := by
      intro i
      rw [mul_apply, sum_eq_single i, Ψ1, one, one_mul]
      · intro k _ hk
        rcases lt_or_gt_of_ne hk with c | c
        · rw [low k i c, mul_zero]
        · rw [Ψlow i k c, zero_mul]
      · exact fun c => absurd (mem_univ _) c
    refine ⟨Ψ * Φ, mulLow, mulOne, ?_⟩
    rw [step, e, transpose_mul]
    simp only [Matrix.mul_assoc]

private theorem toep_lower' (f : PowerSeries HField) (i j : Fin (N + 1)) (h : i < j) :
    toep N f i j = 0 := by
  rw [toep, of_apply, ite_eq_right (not_le.mpr h)]

private theorem toep_diag' (f : PowerSeries HField) (i : Fin (N + 1)) :
    toep N f i i = constantCoeff f := by
  rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem lower_mul' {L M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField}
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
private theorem cM_reflect' {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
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

/-- **`lem:visible` for any completion**: after a unit lower triangular change on both axes, the
losses are at most the rank of any matrix with the same entries of total at most `N`. -/
theorem losses_le_completion (h : Coequal F B N)
    (Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (hΦ : ∀ i j, i < j → Φ i j = 0)
    (hΦ1 : ∀ i, Φ i i = 1) (W : Matrix (Fin (N + 1)) (Fin (N + 1)) HField)
    (agree : ∀ i j : Fin (N + 1), i.val + j.val ≤ N → W i j = (Φ * h.xM * Φᵀ) i j) :
    (losses F B).card ≤ W.rank := by
  classical
  set Z : Matrix (Fin (N + 1)) (Fin (N + 1)) HField := -(W.submatrix id Fin.rev) with hZ
  have rankZ : Z.rank ≤ W.rank := by
    have e : Z.rank = (W.submatrix id Fin.rev).rank := by
      rw [hZ, show -(W.submatrix id Fin.rev) = (-1 : HField) • W.submatrix id Fin.rev by
        rw [neg_one_smul]]
      exact rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.2 one_ne_zero))
    exact e.le.trans (W.rank_submatrix (Equiv.refl _) Fin.revPerm).le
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
    have a := lower_mul' hΦ (toep_lower' (N := N) f)
    have b := lower_mul' (toep_lower' (N := N) f) Ψlow
    refine ⟨a.1, fun i => ?_, b.1, fun i => ?_⟩
    · rw [a.2, hΦ1, one_mul, toep_diag']; exact hf
    · rw [b.2, Ψ1, mul_one, toep_diag']; exact hf
  have TL : ∀ p s : Fin (N + 1), p < s → toep N hS p s = 0 := toep_lower' hS
  have dF := dLow _ (unit h.left)
  have dB := dLow _ (unit h.right)
  have eF := dLow _ (unit (isConnectedSkew_rotate h.left))
  have eB := dLow _ (unit (isConnectedSkew_rotate h.right))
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
    rw [X', s, cM_reflect', cM_reflect']
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have visible : VisiblyEq Z
      ((Φ * toep N (uS h.right)⁻¹) * lM h.right h.span_right
          * (toep N (uS (isConnectedSkew_rotate h.right))⁻¹ * Ψ)
        - (Φ * toep N (uS h.left)⁻¹) * lM h.left h.span_left
          * (toep N (uS (isConnectedSkew_rotate h.left))⁻¹ * Ψ)) := by
    intro i c ic
    have iv : i.val ≤ c.val := ic
    have cN := c.isLt
    have rv : (Fin.rev c).val = N - c.val := by rw [Fin.val_rev]; omega
    rw [← two, Matrix.neg_apply, submatrix_apply, id_eq, hZ, Matrix.neg_apply, submatrix_apply,
      id_eq, agree i (Fin.rev c) (by omega)]
  refine le_trans ?_ ((losses_le_rank (T₁ := toep N hS) (T₂ := toep N hS) TL TL
    (square F h.left h.span_left) (square B h.right h.span_right)
    dF.1 dF.2.1 dB.1 dB.2.1 eF.2.2.1 eF.2.2.2 eB.2.2.1 eB.2.2.2 visible).trans rankZ)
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

/-- The exceptional parameters of `eq:dyad`: `m = 3 p` with `N < 7 p`, or `m = 4 p` with
`N < 6 p`. -/
def FewSteps (N m p : ℕ) : Prop := (m = 3 * p ∧ N < 7 * p) ∨ (m = 4 * p ∧ N < 6 * p)

/-- Two multiples `a p`, `b p`, distinct, away from `0` and from the two anchors, have total
above `N`. -/
private theorem generic_false {i j : ℕ} (hp : 0 < p) (few : FewSteps N m p) (ip : p ∣ i)
    (jp : p ∣ j) (i0 : i ≠ 0) (j0 : j ≠ 0) (ij : i ≠ j) (iu : i ≠ p) (ju : j ≠ p)
    (iw : i ≠ m - p) (jw : j ≠ m - p) (le : i + j ≤ N) : False := by
  obtain ⟨a, rfl⟩ := ip
  obtain ⟨b, rfl⟩ := jp
  have a0 : a ≠ 0 := fun c => i0 (by rw [c, mul_zero])
  have b0 : b ≠ 0 := fun c => j0 (by rw [c, mul_zero])
  have ab : a ≠ b := fun c => ij (by rw [c])
  have a1 : a ≠ 1 := fun c => iu (by rw [c, mul_one])
  have b1 : b ≠ 1 := fun c => ju (by rw [c, mul_one])
  have sum : p * (a + b) ≤ N := by rw [mul_add]; exact le
  rcases few with ⟨rfl, hN⟩ | ⟨rfl, hN⟩
  · have w : 3 * p - p = p * 2 := by omega
    have a2 : a ≠ 2 := fun c => iw (by rw [c, w])
    have b2 : b ≠ 2 := fun c => jw (by rw [c, w])
    have : p * 7 ≤ p * (a + b) := Nat.mul_le_mul_left p (by omega)
    omega
  · have w : 4 * p - p = p * 3 := by omega
    have a3 : a ≠ 3 := fun c => iw (by rw [c, w])
    have b3 : b ≠ 3 := fun c => jw (by rw [c, w])
    have : p * 6 ≤ p * (a + b) := Nat.mul_le_mul_left p (by omega)
    omega

/-- **Three or four leading periods on a grid through the span do not occur** under two losing
readings (`subsec:shifted-axis`, `eq:dyad`). -/
theorem not_grid_fewSteps {h : Coequal F B N} (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t D q₀) (mn : m < n) (nN : n < N) (hp : 0 < p)
    {X Y : ℕ → ℕ → HField} (pre : Prepared h m Q p X Y) (grid : Grid N p (N + 1) X)
    (few : FewSteps N m p) : False := by
  obtain ⟨Φ, low, one, e⟩ := exists_unit_lower_of_changed pre.1 N
  have entE : (of fun i j : Fin (N + 1) => ent h.xM i j) = h.xM := by
    ext i j
    rw [of_apply, ent_of_lt _ i.isLt j.isLt]
  rw [entE] at e
  set Z : Matrix (Fin (N + 1)) (Fin (N + 1)) HField := Φ * h.xM * Φᵀ with hZ
  have ZX : ∀ i j : Fin (N + 1), Z i j = X i j := fun i j => by rw [← e, of_apply]
  have skewM : Zᵀ = -Z := by
    rw [hZ, transpose_mul, transpose_mul, Matrix.transpose_transpose, h.xM_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have skew : ∀ i j, Z j i = -Z i j := fun i j => by
    rw [← transpose_apply Z, skewM, Matrix.neg_apply]
  have diag : ∀ i, Z i i = 0 := fun i => by
    have c := skew i i
    have : (2 : HField) * Z i i = 0 := by linear_combination c
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have expand : ∀ i j, Z i j = ∑ l, ∑ k, Φ i k * h.xM k l * Φ j l := fun i j => by
    rw [hZ, mul_apply]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_apply, sum_mul, transpose_apply]
  have vanish : ∀ k l : Fin (N + 1), k.val + l.val < m → h.xM k l = 0 := fun k l c => by
    have := data.vX k.val l.val (by omega) (by omega) c
    rwa [ent_of_lt _ k.isLt l.isLt] at this
  have term : ∀ i j k l : Fin (N + 1), Φ i k * h.xM k l * Φ j l ≠ 0 →
      k ≤ i ∧ l ≤ j ∧ m ≤ k.val + l.val := fun i j k l ne => by
    refine ⟨?_, ?_, ?_⟩
    · exact not_lt.mp fun c => ne (by rw [low i k c, zero_mul, zero_mul])
    · exact not_lt.mp fun c => ne (by rw [low j l c, mul_zero])
    · exact not_lt.mp fun c => ne (by rw [vanish k l c, mul_zero, zero_mul])
  have Zlow : ∀ i j : Fin (N + 1), i.val + j.val < m → Z i j = 0 := fun i j c => by
    rw [expand]
    refine sum_eq_zero fun l _ => sum_eq_zero fun k _ => ?_
    by_contra ne
    obtain ⟨a, b, d⟩ := term i j k l ne
    have : k.val ≤ i.val := a
    have : l.val ≤ j.val := b
    omega
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have Qm : Q ≤ m := by
    by_contra c
    apply data.activeX
    have : m - Q = 0 := by omega
    rw [this]
    by_cases hQ : Q < N + 1
    · rw [show (0 : ℕ) = ((0 : Fin (N + 1)).val) from rfl, show Q = (⟨Q, hQ⟩ : Fin (N + 1)).val
        from rfl, ent_of_lt _ (Fin.isLt _) (Fin.isLt _)]
      exact h.xM_zero_col _
    · unfold ent
      rw [dite_eq_right (fun c => hQ c.1)]
  have QN : Q < N + 1 := by omega
  have mQN : m - Q < N + 1 := by omega
  -- the first diagonal is not moved
  have first : Z ⟨Q, QN⟩ ⟨m - Q, mQN⟩ = h.xM ⟨Q, QN⟩ ⟨m - Q, mQN⟩ := by
    rw [expand, sum_eq_single (⟨m - Q, mQN⟩ : Fin (N + 1)), sum_eq_single (⟨Q, QN⟩ : Fin (N + 1)),
      one, one, one_mul, mul_one]
    · intro k _ hk
      by_contra ne
      obtain ⟨a, -, d⟩ := term _ _ _ _ ne
      have : k.val < Q := lt_of_le_of_ne a fun c => hk (Fin.ext c)
      simp only at d
      omega
    · exact fun c => absurd (mem_univ _) c
    · intro l _ hl
      refine sum_eq_zero fun k _ => ?_
      by_contra ne
      obtain ⟨a, b, d⟩ := term _ _ _ _ ne
      have : l.val < m - Q := lt_of_le_of_ne b fun c => hl (Fin.ext c)
      have : k.val ≤ Q := a
      omega
    · exact fun c => absurd (mem_univ _) c
  have active : Z ⟨Q, QN⟩ ⟨m - Q, mQN⟩ ≠ 0 := by
    rw [first]
    have := data.activeX
    rwa [show Q = (⟨Q, QN⟩ : Fin (N + 1)).val from rfl,
      show m - (⟨Q, QN⟩ : Fin (N + 1)).val = (⟨m - Q, mQN⟩ : Fin (N + 1)).val from rfl,
      ent_of_lt _ (Fin.isLt _) (Fin.isLt _)] at this
  have gridZ : ∀ i j : Fin (N + 1), i.val + j.val ≤ N → Z i j ≠ 0 → p ∣ i.val ∧ p ∣ j.val :=
    fun i j le ne => grid i j (by omega) (by omega) (by omega) (by rwa [← ZX])
  have mN : m ≤ N := by omega
  have gQ := gridZ ⟨Q, QN⟩ ⟨m - Q, mQN⟩ (by simp only; omega) active
  -- `Q` is the step itself
  have QltmQ : Q < m - Q := by
    rcases lt_trichotomy Q (m - Q) with c | c | c
    · exact c
    · exact absurd (by
        have : (⟨m - Q, mQN⟩ : Fin (N + 1)) = ⟨Q, QN⟩ := Fin.ext c.symm
        rw [this, diag]) active
    · refine absurd ?_ active
      have mirror := data.minX (m - Q) c
      rw [show m - (m - Q) = Q by omega] at mirror
      have mirror' : ent h.xM (⟨m - Q, mQN⟩ : Fin (N + 1)).val (⟨Q, QN⟩ : Fin (N + 1)).val = 0 :=
        mirror
      rw [ent_of_lt _ (Fin.isLt _) (Fin.isLt _)] at mirror'
      simp only at mirror'
      have s : h.xM ⟨Q, QN⟩ ⟨m - Q, mQN⟩ = -h.xM ⟨m - Q, mQN⟩ ⟨Q, QN⟩ := by
        rw [← transpose_apply h.xM, h.xM_transpose, Matrix.neg_apply]
      rw [first, s, mirror', neg_zero]
  have Qp : Q = p := by
    obtain ⟨a, ha⟩ := gQ.1
    simp only at ha
    have a0 : a ≠ 0 := fun c => by rw [c, mul_zero] at ha; omega
    have a1 : a = 1 := by
      by_contra c
      have : p * 2 ≤ p * a := Nat.mul_le_mul_left p (by omega)
      rcases few with ⟨e3, -⟩ | ⟨e4, -⟩
      · omega
      · -- at `m = 4 p` the middle position is its own mirror
        have : Q < 2 * p := by omega
        omega
    rw [ha, a1, mul_one]
  have pm : p < m - p := by rcases few with ⟨e3, -⟩ | ⟨e4, -⟩ <;> omega
  have uN : p < N + 1 := by omega
  have wN : m - p < N + 1 := by omega
  set u : Fin (N + 1) := ⟨p, uN⟩ with hu
  set w : Fin (N + 1) := ⟨m - p, wN⟩ with hw
  have uw : u < w := by rw [Fin.lt_def]; exact pm
  have uval : u.val = p := rfl
  have wval : w.val = m - p := rfl
  have nz : Z u w ≠ 0 := by
    have e1 : u = ⟨Q, QN⟩ := Fin.ext (by simp only [hu]; omega)
    have e2 : w = ⟨m - Q, mQN⟩ := Fin.ext (by simp only [hw]; omega)
    rw [e1, e2]
    exact active
  have sumuw : u.val + w.val = m := by omega
  -- the three-term identity on the visible triangle
  have identity : ∀ i j : Fin (N + 1), i.val + j.val ≤ N →
      Z u w * Z i j =
        (if i.val + u.val ≤ N then Z i u else 0) * (if j.val + w.val ≤ N then Z j w else 0)
          - (if i.val + w.val ≤ N then Z i w else 0) *
            (if j.val + u.val ≤ N then Z j u else 0) := by
    intro i j le
    have wu : Z w u = -Z u w := skew u w
    have z0 : ∀ a : Fin (N + 1), (if a.val + a.val ≤ N then Z a a else 0) = 0 := fun a => by
      rw [diag, ite_self]
    by_cases iu : i = u
    · subst iu
      rw [z0, ite_eq_left (show u.val + w.val ≤ N by omega),
        ite_eq_left (show j.val + u.val ≤ N by omega), zero_mul, zero_sub, skew u j]
      ring
    by_cases iw : i = w
    · subst iw
      rw [z0, ite_eq_left (show w.val + u.val ≤ N by omega),
        ite_eq_left (show j.val + w.val ≤ N by omega), zero_mul, sub_zero, wu, skew w j]
      ring
    by_cases ju : j = u
    · subst ju
      rw [z0, mul_zero, sub_zero, ite_eq_left (show i.val + u.val ≤ N by omega),
        ite_eq_left (show u.val + w.val ≤ N by omega), mul_comm]
    by_cases jw : j = w
    · subst jw
      rw [z0, mul_zero, zero_sub, ite_eq_left (show i.val + w.val ≤ N by omega),
        ite_eq_left (show w.val + u.val ≤ N by omega), wu]
      ring
    by_cases ij : i = j
    · subst ij
      rw [diag, mul_zero, mul_comm, sub_self]
    have nonzero : ∀ a b : Fin (N + 1), a.val + b.val ≤ N → Z a b ≠ 0 →
        a.val ≠ 0 ∧ p ∣ a.val := fun a b c ne => by
      refine ⟨fun a0 => ne ?_, (gridZ a b c ne).1⟩
      have : a = 0 := Fin.ext a0
      rw [this, expand]
      refine sum_eq_zero fun l _ => sum_eq_zero fun k _ => ?_
      by_contra ne'
      obtain ⟨c0, -, -⟩ := term _ _ _ _ ne'
      have : k = 0 := le_antisymm c0 (Fin.zero_le _)
      apply ne'
      rw [this, h.xM_zero_row, mul_zero, zero_mul]
    have no : i.val ≠ 0 → p ∣ i.val → j.val ≠ 0 → p ∣ j.val → False := fun i0 ip j0 jp =>
      generic_false hp few ip jp i0 j0 (fun c => ij (Fin.ext c))
        (fun c => iu (Fin.ext c)) (fun c => ju (Fin.ext c)) (fun c => iw (Fin.ext c))
        (fun c => jw (Fin.ext c)) le
    have lhs : Z i j = 0 := by
      by_contra ne
      have a := nonzero i j le ne
      have b := nonzero j i (by omega) (by rw [skew]; exact neg_ne_zero.2 ne)
      exact no a.1 a.2 b.1 b.2
    have prod : ∀ a b : Fin (N + 1),
        (if i.val + a.val ≤ N then Z i a else 0) * (if j.val + b.val ≤ N then Z j b else 0)
          = 0 := by
      intro a b
      by_contra ne
      obtain ⟨n1, n2⟩ := ne_zero_and_ne_zero_of_mul ne
      split_ifs at n1 n2 with c1 c2
      all_goals first | exact n1 rfl | exact n2 rfl | skip
      have x := nonzero i a c1 n1
      have y := nonzero j b c2 n2
      exact no x.1 x.2 y.1 y.2
    rw [lhs, mul_zero, prod, prod, sub_zero]
  obtain ⟨W, agree, rank⟩ := (exists_completion_rank_le_two_iff Z N u w skew diag
    (fun i j c => Zlow i j (by omega)) uw (by omega) nz).2 identity
  have le2 := (losses_le_completion h Φ low one W agree).trans rank
  have := lose.1
  omega

/-- **The four ranges at `P = l` need only be proved away from the exceptional parameters**: a
range with condition `C` follows from the same range with the grid on `p` through the span and
`FewSteps` excluded together. -/
theorem gridRangeCase_of_not_fewSteps (C : (N m n p l : ℕ) → (ℕ → ℕ → HField) → Prop)
    (H : GridRangeCase fun N m n p l X => C N m n p l X ∧ ¬(Grid N p (N + 1) X ∧ FewSteps N m p)) :
    GridRangeCase C := by
  intro N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD small φ G X Y pre grid c
  exact H N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD small φ G X Y pre grid
    ⟨c, fun x => (not_grid_fewSteps lose data mn nN LD.p_pos pre x.1 x.2).elim⟩

end SkewExistenceAyb.Shifted
