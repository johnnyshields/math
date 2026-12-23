-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/SeamDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/SeamDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/SeamDet.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonSeam
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The seam block of the marked matrix

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:weighted-seam-ribbon`):
"Across different bands the only remaining port has row residue `u` and column residue `0`.  Its
actual signed inverse ratio is `q_i = (M(B_i)^{-1})_{0,u}` ... Expansion of the ordered block
inverse gives the entire polynomial" `W_L(x; q)`.

The internal bands `1 ≤ a < L` index a square matrix `D` over any finite type, band by band: the
diagonal blocks are arbitrary, nothing sits above them, and below them the only entry is the
coupling `x_{a-b}` from the port column `k_b` of band `b` to the port row `j_a` of band `a`.  The
seam block borders `D` by the port column of the bottom cap (entry `x_a` at `j_a`), the port row of
the top cap (entry `x_{L-b}` at `k_b`) and the corner `x_L`.

* `det_seamBlock`: the bordered determinant is `∏_a det D_a · W_L(x; q)`, with
  `q_a = (D_a⁻¹)_{k_a, j_a}`.  The column `D⁻¹ c` is solved band by band (`seamCol_spec`): on band
  `a` it is `W(0, a)` times the column `j_a` of `D_a⁻¹`, by the last-cut recursion.

No pairing of the bands with a fixed index type is used, so blocks of different sizes need no
padding.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix Finset

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

section SeamDet

variable (D : Matrix ι ι K) (b : ι → ℕ)

/-- The entry `(i, j)` of the inverse of the diagonal block of band `a`, `0` off the band. -/
noncomputable def blockInv (a : ℕ) (i j : ι) : K :=
  if h : b i = a ∧ b j = a then (D.toSquareBlock b a)⁻¹ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The port ratio `q_a = (D_a⁻¹)_{k_a, j_a}`. -/
noncomputable def seamPort (jp kp : ℕ → ι) (a : ℕ) : K := blockInv D b a (kp a) (jp a)

/-- The solved column: `W(0, a)` times the column `j_a` of `D_a⁻¹` on band `a`. -/
noncomputable def seamCol (jp kp : ℕ → ι) (x : ℕ → K) (i : ι) : K :=
  seamSum x (seamPort D b jp kp) 0 (b i) * blockInv D b (b i) i (jp (b i))

/-- The bottom border column: `x_a` at the port row `j_a` of band `a`. -/
def seamColVec (b : ι → ℕ) (jp : ℕ → ι) (x : ℕ → K) : ι → K :=
  fun i => if i = jp (b i) then x (b i) else 0

/-- The top border row: `x_{L-b}` at the port column `k_b` of band `b`. -/
def seamRowVec (b : ι → ℕ) (kp : ℕ → ι) (x : ℕ → K) (L : ℕ) : ι → K :=
  fun j => if j = kp (b j) then x (L - b j) else 0

/-- The seam block. -/
def seamBlock (D : Matrix ι ι K) (b : ι → ℕ) (jp kp : ℕ → ι) (x : ℕ → K) (L : ℕ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) K :=
  fromBlocks D (Matrix.of fun i _ => seamColVec b jp x i)
    (Matrix.of fun _ j => seamRowVec b kp x L j) (Matrix.of fun _ _ => x L)

variable {D b} {jp kp : ℕ → ι} {x : ℕ → K}

/-- The shape of `D`: nothing above the diagonal blocks, and below them only the port couplings. -/
structure SeamShape (D : Matrix ι ι K) (b : ι → ℕ) (jp kp : ℕ → ι) (x : ℕ → K) (L : ℕ) : Prop where
  band : ∀ i, 1 ≤ b i ∧ b i < L
  jp_band : ∀ a, 1 ≤ a → a < L → b (jp a) = a
  kp_band : ∀ a, 1 ≤ a → a < L → b (kp a) = a
  upper : ∀ i j, b i < b j → D i j = 0
  lower : ∀ i j, b j < b i → D i j = if i = jp (b i) ∧ j = kp (b j) then x (b i - b j) else 0

theorem det_eq_prod_blocks {L : ℕ} (h : SeamShape D b jp kp x L) :
    D.det = ∏ a ∈ univ.image b, (D.toSquareBlock b a).det := by
  have hT : Dᵀ.BlockTriangular b := fun i j hij => by
    rw [transpose_apply]; exact h.upper j i hij
  rw [← det_transpose, hT.det]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← det_transpose]
  rfl

theorem blockInv_mul_self (hd : ∀ a ∈ univ.image b, (D.toSquareBlock b a).det ≠ 0)
    (a : ℕ) (i j : ι) (hi : b i = a) (hj : b j = a) :
    ∑ k ∈ univ.filter (fun k => b k = a), D i k * blockInv D b a k j = if i = j then 1 else 0 := by
  have hdet : (D.toSquareBlock b a).det ≠ 0 := by
    refine hd a ?_
    rw [← hi]; exact mem_image_of_mem b (mem_univ i)
  have hmul := Matrix.mul_nonsing_inv (D.toSquareBlock b a) (isUnit_iff_ne_zero.mpr hdet)
  have e := congrFun (congrFun hmul ⟨i, hi⟩) ⟨j, hj⟩
  rw [Matrix.mul_apply, one_apply] at e
  have e2 : (if (⟨i, hi⟩ : {k // b k = a}) = ⟨j, hj⟩ then (1 : K) else 0) =
      if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (fun h' => hij (congrArg Subtype.val h')), if_neg hij]
  rw [e2] at e
  rw [← e, Finset.sum_subtype (univ.filter fun k => b k = a) (p := fun k => b k = a) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [blockInv, toSquareBlock_def, of_apply, k.2, hj, and_self, ↓reduceDIte]

theorem lower_sum {L : ℕ} (h : SeamShape D b jp kp x L) (i : ι) (y : ι → K) :
    ∑ j ∈ univ.filter (fun j => b j < b i), D i j * y j =
      if i = jp (b i) then ∑ m ∈ Ioo 0 (b i), x (b i - m) * y (kp m) else 0 := by
  have e1 : ∀ j ∈ univ.filter (fun j => b j < b i), D i j * y j =
      if i = jp (b i) ∧ j = kp (b j) then x (b i - b j) * y j else 0 := by
    intro j hj
    rw [h.lower i j (mem_filter.mp hj).2]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e1]
  have hbi := h.band i
  by_cases hi : i = jp (b i)
  · rw [if_pos hi, ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_bij' (fun j _ => b j) (fun m _ => kp m) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := (mem_filter.mp hj).2
      exact mem_Ioo.mpr ⟨(h.band j).1, hj'.1⟩
    · intro m hm
      have hm' := mem_Ioo.mp hm
      have hk := h.kp_band m hm'.1 (by omega)
      simp only [mem_filter, mem_univ, true_and, hk]
      exact ⟨hm'.2, hi, trivial⟩
    · intro j hj
      exact (mem_filter.mp hj).2.2.2.symm
    · intro m hm
      have hm' := mem_Ioo.mp hm
      exact h.kp_band m hm'.1 (by omega)
    · intro j hj
      have hj' := (mem_filter.mp hj).2.2.2
      rw [← hj']
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun j _ => by rw [if_neg (fun h' => hi h'.1)]

/-- **The solved column.** -/
theorem seamCol_spec {L : ℕ} (h : SeamShape D b jp kp x L)
    (hd : ∀ a ∈ univ.image b, (D.toSquareBlock b a).det ≠ 0) :
    D *ᵥ seamCol D b jp kp x = seamColVec b jp x := by
  funext i
  set a := b i with ha
  have hsplit : ∀ f : ι → K, ∑ j, f j = ∑ j ∈ univ.filter (fun j => b j = a), f j +
      ∑ j ∈ univ.filter (fun j => b j < a), f j +
        ∑ j ∈ univ.filter (fun j => a < b j), f j := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => b j = a)]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun j => ¬ b j = a) (fun j => b j < a),
      Finset.filter_filter, Finset.filter_filter]
    congr 1
    · exact Finset.sum_congr (by ext j; simp only [mem_filter, mem_univ, true_and]; omega)
        fun _ _ => rfl
    · exact Finset.sum_congr (by ext j; simp only [mem_filter, mem_univ, true_and]; omega)
        fun _ _ => rfl
  rw [Matrix.mulVec, dotProduct, hsplit]
  have hup : ∑ j ∈ univ.filter (fun j => a < b j), D i j * seamCol D b jp kp x j = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [h.upper i j (mem_filter.mp hj).2, zero_mul]
  have hsame : ∑ j ∈ univ.filter (fun j => b j = a), D i j * seamCol D b jp kp x j =
      seamSum x (seamPort D b jp kp) 0 a * if i = jp a then 1 else 0 := by
    have hjb : b (jp a) = a := h.jp_band a (h.band i).1 (h.band i).2
    rw [← blockInv_mul_self hd a i (jp a) ha.symm hjb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : b j = a := (mem_filter.mp hj).2
    simp only [seamCol, hj']
    ring
  have hlow := lower_sum h i (seamCol D b jp kp x)
  rw [← ha] at hlow
  rw [hup, add_zero, hsame, hlow]
  have hrec := seamSum_last_cut x (seamPort D b jp kp) a 0
  simp only [zero_add] at hrec
  simp only [seamColVec, ← ha]
  by_cases hi : i = jp a
  · simp only [hi, if_true, mul_one]
    rw [hrec]
    have : ∀ m ∈ Ioo 0 a, x (a - m) * seamCol D b jp kp x (kp m) =
        seamPort D b jp kp m * seamSum x (seamPort D b jp kp) 0 m * x (a - m) := by
      intro m hm
      have hm' := mem_Ioo.mp hm
      have hk : b (kp m) = m := h.kp_band m hm'.1 (by have := (h.band i).2; omega)
      simp only [seamCol, hk, seamPort]
      ring
    rw [Finset.sum_congr rfl this]
    ring
  · simp [hi]

/-- **`eq:weighted-seam-ribbon`: the seam determinant.** -/
theorem det_seamBlock {L : ℕ} (h : SeamShape D b jp kp x L)
    (hd : ∀ a ∈ univ.image b, (D.toSquareBlock b a).det ≠ 0) :
    (seamBlock D b jp kp x L).det =
      (∏ a ∈ univ.image b, (D.toSquareBlock b a).det) * seamSum x (seamPort D b jp kp) 0 L := by
  have hD : D.det ≠ 0 := by
    rw [det_eq_prod_blocks h]; exact Finset.prod_ne_zero_iff.mpr hd
  let _ : Invertible D := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hD)
  have hy : ⅟D *ᵥ seamColVec b jp x = seamCol D b jp kp x := by
    rw [← seamCol_spec h hd, Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
  unfold seamBlock
  rw [det_fromBlocks₁₁, det_eq_prod_blocks h, Matrix.det_unique]
  congr 1
  simp only [Matrix.sub_apply, of_apply, Matrix.mul_apply]
  have e : ∑ j, (∑ k, seamRowVec b kp x L k * (⅟D) k j) * seamColVec b jp x j =
      ∑ k, seamRowVec b kp x L k * seamCol D b jp kp x k := by
    rw [← hy]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  have hrec := seamSum_last_cut x (seamPort D b jp kp) L 0
  simp only [zero_add] at hrec
  rw [hrec]
  congr 1
  simp only [seamRowVec]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => j = kp (b j))]
  rw [Finset.sum_eq_zero (s := univ.filter fun j => ¬ j = kp (b j)) (fun j hj => by
    simp [(mem_filter.mp hj).2]), add_zero]
  refine Finset.sum_bij' (fun j _ => b j) (fun m _ => kp m) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_Ioo.mpr ⟨(h.band j).1, (h.band j).2⟩
  · intro m hm
    have hm' := mem_Ioo.mp hm
    simp [h.kp_band m hm'.1 hm'.2]
  · intro j hj
    exact (mem_filter.mp hj).2.symm
  · intro m hm
    have hm' := mem_Ioo.mp hm
    exact h.kp_band m hm'.1 hm'.2
  · intro j hj
    have hj' := (mem_filter.mp hj).2
    rw [if_pos hj']
    simp only [seamCol, seamPort]
    rw [← hj']
    ring

end SeamDet

/-! ### Ports given by predicates -/

section Pred

variable (D : Matrix ι ι K) (b : ι → ℕ) (J Kp : ι → Prop) [DecidablePred J] [DecidablePred Kp]
  (x : ℕ → K) (L : ℕ)

/-- The seam block with the port rows and columns given by predicates. -/
def seamBlockP : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K :=
  fromBlocks D (Matrix.of fun i _ => if J i then x (b i) else 0)
    (Matrix.of fun _ j => if Kp j then x (L - b j) else 0) (Matrix.of fun _ _ => x L)

/-- The shape of `D` with the ports given by predicates: one port row and one port column in every
band `1 ≤ a < L`. -/
structure SeamShapeP : Prop where
  band : ∀ i, 1 ≤ b i ∧ b i < L
  J_ex : ∀ a, 1 ≤ a → a < L → ∃ i, b i = a ∧ J i
  J_uniq : ∀ i i', J i → J i' → b i = b i' → i = i'
  K_ex : ∀ a, 1 ≤ a → a < L → ∃ i, b i = a ∧ Kp i
  K_uniq : ∀ i i', Kp i → Kp i' → b i = b i' → i = i'
  upper : ∀ i j, b i < b j → D i j = 0
  lower : ∀ i j, b j < b i → D i j = if J i ∧ Kp j then x (b i - b j) else 0

variable {D b J Kp x L}

/-- **`eq:weighted-seam-ribbon`, ports by predicates.** -/
theorem det_seamBlockP (h : SeamShapeP D b J Kp x L)
    (hd : ∀ a ∈ univ.image b, (D.toSquareBlock b a).det ≠ 0) :
    ∃ q : ℕ → K, (∀ a i j, b i = a → b j = a → Kp i → J j → q a = blockInv D b a i j) ∧
      (seamBlockP D b J Kp x L).det =
        (∏ a ∈ univ.image b, (D.toSquareBlock b a).det) * seamSum x q 0 L := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have hL : L ≤ 1 := by
      by_contra hc
      obtain ⟨i, -⟩ := h.J_ex 1 le_rfl (by omega)
      exact hι.false i
    refine ⟨0, fun a i => (hι.false i).elim, ?_⟩
    have hrec := seamSum_last_cut x (0 : ℕ → K) L 0
    simp only [zero_add] at hrec
    rw [hrec, Finset.sum_eq_zero (fun m hm => by have := Finset.mem_Ioo.mp hm; omega), sub_zero,
      Finset.univ_eq_empty, Finset.image_empty, Finset.prod_empty, one_mul]
    let _ : Invertible D := Matrix.invertibleOfIsUnitDet D (by rw [det_isEmpty]; exact isUnit_one)
    unfold seamBlockP
    rw [det_fromBlocks₁₁, Matrix.det_isEmpty, one_mul, Matrix.det_unique]
    simp [Matrix.mul_apply]
  · classical
    let jp : ℕ → ι := fun a => if hh : ∃ i, b i = a ∧ J i then hh.choose else i₀
    let kp : ℕ → ι := fun a => if hh : ∃ i, b i = a ∧ Kp i then hh.choose else i₀
    have hjp : ∀ a, 1 ≤ a → a < L → b (jp a) = a ∧ J (jp a) := fun a h1 h2 => by
      simp only [jp, dif_pos (h.J_ex a h1 h2)]; exact (h.J_ex a h1 h2).choose_spec
    have hkp : ∀ a, 1 ≤ a → a < L → b (kp a) = a ∧ Kp (kp a) := fun a h1 h2 => by
      simp only [kp, dif_pos (h.K_ex a h1 h2)]; exact (h.K_ex a h1 h2).choose_spec
    have hJ : ∀ i, J i ↔ i = jp (b i) := fun i => by
      have hb := h.band i
      obtain ⟨e1, e2⟩ := hjp (b i) hb.1 hb.2
      exact ⟨fun hi => h.J_uniq _ _ hi e2 e1.symm, fun hi => hi ▸ e2⟩
    have hK : ∀ i, Kp i ↔ i = kp (b i) := fun i => by
      have hb := h.band i
      obtain ⟨e1, e2⟩ := hkp (b i) hb.1 hb.2
      exact ⟨fun hi => h.K_uniq _ _ hi e2 e1.symm, fun hi => hi ▸ e2⟩
    have hS : SeamShape D b jp kp x L :=
      { band := h.band
        jp_band := fun a h1 h2 => (hjp a h1 h2).1
        kp_band := fun a h1 h2 => (hkp a h1 h2).1
        upper := h.upper
        lower := fun i j hij => by rw [h.lower i j hij]; simp only [hJ, hK] }
    refine ⟨seamPort D b jp kp, fun a i j hi hj hKi hJj => ?_, ?_⟩
    · have hb := h.band i
      rw [hi] at hb
      have e1 : i = kp a := by rw [(hK i).mp hKi, hi]
      have e2 : j = jp a := by rw [(hJ j).mp hJj, hj]
      rw [e1, e2]
      rfl
    · have e : seamBlockP D b J Kp x L = seamBlock D b jp kp x L := by
        unfold seamBlockP seamBlock seamColVec seamRowVec
        simp only [hJ, hK]
      rw [e, det_seamBlock hS hd]

end Pred

end SkewRibbonPeriod
