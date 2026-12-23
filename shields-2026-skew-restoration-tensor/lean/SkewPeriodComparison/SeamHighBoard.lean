-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/SeamHighBoard.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/SeamHighBoard.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/SeamHighBoard.lean (dependency closure of the cell admission)
import SkewPeriodComparison.SeamHighLong
import SkewRibbonPeriod.CellCut.BlockSplit
import SkewRibbonPeriod.CellCut.HessenbergRecurrence
import SkewGluing.Irreducibility
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Hessenberg boards for the discrete-source high quotients

Formalizes `shields-2026-skew-period-comparison.tex`, «Discrete-source entry and high identities»
(`sec:recovered-entry`, `lem:high-quotients`): the determinant machinery the source half runs on.
For an upper Hessenberg array, the cofactor of an entry on or above the diagonal is the leading
block above it times the subdiagonal entries between times the trailing block below
(`cof_hessenberg`).  On a board `h_{x_r - z_c}`, a block is weighted homogeneous of weight its
total row length, which is its span plus its number of positive seams (`sum_rows_head`,
`sum_rows_tail`), and a block inside one zero-gap section has coefficient `(-1)^k` at its own
span (`ribbon_top`).

Covered: these board identities in general.  Not covered: nothing beyond the machinery; the
lemma itself is `SeamHighQuotient`.

Sorry-free.
-/

namespace SkewPeriodComparison.SeamHigh

open SkewRibbonPeriod SkewJacobiNegative MvPolynomial Finset

section Hessenberg

variable {R : Type*} [CommRing R]

theorem leadDet_congr {a a' : ℕ → ℕ → R} {k : ℕ} (h : ∀ r c, r < k → c < k → a r c = a' r c) :
    leadDet a k = leadDet a' k := by
  unfold leadDet
  congr 1
  ext r c
  exact h r c r.isLt c.isLt

/-- A leading determinant whose lower-left block vanishes splits. -/
theorem leadDet_split (b : ℕ → ℕ → R) {i k : ℕ}
    (h : ∀ r c, c < i → i ≤ r → r < i + k → b r c = 0) :
    leadDet b (i + k) = leadDet b i * leadDet (fun r c => b (i + r) (i + c)) k := by
  unfold leadDet
  rw [det_split (Matrix.of fun r c : Fin (i + k) => b r c)]
  · rfl
  · intro r c
    simp only [Matrix.of_apply, Fin.val_natAdd, Fin.val_castAdd]
    exact h _ _ r.isLt (by omega) (by omega)

theorem val_succAbove {m : ℕ} (p : Fin (m + 1)) (r : Fin m) :
    ((p.succAbove r : Fin (m + 1)) : ℕ) =
      if (r : ℕ) < (p : ℕ) then (r : ℕ) else (r : ℕ) + 1 := by
  by_cases h : (r : ℕ) < (p : ℕ)
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc]
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega)), Fin.val_succ]
    simp [h]

/-- **Hessenberg cofactor.**  For an upper Hessenberg array and `i ≤ j`, the cofactor of `(i, j)`
is the product of the leading block above `i`, the subdiagonal entries between `i` and `j`, and
the trailing block below `j`. -/
theorem cof_hessenberg (a : ℕ → ℕ → R) {m i j : ℕ}
    (hH : ∀ r c, r < m + 1 → c + 1 < r → a r c = 0) (hij : i ≤ j) (hjm : j < m + 1) :
    cof (Matrix.of fun r c : Fin (m + 1) => a r c) ⟨i, by omega⟩ ⟨j, hjm⟩ =
      (-1) ^ (i + j) * (leadDet a i * (∏ k ∈ Ico i j, a (k + 1) k) *
        leadDet (fun r c => a (j + 1 + r) (j + 1 + c)) (m - j)) := by
  rw [cof_eq_updateRow, ← Matrix.adjugate_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  congr 1
  set b : ℕ → ℕ → R := fun r c => a (if r < i then r else r + 1) (if c < j then c else c + 1)
    with hb
  have hB : ((Matrix.of fun r c : Fin (m + 1) => a r c).submatrix
      (Fin.succAbove ⟨i, by omega⟩) (Fin.succAbove ⟨j, hjm⟩)).det = leadDet b m := by
    unfold leadDet
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, val_succAbove, hb]
  rw [hB]
  have h1 := leadDet_split b (i := i) (k := m - i) (fun r c hc hr hrk => by
    simp only [hb, show ¬ r < i by omega, show c < j by omega, ite_true, ite_false]
    exact hH _ _ (by omega) (by omega))
  rw [show i + (m - i) = m by omega] at h1
  rw [h1]
  have h2 := leadDet_split (fun r c => b (i + r) (i + c)) (i := j - i) (k := m - j)
    (fun r c hc hr hrk => by
      simp only [hb, show ¬ i + r < i by omega, show i + c < j by omega,
        ite_true, ite_false]
      exact hH _ _ (by omega) (by omega))
  rw [show j - i + (m - j) = m - i by omega] at h2
  rw [h2, mul_assoc]
  congr 1
  · exact leadDet_congr fun r c hr hc => by
      simp only [hb, hr, show c < j by omega, ite_true]
  congr 1
  · unfold leadDet
    rw [Matrix.det_of_isUpperTriangular]
    · simp only [Matrix.of_apply]
      rw [Fin.prod_univ_eq_prod_range (fun r => b (i + r) (i + r)), prod_Ico_eq_prod_range]
      refine prod_congr rfl fun r hr => ?_
      simp only [mem_range] at hr
      simp only [hb, show ¬ i + r < i by omega, show i + r < j by omega, ite_true, ite_false]
    · intro r c hrc
      simp only [Matrix.of_apply, hb, show ¬ i + (r : ℕ) < i by omega,
        show i + (c : ℕ) < j by omega, ite_true, ite_false]
      have hrc' : (c : ℕ) < r := hrc
      exact hH _ _ (by omega) (by omega)
  · exact leadDet_congr fun r c _ _ => by
      simp only [hb, show ¬ i + (j - i + r) < i by omega, show ¬ i + (j - i + c) < j by omega,
        ite_false]
      congr 1 <;> omega

/-- The leading determinant of an upper Hessenberg array, expanded along its last column, with
the array truncated below its size. -/
theorem leadDet_eq_sum_lastCol (a : ℕ → ℕ → R) (k : ℕ)
    (hH : ∀ r c, r ≤ k → c + 1 < r → a r c = 0) :
    leadDet a (k + 1) = ∑ i ∈ range (k + 1), (-1 : R) ^ (k - i) * a i k *
      (∏ q ∈ Ico i k, a (q + 1) q) * leadDet a i := by
  set a' : ℕ → ℕ → R := fun r c => if r ≤ k then a r c else 0 with ha'
  have hH' : ∀ r c, c + 1 < r → a' r c = 0 := by
    intro r c hrc
    simp only [ha']
    split_ifs with h
    · exact hH r c h hrc
    · rfl
  have e1 : leadDet a (k + 1) = (hessMat a' (fun r => a' r k) k).det := by
    unfold leadDet hessMat
    congr 1
    ext r c
    simp only [Matrix.of_apply, ha']
    have hr : (r : ℕ) ≤ k := by have := r.isLt; omega
    split_ifs with h1 <;> simp_all
  rw [e1, det_hessMat a' _ hH' k]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  have hp : ∏ q ∈ Ico i k, a' (q + 1) q = ∏ q ∈ Ico i k, a (q + 1) q := by
    refine prod_congr rfl fun q hq => ?_
    simp only [mem_Ico] at hq
    simp only [ha', show q + 1 ≤ k by omega, ite_true]
  have hl : leadDet a' i = leadDet a i :=
    leadDet_congr fun r c hr _ => by simp only [ha', show r ≤ k by omega, ite_true]
  rw [hp, hl]
  simp only [ha', show i ≤ k by omega, ite_true]

end Hessenberg

/-! ### Boards and weights -/

section Board

open SkewGluing

/-- The board array `a_{rc} = h_{x_r - z_c}` of two integer lists. -/
noncomputable def bd (x z : ℕ → ℤ) (r c : ℕ) : CompleteRing := complete (x r - z c)

theorem complete_eq_X {e : ℤ} {w : ℕ+} (h : (w : ℤ) = e) : complete e = X w := by
  have hpos : 0 < e := by have := w.pos; omega
  rw [complete_of_pos hpos]
  congr 1
  apply PNat.eq
  simp only [PNat.mk_coe]
  omega

theorem complete_one : complete 1 = X 1 := complete_eq_X (by simp)

theorem coeff_add' (G H : CompleteRing) (m : ℕ+ →₀ ℕ) :
    (G + H).coeff m = G.coeff m + H.coeff m := by simp

theorem complete_isWeightedHomogeneous (e : ℤ) :
    IsWeightedHomogeneous lambdaWeight (complete e) e.toNat := by
  rw [← hh_eq_complete]
  exact hh_isWeightedHomogeneous e

/-- A leading block of a board is weighted homogeneous of weight its total row length. -/
theorem leadDet_bd_homog (x z : ℕ → ℤ) (i d : ℕ)
    (hd : (d : ℤ) = ∑ r ∈ range i, (x r - z r)) :
    IsWeightedHomogeneous lambdaWeight (leadDet (bd x z) i) d := by
  have h := det_jtMatrix_isWeightedHomogeneous (fun r : Fin i => x r) (fun c : Fin i => z c) d
    (by rw [hd, sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun r => x r),
      Fin.sum_univ_eq_sum_range (fun r => z r)])
  have e : leadDet (bd x z) i = (jtMatrix (fun r : Fin i => x r) (fun c : Fin i => z c)).det := by
    unfold leadDet jtMatrix bd
    congr 1
    ext r c
    simp only [Matrix.of_apply, hh_eq_complete]
  rw [e]
  exact h

theorem eq_zero_or_eq_zero_of_add_eq_single {k : ℕ+} {a b : ℕ+ →₀ ℕ}
    (h : a + b = Finsupp.single k 1) : a = 0 ∨ b = 0 := by
  have hk := DFunLike.congr_fun h k
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hk
  have hother : ∀ i, i ≠ k → a i = 0 ∧ b i = 0 := by
    intro i hi
    have := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hi, ite_false] at this
    omega
  rcases Nat.eq_zero_or_pos (a k) with ha | ha
  · left
    ext i
    by_cases hi : i = k
    · subst hi; simpa using ha
    · exact (hother i hi).1
  · right
    ext i
    by_cases hi : i = k
    · subst hi; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    · exact (hother i hi).2

theorem coeff_zero_of_pos {G : CompleteRing} {a : ℕ} (hG : IsWeightedHomogeneous lambdaWeight G a)
    (ha : 1 ≤ a) : G.coeff 0 = 0 :=
  hG.coeff_eq_zero 0 (by rw [map_zero]; omega)

/-- A product of two factors of positive weight has no single-variable monomial. -/
theorem coeff_single_mul_eq_zero {G H : CompleteRing} {a b : ℕ}
    (hG : IsWeightedHomogeneous lambdaWeight G a) (hH : IsWeightedHomogeneous lambdaWeight H b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ+) : (G * H).coeff (Finsupp.single k 1) = 0 := by
  classical
  rw [coeff_mul]
  refine sum_eq_zero fun y hy => ?_
  rcases eq_zero_or_eq_zero_of_add_eq_single (mem_antidiagonal.mp hy) with h | h
  · rw [h, coeff_zero_of_pos hG ha, zero_mul]
  · rw [h, coeff_zero_of_pos hH hb, mul_zero]

theorem neg_one_pow_eq_C (k : ℕ) : (-1 : CompleteRing) ^ k = C ((-1 : ℚ) ^ k) := by simp

theorem coeff_neg_one_pow_mul (k : ℕ) (G : CompleteRing) (m : ℕ+ →₀ ℕ) :
    ((-1 : CompleteRing) ^ k * G).coeff m = (-1) ^ k * G.coeff m := by
  rw [neg_one_pow_eq_C, coeff_C_mul]

theorem homog_neg_one_pow_mul {G : CompleteRing} {a : ℕ}
    (hG : IsWeightedHomogeneous lambdaWeight G a) (k : ℕ) :
    IsWeightedHomogeneous lambdaWeight ((-1 : CompleteRing) ^ k * G) a := by
  rw [neg_one_pow_eq_C]
  exact hG.C_mul _

theorem homog_smul {G : CompleteRing} {a : ℕ}
    (hG : IsWeightedHomogeneous lambdaWeight G a) (c : ℚ) :
    IsWeightedHomogeneous lambdaWeight (c • G) a := by
  rw [smul_eq_C_mul]
  exact hG.C_mul _

/-- **Top coefficient of a ribbon block.**  A board block whose internal gaps vanish has
coefficient `(-1)^k` at `h_w`, `w = x_0 - z_k`, where `k + 1` is its number of rows. -/
theorem ribbon_top (x z : ℕ → ℤ) (k : ℕ)
    (hgap : ∀ q, q < k → x (q + 1) = z q)
    (hH : ∀ r c, r ≤ k → c + 1 < r → x r - z c < 0)
    (hrow : ∀ r, r ≤ k → z r < x r)
    (w : ℕ+) (hw : (w : ℤ) = x 0 - z k) :
    (leadDet (bd x z) (k + 1)).coeff (Finsupp.single w 1) = (-1) ^ k := by
  have hanti : ∀ d r, r + d ≤ k → x (r + d) ≤ x r := by
    intro d
    induction d with
    | zero => intro r _; simp
    | succ d ih =>
      intro r hr
      have h1 := ih r (by omega)
      have h2 := hgap (r + d) (by omega)
      have h3 := hrow (r + d) (by omega)
      rw [show r + (d + 1) = r + d + 1 by omega, h2]
      omega
  rw [leadDet_eq_sum_lastCol (bd x z) k (fun r c hr hrc => by
    unfold bd; exact complete_of_neg (hH r c hr hrc))]
  rw [sum_range_succ', coeff_add', coeff_sum]
  have hprod : ∀ i, ∏ q ∈ Ico i k, bd x z (q + 1) q = 1 := by
    intro i
    refine prod_eq_one fun q hq => ?_
    simp only [mem_Ico] at hq
    unfold bd
    rw [hgap q hq.2, sub_self, complete_zero]
  rw [sum_eq_zero, zero_add]
  · rw [hprod, leadDet_zero, mul_one, mul_one, Nat.sub_zero, coeff_neg_one_pow_mul]
    unfold bd
    rw [complete_eq_X hw, coeff_X, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
  · intro i hi
    simp only [mem_range] at hi
    rw [hprod, mul_one, mul_assoc, coeff_neg_one_pow_mul]
    have hpos : ∀ r, r ∈ range (i + 1) → 0 ≤ x r - z r := fun r hr => by
      simp only [mem_range] at hr; have := hrow r (by omega); omega
    have hs : 1 ≤ ∑ r ∈ range (i + 1), (x r - z r) := by
      rw [sum_range_succ']
      have := sum_nonneg fun r (hr : r ∈ range i) => hpos (r + 1) (by
        simp only [mem_range] at hr ⊢; omega)
      have := hrow 0 (by omega)
      omega
    have hT := leadDet_bd_homog x z (i + 1) (∑ r ∈ range (i + 1), (x r - z r)).toNat
      (by rw [Int.toNat_of_nonneg (by omega)])
    have hE := complete_isWeightedHomogeneous (x (i + 1) - z k)
    have h1 := hanti (k - (i + 1)) (i + 1) (by omega)
    rw [show i + 1 + (k - (i + 1)) = k by omega] at h1
    have h2 := hrow k le_rfl
    rw [show bd x z (i + 1) k = complete (x (i + 1) - z k) from rfl,
      coeff_single_mul_eq_zero hE hT (by omega) (by omega), mul_zero]

/-! ### Gap counts -/

/-- The number of positive seams `k ∈ [i, j)`, i.e. gaps `x_{k+1} - z_k = 1`. -/
def gc (x z : ℕ → ℤ) (i j : ℕ) : ℕ := ((Ico i j).filter fun k => x (k + 1) - z k = 1).card

theorem gc_add (x z : ℕ → ℤ) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    gc x z i j + gc x z j k = gc x z i k := by
  unfold gc
  rw [← card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive i j k)),
    ← filter_union, Ico_union_Ico_eq_Ico hij hjk]

theorem gc_succ (x z : ℕ → ℤ) (i : ℕ) :
    gc x z i (i + 1) = if x (i + 1) - z i = 1 then 1 else 0 := by
  unfold gc
  rw [Nat.Ico_succ_singleton, filter_singleton]
  split_ifs <;> simp

theorem gc_eq_zero (x z : ℕ → ℤ) {i j : ℕ} (h : ∀ k, i ≤ k → k < j → x (k + 1) - z k ≠ 1) :
    gc x z i j = 0 := by
  unfold gc
  rw [card_eq_zero, filter_eq_empty_iff]
  intro k hk
  simp only [mem_Ico] at hk
  exact h k hk.1 hk.2

theorem prod_bd_gap (x z : ℕ → ℤ) {i j : ℕ}
    (hg : ∀ k, i ≤ k → k < j → x (k + 1) - z k = 0 ∨ x (k + 1) - z k = 1) :
    ∏ k ∈ Ico i j, bd x z (k + 1) k = X 1 ^ gc x z i j := by
  have : ∀ k ∈ Ico i j, bd x z (k + 1) k = if x (k + 1) - z k = 1 then X 1 else 1 := by
    intro k hk
    simp only [mem_Ico] at hk
    unfold bd
    rcases hg k hk.1 hk.2 with h | h <;> rw [h] <;> simp [complete_one]
  rw [prod_congr rfl this, prod_ite, prod_const, prod_const_one, mul_one, gc]

/-- Total row length of a leading block: its span plus its positive seams. -/
theorem sum_rows_head (x z : ℕ → ℤ) (i : ℕ)
    (hg : ∀ k, k < i → x (k + 1) - z k = 0 ∨ x (k + 1) - z k = 1) :
    ∑ r ∈ range i, (x r - z r) = (x 0 - x i) + gc x z 0 i := by
  induction i with
  | zero => simp [gc]
  | succ i ih =>
    rw [sum_range_succ, ih (fun k hk => hg k (by omega)), ← gc_add x z (Nat.zero_le i)
      (Nat.le_succ i), gc_succ]
    rcases hg i (by omega) with h | h <;> simp only [h] <;> push_cast <;> omega

/-- Total row length of a trailing block `j + 1, …, j + m`. -/
theorem sum_rows_tail (x z : ℕ → ℤ) (j m : ℕ)
    (hg : ∀ k, j ≤ k → k < j + m → x (k + 1) - z k = 0 ∨ x (k + 1) - z k = 1) :
    ∑ r ∈ range m, (x (j + 1 + r) - z (j + 1 + r)) = (z j - z (j + m)) + gc x z j (j + m) := by
  induction m with
  | zero => simp [gc]
  | succ m ih =>
    rw [sum_range_succ, ih (fun k hk1 hk2 => hg k hk1 (by omega)),
      ← gc_add x z (Nat.le_add_right j m) (by omega : j + m ≤ j + (m + 1)),
      show j + (m + 1) = j + m + 1 by omega, gc_succ]
    rw [show j + 1 + m = j + m + 1 by omega]
    rcases hg (j + m) (by omega) (by omega) with h | h <;> simp only [h] <;> push_cast <;> omega

/-- The derivation `p V_L + ρ δ_L` on a complete generator. -/
theorem derv_complete (p ρ : ℚ) {L : ℕ} (hL : 1 ≤ L) (e : ℤ) :
    (p • weightDer L + ρ • hallDer L) (complete e) =
      (p * ((e - L : ℤ) : ℚ) + ρ) • complete (e - L) := by
  rw [Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply, weightDer_complete hL,
    hallDer_complete hL, smul_smul, add_smul]

end Board

end SkewPeriodComparison.SeamHigh
