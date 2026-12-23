-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/CapCut.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/CapCut.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/CapCut.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.ProbeCut

/-!
# A low cap product forces both square cuts

Formalizes the residue paragraph of `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex`
(`app:aligned`): if every coefficient `[z^t] R L`, `t ≤ c`, of a profile's endpoint coframe
product is fixed by `∂_{h_m}` for every `m > c`, the profile has label height one at `c` and at
`ξ_0 - 1 - c` (`cap_low_cuts`, which is `CapLowCuts`).

For strictly decreasing lists `I`, `C` with `0 < C_i ≤ I_i`, the Jacobi--Trudi matrix
`A = JT(I, C)` is block triangular over the connected blocks `s..e` cut by `C_{k} > I_{k+1}`.  A
block straddles `c` when `C_e ≤ c < I_s`; the lower cut at `c` fails exactly when some block
straddles (`lower_cut_of_no_straddle`).  For `m = I_s` a block top, `x = ∂_{h_m} u` vanishes below
the block, solves `A_T x_T = e_s` on it, has `x_e ≠ 0` (`blockGrad_last_ne`), and since `h_{I_s -
C_e}` sits only in the corner of `A_T`, `∂_{h_{I_s - C_e}} x_e = -x_e^2` (`blockGrad_riccati`).
The upper coframe `L` is the lower coframe of the reflected lists `N - C`, `N - I`
(`srcL_eq_srcR_rev`).

Take `m` the largest straddling block top over both coframes and `t` the smallest straddling
block bottom under it.  Then `∂_{h_m}` fixes every coefficient of `R` and `L` below `z^t`, so
`∂_{h_m} [z^t] R L = y_R + y_L`, where each `y` is either zero or nonzero with
`∂_{h_{m-t}} y = y^2`, and at least one is nonzero.  Two such terms cannot cancel: `y_L = -y_R`
would give `-y_R^2 = y_R^2`.  This is the non-cancellation of the residue sum, in the form of the
derivation identity rather than of `residueNumerator_ne_zero`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response Matrix

section Blocks

variable {n : ℕ} (I C : Fin n → ℤ)

/-- Rows from `k` see no column before `k`: `I_i < C_j` for `j < k ≤ i`. -/
def SeparatedAt (k : ℕ) : Prop := ∀ i j : Fin n, (j : ℕ) < k → k ≤ (i : ℕ) → I i < C j

/-- A connected block `s..e` of `JT(I, C)`: separated above `s` and below `e`, with
`C_k ≤ I_{k+1}` inside. -/
structure IsBlock (s e : Fin n) : Prop where
  le : (s : ℕ) ≤ e
  top : SeparatedAt I C s
  bot : SeparatedAt I C (e + 1)
  linked : ∀ k : ℕ, (hk : k + 1 < n) → (s : ℕ) ≤ k → k < e → C ⟨k, by omega⟩ ≤ I ⟨k + 1, hk⟩

/-- Every index lies in a connected block. -/
theorem exists_block (hI : StrictAnti I) (hC : StrictAnti C) (j0 : Fin n) :
    ∃ s e : Fin n, IsBlock I C s e ∧ (s : ℕ) ≤ j0 ∧ (j0 : ℕ) ≤ e := by
  classical
  have hex : ∃ s : ℕ, s ≤ j0 ∧ ∀ k : ℕ, s ≤ k → (hk : k + 1 < n) → k < j0 →
      C ⟨k, by omega⟩ ≤ I ⟨k + 1, hk⟩ := ⟨j0, le_rfl, fun k h1 _ h2 => by omega⟩
  have hey : ∃ e : ℕ, (j0 : ℕ) ≤ e ∧ ∃ he : e < n, ∀ h1 : e + 1 < n,
      I ⟨e + 1, h1⟩ < C ⟨e, he⟩ :=
    ⟨n - 1, by omega, by omega, fun h1 => by omega⟩
  obtain ⟨hsj, hsno⟩ := Nat.find_spec hex
  obtain ⟨hje, hen, hecut⟩ := Nat.find_spec hey
  set s := Nat.find hex with hsdef
  set e := Nat.find hey with hedef
  refine ⟨⟨s, by omega⟩, ⟨e, hen⟩, ⟨by simp only; omega, ?_, ?_, ?_⟩, by simp only; omega,
    by simp only; omega⟩
  · intro i j hj hi
    simp only at hj hi
    have hs0 : 0 < s := by omega
    have hmin := Nat.find_min hex (show s - 1 < s by omega)
    simp only [not_and, not_forall, not_le] at hmin
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := hmin (by omega)
    have hks : k = s - 1 := by
      by_contra hne
      have := hsno k (by omega) hk2 hk3
      exact absurd this (not_le.2 hk4)
    subst hks
    have e1 : I i ≤ I ⟨s - 1 + 1, hk2⟩ := hI.antitone (show (⟨s - 1 + 1, hk2⟩ : Fin n) ≤ i from by
      change s - 1 + 1 ≤ (i : ℕ); omega)
    have e2 : C ⟨s - 1, by omega⟩ ≤ C j := hC.antitone (show j ≤ (⟨s - 1, by omega⟩ : Fin n) from by
      change (j : ℕ) ≤ s - 1; omega)
    omega
  · intro i j hj hi
    simp only at hj hi
    have h1 : e + 1 < n := by omega
    have hc := hecut h1
    have e1 : I i ≤ I ⟨e + 1, h1⟩ := hI.antitone (show (⟨e + 1, h1⟩ : Fin n) ≤ i from by
      change e + 1 ≤ (i : ℕ); omega)
    have e2 : C ⟨e, hen⟩ ≤ C j := hC.antitone (show j ≤ (⟨e, hen⟩ : Fin n) from by
      change (j : ℕ) ≤ e; omega)
    exact lt_of_le_of_lt e1 (lt_of_lt_of_le hc e2)
  · intro k hk h1 h2
    simp only at h1 h2
    by_cases hkj : k < j0
    · exact hsno k h1 hk hkj
    · have hmin := Nat.find_min hey (show k < e from h2)
      simp only [not_and, not_exists, not_forall, not_lt] at hmin
      obtain ⟨h3, h4⟩ := hmin (by omega) (by omega)
      exact h4

/-- **A tail below the derivative's reach.**  If the rows from `k` see no column before `k` and
all lie below `m`, then `∂_{h_m}` fixes the lower coframe solution `u_j`, `j ≥ k`. -/
theorem gradK_srcU_tail (hpos : ∀ j, 0 < C j) (hκ : (jtMatrix I C).det ≠ 0) {k : ℕ}
    (hk : SeparatedAt I C k) {m : ℕ+} (hm : ∀ i : Fin n, k ≤ (i : ℕ) → I i < (m : ℕ)) :
    ∀ j : Fin n, k ≤ (j : ℕ) → gradK m (srcU I C j) = 0 := by
  have hA : (srcMat I C).det ≠ 0 := (srcMat_unit I C hκ).ne_zero
  refine @derivation_solve_block LamK _ OreLocalization.instAlgebra n (gradK m) (srcMat I C) hA (srcB I) (fun j => k ≤ (j : ℕ)) ?_ ?_ ?_
  · intro i hi j hj
    simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
    rw [hh_of_neg (by have := hk i j (lt_of_not_ge hj) hi; omega), map_zero]
  · intro i hi j
    simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
    exact gradK_iota_hh_lt (by have := hm i hi; have := hpos j; omega)
  · intro i hi
    exact gradK_iota_hh_lt (hm i hi)

/-- The differentiated rows from a row `s` with `m = I_s`: `∑_j A_{ij} ∂_{h_m} u_j = [i = s]`
for `i ≥ s`. -/
theorem gradK_srcU_rows (hI : StrictAnti I) (hpos : ∀ j, 0 < C j)
    (hκ : (jtMatrix I C).det ≠ 0) {s : Fin n} {m : ℕ+} (hm : ((m : ℕ) : ℤ) = I s) :
    ∀ i : Fin n, (s : ℕ) ≤ i →
      ∑ j, srcMat I C i j * gradK m (srcU I C j) = if i = s then 1 else 0 := by
  intro i hi
  have hA : (srcMat I C).det ≠ 0 := (srcMat_unit I C hκ).ne_zero
  have hAu : srcMat I C *ᵥ srcU I C = srcB I := by
    unfold srcU
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  have hd := congrArg (gradK m) (congrFun hAu i)
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul] at hd
  have hIi : I i ≤ I s := hI.antitone (show s ≤ i from hi)
  have hDb : gradK m (srcB I i) = if i = s then 1 else 0 := by
    simp only [srcB]
    rw [gradK_iota_hh]
    by_cases h : i = s
    · rw [if_pos (by rw [h, hm]), if_pos h]
    · rw [if_neg h, if_neg]
      intro e
      exact h (hI.injective (e.trans hm))
  rw [← hDb, ← hd]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hDA : gradK m (srcMat I C i j) = 0 := by
    simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
    exact gradK_iota_hh_lt (by have := hpos j; omega)
  rw [hDA, mul_zero, add_zero]

/-- `∂_{h_m} u`, masked to the block `s..e`. -/
noncomputable def blockGrad (m : ℕ+) (s e : Fin n) : Fin n → LamK :=
  fun j => if (s : ℕ) ≤ j ∧ (j : ℕ) ≤ e then gradK m (srcU I C j) else 0

variable {I C}

/-- The block system: for a block `s..e` and `m = I_s`, the masked derivative solves
`∑_j A_{ij} x_j = [i = s]` for `i ≥ s`. -/
theorem blockGrad_rows (hI : StrictAnti I) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
    (hκ : (jtMatrix I C).det ≠ 0) {s e : Fin n} (hb : IsBlock I C s e) {m : ℕ+}
    (hm : ((m : ℕ) : ℤ) = I s) :
    ∀ i : Fin n, (s : ℕ) ≤ i →
      ∑ j, srcMat I C i j * blockGrad I C m s e j = if i = s then 1 else 0 := by
  intro i hi
  rw [← gradK_srcU_rows I C hI hpos hκ hm i hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold blockGrad
  split_ifs with hj
  · rfl
  · rw [mul_zero]
    by_cases hjs : (s : ℕ) ≤ j
    · have hje : (e : ℕ) + 1 ≤ j := by
        by_contra h; exact hj ⟨hjs, by omega⟩
      rw [gradK_srcU_tail I C hpos hκ hb.bot (m := m) ?_ j hje, mul_zero]
      intro i' hi'
      have h1 := hb.bot i' e (by omega) hi'
      have h2 := hle e
      have h3 : I e ≤ I s := hI.antitone (show s ≤ e from hb.le)
      omega
    · simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
      rw [hh_of_neg (by have := hb.top i j (by omega) hi; omega), map_zero, zero_mul]

/-- **The block-top derivative reaches the block bottom.**  For a block `s..e` and `m = I_s`,
`∂_{h_m} u_e ≠ 0`. -/
theorem blockGrad_last_ne (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) (hκ : (jtMatrix I C).det ≠ 0) {s e : Fin n} (hb : IsBlock I C s e)
    {m : ℕ+} (hm : ((m : ℕ) : ℤ) = I s) : gradK m (srcU I C e) ≠ 0 := by
  intro h0
  have hrows := blockGrad_rows hI hle hpos hκ hb hm
  set z := blockGrad I C m s e with hzdef
  have hse : (s : ℕ) ≤ e := hb.le
  have he := e.2
  set r := (e : ℕ) - s with hr
  let α : Fin r → Fin n := fun k => ⟨s + 1 + k, by omega⟩
  let β : Fin r → Fin n := fun k => ⟨s + k, by omega⟩
  have hβ : Function.Injective β := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp only [β] at this; omega)
  have hξ : StrictAnti (I ∘ α) := fun a b hab => hI (show α a < α b from by
    change (s : ℕ) + 1 + (a : ℕ) < s + 1 + b; exact Nat.add_lt_add_left hab _)
  have hζ : StrictAnti (C ∘ β) := fun a b hab => hC (show β a < β b from by
    change (s : ℕ) + (a : ℕ) < s + b; exact Nat.add_lt_add_left hab _)
  have hle' : ∀ k, C (β k) ≤ I (α k) := fun k => by
    have := hb.linked (s + k) (by omega) (by omega) (by omega)
    have ea : α k = ⟨s + k + 1, by omega⟩ := Fin.ext (by simp only [α]; omega)
    rw [ea]; exact this
  have hzr : ∀ j, j ∉ Set.range β → z j = 0 := by
    intro j hj
    simp only [hzdef, blockGrad]
    split_ifs with hjr
    · by_cases hje : (j : ℕ) = e
      · have : j = e := Fin.ext hje
        rw [this]; exact h0
      · exfalso
        exact hj ⟨⟨j - s, by omega⟩, Fin.ext (by simp only [β]; omega)⟩
    · rfl
  have hker : ∀ k, ∑ j, srcMat I C (α k) j * z j = 0 := by
    intro k
    rw [hrows (α k) (by change (s : ℕ) ≤ s + 1 + k; omega), if_neg]
    intro e'
    have := congrArg Fin.val e'
    simp only [α] at this
    omega
  have hz0 := subboard_kernel_zero I C α β hβ hξ hζ hle' z hzr hker
  have hs := hrows s le_rfl
  rw [if_pos rfl, hz0] at hs
  simp at hs

/-- **The corner Riccati identity.**  For a block `s..e`, `m = I_s` and `d = I_s - C_e`, the
corner label `h_d` occurs in the block only at `(s, e)`, so `x_e = ∂_{h_m} u_e` satisfies
`∂_{h_d} x_e = -x_e^2`. -/
theorem blockGrad_riccati (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) (hκ : (jtMatrix I C).det ≠ 0) {s e : Fin n} (hb : IsBlock I C s e)
    {m : ℕ+} (hm : ((m : ℕ) : ℤ) = I s) {d : ℕ+} (hd : ((d : ℕ) : ℤ) = I s - C e) :
    gradK d (gradK m (srcU I C e)) = -(gradK m (srcU I C e)) ^ 2 := by
  have hrows := blockGrad_rows hI hle hpos hκ hb hm
  set x := gradK m (srcU I C e) with hx
  set z := blockGrad I C m s e with hzdef
  have hse : (s : ℕ) ≤ e := hb.le
  have he := e.2
  set r := (e : ℕ) - s + 1 with hr
  let β : Fin r → Fin n := fun k => ⟨s + k, by omega⟩
  have hβ : Function.Injective β := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp only [β] at this; omega)
  have hξ : StrictAnti (I ∘ β) := fun a b hab => hI (show β a < β b from by
    change (s : ℕ) + (a : ℕ) < s + b; exact Nat.add_lt_add_left hab _)
  have hζ : StrictAnti (C ∘ β) := fun a b hab => hC (show β a < β b from by
    change (s : ℕ) + (a : ℕ) < s + b; exact Nat.add_lt_add_left hab _)
  have hle' : ∀ k, C (β k) ≤ I (β k) := fun k => hle _
  set w : Fin n → LamK := fun j => gradK d (z j) + x * z j with hw
  have hze : z e = x := by
    simp only [hzdef, blockGrad]; rw [if_pos ⟨hse, le_rfl⟩]
  have hzr : ∀ j, j ∉ Set.range β → w j = 0 := by
    intro j hj
    have hz : z j = 0 := by
      simp only [hzdef, blockGrad]
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hj ⟨⟨j - s, by omega⟩, Fin.ext (by simp only [β]; omega)⟩
    simp only [hw, hz, map_zero, mul_zero, add_zero]
  have hker : ∀ k, ∑ j, srcMat I C (β k) j * w j = 0 := by
    intro k
    set i := β k with hi
    have his : (s : ℕ) ≤ i := by simp only [hi, β]; omega
    have hie : (i : ℕ) ≤ e := by simp only [hi, β]; omega
    have h1 := hrows i his
    have h2 := congrArg (gradK d) h1
    simp only [map_sum, Derivation.leibniz, smul_eq_mul] at h2
    have hR : gradK d (if i = s then (1 : LamK) else 0) = 0 := by split_ifs <;> simp
    rw [hR, Finset.sum_add_distrib] at h2
    have key : ∀ j, z j * gradK d (srcMat I C i j) =
        if j = e then (if i = s then x else 0) else 0 := by
      intro j
      simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
      rw [gradK_iota_hh]
      have hIi : I i ≤ I s := hI.antitone (show s ≤ i from his)
      by_cases hj : (s : ℕ) ≤ j ∧ (j : ℕ) ≤ e
      · have hCj : C e ≤ C j := hC.antitone (show j ≤ e from hj.2)
        have hzj : z j = gradK m (srcU I C j) := by
          simp only [hzdef, blockGrad]; rw [if_pos hj]
        rw [hzj]
        by_cases hij : I i - C j = ((d : ℕ) : ℤ)
        · have hIs : I i = I s := by omega
          have hCe : C j = C e := by omega
          have h1' : i = s := hI.injective hIs
          have h2' : j = e := hC.injective hCe
          rw [if_pos hij, if_pos h2', if_pos h1', mul_one, h2']
        · rw [if_neg hij, mul_zero]
          by_cases h2' : j = e
          · rw [if_pos h2', if_neg]
            intro h1'
            apply hij
            rw [h1', h2', hd]
          · rw [if_neg h2']
      · have hzj : z j = 0 := by
          simp only [hzdef, blockGrad]; rw [if_neg hj]
        rw [hzj, zero_mul, if_neg]
        rintro rfl
        exact hj ⟨hse, le_rfl⟩
    rw [Finset.sum_congr rfl fun j _ => key j] at h2
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
    simp only [hw, mul_add, Finset.sum_add_distrib]
    have h3 : ∑ j, srcMat I C i j * (x * z j) = x * ∑ j, srcMat I C i j * z j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3, h1]
    split_ifs at h2 ⊢ <;> linear_combination h2
  have hw0 := subboard_kernel_zero I C β β hβ hξ hζ hle' w hzr hker
  have := congrFun hw0 e
  simp only [hw, hze, Pi.zero_apply] at this
  linear_combination this

/-- The lower cut holds when no block straddles `c`. -/
theorem lower_cut_of_no_straddle (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    {c : ℤ} (h : ∀ s e, IsBlock I C s e → C e ≤ c → I s ≤ c) : ∀ i, I i ≤ c ↔ C i ≤ c := by
  intro i
  refine ⟨fun hi => (hle i).trans hi, fun hi => ?_⟩
  obtain ⟨s, e, hb, hsi, hie⟩ := exists_block I C hI hC i
  have := h s e hb ((hC.antitone (show i ≤ e from hie)).trans hi)
  exact (hI.antitone (show s ≤ i from hsi)).trans this

end Blocks

section Coframe

variable {n : ℕ} {I C : Fin n → ℤ}

theorem jt_det_ne_zero (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) :
    (jtMatrix I C).det ≠ 0 :=
  (leadC_betaDet hI hC hle).coeff_ne_zero one_ne_zero

/-- The lower coframe has constant term one. -/
theorem srcR_coeff_zero (hpos : ∀ j, 0 < C j) : (srcR I C).coeff 0 = 1 := by
  unfold srcR
  rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff,
    Finset.sum_eq_zero, sub_zero]
  intro j _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by have := hpos j; omega), mul_zero]

/-- `∂_{h_m}` of a lower coframe coefficient. -/
theorem gradK_srcR_coeff (m : ℕ+) (a : ℕ) :
    gradK m ((srcR I C).coeff a) =
      -∑ j, if a = (C j).toNat then gradK m (srcU I C j) else 0 := by
  unfold srcR
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff, map_sub, map_sum]
  rw [show gradK m (if a = 0 then (1 : LamK) else 0) = 0 by split_ifs <;> simp, zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> simp

variable (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
  {c t : ℤ} {m : ℕ+}
  (hmax : ∀ s e, IsBlock I C s e → C e ≤ c → c < I s → I s ≤ (m : ℕ))
  (hmin : ∀ s e, IsBlock I C s e → C e ≤ c → I s = (m : ℕ) → t ≤ C e)
  (hcm : c < (m : ℕ)) (htc : t ≤ c)
include hI hC hle hpos hmax hmin hcm htc

/-- Under the largest straddling top `m` and the smallest straddling bottom `t` beneath it, a
column `C_j ≤ t` is fixed by `∂_{h_m}` unless it is the bottom of a block with top `m`. -/
theorem side_key : ∀ j : Fin n, C j ≤ t →
    gradK m (srcU I C j) = 0 ∨ ∃ s : Fin n, IsBlock I C s j ∧ I s = (m : ℕ) ∧ C j = t := by
  intro j hj
  have hκ := jt_det_ne_zero hI hC hle
  obtain ⟨s, e, hb, hsj, hje⟩ := exists_block I C hI hC j
  have hCe : C e ≤ C j := hC.antitone (show j ≤ e from hje)
  by_cases hlt : I s < (m : ℕ)
  · left
    exact gradK_srcU_tail I C hpos hκ hb.top
      (fun i hi => lt_of_le_of_lt (hI.antitone (show s ≤ i from hi)) hlt) j hsj
  · right
    have hsc : c < I s := by omega
    have h1 := hmax s e hb (by omega) hsc
    have hIs : I s = (m : ℕ) := by omega
    have h2 := hmin s e hb (by omega) hIs
    have hej : e = j := hC.injective (by omega)
    subst hej
    exact ⟨s, hb, hIs, by omega⟩

/-- Below `z^t`, `∂_{h_m}` fixes every coefficient of the lower coframe. -/
theorem side_low : ∀ a : ℕ, (a : ℤ) < t → gradK m ((srcR I C).coeff a) = 0 := by
  intro a ha
  rw [gradK_srcR_coeff, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · have := hpos j
    rcases side_key hI hC hle hpos hmax hmin hcm htc j (by omega) with h0 | ⟨s, -, -, hCt⟩
    · exact h0
    · omega
  · rfl

/-- At `z^t`, a moved coefficient `y` of the lower coframe satisfies `∂_{h_{m-t}} y = y^2`, and it
is moved when a block with top `m` has bottom `t`. -/
theorem side_move (ht0 : 0 < t) :
    (gradK m ((srcR I C).coeff t.toNat) ≠ 0 → ∀ d : ℕ+, ((d : ℕ) : ℤ) = (m : ℕ) - t →
      gradK d (gradK m ((srcR I C).coeff t.toNat)) = (gradK m ((srcR I C).coeff t.toNat)) ^ 2) ∧
    ((∃ s e, IsBlock I C s e ∧ I s = (m : ℕ) ∧ C e = t) →
      gradK m ((srcR I C).coeff t.toNat) ≠ 0) := by
  have hκ := jt_det_ne_zero hI hC hle
  constructor
  · intro hy d hd
    have hy' := hy
    rw [gradK_srcR_coeff, neg_ne_zero] at hy'
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy'
    by_cases htj : t.toNat = (C j).toNat
    swap
    · rw [if_neg htj] at hj; exact absurd rfl hj
    rw [if_pos htj] at hj
    have := hpos j
    have hCt : C j = t := by omega
    rcases side_key hI hC hle hpos hmax hmin hcm htc j hCt.le with h0 | ⟨s, hb, hIs, -⟩
    · exact absurd h0 hj
    · rw [htj, srcR_coeff_col I C hC.injective hpos j, map_neg, map_neg,
        blockGrad_riccati hI hC hle hpos hκ hb hIs.symm (d := d) (by omega)]
      ring
  · rintro ⟨s, e, hb, hIs, hCe⟩
    have := hpos e
    rw [show t.toNat = (C e).toNat by omega, srcR_coeff_col I C hC.injective hpos e, map_neg,
      neg_ne_zero]
    exact blockGrad_last_ne hI hC hle hpos hκ hb hIs.symm

end Coframe

/-- The reflected lists `N - C`, `N - I` carry the transposed system. -/
theorem srcU_rev {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) (j : Fin n) :
    srcU (fun i => N - C (Fin.rev i)) (fun j => N - I (Fin.rev j)) j = srcV I C N (Fin.rev j) := by
  have hM : srcMat (fun i => N - C (Fin.rev i)) (fun j => N - I (Fin.rev j)) =
      (srcMat I C).transpose.submatrix Fin.revPerm Fin.revPerm := by
    ext i k
    simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, Fin.revPerm_apply]
    congr 2; ring
  have hB : srcB (fun i => N - C (Fin.rev i)) = srcW C N ∘ Fin.revPerm := by
    funext i; simp [srcB, srcW, Fin.revPerm_apply]
  have hW : (srcW C N ∘ Fin.revPerm) ∘ Fin.revPerm.symm = srcW C N := by
    funext k; simp
  unfold srcU
  rw [hM, hB, Matrix.inv_submatrix_equiv, Matrix.submatrix_mulVec_equiv, hW,
    ← Matrix.transpose_nonsing_inv, Matrix.mulVec_transpose]
  simp [srcV, Fin.revPerm_apply]

/-- **The upper coframe is the lower coframe of the reflected lists.** -/
theorem srcL_eq_srcR_rev {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) :
    srcL I C N = srcR (fun i => N - C (Fin.rev i)) (fun j => N - I (Fin.rev j)) := by
  unfold srcL srcR
  congr 1
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  simp only [Fin.revPerm_apply, srcU_rev]

/-- A derivation fixing every coefficient of `A` and `B` below `z^t`, where both have constant
term one, sees `[z^t] A B` as `[z^t] A + [z^t] B`. -/
theorem gradK_coeff_mul_low (m : ℕ+) {A B : Polynomial LamK}
    (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1) {t : ℕ} (ht : 0 < t)
    (hA : ∀ a < t, gradK m (A.coeff a) = 0) (hB : ∀ b < t, gradK m (B.coeff b) = 0) :
    gradK m ((A * B).coeff t) = gradK m (A.coeff t) + gradK m (B.coeff t) := by
  rw [Polynomial.coeff_mul, map_sum]
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (0, t), Finset.sum_eq_single (t, 0)]
  · rw [hA0, hB0, one_mul, one_mul, add_comm]
  · intro x hx hne
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hA x.1 (by
      by_contra h'
      exact hne (Prod.ext (by simp only; omega) (by simp only; omega))), mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h
  · intro x hx hne
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hB x.2 (by
      by_contra h'
      exact hne (Prod.ext (by simp only; omega) (by simp only; omega))), mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h

/-- **Both square cuts from a low cap product**, for lists.  Let `I`, `C` be strictly decreasing
with `0 < C_i ≤ I_i < N`.  If every coefficient `[z^t] R L`, `t ≤ c`, is fixed by `∂_{h_m}` for
every `m > c`, the rows `I_i ≤ c` are the columns `C_i ≤ c`, and the rows `I_i ≥ N - c` are the
columns `C_i ≥ N - c`. -/
theorem cap_low_cuts_lists {n : ℕ} {I C : Fin n → ℤ} (hI : StrictAnti I) (hC : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j) {N : ℤ} (hN : ∀ i, I i < N) {c : ℤ}
    (hlow : ∀ m : ℕ+, c < (m : ℕ) → ∀ t : ℕ, (t : ℤ) ≤ c →
      gradK m ((srcR I C * srcL I C N).coeff t) = 0) :
    (∀ i, I i ≤ c ↔ C i ≤ c) ∧ (∀ i, N - c ≤ I i ↔ N - c ≤ C i) := by
  classical
  set I' : Fin n → ℤ := fun i => N - C (Fin.rev i) with hI'
  set C' : Fin n → ℤ := fun j => N - I (Fin.rev j) with hC'
  have hIa : StrictAnti I' := fun a b h => by
    have := hC (Fin.rev_lt_rev.mpr h); simp only [hI']; omega
  have hCa : StrictAnti C' := fun a b h => by
    have := hI (Fin.rev_lt_rev.mpr h); simp only [hC']; omega
  have hle' : ∀ i, C' i ≤ I' i := fun i => by
    have := hle (Fin.rev i); simp only [hI', hC']; omega
  have hpos' : ∀ j, 0 < C' j := fun j => by
    have := hN (Fin.rev j); simp only [hC']; omega
  rw [srcL_eq_srcR_rev] at hlow
  let Str : (Fin n → ℤ) → (Fin n → ℤ) → ℤ → ℤ → Prop := fun J D m t =>
    ∃ s e, IsBlock J D s e ∧ J s = m ∧ D e = t ∧ t ≤ c ∧ c < m
  have hno : ∀ m t, ¬ (Str I C m t ∨ Str I' C' m t) := by
    intro m0 t0 h0
    have hbdd : ∃ b : ℤ, ∀ z : ℤ, (∃ t, Str I C z t ∨ Str I' C' z t) → z ≤ b := by
      refine ⟨N, ?_⟩
      rintro z ⟨t, ⟨s, e, -, hs, -⟩ | ⟨s, e, -, hs, -⟩⟩
      · have := hN s; omega
      · have := hpos (Fin.rev s); simp only [hI'] at hs; omega
    obtain ⟨m, ⟨t1, hm1⟩, hmax⟩ := Int.exists_greatest_of_bdd hbdd ⟨m0, t0, h0⟩
    have hbdd' : ∃ b : ℤ, ∀ z : ℤ, (Str I C m z ∨ Str I' C' m z) → b ≤ z := by
      refine ⟨0, ?_⟩
      rintro z (⟨s, e, -, -, he, -⟩ | ⟨s, e, -, -, he, -⟩)
      · have := hpos e; omega
      · have := hpos' e; omega
    obtain ⟨t, ht1, htmin⟩ := Int.exists_least_of_bdd hbdd' ⟨t1, hm1⟩
    have hct : c < m ∧ t ≤ c ∧ 0 < t := by
      rcases ht1 with ⟨s, e, -, -, he, h1, h2⟩ | ⟨s, e, -, -, he, h1, h2⟩
      · have := hpos e; omega
      · have := hpos' e; omega
    obtain ⟨hcm, htc, ht0⟩ := hct
    set mP : ℕ+ := ⟨m.toNat, by omega⟩ with hmPdef
    have hmP : (((mP : ℕ+) : ℕ) : ℤ) = m := by simp only [hmPdef, PNat.mk_coe]; omega
    set dP : ℕ+ := ⟨(m - t).toNat, by omega⟩ with hdPdef
    have hdP : (((dP : ℕ+) : ℕ) : ℤ) = ((mP : ℕ) : ℤ) - t := by
      simp only [hdPdef, PNat.mk_coe]; omega
    have hcm' : c < ((mP : ℕ) : ℤ) := by omega
    have hmaxR : ∀ s e, IsBlock I C s e → C e ≤ c → c < I s → I s ≤ ((mP : ℕ) : ℤ) :=
      fun s e hb h1 h2 => by rw [hmP]; exact hmax _ ⟨C e, Or.inl ⟨s, e, hb, rfl, rfl, h1, h2⟩⟩
    have hminR : ∀ s e, IsBlock I C s e → C e ≤ c → I s = ((mP : ℕ) : ℤ) → t ≤ C e :=
      fun s e hb h1 h2 => htmin _ (Or.inl ⟨s, e, hb, by rw [h2, hmP], rfl, h1, hcm⟩)
    have hmaxL : ∀ s e, IsBlock I' C' s e → C' e ≤ c → c < I' s → I' s ≤ ((mP : ℕ) : ℤ) :=
      fun s e hb h1 h2 => by rw [hmP]; exact hmax _ ⟨C' e, Or.inr ⟨s, e, hb, rfl, rfl, h1, h2⟩⟩
    have hminL : ∀ s e, IsBlock I' C' s e → C' e ≤ c → I' s = ((mP : ℕ) : ℤ) → t ≤ C' e :=
      fun s e hb h1 h2 => htmin _ (Or.inr ⟨s, e, hb, by rw [h2, hmP], rfl, h1, hcm⟩)
    have hQR := side_low hI hC hle hpos hmaxR hminR hcm' htc
    have hQL := side_low hIa hCa hle' hpos' hmaxL hminL hcm' htc
    obtain ⟨hNR, hSR⟩ := side_move hI hC hle hpos hmaxR hminR hcm' htc ht0
    obtain ⟨hNL, hSL⟩ := side_move hIa hCa hle' hpos' hmaxL hminL hcm' htc ht0
    have hprod := gradK_coeff_mul_low mP (srcR_coeff_zero hpos)
      (srcR_coeff_zero hpos') (t := t.toNat) (by omega) (fun a ha => hQR a (by omega))
      (fun b hb => hQL b (by omega))
    have h0' := hlow mP hcm' t.toNat (by omega)
    rw [hprod] at h0'
    set yR := gradK mP ((srcR I C).coeff t.toNat) with hyR
    set yL := gradK mP ((srcR I' C').coeff t.toNat) with hyL
    have hLR : yL = -yR := by linear_combination h0'
    have two : (2 : LamK) ≠ 0 := two_ne_zero
    have hR0 : yR ≠ 0 := by
      rcases ht1 with ⟨s, e, hb, hs, he, -⟩ | ⟨s, e, hb, hs, he, -⟩
      · exact hSR ⟨s, e, hb, by rw [hs, hmP], he⟩
      · have hL0 : yL ≠ 0 := hSL ⟨s, e, hb, by rw [hs, hmP], he⟩
        intro h; apply hL0; rw [hLR, h, neg_zero]
    have hL0 : yL ≠ 0 := by rw [hLR]; exact neg_ne_zero.mpr hR0
    have e1 := hNR hR0 dP hdP
    have e2 := hNL hL0 dP hdP
    rw [hLR, map_neg, e1] at e2
    have h2 : (2 : LamK) * yR ^ 2 = 0 := by linear_combination -e2
    rcases mul_eq_zero.mp h2 with h | h
    · exact two h
    · exact hR0 (pow_eq_zero_iff (by norm_num) |>.mp h)
  have cutR := lower_cut_of_no_straddle hI hC hle (c := c) fun s e hb hce => by
    by_contra h
    exact hno (I s) (C e) (Or.inl ⟨s, e, hb, rfl, rfl, hce, not_le.mp h⟩)
  have cutL := lower_cut_of_no_straddle hIa hCa hle' (c := c) fun s e hb hce => by
    by_contra h
    exact hno (I' s) (C' e) (Or.inr ⟨s, e, hb, rfl, rfl, hce, not_le.mp h⟩)
  refine ⟨cutR, fun i => ?_⟩
  have := cutL (Fin.rev i)
  simp only [hI', hC', Fin.rev_rev] at this
  constructor
  · intro h; by_contra h'; have := this.2 (by omega); omega
  · intro h; by_contra h'; have := this.1 (by omega); omega

/-- **A square cut is a label height one**, the converse of `cut_of_height_one`. -/
theorem height_one_of_cut {n : ℕ} (P : Profile n) {c : ℤ} (h0 : 0 ≤ c) (hc : c < P.xi 0)
    (hcut : ∀ i : Fin n, P.xi i.succ ≤ c ↔ P.zeta i.castSucc ≤ c) :
    height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) c = 1 := by
  classical
  unfold height
  rw [card_image_filter_le P.zeta_strictAnti, card_image_filter_le P.xi_strictAnti,
    card_filter_castSucc_last, card_filter_zero_succ, P.zeta_last, if_pos h0,
    if_neg (not_le.mpr hc)]
  have : (Finset.univ.filter fun i : Fin n => P.xi i.succ ≤ c) =
      Finset.univ.filter fun i : Fin n => P.zeta i.castSucc ≤ c :=
    Finset.filter_congr fun i _ => hcut i
  rw [this]
  ring

/-- **`CapLowCuts`** (`lem:conormal-caps`, the residue paragraph).  A profile whose endpoint
coframe product is low up to `z^c` has label height one at `c` and at `ξ_0 - 1 - c`. -/
theorem cap_low_cuts : CapLowCuts := by
  intro n P c h0 hc hlow
  have hpos : ∀ j : Fin n, 0 < (P.zeta ∘ Fin.castSucc) j := fun j => by
    have := P.zeta_strictAnti (Fin.castSucc_lt_last j)
    rw [P.zeta_last] at this
    exact this
  have hCa : StrictAnti (P.zeta ∘ Fin.castSucc) := fun a b h =>
    P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h)
  have hIa : StrictAnti (P.xi ∘ Fin.succ) := fun a b h =>
    P.xi_strictAnti (Fin.succ_lt_succ_iff.2 h)
  have hN : ∀ i, (P.xi ∘ Fin.succ) i < P.xi 0 := fun i => P.xi_strictAnti (Fin.succ_pos i)
  obtain ⟨h1, h2⟩ := cap_low_cuts_lists hIa hCa (fun i => P.zeta_le_xi_succ i) hpos hN hlow
  refine ⟨height_one_of_cut P h0 (by omega) h1, height_one_of_cut P (by omega) (by omega)
    fun i => ?_⟩
  have := h2 i
  simp only [Function.comp_apply] at this
  constructor
  · intro h; by_contra h'; have := this.2 (by omega); omega
  · intro h; by_contra h'; have := this.1 (by omega); omega

/-- **`H_F(q - 1) = 1` and `H_F(N_F - q) = 1`**, unconditionally.  For a legal mark `η` of period
`q ≥ 2`, every connected `F` with `s_F = s_{C ∘_η U}`, `span C ≥ 2`, has singleton cuts at
`q - 1` and `N_F - q`.  Legality is used: the row-probe low-degree claim behind
`whole_parent_cap_low` fails for non-legal overlap marks. -/
theorem whole_parent_cuts' {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) {C : Diagram}
    (hC : IsConnectedSkew C) (hC2 : 2 ≤ span C) {F : Diagram} (hF : IsConnectedSkew F)
    (hFs : cellSchur F = cellSchur (η.compose C)) :
    height (Finset.univ.image (cellProfile F).2.xi) (Finset.univ.image (cellProfile F).2.zeta)
        (η.period - 1) = 1 ∧
      height (Finset.univ.image (cellProfile F).2.xi) (Finset.univ.image (cellProfile F).2.zeta)
        ((cellProfile F).2.xi 0 - η.period) = 1 :=
  whole_parent_cuts cap_low_cuts hη hq hC hC2 hF hFs

end SkewRibbonPeriod
