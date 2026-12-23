/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairProd.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2HeadSeries
import SkewRestorationClock.Compensation.Comp2HeadSupport

/-!
# The intrinsic product of a spanning head is the gradient of its root

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "The products of the two series agree, being the same intrinsic product
divided by the common exterior product", with `lem:paired`: \(\partial_{h_i}\chi_B=[z^{m-i}]G\).

For a window head with flags `rows`, `cols` (anchor seats `w` and `0` last), a lower Toeplitz
matrix `H` of letters `a` and the inverse `B` of its proper block, the root of the bordered Schur
scalar is `liveSchurRoot a rows cols B = v · B b` (`v` the anchor row, `b` the anchor column).  Let
`e` be the creation column and `f` the terminal row, placed at the flag seats.  Then for a
derivation `D` with `D a_j = [j = j₀]`, `0 < j₀ < w`,
`D (liveSchurRoot a rows cols B) = - ∑_{t - s = j₀} f_t e_s`
(`deriv_root_eq_sum`).  The right side is the coefficient of `z^{w - j₀}` in the product of the two
residue series, so equal roots give equal products modulo `z^{w+1}`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries Matrix

section Algebra

variable {F : Type*} [Field F]

/-- Leibniz rule for the entrywise derivative of a matrix product. -/
theorem map_mul_der (D : Derivation ℤ F F) {m n p : Type*} [Fintype n]
    (X : Matrix m n F) (Y : Matrix n p F) :
    (X * Y).map D = X.map D * Y + X * Y.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The derivative of an inverse. -/
theorem map_inv_der (D : Derivation ℤ F F) {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n F) (hAB : A * B = 1) :
    B.map D = -(B * A.map D * B) := by
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  have h1 : (B * A).map D = 0 := by
    rw [hBA]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [map_mul_der] at h1
  have h2 : B.map D = B.map D * (A * B) := by rw [hAB, Matrix.mul_one]
  rw [h2, ← Matrix.mul_assoc]
  have h3 : B.map D * A = -(B * A.map D) := eq_neg_of_add_eq_zero_left h1
  rw [h3, Matrix.neg_mul]

/-- The derivative of a matrix-vector product. -/
theorem map_mulVec_der (D : Derivation ℤ F F) {m n : Type*} [Fintype n]
    (X : Matrix m n F) (b : n → F) :
    (fun i => D ((X *ᵥ b) i)) = X.map D *ᵥ b + X *ᵥ (fun j => D (b j)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.map_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The derivative of a dot product. -/
theorem dot_der (D : Derivation ℤ F F) {n : Type*} [Fintype n] (u v : n → F) :
    D (u ⬝ᵥ v) = (fun i => D (u i)) ⬝ᵥ v + u ⬝ᵥ (fun i => D (v i)) := by
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The derivative of an entry of the lower Toeplitz matrix. -/
theorem der_toeplitz (D : Derivation ℤ F F) (a : ℕ → F) (j0 : ℕ) (hj0 : 0 < j0)
    (hD : ∀ j, D (a j) = if j = j0 then 1 else 0) {n : ℕ} (u v : Fin n) :
    D (Shields.toeplitzLower a n u v) = if (u : ℕ) = (v : ℕ) + j0 then 1 else 0 := by
  rw [Shields.toeplitzLower_apply]
  by_cases h : (v : ℕ) ≤ u
  · rw [if_pos h, hD]
    by_cases h' : (u : ℕ) - v = j0
    · rw [if_pos h', if_pos (by omega)]
    · rw [if_neg h', if_neg (by omega)]
  · rw [if_neg h, Derivation.map_zero, if_neg (by omega)]

end Algebra

section Head

variable {F : Type*} [Field F] {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- The sum over the flag seats of the product of the terminal row and the creation column, as a
double sum over the seats of the two flags. -/
theorem sum_placed (rows cols : (I ⊕ Unit) ↪ Fin (w + 1)) (B : Matrix I I F) (b v : I → F)
    (j0 : ℕ) :
    ∑ t : Fin (w + 1), ∑ s : Fin (w + 1), (if (t : ℕ) = (s : ℕ) + j0 then
        placedAnchorInput rows B v t * placedAnchorOutput cols B b s else 0) =
      ∑ i : I ⊕ Unit, ∑ l : I ⊕ Unit, anchorInput B v i * anchorOutput B b l *
        (if (rows i : ℕ) = (cols l : ℕ) + j0 then 1 else 0) := by
  classical
  have step1 : ∀ t s : Fin (w + 1), (if (t : ℕ) = (s : ℕ) + j0 then
        placedAnchorInput rows B v t * placedAnchorOutput cols B b s else 0) =
      ∑ i : I ⊕ Unit, ∑ l : I ⊕ Unit, if (t : ℕ) = (s : ℕ) + j0 then
        (anchorInput B v i * (if rows i = t then 1 else 0)) *
          (if cols l = s then anchorOutput B b l else 0) else 0 := by
    intro t s
    rw [placedAnchorInput_apply, placedAnchorOutput_apply, Finset.sum_mul_sum]
    split_ifs with h
    · rfl
    · simp
  have step2 : ∀ i l : I ⊕ Unit, ∑ t : Fin (w + 1), ∑ s : Fin (w + 1), (if (t : ℕ) = (s : ℕ) + j0
        then (anchorInput B v i * (if rows i = t then 1 else 0)) *
          (if cols l = s then anchorOutput B b l else 0) else 0) =
      anchorInput B v i * anchorOutput B b l * (if (rows i : ℕ) = (cols l : ℕ) + j0 then 1 else 0) := by
    intro i l
    rw [Finset.sum_eq_single (rows i)]
    · rw [Finset.sum_eq_single (cols l)]
      · by_cases h : (rows i : ℕ) = (cols l : ℕ) + j0
        · simp [h]
        · simp [h]
      · intro s _ hs
        have : ¬ cols l = s := fun h => hs h.symm
        simp [this]
      · simp
    · intro t _ ht
      have : ¬ rows i = t := fun h => ht h.symm
      simp [this]
    · simp
  calc _ = ∑ t : Fin (w + 1), ∑ s : Fin (w + 1), ∑ i : I ⊕ Unit, ∑ l : I ⊕ Unit,
        (if (t : ℕ) = (s : ℕ) + j0 then
        (anchorInput B v i * (if rows i = t then 1 else 0)) *
          (if cols l = s then anchorOutput B b l else 0) else 0) := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => step1 t s
    _ = ∑ t : Fin (w + 1), ∑ i : I ⊕ Unit, ∑ l : I ⊕ Unit, ∑ s : Fin (w + 1),
        (if (t : ℕ) = (s : ℕ) + j0 then
        (anchorInput B v i * (if rows i = t then 1 else 0)) *
          (if cols l = s then anchorOutput B b l else 0) else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ i : I ⊕ Unit, ∑ l : I ⊕ Unit, ∑ t : Fin (w + 1), ∑ s : Fin (w + 1),
        (if (t : ℕ) = (s : ℕ) + j0 then
        (anchorInput B v i * (if rows i = t then 1 else 0)) *
          (if cols l = s then anchorOutput B b l else 0) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => step2 i l

/-- **The gradient of the root of a spanning head.**  For a derivation `D` with `D a_j = [j = j₀]`,
`0 < j₀ < w`, the derivative of the root of the bordered Schur scalar is minus the sum of the
products of the terminal row and the creation column over the pairs of seats at distance `j₀`. -/
theorem deriv_root_eq_sum (D : Derivation ℤ F F) (a : ℕ → F) (j0 : ℕ) (hj0 : 0 < j0)
    (hjw : j0 < w) (hD : ∀ j, D (a j) = if j = j0 then 1 else 0)
    (rows cols : (I ⊕ Unit) ↪ Fin (w + 1)) (hr : rows (Sum.inr ()) = Fin.last w)
    (hc : cols (Sum.inr ()) = 0) (B : Matrix I I F)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1) :
    D (liveSchurRoot a rows cols B) =
      -∑ t : Fin (w + 1), ∑ s : Fin (w + 1), (if (t : ℕ) = (s : ℕ) + j0 then
        placedAnchorInput rows B
            (fun j => Shields.toeplitzLower a (w + 1) (rows (Sum.inr ())) (cols (Sum.inl j))) t *
          placedAnchorOutput cols B
            (fun i => Shields.toeplitzLower a (w + 1) (rows (Sum.inl i)) (cols (Sum.inr ()))) s
        else 0) := by
  classical
  rw [sum_placed]
  set Hm := Shields.toeplitzLower a (w + 1) with hHm
  set A := Hm.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) with hA
  set bv : I → F := fun i => Hm (rows (Sum.inl i)) (cols (Sum.inr ())) with hbv
  set vv : I → F := fun j => Hm (rows (Sum.inr ())) (cols (Sum.inl j)) with hvv
  have hα : liveSchurRoot a rows cols B = vv ⬝ᵥ (B *ᵥ bv) := rfl
  have hDH := fun u v : Fin (w + 1) => der_toeplitz D a j0 hj0 hD u v
  have hDv : (fun j => D (vv j)) = fun j => if (w : ℕ) = (cols (Sum.inl j) : ℕ) + j0 then 1 else 0 := by
    funext j
    simp only [hvv, hHm]
    rw [hDH, hr, Fin.val_last]
  have hDb : (fun i => D (bv i)) = fun i => if (rows (Sum.inl i) : ℕ) = j0 then 1 else 0 := by
    funext i
    simp only [hbv, hHm]
    rw [hDH, hc]
    simp
  have hDA : A.map D = Matrix.of fun i l =>
      if (rows (Sum.inl i) : ℕ) = (cols (Sum.inl l) : ℕ) + j0 then 1 else 0 := by
    ext i l
    simp only [hA, hHm, Matrix.map_apply, Matrix.submatrix_apply, Function.comp, Matrix.of_apply]
    rw [hDH]
  have hD1 : D (vv ⬝ᵥ (B *ᵥ bv)) =
      (fun j => D (vv j)) ⬝ᵥ (B *ᵥ bv) - (vv ᵥ* B) ⬝ᵥ (A.map D *ᵥ (B *ᵥ bv)) +
        (vv ᵥ* B) ⬝ᵥ (fun i => D (bv i)) := by
    have e1 : vv ⬝ᵥ ((B * A.map D * B) *ᵥ bv) = (vv ᵥ* B) ⬝ᵥ (A.map D *ᵥ (B *ᵥ bv)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
    have e2 : vv ⬝ᵥ (B *ᵥ (fun j => D (bv j))) = (vv ᵥ* B) ⬝ᵥ (fun i => D (bv i)) := by
      rw [dotProduct_mulVec]
    rw [dot_der, map_mulVec_der, map_inv_der D A B hAB, dotProduct_add, Matrix.neg_mulVec,
      dotProduct_neg, e1, e2]
    ring
  rw [hα, hD1, hDv, hDb, hDA]
  have hrn : (rows (Sum.inr ()) : ℕ) = w := by rw [hr, Fin.val_last]
  have hcn : (cols (Sum.inr ()) : ℕ) = 0 := by rw [hc]; rfl
  have hne : ¬ (w = j0) := by omega
  have ao : ∀ l, anchorOutput B bv l = Sum.elim (fun i => -(B *ᵥ bv) i) (fun _ => 1) l := by
    intro l; cases l <;> rfl
  have ai : ∀ i, anchorInput B vv i = Sum.elim (fun j => -(vv ᵥ* B) j) (fun _ => 1) i := by
    intro i; cases i <;> rfl
  simp only [ao, ai]
  generalize hx : vv ᵥ* B = x
  generalize hy : B *ᵥ bv = y
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hrn, hcn, zero_add, dotProduct,
    Matrix.mulVec, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, hne, if_false,
    mul_zero, add_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_mul_neg, mul_one, one_mul,
    mul_neg, neg_mul, Finset.mul_sum]
  have hcomm : ∀ (i l : I), x i * ((if (rows (Sum.inl i) : ℕ) = (cols (Sum.inl l) : ℕ) + j0
      then (1 : F) else 0) * y l) =
      x i * y l * (if (rows (Sum.inl i) : ℕ) = (cols (Sum.inl l) : ℕ) + j0 then 1 else 0) :=
    fun i l => by ring
  simp only [hcomm]
  have hc2 : ∀ a : I, y a * (if w = (cols (Sum.inl a) : ℕ) + j0 then (1 : F) else 0) =
      (if w = (cols (Sum.inl a) : ℕ) + j0 then 1 else 0) * y a := fun a => mul_comm _ _
  simp only [hc2]
  ring

end Head

section Series

variable {L : Type*} [Field L] {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem map_windowSeries {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) {w : ℕ}
    (f : Fin (w + 1) → R) :
    PowerSeries.map ρ (windowSeries f) = windowSeries (fun i => ρ (f i)) := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [windowSeries, PowerSeries.coeff_mk]
  split_ifs <;> simp

theorem anchorOutput_map {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (B : Matrix I I R)
    (b : I → R) (l : I ⊕ Unit) :
    ρ (anchorOutput B b l) = anchorOutput (B.map ρ) (fun i => ρ (b i)) l := by
  cases l with
  | inl i =>
    simp [anchorOutput, Matrix.mulVec, dotProduct, map_sum]
  | inr u => simp [anchorOutput]

theorem anchorInput_map {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (B : Matrix I I R)
    (v : I → R) (l : I ⊕ Unit) :
    ρ (anchorInput B v l) = anchorInput (B.map ρ) (fun i => ρ (v i)) l := by
  cases l with
  | inl i =>
    simp [anchorInput, Matrix.vecMul, dotProduct, map_sum]
  | inr u => simp [anchorInput]

theorem placedAnchorOutput_map {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    (cols : (I ⊕ Unit) ↪ Fin (w + 1)) (B : Matrix I I R) (b : I → R) (k : Fin (w + 1)) :
    ρ (placedAnchorOutput cols B b k) =
      placedAnchorOutput cols (B.map ρ) (fun i => ρ (b i)) k := by
  rw [placedAnchorOutput_apply, placedAnchorOutput_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact anchorOutput_map ρ B b j
  · simp

theorem placedAnchorInput_map {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    (rows : (I ⊕ Unit) ↪ Fin (w + 1)) (B : Matrix I I R) (v : I → R) (k : Fin (w + 1)) :
    ρ (placedAnchorInput rows B v k) =
      placedAnchorInput rows (B.map ρ) (fun i => ρ (v i)) k := by
  rw [placedAnchorInput_apply, placedAnchorInput_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, anchorInput_map]
  split_ifs <;> simp

end Series

section Rho

open Polynomial

variable {L : Type*} [Field L] {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem affineHeadRaw_entry (a : ℕ → L) (r c : Fin (w + 1)) (h : (r : ℕ) - (c : ℕ) ≠ w) :
    (affineHeadRaw w a) r c = Polynomial.C (Shields.toeplitzLower a (w + 1) r c) := by
  simp only [affineHeadRaw, Shields.toeplitzLower_apply]
  by_cases hc : (c : ℕ) ≤ r
  · rw [if_pos hc, if_pos hc, if_neg h]
  · rw [if_neg hc, if_neg hc, Polynomial.C_0]

theorem map_headCreation (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0) (B : Matrix I I L)
    (α : L) :
    PowerSeries.map (evalRingHom α) (headCreation a rows cols B) =
      windowSeries (placedAnchorOutput cols B
        (fun i => Shields.toeplitzLower a (w + 1) (rows (Sum.inl i)) (cols (Sum.inr ())))) := by
  unfold headCreation
  rw [map_windowSeries]
  congr 1
  funext k
  rw [placedAnchorOutput_map]
  have hB : (B.map (Polynomial.C : L →+* L[X])).map (evalRingHom α) = B := by
    ext i j; simp
  rw [hB]
  congr 1
  funext i
  have hne : (rows (Sum.inl i) : ℕ) ≠ w := by
    intro h
    have : rows (Sum.inl i) = rows (Sum.inr ()) := by rw [hr]; exact Fin.ext (by simpa using h)
    exact Sum.inl_ne_inr (rows.injective this)
  rw [affineHeadRaw_entry a _ _ (by rw [hc]; simpa using hne)]
  simp

theorem map_headTerminal (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0) (B : Matrix I I L)
    (α : L) :
    PowerSeries.map (evalRingHom α) (headTerminal a rows cols B) =
      windowSeries (fun j : Fin (w + 1) => placedAnchorInput rows B
        (fun i => Shields.toeplitzLower a (w + 1) (rows (Sum.inr ())) (cols (Sum.inl i))) j.rev) := by
  unfold headTerminal
  rw [map_windowSeries]
  congr 1
  funext k
  rw [placedAnchorInput_map]
  have hB : (B.map (Polynomial.C : L →+* L[X])).map (evalRingHom α) = B := by
    ext i j; simp
  rw [hB]
  congr 1
  funext i
  have hne : (cols (Sum.inl i) : ℕ) ≠ 0 := by
    intro h
    have : cols (Sum.inl i) = cols (Sum.inr ()) := by rw [hc]; exact Fin.ext h
    exact Sum.inl_ne_inr (cols.injective this)
  rw [affineHeadRaw_entry a _ _ (by rw [hr, Fin.val_last]; have := (cols (Sum.inl i)).2; omega)]
  simp

end Rho

section Coeff

variable {L : Type*} [Field L] {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- **The coefficient `z^{w - j₀}` of the product of the two residue series** is the sum over the
pairs of flag seats at distance `j₀`. -/
theorem coeff_head_prod (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0) (B : Matrix I I L)
    (α : L) (j0 : ℕ) (hjw : j0 < w) :
    PowerSeries.coeff (w - j0)
        (PowerSeries.map (evalRingHom α) (headCreation a rows cols B) *
          PowerSeries.map (evalRingHom α) (headTerminal a rows cols B)) =
      ∑ t : Fin (w + 1), ∑ s : Fin (w + 1), (if (t : ℕ) = (s : ℕ) + j0 then
        placedAnchorInput rows B
            (fun j => Shields.toeplitzLower a (w + 1) (rows (Sum.inr ())) (cols (Sum.inl j))) t *
          placedAnchorOutput cols B
            (fun i => Shields.toeplitzLower a (w + 1) (rows (Sum.inl i)) (cols (Sum.inr ()))) s
        else 0) := by
  classical
  rw [map_headCreation a rows cols hr hc B α, map_headTerminal a rows cols hr hc B α]
  set e := placedAnchorOutput cols B
    (fun i => Shields.toeplitzLower a (w + 1) (rows (Sum.inl i)) (cols (Sum.inr ()))) with he
  set f := placedAnchorInput rows B
    (fun j => Shields.toeplitzLower a (w + 1) (rows (Sum.inr ())) (cols (Sum.inl j))) with hf
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- extend `e` and `f` by zero to `ℕ`
  let eN : ℕ → L := fun n => if h : n < w + 1 then e ⟨n, h⟩ else 0
  let fN : ℕ → L := fun n => if h : n < w + 1 then f ⟨n, h⟩ else 0
  have hR : ∀ s : Fin (w + 1), (∑ t : Fin (w + 1), if (t : ℕ) = (s : ℕ) + j0 then f t * e s else 0) =
      if (s : ℕ) + j0 < w + 1 then fN ((s : ℕ) + j0) * eN s else 0 := by
    intro s
    by_cases h : (s : ℕ) + j0 < w + 1
    · rw [if_pos h, Finset.sum_eq_single (⟨(s : ℕ) + j0, h⟩ : Fin (w + 1))]
      · have e1 : fN ((s : ℕ) + j0) = f ⟨(s : ℕ) + j0, h⟩ := by
          simp only [fN]; rw [dif_pos h]
        have e2 : eN s = e s := by simp only [eN]; rw [dif_pos s.2]
        rw [e1, e2, if_pos rfl]
      · intro t _ ht
        have : (t : ℕ) ≠ (s : ℕ) + j0 := fun h' => ht (Fin.ext h')
        simp [this]
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun t _ => ?_
      have : (t : ℕ) ≠ (s : ℕ) + j0 := by have := t.2; omega
      simp [this]
  rw [Finset.sum_comm]
  simp only [hR]
  have hsum : (∑ s : Fin (w + 1), if (s : ℕ) + j0 < w + 1 then fN ((s : ℕ) + j0) * eN s else 0) =
      ∑ n ∈ Finset.range (w + 1), if n + j0 < w + 1 then fN (n + j0) * eN n else 0 :=
    Fin.sum_univ_eq_sum_range (fun n => if n + j0 < w + 1 then fN (n + j0) * eN n else 0) (w + 1)
  rw [hsum]
  have hsub : ∑ n ∈ Finset.range (w - j0 + 1), (if n + j0 < w + 1 then fN (n + j0) * eN n else 0) =
      ∑ n ∈ Finset.range (w + 1), if n + j0 < w + 1 then fN (n + j0) * eN n else 0 := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
    intro n hn hn'
    have : ¬ n + j0 < w + 1 := by
      simp only [Finset.mem_range] at hn'; omega
    simp [this]
  rw [← hsub]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_range] at hn
  have h1 : n + j0 < w + 1 := by omega
  rw [if_pos h1]
  have hE : PowerSeries.coeff n (windowSeries e) = eN n := by
    simp only [windowSeries, PowerSeries.coeff_mk, eN]
  have hT : PowerSeries.coeff (w - j0 - n)
      (windowSeries (fun j : Fin (w + 1) => f j.rev)) = fN (n + j0) := by
    simp only [windowSeries, PowerSeries.coeff_mk, fN]
    rw [dif_pos (by omega), dif_pos h1]
    congr 2
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  rw [hE, hT, mul_comm]

end Coeff

section Transfer

variable {L F : Type*} [Field L] [Field F] {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem toeplitzLower_entry_map (φ : L →+* F) (a : ℕ → L) (n : ℕ) (u v : Fin n) :
    Shields.toeplitzLower (fun j => φ (a j)) n u v = φ (Shields.toeplitzLower a n u v) := by
  by_cases h : (v : ℕ) ≤ u <;> simp [h]

theorem toeplitzLower_map (φ : L →+* F) (a : ℕ → L) (n : ℕ) :
    (Shields.toeplitzLower a n).map φ = Shields.toeplitzLower (fun j => φ (a j)) n := by
  ext i j
  by_cases h : (j : ℕ) ≤ i <;> simp [h]

/-- **The gradient of the root gives the product coefficient.**  For a ring homomorphism `φ` of
the lower field into a field `F` with a derivation `D` that takes the letters `a_j` to `[j = j₀]`,
`0 < j₀ < w`, the image of the coefficient of `z^{w - j₀}` in the product of the two residue series
of a spanning head is minus the derivative of the image of its root. -/
theorem coeff_head_prod_deriv (φ : L →+* F) (D : Derivation ℤ F F) (a : ℕ → L) (j0 : ℕ)
    (hj0 : 0 < j0) (hjw : j0 < w) (hD : ∀ j, D (φ (a j)) = if j = j0 then 1 else 0)
    (rows cols : (I ⊕ Unit) ↪ Fin (w + 1)) (hr : rows (Sum.inr ()) = Fin.last w)
    (hc : cols (Sum.inr ()) = 0) (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (α : L) :
    φ (PowerSeries.coeff (w - j0)
        (PowerSeries.map (evalRingHom α) (headCreation a rows cols B) *
          PowerSeries.map (evalRingHom α) (headTerminal a rows cols B))) =
      -D (φ (liveSchurRoot a rows cols B)) := by
  classical
  rw [coeff_head_prod a rows cols hr hc B α j0 hjw]
  have hAB' : (Shields.toeplitzLower (fun j => φ (a j)) (w + 1)).submatrix (rows ∘ Sum.inl)
      (cols ∘ Sum.inl) * B.map φ = 1 := by
    have := congrArg (fun M : Matrix I I L => M.map φ) hAB
    simp only [Matrix.map_mul, Matrix.map_one φ (map_zero φ) (map_one φ)] at this
    rw [← toeplitzLower_map]
    exact this
  have key := deriv_root_eq_sum D (fun j => φ (a j)) j0 hj0 hjw hD rows cols hr hc (B.map φ) hAB'
  have hroot : liveSchurRoot (fun j => φ (a j)) rows cols (B.map φ) =
      φ (liveSchurRoot a rows cols B) := by
    simp only [liveSchurRoot, dotProduct, Matrix.mulVec, map_sum, map_mul, Matrix.map_apply,
      toeplitzLower_entry_map]
  rw [hroot] at key
  rw [key, neg_neg, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [map_mul, placedAnchorInput_map, placedAnchorOutput_map]
    simp only [toeplitzLower_entry_map]
  · simp

end Transfer

section Diag

variable {F : Type*} [Field F] {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- The weighted form of `sum_placed`. -/
theorem sum_placed_gen (rows cols : (I ⊕ Unit) ↪ Fin (w + 1)) (B : Matrix I I F) (b v : I → F)
    (W : Fin (w + 1) → Fin (w + 1) → F) :
    ∑ t : Fin (w + 1), ∑ s : Fin (w + 1),
        W t s * (placedAnchorInput rows B v t * placedAnchorOutput cols B b s) =
      ∑ i : I ⊕ Unit, ∑ l : I ⊕ Unit, anchorInput B v i * anchorOutput B b l *
        W (rows i) (cols l) := by
  classical
  have step1 : ∀ t s : Fin (w + 1), W t s * (placedAnchorInput rows B v t *
      placedAnchorOutput cols B b s) = ∑ i : I ⊕ Unit, ∑ l : I ⊕ Unit,
        W t s * ((anchorInput B v i * (if rows i = t then 1 else 0)) *
          (if cols l = s then anchorOutput B b l else 0)) := by
    intro t s
    rw [placedAnchorInput_apply, placedAnchorOutput_apply, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have step2 : ∀ i l : I ⊕ Unit, ∑ t : Fin (w + 1), ∑ s : Fin (w + 1),
      W t s * ((anchorInput B v i * (if rows i = t then 1 else 0)) *
          (if cols l = s then anchorOutput B b l else 0)) =
      anchorInput B v i * anchorOutput B b l * W (rows i) (cols l) := by
    intro i l
    rw [Finset.sum_eq_single (rows i)]
    · rw [Finset.sum_eq_single (cols l)]
      · simp; ring
      · intro s _ hs
        have : ¬ cols l = s := fun h => hs h.symm
        simp [this]
      · simp
    · intro t _ ht
      have : ¬ rows i = t := fun h => ht h.symm
      simp [this]
    · simp
  calc _ = ∑ t : Fin (w + 1), ∑ s : Fin (w + 1), ∑ i : I ⊕ Unit, ∑ l : I ⊕ Unit,
        W t s * ((anchorInput B v i * (if rows i = t then 1 else 0)) *
          (if cols l = s then anchorOutput B b l else 0)) :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => step1 t s
    _ = ∑ t : Fin (w + 1), ∑ i : I ⊕ Unit, ∑ l : I ⊕ Unit, ∑ s : Fin (w + 1),
        W t s * ((anchorInput B v i * (if rows i = t then 1 else 0)) *
          (if cols l = s then anchorOutput B b l else 0)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ i : I ⊕ Unit, ∑ l : I ⊕ Unit, ∑ t : Fin (w + 1), ∑ s : Fin (w + 1),
        W t s * ((anchorInput B v i * (if rows i = t then 1 else 0)) *
          (if cols l = s then anchorOutput B b l else 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => step2 i l

/-- **The homogeneity of the root**: the weighted sum of the seat products with the Toeplitz entries
is the corner entry minus the root. -/
theorem sum_toeplitz_root (a : ℕ → F)
    (rows cols : (I ⊕ Unit) ↪ Fin (w + 1)) (hr : rows (Sum.inr ()) = Fin.last w)
    (hc : cols (Sum.inr ()) = 0) (B : Matrix I I F)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1) :
    ∑ t : Fin (w + 1), ∑ s : Fin (w + 1), (if (s : ℕ) ≤ t then a (t - s) else 0) *
        (placedAnchorInput rows B
            (fun j => Shields.toeplitzLower a (w + 1) (rows (Sum.inr ())) (cols (Sum.inl j))) t *
          placedAnchorOutput cols B
            (fun i => Shields.toeplitzLower a (w + 1) (rows (Sum.inl i)) (cols (Sum.inr ())))
              s) =
      a w - liveSchurRoot a rows cols B := by
  classical
  rw [sum_placed_gen]
  set Hm := Shields.toeplitzLower a (w + 1) with hHm
  set A := Hm.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) with hA
  set bv : I → F := fun i => Hm (rows (Sum.inl i)) (cols (Sum.inr ())) with hbv
  set vv : I → F := fun j => Hm (rows (Sum.inr ())) (cols (Sum.inl j)) with hvv
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  have hrn : (rows (Sum.inr ()) : ℕ) = w := by rw [hr, Fin.val_last]
  have hcn : (cols (Sum.inr ()) : ℕ) = 0 := by rw [hc]; rfl
  have ao : ∀ l, anchorOutput B bv l = Sum.elim (fun i => -(B *ᵥ bv) i) (fun _ => 1) l := by
    intro l; cases l <;> rfl
  have ai : ∀ i, anchorInput B vv i = Sum.elim (fun j => -(vv ᵥ* B) j) (fun _ => 1) i := by
    intro i; cases i <;> rfl
  simp only [ao, ai]
  have hα : liveSchurRoot a rows cols B = vv ⬝ᵥ (B *ᵥ bv) := rfl
  have hxA : (vv ᵥ* B) ⬝ᵥ (A *ᵥ (B *ᵥ bv)) = vv ⬝ᵥ (B *ᵥ bv) := by
    rw [← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBA, Matrix.one_mul]
  have hxb : (vv ᵥ* B) ⬝ᵥ bv = vv ⬝ᵥ (B *ᵥ bv) := by rw [dotProduct_mulVec]
  have hW : ∀ t s : Fin (w + 1), (if (s : ℕ) ≤ t then a (t - s) else 0) = Hm t s := fun t s => by
    simp [hHm]
  have hAe : ∀ i l, Hm (rows (Sum.inl i)) (cols (Sum.inl l)) = A i l := fun i l => rfl
  have hnat : Hm (rows (Sum.inr ())) (cols (Sum.inr ())) = a w := by
    rw [hHm, Shields.toeplitzLower_apply, hr, hc]
    simp
  generalize hx : vv ᵥ* B = x at hxA hxb
  generalize hy : B *ᵥ bv = y at hxA hxb hα ⊢
  simp only [hW, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hAe, hnat]
  simp only [mul_one, one_mul, neg_mul, mul_neg, Finset.sum_neg_distrib, Finset.univ_unique,
    Finset.sum_singleton, neg_neg]
  have hb' : ∀ i, Hm (rows (Sum.inl i)) (cols (Sum.inr default)) = bv i := fun i => rfl
  have hv' : ∀ l, Hm (rows (Sum.inr default)) (cols (Sum.inl l)) = vv l := fun l => rfl
  simp only [hb', hv', Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have e1 : ∑ i, ∑ l, x i * y l * A i l = x ⬝ᵥ (A *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∑ i, x i * bv i = x ⬝ᵥ bv := rfl
  have e3 : ∑ l, y l * vv l = vv ⬝ᵥ y := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [e1, e2, e3, hα]
  rw [hxA, hxb]
  ring

end Diag

section TopCoeff

variable {L : Type*} [Field L] {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- **The top coefficient of the product of the two residue series** is determined by the root and
the other coefficients: the homogeneity of the root. -/
theorem coeff_top_head_prod (hw : 0 < w) (a : ℕ → L) (ha0 : a 0 = 1) (haw : a w = 0)
    (rows cols : (I ⊕ Unit) ↪ Fin (w + 1)) (hr : rows (Sum.inr ()) = Fin.last w)
    (hc : cols (Sum.inr ()) = 0) (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (α : L) :
    PowerSeries.coeff w
        (PowerSeries.map (evalRingHom α) (headCreation a rows cols B) *
          PowerSeries.map (evalRingHom α) (headTerminal a rows cols B)) =
      -liveSchurRoot a rows cols B - ∑ j ∈ Finset.Ico 1 w, a j *
        PowerSeries.coeff (w - j)
          (PowerSeries.map (evalRingHom α) (headCreation a rows cols B) *
            PowerSeries.map (evalRingHom α) (headTerminal a rows cols B)) := by
  classical
  set f := placedAnchorInput rows B
    (fun j => Shields.toeplitzLower a (w + 1) (rows (Sum.inr ())) (cols (Sum.inl j))) with hf
  set e := placedAnchorOutput cols B
    (fun i => Shields.toeplitzLower a (w + 1) (rows (Sum.inl i)) (cols (Sum.inr ()))) with he
  set S : ℕ → L := fun j => ∑ t : Fin (w + 1), ∑ s : Fin (w + 1),
    (if (t : ℕ) = (s : ℕ) + j then f t * e s else 0) with hS
  have hc' : ∀ j, j < w → PowerSeries.coeff (w - j)
      (PowerSeries.map (evalRingHom α) (headCreation a rows cols B) *
        PowerSeries.map (evalRingHom α) (headTerminal a rows cols B)) = S j :=
    fun j hj => coeff_head_prod a rows cols hr hc B α j hj
  have hw' : PowerSeries.coeff w
      (PowerSeries.map (evalRingHom α) (headCreation a rows cols B) *
        PowerSeries.map (evalRingHom α) (headTerminal a rows cols B)) = S 0 := by
    have := coeff_head_prod a rows cols hr hc B α 0 hw
    rw [Nat.sub_zero] at this
    exact this
  have key := sum_toeplitz_root a rows cols hr hc B hAB
  have hsum : ∑ t : Fin (w + 1), ∑ s : Fin (w + 1), (if (s : ℕ) ≤ t then a (t - s) else 0) *
      (f t * e s) = ∑ j ∈ Finset.range (w + 1), a j * S j := by
    have hswap : ∑ j ∈ Finset.range (w + 1), a j * S j =
        ∑ t : Fin (w + 1), ∑ s : Fin (w + 1), ∑ j ∈ Finset.range (w + 1),
          a j * (if (t : ℕ) = (s : ℕ) + j then f t * e s else 0) := by
      simp only [hS, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : (s : ℕ) ≤ t
    · rw [if_pos h, Finset.sum_eq_single ((t : ℕ) - s)]
      · rw [if_pos (by omega)]
      · intro j _ hj
        rw [if_neg (by omega), mul_zero]
      · intro hn
        exfalso; apply hn
        have := t.2
        simp only [Finset.mem_range]; omega
    · rw [if_neg h, zero_mul]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [if_neg (by omega), mul_zero]
  rw [hsum, Finset.sum_range_succ, haw, zero_mul, add_zero, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hw, ha0, one_mul] at key
  rw [hw']
  have : ∑ j ∈ Finset.Ico 1 w, a j * PowerSeries.coeff (w - j)
      (PowerSeries.map (evalRingHom α) (headCreation a rows cols B) *
        PowerSeries.map (evalRingHom α) (headTerminal a rows cols B)) =
      ∑ j ∈ Finset.Ico 1 w, a j * S j :=
    Finset.sum_congr rfl fun j hj => by rw [hc' j (Finset.mem_Ico.mp hj).2]
  rw [this]
  simp only [zero_add] at key
  linear_combination key

end TopCoeff

end SkewRestorationClock.Compensation
