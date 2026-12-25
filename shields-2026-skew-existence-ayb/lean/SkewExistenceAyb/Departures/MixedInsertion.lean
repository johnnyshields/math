/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.Vacancy

/-!
# The mixed insertion at two complementary vacancies

One direction of `eq:complementary-test` (`lem:complementary-sites`): if the installations of
`Y_+ + j` and `Y_+ + (N - j)` on a symmetric pure word have the same skew Schur function, then
`Q[j] (Qy)[N - j] = Q[N - j] (Qy)[j]`.

**Differs from the paper's route.**  The paper takes the coefficient of degree two of the
determinant with the top letter at the pure value, after `eq:mixed-insertion`.  Here the
installation determinant is compared with itself after the substitution `h_N ↦ h_N + 1`, which
changes the Schur complement on the neutral positions by a matrix of rank one; the matrix
determinant lemma and the first two orders in the scale of the letters give the same identity.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing
open PowerSeries (coeff)

/-! ### The pencil of a block matrix -/

section Block

variable {R R' : Type*} [CommRing R] [CommRing R'] {n m : Type*} [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]

/-- The matrix `[[A, B], [X F C, 1 + X F D]]` with `F` the diagonal of `f`. -/
noncomputable def blockPencil (A : Matrix n n R) (B : Matrix n m R) (C : Matrix m n R)
    (D : Matrix m m R) (f : m → R) : Matrix (n ⊕ m) (n ⊕ m) (PowerSeries R) :=
  fromBlocks (A.map PowerSeries.C) (B.map PowerSeries.C)
    ((PowerSeries.X : PowerSeries R) • (diagonal f * C).map PowerSeries.C)
    (1 + (PowerSeries.X : PowerSeries R) • (diagonal f * D).map PowerSeries.C)

theorem map_blockPencil (φ : R →+* R') (A : Matrix n n R) (B : Matrix n m R) (C : Matrix m n R)
    (D : Matrix m m R) (f : m → R) :
    PowerSeries.map φ (blockPencil A B C D f).det
      = (blockPencil (A.map φ) (B.map φ) (C.map φ) (D.map φ) fun i => φ (f i)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i k : 1
  rcases i with i | i <;> rcases k with k | k <;>
    simp [blockPencil, diagonal_mul, Matrix.one_apply, apply_ite (PowerSeries.map φ)]

/-- The pencil with an invertible corner is its Schur complement. -/
theorem det_blockPencil {K : Type*} [Field K] (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix m n K) (D : Matrix m m K) (f : m → K) (hA : A.det ≠ 0) :
    (blockPencil A B C D f).det = PowerSeries.C A.det
      * (1 + (PowerSeries.X : PowerSeries K)
        • (diagonal f * (D - C * A⁻¹ * B)).map PowerSeries.C).det := by
  set c : K →+* PowerSeries K := PowerSeries.C with hc
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have e : blockPencil A B C D f
      = fromBlocks 1 0 ((PowerSeries.X : PowerSeries K) • (diagonal f * C * A⁻¹).map c) 1
        * fromBlocks (A.map c) (B.map c) 0
          (1 + (PowerSeries.X : PowerSeries K) • (diagonal f * (D - C * A⁻¹ * B)).map c) := by
    have h1 : (diagonal f * C * A⁻¹).map c * A.map c = (diagonal f * C).map c := by
      rw [← Matrix.map_mul, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
    have h2 : (diagonal f * C * A⁻¹).map c * B.map c + (diagonal f * (D - C * A⁻¹ * B)).map c
        = (diagonal f * D).map c := by
      rw [← Matrix.map_mul, ← Matrix.map_add _ (map_add c)]
      congr 1
      rw [Matrix.mul_sub]
      simp only [Matrix.mul_assoc, add_sub_cancel]
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    unfold blockPencil
    rw [← hc, Matrix.smul_mul, h1, Matrix.smul_mul, add_left_comm, ← smul_add, h2]
  rw [e, det_mul]
  simp only [det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul]
  rw [RingHom.map_det c A]
  rfl

end Block

/-! ### A rank-one change of the Schur complement -/

section RankOne

variable {K : Type*} [Field K] {m : Type*} [Fintype m] [DecidableEq m]

/-- If two diagonal pencils of `T` agree, and agree again after a change of `T` by
`κ q rᵗ` with `κ ≠ 0`, then `(r f)ᵗ T (f q) = (r g)ᵗ T (g q)`. -/
theorem quadratic_of_rank_one (T : Matrix m m K) (q r f g : m → K) {κ : K} (hκ : κ ≠ 0)
    (h1 : (1 + (PowerSeries.X : PowerSeries K) • (diagonal f * T).map PowerSeries.C).det
      = (1 + (PowerSeries.X : PowerSeries K) • (diagonal g * T).map PowerSeries.C).det)
    (h2 : (1 + (PowerSeries.X : PowerSeries K)
          • (diagonal f * (T + κ • vecMulVec q r)).map PowerSeries.C).det
      = (1 + (PowerSeries.X : PowerSeries K)
          • (diagonal g * (T + κ • vecMulVec q r)).map PowerSeries.C).det) :
    ∑ i, r i * f i * ∑ k, T i k * (f k * q k)
      = ∑ i, r i * g i * ∑ k, T i k * (g k * q k) := by
  set c : K →+* PowerSeries K := PowerSeries.C with hc
  set M : (m → K) → Matrix m m (PowerSeries K) := fun f =>
    1 + (PowerSeries.X : PowerSeries K) • (diagonal f * T).map c with hM
  set u : (m → K) → m → PowerSeries K := fun f i => c (f i * q i) with hu
  set v : m → PowerSeries K := fun i => c (r i) with hv
  have unit : ∀ f, IsUnit (M f).det := by
    intro f
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    have : (M f).map (PowerSeries.constantCoeff) = 1 := by
      ext i k : 1
      simp [hM, Matrix.one_apply, apply_ite (PowerSeries.constantCoeff (R := K))]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, this, det_one]
    exact isUnit_one
  have pert : ∀ f : m → K, (1 + (PowerSeries.X : PowerSeries K)
        • (diagonal f * (T + κ • vecMulVec q r)).map c).det
      = (M f).det * (1 + (PowerSeries.X * c κ) * (v ⬝ᵥ ((M f)⁻¹ *ᵥ u f))) := by
    intro f
    have split : 1 + (PowerSeries.X : PowerSeries K)
          • (diagonal f * (T + κ • vecMulVec q r)).map c
        = M f + replicateCol Unit ((PowerSeries.X * c κ) • u f) * replicateRow Unit v := by
      ext i k : 1
      simp only [hM, hu, hv, Matrix.add_apply, Matrix.smul_apply, map_apply, diagonal_mul,
        Matrix.mul_apply, replicateCol_apply, replicateRow_apply, Pi.smul_apply, smul_eq_mul,
        univ_unique, sum_singleton, vecMulVec_apply, mul_add, sum_add_distrib]
      simp only [diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, map_add,
        map_mul]
      ring
    have e : 1 + (PowerSeries.X : PowerSeries K) • (diagonal f * (T + κ • vecMulVec q r)).map c
        = M f * (1 + replicateCol Unit ((PowerSeries.X * c κ) • ((M f)⁻¹ *ᵥ u f))
          * replicateRow Unit v) := by
      rw [split, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← replicateCol_mulVec,
        mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (unit f), one_mulVec]
    rw [e, det_mul, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  have key : v ⬝ᵥ ((M f)⁻¹ *ᵥ u f) = v ⬝ᵥ ((M g)⁻¹ *ᵥ u g) := by
    have h := h2
    rw [pert f, pert g, show (M f).det = (M g).det from h1] at h
    have h' := add_left_cancel (mul_left_cancel₀ (unit g).ne_zero h)
    refine mul_left_cancel₀ (mul_ne_zero PowerSeries.X_ne_zero ?_) h'
    exact (map_ne_zero_iff c PowerSeries.C_injective).2 hκ
  have first : ∀ f : m → K, coeff 1 (v ⬝ᵥ ((M f)⁻¹ *ᵥ u f))
      = -∑ i, r i * f i * ∑ k, T i k * (f k * q k) := by
    intro f
    set z := (M f)⁻¹ *ᵥ u f with hz
    have sys : M f *ᵥ z = u f := by
      rw [hz, mulVec_mulVec, mul_nonsing_inv _ (unit f), one_mulVec]
    have row : ∀ i, z i + PowerSeries.X * ∑ k, c (f i * T i k) * z k = c (f i * q i) := by
      intro i
      have := congrFun sys i
      simp only [hM, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at this
      change _ = u f i
      rw [← this]
      simp [mulVec, dotProduct, diagonal_mul]
    have z0 : ∀ i, PowerSeries.constantCoeff (z i) = f i * q i := by
      intro i
      have := congrArg (PowerSeries.constantCoeff) (row i)
      simpa [hc] using this
    have z1 : ∀ i, coeff 1 (z i) = -(f i * ∑ k, T i k * (f k * q k)) := by
      intro i
      have := congrArg (coeff 1) (row i)
      rw [map_add, PowerSeries.coeff_succ_X_mul, hc, PowerSeries.coeff_C, ite_eq_right one_ne_zero,
        add_eq_zero_iff_eq_neg] at this
      rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [map_mul, PowerSeries.constantCoeff_C, z0]
      ring
    rw [dotProduct, map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hv, hc, PowerSeries.coeff_C_mul, z1]
    ring
  have := congrArg (coeff 1) key
  rw [first, first] at this
  exact neg_injective this

/-- **The mixed insertion.**  `T` is persymmetric for the reflection `ρ`, `r = q ∘ ρ`, the list
`K + e_j` and `K + e_{ρ j}` have the same quadratic value, and `Y = K - K ∘ ρ`.  Then
`q (ρ j) (T (Y q)) j = q j (T (Y q)) (ρ j)`. -/
theorem mixed_identity (ρ : m ≃ m) (hρ : ∀ i, ρ (ρ i) = i) (T : Matrix m m K)
    (hT : ∀ i k, T (ρ k) (ρ i) = T i k) (q K0 Y : m → K) (hY : ∀ i, Y i = K0 i - K0 (ρ i))
    (j : m)
    (h : ∑ i, q (ρ i) * (K0 + Pi.single j 1 : m → K) i
          * ∑ k, T i k * ((K0 + Pi.single j 1 : m → K) k * q k)
      = ∑ i, q (ρ i) * (K0 + Pi.single (ρ j) 1 : m → K) i
          * ∑ k, T i k * ((K0 + Pi.single (ρ j) 1 : m → K) k * q k)) :
    q (ρ j) * ∑ k, T j k * (Y k * q k) = q j * ∑ k, T (ρ j) k * (Y k * q k) := by
  set Bf : (m → K) → (m → K) → K := fun a b => ∑ i, ∑ k, q (ρ i) * a i * (T i k * (b k * q k))
    with hBf
  have asSum : ∀ a b : m → K, ∑ i, q (ρ i) * a i * ∑ k, T i k * (b k * q k) = Bf a b := by
    intro a b
    simp only [hBf, mul_sum]
  have turn : ∀ a b : m → K, Bf a b = Bf (b ∘ ρ) (a ∘ ρ) := by
    intro a b
    have r : ∀ G : m → K, ∑ i, G (ρ i) = ∑ i, G i := fun G => Equiv.sum_comp ρ G
    simp only [hBf, Function.comp_apply]
    conv_rhs =>
      rw [← r]
      enter [2, i]
      rw [← r]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    simp only [hρ, hT]
    ring
  have addl : ∀ a a' b : m → K, Bf (a - a') b = Bf a b - Bf a' b := by
    intro a a' b
    simp only [hBf, Pi.sub_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have addr : ∀ a b b' : m → K, Bf a (b - b') = Bf a b - Bf a b' := by
    intro a b b'
    simp only [hBf, Pi.sub_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have negr : ∀ a b : m → K, Bf a (-b) = -Bf a b := by
    intro a b
    simp only [hBf, Pi.neg_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have single : ∀ (a b : m), (Pi.single a (1 : K) : m → K) ∘ ρ = Pi.single (ρ a) 1 := by
    intro a b
    funext i
    simp only [Function.comp_apply, Pi.single_apply]
    exact if_congr ⟨fun e => by rw [← e, hρ], fun e => by rw [e, hρ]⟩ rfl rfl
  set f : m → K := K0 + Pi.single j 1 with hf
  set g : m → K := K0 + Pi.single (ρ j) 1 with hg
  set g' : m → K := g ∘ ρ with hg'
  have e1 : Bf f f = Bf g' g' := by
    rw [hg', ← turn g g, ← asSum, ← asSum]
    exact h
  have Yf : f - g' = Y := by
    funext i
    have := congrFun (single (ρ j) j) i
    rw [hρ] at this
    simp only [Function.comp_apply] at this
    simp only [hf, hg', hg, Pi.sub_apply, Function.comp_apply, Pi.add_apply, this, hY]
    ring
  have Yrho : Y ∘ ρ = -Y := by
    funext i
    simp only [Function.comp_apply, Pi.neg_apply, hY, hρ, neg_sub]
  have Xf : g' - f ∘ ρ = Pi.single j 1 - Pi.single (ρ j) 1 := by
    funext i
    have a := congrFun (single (ρ j) j) i
    have b := congrFun (single j j) i
    rw [hρ] at a
    simp only [Function.comp_apply] at a b
    simp only [hf, hg', hg, Pi.sub_apply, Function.comp_apply, Pi.add_apply, a, b]
    ring
  have z : Bf (Pi.single j 1 - Pi.single (ρ j) 1) Y = 0 := by
    have s1 : Bf Y f = -Bf (f ∘ ρ) Y := by rw [turn Y f, Yrho, negr]
    have s2 : Bf f f - Bf g' g' = Bf Y f + Bf g' Y := by
      rw [← Yf, addl, addr g']
      ring
    rw [← Xf, addl]
    linear_combination -s2 + e1 - s1
  have val : ∀ a : m, Bf (Pi.single a 1) Y = q (ρ a) * ∑ k, T a k * (Y k * q k) := by
    intro a
    rw [← asSum, sum_eq_single a]
    · rw [Pi.single_eq_same, mul_one]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, mul_zero, zero_mul]
    · exact fun c => absurd (mem_univ _) c
  rw [addl, val, val, hρ] at z
  exact sub_eq_zero.1 z

end RankOne

/-! ### The letters -/

section Letters

variable {N : ℕ}

/-- The matrix of `H - 1` on `[0, N]`. -/
noncomputable def strictT (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) Lambda := lamT N - 1

theorem strictT_apply (i k : Fin (N + 1)) :
    strictT N i k = if k.val < i.val then hPos (i.val - k.val) else 0 := by
  rw [strictT, Matrix.sub_apply, lamT, of_apply, one_apply]
  rcases lt_trichotomy k.val i.val with h | h | h
  · rw [ite_eq_left h, ite_eq_right (show i ≠ k from fun e => by rw [e] at h; omega), sub_zero,
      ← Nat.cast_sub h.le, hh_natCast]
  · have e : i = k := Fin.ext h.symm
    subst e
    rw [sub_self, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
      show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, hh_natCast, hPos, dite_eq_right (lt_irrefl 0),
      sub_self]
  · rw [hh_of_neg (by omega), ite_eq_right (by omega),
      ite_eq_right (show ¬k.val < i.val by omega), sub_zero]

theorem strictT_rev (i k : Fin (N + 1)) : strictT N i.rev k.rev = strictT N k i := by
  have hi := i.isLt
  have hk := k.isLt
  rw [strictT_apply, strictT_apply]
  simp only [Fin.val_rev]
  refine if_congr (by omega) ?_ rfl
  congr 1
  omega

/-- The substitution `h_n ↦ λ h_n`. -/
noncomputable def scaleHom : Lambda →+* PowerSeries Lambda :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp MvPolynomial.C)
    fun n => PowerSeries.X * PowerSeries.C (MvPolynomial.X n)

theorem scaleHom_strictT (i k : Fin (N + 1)) :
    scaleHom (strictT N i k) = PowerSeries.X * PowerSeries.C (strictT N i k) := by
  rw [strictT_apply]
  split_ifs with h
  · rw [hPos, dite_eq_left (by omega : 0 < i.val - k.val)]
    exact MvPolynomial.eval₂_X _ _ _
  · rw [map_zero, map_zero, mul_zero]

/-- The substitution `h_N ↦ h_N + c`. -/
noncomputable def shiftHom (N : ℕ) (c : ℚ) : Lambda →+* Lambda :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    fun n => MvPolynomial.X n + if n.val = N then MvPolynomial.C c else 0

theorem shiftHom_injective (N : ℕ) : Function.Injective (shiftHom N 1) := by
  have h : (shiftHom N (-1)).comp (shiftHom N 1) = RingHom.id Lambda := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun n => ?_
    · simp [shiftHom]
    · simp only [shiftHom, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', RingHom.id_apply,
        map_add]
      split_ifs with h
      · rw [MvPolynomial.eval₂Hom_C, map_one, map_neg, map_one]
        ring
      · simp
  exact Function.LeftInverse.injective (g := shiftHom N (-1)) fun x => RingHom.congr_fun h x

theorem shiftHom_strictT (hN : 0 < N) (i k : Fin (N + 1)) :
    shiftHom N 1 (strictT N i k)
      = strictT N i k + if i.val = N ∧ k.val = 0 then 1 else 0 := by
  have hi := i.isLt
  rw [strictT_apply]
  split_ifs with h h' h'
  · simp only [hPos, dite_eq_left (show 0 < N from hN), show i.val - k.val = N by omega]
    exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (by simp)
  · rw [hPos, dite_eq_left (show 0 < i.val - k.val by omega), add_zero]
    refine (MvPolynomial.eval₂Hom_X' _ _ _).trans ?_
    simp [show i.val - k.val ≠ N by omega]
  · omega
  · rw [map_zero, add_zero]

end Letters

/-! ### The series `(H - 1) w` on the board -/

theorem coeff_heat_sub {N : ℕ} (w : PowerSeries HField) (i : Fin (N + 1)) :
    coeff i.val (hS * w) - coeff i.val w
      = ∑ k : Fin (N + 1), algebraMap Lambda HField (strictT N i k) * coeff k.val w := by
  have e : ∀ k : Fin (N + 1), algebraMap Lambda HField (strictT N i k) * coeff k.val w
      = (if k.val ≤ i.val then hK (i.val - k.val) * coeff k.val w else 0)
        - if k = i then coeff k.val w else 0 := by
    intro k
    rw [strictT_apply]
    rcases lt_trichotomy k.val i.val with h | h | h
    · rw [ite_eq_left h, ite_eq_left h.le, ite_eq_right (fun e => by rw [e] at h; omega), sub_zero,
        hK]
    · have e : k = i := Fin.ext h
      subst e
      rw [ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, ite_eq_left rfl, map_zero, zero_mul,
        Nat.sub_self, hK, hPos, dite_eq_right (lt_irrefl 0), map_one, one_mul, sub_self]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (fun e => by rw [e] at h; omega), map_zero, zero_mul, sub_zero]
  rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, sum_ite_eq' univ i,
    ite_eq_left (mem_univ _)]
  congr 1
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range fun k => if k ≤ i.val then hK (i.val - k) * coeff k w else 0]
  rw [← sum_subset (s₁ := range (i.val + 1)) (s₂ := range (N + 1))
    (range_mono (by have := i.isLt; omega))]
  · refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_comm, hS, PowerSeries.coeff_mk]
  · intro k _ hk
    rw [mem_range] at hk
    rw [ite_eq_right (by omega)]

/-! ### The blocks of the installation matrix -/

section Install

variable {N : ℕ} {a σ : Type*} [Fintype a] [DecidableEq a] [Fintype σ] [DecidableEq σ]
  (rB cA : a → Fin (N + 1)) (p : σ → Fin (N + 1))

omit [Fintype a] [DecidableEq a] [Fintype σ] in
theorem install_rows (f : σ → Bool) (hp : Function.Injective p) (hSA : ∀ s c, p s ≠ cA c) :
    installMatrix (lamT N) rB cA p f
      = fromBlocks (Matrix.of fun i c => strictT N (rB i) (cA c))
        (Matrix.of fun i s => strictT N (rB i) (p s))
        (Matrix.of fun s c => (if f s then 1 else 0) * strictT N (p s) (cA c))
        (1 + Matrix.of fun s t => (if f s then 1 else 0) * strictT N (p s) (p t)) := by
  ext r c : 1
  rcases r with i | s <;> rcases c with c | t
  · rfl
  · rfl
  · have e : installMatrix (lamT N) rB cA p f (Sum.inr s) (Sum.inl c)
        = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Lambda) (p s) (cA c)
          + (if f s then 1 else 0) * strictT N (p s) (cA c) := rfl
    rw [e, one_apply_ne (hSA s c), zero_add]
    rfl
  · have e : installMatrix (lamT N) rB cA p f (Sum.inr s) (Sum.inr t)
        = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Lambda) (p s) (p t)
          + (if f s then 1 else 0) * strictT N (p s) (p t) := rfl
    have o : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Lambda) (p s) (p t)
        = (1 : Matrix σ σ Lambda) s t := by
      rw [one_apply, one_apply]
      exact if_congr hp.eq_iff rfl rfl
    rw [e, o]
    rfl

omit [Fintype a] [DecidableEq a] [Fintype σ] in
theorem install_false (hp : Function.Injective p) (hSA : ∀ s c, p s ≠ cA c) :
    installMatrix (lamT N) rB cA p (fun _ => false)
      = fromBlocks (Matrix.of fun i c => strictT N (rB i) (cA c))
        (Matrix.of fun i s => strictT N (rB i) (p s)) 0 1 := by
  rw [install_rows rB cA p _ hp hSA]
  congr 1; ext; simp

theorem scale_install (f : σ → Bool) (hp : Function.Injective p) (hSA : ∀ s c, p s ≠ cA c) :
    scaleHom (installMatrix (lamT N) rB cA p f).det
      = PowerSeries.X ^ Fintype.card a
        * (blockPencil (Matrix.of fun i c => strictT N (rB i) (cA c))
            (Matrix.of fun i s => strictT N (rB i) (p s))
            (Matrix.of fun s c => strictT N (p s) (cA c))
            (Matrix.of fun s t => strictT N (p s) (p t))
            fun s => if f s then 1 else 0).det := by
  have mat : scaleHom.mapMatrix (installMatrix (lamT N) rB cA p f)
      = fromBlocks (diagonal fun _ => PowerSeries.X) 0 0 1
        * blockPencil (Matrix.of fun i c => strictT N (rB i) (cA c))
            (Matrix.of fun i s => strictT N (rB i) (p s))
            (Matrix.of fun s c => strictT N (p s) (cA c))
            (Matrix.of fun s t => strictT N (p s) (p t))
            fun s => if f s then 1 else 0 := by
    have sc : ∀ (s : σ) (z : Fin (N + 1)),
        scaleHom ((if f s then 1 else 0) * strictT N (p s) z)
          = PowerSeries.X * PowerSeries.C ((if f s then 1 else 0) * strictT N (p s) z) := by
      intro s z
      split_ifs
      · rw [one_mul, scaleHom_strictT]
      · rw [zero_mul, map_zero, map_zero, mul_zero]
    rw [install_rows rB cA p f hp hSA]
    unfold blockPencil
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, RingHom.mapMatrix_apply,
      fromBlocks_map]
    congr 1
    · ext i c : 1
      rw [diagonal_mul]
      exact scaleHom_strictT _ _
    · ext i s : 1
      rw [diagonal_mul]
      exact scaleHom_strictT _ _
    · ext s c : 1
      rw [Matrix.smul_apply, map_apply, map_apply, diagonal_mul, of_apply, of_apply,
        smul_eq_mul]
      exact sc _ _
    · ext s t : 1
      rw [map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, map_apply, diagonal_mul,
        map_add, of_apply, of_apply, smul_eq_mul, sc]
      congr 1
      rw [one_apply, one_apply]
      split_ifs <;> simp
  rw [RingHom.map_det, mat, det_mul, det_fromBlocks_zero₂₁, det_diagonal, det_one, mul_one,
    prod_const, card_univ]

end Install

/-! ### The direction from coequality to the test -/

variable {E : Diagram} {N : ℕ} {S : Finset (Fin (N + 1))} {Y : Fin (N + 1) → ℤ}
  {j : Fin (N + 1)}

set_option maxHeartbeats 1600000 in
-- one assembly of the block data and the two signals
/-- **`eq:complementary-test`, from coequality to the test.**  If `s_{D + j} = s_{D + (N - j)}`
for `D = E + Y_+`, then `Q[j] (Qy)[N - j] = Q[N - j] (Qy)[j]`. -/
theorem complementary_test_of_cellSchur_eq (h : ComplementarySetting E N S Y j)
    (y : PowerSeries HField) (hy : IsMotion h.conn N (signAt S Y) y)
    (hs : cellSchur (installed E (insert j.val (level S Y 1)))
      = cellSchur (installed E (insert j.rev.val (level S Y 1)))) :
    coeff j.val (signal h.conn N) * coeff j.rev.val (signal h.conn N * y)
      = coeff j.rev.val (signal h.conn N) * coeff j.val (signal h.conn N * y) := by
  have rv : ∀ k : Fin (N + 1), k.rev.val = N - k.val := fun k => by rw [Fin.val_rev]; omega
  have hE := h.conn
  have mA : ∀ k, k ∈ boundaryY E → k ≤ N := fun k hk =>
    h.span_eq ▸ (mem_boundaryY_iff.1 hk).1
  have mB : ∀ k, k ∈ boundaryX E → k ≤ N := fun k hk =>
    h.span_eq ▸ (mem_boundaryX_iff.1 hk).1
  have disj : ∀ k, k ∈ boundaryY E → k ∉ boundaryX E := fun k hk => disjoint_left.1 h.pure hk
  -- the rises, the falls and the neutrals
  set I := {k : Fin (N + 1) // k.val ∈ boundaryY E} with hI
  set n := Fintype.card I with hn
  set e : Fin n ≃ I := (Fintype.equivFin I).symm with he
  set cA : Fin n → Fin (N + 1) := fun i => (e i).1 with hcA
  set rB : Fin n → Fin (N + 1) := fun i => (cA i).rev with hrB
  set p : S → Fin (N + 1) := Subtype.val with hp
  have cAi : Function.Injective cA := Subtype.val_injective.comp e.injective
  have rBi : Function.Injective rB := Fin.rev_injective.comp cAi
  have pi : Function.Injective p := Subtype.val_injective
  have cAY : ∀ i, (cA i).val ∈ boundaryY E := fun i => (e i).2
  have rBX : ∀ i, (rB i).val ∈ boundaryX E := fun i => by
    have hle := mA _ (cAY i)
    refine (h.symm _ (by rw [hrB]; simp only [rv]; omega)).2 ?_
    rw [hrB]
    simp only [rv]
    rw [Nat.sub_sub_self hle]
    exact cAY i
  have pY : ∀ s : S, (p s).val ∉ boundaryY E := fun s => ((h.neutral _).1 s.2).1
  have pX : ∀ s : S, (p s).val ∉ boundaryX E := fun s => ((h.neutral _).1 s.2).2
  have hBA : ∀ b c, rB b ≠ cA c := fun b c q => disj _ (cAY c) (q ▸ rBX b)
  have hBS : ∀ b s, rB b ≠ p s := fun b s q => pX s (q ▸ rBX b)
  have hSA : ∀ s c, p s ≠ cA c := fun s c q => pY s (q ▸ cAY c)
  have p0 : ∀ s : S, (p s).val ≠ 0 := fun s q =>
    pY s (mem_boundaryY_iff.2 ⟨by omega, by rw [q, SkewRestorationClock.Words.wordY_zero]⟩)
  have pN : ∀ s : S, (p s).val ≠ N := fun s q => pX s (mem_boundaryX_iff.2
    ⟨by rw [q, h.span_eq], by rw [q, ← h.span_eq, SkewRestorationClock.Words.wordX_span hE]⟩)
  -- the index of the rise at `0`
  have Y0 : (0 : ℕ) ∈ boundaryY E :=
    mem_boundaryY_iff.2 ⟨Nat.zero_le _, SkewRestorationClock.Words.wordY_zero E⟩
  set a0 : Fin n := e.symm ⟨0, Y0⟩ with ha0
  have cA0 : ∀ i, (cA i).val = 0 ↔ i = a0 := by
    intro i
    constructor
    · intro q
      rw [ha0, Equiv.eq_symm_apply]
      exact Subtype.ext (Fin.ext q)
    · rintro rfl
      rw [hcA, ha0]
      simp only [Equiv.apply_symm_apply, Fin.val_zero]
  -- the blocks
  set A : Matrix (Fin n) (Fin n) Lambda := Matrix.of fun i a => strictT N (rB i) (cA a) with hA
  set B : Matrix (Fin n) S Lambda := Matrix.of fun i s => strictT N (rB i) (p s) with hB
  set C : Matrix S (Fin n) Lambda := Matrix.of fun s a => strictT N (p s) (cA a) with hC
  set D : Matrix S S Lambda := Matrix.of fun s t => strictT N (p s) (p t) with hD
  set mk1 : Finset ℕ → S → Bool := fun C s => decide ((p s).val ∈ C) with hmk
  set ind : Finset ℕ → S → Lambda := fun C s => if (p s).val ∈ C then 1 else 0 with hind
  have scaled : ∀ Cs : Finset ℕ,
      scaleHom (installMatrix (lamT N) rB cA p (mk1 Cs)).det
        = PowerSeries.X ^ n * (blockPencil A B C D (ind Cs)).det := by
    intro Cs
    have w : (fun s => if mk1 Cs s then (1 : Lambda) else 0) = ind Cs := by
      funext s
      simp [hmk, hind]
    have := scale_install rB cA p (mk1 Cs) pi hSA
    rwa [w, Fintype.card_fin] at this
  -- the two installations
  have neut : ∀ v : Fin (N + 1), v ∈ S → Neutral E (insert v.val (level S Y 1)) := by
    intro v hv k hk
    rcases mem_insert.1 hk with rfl | hk
    · exact ⟨by have := v.isLt; have := h.span_eq; omega, (h.neutral v).1 hv⟩
    · exact neutral_level h.span_eq h.neutral Y 1 k hk
  have jrS : j.rev ∈ S := by
    obtain ⟨hY, hX⟩ := (h.neutral j).1 h.mem
    have hj : j.val ≤ N := Nat.lt_succ_iff.1 j.isLt
    refine (h.neutral _).2 ⟨fun q => hX ?_, fun q => hY ?_⟩
    · rw [rv] at q
      exact (h.symm _ hj).2 q
    · rw [rv] at q
      have := (h.symm _ (Nat.sub_le N j.val)).1 q
      rwa [Nat.sub_sub_self hj] at this
  have sign : ∀ v : Fin (N + 1), v ∈ S → ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      (installMatrix (lamT N) rB cA p (mk1 (insert v.val (level S Y 1)))).det
        = ε • cellSchur (installed E (insert v.val (level S Y 1))) := by
    intro v hv
    set Cs := insert v.val (level S Y 1) with hCs
    have nC := neut v hv
    have inS : ∀ k ∈ Cs, ∃ s : {s : S // mk1 Cs s}, (p s.1).val = k := by
      intro k hk
      have kS : ∃ s : S, (p s).val = k := by
        rcases mem_insert.1 hk with rfl | hk'
        · exact ⟨⟨v, hv⟩, rfl⟩
        · obtain ⟨s, hsS, -, rfl⟩ := mem_level.1 hk'
          exact ⟨⟨s, hsS⟩, rfl⟩
      obtain ⟨s, rfl⟩ := kS
      exact ⟨⟨s, decide_eq_true hk⟩, rfl⟩
    refine det_installMatrix_lamT rBi cAi pi hBA hBS hSA
      (isConnectedSkew_installed hE nC) ?_ ?_
    · ext k
      rw [mem_coe, mem_boundaryX_installed hE nC, Set.Sum.elim_range, Set.mem_union]
      refine or_congr ⟨?_, fun hk => ?_⟩ ⟨?_, fun hk => ?_⟩
      · rintro ⟨i, rfl⟩
        exact rBX i
      · have hle := mB k hk
        have hA' : N - k ∈ boundaryY E := (h.symm k hle).1 hk
        refine ⟨e.symm ⟨⟨N - k, by omega⟩, hA'⟩, ?_⟩
        simp only [hrB, hcA, Equiv.apply_symm_apply, rv]
        omega
      · rintro ⟨s, rfl⟩
        exact of_decide_eq_true s.2
      · exact inS k hk
    · ext k
      rw [mem_coe, mem_boundaryY_installed hE nC, Set.Sum.elim_range, Set.mem_union]
      refine or_congr ⟨?_, fun hk => ?_⟩ ⟨?_, fun hk => ?_⟩
      · rintro ⟨i, rfl⟩
        exact cAY i
      · have hle := mA k hk
        refine ⟨e.symm ⟨⟨k, by omega⟩, hk⟩, ?_⟩
        simp only [hcA, Equiv.apply_symm_apply]
      · rintro ⟨s, rfl⟩
        exact of_decide_eq_true s.2
      · exact inS k hk
  -- the unperturbed determinant of the corner
  have detA : A.det ≠ 0 := by
    have hX : Set.range (Sum.elim (fun b => (rB b).val)
        (fun s : {s : S // (fun _ => false) s} => (p s.1).val)) = ↑(boundaryX E) := by
      ext k
      rw [Set.Sum.elim_range, Set.mem_union, mem_coe]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨s, -⟩)
        · exact rBX i
        · exact absurd s.2 Bool.false_ne_true
      · intro hk
        have hle := mB k hk
        have hA' : N - k ∈ boundaryY E := (h.symm k hle).1 hk
        refine Or.inl ⟨e.symm ⟨⟨N - k, by omega⟩, hA'⟩, ?_⟩
        simp only [hrB, hcA, Equiv.apply_symm_apply, rv]
        omega
    have hY : Set.range (Sum.elim (fun c => (cA c).val)
        (fun s : {s : S // (fun _ => false) s} => (p s.1).val)) = ↑(boundaryY E) := by
      ext k
      rw [Set.Sum.elim_range, Set.mem_union, mem_coe]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨s, -⟩)
        · exact cAY i
        · exact absurd s.2 Bool.false_ne_true
      · intro hk
        have hle := mA k hk
        refine Or.inl ⟨e.symm ⟨⟨k, by omega⟩, hk⟩, ?_⟩
        simp only [hcA, Equiv.apply_symm_apply]
    obtain ⟨ε, hε, q⟩ := det_installMatrix_lamT rBi cAi pi hBA hBS hSA hE hX hY
    have mat : installMatrix (lamT N) rB cA p (fun _ => false) = fromBlocks A B 0 1 :=
      install_false rB cA p pi hSA
    rw [mat, det_fromBlocks_zero₂₁, det_one, mul_one] at q
    rw [q]
    obtain ⟨T⟩ := nonempty_seats hE
    refine smul_ne_zero ?_ T.cellSchur_ne_zero
    rcases hε with rfl | rfl <;> norm_num
  -- the two pencils agree
  have pencils : (blockPencil A B C D (ind (insert j.val (level S Y 1)))).det
      = (blockPencil A B C D (ind (insert j.rev.val (level S Y 1)))).det := by
    obtain ⟨ε, hε, d1⟩ := sign j h.mem
    obtain ⟨η, hη, d2⟩ := sign j.rev jrS
    have s1 := scaled (insert j.val (level S Y 1))
    have s2 := scaled (insert j.rev.val (level S Y 1))
    rw [d1] at s1
    rw [d2, ← hs] at s2
    set s0 := cellSchur (installed E (insert j.val (level S Y 1))) with hs0
    have const : ∀ Cs : Finset ℕ,
        PowerSeries.constantCoeff (blockPencil A B C D (ind Cs)).det = A.det := by
      intro Cs
      have : PowerSeries.constantCoeff.mapMatrix (blockPencil A B C D (ind Cs))
          = fromBlocks A B 0 1 := by
        ext r c : 1
        rcases r with i | s <;> rcases c with a | t <;>
          simp [blockPencil, Matrix.one_apply, apply_ite (PowerSeries.constantCoeff (R := Lambda))]
      rw [RingHom.map_det, this, det_fromBlocks_zero₂₁, det_one, mul_one]
    have eta : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
    have rel : PowerSeries.X ^ n * (blockPencil A B C D (ind (insert j.val (level S Y 1)))).det
        = PowerSeries.X ^ n * (PowerSeries.C (MvPolynomial.C (ε * η))
          * (blockPencil A B C D (ind (insert j.rev.val (level S Y 1)))).det) := by
      rw [mul_left_comm, ← s1, ← s2]
      have : ε • s0 = MvPolynomial.C (ε * η) * (η • s0) := by
        rw [MvPolynomial.C_mul', smul_smul, mul_assoc, eta, mul_one]
      rw [this, map_mul]
      congr 1
      simp [scaleHom]
    have rel' := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) rel
    have one : ε * η = 1 := by
      have := congrArg PowerSeries.constantCoeff rel'
      rw [map_mul, PowerSeries.constantCoeff_C, const, const] at this
      have : MvPolynomial.C (σ := ℕ+) (ε * η) = 1 :=
        mul_right_cancel₀ detA (by rw [one_mul, ← this])
      exact MvPolynomial.C_injective ℕ+ ℚ (by rw [this, map_one])
    rwa [one, map_one, map_one, one_mul] at rel'
  -- over the field, before and after the shift of the last letter
  set κ : Lambda →+* HField := algebraMap Lambda HField with hκ
  have κi : Function.Injective κ := IsFractionRing.injective Lambda HField
  set AK := A.map κ with hAK
  set BK := B.map κ with hBK
  set CK := C.map κ with hCK
  set DK := D.map κ with hDK
  set indK : Finset ℕ → S → HField := fun Cs s => if (p s).val ∈ Cs then 1 else 0 with hindK
  have indmap : ∀ (φ : Lambda →+* HField) Cs, (fun s => φ (ind Cs s)) = indK Cs := by
    intro φ Cs
    funext s
    simp only [hind, hindK]
    split_ifs <;> simp
  have detAK : AK.det ≠ 0 := by
    rw [hAK, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff κ κi).2 detA
  set u : Fin n → HField := Pi.single a0 1 with hu
  set κs := κ.comp (shiftHom N 1) with hκs
  have shiftA : A.map κs = AK + vecMulVec u u := by
    ext i a : 1
    rw [map_apply, hA, of_apply, hκs, RingHom.comp_apply, shiftHom_strictT h.pos, map_add,
      Matrix.add_apply, hAK, map_apply]
    congr 1
    have c1 : (rB i).val = N ↔ i = a0 := by
      rw [← cA0, hrB]
      simp only [rv]
      have := mA _ (cAY i)
      omega
    rw [vecMulVec_apply, hu, Pi.single_apply, Pi.single_apply]
    simp only [c1, cA0]
    by_cases q1 : i = a0 <;> by_cases q2 : a = a0 <;> simp [q1, q2]
  have shiftB : B.map κs = BK := by
    ext i s : 1
    rw [map_apply, hB, of_apply, hκs, RingHom.comp_apply, shiftHom_strictT h.pos,
      ite_eq_right (fun q => p0 s q.2), add_zero, hBK, map_apply]
    rfl
  have shiftC : C.map κs = CK := by
    ext s a : 1
    rw [map_apply, hC, of_apply, hκs, RingHom.comp_apply, shiftHom_strictT h.pos,
      ite_eq_right (fun q => pN s q.1), add_zero, hCK, map_apply]
    rfl
  have shiftD : D.map κs = DK := by
    ext s t : 1
    rw [map_apply, hD, of_apply, hκs, RingHom.comp_apply, shiftHom_strictT h.pos,
      ite_eq_right (fun q => pN s q.1), add_zero, hDK, map_apply]
    rfl
  have detA' : (AK + vecMulVec u u).det ≠ 0 := by
    rw [← shiftA, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    refine (map_ne_zero_iff κs (κi.comp (shiftHom_injective N))).2 detA
  set T := DK - CK * AK⁻¹ * BK with hT
  set q : S → HField := CK *ᵥ (AK⁻¹ *ᵥ u) with hq
  set r : S → HField := (u ᵥ* AK⁻¹) ᵥ* BK with hr
  set δ : HField := 1 + u ⬝ᵥ (AK⁻¹ *ᵥ u) with hδ
  have unitA : IsUnit AK.det := isUnit_iff_ne_zero.2 detAK
  have δ0 : δ ≠ 0 := by
    intro z
    refine detA' ?_
    have e1 : AK + vecMulVec u u
        = AK * (1 + replicateCol Unit (AK⁻¹ *ᵥ u) * replicateRow Unit u) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← replicateCol_mulVec,
        mulVec_mulVec, mul_nonsing_inv _ unitA, one_mulVec, vecMulVec_eq Unit]
    rw [e1, det_mul, det_one_add_replicateCol_mul_replicateRow, ← hδ, z, mul_zero]
  have inv : (AK + vecMulVec u u)⁻¹
      = AK⁻¹ - δ⁻¹ • vecMulVec (AK⁻¹ *ᵥ u) (u ᵥ* AK⁻¹) := by
    refine inv_eq_right_inv ?_
    have a1 : AK * vecMulVec (AK⁻¹ *ᵥ u) (u ᵥ* AK⁻¹) = vecMulVec u (u ᵥ* AK⁻¹) := by
      rw [mul_vecMulVec, mulVec_mulVec, mul_nonsing_inv _ unitA, one_mulVec]
    have a2 : vecMulVec u u * AK⁻¹ = vecMulVec u (u ᵥ* AK⁻¹) := by
      rw [vecMulVec_mul]
    have a3 : vecMulVec u u * vecMulVec (AK⁻¹ *ᵥ u) (u ᵥ* AK⁻¹)
        = (δ - 1) • vecMulVec u (u ᵥ* AK⁻¹) := by
      rw [vecMulVec_mul_vecMulVec, hδ, add_sub_cancel_left, vecMulVec_smul]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      mul_nonsing_inv _ unitA, a1, a2, a3, smul_smul]
    have : δ⁻¹ * (δ - 1) = 1 - δ⁻¹ := by
      rw [mul_sub, inv_mul_cancel₀ δ0, mul_one]
    rw [this, sub_smul, one_smul]
    abel
  have T' : DK - CK * (AK + vecMulVec u u)⁻¹ * BK = T + δ⁻¹ • vecMulVec q r := by
    rw [inv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
      vecMulVec_mul, ← hq, ← hr, hT]
    abel
  have first : (1 + (PowerSeries.X : PowerSeries HField)
        • (diagonal (indK (insert j.val (level S Y 1))) * T).map PowerSeries.C).det
      = (1 + (PowerSeries.X : PowerSeries HField)
        • (diagonal (indK (insert j.rev.val (level S Y 1))) * T).map PowerSeries.C).det := by
    have z := congrArg (PowerSeries.map κ) pencils
    rw [map_blockPencil, map_blockPencil, indmap, indmap, ← hAK, ← hBK, ← hCK, ← hDK,
      det_blockPencil _ _ _ _ _ detAK, det_blockPencil _ _ _ _ _ detAK, ← hT] at z
    exact mul_left_cancel₀ ((map_ne_zero_iff _ PowerSeries.C_injective).2 detAK) z
  have second : (1 + (PowerSeries.X : PowerSeries HField)
        • (diagonal (indK (insert j.val (level S Y 1)))
          * (T + δ⁻¹ • vecMulVec q r)).map PowerSeries.C).det
      = (1 + (PowerSeries.X : PowerSeries HField)
        • (diagonal (indK (insert j.rev.val (level S Y 1)))
          * (T + δ⁻¹ • vecMulVec q r)).map PowerSeries.C).det := by
    have z := congrArg (PowerSeries.map κs) pencils
    rw [map_blockPencil, map_blockPencil, indmap, indmap, shiftA, shiftB, shiftC, shiftD,
      det_blockPencil _ _ _ _ _ detA', det_blockPencil _ _ _ _ _ detA', T'] at z
    exact mul_left_cancel₀ ((map_ne_zero_iff _ PowerSeries.C_injective).2 detA') z
  have quad := quadratic_of_rank_one T q r _ _ (inv_ne_zero δ0) first second
  -- the reflection of the neutrals
  have closed : ∀ k ∈ S, k.rev ∈ S := by
    intro k hk
    obtain ⟨hY, hX⟩ := (h.neutral k).1 hk
    have hk' : k.val ≤ N := Nat.lt_succ_iff.1 k.isLt
    refine (h.neutral _).2 ⟨fun c => hX ?_, fun c => hY ?_⟩
    · rw [rv] at c
      exact (h.symm _ hk').2 c
    · rw [rv] at c
      have := (h.symm _ (Nat.sub_le N k.val)).1 c
      rwa [Nat.sub_sub_self hk'] at this
  set ρ : S ≃ S :=
    { toFun := fun s => ⟨s.1.rev, closed _ s.2⟩
      invFun := fun s => ⟨s.1.rev, closed _ s.2⟩
      left_inv := fun s => Subtype.ext (Fin.rev_rev _)
      right_inv := fun s => Subtype.ext (Fin.rev_rev _) } with hρ
  have ρρ : ∀ s, ρ (ρ s) = s := fun s => Subtype.ext (Fin.rev_rev _)
  have symA : AKᵀ = AK := by
    ext i a : 1
    simp only [hAK, hA, hrB, transpose_apply, map_apply, of_apply]
    rw [← strictT_rev, Fin.rev_rev]
  have symInv : ∀ i a, AK⁻¹ i a = AK⁻¹ a i := fun i a => by
    have := congrFun (congrFun (transpose_nonsing_inv AK) a) i
    rwa [symA, transpose_apply] at this
  have BC : ∀ i s, BK i s = CK (ρ s) i := by
    intro i s
    have z : strictT N (rB i) (p s) = strictT N (p (ρ s)) (cA i) := by
      have := strictT_rev (cA i) (p (ρ s))
      simpa only [hρ, hp, hrB, Equiv.coe_fn_mk, Fin.rev_rev] using this
    simp only [hBK, hCK, hB, hC, map_apply, of_apply, z]
  have rq : ∀ s, r s = q (ρ s) := by
    intro s
    have l : u ᵥ* AK⁻¹ = AK⁻¹ *ᵥ u := by
      funext i
      simp only [vecMul, mulVec, dotProduct]
      exact sum_congr rfl fun a _ => by rw [symInv, mul_comm]
    rw [hr, l, hq]
    unfold vecMul mulVec dotProduct
    exact sum_congr rfl fun i _ => (congrArg _ (BC i s)).trans (mul_comm _ _)
  have persym : ∀ s t, T (ρ t) (ρ s) = T s t := by
    intro s t
    have dk : DK (ρ t) (ρ s) = DK s t := by
      have z : strictT N (p (ρ t)) (p (ρ s)) = strictT N (p s) (p t) := by
        simp only [hρ, hp, Equiv.coe_fn_mk, strictT_rev]
      simp only [hDK, hD, map_apply, of_apply, z]
    have prod : ∀ s t, (CK * AK⁻¹ * BK) s t = ∑ a, ∑ i, CK s i * AK⁻¹ i a * CK (ρ t) a := by
      intro s t
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply, sum_mul]
      exact sum_congr rfl fun i _ => by rw [BC]
    rw [hT, Matrix.sub_apply, Matrix.sub_apply, dk, prod, prod, ρρ, sum_comm]
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    rw [symInv]
    ring
  -- the lists
  set K0 : S → HField := indK (level S Y 1) with hK0
  set YK : S → HField := fun s => (Y s.1 : HField) with hYK
  have jout : j.val ∉ level S Y 1 := by
    intro c
    obtain ⟨k, -, e1, e2⟩ := mem_level.1 c
    rw [Fin.ext e2, h.outside] at e1
    exact zero_ne_one e1
  have rout : j.rev.val ∉ level S Y 1 := by
    intro c
    obtain ⟨k, -, e1, e2⟩ := mem_level.1 c
    rw [Fin.ext e2, h.odd, h.outside, neg_zero] at e1
    exact zero_ne_one e1
  have lists : ∀ (v : Fin (N + 1)) (hv : v ∈ S), v.val ∉ level S Y 1 →
      indK (insert v.val (level S Y 1)) = K0 + Pi.single ⟨v, hv⟩ 1 := by
    intro v hv hout
    funext s
    have iff : (p s).val = v.val ↔ s = ⟨v, hv⟩ :=
      ⟨fun c => Subtype.ext (Fin.ext c), fun c => by rw [c]⟩
    simp only [hindK, hK0, Pi.add_apply, Pi.single_apply, mem_insert, iff]
    by_cases c : s = ⟨v, hv⟩
    · have : (p s).val ∉ level S Y 1 := by rw [c]; exact hout
      simp [c, hp, hout]
    · simp [c]
  have memK : ∀ s : S, (p s).val ∈ level S Y 1 ↔ Y s.1 = 1 := by
    intro s
    rw [mem_level]
    exact ⟨fun ⟨k, _, e1, e2⟩ => (show k = s.1 from Fin.ext e2) ▸ e1, fun c => ⟨s.1, s.2, c, rfl⟩⟩
  have Yrel : ∀ s, YK s = K0 s - K0 (ρ s) := by
    intro s
    have o : Y (ρ s).1 = -Y s.1 := h.odd _
    simp only [hYK, hK0, hindK, memK, o]
    rcases h.signed s.1 with c | c | c <;> simp [c]
  have jr : (⟨j.rev, jrS⟩ : S) = ρ ⟨j, h.mem⟩ := rfl
  rw [lists j h.mem jout, lists j.rev jrS rout, jr] at quad
  simp only [rq] at quad
  have mix := mixed_identity ρ ρρ T persym q K0 YK Yrel ⟨j, h.mem⟩ quad
  -- the signals
  set P : Fin n → HField := fun i => uA hE (cA i).val with hP
  set χ : HField := coeff N (hS * uS hE) with hχ
  have split : ∀ F : Fin (N + 1) → HField,
      ∑ k, F k = ∑ i, F (cA i) + ∑ i, F (rB i) + ∑ s : S, F (p s) := by
    intro F
    have d1 : Disjoint (univ.image cA) (univ.image rB) := by
      refine disjoint_left.2 fun k h1 h2 => ?_
      obtain ⟨a, -, rfl⟩ := mem_image.1 h1
      obtain ⟨b, -, c⟩ := mem_image.1 h2
      exact hBA b a c
    have d2 : Disjoint (univ.image cA ∪ univ.image rB) S := by
      refine disjoint_left.2 fun k h1 h2 => ?_
      rcases mem_union.1 h1 with h1 | h1
      · obtain ⟨a, -, rfl⟩ := mem_image.1 h1
        exact hSA ⟨_, h2⟩ a rfl
      · obtain ⟨a, -, rfl⟩ := mem_image.1 h1
        exact hBS a ⟨_, h2⟩ rfl
    have all : univ.image cA ∪ univ.image rB ∪ S = univ := by
      refine eq_univ_iff_forall.2 fun k => ?_
      have hk : k.val ≤ N := Nat.lt_succ_iff.1 k.isLt
      rw [mem_union, mem_union]
      by_cases cy : k.val ∈ boundaryY E
      · exact Or.inl (Or.inl (mem_image.2 ⟨e.symm ⟨k, cy⟩, mem_univ _, by
          simp only [hcA, Equiv.apply_symm_apply]⟩))
      by_cases cx : k.val ∈ boundaryX E
      · have hA' : k.rev.val ∈ boundaryY E := by
          rw [rv]
          exact (h.symm _ hk).1 cx
        refine Or.inl (Or.inr (mem_image.2 ⟨e.symm ⟨k.rev, hA'⟩, mem_univ _, ?_⟩))
        simp only [hrB, hcA, Equiv.apply_symm_apply, Fin.rev_rev]
      exact Or.inr ((h.neutral k).2 ⟨cy, cx⟩)
    rw [← all, sum_union d2, sum_union d1, sum_image cAi.injOn, sum_image rBi.injOn,
      ← sum_coe_sort S]
  have Psupp : ∀ k, k ∉ boundaryY E → coeff k (uS hE) = 0 := fun k hk => by
    rw [coeff_uS]
    exact (isInput_uA hE).support k hk
  have heatP : ∀ i : Fin (N + 1), coeff i.val (hS * uS hE) - coeff i.val (uS hE)
      = ∑ a, κ (strictT N i (cA a)) * P a := by
    intro i
    rw [coeff_heat_sub, split, sum_eq_zero (s := univ) (f := fun i_1 => κ (strictT N i (rB i_1))
      * coeff (rB i_1).val (uS hE)), sum_eq_zero (s := univ) (f := fun s : S =>
        κ (strictT N i (p s)) * coeff (p s).val (uS hE)), add_zero, add_zero]
    · exact sum_congr rfl fun a _ => by rw [coeff_uS]
    · exact fun s _ => by rw [Psupp _ (pY s), mul_zero]
    · exact fun b _ => by rw [Psupp _ fun c => disj _ c (rBX b), mul_zero]
  have AP : AK *ᵥ P = χ • u := by
    funext i
    have z : (AK *ᵥ P) i = ∑ a, κ (strictT N (rB i) (cA a)) * P a := rfl
    rw [z, ← heatP, Psupp _ fun c => disj _ c (rBX i), sub_zero, Pi.smul_apply, smul_eq_mul, hu,
      Pi.single_apply]
    have c1 : (rB i).val = N ↔ i = a0 := by
      rw [← cA0, hrB]
      simp only [rv]
      have := mA _ (cAY i)
      omega
    split_ifs with c
    · rw [mul_one, c1.2 c]
    · rw [mul_zero]
      have lt : (rB i).val < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 (rB i).isLt) (mt c1.1 c)
      rw [coeff_hS_mul_uS]
      exact (isInput_uA hE).test _ (rBX i) (by rw [h.span_eq]; exact lt.ne)
  have Pval : P = χ • (AK⁻¹ *ᵥ u) := by
    rw [← mulVec_smul, ← AP, mulVec_mulVec, nonsing_inv_mul _ unitA, one_mulVec]
  have χ0 : χ ≠ 0 := by
    intro c
    have := congrFun Pval a0
    rw [c, zero_smul, Pi.zero_apply] at this
    simp only [hP, (cA0 a0).2 rfl, uA_zero] at this
    exact one_ne_zero this
  set Qh := strictHead hE N with hQh
  have Qsig : ∀ s : S, coeff (p s).val (signal hE N) = χ * q s := by
    intro s
    have lt : (p s).val < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 (p s).isLt) (pN s)
    rw [signal, map_sub, ← hQh, hQh, coeff_strictHead, ite_eq_left lt, ← coeff_hS_mul_uS hE,
      heatP]
    have z : ∑ a, κ (strictT N (p s) (cA a)) * P a = (CK *ᵥ P) s := rfl
    rw [z, Pval, mulVec_smul, Pi.smul_apply, smul_eq_mul, hq]
  set w := y * uS hE with hw
  have hH : ∀ (G : PowerSeries HField), (∀ k < N, coeff k G = coeff k (hS * uS hE)) →
      ∀ m ≤ N, coeff m (G * y) = coeff m (hS * w) := by
    intro G hG m hm
    rw [show hS * w = (hS * uS hE) * y by rw [hw]; ring, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.2 with c | c
    · rw [c, hy.head, mul_zero, mul_zero]
    · rw [hG _ (by omega)]
  have Qh_low : ∀ k < N, coeff k Qh = coeff k (hS * uS hE) := fun k hk => by
    rw [hQh, coeff_hS_uS hE hk]
  have sig_low : ∀ m ≤ N, coeff m (signal hE N * y)
      = coeff m (hS * w) - coeff m w := by
    intro m hm
    rw [signal, sub_mul, map_sub, ← hQh, hH Qh Qh_low m hm, hw, mul_comm y]
  have wA : ∀ k : Fin (N + 1), k.val ∉ boundaryY E →
      coeff k.val w = (signAt S Y k.val : HField) * coeff k.val Qh := by
    intro k hk
    rw [hw, hy.first _ (Nat.lt_succ_iff.1 k.isLt) hk, coeff_signDiag]
  have wB : ∀ b, coeff (rB b).val w = 0 := by
    intro b
    rw [wA _ fun c => disj _ c (rBX b), signAt_eq_zero h.neutral Y _ (Or.inr (rBX b)),
      Int.cast_zero, zero_mul]
  have wS : ∀ s : S, coeff (p s).val w = YK s * (χ * q s) := by
    intro s
    have z : coeff (p s).val Qh = χ * q s := by
      rw [← Qsig, signal, map_sub, ← hQh, Psupp _ (pY s), sub_zero]
    rw [wA _ (pY s), z, hp, signAt_mem s.2]
  have rows : ∀ i : Fin (N + 1), coeff i.val (hS * w) - coeff i.val w
      = ∑ a, κ (strictT N i (cA a)) * coeff (cA a).val w
        + ∑ s : S, κ (strictT N i (p s)) * (YK s * (χ * q s)) := by
    intro i
    rw [coeff_heat_sub, split, sum_eq_zero (s := univ) (f := fun i_1 => κ (strictT N i (rB i_1))
      * coeff (rB i_1).val w), add_zero]
    · exact congrArg _ (sum_congr rfl fun s _ => by rw [wS])
    · exact fun b _ => by rw [wB, mul_zero]
  set wa : Fin n → HField := fun a => coeff (cA a).val w with hwa
  set z : S → HField := fun s => YK s * (χ * q s) with hz
  have sys : AK *ᵥ wa + BK *ᵥ z = 0 := by
    funext i
    have r1 := rows (rB i)
    rw [wB, sub_zero, ← hH Qh Qh_low _ (Nat.lt_succ_iff.1 (rB i).isLt), hy.second _ (rBX i)] at r1
    exact r1.symm
  have waval : wa = -(AK⁻¹ *ᵥ (BK *ᵥ z)) := by
    have := congrArg (AK⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left sys)
    simpa only [mulVec_mulVec, nonsing_inv_mul _ unitA, one_mulVec, mulVec_neg] using this
  have Qy : ∀ s : S, coeff (p s).val (signal hE N * y) = (T *ᵥ z) s := by
    intro s
    rw [sig_low _ (Nat.lt_succ_iff.1 (p s).isLt), rows]
    have e1 : ∑ a, κ (strictT N (p s) (cA a)) * coeff (cA a).val w = (CK *ᵥ wa) s := rfl
    have e2 : ∑ t : S, κ (strictT N (p s) (p t)) * (YK t * (χ * q t)) = (DK *ᵥ z) s := rfl
    rw [e1, e2, waval, hT, sub_mulVec, mulVec_neg, mulVec_mulVec, mulVec_mulVec, Pi.neg_apply,
      Pi.sub_apply]
    ring
  have Tz : ∀ s : S, (T *ᵥ z) s = χ * ∑ t, T s t * (YK t * q t) := by
    intro s
    unfold mulVec dotProduct
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by rw [hz]; ring
  have J := Qsig ⟨j, h.mem⟩
  have R := Qsig (ρ ⟨j, h.mem⟩)
  have J2 := Qy ⟨j, h.mem⟩
  have R2 := Qy (ρ ⟨j, h.mem⟩)
  change coeff j.val (signal hE N) = _ at J
  change coeff j.rev.val (signal hE N) = _ at R
  change coeff j.val (signal hE N * y) = _ at J2
  change coeff j.rev.val (signal hE N * y) = _ at R2
  rw [J, R, J2, R2, Tz, Tz]
  linear_combination -(χ * χ) * mix

end SkewExistenceAyb
