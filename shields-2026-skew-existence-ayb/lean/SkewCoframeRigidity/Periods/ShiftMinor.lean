/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/ShiftMinor.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.Periodic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Left multiplication by `1 + b S^m P_i` in the periodic alphabet

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`, the converse direction): if the two minors agree in the
complete periodic alphabet of modulus `d`, then `d ∣ g`.

The ordinary Toeplitz matrix multiplied on the left by `1 + b S^m P_i` is a specialization of the
periodic alphabet.  The coefficient of `b` in the specialized minor of a diagram is the sum, over
`a ≡ i (mod d)`, of the strict replacements `R_D(a, M - m - a)`.  Equality of the minors therefore
makes the residue-class sums of the coefficients of every `D_t` vanish, that is, `T^d - 1`
divides `D_t`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  Polynomial Matrix

theorem coeff_one_det_add_X_smul {S : Type*} [CommRing S] {n : ℕ} (H C : Matrix (Fin n) (Fin n) S) :
    (det (H.map Polynomial.C + (Polynomial.X : S[X]) • C.map Polynomial.C)).coeff 1 =
      ∑ i, det (H.updateRow i (C i)) := by
  classical
  let f : MultilinearMap S[X] (fun _ : Fin n => Fin n → S[X]) S[X] :=
    (detRowAlternating : (Fin n → S[X]) [⋀^Fin n]→ₗ[S[X]] S[X]).toMultilinearMap
  have hfd : ∀ A : Matrix (Fin n) (Fin n) S[X], f (fun i => A i) = det A := fun A => rfl
  have h2 := f.map_add_univ (fun i => H.map Polynomial.C i)
    (fun i => (Polynomial.X : S[X]) • C.map Polynomial.C i)
  have hterm : ∀ s : Finset (Fin n),
      f (s.piecewise (fun i => H.map Polynomial.C i)
        (fun i => (Polynomial.X : S[X]) • C.map Polynomial.C i)) =
      (Polynomial.X : S[X]) ^ sᶜ.card *
        Polynomial.C (det (Matrix.of fun i => if i ∈ s then H i else C i)) := by
    intro s
    have e1 : s.piecewise (fun i => H.map Polynomial.C i)
        (fun i => (Polynomial.X : S[X]) • C.map Polynomial.C i) =
        fun i => (if i ∈ s then (1 : S[X]) else Polynomial.X) •
          (fun i => (Matrix.of (fun i => if i ∈ s then H i else C i)).map Polynomial.C i) i := by
      funext i j
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, Matrix.map_apply]
    rw [e1, f.map_smul_univ (fun i => if i ∈ s then (1 : S[X]) else Polynomial.X)
      (fun i => (Matrix.of (fun i => if i ∈ s then H i else C i)).map Polynomial.C i)]
    rw [hfd ((Matrix.of (fun i => if i ∈ s then H i else C i)).map Polynomial.C),
      show ((Matrix.of (fun i => if i ∈ s then H i else C i)).map Polynomial.C).det =
        Polynomial.C (Matrix.of (fun i => if i ∈ s then H i else C i)).det from
        (RingHom.map_det Polynomial.C _).symm]
    simp only [smul_eq_mul]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 2
    ext i; simp
  have h3 : det (H.map Polynomial.C + (Polynomial.X : S[X]) • C.map Polynomial.C) =
      ∑ s : Finset (Fin n), (Polynomial.X : S[X]) ^ sᶜ.card *
        Polynomial.C (det (Matrix.of fun i => if i ∈ s then H i else C i)) := by
    rw [← Finset.sum_congr rfl fun s _ => hterm s, ← h2]
    rfl
  rw [h3, Polynomial.finsetSum_coeff]
  have h4 : ∀ s : Finset (Fin n), ((Polynomial.X : S[X]) ^ sᶜ.card *
      Polynomial.C (det (Matrix.of fun i => if i ∈ s then H i else C i))).coeff 1 =
      if sᶜ.card = 1 then det (Matrix.of fun i => if i ∈ s then H i else C i) else 0 := by
    intro s
    rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
    split_ifs <;> first | rfl | omega | simp_all
  simp only [h4]
  rw [← Finset.sum_filter]
  have himg : Finset.filter (fun a : Finset (Fin n) => aᶜ.card = 1) Finset.univ =
      Finset.image (fun i => (Finset.univ.erase i : Finset (Fin n))) Finset.univ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
      refine ⟨i, ?_⟩
      rw [← Finset.compl_singleton, ← hi, compl_compl]
    · rintro ⟨i, rfl⟩
      rw [← Finset.compl_singleton, compl_compl]; simp
  rw [himg, Finset.sum_image (fun i _ j _ hij => by
    have := congrArg (fun t => i ∈ t) hij
    by_contra hne
    simp [hne] at this)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext j k
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem X_pow_modByMonic_sub_one {K : Type*} [CommRing K] [Nontrivial K] {d : ℕ} (hd : 0 < d) (a : ℕ) :
    (X ^ a : K[X]) %ₘ (X ^ d - 1) = X ^ (a % d) := by
  have hm : (X ^ d - 1 : K[X]).Monic := monic_X_pow_sub_one' hd
  have h1 : (X ^ a : K[X]) %ₘ (X ^ d - 1) - (X ^ (a % d) : K[X]) %ₘ (X ^ d - 1) = 0 := by
    have := (modByMonicHom (X ^ d - 1 : K[X])).map_sub (X ^ a) (X ^ (a % d))
    simp only [modByMonicHom_apply] at this
    rw [← this, Polynomial.modByMonic_eq_zero_iff_dvd hm]
    have := X_pow_sub_one_dvd_sub_mod (K := K) a d
    have e : (X ^ a - 1 : K[X]) - (X ^ (a % d) - 1) = X ^ a - X ^ (a % d) := by ring
    rwa [e] at this
  have h2 : (X ^ (a % d) : K[X]) %ₘ (X ^ d - 1) = X ^ (a % d) := by
    rw [Polynomial.modByMonic_eq_self_iff hm]
    rw [show (X ^ d - 1 : K[X]) = X ^ d - C 1 by simp, Polynomial.degree_X_pow_sub_C hd,
      Polynomial.degree_X_pow]
    exact_mod_cast Nat.mod_lt _ hd
  rwa [h2, sub_eq_zero] at h1

/-- The coefficients of the remainder modulo `T^d - 1` are the residue-class sums of the
coefficients. -/
theorem coeff_modByMonic_X_pow_sub_one {K : Type*} [CommRing K] [Nontrivial K] {d : ℕ} (hd : 0 < d)
    (f : K[X]) {N : ℕ} (hN : f.natDegree < N) {r : ℕ} (hr : r < d) :
    (f %ₘ (X ^ d - 1)).coeff r = ∑ a ∈ Finset.range N, if a % d = r then f.coeff a else 0 := by
  have hD : f = ∑ a ∈ Finset.range N, f.coeff a • (X ^ a : K[X]) := by
    conv_lhs => rw [f.as_sum_range' N hN]
    simp [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have hmod : f %ₘ (X ^ d - 1) = ∑ a ∈ Finset.range N, f.coeff a • (X ^ (a % d) : K[X]) := by
    conv_lhs => rw [hD]
    have := map_sum (modByMonicHom (X ^ d - 1 : K[X])) (fun a => f.coeff a • (X ^ a : K[X]))
      (Finset.range N)
    simp only [modByMonicHom_apply] at this
    rw [this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_modByMonic, X_pow_modByMonic_sub_one hd]
  rw [hmod, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow]
  by_cases h : a % d = r
  · simp [h]
  · simp [h, Ne.symm h]

/-- Reindexing identity between the sum over rows with a congruence condition and the sum over
`a ≡ i` of the strict replacements. -/
theorem sum_strictRep_residue {n : ℕ} (D : BetaDiagram (n + 1)) {M d m : ℕ} (hd : 0 < d)
    (hm : m ≤ M) (hrow : ∀ i, D.row i ≤ M) (hcol : ∀ j, 0 ≤ D.col j) (i : ZMod d) :
    (∑ a ∈ Finset.range (M - m + 1), if (a : ZMod d) = i then strictRep M D a (M - m - a) else 0) =
      ∑ i', if (((D.row i' - m : ℤ)) : ZMod d) = i then
        (Matrix.updateRow (fullMatrixOf (ordLetters M) D) i'
          (fun j => letterOf (ordLetters M) (D.row i' - m - D.col j))).det else 0 := by
  classical
  have e1 : ∀ a ∈ Finset.range (M - m + 1), (if (a : ZMod d) = i then strictRep M D a (M - m - a) else 0) =
      ∑ i', if ((a : ZMod d) = i ∧ D.row i' = (m : ℤ) + a) then
        (Matrix.updateRow (fullMatrixOf (ordLetters M) D) i'
          (fun j => letterOf (ordLetters M) ((a : ℤ) - D.col j))).det else 0 := by
    intro a ha
    have ha' := Finset.mem_range.1 ha
    unfold strictRep
    by_cases hc : (a : ZMod d) = i
    · simp only [hc, true_and, if_true]
      refine Finset.sum_congr rfl fun i' _ => ?_
      have : ((M : ℤ) - ((M - m - a : ℕ) : ℤ)) = (m : ℤ) + a := by omega
      rw [this]
    · simp [hc]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  by_cases hnn : 0 ≤ D.row i' - m
  · set a0 := (D.row i' - m).toNat with ha0
    have ha0z : (a0 : ℤ) = D.row i' - m := Int.toNat_of_nonneg hnn
    have ha0r : a0 ∈ Finset.range (M - m + 1) := by
      have := hrow i'; rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single a0]
    · have hcast : (((D.row i' - m : ℤ)) : ZMod d) = (a0 : ZMod d) := by
        rw [← ha0z]; simp
      rw [hcast]
      by_cases hc : (a0 : ZMod d) = i
      · rw [if_pos ⟨hc, by omega⟩, if_pos hc]
        congr 2
        funext j
        rw [ha0z]
      · rw [if_neg (fun h => hc h.1), if_neg hc]
    · intro a _ hne
      rw [if_neg]
      rintro ⟨-, hr⟩
      apply hne; omega
    · intro h; exact absurd ha0r h
  · have hz : ∀ a ∈ Finset.range (M - m + 1), (if ((a : ZMod d) = i ∧ D.row i' = (m : ℤ) + a) then
        (Matrix.updateRow (fullMatrixOf (ordLetters M) D) i'
          (fun j => letterOf (ordLetters M) ((a : ℤ) - D.col j))).det else 0) = 0 := by
      intro a _
      rw [if_neg]
      rintro ⟨-, hr⟩
      omega
    rw [Finset.sum_eq_zero hz]
    have hdet : (Matrix.updateRow (fullMatrixOf (ordLetters M) D) i'
          (fun j => letterOf (ordLetters M) (D.row i' - m - D.col j))).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero i'
      intro j
      rw [Matrix.updateRow_self]
      exact letterOf_of_neg _ (by have := hcol j; omega)
    rw [hdet]
    simp

/-- The one-parameter specialization of the periodic alphabet obtained by left multiplication of
the ordinary Toeplitz matrix by `1 + b S^m P_i`. -/
noncomputable def shiftEval (M d m : ℕ) (i : ZMod d) :
    MvPolynomial (ℕ × ZMod d) ℚ →ₐ[ℚ] (OrdRing M)[X] :=
  MvPolynomial.aeval fun v => Polynomial.C (ordLetters M v.1) + Polynomial.X *
    Polynomial.C (if m ≤ v.1 ∧ v.2 + (v.1 : ZMod d) - m = i then ordLetters M (v.1 - m) else 0)

theorem shiftEval_entry {n : ℕ} (D : BetaDiagram (n + 1)) {M d m : ℕ} (hrow : ∀ i, D.row i ≤ M)
    (hcol : ∀ j, 0 ≤ D.col j) (i : ZMod d) (i' j' : Fin (n + 1)) :
    shiftEval M d m i (periodicL d M (D.row i').toNat (D.col j').toNat) =
      Polynomial.C (letterOf (ordLetters M) (D.row i' - D.col j')) + Polynomial.X *
        Polynomial.C (if ((D.row i' - m : ℤ) : ZMod d) = i then
          letterOf (ordLetters M) (D.row i' - m - D.col j') else 0) := by
  have hr := hrow i'
  have hc := hcol j'
  have hrn : 0 ≤ D.row i' := by
    have := D.row_nonempty i'; have := hcol i'; omega
  obtain ⟨x, hx⟩ : ∃ x : ℕ, D.row i' = x := ⟨_, (Int.toNat_of_nonneg hrn).symm⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, D.col j' = y := ⟨_, (Int.toNat_of_nonneg hc).symm⟩
  have hxM : (x : ℤ) ≤ M := hx ▸ hr
  rw [hx, hy]
  simp only [Int.toNat_natCast]
  unfold periodicL
  by_cases hle : y ≤ x
  · rw [if_pos ⟨hle, by omega⟩, shiftEval, MvPolynomial.aeval_X]
    simp only
    rw [letterOf_of_nonneg _ (by omega), show ((x : ℤ) - y).toNat = x - y by omega]
    congr 3
    by_cases hm : m ≤ x - y
    · have hl : letterOf (ordLetters M) ((x : ℤ) - m - y) = ordLetters M (x - y - m) := by
        rw [letterOf_of_nonneg _ (by omega), show ((x : ℤ) - m - y).toNat = x - y - m by omega]
      rw [hl]
      have h2 : (y : ZMod d) + ((x - y : ℕ) : ZMod d) - (m : ZMod d) =
          (((x : ℤ) - m : ℤ) : ZMod d) := by
        push_cast; rw [Nat.cast_sub hle]; ring
      by_cases hcond : (((x : ℤ) - m : ℤ) : ZMod d) = i
      · rw [if_pos hcond, if_pos ⟨hm, h2.trans hcond⟩]
      · rw [if_neg hcond, if_neg]
        rintro ⟨-, h3⟩
        exact hcond (h2.symm.trans h3)
    · have hl : letterOf (ordLetters M) ((x : ℤ) - m - y) = 0 := letterOf_of_neg _ (by omega)
      rw [hl, if_neg (fun h => hm h.1)]
      simp
  · rw [if_neg (by omega), map_zero, letterOf_of_neg _ (by omega)]
    have : letterOf (ordLetters M) ((x : ℤ) - m - y) = 0 := letterOf_of_neg _ (by omega)
    rw [this]
    simp

theorem coeff_one_shiftEval_minor {n : ℕ} (D : BetaDiagram (n + 1)) {M d m : ℕ}
    (hrow : ∀ i, D.row i ≤ M) (hcol : ∀ j, 0 ≤ D.col j) (i : ZMod d) :
    (shiftEval M d m i (minorOf (periodicL d M) D)).coeff 1 =
      ∑ i', if (((D.row i' - m : ℤ)) : ZMod d) = i then
        (Matrix.updateRow (fullMatrixOf (ordLetters M) D) i'
          (fun j => letterOf (ordLetters M) (D.row i' - m - D.col j))).det else 0 := by
  classical
  set H := fullMatrixOf (ordLetters M) D with hH
  set Cm : Matrix (Fin (n + 1)) (Fin (n + 1)) (OrdRing M) := Matrix.of fun i' j' =>
    if (((D.row i' - m : ℤ)) : ZMod d) = i then
      letterOf (ordLetters M) (D.row i' - m - D.col j') else 0 with hCm
  have hmat : (Matrix.of fun i' j' : Fin (n + 1) =>
      shiftEval M d m i (periodicL d M (D.row i').toNat (D.col j').toNat)) =
      H.map Polynomial.C + (Polynomial.X : (OrdRing M)[X]) • Cm.map Polynomial.C := by
    refine Matrix.ext fun i' j' => ?_
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      hH, hCm, fullMatrixOf]
    rw [shiftEval_entry D hrow hcol i i' j']
  unfold minorOf
  rw [show shiftEval M d m i (Matrix.of fun i' j' : Fin (n + 1) =>
        periodicL d M (D.row i').toNat (D.col j').toNat).det =
      (shiftEval M d m i : MvPolynomial (ℕ × ZMod d) ℚ →+* (OrdRing M)[X])
        (Matrix.of fun i' j' : Fin (n + 1) => periodicL d M (D.row i').toNat (D.col j').toNat).det
      from rfl, RingHom.map_det]
  have : (shiftEval M d m i : MvPolynomial (ℕ × ZMod d) ℚ →+* (OrdRing M)[X]).mapMatrix
      (Matrix.of fun i' j' : Fin (n + 1) => periodicL d M (D.row i').toNat (D.col j').toNat) =
      H.map Polynomial.C + (Polynomial.X : (OrdRing M)[X]) • Cm.map Polynomial.C := by
    rw [← hmat]; rfl
  rw [this, coeff_one_det_add_X_smul]
  refine Finset.sum_congr rfl fun i' _ => ?_
  by_cases hc : (((D.row i' - m : ℤ)) : ZMod d) = i
  · have : Cm i' = fun j => letterOf (ordLetters M) (D.row i' - m - D.col j) := by
      funext j; simp only [hCm, Matrix.of_apply]; rw [if_pos hc]
    rw [if_pos hc, this]
  · rw [if_neg hc]
    apply Matrix.det_eq_zero_of_row_eq_zero i'
    intro j
    rw [Matrix.updateRow_self]
    simp only [hCm, Matrix.of_apply]
    rw [if_neg hc]

section Converse

variable {n : ℕ} {S : Setting n}

theorem row_le_of_member' {D : BetaDiagram (n + 1)} (hD : S.IsMember D) (i : Fin (n + 1)) :
    D.row i ≤ S.M := by
  have h1 : D.row i ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le i)
  have h3 := hD.span_eq
  have h4 := hD.normalized
  have h5 := D.largestLabel_pos
  unfold span at h3
  unfold BetaDiagram.largestLabel at h3 h5
  omega

/-- If the minors agree in the complete periodic alphabet of modulus `d`, every ordinary row
polynomial `D_t`, `0 ≤ t < M`, is divisible by `T^d - 1`. -/
theorem remainder_eq_zero_of_periodicMinor_eq {d : ℕ} (hd : 0 < d)
    (heq : minorOf (periodicL d S.M) S.A = minorOf (periodicL d S.M) S.B) {t : ℕ} (ht : t < S.M) :
    rowPoly S.M S.A S.B t %ₘ (X ^ d - 1 : (OrdRing S.M)[X]) = 0 := by
  have hA := fun i => row_le_of_member' (S := S) (Or.inl rfl) i
  have hB := fun i => row_le_of_member' (S := S) (Or.inr rfl) i
  have hAc := fun j => col_nonneg_of_member (S := S) (Or.inl rfl) j
  have hBc := fun j => col_nonneg_of_member (S := S) (Or.inr rfl) j
  set m := S.M - t with hm
  have hres : ∀ i : ZMod d,
      ∑ a ∈ Finset.range (t + 1), (if (a : ZMod d) = i then strictRep S.M S.B a (t - a) else 0) =
      ∑ a ∈ Finset.range (t + 1), (if (a : ZMod d) = i then strictRep S.M S.A a (t - a) else 0) := by
    intro i
    have h1 := congrArg (fun x => (shiftEval S.M d m i x).coeff 1) heq
    simp only [coeff_one_shiftEval_minor S.A hA hAc, coeff_one_shiftEval_minor S.B hB hBc] at h1
    have e : S.M - m = t := by omega
    have s1 := sum_strictRep_residue S.A (M := S.M) (d := d) (m := m) hd (by omega) hA hAc i
    have s2 := sum_strictRep_residue S.B (M := S.M) (d := d) (m := m) hd (by omega) hB hBc i
    rw [e] at s1 s2
    rw [s2, s1]
    exact h1.symm
  refine Polynomial.ext fun r => ?_
  rw [Polynomial.coeff_zero]
  by_cases hr : r < d
  · have hdeg : (rowPoly S.M S.A S.B t).natDegree < t + 1 := by
      apply Nat.lt_succ_of_le
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro a ha
      rw [coeff_rowPoly, if_neg (by omega)]
    rw [coeff_modByMonic_X_pow_sub_one hd _ hdeg hr]
    have := hres (r : ZMod d)
    rw [← sub_eq_zero] at this
    rw [← Finset.sum_sub_distrib] at this
    refine Eq.trans (Finset.sum_congr rfl fun a ha => ?_) this
    have ha' : a ≤ t := by have := Finset.mem_range.1 ha; omega
    rw [coeff_rowPoly, if_pos ha']
    have hiff : (a : ZMod d) = (r : ZMod d) ↔ a % d = r := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
    by_cases hc : a % d = r
    · have hc' : (a : ZMod d) = r := hiff.2 hc
      simp only [hc, hc', if_true]
    · have hc' : ¬ (a : ZMod d) = r := fun h => hc (hiff.1 h)
      simp only [hc, hc', if_false, sub_self]
  · have hmon := monic_X_pow_sub_one' (R := OrdRing S.M) hd
    apply Polynomial.coeff_eq_zero_of_degree_lt
    refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hmon) ?_
    rw [show (X ^ d - 1 : (OrdRing S.M)[X]) = X ^ d - C 1 by simp, Polynomial.degree_X_pow_sub_C hd]
    exact_mod_cast not_lt.1 hr

end Converse

end SkewCoframeRigidity.Periods
