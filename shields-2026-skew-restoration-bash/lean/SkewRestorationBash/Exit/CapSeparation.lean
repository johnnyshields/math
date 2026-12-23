/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CondensationMinors
import SkewRestorationBash.Exit.SingleFaithfulBridge
import SkewRestorationBash.Exit.SingleFaithfulMonicEq
import SkewRestorationBash.Exit.SingleFaithfulDeriv
import SkewRestorationBash.Exit.SingleFaithfulBar
import SkewRestorationBash.Exit.SingleHprodRaws
import SkewRestorationBash.Exit.MultipleTriangularFrame


/-!
# Modular cap separation

`cap_separation` is `hi:cap-separation` for one block `Y` of a connected normalized board `H`
(`CondData`, see `CondensationMinors`), and `cap_separation_determined` is its consequence that the
original whole determines the cap pair.  `f = s_Y` occurs once in `κ_H` when it does not divide
`L_- L_+`; the maximality of the span of `f` is not used.  Over a residue map modulo `f`
(`Faithful.Residue`, with the canonical `residueOfPrime`):

* `-s̄_H / (∂̄_{h_S} f · ḡ) = χ̄_P χ̄_Q` for every `g` with `∂_{h_N} s_H = f g`, from the
  condensation identity and the signed top derivatives `∂_{h_N} s_B = (-1)^{r-1} κ_B`;
* each cap factor `χ̄_B = s̄_B / ∂̄ s_B` is `h̄_{N_B} + q_B` with `q_B` in the field `lowerField` of
  fractions of the images of the polynomials in the raws below `N_B`, and the monic polynomial
  `X + q_B` is irreducible over that field (`IsMonicPrimeCap`);
* the raw `h̄_n` of a prime `f` free of `h_n` satisfies no nonzero quadratic equation over the lower
  field (`raw_not_quadratic`), which gives `capPair_unique`: the unordered pair of cap factors, with
  its unordered pair of indices, is determined by the product;
* `N_P = x_b` and `N - N_Q = y_a`, so the closed interval `[y_a, x_b]` is determined up to the
  reflection `x ↦ N - x`.

`capExample_separation` is a block with no exterior windows.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  MvPolynomial

theorem schur_eq_profile {n : ℕ} (D : BetaDiagram (n + 1)) (hc : D.Connected) (hn : IsNorm D) :
    ∃ P : SkewGluing.Profile n, P.xi = D.row ∧ P.zeta = D.col ∧ D.schur = P.schur := by
  obtain ⟨P, hx, hz⟩ := exists_profile_of_beta D hc hn
  refine ⟨P, hx, hz, ?_⟩
  rw [← profileBetaDiagram_schur']
  congr 1
  obtain ⟨r, c, h1, h2, h3⟩ := D
  simp only at hx hz
  subst hx hz
  rfl

theorem pderiv_board_top {n : ℕ} (D : BetaDiagram (n + 1)) (hc : D.Connected) (hn : IsNorm D)
    (N : ℕ+) (hN : ((N : ℕ) : ℤ) = D.row 0) :
    pderiv N D.schur = (-1 : Lambda) ^ n * kappa D := by
  obtain ⟨P, hx, hz, hs⟩ := schur_eq_profile D hc hn
  rw [hs, SkewRibbonPeriod.pderiv_schur_top P N (by rw [P.zeta_last, sub_zero, hx]; exact hN)]
  congr 1
  unfold kappa DD
  have e : rawMatrix hh (fun k : Fin n => rowSeq D ((fun k => k) k.val))
      (fun k : Fin n => colSeq D ((fun k => k + 1) k.val)) =
      (Matrix.of fun i j : Fin n => hh (P.xi i.succ - P.zeta j.castSucc)).submatrix
        Fin.rev Fin.rev := by
    ext i j
    simp only [rawMatrix, Matrix.of_apply, Matrix.submatrix_apply]
    rw [rowSeq_apply D i.val (by omega), colSeq_apply D (j.val + 1) (by omega), hx, hz]
    have h1 : (⟨n - i.val, by omega⟩ : Fin (n + 1)) = (Fin.rev i).succ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    have h2 : (⟨n - (j.val + 1), by omega⟩ : Fin (n + 1)) = (Fin.rev j).castSucc :=
      Fin.ext (by simp [Fin.val_rev])
    rw [h1, h2]
  rw [e]
  exact (Matrix.det_submatrix_equiv_self Fin.revPerm
    (Matrix.of fun i j : Fin n => hh (P.xi i.succ - P.zeta j.castSucc))).symm


theorem schur_ne_zero_board {n : ℕ} (D : BetaDiagram (n + 1)) : D.schur ≠ 0 := D.schur_ne_zero

namespace CondData

variable {u q w : ℕ} (d : CondData u q w)

theorem Y_schur_prime : Prime d.Y.schur := (d.Y.schur_irreducible d.Y_conn).prime

/-- The whole of the block is prime to its own proper determinant. -/
theorem not_dvd_kappa_Y (NS : ℕ+) (hNS : ((NS : ℕ) : ℤ) = d.Y.row 0) :
    ¬ d.Y.schur ∣ kappa d.Y := by
  intro h
  obtain ⟨P, hx, hz, hs⟩ := schur_eq_profile d.Y d.Y_conn d.Y_norm
  have hd := Faithful.whole_not_dvd_top_derivative P NS (by rw [hx]; exact hNS)
  rw [← hs, pderiv_board_top d.Y d.Y_conn d.Y_norm NS hNS] at hd
  apply hd
  exact Dvd.dvd.mul_left h _


/-- The signed top derivatives of the five boards. -/
theorem top_derivs (NH NP NQ NS : ℕ+) (hNH : ((NH : ℕ) : ℤ) = d.H.row 0)
    (hNP : ((NP : ℕ) : ℤ) = d.P.row 0) (hNQ : ((NQ : ℕ) : ℤ) = d.Q.row 0)
    (hNS : ((NS : ℕ) : ℤ) = d.Y.row 0) :
    pderiv NH d.H.schur = (-1 : Lambda) ^ (u + q + w + 1) * (d.Lminus * d.Y.schur * d.Lplus) ∧
      pderiv NS d.Y.schur = (-1 : Lambda) ^ q * kappa d.Y ∧
      pderiv NP d.P.schur = (-1 : Lambda) ^ (u + q) * (d.Lminus * kappa d.Y) ∧
      pderiv NQ d.Q.schur = (-1 : Lambda) ^ (q + w) * (kappa d.Y * d.Lplus) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pderiv_board_top d.H d.conn d.norm NH hNH, d.kappa_H]
  · rw [pderiv_board_top d.Y d.Y_conn d.Y_norm NS hNS]
  · rw [pderiv_board_top d.P d.P_conn d.P_norm NP hNP, d.kappa_P]
  · rw [pderiv_board_top d.Q d.Q_conn d.Q_norm NQ hNQ, d.kappa_Q]


/-- **The modular cap factorization** (`hi:cap-factor`).  If the block `f = s_Y` occurs once in
`κ_H` (that is, `f` does not divide `L_- L_+`), then for every residue map modulo `f` and every `g`
with `∂_{h_N} s_H = f g`,
`-s̄_H / (∂̄_{h_S} f · ḡ) = χ̄_P χ̄_Q`, where `χ_B = s_B / ∂_{h_{N_B}} s_B`, and all the
denominators are nonzero. -/
theorem cap_factor_identity (hf : ¬ d.Y.schur ∣ d.Lminus * d.Lplus) {F : Type*} [Field F]
    (res : Faithful.Residue (F := F) d.Y.schur) (NH NP NQ NS : ℕ+)
    (hNH : ((NH : ℕ) : ℤ) = d.H.row 0) (hNP : ((NP : ℕ) : ℤ) = d.P.row 0)
    (hNQ : ((NQ : ℕ) : ℤ) = d.Q.row 0) (hNS : ((NS : ℕ) : ℤ) = d.Y.row 0)
    (g : Lambda) (hg : pderiv NH d.H.schur = d.Y.schur * g) :
    res.bar (pderiv NS d.Y.schur) ≠ 0 ∧ res.bar g ≠ 0 ∧
      res.bar (pderiv NP d.P.schur) ≠ 0 ∧ res.bar (pderiv NQ d.Q.schur) ≠ 0 ∧
      -(res.bar d.H.schur) / (res.bar (pderiv NS d.Y.schur) * res.bar g) =
        res.bar d.P.schur / res.bar (pderiv NP d.P.schur) *
          (res.bar d.Q.schur / res.bar (pderiv NQ d.Q.schur)) := by
  obtain ⟨hH, hS, hP, hQ⟩ := d.top_derivs NH NP NQ NS hNH hNP hNQ hNS
  have hfp := d.Y_schur_prime
  have hf0 := hfp.ne_zero
  have hg' : g = (-1 : Lambda) ^ (u + q + w + 1) * (d.Lminus * d.Lplus) := by
    apply mul_left_cancel₀ hf0
    rw [← hg, hH]; ring
  have hL1 : ¬ d.Y.schur ∣ d.Lminus := fun h => hf (Dvd.dvd.mul_right h _)
  have hL2 : ¬ d.Y.schur ∣ d.Lplus := fun h => hf (Dvd.dvd.mul_left h _)
  have hk : ¬ d.Y.schur ∣ kappa d.Y := d.not_dvd_kappa_Y NS hNS
  have hbar : ∀ x : Lambda, ¬ d.Y.schur ∣ x → res.bar x ≠ 0 := fun x hx h => hx ((res.ker x).mp h)
  have a1 := hbar _ hL1
  have a2 := hbar _ hL2
  have a3 := hbar _ hk
  have hsign : ∀ n : ℕ, res.bar ((-1 : Lambda) ^ n) = (-1 : F) ^ n := fun n => by simp
  have hDJ : res.bar d.P.schur * res.bar d.Q.schur = res.bar (kappa d.Y) * res.bar d.H.schur := by
    have := congrArg res.bar d.DJ
    rw [map_mul, map_add, map_mul, map_mul, (res.ker _).mpr dvd_rfl, zero_mul, add_zero] at this
    exact this
  have sgn1 : ((-1 : F) ^ q) * ((-1 : F) ^ q) = 1 := by rw [← mul_pow]; simp
  have e1 : res.bar (pderiv NS d.Y.schur) = (-1 : F) ^ q * res.bar (kappa d.Y) := by
    rw [hS, map_mul, hsign]
  have e2 : res.bar g = (-1 : F) ^ (u + q + w + 1) * (res.bar d.Lminus * res.bar d.Lplus) := by
    rw [hg', map_mul, map_mul, hsign]
  have e3 : res.bar (pderiv NP d.P.schur) =
      (-1 : F) ^ (u + q) * (res.bar d.Lminus * res.bar (kappa d.Y)) := by
    rw [hP, map_mul, map_mul, hsign]
  have e4 : res.bar (pderiv NQ d.Q.schur) =
      (-1 : F) ^ (q + w) * (res.bar (kappa d.Y) * res.bar d.Lplus) := by
    rw [hQ, map_mul, map_mul, hsign]
  have n1 : (-1 : F) ^ q ≠ 0 := pow_ne_zero _ (by simp)
  have n2 : (-1 : F) ^ (u + q + w + 1) ≠ 0 := pow_ne_zero _ (by simp)
  have n3 : (-1 : F) ^ (u + q) ≠ 0 := pow_ne_zero _ (by simp)
  have n4 : (-1 : F) ^ (q + w) ≠ 0 := pow_ne_zero _ (by simp)
  refine ⟨by rw [e1]; exact mul_ne_zero n1 a3, by rw [e2]; exact mul_ne_zero n2 (mul_ne_zero a1 a2),
    by rw [e3]; exact mul_ne_zero n3 (mul_ne_zero a1 a3),
    by rw [e4]; exact mul_ne_zero n4 (mul_ne_zero a3 a2), ?_⟩
  rw [e1, e2, e3, e4]
  have s1 : (-1 : F) ^ (u + q + w + 1) = -((-1 : F) ^ u * (-1 : F) ^ q * (-1 : F) ^ w) := by
    rw [pow_succ, pow_add, pow_add]; ring
  have s2 : (-1 : F) ^ (u + q) = (-1 : F) ^ u * (-1 : F) ^ q := pow_add _ _ _
  have s3 : (-1 : F) ^ (q + w) = (-1 : F) ^ q * (-1 : F) ^ w := pow_add _ _ _
  have su : ((-1 : F) ^ u) * ((-1 : F) ^ u) = 1 := by rw [← mul_pow]; simp
  have sw : ((-1 : F) ^ w) * ((-1 : F) ^ w) = 1 := by rw [← mul_pow]; simp
  rw [s1, s2, s3]
  have nu : (-1 : F) ^ u ≠ 0 := pow_ne_zero _ (by simp)
  have nw : (-1 : F) ^ w ≠ 0 := pow_ne_zero _ (by simp)
  field_simp
  linear_combination (-1 : F) * hDJ

end CondData

theorem mem_rawsBelow_iff (d : ℕ) (v : ℕ+) : v ∈ rawsBelow d ↔ (v : ℕ) < d := by
  unfold rawsBelow
  constructor
  · intro h
    obtain ⟨n, hn, hnz⟩ := Finset.mem_image.mp h
    have h1 := Finset.mem_Icc.mp hn
    have h2 := congrArg PNat.val hnz
    have h4 : (n.toPNat' : ℕ) = n := by simp [Nat.toPNat'_coe]; omega
    rw [h4] at h2
    omega
  · intro h
    exact Finset.mem_image.mpr ⟨(v : ℕ), Finset.mem_Icc.mpr ⟨v.pos, by omega⟩, by simp⟩

/-- **The whole of a board is degree one in its top raw**: `s_B = h_N · ∂_{h_N} s_B + c` with
`∂_{h_N} s_B` and `c` free of every raw `h_i`, `i ≥ N`. -/
theorem schur_top_decomp {n : ℕ} (D : BetaDiagram (n + 1)) (hc : D.Connected) (hn : IsNorm D)
    (N : ℕ+) (hN : ((N : ℕ) : ℤ) = D.row 0) :
    ∃ c : Lambda, D.schur = X N * pderiv N D.schur + c ∧ c.vars ⊆ rawsBelow N ∧
      (pderiv N D.schur).vars ⊆ rawsBelow N := by
  obtain ⟨P, hx, hz, hs⟩ := schur_eq_profile D hc hn
  have hNP : ((N : ℕ) : ℤ) = P.xi 0 := by rw [hx]; exact hN
  have hav : (pderiv N D.schur).vars ⊆ rawsBelow N := by
    rw [hs]; exact profile_top_deriv_vars P N hNP
  have hsv : D.schur.vars ⊆ rawsBelow ((N : ℕ) + 1) := by
    rw [hs]; exact profile_schur_vars P N hNP
  refine ⟨D.schur - X N * pderiv N D.schur, by ring, ?_, hav⟩
  have h2 : pderiv N (pderiv N D.schur) = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun h => notMem_rawsBelow N N le_rfl (hav h))
  have h0 : pderiv N (D.schur - X N * pderiv N D.schur) = 0 := by
    rw [map_sub, Derivation.leibniz, pderiv_X_self, h2]
    simp
  have hnv := notMem_vars_of_pderiv_eq_zero h0
  intro v hv
  have hv' := MvPolynomial.vars_sub_subset (p := D.schur) (q := X N * pderiv N D.schur) hv
  have hsub : v ∈ rawsBelow ((N : ℕ) + 1) := by
    rcases Finset.mem_union.mp hv' with h | h
    · exact hsv h
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h) with h | h
      · have : v = N := by
          have h' : v ∈ (X N : MvPolynomial ℕ+ ℚ).vars := h
          rw [MvPolynomial.vars_X] at h'
          simpa using h'
        subst this
        exact (mem_rawsBelow_iff _ _).mpr (by omega)
      · have := hav h
        rw [mem_rawsBelow_iff] at this ⊢
        omega
  rw [mem_rawsBelow_iff] at hsub ⊢
  have hne : v ≠ N := fun h => hnv (h ▸ hv)
  have : (v : ℕ) ≠ (N : ℕ) := fun h => hne (PNat.coe_injective h)
  omega


/-- The substitution `h_n ↦ 0`. -/
noncomputable def killRaw (n : ℕ+) : Lambda →ₐ[ℚ] Lambda :=
  MvPolynomial.aeval (fun i => if i = n then (0 : Lambda) else X i)

theorem killRaw_eq_self {n : ℕ+} {p : Lambda} (h : n ∉ p.vars) : killRaw n p = p := by
  have hp : p ∈ MvPolynomial.supported ℚ ({n}ᶜ : Set ℕ+) := by
    rw [MvPolynomial.mem_supported]
    intro v hv
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    exact h hv
  rw [MvPolynomial.supported_eq_adjoin_X] at hp
  have : Algebra.adjoin ℚ (X '' ({n}ᶜ : Set ℕ+)) ≤
      AlgHom.equalizer (killRaw n) (AlgHom.id ℚ Lambda) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, hi, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hi
    simp [killRaw, hi]
  exact this hp

theorem killRaw_X (n : ℕ+) : killRaw n (X n) = 0 := by simp [killRaw]

theorem not_dvd_X {f : Lambda} (hf : Prime f) {n : ℕ+} (hn : n ∉ f.vars) : ¬ f ∣ X n := by
  rintro ⟨g, hg⟩
  have hf0 := hf.ne_zero
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hdeg := totalDegree_mul_of_isDomain hf0 hg0
  rw [← hg, totalDegree_X] at hdeg
  have h01 : f.totalDegree = 0 ∨ f.totalDegree = 1 := by omega
  rcases h01 with h | h
  · obtain ⟨a, ha⟩ : ∃ a, f = C a := ⟨_, (totalDegree_eq_zero_iff_eq_C.mp h)⟩
    have : a ≠ 0 := by rintro rfl; simp at ha; exact hf0 ha
    exact hf.not_isUnit (ha ▸ (IsUnit.map C (isUnit_iff_ne_zero.mpr this)))
  · have hg' : g.totalDegree = 0 := by omega
    obtain ⟨c, hc⟩ : ∃ c, g = C c := ⟨_, (totalDegree_eq_zero_iff_eq_C.mp hg')⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hg0 hc
    have : f = C c⁻¹ * X n := by
      have : X n = f * C c := by rw [hg, hc]
      calc f = f * C c * C c⁻¹ := by rw [mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, mul_one]
        _ = C c⁻¹ * X n := by rw [← this]; ring
    apply hn
    rw [this, vars_C_mul _ (inv_ne_zero hc0), vars_X]
    simp


/-- If `f` is prime and free of `h_n`, and `f` divides a quadratic in `h_n` whose coefficients are
free of `h_n`, then `f` divides every coefficient. -/
theorem dvd_quadratic_coeffs {f : Lambda} (hf : Prime f) {n : ℕ+} (hn : n ∉ f.vars)
    {a₀ a₁ a₂ : Lambda} (h0 : n ∉ a₀.vars) (h1 : n ∉ a₁.vars)
    (hd : f ∣ a₀ + a₁ * X n + a₂ * X n ^ 2) : f ∣ a₀ ∧ f ∣ a₁ ∧ f ∣ a₂ := by
  have hX := not_dvd_X hf hn
  have hk : ∀ g : Lambda, f ∣ g → f ∣ killRaw n g := fun g hg => by
    have := map_dvd (killRaw n) hg
    rwa [killRaw_eq_self hn] at this
  have e0 : f ∣ a₀ := by
    have := hk _ hd
    simpa [map_add, map_mul, map_pow, killRaw_X, killRaw_eq_self h0] using this
  have hd1 : f ∣ X n * (a₁ + a₂ * X n) := by
    have : X n * (a₁ + a₂ * X n) = (a₀ + a₁ * X n + a₂ * X n ^ 2) - a₀ := by ring
    rw [this]; exact dvd_sub hd e0
  have hd1' : f ∣ a₁ + a₂ * X n := by
    rcases hf.dvd_or_dvd hd1 with h | h
    · exact absurd h hX
    · exact h
  have e1 : f ∣ a₁ := by
    have := hk _ hd1'
    simpa [map_add, map_mul, killRaw_X, killRaw_eq_self h1] using this
  have hd2 : f ∣ X n * a₂ := by
    have : X n * a₂ = (a₁ + a₂ * X n) - a₁ := by ring
    rw [this]; exact dvd_sub hd1' e1
  have e2 : f ∣ a₂ := by
    rcases hf.dvd_or_dvd hd2 with h | h
    · exact absurd h hX
    · exact h
  exact ⟨e0, e1, e2⟩

variable {F : Type*} [Field F]

/-- The field of fractions of the image of the polynomials in the raws below `n`. -/
def lowerField {f : Lambda} (res : Faithful.Residue (F := F) f) (n : ℕ) : Subfield F where
  carrier := {z | ∃ a b : Lambda, a.vars ⊆ rawsBelow n ∧ b.vars ⊆ rawsBelow n ∧
    res.bar b ≠ 0 ∧ z = res.bar a / res.bar b}
  mul_mem' := by
    rintro x y ⟨a, b, ha, hb, hb0, rfl⟩ ⟨a', b', ha', hb', hb0', rfl⟩
    refine ⟨a * a', b * b', (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ha ha'),
      (MvPolynomial.vars_mul _ _).trans (Finset.union_subset hb hb'), ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hb0 hb0'
    · rw [map_mul, map_mul]; field_simp
  one_mem' := ⟨1, 1, by simp, by simp, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, ha, hb, hb0, rfl⟩ ⟨a', b', ha', hb', hb0', rfl⟩
    refine ⟨a * b' + a' * b, b * b',
      (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset ha hb'))
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset ha' hb))),
      (MvPolynomial.vars_mul _ _).trans (Finset.union_subset hb hb'), ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hb0 hb0'
    · simp only [map_add, map_mul]; field_simp
  zero_mem' := ⟨0, 1, by simp, by simp, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨a, b, ha, hb, hb0, rfl⟩
    refine ⟨-a, b, by simpa using ha, hb, hb0, ?_⟩
    simp [neg_div]
  inv_mem' := by
    rintro x ⟨a, b, ha, hb, hb0, rfl⟩
    by_cases h : res.bar a = 0
    · exact ⟨0, 1, by simp, by simp, by simp, by simp [h]⟩
    · exact ⟨b, a, hb, ha, h, by simp [inv_div]⟩

theorem bar_mem_lowerField {f : Lambda} (res : Faithful.Residue (F := F) f) {n : ℕ} {a : Lambda}
    (ha : a.vars ⊆ rawsBelow n) : res.bar a ∈ lowerField res n :=
  ⟨a, 1, ha, by simp, by simp, by simp⟩

theorem lowerField_mono {f : Lambda} (res : Faithful.Residue (F := F) f) {n m : ℕ} (h : n ≤ m) :
    lowerField res n ≤ lowerField res m := by
  rintro z ⟨a, b, ha, hb, hb0, rfl⟩
  refine ⟨a, b, ha.trans ?_, hb.trans ?_, hb0, rfl⟩ <;>
  · intro v hv
    rw [mem_rawsBelow_iff] at hv ⊢
    omega


/-- **The raw `h_n` is not quadratic over the lower field.**  For a prime `f` free of `h_n`, the
image of `h_n` modulo `f` satisfies no nonzero quadratic equation over the field of fractions of the
images of the lower raws. -/
theorem raw_not_quadratic {f : Lambda} (hf : Prime f) (res : Faithful.Residue (F := F) f)
    {n : ℕ+} (hn : n ∉ f.vars) {z₀ z₁ z₂ : F} (h0 : z₀ ∈ lowerField res n)
    (h1 : z₁ ∈ lowerField res n) (h2 : z₂ ∈ lowerField res n)
    (h : z₀ + z₁ * res.bar (X n) + z₂ * res.bar (X n) ^ 2 = 0) :
    z₀ = 0 ∧ z₁ = 0 ∧ z₂ = 0 := by
  obtain ⟨a₀, b₀, ha₀, hb₀, hb0₀, rfl⟩ := h0
  obtain ⟨a₁, b₁, ha₁, hb₁, hb0₁, rfl⟩ := h1
  obtain ⟨a₂, b₂, ha₂, hb₂, hb0₂, rfl⟩ := h2
  have hnv : ∀ {p : Lambda}, p.vars ⊆ rawsBelow n → n ∉ p.vars := fun {p} hp hm => by
    have := hp hm
    rw [mem_rawsBelow_iff] at this
    omega
  have hvm : ∀ {p q : Lambda}, p.vars ⊆ rawsBelow n → q.vars ⊆ rawsBelow n →
      (p * q).vars ⊆ rawsBelow n := fun hp hq =>
    (MvPolynomial.vars_mul _ _).trans (Finset.union_subset hp hq)
  have hd : f ∣ a₀ * b₁ * b₂ + (a₁ * b₀ * b₂) * X n + (a₂ * b₀ * b₁) * X n ^ 2 := by
    rw [← res.ker]
    simp only [map_add, map_mul, map_pow]
    have e : res.bar a₀ / res.bar b₀ + res.bar a₁ / res.bar b₁ * res.bar (X n) +
        res.bar a₂ / res.bar b₂ * res.bar (X n) ^ 2 = 0 := h
    field_simp at e
    linear_combination e
  obtain ⟨d0, d1, d2⟩ := dvd_quadratic_coeffs hf hn
    (hnv (hvm (hvm ha₀ hb₁) hb₂)) (hnv (hvm (hvm ha₁ hb₀) hb₂)) hd
  have z0 : res.bar a₀ = 0 := by
    have := (res.ker (a₀ * b₁ * b₂)).mpr d0
    simpa [map_mul, hb0₁, hb0₂] using this
  have z1 : res.bar a₁ = 0 := by
    have := (res.ker (a₁ * b₀ * b₂)).mpr d1
    simpa [map_mul, hb0₀, hb0₂] using this
  have z2 : res.bar a₂ = 0 := by
    have := (res.ker (a₂ * b₀ * b₁)).mpr d2
    simpa [map_mul, hb0₀, hb0₁] using this
  exact ⟨by rw [z0]; simp, by rw [z1]; simp, by rw [z2]; simp⟩


/-- A cap factor of index `a`: `h_a + q` with `q` in the field of lower raws. -/
def CapFactor {f : Lambda} (res : Faithful.Residue (F := F) f) (a : ℕ+) (x : F) : Prop :=
  ∃ q ∈ lowerField res a, x = res.bar (X a) + q

section Unique

variable {f : Lambda} (hf : Prime f) (res : Faithful.Residue (F := F) f) {S : ℕ}
  (hfree : ∀ n : ℕ+, S < (n : ℕ) → n ∉ f.vars)

theorem raw_mem_lowerField {i : ℕ+} {m : ℕ} (h : (i : ℕ) < m) :
    res.bar (X i) ∈ lowerField res m :=
  bar_mem_lowerField res (by
    rw [MvPolynomial.vars_X]
    intro v hv
    simp only [Finset.mem_singleton] at hv
    subst hv
    exact (mem_rawsBelow_iff _ _).mpr h)

theorem capFactor_mem_of_lt {a : ℕ+} {x : F} (hx : CapFactor res a x) {m : ℕ} (h : (a : ℕ) < m) :
    x ∈ lowerField res m := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact add_mem (raw_mem_lowerField res h) (lowerField_mono res h.le hq)

include hf hfree in
theorem capFactor_not_mem {a : ℕ+} (ha : S < (a : ℕ)) {x : F} (hx : CapFactor res a x) :
    x ∉ lowerField res a := by
  obtain ⟨q, hq, rfl⟩ := hx
  intro hm
  have ht : res.bar (X a) ∈ lowerField res a := by
    have := sub_mem hm hq
    simpa using this
  have := raw_not_quadratic hf res (hfree a ha) (z₀ := -res.bar (X a)) (z₁ := 1) (z₂ := 0)
    (neg_mem ht) (one_mem _) (zero_mem _) (by ring)
  exact one_ne_zero this.2.1

include hf hfree in
theorem capFactor_ne_zero {a : ℕ+} (ha : S < (a : ℕ)) {x : F} (hx : CapFactor res a x) : x ≠ 0 :=
  fun h => capFactor_not_mem hf res hfree ha hx (h ▸ zero_mem _)

include hf hfree in
/-- The leading index: no cap factor of the larger pair can have an index above all the others. -/
theorem capPair_leading {a b a' b' : ℕ+} (ha : S < (a : ℕ)) (hb : S < (b : ℕ))
    (hba : (b : ℕ) ≤ a) (haa' : (a' : ℕ) < a) (hba' : (b' : ℕ) < a) {x y x' y' : F}
    (hx : CapFactor res a x) (hy : CapFactor res b y) (hx' : CapFactor res a' x')
    (hy' : CapFactor res b' y') (h : x * y = x' * y') : False := by
  have hx'm := capFactor_mem_of_lt res hx' haa'
  have hy'm := capFactor_mem_of_lt res hy' hba'
  have hprod : x' * y' ∈ lowerField res a := mul_mem hx'm hy'm
  rcases Nat.lt_or_ge (b : ℕ) a with hlt | hge
  · have hym := capFactor_mem_of_lt res hy hlt
    have hy0 := capFactor_ne_zero hf res hfree hb hy
    have : x ∈ lowerField res a := by
      have h2 : x = x' * y' / y := by
        field_simp; rw [h]
      rw [h2]; exact div_mem hprod hym
    exact capFactor_not_mem hf res hfree ha hx this
  · have hba : (b : ℕ) = a := le_antisymm hba hge
    have hbeq : b = a := PNat.coe_injective hba
    subst hbeq
    obtain ⟨q1, hq1, rfl⟩ := hx
    obtain ⟨q2, hq2, rfl⟩ := hy
    have := raw_not_quadratic hf res (hfree b ha) (z₀ := q1 * q2 - x' * y') (z₁ := q1 + q2)
      (z₂ := 1) (sub_mem (mul_mem hq1 hq2) hprod) (add_mem hq1 hq2) (one_mem _) (by
        linear_combination h)
    exact one_ne_zero this.2.2


include hf hfree in
/-- The unordered pair of cap factors is determined by the product: ordered form. -/
theorem capPair_unique_ordered {a b a' b' : ℕ+} (ha : S < (a : ℕ)) (hb : S < (b : ℕ))
    (ha' : S < (a' : ℕ)) (hb' : S < (b' : ℕ)) (hba : (b : ℕ) ≤ a) (hba' : (b' : ℕ) ≤ a')
    {x y x' y' : F} (hx : CapFactor res a x) (hy : CapFactor res b y)
    (hx' : CapFactor res a' x') (hy' : CapFactor res b' y') (h : x * y = x' * y') :
    (a = a' ∧ b = b' ∧ x = x' ∧ y = y') ∨ (a = b' ∧ b = a' ∧ x = y' ∧ y = x') := by
  have haa : a = a' := by
    rcases lt_trichotomy (a : ℕ) a' with hlt | heq | hgt
    · exact (capPair_leading hf res hfree ha' hb' hba' hlt (hba.trans_lt hlt) hx' hy' hx hy
        h.symm).elim
    · exact PNat.coe_injective heq
    · exact (capPair_leading hf res hfree ha hb hba hgt (hba'.trans_lt hgt) hx hy hx' hy' h).elim
  subst haa
  rcases Nat.lt_or_ge (b : ℕ) a with hlt | hge <;> rcases Nat.lt_or_ge (b' : ℕ) a with hlt' | hge'
  · -- both seconds are below the leading index
    left
    have hym := capFactor_mem_of_lt res hy hlt
    have hy'm := capFactor_mem_of_lt res hy' hlt'
    have hy0 := capFactor_ne_zero hf res hfree hb hy
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨q', hq', rfl⟩ := hx'
    have hyy : y = y' := by
      have := raw_not_quadratic hf res (hfree a ha) (z₀ := q * y - q' * y') (z₁ := y - y')
        (z₂ := 0) (sub_mem (mul_mem hq hym) (mul_mem hq' hy'm)) (sub_mem hym hy'm) (zero_mem _)
        (by linear_combination h)
      exact sub_eq_zero.mp this.2.1
    subst hyy
    have hqq : q = q' := by
      have : (q - q') * y = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · exact sub_eq_zero.mp h1
      · exact absurd h1 hy0
    subst hqq
    have hbb : b = b' := by
      rcases lt_trichotomy (b : ℕ) b' with hl | he | hg
      · exact (capFactor_not_mem hf res hfree hb' hy'
          (capFactor_mem_of_lt res hy hl)).elim
      · exact PNat.coe_injective he
      · exact (capFactor_not_mem hf res hfree hb hy
          (capFactor_mem_of_lt res hy' hg)).elim
    exact ⟨rfl, hbb, rfl, rfl⟩
  · -- the second pair has two leading factors
    exfalso
    have hb'a : b' = a := PNat.coe_injective (le_antisymm hba' hge')
    subst hb'a
    have hym := capFactor_mem_of_lt res hy hlt
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨q', hq', rfl⟩ := hx'
    obtain ⟨q'', hq'', rfl⟩ := hy'
    have := raw_not_quadratic hf res (hfree b' ha) (z₀ := q' * q'' - q * y)
      (z₁ := q' + q'' - y) (z₂ := 1) (sub_mem (mul_mem hq' hq'') (mul_mem hq hym))
      (sub_mem (add_mem hq' hq'') hym) (one_mem _) (by linear_combination (-1 : F) * h)
    exact one_ne_zero this.2.2
  · -- the first pair has two leading factors
    exfalso
    have hba2 : b = a := PNat.coe_injective (le_antisymm hba hge)
    subst hba2
    have hy'm := capFactor_mem_of_lt res hy' hlt'
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨q', hq', rfl⟩ := hx'
    obtain ⟨q'', hq'', rfl⟩ := hy
    have := raw_not_quadratic hf res (hfree b ha) (z₀ := q * q'' - q' * y')
      (z₁ := q + q'' - y') (z₂ := 1) (sub_mem (mul_mem hq hq'') (mul_mem hq' hy'm))
      (sub_mem (add_mem hq hq'') hy'm) (one_mem _) (by linear_combination h)
    exact one_ne_zero this.2.2
  · -- all four are leading
    have hba2 : b = a := PNat.coe_injective (le_antisymm hba hge)
    have hb'a : b' = a := PNat.coe_injective (le_antisymm hba' hge')
    subst hba2
    subst hb'a
    obtain ⟨q1, hq1, rfl⟩ := hx
    obtain ⟨q3, hq3, rfl⟩ := hx'
    obtain ⟨q2, hq2, rfl⟩ := hy
    obtain ⟨q4, hq4, rfl⟩ := hy'
    have := raw_not_quadratic hf res (hfree _ ha) (z₀ := q1 * q2 - q3 * q4)
      (z₁ := q1 + q2 - q3 - q4) (z₂ := 0) (sub_mem (mul_mem hq1 hq2) (mul_mem hq3 hq4))
      (sub_mem (sub_mem (add_mem hq1 hq2) hq3) hq4) (zero_mem _) (by linear_combination h)
    obtain ⟨h0, h1, -⟩ := this
    have hprod : (q1 - q3) * (q1 - q4) = 0 := by
      linear_combination (-1 : F) * h0 + q1 * h1
    rcases mul_eq_zero.mp hprod with e | e
    · left
      have e1 : q1 = q3 := sub_eq_zero.mp e
      subst e1
      have e2 : q2 = q4 := by linear_combination h1
      subst e2
      exact ⟨rfl, rfl, rfl, rfl⟩
    · right
      have e1 : q1 = q4 := sub_eq_zero.mp e
      subst e1
      have e2 : q2 = q3 := by linear_combination h1
      subst e2
      exact ⟨rfl, rfl, by ring, by ring⟩

include hf hfree in
/-- **The unordered pair of cap factors is determined by its product.** -/
theorem capPair_unique {a b a' b' : ℕ+} (ha : S < (a : ℕ)) (hb : S < (b : ℕ))
    (ha' : S < (a' : ℕ)) (hb' : S < (b' : ℕ)) {x y x' y' : F} (hx : CapFactor res a x)
    (hy : CapFactor res b y) (hx' : CapFactor res a' x') (hy' : CapFactor res b' y')
    (h : x * y = x' * y') :
    (a = a' ∧ b = b' ∧ x = x' ∧ y = y') ∨ (a = b' ∧ b = a' ∧ x = y' ∧ y = x') := by
  have key := fun {a b a' b' : ℕ+} (ha : S < (a : ℕ)) (hb : S < (b : ℕ)) (ha' : S < (a' : ℕ))
      (hb' : S < (b' : ℕ)) (hba : (b : ℕ) ≤ a) (hba' : (b' : ℕ) ≤ a') {x y x' y' : F}
      (hx : CapFactor res a x) (hy : CapFactor res b y) (hx' : CapFactor res a' x')
      (hy' : CapFactor res b' y') (h : x * y = x' * y') =>
    capPair_unique_ordered hf res hfree ha hb ha' hb' hba hba' hx hy hx' hy' h
  rcases le_total (b : ℕ) a with h1 | h1 <;> rcases le_total (b' : ℕ) a' with h2 | h2
  · exact key ha hb ha' hb' h1 h2 hx hy hx' hy' h
  · have := key ha hb hb' ha' h1 h2 hx hy hy' hx' (by rw [h, mul_comm])
    tauto
  · have := key hb ha ha' hb' h1 h2 hy hx hx' hy' (by rw [mul_comm, h])
    tauto
  · have := key hb ha hb' ha' h1 h2 hy hx hy' hx' (by rw [mul_comm, h, mul_comm])
    tauto

end Unique


theorem row0_eq_rowSeq_top {n : ℕ} (D : BetaDiagram (n + 1)) : D.row 0 = rowSeq D n := by
  rw [rowSeq_apply D n (by omega)]
  congr 1
  exact Fin.ext (by simp)

theorem exists_pnat_row0 {n : ℕ} (D : BetaDiagram (n + 1)) (hn : IsNorm D) :
    ∃ N : ℕ+, ((N : ℕ) : ℤ) = D.row 0 := by
  have := top_pos D hn
  exact ⟨⟨(D.row 0).toNat, by omega⟩, by simp; omega⟩

instance instIsPrimeSpan {f : Lambda} [hf : Fact (Prime f)] : (Ideal.span {f}).IsPrime :=
  (Ideal.span_singleton_prime hf.out.ne_zero).mpr hf.out

/-- The residue map modulo a prime `f`: the quotient followed by the field of fractions. -/
noncomputable def residueOfPrime (f : Lambda) [Fact (Prime f)] :
    Faithful.Residue (F := FractionRing (Lambda ⧸ Ideal.span {f})) f where
  bar := (algebraMap (Lambda ⧸ Ideal.span {f}) (FractionRing (Lambda ⧸ Ideal.span {f}))).comp
      (Ideal.Quotient.mk (Ideal.span {f}))
  ker := fun x => by
    simp only [RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]

/-- A cap factor that is monic of degree one in its highest raw over the field of lower raws, and
irreducible (prime) there. -/
def IsMonicPrimeCap {F : Type*} [Field F] {f : Lambda} (res : Faithful.Residue (F := F) f)
    (N : ℕ+) (x : F) : Prop :=
  ∃ (q : F) (hq : q ∈ lowerField res N), x = res.bar (X N) + q ∧
    Irreducible (Polynomial.X + Polynomial.C (⟨q, hq⟩ : lowerField res N))

theorem IsMonicPrimeCap.capFactor {F : Type*} [Field F] {f : Lambda}
    {res : Faithful.Residue (F := F) f} {N : ℕ+} {x : F} (h : IsMonicPrimeCap res N x) :
    CapFactor res N x := by
  obtain ⟨q, hq, hx, -⟩ := h
  exact ⟨q, hq, hx⟩

/-- The quotient `s_B / ∂_{h_N} s_B` of a board is a monic prime cap factor of index `N`, once the
top derivative is nonzero modulo `f`. -/
theorem isMonicPrimeCap_of_board {F : Type*} [Field F] {f : Lambda}
    (res : Faithful.Residue (F := F) f) {n : ℕ} (D : BetaDiagram (n + 1)) (hc : D.Connected)
    (hn : IsNorm D) (N : ℕ+) (hN : ((N : ℕ) : ℤ) = D.row 0)
    (ha : res.bar (pderiv N D.schur) ≠ 0) :
    IsMonicPrimeCap res N (res.bar D.schur / res.bar (pderiv N D.schur)) := by
  obtain ⟨c, hs, hcv, hav⟩ := schur_top_decomp D hc hn N hN
  have hq : res.bar c / res.bar (pderiv N D.schur) ∈ lowerField res N :=
    div_mem (bar_mem_lowerField res hcv) (bar_mem_lowerField res hav)
  have hb : res.bar D.schur = res.bar (X N) * res.bar (pderiv N D.schur) + res.bar c := by
    rw [← map_mul, ← map_add, ← hs]
  refine ⟨_, hq, ?_, ?_⟩
  · rw [hb]
    field_simp
  · exact Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_X_add_C])

/-- Equal wholes have equal top raw. -/
theorem top_row_eq_of_schur_eq {n m : ℕ} (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1))
    (hD : D.Connected) (hE : E.Connected) (nD : IsNorm D) (nE : IsNorm E)
    (h : D.schur = E.schur) : D.row 0 = E.row 0 := by
  obtain ⟨N, hN⟩ := exists_pnat_row0 D nD
  obtain ⟨M, hM⟩ := exists_pnat_row0 E nE
  have hv : ∀ {n : ℕ} (B : BetaDiagram (n + 1)) (hB : B.Connected) (nB : IsNorm B) (K : ℕ+)
      (hK : ((K : ℕ) : ℤ) = B.row 0), K ∈ B.schur.vars ∧ ∀ v ∈ B.schur.vars, (v : ℕ) ≤ K := by
    intro n B hB nB K hK
    obtain ⟨P, hx, hz, hs⟩ := schur_eq_profile B hB nB
    have hKP : ((K : ℕ) : ℤ) = P.xi 0 := by rw [hx]; exact hK
    have hne : pderiv K B.schur ≠ 0 := by
      rw [pderiv_board_top B hB nB K hK]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (kappa_ne_zero B hB)
    refine ⟨?_, fun v hv => ?_⟩
    · by_contra hm
      exact hne (pderiv_eq_zero_of_notMem_vars hm)
    · have := profile_schur_vars P K hKP
      rw [← hs] at this
      have := (mem_rawsBelow_iff _ _).mp (this hv)
      omega
  obtain ⟨h1, h2⟩ := hv D hD nD N hN
  obtain ⟨h3, h4⟩ := hv E hE nE M hM
  rw [h] at h1 h2
  have a := h4 N h1
  have b := h2 M h3
  have : (N : ℕ) = M := le_antisymm a b
  rw [← hN, ← hM, this]

theorem row0_eq_largestLabel {n : ℕ} (D : BetaDiagram (n + 1)) (hn : IsNorm D) :
    D.row 0 = D.largestLabel := by
  unfold BetaDiagram.largestLabel
  rw [hn, sub_zero]

namespace CondData

variable {u q w : ℕ} (d : CondData u q w)

theorem Y_vars_free (NS : ℕ+) (hNS : ((NS : ℕ) : ℤ) = d.Y.row 0) :
    ∀ n : ℕ+, (NS : ℕ) < (n : ℕ) → n ∉ d.Y.schur.vars := by
  obtain ⟨P, hx, hz, hs⟩ := schur_eq_profile d.Y d.Y_conn d.Y_norm
  have h := profile_schur_vars P NS (by rw [hx]; exact hNS)
  rw [← hs] at h
  intro n hn hm
  have := (mem_rawsBelow_iff _ _).mp (h hm)
  omega

theorem top_values (NH NP NQ NS : ℕ+) (hNH : ((NH : ℕ) : ℤ) = d.H.row 0)
    (hNP : ((NP : ℕ) : ℤ) = d.P.row 0) (hNQ : ((NQ : ℕ) : ℤ) = d.Q.row 0)
    (hNS : ((NS : ℕ) : ℤ) = d.Y.row 0) :
    ((NS : ℕ) : ℤ) + colSeq d.H (u + 1) = (NP : ℕ) ∧
      ((NS : ℕ) : ℤ) + (((NH : ℕ) : ℤ) - rowSeq d.H (u + q)) = (NQ : ℕ) ∧
      ((NH : ℕ) : ℤ) - (NQ : ℕ) = colSeq d.H (u + 1) ∧ ((NP : ℕ) : ℤ) = rowSeq d.H (u + q) ∧
      0 < colSeq d.H (u + 1) ∧ rowSeq d.H (u + q) < ((NH : ℕ) : ℤ) := by
  have hγ : 0 < colSeq d.H (u + 1) := by
    have := d.γlt (show 0 < u + 1 by omega) (by omega)
    rw [d.γ0] at this
    exact this
  have hρ : rowSeq d.H (u + q) < rowSeq d.H (u + q + w + 1) := d.ρlt (by omega) (by omega)
  have hNH' : ((NH : ℕ) : ℤ) = rowSeq d.H (u + q + w + 1) := by
    rw [hNH, row0_eq_rowSeq_top d.H]
  have hP := d.P_span
  have hQ := d.Q_span
  rw [← row0_eq_largestLabel _ d.P_norm, ← row0_eq_largestLabel _ d.Y_norm, d.U_span] at hP
  rw [← row0_eq_largestLabel _ d.Q_norm, ← row0_eq_largestLabel _ d.Y_norm, d.W_span] at hQ
  have hNPv : ((NP : ℕ) : ℤ) = rowSeq d.H (u + q) := by
    rw [hNP, row0_eq_rowSeq_top d.P, d.P_row (by omega)]
  have hNQv : ((NQ : ℕ) : ℤ) = ((NS : ℕ) : ℤ) + (((NH : ℕ) : ℤ) - rowSeq d.H (u + q)) := by
    rw [hNQ, hQ, ← hNS, hNH']
  refine ⟨by rw [hNP, hP, ← hNS], hNQv.symm, ?_, hNPv, hγ, by rw [hNH']; exact hρ⟩
  rw [hNQv]
  have hSY : ((NS : ℕ) : ℤ) = rowSeq d.H (u + q) - colSeq d.H (u + 1) := by
    rw [hNS, row0_eq_largestLabel _ d.Y_norm, d.Y_span]
  rw [hSY]
  ring


/-- **Modular cap separation** (`hi:cap-separation`), for one block.  Suppose the block `f = s_Y`
occurs once in `κ_H` (`f` does not divide `L_- L_+`).  Over any residue field modulo `f`:

* the cap factors `χ̄_P = s̄_P / ∂̄_{h_{N_P}} s_P` and `χ̄_Q = s̄_Q / ∂̄_{h_{N_Q}} s_Q` are defined
  (their denominators are nonzero), and `-s̄_H / (∂̄_{h_S} f · ḡ) = χ̄_P χ̄_Q` for every `g` with
  `∂_{h_N} s_H = f g`;
* each is monic of degree one in its highest raw `h_{N_B}` over the field of the lower raws and
  irreducible there, and the highest raws exceed `S`, the span of the block;
* the anchor is placed by the spans: `N_P = x_b`, `N - N_Q = y_a`, with `N_P = S + y_a`
  and `N_Q = S + (N - x_b)`. -/
theorem cap_separation (hf : ¬ d.Y.schur ∣ d.Lminus * d.Lplus) {F : Type*} [Field F]
    (res : Faithful.Residue (F := F) d.Y.schur) (NH NP NQ NS : ℕ+)
    (hNH : ((NH : ℕ) : ℤ) = d.H.row 0) (hNP : ((NP : ℕ) : ℤ) = d.P.row 0)
    (hNQ : ((NQ : ℕ) : ℤ) = d.Q.row 0) (hNS : ((NS : ℕ) : ℤ) = d.Y.row 0) :
    ((NS : ℕ) < NP ∧ (NS : ℕ) < NQ) ∧
      (res.bar (pderiv NP d.P.schur) ≠ 0 ∧ res.bar (pderiv NQ d.Q.schur) ≠ 0 ∧
        IsMonicPrimeCap res NP (res.bar d.P.schur / res.bar (pderiv NP d.P.schur)) ∧
        IsMonicPrimeCap res NQ (res.bar d.Q.schur / res.bar (pderiv NQ d.Q.schur))) ∧
      (∀ g : Lambda, pderiv NH d.H.schur = d.Y.schur * g →
        res.bar (pderiv NS d.Y.schur) ≠ 0 ∧ res.bar g ≠ 0 ∧
        -(res.bar d.H.schur) / (res.bar (pderiv NS d.Y.schur) * res.bar g) =
          res.bar d.P.schur / res.bar (pderiv NP d.P.schur) *
            (res.bar d.Q.schur / res.bar (pderiv NQ d.Q.schur))) ∧
      (((NS : ℕ) : ℤ) + colSeq d.H (u + 1) = (NP : ℕ) ∧
        ((NS : ℕ) : ℤ) + (((NH : ℕ) : ℤ) - rowSeq d.H (u + q)) = (NQ : ℕ) ∧
        ((NP : ℕ) : ℤ) = rowSeq d.H (u + q) ∧
        ((NH : ℕ) : ℤ) - (NQ : ℕ) = colSeq d.H (u + 1)) := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := d.top_values NH NP NQ NS hNH hNP hNQ hNS
  have hg0 : pderiv NH d.H.schur = d.Y.schur * ((-1 : Lambda) ^ (u + q + w + 1) *
      (d.Lminus * d.Lplus)) := by
    rw [(d.top_derivs NH NP NQ NS hNH hNP hNQ hNS).1]; ring
  obtain ⟨-, -, hP0, hQ0, -⟩ := d.cap_factor_identity hf res NH NP NQ NS hNH hNP hNQ hNS _ hg0
  refine ⟨⟨by omega, by omega⟩, ⟨hP0, hQ0, ?_, ?_⟩, ?_, t1, t2, t4, t3⟩
  · exact isMonicPrimeCap_of_board res d.P d.P_conn d.P_norm NP hNP hP0
  · exact isMonicPrimeCap_of_board res d.Q d.Q_conn d.Q_norm NQ hNQ hQ0
  · intro g hg
    obtain ⟨a1, a2, -, -, e⟩ := d.cap_factor_identity hf res NH NP NQ NS hNH hNP hNQ hNS g hg
    exact ⟨a1, a2, e⟩

end CondData

/-- **The original whole determines the unordered modular cap pair** (`hi:cap-separation`).  Two
blocks, in possibly different boards `H`, `H'`, with equal wholes and equal block wholes `f`, each
occurring once, have the same unordered pair of cap spans and the same unordered pair of modular cap
factors, and their closed anchor intervals `[y_a, x_b] = [N - N_Q, N_P]` agree up to the
reflection `x ↦ N - x`. -/
theorem cap_separation_determined {u q w u' q' w' : ℕ} (d : CondData u q w)
    (d' : CondData u' q' w') (hH : d.H.schur = d'.H.schur) (hY : d.Y.schur = d'.Y.schur)
    (hf : ¬ d.Y.schur ∣ d.Lminus * d.Lplus) (hf' : ¬ d'.Y.schur ∣ d'.Lminus * d'.Lplus)
    {F : Type*} [Field F] (res : Faithful.Residue (F := F) d.Y.schur)
    (NH NP NQ NS NP' NQ' : ℕ+) (hNH : ((NH : ℕ) : ℤ) = d.H.row 0)
    (hNH' : ((NH : ℕ) : ℤ) = d'.H.row 0) (hNP : ((NP : ℕ) : ℤ) = d.P.row 0)
    (hNQ : ((NQ : ℕ) : ℤ) = d.Q.row 0) (hNS : ((NS : ℕ) : ℤ) = d.Y.row 0)
    (hNS' : ((NS : ℕ) : ℤ) = d'.Y.row 0) (hNP' : ((NP' : ℕ) : ℤ) = d'.P.row 0)
    (hNQ' : ((NQ' : ℕ) : ℤ) = d'.Q.row 0) :
    ((NP = NP' ∧ NQ = NQ' ∧
        res.bar d.P.schur / res.bar (pderiv NP d.P.schur) =
          res.bar d'.P.schur / res.bar (pderiv NP' d'.P.schur) ∧
        res.bar d.Q.schur / res.bar (pderiv NQ d.Q.schur) =
          res.bar d'.Q.schur / res.bar (pderiv NQ' d'.Q.schur)) ∨
      (NP = NQ' ∧ NQ = NP' ∧
        res.bar d.P.schur / res.bar (pderiv NP d.P.schur) =
          res.bar d'.Q.schur / res.bar (pderiv NQ' d'.Q.schur) ∧
        res.bar d.Q.schur / res.bar (pderiv NQ d.Q.schur) =
          res.bar d'.P.schur / res.bar (pderiv NP' d'.P.schur))) ∧
    ((colSeq d.H (u + 1) = colSeq d'.H (u' + 1) ∧ rowSeq d.H (u + q) = rowSeq d'.H (u' + q')) ∨
      (colSeq d.H (u + 1) = ((NH : ℕ) : ℤ) - rowSeq d'.H (u' + q') ∧
        rowSeq d.H (u + q) = ((NH : ℕ) : ℤ) - colSeq d'.H (u' + 1))) := by
  let res' : Faithful.Residue (F := F) d'.Y.schur :=
    ⟨res.bar, fun x => by rw [← hY]; exact res.ker x⟩
  obtain ⟨⟨hS1, hS2⟩, ⟨hP0, hQ0, hMP, hMQ⟩, hid, hanc⟩ :=
    d.cap_separation hf res NH NP NQ NS hNH hNP hNQ hNS
  obtain ⟨⟨hS1', hS2'⟩, ⟨hP0', hQ0', hMP', hMQ'⟩, hid', hanc'⟩ :=
    d'.cap_separation hf' res' NH NP' NQ' NS hNH' hNP' hNQ' hNS'
  have hg0 : pderiv NH d.H.schur = d.Y.schur * ((-1 : Lambda) ^ (u + q + w + 1) *
      (d.Lminus * d.Lplus)) := by
    rw [(d.top_derivs NH NP NQ NS hNH hNP hNQ hNS).1]; ring
  have hg0' : pderiv NH d'.H.schur = d'.Y.schur * ((-1 : Lambda) ^ (u + q + w + 1) *
      (d.Lminus * d.Lplus)) := by
    rw [← hH, ← hY]; exact hg0
  obtain ⟨-, -, e⟩ := hid _ hg0
  obtain ⟨-, -, e'⟩ := hid' _ hg0'
  have hlhs : -(res.bar d.H.schur) / (res.bar (pderiv NS d.Y.schur) * res.bar
        ((-1 : Lambda) ^ (u + q + w + 1) * (d.Lminus * d.Lplus))) =
      -(res.bar d'.H.schur) / (res.bar (pderiv NS d'.Y.schur) * res.bar
        ((-1 : Lambda) ^ (u + q + w + 1) * (d.Lminus * d.Lplus))) := by
    have h1 : pderiv NS d.Y.schur = pderiv NS d'.Y.schur := by rw [hY]
    rw [h1, hH]
  have hprod : res.bar d.P.schur / res.bar (pderiv NP d.P.schur) *
      (res.bar d.Q.schur / res.bar (pderiv NQ d.Q.schur)) =
      res.bar d'.P.schur / res.bar (pderiv NP' d'.P.schur) *
        (res.bar d'.Q.schur / res.bar (pderiv NQ' d'.Q.schur)) :=
    e.symm.trans (hlhs.trans e')
  have huniq := capPair_unique d.Y_schur_prime res (S := (NS : ℕ))
    (d.Y_vars_free NS hNS) hS1 hS2 hS1' hS2' hMP.capFactor hMQ.capFactor hMP'.capFactor
    hMQ'.capFactor hprod
  obtain ⟨-, a2, a3, a4⟩ := hanc
  obtain ⟨-, a2', a3', a4'⟩ := hanc'
  refine ⟨?_, ?_⟩
  · rcases huniq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · exact Or.inr ⟨h1, h2, h3, h4⟩
  · rcases huniq with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
    · left
      subst h1 h2
      constructor
      · omega
      · omega
    · right
      subst h1 h2
      constructor
      · omega
      · omega

/-- The board with rows `x = (3, 4, 6)` and columns `y = (0, 1, 2)` (increasing reading). -/
def capExampleBoard : BetaDiagram 3 where
  row := ![6, 4, 3]
  col := ![2, 1, 0]
  row_strictAnti := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  row_nonempty := by
    intro i
    fin_cases i <;> simp

/-- A block datum with no exterior windows: the block has the two rows `(3, 4)` and the columns
`(1, 2)`, so `Y` has rows `(2, 3)` and columns `(0, 1)` and `f = h_2² - h_1 h_3`. -/
def capExampleData : CondData 0 1 0 where
  H := capExampleBoard
  conn := ⟨by omega, by decide⟩
  norm := by
    change capExampleBoard.col (Fin.last 2) = 0
    rfl
  hb1 := by
    intro i j hi
    omega
  hb2 := by
    intro i j hi hj hj'
    omega
  hS := by decide
  hY := by
    intro p hp1 hp2
    have : p = 1 := by omega
    subst this
    decide

theorem capExample_Lminus : capExampleData.Lminus = 1 := by
  unfold CondData.Lminus DD
  exact Matrix.det_isEmpty

theorem capExample_Lplus : capExampleData.Lplus = 1 := by
  unfold CondData.Lplus DD
  exact Matrix.det_isEmpty

theorem capExample_once :
    ¬ capExampleData.Y.schur ∣ capExampleData.Lminus * capExampleData.Lplus := by
  rw [capExample_Lminus, capExample_Lplus, mul_one]
  exact capExampleData.Y_schur_prime.not_dvd_one

/-- The hypotheses of `cap_separation` hold for the example, with the canonical residue map
modulo `f`; the conclusion is the unordered pair statement for the example against itself. -/
theorem capExample_separation :
    ∃ (F : Type) (_ : Field F) (res : Faithful.Residue (F := F) capExampleData.Y.schur)
      (NH NP NQ NS : ℕ+),
      ((NH : ℕ) : ℤ) = capExampleData.H.row 0 ∧ ((NP : ℕ) : ℤ) = capExampleData.P.row 0 ∧
        ((NQ : ℕ) : ℤ) = capExampleData.Q.row 0 ∧ ((NS : ℕ) : ℤ) = capExampleData.Y.row 0 ∧
        (NS : ℕ) < NP ∧ (NS : ℕ) < NQ ∧
        IsMonicPrimeCap res NP (res.bar capExampleData.P.schur /
          res.bar (pderiv NP capExampleData.P.schur)) ∧
        IsMonicPrimeCap res NQ (res.bar capExampleData.Q.schur /
          res.bar (pderiv NQ capExampleData.Q.schur)) := by
  have : Fact (Prime capExampleData.Y.schur) := ⟨capExampleData.Y_schur_prime⟩
  obtain ⟨NH, hNH⟩ := exists_pnat_row0 capExampleData.H capExampleData.norm
  obtain ⟨NP, hNP⟩ := exists_pnat_row0 capExampleData.P capExampleData.P_norm
  obtain ⟨NQ, hNQ⟩ := exists_pnat_row0 capExampleData.Q capExampleData.Q_norm
  obtain ⟨NS, hNS⟩ := exists_pnat_row0 capExampleData.Y capExampleData.Y_norm
  obtain ⟨⟨h1, h2⟩, ⟨-, -, hP, hQ⟩, -⟩ := capExampleData.cap_separation capExample_once
    (residueOfPrime capExampleData.Y.schur) NH NP NQ NS hNH hNP hNQ hNS
  exact ⟨_, inferInstance, residueOfPrime capExampleData.Y.schur, NH, NP, NQ, NS, hNH, hNP, hNQ,
    hNS, h1, h2, hP, hQ⟩

end Bridge
end SkewRestorationBash
