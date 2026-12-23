/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulTail

/-!
# The context hypotheses of the residue injectivity

Facts about the selected prime `g` that turn the abstract hypotheses of
`theta_injective_of_residue` into the paper's: constancy above the seam, and non-divisibility of
the spliced top derivative.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewRibbonPeriod.Response MvPolynomial Hprod SkewCofactorIndependence
  SkewCoframeRigidity

/-- A prime whose raws lie below `D` is constant in every raw `h_m` with `D ≤ m`. -/
theorem pderiv_eq_zero_of_vars_below {g : Lambda} {D : ℕ} (hg : g.vars ⊆ rawsBelow D) (m : ℕ+)
    (hm : D ≤ (m : ℕ)) : pderiv m g = 0 :=
  pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow m D hm (hg h)

/-- A nonzero polynomial free of a raw in which `g` has positive degree is not divisible by `g`. -/
theorem not_dvd_of_notMem_vars {g a : Lambda} (d : ℕ+) (hgd : 1 ≤ g.degreeOf d) (ha : a ≠ 0)
    (hav : d ∉ a.vars) : ¬ g ∣ a := by
  rintro ⟨e, rfl⟩
  have hg0 : g ≠ 0 := by rintro rfl; simp at hgd
  have he : e ≠ 0 := by rintro rfl; simp at ha
  have h0 := Faithful.degreeOf_eq_zero_of_notMem_vars hav
  rw [degreeOf_mul_eq hg0 he] at h0
  omega

theorem not_dvd_sign_mul {g x : Lambda} (hx : ¬ g ∣ x) (q : ℕ) : ¬ g ∣ (-1 : Lambda) ^ q * x := by
  intro h
  rcases neg_one_pow_eq_or Lambda q with e | e <;> rw [e] at h
  · exact hx (by simpa using h)
  · exact hx (by simpa using h)

open SkewCofactorIndependence SkewCoframeRigidity in
/-- The spliced top derivative is not divisible by `g`. -/
theorem top_derivative_not_dvd {b q : ℕ} (B : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB : IsNorm B) (hQ : IsNorm Q)
    (PQ : Profile q) (PB : Profile b) (P : Profile (b + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col) (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hxU : P.xi = (splice B Q hB hQ).row) (hzU : P.zeta = (splice B Q hB hQ).col)
    (N NB : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) (hNB : ((NB : ℕ) : ℤ) = PB.xi 0)
    {g : Lambda} (hg : Prime g)
    (hkQ : ¬ g ∣ (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det)
    (d : ℕ+) (hgd : 1 ≤ g.degreeOf d) (hdv : (NB : ℕ) ≤ d) :
    ¬ g ∣ pderiv N P.schur := by
  rw [top_derivative_splice_factor B Q hB hQ PQ PB P hxQ hzQ hxB hzB hxU hzU N NB hN hNB]
  intro h
  rcases hg.dvd_or_dvd h with h | h
  · exact not_dvd_sign_mul hkQ q h
  · have hne : pderiv NB PB.schur ≠ 0 := by
      intro h0
      have := profile_top_derivative_ne_zero PB NB hNB
      rw [h0, map_zero] at this
      exact this rfl
    exact not_dvd_of_notMem_vars d hgd hne
      (fun hm => notMem_rawsBelow d NB hdv (profile_top_deriv_vars PB NB hNB hm)) h

open SkewCofactorIndependence SkewCoframeRigidity SkewAreaInduction in
/-- The whole of a splice board is not divisible by `g` when `g` does not involve its top raw. -/
theorem splice_schur_not_dvd {b q : ℕ} (B : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB : IsNorm B) (hQ : IsNorm Q) (hBc : B.Connected) (hQc : Q.Connected)
    (P : Profile (b + q))
    (hxU : P.xi = (splice B Q hB hQ).row) (hzU : P.zeta = (splice B Q hB hQ).col)
    (N : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) {g : Lambda} (hg : Prime g)
    (hgN : g.degreeOf N = 0) : ¬ g ∣ P.schur := by
  have hboard : profileBetaDiagram P = splice B Q hB hQ :=
    SamePrefix.beta_ext _ _ hxU hzU
  have hirr : Irreducible P.schur := by
    rw [← profileBetaDiagram_schur', hboard]
    exact BetaDiagram.schur_irreducible _ (splice_connected B Q hB hQ hBc hQc)
  have hne := profile_top_derivative_ne_zero P N hN
  have hne' : pderiv N P.schur ≠ 0 := by
    intro h0; rw [h0, map_zero] at hne; exact hne rfl
  exact Faithful.not_dvd_of_degreeOf hg hirr N hgN (Faithful.one_le_degreeOf_of_pderiv_ne_zero N hne')

open SkewCofactorIndependence SkewCoframeRigidity SkewAreaInduction in
/-- A positive head and a genuine unit have distinct cleared residues in a spliced context. -/
theorem splice_ne_unit_profile {F : Type*} [Field F] {b q : ℕ} (B : BetaDiagram (b + 1))
    (Q : BetaDiagram (q + 1)) (hB : IsNorm B) (hQ : IsNorm Q)
    (PQ : Profile q) (PB : Profile b) (P : Profile (b + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col) (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hxU : P.xi = (splice B Q hB hQ).row) (hzU : P.zeta = (splice B Q hB hQ).col)
    (N NB : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) (hNB : ((NB : ℕ) : ℤ) = PB.xi 0)
    {g : Lambda} (hg : Prime g) (res : Faithful.Residue (F := F) g) (hD : ¬ g ∣ PB.schur)
    (hgN : pderiv N g = 0)
    (hkQ : ¬ g ∣ (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det)
    (d : ℕ+) (hgd : 1 ≤ g.degreeOf d) (hdv : (NB : ℕ) ≤ d) :
    ¬ (res.bar P.schur / res.bar PB.schur = res.bar PQ.schur / res.bar 1) := by
  have hQ0 : 0 < Q.row 0 := top_pos Q hQ
  have hP0 : P.xi 0 = Q.row 0 + B.row 0 := by rw [hxU]; exact splice_span B Q hB hQ
  have hB0 : PB.xi 0 = B.row 0 := by rw [hxB]
  have hQ0' : PQ.xi 0 = Q.row 0 := by rw [hxQ]
  have hNB1 : 1 ≤ (NB : ℕ) := NB.pos
  have hNN : (NB : ℕ) + 1 ≤ N := by
    have : ((NB : ℕ) : ℤ) + 1 ≤ ((N : ℕ) : ℤ) := by rw [hN, hP0, hNB, hB0]; omega
    omega
  have hNQ : (Q.row 0).toNat + 1 ≤ N := by
    have hNBz : (1 : ℤ) ≤ ((NB : ℕ) : ℤ) := by exact_mod_cast hNB1
    have : (Q.row 0) + 1 ≤ ((N : ℕ) : ℤ) := by rw [hN, hP0]; omega
    omega
  have hDd : pderiv N PB.schur = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow N ((NB : ℕ) + 1) hNN
      (profile_schur_vars PB NB hNB h)
  have hQd : pderiv N PQ.schur = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow N ((Q.row 0).toNat + 1) hNQ
      (profile_schur_vars PQ (Q.row 0).toNat (by rw [hQ0']; omega) h)
  have hne : pderiv NB PB.schur ≠ 0 := by
    intro h0
    have := profile_top_derivative_ne_zero PB NB hNB
    rw [h0, map_zero] at this
    exact this rfl
  exact Faithful.positive_ne_unit hg res hD hg.not_dvd_one N hgN hDd
    (top_derivative_splice_factor B Q hB hQ PQ PB P hxQ hzQ hxB hzB hxU hzU N NB hN hNB) hQd
    (not_dvd_sign_mul hkQ q) hne d hgd
    (Faithful.degreeOf_eq_zero_of_notMem_vars fun hm =>
      notMem_rawsBelow d NB hdv (profile_top_deriv_vars PB NB hNB hm))

theorem rawsBelow_mono {D D' : ℕ} (h : D ≤ D') : rawsBelow D ⊆ rawsBelow D' := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by
    have := (Finset.mem_Icc.mp hn).2; omega⟩, rfl⟩

open SkewCofactorIndependence SkewCoframeRigidity SkewAreaInduction in
/-- Heads of different spans have different cleared residues in a spliced context. -/
theorem theta_ne_of_span_lt {F : Type*} [Field F] {b₀ b₁ q : ℕ} (B₀ : BetaDiagram (b₀ + 1))
    (B₁ : BetaDiagram (b₁ + 1)) (Q : BetaDiagram (q + 1))
    (hB₀ : IsNorm B₀) (hB₁ : IsNorm B₁) (hQ : IsNorm Q)
    (PQ : Profile q) (PB₀ : Profile b₀) (PB₁ : Profile b₁) (P₀ : Profile (b₀ + q))
    (P₁ : Profile (b₁ + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col)
    (hxB₀ : PB₀.xi = B₀.row) (hzB₀ : PB₀.zeta = B₀.col)
    (hxB₁ : PB₁.xi = B₁.row) (hzB₁ : PB₁.zeta = B₁.col)
    (hxU₀ : P₀.xi = (splice B₀ Q hB₀ hQ).row) (hzU₀ : P₀.zeta = (splice B₀ Q hB₀ hQ).col)
    (hxU₁ : P₁.xi = (splice B₁ Q hB₁ hQ).row)
    (N₀ N₁ NB₀ NB₁ : ℕ+) (hN₀ : ((N₀ : ℕ) : ℤ) = P₀.xi 0) (hN₁ : ((N₁ : ℕ) : ℤ) = P₁.xi 0)
    (hNB₀ : ((NB₀ : ℕ) : ℤ) = PB₀.xi 0) (hNB₁ : ((NB₁ : ℕ) : ℤ) = PB₁.xi 0)
    (hlt : (NB₁ : ℕ) < NB₀)
    {g : Lambda} (hg : Prime g) (res : Faithful.Residue (F := F) g)
    (hD₀ : ¬ g ∣ PB₀.schur) (hD₁ : ¬ g ∣ PB₁.schur)
    (hgN : pderiv N₀ g = 0)
    (hkQ : ¬ g ∣ (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det)
    (d : ℕ+) (hgd : 1 ≤ g.degreeOf d) (hdv : (NB₀ : ℕ) ≤ d) :
    ¬ (res.bar P₀.schur / res.bar PB₀.schur = res.bar P₁.schur / res.bar PB₁.schur) := by
  intro hΘ
  have hQ0 : 0 < Q.row 0 := top_pos Q hQ
  have hP₀ : P₀.xi 0 = Q.row 0 + B₀.row 0 := by rw [hxU₀]; exact splice_span B₀ Q hB₀ hQ
  have hP₁ : P₁.xi 0 = Q.row 0 + B₁.row 0 := by rw [hxU₁]; exact splice_span B₁ Q hB₁ hQ
  have hv₀ : PB₀.xi 0 = B₀.row 0 := by rw [hxB₀]
  have hv₁ : PB₁.xi 0 = B₁.row 0 := by rw [hxB₁]
  have hltz : ((NB₁ : ℕ) : ℤ) < ((NB₀ : ℕ) : ℤ) := by exact_mod_cast hlt
  have hNN₀ : (NB₀ : ℕ) + 1 ≤ N₀ := by omega
  have hNN₁ : (NB₁ : ℕ) + 1 ≤ N₀ := by omega
  have hN₁le : (N₁ : ℕ) + 1 ≤ N₀ := by omega
  have hDd₀ : pderiv N₀ PB₀.schur = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow N₀ ((NB₀ : ℕ) + 1) hNN₀
      (profile_schur_vars PB₀ NB₀ hNB₀ h)
  have hDd₁ : pderiv N₀ PB₁.schur = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow N₀ ((NB₁ : ℕ) + 1) hNN₁
      (profile_schur_vars PB₁ NB₁ hNB₁ h)
  have hP₁z : pderiv N₀ P₁.schur = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow N₀ ((N₁ : ℕ) + 1) hN₁le
      (profile_schur_vars P₁ N₁ hN₁ h)
  have hne : pderiv NB₀ PB₀.schur ≠ 0 := by
    intro h0
    have := profile_top_derivative_ne_zero PB₀ NB₀ hNB₀
    rw [h0, map_zero] at this
    exact this rfl
  have hcross := Faithful.cross_of_residue_eq hg res hD₀ hD₁ hΘ N₀ hgN hDd₀ hDd₁
    (top_derivative_splice_factor B₀ Q hB₀ hQ PQ PB₀ P₀ hxQ hzQ hxB₀ hzB₀ hxU₀ hzU₀ N₀ NB₀ hN₀ hNB₀)
    (a₁ := 0) (by rw [hP₁z]; simp) (not_dvd_sign_mul hkQ q) d hgd (by
      rw [zero_mul, sub_zero]
      refine Faithful.degreeOf_eq_zero_of_notMem_vars fun hm => ?_
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h | h
      · exact notMem_rawsBelow d NB₀ hdv (profile_top_deriv_vars PB₀ NB₀ hNB₀ h)
      · exact notMem_rawsBelow d NB₀ hdv (rawsBelow_mono (by omega)
          (profile_schur_vars PB₁ NB₁ hNB₁ h)))
  rw [zero_mul] at hcross
  rcases mul_eq_zero.mp hcross with h | h
  · exact hne h
  · exact hD₁ (h ▸ dvd_zero g)

end Bridge

end SkewRestorationBash
