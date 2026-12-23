/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/SettingOfComponent.lean (restored clock version)
import SkewRestorationClock.Grid.ProfileOccFlags
import SkewRestorationClock.Operators.CornerBridge
import SkewRestorationClock.Windows.AssemblyConcrete
import SkewRestorationClock.Windows.BordersWinPhase
import SkewRestorationClock.Grid.LargeExtremesReduction

/-!
# A `Setting` for the prime of a positive component

Assembles the `Windows.Setting` of the prime `f_C = (compProfile h).schur` of a positive component
`[A, B]` of the mate `P₂` from the data that do not depend on the prime (`hM`, `hP`, `hp`) and the
two source facts `hsw`, `hsrc` (inputs of every `Setting`).  The mate occurrences are
`profileOcc_of_flags P₂`, the source occurrences `profileOcc_of_flags P₁` at a component of `P₁`
with function `f_C`, found by `exists_comp_of_dvd` on the proper flags.

* `compSchur_topLetter`: the top letter `h_s` of `f_C` occurs in `f_C` and `∂_{h_s} f_C ∉ (f_C)`
  (the corner `∂_{h_s} f_C = ± s_{D⁻}` has span at most `s - 2`);
* `setting_of_component`: the `Setting`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  MvPolynomial

theorem compSchur_topLetter {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b)
    (hb : 2 ≤ b - a) :
    (b - a).toPNat' ∈ (compProfile h).schur.vars ∧
      pderiv (b - a).toPNat' (compProfile h).schur ∉ Ideal.span {(compProfile h).schur} := by
  set Q := compProfile h with hQ
  have hQc : CornerGluing.IsConnectedSkew (toCornerProfile Q).cells :=
    isConnectedSkew_iff.mpr Q.isConnectedSkew_cells
  have hspanD : SkewGluing.span Q.cells = b - a := by
    have h1 : SkewGluing.span Q.cells = (Q.xi 0).toNat := Prof.span_cells (P := Q)
    have h2 := span_compProfile h
    unfold Prof.span at h2
    rw [h1]; exact h2
  have hD : SkewGluing.IsConnectedSkew Q.cells := Q.isConnectedSkew_cells
  have hcard : 2 ≤ Q.cells.card :=
    SkewGluing.mixFold_two_le_card_of_span (D := Q.cells) (n := 2) (by rw [hspanD]; exact hb)
  have hM : (((b - a).toPNat' : ℕ+) : ℕ) = SkewGluing.span Q.cells := by
    rw [hspanD, Nat.toPNat'_coe, if_pos (by omega)]
  have hpd := pderiv_corner hD (b - a).toPNat' hM
  have hf : Q.schur = SkewGluing.cellSchur Q.cells := by
    rw [← cellSchur_bridge hD]
    exact (CornerGluing.cellSchur_cells (toCornerProfile Q)).symm
  set c := CornerGluing.cellSchur (CornerGluing.diagramInterior Q.cells)
    (isConnectedSkew_iff.mpr hD).1.interior with hc
  have hc0 : c ≠ 0 := CornerGluing.cellSchur_ne_zero _ _
  have hcs : SkewCornerDescent.Matrix.polynomialSpan c ≤ b - a - 2 := by
    have h1 : SkewCornerDescent.Matrix.polynomialSpan c ≤
        CornerGluing.span (CornerGluing.diagramInterior Q.cells) :=
      CornerGluing.polynomialSpan_cellSchur_le (CornerGluing.diagramInterior Q.cells)
        (isConnectedSkew_iff.mpr hD).1.interior
    have h2 := CornerGluing.interior_span_le_of_two_le_card (isConnectedSkew_iff.mpr hD) hcard
    have h3 : (CornerGluing.span Q.cells : ℤ) = ((b - a : ℕ) : ℤ) := by
      have : CornerGluing.span Q.cells = b - a := hspanD
      exact_mod_cast this
    omega
  have hpd0 : pderiv (b - a).toPNat' Q.schur ≠ 0 := by
    rw [hf, hpd]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hc0
  refine ⟨?_, ?_⟩
  · by_contra hn
    exact hpd0 (pderiv_eq_zero_of_notMem_vars hn)
  · intro hmem
    rw [Ideal.mem_span_singleton, hf, hpd] at hmem
    have hdvd : SkewGluing.cellSchur Q.cells ∣ c :=
      (IsUnit.dvd_mul_left (IsUnit.pow _ (isUnit_one.neg))).1 hmem
    rw [← hf] at hdvd
    have h1 := SkewCornerDescent.Matrix.polynomialSpan_le_of_dvd hc0 hdvd
    rw [compSchur_span h] at h1
    omega

/-- **A `Setting` for the prime of a positive component of the mate.** -/
theorem setting_of_component {n₁ n₂ p w : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} (hp : 0 < p)
    (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hb : 2 ≤ B - A)
    (hsw : (p : ℤ) ∣ ((B - A : ℕ) : ℤ) - w)
    (hsrc : ∀ O : ProfileOcc P₁ (compProfile h0).schur (B - A), ∀ j, j ≤ O.r →
      (p : ℤ) ∣ ((O.e j : ℤ) - O.a j - w)) :
    ∃ S : Windows.Setting p w (B - A) (compProfile h0).schur P₁ P₂,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A) ∧
      ∀ A', IsPosComp (profRows P₂, profCols P₂) A' (A' + (B - A)) →
        bd toep (window (profRows P₂) A' (A' + (B - A) + 1))
          (window (profCols P₂) A' (A' + (B - A) + 1)) = (compProfile h0).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' := by
  set f := (compProfile h0).schur with hfdef
  have hfir := compSchur_irreducible h0
  have hf : Prime f := hfir.prime
  have hsp : SkewCornerDescent.Matrix.polynomialSpan f = B - A := compSchur_span h0
  obtain ⟨hTop, hd⟩ := compSchur_topLetter h0 hb
  obtain ⟨O₂, ⟨i0, hi0, hAi⟩, hmax⟩ := profileOcc_of_flags P₂ h0
  -- the source occurrences
  have hdvd2 : f ∣ bd toep (profRows P₂) (profCols P₂) := compProfile_schur_dvd P₂ h0
  have hdvd1 : f ∣ bd toep (profRows P₁) (profCols P₁) := by
    rw [bd_profile_proper, hP, ← bd_profile_proper]; exact hdvd2
  obtain ⟨A₁, B₁, h1, hd1⟩ := exists_comp_of_dvd hf _ _ _ rfl (validFlags_profile P₁) hdvd1
  rw [← compProfile_schur h1] at hd1
  have hass := hfir.associated_of_dvd (compSchur_irreducible h1) hd1
  have heq : f = (compProfile h1).schur := compSchur_eq_of_associated h0 h1 hass
  have hs1 : B₁ - A₁ = B - A := by
    have := compSchur_span h1
    rw [← heq, hsp] at this; omega
  obtain ⟨O₁', -⟩ := profileOcc_of_flags P₁ h1
  have hty : ProfileOcc P₁ (compProfile h1).schur (B₁ - A₁) = ProfileOcc P₁ f (B - A) := by
    rw [← heq, hs1]
  let O₁ : ProfileOcc P₁ f (B - A) := cast hty O₁'
  -- the nondivisibility of the full function
  have hAc : 0 < A := cols_pos P₂ (posComp_a h0).1
  have hB : B < Prof.span P₂ := rows_lt_span P₂ (posComp_b h0).1
  have hMne : P₁.schur ∉ Ideal.span {f} := by
    intro hmem
    rw [Ideal.mem_span_singleton, hM] at hmem
    have hQc : CornerGluing.IsConnectedSkew (toCornerProfile P₂).cells :=
      isConnectedSkew_iff.mpr P₂.isConnectedSkew_cells
    have hirP : Irreducible P₂.schur := by
      have := CornerGluing.irreducible_cellSchur hQc
      rwa [CornerGluing.cellSchur_cells (toCornerProfile P₂)] at this
    have hass2 := hfir.associated_of_dvd hirP hmem
    have h2 := SkewCornerDescent.Matrix.polynomialSpan_le_of_dvd hfir.ne_zero hass2.symm.dvd
    have h3 : SkewCornerDescent.Matrix.polynomialSpan P₂.schur = Prof.span P₂ := by
      have e1 := (toCornerProfile P₂).polynomialSpan_schur
      have e2 := CornerGluing.Profile.span_cells_eq_topVar (toCornerProfile P₂)
      have e3 : SkewGluing.span P₂.cells = (P₂.xi 0).toNat := Prof.span_cells (P := P₂)
      have e4 : CornerGluing.span (toCornerProfile P₂).cells = SkewGluing.span P₂.cells := rfl
      have : SkewCornerDescent.Matrix.polynomialSpan P₂.schur = SkewGluing.span P₂.cells := by
        rw [show P₂.schur = (toCornerProfile P₂).schur from rfl, e1, ← e2, e4]
      rw [this, e3]; rfl
    rw [h3, hsp] at h2
    omega
  have hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ B - A := fun u hu => by
    rw [← hsp]
    exact Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hu
  refine ⟨⟨hf, hfs, (by omega), hp, hTop, hd, O₁, O₂, hM, hMne, hP, hsrc O₁, hsw⟩, ?_⟩
  exact ⟨⟨i0, hi0, hAi⟩, hmax⟩

/-- **A positive component of the mate opens on the pitch grid**, given the source facts. -/
theorem component_opens_on_grid {n₁ n₂ p w : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} (hp : 0 < p)
    (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hb : 2 ≤ B - A)
    (hsw : (p : ℤ) ∣ ((B - A : ℕ) : ℤ) - w)
    (hsrc : ∀ O : ProfileOcc P₁ (compProfile h0).schur (B - A), ∀ j, j ≤ O.r →
      (p : ℤ) ∣ ((O.e j : ℤ) - O.a j - w)) :
    ∃ j, A = j * p := by
  obtain ⟨S, ⟨i, hi, hA⟩, -⟩ := setting_of_component hp hM hP h0 hb hsw hsrc
  obtain ⟨j, hj⟩ := S.opens_on_grid S.matchingC (k := i + 1) (by omega)
  exact ⟨j, by rw [← hA]; exact hj⟩

/-- **`LargeOnGrid` of the mate from the source grid facts.**  Every positive component of span at
least `p` (with `w < p`, `p ≥ 2`) opens on the grid and closes at phase `w`, if the source
occurrences of the prime of each such component satisfy `hsw`, `hsrc`. -/
theorem largeOnGrid_of_sources {n₁ n₂ p w : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (hp2 : 2 ≤ p) (hw : w < p) (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hsw : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A →
      (p : ℤ) ∣ ((B - A : ℕ) : ℤ) - w)
    (hsrc : ∀ A B (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ O : ProfileOcc P₁ (compProfile h0).schur (B - A), ∀ j, j ≤ O.r →
        (p : ℤ) ∣ ((O.e j : ℤ) - O.a j - w)) :
    LargeOnGrid P₂ p w := by
  intro A B h0 hspan
  obtain ⟨j, hj⟩ := component_opens_on_grid (by omega) hM hP h0 (by omega) (hsw A B h0 hspan)
    (hsrc A B h0 hspan)
  obtain ⟨c, hc⟩ := hsw A B h0 hspan
  have hc0 : 0 ≤ c := by
    have : (0 : ℤ) < p := by omega
    have h1 : (p : ℤ) ≤ ((B - A : ℕ) : ℤ) := by exact_mod_cast hspan
    nlinarith
  refine ⟨j, c.toNat, hj, ?_⟩
  have h1 : ((B - A : ℕ) : ℤ) = (B : ℤ) - A := by
    have := h0.1; omega
  have h2 : (B : ℤ) = ((j * p + (c.toNat + 0) * p + w : ℕ) : ℤ) := by
    have h3 : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hc0
    push_cast
    rw [h3]
    have : (A : ℤ) = j * p := by exact_mod_cast hj
    nlinarith
  have : B = j * p + (c.toNat + 0) * p + w := by exact_mod_cast h2
  rw [this]; ring

/-- **`hsrc` from the grid positions of the source occurrences.**  If every occurrence start
`a j` (`1 ≤ j ≤ r`) is a multiple of `p`, the occurrence span `s` is `≡ w` and the span of the
source profile is `M p + w`, then `p ∣ e j - a j - w` for `j ≤ r`. -/
theorem hsrc_of_grid {n p w s M : ℕ} {PF : Profile n} {f : Lambda} (O : ProfileOcc PF f s)
    (hgrid : ∀ j, 1 ≤ j → j ≤ O.r → ∃ c, O.a j = c * p)
    (hsw : (p : ℤ) ∣ (s : ℤ) - w) (hspan : Prof.span PF = M * p + w) :
    ∀ j, j ≤ O.r → (p : ℤ) ∣ ((O.e j : ℤ) - O.a j - w) := by
  intro j hj
  rcases Nat.lt_or_ge j O.r with hjr | hjr
  · rw [O.e_eq j hjr]
    obtain ⟨c', hc'⟩ := hgrid (j + 1) (by omega) (by omega)
    obtain ⟨k, hk⟩ := hsw
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [O.flags.a_zero, hc']
      exact ⟨c' + k, by push_cast; linarith⟩
    · obtain ⟨c, hc⟩ := hgrid j hj0 (by omega)
      rw [hc, hc']
      exact ⟨c' - c + k, by push_cast; linarith⟩
  · have hjr' : j = O.r := by omega
    subst hjr'
    obtain ⟨c, hc⟩ := hgrid O.r O.r_pos le_rfl
    rw [O.flags.e_last, hspan, hc]
    exact ⟨(M : ℤ) - c, by push_cast; ring⟩

/-- **The phase of the large components of the mate of a composite source**: `p ∣ (B - A) - w`
for every positive component of span at least `p`, from the transport theorem and the chart
identification `hcells`. -/
theorem composite_phase {n₂ p w m : ℕ} {P₁ : Profile (m + 1)} {P₂ : Profile n₂}
    {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : ω.width = w)
    {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) (hcard : 2 ≤ D.card)
    (hcells : P₁.cells = ω.compose D)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {A B : ℕ} (h : IsPosComp (profRows P₂, profCols P₂) A B) (hs : p ≤ B - A) :
    (p : ℤ) ∣ ((B - A : ℕ) : ℤ) - w := by
  have hcorner : (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det =
      CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMarked ω).compose D))
        ((isLegal_toCorner ω).mpr hω |>.connected_compose (isConnectedSkew_iff.mpr hD)).1.interior := by
    rw [← hP, corner_det_eq_interior P₁]
    refine CornerGluing.cellSchur_congr ?_ _ _
    rw [hcells, toCornerMarked_compose']
  have hpe : (toCornerMarked ω).period = (p : ℤ) := by rw [← hper]; rfl
  have hwe : (toCornerMarked ω).width = (w : ℤ) := by rw [← hwid]; rfl
  obtain ⟨C, -, hph⟩ := largeComponent_is_child P₂ hω hD hcard hcorner h
    (by rw [hpe]; exact_mod_cast hs)
  rw [hph, hpe, hwe]
  exact ⟨(CornerGluing.span C.1 : ℤ), by ring⟩

/-- **`LargeOnGrid` of the mate of a composite source**, with the phase `hsw` derived from the
transport theorem.  The source profile has the cells of `ω ∘ D` (`hcells`, the chart
identification); `hsrc` remains the source grid input. -/
theorem largeOnGrid_of_composite {n₂ p w m : ℕ} {P₁ : Profile (m + 1)} {P₂ : Profile n₂}
    {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : ω.width = w)
    {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) (hcard : 2 ≤ D.card)
    (hcells : P₁.cells = ω.compose D) (hp2 : 2 ≤ p) (hw : w < p)
    (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hsrc : ∀ A B (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ O : ProfileOcc P₁ (compProfile h0).schur (B - A), ∀ j, j ≤ O.r →
        (p : ℤ) ∣ ((O.e j : ℤ) - O.a j - w)) :
    LargeOnGrid P₂ p w :=
  largeOnGrid_of_sources hp2 hw hM hP
    (fun A B h hs => composite_phase hω hper hwid hD hcard hcells hP h hs) hsrc

end SkewRestorationClock.Grid
