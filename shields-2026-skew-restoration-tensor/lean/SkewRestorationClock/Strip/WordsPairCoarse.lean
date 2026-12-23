/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairCoarse.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Strip.WordsPairCoframe
import SkewRestorationClock.Windows.BordersWinIsChartOf

/-!
# One coarse letter series for all outers, and `CoarseData` from the padded inverses

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`) and
«Whole components and the two end
windows» (`lem:windows`).

`coframe_uniform_gapped` is `coframeOf_gapped` with the outer quantified inside: one pair of coarse
letter series `Hc`, `Hc'` (the phases are `1`, the signal a gapped inverse) serves every connected
outer of span at most `m₀`, with padded inverses of its coarse squares in both reads.
`coarseData_of_lc` turns the two padded inverses of an outer `D` into
`CoarseData Hc Hc' D (span D)`: the series `l' = unitU _ Lc' Hc'` of the half-turned square
satisfies the conditions on `l'`.
`p4w1_uniform`, `p3w1_uniform` instantiate both at the marks of the new pairs.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Probes SkewRestorationClock.Windows PowerSeries

/-- **`CoarseData` from the padded inverses of the coarse squares of `D` and of its half-turn.** -/
theorem coarseData_of_lc {D : Diagram} (hD : IsConnectedSkew D) {Hc Hc' : LambdaField⟦X⟧}
    (hL : ∃ Lc : Matrix (Fin (Prof.span (cellProfile D).2 + 1))
        (Fin (Prof.span (cellProfile D).2 + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span (cellProfile D).2) Hc) Lc
        (Finset.univ.image (Prof.properCol (cellProfile D).2))
        (Finset.univ.image (Prof.properRow (cellProfile D).2)))
    (hL' : ∃ Lc' : Matrix (Fin (Prof.span (cellProfile (rotate D)).2 + 1))
        (Fin (Prof.span (cellProfile (rotate D)).2 + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate D)).2) Hc') Lc'
        (Finset.univ.image (Prof.properCol (cellProfile (rotate D)).2))
        (Finset.univ.image (Prof.properRow (cellProfile (rotate D)).2))) :
    CoarseData Hc Hc' D (span D) := by
  obtain ⟨Lc', hLc'⟩ := hL'
  refine ⟨hL, unitU (Prof.span (cellProfile (rotate D)).2) Lc' Hc', ?_⟩
  obtain ⟨h0, hY, hX⟩ := unitU_flags (cellProfile (rotate D)).2 hLc'
  have hr := isConnectedSkew_rotate hD
  have hsp : Prof.span (cellProfile (rotate D)).2 = span D := by
    rw [span_cellProfile hr, span_rotate]
  refine ⟨h0, fun j hj1 hj2 hy => hY j hj1 (by omega) (by rw [← wordY_cellProfile hr]; exact hy),
    fun j hj hx => hX j (by omega) (by rw [← wordX_cellProfile hr]; exact hx)⟩

/-- The conclusion of `coframe_uniform_gapped`. -/
def UniformCoframe (ω : MarkedInner) (R : Diagram) (p m₀ : ℕ) : Prop :=
  ∃ (s0 t0 s1 t1 : ℕ) (Hc Hc' : LambdaField⟦X⟧),
      ω.HasPhases s0 t0 ∧ ω.rotate.HasPhases s1 t1 ∧
      coeff s0 (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0 ∧
      coeff s1 (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0 ∧
      (∀ i, coeff i Hc = coeff (i * p + s0) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
        coeff s0 (diagSignal (ω.compose R) (xPortLabel ω.case))) ∧
      (∀ i, coeff i Hc' = coeff (i * p + s1)
          (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
        coeff s1 (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case))) ∧
      ∀ A : Diagram, IsConnectedSkew A → span A ≤ m₀ →
        (∃ Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1))
            (Fin (Prof.span (cellProfile A).2 + 1)) LambdaField,
          IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) Hc) Lc
            (Finset.univ.image (Prof.properCol (cellProfile A).2))
            (Finset.univ.image (Prof.properRow (cellProfile A).2))) ∧
        (∃ Lc' : Matrix (Fin (Prof.span (cellProfile (rotate A)).2 + 1))
            (Fin (Prof.span (cellProfile (rotate A)).2 + 1)) LambdaField,
          IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate A)).2) Hc') Lc'
            (Finset.univ.image (Prof.properCol (cellProfile (rotate A)).2))
            (Finset.univ.image (Prof.properRow (cellProfile (rotate A)).2)))

/-- **The coframe input with one pair of letter series for all outers of span at most `m₀`.** -/
theorem coframe_uniform_gapped {ω : MarkedInner} {R : Diagram} {p m₀ : ℕ} (hω : ω.IsLegal)
    (hp : 1 < p) (hwid : ω.width = 1) (hW : ω.W.Nonempty)
    (hYa : xPortLabel ω.case = Label.Y) (hYb : xPortLabel ω.rotate.case = Label.Y)
    (Yp Yq : ℕ → Prop) [DecidablePred Yp] [DecidablePred Yq] (hYp1 : Yp 1) (hYq1 : Yq 1)
    (hgp : ∀ k, 0 < k → ¬ Yp k → k % p ≠ 1) (hgq : ∀ k, 0 < k → ¬ Yq k → k % p ≠ 1)
    (h1 : 1 < span (ω.compose R)) (h1' : 1 < span (ω.rotate.compose (rotate R)))
    (hcoef : ∀ k, k < span (ω.compose R) →
      coeff k (diagU (ω.compose R)) = algebraMap Lambda LambdaField (gapU Yp k))
    (hcoef' : ∀ k, k < span (ω.rotate.compose (rotate R)) →
      coeff k (diagU (ω.rotate.compose (rotate R))) = algebraMap Lambda LambdaField (gapU Yq k))
    (hm : ∀ i, i ≤ m₀ → i * p + 1 < span (ω.compose R))
    (hm' : ∀ i, i ≤ m₀ → i * p + 1 < span (ω.rotate.compose (rotate R))) :
    UniformCoframe ω R p m₀ := by
  unfold UniformCoframe
  have hωr := MarkedInner.isLegal_rotate hω
  have hWr : ω.rotate.W.Nonempty := by
    have hup : ω.upper.Nonempty := by
      unfold MarkedInner.upper SkewGluing.translate; exact hW.image _
    change (SkewGluing.rotate ω.upper).Nonempty
    unfold SkewGluing.rotate; exact hup.image _
  have hwidr : ω.rotate.width = 1 := by rw [MarkedInner.width_rotate]; exact hwid
  have hone : ∀ {μ : MarkedInner}, μ.width = 1 → μ.W.Nonempty → ∀ s t : ℕ, μ.HasPhases s t →
      s = 1 := by
    intro μ hμ hWμ s t hph
    rcases hph with ⟨hWe, -, -⟩ | ⟨-, hP⟩
    · exact absurd hWμ (by rw [hWe]; exact Finset.not_nonempty_empty)
    · have h1 := hP.1
      have h2 := hP.2.1
      have e : (μ.widthZ : ℤ) = ((μ.width : ℕ) : ℤ) := rfl
      rw [e, hμ] at h2
      omega
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨s1, t1, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hωr
  obtain ⟨⟨hs1, -, ht1, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph'
  obtain ⟨s'', rfl⟩ := Int.eq_ofNat_of_zero_le hs1
  obtain ⟨t'', rfl⟩ := Int.eq_ofNat_of_zero_le ht1
  have e1 : s' = 1 := hone hwid hW _ _ hph
  have e2 : s'' = 1 := hone hwidr hWr _ _ hph'
  subst e1; subst e2
  have d1 : diagSignal (ω.compose R) (xPortLabel ω.case) = diagU (ω.compose R) := by
    rw [hYa]; rfl
  have d2 : diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case) =
      diagU (ω.rotate.compose (rotate R)) := by
    rw [hYb]; rfl
  have hn1 : coeff 1 (diagU (ω.compose R)) ≠ 0 := by
    rw [hcoef 1 h1, gapU_one Yp hYp1, map_neg]
    refine neg_ne_zero.2 fun h => ?_
    exact MvPolynomial.X_ne_zero _ ((IsFractionRing.injective Lambda LambdaField)
      (h.trans (map_zero _).symm))
  have hn2 : coeff 1 (diagU (ω.rotate.compose (rotate R))) ≠ 0 := by
    rw [hcoef' 1 h1', gapU_one Yq hYq1, map_neg]
    refine neg_ne_zero.2 fun h => ?_
    exact MvPolynomial.X_ne_zero _ ((IsFractionRing.injective Lambda LambdaField)
      (h.trans (map_zero _).symm))
  refine ⟨1, t', 1, t'', PowerSeries.mk fun i => coeff (i * p + 1) (diagU (ω.compose R)) /
      coeff 1 (diagU (ω.compose R)),
    PowerSeries.mk fun i => coeff (i * p + 1) (diagU (ω.rotate.compose (rotate R))) /
      coeff 1 (diagU (ω.rotate.compose (rotate R))), hph, hph', ?_, ?_, ?_, ?_, ?_⟩
  · rw [d1]; exact hn1
  · rw [d2]; exact hn2
  · intro i; rw [coeff_mk, d1]
  · intro i; rw [coeff_mk, d2]
  · intro A hA hAs
    have hAr := isConnectedSkew_rotate hA
    refine ⟨(gapped_read hp hA Yp hYp1 hgp h1 hcoef (fun i hi => hm i (by omega))).2,
      (gapped_read hp hAr Yq hYq1 hgq h1' hcoef' (fun i hi => hm' i (by
        rw [span_rotate] at hi; omega))).2⟩

/-- The uniform coframe input at `markP4W1` over the row `(7)`, for every outer of span `≤ 6`. -/
theorem p4w1_uniform : UniformCoframe markP4W1 (skewOf [7] []) 4 6 := by
  obtain ⟨hR, hs1, hs2, hx1, hx2, hf, ht, hy1, hy2⟩ := p4w1_row_words
  have hω := markP4W1_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  exact coframe_uniform_gapped (Yp := fun k => k % 4 ≠ 3) (Yq := fun k => k % 4 ≠ 2) (m₀ := 6) hω
    (by norm_num) markP4W1_width (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro k _ h; omega) (by intro k _ h; omega) (by omega) (by omega)
    (diagU_coeff_gapU hB _ hx1 (fun k h1 h2 => by rw [hs1] at h2; exact (hf k h1 h2).1)
      (fun k h1 h2 => by rw [hs1] at h2; exact (hf k h1 h2).2) hy1 (by omega))
    (diagU_coeff_gapU hB' _ hx2 (fun k h1 h2 => by rw [hs2] at h2; exact (ht k h1 h2).1)
      (fun k h1 h2 => by rw [hs2] at h2; exact (ht k h1 h2).2) hy2 (by omega))
    (fun i hi => by rw [hs1]; omega) (fun i hi => by rw [hs2]; omega)

/-- The uniform coframe input at `markP3W1` over the row `(8)`, for every outer of span `≤ 7`. -/
theorem p3w1_uniform : UniformCoframe markP3W1 (skewOf [8] []) 3 7 := by
  obtain ⟨hR, hs1, hs2, hx1, hx2, hf, ht, hy1, hy2⟩ := p3w1_row_words
  have hω := markP3W1_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  exact coframe_uniform_gapped (Yp := fun _ => True) (Yq := fun _ => True) (m₀ := 7) hω
    (by norm_num) markP3W1_width (by decide) (by decide) (by decide) trivial trivial
    (by intro k _ h; exact absurd trivial h) (by intro k _ h; exact absurd trivial h)
    (by omega) (by omega)
    (diagU_coeff_gapU hB _ hx1
      (fun k h1 h2 => by rw [hs1] at h2; exact iff_true_intro (hf k h1 h2).1)
      (fun k h1 h2 => by rw [hs1] at h2; exact iff_true_intro (hf k h1 h2).2) hy1 (by omega))
    (diagU_coeff_gapU hB' _ hx2
      (fun k h1 h2 => by rw [hs2] at h2; exact iff_true_intro (ht k h1 h2).1)
      (fun k h1 h2 => by rw [hs2] at h2; exact iff_true_intro (ht k h1 h2).2) hy2 (by omega))
    (fun i hi => by rw [hs1]; omega) (fun i hi => by rw [hs2]; omega)

end SkewRestorationClock.Strip
