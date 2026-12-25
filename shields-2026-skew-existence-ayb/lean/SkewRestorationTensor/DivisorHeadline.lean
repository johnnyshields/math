/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DivisorHeadline.lean (cited tensor)
import SkewRestorationTensor.ChartDescent
import SkewRestorationTensor.CornerComparison
import SkewRestorationTensor.DegenerateDivisorTest
import SkewRestorationTensor.FiberClassAssembly

/-!
# From the domino case to the headline comparison

The normalized pitch descent and the prescribed marked fiber use the actual one-step comparison
from `thm:divisor`. The only comparison input is the case of a domino source outer.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

private theorem exists_normalChart {B : NormalDiagram} {p : ℕ}
    (h : HasProperPitch B.val p) : ∃ E, NormalChart B p E := by
  obtain ⟨χ, hχ, hB, hp⟩ := h
  let A := χ.ω.E
  have hA : IsConnectedSkew A := hχ.2.2.2.1.1
  let E : NormalDiagram := ⟨normalize A, isConnectedSkew_translate _ hA, by
    rw [SkewGluing.normalize, sw_translate hA.2.1, add_neg_cancel]⟩
  exact ⟨E, χ, hχ, hB, hp, rfl⟩

private theorem normalize_rotated_normalize {B : Diagram} (hn : B.Nonempty) :
    normalize (rotate (normalize B)) = normalize (rotate B) := by
  have he : rotate (normalize B) = translate (sw B) (rotate B) := by
    rw [SkewGluing.normalize, rotate_translate_eq, neg_neg]
  rw [he]
  exact normalize_translate (hn.image _) _

private theorem normalized_ne_of_same_inner {χ θ : Chart} {E K : NormalDiagram}
    (hχ : χ.IsProperLegal) (hE : normalize χ.ω.E = E.val) (hK : normalize θ.ω.E = K.val)
    (hne : K ≠ E) (hnt : K ≠ normalTurn E) : ¬ SameInnerUpToTurn χ.ω.E θ.ω.E := by
  rintro ⟨t, h | h⟩
  · apply hne (Subtype.ext ?_)
    rw [← hK, ← hE, h, normalize_translate hχ.2.2.2.1.1.2.1]
  · apply hnt (Subtype.ext ?_)
    change K.val = normalize (rotate E.val)
    have hc := hχ.2.2.2.1.1
    rw [← hK, ← hE, h, normalize_translate (isConnectedSkew_rotate hc).2.1,
      normalize_rotated_normalize hc.2.1]

private theorem normal_chart_step_of_domino (domino : DominoComparisonStep)
    {B H E K : NormalDiagram} {p : ℕ} (hB : NormalChart B p E) (hH : NormalChart H p K)
    (hS : cellSchur B.val = cellSchur H.val) (hne : K ≠ E) (hnt : K ≠ normalTurn E) :
    ∃ g T U, g ∣ p ∧ 1 < g ∧ g < p ∧ NormalChart B g T ∧ NormalChart H g U := by
  obtain ⟨χ, hχ, ⟨t, hB'⟩, hp, hE⟩ := hB
  obtain ⟨θ, hθ, ⟨u, hH'⟩, hp', hK⟩ := hH
  have hP := hS
  rw [hB', hH', cellSchur_translate, cellSchur_translate] at hP
  obtain ⟨g, hd, hg, hgp, hb, hh, _, _⟩ := compare_chart_pair_of_domino domino hχ hθ hp hp'
    hP (normalized_ne_of_same_inner hχ hE hK hne hnt)
  have hb' : HasProperPitch B.val g := hB'.symm ▸ (hasProperPitch_translate_iff _ t g).mpr hb
  have hh' : HasProperPitch H.val g := hH'.symm ▸ (hasProperPitch_translate_iff _ u g).mpr hh
  obtain ⟨T, hT⟩ := exists_normalChart hb'
  obtain ⟨U, hU⟩ := exists_normalChart hh'
  exact ⟨g, T, U, hd, hg, hgp, hT, hU⟩

/-- The full normalized common-divisor alternative follows from the domino source comparison.
The normalization, corner reduction, discrete reduction, and pitch descent are discharged. -/
theorem normal_common_divisor_alternative_of_domino (domino : DominoComparisonStep)
    {B H E K : NormalDiagram} {p : ℕ} (hB : NormalChart B p E) (hH : NormalChart H p K)
    (hS : cellSchur B.val = cellSchur H.val) :
    cellSchur E.val = cellSchur K.val ∧
      (K ≠ E → K ≠ normalTurn E →
        ∃ g T, g ∣ p ∧ 1 < g ∧ g < p ∧ DivisorFree NormalChart T g ∧
          ∀ X ∈ [B, H, E, K], NormalChart X g T ∨ NormalChart X g (normalTurn T)) := by
  refine ⟨?_, fun hne hnt =>
    normal_common_divisor_free_inner_of_step (fun ⦃_ _ _ _ _⦄ hB' hH' hS' hne' hnt' =>
      normal_chart_step_of_domino domino hB' hH' hS' hne' hnt') hB hH hS hne hnt⟩
  obtain ⟨χ, hχ, ⟨t, hB'⟩, hp, hE⟩ := hB
  obtain ⟨θ, hθ, ⟨u, hH'⟩, hp', hK⟩ := hH
  rw [hB', hH', cellSchur_translate, cellSchur_translate] at hS
  rw [← hE, ← hK, SkewGluing.normalize, SkewGluing.normalize, cellSchur_translate,
    cellSchur_translate]
  exact chart_inner_schur_eq hχ hθ (hp.trans hp'.symm) hS

/-- For a divisor-free inner the marked fiber uses only the domino comparison and restoration
on the specified mates. The general one-step producer is not a premise. -/
theorem fiber_class_eq_of_divisor_free_and_domino {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g)
    (restore : ∀ H, connectedClass (cellSchur χ.parent) H →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p)
    (domino : DominoComparisonStep) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  apply fiber_class_eq_of_divisor_free_and_step hχ hp free restore
  intro H ψ hH hψ ⟨t, ht⟩ hψp hne
  have hS := hH.2.symm
  rw [ht, cellSchur_translate] at hS
  obtain ⟨g, hd, hg, hgp, hgχ, _⟩ := compare_chart_pair_of_domino domino hχ hψ hp hψp hS hne
  exact ⟨g, hd, hg, hgp, hgχ⟩

/-- The least proper divisor pitch of a given chart has a divisor-free inner. If the pitch
drops, the original inner admits a proper chart with the exact same mark, after changing
the outer by the ordinary gauge when necessary (`cor:fiber`). -/
theorem exists_minimal_divisor_common_mark {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) :
    ∃ g ψ, g ∣ p ∧ 1 < g ∧ g ≤ p ∧ ψ.IsProperLegal ∧ ψ.IsChartOf χ.parent ∧
      ψ.period = (g : ℤ) ∧ (g = p → ψ = χ) ∧
      (∀ d, d ∣ g → 1 < d → d < g → ¬ HasProperPitch ψ.ω.E d) ∧
      (g < p → ∃ A : Diagram, (⟨A, ψ.ω⟩ : Chart).IsProperLegal ∧
        (⟨A, ψ.ω⟩ : Chart).IsChartOf χ.ω.E) := by
  classical
  have hp₂ := (chart_numerics hp.symm hχ).2.1
  let T (g : ℕ) := g ∣ p ∧ 1 < g ∧ HasProperPitch χ.parent g
  have hχchart : χ.IsChartOf χ.parent := ⟨0, translate_zero.symm⟩
  have hex : ∃ g, T g := ⟨p, dvd_refl p, by omega, χ, hχ, hχchart, hp⟩
  let g := Nat.find hex
  obtain ⟨hg, hg₁, ψ, hψ, hψchart, hψp⟩ := Nat.find_spec hex
  have hle : g ≤ p := Nat.find_min' hex ⟨dvd_refl p, by omega, χ, hχ, hχchart, hp⟩
  have hPar := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have free {C : Chart} (hC : C.IsProperLegal) (hchart : C.IsChartOf χ.parent)
      (hCp : C.period = g) (d : ℕ) (hd : d ∣ g) (hd₁ : 1 < d) (hlt : d < g) :
      ¬ HasProperPitch C.ω.E d := by
    intro hinner
    have parent := (properPitch_parent_iff_inner hPar hC hchart hCp hd₁ hlt hd).mpr hinner
    exact (not_le_of_gt hlt) (Nat.find_min' hex ⟨hd.trans hg, hd₁, parent⟩)
  by_cases h : g = p
  · have hpg : χ.period = g := hp.trans (congrArg (· : ℕ → ℤ) h.symm)
    exact ⟨g, χ, hg, hg₁, hle, hχ, hχchart, hpg, fun _ => rfl, free hχ hχchart hpg,
      fun hl => ((ne_of_lt hl) h).elim⟩
  refine ⟨g, ψ, hg, hg₁, hle, hψ, hψchart, hψp, fun hg' => (h hg').elim,
    free hψ hψchart hψp, fun hlt => ?_⟩
  obtain ⟨_, hExist, hInner⟩ := divisor_test_words hPar hχ hχchart hp hg₁ hlt hg
  obtain ⟨ξ, hξ, hξchart, hξp⟩ := hExist.mp ⟨ψ, hψ, hψchart, hψp⟩
  obtain ⟨t, ht⟩ := hInner ψ ξ hψ hψchart hψp hξ hξchart hξp
  obtain ⟨A, hA, hAcard, hξeq⟩ := fixed_inner_parent_with_mark hψ hξ
    (hξp.trans hψp.symm) ht
  obtain ⟨u, hu⟩ := hξchart
  refine ⟨A, ⟨hA, hAcard, hψ.2.2.1, hψ.2.2.2⟩, u + t, ?_⟩
  change χ.ω.E = translate (u + t) (ψ.ω.compose A)
  rw [hu, hξeq, translate_translate]

end SkewRestorationTensor
