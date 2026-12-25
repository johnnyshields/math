/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Templates

/-!
# Lifting a template from the outers

A common template of pitch `k` on two outers lifts, through one marked inner of pitch `f`, to a
common template of pitch `k f` on the composites (the lift used in `lem:maximal`).  Consequently
at a largest pitch the two outers have no common template of proper pitch.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification

/-- **The two ports.**  Each outer label is read, possibly complemented, at one fixed labeled
phase of every block of a composite. -/
theorem exists_ports {ω : MarkedInner} {p s t : ℕ} (hω : ω.IsLegal) (hp : ω.period = p)
    (hph : ω.HasPhases s t) :
    ∃ (port : Label → Label × ℕ) (g : Label → ℤ → ℤ),
      (∀ ℓ, port ℓ ∈ portSlots ω.case s t) ∧
      (∀ v ∈ portSlots ω.case s t, ∃ ℓ, port ℓ = v) ∧
      ∀ (D : Diagram), IsConnectedSkew D → ∀ j ≤ span D, ∀ ℓ,
        word (wordX (ω.compose D)) (wordY (ω.compose D)) (port ℓ).1 (j * p + (port ℓ).2)
          = g ℓ (word (wordX D) (wordY D) ℓ j) := by
  have key : ∀ (D : Diagram), IsConnectedSkew D → ∀ j ≤ span D,
      PortEquations ω.case (wordX (ω.compose D)) (wordY (ω.compose D)) p s t j
        (wordX D j) (wordY D j) := fun D hD j hj => compose_ports_words hω hp hph hD hj
  cases hc : ω.case <;> simp only [hc, PortEquations] at key
  · refine ⟨fun ℓ => match ℓ with | .X => (.X, s) | .Y => (.Y, t), fun _ z => z,
      fun ℓ => by cases ℓ <;> simp [portSlots], fun v hv => ?_, fun D hD j hj ℓ => ?_⟩
    · simp only [portSlots, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [⟨.X, rfl⟩, ⟨.Y, rfl⟩]
    · cases ℓ
      exacts [(key D hD j hj).1, (key D hD j hj).2]
  · refine ⟨fun ℓ => match ℓ with | .X => (.Y, s) | .Y => (.X, t), fun _ z => 1 - z,
      fun ℓ => by cases ℓ <;> simp [portSlots], fun v hv => ?_, fun D hD j hj ℓ => ?_⟩
    · simp only [portSlots, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [⟨.Y, rfl⟩, ⟨.X, rfl⟩]
    · cases ℓ
      exacts [(key D hD j hj).2, (key D hD j hj).1]
  · refine ⟨fun ℓ => match ℓ with | .X => (.X, s) | .Y => (.X, t),
      fun ℓ z => match ℓ with | .X => z | .Y => 1 - z,
      fun ℓ => by cases ℓ <;> simp [portSlots], fun v hv => ?_, fun D hD j hj ℓ => ?_⟩
    · simp only [portSlots, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [⟨.X, rfl⟩, ⟨.Y, rfl⟩]
    · cases ℓ
      exacts [(key D hD j hj).1, (key D hD j hj).2]
  · refine ⟨fun ℓ => match ℓ with | .X => (.Y, s) | .Y => (.Y, t),
      fun ℓ z => match ℓ with | .X => 1 - z | .Y => z,
      fun ℓ => by cases ℓ <;> simp [portSlots], fun v hv => ?_, fun D hD j hj ℓ => ?_⟩
    · simp only [portSlots, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [⟨.Y, rfl⟩, ⟨.X, rfl⟩]
    · cases ℓ
      exacts [(key D hD j hj).2, (key D hD j hj).1]

/-- **The lift of a template**: a common template of pitch `k` on the outers gives one of pitch
`k f` on the composites through a marked inner of pitch `f`. -/
theorem commonTemplate_lift (hP : PitchStatement) {χ χ' : Chart} {F G : Diagram} {f k : ℕ}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (hF : χ.IsChartOf F)
    (hG : χ'.IsChartOf G) (hf : χ.period = f) (hFc : IsConnectedSkew F)
    (hGc : IsConnectedSkew G) (h : cellSchur G = cellSchur F)
    (ht : CommonTemplate k χ.D χ'.D) : CommonTemplate (k * f) F G := by
  obtain ⟨s, t, hph, hs, ht', -, hVF, hVG⟩ :=
    exists_phases_of_charts hP hχ hχ' hω hF hG hf hFc hGc h
  obtain ⟨hspanF, hM, hf2, hwf⟩ := chart_numbers hχ hF hf
  have hspan : span F = span G := (coequal_invariants hFc hGc h.symm).1
  obtain ⟨hsD, S, hS, hc⟩ := ht
  obtain ⟨port, g, -, hsurj, hport⟩ := exists_ports hχ.2.2.2 hf hph
  refine ⟨hspan, S.image fun v => ((port v.1).1, v.2 * f + (port v.1).2),
    Finset.card_image_le.trans hS, fun ℓ r hr hv => ?_⟩
  have hfpos : 0 < f := by omega
  have hx : r % f < f := Nat.mod_lt _ hfpos
  have hq : r / f < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k f ▸ hr)
  have hr' : r / f * f + r % f = r := Nat.div_add_mod' r f
  have hmodf : ∀ i, i % (k * f) = r → i % f = r % f := fun i hi => by
    rw [← hi, Nat.mod_mul_left_mod]
  by_cases hslot : (ℓ, r % f) ∈ portSlots χ.ω.case s t
  swap
  · have hFv : (ℓ, r % f) ∉ diagramVariesSet F f := by rw [hVF]; exact hslot
    have hGv : (ℓ, r % f) ∉ diagramVariesSet G f := by rw [hVG]; exact hslot
    have hcF := not_varies_iff.mp fun hcon => hFv (mem_variesSet.mpr ⟨hx, hcon⟩)
    have hcG := not_varies_iff.mp fun hcon => hGv (mem_variesSet.mpr ⟨hx, hcon⟩)
    have hfN : f ≤ span F := by
      have : 1 * f ≤ span χ.D * f := Nat.mul_le_mul_right f (by omega)
      omega
    have h0 : word (wordX F) (wordY F) ℓ (r % f) = word (wordX G) (wordY G) ℓ (r % f) := by
      refine word_eq_of_lt_period hχ.2.2.2 hχ.1 hχ'.1 (IsTranslate.symm ?_).symm
        (IsTranslate.symm ?_).symm hf hx (by omega) (by omega) ℓ
      · exact hF
      · rw [← hω]; exact hG
    refine ⟨word (wordX F) (wordY F) ℓ (r % f), fun i hi hir => ?_⟩
    refine ⟨hcF i _ hi (by omega) (hmodf i hir) (Nat.mod_eq_of_lt hx), ?_⟩
    rw [h0]
    exact hcG i _ (hspan ▸ hi) (by omega) (hmodf i hir) (Nat.mod_eq_of_lt hx)
  obtain ⟨ℓ', hℓ'⟩ := hsurj _ hslot
  have h1 : (port ℓ').1 = ℓ := congrArg Prod.fst hℓ'
  have h2 : (port ℓ').2 = r % f := congrArg Prod.snd hℓ'
  have hmem : (ℓ', r / f) ∉ S := fun hm =>
    hv (Finset.mem_image.mpr ⟨_, hm, by simp only [h1, h2, hr']⟩)
  obtain ⟨c, hc⟩ := hc ℓ' (r / f) hq hmem
  refine ⟨g ℓ' c, fun i hi hir => ?_⟩
  have hif : i % f = r % f := hmodf i hir
  have hi' : i / f * f + r % f = i := hif ▸ Nat.div_add_mod' i f
  have hj : i / f ≤ span χ.D := by
    by_contra hcon
    have : (span χ.D + 1) * f ≤ i / f * f := Nat.mul_le_mul_right f (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hjk : i / f % k = r / f := by
    rw [← hir, Nat.mul_comm k f, Nat.mod_mul_right_div_self]
  obtain ⟨hcD, hcD'⟩ := hc (i / f) hj hjk
  have read : ∀ (ψ : Chart) (H : Diagram), ψ.IsProperLegal → ψ.ω = χ.ω → ψ.IsChartOf H →
      i ≤ span H → i / f ≤ span ψ.D →
      word (wordX H) (wordY H) ℓ i = g ℓ' (word (wordX ψ.D) (wordY ψ.D) ℓ' (i / f)) := by
    intro ψ H hψ hψω hH hiH hjD
    obtain ⟨u, hu⟩ := hH
    have hu' : H = translate u (χ.ω.compose ψ.D) := by rw [hu, Chart.parent, hψω]
    have hC : IsConnectedSkew (χ.ω.compose ψ.D) := hχ.2.2.2.isConnectedSkew_compose hψ.1
    have hiC : i ≤ span (χ.ω.compose ψ.D) := by rw [hu', span_translate] at hiH; exact hiH
    have h := hport ψ.D hψ.1 (i / f) hjD ℓ'
    rw [h1, h2, hi'] at h
    rw [← h, hu']
    cases ℓ
    exacts [wordX_translate hC u hiC, wordY_translate hC u hiC]
  refine ⟨?_, ?_⟩
  · rw [read χ F hχ rfl hF hi hj, hcD]
  · rw [read χ' G hχ' hω hG (hspan ▸ hi) (hsD ▸ hj), hcD']

/-- **At a largest pitch the outers have no common template of proper pitch** (`lem:maximal`, last
assertion), for two composites through one marked inner. -/
theorem not_commonTemplate_outers_of_max (hP : PitchStatement) {χ χ' : Chart} {F G : Diagram}
    {f k : ℕ} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω)
    (hF : χ.IsChartOf F) (hG : χ'.IsChartOf G) (hf : χ.period = f) (hFc : IsConnectedSkew F)
    (hGc : IsConnectedSkew G) (h : cellSchur G = cellSchur F)
    (hmax : ∀ f', 2 ≤ f' → f' ≤ span F / 2 → CommonTemplate f' F G → f' ≤ f) (hk : 2 ≤ k)
    (hkM : k ≤ span χ.D / 2) : ¬ CommonTemplate k χ.D χ'.D := by
  intro ht
  obtain ⟨hspanF, -, hf2, -⟩ := chart_numbers hχ hF hf
  have hlift := commonTemplate_lift hP hχ hχ' hω hF hG hf hFc hGc h ht
  have h2f : 2 * f ≤ k * f := Nat.mul_le_mul_right f hk
  have hle : k * f ≤ span F / 2 := by
    have : 2 * k * f ≤ span χ.D * f := Nat.mul_le_mul_right f (by omega)
    rw [Nat.mul_assoc] at this
    omega
  have := hmax (k * f) (by omega) hle hlift
  omega

end SkewExistenceAyb.Induction
