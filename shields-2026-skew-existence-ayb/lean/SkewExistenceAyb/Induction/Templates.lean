/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Statements
import SkewExistenceAyb.Classification.Factorization
import SkewRestorationClock.Words.ChartInner
import SkewRestorationClock.Words.PropTwoSlots

/-!
# Common templates of composites, and the maximal pitch of `lem:maximal`

Two composites through one marked inner with coequal parents have a common template at the
period.  Hence a coequal pair with a chart on one member has a common template at some pitch, in
one of the two readings of the mate, and `lem:maximal` reduces to the two properties of a template
of largest pitch.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification

variable {ω : MarkedInner}

/-- The span and the numerical conditions of a proper chart of pitch `p`. -/
theorem chart_numbers {χ : Chart} {F : Diagram} {p : ℕ} (hχ : χ.IsProperLegal)
    (hF : χ.IsChartOf F) (hp : χ.period = p) :
    span F = span χ.D * p + χ.ω.width ∧ 2 ≤ span χ.D ∧ 2 ≤ p ∧ χ.ω.width < p := by
  obtain ⟨hD, hc, hcE, hω⟩ := hχ
  obtain ⟨t, rfl⟩ := hF
  have hper : χ.ω.period = (p : ℤ) := hp
  have hspan : (span χ.parent : ℤ) = span χ.D * χ.ω.period + χ.ω.width :=
    MarkedInner.span_compose hD hω
  have hE := hω.1.span_eq
  have hn : 0 ≤ (χ.ω.width : ℤ) ∧ (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1
  have hM : 2 ≤ span χ.D := SkewGluing.two_le_span_of_two_le_card hD hc
  have hN : 2 ≤ span χ.ω.E := SkewGluing.two_le_span_of_two_le_card hω.1.1 hcE
  rw [hper] at hspan hE hn
  refine ⟨?_, hM, by omega, by omega⟩
  rw [span_translate]
  exact_mod_cast hspan

/-- A slot of the port table reads the two ends of the outer words, so it varies. -/
theorem portSlots_subset_variesSet {cs : AttachCase} {s t p M N : ℕ} {X Y x y : ℕ → ℤ}
    (hsp : s < p) (htp : t < p) (hs : M * p + s ≤ N) (ht : M * p + t ≤ N)
    (h0 : PortEquations cs X Y p s t 0 (x 0) (y 0))
    (hM : PortEquations cs X Y p s t M (x M) (y M))
    (hx0 : x 0 = 0) (hxM : x M = 1) (hy0 : y 0 = 1) (hyM : y M = 0) :
    portSlots cs s t ⊆ variesSet N p X Y := by
  have key : ∀ (ℓ : Label) (r : ℕ), r < p → M * p + r ≤ N →
      word X Y ℓ r ≠ word X Y ℓ (M * p + r) → (ℓ, r) ∈ variesSet N p X Y := by
    intro ℓ r hr hN hne
    refine mem_variesSet.mpr ⟨hr, r, Finset.mem_range.mpr (by omega), M * p + r,
      Finset.mem_range.mpr (by omega), Nat.mod_eq_of_lt hr, ?_, hne⟩
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  intro v hv
  cases cs <;> simp only [PortEquations, zero_mul, zero_add] at h0 hM <;>
    simp only [portSlots, Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with rfl | rfl
  all_goals
    refine key _ _ (by assumption) (by assumption) ?_
    simp only [word]
    omega

/-- The fixed residues of a composite read the inner: below the period the two words of
`ω ∘ D` do not depend on `D`. -/
theorem word_eq_of_lt_period (hω : ω.IsLegal) {D D' F G : Diagram} (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (hF : IsTranslate (ω.compose D) F)
    (hG : IsTranslate (ω.compose D') G) {p r : ℕ} (hp : ω.period = p) (hr : r < p)
    (hrF : r < span F) (hrG : r < span G) (ℓ : Label) :
    word (wordX F) (wordY F) ℓ r = word (wordX G) (wordY G) ℓ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · cases ℓ <;> simp [word, wordX_zero, wordY_zero]
  have hC := hω.isConnectedSkew_compose hD
  have hC' := hω.isConnectedSkew_compose hD'
  obtain ⟨u, rfl⟩ := hF
  obtain ⟨v, rfl⟩ := hG
  rw [span_translate] at hrF hrG
  have h := words_compose_first hω hD (k := r) (by omega) (by omega)
  have h' := words_compose_first hω hD' (k := r) (by omega) (by omega)
  cases ℓ
  · simp only [word]
    rw [wordX_translate hC u hrF.le, wordX_translate hC' v hrG.le]
    unfold wordX
    rw [ite_eq_right hr0.ne', ite_eq_right hr0.ne', ite_eq_left hrF, ite_eq_left hrG]
    exact h.2.trans h'.2.symm
  · simp only [word]
    rw [wordY_translate hC u hrF.le, wordY_translate hC' v hrG.le]
    unfold wordY
    rw [ite_eq_right hr0.ne', ite_eq_right hr0.ne', ite_eq_left hrF, ite_eq_left hrG]
    exact h.1.trans h'.1.symm

/-- The variable residues of two coequal composites through one marked inner are the two slots of
the port table, at the same phases. -/
theorem exists_phases_of_charts (hP : PitchStatement) {χ χ' : Chart} {F G : Diagram} {p : ℕ}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (hF : χ.IsChartOf F)
    (hG : χ'.IsChartOf G) (hp : χ.period = p) (hFc : IsConnectedSkew F)
    (hGc : IsConnectedSkew G) (h : cellSchur G = cellSchur F) :
    ∃ s t : ℕ, χ.ω.HasPhases s t ∧ s ≤ χ.ω.width ∧ t ≤ χ.ω.width ∧
      (diagramVariesSet F p).card = 2 ∧ diagramVariesSet F p = portSlots χ.ω.case s t ∧
      diagramVariesSet G p = portSlots χ.ω.case s t := by
  have hp' : χ'.period = p := by rw [← hp]; exact congrArg MarkedInner.period hω
  obtain ⟨hspanF, hM, hp2, hwp⟩ := chart_numbers hχ hF hp
  have hspan : span F = span G := (coequal_invariants hFc hGc h.symm).1
  have hVF : (diagramVariesSet F p).card = 2 := (hP F χ p ⟨hχ, hp⟩ hF F hFc rfl).1
  have hVG : (diagramVariesSet G p).card = 2 := (hP F χ p ⟨hχ, hp⟩ hF G hGc h).1
  obtain ⟨s, t, hph, hs, ht, hV, hports⟩ :=
    chart_phases hFc hχ hF hp rfl hp2 hM hwp hspanF hVF.le
  have hsub : portSlots χ.ω.case s t ⊆ diagramVariesSet G p := by
    have hD' := hχ'.1
    have hC' := hχ'.2.2.2.isConnectedSkew_compose hD'
    obtain ⟨hspanG, -, -, -⟩ := chart_numbers hχ' hG hp'
    rw [hω] at hspanG
    have hspanD : span χ'.D = span χ.D := by
      have : span χ'.D * p = span χ.D * p := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    obtain ⟨u, hu⟩ := hG
    have hu' : G = translate u (χ.ω.compose χ'.D) := by rw [hu, Chart.parent, hω]
    have hC'' : IsConnectedSkew (χ.ω.compose χ'.D) := by rw [← hω]; exact hC'
    have hspanC : span (χ.ω.compose χ'.D) = span G := by rw [hu', span_translate]
    have port : ∀ j, j ≤ span χ.D → PortEquations χ.ω.case (wordX G) (wordY G) p s t j
        (wordX χ'.D j) (wordY χ'.D j) := by
      intro j hj
      have h1 := compose_ports_words hχ.2.2.2 hp hph hD' (j := j) (by omega)
      have hjp : j * p ≤ span χ.D * p := Nat.mul_le_mul_right p hj
      have hsG : j * p + s ≤ span (χ.ω.compose χ'.D) := by omega
      have htG : j * p + t ≤ span (χ.ω.compose χ'.D) := by omega
      have e1 : wordX G (j * p + s) = wordX (χ.ω.compose χ'.D) (j * p + s) := by
        rw [hu']; exact wordX_translate hC'' u hsG
      have e2 : wordX G (j * p + t) = wordX (χ.ω.compose χ'.D) (j * p + t) := by
        rw [hu']; exact wordX_translate hC'' u htG
      have e3 : wordY G (j * p + s) = wordY (χ.ω.compose χ'.D) (j * p + s) := by
        rw [hu']; exact wordY_translate hC'' u hsG
      have e4 : wordY G (j * p + t) = wordY (χ.ω.compose χ'.D) (j * p + t) := by
        rw [hu']; exact wordY_translate hC'' u htG
      unfold PortEquations at h1 ⊢
      cases hc : χ.ω.case <;> simp only [hc] at h1 ⊢ <;> simp only [e1, e2, e3, e4] <;> exact h1
    refine portSlots_subset_variesSet (M := span χ.D) (x := wordX χ'.D) (y := wordY χ'.D)
      (by omega) (by omega) (by omega) (by omega) (port 0 (by omega)) (port _ le_rfl)
      (wordX_zero _) ?_ (wordY_zero _) ?_
    · rw [← hspanD]; exact wordX_span hD'
    · rw [← hspanD]; exact wordY_span hD'
  have hVG' : diagramVariesSet G p = diagramVariesSet F p := by
    rw [hV]
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [← hV, hVF, hVG]
  exact ⟨s, t, hph, hs, ht, hVF, hV, hVG'.trans hV⟩

/-- **Two composites through one marked inner with coequal parents have a common template at the
period.** -/
theorem commonTemplate_of_charts (hP : PitchStatement) {χ χ' : Chart} {F G : Diagram} {p : ℕ}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (hF : χ.IsChartOf F)
    (hG : χ'.IsChartOf G) (hp : χ.period = p) (hFc : IsConnectedSkew F)
    (hGc : IsConnectedSkew G) (h : cellSchur G = cellSchur F) : CommonTemplate p F G := by
  obtain ⟨s, t, -, -, -, hVF, hV, hVG⟩ :=
    exists_phases_of_charts hP hχ hχ' hω hF hG hp hFc hGc h
  have hVG' : diagramVariesSet G p = diagramVariesSet F p := hVG.trans hV.symm
  have hp' : χ'.period = p := by rw [← hp]; exact congrArg MarkedInner.period hω
  obtain ⟨hspanF, hM, hp2, hwp⟩ := chart_numbers hχ hF hp
  have hspan : span F = span G := (coequal_invariants hFc hGc h.symm).1
  refine ⟨hspan, diagramVariesSet F p, hVF.le, fun ℓ r hr hv => ?_⟩
  have hvG : (ℓ, r) ∉ diagramVariesSet G p := hVG' ▸ hv
  have hpN : p ≤ span F := by
    have : 1 * p ≤ span χ.D * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hcF := not_varies_iff.mp fun hc => hv (mem_variesSet.mpr ⟨hr, hc⟩)
  have hcG := not_varies_iff.mp fun hc => hvG (mem_variesSet.mpr ⟨hr, hc⟩)
  have hr0 : word (wordX F) (wordY F) ℓ r = word (wordX G) (wordY G) ℓ r := by
    refine word_eq_of_lt_period hχ.2.2.2 hχ.1 hχ'.1 (IsTranslate.symm ?_).symm
      (IsTranslate.symm ?_).symm hp hr (by omega) (by omega) ℓ
    · exact hF
    · rw [← hω]; exact hG
  refine ⟨word (wordX F) (wordY F) ℓ r, fun i hi hir => ?_⟩
  refine ⟨hcF i r hi (by omega) hir (Nat.mod_eq_of_lt hr), ?_⟩
  rw [hr0]
  exact hcG i r (hspan ▸ hi) (by omega) hir (Nat.mod_eq_of_lt hr)

/-- **A common template exists**: a connected coequal pair with a proper chart on the first
member has a common template at a proper pitch, in one of the two readings of the second. -/
theorem exists_commonTemplate (hP : PitchStatement) (hFib : PrescribedFiberStatement)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A) :
    ∃ (T : Diagram) (_ : IsConnectedSkew T) (f : ℕ), (T = B ∨ T = rotate B) ∧ 2 ≤ f ∧
      f ≤ span A / 2 ∧ CommonTemplate f A T := by
  obtain ⟨χ, hχ⟩ := exists_isSourceMinimal (F := A) hχ
  have hω := hχ.1.2.2.2
  have hp : χ.period = (χ.period.toNat : ℤ) := (Int.toNat_of_nonneg hω.period_pos.le).symm
  obtain ⟨hspan, hM, hp2, -⟩ := chart_numbers hχ.1 hχ.2.1 hp
  have hpN : χ.period.toNat ≤ span A / 2 := by
    have : 2 * χ.period.toNat ≤ span χ.D * χ.period.toNat := Nat.mul_le_mul_right _ hM
    omega
  have hmem : B ∈ markedFiber χ.ω (cellSchur χ.D) := by
    rw [← (hFib A χ _ ⟨hχ.1, hp⟩ hχ).1]
    exact ⟨hB, h.symm⟩
  obtain ⟨C, hC, hc2, -, hBC⟩ := hmem
  obtain ⟨T, C', hT, hC', hc2', hTB, hTC, hTs⟩ : ∃ T C' : Diagram, IsConnectedSkew T ∧
      IsConnectedSkew C' ∧ 2 ≤ C'.card ∧ (T = B ∨ T = rotate B) ∧
      (⟨C', χ.ω⟩ : Chart).IsChartOf T ∧ cellSchur T = cellSchur A := by
    rcases hBC with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨B, C, hB, hC, hc2, Or.inl rfl, ⟨t, ht⟩, h.symm⟩
    refine ⟨rotate B, rotate C, isConnectedSkew_rotate hB, isConnectedSkew_rotate hC,
      (SkewGluing.Chart.card_rotate C).symm ▸ hc2,
      Or.inr rfl, ⟨-t, ?_⟩, (cellSchur_rotate B).trans h.symm⟩
    have hne : (SkewGluing.rotate C).Nonempty := hC.2.1.image _
    have hr := MarkedInner.rotate_compose hne χ.ω
    rw [SkewGluing.rotate_rotate] at hr
    change rotate B = translate (-t) (χ.ω.compose (rotate C))
    rw [ht, rotate_translate_eq, hr, SkewGluing.rotate_rotate]
  have hχ' : (⟨C', χ.ω⟩ : Chart).IsProperLegal := ⟨hC', hc2', hχ.1.2.2.1, hω⟩
  exact ⟨T, hT, _, hTB, hp2, hpN,
    commonTemplate_of_charts hP hχ.1 hχ' rfl hχ.2.1 hTC hp hA hT hTs⟩

/-- The two properties of a template of largest pitch: what remains of `lem:maximal`. -/
def MaximalTemplateStatement (N : ℕ) : Prop :=
  ∀ (A B : Diagram) (h : IsNonrotationPair A B), span A ≤ N → FirstMarkBelow N →
    (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A) →
    ∀ (T : Diagram) (hT : IsConnectedSkew T) (f : ℕ), (T = B ∨ T = rotate B) → 2 ≤ f →
      f ≤ span A / 2 → CommonTemplate f A T →
      (∀ (T' : Diagram) (f' : ℕ), IsConnectedSkew T' → (T' = B ∨ T' = rotate B) → 2 ≤ f' →
        f' ≤ span A / 2 → CommonTemplate f' A T' → f' ≤ f) →
      LagLt h.left (isConnectedSkew_rotate hT) f ∧
        ∀ i, uA hT i ≠ uA h.left i → (∀ j < i, uA hT j = uA h.left j) → f ∣ i

/-- **`lem:maximal`, reduced** to the two properties of a template of largest pitch. -/
theorem maximalPitch_of (hP : PitchStatement) (hFib : PrescribedFiberStatement) {N : ℕ}
    (hmax : MaximalTemplateStatement N) : MaximalPitchStatement N := by
  classical
  intro A B h hN hF hχ
  let Q : ℕ → Prop := fun f => ∃ (T : Diagram) (_ : IsConnectedSkew T),
    (T = B ∨ T = rotate B) ∧ 2 ≤ f ∧ f ≤ span A / 2 ∧ CommonTemplate f A T
  obtain ⟨T₀, hT₀, f₀, hTB₀, h2, hle, ht₀⟩ :=
    exists_commonTemplate hP hFib h.left h.right h.coequal hχ
  have hQ₀ : Q f₀ := ⟨T₀, hT₀, hTB₀, h2, hle, ht₀⟩
  obtain ⟨T, hT, hTB, hf2, hfle, ht⟩ : Q (Nat.findGreatest Q (span A / 2)) :=
    Nat.findGreatest_spec hle hQ₀
  have h' := hmax A B h hN hF hχ T hT _ hTB hf2 hfle ht fun T' f' hT' hTB' h2' hle' ht' =>
    Nat.le_findGreatest hle' ⟨T', hT', hTB', h2', hle', ht'⟩
  exact ⟨T, hT, _, hTB, hf2, hfle, ht, h'.1, h'.2⟩

end SkewExistenceAyb.Induction
