/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/IncidentWindows.lean (cited tensor)
import SkewRestorationClock.Domino.WordCut
import SkewRestorationTensor.BorderEndsIdx
import SkewRestorationClock.Grid.BorderMate
import SkewRestorationClock.Grid.NormalEmbedding
import SkewRestorationClock.Operators.CoframeBridge
import SkewRestorationClock.Windows.BordersBoard
import SkewRestorationClock.Windows.BordersMatch
import SkewRestorationClock.Windows.BordersWinNumer
import SkewRestorationTensor.NeutralContinuation
import SkewRestorationTensor.WindowWords
import SkewRestorationTensor.DegenerateEndWindows
import SkewRestorationTensor.PairedProper

/-!
# Recovering the two windows along matched components

Division by the incident input is valid through the whole low window. The two oriented products
along a chain determine each individual input through that window. Their actual supports recover
the two boundary words and hence the literal short inner (`sec:transfer`).
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Domino SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewCoframeRigidity.Coframe PowerSeries NeutralContinuation

/-- Coefficientwise comparison through a window can be canceled against an actual unit. -/
theorem Through.cancel_right_window {K : Type*} [Field K] {k : ℕ} {u v f : K⟦X⟧}
    (h : Through k (u * f) (v * f)) (hf : constantCoeff f ≠ 0) : Through k u v := by
  have e := h.mul (Through.refl f⁻¹)
  rw [mul_assoc u, mul_assoc v, PowerSeries.mul_inv_cancel f hf, mul_one, mul_one] at e
  exact e

/-- Equality of all incident products and all own pairs through a window determines every
individual input from the first pair. No invertibility of a truncated Toeplitz block is assumed. -/
theorem incident_inputs_of_common_products {K : Type*} [Field K] {k s : ℕ}
    (U V : ℕ → K⟦X⟧) (W : K⟦X⟧)
    (hu : ∀ i ≤ s, constantCoeff (U i) ≠ 0) (hv : ∀ i ≤ s, constantCoeff (V i) ≠ 0)
    (own : ∀ i ≤ s, Through k (U i * V i) W)
    (edge : ∀ i < s, Through k (U i * V (i + 1)) W) :
    ∀ i ≤ s, Through k (U i) (U 0) ∧ Through k (V i) (V 0) := by
  have step (i : ℕ) (hi : i < s) : Through k (U (i + 1)) (U i) :=
    Through.cancel_right_window ((own (i + 1) (Nat.succ_le_of_lt hi)).trans (edge i hi).symm)
      (hv (i + 1) (Nat.succ_le_of_lt hi))
  have forward (i : ℕ) (hi : i ≤ s) : Through k (U i) (U 0) := by
    induction i with
    | zero => exact Through.refl _
    | succ i ih => exact (step i (by omega)).trans (ih (by omega))
  intro i hi
  refine ⟨forward i hi, ?_⟩
  have e : Through k (U 0 * V i) (U 0 * V 0) :=
    (((forward i hi).mul (Through.refl (V i))).symm.trans (own i hi)).trans (own 0 (by omega)).symm
  rw [mul_comm (U 0) (V i), mul_comm (U 0) (V 0)] at e
  exact Through.cancel_right_window e (hu 0 (by omega))

/-- In the interior, missing selected output rows are exactly the nonzero coefficients of
`H U`. Unlike a mere support containment, this uses the coframe nonvanishing theorem. -/
private theorem valueV_zero_iff_row {n : ℕ} (P : Profile n) {i : ℕ}
    (hi : 0 < i) (hm : i < Prof.span P) :
    coeff i (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = 0 ↔
      ∃ j : Fin n, (Prof.properRow P j).val = i := by
  rw [Prof.coeff_valueV_eq_numeratorOf P hm]
  by_cases hr : ∃ j : Fin n, (Prof.properRow P j).val = i
  · refine iff_of_true ?_ hr
    obtain ⟨j, hj⟩ := hr
    rw [← Prof.coeff_valueV_eq_numeratorOf P hm, ← hj]
    exact Prof.valueV_proper P j
  · refine iff_of_false ?_ hr
    refine numeratorOf_letters_ne_zero (Prof.toBeta P) (Prof.toBeta_connected P) hi
      (by rwa [Prof.span_toBeta]) ?_
    rwa [Prof.mem_rowSet_toBeta]

/-- The actual input gauge determines both ordered boundary words through a proper window.
The value gauge is recovered by multiplication by the common heat. -/
theorem proper_words_of_unitU_window {n n' k : ℕ} (P : Profile n) (Q : Profile n')
    (hp : k < Prof.span P) (hq : k < Prof.span Q)
    (sig : Through k (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)) :
    ∀ i ≤ k, wordX P.cells i = wordX Q.cells i ∧ wordY P.cells i = wordY Q.cells i := by
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    simp [wordX_zero, wordY_zero]
  have hpos : 0 < i := Nat.pos_of_ne_zero hi0
  have hip : i < Prof.span P := hi.trans_lt hp
  have hiq : i < Prof.span Q := hi.trans_lt hq
  let ip : Fin (Prof.span P + 1) := ⟨i, by omega⟩
  let iq : Fin (Prof.span Q + 1) := ⟨i, by omega⟩
  have vh : Through k (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) :=
    (Through.refl jtSeries).mul sig
  have y₁ : wordY P.cells i = 1 ↔
      coeff i (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ≠ 0 := by
    rw [Prof.coeff_unitU_ne_zero_iff P (s := ip) hpos]
    have he := mem_properCol_iff P ip
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
    exact (and_iff_left (by intro h; exact hi0 (congrArg Fin.val h))).symm.trans he.symm
  have y₂ : wordY Q.cells i = 1 ↔
      coeff i (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ≠ 0 := by
    rw [Prof.coeff_unitU_ne_zero_iff Q (s := iq) hpos]
    have he := mem_properCol_iff Q iq
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
    exact (and_iff_left (by intro h; exact hi0 (congrArg Fin.val h))).symm.trans he.symm
  have x₁ : wordX P.cells i = 1 ↔
      coeff i (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = 0 := by
    rw [valueV_zero_iff_row P hpos hip]
    have he := mem_properRow_iff P ip
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff] at he
    have hne : ip ≠ Fin.last (Prof.span P) :=
      fun h => (Nat.ne_of_lt hip) (congrArg Fin.val h)
    exact (and_iff_left hne).symm.trans he.symm
  have x₂ : wordX Q.cells i = 1 ↔
      coeff i (valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) = 0 := by
    rw [valueV_zero_iff_row Q hpos hiq]
    have he := mem_properRow_iff Q iq
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff] at he
    have hne : iq ≠ Fin.last (Prof.span Q) :=
      fun h => (Nat.ne_of_lt hiq) (congrArg Fin.val h)
    exact (and_iff_left hne).symm.trans he.symm
  have heX := x₁.trans ((Iff.of_eq (congrArg (· = 0) (vh i hi))).trans x₂.symm)
  have heY := y₁.trans ((Iff.of_eq (congrArg (· ≠ 0) (sig i hi))).trans y₂.symm)
  have hPspan : span P.cells = Prof.span P := by
    simpa [Prof.span] using congrArg Int.toNat P.span_cells
  have hQspan : span Q.cells = Prof.span Q := by
    simpa [Prof.span] using congrArg Int.toNat Q.span_cells
  have hp' : i ≤ span P.cells := hPspan.symm ▸ hip.le
  have hq' : i ≤ span Q.cells := hQspan.symm ▸ hiq.le
  obtain ⟨xp, yp⟩ := (closedWord_wordX_wordY P.isConnectedSkew_cells).binary_le hp'
  obtain ⟨xq, yq⟩ := (closedWord_wordX_wordY Q.isConnectedSkew_cells).binary_le hq'
  exact ⟨by rcases xp with h | h <;> rcases xq with k | k <;> simp_all,
    by rcases yp with h | h <;> rcases yq with k | k <;> simp_all⟩

/-- The proper input for a diagram from its actual selected inverse. -/
noncomputable def diagramUnitU (B : Diagram) : LambdaField⟦X⟧ :=
  let P := (cellProfile B).2
  unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries

/-- The diagram's input has initial value one. -/
theorem diagramUnitU_unit (B : Diagram) : constantCoeff (diagramUnitU B) = 1 :=
  Prof.unitU_zero (cellProfile B).2

/-- Actual diagram gauges recover both ordered support masks through the first window. -/
theorem diagram_words_of_unitU_window {F H : Diagram} {k : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hFk : k < span F) (hHk : k < span H)
    (sig : Through k (diagramUnitU F) (diagramUnitU H)) :
    ∀ i ≤ k, wordX F i = wordX H i ∧ wordY F i = wordY H i := by
  have hkF : k < Prof.span (cellProfile F).2 := by rwa [diagram_profile_operator_span F hF]
  have hkH : k < Prof.span (cellProfile H).2 := by rwa [diagram_profile_operator_span H hH]
  intro i hi
  obtain ⟨hX, hY⟩ :=
    proper_words_of_unitU_window (cellProfile F).2 (cellProfile H).2 hkF hkH sig i hi
  obtain ⟨eX, eY⟩ := diagram_profile_words F hF i
  obtain ⟨fX, fY⟩ := diagram_profile_words H hH i
  exact ⟨eX.symm.trans (hX.trans fX), eY.symm.trans (hY.trans fY)⟩

/-- For short connected inners, the two actual input windows determine the literal diagram
up to translation. This is applied after the directed products have been divided. -/
theorem literal_short_inner_of_unitU_windows {F H : Diagram} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hspan : span F = span H) (hp : p ≤ span F) (hshort : span F < 2 * p)
    (sig : Through (p - 1) (diagramUnitU F) (diagramUnitU H))
    (sigTurn : Through (p - 1) (diagramUnitU (rotate F)) (diagramUnitU (rotate H))) :
    ∃ t, H = translate t F := by
  have hp0 : 0 < p := by omega
  have hR : p - 1 < span (rotate F) := by rw [span_rotate]; omega
  have hR' : p - 1 < span (rotate H) := by rw [span_rotate]; omega
  apply translate_of_two_readings (g := p) hF hH hspan hshort
  · exact fun i hi _ => diagram_words_of_unitU_window hF hH (by omega) (by omega) sig i
      (by omega)
  · exact fun i hi _ => diagram_words_of_unitU_window (isConnectedSkew_rotate hF)
      (isConnectedSkew_rotate hH) hR hR' sigTurn i (by omega)

/-- The top derivative and the number of rows fix the unsigned proper minor of a Schur mate. -/
theorem proper_det_eq_of_profile_schur_eq {n₁ n₂ : ℕ} (P₁ : Profile n₁) (P₂ : Profile n₂)
    (hM : P₁.schur = P₂.schur) :
    (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det := by
  have hm := operator_span_eq_of_schur_eq P₁ P₂ hM
  have hpos : 0 < Prof.span P₁ := by
    have hp := P₁.xi_pos 0
    unfold Prof.span
    omega
  let top : ℕ+ := ⟨Prof.span P₁, hpos⟩
  have hr := numRows_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact hM)
  have hr₁ : numRows P₁.cells = n₁ + 1 := by
    simpa only [translate_zero] using numRows_translate_cells P₁ 0
  have hr₂ : numRows P₂.cells = n₂ + 1 := by
    simpa only [translate_zero] using numRows_translate_cells P₂ 0
  have hn : n₁ = n₂ := by omega
  have hd := congrArg (MvPolynomial.pderiv top) hM
  rw [top_derivative_of_schur P₁ (j := top) rfl, top_derivative_of_schur P₂ (j := top) hm] at hd
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (by simpa only [hn] using hd)

/-- Matched proper borders put all openings and closings on their respective pitch grids.
The inputs are actual prime-occurrence data for both proper profiles. -/
theorem profile_border_pitch_grid {n₁ n₂ s p : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda} {w : ℤ}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : MvPolynomial.pderiv s.toPNat' f ∉ Ideal.span {f})
    (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hsrc : ∀ j ≤ O₁.r, (p : ℤ) ∣ ((O₁.e j : ℤ) - O₁.a j - w))
    (hsw : (p : ℤ) ∣ ((s : ℤ) - w)) :
    O₁.r = O₂.r ∧ ∀ i ≤ O₂.r, (p : ℤ) ∣ (O₂.a i : ℤ) ∧
      (p : ℤ) ∣ ((O₂.e i : ℤ) - w) := by
  obtain ⟨hr, hmatch⟩ :=
    profiles_match hf hfs hs hd O₁ O₂ hM hMne (proper_det_eq_of_profile_schur_eq P₁ P₂ hM)
  have hopen :=
    grid_of_match (D₁ := O₁.mate) (D₂ := O₂.mate) hmatch hsrc hsw O₂.flags.a_zero
  refine ⟨hr, fun i hi => ⟨hopen i hi, ?_⟩⟩
  have hmem : O₂.mate.border i ∈ O₂.mate.borders :=
    Multiset.mem_map.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩
  obtain ⟨b, hb, hrel⟩ := rel_right_exists hmatch hmem
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hb
  have hj' : j ≤ O₁.r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have he := congrArg (fun x : ℕ+ => (x : ℕ)) hrel.1
  change ((O₁.mate.top j : ℕ+) : ℕ) = ((O₂.mate.top i : ℕ+) : ℕ) at he
  rw [O₁.mate.top_coe hj', O₂.mate.top_coe hi] at he
  have h₁ : O₁.a j < O₁.e j := O₁.mate.a_lt_e hj'
  have h₂ : O₂.a i < O₂.e i := O₂.mate.a_lt_e hi
  change O₁.e j - O₁.a j = O₂.e i - O₂.a i at he
  have eq : (O₂.e i : ℤ) - w = (O₂.a i : ℤ) + ((O₁.e j : ℤ) - O₁.a j - w) := by
    omega
  rw [eq]
  exact dvd_add (hopen i hi) (hsrc j hj')

/-- An indexed match whose actual incident products agree modulo the occurrence prime. -/
def IncidentProductsMatch {n₁ n₂ s : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
    (p : ℕ) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) (j : ℕ) : Prop :=
  ∃ i ≤ O₁.r, ∃ U₁ V₁ U₂ V₂, EndForwardIdx O₁ i U₁ ∧ EndTurnedIdx O₁ i V₁ ∧
    EndForwardIdx O₂ j U₂ ∧ EndTurnedIdx O₂ j V₂ ∧
    ∀ d < p, FSmall f (coeff d (U₁ * V₁) - coeff d (U₂ * V₂))

/-- Restrict a matched incident product comparison to a shorter coefficient window. -/
theorem IncidentProductsMatch.mono {n₁ n₂ s k k' : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda} {O₁ : ProfileOcc P₁ f s} {O₂ : ProfileOcc P₂ f s} {j : ℕ}
    (h : IncidentProductsMatch k O₁ O₂ j) (hk : k' ≤ k) : IncidentProductsMatch k' O₁ O₂ j := by
  obtain ⟨i, hi, U₁, V₁, U₂, V₂, hU₁, hV₁, hU₂, hV₂, hsmall⟩ := h
  exact ⟨i, hi, U₁, V₁, U₂, V₂, hU₁, hV₁, hU₂, hV₂, fun d hd => hsmall d (hd.trans_le hk)⟩

/-- A matched border gives the actual incident product comparison up to its full gap,
capped by the span of the occurrence plus one. -/
theorem matched_incident_products_small {n₁ n₂ s : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : MvPolynomial.pderiv s.toPNat' f ∉ Ideal.span {f})
    (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    {j : ℕ} (hj : j ≤ O₂.r) :
    IncidentProductsMatch (min (O₂.e j - O₂.a j - s) (s + 1)) O₁ O₂ j := by
  have hrel := (profiles_match hf hfs hs hd O₁ O₂ hM hMne
    (proper_det_eq_of_profile_schur_eq P₁ P₂ hM)).2
  obtain ⟨i, hi, m, hm₁, hm₂, L₁, L₂, _, _, _, _, hL₁, hL₂, hc₁, hr₁, hc₂, hr₂, hsmall⟩ :=
    mates_G_small_sel hf hfs O₁.mate O₂.mate hrel hj
  obtain ⟨U₁, V₁, hU₁, hV₁, hG₁⟩ :=
    border_ends_idx O₁ hs hd (fun _ hk => O₁.mate_occ_eq hk) hi hm₁ hL₁ hc₁ hr₁
  obtain ⟨U₂, V₂, hU₂, hV₂, hG₂⟩ :=
    border_ends_idx O₂ hs hd (fun _ hk => O₂.mate_occ_eq hk) hj hm₂ hL₂ hc₂ hr₂
  change O₂.e j - O₂.a j = m at hm₂
  refine ⟨i, hi, U₁, V₁, U₂, V₂, hU₁, hV₁, hU₂, hV₂, fun d hdp => ?_⟩
  have hbound : d < min (m - s) (s + 1) := hm₂ ▸ hdp
  rw [hG₁ d hbound, hG₂ d hbound]
  exact hsmall d (by omega) (by omega)

/-- A first occurrence opening strictly past its own span gives the full child-length
comparison, including the top coefficient. -/
theorem first_incident_products_through_child_span {n₁ n₂ s : ℕ}
    {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : MvPolynomial.pderiv s.toPNat' f ∉ Ideal.span {f})
    (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f}) (hgap : s < O₂.a 1) :
    IncidentProductsMatch (s + 1) O₁ O₂ 0 := by
  have he : O₂.e 0 = O₂.a 1 + s := O₂.e_eq 0 O₂.r_pos
  have hw : s + 1 ≤ O₂.e 0 - O₂.a 0 - s := by
    rw [O₂.flags.a_zero, Nat.sub_zero, he, Nat.add_sub_cancel]
    exact hgap
  exact (matched_incident_products_small hf hfs hs hd O₁ O₂ hM hMne
    (show 0 ≤ O₂.r from Nat.zero_le _)).mono (le_min hw le_rfl)

/-- Over a field omitting the prime's top letter, an incident comparison modulo the prime is
an equality of the original coefficients. -/
theorem incident_products_eq_of_small {S : ℕ+} {f γ : Lambda} {p : ℕ}
    {U₁ V₁ U₂ V₂ : LambdaField⟦X⟧} (hf : Prime f) (hfγ : f = MvPolynomial.X S + γ)
    (hγ : S ∉ γ.vars)
    (hlow : ∀ d < p, LetterFree S (coeff d (U₁ * V₁) - coeff d (U₂ * V₂)))
    (hsmall : ∀ d < p, FSmall f (coeff d (U₁ * V₁) - coeff d (U₂ * V₂))) :
    AgreeBelow p (U₁ * V₁) (U₂ * V₂) :=
  fun d hd => sub_eq_zero.mp (eq_zero_of_letterFree_of_fSmall hf hfγ hγ (hlow d hd) (hsmall d hd))

end SkewRestorationTensor
