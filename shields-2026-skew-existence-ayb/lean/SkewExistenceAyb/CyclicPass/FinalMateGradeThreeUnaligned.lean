/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateGradeThreeNeutral

/-! The genuine terminal head of a nonaligned direct grade-three chart. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Grids
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Clocks.StripRows SkewExistenceAyb.Forces SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.Shifted
open PowerSeries (coeff constantCoeff)

/-- The actual cap lag is the first coarse lag expanded at the pitch, not
merely a multiple of the pitch. In particular it is strictly below half
of the neutral length `span χ.D * f`, even at positive terminal width. -/
theorem final_unaligned_cap_coarse_lag {F G P Zs : Diagram} {N D s f : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    (faithful : FaithfulCompositionStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (s0 : 0 < s) (sD : s < D)
    (early : ∀ j, 0 < j → j < s →
      coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0) :
    ∃ τ, 0 < τ ∧ s = τ * f ∧ 2 * τ < span χ.D := by
  let A : Coequal P (rotate Zs) D := (cap_input C).1
  obtain ⟨_, notCap, _⟩ := final_cap_input_lag_of_quotient C.left
    (isConnectedSkew_rotate C.right) A.span_left A.span_right s0 sD early top
  obtain ⟨_, _, f2, _⟩ := chart_numbers hχ chP hf
  have f0 : f ≠ 0 := by omega
  obtain ⟨co, Q, _, formal, lag, _⟩ := port_quotient_through_of_charts pitch faithful
    C.left (isConnectedSkew_rotate C.right) hχ hχ' mark chP chZ A.schur hf f0
  have outer : span χ'.D = span χ.D := (coequal_invariants hχ.1 hχ'.1 co).1.symm
  have nlt : ¬ IsTranslate χ.D χ'.D := by
    rintro ⟨v, e⟩
    obtain ⟨a, pa⟩ := chP
    obtain ⟨b, zb⟩ := chZ
    change P = translate a (χ.ω.compose χ.D) at pa
    change rotate Zs = translate b (χ'.ω.compose χ'.D) at zb
    apply notCap
    refine ⟨b + χ.ω.outerShift v - a, ?_⟩
    have nonempty : χ.D.Nonempty := Finset.card_pos.mp (by have := hχ.2.1; omega)
    rw [zb, pa, mark, e, MarkedInner.compose_translate_outer v nonempty,
      translate_translate, translate_translate]
    congr 1
    abel
  obtain ⟨τ, τ0, τJ, diff, agree⟩ := exists_lag hχ.1 hχ'.1 co nlt
  obtain ⟨qearly, qtop⟩ := lag τ (fun j hj => (agree j hj).symm) diff.symm
  obtain ⟨oearly, otop⟩ := final_cap_quotient_of_input_lag hχ.1 hχ'.1 τ0
    (fun i hi => (agree i hi).symm)
  have half := final_tiny_coequal_first_half hχ.1 hχ'.1 rfl outer co τ0 oearly
    (by rw [otop]; exact sub_ne_zero.mpr diff)
  let E := PowerSeries.expand f f0 Q
  have through : Agree D (uS (isConnectedSkew_rotate C.right)) (E * uS C.left) := by
    intro k hk
    rw [SkewExistenceAyb.coeff_uS]
    exact formal k (A.span_left.symm ▸ hk)
  have quotient : Agree D (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) E := by
    have e := through.mul (fun _ _ => rfl : Agree D (uS C.left)⁻¹ (uS C.left)⁻¹)
    rwa [mul_assoc, PowerSeries.mul_inv_cancel _ (constantCoeff_uS _), mul_one] at e
  have spanD := (chart_numbers hχ chP hf).1
  rw [A.span_left] at spanD
  have tfit : τ * f ≤ D := (Nat.mul_le_mul_right f τJ.le).trans (by omega)
  have tauNonzero : coeff (τ * f) (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0 := by
    rw [quotient _ tfit, show τ * f = f * τ by ac_rfl]
    simpa only [E, PowerSeries.coeff_expand_mul] using qtop
  have ts : s ≤ τ * f := by
    by_contra hn
    exact tauNonzero (early _ (Nat.mul_pos τ0 (by omega)) (by omega))
  have st : τ * f ≤ s := by
    by_contra hn
    apply top
    rw [quotient _ sD.le]
    by_cases sd : f ∣ s
    · obtain ⟨k, sk⟩ := sd
      have k0 : 0 < k := by by_contra nz; simp [show k = 0 by omega] at sk; omega
      have kt : k < τ := by
        by_contra nt
        have e := Nat.mul_le_mul_left f (show τ ≤ k by omega)
        rw [← sk, Nat.mul_comm f τ] at e
        omega
      rw [sk, show E = PowerSeries.expand f f0 Q from rfl, PowerSeries.coeff_expand_mul]
      exact qearly _ k0 kt
    · exact PowerSeries.coeff_expand_of_not_dvd _ _ _ sd
  exact ⟨τ, τ0, Nat.le_antisymm ts st, half⟩

/-- The strict coarse half leaves two measured earlier-period windows on
the genuine neutral strip. Thus the nonzero remainder is a multiple of the
whole earlier lcm, not just the leading period. -/
theorem final_unaligned_grade_three_width {F G P Zs : Diagram} {N D s f : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    (faithful : FaithfulCompositionStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (s0 : 0 < s) (sD : s < D) (DN : D ∣ N) (fD : ¬ f ∣ D)
    (early : ∀ j, 0 < j → j < s →
      coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    {W : ℕ → ℕ → HField}
    (read : ∀ v < 3, ∀ b, 0 < b → b + v < D →
      ent C.pair.turn.xM (b + v) (N - b) = -W v b)
    (odd : Reflect W N) (positive : ∀ v < 3, 0 < listPeriod (W v))
    (growth : ∀ v, 0 < v → v ≤ 3 → v < periodLCM (fun k => listPeriod (W k)) v)
    (base : listPeriod (W 0) ∣ f)
    (Ls : periodLCM (fun k => listPeriod (W k)) 3 ∣ s)
    (LD : periodLCM (fun k => listPeriod (W k)) 3 ∣ D) :
    let c := D - span χ.D * f
    c = χ.ω.width ∧ periodLCM (fun k => listPeriod (W k)) 3 ∣ f ∧
      periodLCM (fun k => listPeriod (W k)) 3 ∣ c ∧ 4 ≤ c ∧ c + 4 ≤ f := by
  dsimp only
  let L := periodLCM (fun k => listPeriod (W k)) 3
  have L3 : 3 < L := growth 3 (by decide) le_rfl
  have Ls' : L ≤ s := Nat.le_of_dvd s0 Ls
  obtain ⟨τ, _, ts, half⟩ := final_unaligned_cap_coarse_lag C pitch faithful hχ hχ' mark chP
    chZ hf s0 sD early top
  obtain ⟨sp, _, f2, wf⟩ := chart_numbers hχ chP hf
  have Dp : span P = D := by simpa using C.capF.span_P
  have Dz : span (rotate Zs) = D := by rw [span_rotate]; simpa using C.capGs.span_P
  rw [Dp] at sp
  have hf' : χ'.period = f := by rw [← hf]; exact congrArg MarkedInner.period mark
  have sp' := (chart_numbers hχ' chZ hf').1
  rw [Dz, mark] at sp'
  have same : span χ'.D * f = span χ.D * f := by omega
  have outer : span χ'.D = span χ.D := Nat.eq_of_mul_eq_mul_right (by omega) same
  have stripRoom : 2 * L + f ≤ span χ.D * f := by
    have e := Nat.mul_le_mul_right f (show 2 * τ + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul, Nat.mul_assoc, ← ts] at e
    omega
  have Lf := final_large_lag_earlier_chart_lcm C pitch hχ hχ' mark chP chZ hf outer
    (by omega : 3 ≤ s) below units read odd positive (fun v hv hv3 => growth v hv hv3.le)
    base (LD.trans DN) (by omega) stripRoom
  have wc : D - span χ.D * f = χ.ω.width := by omega
  have LC : L ∣ D - span χ.D * f := Nat.dvd_sub LD (dvd_mul_of_dvd_right Lf _)
  have c0 : 0 < D - span χ.D * f := by
    by_contra e
    have eq : D = span χ.D * f := by omega
    exact fD (eq ▸ dvd_mul_left f _)
  have c4 := Nat.le_of_dvd c0 LC
  have rem := Nat.le_of_dvd (by omega : 0 < f - (D - span χ.D * f)) (Nat.dvd_sub Lf LC)
  exact ⟨wc, Lf, LC, by omega, by omega⟩

/-- Below the true terminal, the selected cap and its ambient heading have
the same heights. The preceding cut of the terminal head is at `J*f-1`,
not the start of the last full private cell at `D-f`. -/
theorem final_unaligned_grade_three_ambient_cuts {F P : Diagram} {D f : ℕ}
    (C : Cap F P D 0) {χ : Chart} (hχ : χ.IsProperLegal) (real : χ.IsChartOf P)
    (hf : χ.period = f) (pos : 0 < χ.ω.width) :
    IsCut F (span χ.D * f - 1) ∧ IsCut F χ.ω.width ∧ IsCut F (D - 1) := by
  obtain ⟨sp, J2, f2, _⟩ := chart_numbers hχ real hf
  have PD : span P = D := by simpa using C.span_P
  have DF : D < span F := by simpa using C.span_F
  rw [PD] at sp
  have S : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have legal := hχ.2.2.2
  have comp := legal.isConnectedSkew_compose hχ.1
  have spc := span_compose_nat legal hf hχ.1
  have lift (k : ℕ) (kD : k < D) (height : heightB (χ.ω.compose χ.D) k = 1) :
      IsCut F k := by
    refine ⟨by omega, ?_⟩
    unfold heightB wordHeight at height ⊢
    have eq : ∑ i ∈ range (k + 1), (wordY F i - wordX F i) =
        ∑ i ∈ range (k + 1), (wordY (χ.ω.compose χ.D) i - wordX (χ.ω.compose χ.D) i) := by
      apply sum_congr rfl
      intro j hj
      have jl := mem_range.mp hj
      have e := C.agree j (by omega)
      have t := words_of_isTranslate comp real (k := j) (by omega)
      rw [← e.1, ← e.2, t.1, t.2]
    rw [eq, height]
  refine ⟨lift _ (by omega) ?_, lift _ (by omega) ?_, ⟨by omega, C.cut_before⟩⟩
  · have endCut : heightB χ.D (span χ.D - 1) = 1 :=
      (closedWord_wordX_wordY hχ.1).height_pred
    have e := heightB_compose_private legal hf f2 hχ.1 (j := span χ.D - 1) (by omega)
    rwa [show span χ.D - 1 + 1 = span χ.D by omega, endCut] at e
  · simpa only [Nat.zero_mul, zero_add, heightB_zero] using
      heightB_compose_head legal hf f2 hχ.1 (j := 0) (by omega)

/-- On the actual heading, the two incoming columns both lie in the final
head of length `c`, and the first post item is bounded by the *initial*
head cut at `c`. Thus the loaded response sees neither the pitch nor the
pitch-plus-one in either inverse unit as soon as `c+4≤f`. -/
theorem final_unaligned_grade_three_actual_loaded {F G P Zs : Diagram} {N p n D f : ℕ}
    (C : CapData F G P Zs N D 0)
    {χ : Chart} (hχ : χ.IsProperLegal) (real : χ.IsChartOf P) (hf : χ.period = f)
    (c4 : 4 ≤ χ.ω.width) (cf : χ.ω.width + 4 ≤ f)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p) (n1 : 1 ≤ n)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (growth : 1 < periodLCM (fun v => listPeriod (W v)) (n - 1)) :
    let c := χ.ω.width
    ∃ (m : ℕ) (A : WeakMask (c - 1)) (B : WeakMask m), m + 1 ≤ c ∧
      A.S = gapS F (D - c) (c - 1) ∧ A.P = gapP F (D - c) (c - 1) ∧
      B.S = gapS F 1 m ∧ B.P = gapP F 1 m ∧
      ∀ U V : PowerSeries HField,
        (∀ k < f, coeff k (uS C.pair.left)⁻¹ = coeff k U⁻¹) →
        (∀ k < f, coeff k (rightUnit C.pair.left)⁻¹ = coeff k V⁻¹) →
        kernelEntry C.pair.left C.pair.span_left (D + 1) (D - 2) =
          gradeThreeFiniteResponse A B U V := by
  dsimp only
  let c := χ.ω.width
  let R := D - c
  let w := c - 1
  let h := C.pair
  have Dfit : D < N := by have := C.room; omega
  have Dfit' : D + 1 ≤ N := by omega
  obtain ⟨sp, J2, f2, _⟩ := chart_numbers hχ real hf
  have PD : span P = D := by simpa using C.capF.span_P
  rw [PD] at sp
  have S : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have R0 : 0 < R := by dsimp [R, c]; omega
  have ends : R + w + 1 = D := by dsimp [R, w, c]; omega
  obtain ⟨start, initial, last⟩ := final_unaligned_grade_three_ambient_cuts C.capF hχ real hf (by omega)
  have before : IsCut F (R - 1) := by
    show IsCut F (D - χ.ω.width - 1)
    rwa [show D - χ.ω.width = span χ.D * f by omega]
  have after : IsCut F (R + w) := by rwa [show R + w = D - 1 by omega]
  obtain ⟨m, mc, init, stop, SS, PP⟩ :=
    final_neutral_grade_three_first_post_masks h pN Dp two Dfit' (by omega) n1 hD low C.lag
      φ0 φ1 periodP strict minimum growth (by omega) initial
  have cut := (final_opposite_log_true_cuts h (by omega : 0 < D) (by omega) (by omega)
    low C.lag φ0 φ1 strict).2.2.1
  have postFit : D + 1 + m < N := h.span_left ▸ stop.1
  have scalar := final_grade_three_scalar_free_response h.left h.span_left h.left (by omega)
    cut stop postFit (by have := init.1; omega)
    (fun k hk => by rw [SS]; exact mem_filter.mpr ⟨mem_univ _, by simpa [Nat.add_comm 1] using hk⟩)
    (fun k hk => by rw [PP] at hk; simpa [Nat.add_comm 1] using (mem_filter.mp hk).2) rfl
  let A := gapMask h.left R0 before after
  let B := gapMask h.left (show 0 < D + 1 by omega) (by simpa using cut) stop
  have conv (q : ℕ → HField) := final_grade_three_tail_sum h.left h.span_left
    R0 (by dsimp [w, c]; omega : 1 ≤ w) ends Dfit' before after q
  have response : kernelEntry h.left h.span_left (D + 1) (D - 2) =
      gradeThreeFiniteResponse A B (uS h.left) (rightUnit h.left) := by
    unfold gradeThreeStrictEarlier gradeThreeStrictLoad at scalar
    rw [conv] at scalar
    rw [final_grade_three_first_post_gap h.left h.span_left cut stop postFit, scalar]
    unfold gradeThreeFiniteResponse
    dsimp only
    rw [zero_sub]
    have load :
        (fun k : Fin (m + 1) => coeff (k.val + 3) (rightUnit h.left)⁻¹ -
          ∑ r ∈ Icc 2 (D + 1), coeff (k.val + r) hS * gradeThreeBack h.left h.span_left Dfit' r) =
        fun k : Fin (m + 1) => coeff (k.val + 3) (rightUnit h.left)⁻¹ -
          ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) hS *
            gradeThreeTailVector A (rightUnit h.left) x := by
      funext k
      rw [conv]
    rw [load]
  refine ⟨m, A, B, mc, rfl, rfl, SS, PP, ?_⟩
  intro U V u v
  exact response.trans (final_grade_three_finite_units A B
    (fun k hk => u k (by dsimp [w, c] at hk; omega)) (fun k hk => v k (by omega)))

private abbrev al (A : Diagram) := SkewRestorationClock.Words.support (wordX A) (wordY A)

private theorem head_height {A : Diagram} {a c : ℕ} (a0 : 0 < a) (c0 : 0 < c) :
    heightB A (a + c - 1) =
      heightB A (a - 1) + ∑ r ∈ range c, (al A .X (a + r) + al A .Y (a + r) - 1) := by
  unfold heightB wordHeight
  rw [show a + c - 1 + 1 = a + c by omega, sum_range_add,
    show a - 1 + 1 = a by omega]
  congr 1
  exact sum_congr rfl fun _ _ => (support_sum_sub_one _ _ _).symm

/-- Compare the terminal head with the genuine interior row head. Exactly
the outer `X` port changes: it reads the closing bit in the cap and a
proper row bit in the neutral composite. The private post bits, in contrast,
read from phase `c+1` onward, not phase `1` of the initial head. -/
theorem final_unaligned_grade_three_row_mask {F P : Diagram} {D f : ℕ}
    (C : Cap F P D 0) (pitch : PitchStatement)
    {χ : Chart} (hχ : χ.IsProperLegal) (real : χ.IsChartOf P) (hf : χ.period = f)
    {R : Diagram} (hR : RowWords R (span χ.D)) :
    let c := χ.ω.width
    ∃ pX : Label × ℕ, pX.2 ≤ c ∧
      (∀ (l : Label) (r : ℕ), r < c →
        al F l (D - c + r) = al (χ.ω.compose R) l (f + r) - if (l, r) = pX then 1 else 0) ∧
      ∀ (l : Label) (k : ℕ), c + 1 + k < f →
        al (χ.ω.compose R) l (f + (c + 1 + k)) = al F l (c + 1 + k) := by
  dsimp only
  obtain ⟨c, pY, pX, cf, f2, J2, sp, wc, Fr, _, _⟩ := exists_frame pitch hχ real hf
  have PD : span P = D := by simpa using C.span_P
  rw [PD] at sp
  let J := span χ.D
  have Jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  obtain ⟨spA, hA, portsA, fixA⟩ := Fr.comp χ.D hχ.1 rfl
  obtain ⟨_, _, portsR, fixR⟩ := Fr.comp R hR.1 hR.2.1
  have introBit (l : Label) {k : ℕ} (hk : k < D) : al F l k = al P l k := by
    obtain ⟨x, y⟩ := C.agree k hk
    cases l <;> simp only [al, SkewRestorationClock.Words.support, x, y]
  have transBit (l : Label) {k : ℕ} (hk : k ≤ D) : al P l k = al (χ.ω.compose χ.D) l k := by
    obtain ⟨x, y⟩ := words_of_isTranslate hA real (k := k) (by omega)
    cases l <;> simp only [al, SkewRestorationClock.Words.support, x, y]
  have rowPort := portsR 1 (by omega)
  have capPort := portsA J le_rfl
  have rowY : al R .Y 1 = 0 := hR.y 1 le_rfl (by omega)
  have rowX : al R .X 1 = 1 := by
    simp only [al, SkewRestorationClock.Words.support, (hR.2.2 1 (by omega)).1,
      ite_eq_right (show 1 ≠ span χ.D by omega), sub_zero]
  have capY : al χ.D .Y J = 0 := wordY_span hχ.1
  have capX : al χ.D .X J = 0 := by
    simp only [J, al, SkewRestorationClock.Words.support, wordX_span hχ.1, sub_self]
  refine ⟨pX, wc ▸ Fr.leX, ?_, ?_⟩
  · rw [wc]
    intro l r rc
    rw [show D - c + r = span χ.D * f + r by omega, introBit l (by omega), transBit l (by omega)]
    by_cases isX : (l, r) = pX
    · rw [ite_eq_left isX]
      subst pX
      have a : al (χ.ω.compose χ.D) l (span χ.D * f + r) = 0 := capPort.2.trans capX
      have b : al (χ.ω.compose R) l (f + r) = 1 := by
        simpa only [one_mul] using rowPort.2.trans rowX
      rw [a, b, sub_self]
    · rw [ite_eq_right isX, sub_zero]
      by_cases isY : (l, r) = pY
      · subst pY
        have a : al (χ.ω.compose χ.D) l (span χ.D * f + r) = 0 := capPort.1.trans capY
        have b : al (χ.ω.compose R) l (f + r) = 0 := by
          simpa only [one_mul] using rowPort.1.trans rowY
        rw [a, b]
      · have rf : r < f := rc.trans cf
        have jm : (span χ.D * f + r) % f = r := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt rf]
        have fm : (f + r) % f = r := by
          rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt rf]
        exact (fixA l r rf isY isX _ (by omega) jm).1.trans
          (fixR l r rf isY isX _ (by omega) fm).1.symm
  · rw [wc]
    intro l k fit
    let r := c + 1 + k
    have rf : r < f := fit
    have offY : (l, r) ≠ pY := fun e => by
      have eq := congrArg Prod.snd e
      dsimp [r] at eq
      have := Fr.leY
      omega
    have offX : (l, r) ≠ pX := fun e => by
      have eq := congrArg Prod.snd e
      dsimp [r] at eq
      have := Fr.leX
      omega
    have fm : (f + r) % f = r := by
      rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt rf]
    exact (fixR l r rf offY offX _ (by omega) fm).1.trans (introBit l (by omega)).symm

/-- If the `X` port is strictly inside the head, the neutral row's alleged
preclosing cut actually has height two. If the port is on the closing
phase, the strict preceding masks agree and the neutral cut is genuine. -/
theorem final_unaligned_grade_three_row_preclosing {F P : Diagram} {D f : ℕ}
    (C : Cap F P D 0) (pitch : PitchStatement)
    {χ : Chart} (hχ : χ.IsProperLegal) (real : χ.IsChartOf P) (hf : χ.period = f)
    (c0 : 0 < χ.ω.width) {R : Diagram} (hR : RowWords R (span χ.D)) :
    let c := χ.ω.width
    ∃ pX : Label × ℕ, pX.2 ≤ c ∧
      (∀ (l : Label) (r : ℕ), r < c →
        al F l (D - c + r) = al (χ.ω.compose R) l (f + r) - if (l, r) = pX then 1 else 0) ∧
      heightB (χ.ω.compose R) (f + c - 1) = if pX.2 < c then 2 else 1 := by
  dsimp only
  let c := χ.ω.width
  let A := χ.ω.compose R
  obtain ⟨pX, pc, masks, _⟩ := final_unaligned_grade_three_row_mask C pitch hχ real hf hR
  obtain ⟨left, _, right⟩ := final_unaligned_grade_three_ambient_cuts C hχ real hf c0
  obtain ⟨sp, J2, f2, _⟩ := chart_numbers hχ real hf
  have PD : span P = D := by simpa using C.span_P
  rw [PD] at sp
  have Jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have prior : heightB A (f - 1) = 1 := by
    simpa only [zero_add, one_mul, heightB_zero] using
      heightB_compose_private hχ.2.2.2 hf f2 hR.1 (j := 0) (by rw [hR.2.1]; omega)
  have realStart : heightB F (D - c - 1) = 1 := by
    rw [show D - c = span χ.D * f by dsimp [c]; omega]
    exact left.2
  have realEnd : heightB F (D - c + c - 1) = 1 := by
    rw [Nat.sub_add_cancel (by dsimp [c]; omega)]
    exact right.2
  have cap := head_height (A := F) (a := D - c) (c := c) (by dsimp [c]; omega) c0
  rw [realStart, realEnd] at cap
  have delta (r : ℕ) (hr : r < c) :
      al A .X (f + r) + al A .Y (f + r) - 1 =
        (al F .X (D - c + r) + al F .Y (D - c + r) - 1) +
          if r = pX.2 then 1 else 0 := by
    obtain ⟨l, j⟩ := pX
    have x := masks .X r hr
    have y := masks .Y r hr
    change al F .X (D - c + r) = al A .X (f + r) - if (Label.X, r) = (l, j) then 1 else 0 at x
    change al F .Y (D - c + r) = al A .Y (f + r) - if (Label.Y, r) = (l, j) then 1 else 0 at y
    cases l <;> simp at x y <;> split_ifs at x y ⊢ <;> omega
  have sumD : (∑ r ∈ range c, (al A .X (f + r) + al A .Y (f + r) - 1)) =
      (∑ r ∈ range c, (al F .X (D - c + r) + al F .Y (D - c + r) - 1)) +
        if pX.2 < c then 1 else 0 := by
    have single : (∑ r ∈ range c, if r = pX.2 then (1 : ℤ) else 0) =
        if pX.2 < c then 1 else 0 := by
      simpa only [mem_range] using sum_ite_eq' (range c) pX.2 (fun _ => (1 : ℤ))
    rw [← single, ← sum_add_distrib]
    exact sum_congr rfl (fun r hr => delta r (mem_range.mp hr))
  refine ⟨pX, pc, masks, ?_⟩
  change heightB A (f + c - 1) = _
  rw [head_height (by omega : 0 < f) c0, prior, sumD]
  split_ifs <;> omega

/-- The width-corrected front reference is a genuinely fitted grade-three
entry. Its available comparison is the pitch step between `c-2` and
`f+c-2`, not the wrap from `D-2` to either one. -/
theorem final_unaligned_grade_three_fitted_reference {F G P Zs : Diagram}
    {N D f s : ℕ} (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (outer : span χ'.D = span χ.D)
    (c4 : 4 ≤ χ.ω.width) (cf : χ.ω.width + 4 ≤ f) (s3 : 3 < s)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left)) :
    let c := χ.ω.width
    ent C.pair.turn.xM (f + c + 1) (N - (f + c - 2)) =
      ent C.pair.turn.xM (c + 1) (N - (c - 2)) := by
  dsimp only
  let c := χ.ω.width
  obtain ⟨sp, J2, _, _⟩ := chart_numbers hχ chP hf
  have PD : span P = D := by simpa using C.capF.span_P
  rw [PD] at sp
  have Jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have off : ¬ f ∣ c - 2 + 3 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have e := final_large_lag_neutral_contact C pitch hχ hχ' mark chP chZ hf outer
    (b := c - 2) (v := 3) (by omega) s3 (by dsimp [c]; omega) (by dsimp [c]; omega) off below units
  rwa [show c - 2 + f + 3 = f + c + 1 by omega,
    show c - 2 + f = f + c - 2 by omega, show c - 2 + 3 = c + 1 by omega] at e

end SkewExistenceAyb.CyclicPass
