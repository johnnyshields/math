/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.CapRestriction
import SkewExistenceAyb.CyclicPass.FinalMateDirectLag
import SkewExistenceAyb.CyclicPass.FinalTinyCapExit
import SkewExistenceAyb.FullDiagonal.CapItems
import SkewExistenceAyb.History.PitchMotion

/-!
# Opposite contact of the actual large-lag caps

Keep the actual intersection data of `lem:lag-marker` with width zero. Below the
first nonzero cap quotient coefficient, the paired units agree and the opposite
cap copies the ambient lower rows wherever the small coefficient box fits.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Induction SkewExistenceAyb.Grids SkewExistenceAyb.Layers
  SkewExistenceAyb.Shifted SkewExistenceAyb.Induction.CapRead
open PowerSeries (coeff)

/-- Keep the attached prefixes when constructing the width-zero caps. The
amplitude is the true pivot, and the compensator is the same cap quotient. -/
theorem final_large_lag_cap_data {F G : Diagram} {N p D : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} (D0 : 0 < D) (DN : D ≤ N) (Dp : D < p)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b) :
    ∃ (P Zs : Diagram) (C : Layers.CapData F G P Zs N D 0), GaussUnit (ent h.xM D (N - D)) ∧
      (∀ k < D, coeff k (wS C.left * (wS h.left)⁻¹) =
        coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹)) ∧
      ∀ j < D, ent h.xM D (N - D + j) = ent h.xM D (N - D) *
        coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) := by
  obtain ⟨pivot, last⟩ := small_regular_pivot h D0 DN Dp low ne φ0 φ1 strict
  obtain ⟨E, _, _, _, _, raw⟩ := LagMarker.head_of_subst h (m := D) D0 le_rfl (by omega)
    low ne φ0 φ1 (fun i _ hi hiD _ _ => by omega) pivot last
  have E' : Caps.EndData F G N D 0 := by simpa using E
  obtain ⟨P, Zs, C⟩ := cap_input_words h E'.room E'.lag E'.heads E'.turned
  obtain ⟨_, α, _, _, _, _, amp⟩ := cap_input C
  obtain ⟨units, row⟩ := amp (by simpa using fun a ha => raw D le_rfl a ha)
  have α_eq : α = ent h.xM D (N - D) := by
    have a := row 0 D0
    simp only [Nat.add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one, mul_one] at a
    exact a.symm
  refine ⟨P, Zs, C, (final_direct_lag_caps h D0 DN Dp low ne φ0 φ1 strict).1, units, ?_⟩
  simpa only [Nat.add_zero, α_eq] using row

/-- The first cap discrepancy at `s` leaves the actual cap and ambient paired
units equal through `s-1`. -/
theorem final_large_lag_units {F G P Zs : Diagram} {N D s : ℕ}
    (C : Layers.CapData F G P Zs N D 0) (sD : s ≤ D)
    (comp : ∀ k < D, coeff k (wS C.left * (wS C.pair.left)⁻¹) =
      coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹))
    (early : ∀ k, 0 < k → k < s →
      coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0) :
    ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left) := by
  intro k hk
  have a : Agree k (wS C.left * (wS C.pair.left)⁻¹) 1 := by
    intro j hj
    rw [comp j (by omega), PowerSeries.coeff_one]
    by_cases j0 : j = 0
    · simp [j0, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        constantCoeff_uS_one]
    · rw [ite_eq_right j0, early j (by omega) (by omega)]
  have e := (a.mul (g := wS C.pair.left) (g' := wS C.pair.left) (fun _ _ => rfl)) k le_rfl
  rwa [mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_wS _), mul_one, one_mul] at e

/-- Prefix agreement compares the compensated rows of the opposite cap and the
ambient opposite comparison. The ambient zero reach removes only a genuinely
zero tail, so this also compares input zero. -/
private theorem final_large_lag_compensated {F G P Zs : Diagram} {N D i ℓ : ℕ}
    (C : Layers.CapData F G P Zs N D 0) (iD : i < D) (ℓD : ℓ ≤ D)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0) :
    (∑ v ∈ Ico ℓ (D + 1), ent (capPair C).xM i (D - v) * coeff (v - ℓ) (wS C.left)) =
      ∑ v ∈ Ico ℓ (D + 1), ent C.pair.turn.xM i (N - v) * coeff (v - ℓ) (wS C.pair.left) := by
  have DN : D ≤ N := by have := C.room; omega
  have left := row_sum (capPair C) (i := i) (ℓ := ℓ) (by omega) (by omega)
  have right := row_sum C.pair.turn (i := i) (ℓ := ℓ) (by omega) (by omega)
  have prefL : ∀ k < D, uA (capPair C).left k = uA C.pair.turn.left k := fun k hk =>
    (Caps.uA_agree C.pair.turn.left (capPair C).left C.capF hk).symm
  have prefR : ∀ k < D, uA (capPair C).right k = uA C.pair.turn.right k := fun k hk =>
    (Caps.uA_agree C.pair.turn.right (capPair C).right C.capGs hk).symm
  rw [qM_agree (capPair C).left C.pair.turn.left (capPair C).span_left C.pair.turn.span_left
    (by omega) prefL iD (by omega) (by omega),
    qM_agree (capPair C).right C.pair.turn.right (capPair C).span_right C.pair.turn.span_right
      (by omega) prefR iD (by omega) (by omega), left] at right
  refine right.trans ?_
  rw [← sum_Ico_consecutive _ (show ℓ ≤ D + 1 by omega) (show D + 1 ≤ N + 1 by omega),
    sum_eq_zero (s := Ico (D + 1) (N + 1)) fun v hv => ?_, add_zero]
  have hv' := mem_Ico.mp hv
  rw [below i (N - v) (by omega), zero_mul]

/-- Genuine opposite-cap contact on lower and visible entries in rows strictly
before the cap end. Only the earlier unit coefficients used by the triangular
comparison need to agree. -/
theorem final_large_lag_opposite_entry {F G P Zs : Diagram} {N D s i v : ℕ}
    (C : Layers.CapData F G P Zs N D 0) (iD : i < D) (vD : v ≤ D)
    (fit : i < v + s)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left)) :
    ent (capPair C).xM i (D - v) = ent C.pair.turn.xM i (N - v) := by
  have DN : D ≤ N := by have := C.room; omega
  suffices claim : ∀ k v, D - v = k → v ≤ D → i < v + s →
      ent (capPair C).xM i (D - v) = ent C.pair.turn.xM i (N - v) from claim _ v rfl vD fit
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hk vD fit
    have e := final_large_lag_compensated C iD vD below
    have w0 : ∀ {E : Diagram} (hE : IsConnectedSkew E), coeff 0 (wS hE) = 1 := fun hE => by
      rw [coeff_wS]
      simp [pairedW, uA_zero]
    rw [sum_eq_sum_Ico_succ_bot (by omega : v < D + 1),
      sum_eq_sum_Ico_succ_bot (by omega : v < D + 1), Nat.sub_self, w0, w0, mul_one, mul_one] at e
    have tail : (∑ a ∈ Ico (v + 1) (D + 1), ent (capPair C).xM i (D - a) *
        coeff (a - v) (wS C.left)) =
        ∑ a ∈ Ico (v + 1) (D + 1), ent C.pair.turn.xM i (N - a) *
          coeff (a - v) (wS C.pair.left) := by
      apply sum_congr rfl
      intro a ha
      have b := mem_Ico.mp ha
      rw [ih (D - a) (by omega) a rfl (by omega) (by omega)]
      by_cases ai : i < a
      · rw [below i (N - a) (by omega), zero_mul, zero_mul]
      · rw [units (a - v) (by omega)]
    rw [tail] at e
    exact add_right_cancel e

/-- The paid substitution and the genuine compensator transfer every physically
fitted private cap entry of grade `v<s` to the ambient opposite profile. In
particular there is no claim about starts with `b+v≥D`. -/
theorem final_large_lag_opposite_profile {F G P Zs : Diagram} {N p D s u v b : ℕ}
    (C : Layers.CapData F G P Zs N D 0) {φ : PowerSeries HField}
    (F₀ : ℕ → HField) (p0 : 0 < p) (Dp : D < p) (b0 : 0 < b) (fit : b + v < D)
    (vs : v < s) (vu : v ≤ u)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ u + 1 → coeff t φ = 0)
    (below : ∀ a c, a + c < N → ent C.pair.turn.xM a c = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (fitPeriod : ∀ z a, 0 < z → z ≤ u → z + (a + p) ≤ N →
      oppositeList (substXY φ (ent C.pair.turn.xM)) N z (a + p) =
        oppositeList (substXY φ (ent C.pair.turn.xM)) N z a)
    (base : ∀ a < p, ¬ p ∣ a → F₀ a = oppositeList (substXY φ (ent C.pair.turn.xM)) N 0 a)
    (step : ∀ a, a + p ≤ N → ¬ p ∣ a →
      oppositeList (substXY φ (ent C.pair.turn.xM)) N 0 (a + p) =
        oppositeList (substXY φ (ent C.pair.turn.xM)) N 0 a) :
    ent (capPair C).xM (b + v) (D - b) =
      -fittedCompletion (substXY φ (ent C.pair.turn.xM)) N p F₀ v b := by
  have DN : D ≤ N := by have := C.room; omega
  have sub := History.substXY_eq_of_flat φ0 φ1 (T := u + 1) flat below
    (i := b + v) (b := N - b) (by omega)
  rw [final_large_lag_opposite_entry C fit (by omega) (by omega) below units, ← sub,
    substXY_skew φ (ent C.pair.turn.xM) C.pair.turn.ent_skew]
  congr 1
  by_cases v0 : v = 0
  · subst v
    exact (fittedCompletion_private F₀ p0 base step b (by omega)
      (Nat.not_dvd_of_pos_of_lt b0 (by omega))).symm
  · exact (fittedCompletion_agrees F₀ fitPeriod v b (by omega) vu (by omega)).symm

/-- A nonzero opposite-cap entry witnesses a genuine opposite first lag no
later than its row. This rules out literal equality of the two opposite caps. -/
private theorem final_large_lag_opposite_first {P Zs : Diagram} {D i j : ℕ}
    (T : Coequal P Zs D) (nz : ent T.xM i j ≠ 0) (iD : i < D) (jD : j ≤ D) :
    ¬ IsTranslate P Zs ∧ ∃ t, 0 < t ∧ t ≤ i ∧ IsLag T.left T.right t := by
  have nt : ¬ IsTranslate P Zs := by
    intro tr
    apply nz
    have m := FullDiagonal.cM_congr T.left T.right T.span_left T.span_right fun k hk => by
      have e := words_of_isTranslate T.left tr (show k ≤ span P by rwa [T.span_left])
      exact ⟨e.1.symm, e.2.symm⟩
    unfold Coequal.xM
    rw [m, sub_self]
    unfold ent
    rw [dite_eq_left (by omega : i < D + 1 ∧ j < D + 1)]
    rfl
  obtain ⟨t, t0, tD, low, ne, rows, _, _, _⟩ := T.exists_pivot_row cutWindow nt
  refine ⟨nt, t, t0, ?_, ⟨by simpa [T.span_left] using tD, fun k hk => (low k hk).symm, ne.symm⟩⟩
  by_contra hi
  exact nz (rows i (by omega) j jD)

/-- The actual leading witness on the opposite cap excludes *both* the literal
half-turn and a turned smaller chart. The remaining chart is direct; its pitch
divides the current transverse cost as well as the first cap discrepancy. -/
theorem final_large_lag_direct_chart {F G P Zs : Diagram} {N D s u i : ℕ}
    (pitch : PitchStatement) (fixed : FixedInnerMarkStatement) (faithful : FaithfulCompositionStatement)
    (oriented : OrientedBelow N) (C : Layers.CapData F G P Zs N D 0)
    (s0 : 0 < s) (su : s ≤ u) (uD : u < D) (is : i < s)
    (early : ∀ k, 0 < k → k < s →
      coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (first : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (top : coeff u (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (leading : ent C.pair.turn.xM i (N - i) ≠ 0) :
    ∃ f : ℕ, 2 ≤ f ∧ f ≤ D / 2 ∧ f ∣ u ∧ f ∣ s ∧ CommonTemplate f P (rotate Zs) := by
  let T : Coequal P Zs D := capPair C
  let A : Coequal P (rotate Zs) D := (cap_input C).1
  have DN : D < N := by have := C.room; omega
  have live : ent T.xM i (D - i) ≠ 0 := by
    rw [final_large_lag_opposite_entry C (by omega) (by omega) (by omega) below units]
    exact leading
  obtain ⟨nt, t, t0, ti, lag⟩ := final_large_lag_opposite_first T live (by omega) (by omega)
  rcases final_cap_oriented_contact pitch fixed faithful A.left A.right A.span_left A.span_right
      A.schur s0 (by omega) DN early first oriented with half | direct | turned
  · exfalso
    obtain ⟨a, e⟩ := half
    exact nt ⟨-a, by
      have eq := congrArg rotate e
      rwa [rotate_rotate, rotate_translate_eq, rotate_rotate] at eq⟩
  · obtain ⟨f, f2, fd, fs, chart, _⟩ := direct
    exact ⟨f, f2, fd,
      final_cap_direct_pitch_divides pitch fixed faithful A.left A.right A.span_left
        A.schur uD f2 fd chart top, fs, chart⟩
  · exfalso
    obtain ⟨f, f2, fd, sf, chart, _⟩ := turned
    have topT : coeff t (uS T.right * (uS T.left)⁻¹) ≠ 0 := by
      rw [(final_cap_quotient_of_input_lag T.left T.right t0
        (fun j hj => (lag.agree j hj).symm)).2, sub_ne_zero]
      exact lag.differ
    have templ : CommonTemplate f P Zs := by simpa only [rotate_rotate] using chart
    have ft := final_cap_direct_pitch_divides pitch fixed faithful T.left T.right T.span_left
      T.schur (by omega) f2 fd templ topT
    have := Nat.le_of_dvd t0 ft
    omega

private theorem ent_right_congr {A B B' : Diagram} {D : ℕ}
    (h : Coequal A B D) (h' : Coequal A B' D) (e : B = B') :
    ent h.xM = ent h'.xM := by
  subst B'
  rfl

/-- The actual opposite cap is lower, by the true prefix transfer on its
upper triangle. Equality of the constant compensating terms is enough here. -/
theorem final_large_lag_opposite_below {F G P Zs : Diagram} {N D : ℕ}
    (C : Layers.CapData F G P Zs N D 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0) :
    ∀ i j, i + j < D → ent ((cap_input C).1.turn.xM) i j = 0 := by
  have idTurn : ent ((cap_input C).1.turn.xM) = ent (capPair C).xM :=
    ent_right_congr (cap_input C).1.turn (capPair C) rotate_rotate
  intro i j ij
  have one : ∀ k < 1, coeff k (wS C.left) = coeff k (wS C.pair.left) := by
    intro k hk
    rw [show k = 0 by omega, coeff_wS, coeff_wS]
    simp [pairedW, uA_zero]
  rw [idTurn, show j = D - (D - j) by omega,
    final_large_lag_opposite_entry C (s := 1) (by omega) (Nat.sub_le _ _) (by omega) below one]
  have DN : D ≤ N := by have := C.room; omega
  exact below _ _ (by omega)

/-- Apply the smaller-span cap-period theorem to the *attached* caps: the
whole proper diagonal is the real ambient leading profile. A nonliteral
direct cap therefore has a chart whose pitch is divisible by the leading
period `d`, with the current cap-quotient cost on that pitch. -/
theorem final_large_lag_chart_from_leading {F G P Zs : Diagram} {N D d u : ℕ}
    (C : Layers.CapData F G P Zs N D 0)
    (smaller : FirstMarkBelow N) (pitch : PitchStatement) (fixed : FixedInnerMarkStatement)
    (faithful : FaithfulCompositionStatement)
    {B : ZMod d → HField} (cycle : ClosingColumn.CapCycle d 0 0 B) (nonzero : B ≠ 0)
    (dD : d ∣ D) (two : 2 * d ≤ D) (uD : u < D)
    (agree : ∀ i < d, uA C.left i = uA (isConnectedSkew_rotate C.right) i)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (leading : ∀ i, 0 < i → i < D → ent C.pair.turn.xM i (N - i) = B (i : ZMod d))
    (nonliteral : ¬ IsTranslate P (rotate Zs))
    (top : coeff u (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0) :
    ∃ f, d ∣ f ∧ 2 ≤ f ∧ f ≤ D / 2 ∧ f ∣ u ∧ CommonTemplate f P (rotate Zs) := by
  let A : Coequal P (rotate Zs) D := (cap_input C).1
  have DN : D < N := by have := C.room; omega
  have center : (d : ℤ) ∣ (D : ℤ) - 0 - 0 := by
    simp only [sub_zero]
    exact_mod_cast dD
  have lower : VanishesBelow (ent A.turn.xM) D (D - 0) :=
    fun i j _ _ sig => final_large_lag_opposite_below C below i j (by omega)
  have lead : ∀ i, 0 < i → i + 0 < D → diagList (ent A.turn.xM) (D - 0) i = B (i : ZMod d) := by
    intro i i0 iD
    have idTurn : ent A.turn.xM = ent (capPair C).xM :=
      ent_right_congr A.turn (capPair C) rotate_rotate
    have one : ∀ k < 1, coeff k (wS C.left) = coeff k (wS C.pair.left) := by
      intro k hk
      rw [show k = 0 by omega, coeff_wS, coeff_wS]
      simp [pairedW, uA_zero]
    rw [diagList, Nat.sub_zero, ite_eq_left (by omega : i ≤ D), idTurn,
      final_large_lag_opposite_entry C (s := 1) (by omega) (by omega) (by omega) below one]
    exact leading i i0 (by omega)
  rcases FullDiagonal.cap_period_of_diagonal A DN smaller cycle agree two nonzero center lower lead
    with lit | ⟨f, df, f2, fD, chart, _⟩
  · exact (nonliteral lit).elim
  · exact ⟨f, df, f2, fD, final_cap_direct_pitch_divides pitch fixed faithful A.left A.right
      A.span_left A.schur uD f2 fD chart top, chart⟩

/-- The direct cap chart gives actual translation of the ambient opposite
entries on its fitted nongrid neutral strip. The two uses of prefix contact
are at the original cap ends, not at an item opened at the carrier cost. -/
theorem final_large_lag_neutral_contact {F G P Zs : Diagram} {N D s f b v : ℕ}
    (C : Layers.CapData F G P Zs N D 0)
    (pitch : PitchStatement) {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (hω : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (outer : span χ'.D = span χ.D)
    (b0 : 0 < b) (vs : v < s) (fit : b + f + v < D)
    (neutralFit : b + v + f < span χ.D * f) (off : ¬ f ∣ b + v)
    (below : ∀ a c, a + c < N → ent C.pair.turn.xM a c = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left)) :
    ent C.pair.turn.xM (b + f + v) (N - (b + f)) =
      ent C.pair.turn.xM (b + v) (N - b) := by
  let A : Coequal P (rotate Zs) D := (cap_input C).1
  have idTurn : ent A.turn.xM = ent (capPair C).xM :=
    ent_right_congr A.turn (capPair C) rotate_rotate
  have capBelow : ∀ i j, i + j < D → ent A.turn.xM i j = 0 :=
    final_large_lag_opposite_below C below
  have e := History.translation_of_move A (f := f) (n := D) (e := 0) (T := v + 1)
    (x := b + v) (v := v) (Nat.add_zero D).symm
    (Ψ := PowerSeries.X) PowerSeries.constantCoeff_X (by simp)
    (fun t t2 _ => by rw [PowerSeries.coeff_X, ite_eq_right (by omega)]) capBelow
    (Y := ent A.turn.xM) (fun i j => (substXY_X _ i j).symm)
    (by omega) (by omega) (by omega) (by omega)
    (fun j j' jj => Clocks.StripRows.motion pitch A.left A.right hχ hχ' hω chP chZ hf outer
      (b + v) (by omega) off neutralFit j j' jj)
  rw [idTurn, show b + v + f = b + f + v by omega,
    show D + v - (b + v) - f = D - (b + f) by omega,
    show D + v - (b + v) = D - b by omega,
    final_large_lag_opposite_entry C (by omega) (by omega) (by omega) below units,
    final_large_lag_opposite_entry C (by omega) (by omega) (by omega) below units] at e
  exact e

/-- If two representatives of every residue genuinely fall in the neutral
window, an aperture missing only outputs on the `f`-grid cannot hide an
off-`f` current period. -/
theorem final_large_lag_two_representatives {B : ℕ → HField} {K f v : ℕ}
    (K0 : 0 < K) (per : ∀ b, B (b + K) = B b) (Koff : ¬ f ∣ K)
    (step : ∀ b, 0 < b → b ≤ 2 * K → ¬ f ∣ b + v → B (b + f) = B b) :
    ∀ b, B (b + f) = B b := by
  have front : ∀ b, 0 < b → b ≤ K → B (b + f) = B b := by
    intro b b0 bK
    by_cases o : f ∣ b + v
    · have miss : ¬ f ∣ b + K + v := by
        intro d
        apply Koff
        simpa [show b + K + v - (b + v) = K by omega] using Nat.dvd_sub d o
      have e := step (b + K) (by omega) (by omega) miss
      rwa [show b + K + f = (b + f) + K by omega, per, per] at e
    · exact step b b0 (by omega) o
  intro b
  have lo := periodic_mul per (b / K) (b % K)
  have hi := periodic_mul per (b / K) (b % K + f)
  rw [Nat.mul_comm (b / K) K, Nat.mod_add_div] at lo
  rw [show b % K + f + b / K * K = b % K + K * (b / K) + f by ac_rfl, Nat.mod_add_div] at hi
  rw [hi, lo]
  by_cases z : b % K = 0
  · rw [z, zero_add, ← per f, ← per 0, zero_add, Nat.add_comm f K]
    exact front K K0 le_rfl
  · exact front _ (by omega) (Nat.mod_lt _ K0).le

/-- A direct cap pitch cannot account for the current mover if two full
representatives fit in the cap's neutral strip and the current period is
not on the pitch grid. The reads are the genuine raw ambient entries,
as supplied by the paid substitution through the tested grade. -/
theorem final_large_lag_two_cycle_exit {F G P Zs : Diagram} {N D s f u z : ℕ}
    (C : Layers.CapData F G P Zs N D 0)
    (pitch : PitchStatement) {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (hω : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (outer : span χ'.D = span χ.D)
    (zs : z < s) (fu : f ∣ u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    {B : ℕ → HField}
    (read : ∀ b, 0 < b → b + z < D → ent C.pair.turn.xM (b + z) (N - b) = -B b)
    (K0 : 0 < listPeriod B) (off : ¬ f ∣ listPeriod B) (move : ¬ listPeriod B ∣ u)
    (capRoom : 2 * listPeriod B + f + z < D)
    (stripRoom : 2 * listPeriod B + f + z < span χ.D * f) : False := by
  have period : ∀ b, B (b + f) = B b := by
    apply final_large_lag_two_representatives K0 (listPeriod_periodic B) off
    intro b b0 size privateRow
    have e := final_large_lag_neutral_contact C pitch hχ hχ' hω chP chZ hf outer
      b0 zs (by omega) (by omega) privateRow below units
    rw [read (b + f) (by omega) (by omega), read b b0 (by omega), neg_inj] at e
    exact e
  exact move ((listPeriod_dvd B period).trans fu)

/-- Reflection restores the missing pitch-grid output class whenever the tested
grade is off a common divisor of the pitch and current period. -/
theorem final_large_lag_one_reflected_cycle {B : ℕ → HField} {N K f g v : ℕ}
    (K0 : 0 < K) (per : ∀ b, B (b + K) = B b)
    (gf : g ∣ f) (gK : g ∣ K) (KN : K ∣ N) (off : ¬ g ∣ v) (room : K + f + v ≤ N)
    (odd : ∀ b, b + v ≤ N → B b = -B (N - b - v))
    (step : ∀ b, 0 < b → b ≤ K → ¬ f ∣ b + v → B (b + f) = B b) :
    ∀ b, B (b + f) = B b := by
  have reduce (b : ℕ) : B (b + f) = B (b % K + f) ∧ B b = B (b % K) := by
    have lo := periodic_mul per (b / K) (b % K)
    have hi := periodic_mul per (b / K) (b % K + f)
    rw [Nat.mul_comm (b / K) K, Nat.mod_add_div] at lo
    rw [show b % K + f + b / K * K = b % K + K * (b / K) + f by ac_rfl, Nat.mod_add_div] at hi
    exact ⟨hi, lo⟩
  have zero : B f = B 0 := by
    have ep := step K K0 le_rfl (fun h => off ((Nat.dvd_add_right gK).mp (gf.trans h)))
    rwa [Nat.add_comm K f, per, ← zero_add K, per] at ep
  have regular (b : ℕ) (hb : ¬ g ∣ b + v) : B (b + f) = B b := by
    rw [(reduce b).1, (reduce b).2]
    by_cases h0 : b % K = 0
    · simpa [h0] using zero
    · apply step _ (by omega) (Nat.mod_lt _ K0).le
      intro r
      apply hb
      have d := dvd_add (gf.trans r) (dvd_mul_of_dvd_left gK (b / K))
      rwa [show b % K + v + K * (b / K) = b % K + K * (b / K) + v by ac_rfl,
        Nat.mod_add_div] at d
  have front (b : ℕ) (b0 : 0 < b) (bK : b ≤ K) : B (b + f) = B b := by
    by_cases o : f ∣ b + v
    · let r := N - b - f - v
      have hbf : b + f + v ≤ N := by omega
      have rOff : ¬ g ∣ r + v := by
        intro div
        have gb : g ∣ b := by
          have d := Nat.dvd_sub (Nat.dvd_sub (gK.trans KN) div) gf
          rwa [show N - (r + v) - f = b by dsimp [r]; omega] at d
        exact off ((Nat.dvd_add_right gb).mp (gf.trans o))
      have e := regular r rOff
      have v1 := odd (b + f) hbf
      have v2 := odd b (by omega)
      rw [show N - (b + f) - v = r by dsimp [r]; omega] at v1
      rw [show N - b - v = r + f by dsimp [r]; omega] at v2
      rw [v1, v2, e]
    · exact step b b0 bK o
  intro b
  rw [(reduce b).1, (reduce b).2]
  by_cases h0 : b % K = 0
  · simpa [h0] using zero
  · exact front _ (by omega) (Nat.mod_lt _ K0).le

/-- A common divisor of the current period and the pitch recovers the
off-grid class with one fitted neutral cycle if it does not divide the grade. -/
theorem final_large_lag_one_cycle_exit {F G P Zs : Diagram} {N D s f g u z : ℕ}
    (C : Layers.CapData F G P Zs N D 0)
    (pitch : PitchStatement) {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (hω : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (outer : span χ'.D = span χ.D)
    (zs : z < s) (fu : f ∣ u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    {B : ℕ → HField}
    (read : ∀ b, 0 < b → b + z < D → ent C.pair.turn.xM (b + z) (N - b) = -B b)
    (odd : ∀ b, b + z ≤ N → B b = -B (N - b - z))
    (K0 : 0 < listPeriod B) (gf : g ∣ f) (gK : g ∣ listPeriod B) (KN : listPeriod B ∣ N)
    (zoff : ¬ g ∣ z) (move : ¬ listPeriod B ∣ u)
    (capRoom : listPeriod B + f + z < D)
    (stripRoom : listPeriod B + f + z < span χ.D * f) : False := by
  have DN : D ≤ N := by have := C.room; omega
  have period : ∀ b, B (b + f) = B b := by
    apply final_large_lag_one_reflected_cycle K0 (listPeriod_periodic B) gf gK KN zoff
      (by omega) odd
    intro b b0 size privateRow
    have e := final_large_lag_neutral_contact C pitch hχ hχ' hω chP chZ hf outer
      b0 zs (by omega) (by omega) privateRow below units
    rw [read (b + f) (by omega) (by omega), read b b0 (by omega), neg_inj] at e
    exact e
  exact move ((listPeriod_dvd B period).trans fu)

/-- The current chart inherits the whole earlier lcm from two real earlier-lcm
windows. For a proper period `Kᵥ | L_z`, two `Kᵥ` cycles need only one `L_z`
cycle. If `Kᵥ = L_z`, reflection uses the already paid `Lᵥ`, which divides both
the chart pitch and `Kᵥ` and exceeds the grade `v`. -/
theorem final_large_lag_earlier_chart_lcm {F G P Zs : Diagram} {N D s f z : ℕ}
    (C : Layers.CapData F G P Zs N D 0)
    (pitch : PitchStatement) {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (hω : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (outer : span χ'.D = span χ.D) (zs : z ≤ s)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    {W : ℕ → ℕ → HField}
    (read : ∀ v < z, ∀ b, 0 < b → b + v < D →
      ent C.pair.turn.xM (b + v) (N - b) = -W v b)
    (odd : Reflect W N) (positive : ∀ v < z, 0 < listPeriod (W v))
    (growth : ∀ v, 0 < v → v < z → v < periodLCM (fun k => listPeriod (W k)) v)
    (base : listPeriod (W 0) ∣ f)
    (LzN : periodLCM (fun k => listPeriod (W k)) z ∣ N)
    (capRoom : 2 * periodLCM (fun k => listPeriod (W k)) z + f ≤ D)
    (stripRoom : 2 * periodLCM (fun k => listPeriod (W k)) z + f ≤ span χ.D * f) :
    periodLCM (fun k => listPeriod (W k)) z ∣ f := by
  let L := periodLCM (fun k => listPeriod (W k)) z
  have L0 : 0 < L := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun k hk => (positive k (mem_range.mp hk)).ne'))
  have DN : D ≤ N := by have := C.room; omega
  apply actual_periodLCM_dvd W z f
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro vz
    by_cases v0 : v = 0
    · subst v
      exact periodic_of_dvd (listPeriod_periodic _) base
    let K := listPeriod (W v)
    let g := periodLCM (fun k => listPeriod (W k)) v
    have K0 : 0 < K := positive v vz
    have KL : K ∣ L := period_dvd_periodLCM _ vz
    have KLle : K ≤ L := Nat.le_of_dvd L0 KL
    have gL : g ∣ L := periodLCM_mono _ vz.le
    have gf : g ∣ f := actual_periodLCM_dvd W v f (fun w wv => ih w wv (by omega))
    have gv : ¬ g ∣ v := Nat.not_dvd_of_pos_of_lt (by omega) (growth v (by omega) vz)
    have vL : v < L := (growth v (by omega) vz).trans_le (Nat.le_of_dvd L0 gL)
    have test : ∀ b, 0 < b → b + v < 2 * L → ¬ f ∣ b + v → W v (b + f) = W v b := by
      intro b b0 window off
      have e := final_large_lag_neutral_contact C pitch hχ hχ' hω chP chZ hf outer
        b0 (by omega : v < s) (by omega) (by omega) off below units
      rw [read v vz (b + f) (by omega) (by omega), read v vz b b0 (by omega), neg_inj] at e
      exact e
    have reflected (gK : g ∣ K) : ∀ b, W v (b + f) = W v b := by
      apply final_large_lag_one_reflected_cycle K0 (listPeriod_periodic _) gf gK
        (KL.trans LzN) gv (by omega) (odd v)
      intro b b0 bK off
      exact test b b0 (by omega) off
    by_cases fK : f ∣ K
    · exact reflected (gf.trans fK)
    by_cases Keq : K = L
    · exact reflected (Keq.symm ▸ gL)
    have twice : 2 * K ≤ L := by
      obtain ⟨j, eq⟩ := KL
      have j2 : 2 ≤ j := by
        by_contra lt
        interval_cases j
        · simp at eq
          omega
        · simp at eq
          exact Keq eq.symm
      exact eq ▸ (by simpa only [Nat.mul_comm 2 K] using Nat.mul_le_mul_left K j2)
    apply final_large_lag_two_representatives K0 (listPeriod_periodic _) fK
    intro b b0 bK off
    exact test b b0 (by omega) off

end SkewExistenceAyb.CyclicPass
