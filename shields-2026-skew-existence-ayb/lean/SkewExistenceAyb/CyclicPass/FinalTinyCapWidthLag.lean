/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalTinyCapWidthCut
import SkewExistenceAyb.Prefix.Closing
import SkewExistenceAyb.Placements.TwoCapsExteriorStops

/-! The real cuts at the opposite cap lag shorten the last width item.
All leading reads are on the selected, attached tiny cap. -/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Induction.CapRead SkewExistenceAyb.Layers
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Grids SkewExistenceAyb.LastColumn Matrix
open PowerSeries (coeff)

private theorem lag_contact {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) {a b : ℕ} (ad : a < d) (bd : b ≤ d) (fit : a ≤ b) :
    ent (capPair C).xM a (d - b) = ent C.pair.turn.xM a (N - b) := by
  apply final_large_lag_opposite_entry C (s := 1) ad bd (by omega) data.below
  intro j hj
  rw [show j = 0 by omega, coeff_wS, coeff_wS]
  simp [pairedW, uA_zero]

private theorem lag_lower {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) :
    ∀ a b, a + b < d → ent (capPair C).xM a b = 0 := by
  intro a b ab
  rw [show b = d - (d - b) by omega,
    lag_contact data (b := d - b) (by omega) (by omega) (by omega)]
  have room := C.room
  exact data.below _ _ (by omega)

/-- Both real cap words are cut just before the genuine opposite lag. -/
theorem final_tiny_width_before_opposite_lag {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (_data : TinyUnalignedSeam C χ χ' B n f)
    (lag : IsLag (capPair C).left (capPair C).right t) :
    IsCut P (t - 1) ∧ IsCut Zs (t - 1) := by
  let T : Coequal P Zs d := capPair C
  have back : IsLag T.right T.left t := lag.symm T.left T.right
    (T.span_left.trans T.span_right.symm)
  exact ⟨⟨by have := lag.lt_span; omega, Induction.cutAtLag P Zs T.left T.right T.schur t lag⟩,
    ⟨by have := back.lt_span; omega, Induction.cutAtLag Zs P T.right T.left T.schur.symm t back⟩⟩

/-- In this particular opposite pair the lag pivot is scalar: its first
nonzero row has an entry of total at most `d`, and the measured lower
triangle forces that entry to have total `d`. The genuine marker gives
both cuts just after the scalar as well as its nonzero ambient read. -/
theorem final_tiny_width_scalar_opposite_lag {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (t0 : 0 < t)
    (lag : IsLag (capPair C).left (capPair C).right t) :
    IsCut P t ∧ IsCut Zs t ∧ tinyDiag C t ≠ 0 := by
  let T : Coequal P Zs d := capPair C
  have td : t < d := T.span_left ▸ lag.lt_span
  have nt : ¬ IsTranslate P Zs := by
    intro eq
    have ag := uA_congr T.left T.right (T.span_left.trans T.span_right.symm)
      (fun j hj => words_of_isTranslate T.left eq hj)
    exact lag.differ (congrFun ag t).symm
  obtain ⟨k, _, _, eqLow, uneq, _, j, fit, nz⟩ := T.exists_pivot_row cutWindow nt
  have e : k = t := by
    rcases lt_trichotomy k t with a | a | a
    · exact (uneq (lag.agree k a).symm).elim
    · exact a
    · exact (lag.differ (eqLow t a).symm).elim
  subst k
  have ej : j = d - t := by
    by_contra h
    exact nz (lag_lower data t j (by omega))
  subst j
  have last (j : ℕ) (hj : j < d - t) : ent T.xM t j = 0 := lag_lower data t j (by omega)
  have marker := LagMarker.head_of_subst T (D := t) (m := t) t0 le_rfl (by omega)
    eqLow uneq (φ := PowerSeries.X) (by simp) (by simp)
    (fun i j h k _ _ => False.elim (by omega))
    (by rwa [substXY_X]) (fun j hj => by rw [substXY_X]; exact last j hj)
  refine ⟨marker.2.1, marker.2.2.1, ?_⟩
  unfold tinyDiag
  rwa [← lag_contact data td td.le le_rfl]

/-- The lag cut on the left is already enough for `t ≤ c < 2t`,
and the true scalar cut extends the two-test exit to `c = 2t`. -/
theorem final_tiny_width_grid_near_opposite_lag {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (tc : t ≤ χ.ω.width) (short : χ.ω.width ≤ 2 * t)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1) :
    tinyDiag C χ.ω.width = 0 ∧ ∀ i ≤ n, f ∣ i → tinyDiag C (d + i) = tinyDiag C (d - n + i) := by
  by_cases proper : χ.ω.width < 2 * t
  · exact final_tiny_width_grid_of_short_last_item data pitch t0 tc lag
      (final_tiny_width_before_opposite_lag data lag).1 (by omega) (by omega) testP testZ
  · exact final_tiny_width_grid_of_short_last_item data pitch t0 tc lag
      (final_tiny_width_scalar_opposite_lag data t0 lag).1 (by omega) (by omega) testP testZ

/-- The nonzero scalar pivot cannot reflect to a phase before its own
lag or to itself. Consequently `t<c≤2t` is physically impossible for
this tiny unaligned read, independently of its last tests. -/
theorem final_tiny_width_no_middle_lag {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (tc : t < χ.ω.width) (lag : IsLag (capPair C).left (capPair C).right t) :
    2 * t < χ.ω.width := by
  by_contra he
  let T : Coequal P Zs d := capPair C
  let c := χ.ω.width
  have cf := (chart_numbers data.legalLeft data.leftChart data.pitch).2.2.2
  have td : t < d := T.span_left ▸ lag.lt_span
  have width := final_tiny_unaligned_width_phase_reflection data pitch t0 (by omega : t ≤ f)
  rw [tinyWidthMirror, ite_eq_left tc] at width
  apply (final_tiny_width_scalar_opposite_lag data t0 lag).2.2
  by_cases eq : c - t = t
  · rw [eq] at width
    linear_combination width / 2
  · have qt : c - t < t := by omega
    have z : tinyDiag C (c - t) = 0 := by
      unfold tinyDiag
      rw [← lag_contact data (by omega) (by omega) le_rfl]
      exact rows_below_lag T t0 (fun i hi => (lag.agree i hi).symm) qt (by omega) _ (by omega)
    rwa [z, neg_zero] at width

private abbrev hPort (A : Diagram) := SkewRestorationClock.Words.support (wordX A) (wordY A)

/-- The number of the two labelled ports at or before a real head position. -/
noncomputable def tinyWidthPortCount (pY pX : Label × ℕ) (j : ℕ) : ℤ :=
  (if pY.2 ≤ j then 1 else 0) + (if pX.2 ≤ j then 1 else 0)

private noncomputable def widthPortJump (pY pX : Label × ℕ) (l : Label) (j : ℕ) : ℤ :=
  if (l, j) = pY ∨ (l, j) = pX then 1 else 0

/-- The labelled reflection at each actual width position, including
the two ends of the head. Each port adds one to precisely its labelled
slot. This is a diagram-word statement, not a transposition of arrays. -/
theorem final_tiny_width_reflected_head_words {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement) :
    let c := χ.ω.width
    ∃ pY pX : Label × ℕ, pY ≠ pX ∧ pY.2 ≤ c ∧ pX.2 ≤ c ∧
      (χ.ω.case = .a ∨ χ.ω.case = .b → pY.1 ≠ pX.1) ∧
      ∀ j ≤ c,
        wordY Zs (c - j) = wordX P j + widthPortJump pY pX .X j ∧
        wordY P j = wordX Zs (c - j) + widthPortJump pY pX .Y j := by
  classical
  dsimp only
  let c := χ.ω.width
  let J := span χ.D
  let A : Coequal P (rotate Zs) d := (cap_input C).1
  obtain ⟨w, pY, pX, wf, _, _, spP, ec, Fr, ca, cb⟩ := exists_frame pitch data.legalLeft data.leftChart data.pitch
  have cw : w = c := ec.symm
  subst w
  have sp : d = J * f + c := A.span_left.symm.trans spP
  have outer : J = span χ'.D := data.outerSpan.symm
  obtain ⟨sP, hP, pp, fp⟩ := Fr.comp χ.D data.legalLeft.1 rfl
  obtain ⟨sZ, hZ, zp, fz⟩ := Fr.comp χ'.D data.legalRight.1 data.outerSpan
  change span (χ.ω.compose χ.D) = J * f + c at sP
  change span (χ.ω.compose χ'.D) = J * f + c at sZ
  have realZ : IsTranslate (χ.ω.compose χ'.D) (rotate Zs) := by
    rw [← data.sameInner]
    exact data.rightChart
  have pb (l : Label) (b : ℕ) (bd : b ≤ d) :
      hPort P l b = hPort (χ.ω.compose χ.D) l b := by
    obtain ⟨x, y⟩ := words_of_isTranslate hP data.leftChart (show b ≤ span (χ.ω.compose χ.D) by omega)
    cases l <;> simp [hPort, SkewRestorationClock.Words.support, x, y]
  have zb (l : Label) (b : ℕ) (bd : b ≤ d) :
      hPort (rotate Zs) l b = hPort (χ.ω.compose χ'.D) l b := by
    obtain ⟨x, y⟩ := words_of_isTranslate hZ realZ (show b ≤ span (χ.ω.compose χ'.D) by omega)
    cases l <;> simp [hPort, SkewRestorationClock.Words.support, x, y]
  have head (l : Label) (k : ℕ) (kc : k ≤ c) :
      hPort P l k = hPort (rotate Zs) l (J * f + k) + widthPortJump pY pX l k := by
    rw [pb l k (by omega), zb l _ (by omega), widthPortJump]
    have a := pp 0 (Nat.zero_le _)
    have b := zp J le_rfl
    by_cases hy : (l, k) = pY
    · rw [ite_eq_left (Or.inl hy)]
      subst pY
      have e : hPort (χ.ω.compose χ.D) l k = 1 := by
        simpa only [Nat.zero_mul, zero_add] using a.1.trans (wordY_zero χ.D)
      have e' : hPort (χ.ω.compose χ'.D) l (J * f + k) = 0 :=
        b.1.trans (by change wordY χ'.D J = 0; rw [outer, wordY_span data.legalRight.1])
      rw [e, e', zero_add]
    · by_cases hx : (l, k) = pX
      · rw [ite_eq_left (Or.inr hx)]
        subst pX
        have e : hPort (χ.ω.compose χ.D) l k = 1 := by
          simpa only [Nat.zero_mul, zero_add, SkewRestorationClock.Words.support, wordX_zero, sub_zero] using a.2
        have e' : hPort (χ.ω.compose χ'.D) l (J * f + k) = 0 :=
          b.2.trans (by change 1 - wordX χ'.D J = 0; rw [outer, wordX_span data.legalRight.1, sub_self])
        rw [e, e', zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨hy,hx⟩), add_zero]
        have kf : k < f := by omega
        have kmod : (J * f + k) % f = k := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt kf]
        have le : k ≤ span χ.D * f + χ.ω.width := by change k ≤ J * f + c; omega
        have le' : J * f + k ≤ span χ.D * f + χ.ω.width := by change J * f + k ≤ J * f + c; omega
        exact (fp l k kf hy hx k le (Nat.mod_eq_of_lt kf)).1.trans (fz l k kf hy hx _ le' kmod).1.symm
  refine ⟨pY, pX, Fr.ne, Fr.leY, Fr.leX, ?_, ?_⟩
  · rintro (a | b)
    · rw [(ca a).1, (ca a).2]; decide
    · rw [(cb b).1, (cb b).2]; decide
  · intro k kc
    change wordY Zs (c - k) = wordX P k + widthPortJump pY pX .X k ∧
      wordY P k = wordX Zs (c - k) + widthPortJump pY pX .Y k
    have arg : d - (c - k) = J * f + k := by omega
    have x := wordX_rotate A.right (show c - k ≤ span (rotate Zs) by rw [A.span_right]; omega)
    have y := wordY_rotate A.right (show c - k ≤ span (rotate Zs) by rw [A.span_right]; omega)
    rw [rotate_rotate, A.span_right, arg] at x y
    have hx := head .X k kc
    have hy := head .Y k kc
    change 1 - wordX P k = 1 - wordX (rotate Zs) (J * f + k) + _ at hx
    change wordY P k = wordY (rotate Zs) (J * f + k) + _ at hy
    rw [← y] at hx
    rw [← x] at hy
    exact ⟨by omega, hy⟩

private theorem two_jumps {pY pX : Label × ℕ} (ne : pY ≠ pX) (j : ℕ) :
    widthPortJump pY pX .X j + widthPortJump pY pX .Y j =
      (if pY.2 = j then (1 : ℤ) else 0) + (if pX.2 = j then 1 else 0) := by
  obtain ⟨a, r⟩ := pY
  obtain ⟨b, s⟩ := pX
  cases a <;> cases b <;> by_cases hr : r = j <;> by_cases hs : s = j <;>
    simp_all [widthPortJump, eq_comm]

private theorem count_step {pY pX : Label × ℕ} (ne : pY ≠ pX) (j : ℕ) :
    tinyWidthPortCount pY pX (j + 1) = tinyWidthPortCount pY pX j +
      widthPortJump pY pX .X (j + 1) + widthPortJump pY pX .Y (j + 1) := by
  have next (a : ℕ) : (if a ≤ j + 1 then (1 : ℤ) else 0) =
      (if a ≤ j then 1 else 0) + if a = j + 1 then 1 else 0 := by
    split_ifs <;> omega
  rw [add_assoc, two_jumps ne]
  unfold tinyWidthPortCount
  rw [next pY.2, next pX.2]
  ring

/-- Reflecting a head height counts exactly the true port offsets already
passed. In particular an opposite cut reflects to a cut when *one*, not
two, ports has been passed. -/
theorem final_tiny_width_reflected_head_height {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement) :
    let c := χ.ω.width
    ∃ pY pX : Label × ℕ, pY ≠ pX ∧ pY.2 ≤ c ∧ pX.2 ≤ c ∧
      (χ.ω.case = .a ∨ χ.ω.case = .b → pY.1 ≠ pX.1) ∧
      (∀ j ≤ c,
        wordY Zs (c - j) = wordX P j + widthPortJump pY pX .X j ∧
        wordY P j = wordX Zs (c - j) + widthPortJump pY pX .Y j) ∧
      ∀ j < c, heightB P j + 1 =
        heightB Zs (c - j - 1) + tinyWidthPortCount pY pX j := by
  classical
  dsimp only
  let c := χ.ω.width
  have c0 := data.widthPos
  obtain ⟨pY, pX, ne, py, px, ordinary, words⟩ := final_tiny_width_reflected_head_words data pitch
  have cut := (final_tiny_width_cut_geometry data).2
  refine ⟨pY, pX, ne, py, px, ordinary, words, ?_⟩
  intro j jc
  induction j with
  | zero =>
    obtain ⟨x, y⟩ := words 0 (Nat.zero_le _)
    change wordY Zs (c - 0) = _ at x
    change _ = wordX Zs (c - 0) + _ at y
    change heightB P 0 + 1 = heightB Zs (c - 0 - 1) + _ 
    rw [Nat.sub_zero, wordX_zero, zero_add] at x
    rw [Nat.sub_zero, wordY_zero] at y
    have e := heightB_succ Zs (c - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ c), cut.2] at e
    have h := two_jumps ne 0
    have plus : tinyWidthPortCount pY pX 0 =
        (if pY.2 = 0 then 1 else 0) + if pX.2 = 0 then 1 else 0 := by
      simp [tinyWidthPortCount]
    rw [heightB_zero, Nat.sub_zero, plus]
    omega
  | succ j ih =>
    have le : j < c := by omega
    have e := ih le
    obtain ⟨x, y⟩ := words (j + 1) jc.le
    change wordY Zs (c - (j + 1)) = _ at x
    change _ = wordX Zs (c - (j + 1)) + _ at y
    change heightB P j + 1 = heightB Zs (c - j - 1) + _ at e
    change heightB P (j + 1) + 1 = heightB Zs (c - (j + 1) - 1) + _
    have d := heightB_succ Zs (c - (j + 1) - 1)
    have kk : c - (j + 1) - 1 + 1 = c - (j + 1) := by omega
    rw [kk] at d
    have eq : c - j - 1 = c - (j + 1) := by omega
    rw [eq] at e
    rw [heightB_succ, count_step ne]
    omega

/-- The before-lag and scalar cuts give four exact reflected heights,
including the two candidate cuts at `c-t`.  Hence a single port before
the reflected cut actually yields a cut there. -/
theorem final_tiny_width_reflected_lag_heights {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (tc : t < χ.ω.width) (lag : IsLag (capPair C).left (capPair C).right t) :
    let c := χ.ω.width
    ∃ pY pX, pY ≠ pX ∧ pY.2 ≤ c ∧ pX.2 ≤ c ∧
      heightB P (c - t) = tinyWidthPortCount pY pX (c - t) ∧
      heightB Zs (c - t) = 2 - tinyWidthPortCount pY pX (t - 1) ∧
      heightB P (c - t - 1) = tinyWidthPortCount pY pX (c - t - 1) ∧
      heightB Zs (c - t - 1) = 2 - tinyWidthPortCount pY pX t := by
  dsimp only
  let c := χ.ω.width
  obtain ⟨pY, pX, ne, py, px, _, _, height⟩ := final_tiny_width_reflected_head_height data pitch
  obtain ⟨beforeP, beforeZ⟩ := final_tiny_width_before_opposite_lag data lag
  obtain ⟨afterP, afterZ, _⟩ := final_tiny_width_scalar_opposite_lag data t0 lag
  refine ⟨pY, pX, ne, py, px, ?_, ?_, ?_, ?_⟩
  · change heightB P (c - t) = tinyWidthPortCount pY pX (c - t)
    have e := height (c - t) (by omega)
    change heightB P (c - t) + 1 = heightB Zs (c - (c - t) - 1) + _ at e
    rw [show c - (c - t) - 1 = t - 1 by omega, beforeZ.2] at e
    omega
  · change heightB Zs (c - t) = 2 - tinyWidthPortCount pY pX (t - 1)
    have e := height (t - 1) (by omega)
    change heightB P (t - 1) + 1 = heightB Zs (c - (t - 1) - 1) + _ at e
    rw [show c - (t - 1) - 1 = c - t by omega, beforeP.2] at e
    omega
  · change heightB P (c - t - 1) = tinyWidthPortCount pY pX (c - t - 1)
    have e := height (c - t - 1) (by omega)
    change heightB P (c - t - 1) + 1 = heightB Zs (c - (c - t - 1) - 1) + _ at e
    rw [show c - (c - t - 1) - 1 = t by omega, afterZ.2] at e
    omega
  · have e := height t tc
    rw [afterP.2] at e
    omega

private theorem width_swap_readings {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) :
    ∃ C' : CapData (rotate G) (rotate F) Zs P N d 0,
      TinyUnalignedSeam C' χ'.rotate χ.rotate (fun b => -B b) n f ∧
        ∀ b, tinyDiag C' b = -tinyDiag C b := by
  let h := C.pair
  have low (j : ℕ) (jd : j < d) : uA h.left j = uA h.right j :=
    (Caps.uA_agree h.left C.left C.capF jd).trans (Caps.uA_agree h.right C.left C.capG jd).symm
  have dF : d < span F := by simpa using C.capF.span_F
  have lag : IsLag h.left h.right d := ⟨dF, fun j hj => (low j hj).symm, C.lag.symm⟩
  have rlag := lag.rotate h.left h.right h.schur
  let C' : CapData (rotate G) (rotate F) Zs P N d 0 :=
    ⟨h.rot.swap, C.right, C.left, C.room, rlag.differ, C.capGs, C.capFs,
      by simpa only [rotate_rotate] using C.capG, by simpa only [rotate_rotate] using C.capF⟩
  have sign (i j : ℕ) : ent C'.pair.turn.xM i j = -ent h.turn.xM i j := by
    change ent h.rot.swap.turn.xM i j = _
    rw [SkewExistenceAyb.Placements.TwoCapsExteriorStops.swapped_turn_matrix h.rot,
      show h.rot.turn = h.turn.rot from Subsingleton.elim _ _, h.turn.ent_rot]
  have dper : ∀ b, B (b + d) = B b := data.leadingPeriod ▸ listPeriod_periodic B
  have d' : listPeriod (fun b => -B b) = d := by
    apply Nat.dvd_antisymm
    · apply listPeriod_dvd; intro b; rw [dper]
    · rw [← data.leadingPeriod]
      exact listPeriod_dvd B (fun b => neg_inj.mp (listPeriod_periodic (fun j => -B j) b))
  have w' : χ'.rotate.ω.width = χ.ω.width := by
    change χ'.ω.rotate.width = χ.ω.width
    rw [MarkedInner.width_rotate, data.sameInner]
  have f' : χ'.rotate.period = f := by
    change χ'.ω.rotate.period = (f : ℤ)
    rw [MarkedInner.period_rotate, data.sameInner]
    exact data.pitch
  have real : χ'.rotate.IsChartOf Zs := by
    simpa only [rotate_rotate] using TwoRoots.chart_rotate data.legalRight data.rightChart
  refine ⟨C', ?_, fun b => sign b (N - b)⟩
  refine ⟨data.legalRight.rotate, data.legalLeft.rotate, congrArg MarkedInner.rotate data.sameInner.symm,
    real, TwoRoots.chart_rotate data.legalLeft data.leftChart, f', ?_, w'.symm ▸ data.widthPos, data.pitchCost,
    data.costPos, data.half, d', by rw [data.zero, neg_zero], ?_, ?_⟩
  · change span (rotate χ.D) = span (rotate χ'.D)
    simpa only [span_rotate] using data.outerSpan.symm
  · intro a b ab
    rw [sign, data.below a b ab, neg_zero]
  · intro b b0 bf
    rw [sign, data.read b b0 bf]

/-- An actual cut on the second width head pays the same two-test grid.
The comparison uses the same attached caps in reverse order and the
exact sign of the opposed ambient array, not new data. -/
theorem final_tiny_width_grid_of_opposed_short_item {F G P Zs : Diagram} {N d n f t b : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (tc : t ≤ χ.ω.width) (lag : IsLag (capPair C).left (capPair C).right t)
    (cut : IsCut Zs b) (bc : b < χ.ω.width) (room : χ.ω.width - t ≤ b)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1) :
    tinyDiag C χ.ω.width = 0 ∧ ∀ i ≤ n, f ∣ i → tinyDiag C (d + i) = tinyDiag C (d - n + i) := by
  obtain ⟨C', D', sign⟩ := width_swap_readings data
  let T : Coequal P Zs d := capPair C
  have lag' : IsLag (capPair C').left (capPair C').right t :=
    lag.symm T.left T.right (T.span_left.trans T.span_right.symm)
  have w' : χ'.rotate.ω.width = χ.ω.width := by
    change χ'.ω.rotate.width = χ.ω.width
    rw [MarkedInner.width_rotate, data.sameInner]
  obtain ⟨eq, _⟩ := final_tiny_width_grid_of_short_last_item D' pitch t0
    (by rwa [w']) lag' cut (by rwa [w']) (by rwa [w']) (by rwa [w']) (by rwa [w'])
  rw [w', sign, neg_eq_zero] at eq
  exact ⟨eq, final_tiny_width_pays_grid data pitch eq⟩

/-- If the two-test grid is still defective, *both* actual ports must
lie in the closed band `[t,c−t]`. A port to either side forces a real
reflected cut at `c−t` on one of the two measured heads. -/
theorem final_tiny_width_ports_inside_surviving_band {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (tc : t < χ.ω.width) (lag : IsLag (capPair C).left (capPair C).right t)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1)
    (defect : tinyDiag C χ.ω.width ≠ 0) :
    let c := χ.ω.width
    ∃ pY pX, pY ≠ pX ∧ t ≤ pY.2 ∧ pY.2 ≤ c - t ∧ t ≤ pX.2 ∧ pX.2 ≤ c - t ∧
      (χ.ω.case = .a ∨ χ.ω.case = .b → pY.1 ≠ pX.1) ∧
      (∀ j ≤ c,
        wordY Zs (c - j) = wordX P j + widthPortJump pY pX .X j ∧
        wordY P j = wordX Zs (c - j) + widthPortJump pY pX .Y j) ∧
      ∀ j < c, heightB P j + 1 =
        heightB Zs (c - j - 1) + tinyWidthPortCount pY pX j := by
  classical
  dsimp only
  let c := χ.ω.width
  let T : Coequal P Zs d := capPair C
  obtain ⟨pY, pX, ne, _, _, ordinary, words, law⟩ := final_tiny_width_reflected_head_height data pitch
  obtain ⟨beforeP, beforeZ⟩ := final_tiny_width_before_opposite_lag data lag
  have hP := law (c - t) (by omega)
  rw [show c - (c - t) - 1 = t - 1 by omega, beforeZ.2] at hP
  have hZ := law (t - 1) (by omega)
  rw [show c - (t - 1) - 1 = c - t by omega, beforeP.2] at hZ
  have td : t < d := T.span_left ▸ lag.lt_span
  have pd : c < span P := (final_tiny_width_cut_geometry data).1.1
  have zd : c < span Zs := (final_tiny_width_cut_geometry data).2.1
  have hp := (closedWord_wordX_wordY T.left).height_pos (c - t) (by omega)
  have hz := (closedWord_wordX_wordY T.right).height_pos (c - t) (by omega)
  change 0 < heightB P (c - t) at hp
  change 0 < heightB Zs (c - t) at hz
  have pe : tinyWidthPortCount pY pX (c - t) = 2 := by
    by_contra miss
    have lim : tinyWidthPortCount pY pX (c - t) ≤ 2 := by unfold tinyWidthPortCount; split_ifs <;> omega
    have one : heightB P (c - t) = 1 := by omega
    have cut : IsCut P (c - t) := ⟨by omega, one⟩
    exact defect (final_tiny_width_grid_of_short_last_item data pitch t0 tc.le lag cut (by omega)
      le_rfl testP testZ).1
  have ze : tinyWidthPortCount pY pX (t - 1) = 0 := by
    by_contra miss
    have lim : 0 ≤ tinyWidthPortCount pY pX (t - 1) := by unfold tinyWidthPortCount; split_ifs <;> omega
    have one : heightB Zs (c - t) = 1 := by omega
    have cut : IsCut Zs (c - t) := ⟨by omega, one⟩
    exact defect (final_tiny_width_grid_of_opposed_short_item data pitch t0 tc.le lag cut (by omega)
      le_rfl testP testZ).1
  have upper : pY.2 ≤ c - t ∧ pX.2 ≤ c - t := by
    unfold tinyWidthPortCount at pe
    split_ifs at pe <;> omega
  have lower : t ≤ pY.2 ∧ t ≤ pX.2 := by
    unfold tinyWidthPortCount at ze
    split_ifs at ze <;> omega
  exact ⟨pY, pX, ne, lower.1, upper.1, lower.2, upper.2, ordinary, words, law⟩

/-- The first remaining edge `c=2t+1` is paid for ordinary marks. If the
two-test defect survived, the true height counts would put one actual
port at `t` and one at `t+1`. The nonzero singleton comparison at `t`
forces the same label on both, contrary to the ordinary port table. -/
theorem final_tiny_width_ordinary_next_band_grid {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (width : χ.ω.width = 2 * t + 1)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (ordinary : χ.ω.case = .a ∨ χ.ω.case = .b)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1) :
    tinyDiag C χ.ω.width = 0 ∧
      ∀ i ≤ n, f ∣ i → tinyDiag C (d + i) = tinyDiag C (d - n + i) := by
  classical
  let T : Coequal P Zs d := capPair C
  have tc : t < χ.ω.width := by omega
  have td : t < d := T.span_left ▸ lag.lt_span
  suffices yes : tinyDiag C χ.ω.width = 0 by exact ⟨yes, final_tiny_width_pays_grid data pitch yes⟩
  by_contra no
  obtain ⟨pY, pX, ne, py, py', px, px', labels, words, heights⟩ :=
    final_tiny_width_ports_inside_surviving_band data pitch t0 tc lag testP testZ no
  obtain ⟨p0, z0⟩ := final_tiny_width_before_opposite_lag data lag
  obtain ⟨p1, z1, live⟩ := final_tiny_width_scalar_opposite_lag data t0 lag
  have pXY : wordX P t = wordY P t := by
    have e := heightB_succ P (t - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t), p0.2, p1.2] at e
    omega
  have zXY : wordX Zs t = wordY Zs t := by
    have e := heightB_succ Zs (t - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t), z0.2, z1.2] at e
    omega
  have different : wordX P t ≠ wordX Zs t := by
    intro eq
    apply live
    unfold tinyDiag
    rw [← lag_contact data td td.le le_rfl]
    have e := SkewExistenceAyb.Layers.ent_xM T td.le (Nat.sub_le d t)
    change ent T.xM t (d - t) = kernelEntry T.right T.span_right t t - kernelEntry T.left T.span_left t t at e
    rw [e, final_tiny_grid_diagonal_of_real_bracket T.right T.span_right t0 td z0 z1,
      final_tiny_grid_diagonal_of_real_bracket T.left T.span_left t0 td p0 p1, eq, sub_self]
  have pbin := ((closedWord_wordX_wordY T.left).binary_le p1.1.le).1
  have zbin := ((closedWord_wordX_wordY T.right).binary_le z1.1.le).1
  have sy : pY.2 = t ∨ pY.2 = t + 1 := by omega
  have sx : pX.2 = t ∨ pX.2 = t + 1 := by omega
  have ht := words t tc.le
  have hu := words (t + 1) (by omega)
  rw [show χ.ω.width - t = t + 1 by omega] at ht
  rw [show χ.ω.width - (t + 1) = t by omega] at hu
  have yp := ((closedWord_wordX_wordY T.left).binary_le
    (show t + 1 ≤ span P by have := p1.1; omega)).2
  have yz := ((closedWord_wordX_wordY T.right).binary_le
    (show t + 1 ≤ span Zs by have := z1.1; omega)).2
  have nn (l : Label) (u : ℕ) : 0 ≤ widthPortJump pY pX l u := by
    unfold widthPortJump
    split_ifs <;> omega
  rcases pbin with pa | pa <;> rcases zbin with za | za
  · exact different (pa.trans za.symm)
  · have y0 : ∀ u, (u = t ∨ u = t + 1) → widthPortJump pY pX .Y u = 0 := by
      intro u eu
      rcases eu with er | er <;> subst u
      · have nz : 0 ≤ wordX Zs (t + 1) := by
          have e := ((closedWord_wordX_wordY T.right).binary_le
            (show t + 1 ≤ span Zs by have := z1.1; omega)).1
          rcases e with e | e <;> omega
        have := ht.2
        have := nn .Y t
        omega
      · have ub : wordY P (t + 1) ≤ 1 := by rcases yp with e | e <;> omega
        have := hu.2
        have := nn .Y (t + 1)
        omega
    have a (p : Label × ℕ) (hp : p = pY ∨ p = pX) (ps : p.2 = t ∨ p.2 = t + 1) : p.1 = .X := by
      cases pl : p.1
      · rfl
      · have ident : (Label.Y, p.2) = p := Prod.ext pl.symm rfl
        have z := y0 p.2 ps
        rw [widthPortJump, ident, ite_eq_left hp] at z
        norm_num at z
    exact labels ordinary ((a _ (Or.inl rfl) sy).trans (a _ (Or.inr rfl) sx).symm)
  · have x0 : ∀ u, (u = t ∨ u = t + 1) → widthPortJump pY pX .X u = 0 := by
      intro u eu
      rcases eu with er | er <;> subst u
      · have ub : wordY Zs (t + 1) ≤ 1 := by rcases yz with e | e <;> omega
        have := ht.1
        have := nn .X t
        omega
      · have nz : 0 ≤ wordX P (t + 1) := by
          have e := ((closedWord_wordX_wordY T.left).binary_le
            (show t + 1 ≤ span P by have := p1.1; omega)).1
          rcases e with e | e <;> omega
        have := hu.1
        have := nn .X (t + 1)
        omega
    have a (p : Label × ℕ) (hp : p = pY ∨ p = pX) (ps : p.2 = t ∨ p.2 = t + 1) : p.1 = .Y := by
      cases pl : p.1
      · have ident : (Label.X, p.2) = p := Prod.ext pl.symm rfl
        have z := x0 p.2 ps
        rw [widthPortJump, ident, ite_eq_left hp] at z
        norm_num at z
      · rfl
    exact labels ordinary ((a _ (Or.inl rfl) sy).trans (a _ (Or.inr rfl) sx).symm)
  · exact different (pa.trans za.symm)

/-- One real last test gives a witnessed nonzero width comparison
between the first width and pitch sites. Both are positive actual
ambient reads and both fit strictly inside the cap; equality of those
two leading values would exclude the signed-unit branch. -/
theorem final_tiny_width_one_test_fitted_witness {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (one : (wordX P χ.ω.width = 1 ∧ wordX Zs χ.ω.width ≠ 1) ∨
      (wordX P χ.ω.width ≠ 1 ∧ wordX Zs χ.ω.width = 1)) :
    let c := χ.ω.width
    0 < c ∧ c < f ∧ f < d ∧ B f = -B c ∧ B f ≠ B c := by
  dsimp only
  let c := χ.ω.width
  obtain ⟨sp, j2, f2, cf⟩ := chart_numbers data.legalLeft data.leftChart data.pitch
  rw [(capPair C).span_left, Nat.add_zero] at sp
  have jf := Nat.mul_le_mul_right f j2
  have fd : f < d := by omega
  have c0 := data.widthPos
  have r := final_tiny_unaligned_width_phase_reflection data pitch (show 0 < f by omega) le_rfl
  rw [tinyWidthMirror, ite_eq_right (not_lt.mpr cf.le), Nat.add_sub_cancel_left] at r
  have nd : n < d := by have := data.half; omega
  unfold tinyDiag at r
  rw [data.read f (by omega) (by omega), data.read c c0 (by omega), neg_neg] at r
  refine ⟨c0, cf, fd, ?_, ?_⟩
  · linear_combination -r
  · intro eq
    have z : B c = 0 := by rw [eq] at r; linear_combination -r / 2
    obtain ⟨a, b⟩ := final_tiny_width_one_test_forces_singleton data
    have ec : tinyDiag C c = 0 := by unfold tinyDiag; rw [data.read c c0 (by omega), z, neg_zero]
    rcases one with h | h
    · have e := (a h).1
      rw [ec] at e
      exact zero_ne_one e
    · have e := (b h).1
      rw [ec] at e
      exact neg_ne_zero.mpr one_ne_zero e.symm

/-- The full scalar lag cut discards not just the rows before `t`, but
also row `t` of the later width load. In a still-defective two-test
branch, an actual nonzero off-test heat response must therefore occur
in the strict interval `t < q ≤ c-t`. -/
theorem final_tiny_width_surviving_heat_site {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (t0 : 0 < t) (tc : t < χ.ω.width)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1)
    (defect : tinyDiag C χ.ω.width ≠ 0) :
    let c := χ.ω.width
    let T := capPair C
    ∃ (k q : Fin (d + 1)), k.val = c ∧ t < q.val ∧ q.val ≤ c - t ∧
      wordX P q.val ≠ 1 ∧
      coeff (c - q.val) (uS T.right * (uS T.left)⁻¹) *
        (toep d hS *ᵥ fun j => lM T.left T.span_left j k) q ≠ 0 := by
  classical
  dsimp only
  let c := χ.ω.width
  let T : Coequal P Zs d := capPair C
  obtain ⟨k, ek, e⟩ := final_tiny_width_cut_forward_defect data t0 tc.le lag
  let S := univ.filter (fun q : Fin (d + 1) => q.val ≤ c - t ∧ wordX P q.val ≠ 1)
  let v := toep d hS *ᵥ fun j => lM T.left T.span_left j k
  let R := uS T.right * (uS T.left)⁻¹
  rw [ite_eq_left testP, ite_eq_left testZ, sub_self, zero_add] at e
  change tinyDiag C c = ∑ q ∈ S, coeff (c - q.val) R * v q at e
  rw [e] at defect
  obtain ⟨q, hq, no⟩ := exists_ne_zero_of_sum_ne_zero defect
  have qt : t < q.val := by
    by_contra le
    have cut := (final_tiny_width_scalar_opposite_lag data t0 lag).1
    have z : v q = 0 := by
      change (∑ j, toep d hS q j * lM T.left T.span_left j k) = 0
      refine sum_eq_zero fun j _ => ?_
      by_cases jq : j ≤ q
      · rw [lM_eq_zero_of_cut T.left T.span_left cut
          ((Fin.le_def.mp jq).trans (Nat.le_of_not_gt le)) (by rwa [ek]), mul_zero]
      · rw [toep, of_apply, ite_eq_right jq, zero_mul]
    exact no (by rw [z, mul_zero])
  exact ⟨k, q, ek, qt, (mem_filter.mp hq).2.1, (mem_filter.mp hq).2.2, no⟩

end SkewExistenceAyb.CyclicPass
