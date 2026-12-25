/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateLargeLagCap

/-! The grade-zero tiny carrier at `r=N-d`. A nonzero leading level in
its physically fitted positive interval rules out the half-turn and
turned-template alternatives of the very same attached cap. -/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Induction
  SkewExistenceAyb.Layers SkewExistenceAyb.Grids SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Shifted SkewExistenceAyb.Induction.CapRead SkewRestorationClock.Strip
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

/-- The tiny endpoint contact with attachment retained. The real quotient
and its nonzero coefficient are read on the same caps used for the
opposite leading diagonal. -/
theorem final_tiny_attached_endpoint {F G : Diagram} {N p n d : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (hdp : d ∣ p) (hd : 0 < d) (h2 : 2 * d ≤ p) (wide : 4 * p ≤ N)
    (hn : 0 < n) (hnd : n < d)
    (low : ∀ i < d, uA h.left i = uA h.right i) (ne : uA h.left d ≠ uA h.right d)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ n + 1 → coeff t φ = 0)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (periodD : listPeriod (W 0) = d)
    (active : carrierList (substXY φ (ent h.xM)) N n (N - d) ≠ 0) :
    ∃ (P Zs : Diagram) (C : CapData F G P Zs N d 0),
      let R := uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹
      (∀ j, 0 < j → j < n → coeff j R = 0) ∧ coeff n R ≠ 0 ∧ 2 * n < d ∧
      carrierList (substXY φ (ent h.xM)) N n (N - d) = ent h.xM d (N - d) * coeff n R ∧
      (∀ j < n, coeff j (wS C.left) = coeff j (wS h.left)) := by
  have dN : d ≤ N := by omega
  have dp : d < p := by omega
  obtain ⟨P, Zs, C, gauss, cmp, amp⟩ := final_large_lag_cap_data h hd dN dp low ne φ0 φ1 strict
  obtain ⟨_, last⟩ := small_regular_pivot h hd dN dp low ne φ0 φ1 strict
  have rect := LagMarker.rect_of_subst h (m := d) (r := d) hd le_rfl le_rfl dN low φ0 φ1
    (fun i _ hi hid _ _ => by omega) last
  have rawLast : ∀ j < N - d, ent h.xM d j = 0 := fun j hj => rect.1 d le_rfl j hj
  have earlier := final_tiny_earlier_transverse h φ pN hdp hd h2 wide hnd.le minimum periodD
  have raw (j : ℕ) (j0 : 0 < j) (jn : j ≤ n) :
      substXY φ (ent h.xM) d (N - d + j) = ent h.xM d (N - d + j) := by
    have e := transverse_entry h (D := d) (m := d) hd dN j0 low rawLast φ0 φ1
      (fun t t0 tj => flat t t0 (by omega))
    simpa [flat (j + 1) (by omega) (by omega)] using e
  have early (j : ℕ) (j0 : 0 < j) (jn : j < n) :
      coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0 := by
    have e := raw j j0 jn.le
    rw [earlier j j0 jn, amp j (jn.trans hnd)] at e
    exact (mul_eq_zero.mp e.symm).resolve_left gauss.ne_zero
  have value := final_tiny_raw_endpoint_after_gauge h hd dN dp hn low ne φ0 φ1 flat strict
  rw [amp n hnd] at value
  have top : coeff n (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0 := by
    intro eq
    exact active (by rw [value, eq, mul_zero])
  let A : Coequal P (rotate Zs) d := (cap_input C).1
  have short := final_tiny_coequal_first_half A.left A.right A.span_left A.span_right A.schur hn early top
  exact ⟨P, Zs, C, early, top, short, value, final_large_lag_units C hnd.le cmp early⟩

/-- The real interior `n`-step carries some nonzero leading level back
into `1,…,n`. The zero-completed value at zero is not filled from the
missing endpoint. -/
theorem final_tiny_prefix_live {W : ℕ → HField} {n d : ℕ} (hn : 0 < n) (hnd : n < d)
    (least : listPeriod W = d) (zero : W 0 = 0)
    (interior : ∀ j, 0 < j → j + n < d → W (j + n) = W j) :
    ∃ i, 0 < i ∧ i ≤ n ∧ W i ≠ 0 := by
  by_contra ne
  have small (i : ℕ) (id : i < d) : W i = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact zero
      by_cases ia : i ≤ n
      · by_contra h
        exact ne ⟨i, i0, ia, h⟩
      · have e := interior (i - n) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : n ≤ i), ih (i - n) (by omega) (by omega)] at e
        exact e
  have per : ∀ b, W (b + d) = W b := least ▸ listPeriod_periodic W
  have all (b : ℕ) : W b = 0 := by
    have e := periodic_mul per (b / d) (b % d)
    rw [Nat.mul_comm (b / d) d, Nat.mod_add_div, small _ (Nat.mod_lt _ (by omega))] at e
    exact e
  have bad := listPeriod_dvd W (s := 1) (fun b => by rw [all, all])
  rw [least] at bad
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) bad

/-- One real nonzero leading entry yields a nonliteral opposite cap and
an opposite first lag no later than that entry. Only grade zero is read,
so equality of the constant term of the compensator is sufficient. -/
theorem final_tiny_opposite_lag_of_measured_diagonal {F G P Zs : Diagram} {N n d i : ℕ}
    (C : CapData F G P Zs N d 0) (i0 : 0 < i) (in' : i ≤ n) (hnd : n < d)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (live : ent C.pair.turn.xM i (N - i) ≠ 0) :
    ¬ IsTranslate P Zs ∧ ∃ t, 0 < t ∧ t ≤ i ∧ IsLag (capPair C).left (capPair C).right t := by
  let T : Coequal P Zs d := capPair C
  have const : ∀ k < 1, coeff k (wS C.left) = coeff k (wS C.pair.left) := by
    intro k hk
    rw [show k = 0 by omega, coeff_wS, coeff_wS]
    simp [pairedW, uA_zero]
  have active : ent T.xM i (d - i) ≠ 0 := by
    change ent (capPair C).xM i (d - i) ≠ 0
    rwa [final_large_lag_opposite_entry C (s := 1) (by omega) (by omega) (by omega) below const]
  have nt : ¬ IsTranslate P Zs := by
    intro tr
    apply active
    have m := FullDiagonal.cM_congr T.left T.right T.span_left T.span_right fun k hk => by
      have e := words_of_isTranslate T.left tr (show k ≤ span P by rwa [T.span_left])
      exact ⟨e.1.symm, e.2.symm⟩
    unfold Coequal.xM
    rw [m, sub_self, ent_of_lt _ (by omega) (by omega)]
    rfl
  obtain ⟨t, t0, tD, low, ne, rows, _, _, _⟩ := T.exists_pivot_row cutWindow nt
  refine ⟨nt, t, t0, ?_, ⟨by simpa [T.span_left] using tD, fun k hk => (low k hk).symm, ne.symm⟩⟩
  by_contra hi
  exact active (rows i (by omega) (d - i) (by omega))

/-- The two non-direct alternatives are impossible on the actual tiny
cap. The half-turn would make the opposite reading literal; a turned
chart would have pitch greater than `n` dividing an opposite lag at
most `i ≤ n`. The induction is used only on the nonrotation branch. -/
theorem final_tiny_attached_direct_contact {F G P Zs : Diagram} {N n d i : ℕ}
    (C : CapData F G P Zs N d 0) (pitch : PitchStatement) (fixed : FixedInnerMarkStatement)
    (faithful : FaithfulCompositionStatement) (oriented : OrientedBelow N)
    (hn : 0 < n) (hnd : n < d) (i0 : 0 < i) (in' : i ≤ n)
    (early : ∀ j, 0 < j → j < n → coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff n (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (live : ent C.pair.turn.xM i (N - i) ≠ 0) :
    ¬ IsTranslate (rotate P) (rotate Zs) ∧
      ∃ f, 2 ≤ f ∧ f ≤ d / 2 ∧ f ∣ n ∧ CommonTemplate f P (rotate Zs) ∧
        LagLt C.left C.right f := by
  let A : Coequal P (rotate Zs) d := (cap_input C).1
  let T : Coequal P Zs d := capPair C
  have dN : d < N := by have := C.room; omega
  obtain ⟨nt, t, t0, ti, lag⟩ := final_tiny_opposite_lag_of_measured_diagonal C i0 in' hnd below live
  have noTurn : ¬ IsTranslate (rotate P) (rotate Zs) := by
    rintro ⟨v, h⟩
    apply nt
    refine ⟨-v, ?_⟩
    have eq := congrArg rotate h
    rwa [rotate_rotate, rotate_translate_eq, rotate_rotate] at eq
  refine ⟨noTurn, ?_⟩
  rcases final_cap_oriented_contact pitch fixed faithful A.left A.right A.span_left A.span_right
    A.schur hn hnd dN early top oriented with turn | direct | turned
  · exact (noTurn turn).elim
  · obtain ⟨f, f2, fd, fn, tpl, close⟩ := direct
    refine ⟨f, f2, fd, fn, tpl, ?_⟩
    simpa only [rotate_rotate] using close
  · obtain ⟨f, f2, fd, nf, tpl, _⟩ := turned
    have topT : coeff t (uS T.right * (uS T.left)⁻¹) ≠ 0 := by
      rw [(final_cap_quotient_of_input_lag T.left T.right t0 (fun j hj => (lag.agree j hj).symm)).2,
        sub_ne_zero]
      exact lag.differ
    have tmp : CommonTemplate f P Zs := by simpa only [rotate_rotate] using tpl
    have ft := final_cap_direct_pitch_divides pitch fixed faithful T.left T.right T.span_left T.schur
      (by omega) f2 fd tmp topT
    have fl := Nat.le_of_dvd t0 ft
    omega

private theorem tiny_leading_from_subst {F G : Diagram} {N p n d : ℕ} (h : Coequal F G N)
    {φ : PowerSeries HField} (F₀ : ℕ → HField)
    (hnd : n < d) (hp : 2 * d ≤ p) (wide : 4 * p ≤ N)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (vY : ∀ a b, a + b < N → substXY φ (ent h.turn.xM) a b = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList (substXY φ (ent h.turn.xM)) N 0 b) :
    (∀ a b, a + b < N → ent h.turn.xM a b = 0) ∧
      ∀ b, 0 < b → b ≤ d + n →
        ent h.turn.xM b (N - b) =
          -fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ 0 b := by
  obtain ⟨V, _, inv⟩ := exists_subst_inverse φ0 φ1
  let ψ : PowerSeries HField := PowerSeries.X * V
  have ψ0 : constantCoeff ψ = 0 := by simp [ψ]
  have below (a b : ℕ) (ab : a + b < N) : ent h.turn.xM a b = 0 := by
    rw [← substXY_inverse φ0 ψ0 inv (ent h.turn.xM) a b, substXY]
    exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
      have := mem_range.mp hi
      have := mem_range.mp hj
      rw [vY i j (by omega), mul_zero]
  refine ⟨below, ?_⟩
  intro b b0 bd
  have bp : b < p := by omega
  change ent h.turn.xM b (N - b) = -F₀ (b % p)
  rw [Nat.mod_eq_of_lt bp, base b bp (Nat.not_dvd_of_pos_of_lt b0 bp), oppositeList, Nat.add_zero,
    History.substXY_eq_of_flat φ0 φ1 (T := 1) (by omega) below (by omega)]
  exact h.turn.ent_skew _ _

/-- If the actual interior `n`-step sits in a whole number of periods
of width `n`, true reflection pays the omitted class zero. Thus an
aligned direct cap of pitch `n` cannot survive. -/
theorem final_tiny_interior_nondivisibility {W : ℕ → HField} {n d : ℕ}
    (hn : 0 < n) (half : 2 * n < d) (least : listPeriod W = d) (zero : W 0 = 0)
    (odd : ∀ i ≤ d, W i = -W (d - i))
    (interior : ∀ i, 0 < i → i + n < d → W (i + n) = W i) : ¬ n ∣ d := by
  intro nd
  have step (j k : ℕ) (j0 : 0 < j) (fit : j + k * n < d) : W (j + k * n) = W j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc] at fit ⊢
      rw [interior _ (by omega) fit, ih (by omega)]
  obtain ⟨k, eq⟩ := nd
  have kn : 2 < k := by
    by_contra e
    have le := Nat.mul_le_mul_left n (show k ≤ 2 by omega)
    omega
  have mate : d - n = n + (k - 2) * n := by
    rw [Nat.sub_mul, eq, Nat.mul_comm k n]
    omega
  have en : W (d - n) = W n := by rw [mate]; exact step n (k - 2) hn (by omega)
  have wn : W n = 0 := by
    have e := odd n (by omega)
    rw [en] at e
    linear_combination e / 2
  have reduceN (a : ℕ) (ad : a < d) : W a = W (a % n) := by
    by_cases a0 : a = 0
    · simp [a0]
    have split := Nat.mod_add_div a n
    by_cases r0 : a % n = 0
    · have la : 1 ≤ a / n := by
        by_contra h
        have q0 : a / n = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h)
        rw [r0, q0, mul_zero, zero_add] at split
        exact a0 split.symm
      have sum : n + (a / n - 1) * n = a := by
        rw [r0, zero_add, Nat.mul_comm n (a / n)] at split
        have big := Nat.mul_le_mul_right n la
        rw [Nat.one_mul] at big
        rw [Nat.sub_mul, Nat.one_mul]
        omega
      have e := step n (a / n - 1) hn (by rwa [sum])
      rw [sum, wn] at e
      rwa [r0, zero]
    · have e := step (a % n) (a / n) (by omega) (by rwa [Nat.mul_comm, split])
      rwa [Nat.mul_comm, split] at e
  have pd : ∀ b, W (b + d) = W b := least ▸ listPeriod_periodic W
  have reduceD (b : ℕ) : W b = W (b % d) := by
    have e := periodic_mul pd (b / d) (b % d)
    rwa [Nat.mul_comm, Nat.mod_add_div] at e
  have per (b : ℕ) : W (b + n) = W b := by
    have e1 := reduceN (b % d) (Nat.mod_lt _ (by omega))
    have e2 := reduceN ((b + n) % d) (Nat.mod_lt _ (by omega))
    rw [Nat.mod_mod_of_dvd _ ⟨k, eq⟩] at e1 e2
    rw [reduceD (b + n), reduceD b, e2, e1, Nat.add_mod_right]
  have dv := listPeriod_dvd W per
  rw [least] at dv
  exact (Nat.not_dvd_of_pos_of_lt hn (by omega)) dv

/-- The two false orientation branches are removed on the selected tiny
endpoint, using the exact flat-gauge contact and measured private base.
A surviving endpoint must have a direct chart and `n ∤ d`. -/
theorem final_tiny_endpoint_direct_or_zero {F G : Diagram} {N p n d : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (pitch : PitchStatement) (fixed : FixedInnerMarkStatement) (faithful : FaithfulCompositionStatement)
    (oriented : OrientedBelow N)
    (pN : p ∣ N) (hdp : d ∣ p) (hd : 0 < d) (h2 : 2 * d ≤ p) (wide : 4 * p ≤ N)
    (hn : 0 < n) (hnd : n < d)
    (low : ∀ i < d, uA h.left i = uA h.right i) (ne : uA h.left d ≠ uA h.right d)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ n + 1 → coeff t φ = 0)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (vY : ∀ a b, a + b < N → substXY φ (ent h.turn.xM) a b = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList (substXY φ (ent h.turn.xM)) N 0 b)
    (hzero : F₀ 0 = 0) :
    let X := substXY φ (ent h.xM)
    let W := fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀
    MinWeight (carrierList X N) W n p → listPeriod (W 0) = d →
    (∀ j, 0 < j → j + n < d → W 0 (j + n) = W 0 j) →
    carrierList X N n (N - d) = 0 ∨
      ∃ (P Zs : Diagram) (C : CapData F G P Zs N d 0),
        let R := uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹
        (∀ j, 0 < j → j < n → coeff j R = 0) ∧ coeff n R ≠ 0 ∧
        carrierList X N n (N - d) = ent h.xM d (N - d) * coeff n R ∧
        ¬ IsTranslate (rotate P) (rotate Zs) ∧ ¬ n ∣ d ∧
        ∃ f, 2 ≤ f ∧ f ≤ d / 2 ∧ f ∣ n ∧ CommonTemplate f P (rotate Zs) ∧
          LagLt C.left C.right f := by
  dsimp only
  intro minimum least interior
  by_cases zero : carrierList (substXY φ (ent h.xM)) N n (N - d) = 0
  · exact Or.inl zero
  refine Or.inr ?_
  let W := fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀
  have w0 : W 0 0 = 0 := by simp [W, fittedCompletion, hzero]
  obtain ⟨P, Zs, C, early, top, half, amp, _⟩ :=
    final_tiny_attached_endpoint h pN hdp hd h2 wide hn hnd low ne φ0 φ1 flat strict minimum least zero
  obtain ⟨below, read⟩ := tiny_leading_from_subst h F₀ hnd h2 wide φ0 φ1 vY base
  obtain ⟨i, i0, in', wi⟩ := final_tiny_prefix_live hn hnd least w0 interior
  have live : ent C.pair.turn.xM i (N - i) ≠ 0 := by
    rw [read i i0 (by omega)]
    exact neg_ne_zero.mpr wi
  have odd (j : ℕ) (jd : j ≤ d) : W 0 j = -W 0 (d - j) := by
    have per : ∀ b, W 0 (b + d) = W 0 b := least ▸ listPeriod_periodic (W 0)
    by_cases e : j = 0 ∨ j = d
    · rcases e with a | a <;> subst j
      · rw [Nat.sub_zero, ← zero_add d, per, w0, neg_zero]
      · rw [Nat.sub_self, ← zero_add d, per, w0, neg_zero]
    · let T := capPair C
      have const : ∀ k < 1, coeff k (wS C.left) = coeff k (wS C.pair.left) := by
        intro k hk
        rw [show k = 0 by omega, coeff_wS, coeff_wS]
        simp [pairedW, uA_zero]
      have a := final_large_lag_opposite_entry C (s := 1) (i := j) (v := j)
        (by omega) jd (by omega) below const
      have a' := final_large_lag_opposite_entry C (s := 1) (i := d - j) (v := d - j)
        (by omega) (by omega) (by omega) below const
      have jrev : d - (d - j) = j := by omega
      have skew := T.ent_skew j (d - j)
      rw [read j (by omega) (by omega)] at a
      rw [read (d - j) (by omega) (by omega), jrev] at a'
      change ent (capPair C).xM j (d - j) = -ent (capPair C).xM (d - j) j at skew
      rw [a, a', neg_neg] at skew
      linear_combination -skew
  have no := final_tiny_interior_nondivisibility hn half least w0 odd interior
  obtain ⟨nt, direct⟩ := final_tiny_attached_direct_contact C pitch fixed faithful oriented hn hnd
    i0 in' early top below live
  exact ⟨P, Zs, C, early, top, amp, nt, no, direct⟩

/-- The remaining comparison lies on a finite, genuinely fitted ambient
diagonal seam. Before the cap end and through the actual post interval,
both sites are strictly private in the original `p`-window. If they all
agreed then the already paid interior `n`-step would force `d ∣ n`. -/
theorem final_tiny_physical_seam_defect {F G : Diagram} {N d n : ℕ} (h : Coequal F G N)
    {B : ℕ → HField} (hn : 0 < n) (hnd : n < d)
    (least : listPeriod B = d)
    (interior : ∀ j, 0 < j → j + n < d → B (j + n) = B j)
    (read : ∀ b, 0 < b → b ≤ d + n → ent h.turn.xM b (N - b) = -B b) :
    ∃ i ≤ n, ent h.turn.xM (d + i) (N - (d + i)) ≠
      ent h.turn.xM (d - n + i) (N - (d - n + i)) := by
  by_contra ne
  push Not at ne
  have perD : ∀ b, B (b + d) = B b := least ▸ listPeriod_periodic B
  have seam (i : ℕ) (il : i ≤ n) : B (d + i) = B (d - n + i) := by
    have e := ne i il
    rwa [read _ (by omega) (by omega), read _ (by omega) (by omega), neg_inj] at e
  have first : B n = B 0 := by
    have e := seam n le_rfl
    rw [add_comm d n, perD, Nat.sub_add_cancel hnd.le, ← zero_add d, perD] at e
    exact e
  have within (j : ℕ) (jd : j < d) : B (j + n) = B j := by
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · simpa only [zero_add] using first
    by_cases fit : j + n < d
    · exact interior j j0 fit
    let i := j - (d - n)
    have e := seam i (by dsimp [i]; omega)
    rwa [show d + i = j + n by dsimp [i]; omega, show d - n + i = j by dsimp [i]; omega] at e
  have per (b : ℕ) : B (b + n) = B b := by
    have l := periodic_mul perD (b / d) (b % d)
    have r := periodic_mul perD (b / d) (b % d + n)
    rw [Nat.mul_comm, Nat.mod_add_div] at l
    rw [show b % d + n + b / d * d = b % d + d * (b / d) + n by ac_rfl,
      Nat.mod_add_div] at r
    rw [r, l, within (b % d) (Nat.mod_lt _ (by omega))]
  have dv := listPeriod_dvd B per
  rw [least] at dv
  exact (Nat.not_dvd_of_pos_of_lt hn hnd) dv

/-- The direct aligned chart pays the non-pitch part of the tiny leading
seam. Therefore only its actual pitch-grid sites can carry a remaining
defect. In particular a pitch equal to the tiny cost is already excluded
when aligned by `final_tiny_interior_nondivisibility`. -/
theorem final_tiny_aligned_seam_off_pitch {F G P Zs : Diagram} {N d n f : ℕ}
    (C : CapData F G P Zs N d 0) (pitch : PitchStatement) {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (mark : χ'.ω = χ.ω)
    (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs)) (hf : χ.period = f)
    (outer : span χ'.D = span χ.D) (aligned : span χ.D * f = d) (fn : f ∣ n) (hnd : n < d)
    {B : ℕ → HField} (least : listPeriod B = d)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (read : ∀ b, 0 < b → b ≤ d + n → ent C.pair.turn.xM b (N - b) = -B b) :
    ∀ i ≤ n, ¬ f ∣ i → ent C.pair.turn.xM (d + i) (N - (d + i)) =
      ent C.pair.turn.xM (d - n + i) (N - (d - n + i)) := by
  have perD : ∀ b, B (b + d) = B b := least ▸ listPeriod_periodic B
  have const : ∀ j < 1, coeff j (wS C.left) = coeff j (wS C.pair.left) := by
    intro j j1
    rw [show j = 0 by omega, coeff_wS, coeff_wS]
    simp [pairedW, uA_zero]
  have fd : f ∣ d := aligned ▸ dvd_mul_left f (span χ.D)
  obtain ⟨k, eq⟩ := Nat.dvd_sub fd fn
  intro i il off
  have in' : i < n := lt_of_le_of_ne il (fun e => off (e.symm ▸ fn))
  have i0 : 0 < i := by by_contra h; exact off (show f ∣ i by rw [show i = 0 by omega]; exact dvd_zero _)
  have drift (j : ℕ) (jd : i + j * f < d) : B (i + j * f) = B i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc] at jd ⊢
      have no : ¬ f ∣ (i + j * f) + 0 := by
        rw [add_zero]
        exact fun h => off ((Nat.dvd_add_left (dvd_mul_left f j)).mp h)
      have t := final_large_lag_neutral_contact C pitch hχ hχ' mark chP chZ hf outer
        (b := i + j * f) (v := 0) (by omega) (by decide : 0 < 1)
        (by omega) (by omega) no below const
      rw [add_zero, add_zero, read _ (by omega) (by omega), read _ (by omega) (by omega), neg_inj] at t
      exact t.trans (ih (by omega))
  have e := drift k (by rw [Nat.mul_comm, ← eq]; omega)
  rw [Nat.mul_comm, ← eq, add_comm] at e
  rw [read _ (by omega) (by omega), read _ (by omega) (by omega), add_comm d i, perD, e]

set_option maxHeartbeats 500000 in
/-- Already paid moved rows suffice for a true post-head geometry even
when the transverse entry at cost `n` is still nonzero. The first item
containing offset `n` is continued through its own end. This compares
the actual post words with their initial reading; it does not compare
the cap's terminal strip with that post item. -/
theorem final_tiny_moved_rows_post_head {F G P Zs : Diagram} {N p n d c : ℕ}
    (C : CapData F G P Zs N d 0) {φ : PowerSeries HField}
    (hd : 0 < d) (hn : 0 < n) (hnd : n < d) (dp : d < p)
    (low : ∀ i < d, uA C.pair.left i = uA C.pair.right i)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (leading : ∀ a, a ≤ N → substXY φ (ent C.pair.xM) a (N - a) ≠ 0 → d ∣ a)
    (moved : ∀ j, 0 < j → j ≤ n →
      (∀ a ≤ N, ent C.pair.xM (d + j) a = 0) ∧
      ∀ a ≤ N, substXY φ (ent C.pair.xM) (d + j) a = 0)
    (fit : n ≤ c) (init : IsCut F c) :
    ∃ e, n ≤ e ∧ e ≤ c ∧ IsCut F e ∧ IsCut F (d + e) ∧
      ∀ j, 0 < j → j ≤ e →
        (wordX F (d + j) = wordX F j ∧ wordY F (d + j) = wordY F j) ∧
        (wordX G (d + j) = wordX F j ∧ wordY G (d + j) = wordY F j) := by
  classical
  let h := C.pair
  have dN : d ≤ N := by have := C.room; omega
  obtain ⟨pivot, last⟩ := small_regular_pivot h hd dN dp low C.lag φ0 φ1 strict
  have vis (i a : ℕ) (hi : d < i) (il : i ≤ d + n) (_ia : i ≤ a) (aN : a ≤ N) :
      substXY φ (ent h.xM) i (N - a) = 0 := by
    have e := (moved (i - d) (by omega) (by omega)).2 (N - a) (by omega)
    rwa [show d + (i - d) = i by omega] at e
  have far (y : ℕ) (hy : d < y) (yn : y ≤ d + n) (yN : y + d ≤ N) :
      substXY φ (ent h.xM) (y + d) (N - (y + d)) = 0 := by
    by_contra e
    have dy : d ∣ y + d := leading (y + d) yN e
    have div : d ∣ y := (Nat.dvd_add_left (dvd_refl d)).mp dy
    have gap := Nat.le_of_dvd (show 0 < y - d by omega) (Nat.dvd_sub div (dvd_refl d))
    omega
  obtain ⟨m, A, hA, hm, hmF, _, sp, mask, agree, _, rd, _, eq⟩ :=
    LagMarker.lag_polynomial_union h (J₀ := 0) (δ := n) hd hd hnd low C.lag φ0 φ1
      (by simpa using vis) (by simpa using pivot) (by simpa using last) (by simpa using far)
  have md : d + n ≤ m := by simpa using hm
  have mN : m < N := h.span_left ▸ hmF.1
  have rd0 : coeff d (uS h.right * (uS h.left)⁻¹) ≠ 0 := by
    rw [rd]
    exact sub_ne_zero.mpr C.lag.symm
  have same : Agree n (uS hA) (uS h.left) := by
    have quot : Agree n (uS hA * (uS h.left)⁻¹) 1 := by
      intro j jn
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · simp [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, constantCoeff_uS_one]
      have dz := (h.row_eq_zero_iff (i := d + j) (by omega) (by omega)).mp (moved j j0 jn).1
      have z := zlog_sub h hd low (d + j) (by omega)
      rw [dz, sub_self, eq_comm] at z
      have az := (mul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr (by omega))
      rw [(eq j jn).1] at az
      rw [PowerSeries.coeff_one, ite_eq_right j0.ne']
      exact (mul_eq_zero.mp az).resolve_left rd0
    have x := quot.mul (fun _ _ => rfl : Agree n (uS h.left) (uS h.left))
    rwa [mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS h.left), mul_one, one_mul] at x
  let P := fun j => heightB F j = 1
  let q := Nat.findGreatest P (n - 1)
  have ql : q ≤ n - 1 := Nat.findGreatest_le _
  have qh : P q := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) (heightB_zero F)
  have cut : IsCut F q := ⟨by have := init.1; omega, qh⟩
  obtain ⟨r, rF, rA, words⟩ := LagMarker.item_of_inputs h.left hA
    (fun k hk => by simpa only [SkewExistenceAyb.coeff_uS] using (same k hk).symm)
    (by rw [h.span_left]; omega) (by omega) (show 1 ≤ q + 1 by omega) (by omega) (by simpa using cut)
  have rm : r ≤ m - d := by have := rA.1.1; omega
  have nr : n ≤ r := by
    by_contra e
    have le := Nat.le_findGreatest (P := P) (n := n - 1) (m := r) (by omega) rF.1.2
    have := rF.le
    omega
  have rc : r ≤ c := by
    by_contra miss
    rcases rF.2 with one | item
    · omega
    · have above := item.above c (by omega) (by omega)
      have hh := init.2
      change wordHeight (wordX F) (wordY F) c = 1 at hh
      omega
  have shift (j : ℕ) (j0 : 0 < j) (jr : j ≤ r) :
      (wordX F (d + j) = wordX F j ∧ wordY F (d + j) = wordY F j) ∧
        (wordX G (d + j) = wordX F j ∧ wordY G (d + j) = wordY F j) := by
    have g := agree (d + j) (by omega) (by omega)
    have w := mask j (jr.trans rm)
    rw [g.1, g.2, min_self, max_self, (words j jr).1, (words j jr).2] at w
    exact ⟨⟨w.1.symm, w.2.symm⟩, ⟨g.1.trans w.1.symm, g.2.trans w.2.symm⟩⟩
  have firstCut : IsCut F d := ⟨by rw [h.span_left]; omega, by simpa using C.capF.cut_after⟩
  have hh (k : ℕ) (kr : k ≤ r) : heightB F (d + k) = heightB F k := by
    induction k with
    | zero => simpa only [add_zero, heightB_zero] using firstCut.2
    | succ k ih =>
      obtain ⟨x, y⟩ := (shift (k + 1) (by omega) kr).1
      rw [← Nat.add_assoc d k 1, heightB_succ, heightB_succ, ih (by omega), Nat.add_assoc, x, y]
  refine ⟨r, nr, rc, rF.1, ⟨by rw [h.span_left]; omega, ?_⟩, shift⟩
  rw [hh _ le_rfl]
  exact rF.1.2

/-- Even the direct branch requires a genuinely asymmetric mark. If
turning the mark only translates it, turning the second actual chart
makes a same-mark chart for the opposite cap. Its short opposite lag
would then be divisible by the same pitch. -/
theorem final_tiny_direct_chart_mark_not_turn {F G P Zs : Diagram} {N d f : ℕ}
    (C : CapData F G P Zs N d 0) (pitch : PitchStatement) (fixed : FixedInnerMarkStatement)
    (faithful : FaithfulCompositionStatement) {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (mark : χ'.ω = χ.ω)
    (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs)) (hf : χ.period = f)
    (short : LagLt C.left C.right f) : ¬ χ.ω.EquivTranslate χ.ω.rotate := by
  classical
  rintro ⟨v, hv⟩
  let T : Coequal P Zs d := capPair C
  let ψ : Chart := ⟨rotate χ'.D, χ.ω⟩
  have turn : χ'.rotate.IsChartOf Zs := by
    simpa only [rotate_rotate] using TwoRoots.chart_rotate hχ' chZ
  have hψ : ψ.IsProperLegal :=
    ⟨isConnectedSkew_rotate hχ'.1, hχ'.rotate.2.1, hχ.2.2.1, hχ.2.2.2⟩
  have real : ψ.IsChartOf Zs := by
    obtain ⟨t, ht⟩ := turn
    change Zs = translate t (χ'.ω.rotate.compose (rotate χ'.D)) at ht
    refine ⟨t + v, ?_⟩
    change Zs = translate (t + v) (χ.ω.compose (rotate χ'.D))
    have h : χ.ω.rotate = χ.ω.translate v := hv
    rw [ht, mark, h, MarkedInner.compose_translate, translate_translate]
  have template := commonTemplate_of_charts pitch hχ hψ rfl chP real hf T.left T.right T.schur.symm
  obtain ⟨sp, j2, f2, _⟩ := chart_numbers hχ chP hf
  rw [T.span_left] at sp
  have fbound : f ≤ d / 2 := by
    have := Nat.mul_le_mul_right f j2
    omega
  let t := Nat.find short
  obtain ⟨tf, neq⟩ := Nat.find_spec short
  change t < f at tf
  change uA C.right t ≠ uA C.left t at neq
  have t0 : 0 < t := by
    by_contra e
    have tz : t = 0 := by omega
    exact neq (by rw [tz, uA_zero, uA_zero])
  have td : t < d := by omega
  have prv (j : ℕ) (jt : j < t) : uA T.left j = uA T.right j := by
    by_contra ne
    exact Nat.find_min short jt ⟨jt.trans tf, Ne.symm ne⟩
  have top : coeff t (uS T.right * (uS T.left)⁻¹) ≠ 0 := by
    rw [(final_cap_quotient_of_input_lag T.left T.right t0 prv).2]
    exact sub_ne_zero.mpr neq
  have ft := final_cap_direct_pitch_divides pitch fixed faithful T.left T.right T.span_left T.schur
    td f2 fbound template top
  exact (Nat.not_dvd_of_pos_of_lt t0 tf) ft

/-- The legal horizontal row mark is taken to a translate of itself.
Thus it cannot be the mark of the surviving direct tiny template. -/
theorem final_tiny_row_mark_turn_translate (R : RowShift) :
    (rowMark R).EquivTranslate (rowMark R).rotate := by
  let v : ℤ × ℤ := (0, 1 - (R.q + R.w))
  refine ⟨v, ?_⟩
  have row (j : ℤ) : rotate (rowCells j (R.q + R.w)) =
      translate v (rowCells 0 (R.q + R.w - j)) := by
    ext ⟨a, b⟩
    rw [mem_rotate, mem_translate]
    change (-a, -b) ∈ rowCells j (R.q + R.w) ↔
      (a - 0, b - (1 - (R.q + R.w))) ∈ rowCells 0 (R.q + R.w - j)
    rw [mem_rowCells, mem_rowCells]
    omega
  have E : rotate (rowMark R).E = translate v (rowMark R).E := by
    simpa [rowMark] using row 0
  have W : rotate (rowMark R).upper = translate v (rowMark R).W := by
    rw [rowMark_upper]
    simpa [rowMark] using row R.q
  change MarkedInner.mk (rotate (rowMark R).E) (rotate (rowMark R).upper) (rowMark R).v
    ((rowMark R).case.rotate) =
    MarkedInner.mk (translate v (rowMark R).E) (translate v (rowMark R).W)
      (rowMark R).v (rowMark R).case
  rw [E, W]
  rfl

end SkewExistenceAyb.CyclicPass
