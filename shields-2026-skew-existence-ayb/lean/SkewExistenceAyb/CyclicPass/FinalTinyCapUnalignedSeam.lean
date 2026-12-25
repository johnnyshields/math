/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalTinyCapGridSeam
import SkewExistenceAyb.CutDomains.DiagonalStrip

/-! The grade-zero tiny seam at positive terminal width. The fitted
reflection is centered at the true width `c`, not at phase zero. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Induction.CapRead SkewExistenceAyb.Layers
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Grids SkewExistenceAyb.LastColumn
open PowerSeries (coeff)

/-- The same attached tiny cap with a direct positive-width chart and its
actual earlier grade-zero reads. The measured least leading period is the
cap span, and both endpoints in the seam read are ambient private sites. -/
structure TinyUnalignedSeam {F G P Zs : Diagram} {N d : ℕ} (C : CapData F G P Zs N d 0)
    (χ χ' : Chart) (B : ℕ → HField) (n f : ℕ) : Prop where
  legalLeft : χ.IsProperLegal
  legalRight : χ'.IsProperLegal
  sameInner : χ'.ω = χ.ω
  leftChart : χ.IsChartOf P
  rightChart : χ'.IsChartOf (rotate Zs)
  pitch : χ.period = f
  outerSpan : span χ'.D = span χ.D
  widthPos : 0 < χ.ω.width
  pitchCost : f ∣ n
  costPos : 0 < n
  half : 2 * n < d
  leadingPeriod : listPeriod B = d
  zero : B 0 = 0
  below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0
  read : ∀ b, 0 < b → b ≤ d + n → ent C.pair.turn.xM b (N - b) = -B b

/-- A raw grade-zero diagonal read in the actual ambient opposed pair. -/
noncomputable def tinyDiag {F G P Zs : Diagram} {N d : ℕ}
    (C : CapData F G P Zs N d 0) (b : ℕ) : HField := ent C.pair.turn.xM b (N - b)

private theorem unaligned_numbers {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) :
    let c := χ.ω.width
    let J := span χ.D
    d = J * f + c ∧ 2 ≤ f ∧ 2 ≤ J ∧ c < f ∧ n < J * f := by
  obtain ⟨s, j2, f2, cf⟩ := chart_numbers data.legalLeft data.leftChart data.pitch
  rw [(cap_input C).1.span_left, Nat.add_zero] at s
  have jf := Nat.mul_le_mul_right f j2
  have := data.half
  exact ⟨s, f2, j2, cf, by omega⟩

private theorem tiny_const {F G P Zs : Diagram} {N d : ℕ} (C : CapData F G P Zs N d 0) :
    ∀ j < 1, coeff j (wS C.left) = coeff j (wS C.pair.left) := by
  intro j j1
  rw [show j = 0 by omega, coeff_wS, coeff_wS]
  simp [pairedW, uA_zero]

private theorem tiny_width_odd {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) {b : ℕ} (b0 : 0 < b) (bd : b < d) :
    tinyDiag C b = -tinyDiag C (d - b) := by
  unfold tinyDiag
  rw [← final_large_lag_opposite_entry C (s := 1) bd bd.le (by omega) data.below (tiny_const C),
    ← final_large_lag_opposite_entry C (s := 1) (i := d - b) (v := d - b)
      (by omega) (by omega) (by omega) data.below (tiny_const C), Nat.sub_sub_self bd.le]
  exact (capPair C).ent_skew _ _

private theorem tiny_width_copy {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) {i : ℕ} (i0 : 0 < i) (in' : i ≤ n) :
    tinyDiag C (d + i) = tinyDiag C i := by
  have p : ∀ b, B (b + d) = B b := data.leadingPeriod ▸ listPeriod_periodic B
  unfold tinyDiag
  rw [data.read _ (by omega) (by omega), data.read i i0 (by omega), add_comm d i, p]

private theorem tiny_width_step {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    {b : ℕ} (b0 : 0 < b) (off : ¬ f ∣ b) (fit : b + f < span χ.D * f) :
    tinyDiag C (b + f) = tinyDiag C b := by
  obtain ⟨sp, _, _, _, _⟩ := unaligned_numbers data
  have e := final_large_lag_neutral_contact C pitch data.legalLeft data.legalRight data.sameInner
    data.leftChart data.rightChart data.pitch data.outerSpan (v := 0) b0 (by decide : 0 < 1)
    (by omega) (by omega) (by simpa using off) data.below (tiny_const C)
  simpa [tinyDiag] using e

private theorem tiny_width_run {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    {r : ℕ} (r0 : 0 < r) (off : ¬ f ∣ r) (k : ℕ) (fit : r + k * f < span χ.D * f) :
    tinyDiag C (r + k * f) = tinyDiag C r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc] at fit ⊢
    have no : ¬ f ∣ r + k * f := fun h => off ((Nat.dvd_add_left (dvd_mul_left f k)).mp h)
    rw [tiny_width_step data pitch (by omega) no fit, ih (by omega)]

private theorem tiny_width_grid {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    {j : ℕ} (j0 : 0 < j) (jJ : j ≤ span χ.D) :
    tinyDiag C (j * f) = -tinyDiag C χ.ω.width := by
  obtain ⟨sp, f2, _, cf, _⟩ := unaligned_numbers data
  have c0 := data.widthPos
  have jd := Nat.mul_le_mul_right f jJ
  have jump : 0 < j * f := Nat.mul_pos j0 (by omega)
  have reflected := tiny_width_odd data jump (by omega : j * f < d)
  have eq : d - j * f = χ.ω.width + (span χ.D - j) * f := by
    rw [Nat.sub_mul, sp]
    omega
  have last : (span χ.D - j + 1) * f ≤ span χ.D * f := Nat.mul_le_mul_right f (by omega)
  rw [Nat.add_mul, Nat.one_mul] at last
  rw [eq, tiny_width_run data pitch c0 (Nat.not_dvd_of_pos_of_lt c0 cf) _ (by omega)] at reflected
  exact reflected

/-- On the true pitch grid, the endpoints of the tiny seam have defect
`−Y[c]`, and every strict grid site has defect `−2Y[c]`.  The reason is
that reflection sends a positive grid output to the width phase, whose
true initial reference is `c`, not an artificial value at zero. -/
theorem final_tiny_unaligned_grid_seam_defect {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement) :
    (tinyDiag C d - tinyDiag C (d - n) = -tinyDiag C χ.ω.width) ∧
    (tinyDiag C (d + n) - tinyDiag C d = -tinyDiag C χ.ω.width) ∧
    ∀ i, 0 < i → i < n → f ∣ i →
      tinyDiag C (d + i) - tinyDiag C (d - n + i) = -2 * tinyDiag C χ.ω.width := by
  obtain ⟨sp, f2, _, _, nj⟩ := unaligned_numbers data
  have hn := data.costPos
  have nd : n < d := by have := data.half; omega
  have Ezero : tinyDiag C d = 0 := by
    have per : ∀ b, B (b + d) = B b := data.leadingPeriod ▸ listPeriod_periodic B
    have e := per 0
    rw [zero_add, data.zero] at e
    unfold tinyDiag
    rw [data.read _ (by omega) (by omega), e, neg_zero]
  have grid (x : ℕ) (x0 : 0 < x) (xn : x ≤ n) (fx : f ∣ x) :
      tinyDiag C x = -tinyDiag C χ.ω.width := by
    obtain ⟨j, ej⟩ := fx
    have j0 : 0 < j := by by_contra e; rw [show j = 0 by omega, mul_zero] at ej; omega
    have jJ : j ≤ span χ.D := by
      by_contra e
      have := Nat.mul_le_mul_right f (show span χ.D ≤ j by omega)
      rw [Nat.mul_comm j f, ← ej] at this
      omega
    rw [ej, Nat.mul_comm, tiny_width_grid data pitch j0 jJ]
  have En := grid n hn le_rfl data.pitchCost
  have reflected := tiny_width_odd data (b := d - n) (by omega) (by omega)
  rw [show d - (d - n) = n by omega, En, neg_neg] at reflected
  refine ⟨by rw [Ezero, reflected, zero_sub], ?_, ?_⟩
  · rw [tiny_width_copy data hn le_rfl, En, Ezero, sub_zero]
  · intro i i0 il fi
    rw [tiny_width_copy data i0 il.le, grid i i0 il.le fi]
    have dstep := tiny_width_odd data (b := d - n + i) (by omega) (by omega)
    rw [show d - (d - n + i) = n - i by omega,
      grid (n - i) (by omega) (Nat.sub_le _ _) (Nat.dvd_sub data.pitchCost fi), neg_neg] at dstep
    rw [dstep]
    ring

private abbrev tinyPort (A : Diagram) := SkewRestorationClock.Words.support (wordX A) (wordY A)

/-- At positive width, the two tests at the actual head end `c` are
vacant precisely at the corresponding ports. For the turned reading
its vacancy is tested on the *other label at phase zero* of the direct
chart. The actual initial and terminal exterior letters fix both signs. -/
theorem final_tiny_unaligned_head_port_tests {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement) :
    ∃ pY pX : Label × ℕ, pY ≠ pX ∧ pY.2 ≤ χ.ω.width ∧ pX.2 ≤ χ.ω.width ∧
      (wordX P χ.ω.width = 1 ↔ (Label.X, χ.ω.width) ≠ pY ∧ (Label.X, χ.ω.width) ≠ pX) ∧
      (wordX Zs χ.ω.width = 1 ↔ (Label.Y, 0) ≠ pY ∧ (Label.Y, 0) ≠ pX) := by
  classical
  let c := χ.ω.width
  let J := span χ.D
  let A : Coequal P (rotate Zs) d := (cap_input C).1
  obtain ⟨sp, f2, _, cf, _⟩ := unaligned_numbers data
  obtain ⟨w, pY, pX, _, _, _, _, wc, Fr, _, _⟩ := exists_frame pitch data.legalLeft data.leftChart data.pitch
  have eq : w = c := wc.symm
  subst w
  have J' : J = span χ'.D := data.outerSpan.symm
  obtain ⟨spP, hP, pp, fixedP⟩ := Fr.comp χ.D data.legalLeft.1 rfl
  obtain ⟨spZ, hZ, zp, fixedZ⟩ := Fr.comp χ'.D data.legalRight.1 data.outerSpan
  change d = J * f + c at sp
  change span (χ.ω.compose χ.D) = J * f + c at spP
  change span (χ.ω.compose χ'.D) = J * f + c at spZ
  have realZ : IsTranslate (χ.ω.compose χ'.D) (rotate Zs) := by
    rw [← data.sameInner]
    exact data.rightChart
  have p (l : Label) (b : ℕ) (bd : b ≤ d) :
      tinyPort P l b = tinyPort (χ.ω.compose χ.D) l b := by
    obtain ⟨x, y⟩ := words_of_isTranslate hP data.leftChart (show b ≤ span (χ.ω.compose χ.D) by omega)
    cases l <;> simp [tinyPort, SkewRestorationClock.Words.support, x, y]
  have t (l : Label) (b : ℕ) (bd : b ≤ d) :
      tinyPort (rotate Zs) l b = tinyPort (χ.ω.compose χ'.D) l b := by
    obtain ⟨x, y⟩ := words_of_isTranslate hZ realZ (show b ≤ span (χ.ω.compose χ'.D) by omega)
    cases l <;> simp [tinyPort, SkewRestorationClock.Words.support, x, y]
  have head (l : Label) (k : ℕ) (kc : k ≤ c) :
      tinyPort P l k = tinyPort (rotate Zs) l (J * f + k) +
        if (l, k) = pY ∨ (l, k) = pX then 1 else 0 := by
    rw [p l k (by omega), t l _ (by omega)]
    have a := pp 0 (Nat.zero_le _)
    have b := zp J le_rfl
    by_cases hy : (l, k) = pY
    · rw [ite_eq_left (Or.inl hy)]
      subst pY
      have e : tinyPort (χ.ω.compose χ.D) l k = 1 := by
        simpa only [Nat.zero_mul, zero_add] using a.1.trans (wordY_zero χ.D)
      have e' : tinyPort (χ.ω.compose χ'.D) l (J * f + k) = 0 :=
        b.1.trans (by change wordY χ'.D J = 0; rw [J', wordY_span data.legalRight.1])
      rw [e, e', zero_add]
    · by_cases hx : (l, k) = pX
      · rw [ite_eq_left (Or.inr hx)]
        subst pX
        have e : tinyPort (χ.ω.compose χ.D) l k = 1 := by
          simpa only [Nat.zero_mul, zero_add, SkewRestorationClock.Words.support, wordX_zero, sub_zero] using a.2
        have e' : tinyPort (χ.ω.compose χ'.D) l (J * f + k) = 0 :=
          b.2.trans (by change 1 - wordX χ'.D J = 0; rw [J', wordX_span data.legalRight.1, sub_self])
        rw [e, e', zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨hy,hx⟩), add_zero]
        have kf : k < f := by omega
        have kmod : (J * f + k) % f = k := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt kf]
        have le : k ≤ span χ.D * f + χ.ω.width := by change k ≤ J * f + c; omega
        have le' : J * f + k ≤ span χ.D * f + χ.ω.width := by change J * f + k ≤ J * f + c; omega
        exact (fixedP l k kf hy hx k le (Nat.mod_eq_of_lt kf)).1.trans
          (fixedZ l k kf hy hx _ le' kmod).1.symm
  refine ⟨pY, pX, Fr.ne, Fr.leY, Fr.leX, ?_, ?_⟩
  · have e := head .X c le_rfl
    change 1 - wordX P c = 1 - wordX (rotate Zs) (J * f + c) + _ at e
    rw [← sp, ← A.span_right, wordX_span A.right, sub_self, zero_add] at e
    by_cases port : (Label.X, c) = pY ∨ (Label.X, c) = pX
    · rw [ite_eq_left port] at e
      have no : wordX P c ≠ 1 := by omega
      rw [← not_or]
      exact ⟨fun a => (no a).elim, fun a => (a port).elim⟩
    · rw [ite_eq_right port] at e
      have yes : wordX P c = 1 := by omega
      change _ ↔ _
      rw [← not_or]
      exact ⟨fun _ => port, fun _ => yes⟩
  · have e := head .Y 0 (Nat.zero_le _)
    change wordY P 0 = wordY (rotate Zs) (J * f + 0) + _ at e
    rw [wordY_zero, add_zero] at e
    have zx := wordX_rotate A.right (show c ≤ span (rotate Zs) by rw [A.span_right]; omega)
    rw [rotate_rotate, A.span_right, show d - c = J * f by omega] at zx
    rw [← zx] at e
    by_cases port : (Label.Y, 0) = pY ∨ (Label.Y, 0) = pX
    · rw [ite_eq_left port] at e
      have no : wordX Zs c ≠ 1 := by omega
      rw [← not_or]
      exact ⟨fun a => (no a).elim, fun a => (a port).elim⟩
    · rw [ite_eq_right port] at e
      have yes : wordX Zs c = 1 := by omega
      change _ ↔ _
      rw [← not_or]
      exact ⟨fun _ => port, fun _ => yes⟩

private theorem tiny_head_cut {A : Diagram} {χ : Chart} {f : ℕ}
    (legal : χ.IsProperLegal) (real : χ.IsChartOf A) (pitch : χ.period = f) :
    IsCut A χ.ω.width := by
  obtain ⟨s, _, f2, _⟩ := chart_numbers legal real pitch
  have Jf := Nat.mul_pos (SkewRestorationClock.Words.span_pos legal.1) (show 0 < f by omega)
  refine ⟨by omega, ?_⟩
  obtain ⟨v, hv⟩ := real
  change A = translate v (χ.ω.compose χ.D) at hv
  have h := legal.2.2.2.isConnectedSkew_compose legal.1
  have sc := span_compose_nat legal.2.2.2 pitch legal.1
  rw [hv, heightB_translate h v (by omega)]
  simpa only [Nat.zero_mul, zero_add, heightB_zero] using
    heightB_compose_head legal.2.2.2 pitch f2 legal.1 (j := 0)
      (SkewRestorationClock.Words.span_pos legal.1)

private noncomputable def tinyHeadWeight {A : Diagram} {d : ℕ}
    (hA : IsConnectedSkew A) (hD : span A = d) (c : ℕ) : HField :=
  ∑ j ∈ range (c + 1), coeff (c - j) (uS hA)⁻¹ * ent (lM hA hD) j c

private theorem tinyHeadWeight_no_test {A : Diagram} {d c : ℕ}
    (hA : IsConnectedSkew A) (hD : span A = d) (cd : c < d)
    (no : wordX A c ≠ 1) : tinyHeadWeight hA hD c = 0 := by
  refine sum_eq_zero fun j hj => ?_
  have jlt := mem_range.mp hj
  have absent : c ∉ boundaryX A := by simp [boundaryX, no]
  rw [ent_of_lt _ (by omega) (by omega),
    (isProperInv_lM hA hD).col_eq_zero (fun e => absent e.1), mul_zero]

/-- The width phase is an actual cut on both cap headings. Its defect
is the difference of the two normalized last-test tapes. Removing both
last tests kills the *whole* positive grid seam, including its endpoints. -/
theorem final_tiny_unaligned_width_phase_read {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) :
    let c := χ.ω.width
    let T := capPair C
    tinyDiag C c = tinyHeadWeight T.left T.span_left c - tinyHeadWeight T.right T.span_right c ∧
      (wordX P c ≠ 1 → wordX Zs c ≠ 1 → tinyDiag C c = 0) := by
  dsimp only
  let c := χ.ω.width
  let T : Coequal P Zs d := capPair C
  let ψ := χ'.rotate
  obtain ⟨sp, _, j2, cf, _⟩ := unaligned_numbers data
  have jf := Nat.mul_le_mul_right f j2
  have cd : c < d := by omega
  have ψreal : ψ.IsChartOf Zs := by
    simpa only [rotate_rotate] using TwoRoots.chart_rotate data.legalRight data.rightChart
  have ψf : ψ.period = f := by
    change χ'.ω.rotate.period = (f : ℤ)
    rw [MarkedInner.period_rotate, data.sameInner]
    exact data.pitch
  have ψc : ψ.ω.width = c := by
    change χ'.ω.rotate.width = χ.ω.width
    rw [MarkedInner.width_rotate, data.sameInner]
  have cutP := tiny_head_cut data.legalLeft data.leftChart data.pitch
  have cutZ := tiny_head_cut data.legalRight.rotate ψreal ψf
  rw [ψc] at cutZ
  have e : tinyDiag C c = tinyHeadWeight T.left T.span_left c - tinyHeadWeight T.right T.span_right c := by
    unfold tinyDiag
    rw [← final_large_lag_opposite_entry C (s := 1) cd cd.le (by omega) data.below (tiny_const C),
      SkewExistenceAyb.Layers.ent_xM T cd.le (by omega),
      CutDomains.cM_diag_cut T.left T.span_left cutP, CutDomains.cM_diag_cut T.right T.span_right cutZ,
      neg_sub_neg]
    rfl
  refine ⟨e, fun p z => ?_⟩
  rw [e, tinyHeadWeight_no_test T.left T.span_left cd p, tinyHeadWeight_no_test T.right T.span_right cd z,
    sub_self]

/-- In the genuine no-head-test configuration the unaligned pitch-grid
part is completely paid at grade zero. The non-grid phase comparison
is not claimed here. -/
theorem final_tiny_unaligned_grid_seam_without_head_tests {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (noP : wordX P χ.ω.width ≠ 1) (noZ : wordX Zs χ.ω.width ≠ 1) :
    ∀ i ≤ n, f ∣ i → tinyDiag C (d + i) = tinyDiag C (d - n + i) := by
  have z := (final_tiny_unaligned_width_phase_read data).2 noP noZ
  obtain ⟨a, b, inner⟩ := final_tiny_unaligned_grid_seam_defect data pitch
  intro i il fi
  apply sub_eq_zero.mp
  by_cases i0 : i = 0
  · subst i
    simpa [z] using a
  by_cases eq : i = n
  · subst i
    have nd : n ≤ d := by have := data.half; omega
    simpa [Nat.sub_add_cancel nd, z] using b
  · rw [inner i (by omega) (by omega) fi, z, mul_zero]

/-- Reflection in the true width, using `f` instead of the unfitted phase
zero. In particular the width phase and the pitch phase are exchanged. -/
def tinyWidthMirror (c f a : ℕ) : ℕ := if a < c then c - a else f + c - a

/-- Oddness at the width-shifted phase comes from the genuine same-cap
reflected entries. One true neutral step before reflecting keeps the
reflected point out of the terminal head. -/
theorem final_tiny_unaligned_width_phase_reflection {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    {r : ℕ} (r0 : 0 < r) (rf : r ≤ f) :
    tinyDiag C r = -tinyDiag C (tinyWidthMirror χ.ω.width f r) := by
  let c := χ.ω.width
  let J := span χ.D
  obtain ⟨sp, f2, j2, cf, _⟩ := unaligned_numbers data
  change d = J * f + c at sp
  change c < f at cf
  have jf : 2 * f ≤ J * f := Nat.mul_le_mul_right f j2
  have g := tiny_width_grid data pitch (j := 1) (by decide) (by omega)
  rw [Nat.one_mul] at g
  by_cases eqf : r = f
  · subst r
    rwa [tinyWidthMirror, ite_eq_right (not_lt.mpr cf.le), Nat.add_sub_cancel_left]
  by_cases eqc : r = c
  · rw [eqc, tinyWidthMirror, ite_eq_right (lt_irrefl _), Nat.add_sub_cancel]
    rw [g, neg_neg]
  have bfit : r + f < J * f := by omega
  have hop := tiny_width_step data pitch r0 (Nat.not_dvd_of_pos_of_lt r0 (by omega)) bfit
  have reflected := tiny_width_odd data (b := r + f) (by omega) (by omega)
  rw [hop] at reflected
  have rfit : d - (r + f) < J * f := by omega
  by_cases rc : r < c
  · have eq : d - (r + f) = c - r + (J - 1) * f := by
      rw [Nat.sub_mul, Nat.one_mul, sp]
      omega
    have shift := tiny_width_run data pitch (r := c - r) (by omega)
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (J - 1) (by rwa [← eq])
    rw [tinyWidthMirror, ite_eq_left rc]
    rwa [eq, shift] at reflected
  · have eq : d - (r + f) = f + c - r + (J - 2) * f := by
      rw [Nat.sub_mul, sp]
      omega
    have shift := tiny_width_run data pitch (r := f + c - r) (by omega)
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (J - 2) (by rwa [← eq])
    rw [tinyWidthMirror, ite_eq_right rc]
    rwa [eq, shift] at reflected

private theorem tiny_width_reduce_residue {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    {i : ℕ} (il : i ≤ n) (off : ¬ f ∣ i) : tinyDiag C i = tinyDiag C (i % f) := by
  obtain ⟨_, f2, _, _, room⟩ := unaligned_numbers data
  have r0 : 0 < i % f := by
    by_contra e
    exact off (Nat.dvd_of_mod_eq_zero (by omega))
  have rlt := Nat.mod_lt i (show 0 < f by omega)
  have r := tiny_width_run data pitch r0 (Nat.not_dvd_of_pos_of_lt r0 rlt) (i / f)
    (by rw [Nat.mul_comm, Nat.mod_add_div]; omega)
  rwa [Nat.mul_comm, Nat.mod_add_div] at r

/-- A strict non-grid seam compares the two real positive residues
`r` and `f-r`. The chart reflection instead pairs `r` with `c-r`
modulo `f`; replacing it by `f-r` would be an extra comparison. -/
theorem final_tiny_unaligned_strict_residue_defect {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    {i : ℕ} (i0 : 0 < i) (in' : i < n) (off : ¬ f ∣ i) :
    tinyDiag C (d + i) - tinyDiag C (d - n + i) =
      tinyDiag C (i % f) + tinyDiag C (f - i % f) := by
  obtain ⟨_, f2, _, _, _⟩ := unaligned_numbers data
  have nd : n < d := by have := data.half; omega
  have anti := tiny_width_odd data (b := d - n + i) (by omega) (by omega)
  rw [show d - (d - n + i) = n - i by omega] at anti
  have off' : ¬ f ∣ n - i := by
    intro h
    apply off
    simpa [show n - (n - i) = i by omega] using Nat.dvd_sub data.pitchCost h
  have m0 : 0 < i % f := Nat.pos_of_ne_zero fun e => off (Nat.dvd_of_mod_eq_zero e)
  have mf := Nat.mod_lt i (show 0 < f by omega)
  have m1 : (i + (f - i % f)) % f = 0 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show f - i % f < f by omega),
      show i % f + (f - i % f) = f by omega, Nat.mod_self]
  have e : i + (n - i) ≡ i + (f - i % f) [MOD f] := by
    change (i + (n - i)) % f = _
    rw [show i + (n - i) = n by omega, Nat.mod_eq_zero_of_dvd data.pitchCost, m1]
  have e' := Nat.ModEq.add_left_cancel' i e
  change (n - i) % f = (f - i % f) % f at e'
  rw [Nat.mod_eq_of_lt (show f - i % f < f by omega)] at e'
  rw [tiny_width_copy data i0 in'.le, anti, sub_neg_eq_add,
    tiny_width_reduce_residue data pitch in'.le off,
    tiny_width_reduce_residue data pitch (Nat.sub_le _ _) off', e']

/-- In the half-width case `f=4a,c=2a`, both quarter-pitch phases
reflect to themselves on genuinely fitting positions. Every seam entry
in either class is therefore paid, with no claim about the other phases. -/
theorem final_tiny_unaligned_quarter_pitch_seam {F G P Zs : Diagram} {N d n f a : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (a0 : 0 < a) (fa : f = 4 * a) (ca : χ.ω.width = 2 * a) {i : ℕ}
    (i0 : 0 < i) (in' : i < n) (loc : i % f = a ∨ i % f = 3 * a) :
    tinyDiag C (d + i) = tinyDiag C (d - n + i) := by
  have aodd := final_tiny_unaligned_width_phase_reflection data pitch a0 (by omega : a ≤ f)
  rw [tinyWidthMirror, ite_eq_left (by omega : a < χ.ω.width),
    show χ.ω.width - a = a by omega] at aodd
  have b := final_tiny_unaligned_width_phase_reflection data pitch (by omega : 0 < 3 * a)
    (by omega : 3 * a ≤ f)
  rw [tinyWidthMirror, ite_eq_right (by omega : ¬ 3 * a < χ.ω.width),
    show f + χ.ω.width - 3 * a = 3 * a by omega] at b
  have az : tinyDiag C a = 0 := by linear_combination aodd / 2
  have bz : tinyDiag C (3 * a) = 0 := by linear_combination b / 2
  have off : ¬ f ∣ i := by
    intro h
    have h0 := Nat.mod_eq_zero_of_dvd h
    rcases loc with e | e <;> omega
  apply sub_eq_zero.mp
  rw [final_tiny_unaligned_strict_residue_defect data pitch i0 in' off]
  rcases loc with eq | eq
  · rw [eq, show f - a = 3 * a by omega, az, bz, add_zero]
  · rw [eq, show f - 3 * a = a by omega, az, bz, add_zero]

/-- The actual grid classes are no longer candidates when both heads lack
their last tests. In the half-width case, the two paid quarter-pitch
classes are removed as well. -/
theorem final_tiny_unaligned_seam_remaining_without_head_tests {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (interior : ∀ j, 0 < j → j + n < d → B (j + n) = B j)
    (noP : wordX P χ.ω.width ≠ 1) (noZ : wordX Zs χ.ω.width ≠ 1) :
    ∃ i, 0 < i ∧ i < n ∧ ¬ f ∣ i ∧ tinyDiag C (d + i) ≠ tinyDiag C (d - n + i) ∧
      ∀ a, 0 < a → f = 4 * a → χ.ω.width = 2 * a → i % f ≠ a ∧ i % f ≠ 3 * a := by
  have hn := data.costPos
  have nd : n < d := by have := data.half; omega
  obtain ⟨i, il, defect⟩ := final_tiny_physical_seam_defect C.pair hn nd data.leadingPeriod
    interior data.read
  change tinyDiag C (d + i) ≠ tinyDiag C (d - n + i) at defect
  have off : ¬ f ∣ i := fun h =>
    defect (final_tiny_unaligned_grid_seam_without_head_tests data pitch noP noZ i il h)
  have i0 : 0 < i := Nat.pos_of_ne_zero fun e => off (e.symm ▸ dvd_zero f)
  have in' : i < n := lt_of_le_of_ne il fun e => off (e.symm ▸ data.pitchCost)
  refine ⟨i, i0, in', off, defect, ?_⟩
  intro a a0 fa ca
  have e := final_tiny_unaligned_quarter_pitch_seam data pitch a0 fa ca i0 in'
  exact ⟨fun h => defect (e (Or.inl h)), fun h => defect (e (Or.inr h))⟩

/-- For genuine pitches two and four at half width, the no-last-test
branch closes: the grid, the width class and (at pitch four) the two
quarter classes exhaust the physical seam. -/
theorem final_tiny_unaligned_half_width_small_pitch_exit {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (interior : ∀ j, 0 < j → j + n < d → B (j + n) = B j)
    (noP : wordX P χ.ω.width ≠ 1) (noZ : wordX Zs χ.ω.width ≠ 1)
    (halfWidth : f = 2 * χ.ω.width) (small : f = 2 ∨ f = 4) : False := by
  obtain ⟨i, i0, in', off, defect, quarter⟩ :=
    final_tiny_unaligned_seam_remaining_without_head_tests data pitch interior noP noZ
  obtain ⟨_, f2, _, _, _⟩ := unaligned_numbers data
  have m0 : 0 < i % f := Nat.pos_of_ne_zero fun e => off (Nat.dvd_of_mod_eq_zero e)
  have mf := Nat.mod_lt i (show 0 < f by omega)
  have rc : i % f = χ.ω.width := by
    rcases small with two | four
    · omega
    · have ⟨a, b⟩ := quarter 1 (by decide) four (by omega)
      omega
  have z := (final_tiny_unaligned_width_phase_read data).2 noP noZ
  apply defect
  apply sub_eq_zero.mp
  rw [final_tiny_unaligned_strict_residue_defect data pitch i0 in' off, rc,
    show f - χ.ω.width = χ.ω.width by omega, z, add_zero]

/-- The exact remaining inputs for the whole unaligned tiny seam are one
true width diagonal and a width translation within the first real pitch.
For a strict residue `r`, `tinyWidthMirror c f (f-r)` is the positive
representative of `r+c` on the pitch. All sites on the right are genuine
initial cap diagonals. -/
theorem final_tiny_unaligned_physical_seam_iff {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement) :
    (∀ i ≤ n, tinyDiag C (d + i) = tinyDiag C (d - n + i)) ↔
      tinyDiag C χ.ω.width = 0 ∧ ∀ r, 0 < r → r < f →
        tinyDiag C r = tinyDiag C (tinyWidthMirror χ.ω.width f (f - r)) := by
  obtain ⟨start, finish, grid⟩ := final_tiny_unaligned_grid_seam_defect data pitch
  have fn := Nat.le_of_dvd data.costPos data.pitchCost
  constructor
  · intro all
    have e := all 0 (Nat.zero_le n)
    rw [add_zero, add_zero] at e
    rw [e, sub_self] at start
    refine ⟨neg_eq_zero.mp start.symm, ?_⟩
    intro r r0 rf
    have p := final_tiny_unaligned_strict_residue_defect data pitch r0 (rf.trans_le fn)
      (Nat.not_dvd_of_pos_of_lt r0 rf)
    rw [Nat.mod_eq_of_lt rf, all r (rf.le.trans fn), sub_self,
      final_tiny_unaligned_width_phase_reflection data pitch (by omega : 0 < f - r)
        (Nat.sub_le _ _), ← sub_eq_add_neg] at p
    exact sub_eq_zero.mp p.symm
  · rintro ⟨z, shift⟩ i il
    apply sub_eq_zero.mp
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · simpa [z] using start
    by_cases eq : i = n
    · subst i
      have nd : n ≤ d := by have := data.half; omega
      simpa [Nat.sub_add_cancel nd, z] using finish
    by_cases fi : f ∣ i
    · rw [grid i i0 (by omega) fi, z, mul_zero]
    · obtain ⟨_, f2, _, _, _⟩ := unaligned_numbers data
      have rlt := Nat.mod_lt i (show 0 < f by omega)
      have r0 := Nat.pos_of_ne_zero (fun e => fi (Nat.dvd_of_mod_eq_zero e))
      rw [final_tiny_unaligned_strict_residue_defect data pitch i0 (by omega) fi,
        final_tiny_unaligned_width_phase_reflection data pitch (by omega : 0 < f - i % f)
          (Nat.sub_le _ _), shift _ r0 rlt, add_neg_cancel]

/-- When both head tests are really absent, the first unpaid physical
condition is a width-step equality at a pair of initial phases. A
surviving tiny carrier must fail it at some strict positive phase. -/
theorem final_tiny_unaligned_initial_width_defect {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (interior : ∀ j, 0 < j → j + n < d → B (j + n) = B j)
    (noP : wordX P χ.ω.width ≠ 1) (noZ : wordX Zs χ.ω.width ≠ 1) :
    ∃ r, 0 < r ∧ r < f ∧
      tinyDiag C r ≠ tinyDiag C (tinyWidthMirror χ.ω.width f (f - r)) := by
  by_contra miss
  push Not at miss
  have eq := (final_tiny_unaligned_physical_seam_iff data pitch).mpr
    ⟨(final_tiny_unaligned_width_phase_read data).2 noP noZ, miss⟩
  obtain ⟨i, il, defect⟩ := final_tiny_physical_seam_defect C.pair data.costPos
    (by have := data.half; omega) data.leadingPeriod interior data.read
  exact defect (eq i il)

end SkewExistenceAyb.CyclicPass
