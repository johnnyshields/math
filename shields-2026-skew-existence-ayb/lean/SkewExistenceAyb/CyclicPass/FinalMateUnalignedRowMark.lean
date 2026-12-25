/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateUnalignedHeadLoads
import SkewGluing.RowInner

/-! Closing the unaligned phase and strict collar for a genuine horizontal row mark. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Grids
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Shifted SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.Forces SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

private theorem row_cells_bits {l k : ℕ} (k0 : 0 < k) (kl : k < l) :
    wordX (rowCells 0 (l : ℤ)) k = 0 ∧ wordY (rowCells 0 (l : ℤ)) k = 0 := by
  let A := rowCells 0 (l : ℤ)
  have sp : span A = l := by simp [A, span_rowCells]
  change wordX A k = 0 ∧ wordY A k = 0
  have lo : minContent A = 0 := minContent_rowCells (by omega)
  have dlo (b : ℤ) (b0 : 0 ≤ b) (bl : b < l) : diagLo A b = 0 := diagLo_rowCells b0 bl
  have dhi (b : ℤ) (b0 : 0 ≤ b) (bl : b < l) : diagHi A b = 0 := by
    have hb : b ∈ contents A := by
      change b ∈ contents (rowCells 0 (l : ℤ))
      rw [contents_rowCells]
      exact mem_Ico.mpr ⟨b0, bl⟩
    exact (mem_rowCells.mp (diagHi_mem hb)).1
  rw [wordX_internal (by omega) (by omega), wordY_internal (by omega) (by omega), lo, zero_add, bitA, bitB,
    dhi _ (by omega) (by omega), dhi _ (by omega) (by omega), dlo _ (by omega) (by omega), dlo _ (by omega) (by omega),
    sub_self]
  exact ⟨rfl, rfl⟩

/-- Every actual free letter of a horizontal row mark is a vacancy. Its
only input phase is `0`, and its only test phase is the width `c`.
The statements include the first and terminal outer ports. -/
theorem final_unaligned_row_mark_letters {A : Diagram} {χ : Chart} {f : ℕ}
    (pitch : PitchStatement) (hA : IsConnectedSkew A) (chart : χ.IsProperLegal)
    (real : χ.IsChartOf A) (hf : χ.period = f) (R : RowShift) (mark : χ.ω = rowMark R)
    (c0 : 0 < χ.ω.width) :
    ∀ t ≤ span χ.D, ∀ r < f, t * f + r ≤ span A →
      wordY A (t * f + r) = (if r = 0 then wordY χ.D t else 0) ∧
      wordX A (t * f + r) = (if r = χ.ω.width then wordX χ.D t else 0) := by
  let c := χ.ω.width
  let J := span χ.D
  let E := χ.ω.compose χ.D
  have hE : IsConnectedSkew E := chart.2.2.2.isConnectedSkew_compose chart.1
  obtain ⟨w, pY, pX, wf, f2, J2, spanA, wc, Fr, caseA, _⟩ := exists_frame pitch chart real hf
  have w' : c = w := wc
  subst w
  obtain ⟨spE, _, ports, fixed⟩ := Fr.comp χ.D chart.1 rfl
  have eqSpan : span A = J * f + c := spanA
  have bit_eq (k : ℕ) (hk : k ≤ J * f + c) : wordX A k = wordX E k ∧ wordY A k = wordY E k :=
    words_of_isTranslate hE real (by rwa [spE])
  have rq : (R.q : ℤ) = f := by rw [← rowMark_period, ← mark]; exact hf
  have rqf : R.q = f := by exact_mod_cast rq
  have rwc : R.w = c := by change R.w = χ.ω.width; rw [mark, rowMark_width]
  have inner : χ.ω.E = rowCells 0 ((f + c : ℕ) : ℤ) := by
    rw [mark]
    change rowCells 0 ((R.q : ℤ) + R.w) = _
    rw [rqf, rwc, Nat.cast_add]
  have Jf : f ≤ J * f := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right f (show 1 ≤ J by omega)
  have free (r : ℕ) (r0 : 0 < r) (rf : r < f) : wordX A r = 0 ∧ wordY A r = 0 := by
    obtain ⟨a, b⟩ := bit_eq r (by omega)
    obtain ⟨x, y⟩ := compose_first_words chart.2.2.2 hf chart.1 (by omega) rf
    have hx := row_cells_bits r0 (show r < f + c by omega)
    rw [inner] at x y
    exact ⟨a.trans (x.trans hx.1), b.trans (y.trans hx.2)⟩
  obtain ⟨yLabel, xLabel⟩ := caseA (by rw [mark]; rfl)
  have y0 : pY.2 = 0 := by
    by_contra e
    have pos : 0 < pY.2 := Nat.pos_of_ne_zero e
    have le : pY.2 ≤ c := Fr.leY
    have a := (ports 0 (Nat.zero_le _)).1
    change headPortBit E pY.1 (0 * f + pY.2) = headPortBit χ.D .Y 0 at a
    rw [Nat.zero_mul, zero_add, yLabel] at a
    change wordY E pY.2 = wordY χ.D 0 at a
    rw [← (bit_eq _ (by omega)).2, (free _ pos (by omega)).2, wordY_zero] at a
    omega
  have xw : pX.2 = c := by
    by_contra ne
    have yne : (Label.X, c) ≠ pY := fun e => by rw [← e] at yLabel; cases yLabel
    have xne : (Label.X, c) ≠ pX := fun e => ne ((congrArg Prod.snd e).symm)
    have mod' : (J * f + c) % f = c := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt wf]
    have a := (fixed .X c wf yne xne _ (by omega : J * f + c ≤ span χ.D * f + c) mod').2
    change headPortBit A .X (J * f + c) = headPortBit A .X c at a
    change 1 - wordX A (J * f + c) = 1 - wordX A c at a
    rw [← eqSpan, wordX_span hA, (free c c0 wf).1] at a
    omega
  intro t tj r rf fit
  have le : t * f + r ≤ J * f + c := eqSpan ▸ fit
  have rmod : (t * f + r) % f = r := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt rf]
  have xy : pX = (.X, c) := Prod.ext xLabel xw
  have yy : pY = (.Y, 0) := Prod.ext yLabel y0
  constructor
  · by_cases r0 : r = 0
    · subst r
      have a := (ports t tj).1
      change headPortBit E pY.1 (t * f + pY.2) = headPortBit χ.D .Y t at a
      rw [yy] at a
      change wordY E (t * f + 0) = wordY χ.D t at a
      rw [(bit_eq _ le).2, ite_eq_left rfl]
      exact a
    · have a := (fixed .Y r rf (by rw [yy]; simp [r0]) (by rw [xy]; simp) _ le rmod).2
      change wordY A (t * f + r) = wordY A r at a
      rw [a, (free _ (Nat.pos_of_ne_zero r0) rf).2, ite_eq_right r0]
  · by_cases rc : r = c
    · subst r
      have a := (ports t tj).2
      change headPortBit E pX.1 (t * f + pX.2) = headPortBit χ.D .X t at a
      rw [xy] at a
      change 1 - wordX E (t * f + c) = 1 - wordX χ.D t at a
      rw [(bit_eq _ le).1, ite_eq_left rfl]
      omega
    · have a := (fixed .X r rf (by rw [yy]; simp) (by rw [xy]; simp [rc]) _ le rmod).2
      change 1 - wordX A (t * f + r) = 1 - wordX A r at a
      rw [ite_eq_right rc]
      by_cases r0 : r = 0
      · rw [r0, wordX_zero] at a
        rw [r0]
        omega
      · rw [(free r (Nat.pos_of_ne_zero r0) rf).1] at a
        omega

private theorem row_mark_chart_residues {A : Diagram} {χ : Chart} {f : ℕ}
    (pitch : PitchStatement) (hA : IsConnectedSkew A) (chart : χ.IsProperLegal)
    (real : χ.IsChartOf A) (hf : χ.period = f) (R : RowShift) (mark : χ.ω = rowMark R)
    (c0 : 0 < χ.ω.width) (b : ℕ) (fit : b ≤ span A) :
    wordY A b = (if b % f = 0 then wordY χ.D (b / f) else 0) ∧
    wordX A b = (if b % f = χ.ω.width then wordX χ.D (b / f) else 0) := by
  obtain ⟨sp, _, f2, cf⟩ := chart_numbers chart real hf
  have f0 : 0 < f := by omega
  have bf : b < (span χ.D + 1) * f := by rw [Nat.add_mul, Nat.one_mul]; omega
  have t : b / f ≤ span χ.D := by
    have e := (Nat.div_lt_iff_lt_mul f0).mpr bf
    omega
  have eq : b / f * f + b % f = b := by
    calc
      b / f * f + b % f = b % f + f * (b / f) := by ac_rfl
      _ = b := Nat.mod_add_div b f
  have q := final_unaligned_row_mark_letters pitch hA chart real hf R mark c0
    (b / f) t (b % f) (Nat.mod_lt _ f0) (by rw [eq]; exact fit)
  rwa [eq] at q

/-- The reflected second cap has exactly the same possible physical
port phases as the first: input at residue zero and test at residue
`c`. Thus an interval missing the corresponding phase has no selected
sites of that kind, on either head. -/
theorem final_unaligned_row_mark_cap_port_phases {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (R : RowShift)
    (mark : χ.ω = rowMark R) (b : ℕ) (bD : b ≤ D) :
    (¬ f ∣ b → wordY P b = 0 ∧ wordY Zs b = 0) ∧
      (b % f ≠ χ.ω.width → wordX P b = 0 ∧ wordX Zs b = 0) := by
  let c := χ.ω.width
  let Z := rotate Zs
  let H : Coequal P Z D := (cap_input C).1
  have cr := data.headRoom
  have lr := data.growth
  obtain ⟨_, _, f2, cf⟩ := chart_numbers data.legalLeft data.leftChart data.pitch
  have c0 : 0 < c := by omega
  have Dmod : D % f = c := by
    rw [data.capSpan, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt cf]
  have hf' : χ'.period = f := by
    change χ'.ω.period = (f : ℤ)
    rw [data.sameInner]
    exact data.pitch
  have c' : χ'.ω.width = c := congrArg MarkedInner.width data.sameInner
  have left := row_mark_chart_residues pitch C.left data.legalLeft data.leftChart data.pitch R mark c0
    b (by rwa [H.span_left])
  have zconn := isConnectedSkew_rotate C.right
  have right := row_mark_chart_residues pitch zconn data.legalRight data.rightChart hf' R
    (data.sameInner.trans mark) (by rwa [c']) (D - b) (by rw [H.span_right]; exact Nat.sub_le _ _)
  rw [c'] at right
  have bZ : b ≤ span Z := H.span_right.symm ▸ bD
  have rx := wordX_rotate zconn bZ
  have ry := wordY_rotate zconn bZ
  rw [rotate_rotate, H.span_right] at rx ry
  constructor
  · intro off
    have off' : b % f ≠ 0 := fun h => off (Nat.dvd_of_mod_eq_zero h)
    have none : (D - b) % f ≠ c := by
      intro e
      have same : D ≡ D - b [MOD f] := Dmod.trans e.symm
      have e' : D - b + b ≡ D - b + 0 [MOD f] := by
        rw [Nat.sub_add_cancel bD, add_zero]
        exact same
      have eq := Nat.ModEq.add_left_cancel' (D - b) e'
      exact off' eq
    rw [ry, left.1, right.2, ite_eq_right off', ite_eq_right none]
    exact ⟨rfl, rfl⟩
  · intro off
    have none : (D - b) % f ≠ 0 := by
      intro e
      have eq : D - b ≡ 0 [MOD f] := e
      have a := eq.add_right b
      rw [Nat.sub_add_cancel bD, zero_add] at a
      have dc : D ≡ c [MOD f] := Dmod.trans (Nat.mod_eq_of_lt cf).symm
      have eqmod : b % f = c % f := a.symm.trans dc
      exact off (eqmod.trans (Nat.mod_eq_of_lt cf))
    rw [rx, left.2, right.1, ite_eq_right off, ite_eq_right none]
    exact ⟨rfl, rfl⟩

/-- The initial prefix and the strict terminal head are genuine vacant
intervals in both attached cap readings of a row mark. The terminal
scalar itself is not included in the vacancy assertion. -/
theorem final_unaligned_row_mark_cap_vacancies {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (R : RowShift)
    (mark : χ.ω = rowMark R) (z0 : 0 < z) :
    ∀ k, ((0 < k ∧ k < f) ∨ (D - χ.ω.width ≤ k ∧ k < D)) →
      (wordX P k = 0 ∧ wordY P k = 0) ∧ (wordX Zs k = 0 ∧ wordY Zs k = 0) := by
  let c := χ.ω.width
  let J := span χ.D
  let Z := rotate Zs
  let H : Coequal P Z D := (cap_input C).1
  have ds : D = J * f + c := data.capSpan
  have hc := data.headRoom
  have gr := data.growth
  have pp := data.privateRoom
  have c0 : 0 < c := by omega
  have cf : c < f := by omega
  have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have big : 2 * f ≤ J * f := Nat.mul_le_mul_right f j2
  have rowP := final_unaligned_row_mark_letters pitch C.left data.legalLeft data.leftChart data.pitch R mark c0
  have hf' : χ'.period = f := by
    change χ'.ω.period = (f : ℤ)
    rw [data.sameInner]
    exact data.pitch
  have mark' : χ'.ω = rowMark R := data.sameInner.trans mark
  have c' : χ'.ω.width = c := congrArg MarkedInner.width data.sameInner
  have zconn := isConnectedSkew_rotate C.right
  have rowZ := final_unaligned_row_mark_letters pitch zconn data.legalRight data.rightChart hf' R mark'
    (show 0 < χ'.ω.width by rw [c']; exact c0)
  have freeP (k : ℕ) (k0 : 0 < k) (kf : k < f) : wordX P k = 0 ∧ wordY P k = 0 := by
    have x := rowP 0 (Nat.zero_le _) k kf (by rw [H.span_left]; omega)
    rw [Nat.zero_mul, zero_add, ite_eq_right k0.ne'] at x
    rw [wordX_zero, ite_self] at x
    exact ⟨x.2, x.1⟩
  have freeZ (k : ℕ) (k0 : 0 < k) (kf : k < f) : wordX Z k = 0 ∧ wordY Z k = 0 := by
    have x := rowZ 0 (Nat.zero_le _) k kf (by rw [H.span_right]; omega)
    rw [Nat.zero_mul, zero_add, ite_eq_right k0.ne'] at x
    rw [wordX_zero, ite_self] at x
    exact ⟨x.2, x.1⟩
  have endP (k : ℕ) (ha : J * f ≤ k) (hb : k < D) : wordX P k = 0 ∧ wordY P k = 0 := by
    let r := k - J * f
    have rc : r < c := by dsimp [r]; omega
    have idx : J * f + r = k := by dsimp [r]; omega
    have x := rowP J le_rfl r (rc.trans cf) (by rw [idx, H.span_left]; omega)
    rw [idx, ite_eq_right (show r ≠ χ.ω.width from rc.ne), show J = span χ.D from rfl,
      wordY_span data.legalLeft.1, ite_self] at x
    exact ⟨x.2, x.1⟩
  have endZ (k : ℕ) (ha : J * f ≤ k) (hb : k < D) : wordX Z k = 0 ∧ wordY Z k = 0 := by
    let r := k - J * f
    have rc : r < c := by dsimp [r]; omega
    have idx : J * f + r = k := by dsimp [r]; omega
    have J' : J = span χ'.D := data.outerSpan.symm
    have x := rowZ J J'.le r (rc.trans cf) (by rw [idx, H.span_right]; omega)
    rw [idx, c', ite_eq_right rc.ne, J', wordY_span data.legalRight.1, ite_self] at x
    exact ⟨x.2, x.1⟩
  have turn (k : ℕ) (kD : k ≤ D) :
      wordX Zs k = wordY Z (D - k) ∧ wordY Zs k = wordX Z (D - k) := by
    have fZ : k ≤ span Z := H.span_right.symm ▸ kD
    have x := wordX_rotate zconn fZ
    have y := wordY_rotate zconn fZ
    rw [rotate_rotate, H.span_right] at x y
    exact ⟨x, y⟩
  intro k test
  rcases test with ⟨k0, kf⟩ | ⟨ka, kD⟩
  · refine ⟨freeP k k0 kf, ?_⟩
    obtain ⟨x, y⟩ := turn k (by omega)
    rw [x, y]
    by_cases kc : k ≤ c
    · obtain ⟨a, b⟩ := endZ (D - k) (by omega) (by omega)
      exact ⟨b, a⟩
    · let r := f + c - k
      have rf : r < f := by dsimp [r]; omega
      have rc : c < r := by dsimp [r]; omega
      have idx : (J - 1) * f + r = D - k := by
        rw [Nat.sub_mul, Nat.one_mul]
        dsimp [r]
        omega
      have x := rowZ (J - 1) (by have := data.outerSpan; change J - 1 ≤ span χ'.D; omega) r rf
        (by rw [idx, H.span_right]; omega)
      rw [idx, ite_eq_right (by omega : r ≠ 0), c', ite_eq_right rc.ne'] at x
      exact x
  · have a : J * f ≤ k := by omega
    refine ⟨endP k a kD, ?_⟩
    obtain ⟨x, y⟩ := turn k kD.le
    obtain ⟨p, q⟩ := freeZ (D - k) (by omega) (by omega)
    rw [x, y, p, q]
    exact ⟨rfl, rfl⟩

private theorem kernel_before_input {A : Diagram} {N k y : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (kN : k ≤ N) (yN : y ≤ N)
    (no : ∀ b, 0 < b → b ≤ k → wordY A b = 0) :
    kernelEntry hA hN k y = 0 := by
  rw [kernelEntry_eq hA hN kN yN]
  change -(∑ b : Fin (N + 1), toep N (uS hA)⁻¹ ⟨k, by omega⟩ b * colSol hA hN y b) = 0
  rw [sum_eq_zero (fun b _ => ?_), neg_zero]
  by_cases le : b.val ≤ k
  · have bz : colSol hA hN y b = 0 := by
      by_cases ez : b.val = 0
      · change (∑ r, lM hA hN b r * vec N ((rightUnit hA)⁻¹ * PowerSeries.X ^ y) r) = 0
        exact sum_eq_zero fun r _ => by
          rw [(isProperInv_lM hA hN).row_eq_zero (y := b) (by simp [ez]) r, zero_mul]
      · apply colSol_support hA hN y b
        intro q
        have eq := (mem_filter.mp q).2
        rw [no _ (Nat.pos_of_ne_zero ez) le] at eq
        omega
    rw [bz, mul_zero]
  · have hle : ¬ b ≤ (⟨k, by omega⟩ : Fin (N + 1)) := le
    rw [toep, of_apply, ite_eq_right hle, zero_mul]

/-- The raw cap vanishes before the first positive row-mark input.
Transfer back to the ambient array only at actually fitting sites. -/
theorem final_unaligned_row_mark_initial_zero {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (R : RowShift)
    (mark : χ.ω = rowMark R) (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (read : ∀ b, b + z ≤ D → ent C.pair.turn.xM (b + z) (N - b) = -W z b) :
    ∀ b, b + z < f → W z b = 0 := by
  let H : Coequal P Zs D := Induction.CapRead.capPair C
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have J2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have Jf := Nat.mul_le_mul_right f J2
  have uf := Nat.le_of_dvd u0 data.pitchCost
  have zs : z < s := by rw [data.firstCost]; omega
  have blank := final_unaligned_row_mark_cap_vacancies C pitch data R mark z0
  intro b bf
  have bd : b + z < D := by omega
  have yl := kernel_before_input C.left H.span_left (k := b + z) (y := b) bd.le (by omega)
    (fun a a0 al => (blank a (Or.inl ⟨a0, by omega⟩)).1.2)
  have yr := kernel_before_input C.right H.span_right (k := b + z) (y := b) bd.le (by omega)
    (fun a a0 al => (blank a (Or.inl ⟨a0, by omega⟩)).2.2)
  have zcap : ent H.xM (b + z) (D - b) = 0 := by
    unfold kernelEntry at yl yr
    have aN : b + z < D + 1 := by omega
    have bN : D - b < D + 1 := by omega
    rw [ent_of_lt _ aN bN] at yl yr
    rw [ent_of_lt _ aN bN, Coequal.xM, Matrix.sub_apply, yl, yr, sub_zero]
  have eq := final_large_lag_opposite_entry C (s := s) (i := b + z) (v := b)
    bd (by omega) (by omega) below units
  change ent H.xM (b + z) (D - b) = ent C.pair.turn.xM (b + z) (N - b) at eq
  rw [zcap, read b bd.le] at eq
  exact neg_eq_zero.mp eq.symm

/-- The only possible initial phases not read by the empty prefix lie
at or beyond the real first outer port. Their raw skew mates fit inside
the last part of the cap and reduce to the empty prefix. Thus every
fitted entry vanishes, including the genuine port phases. -/
theorem final_unaligned_row_mark_fitted_zero {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (R : RowShift)
    (mark : χ.ω = rowMark R) (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (read : ∀ b, b + z ≤ D → ent C.pair.turn.xM (b + z) (N - b) = -W z b) :
    ∀ b, b + z ≤ D → W z b = 0 := by
  let H : Coequal P Zs D := Induction.CapRead.capPair C
  let c := χ.ω.width
  let J := span χ.D
  have sp : D = J * f + c := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have hc := data.headRoom
  have j2 : 2 ≤ J := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have Jf : 2 * f ≤ J * f := Nat.mul_le_mul_right f j2
  have f0 : 0 < f := by omega
  have zs : z < s := by have := Nat.le_of_dvd u0 data.pitchCost; rw [data.firstCost]; omega
  have initial := final_unaligned_row_mark_initial_zero C pitch data R mark z0 u0 below units read
  have folded (a : ℕ) (af : a < f) : W z a = 0 := by
    by_cases low : a + z < f
    · exact initial a low
    · let i := a - (f - z)
      let b := D - (a + z)
      have iz : i < z := by dsimp [i]; omega
      have a0 : 0 < a := by omega
      have ab : a + z < D := by omega
      have who : b = (J - 1) * f + (c - i) := by
        rw [Nat.sub_mul, Nat.one_mul]
        dsimp [b, i]
        omega
      have bmd : b % f = c - i := by
        rw [who, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have rb := final_unaligned_entrance_fitted_reduce f0 data.fittedStep (b := b) (by dsimp [b]; omega)
      have innerZero : W z (c - i) = 0 := initial (c - i) (by omega)
      rw [bmd, innerZero] at rb
      have one := final_large_lag_opposite_entry C (s := s) (i := a + z) (v := a)
        ab (by omega) (by omega) below units
      have two := final_large_lag_opposite_entry C (s := s) (i := b + z) (v := b)
        (by dsimp [b]; omega) (by dsimp [b]; omega) (by omega) below units
      have opp : ent H.xM (a + z) (D - a) = -ent H.xM (b + z) (D - b) := by
        rw [show b + z = D - a by dsimp [b]; omega, show D - b = a + z by dsimp [b]; omega]
        exact H.ent_skew _ _
      change ent H.xM (a + z) (D - a) = _ at one
      change ent H.xM (b + z) (D - b) = _ at two
      rw [one, two, read a ab.le, read b (by dsimp [b]; omega), rb, neg_zero, neg_zero] at opp
      exact neg_eq_zero.mp opp
  intro b fit
  rw [final_unaligned_entrance_fitted_reduce f0 data.fittedStep fit]
  exact folded _ (Nat.mod_lt _ f0)

/-- Both actual entries of every width step vanish on the genuine row
mark, including the steps across a first outer port. In the weighted
window this pays the whole phase compatibility, not only phase zero. -/
theorem final_unaligned_row_mark_whole_phase {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (R : RowShift)
    (mark : χ.ω = rowMark R) (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (read : ∀ b, b + z ≤ D → ent C.pair.turn.xM (b + z) (N - b) = -W z b) :
    (∀ a < f, ent C.pair.turn.xM (a + z) (N - a) =
      ent C.pair.turn.xM (a + χ.ω.width + z) (N - (a + χ.ω.width))) ∧
      (∀ a < f, W z ((a + χ.ω.width) % f) = W z a) := by
  have zero := final_unaligned_row_mark_fitted_zero C pitch data R mark z0 u0 below units read
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have Jf := Nat.mul_le_mul_right f j2
  have eq : ∀ a < f, ent C.pair.turn.xM (a + z) (N - a) =
      ent C.pair.turn.xM (a + χ.ω.width + z) (N - (a + χ.ω.width)) := by
    intro a af
    rw [read a (by omega), read (a + χ.ω.width) (by omega), zero a (by omega), zero _ (by omega)]
  exact ⟨eq, (final_unaligned_phase_physical_steps_iff C data read).mp eq⟩

private theorem inverse_if_no_inputs {w : ℕ} (B : WeakMask w) (none : B.S = ∅) :
    B.inverse = 0 := by
  ext x y
  by_contra ne
  have nz : B.inverse x y ≠ 0 := by simpa using ne
  have h := (B.isPaddedInverse.support x y nz).1
  rw [none] at h
  simp at h

/-- On a row-mark heading the actual terminal head supplies no inverse
input columns. The actual following head copies the initial vacancies.
Consequently the strict collar response is zero through its real cut,
including the scalar cancellation of the physical cut formula. -/
theorem final_unaligned_row_mark_terminal_cut_zero {A P : Diagram} {N D c z i : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (cap : Cap A P D 0)
    (cD : c < D) (zc : z < c) (i0 : 0 < i) (iz : i < z)
    (before : IsCut A (D - c - 1)) (stop : IsCut A (D + c))
    (postS : gapS A (D + 1) (c - 1) = gapS A 1 (c - 1))
    (postP : gapP A (D + 1) (c - 1) = gapP A 1 (c - 1))
    (head : ∀ k, D - c ≤ k → k < D → wordY A k = 0)
    (first : ∀ k, 0 < k → k ≤ c → wordY A k = 0) :
    kernelEntry hA hN (D + i) (D - (z - i)) = 0 := by
  let a := D - c
  let w := c - 1
  let j := z - i
  let k : Fin (w + 1) := ⟨i - 1, by dsimp [w]; omega⟩
  have a0 : 0 < a := by dsimp [a]; omega
  have enough : D < span A := by simpa using cap.span_F
  have cD' : IsCut A D := ⟨enough, by simpa using cap.cut_after⟩
  have endPre : IsCut A (a + w) := by
    rw [show a + w = D - 1 by dsimp [a,w]; omega]
    exact ⟨by omega, cap.cut_before⟩
  have endPost : IsCut A (D + 1 + w) := by rwa [show D + 1 + w = D + c by dsimp [w]; omega]
  let M := gapMask hA a0 before endPre
  let B := gapMask hA (show 0 < D + 1 by omega) (by simpa using cD') endPost
  have r := final_aligned_collar_cut_read hA hN a0 (show a + w + 1 = D by dsimp [a,w]; omega)
    (show j ≤ w + 1 by dsimp [w,j]; omega) before endPre cD' endPost (hN ▸ endPost.1) postS postP k
  have actual : kernelEntry hA hN (D + i) (D - (z - i)) =
      alignedCutResponse M B (uS hA) (rightUnit hA) j k := by
    rwa [show D + 1 + k.val = D + i by dsimp [k]; omega] at r
  have noM : M.S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have qa := q.isLt
    have bit := head (a + q.val) (by dsimp [a]; omega) (by dsimp [a,w] at *; omega)
    exact (show wordY A (a + q.val) ≠ 1 by rw [bit]; decide) (mem_filter.mp (mem_filter.mp hq).2).2
  have noB : B.S = ∅ := by
    change gapS A (D + 1) w = ∅
    rw [postS]
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have qa := q.isLt
    have bit := first (1 + q.val) (by omega) (by dsimp [w] at *; omega)
    exact (show wordY A (1 + q.val) ≠ 1 by rw [bit]; decide) (mem_filter.mp (mem_filter.mp hq).2).2
  rw [actual]
  simp [alignedCutResponse, postCutTape, inverse_if_no_inputs M noM, inverse_if_no_inputs B noB]

/-- The actual strict collar has no inputs in either true terminal
head on a row mark. The turned heading's following cut is produced from
the same carrier minimum and forbidden costs, not transferred from a
different cap. -/
theorem final_unaligned_row_mark_strict_collar {F G P Zs : Diagram} {N D p n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (R : RowShift)
    (mark : χ.ω = rowMark R) (z0 : 0 < z) (u0 : 0 < u) (nu : n = u + z)
    {φ : PowerSeries HField} (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (read : ∀ b, b + z ≤ N → ent C.pair.turn.xM (b + z) (N - b) = -W z b) :
    ∀ i, 0 < i → i < z → W z (D - z + i) = 0 := by
  let h := C.pair
  let c := χ.ω.width
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have hc := data.headRoom
  have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have Jf := Nat.mul_le_mul_right f j2
  have uf := Nat.le_of_dvd u0 data.pitchCost
  have c0 : 0 < c := by omega
  have cf : c < f := by omega
  have cz : z < c := by omega
  have cD : c < D := by omega
  have DN : D < N := by have := C.room; omega
  have pLe := Nat.le_of_dvd (by omega : 0 < N) pN
  have tau := data.coarseHalf
  have stride : 2 * u + f ≤ span χ.D * f := by
    have eq := Nat.mul_le_mul_right f (show 2 * τ + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← data.coarseCost, data.firstCost] at eq
    exact eq
  have uD : u < D := by omega
  have cur : listPeriod (W (n - u)) = D := by rw [show n - u = z by omega]; exact data.current
  have s0 : 0 < s := by rw [data.firstCost]; exact u0
  have su : s ≤ u := data.firstCost.le
  have sD : s < D := su.trans_lt uD
  have cost := (final_unaligned_entrance_cost_eq cur s0 su sD (by omega : u < n) data.allowed).2
  obtain ⟨C', hp'⟩ := final_neutral_grade_three_opposite_caps C low
  let ψ := χ'.rotate
  have hψ : ψ.IsProperLegal := data.legalRight.rotate
  have ψreal : ψ.IsChartOf Zs := by
    simpa only [rotate_rotate] using TwoRoots.chart_rotate data.legalRight data.rightChart
  have ψf : ψ.period = f := by
    change χ'.ω.rotate.period = (f : ℤ)
    rw [MarkedInner.period_rotate, data.sameInner]
    exact data.pitch
  have ψw : ψ.ω.width = c := by
    change χ'.ω.rotate.width = χ.ω.width
    rw [MarkedInner.width_rotate, data.sameInner]
  have ψJ : span ψ.D = span χ.D := by
    change span (rotate χ'.D) = span χ.D
    rw [span_rotate, data.outerSpan]
  obtain ⟨beforeP, _, _⟩ :=
    final_unaligned_grade_three_ambient_cuts C.capF data.legalLeft data.leftChart data.pitch c0
  obtain ⟨beforeZ, initZ, _⟩ :=
    final_unaligned_grade_three_ambient_cuts C'.capF hψ ψreal ψf (by rw [ψw]; exact c0)
  rw [ψJ] at beforeZ
  rw [ψw] at initZ
  have eqStart : span χ.D * f = D - c := by omega
  rw [eqStart] at beforeP beforeZ
  have lag : IsLag h.left h.right D := ⟨by rw [h.span_left]; omega, fun k hk => (low k hk).symm, C.lag.symm⟩
  have rot := lag.rotate h.left h.right h.schur
  have low' (k : ℕ) (hk : k < D) : uA C'.pair.left k = uA C'.pair.right k := by
    rw [hp']
    exact rot.agree k hk
  have ce : substXY φ (ent C'.pair.xM) = substXY φ (ent h.xM) := by
    congr 1
    funext a b
    rw [hp', h.rot.ent_swap, h.ent_rot, neg_neg]
  have min' : MinWeight (carrierList (substXY φ (ent C'.pair.xM)) N) W n p := by rwa [ce]
  have strict' : ∀ a b, a + b < N → substXY φ (ent C'.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b := by rwa [ce]
  obtain ⟨m, cm, mc, _, endZ, postSZ, postPZ⟩ := final_aligned_collar_post_window (i := c) (c := c)
    C'.pair pN Dp two (by omega) c0 cD (by omega) (by omega) data.lagLCM low' C'.lag φ0 φ1 periodP strict' min'
    (fun k k0 kc => cost k k0 (by omega)) le_rfl initZ
  have mw : m = c - 1 := by omega
  have stopZ : IsCut (rotate G) (D + c) := by rwa [show D + c = D + 1 + m by omega]
  have blank := final_unaligned_row_mark_cap_vacancies C pitch data R mark z0
  have headP (k : ℕ) (ka : D - c ≤ k) (kD : k < D) : wordY F k = 0 :=
    (C.capF.agree k kD).2.symm.trans (blank k (Or.inr ⟨ka,kD⟩)).1.2
  have headZ (k : ℕ) (ka : D - c ≤ k) (kD : k < D) : wordY (rotate G) k = 0 :=
    (C.capGs.agree k kD).2.symm.trans (blank k (Or.inr ⟨ka,kD⟩)).2.2
  have initP (k : ℕ) (k0 : 0 < k) (kc : k ≤ c) : wordY F k = 0 :=
    (C.capF.agree k (by omega)).2.symm.trans (blank k (Or.inl ⟨k0, by omega⟩)).1.2
  have initZ' (k : ℕ) (k0 : 0 < k) (kc : k ≤ c) : wordY (rotate G) k = 0 :=
    (C.capGs.agree k (by omega)).2.symm.trans (blank k (Or.inl ⟨k0, by omega⟩)).2.2
  intro i i0 iz
  have l := final_unaligned_row_mark_terminal_cut_zero h.left h.span_left C.capF cD cz i0 iz beforeP
    data.postHeadCut data.postHeadInputs data.postHeadTests headP initP
  have r' := final_unaligned_row_mark_terminal_cut_zero C'.pair.left C'.pair.span_left C'.capF cD cz i0 iz
    beforeZ stopZ (mw ▸ postSZ) (mw ▸ postPZ) headZ initZ'
  have rr : kernelEntry h.turn.right h.turn.span_right (D + i) (D - (z - i)) = 0 := by
    rwa [hp'] at r'
  have yzero : ent h.turn.xM (D + i) (N - (D - (z - i))) = 0 := by
    unfold kernelEntry at l rr
    have aN : D + i < N + 1 := by omega
    have bN : N - (D - (z - i)) < N + 1 := by omega
    rw [ent_of_lt _ aN bN] at l rr
    rw [ent_of_lt _ aN bN, Coequal.xM, Matrix.sub_apply, l, rr, sub_zero]
  have rv := read (D - z + i) (by omega)
  rw [show D - z + i + z = D + i by omega, show D - z + i = D - (z - i) by omega] at rv
  rw [yzero] at rv
  exact neg_eq_zero.mp (by simpa only [show D - (z - i) = D - z + i by omega] using rv.symm)

/-- The genuine horizontal row mark cannot survive this `K=D` unaligned
branch. Every fitted value is zero by the actual vacancies and reflected
cap reads, and the remaining strict values are zero by the actual
continued heads on the two headings. No entrance or non-row exit is
asserted. -/
theorem final_unaligned_row_mark_exit {F G P Zs : Diagram} {N D p n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (R : RowShift)
    (mark : χ.ω = rowMark R) (z0 : 0 < z) (u0 : 0 < u) (nu : n = u + z)
    {φ : PowerSeries HField} (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (read : ∀ b, b + z ≤ N → ent C.pair.turn.xM (b + z) (N - b) = -W z b) : False := by
  have DN : D ≤ N := by have := C.room; omega
  have fits := final_unaligned_row_mark_fitted_zero C pitch data R mark z0 u0 below units
    (fun b fit => read b (fit.trans DN))
  have collar := final_unaligned_row_mark_strict_collar C pitch data R mark z0 u0 nu
    pN Dp two low φ0 φ1 periodP strict minimum read
  have all (b : ℕ) (bd : b < D) : W z b = 0 := by
    by_cases fit : b + z ≤ D
    · exact fits b fit
    · let i := b - (D - z)
      have zD : z < D := by
        have sp := data.capSpan
        have g := data.growth
        have c := data.headRoom
        omega
      have eq : b = D - z + i := by dsimp [i]; omega
      rw [eq]
      exact collar i (by dsimp [i]; omega) (by dsimp [i]; omega)
  have D1 : 1 < D := by
    have sp := data.capSpan
    have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
    have f2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.2.1
    have b := Nat.mul_le_mul_right f j2
    omega
  have period : ∀ b, W z (b + D) = W z b := by rw [← data.current]; exact listPeriod_periodic _
  have zero (b : ℕ) : W z b = 0 := by
    have e := periodic_mul period (b / D) (b % D)
    rw [Nat.mul_comm (b / D) D, Nat.mod_add_div, all _ (Nat.mod_lt _ (by omega))] at e
    exact e
  have d1 := listPeriod_dvd (W z) (s := 1) (fun b => by rw [zero, zero])
  rw [data.current] at d1
  exact (Nat.not_dvd_of_pos_of_lt (by decide) D1) d1

end SkewExistenceAyb.CyclicPass
