-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/PrimitiveParallelClasses.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/PrimitiveParallelClasses.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/PrimitiveParallelClasses.lean (dependency closure of the cell admission)
import SkewPeriodComparison.PrimitiveLineOuter
import Mathlib.Algebra.Order.Ring.Cone

/-!
# Ordering the atoms of parallel primitive compositions

Formalizes `lem:parallel-class-order`. Column composition gives literal repetition of the
normalized atom word. Cyclic averaging first fixes the spans. The full maximizing-window
coefficient then fixes class counts, and sliding gives the class period.

The pole proof chooses the largest root at the highest remaining span, rather than the
smallest root used in the paper. The other factors are positive there, so there is no
sign-parity calculation.
-/

namespace SkewPeriodComparison.PrimitiveParallelClasses

open Finset FusionWindows FusedEndEdges FusedAtomBridge
open SkewCornerDescent.CyclicWindows

private abbrev letter (w : List ℕ) (i : ℕ) : ℕ := w.getD i 0

private theorem isWindow_empty {B c j x : ℕ} (hx : x + j ≤ c * B) :
    IsWindow B c ∅ j x (x + j) := by
  have hcut : ∀ z ≤ c * B, IsCut B c ∅ z := fun z hz => ⟨hz, by simp⟩
  refine ⟨hcut x ((Nat.le_add_right _ _).trans hx), hcut _ hx, Nat.le_add_right _ _, ?_⟩
  rw [atomsIn_of_cuts (fun z _ hz => hcut z (hz.le.trans hx)), Nat.add_sub_cancel_left]

private theorem windowMax_unfused_cycle (w : List ℕ) {c : ℕ}
    (hA : 0 < w.length) (hc : 0 < c) :
    windowMax (letter w) w.length c ∅ w.length = ∑ i ∈ range w.length, letter w i := by
  apply le_antisymm
  · apply windowMax_le
    intro x y hw
    have hl := window_length_le_add hw
    rw [card_empty, add_zero] at hl
    have hy := hw.2.2.1
    exact (span_mono (letter w) le_rfl (by omega)).trans_eq (span_period (letter w) hA x)
  · have hw : IsWindow w.length c ∅ w.length 0 (0 + w.length) :=
      isWindow_empty (by simpa using Nat.le_mul_of_pos_left w.length hc)
    exact (span_period (letter w) hA 0).ge.trans (le_windowMax (letter w) hw)

private theorem coprime_lengths {a b A B : ℕ} (hcop : Nat.Coprime a b)
    (hA : 0 < A) (h : b * A = a * B) : ∃ t, 0 < t ∧ A = a * t ∧ B = b * t := by
  have hd : a ∣ b * A := ⟨B, h⟩
  obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_left hd
  have he : b * A = b * (a * t) := congrArg (b * ·) ht
  have he' : b * (a * t) = a * B := he.symm.trans h
  have ha : 0 < a := Nat.pos_of_mul_pos_right (ht ▸ hA)
  have hB : B = b * t := by
    apply (mul_right_injective₀ ha.ne')
    calc
      a * B = b * (a * t) := he'.symm
      _ = a * (b * t) := by ring
  exact ⟨t, Nat.pos_of_mul_pos_left (ht ▸ hA), ht, hB⟩

private theorem cycle_constant_period {a b t g : ℕ} (w : List ℕ)
    (hb : 2 ≤ b) (ha : 2 ≤ a) (hcop : Nat.Coprime a b) (ht : 0 < t)
    (hB : w.length = b * t) (hσ : ∑ i ∈ range w.length, letter w i = b * g)
    (hmax : windowMax (letter w) w.length a ∅ (a * t) ≤ a * g) :
    (∀ x, span (letter w) w.length x (x + a * t) = a * g) ∧
      ∀ x, letter w ((x + t) % w.length) = letter w (x % w.length) := by
  let B := w.length
  let A := a * t
  have hBpos : 0 < B := by change 0 < w.length; rw [hB]; exact Nat.mul_pos (by omega) ht
  have : NeZero B := ⟨hBpos.ne'⟩
  have hroom : B + A ≤ a * B := by
    have h₁ : b + a ≤ a * b := by
      have h₂ : 2 * (b - 1) ≤ a * (b - 1) := Nat.mul_le_mul_right _ ha
      have h₃ : a * (b - 1) = a * b - a := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
    change w.length + a * t ≤ a * w.length
    rw [hB, ← Nat.add_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h₁
  let f : ZMod B → ℕ := fun i => letter w i.val
  have hspan (r : ZMod B) : windowSum f 1 A r = span (letter w) B r.val (r.val + A) := by
    calc
      _ = windowSum (fun i : ZMod B => letter w i.val) 1 A (r.val : ZMod B) :=
        congrArg (windowSum f 1 A) (ZMod.natCast_zmod_val r).symm
      _ = _ := windowSum_zmod (letter w) A r.val
  have hup (r : ZMod B) : windowSum f 1 A r ≤ a * g := by
    rw [hspan]
    have hr := ZMod.val_lt r
    have hfit := (Nat.add_le_add_right hr.le A).trans hroom
    exact (le_windowMax (letter w) (isWindow_empty hfit)).trans hmax
  have hAvg : A * (∑ i : ZMod B, f i) = Fintype.card (ZMod B) * (a * g) := by
    change A * (∑ i : ZMod B, letter w i.val) = _
    rw [sum_zmod, ZMod.card]
    change (a * t) * (∑ i ∈ range w.length, letter w i) = w.length * (a * g)
    rw [hσ, hB]
    ring
  have hall := windows_constant_of_maximum_eq_average f 1 A (a * g) hup hAvg
  have hperiod : Function.Periodic f (A : ZMod B) := by
    simpa only [nsmul_eq_mul, mul_one] using periodic_of_constant_windows f 1 A (a * g) hall
  have hgcd : Nat.gcd A B = t := by
    change Nat.gcd (a * t) w.length = t
    rw [hB, Nat.gcd_mul_right, hcop.gcd_eq_one, Nat.one_mul]
  have hper := zmod_periodic_gcd f hperiod
  rw [hgcd] at hper
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [← windowSum_zmod]
    exact hall (x : ZMod B)
  · have hx := hper (x : ZMod B)
    change w.getD (((x : ZMod B) + (t : ZMod B)).val) 0 = w.getD (x : ZMod B).val 0 at hx
    rwa [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast] at hx

/-- The literal atom span words of a Schur comparison with two column outers are periodic
with the common motif length. Every cyclic copy-length window on either side has the
same span as the corresponding unfused copy on the other side. -/
theorem parallel_spans {w u : List ℕ} {a b g : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (h : Comparison w u a b g ∅ ∅) :
    ∃ t, 0 < t ∧ w.length = a * t ∧ u.length = b * t ∧
      (∀ x, letter w ((x + t) % w.length) = letter w (x % w.length)) ∧
      (∀ x, letter u ((x + t) % u.length) = letter u (x % u.length)) ∧
      (∀ x, span (letter w) w.length x (x + b * t) = b * g) ∧
      (∀ x, span (letter u) u.length x (x + a * t) = a * g) := by
  have hlength : b * w.length = a * u.length := by simpa using h.same_count
  obtain ⟨t, ht, hA, hB⟩ := coprime_lengths hcop h.source_pos hlength
  have hw : (∑ i ∈ range w.length, letter w i) = a * g := h.source_total
  have hu : (∑ i ∈ range u.length, letter u i) = b * g := h.candidate_total
  have hM₁ : windowMax (letter u) u.length a ∅ (a * t) ≤ a * g := by
    rw [← hA, ← h.same_max, windowMax_unfused_cycle w h.source_pos (by omega), hw]
  have hM₂ : windowMax (letter w) w.length b ∅ (b * t) ≤ b * g := by
    rw [← hB, h.same_max, windowMax_unfused_cycle u h.candidate_pos (by omega), hu]
  obtain ⟨hu, hpu⟩ := cycle_constant_period u hb ha hcop ht hB hu hM₁
  obtain ⟨hw, hpw⟩ := cycle_constant_period w ha hb hcop.symm ht hA hw hM₂
  exact ⟨t, ht, hA, hB, hpw, hpu, hw, hu⟩

open SkewGluing in
/-- Each content interval of one empty copy in a ribbon composite is literally a translate of
the inner diagram. This identifies the whole copy, not just its spans. -/
theorem empty_ribbon_copy {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalEmpty) (hD : GaugeExample.IsRibbon D) {d : ℤ × ℤ} (hd : d ∈ D) :
    (ω.compose D).filter (fun z =>
      minContent ω.E + content d * ω.period ≤ content z ∧
        content z < minContent ω.E + (content d + 1) * ω.period) =
      translate (ω.origin D d) ω.E := by
  have hord : ¬ω.case.IsMixed := by simp [hω.case_a, AttachCase.IsMixed]
  have hspan := span_eq_of_isConnectedSkew hω.1.1.1
  have hper := hω.span_eq
  have hpos := hω.period_pos
  have hbnd (x : ℤ × ℤ) (hx : x ∈ ω.E) :
      minContent ω.E ≤ content x ∧ content x < minContent ω.E + ω.period := by
    have hc := content_mem_contents hx
    refine ⟨minContent_le hc, ?_⟩
    have := le_maxContent hc
    omega
  have hrs (d' z : ℤ × ℤ) (hz : z ∈ translate (ω.origin D d') ω.E) :
      minContent ω.E + content d' * ω.period ≤ content z ∧
        content z < minContent ω.E + (content d' + 1) * ω.period := by
    have hb := hbnd _ (mem_translate.mp hz)
    have hc := MarkedInner.content_sub z (ω.origin D d')
    rw [ω.content_origin] at hc
    rw [add_mul, one_mul]
    omega
  ext z
  rw [mem_filter, MarkedInner.compose_of_ordinary hD.1.2.1 hord]
  constructor
  · rintro ⟨⟨d', hd', hz⟩, h₁, h₂⟩
    obtain ⟨h₁', h₂'⟩ := hrs d' z hz
    have hd'c : content d' = content d := by
      rcases lt_trichotomy (content d') (content d) with h | h | h
      · have he : (content d' + 1) * ω.period ≤ content d * ω.period :=
          mul_le_mul_of_nonneg_right (by omega) hpos.le
        omega
      · exact h
      · have he : (content d + 1) * ω.period ≤ content d' * ω.period :=
          mul_le_mul_of_nonneg_right (by omega) hpos.le
        omega
    have he := SkewRibbonPeriod.IsRibbon.content_injOn hD hd' hd hd'c
    rwa [he] at hz
  · intro hz
    exact ⟨⟨d, hd, hz⟩, hrs d z hz⟩

open SkewGluing in
/-- No copy junction is fused in a column composition. -/
theorem column_copy_cut {ω : MarkedInner} {D : Diagram} (hω : ω.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D) (hc : IsColumnDiagram D)
    {j : ℕ} (hj₀ : 0 < j) (hj : j < SkewGluing.span D) :
    InteriorCut (ω.compose D) (j * ω.period.toNat) := by
  apply (interiorCut_compose_join hω hD hj₀ hj).mpr
  obtain ⟨r, hr⟩ := hc
  apply SkewRibbonPeriod.mem_ribbonCuts.mpr
  refine ⟨⟨hj₀, by simpa only [SkewRibbonPeriod.IsRibbon.card_eq_span hD] using hj⟩, ?_⟩
  rintro ⟨x, hx, -, he⟩
  have h₁ := hr x hx
  have h₂ := hr (x + (0, 1)) he
  change x.2 + 1 = r at h₂
  omega

open SkewGluing AtomInventory SkewClassInflation in
/-- The two cell sets of a zero join are translated intact, with adjacent disjoint
content intervals. -/
theorem atomJoin_cells (X Y : ConnectedProfile) :
    profileCells (atomJoin X Y).2 =
      translate (0, Y.2.xi 0) (profileCells X.2) ∪
        translate (((X.1 : ℤ) + 1), ((X.1 : ℤ) + 1)) (profileCells Y.2) := by
  obtain ⟨n, P⟩ := X
  obtain ⟨m, Q⟩ := Y
  let R := SkewClassInflation.Profile.zeroJoin P Q
  have hl (i : Fin (n + 1)) :
      R.zeta ⟨i.val, by omega⟩ = P.zeta i + Q.xi 0 ∧
        R.xi ⟨i.val, by omega⟩ = P.xi i + Q.xi 0 := by
    constructor
    · simpa only [R, SkewClassInflation.Profile.zeroJoin, Nat.cast_zero, sub_zero] using
        SkewClassInflation.Profile.join_zeta_left P Q 0 (P.r_pos _) (Q.r_pos _) i
    · simpa only [R, SkewClassInflation.Profile.zeroJoin, Nat.cast_zero, sub_zero] using
        SkewClassInflation.Profile.join_xi_left P Q 0 (P.r_pos _) (Q.r_pos _) i
  have hr (i : Fin (m + 1)) :
      R.zeta ⟨n + 1 + i.val, by omega⟩ = Q.zeta i ∧
        R.xi ⟨n + 1 + i.val, by omega⟩ = Q.xi i :=
    ⟨SkewClassInflation.Profile.join_zeta_right P Q 0 (P.r_pos _) (Q.r_pos _) i,
      SkewClassInflation.Profile.join_xi_right P Q 0 (P.r_pos _) (Q.r_pos _) i⟩
  ext ⟨a, b⟩
  change (a, b) ∈ profileCells R ↔ (a, b) ∈
    translate (0, Q.xi 0) (profileCells P) ∪ translate ((n : ℤ) + 1, (n : ℤ) + 1) (profileCells Q)
  simp only [mem_union, mem_translate, Prod.mk_sub_mk, sub_zero, mem_profileCells]
  constructor
  · rintro ⟨i, hi, hζ, hξ⟩
    by_cases h : i.val < n + 1
    · let j : Fin (n + 1) := ⟨i.val, h⟩
      have he : (⟨j.val, by omega⟩ : Fin (n + m + 2)) = i := Fin.ext rfl
      obtain ⟨h₁, h₂⟩ := hl j
      rw [he] at h₁ h₂
      rw [h₁] at hζ
      rw [h₂] at hξ
      change (j.val : ℤ) = a at hi
      change P.zeta j + Q.xi 0 + (j.val : ℤ) ≤ b at hζ
      change b < P.xi j + Q.xi 0 + (j.val : ℤ) at hξ
      exact Or.inl ⟨j, hi, by omega, by omega⟩
    · let j : Fin (m + 1) := ⟨i.val - (n + 1), by omega⟩
      have he : (⟨n + 1 + j.val, by omega⟩ : Fin (n + m + 2)) = i :=
        Fin.ext (by dsimp [j]; omega)
      have hval : i.val = n + 1 + j.val := (congrArg Fin.val he).symm
      obtain ⟨h₁, h₂⟩ := hr j
      rw [he] at h₁ h₂
      exact Or.inr ⟨j, by omega, by omega, by omega⟩
  · rintro (⟨j, hj, hζ, hξ⟩ | ⟨j, hj, hζ, hξ⟩)
    · obtain ⟨h₁, h₂⟩ := hl j
      refine ⟨⟨j.val, by omega⟩, hj, ?_, ?_⟩
      · rw [h₁]
        change P.zeta j + Q.xi 0 + (j.val : ℤ) ≤ b
        omega
      · rw [h₂]
        change b < P.xi j + Q.xi 0 + (j.val : ℤ)
        omega
    · obtain ⟨h₁, h₂⟩ := hr j
      refine ⟨⟨n + 1 + j.val, by omega⟩, ?_, ?_, ?_⟩
      · push_cast
        omega
      · rw [h₁]
        push_cast
        omega
      · rw [h₂]
        push_cast
        omega

open AtomInventory SkewClassInflation in
/-- A zero join can be parenthesized either way without changing the connected profile. -/
theorem atomJoin_assoc (X Y Z : ConnectedProfile) :
    atomJoin (atomJoin X Y) Z = atomJoin X (atomJoin Y Z) := by
  have hrow (A B : ConnectedProfile) :
      List.ofFn (atomJoin A B).2.r = List.ofFn A.2.r ++ List.ofFn B.2.r := by
    unfold atomJoin SkewClassInflation.Profile.zeroJoin
    exact join_row_word _ _ _ (A.2.r_pos _) (B.2.r_pos _)
  have hgap (A B : ConnectedProfile) :
      List.ofFn (atomJoin A B).2.g = List.ofFn A.2.g ++ 0 :: List.ofFn B.2.g := by
    unfold atomJoin SkewClassInflation.Profile.zeroJoin
    exact join_gap_word _ _ _ (A.2.r_pos _) (B.2.r_pos _)
  apply profileSigma_eq_of_words
  · change List.ofFn (atomJoin (atomJoin X Y) Z).2.r =
      List.ofFn (atomJoin X (atomJoin Y Z)).2.r
    simp only [hrow, List.append_assoc]
  · change List.ofFn (atomJoin (atomJoin X Y) Z).2.g =
      List.ofFn (atomJoin X (atomJoin Y Z)).2.g
    simp only [hgap, List.append_assoc, List.cons_append]

open AtomInventory SkewClassInflation in
/-- Joining the folded atom lists is their literal concatenation. -/
theorem atomJoin_atomFold (X Y : ConnectedProfile) (L M : List ConnectedProfile) :
    atomJoin (atomFold X L) (atomFold Y M) = atomFold X (L ++ Y :: M) := by
  induction L generalizing X with
  | nil => rfl
  | cons Z L ih =>
    change atomJoin (atomJoin X (atomFold Z L)) (atomFold Y M) =
      atomJoin X (atomFold Z (L ++ Y :: M))
    rw [atomJoin_assoc, ih]

section ColumnPower

open AtomInventory SkewClassInflation
open SkewGluing hiding span

/-- The nonempty zero-join power with `k + 1` copies. -/
def atomPower (X : ConnectedProfile) : ℕ → ConnectedProfile
  | 0 => X
  | k + 1 => atomJoin X (atomPower X k)

private theorem power_span (X : ConnectedProfile) (k : ℕ) :
    (atomPower X k).2.xi 0 = (k + 1 : ℕ) * X.2.xi 0 := by
  have hjoin (X Y : ConnectedProfile) : (atomJoin X Y).2.xi 0 = X.2.xi 0 + Y.2.xi 0 := by
    have he := SkewClassInflation.Profile.join_xi_left X.2 Y.2 0
      (X.2.r_pos _) (Y.2.r_pos _) 0
    simpa only [atomJoin, SkewClassInflation.Profile.zeroJoin, Fin.val_zero, Nat.cast_zero,
      sub_zero] using! he
  induction k with
  | zero => rw [atomPower, show ((0 + 1 : ℕ) : ℤ) = 1 from rfl, one_mul]
  | succ k ih =>
    rw [atomPower, hjoin, ih]
    push_cast
    ring

private def powerShift (X : ConnectedProfile) (k j : ℕ) : ℤ × ℤ :=
  let r : ℤ := X.1 + 1
  let q := X.2.xi 0
  (((k : ℤ) - j) * r, k * r + j * (q - r))

private theorem power_cells (X : ConnectedProfile) (k : ℕ) :
    profileCells (atomPower X k).2 =
      (range (k + 1)).biUnion (fun j => translate (powerShift X k j) (profileCells X.2)) := by
  induction k with
  | zero =>
    have he : ((0, 0) : ℤ × ℤ) = 0 := rfl
    simp [atomPower, powerShift, he, translate_zero]
  | succ k ih =>
    rw [atomPower, atomJoin_cells, power_span, ih,
      show range (k + 1 + 1) = insert (k + 1) (range (k + 1)) from range_add_one, biUnion_insert]
    ext z
    simp only [mem_union, mem_translate, mem_biUnion, mem_range]
    have htop : powerShift X (k + 1) (k + 1) = (0, (k + 1 : ℕ) * X.2.xi 0) := by
      ext
      · simp [powerShift]
      · simp only [powerShift, Nat.cast_add, Nat.cast_one]
        ring
    have hbot (j : ℕ) : powerShift X (k + 1) j =
        (((X.1 : ℤ) + 1), ((X.1 : ℤ) + 1)) + powerShift X k j := by
      ext <;> simp only [powerShift, Nat.cast_add, Nat.cast_one, Prod.fst_add, Prod.snd_add] <;> ring
    rw [htop]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨j, hj, hm⟩
      refine ⟨j, hj, ?_⟩
      rw [hbot]
      convert hm using 1
      abel
    · rintro ⟨j, hj, hm⟩
      refine ⟨j, hj, ?_⟩
      rw [hbot] at hm
      convert hm using 1
      abel

private theorem SW_profile (X : ConnectedProfile) :
    sw (profileCells X.2) = ((X.1 : ℤ), (X.1 : ℤ)) := by
  let S := profileCells X.2
  have hS := profileCells_connected X.2
  have hmin : minContent S = 0 := SkewRibbonPeriod.minContent_cells (gluingProfile X.2)
  have hm : ((X.1 : ℤ), (X.1 : ℤ)) ∈ S := by
    refine (mem_profileCells X.2 _ _).mpr ⟨Fin.last _, rfl, ?_, ?_⟩
    · rw [X.2.zeta_last, zero_add, Fin.val_last]
    · rw [Fin.val_last]
      have h := X.2.xi_pos (Fin.last _)
      omega
  have he : (diagLo S 0, diagLo S 0 + 0) = ((X.1 : ℤ), (X.1 : ℤ)) := by
    have h0 : (0 : ℤ) ∈ contents S := by rw [← hmin]; exact minContent_mem hS.2.1
    have hs := isConnectedSkew_iff_diagonal.mp hS
    have hn : (-1 : ℤ) ∉ contents S := by rw [profileCells_contents]; simp
    have hs' : diagLo S 0 = diagHi S 0 := hs.2.2.2.2 0 h0 (Or.inl (by simpa using hn))
    have h₁ := diagLo_le (D := S) (k := 0) hm (by simp)
    have h₂ := le_diagHi (D := S) (k := 0) hm (by simp)
    have hr : diagLo S 0 = X.1 := by omega
    rw [hr, add_zero]
  change (diagLo S (minContent S), diagLo S (minContent S) + minContent S) = _
  rwa [hmin]

private theorem NE_profile (X : ConnectedProfile) :
    ne (profileCells X.2) = (0, X.2.xi 0 - 1) := by
  let S := profileCells X.2
  have hS := profileCells_connected X.2
  have hmin : minContent S = 0 := SkewRibbonPeriod.minContent_cells (gluingProfile X.2)
  have hmax : maxContent S = X.2.xi 0 - 1 := by
    have hspan : (SkewGluing.span S : ℤ) = maxContent S - minContent S + 1 :=
      span_eq_of_isConnectedSkew hS
    rw [hmin, profileCells_span] at hspan
    omega
  have hm : ((0 : ℤ), X.2.xi 0 - 1) ∈ S := by
    refine (mem_profileCells X.2 _ _).mpr ⟨0, rfl, ?_, ?_⟩
    · have h := X.2.xi_sub_zeta 0
      have hpos := X.2.r_pos 0
      simp only [Fin.val_zero, Nat.cast_zero, add_zero]
      omega
    · simp
  have h₀ : maxContent S ∈ contents S := maxContent_mem hS.2.1
  have hhi : diagLo S (maxContent S) = diagHi S (maxContent S) :=
    (isConnectedSkew_iff_diagonal.mp hS).2.2.2.2 _ h₀
      (Or.inr (by
        intro h
        have h' : maxContent S + 1 ≤ maxContent S := le_maxContent h
        omega))
  have h₁ := diagLo_le (D := S) (k := maxContent S) hm (by simp [hmax])
  have h₂ := le_diagHi (D := S) (k := maxContent S) hm (by simp [hmax])
  have hrow : diagLo S (maxContent S) = 0 := by omega
  change (diagLo S (maxContent S), diagLo S (maxContent S) + maxContent S) = _
  rw [hrow, hmax, zero_add]

private theorem vH_profile (X : ConnectedProfile) :
    vH (profileCells X.2) = (-(X.1 : ℤ), X.2.xi 0 - X.1) := by
  rw [vH, SW_profile, NE_profile]
  ext
  · simp
  · simp
    ring

/-- A column outer literally repeats the normalized inner profile by zero joins. -/
theorem diagramProfile_column_power {ω : MarkedInner} {D : Diagram} (hω : ω.IsLegalEmpty)
    (hD : IsConnectedSkew D) (hcol : IsColumnDiagram D) :
    diagramProfile (ω.compose D) = atomPower (diagramProfile ω.E) (SkewGluing.span D - 1) := by
  let X := diagramProfile ω.E
  let E := profileCells X.2
  let k := SkewGluing.span D - 1
  let r : ℤ := (X.1 : ℤ) + 1
  let q := X.2.xi 0
  obtain ⟨v, hv⟩ := hω.1.1.1.exists_translate_cells
  have hv' : ω.E = translate v E := by
    simpa only [X, E, profileCells_diagramProfile] using hv
  obtain ⟨s, hs⟩ := hcol
  let d₀ : ℤ × ℤ := (s - minContent D, s)
  let T := ω.origin D d₀ + v - ((k : ℤ) * r, (k : ℤ) * r)
  have hord : ¬ω.case.IsMixed := by simp [hω.case_a, AttachCase.IsMixed]
  have hspanD := span_eq_of_isConnectedSkew hD
  have hk : k + 1 = SkewGluing.span D := by
    have : minContent D ≤ maxContent D := minContent_le (maxContent_mem hD.2.1)
    dsimp [k]
    omega
  have hmark : ω.v = (-(X.1 : ℤ), q - X.1) := by
    rw [hω.isEmptyMark.2.1, hv', MarkedInner.vH_translate]
    exact vH_profile X
  have horigin (d : ℤ × ℤ) (hd : d ∈ D) {j : ℕ}
      (hj : content d = minContent D + j) :
      ω.origin D d + v = T + powerShift X k j := by
    have hsecond := hs d hd
    have hdf : d.1 = d₀.1 - j := by
      dsimp [d₀]
      unfold content at hj
      omega
    have hc0 : content d₀ = minContent D := by simp [d₀, content]
    have hc := hω.case_a
    apply Prod.ext
    · simp only [T, powerShift, MarkedInner.origin, hc, hj, hc0, add_smul, hmark,
        Prod.fst_add, Prod.fst_sub, hdf, eCell, zsmul_eq_mul]
      dsimp [r]
      ring
    · simp only [T, powerShift, MarkedInner.origin, hc, hj, hc0, add_smul, hmark,
        Prod.snd_add, Prod.snd_sub, hdf, eCell, zsmul_eq_mul]
      dsimp [r]
      ring
  have hcells : ω.compose D = translate T (profileCells (atomPower X k).2) := by
    ext z
    rw [MarkedInner.compose_of_ordinary hD.2.1 hord, power_cells, mem_translate]
    simp only [mem_biUnion, mem_range]
    constructor
    · rintro ⟨d, hd, hz⟩
      have hlo := minContent_le (content_mem_contents hd)
      have hhi := le_maxContent (content_mem_contents hd)
      let j := (content d - minContent D).toNat
      have hje : content d = minContent D + j := by dsimp [j]; omega
      have hj : j < k + 1 := by rw [hk]; omega
      refine ⟨j, hj, ?_⟩
      rw [mem_translate] at hz ⊢
      rw [hv', mem_translate] at hz
      convert hz using 1
      have he := horigin d hd hje
      rw [sub_sub, sub_sub, he]
    · rintro ⟨j, hj, hz⟩
      have hct : minContent D + (j : ℤ) ∈ contents D :=
        (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr (by rw [hk] at hj; constructor <;> omega)
      obtain ⟨d, hd, he⟩ := mem_image.mp hct
      refine ⟨d, hd, ?_⟩
      rw [mem_translate, hv', mem_translate]
      rw [mem_translate] at hz
      convert hz using 1
      rw [sub_sub, sub_sub, horigin d hd he]
  obtain ⟨v', hv'⟩ := (hω.1.isConnectedSkew_compose hD).exists_translate_cells
  have he : translate v' (profileCells (diagramProfile (ω.compose D)).2) =
      translate T (profileCells (atomPower X k).2) := by
    rw [profileCells_diagramProfile, ← hv', hcells]
  exact profileCells_translation_injective _ _ _ _ he

private def repeatedTail (X : ConnectedProfile) (L : List ConnectedProfile) (k : ℕ) :
    List ConnectedProfile := L ++ (List.replicate k (X :: L)).flatten

private theorem fold_repeatedTail (X : ConnectedProfile) (L : List ConnectedProfile) (k : ℕ) :
    atomFold X (repeatedTail X L k) = atomPower (atomFold X L) k := by
  induction k with
  | zero => simp [atomPower, repeatedTail]
  | succ k ih =>
    rw [atomPower, ← ih, atomJoin_atomFold]
    simp only [repeatedTail, List.replicate_succ, List.flatten_cons, List.cons_append]

/-- A column composite has an atom presentation obtained by literally repeating its
inner atom list in row order. -/
theorem column_atom_word {ω : MarkedInner} {D : Diagram} (hω : ω.IsLegalEmpty)
    (hD : IsConnectedSkew D) (hcol : IsColumnDiagram D)
    (X : ConnectedProfile) (L : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hf : atomFold X L = diagramProfile ω.E) :
    ∃ Y M, Y :: M = (List.replicate (SkewGluing.span D) (X :: L)).flatten ∧
      (∀ Z ∈ Y :: M, PositiveBlock Z) ∧ atomFold Y M = diagramProfile (ω.compose D) := by
  let k := SkewGluing.span D - 1
  have hk : k + 1 = SkewGluing.span D := by
    have h := span_eq_of_isConnectedSkew hD
    have := minContent_le (maxContent_mem hD.2.1)
    dsimp [k]
    omega
  refine ⟨X, repeatedTail X L k, ?_, ?_, ?_⟩
  · rw [← hk, List.replicate_succ, List.flatten_cons]
    rfl
  · intro Z hz
    apply hX
    rw [repeatedTail, List.mem_cons, List.mem_append, List.mem_flatten] at hz
    rcases hz with h | h | ⟨K, hK, hZ⟩
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr h)
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hK
      exact hZ
  · rw [fold_repeatedTail, hf, ← diagramProfile_column_power hω hD hcol]

end ColumnPower

/-- Span periodicity for actual legal empty ribbon compositions in the column orientation.
The unfused junction hypotheses are satisfied by column outers. -/
theorem parallel_spans_of_cellSchur_eq {ω η : SkewGluing.MarkedInner} {D C : SkewGluing.Diagram}
    {a b g : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
    (hD : SkewGluing.GaugeExample.IsRibbon D) (hC : SkewGluing.GaugeExample.IsRibbon C)
    (hDb : SkewGluing.span D = b) (hCa : SkewGluing.span C = a)
    (hE : SkewGluing.span ω.E = a * g) (hU : SkewGluing.span η.E = b * g)
    (hF : horizontalEdges D = ∅) (hH : horizontalEdges C = ∅)
    (he : SkewGluing.cellSchur (ω.compose D) = SkewGluing.cellSchur (η.compose C)) :
    ∃ (X U : SkewClassInflation.ConnectedProfile) (L N : List SkewClassInflation.ConnectedProfile),
      (∀ Z ∈ X :: L, AtomInventory.PositiveBlock Z) ∧
      (∀ Z ∈ U :: N, AtomInventory.PositiveBlock Z) ∧
      AtomInventory.atomFold X L = diagramProfile ω.E ∧
      AtomInventory.atomFold U N = diagramProfile η.E ∧
      let w := spanWord X L
      let u := spanWord U N
      ∃ t, 0 < t ∧ w.length = a * t ∧ u.length = b * t ∧
        (∀ x, letter w ((x + t) % w.length) = letter w (x % w.length)) ∧
        (∀ x, letter u ((x + t) % u.length) = letter u (x % u.length)) ∧
        (∀ x, span (letter w) w.length x (x + b * t) = b * g) ∧
        (∀ x, span (letter u) u.length x (x + a * t) = a * g) := by
  obtain ⟨X, L, hX, hfold⟩ := AtomInventory.exists_atom_word (diagramProfile ω.E)
  obtain ⟨U, N, hU', hfold'⟩ := AtomInventory.exists_atom_word (diagramProfile η.E)
  let w := spanWord X L
  let u := spanWord U N
  obtain ⟨hlen, hmax, hsel⟩ := FusedWindowTransfer.window_data_of_cellSchur_eq
    hω hη hD hC he X U L N hX hU' hfold hfold'
  rw [hDb, hCa, hF, hH] at hlen hmax hsel
  have hA : 0 < w.length := by simp [w, spanWord]
  have hB : 0 < u.length := by simp [u, spanWord]
  have getD_sum (v : List ℕ) : (∑ i ∈ range v.length, letter v i) = v.sum := by
    induction v with
    | nil => simp
    | cons x l ih =>
      simp only [letter, List.length_cons, sum_range_succ', List.getD_cons_succ,
        List.getD_cons_zero, List.sum_cons]
      rw [ih, add_comm]
  have hwt := (getD_sum w).trans ((spanWord_profile hω.1.1.1 X L hX hfold).1.trans hE)
  have hut := (getD_sum u).trans ((spanWord_profile hη.1.1.1 U N hU' hfold').1.trans hU)
  have pos {A : SkewClassInflation.ConnectedProfile} {K : List SkewClassInflation.ConnectedProfile}
      (z : ℕ) : 0 < (spanWord A K).getD (z % (spanWord A K).length) 0 := by
    have hi := Nat.mod_lt z (show 0 < (spanWord A K).length by simp [spanWord])
    have hm : (spanWord A K).getD (z % (spanWord A K).length) 0 ∈ spanWord A K := by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    rw [spanWord, List.mem_reverse, List.mem_map] at hm
    obtain ⟨Y, -, hY⟩ := hm
    exact (atomSpan_pos Y).trans_eq hY
  have hg : 0 < g := by
    have h : 0 < ∑ i ∈ range w.length, letter w i := by
      refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr hA, ?_⟩
      simpa only [letter, w, Nat.zero_mod] using pos (A := X) (K := L) 0
    rw [hwt] at h
    exact Nat.pos_of_mul_pos_left h
  have hc : Comparison w u a b g ∅ ∅ :=
    ⟨hA, hB, hg, empty_subset _, empty_subset _, hwt, hut, pos, pos, hlen, hmax, hsel⟩
  exact ⟨X, U, L, N, hX, hU', hfold, hfold', parallel_spans ha hb hcop hc⟩

/-! ### Isolating an extreme affine root -/

open Polynomial

/-- A positive sum of products of split linear factors cannot cancel at an extreme root.
If the product on the right has multiplicity `d` at `r`, every term on the left must
contain at least `d` copies of `X - C r`, provided its other factor is positive at `r`. -/
theorem root_exponent_le {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (S : Finset ι) (r : K) (k : ι → ℕ) (Q : ι → K[X]) (d : ℕ) (P : K[X])
    (hpos : ∀ i ∈ S, 0 < (Q i).eval r)
    (he : ∑ i ∈ S, (X - C r) ^ k i * Q i = (X - C r) ^ d * P) :
    ∀ i ∈ S, d ≤ k i := by
  classical
  intro i hi
  obtain ⟨j, hj, hmin⟩ := exists_min_image S k ⟨i, hi⟩
  let F : K[X] := X - C r
  let m := k j
  by_contra h
  have hmd : m < d := (hmin i hi).trans_lt (lt_of_not_ge h)
  have hcancel : ∑ i ∈ S, F ^ (k i - m) * Q i = F ^ (d - m) * P := by
    apply mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero r))
    rw [Finset.mul_sum, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hmd.le]
    change ∑ i ∈ S, F ^ m * (F ^ (k i - m) * Q i) = F ^ d * P
    rw [← he]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (hmin i hi)]
  have hr : F.eval r = 0 := by simp [F]
  have hv := congrArg (evalRingHom r) hcancel
  simp only [map_sum, map_mul, map_pow, coe_evalRingHom, hr] at hv
  have hd : d - m ≠ 0 := Nat.sub_ne_zero_of_lt hmd
  rw [zero_pow hd, zero_mul] at hv
  have hsum : 0 < ∑ i ∈ S, (0 : K) ^ (k i - m) * (Q i).eval r := by
    refine sum_pos' (fun i hi => mul_nonneg (pow_nonneg le_rfl _) (hpos i hi).le) ⟨j, hj, ?_⟩
    change 0 < (0 : K) ^ (m - m) * (Q j).eval r
    simpa using hpos j hj
  exact hsum.ne' hv

/-- The pole comparison for one top-polynomial class. At an extreme root, all the other
active factors have positive values. The supremum of class overcounts is therefore zero. -/
theorem extreme_class_no_overcount {K ι κ : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [DecidableEq κ] (S : Finset ι) (classes : Finset κ) {j : κ}
    (hj : j ∈ classes) (roots : κ → K) (k : ι → κ → ℕ) (d : κ → ℕ)
    (weight : ι → K) (rhs : K[X])
    (hroot : ∀ i ∈ classes.erase j, roots i < roots j)
    (hpos : ∀ i ∈ S, 0 < weight i)
    (he : ∑ i ∈ S, C (weight i) * ∏ h ∈ classes, (X - C (roots h)) ^ k i h =
      (X - C (roots j)) ^ d j * rhs) : ∀ i ∈ S, d j ≤ k i j := by
  let Q := fun i => C (weight i) * ∏ h ∈ classes.erase j, (X - C (roots h)) ^ k i h
  refine root_exponent_le S (roots j) (k · j) Q (d j) rhs ?_ ?_
  · intro i hi
    change 0 < eval (roots j) (C (weight i) *
      ∏ h ∈ classes.erase j, (X - C (roots h)) ^ k i h)
    change 0 < evalRingHom (roots j) (C (weight i) *
      ∏ h ∈ classes.erase j, (X - C (roots h)) ^ k i h)
    simp only [map_mul, map_prod, map_pow, map_sub, coe_evalRingHom, eval_C, eval_X]
    exact mul_pos (hpos i hi) (prod_pos fun h hh => pow_pos (sub_pos.mpr (hroot h hh)) _)
  · rw [← he]
    refine sum_congr rfl fun i _ => ?_
    unfold Q
    rw [← mul_prod_erase _ _ hj]
    ac_rfl

/-! ### The full normalized maximizing-window sum -/

section WindowProducts

open SkewClassInflation (ConnectedProfile)
open SkewJacobiNegative SkewJacobiNegative.GeneralHessenberg
open AtomInventory AtomInventoryWindows

/-- The maximizing-window products, not merely their leading terms, agree for equal Schur
functions. -/
theorem maximizing_products_eq (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (he : atomSchur (atomFold X L) = atomSchur (atomFold Y M)) (t : ℕ)
    (ht : t + 1 ≤ L.length + 1) :
    ∑ i ∈ maxWin (X :: L) t, sel (X :: L) (t + 1) i =
      ∑ i ∈ maxWin (Y :: M) t, sel (Y :: M) (t + 1) i := by
  have hi := atom_inventory X Y L M hX hY he
  have hlen := congrArg Multiset.card hi
  simp only [Multiset.coe_card, List.length_map, List.length_cons] at hlen
  have ht' : t + 1 ≤ M.length + 1 := by omega
  obtain ⟨v, μ, hv⟩ := exists_isSel (X :: L) t (by simpa using ht)
  obtain ⟨v', μ', hv'⟩ := exists_isSel (Y :: M) t (by simpa using ht')
  have hM := (window_inventory X Y L M hX hY he t ht v v' μ μ' hv hv').1
  have hpos : 0 < Mx ((X :: L).map spN) (t + 1) := (window_lead X L hX t ht v μ hv).1
  let k : ℕ+ := ⟨_, hpos⟩
  have hBd₁ : Bd ((X :: L).map spN) t ≤ (k : ℕ) := by
    rw [Bd_eq (by simpa using ht)]
    exact le_rfl
  have hBd₂ : Bd ((Y :: M).map spN) t ≤ (k : ℕ) := by
    rw [Bd_eq (by simpa using ht'), ← hM]
    exact le_rfl
  have hrows : rowSum (X :: L) = rowSum (Y :: M) := by
    rw [← atomFold_rows, ← atomFold_rows]
    exact BetaDiagram.row_count_of_schur_eq _ _ he
  have h₁ := pderiv_hc_window X L t (by omega) k hBd₁
  have h₂ := pderiv_hc_window Y M t (by omega) k hBd₂
  rw [← schur_atomFold, hrows, he, schur_atomFold] at h₁
  have hsum := mul_left_cancel₀ (neg_one_pow_ne_zero t) (h₁.symm.trans h₂)
  change coefSum (X :: L) t (Mx ((X :: L).map spN) (t + 1)) =
    coefSum (Y :: M) t (Mx ((X :: L).map spN) (t + 1)) at hsum
  rw [coefSum_eq_sum, hM, coefSum_eq_sum] at hsum
  exact hsum

/-- The normalized top polynomial, viewed in the fraction field of complete generators. -/
noncomputable def normalTop (Z : ConnectedProfile) : FractionRing CompleteRing :=
  algebraMap CompleteRing (FractionRing CompleteRing) (topPoly Z) /
    algebraMap CompleteRing (FractionRing CompleteRing) (kk Z)

private theorem kk_map_ne_zero (Z : ConnectedProfile) (hZ : PositiveBlock Z) :
    algebraMap CompleteRing (FractionRing CompleteRing) (kk Z) ≠ 0 :=
  fun h => kk_ne_zero Z hZ ((IsFractionRing.injective CompleteRing _)
    (h.trans (map_zero _).symm))

private theorem normalTop_div_mul_cancel (Z : ConnectedProfile) (hZ : PositiveBlock Z) :
    algebraMap CompleteRing (FractionRing CompleteRing) (kk Z) * normalTop Z =
      algebraMap CompleteRing (FractionRing CompleteRing) (topPoly Z) := by
  unfold normalTop
  rw [mul_comm, div_mul_cancel₀ _ (kk_map_ne_zero Z hZ)]

private theorem map_sel (ℓ : List ConnectedProfile) (m a : ℕ)
    (hℓ : ∀ Z ∈ ℓ, PositiveBlock Z) :
    algebraMap CompleteRing (FractionRing CompleteRing) (sel ℓ m a) =
      algebraMap CompleteRing (FractionRing CompleteRing) (ℓ.map kk).prod *
        (((ℓ.take a ++ ℓ.drop (a + m)).map normalTop).prod) := by
  induction ℓ generalizing a m with
  | nil => simp [sel]
  | cons Z ℓ ih =>
    have hZ := hℓ Z (List.mem_cons_self ..)
    have hℓ' : ∀ A ∈ ℓ, PositiveBlock A := fun A hA => hℓ A (List.mem_cons_of_mem _ hA)
    cases a with
    | zero =>
      cases m with
      | zero =>
        rw [sel_cons_zero_zero, map_mul, ih 0 0 hℓ']
        simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_zero,
          List.map_cons, List.prod_cons, map_mul]
        rw [← normalTop_div_mul_cancel Z hZ]
        ac_rfl
      | succ m =>
        rw [sel_cons_zero_succ, map_mul, ih m 0 hℓ']
        simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_succ_cons,
          List.map_cons, List.prod_cons, map_mul]
        ac_rfl
    | succ a =>
      rw [sel_cons_succ, map_mul, ih m a hℓ']
      rw [show a.succ + m = (a + m).succ by omega]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.map_cons,
        List.prod_cons, map_mul]
      rw [← normalTop_div_mul_cancel Z hZ]
      ac_rfl

private theorem kk_product_map_ne_zero (ℓ : List ConnectedProfile)
    (hℓ : ∀ Z ∈ ℓ, PositiveBlock Z) :
    algebraMap CompleteRing (FractionRing CompleteRing) (ℓ.map kk).prod ≠ 0 := by
  induction ℓ with
  | nil => simp
  | cons Z ℓ ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    exact mul_ne_zero (kk_map_ne_zero Z (hℓ Z (List.mem_cons_self ..)))
      (ih fun A hA => hℓ A (List.mem_cons_of_mem _ hA))

set_option maxHeartbeats 1000000 in
/-- After dividing out the common product of top coefficients, the full maximizing sums
are the sums of products of normalized top polynomials outside each window. -/
theorem normalized_maximizing_products_eq (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (he : atomSchur (atomFold X L) = atomSchur (atomFold Y M)) (t : ℕ) (ht : t + 1 ≤ L.length + 1) :
    (∑ i ∈ maxWin (X :: L) t,
      (((X :: L).take i ++ (X :: L).drop (i + (t + 1))).map normalTop).prod) =
      ∑ i ∈ maxWin (Y :: M) t,
        (((Y :: M).take i ++ (Y :: M).drop (i + (t + 1))).map normalTop).prod := by
  have hinv := atom_inventory X Y L M hX hY he
  have hmap (l : List ConnectedProfile) : l.map kk = l.map (fun Z => kkD (atomData Z)) :=
    List.map_congr_left fun Z _ => kk_eq_kkD Z
  have hK' : ((X :: L).map kk).prod = ((Y :: M).map kk).prod :=
    (congrArg List.prod (hmap (X :: L))).trans
      ((prod_of_atomData kkD _ _ hinv).trans (congrArg List.prod (hmap (Y :: M))).symm)
  have hs := congrArg (algebraMap CompleteRing (FractionRing CompleteRing))
    (maximizing_products_eq X Y L M hX hY he t ht)
  rw [map_sum, map_sum] at hs
  simp only [map_sel _ _ _ hX, map_sel _ _ _ hY, ← Finset.mul_sum, hK'] at hs
  exact mul_left_cancel₀ (kk_product_map_ne_zero _ hY) hs

/-- The correction in a normalized top polynomial `h_s + c`. -/
noncomputable def correction (Z : ConnectedProfile) : FractionRing CompleteRing :=
  algebraMap CompleteRing (FractionRing CompleteRing) (restPoly Z) /
    algebraMap CompleteRing (FractionRing CompleteRing) (kk Z)

/-- A positive-block normalized top polynomial is monic and affine in its own top generator. -/
theorem normalTop_eq_affine (Z : ConnectedProfile) (hZ : PositiveBlock Z) :
    normalTop Z = algebraMap CompleteRing (FractionRing CompleteRing) (MvPolynomial.X (sp Z)) +
      correction Z := by
  unfold normalTop correction
  conv_lhs => rw [topPoly_eq Z]
  rw [map_add, map_mul, add_div, mul_comm (algebraMap _ _ (kk Z)),
    mul_div_cancel_right₀ _ (kk_map_ne_zero Z hZ)]

private theorem kk_not_dvd_by_top (Z : ConnectedProfile) (hZ : PositiveBlock Z) :
    ¬topPoly Z ∣ kk Z := by
  intro h
  have hdeg := MvPolynomial.totalDegree_le_of_dvd_of_isDomain h (kk_ne_zero Z hZ)
  have hlt := totalDegree_pderiv_le (sp Z) (topPoly Z)
  change (kk Z).totalDegree ≤ (topPoly Z).totalDegree - 1 at hlt
  rw [topPoly_totalDegree] at hdeg hlt
  omega

/-- Distinct actual top-polynomial classes of the same span have distinct corrections.
The proof uses primality, not algebraic independence of the corrections. -/
theorem correction_ne_of_atomData_ne {X Y : ConnectedProfile} (hX : PositiveBlock X)
    (hY : PositiveBlock Y) (hsp : sp X = sp Y) (hne : atomData X ≠ atomData Y) :
    correction X ≠ correction Y := by
  intro he
  have hn : normalTop X = normalTop Y := by
    rw [normalTop_eq_affine X hX, normalTop_eq_affine Y hY, he, hsp]
  unfold normalTop at hn
  have hcross := (div_eq_div_iff (kk_map_ne_zero X hX) (kk_map_ne_zero Y hY)).mp hn
  rw [← map_mul, ← map_mul] at hcross
  have eqmul := (IsFractionRing.injective CompleteRing (FractionRing CompleteRing)) hcross
  have hd : topPoly X ∣ topPoly Y * kk X := ⟨kk Y, eqmul.symm⟩
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp (topPoly_irreducible X hX)
  have hab := (hp.dvd_mul.mp hd).resolve_right (kk_not_dvd_by_top X hX)
  exact hne (atomData_eq_of_associated X Y hX hY
    ((topPoly_irreducible X hX).associated_of_dvd (topPoly_irreducible Y hY) hab))

private theorem not_mem_vars_of_pderiv_zero {p : CompleteRing} {i : ℕ+}
    (h : MvPolynomial.pderiv i p = 0) : i ∉ p.vars := by
  classical
  intro hi
  obtain ⟨d, hd, hid⟩ := (MvPolynomial.mem_vars_iff_mem_support _).mp hi
  let m := d - Finsupp.single i 1
  have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hid)
  have he : m + Finsupp.single i 1 = d := by
    ext j
    by_cases hji : j = i
    · subst j
      simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · have hz : Finsupp.single i (1 : ℕ) j = 0 := Finsupp.single_eq_of_ne hji
      simp [m, hz]
  have hc := MvPolynomial.coeff_pderiv (i := i) p m
  rw [h, he] at hc
  have hcoeff : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  exact (mul_ne_zero hcoeff (by positivity : (m i : ℚ) + 1 ≠ 0)) (by simpa using hc.symm)

/-- Both coefficient polynomials of the monic affine normalization only use smaller indices. -/
theorem coeff_vars_lt (Z : ConnectedProfile) :
    (∀ i ∈ (kk Z).vars, i < sp Z) ∧ (∀ i ∈ (restPoly Z).vars, i < sp Z) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · exact lt_of_not_ge (fun h => not_mem_vars_of_pderiv_zero
      (noVar_kk Z i (show spN Z ≤ (i : ℕ) from h)) hi)
  · exact lt_of_not_ge (fun h => not_mem_vars_of_pderiv_zero
      (noVar_restPoly Z i (show spN Z ≤ (i : ℕ) from h)) hi)

/-! The coefficient field is ordered by the sign of the last nonzero monomial.
This orders higher generators above the lower ones without numerical specialization. -/

private abbrev K := FractionRing CompleteRing
private noncomputable abbrev toCoeff := algebraMap CompleteRing K
private noncomputable abbrev lc (p : CompleteRing) : ℚ := revLex.leadingCoeff p

private theorem lc_neg (p : CompleteRing) : lc (-p) = -lc p := revLex.leadingCoeff_neg

private theorem lc_mul (p q : CompleteRing) : lc (p * q) = lc p * lc q :=
  revLex.leadingCoeff_mul

private theorem lc_add_of_lt {p q : CompleteRing}
    (h : revLex.toSyn (revLex.degree q) < revLex.toSyn (revLex.degree p)) :
    lc (p + q) = lc p := revLex.leadingCoeff_add_of_lt h

private theorem lc_add_nonneg {p q : CompleteRing} (hp : 0 ≤ lc p) (hq : 0 ≤ lc q) :
    0 ≤ lc (p + q) := by
  by_cases hp0 : p = 0
  · simpa only [hp0, zero_add] using hq
  rcases lt_trichotomy (revLex.toSyn (revLex.degree p)) (revLex.toSyn (revLex.degree q))
    with h | h | h
  · rw [add_comm, lc_add_of_lt h]
    exact hq
  · have he := revLex.toSyn.injective h
    have hp' : 0 < lc p := hp.lt_of_ne' (MonomialOrder.leadingCoeff_ne_zero_iff.mpr hp0)
    have hc : (p + q).coeff (revLex.degree p) = lc p + lc q := by
      rw [AddMonoidAlgebra.coeff_add]
      change p.coeff (revLex.degree p) + q.coeff (revLex.degree p) =
        p.coeff (revLex.degree p) + q.coeff (revLex.degree q)
      rw [he]
    have hpos : 0 < (p + q).coeff (revLex.degree p) := hc ▸ add_pos_of_pos_of_nonneg hp' hq
    have hlo := revLex.le_degree (MvPolynomial.mem_support_iff.mpr hpos.ne')
    have hhi := revLex.degree_add_le (f := p) (g := q)
    rw [← h, sup_idem] at hhi
    have hd := revLex.toSyn.injective (le_antisymm hhi hlo)
    change 0 ≤ (p + q).coeff (revLex.degree (p + q))
    rw [hd]
    exact hpos.le
  · rw [lc_add_of_lt h]
    exact hp

private def coeffNonneg (x : K) : Prop :=
  ∃ p q : CompleteRing, 0 ≤ lc p ∧ 0 < lc q ∧ x = toCoeff p / toCoeff q

private theorem coeff_nonzero {p : CompleteRing} (hp : lc p ≠ 0) : toCoeff p ≠ 0 :=
  fun h => hp (MonomialOrder.leadingCoeff_eq_zero_iff.mpr
    ((IsFractionRing.injective CompleteRing K) (h.trans (map_zero _).symm)))

private theorem coeff_rep (x : K) :
    ∃ p q : CompleteRing, 0 < lc q ∧ x = toCoeff p / toCoeff q := by
  obtain ⟨p, q, hq, hx⟩ := IsFractionRing.div_surjective CompleteRing x
  have hqn : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hq' : lc q ≠ 0 := MonomialOrder.leadingCoeff_ne_zero_iff.mpr hqn
  rcases lt_or_gt_of_ne hq' with h | h
  · refine ⟨-p, -q, ?_, ?_⟩
    · rw [lc_neg]
      exact neg_pos.mpr h
    · simpa only [map_neg, neg_div_neg_eq] using hx.symm
  · exact ⟨p, q, h, hx.symm⟩

private theorem coeff_sign {x : K} {p q : CompleteRing} (hq : 0 < lc q)
    (hx : x = toCoeff p / toCoeff q) : coeffNonneg x ↔ 0 ≤ lc p := by
  constructor
  · rintro ⟨P, Q, hP, hQ, hX⟩
    have hh := (div_eq_div_iff (coeff_nonzero hq.ne') (coeff_nonzero hQ.ne')).mp (hx.symm.trans hX)
    rw [← map_mul, ← map_mul] at hh
    have ee := congrArg lc ((IsFractionRing.injective CompleteRing K) hh)
    change lc (p * Q) = lc (P * q) at ee
    simp only [lc_mul] at ee
    have hprod : 0 ≤ lc p * lc Q := by rw [ee]; exact mul_nonneg hP hq.le
    exact nonneg_of_mul_nonneg_left hprod hQ
  · exact fun hp => ⟨p, q, hp, hq, hx⟩

private noncomputable def coeffCone : RingCone K where
  carrier := {x | coeffNonneg x}
  zero_mem' := ⟨0, 1, by simp, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨p, q, hp, hq, rfl⟩ ⟨P, Q, hP, hQ, rfl⟩
    refine ⟨p * Q + P * q, q * Q, lc_add_nonneg ?_ ?_, ?_, ?_⟩
    · rw [lc_mul]
      exact mul_nonneg hp hQ.le
    · rw [lc_mul]
      exact mul_nonneg hP hq.le
    · rw [lc_mul]
      exact mul_pos hq hQ
    · simp only [map_add, map_mul]
      simpa only [mul_comm (toCoeff P) (toCoeff q)] using
        div_add_div (toCoeff p) (toCoeff P) (coeff_nonzero hq.ne') (coeff_nonzero hQ.ne')
  mul_mem' := by
    rintro x y ⟨p, q, hp, hq, rfl⟩ ⟨P, Q, hP, hQ, rfl⟩
    refine ⟨p * P, q * Q, ?_, ?_, ?_⟩
    · rw [lc_mul]
      exact mul_nonneg hp hP
    · rw [lc_mul]
      exact mul_pos hq hQ
    · simp only [map_mul]
      exact div_mul_div_comm _ _ _ _
  eq_zero_of_mem_of_neg_mem' := by
    rintro x ⟨p, q, hp, hq, hx⟩ hn
    have hnx : -x = toCoeff (-p) / toCoeff q := by rw [hx, map_neg, neg_div]
    have hn' := (coeff_sign hq hnx).mp hn
    rw [lc_neg] at hn'
    have hp0 := MonomialOrder.leadingCoeff_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp hn') hp)
    rw [hx, hp0, map_zero, zero_div]

private theorem coeffCone_total : HasMemOrNegMem coeffCone where
  mem_or_neg_mem x := by
    obtain ⟨p, q, hq, hx⟩ := coeff_rep x
    rcases le_total 0 (lc p) with h | h
    · exact Or.inl ⟨p, q, h, hq, hx⟩
    · refine Or.inr ⟨-p, q, ?_, hq, ?_⟩
      · rwa [lc_neg, neg_nonneg]
      · rw [hx, map_neg, neg_div]

/-- The order on the rational function field induced by the reverse-lexicographic leading term. -/
@[instance_reducible] noncomputable def coeffOrder : LinearOrder K := by
  classical
  letI := coeffCone_total
  exact LinearOrder.mkOfAddGroupCone coeffCone

/-- The coefficient order is compatible with the ring operations. -/
theorem coeffOrdered : @IsOrderedRing K _ coeffOrder.toPartialOrder :=
  IsOrderedRing.mkOfCone coeffCone

/-- The normalized actual top factors are positive in the reverse-lexicographic field. -/
theorem normalTop_pos (Z : ConnectedProfile) (hZ : PositiveBlock Z) :
    @LT.lt K coeffOrder.toLT 0 (normalTop Z) := by
  let _ : LinearOrder K := coeffOrder
  have : IsOrderedRing K := coeffOrdered
  have hl : lc (topPoly Z) = lc (kk Z) := (degree_topPoly Z (kk_ne_zero Z hZ)).2
  have hkn : lc (kk Z) ≠ 0 := MonomialOrder.leadingCoeff_ne_zero_iff.mpr (kk_ne_zero Z hZ)
  have hn : normalTop Z ≠ 0 := div_ne_zero
    (fun h => topPoly_ne_zero Z ((IsFractionRing.injective CompleteRing K)
      (h.trans (map_zero _).symm))) (kk_map_ne_zero Z hZ)
  refine lt_of_le_of_ne ?_ hn.symm
  change normalTop Z - 0 ∈ coeffCone
  rw [sub_zero]
  rcases lt_or_gt_of_ne hkn with h | h
  · refine ⟨-topPoly Z, -kk Z, ?_, ?_, ?_⟩
    · rw [lc_neg, hl]
      exact (neg_pos.mpr h).le
    · rw [lc_neg]
      exact neg_pos.mpr h
    · simp only [normalTop, map_neg, neg_div_neg_eq]
  · exact ⟨topPoly Z, kk Z, by rw [hl]; exact h.le, h, rfl⟩

private noncomputable def peakMap (s : ℕ+) : CompleteRing →+* K[X] :=
  MvPolynomial.eval₂Hom (C.comp (toCoeff.comp MvPolynomial.C))
    (fun i => if i = s then X else C (toCoeff (MvPolynomial.X i)))

private theorem peakMap_const_of_absent (s : ℕ+) (p : CompleteRing) (h : s ∉ p.vars) :
    peakMap s p = C (toCoeff p) := by
  unfold peakMap
  let f := toCoeff.comp MvPolynomial.C
  change MvPolynomial.eval₂ (C.comp f)
    (fun i => if i = s then X else C (toCoeff (MvPolynomial.X i))) p = C (toCoeff p)
  calc
    _ = MvPolynomial.eval₂ (C.comp f) (fun i => C (toCoeff (MvPolynomial.X i))) p := by
      apply MvPolynomial.eval₂_congr
      intro i w hi hw
      have hn : i ≠ s := fun he => h (he ▸ (MvPolynomial.mem_vars_iff_mem_support _).mpr
        ⟨w, MvPolynomial.mem_support_iff.mpr hw, hi⟩)
      rw [ite_eq_right hn]
    _ = _ := by
      change MvPolynomial.eval₂ ((C.comp toCoeff).comp MvPolynomial.C)
        ((C.comp toCoeff) ∘ MvPolynomial.X) p = (C.comp toCoeff) p
      rw [← MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eta]

private theorem peakMap_kk (s : ℕ+) (Z : ConnectedProfile) (h : sp Z ≤ s) :
    peakMap s (kk Z) = C (toCoeff (kk Z)) :=
  peakMap_const_of_absent _ _ (fun hi => ((coeff_vars_lt Z).1 _ hi).not_ge h)

private noncomputable def peakFactor (s : ℕ+) (Z : ConnectedProfile) : K[X] :=
  if sp Z = s then X + C (correction Z) else C (normalTop Z)

private theorem peakMap_top (s : ℕ+) (Z : ConnectedProfile) (hZ : PositiveBlock Z) (h : sp Z ≤ s) :
    peakMap s (topPoly Z) = C (toCoeff (kk Z)) * peakFactor s Z := by
  have hk := peakMap_kk s Z h
  have hr := peakMap_const_of_absent s (restPoly Z)
    (fun hi => ((coeff_vars_lt Z).2 _ hi).not_ge h)
  have hx : peakMap s (MvPolynomial.X (sp Z)) =
      if sp Z = s then X else C (toCoeff (MvPolynomial.X (sp Z))) := by
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hmul : C (toCoeff (kk Z)) * C (correction Z) = C (toCoeff (restPoly Z)) := by
    rw [← map_mul]
    congr 1
    change toCoeff (kk Z) * (toCoeff (restPoly Z) / toCoeff (kk Z)) = toCoeff (restPoly Z)
    rw [mul_comm, div_mul_cancel₀ _ (kk_map_ne_zero Z hZ)]
  rw [topPoly_eq, map_add, map_mul, hk, hx, hr, peakFactor]
  by_cases hh : sp Z = s
  · rw [ite_eq_left hh, ite_eq_left hh, mul_add, hmul]
  · rw [ite_eq_right hh, ite_eq_right hh, normalTop_eq_affine Z hZ, map_add, mul_add, hmul]

/-! At the highest remaining span, use the largest root rather than the smallest one.
Every other active factor is then positive at the pivot; no parity balance of the
same-span exponents is required. -/

private theorem exists_positive_pivot [DecidableEq ConnectedProfile]
    (T : Finset ConnectedProfile) (hT : T.Nonempty)
    (hpos : ∀ Z ∈ T, PositiveBlock Z) (hinj : (T : Set ConnectedProfile).InjOn atomData) :
    ∃ J ∈ T, (∀ Z ∈ T, sp Z ≤ sp J) ∧
      peakFactor (sp J) J = X - C (-correction J) ∧
      ∀ Z ∈ T.erase J, @LT.lt K coeffOrder.toLT 0
        ((peakFactor (sp J) Z).eval (-correction J)) := by
  classical
  let _ : LinearOrder K := coeffOrder
  have : IsOrderedRing K := coeffOrdered
  obtain ⟨I, hI, hmax⟩ := exists_max_image T sp hT
  let U := T.filter (fun Z => sp Z = sp I)
  have hU : U.Nonempty := ⟨I, mem_filter.mpr ⟨hI, rfl⟩⟩
  obtain ⟨J, hJ', hJmax⟩ := exists_max_image U (fun Z => -correction Z) hU
  obtain ⟨hJ, hsp⟩ := mem_filter.mp hJ'
  refine ⟨J, hJ, fun Z hZ => hsp ▸ hmax Z hZ, ?_, ?_⟩
  · rw [peakFactor, ite_eq_left rfl, map_neg, sub_neg_eq_add]
  · intro Z hZ'
    obtain ⟨hne, hZ⟩ := mem_erase.mp hZ'
    by_cases he : sp Z = sp J
    · have hZU : Z ∈ U := mem_filter.mpr ⟨hZ, he.trans hsp⟩
      have hc := correction_ne_of_atomData_ne (hpos Z hZ) (hpos J hJ) he
        (fun h => hne (hinj hZ hJ h))
      have hlt : -correction Z < -correction J := lt_of_le_of_ne (hJmax Z hZU)
        (fun h => hc (neg_injective h))
      rw [peakFactor, ite_eq_left he, eval_add, eval_X, eval_C]
      exact sub_pos.mpr hlt |>.trans_eq (by rw [sub_neg_eq_add])
    · rw [peakFactor, ite_eq_right he, eval_C]
      exact normalTop_pos Z (hpos Z hZ)

/-- The window monomial grouped by actual atom class, before dividing out the corners. -/
noncomputable def classMonomial (T : Finset ConnectedProfile)
    (total outside : ConnectedProfile → ℕ) : CompleteRing :=
  ∏ Z ∈ T, topPoly Z ^ outside Z * kk Z ^ (total Z - outside Z)

private theorem classMonomial_ne_zero (T : Finset ConnectedProfile) (total outside)
    (hpos : ∀ Z ∈ T, PositiveBlock Z) : classMonomial T total outside ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro Z hZ
  exact mul_ne_zero (pow_ne_zero _ (topPoly_ne_zero Z))
    (pow_ne_zero _ (kk_ne_zero Z (hpos Z hZ)))

private theorem peakMap_classMonomial {T : Finset ConnectedProfile} {s : ℕ+}
    (hpos : ∀ Z ∈ T, PositiveBlock Z) (hsp : ∀ Z ∈ T, sp Z ≤ s)
    (total outside : ConnectedProfile → ℕ) (hbound : ∀ Z ∈ T, outside Z ≤ total Z) :
    peakMap s (classMonomial T total outside) =
      (∏ Z ∈ T, C (toCoeff (kk Z)) ^ total Z) * (∏ Z ∈ T, peakFactor s Z ^ outside Z) := by
  unfold classMonomial
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun Z hZ => ?_
  rw [map_mul, map_pow, map_pow, peakMap_top s Z (hpos Z hZ) (hsp Z hZ), peakMap_kk s Z (hsp Z hZ),
    mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le (hbound Z hZ)]

private theorem actual_class_pivot {ι : Type*} (S : Finset ι)
    (T : Finset ConnectedProfile) (hT : T.Nonempty)
    (hpos : ∀ Z ∈ T, PositiveBlock Z) (hinj : (T : Set ConnectedProfile).InjOn atomData)
    (total d : ConnectedProfile → ℕ) (outside : ι → ConnectedProfile → ℕ) (c : ℚ)
    (hbound : ∀ i ∈ S, ∀ Z ∈ T, outside i Z ≤ total Z)
    (hd : ∀ Z ∈ T, d Z ≤ total Z)
    (he : ∑ i ∈ S, classMonomial T total (outside i) =
      MvPolynomial.C c * classMonomial T total d) :
    ∃ J ∈ T, ∀ i ∈ S, d J ≤ outside i J := by
  classical
  obtain ⟨J, hJ, hspan, hJroot, hothers⟩ := exists_positive_pivot T hT hpos hinj
  let s := sp J
  let r := -correction J
  let F := fun Z => peakFactor s Z
  let D := ∏ Z ∈ T, C (toCoeff (kk Z)) ^ total Z
  let A := fun i => ∏ Z ∈ T, F Z ^ outside i Z
  let B := ∏ Z ∈ T, F Z ^ d Z
  let C' := peakMap s (MvPolynomial.C c)
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun Z hZ =>
    pow_ne_zero _ (C_ne_zero.mpr (kk_map_ne_zero Z (hpos Z hZ)))
  have hproject : ∑ i ∈ S, A i = C' * B := by
    have h := congrArg (peakMap s) he
    rw [map_sum, map_mul, peakMap_classMonomial hpos hspan total d hd] at h
    have hp : ∑ i ∈ S, (peakMap s) (classMonomial T total (outside i)) =
        ∑ i ∈ S, D * A i := by
      refine sum_congr rfl fun i hi => ?_
      exact peakMap_classMonomial hpos hspan total _ (hbound i hi)
    rw [hp, ← mul_sum] at h
    apply mul_left_cancel₀ hD
    exact h.trans (by change C' * (D * B) = D * (C' * B); ac_rfl)
  let Q := fun i => ∏ Z ∈ T.erase J, F Z ^ outside i Z
  let P := C' * ∏ Z ∈ T.erase J, F Z ^ d Z
  have hsum : ∑ i ∈ S, (X - C r) ^ outside i J * Q i = (X - C r) ^ d J * P := by
    have hA (i : ι) : A i = (X - C r) ^ outside i J * Q i := by
      unfold A Q
      rw [← mul_prod_erase _ _ hJ]
      change F J ^ outside i J * _ = _
      rw [show F J = X - C r from hJroot]
    have hB : C' * B = (X - C r) ^ d J * P := by
      unfold B P
      rw [← mul_prod_erase _ _ hJ, show F J = X - C r from hJroot]
      ac_rfl
    exact (sum_congr rfl fun i _ => (hA i).symm).trans (hproject.trans hB)
  let _ : LinearOrder K := coeffOrder
  have : IsOrderedRing K := coeffOrdered
  refine ⟨J, hJ, root_exponent_le S r (fun i => outside i J) Q (d J) P ?_ hsum⟩
  intro i _
  show 0 < evalRingHom r (∏ Z ∈ T.erase J, F Z ^ outside i Z)
  rw [map_prod]
  exact prod_pos fun Z hZ => by
    rw [map_pow]
    exact pow_pos (hothers Z hZ) _

/-- Finite pole elimination for actual atom classes. The balance premise is the implication
from a one-sided bound to equality supplied by cyclic averaging, not class-window invariance. -/
theorem actual_class_exponents_eq {ι : Type*} (S : Finset ι)
    (T : Finset ConnectedProfile) (hpos : ∀ Z ∈ T, PositiveBlock Z)
    (hinj : (T : Set ConnectedProfile).InjOn atomData)
    (total d : ConnectedProfile → ℕ) (outside : ι → ConnectedProfile → ℕ) (c : ℚ)
    (hbound : ∀ i ∈ S, ∀ Z ∈ T, outside i Z ≤ total Z)
    (hd : ∀ Z ∈ T, d Z ≤ total Z)
    (hbalance : ∀ Z ∈ T, (∀ i ∈ S, d Z ≤ outside i Z) → ∀ i ∈ S, outside i Z = d Z)
    (he : ∑ i ∈ S, classMonomial T total (outside i) =
      MvPolynomial.C c * classMonomial T total d) :
    ∀ Z ∈ T, ∀ i ∈ S, outside i Z = d Z := by
  classical
  induction T using Finset.strongInductionOn
  next T ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨J, hJ, hle⟩ := actual_class_pivot S T hT hpos hinj total d outside c hbound hd he
      have hJall := hbalance J hJ hle
      let Q := topPoly J ^ d J * kk J ^ (total J - d J)
      have hQ : Q ≠ 0 := mul_ne_zero (pow_ne_zero _ (topPoly_ne_zero J))
        (pow_ne_zero _ (kk_ne_zero J (hpos J hJ)))
      have hcanon (i : ι) (hi : i ∈ S) :
          classMonomial T total (outside i) = Q * classMonomial (T.erase J) total (outside i) := by
        unfold classMonomial
        rw [← mul_prod_erase _ _ hJ, hJall i hi]
      have hb : classMonomial T total d = Q * classMonomial (T.erase J) total d :=
        (mul_prod_erase _ _ hJ).symm
      have hs : ∑ i ∈ S, classMonomial (T.erase J) total (outside i) =
          MvPolynomial.C c * classMonomial (T.erase J) total d := by
        apply mul_left_cancel₀ hQ
        rw [mul_sum, ← mul_left_comm, ← hb]
        exact (sum_congr rfl fun i hi => (hcanon i hi).symm).trans he
      have hsub : T.erase J ⊆ T := erase_subset _ _
      have h' := ih (T.erase J) (erase_ssubset hJ)
        (fun Z hZ => hpos Z (hsub hZ)) (hinj.mono hsub)
        (fun i hi Z hZ => hbound i hi Z (hsub hZ)) (fun Z hZ => hd Z (hsub hZ))
        (fun Z hZ => hbalance Z (hsub hZ)) hs
      intro Z hZ i hi
      by_cases e : Z = J
      · subst Z
        exact hJall i hi
      · exact h' Z (mem_erase.mpr ⟨e, hZ⟩) i hi
    · simp [not_nonempty_iff_eq_empty.mp hT]

/-- The multiplicity of a top-polynomial class in a profile list. -/
noncomputable def classCount (w : List ConnectedProfile) (C : ℕ × ℤ × CompleteRing) : ℕ :=
  (w.map atomData : Multiset (ℕ × ℤ × CompleteRing)).count C

private theorem sel_eq_split_products (w : List ConnectedProfile) (a j : ℕ) :
    sel w j a = (((w.take a ++ w.drop (a + j)).map topPoly).prod) *
      ((((w.drop a).take j).map kk).prod) := by
  induction w generalizing a j with
  | nil => simp [sel]
  | cons Z w ih =>
    cases a with
    | zero =>
      cases j with
      | zero => simp [sel, sel_zero]
      | succ j =>
        rw [sel_cons_zero_succ, ih 0 j]
        simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_zero,
          List.drop_succ_cons, List.take_succ_cons, List.map_cons, List.prod_cons]
        ac_rfl
    | succ a =>
      rw [sel_cons_succ, ih a j, show a.succ + j = (a + j).succ by omega]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.map_cons,
        List.prod_cons, mul_assoc]

theorem classCount_append (w u : List ConnectedProfile) (C : ℕ × ℤ × CompleteRing) :
    classCount (w ++ u) C = classCount w C + classCount u C := by
  classical
  unfold classCount
  rw [List.map_append, ← Multiset.coe_add, Multiset.count_add]

theorem classCount_window_add (w : List ConnectedProfile) (a j : ℕ)
    (C : ℕ × ℤ × CompleteRing) :
    classCount (w.take a ++ w.drop (a + j)) C + classCount ((w.drop a).take j) C =
      classCount w C := by
  rw [classCount_append, add_assoc, add_comm (classCount (w.drop (a + j)) C),
    ← classCount_append, ← List.drop_drop (j := a) (i := j), List.take_append_drop,
    ← classCount_append, List.take_append_drop]

theorem product_by_class (T : Finset ConnectedProfile) (w : List ConnectedProfile)
    (hinj : (T : Set ConnectedProfile).InjOn atomData)
    (hT : ∀ Z ∈ w, atomData Z ∈ T.image atomData)
    (f : (ℕ × ℤ × CompleteRing) → CompleteRing) :
    (w.map (fun Z => f (atomData Z))).prod =
      ∏ Z ∈ T, f (atomData Z) ^ classCount w (atomData Z) := by
  classical
  have hsub : (w.map atomData).toFinset ⊆ T.image atomData := by
    intro d hd
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact hT Z hZ
  change (w.map (f ∘ atomData)).prod = _
  rw [← List.map_map]
  calc
    _ = ∏ d ∈ (w.map atomData).toFinset, f d ^ classCount w d := by
      simpa only [classCount, Multiset.coe_count] using prod_list_map_count (w.map atomData) f
    _ = ∏ d ∈ T.image atomData, f d ^ classCount w d := by
      refine prod_subset hsub fun d _ hd => ?_
      have h₀ : classCount w d = 0 := Multiset.count_eq_zero_of_notMem (by
        intro hm
        exact hd (List.mem_toFinset.mpr (Multiset.mem_coe.mp hm)))
      rw [h₀, pow_zero]
    _ = _ := prod_image hinj

open Classical in
private theorem sel_eq_classMonomial (T : Finset ConnectedProfile) (w : List ConnectedProfile)
    (hinj : (T : Set ConnectedProfile).InjOn atomData)
    (hT : ∀ Z ∈ w, atomData Z ∈ T.image atomData) (a j : ℕ) :
    sel w j a = classMonomial T (fun Z => classCount w (atomData Z))
      (fun Z => classCount (w.take a ++ w.drop (a + j)) (atomData Z)) := by
  let outside := w.take a ++ w.drop (a + j)
  let inside := (w.drop a).take j
  have hOut (Z : ConnectedProfile) (h : Z ∈ outside) : atomData Z ∈ T.image atomData := by
    apply hT
    rcases List.mem_append.mp h with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  have hIn (Z : ConnectedProfile) (h : Z ∈ inside) : atomData Z ∈ T.image atomData :=
    hT Z (List.mem_of_mem_drop (List.mem_of_mem_take h))
  rw [sel_eq_split_products]
  change (outside.map topPoly).prod * (inside.map kk).prod = _
  have h₁ := product_by_class T outside hinj hOut (fun d => d.2.2)
  have h₂ := product_by_class T inside hinj hIn kkD
  have hrewrite : (inside.map kk).prod = (inside.map (fun Z => kkD (atomData Z))).prod :=
    congrArg List.prod (List.map_congr_left fun Z _ => kk_eq_kkD Z)
  change (outside.map topPoly).prod =
    ∏ Z ∈ T, topPoly Z ^ classCount outside (atomData Z) at h₁
  rw [h₁, hrewrite, h₂, ← prod_mul_distrib]
  refine prod_congr rfl fun Z _ => ?_
  rw [← kk_eq_kkD]
  change _ = topPoly Z ^ classCount outside (atomData Z) *
    kk Z ^ (classCount w (atomData Z) - classCount outside (atomData Z))
  have hh := classCount_window_add w a j (atomData Z)
  change classCount outside (atomData Z) + classCount inside (atomData Z) = _ at hh
  rw [← hh, Nat.add_sub_cancel_left]

private theorem classCount_copies (w : List ConnectedProfile) (j : ℕ) (C : ℕ × ℤ × CompleteRing) :
    classCount (List.replicate j w).flatten C = j * classCount w C := by
  classical
  induction j with
  | zero => simp [classCount]
  | succ j ih =>
    rw [List.replicate_succ, List.flatten_cons, classCount_append, ih, Nat.succ_mul, Nat.add_comm]

theorem length_copies {α : Type*} (w : List α) (j : ℕ) :
    (List.replicate j w).flatten.length = j * w.length := by
  induction j with
  | zero => simp
  | succ j ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih,
      Nat.succ_mul, add_comm]

theorem getD_copies {α : Type*} (w : List α) (n i : ℕ) (d : α)
    (hi : i < n * w.length) :
    (List.replicate n w).flatten.getD i d = w.getD (i % w.length) d := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    by_cases h : i < w.length
    · rw [List.getD_append _ _ _ _ h, Nat.mod_eq_of_lt h]
    · have h' : w.length ≤ i := Nat.le_of_not_gt h
      rw [List.getD_append_right _ _ _ _ h', Nat.mod_eq_sub_mod h']
      apply ih
      rw [Nat.succ_mul] at hi
      omega

open Classical in
theorem classCount_slice_range (w : List ConnectedProfile) (i j : ℕ) (d : ConnectedProfile)
    (c : ℕ × ℤ × CompleteRing) (h : i + j ≤ w.length) :
    classCount ((w.drop i).take j) c =
      ∑ k ∈ range j, if atomData (w.getD (i + k) d) = c then 1 else 0 := by
  induction w generalizing i j with
  | nil =>
    have e : j = 0 := by simpa using Nat.le_trans (Nat.le_add_left j i) h
    subst j
    simp [classCount]
  | cons W w ih =>
    simp only [List.length_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => simp [classCount]
      | succ j =>
        have h' : 0 + j ≤ w.length := by omega
        have hcons (l : List ConnectedProfile) :
            classCount (W :: l) c = (if atomData W = c then 1 else 0) + classCount l c := by
          change classCount ([W] ++ l) c = _
          rw [classCount_append]
          simp [classCount, Multiset.count_singleton, eq_comm]
        rw [List.drop_zero, List.take_succ_cons, hcons]
        simpa only [List.drop_zero, Nat.zero_add, Nat.add_zero, sum_range_succ',
          List.getD_cons_zero, List.getD_cons_succ, add_comm] using congrArg
            ((if atomData W = c then 1 else 0) + ·) (ih 0 j h')
    | succ i =>
      rw [List.drop_succ_cons, ih i j (by omega)]
      refine sum_congr rfl fun k _ => ?_
      rw [show i.succ + k = (i + k).succ by omega, List.getD_cons_succ]

open Classical in
private theorem classCount_window_cyclic (w : List ConnectedProfile) (n i j : ℕ)
    (d : ConnectedProfile) (c : ℕ × ℤ × CompleteRing) (_hA : 0 < w.length)
    [NeZero w.length] (h : i + j ≤ n * w.length) :
    classCount ((((List.replicate n w).flatten).drop i).take j) c =
      windowSum (fun z : ZMod w.length => if atomData (w.getD z.val d) = c then (1 : ℕ) else 0)
        1 j (i : ZMod w.length) := by
  let e := fun q : ℕ => if atomData (w.getD q d) = c then (1 : ℕ) else 0
  rw [classCount_slice_range _ _ _ d _ (by rwa [length_copies])]
  change _ = windowSum (fun z : ZMod w.length => e z.val) 1 j (i : ZMod w.length)
  rw [windowSum_zmod e j i]
  unfold span
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun k hk => ?_
  rw [getD_copies w n (i + k) d (by have := mem_range.mp hk; omega)]

open Classical in
private theorem classCount_cycle_average (w : List ConnectedProfile) (d : ConnectedProfile)
    (c : ℕ × ℤ × CompleteRing) [NeZero w.length] :
    (∑ z : ZMod w.length, if atomData (w.getD z.val d) = c then (1 : ℕ) else 0) = classCount w c := by
  let e := fun q : ℕ => if atomData (w.getD q d) = c then (1 : ℕ) else 0
  change ∑ z : ZMod w.length, e z.val = _
  rw [sum_zmod]
  simpa only [List.drop_zero, List.take_length, Nat.zero_add, e] using
    (classCount_slice_range w 0 w.length d c (by simp)).symm

private theorem atomSchur_diagram {D : SkewGluing.Diagram} (h : SkewGluing.IsConnectedSkew D) :
    atomSchur (diagramProfile D) = SkewGluing.cellSchur D := by
  rw [SkewGluing.cellSchur_of_isConnectedSkew h]
  exact (SkewClassInflation.gluingProfile_schur (diagramProfile D).2).symm

/-- The actual class inventories on either side of a parallel primitive comparison are the
two coprime multiples of one inventory, before inferring any periodic order of those classes. -/
theorem parallel_class_counts {ω η : SkewGluing.MarkedInner} {D C : SkewGluing.Diagram}
    {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) (hcop : Nat.Coprime a b)
    (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
    (hD : SkewGluing.IsConnectedSkew D) (hC : SkewGluing.IsConnectedSkew C)
    (hcD : SkewGluing.IsColumnDiagram D) (hcC : SkewGluing.IsColumnDiagram C)
    (hDb : SkewGluing.span D = b) (hCa : SkewGluing.span C = a)
    (he : SkewGluing.cellSchur (ω.compose D) = SkewGluing.cellSchur (η.compose C))
    (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (hf : atomFold X L = diagramProfile ω.E) (hg : atomFold Y M = diagramProfile η.E) :
    ∃ m : (ℕ × ℤ × CompleteRing) → ℕ, ∀ c,
      classCount (X :: L) c = a * m c ∧ classCount (Y :: M) c = b * m c := by
  obtain ⟨P, U, hPU, hP, hPfold⟩ := column_atom_word hω hD hcD X L hX hf
  obtain ⟨Q, V, hQV, hQ, hQfold⟩ := column_atom_word hη hC hcC Y M hY hg
  have hs : atomSchur (atomFold P U) = atomSchur (atomFold Q V) := by
    rw [hPfold, hQfold, atomSchur_diagram (hω.1.isConnectedSkew_compose hD),
      atomSchur_diagram (hη.1.isConnectedSkew_compose hC), he]
  have hinv := atom_inventory P Q U V hP hQ hs
  have hbasis (c : ℕ × ℤ × CompleteRing) :
      b * classCount (X :: L) c = a * classCount (Y :: M) c := by
    classical
    have h : classCount (P :: U) c = classCount (Q :: V) c :=
      congrArg (fun s : Multiset (ℕ × ℤ × CompleteRing) => s.count c) hinv
    rw [hPU, hQV, hDb, hCa, classCount_copies, classCount_copies] at h
    exact h
  have hm (c : ℕ × ℤ × CompleteRing) :
      ∃ t, classCount (X :: L) c = a * t ∧ classCount (Y :: M) c = b * t := by
    by_cases h0 : classCount (X :: L) c = 0
    · have hh := hbasis c
      rw [h0, mul_zero] at hh
      have eq := (Nat.mul_eq_zero.mp hh.symm).resolve_left ha.ne'
      exact ⟨0, by simp [h0], by simp [eq]⟩
    · obtain ⟨t, -, h1, h2⟩ := coprime_lengths hcop (Nat.pos_of_ne_zero h0) (hbasis c)
      exact ⟨t, h1, h2⟩
  classical
  exact ⟨fun c => (hm c).choose, fun c => (hm c).choose_spec⟩

end WindowProducts

/-! ### Sliding class indicators after the upper bounds -/

/-- For an actual cyclic class word, the no-overcount inequality for every copy-length
window is enough: exact averaging makes each inequality an equality, and sliding followed
by the coprime reduction gives the common class period. -/
theorem class_period_of_no_overcount {Γ : Type*} [DecidableEq Γ] {a b t : ℕ}
    [NeZero (b * t)] (hcop : Nat.Coprime a b) (f : ZMod (b * t) → Γ) (m : Γ → ℕ)
    (hcounts : ∀ c, (∑ i : ZMod (b * t), if f i = c then 1 else 0) = b * m c)
    (hbound : ∀ c i, windowSum (fun j : ZMod (b * t) => if f j = c then (1 : ℕ) else 0)
      1 (a * t) i ≤ a * m c) :
    Function.Periodic f (t : ZMod (b * t)) := by
  have havg (c : Γ) :
      (a * t) * (∑ i : ZMod (b * t), if f i = c then 1 else 0) =
        Fintype.card (ZMod (b * t)) * (a * m c) := by
    rw [hcounts, ZMod.card]
    ring
  have hper (c : Γ) :
      Function.Periodic (fun i : ZMod (b * t) => if f i = c then (1 : ℕ) else 0)
        ((a * t : ℕ) : ZMod (b * t)) := by
    simpa only [nsmul_eq_mul, mul_one] using
      (periodic_of_constant_windows _ 1 (a * t) (a * m c)
        (windows_constant_of_maximum_eq_average _ 1 (a * t) (a * m c) (hbound c) (havg c)))
  have hf : Function.Periodic f ((a * t : ℕ) : ZMod (b * t)) := by
    intro i
    have he := hper (f i) i
    by_contra hn
    change (if f (i + ((a * t : ℕ) : ZMod (b * t))) = f i then (1 : ℕ) else 0) =
      (if f i = f i then 1 else 0) at he
    change ¬f (i + ((a * t : ℕ) : ZMod (b * t))) = f i at hn
    rw [ite_eq_right hn, ite_eq_left rfl] at he
    exact Nat.zero_ne_one he
  have hg := zmod_periodic_gcd f hf
  rwa [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul] at hg

open SkewClassInflation (ConnectedProfile)
open SkewJacobiNegative (CompleteRing)
open AtomInventory (atomData)

open Classical in
private theorem exact_slices_of_upper_bound (w : List ConnectedProfile) (n j M : ℕ)
    (d : ConnectedProfile) (c : ℕ × ℤ × CompleteRing) (hA : 0 < w.length)
    (hfit : w.length + j ≤ n * w.length)
    (hAvg : j * classCount w c = w.length * M)
    (hle : ∀ i, i + j ≤ n * w.length →
      classCount ((((List.replicate n w).flatten).drop i).take j) c ≤ M) :
    ∀ i, i + j ≤ n * w.length →
      classCount ((((List.replicate n w).flatten).drop i).take j) c = M := by
  have : NeZero w.length := ⟨hA.ne'⟩
  let f : ZMod w.length → ℕ := fun z => if atomData (w.getD z.val d) = c then 1 else 0
  have hbound (z : ZMod w.length) : windowSum f 1 j z ≤ M := by
    have h := (Nat.add_le_add_right (ZMod.val_lt z).le j).trans hfit
    have h₀ := classCount_window_cyclic w n z.val j d c hA h
    rw [ZMod.natCast_zmod_val] at h₀
    exact h₀ ▸ hle z.val h
  have hEq : j * ∑ z, f z = Fintype.card (ZMod w.length) * M := by
    change j * (∑ z : ZMod w.length, if atomData (w.getD z.val d) = c then 1 else 0) = _
    rw [classCount_cycle_average, ZMod.card]
    exact hAvg
  have hall := windows_constant_of_maximum_eq_average f 1 j M hbound hEq
  intro i hi
  rw [classCount_window_cyclic w n i j d c hA hi]
  exact hall (i : ZMod w.length)

open AtomInventory AtomInventoryWindows

open Classical in
private theorem exists_classRepresentatives (w : List ConnectedProfile) :
    ∃ T : Finset ConnectedProfile, (T : Set ConnectedProfile).InjOn atomData ∧
      (∀ Z ∈ T, Z ∈ w) ∧ ∀ Z ∈ w, atomData Z ∈ T.image atomData := by
  let S := (w.map atomData).toFinset
  have hrep (c : ↥S) : ∃ Z ∈ w, atomData Z = c := List.mem_map.mp (List.mem_toFinset.mp c.2)
  choose r hr he using hrep
  let T := S.attach.image r
  refine ⟨T, ?_, ?_, ?_⟩
  · intro X hX Y hY heXY
    obtain ⟨i, -, rfl⟩ := mem_image.mp hX
    obtain ⟨j, -, rfl⟩ := mem_image.mp hY
    have hij : i = j := Subtype.ext ((he i).symm.trans (heXY.trans (he j)))
    exact congrArg r hij
  · intro Z hZ
    obtain ⟨c, -, rfl⟩ := mem_image.mp hZ
    exact hr c
  · intro Z hZ
    have hc : atomData Z ∈ S := List.mem_toFinset.mpr (List.mem_map_of_mem hZ)
    exact mem_image.mpr ⟨r ⟨atomData Z, hc⟩, mem_image.mpr ⟨_, mem_attach _ _, rfl⟩,
      he ⟨atomData Z, hc⟩⟩

open Classical in
private theorem classCount_copy_window (w : List ConnectedProfile) (n i : ℕ)
    (d : ConnectedProfile) (c : ℕ × ℤ × CompleteRing) (hA : 0 < w.length)
    (hi : i + w.length ≤ n * w.length) :
    classCount ((((List.replicate n w).flatten).drop i).take w.length) c = classCount w c := by
  have : NeZero w.length := ⟨hA.ne'⟩
  rw [classCount_window_cyclic w n i w.length d c hA hi, zmod_windowSum_cycle,
    classCount_cycle_average]

open Classical in
private theorem period_of_copied_profile_words (w u : List ConnectedProfile)
    {a b t : ℕ} (hcop : Nat.Coprime a b) (ht : 0 < t)
    (hA : w.length = a * t) (hB : u.length = b * t)
    (hfit : u.length + w.length ≤ a * u.length)
    (m : (ℕ × ℤ × CompleteRing) → ℕ)
    (hm : ∀ c, classCount w c = a * m c ∧ classCount u c = b * m c)
    (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hx : X :: L = (List.replicate b w).flatten)
    (hy : Y :: M = (List.replicate a u).flatten)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z)
    (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (he : atomSchur (atomFold X L) = atomSchur (atomFold Y M))
    (hsource : maxWin (X :: L) (w.length - 1) = range (a * u.length - w.length + 1))
    (htarget : maxWin (Y :: M) (w.length - 1) = range (a * u.length - w.length + 1)) :
    ∀ i, atomData (u.getD ((i + t) % u.length) Y) = atomData (u.getD (i % u.length) Y) := by
  have hb₀ : 0 < b := by
    by_contra h
    have hb : b = 0 := by omega
    have e : (X :: L).length = b * w.length := (congrArg List.length hx).trans (length_copies _ _)
    simp [hb] at e
  have ha₀ : 0 < a := by
    by_contra h
    have ha : a = 0 := by omega
    have e : (Y :: M).length = a * u.length := (congrArg List.length hy).trans (length_copies _ _)
    simp [ha] at e
  have hwp : 0 < w.length := hA.symm ▸ Nat.mul_pos ha₀ ht
  have hup : 0 < u.length := hB.symm ▸ Nat.mul_pos hb₀ ht
  have hwidth : w.length - 1 + 1 = w.length := Nat.sub_add_cancel hwp
  have hn : b * w.length = a * u.length := by rw [hA, hB]; ring
  have hL : (X :: L).length = a * u.length :=
    (congrArg List.length hx).trans ((length_copies _ _).trans hn)
  let S := range (a * u.length - w.length + 1)
  have hs_iff (i : ℕ) : i ∈ S ↔ i + w.length ≤ a * u.length := by
    change i ∈ range _ ↔ _
    rw [mem_range]
    omega
  obtain ⟨T, hinj, hsupp, hcover⟩ := exists_classRepresentatives ((X :: L) ++ (Y :: M))
  have hpos (Z : ConnectedProfile) (hZ : Z ∈ T) : PositiveBlock Z :=
    (List.mem_append.mp (hsupp Z hZ)).elim (hX Z) (hY Z)
  let total := fun Z => a * classCount u (atomData Z)
  let want := fun Z => total Z - classCount w (atomData Z)
  let out := fun i Z => classCount ((Y :: M).take i ++ (Y :: M).drop (i + w.length)) (atomData Z)
  have htx (Z : ConnectedProfile) : classCount (X :: L) (atomData Z) = total Z := by
    change classCount (X :: L) (atomData Z) = a * classCount u (atomData Z)
    rw [hx, classCount_copies, (hm _).1, (hm _).2]
    ring
  have hty (Z : ConnectedProfile) : classCount (Y :: M) (atomData Z) = total Z := by
    rw [hy, classCount_copies]
  have hwin := maximizing_products_eq X Y L M hX hY he (w.length - 1) (by
    rw [hwidth]
    simpa only [List.length_cons] using (show w.length ≤ (X :: L).length by rw [hL]; omega))
  rw [hsource, htarget, hwidth] at hwin
  have hp₁ (i : ℕ) (hi : i ∈ S) : sel (X :: L) w.length i = classMonomial T total want := by
    rw [sel_eq_classMonomial T _ hinj (fun Z hZ => hcover Z (List.mem_append.mpr (Or.inl hZ)))]
    have hcount (Z : ConnectedProfile) :=
      classCount_window_add (X :: L) i w.length (atomData Z)
    have hcount' (Z : ConnectedProfile) :
        classCount (((X :: L).drop i).take w.length) (atomData Z) = classCount w (atomData Z) := by
      rw [hx]
      exact classCount_copy_window w b i X _ hwp (by rw [hn]; exact (hs_iff i).mp hi)
    unfold classMonomial
    refine prod_congr rfl fun Z _ => ?_
    have hc := hcount Z
    rw [hcount', htx] at hc
    have hOut : classCount ((X :: L).take i ++ (X :: L).drop (i + w.length)) (atomData Z) =
        want Z := by dsimp [want]; omega
    let k := classCount ((X :: L).take i ++ (X :: L).drop (i + w.length)) (atomData Z)
    change topPoly Z ^ k * kk Z ^ (classCount (X :: L) (atomData Z) - k) = _
    change k = want Z at hOut
    rw [hOut, htx]
  have hp₂ (i : ℕ) : sel (Y :: M) w.length i = classMonomial T total (out i) := by
    rw [sel_eq_classMonomial T _ hinj (fun Z hZ => hcover Z (List.mem_append.mpr (Or.inr hZ)))]
    unfold classMonomial
    refine prod_congr rfl fun Z _ => ?_
    change topPoly Z ^ out i Z * kk Z ^ (classCount (Y :: M) (atomData Z) - out i Z) = _
    rw [hty]
  have hpoly : ∑ i ∈ S, classMonomial T total (out i) =
      MvPolynomial.C (S.card : ℚ) * classMonomial T total want := by
    calc
      _ = ∑ i ∈ S, sel (Y :: M) w.length i := sum_congr rfl fun i _ => (hp₂ i).symm
      _ = ∑ i ∈ S, sel (X :: L) w.length i := hwin.symm
      _ = ∑ _ ∈ S, classMonomial T total want := sum_congr rfl hp₁
      _ = _ := by rw [sum_const, nsmul_eq_mul]; simp
  let inside := fun i c => classCount (((Y :: M).drop i).take w.length) c
  have hcadd (Z : ConnectedProfile) (i : ℕ) : out i Z + inside i (atomData Z) = total Z :=
    (classCount_window_add (Y :: M) i w.length (atomData Z)).trans (hty Z)
  have havg (c : ℕ × ℤ × CompleteRing) : w.length * classCount u c = u.length * classCount w c := by
    rw [hA, hB, (hm c).1, (hm c).2]
    ring
  have hbalance (Z : ConnectedProfile) (_ : Z ∈ T) (hle : ∀ i ∈ S, want Z ≤ out i Z) :
      ∀ i ∈ S, out i Z = want Z := by
    intro i hi
    have hupper (j : ℕ) (hj : j + w.length ≤ a * u.length) :
        classCount ((((List.replicate a u).flatten).drop j).take w.length) (atomData Z) ≤
          classCount w (atomData Z) := by
      rw [← hy]
      have h₀ := hcadd Z j
      have h₁ := hle j ((hs_iff j).mpr hj)
      change total Z - classCount w (atomData Z) ≤ out j Z at h₁
      change inside j (atomData Z) ≤ _
      omega
    have hcount := exact_slices_of_upper_bound u a w.length (classCount w (atomData Z))
      Y (atomData Z) hup hfit (havg _) hupper i ((hs_iff i).mp hi)
    rw [← hy] at hcount
    have hc := hcadd Z i
    change out i Z + classCount (((Y :: M).drop i).take w.length) (atomData Z) = total Z at hc
    rw [hcount] at hc
    dsimp [want]
    omega
  have hexact := actual_class_exponents_eq S T hpos hinj total want out (S.card : ℚ)
    (fun i _ Z _ => Nat.le.intro (hcadd Z i)) (fun Z _ => Nat.sub_le _ _) hbalance hpoly
  have hcounts (i : ℕ) (hi : i ∈ S) (c : ℕ × ℤ × CompleteRing) :
      inside i c = classCount w c := by
    by_cases hc : c ∈ T.image atomData
    · obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hc
      have hb := hexact Z hZ i hi
      have hsum := hcadd Z i
      have hle : classCount w (atomData Z) ≤ total Z := by
        rw [← htx]
        rw [hx, classCount_copies]
        exact Nat.le_mul_of_pos_left _ hb₀
      change out i Z = total Z - classCount w (atomData Z) at hb
      omega
    · have hne (l : List ConnectedProfile) (h : ∀ Z ∈ l, Z ∈ (X :: L) ++ (Y :: M)) :
          classCount l c = 0 := Multiset.count_eq_zero_of_notMem (by
        intro hc'
        obtain ⟨Z, hZ, heZ⟩ := List.mem_map.mp (Multiset.mem_coe.mp hc')
        exact hc (heZ ▸ hcover Z (h Z hZ)))
      have hw₀ : classCount w c = 0 := hne w fun Z hZ => List.mem_append.mpr (Or.inl (by
        rw [hx]
        apply List.mem_flatten.mpr
        exact ⟨w, List.mem_replicate.mpr ⟨hb₀.ne', rfl⟩, hZ⟩))
      have hu₀ : inside i c = 0 := hne _ fun Z hZ =>
        List.mem_append.mpr (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hZ)))
      exact hu₀.trans hw₀.symm
  have : NeZero u.length := ⟨hup.ne'⟩
  let f : ZMod u.length → (ℕ × ℤ × CompleteRing) := fun i => atomData (u.getD i.val Y)
  have hperiod {B : ℕ} [NeZero B] (hB' : B = b * t)
      (f : ZMod B → ℕ × ℤ × CompleteRing)
      (hc : ∀ c, (∑ i : ZMod B, if f i = c then 1 else 0) = b * m c)
      (hwin : ∀ c i, windowSum (fun j : ZMod B => if f j = c then (1 : ℕ) else 0)
        1 (a * t) i ≤ a * m c) :
      Function.Periodic f (t : ZMod B) := by
    subst B
    exact class_period_of_no_overcount hcop f m hc hwin
  have hper : Function.Periodic f (t : ZMod u.length) := by
    apply hperiod hB
    · intro c
      exact (classCount_cycle_average u Y c).trans (hm c).2
    · intro c z
      have hz : z.val + w.length ≤ a * u.length :=
        (Nat.add_le_add_right (ZMod.val_lt z).le _).trans hfit
      have hslice := classCount_window_cyclic u a z.val w.length Y c hup hz
      rw [← hy] at hslice
      have hcnt := hcounts z.val ((hs_iff z.val).mpr hz) c
      change classCount (((Y :: M).drop z.val).take w.length) c = _ at hcnt
      rw [hcnt, (hm c).1, hA, ZMod.natCast_zmod_val] at hslice
      exact hslice.ge
  intro i
  have h := hper (i : ZMod u.length)
  change atomData (u.getD (((i : ZMod u.length) + (t : ZMod u.length)).val) Y) =
    atomData (u.getD (i : ZMod u.length).val Y) at h
  rwa [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast] at h

private theorem win_profile_copies (w : List ConnectedProfile) (n i j : ℕ)
    (h : i + j ≤ n * w.length) :
    win (((List.replicate n w).flatten).map spN) j i =
      span (letter (w.map spN)) w.length i (i + j) := by
  have hmap : ((List.replicate n w).flatten.map spN) =
      (List.replicate n (w.map spN)).flatten := by
    rw [List.map_flatten]
    simp only [List.map_replicate]
  unfold win span letter
  rw [hmap]
  refine sum_congr rfl fun k hk => ?_
  simpa only [List.length_map] using getD_copies (w.map spN) n k 0 (by
    have hlt := (mem_Ico.mp hk).2
    simpa only [List.length_map] using hlt.trans_le h)

private theorem mx_profile_copies (w : List ConnectedProfile) (n j : ℕ) :
    Mx (((List.replicate n w).flatten).map spN) j =
      windowMax (letter (w.map spN)) w.length n ∅ j := by
  apply le_antisymm
  · refine Mx_le fun i hi => ?_
    have hlen : i + j ≤ n * w.length := by
      rw [List.length_map, length_copies] at hi
      omega
    rw [win_profile_copies w n i j hlen]
    exact le_windowMax _ (isWindow_empty hlen)
  · refine windowMax_le _ fun x y h => ?_
    have hlen := window_length_le_add h
    have hat := atomsIn_le (A := w.length) (c := n) (F := ∅) (x := x) (y := y)
    rw [card_empty, add_zero] at hlen
    rw [h.2.2.2] at hat
    have hxy := h.2.2.1
    have hY : y ≤ n * w.length := h.2.1.1
    have hy : y = x + j := by omega
    rw [hy] at hY ⊢
    rw [← win_profile_copies w n x j hY]
    exact le_Mx (by rw [List.length_map, length_copies]; omega)

private theorem maxWin_eq_range_of_const (l : List ConnectedProfile) (j : ℕ)
    (h0 : 0 < j) (hj : j ≤ l.length) (p : ℕ)
    (h : ∀ i, i + j ≤ l.length → win (l.map spN) j i = p) :
    maxWin l (j - 1) = range (l.length - j + 1) := by
  have he : j - 1 + 1 = j := Nat.sub_add_cancel h0
  have hm : Mx (l.map spN) j = p := by
    apply le_antisymm
    · refine Mx_le fun i hi => (h i (by rw [List.length_map] at hi; omega)).le
    · rw [← h 0 (by omega)]
      exact le_Mx (by rw [List.length_map]; omega)
  unfold maxWin
  rw [he, hm, show l.length - (j - 1) = l.length - j + 1 by omega]
  exact filter_true_of_mem fun i hi => h i (by have := mem_range.mp hi; omega)

private theorem sum_profile_copies_spans {E : SkewGluing.Diagram} (hE : SkewGluing.IsConnectedSkew E)
    (X : ConnectedProfile) (L : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hf : atomFold X L = diagramProfile E) :
    ∑ i ∈ range ((X :: L).map spN).length, letter ((X :: L).map spN) i = SkewGluing.span E := by
  have hsum (w : List ℕ) : ∑ i ∈ range w.length, letter w i = w.sum := by
    induction w with
    | nil => simp
    | cons x l ih =>
      simp only [letter, List.length_cons, sum_range_succ', List.getD_cons_succ,
        List.getD_cons_zero, List.sum_cons]
      rw [ih, add_comm]
  have hmap : (X :: L).map spN = (X :: L).map atomSpan :=
    List.map_congr_left fun Z _ => Int.ofNat_inj.mp ((spN_cast Z).trans (atomSpan_cast Z).symm)
  rw [hsum, hmap, ← List.sum_reverse]
  exact (spanWord_profile hE X L hX hf).1

private theorem copied_max_ranges (w u : List ConnectedProfile) {a b t g : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (ht : 0 < t)
    (hA : w.length = a * t) (hB : u.length = b * t)
    (hs : ∑ i ∈ range (w.map spN).length, letter (w.map spN) i = a * g)
    (hu : ∑ i ∈ range (u.map spN).length, letter (u.map spN) i = b * g)
    (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hx : X :: L = (List.replicate b w).flatten) (hy : Y :: M = (List.replicate a u).flatten)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (he : atomSchur (atomFold X L) = atomSchur (atomFold Y M)) :
    maxWin (X :: L) (w.length - 1) = range (a * u.length - w.length + 1) ∧
      maxWin (Y :: M) (w.length - 1) = range (a * u.length - w.length + 1) := by
  have hlen := (congrArg List.length hx).trans (length_copies _ _)
  have hlen' := (congrArg List.length hy).trans (length_copies _ _)
  have hn : b * w.length = a * u.length := by rw [hA, hB]; ring
  have hw : 0 < w.length := hA.symm ▸ Nat.mul_pos (by omega) ht
  have hw' : 0 < (w.map spN).length := by simpa only [List.length_map] using hw
  have hwu : (u.map spN).length = b * t := (List.length_map ..).trans hB
  have hle : w.length ≤ (X :: L).length := by
    rw [hlen]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hle' : w.length ≤ (Y :: M).length := by rw [hlen', ← hn, ← hlen]; exact hle
  have hew : w.length - 1 + 1 = w.length := Nat.sub_add_cancel hw
  let j := w.length - 1
  have hsel : j + 1 ≤ L.length + 1 := by simpa only [j, hew, List.length_cons] using hle
  have hsel' : j + 1 ≤ (Y :: M).length := by simpa only [j, hew] using hle'
  obtain ⟨c, μ, hc⟩ := exists_isSel (X :: L) j (by simpa using hsel)
  obtain ⟨c', μ', hc'⟩ := exists_isSel (Y :: M) j hsel'
  have hM := (window_inventory X Y L M hX hY he j hsel c c' μ μ' hc hc').1
  change Mx ((X :: L).map spN) (w.length - 1 + 1) =
    Mx ((Y :: M).map spN) (w.length - 1 + 1) at hM
  rw [hew, hx, hy, mx_profile_copies, mx_profile_copies] at hM
  have hsrc : windowMax (letter (w.map spN)) w.length b ∅ w.length = a * g := by
    have hh := (windowMax_unfused_cycle (w.map spN) hw' (c := b) (by omega)).trans hs
    simpa only [List.length_map] using hh
  have hU : windowMax (letter (u.map spN)) (u.map spN).length a ∅ (a * t) ≤ a * g := by
    rw [List.length_map, ← hA, ← hM, hsrc]
  obtain ⟨hu', -⟩ := cycle_constant_period (u.map spN) hb ha hcop ht hwu hu hU
  have hUspan (i : ℕ) : span (letter (u.map spN)) u.length i (i + w.length) = a * g := by
    rw [hA]
    simpa only [List.length_map] using hu' i
  have hWspan (i : ℕ) : span (letter (w.map spN)) w.length i (i + w.length) = a * g := by
    have hh := (span_period (letter (w.map spN)) hw' i).trans hs
    simpa only [List.length_map] using hh
  refine ⟨?_, ?_⟩
  · rw [← hn, ← hlen]
    refine maxWin_eq_range_of_const _ _ hw hle (a * g) fun i hi => ?_
    rw [hx, win_profile_copies w b i w.length (hi.trans_eq hlen)]
    exact hWspan i
  · rw [← hlen']
    refine maxWin_eq_range_of_const _ _ hw hle' (a * g) fun i hi => ?_
    rw [hy, win_profile_copies u a i w.length (hi.trans_eq hlen')]
    exact hUspan i

private theorem period_fit {a b t : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    b * t + a * t ≤ a * (b * t) := by
  have h₁ : 2 * (b - 1) ≤ a * (b - 1) := Nat.mul_le_mul_right _ ha
  have h₂ : a * (b - 1) = a * b - a := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have h₃ : a + b ≤ a * b := by omega
  rw [← Nat.add_mul, ← Nat.mul_assoc, Nat.add_comm b a]
  exact Nat.mul_le_mul_right _ h₃

open Classical in
/-- **`lem:parallel-class-order`.** In a Schur-equal primitive column comparison,
the actual normalized top-polynomial classes have a common motif length. The class
inventory multipliers are the two coprime outer sizes. -/
theorem parallel_class_order {ω η : SkewGluing.MarkedInner} {D C : SkewGluing.Diagram}
    {a b g : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
    (hD : SkewGluing.IsConnectedSkew D) (hC : SkewGluing.IsConnectedSkew C)
    (hcD : SkewGluing.IsColumnDiagram D) (hcC : SkewGluing.IsColumnDiagram C)
    (hDb : SkewGluing.span D = b) (hCa : SkewGluing.span C = a)
    (hE : SkewGluing.span ω.E = a * g) (hU : SkewGluing.span η.E = b * g)
    (he : SkewGluing.cellSchur (ω.compose D) = SkewGluing.cellSchur (η.compose C))
    (X U : ConnectedProfile) (L N : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hU' : ∀ Z ∈ U :: N, PositiveBlock Z)
    (hfold : atomFold X L = diagramProfile ω.E) (hfold' : atomFold U N = diagramProfile η.E) :
    let w := X :: L
    let u := U :: N
    ∃ (t : ℕ) (m : (ℕ × ℤ × CompleteRing) → ℕ), 0 < t ∧ w.length = a * t ∧ u.length = b * t ∧
      (t = ∑ c ∈ (w.map atomData).toFinset, m c) ∧
      (∀ c, classCount w c = a * m c ∧ classCount u c = b * m c) ∧
      (∀ i, atomData (w.getD ((i + t) % w.length) X) = atomData (w.getD (i % w.length) X)) ∧
      (∀ i, atomData (u.getD ((i + t) % u.length) U) = atomData (u.getD (i % u.length) U)) := by
  let w := X :: L
  let u := U :: N
  obtain ⟨Y, M, hYcopies, hY, hfY⟩ := column_atom_word hω hD hcD X L hX hfold
  obtain ⟨Z, P, hZcopies, hZ, hfZ⟩ := column_atom_word hη hC hcC U N hU' hfold'
  rw [hDb] at hYcopies
  rw [hCa] at hZcopies
  have he' : atomSchur (atomFold Y M) = atomSchur (atomFold Z P) := by
    rw [hfY, hfZ, atomSchur_diagram (hω.1.isConnectedSkew_compose hD),
      atomSchur_diagram (hη.1.isConnectedSkew_compose hC), he]
  have hinv := atom_inventory Y Z M P hY hZ he'
  have hcard := congrArg Multiset.card hinv
  simp only [Multiset.coe_card, List.length_map] at hcard
  rw [hYcopies, hZcopies, length_copies, length_copies] at hcard
  obtain ⟨t, ht, hA, hB⟩ := coprime_lengths hcop (by simp) hcard
  change w.length = a * t at hA
  change u.length = b * t at hB
  obtain ⟨m, hm⟩ := parallel_class_counts (by omega) (by omega) hcop hω hη hD hC
    hcD hcC hDb hCa he X U L N hX hU' hfold hfold'
  have hs := (sum_profile_copies_spans hω.1.1.1 X L hX hfold).trans hE
  have hsu := (sum_profile_copies_spans hη.1.1.1 U N hU' hfold').trans hU
  obtain ⟨hYrange, hZrange⟩ := copied_max_ranges w u ha hb hcop ht hA hB hs hsu
    Y Z M P hYcopies hZcopies hY hZ he'
  obtain ⟨hZrange', hYrange'⟩ := copied_max_ranges u w hb ha hcop.symm ht hB hA hsu hs
    Z Y P M hZcopies hYcopies hZ hY he'.symm
  have hfit : u.length + w.length ≤ a * u.length := by rw [hA, hB]; exact period_fit ha hb
  have hfit' : w.length + u.length ≤ b * w.length := by rw [hA, hB]; exact period_fit hb ha
  have hPu := period_of_copied_profile_words w u hcop ht hA hB hfit m hm
    Y Z M P hYcopies hZcopies hY hZ he' hYrange hZrange
  have hPw := period_of_copied_profile_words u w hcop.symm ht hB hA hfit' m
    (fun c => (hm c).symm) Z Y P M hZcopies hYcopies hZ hY he'.symm hZrange' hYrange'
  have hsum : t = ∑ c ∈ (w.map atomData).toFinset, m c := by
    have h : (∑ c ∈ (w.map atomData).toFinset, classCount w c) = w.length := by
      simpa only [classCount, Multiset.coe_count, List.length_map] using
        List.sum_toFinset_count_eq_length (w.map atomData)
    have hh : (∑ c ∈ (w.map atomData).toFinset, classCount w c) =
        a * ∑ c ∈ (w.map atomData).toFinset, m c := by
      rw [mul_sum]
      exact sum_congr rfl fun c _ => (hm c).1
    rw [hh, hA] at h
    exact (mul_right_injective₀ (show a ≠ 0 by omega) h).symm
  refine ⟨t, m, ht, hA, hB, hsum, hm, ?_, ?_⟩
  · intro i
    have h := hPw i
    have h₁ := Nat.mod_lt (i + t) (show 0 < w.length by simp [w])
    have h₂ := Nat.mod_lt i (show 0 < w.length by simp [w])
    change atomData (w.getD ((i + t) % w.length) X) = atomData (w.getD (i % w.length) X)
    simpa only [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] using h
  · intro i
    have h := hPu i
    have h₁ := Nat.mod_lt (i + t) (show 0 < u.length by simp [u])
    have h₂ := Nat.mod_lt i (show 0 < u.length by simp [u])
    change atomData (u.getD ((i + t) % u.length) U) = atomData (u.getD (i % u.length) U)
    simpa only [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] using h

end SkewPeriodComparison.PrimitiveParallelClasses
