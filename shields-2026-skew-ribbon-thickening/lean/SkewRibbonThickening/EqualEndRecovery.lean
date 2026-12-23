/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.EqualEndGeometry
import SkewRibbonThickening.BoundaryDiagonal
import SkewRibbonThickening.BoundaryResponse.EqualSpanRank

/-!
# Cut recovery at equal ends

The connected case and the distinct equal-span case of `thm:aligned-inverse`
in `shields-2026-skew-ribbon-thickening.tex`.
-/

namespace SkewRibbonThickening.BoundaryResponse

open BoundaryBoard CutSupport SkewGluing Matrix
open scoped Matrix

variable {r m l : ℕ} {B : Period (r + 1)}

private noncomputable def targetLetter {free : Bool} (x : Variable false free) :
    SelectorField false free m :=
  if hx : x.degree ≤ m then
    algebraMap (MvPolynomial (BoundedVariable false free m) BaseField) _ (MvPolynomial.X ⟨x, hx⟩)
  else 0

private noncomputable def targets (free : Bool) (k : ℕ) : Fin 4 → SelectorField false free m :=
  if hk : 0 < k then
    let p : ℕ+ := ⟨k, hk⟩
    ![targetLetter (.t p), targetLetter (.p p), targetLetter (.q p (fun h => Bool.noConfusion h)),
      if hf : free = true then
        if h : 1 < k then targetLetter (.z ⟨k - 1, by omega⟩)
        else targetLetter (.zeroZ hf)
      else targetLetter (.z p)]
  else 0

/-- Negative coefficients are unchanged when the specialization fixes the base period. -/
theorem negative_agree {F : Type*} [Field F] (f : BaseField →+* F) (hb : B.Valid)
    {h : ℤ → F} (hbase : AgreeThrough B.d (f ∘ completeFrac) h) (j : ℤ) (hj : j < 0) :
    stream B h true true j = f (stream B completeFrac true true j) := by
  have hn (k : ℤ) (hk : k < 0) : h k = 0 := by
    rw [hbase k (by omega), Function.comp_apply, completeFrac_of_neg hk, map_zero]
  rw [← map_native_stream f hb]
  rcases eq_or_lt_of_le (show j ≤ -1 by omega) with rfl | hj'
  · obtain ⟨hG, hC, hA⟩ := base_blocks hb hbase
    rw [Z_neg_one hb hn, Z_neg_one hb (fun k hk => by simp [completeFrac_of_neg hk]), hG, hC, hA]
  · rw [stream_zero_of_lt_neg_one hb hn _ _ hj',
      stream_zero_of_lt_neg_one hb (fun k hk => by simp [completeFrac_of_neg hk]) _ _ hj']

private theorem recover_of_period_read (hb : B.Valid) (free : Bool) (t v : Grid m l)
    (h : ℤ → SelectorField false free m)
    (hbase : AgreeThrough B.d (algebraMap BaseField _ ∘ completeFrac) h)
    (hread : ∀ k : ℕ, 0 < k → k ≤ m + 1 → periodRead free B h k = targets free k)
    (hfix : free = false → stream B h true true 0 =
      algebraMap BaseField _ (stream B completeFrac true true 0))
    (he : cellSchur (thickening B.a (parentProfile B hb t)).cells =
      cellSchur (thickening B.a (parentProfile B hb v)).cells) : t.cut = v.cut := by
  apply cut_eq_of_prescribed_alphabet hb false free 0 (stream B completeFrac true true) t v
    (fun _ => equal_Z_zero_ne hb) h hbase _ (fun h => Bool.noConfusion h) _ he
  · rintro ⟨x, hx⟩
    cases x with
    | t n =>
      rcases n with ⟨n, hn⟩
      have hm : n ≤ m := hx
      have hr := congrFun (hread n hn (by omega)) 0
      cases free <;> simpa [periodRead, jetRows, targets, targetLetter, Streams.ofBoundary,
        Streams.alphabet, Variable.degree, hn, hn.ne', hm] using hr
    | p n =>
      rcases n with ⟨n, hn⟩
      have hm : n ≤ m := hx
      have hr := congrFun (hread n hn (by omega)) 1
      cases free <;> simpa [periodRead, jetRows, targets, targetLetter, Streams.ofBoundary,
        Streams.alphabet, Variable.degree, hn, hn.ne', hm] using hr
    | q n hq =>
      rcases n with ⟨n, hn⟩
      have hm : n ≤ m := hx
      have hr := congrFun (hread n hn (by omega)) 2
      cases free <;> simpa [periodRead, jetRows, targets, targetLetter, Streams.ofBoundary,
        Streams.alphabet, Variable.degree, hn, hn.ne', hm] using hr
    | z n =>
      rcases n with ⟨n, hn⟩
      have hm : n ≤ m := hx
      cases free
      · have hr := congrFun (hread n hn (by omega)) 3
        simpa [periodRead, targets, targetLetter, Streams.ofBoundary, Streams.alphabet,
          Variable.degree, hn, hm] using hr
      · have h1 : 1 < n + 1 := by omega
        have hr := congrFun (hread (n + 1) (by omega) (by omega)) 3
        simpa [periodRead, jetRows, targets, targetLetter, Streams.ofBoundary, Streams.alphabet,
          Variable.degree, hn, h1, hm] using hr
    | zeroZ h₀ =>
      subst free
      have hr := congrFun (hread 1 (by omega) (by omega)) 3
      simpa [periodRead, jetRows, targets, targetLetter, Streams.ofBoundary, Streams.alphabet,
        Variable.degree] using hr
  · intro j hj hj'
    rcases eq_or_lt_of_le hj with rfl | hneg
    · cases free
      · exact hfix rfl
      · exact (hj' rfl rfl).elim
    · exact negative_agree (algebraMap BaseField _) hb hbase j hneg

/-- The connected repeated block recovers all outer cuts. -/
theorem connected_parent_cut_inverse (hb : B.Valid) (hc : ConnectedCuts B)
    (hend : B.cut (Fin.last r) + B.a = B.d)
    (hd : ∃ u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) u ≠ 0) (t v : Grid m l)
    (he : cellSchur (thickening B.a (parentProfile B hb t)).cells =
      cellSchur (thickening B.a (parentProfile B hb v)).cells) : t.cut = v.cut := by
  obtain ⟨h, hbase, hread⟩ := connected_prescription
    (algebraMap BaseField (SelectorField false true m)) hb hc hend
    (connected_flags_distinct hb hc hend hd) (m + 1) (targets true)
  exact recover_of_period_read hb true t v h hbase hread (fun h => Bool.noConfusion h) he

/-- Scalar extension preserves the two supported end contractions. -/
theorem map_faces {F : Type*} [Field F] (f : BaseField →+* F) (hb : B.Valid) :
    let h := f ∘ completeFrac
    C B h 0 ᵥ* (G B h 0)⁻¹ = f ∘ (C B completeFrac 0 ᵥ* (G B completeFrac 0)⁻¹) ∧
    (G B h 0)⁻¹ *ᵥ A B h (-1) = f ∘ ((G B completeFrac 0)⁻¹ *ᵥ A B completeFrac (-1)) := by
  dsimp only
  rw [(map_base_inverse f hb).2]
  exact ⟨funext fun i => (f.map_vecMul _ _ i).symm, funext fun i => (f.map_mulVec _ _ i).symm⟩

/-- When the two heads have the same span but different flags, their cap
responses supply the distinct equal-span inverse. -/
theorem distinct_parent_cut_inverse (hb : B.Valid)
    (hend : B.cut (Fin.last r) + B.a = B.d) (J : InitialHead B)
    (R : InitialHead (reflectedPeriod B)) (hg : J.span + B.a < B.cut R.tip.rev)
    (hs : J.span = R.span) (hd : ¬ (J.flags hb).SameFlags (R.flags (reflectedPeriod_valid hb hend)))
    (t v : Grid m l)
    (he : cellSchur (thickening B.a (parentProfile B hb t)).cells =
      cellSchur (thickening B.a (parentProfile B hb v)).cells) : t.cut = v.cut := by
  let f := algebraMap BaseField (SelectorField false false m)
  have hspan : (B.cut J.tip : ℤ) + B.cut R.tip.rev = B.d := by
    change B.cut J.tip = B.d - B.cut R.tip.rev at hs
    have := hb.cut_bounds R.tip.rev
    omega
  have hL := J.left_slope hb
  have hR := R.right_slope hb hend
  obtain ⟨h, hbase, hread⟩ := distinct_prescription f hb (J.flags hb)
    (R.flags (reflectedPeriod_valid hb hend)) J.tip R.tip.rev
    (fun i => by change (B.cut (J.index i) : ℤ) - (B.cut (J.index i) - B.a) = B.a; ring)
    (fun i => by change ((reflectedPeriod B).cut (R.index i) : ℤ) -
      ((reflectedPeriod B).cut (R.index i) - (reflectedPeriod B).a) = B.a; simp [reflectedPeriod])
    rfl (by change (R.span : ℤ) = (J.span : ℤ); exact_mod_cast hs.symm)
    hspan hg hd (J.left_cap hb) (R.right_cap hb hend)
    hL hR (m + 1) (targets false)
  refine recover_of_period_read hb false t v h hbase hread (fun _ => ?_) he
  rw [← map_native_stream f hb]
  obtain ⟨hu, hw⟩ := map_faces f hb
  exact split_base_of_agree hb hbase _ _ hg
    (fun i hi => by rw [hu, Function.comp_apply, hL.1 i hi, map_zero])
    (fun i hi => by rw [hw, Function.comp_apply, hR.1 i hi, map_zero])

/-- Unequal spans give four different positive offsets strictly inside each period. -/
theorem separated_parent_cut_inverse (hb : B.Valid)
    (hend : B.cut (Fin.last r) + B.a = B.d) (J : InitialHead B)
    (R : InitialHead (reflectedPeriod B)) (hg : J.span + B.a < B.cut R.tip.rev)
    (hs : J.span ≠ R.span) (t v : Grid m l)
    (he : cellSchur (thickening B.a (parentProfile B hb t)).cells =
      cellSchur (thickening B.a (parentProfile B hb v)).cells) : t.cut = v.cut := by
  let f := algebraMap BaseField (SelectorField false false m)
  let base := f ∘ completeFrac
  let I := Fin (m + 1) × Fin 4
  let n (i : I) : ℤ := (i.1.val : ℤ) + 1
  let c (i : I) := i.2 = 1 || i.2 = 3
  let a (i : I) := i.2 = 2 || i.2 = 3
  let raw (i : I) := leadingIndex B J.tip R.tip.rev (n i) (c i) (a i)
  let off (i : Fin 4) : ℤ := B.a + (if i = 1 ∨ i = 3 then (J.span : ℤ) else 0) +
    (if i = 2 ∨ i = 3 then (R.span : ℤ) else 0)
  have hJ : B.a ≤ J.span := (hb.cut_bounds J.tip).1
  have hR := ((reflectedPeriod_valid hb hend).cut_bounds R.tip).1
  change B.a ≤ R.span at hR
  have hsum : (B.a : ℤ) + J.span + R.span < B.d := by
    change (B.a : ℤ) + J.span + ((B.d - B.cut R.tip.rev : ℕ) : ℤ) < B.d
    have := hb.cut_bounds R.tip.rev
    omega
  have ha := hb.pos
  have hoff (i : Fin 4) : 0 < off i ∧ off i < B.d := by
    fin_cases i <;> norm_num [off] <;> omega
  have hoffinj : Function.Injective off := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [off] at h ⊢ <;> omega
  have hraw (i : I) : raw i = n i * B.d + off i.2 := by
    have hr : (R.span : ℤ) = (B.d : ℤ) - B.cut R.tip.rev := by
      change ((B.d - B.cut R.tip.rev : ℕ) : ℤ) = _
      have := hb.cut_bounds R.tip.rev
      omega
    rcases i with ⟨i, j⟩
    fin_cases j <;> norm_num [raw, leadingIndex, c, a, off, hr, InitialHead.span] <;> ring
  have hinj : Function.Injective raw := by
    intro i j h
    rw [hraw, hraw] at h
    have hmono {u w : I} (huw : n u < n w) :
        n u * B.d + off u.2 < n w * B.d + off w.2 := by
      have hm := mul_le_mul_of_nonneg_right (show n u + 1 ≤ n w by omega)
        (show 0 ≤ (B.d : ℤ) by positivity)
      rw [add_mul, one_mul] at hm
      have hu := hoff u.2
      have hw := hoff w.2
      omega
    have hn : n i = n j :=
      le_antisymm (le_of_not_gt (fun hlt => (hmono hlt).ne h.symm))
        (le_of_not_gt (fun hlt => (hmono hlt).ne h))
    have h₁ : i.1 = j.1 := Fin.ext (by dsimp [n] at hn; omega)
    rw [hn, add_right_inj] at h
    exact Prod.ext h₁ (hoffinj h)
  have hl := J.left_slope hb
  have hr := R.right_slope hb hend
  obtain ⟨hmL, hmR⟩ := map_faces f hb
  have hL i (hi : J.tip < i) : (C B base 0 ᵥ* (G B base 0)⁻¹) i = 0 := by
    change (C B (f ∘ completeFrac) 0 ᵥ* _) i = 0
    rw [hmL, Function.comp_apply, hl.1 i hi, map_zero]
  have hR' i (hi : i < R.tip.rev) : ((G B base 0)⁻¹ *ᵥ A B base (-1)) i = 0 := by
    change ((G B (f ∘ completeFrac) 0)⁻¹ *ᵥ _) i = 0
    rw [hmR, Function.comp_apply, hr.1 i hi, map_zero]
  have hl' : (C B base 0 ᵥ* (G B base 0)⁻¹) J.tip ≠ 0 := by
    change (C B (f ∘ completeFrac) 0 ᵥ* _) J.tip ≠ 0
    rw [hmL, Function.comp_apply, map_ne_zero_iff f f.injective]
    exact hl.2
  have hr' : ((G B base 0)⁻¹ *ᵥ A B base (-1)) R.tip.rev ≠ 0 := by
    change ((G B (f ∘ completeFrac) 0)⁻¹ *ᵥ _) R.tip.rev ≠ 0
    rw [hmR, Function.comp_apply, map_ne_zero_iff f f.injective]
    exact hr.2
  obtain ⟨h, hbase, hread⟩ := four_stream_surjective hb base J.tip R.tip.rev hL hR' hl' hr'
    n (fun i => by dsimp [n]; omega) c a hinj (fun i => targets false (i.1.val + 1) i.2)
  refine recover_of_period_read hb false t v h hbase (fun k hk hkm => ?_) (fun _ => ?_) he
  · let i : Fin (m + 1) := ⟨k - 1, by omega⟩
    have hki : i.val + 1 = k := by dsimp [i]; omega
    funext j
    have hj := hread (i, j)
    have hn : n (i, j) = k := by dsimp [n]; exact_mod_cast hki
    rw [hki, hn] at hj
    fin_cases j <;> simpa [periodRead, c, a] using hj
  · rw [← map_native_stream f hb]
    exact split_base_of_agree hb hbase _ _ hg hL hR'

end SkewRibbonThickening.BoundaryResponse
