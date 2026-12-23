/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.EqualEndRecovery
import SkewRibbonThickening.MatchedGeometry
import SkewRibbonThickening.UnequalThreshold

/-!
# Literal recovery at the endpoint width

Formalizes `thm:aligned-inverse` of `shields-2026-skew-ribbon-thickening.tex`.
The matching-head case retains the dependent first terminal coefficient.
-/

namespace SkewRibbonThickening

open BoundaryBoard BoundaryResponse CutSupport SkewGluing
open scoped Matrix

private noncomputable def matchedLetter {m : ℕ} (x : Variable true false) :
    SelectorField true false m :=
  if hx : x.degree ≤ m then
    algebraMap (MvPolynomial (BoundedVariable true false m) BaseField) _ (MvPolynomial.X ⟨x, hx⟩)
  else 0

private noncomputable def matchedTargets {m : ℕ} (k : ℕ) : Fin 4 → SelectorField true false m :=
  if hk : 0 < k then
    let p : ℕ+ := ⟨k, hk⟩
    let q : ℕ+ := ⟨k + 1, by omega⟩
    ![matchedLetter (.t p), matchedLetter (.p p), matchedLetter (.z p),
      matchedLetter (.p q) - matchedLetter (.q q (fun _ => by change k + 1 ≠ 1; omega))]
  else 0

set_option maxHeartbeats 900000 in
private theorem matched_parent_cut_inverse {r m l : ℕ} {B : Period (r + 1)} (hb : B.Valid)
    (hend : B.cut (Fin.last r) + B.a = B.d) (J : InitialHead B) (R : InitialHead (reflectedPeriod B))
    (hg : J.span + B.a < B.cut R.tip.rev)
    (hmatch : (J.flags hb).SameFlags (R.flags (reflectedPeriod_valid hb hend)))
    (hd : ∃ u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) u ≠ 0)
    (t v : Grid m l)
    (he : cellSchur (thickening B.a (parentProfile B hb t)).cells =
      cellSchur (thickening B.a (parentProfile B hb v)).cells) : t.cut = v.cut := by
  obtain ⟨s, q, F, hmono, hconn⟩ := facingHeads_of_sameFlags hb hend J R hg hmatch
  let f := algebraMap BaseField (SelectorField true false m)
  let c := stream B completeFrac true false 1 - stream B completeFrac false true 1
  obtain ⟨h, hbase, hread⟩ := F.matched_prescription hb hmono hconn hd f m matchedTargets
  refine cut_eq_of_prescribed_alphabet hb true false c (stream B completeFrac true true) t v
    (fun _ => equal_Z_zero_ne hb) h hbase ?_ ?_ ?_ he
  · rintro ⟨x, hx⟩
    cases x with
    | t p =>
      rcases p with ⟨p, hp⟩
      have hm : p ≤ m := hx
      have hr := congrFun (hread p hp hm) 0
      simpa [FacingHeads.matchedRead, matchedTargets, matchedLetter, Streams.ofBoundary,
        Streams.alphabet, Variable.degree, hp, hp.ne', hm] using hr
    | p p =>
      rcases p with ⟨p, hp⟩
      have hm : p ≤ m := hx
      have hr := congrFun (hread p hp hm) 1
      simpa [FacingHeads.matchedRead, matchedTargets, matchedLetter, Streams.ofBoundary,
        Streams.alphabet, Variable.degree, hp, hp.ne', hm] using hr
    | z p =>
      rcases p with ⟨p, hp⟩
      have hm : p ≤ m := hx
      have hr := congrFun (hread p hp hm) 2
      simpa [FacingHeads.matchedRead, matchedTargets, matchedLetter, Streams.ofBoundary,
        Streams.alphabet, Variable.degree, hp, hm] using hr
    | q p hp₁ =>
      rcases p with ⟨p, hp⟩
      have hm : p ≤ m := hx
      have hp' := hp₁ rfl
      change p ≠ 1 at hp'
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 1 := ⟨p - 1, by omega⟩
      have hk : 0 < k := by omega
      have hP := congrFun (hread (k + 1) hp hm) 1
      have hW := congrFun (hread k hk (by omega)) 3
      simp [FacingHeads.matchedRead, matchedTargets, matchedLetter, Variable.degree, hp, hk, hm] at hP hW
      rw [hP] at hW
      have hQ := sub_right_inj.mp hW
      change (if k + 1 = 0 then 0 else stream B h false true ((k + 1 : ℕ) : ℤ)) = _
      rw [ite_eq_right (Nat.succ_ne_zero k)]
      simpa only [Nat.cast_add, Nat.cast_one] using! hQ
    | zeroZ hzero => exact Bool.noConfusion hzero
  · intro _
    have hn (j : ℤ) (hj : j < 0) : (f ∘ completeFrac) j = 0 := by
      rw [Function.comp_apply, completeFrac_of_neg hj, map_zero]
    have h0 : (f ∘ completeFrac) 0 = 1 := by rw [Function.comp_apply, completeFrac_zero, map_one]
    have hW := F.W_one_of_agree hb hend (f ∘ completeFrac) h hn h0 (map_base_inverse f hb).1 hbase
    rw [map_native_stream f hb, map_native_stream f hb, ← map_sub] at hW
    change stream B h false true 1 = stream B h true false 1 - f c
    linear_combination -hW
  · intro j hj _
    rcases eq_or_lt_of_le hj with rfl | hj'
    · rw [← map_native_stream f hb]
      obtain ⟨hu, hw⟩ := map_faces f hb
      exact split_base_of_agree hb hbase _ _ hg
        (fun i hi => by rw [hu, Function.comp_apply, (J.left_slope hb).1 i hi, map_zero])
        (fun i hi => by rw [hw, Function.comp_apply, (R.right_slope hb hend).1 i hi, map_zero])
    · exact negative_agree f hb hbase j hj'

/-- Nonpalindromic suffixes determine the literal outer word at the shorter endpoint. -/
theorem fixed_inner_inverse (ρ : RibbonWord) (hne : reverseWord ρ ≠ ρ) :
    Function.Injective fun A : RibbonWord => wordSchur (endpointWidth ρ) (composeWord A ρ) := by
  classical
  by_cases heq : ρ.val.headD 0 = ρ.val.getLastD 0
  · have hlen : 2 ≤ ρ.val.reverse.length := by
      rcases ρ with ⟨ρ, hp, hn⟩
      rcases ρ with _ | ⟨x, _ | ⟨y, l⟩⟩
      · exact (hn rfl).elim
      · exact (hne (Subtype.ext rfl)).elim
      · simp
    obtain ⟨r, hr⟩ : ∃ r, ρ.val.reverse.length = r + 2 :=
      ⟨ρ.val.reverse.length - 2, by omega⟩
    let B := periodOfWord ρ hr
    have hends := periodOfWord_ends ρ hr
    have hend : B.cut (Fin.last r) + B.a = B.d := by
      change B.a = ρ.val.getLastD 0 ∧ B.cut (Fin.last r) + ρ.val.headD 0 = B.d at hends
      omega
    let hb := periodOfWord_valid ρ hr hend.le
    have hwidth : endpointWidth ρ = B.a := (min_eq_right heq.ge).trans hends.1.symm
    rw [hwidth]
    have hre : PeriodRepresents B (reverseWord ρ) := periodOfWord_represents ρ hr
    have hn : reverseWord (reverseWord ρ) ≠ reverseWord ρ := fun h => hne
      (h.symm.trans (reverseWord_reverseWord _))
    have hd := exists_cut_defect_of_asymmetric hb hre hn
    apply fixed_inner_of_parent_cut_inverse B hb hre
    intro m l t v ht
    by_cases hc : ConnectedCuts B
    · exact connected_parent_cut_inverse hb hc hend hd t v ht
    obtain ⟨J⟩ := InitialHead.exists_head hb
    obtain ⟨R⟩ := InitialHead.exists_head (reflectedPeriod_valid hb hend)
    have hg := J.facing_gap R hb hend hc
    by_cases hs : J.span = R.span
    · by_cases hmatch : (J.flags hb).SameFlags (R.flags (reflectedPeriod_valid hb hend))
      · exact matched_parent_cut_inverse hb hend J R hg hmatch hd t v ht
      · exact distinct_parent_cut_inverse hb hend J R hg hs hmatch t v ht
    · exact separated_parent_cut_inverse hb hend J R hg hs t v ht
  · exact fixed_inner_unequal ρ heq

end SkewRibbonThickening
