/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.EqualEndGeometry
import SkewRibbonThickening.BoundaryResponse.MatchedRank

/-!
# Facing heads of a split repeated board

Equality of the normalized end components in `sec:reflection` of
`shields-2026-skew-ribbon-thickening.tex` gives the ordered physical
partition used in the delayed response.
-/

namespace SkewRibbonThickening.BoundaryResponse

open BoundaryBoard SkewCoframeRigidity.RowCap

variable {r : ℕ} {B : Period (r + 1)}

/-- Partition the complete repeated board around two matched heads, retaining
all intervening cuts. The right component is read from the outside inward. -/
theorem facingHeads_of_sameFlags (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d)
    (J : InitialHead B) (R : InitialHead (reflectedPeriod B))
    (hg : J.span + B.a < B.cut R.tip.rev)
    (hmatch : (J.flags hb).SameFlags (R.flags (reflectedPeriod_valid hb he))) :
    ∃ s m, ∃ F : FacingHeads B s m, StrictMono F.left ∧
      ∀ i : Fin s, B.cut (F.left i.succ) ≤ B.cut (F.left i.castSucc) + B.a := by
  classical
  let hr := reflectedPeriod_valid hb he
  obtain ⟨hs, hx, _⟩ := hmatch
  let cast : Fin (J.s + 1) ≃ Fin (R.s + 1) := finCongr (congrArg Nat.succ hs)
  let L := J.index
  let V := fun i => (R.index (cast i)).rev
  have hsep : J.tip < R.tip.rev := by
    by_contra! h
    have := hb.mono.monotone h
    change B.cut J.tip + B.a < B.cut R.tip.rev at hg
    omega
  let Middle := {i : Fin (r + 1) // J.tip < i ∧ i < R.tip.rev}
  let m := Fintype.card Middle
  let mid : Fin m ≃ Middle := (Fintype.equivFin Middle).symm
  let U := fun i : Fin m => (mid i).val
  have hm (i : Fin m) : J.tip < U i ∧ U i < R.tip.rev := (mid i).property
  have hl (i) : L i ≤ J.tip := J.mono.monotone (Fin.le_last i)
  have hv (i) : R.tip.rev ≤ V i := Fin.rev_le_rev.mpr (R.mono.monotone (Fin.le_last (cast i)))
  let f : Fin (J.s + 1) ⊕ (Fin m ⊕ Fin (J.s + 1)) → Fin (r + 1) :=
    Sum.elim L (Sum.elim U V)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      rcases a with i | (i | i) <;> rcases b with j | (j | j) <;> dsimp only [f, Sum.elim_inl, Sum.elim_inr] at hab
      · exact congrArg Sum.inl (J.mono.injective hab)
      · exact ((hm j).1.not_ge (show U j ≤ J.tip from hab ▸ hl i)).elim
      · exact (hsep.not_ge ((hv j).trans (hab ▸ hl i))).elim
      · exact ((hm i).1.not_ge (show U i ≤ J.tip from hab.symm ▸ hl j)).elim
      · exact congrArg (Sum.inr ∘ Sum.inl) (mid.injective (Subtype.ext hab))
      · exact ((hm i).2.not_ge (show R.tip.rev ≤ U i from hab.symm ▸ hv j)).elim
      · exact (hsep.not_ge ((hv i).trans (hab.symm ▸ hl j))).elim
      · exact ((hm j).2.not_ge (show R.tip.rev ≤ U j from hab ▸ hv i)).elim
      · exact congrArg (Sum.inr ∘ Sum.inr) (cast.injective (R.mono.injective (Fin.rev_injective hab)))
    · intro i
      by_cases h : i ≤ J.tip
      · obtain ⟨j, hj⟩ := (J.mem_iff hb i).mpr h
        exact ⟨.inl j, hj⟩
      by_cases h' : R.tip.rev ≤ i
      · have h'' : i.rev ≤ R.tip := by simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr h'
        obtain ⟨j, hj⟩ := (R.mem_iff hr i.rev).mpr h''
        refine ⟨.inr (.inr (cast.symm j)), ?_⟩
        change (R.index (cast (cast.symm j))).rev = i
        rw [cast.apply_symm_apply, hj, Fin.rev_rev]
      · exact ⟨.inr (.inl (mid.symm ⟨i, lt_of_not_ge h, lt_of_not_ge h'⟩)),
          congrArg Subtype.val (mid.apply_symm_apply _)⟩
  let e := Equiv.ofBijective f hf
  have hcut (i : Fin (J.s + 1)) : B.cut (L i) + B.cut (V i) = B.d := by
    have h := hx i
    change (B.cut (L i) : ℤ) = ((B.d - B.cut (V i) : ℕ) : ℤ) at h
    have hbound := hb.cut_bounds (V i)
    omega
  refine ⟨J.s, m, ⟨e, J.first, ?_, hcut, ?_, ?_⟩, J.mono, J.connected⟩
  · change (R.index (cast 0)).rev = Fin.last r
    have hz : cast 0 = 0 := Fin.ext rfl
    rw [hz]
    change (R.e (.inl 0)).rev = _
    rw [R.first, Fin.rev_zero]
  · intro i j
    have hi := hb.mono.monotone (hl i)
    cases j with
    | inl j => exact (Nat.add_le_add_right hi _).trans_lt (J.gap_of_tip_lt (hm j).1)
    | inr j => exact (Nat.add_le_add_right hi _).trans_lt (hg.trans_le (hb.mono.monotone (hv j)))
  · intro i j
    have hlt : R.tip < (U i).rev := by
      simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr (hm i).2
    have h := R.gap_of_tip_lt hlt
    change (B.d - B.cut R.tip.rev) + B.a < B.d - B.cut (U i).rev.rev at h
    rw [Fin.rev_rev] at h
    have hh := hb.cut_bounds R.tip.rev
    have h' := hb.mono.monotone (hv j)
    change B.cut (U i) + B.a < B.cut (V j)
    omega

end SkewRibbonThickening.BoundaryResponse
