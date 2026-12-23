/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadBridge8.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LeadBridge7
import SkewRestorationClock.Domino.SignedBridge4

/-!
# `SignedRegular` from `thm:pitch`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`).

`leadingListsOfCtx`: the leading lists of every lift context (`LeadLists`), from `lem:leading`
(`leadLists_core`), the chosen active shift and `eq:generate`.  `signedRegular_of_pitch`:
`SignedRegular` from `ThmPitch` alone.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

theorem leadingListsOfCtx : LeadingListsOfCtx := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hset := ctx.setting
  have hp2 := hset.hp
  haveI : NeZero p := ⟨by omega⟩
  have hp : 0 < p := by omega
  obtain ⟨K', _, _, ζ, hζ, hpK, h2, hqeq, hmax, hsk⟩ := hset.root
  have hbase := leadBase_domino_normalized_of hp2 hζ hpK h2 hsk
  obtain ⟨h', hh', hhne, hDr⟩ := exists_greatest_reach (L := K') _ hset.both.1
  obtain ⟨b', hb', hBne, hBr⟩ := exists_greatest_reach (L := K') _ hset.both.2
  have hLH := LeadHyp.mk hbase hDr hBr
  have hgZ := greatestReach_eq hh' hhne hDr
  have hgB := greatestReach_eq hb' hBne hBr
  have hhh : h = h' := by rw [hset.hh, hgZ]
  have hbb : b = b' := by rw [hset.hb, hgB]
  subst hhh hbb
  obtain ⟨x₀, hx₀, hxmax⟩ := hmax
  rw [hgZ] at hx₀ hxmax
  rw [hgB] at hxmax
  have hm₀ : ∃ x ∈ levelSupport ζ (constMat (redMat S₁ S₂ S₃)) p h, addOrderOf x = addOrderOf x₀ ∧
      ∀ y ∈ levelSupport ζ (constMat (redMat S₁ S₂ S₃)) p h ∪
        levelSupport ζ (constMat (blueMat S₁ S₂ S₄)) p b, addOrderOf y ≤ addOrderOf x₀ :=
    ⟨x₀, hx₀, rfl, hxmax⟩
  have hq : blueOrder (colorDataOfLeadHyp (σ := ℕ+) hζ hpK hLH hh' hb' hBne) = q := by
    rw [hqeq]
    unfold blueQ blueOrder
    rw [hgB]
    rfl
  obtain ⟨A, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8⟩ :=
    leadLists_core hζ hpK h2 hLH hh' hb' hBne hm₀ hq
  have hch := hset.chosen.1
  obtain ⟨hx0, hxp, hθ⟩ := hch
  have hθ' := hθ
  unfold theta at hθ'
  have hxq : q ∣ x := by
    by_contra hn
    exact hθ' (by simp [hn])
  have hsZ : sZ p (redMat S₁ S₂ S₃) (-(h : ℤ)) ((h : ℤ) + x) =
      theta (redMat S₁ S₂ S₃) h q x := by
    have := sZ_nat hp (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + x)
    push_cast at this
    rw [this]
    unfold theta
    rw [if_pos hxq]
  refine ⟨⟨A, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8⟩, hx0, hxp, hxq, by rw [hsZ]; exact hθ, ?_⟩
  intro y hy
  have hgen := hset.gen
  unfold GeneratesLiftCycle at hgen
  have hS := gcd_mem_closure ((insert p ((Finset.Ioo 0 p).filter fun x => theta (redMat S₁ S₂ S₃) h q x ≠ 0)))
  rw [hgen] at hS
  have hle : AddSubgroup.closure (((↑) : ℕ → ℤ) '' (((insert p ((Finset.Ioo 0 p).filter fun x =>
      theta (redMat S₁ S₂ S₃) h q x ≠ 0)) : Finset ℕ) : Set ℕ)) ≤ AddSubgroup.closure
      (insert (p : ℤ) {n : ℤ | 0 < n ∧ n < p ∧ sZ p (redMat S₁ S₂ S₃) (-(h : ℤ)) ((h : ℤ) + n) ≠ 0 ∧
        (q : ℤ) ∣ n}) := by
    rw [AddSubgroup.closure_le]
    rintro z ⟨n, hn, rfl⟩
    apply AddSubgroup.subset_closure
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Ioo] at hn
    rcases hn with rfl | ⟨⟨hn0, hnp⟩, hnθ⟩
    · exact Or.inl rfl
    · right
      have hnq : q ∣ n := by
        by_contra hn'
        exact hnθ (by unfold theta; simp [hn'])
      refine ⟨by exact_mod_cast hn0, by exact_mod_cast hnp, ?_, by exact_mod_cast hnq⟩
      have := sZ_nat hp (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + n)
      push_cast at this
      rw [this]
      intro h0
      apply hnθ
      unfold theta
      rw [if_pos hnq]; exact h0
  have hq' := hle hS
  obtain ⟨k, hk⟩ := hy
  rw [hk]
  exact AddSubgroup.zsmul_mem _ hq' k |> fun h => by simpa [mul_comm] using h

theorem signedRegular_of_pitch (hThm : ThmPitch) : SignedRegular :=
  signedRegular_of_lead hThm leadingListsOfCtx

end SkewRestorationClock.Domino
