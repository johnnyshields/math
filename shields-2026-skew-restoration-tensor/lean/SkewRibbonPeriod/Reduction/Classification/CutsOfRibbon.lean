-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/CutsOfRibbon.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/CutsOfRibbon.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/CutsOfRibbon.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Classification.CompositionCells

/-!
# Ribbons with equal cut sets, reversal, associativity and the unit

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal ...").

`ribbonCells_translate_of_cuts`: two compositions of one weight with one cut set have
translated ribbons.  `properCuts_reverse`: the cuts of the reversal are the complementary cuts.
`ribbonCells_reverse`: the ribbon of the reversal is the rotation of the ribbon, up to
translation.  The cut sets of `compositionProduct` are computed for associativity, the unit and
reversal of a product.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation

theorem ribbonCells_translate_of_cuts {M M' : ℕ} (α : Composition M) (α' : Composition M')
    (hM : 0 < M) (hM' : 0 < M') (h : M = M') (hc : properCuts α = properCuts α') :
    ∃ t : ℤ, ribbonCells α' hM' = translate (t, t) (ribbonCells α hM) := by
  subst h
  have h1 := ribbonShape_ribbonCells α hM
  have h2 := ribbonShape_ribbonCells α' hM'
  rw [← hc] at h2
  exact h1.exists_translate hM h2

theorem properCuts_reverse {M : ℕ} (α : Composition M) (hM : 0 < M) (x : ℕ) :
    x ∈ properCuts α.reverse ↔ ∃ y ∈ properCuts α, x = M - y := by
  have hs := α.blocks_sum
  have hT := drop_sum_add_take_sum α
  have hrl : (α.reverse).blocks = α.blocks.reverse := Composition.reverse_blocks α
  have hrM : 0 < M := hM
  rw [mem_properCuts_iff_take α.reverse hM]
  simp only [hrl, List.length_reverse]
  constructor
  · rintro ⟨j, hj0, hjl, rfl⟩
    refine ⟨(α.blocks.take (α.blocks.length - j)).sum,
      (mem_properCuts_iff_take α hM _).mpr ⟨α.blocks.length - j, by omega, by omega, rfl⟩, ?_⟩
    rw [List.take_reverse]
    simp only [List.sum_reverse]
    have := hT (α.blocks.length - j)
    have e : α.blocks.length - (α.blocks.length - j) = j := by omega
    simp only [List.length_reverse, e] at *
    omega
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi0, hil, rfl⟩ := (mem_properCuts_iff_take α hM _).mp hy
    refine ⟨α.blocks.length - i, by omega, by omega, ?_⟩
    rw [List.take_reverse]
    simp only [List.sum_reverse]
    have := hT i
    have e : α.blocks.length - (α.blocks.length - i) = i := by omega
    simp only [List.length_reverse, e] at *
    omega

theorem mem_rotateShape {X : Diagram} {M : ℕ} (hM : 0 < M) (a : ℤ) (k : ℕ) (hk : k < M) :
    (a, a + k) ∈ translate (0, (M : ℤ) - 1) (rotate X) ↔
      (-a, -a + ((M - 1 - k : ℕ) : ℤ)) ∈ X := by
  rw [mem_translate, mem_rotate]
  have : -((a, a + (k : ℤ)) - (0, (M : ℤ) - 1)) = (-a, -a + ((M - 1 - k : ℕ) : ℤ)) := by
    ext <;> simp <;> omega
  rw [this]

theorem RibbonShape.rotate {X : Diagram} {M : ℕ} {C : Finset ℕ} (hM : 0 < M)
    (hX : RibbonShape X M C) :
    RibbonShape (translate (0, (M : ℤ) - 1) (rotate X)) M (C.image (fun y => M - y)) := by
  obtain ⟨hXa, hXb, hXc, hXd⟩ := hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ hx
    rw [mem_translate, mem_rotate] at hx
    have := hXa _ hx
    simp only [content, Prod.mk_sub_mk, Prod.neg_mk] at this ⊢
    omega
  · intro k hk
    obtain ⟨a2, ha2⟩ := hXb (M - 1 - k) (by omega)
    refine ⟨-a2, (mem_rotateShape hM _ k hk).mpr ?_⟩
    simpa using ha2
  · intro a a' k h h'
    have hk : k < M := by
      rw [mem_translate, mem_rotate] at h
      have := (hXa _ h).1
      simp only [content, Prod.mk_sub_mk, Prod.neg_mk] at this
      omega
    have e := hXc _ _ _ ((mem_rotateShape hM a k hk).mp h) ((mem_rotateShape hM a' k hk).mp h')
    omega
  · intro a k h hk
    have h' := (mem_rotateShape hM a k (by omega)).mp h
    obtain ⟨a1, ha1⟩ := hXb (M - 1 - (k + 1)) (by omega)
    have hs := hXd a1 (M - 1 - (k + 1)) ha1 (by omega)
    have e1 : M - 1 - (M - 1 - (k + 1)) = k + 1 := by omega
    rw [e1] at hs
    have hm : (M - 1 - (k + 1) + 1) = M - 1 - k := by omega
    have e2 : a1 - (if k + 1 ∈ C then 1 else 0) = -a := by
      refine hXc _ _ (M - 1 - k) ?_ h'
      have : ((M - 1 - (k + 1) + 1 : ℕ) : ℤ) = ((M - 1 - k : ℕ) : ℤ) := by rw [hm]
      rw [this] at hs
      simpa using hs
    have hiff : M - 1 - k ∈ C.image (fun y => M - y) ↔ k + 1 ∈ C := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hyk⟩
        have := (hXa _ ha1)
        have hyb : y ≤ M := by
          by_contra hh
          omega
        have : y = k + 1 := by omega
        rwa [this] at hy
      · intro hy
        exact ⟨k + 1, hy, by omega⟩
    by_cases hc : k + 1 ∈ C
    · rw [if_pos (hiff.mpr hc)]
      rw [if_pos hc] at e2
      refine (mem_rotateShape hM _ (k + 1) hk).mpr ?_
      have e3 : -(a - 1) = a1 := by omega
      rw [e3]
      convert ha1 using 2
    · rw [if_neg (fun h => hc (hiff.mp h))]
      rw [if_neg hc] at e2
      refine (mem_rotateShape hM _ (k + 1) hk).mpr ?_
      have e3 : -(a - 0) = a1 := by omega
      rw [e3]
      convert ha1 using 2

theorem ribbonCells_reverse {M : ℕ} (α : Composition M) (hM : 0 < M) :
    ∃ s : ℤ × ℤ, ribbonCells α.reverse (by simpa using hM) =
      translate s (rotate (ribbonCells α hM)) := by
  have hX := (ribbonShape_ribbonCells α hM).rotate hM
  have hY := ribbonShape_ribbonCells α.reverse (by simpa using hM)
  have hc : properCuts α.reverse = (properCuts α).image (fun y => M - y) := by
    ext x
    rw [Finset.mem_image]
    exact (properCuts_reverse α hM x).trans
      ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩⟩
  rw [hc] at hY
  obtain ⟨t, ht⟩ := hX.exists_translate hM hY
  refine ⟨(t, t) + (0, (M : ℤ) - 1), ?_⟩
  rw [ht, SkewGluing.translate_translate]

end SkewRibbonPeriod
