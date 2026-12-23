/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryWords.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Words.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# At most two labeled residues vary: the word-level count

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`): "Hence
across the smaller bands ... All gap triangles agree. ... In a head each `Y`-bit is at most its
initial counterpart ... conversely each `Y`-bit is at least its terminal counterpart ... The two
populations are therefore `a + 2`, `a`. ... Only two labeled residues can vary."

`VaryBands N q a M X Y` collects the word-level inputs for words `X`, `Y` of span `N = M q + a`
at pitch `q` and phase `a < q`:

* the gap bits (`a < i % q`) are constant along each residue class;
* in a head (`i % q ≤ a`) each `Y`-bit is at most the initial bit `Y (i % q)` and at least the
  terminal bit `Y (M q + i % q)`, and each `X`-bit is at least the initial and at most the terminal
  bit (the supports `Y`, `1 - X` are both sandwiched);
* the head supports have total `a + 2` at the initial head and `a` at the terminal head.

`card_varies_le_two`: then at most two labeled residues vary.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Words Finset

/-- The word-level inputs of `lem:smaller`. -/
structure VaryBands (N q a M : ℕ) (X Y : ℕ → ℤ) : Prop where
  hq : 0 < q
  ha : a < q
  hN : N = M * q + a
  Y01 : ∀ i, i ≤ N → Y i = 0 ∨ Y i = 1
  X01 : ∀ i, i ≤ N → X i = 0 ∨ X i = 1
  gapY : ∀ i j, i ≤ N → j ≤ N → i % q = j % q → a < i % q → Y i = Y j
  gapX : ∀ i j, i ≤ N → j ≤ N → i % q = j % q → a < i % q → X i = X j
  upY : ∀ i, i ≤ N → i % q ≤ a → Y i ≤ Y (i % q)
  upX : ∀ i, i ≤ N → i % q ≤ a → X (i % q) ≤ X i
  dnY : ∀ i, i ≤ N → i % q ≤ a → Y (M * q + i % q) ≤ Y i
  dnX : ∀ i, i ≤ N → i % q ≤ a → X i ≤ X (M * q + i % q)
  cnt0 : ∑ r ∈ range (a + 1), (Y r + (1 - X r)) = (a : ℤ) + 2
  cntM : ∑ r ∈ range (a + 1), (Y (M * q + r) + (1 - X (M * q + r))) = (a : ℤ)

/-- **At most two labeled residues vary.** -/
theorem card_varies_le_two {N q a M : ℕ} {X Y : ℕ → ℤ} (h : VaryBands N q a M X Y) :
    (variesSet N q X Y).card ≤ 2 := by
  classical
  set DY : Finset ℕ := (range (a + 1)).filter (fun r => Y r = 1 ∧ Y (M * q + r) = 0) with hDY
  set DX : Finset ℕ := (range (a + 1)).filter (fun r => X r = 0 ∧ X (M * q + r) = 1) with hDX
  have hsub : variesSet N q X Y ⊆
      (DY.image (fun r => (Label.Y, r))) ∪ (DX.image (fun r => (Label.X, r))) := by
    intro ⟨ℓ, r⟩ hmem
    have hm := mem_variesSet.mp hmem
    unfold Varies at hm
    obtain ⟨hr, i, hi, j, hj, hir, hjr, hne⟩ := hm
    dsimp only at hr hir hjr hne
    simp only [Finset.mem_range] at hi hj
    have hiN : i ≤ N := by omega
    have hjN : j ≤ N := by omega
    by_cases hra : a < r
    · exfalso
      cases ℓ
      · exact hne (h.gapX i j hiN hjN (by omega) (by omega))
      · exact hne (h.gapY i j hiN hjN (by omega) (by omega))
    · have hra' : r ≤ a := not_lt.mp hra
      have hMr : M * q + r ≤ N := by rw [h.hN]; omega
      have hrN : r ≤ N := by rw [h.hN]; omega
      have hrmod : r % q = r := Nat.mod_eq_of_lt hr
      simp only [Finset.mem_union, Finset.mem_image]
      cases ℓ
      · right
        refine ⟨r, ?_, rfl⟩
        have a1 := h.upX i hiN (by omega)
        have a2 := h.dnX i hiN (by omega)
        have b1 := h.upX j hjN (by omega)
        have b2 := h.dnX j hjN (by omega)
        have c1 := h.dnX r hrN (by omega)
        rw [hir] at a1 a2
        rw [hjr] at b1 b2
        rw [hrmod] at c1
        have x1 := h.X01 r hrN
        have x2 := h.X01 (M * q + r) hMr
        have x3 := h.X01 i hiN
        have x4 := h.X01 j hjN
        simp only [word] at hne
        simp only [hDX, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, by omega⟩
      · left
        refine ⟨r, ?_, rfl⟩
        have a1 := h.upY i hiN (by omega)
        have a2 := h.dnY i hiN (by omega)
        have b1 := h.upY j hjN (by omega)
        have b2 := h.dnY j hjN (by omega)
        have c1 := h.dnY r hrN (by omega)
        rw [hir] at a1 a2
        rw [hjr] at b1 b2
        rw [hrmod] at c1
        have y1 := h.Y01 r hrN
        have y2 := h.Y01 (M * q + r) hMr
        have y3 := h.Y01 i hiN
        have y4 := h.Y01 j hjN
        simp only [word] at hne
        simp only [hDY, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, by omega⟩
  have hcardY : (DY.card : ℤ) = ∑ r ∈ range (a + 1), (Y r - Y (M * q + r)) := by
    rw [hDY, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    have hMr : M * q + r ≤ N := by rw [h.hN]; omega
    have hrN : r ≤ N := by rw [h.hN]; omega
    have hrmod : r % q = r := Nat.mod_eq_of_lt (by have := h.ha; omega)
    have c1 := h.dnY r hrN (by rw [hrmod]; omega)
    rw [hrmod] at c1
    have y1 := h.Y01 r hrN
    have y2 := h.Y01 (M * q + r) hMr
    split_ifs with hc <;> omega
  have hcardX : (DX.card : ℤ) = ∑ r ∈ range (a + 1), (X (M * q + r) - X r) := by
    rw [hDX, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    have hMr : M * q + r ≤ N := by rw [h.hN]; omega
    have hrN : r ≤ N := by rw [h.hN]; omega
    have hrmod : r % q = r := Nat.mod_eq_of_lt (by have := h.ha; omega)
    have c1 := h.dnX r hrN (by rw [hrmod]; omega)
    rw [hrmod] at c1
    have y1 := h.X01 r hrN
    have y2 := h.X01 (M * q + r) hMr
    split_ifs with hc <;> omega
  have hsum : (DY.card : ℤ) + DX.card = 2 := by
    rw [hcardY, hcardX, ← Finset.sum_add_distrib]
    have e : ∀ r ∈ range (a + 1), (Y r - Y (M * q + r)) + (X (M * q + r) - X r) =
        (Y r + (1 - X r)) - (Y (M * q + r) + (1 - X (M * q + r))) := fun r _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, h.cnt0, h.cntM]
    ring
  calc (variesSet N q X Y).card
      ≤ ((DY.image (fun r => (Label.Y, r))) ∪ (DX.image (fun r => (Label.X, r)))).card :=
        Finset.card_le_card hsub
    _ ≤ (DY.image (fun r => (Label.Y, r))).card + (DX.image (fun r => (Label.X, r))).card :=
        Finset.card_union_le _ _
    _ ≤ DY.card + DX.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 := by omega

end SkewRestorationClock.Domino
