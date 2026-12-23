/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinOccExcursion.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Windows.BordersWinOccComposite
import SkewRestorationClock.Strip.WordsGridWitness
import SkewRestorationClock.Strip.Bounds

/-!
# A positive component of a composite mate is an excursion of the outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): a cell component of the mate `ω ∘ A` that starts at `a p` and ends at
`(a + l) p + width` is a window of heights `1, ≥ 2, …, ≥ 2, 1`; the heights of `ω ∘ A` at the head
phases are those of `A` (`heightB_compose_head`) and at the private phases too
(`heightB_compose_private`), so the outer `A` has height `1` before `a`, at least `2` on
`[a, a + l)` and `1` at `a + l`.

* `closedWord_of_isPosComp`: that excursion makes the shifted outer words a closed word of span
  `l` (`closedWord_shift`).
* `Setting.exists_composite_occurrence`: with `exists_restriction` and
  `Setting.cellOf_eq_translate_composite`, the occurrence `i + 1` of a composite mate is a
  translate of `ω ∘ D` for a connected skew `D` of span `l`, with no condition on the outer bits
  other than the position `a p` of the occurrence, its span, and `1 ≤ a`, `a + l < span A`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip

variable {ω : MarkedInner} {p : ℕ}

/-- **The shifted outer words of a composite mate's positive component form a closed word.** -/
theorem closedWord_of_isPosComp {n : ℕ} (PF : Profile n) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hv : ∃ v, ω.compose A = translate v PF.cells) {a l : ℕ} (ha : 1 ≤ a) (hl : 0 < l)
    (hal : a + l < span A)
    (hc : IsPosComp (profRows PF, profCols PF) (a * p) ((a + l) * p + ω.width)) :
    ClosedWord l (fun j => wordX A (a + j)) (fun j => wordY A (a + j)) := by
  have hw := width_lt_of_legal hω hp
  have hspA := span_compose_nat hω hp hA
  have hspP : Prof.span PF = span A * p + ω.width := by
    obtain ⟨v, hv⟩ := hv
    rw [hv, SkewGluing.span_translate, Prof.span_cells] at hspA
    exact hspA
  have hap : 1 ≤ a * p := Nat.mul_pos (by omega) (by omega)
  have hb : (a + l) * p + ω.width < Prof.span PF := by
    have : (a + l + 1) * p ≤ span A * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (a + l + 1) * p = (a + l) * p + p := by ring
    omega
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp PF hv hap hb hc
  have hhead : ∀ j, j < span A → heightB (ω.compose A) (j * p + ω.width) = heightB A j :=
    fun j hj => heightB_compose_head hω hp hf hA hj
  have hpriv : heightB (ω.compose A) ((a - 1 + 1) * p - 1) = heightB A (a - 1) :=
    heightB_compose_private hω hp hf hA (by omega)
  rw [show a - 1 + 1 = a by omega] at hpriv
  have hH0 : heightB A (a - 1) = 1 := hpriv ▸ h0
  have hHend : heightB A (a + l) = 1 := by rw [← hhead _ hal]; exact hend
  have hHpos : ∀ j, a ≤ j → j < a + l → 2 ≤ heightB A j := by
    intro j hj1 hj2
    rw [← hhead j (by omega)]
    apply hpos
    · have : a * p ≤ j * p := Nat.mul_le_mul_right p hj1
      omega
    · have : (j + 1) * p ≤ (a + l) * p := Nat.mul_le_mul_right p hj2
      have h2 : (j + 1) * p = j * p + p := by ring
      omega
  have hsucc : ∀ j, heightB A (j + 1) = heightB A j + (wordY A (j + 1) - wordX A (j + 1)) := by
    intro j; unfold heightB; exact wordHeight_succ _ _ _
  have hbin := fun k (hk : k ≤ span A) => (closedWord_wordX_wordY hA).binary_le hk
  have hbase : ∑ i ∈ Finset.range a, (wordY A i - wordX A i) = 1 := by
    rw [← hH0]
    unfold heightB wordHeight
    rw [show a - 1 + 1 = a by omega]
  have e1 := hsucc (a - 1)
  rw [show a - 1 + 1 = a by omega] at e1
  have p1 := hHpos a le_rfl (by omega)
  obtain ⟨hxa, hya⟩ := hbin a (by omega)
  have hlast := hsucc (a + l - 1)
  rw [show a + l - 1 + 1 = a + l by omega] at hlast
  have p2 := hHpos (a + l - 1) (by omega) (by omega)
  obtain ⟨hxl, hyl⟩ := hbin (a + l) (by omega)
  refine closedWord_shift hA hl (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ?_ ?_
  · intro k hk
    rw [hbase]
    have := hHpos (a + k) (by omega) (by omega)
    omega
  · rw [hbase]; exact hHend

namespace Setting

variable {n₁ n₂ : ℕ} {w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **An occurrence of a composite mate is a translate of a composite of a restriction of the
outer.**  The mate is a translate of `ω ∘ A`; the occurrence `i + 1` starts at `a p` and has span
`l p + width`, with `1 ≤ a` and `a + l < span A`.  Then `A` has a restriction `D`, connected skew
of span `l`, and the occurrence is a translate of `ω ∘ D`. -/
theorem exists_composite_occurrence (S : Setting p w s f P₁ P₂) {i : ℕ} (hi : i < S.O₂.r)
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} {v : ℤ × ℤ} {a l : ℕ}
    (hA : IsConnectedSkew A) (hcells : P₂.cells = translate v (ω.compose A)) (ha1 : 1 ≤ a)
    (hl : 0 < l) (hal : a + l < span A) (hs : s = l * p + ω.width)
    (ha : S.O₂.a (i + 1) = a * p) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = l ∧
      ∃ u, S.cellOf (i + 1) = translate u (ω.compose D) := by
  have hv : ∃ v, ω.compose A = translate v P₂.cells := ⟨-v, eq_translate_symm hcells⟩
  have hc := S.O₂.flags.comp i hi
  have he := S.O₂.e_eq i hi
  have he' : S.O₂.e i = (a + l) * p + ω.width := by
    have h2 : (a + l) * p = a * p + l * p := by ring
    omega
  rw [ha, he'] at hc
  have hcl := closedWord_of_isPosComp P₂ hω hp hf hA hv ha1 hl hal hc
  obtain ⟨D, hD, hsD, hw⟩ := exists_restriction hcl
  exact ⟨D, hD, hsD, S.cellOf_eq_translate_composite hi hω hp hf hA hD hcells (by omega) hsD hw
    hs ha⟩

end Setting

end SkewRestorationClock.Windows
