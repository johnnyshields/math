/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBridgeData
import SkewRestorationBash.Exit.StraightHeadColumnWords
import SkewRestorationBash.Exit.StraightHeadRow

/-!
# The words of a carried mark

A mark carrying the source's overlap has the source's closed overlap words on `[0, w]`, or their
half-turn: the lower copy of the carried mark is a translate of the source's, or the half-turn of a
translate, and closed words are translation invariant and exchanged, with reversed position, by the
half-turn.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner

theorem translate_words_closed {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) {x : ℤ}
    (hx : 0 ≤ x) (hx' : x ≤ (span D : ℤ)) :
    Xw (translate v D) x = Xw D x ∧ Yw (translate v D) x = Yw D x :=
  terminal_close_translate' hD v hx hx'

theorem translate3_words {D : Diagram} (hD : IsConnectedSkew D) (a b c : ℤ × ℤ) {x : ℤ}
    (hx : 0 ≤ x) (hx' : x ≤ (span D : ℤ)) :
    Xw (translate a (translate b (translate c D))) x = Xw D x ∧
      Yw (translate a (translate b (translate c D))) x = Yw D x := by
  have h1 := isConnectedSkew_translate c hD
  have h2 := isConnectedSkew_translate b h1
  have s1 : span (translate c D) = span D := span_translate _
  have s2 : span (translate b (translate c D)) = span D := by rw [span_translate, s1]
  obtain ⟨e1, e2⟩ := terminal_close_translate' h2 a hx (by rw [s2]; exact hx')
  obtain ⟨f1, f2⟩ := terminal_close_translate' h1 b hx (by rw [s1]; exact hx')
  obtain ⟨g1, g2⟩ := terminal_close_translate' hD c hx hx'
  exact ⟨by rw [e1, f1, g1], by rw [e2, f2, g2]⟩

theorem translate_nonempty' {D : Diagram} (a : ℤ × ℤ) (h : D.Nonempty) :
    (translate a D).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x + a, mem_translate.mpr (by simpa using hx)⟩

theorem rotate_nonempty' {D : Diagram} (h : D.Nonempty) : (SkewGluing.rotate D).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨-x, by simpa [SkewGluing.rotate] using hx⟩

theorem carried_W_nonempty {χ : Chart} {ω : MarkedInner} (hcar : CellsCarried χ ω)
    (hne : χ.ω.W.Nonempty) : ω.W.Nonempty := by
  obtain ⟨a, b, h | h⟩ := hcar
  · rw [h.1]; exact translate_nonempty' _ (translate_nonempty' _ hne)
  · rw [h.1]
    exact rotate_nonempty' (translate_nonempty' _ (translate_nonempty' _ (translate_nonempty' _ hne)))

theorem connected_W {μ : MarkedInner} (h : μ.IsLegalNonempty) : IsConnectedSkew μ.W := by
  rcases h.1.1.2 with he | hn
  · exact absurd he.1 (Finset.nonempty_iff_ne_empty.mp h.2)
  · exact hn.2.1

/-- The overlap words of the carried mark on `[0, w]`: the source's, or the half-turned ones. -/
theorem carried_words {χ : Chart} {ω : MarkedInner} (hLN : χ.ω.IsLegalNonempty)
    (hcar : CellsCarried χ ω) :
    ((∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
        Xw ω.W x = Xw χ.ω.W x ∧ Yw ω.W x = Yw χ.ω.W x) ∧
      ω.case = χ.ω.case) ∨
    ((∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
        Xw ω.W x = Yw χ.ω.W ((χ.ω.width : ℤ) - x) ∧
          Yw ω.W x = Xw χ.ω.W ((χ.ω.width : ℤ) - x)) ∧
      ω.case = χ.ω.case.rotate) := by
  have hW := connected_W hLN
  have hsp : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  obtain ⟨a, b, h | h⟩ := hcar
  · left
    refine ⟨fun x hx hx' => ?_, h.2.1⟩
    rw [h.1]
    have h1 := isConnectedSkew_translate b hW
    have s1 : span (translate b χ.ω.W) = span χ.ω.W := span_translate _
    obtain ⟨e1, e2⟩ := terminal_close_translate' h1 a hx (by rw [s1, hsp]; exact hx')
    obtain ⟨f1, f2⟩ := terminal_close_translate' hW b hx (by rw [hsp]; exact hx')
    exact ⟨by rw [e1, f1], by rw [e2, f2]⟩
  · right
    refine ⟨fun x hx hx' => ?_, h.2.1⟩
    rw [h.1]
    set T := translate χ.ω.v (translate a (translate b χ.ω.W)) with hTdef
    have hT : IsConnectedSkew T :=
      isConnectedSkew_translate _ (isConnectedSkew_translate _ (isConnectedSkew_translate _ hW))
    have sT : span T = span χ.ω.W := by
      rw [hTdef, span_translate, span_translate, span_translate]
    have hr := terminal_closed_words_rotate hT (x := (χ.ω.width : ℤ) - x) (by omega)
      (by rw [sT, hsp]; omega)
    have hidx : (span T : ℤ) - ((χ.ω.width : ℤ) - x) = x := by rw [sT, hsp]; ring
    rw [hidx] at hr
    have ht := translate3_words hW χ.ω.v a b (x := (χ.ω.width : ℤ) - x) (by omega)
      (by rw [hsp]; omega)
    exact ⟨hr.1.trans ht.2, hr.2.trans ht.1⟩

end SkewRestorationBash
