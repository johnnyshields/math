/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinFirst.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Grid.WindowWords

/-!
# The first window from the words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their first and last `p`-diagonal windows agree in order with those of `H`."

`firstWindow_eq_translate_of_words` is the converse of `Grid.words_eq_of_firstWindow`: if the words
of two connected diagrams of span at least `p` agree at `1, …, p - 1`, their first windows are
translates of one another.  The diagonal `0` of a connected skew diagram is a single cell and the
bits `A_k`, `B_k`, `1 ≤ k < p`, give the ends of the diagonals `1, …, p - 1`.  The last window is the
half-turn of the first window of the half-turn (`lastWindowP_eq_rotate_firstWindow`), and the
statements are invariant under translating either diagram
(`firstWindow_agree_translate`, `lastWindowP_agree_of_rotate`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words

theorem mem_iff_diag {D : Diagram} (hD : IsConnectedSkew D) {c i : ℤ} (hc : c ∈ contents D) :
    (i, i + c) ∈ D ↔ diagLo D c ≤ i ∧ i ≤ diagHi D c := by
  have hs := (isConnectedSkew_iff_diagonal.mp hD).2.2.1
  constructor
  · intro h
    exact ⟨diagLo_le h (by ring), le_diagHi h (by ring)⟩
  · rintro ⟨h1, h2⟩
    have := hs _ (diagLo_mem hc) _ (diagHi_mem hc)
      (by rw [content_mk_add, content_mk_add]) i (Finset.mem_Icc.2 ⟨h1, h2⟩)
    rwa [content_mk_add] at this

theorem diagLo_min_eq {D : Diagram} (hD : IsConnectedSkew D) :
    diagLo D (minContent D) = diagHi D (minContent D) := by
  have h5 := (isConnectedSkew_iff_diagonal.mp hD).2.2.2.2
  exact h5 _ (minContent_mem hD.2.1) (Or.inl fun h => by have := minContent_le h; omega)

/-- **The first windows from the words.**  The converse of `Grid.words_eq_of_firstWindow`. -/
theorem firstWindow_eq_translate_of_words {K H : Diagram} (hK : IsConnectedSkew K)
    (hH : IsConnectedSkew H) {p : ℕ} (hpK : p ≤ span K) (hpH : p ≤ span H)
    (hw : ∀ k, 1 ≤ k → k < p → wordX K k = wordX H k ∧ wordY K k = wordY H k) :
    ∃ u, firstWindow p K = translate u (firstWindow p H) := by
  have hcontK : ∀ {k : ℤ}, k ∈ contents K ↔ minContent K ≤ k ∧ k ≤ maxContent K :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hK).mem_contents_iff (k := k)
  have hcontH : ∀ {k : ℤ}, k ∈ contents H ↔ minContent H ≤ k ∧ k ≤ maxContent H :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hH).mem_contents_iff (k := k)
  have hspK := span_eq_of_isConnectedSkew hK
  have hspH := span_eq_of_isConnectedSkew hH
  have hlhK := diagLo_min_eq hK
  have hlhH := diagLo_min_eq hH
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℤ, c0 = diagLo K (minContent K) - diagLo H (minContent H) :=
    ⟨_, rfl⟩
  have key : ∀ j : ℕ, j < p → diagLo K (minContent K + j) = diagLo H (minContent H + j) + c0 ∧
      diagHi K (minContent K + j) = diagHi H (minContent H + j) + c0 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero]
      constructor <;> linarith
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hk1 : 1 ≤ j + 1 := by omega
      obtain ⟨hx, hy⟩ := hw (j + 1) hk1 hj
      rw [wordY_internal hk1 (by omega), wordY_internal hk1 (by omega)] at hy
      rw [wordX_internal hk1 (by omega), wordX_internal hk1 (by omega)] at hx
      unfold bitA at hy
      unfold bitB at hx
      have e1 : minContent K + ((j + 1 : ℕ) : ℤ) - 1 = minContent K + (j : ℤ) := by
        push_cast; ring
      have e2 : minContent H + ((j + 1 : ℕ) : ℤ) - 1 = minContent H + (j : ℤ) := by
        push_cast; ring
      rw [e1, e2] at hy hx
      constructor <;> linarith
  have iff_d : ∀ (d : ℕ) (i : ℤ), d < p →
      ((i, i + (minContent K + d)) ∈ K ↔
        (i - c0, (i - c0) + (minContent H + d)) ∈ H) := by
    intro d i hd
    have hcK : minContent K + (d : ℤ) ∈ contents K := hcontK.2 ⟨by omega, by omega⟩
    have hcH : minContent H + (d : ℤ) ∈ contents H := hcontH.2 ⟨by omega, by omega⟩
    rw [mem_iff_diag hK hcK, mem_iff_diag hH hcH]
    obtain ⟨h1, h2⟩ := key d hd
    rw [h1, h2]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩
  refine ⟨(c0, c0 + (minContent K - minContent H)), ?_⟩
  ext ⟨i, j⟩
  obtain ⟨c, rfl⟩ : ∃ c, j = i + c := ⟨j - i, by ring⟩
  rw [mem_translate]
  have e : ((i, i + c) - (c0, c0 + (minContent K - minContent H)) : ℤ × ℤ) =
      (i - c0, (i - c0) + (c - (minContent K - minContent H))) := by
    ext <;> simp <;> ring
  rw [e]
  simp only [firstWindow, Finset.mem_filter, content_mk_add]
  constructor
  · rintro ⟨hx, hc⟩
    have hcK : c ∈ contents K := mem_contents_iff.2 ⟨i, hx⟩
    have hlo := (hcontK.1 hcK).1
    obtain ⟨d, hd⟩ : ∃ d : ℕ, c = minContent K + d := ⟨(c - minContent K).toNat, by omega⟩
    subst hd
    have hd' : d < p := by omega
    have h1 := (iff_d d i hd').1 hx
    refine ⟨?_, by omega⟩
    rw [show minContent K + (d : ℤ) - (minContent K - minContent H) = minContent H + d by ring]
    exact h1
  · rintro ⟨hx, hc⟩
    have hcH : c - (minContent K - minContent H) ∈ contents H :=
      mem_contents_iff.2 ⟨i - c0, hx⟩
    have hlo := (hcontH.1 hcH).1
    obtain ⟨d, hd⟩ : ∃ d : ℕ, c = minContent K + d := ⟨(c - minContent K).toNat, by omega⟩
    subst hd
    have hd' : d < p := by omega
    have hx' : (i - c0, (i - c0) + (minContent H + d)) ∈ H := by
      rw [show minContent H + (d : ℤ) = minContent K + d - (minContent K - minContent H) by ring]
      exact hx
    exact ⟨(iff_d d i hd').2 hx', by omega⟩

theorem firstWindow_translate {D : Diagram} (hD : D.Nonempty) (v : ℤ × ℤ) (p : ℕ) :
    firstWindow p (translate v D) = translate v (firstWindow p D) := by
  ext x
  simp only [firstWindow, Finset.mem_filter, mem_translate, minContent_translate hD]
  have : content (x - v) = content x - content v := by simp [content]; ring
  rw [this]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- Agreement of first windows is invariant under translating either diagram. -/
theorem firstWindow_agree_translate {Y' H' : Diagram} (hY : Y'.Nonempty) (hH : H'.Nonempty)
    (a b : ℤ × ℤ) {p : ℕ} (h : ∃ u, firstWindow p Y' = translate u (firstWindow p H')) :
    ∃ u, firstWindow p (translate a Y') = translate u (firstWindow p (translate b H')) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨a + u - b, ?_⟩
  rw [firstWindow_translate hY, firstWindow_translate hH, hu, translate_translate,
    translate_translate]
  congr 1
  abel

theorem lastWindowP_eq_rotate_firstWindow {D : Diagram} (hD : D.Nonempty) (p : ℕ) :
    lastWindowP p D = rotate (firstWindow p (rotate D)) := by
  ext x
  simp only [lastWindowP, firstWindow, Finset.mem_filter, mem_rotate, minContent_rotate hD]
  have : content (-x) = -content x := by simp [content]; ring
  rw [neg_neg, this]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem lastWindowP_agree_of_rotate {Y H : Diagram} (hY : Y.Nonempty) (hH : H.Nonempty) {p : ℕ}
    (h : ∃ u, firstWindow p (rotate Y) = translate u (firstWindow p (rotate H))) :
    ∃ v, lastWindowP p Y = translate v (lastWindowP p H) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨-u, ?_⟩
  rw [lastWindowP_eq_rotate_firstWindow hY, lastWindowP_eq_rotate_firstWindow hH, hu,
    rotate_translate_eq]

end SkewRestorationClock.Windows
