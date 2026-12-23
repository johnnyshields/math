/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/Statement.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Words.Windows

/-!
# The windows of a large interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their first and last `p`-diagonal windows agree in order with those of `H`."

For a connected diagram `K` the first window `firstWindow p K` is the set of its cells on the first
`p` diagonals; the last window `lastWindowP p K` is the set of its cells on the last `p` diagonals.
For `span K = p + w` the last window is `lastWindow w K` of `Words.Windows`
(`lastWindowP_eq_lastWindow`).  `WindowsAgree p Y H` says that the first windows of `Y` and `H` are
translates of one another, and so are the last windows.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words

/-- The last `p` diagonals of `K`. -/
def lastWindowP (p : ℕ) (K : Diagram) : Diagram :=
  K.filter fun x => maxContent K + 1 ≤ content x + p

/-- **The first and last `p`-diagonal windows of `Y` agree with those of `H`**, each up to a
translation. -/
def WindowsAgree (p : ℕ) (Y H : Diagram) : Prop :=
  (∃ u, firstWindow p Y = translate u (firstWindow p H)) ∧
    ∃ v, lastWindowP p Y = translate v (lastWindowP p H)

theorem translate_translate_eq (a b : ℤ × ℤ) (X : Diagram) :
    translate a (translate b X) = translate (a + b) X := by
  ext x
  simp only [mem_translate]
  have : x - a - b = x - (a + b) := by abel
  rw [this]

theorem eq_translate_symm {a : ℤ × ℤ} {X Y : Diagram} (h : X = translate a Y) :
    Y = translate (-a) X := by
  rw [h, translate_translate_eq]
  ext x
  simp [mem_translate]

namespace WindowsAgree

theorem symm {p : ℕ} {Y H : Diagram} (h : WindowsAgree p Y H) : WindowsAgree p H Y :=
  ⟨h.1.elim fun u hu => ⟨-u, eq_translate_symm hu⟩,
    h.2.elim fun v hv => ⟨-v, eq_translate_symm hv⟩⟩

theorem trans {p : ℕ} {X Y Z : Diagram} (h : WindowsAgree p X Y) (h' : WindowsAgree p Y Z) :
    WindowsAgree p X Z := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  obtain ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ := h'
  exact ⟨⟨u + u', by rw [hu, hu', translate_translate_eq]⟩,
    ⟨v + v', by rw [hv, hv', translate_translate_eq]⟩⟩

end WindowsAgree

/-- For a connected diagram of span `p + w` the last `p` diagonals are `lastWindow w`. -/
theorem lastWindowP_eq_lastWindow {K : Diagram} (hK : IsConnectedSkew K) {p w : ℕ}
    (hs : span K = p + w) : lastWindowP p K = lastWindow w K := by
  have hsp := span_eq_of_isConnectedSkew hK
  ext x
  simp only [lastWindowP, lastWindow, Finset.mem_filter]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> omega

/-- **Two connected diagrams of span `p + w` whose windows agree with those of one diagram are
translates of each other** (`lem:windows`: the two windows determine `K`). -/
theorem eq_translate_of_windowsAgree {K K' H : Diagram} (hK : IsConnectedSkew K)
    (hK' : IsConnectedSkew K') {p w : ℕ} (hw : w < p) (hs : span K = p + w)
    (hs' : span K' = p + w) (h : WindowsAgree p K H) (h' : WindowsAgree p K' H) :
    ∃ u, K' = translate u K := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h'.trans h.symm
  rw [lastWindowP_eq_lastWindow hK' hs', lastWindowP_eq_lastWindow hK hs] at hv
  exact ⟨u, eq_translate_of_windows hK hK' hw hs hs' hu hv⟩

end SkewRestorationClock.Windows
