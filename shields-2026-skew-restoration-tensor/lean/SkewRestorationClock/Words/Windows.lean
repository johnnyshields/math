/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/Windows.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewGluing.Mark
import SkewRestorationClock.Words.Basic

/-!
# Two windows determine the inner diagram

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`lem:windows`, last step: "The two windows determine a diagram of span `p + w < 2p`:
they overlap at a singleton fixing the relative translation"), at the level of diagrams and words.

For a connected skew diagram `K` of span `p + w`, `0 ≤ w < p`, the first window is the set of its
cells on the first `p` diagonals and the last window the set of its cells on the last `p`
diagonals.

* `eq_translate_of_windows`: if the first windows of `K` and `K'` are translates of each other and
  so are the last windows, then `K'` is a translate of `K`, by the translation of the first
  windows.  The two windows share the diagonals `w, …, p - 1`, a nonempty set of cells, which
  forces the two translations to agree.
* `eq_translate_of_window_words`: the same at the level of the boundary words: the words of the
  first window (positions `1, …, p - 1`) and of the last window (positions `w + 1, …, p + w - 1`)
  determine `K` up to translation.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

/-- The first window: the cells on the first `p` diagonals. -/
def firstWindow (p : ℕ) (K : Diagram) : Diagram :=
  K.filter fun x => content x < minContent K + p

/-- The last window: the cells on the last `p` diagonals of a diagram of span `p + w`. -/
def lastWindow (w : ℕ) (K : Diagram) : Diagram :=
  K.filter fun x => minContent K + w ≤ content x

/-- **The two windows determine the diagram, at the level of words.** -/
theorem eq_translate_of_window_words {K K' : Diagram} (hK : IsConnectedSkew K)
    (hK' : IsConnectedSkew K') {p w : ℕ} (hw : w < p) (hs : span K = p + w)
    (hs' : span K' = p + w)
    (h1 : ∀ k, 1 ≤ k → k < p → wordX K k = wordX K' k ∧ wordY K k = wordY K' k)
    (h2 : ∀ k, w + 1 ≤ k → k < p + w → wordX K k = wordX K' k ∧ wordY K k = wordY K' k) :
    ∃ v, K' = translate v K := by
  have hall : ∀ k, 1 ≤ k → k < p + w →
      wordX K k = wordX K' k ∧ wordY K k = wordY K' k := by
    intro k hk1 hk
    by_cases hkp : k < p
    · exact h1 k hk1 hkp
    · exact h2 k (by omega) hk
  refine (eq_translate_of_bits hK hK' (by omega) ?_ ?_).imp fun v hv => hv
  · intro k hk1 hk
    have hk' : k < span K := by omega
    rw [← wordY_internal hk1 hk', ← wordY_internal hk1 (by omega : k < span K')]
    exact (hall k hk1 (by omega)).2
  · intro k hk1 hk
    have hk' : k < span K := by omega
    rw [← wordX_internal hk1 hk', ← wordX_internal hk1 (by omega : k < span K')]
    exact (hall k hk1 (by omega)).1

/-- The sum of the rows of a translate of a finite cell set. -/
theorem sum_fst_translate (u : ℤ × ℤ) (O : Diagram) :
    ∑ x ∈ translate u O, x.1 = ∑ y ∈ O, y.1 + O.card * u.1 := by
  unfold translate
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  simp only [Prod.fst_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

theorem sum_snd_translate (u : ℤ × ℤ) (O : Diagram) :
    ∑ x ∈ translate u O, x.2 = ∑ y ∈ O, y.2 + O.card * u.2 := by
  unfold translate
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  simp only [Prod.snd_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Two translations carrying a nonempty cell set to the same set are equal. -/
theorem eq_of_translate_eq {O : Diagram} (hO : O.Nonempty) {u v : ℤ × ℤ}
    (h : translate u O = translate v O) : u = v := by
  have h1 := sum_fst_translate u O
  have h2 := sum_fst_translate v O
  have h3 := sum_snd_translate u O
  have h4 := sum_snd_translate v O
  rw [h] at h1 h3
  have hc : (0 : ℤ) < O.card := by exact_mod_cast hO.card_pos
  have e1 : (O.card : ℤ) * u.1 = O.card * v.1 := by linarith
  have e2 : (O.card : ℤ) * u.2 = O.card * v.2 := by linarith
  exact Prod.ext (mul_left_cancel₀ hc.ne' e1) (mul_left_cancel₀ hc.ne' e2)

/-- **The two windows determine the diagram.**  Let `K`, `K'` be connected skew diagrams of span
`p + w`, `w < p`.  If the first windows of `K` and `K'` are translates of each other and so are
the last windows, then `K'` is a translate of `K`, by the translation of the first windows.  The
windows share the diagonals `w, …, p - 1`, which carry cells, so the two translations agree. -/
theorem eq_translate_of_windows {K K' : Diagram} (hK : IsConnectedSkew K)
    (hK' : IsConnectedSkew K') {p w : ℕ} (hw : w < p) (hs : span K = p + w)
    (hs' : span K' = p + w) {u v : ℤ × ℤ}
    (h1 : firstWindow p K' = translate u (firstWindow p K))
    (h2 : lastWindow w K' = translate v (lastWindow w K)) : K' = translate u K := by
  have hne := hK.2.1
  have hne' := hK'.2.1
  have hsp := span_eq_of_isConnectedSkew hK
  have hsp' := span_eq_of_isConnectedSkew hK'
  have hc : ∀ {k : ℤ}, k ∈ contents K ↔ minContent K ≤ k ∧ k ≤ maxContent K :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hK).mem_contents_iff (k := k)
  have hc' : ∀ {k : ℤ}, k ∈ contents K' ↔ minContent K' ≤ k ∧ k ≤ maxContent K' :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hK').mem_contents_iff (k := k)
  set m := minContent K with hm
  set m' := minContent K' with hm'
  -- the contents of the windows
  have hfK : ∀ x, x ∈ firstWindow p K ↔ x ∈ K ∧ content x < m + p := fun x => by
    simp [firstWindow, Finset.mem_filter, hm]
  have hfK' : ∀ x, x ∈ firstWindow p K' ↔ x ∈ K' ∧ content x < m' + p := fun x => by
    simp [firstWindow, Finset.mem_filter, hm']
  have hlK : ∀ x, x ∈ lastWindow w K ↔ x ∈ K ∧ m + w ≤ content x := fun x => by
    simp [lastWindow, Finset.mem_filter, hm]
  have hlK' : ∀ x, x ∈ lastWindow w K' ↔ x ∈ K' ∧ m' + w ≤ content x := fun x => by
    simp [lastWindow, Finset.mem_filter, hm']
  have hcmem : ∀ {x}, x ∈ K → m ≤ content x ∧ content x ≤ m + p + w - 1 := fun {x} hx => by
    have := content_mem_contents hx
    have h3 := hc.mp this
    have h4 := maxContent_mem hne
    omega
  have hcmem' : ∀ {x}, x ∈ K' → m' ≤ content x ∧ content x ≤ m' + p + w - 1 := fun {x} hx => by
    have := content_mem_contents hx
    have h3 := hc'.mp this
    omega
  -- the translations shift the contents by `m' - m`
  have hswK : sw K ∈ firstWindow p K := by
    rw [hfK]; refine ⟨sw_mem hne, ?_⟩; rw [content_sw hne]; omega
  have hmin : minContent (firstWindow p K) = m := by
    apply minContent_eq_of
    · simpa [content_sw hne] using content_mem_contents hswK
    · intro k hk
      obtain ⟨i, hi⟩ := mem_contents_iff.mp hk
      have := hcmem ((hfK _).mp hi).1
      simp only [content_mk_add] at this
      exact this.1
  have hcu : content u = m' - m := by
    have hne1 : (firstWindow p K).Nonempty := ⟨_, hswK⟩
    have := congrArg minContent h1
    rw [minContent_translate hne1, hmin] at this
    have hmin' : minContent (firstWindow p K') = m' := by
      apply minContent_eq_of
      · have hsw' : sw K' ∈ firstWindow p K' := by
          rw [hfK']; refine ⟨sw_mem hne', ?_⟩; rw [content_sw hne']; omega
        simpa [content_sw hne'] using content_mem_contents hsw'
      · intro k hk
        obtain ⟨i, hi⟩ := mem_contents_iff.mp hk
        have := hcmem' ((hfK' _).mp hi).1
        simp only [content_mk_add] at this
        exact this.1
    omega
  have hcv : content v = m' - m := by
    have hneK : (lastWindow w K).Nonempty := ⟨ne K, by
      rw [hlK]; refine ⟨ne_mem hne, ?_⟩; rw [content_ne hne]; omega⟩
    have hmax : maxContent (lastWindow w K) = maxContent K := by
      apply maxContent_eq_of
      · simpa [content_ne hne] using content_mem_contents
          ((hlK (ne K)).mpr ⟨ne_mem hne, by rw [content_ne hne]; omega⟩)
      · intro k hk
        obtain ⟨i, hi⟩ := mem_contents_iff.mp hk
        exact le_maxContent (mem_contents_iff.mpr ⟨i, ((hlK _).mp hi).1⟩)
    have hmax' : maxContent (lastWindow w K') = maxContent K' := by
      apply maxContent_eq_of
      · simpa [content_ne hne'] using content_mem_contents
          ((hlK' (ne K')).mpr ⟨ne_mem hne', by rw [content_ne hne']; omega⟩)
      · intro k hk
        obtain ⟨i, hi⟩ := mem_contents_iff.mp hk
        exact le_maxContent (mem_contents_iff.mpr ⟨i, ((hlK' _).mp hi).1⟩)
    have := congrArg maxContent h2
    rw [maxContent_translate hneK, hmax, hmax'] at this
    omega
  -- the overlap
  have hO : ∀ x, x ∈ K' ∧ m' + w ≤ content x ∧ content x < m' + p ↔
      x - u ∈ K ∧ m + w ≤ content (x - u) ∧ content (x - u) < m + p := by
    intro x
    have e : content (x - u) = content x - (m' - m) := by
      rw [MarkedInner.content_sub, hcu]
    rw [e]
    constructor
    · rintro ⟨hx, a, b⟩
      have : x ∈ firstWindow p K' := (hfK' x).mpr ⟨hx, b⟩
      rw [h1, mem_translate, hfK] at this
      exact ⟨this.1, by omega, by omega⟩
    · rintro ⟨hx, a, b⟩
      have : x ∈ translate u (firstWindow p K) := by
        rw [mem_translate, hfK]; exact ⟨hx, by rw [MarkedInner.content_sub, hcu]; omega⟩
      rw [← h1, hfK'] at this
      exact ⟨this.1, by omega, by omega⟩
  have hO2 : ∀ x, x ∈ K' ∧ m' + w ≤ content x ∧ content x < m' + p ↔
      x - v ∈ K ∧ m + w ≤ content (x - v) ∧ content (x - v) < m + p := by
    intro x
    have e : content (x - v) = content x - (m' - m) := by
      rw [MarkedInner.content_sub, hcv]
    rw [e]
    constructor
    · rintro ⟨hx, a, b⟩
      have : x ∈ lastWindow w K' := (hlK' x).mpr ⟨hx, a⟩
      rw [h2, mem_translate, hlK] at this
      exact ⟨this.1, by omega, by omega⟩
    · rintro ⟨hx, a, b⟩
      have : x ∈ translate v (lastWindow w K) := by
        rw [mem_translate, hlK]; exact ⟨hx, by rw [MarkedInner.content_sub, hcv]; omega⟩
      rw [← h2, hlK'] at this
      exact ⟨this.1, by omega, by omega⟩
  -- the overlap is nonempty
  set O := K.filter fun x => m + w ≤ content x ∧ content x < m + p with hOdef
  have hOne : O.Nonempty := by
    have : m + w ∈ contents K := hc.mpr ⟨by omega, by omega⟩
    obtain ⟨i, hi⟩ := mem_contents_iff.mp this
    exact ⟨_, Finset.mem_filter.mpr ⟨hi, by simp only [content_mk_add]; omega⟩⟩
  have hOu : ∀ x, x ∈ translate u O ↔ x ∈ K' ∧ m' + w ≤ content x ∧ content x < m' + p := by
    intro x; rw [mem_translate, hOdef, Finset.mem_filter]; exact (hO x).symm
  have hOv : ∀ x, x ∈ translate v O ↔ x ∈ K' ∧ m' + w ≤ content x ∧ content x < m' + p := by
    intro x; rw [mem_translate, hOdef, Finset.mem_filter]; exact (hO2 x).symm
  have huv : u = v := eq_of_translate_eq hOne (by ext x; rw [hOu, hOv])
  subst huv
  -- `K'` is covered by the two windows
  ext x
  rw [mem_translate]
  constructor
  · intro hx
    have hxc := hcmem' hx
    by_cases hlt : content x < m' + p
    · have : x ∈ translate u (firstWindow p K) := by rw [← h1, hfK']; exact ⟨hx, hlt⟩
      rw [mem_translate, hfK] at this
      exact this.1
    · have : x ∈ translate u (lastWindow w K) := by rw [← h2, hlK']; exact ⟨hx, by omega⟩
      rw [mem_translate, hlK] at this
      exact this.1
  · intro hx
    have hxc := hcmem hx
    have e : content (x - u) = content x - (m' - m) := by rw [MarkedInner.content_sub, hcu]
    by_cases hlt : content (x - u) < m + p
    · have : x ∈ translate u (firstWindow p K) := by
        rw [mem_translate, hfK]; exact ⟨hx, hlt⟩
      rw [← h1, hfK'] at this
      exact this.1
    · have : x ∈ translate u (lastWindow w K) := by
        rw [mem_translate, hlK]; exact ⟨hx, by omega⟩
      rw [← h2, hlK'] at this
      exact this.1

/-! ## Non-vacuity

The inner of the chart figure has span `5 = 3 + 2`; its two windows are translates of themselves
by `0`. -/

example : chartFigureInner.E = translate 0 chartFigureInner.E := by
  have hK : IsConnectedSkew chartFigureInner.E := by decide +kernel
  have hs : span chartFigureInner.E = 3 + 2 := by decide +kernel
  exact eq_translate_of_windows hK hK (p := 3) (w := 2) (by norm_num) hs hs (u := 0) (v := 0)
    (by rw [translate_zero]) (by rw [translate_zero])

end SkewRestorationClock.Words
