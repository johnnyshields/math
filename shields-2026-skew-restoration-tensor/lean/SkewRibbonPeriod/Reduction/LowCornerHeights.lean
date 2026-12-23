-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/LowCornerHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/LowCornerHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/LowCornerHeights.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.Defs
import SkewRibbonPeriod.Geometry.CompositeCoding

/-!
# A diagram with `𝒫(g, u)` has a low corner

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`): "both original parents have `𝒫(g, u)` and their entire
proper corners are low below `g`".

A cell of the corner `S^-` lies on a diagonal of height at least two, and an edge step changes the
content by one, so a component of `S^-` never crosses a singleton diagonal
(`component_contents_between`).  Under `𝒫(g, u)` with `u < g` the singleton diagonals
`u + j g` and `(j + 1) g - 1`, together with the two ends, cut the contents into runs of at most
`max(u, g - u - 2) < g` (`lowCorner_of_hasPHeights`).

**Differs from the paper's route.**  The paper propagates the component span bound up the
descent chain factor by factor; here it is read off the singleton diagonals of `𝒫(g, u)`, which
the height propagation already delivers.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem content_adj {x y : ℤ × ℤ} (h : CellAdj x y) :
    content y = content x + 1 ∨ content y = content x - 1 := by
  rw [cellAdj_iff] at h
  unfold content
  omega

/-- An edge-connected set of cells avoiding the contents `lo` and `hi` stays strictly between
them once one cell does. -/
theorem component_contents_between {C : Diagram} (hC : IsEdgeConnected C) {x₀ : ℤ × ℤ}
    (hx₀ : x₀ ∈ C) {lo hi : ℤ} (hlo : lo < content x₀) (hhi : content x₀ < hi)
    (hav : ∀ y ∈ C, content y ≠ lo ∧ content y ≠ hi) :
    ∀ y ∈ C, lo < content y ∧ content y < hi := by
  intro y hy
  have hr := hC.2 x₀ hx₀ y hy
  induction hr with
  | refl => exact ⟨hlo, hhi⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hc, hadj⟩ := hbc
    have := ih hb
    have h2 := hav c hc
    rcases content_adj hadj with h | h <;> omega

theorem height_ge_two_of_interior {S : Diagram} {x : ℤ × ℤ} (hx : x ∈ interior S) :
    2 ≤ height S (content x) := by
  obtain ⟨hxS, hxe⟩ := Finset.mem_filter.mp hx
  have h1 := diagLo_le (D := S) (k := content x) hxS rfl
  have h2 := le_diagHi (D := S) (k := content x) hxe (by simp [content, eCell])
  unfold height
  simp [eCell] at h2
  omega

theorem mem_contents_of_interior {S : Diagram} {x : ℤ × ℤ} (hx : x ∈ interior S) :
    content x ∈ contents S :=
  content_mem_contents (Finset.mem_filter.mp hx).1

/-- **A diagram with `𝒫(g, u)`, `u < g`, has a low corner.** -/
theorem lowCorner_of_hasPHeights {S : Diagram} {g u : ℕ} (hH : HasPHeights S g u)
    (hug : u < g) : LowCorner S g := by
  obtain ⟨hS, -, hN, -, hsing⟩ := hH
  set L := span S / g with hL
  have hsp := span_eq_of_isConnectedSkew hS
  have hc : ∀ {k : ℤ}, k ∈ contents S ↔ minContent S ≤ k ∧ k ≤ maxContent S :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hS).mem_contents_iff (k := k)
  set m := minContent S with hm
  have hNz : (span S : ℤ) = (L : ℤ) * g + u := by rw [hN]; push_cast; ring
  -- no corner cell lies on a singleton diagonal
  have hnot : ∀ x ∈ interior S, ∀ j : ℕ, j < L →
      content x ≠ m + u + (j : ℤ) * g ∧ content x ≠ m + ((j : ℤ) + 1) * g - 1 := by
    intro x hx j hj
    have h2 := height_ge_two_of_interior hx
    obtain ⟨s1, s2⟩ := hsing j hj
    rw [isSingletonAt_iff_height, ← hm] at s1 s2
    have e1 : (((u + j * g : ℕ)) : ℤ) = u + (j : ℤ) * g := by push_cast; ring
    have e2 : ((((j + 1) * g - 1 : ℕ)) : ℤ) = ((j : ℤ) + 1) * g - 1 := by
      have : 1 ≤ (j + 1) * g := Nat.mul_pos (by omega) (by omega)
      push_cast [Nat.cast_sub this]; ring
    rw [e1] at s1
    rw [e2] at s2
    constructor
    · intro he; rw [he, show m + u + (j : ℤ) * g = m + (u + (j : ℤ) * g) by ring] at h2; omega
    · intro he; rw [he, show m + ((j : ℤ) + 1) * g - 1 = m + (((j : ℤ) + 1) * g - 1) by ring]
        at h2; omega
  intro C hCm
  have hCc := isEdgeConnected_component hCm
  obtain ⟨x₀, hx₀⟩ := hCc.1
  have hCsub := component_subset hCm
  have hx₀I := hCsub hx₀
  have hx₀c := hc.mp (mem_contents_of_interior hx₀I)
  have hrange : ∀ y ∈ C, m ≤ content y ∧ content y < m + L * g + u := by
    intro y hy
    have := hc.mp (mem_contents_of_interior (hCsub hy))
    constructor <;> omega
  -- bound the contents of `C` inside one run
  have hspan_le : ∀ lo hi : ℤ, lo < content x₀ → content x₀ < hi → hi - lo - 1 < g →
      (∀ y ∈ C, content y ≠ lo ∧ content y ≠ hi) → span C < g := by
    intro lo hi h1 h2 h3 hav
    have hb := component_contents_between hCc hx₀ h1 h2 hav
    have hsub : contents C ⊆ Finset.Ioo lo hi := by
      intro k hk
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Ioo.mpr (hb y hy)
    have := Finset.card_le_card hsub
    rw [Int.card_Ioo] at this
    unfold span
    omega
  have hg : (0 : ℤ) < g := by exact_mod_cast (show 0 < g by omega)
  set n := content x₀ - m with hn
  set j := n / g with hj
  set r := n % g with hr
  have hnjr : n = j * g + r := by rw [hj, hr, mul_comm]; exact (Int.mul_ediv_add_emod n g).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrg : r < g := Int.emod_lt_of_pos _ hg
  have hj0 : 0 ≤ j := Int.ediv_nonneg (by omega) hg.le
  obtain ⟨jn, hjn⟩ : ∃ jn : ℕ, (jn : ℤ) = j := ⟨j.toNat, Int.toNat_of_nonneg hj0⟩
  have hjL : j ≤ L := by
    by_contra hc'
    have : ((L : ℤ) + 1) * g ≤ j * g := mul_le_mul_of_nonneg_right (by omega) hg.le
    nlinarith
  by_cases hru : r < u
  · -- the run between `j g - 1` and `j g + u`
    refine hspan_le (m + j * g - 1) (m + j * g + u) (by omega) (by omega) (by omega)
      fun y hy => ⟨fun h => ?_, fun h => ?_⟩
    · rcases (show j = 0 ∨ 1 ≤ j by omega) with h0 | h0
      · have := (hrange y hy).1; rw [h0] at h; omega
      · have hj1 : jn - 1 < L := by omega
        have := (hnot y (hCsub hy) (jn - 1) hj1).2
        apply this
        rw [h, show ((jn - 1 : ℕ) : ℤ) = j - 1 by omega]; ring
    · rcases (show j < L ∨ j = L by omega) with h0 | h0
      · have := (hnot y (hCsub hy) jn (by omega)).1
        apply this; rw [h, hjn]; ring
      · have := (hrange y hy).2; rw [h, h0] at this; omega
  · have hjL' : j < L := by
      by_contra hc'
      have : (L : ℤ) * g ≤ j * g := mul_le_mul_of_nonneg_right (by omega) hg.le
      have := (hrange x₀ hx₀).2
      nlinarith
    have hru' : u < r := by
      rcases (show (u : ℤ) < r ∨ r = u by omega) with h | h
      · exact h
      · exfalso
        exact (hnot x₀ hx₀I jn (by omega)).1 (by rw [hjn]; omega)
    have hr1 : r < g - 1 := by
      rcases (show r < g - 1 ∨ r = g - 1 by omega) with h | h
      · exact h
      · exfalso
        exact (hnot x₀ hx₀I jn (by omega)).2 (by rw [hjn]; nlinarith)
    refine hspan_le (m + u + j * g) (m + (j + 1) * g - 1) (by omega) (by nlinarith)
      (by nlinarith) fun y hy => ⟨fun h => ?_, fun h => ?_⟩
    · exact (hnot y (hCsub hy) jn (by omega)).1 (by rw [h, hjn])
    · exact (hnot y (hCsub hy) jn (by omega)).2 (by rw [h, hjn])

end SkewRibbonPeriod
