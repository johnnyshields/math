-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/TwoClassPeriodic.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/TwoClassPeriodic.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/TwoClassPeriodic.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.TwoBandClauses
import SkewRibbonPeriod.Reduction.RibbonComposite
import SkewRibbonPeriod.Reduction.RegroupAssemble

/-!
# The class positions of the two-coincident source are `A`-periodic off the seams

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:mark-pair`, "the original seam assignment"): the source is the union of the copies
`E + L(x)` of the inner over the cells `x` of a ribbon outer, one per content, and the contents of
the internal band `i`, `i % A ≠ 0`, meet the copy `⌊i / A⌋` alone, so the band `i + A` is the
translate of the band `i` by the difference of the two copy displacements.

`coinFrame_window_shift` is that translation, on the contents of one band; `twoClassPeriodic`
closes `TwoClassPeriodic`.

**Differs from the paper's route.**  `chart_shift_mem` translates by one period vector on a whole
middle range and needs a row outer.  Here the outer is any ribbon (the case-(a) frame of a ribbon
chart), so the displacement differs from copy to copy and the translation is local to the band.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- A band component translates by `v` to a band component of band `i'`, when membership is
`v`-invariant on the contents of the band `i`. -/
theorem bandComponent_shift_local {S : Diagram} {g u i i' : ℕ} {v : ℤ × ℤ}
    (hv : content v = ((i' * g : ℕ) : ℤ) - ((i * g : ℕ) : ℤ))
    (h : ∀ y, minContent S + ((i * g : ℕ) : ℤ) - 1 ≤ content y →
      content y ≤ minContent S + ((i * g : ℕ) : ℤ) + u → (y ∈ S ↔ y + v ∈ S))
    {C : Diagram} (hC : C ∈ bandComponents S g u i) :
    translate v C ∈ bandComponents S g u i' := by
  obtain ⟨hCm, hCne, hCw⟩ := mem_filter.mp hC
  have hI := interior_shift (S := S) (v := v) (lo := minContent S + ((i * g : ℕ) : ℤ) - 1)
    (hi := minContent S + ((i * g : ℕ) : ℤ) + u) h
  have hT := component_shift (X := interior S) (v := v)
    (lo := minContent S + ((i * g : ℕ) : ℤ)) (hi := minContent S + ((i * g : ℕ) : ℤ) + u - 1)
    (fun y h1 h2 => hI y (by omega) (by omega)) hCm (fun y hy => hCw y hy)
  refine mem_filter.mpr ⟨hT, ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx⟩ := hCne; exact ⟨x + v, by rw [mem_translate]; simpa using hx⟩
  · rw [mem_translate] at hx
    have := hCw _ hx
    rw [content_sub, hv] at this
    constructor <;> linarith [this.1, this.2]

/-- **One band of the case-(a) frame of a ribbon outer is invariant under the displacement from
its copy to the next.**  For `i % A ≠ 0` and `i + A < m A`, the source `S` is invariant, on the
contents of the band `i`, under a vector of content `A g`. -/
theorem coinFrame_window_shift {S : Diagram} {χS : Chart} {A g u : ℕ}
    (hcf : CoinFrame S χS ((A * g : ℕ) : ℤ) u (span χS.D)) (hug : u < g) {i : ℕ}
    (hiA : i + A < span χS.D * A) (hm : i % A ≠ 0) :
    ∃ v : ℤ × ℤ, content v = ((A * g : ℕ) : ℤ) ∧ ∀ y : ℤ × ℤ,
      minContent S + ((i * g : ℕ) : ℤ) - 1 ≤ content y →
      content y ≤ minContent S + ((i * g : ℕ) : ℤ) + u → (y ∈ S ↔ y + v ∈ S) := by
  obtain ⟨⟨hD, -, hE2, hω⟩, ⟨t, hSt⟩, -⟩ := hcf.minimal
  have hord : ¬ χS.ω.case.IsMixed := by rw [hcf.case_a]; simp [AttachCase.IsMixed]
  have hDne : χS.D.Nonempty := hD.2.1
  have hDi : interior χS.D = ∅ := hcf.outer_ribbon
  have hp : χS.ω.period = ((A * g : ℕ) : ℤ) := hcf.period
  have hw : χS.ω.width = u := hcf.width
  have hA : 0 < A := Nat.pos_of_ne_zero (by rintro rfl; simp at hiA)
  have hg : 0 < g := by omega
  have hP0 : (0 : ℤ) ≤ ((A * g : ℕ) : ℤ) := by positivity
  -- the cells of the ribbon outer, one per content
  have hDc := isConnectedSkew_iff_diagonal.mp hD
  have hspan := span_eq_of_isConnectedSkew hD
  have hcell_mem : ∀ k, minContent χS.D ≤ k → k ≤ maxContent χS.D →
      (diagLo χS.D k, diagLo χS.D k + k) ∈ χS.D := fun k h1 h2 =>
    diagLo_mem (hDc.mem_contents_iff.mpr ⟨h1, h2⟩)
  have hcell_uniq : ∀ x ∈ χS.D, x = (diagLo χS.D (content x), diagLo χS.D (content x) + content x) := by
    rintro ⟨a, b⟩ hx
    have hk : content (a, b) ∈ contents χS.D := content_mem_contents hx
    have hs := diag_singleton_of_ribbon hD hDi hk
    have h1 := diagLo_le hx (k := content (a, b)) rfl
    have h2 := le_diagHi hx (k := content (a, b)) rfl
    have ha : a = diagLo χS.D (content (a, b)) := by omega
    have hb : b = a + content (a, b) := by simp [content]
    ext
    · exact ha
    · simp only; rw [← ha]; exact hb
  have hcont : ∀ k, content (diagLo χS.D k, diagLo χS.D k + k) = k := by
    intro k; simp [content]
  -- membership in the source
  have hmem : ∀ y, y ∈ S ↔ ∃ d ∈ χS.D, y - t - χS.ω.lat d ∈ χS.ω.E := by
    intro y
    rw [hSt, mem_translate]
    change y - t ∈ χS.ω.compose χS.D ↔ _
    rw [compose_of_ordinary hDne hord]
    simp only [origin_eq_lat hord, mem_translate]
  have hcz : ∀ (y : ℤ × ℤ) (d : ℤ × ℤ), content (y - t - χS.ω.lat d) =
      content y - content t - content d * χS.ω.period := by
    intro y d; rw [content_sub, content_sub, content_lat]
  set c0 := minContent χS.D with hc0
  set K := content t + c0 * χS.ω.period + minContent χS.ω.E with hK
  have hEne : χS.ω.E.Nonempty := Finset.card_pos.mp (by omega)
  have hp0 : (0 : ℤ) ≤ χS.ω.period := by rw [hp]; exact hP0
  have hc0max : c0 ≤ maxContent χS.D := by
    exact minContent_le (maxContent_mem hDne)
  have hmin : minContent S = K := by
    obtain ⟨i0, hi0⟩ := mem_contents_iff.mp (minContent_mem hEne)
    have heS : (i0, i0 + minContent χS.ω.E) + t + χS.ω.lat (diagLo χS.D c0, diagLo χS.D c0 + c0) ∈ S := by
      rw [hmem]
      refine ⟨_, hcell_mem c0 le_rfl hc0max, ?_⟩
      have e : (i0, i0 + minContent χS.ω.E) + t + χS.ω.lat (diagLo χS.D c0, diagLo χS.D c0 + c0) - t -
          χS.ω.lat (diagLo χS.D c0, diagLo χS.D c0 + c0) = (i0, i0 + minContent χS.ω.E) := by abel
      rw [e]; exact hi0
    apply minContent_eq_of
    · have := content_mem_contents heS
      rwa [content_add, content_add, content_lat, hcont,
        show content (i0, i0 + minContent χS.ω.E) = minContent χS.ω.E by simp [content],
        show minContent χS.ω.E + content t + c0 * χS.ω.period = K by rw [hK]; ring] at this
    · intro c hc
      obtain ⟨i', hi'⟩ := mem_contents_iff.mp hc
      obtain ⟨d, hd, hz⟩ := (hmem _).mp hi'
      have hb := (content_mem_E hω hz).1
      rw [hcz] at hb
      have hcd : c0 ≤ content d := minContent_le (content_mem_contents hd)
      have : c0 * χS.ω.period ≤ content d * χS.ω.period := mul_le_mul_of_nonneg_right hcd hp0
      have : content (i', i' + c) = c := by simp [content]
      linarith
  -- the source on the contents of a single copy
  have hone : ∀ j : ℕ, (j : ℤ) + c0 ≤ maxContent χS.D → ∀ y : ℤ × ℤ,
      (j : ℤ) * χS.ω.period + u ≤ content y - K →
      content y - K ≤ ((j : ℤ) + 1) * χS.ω.period - 1 →
      (y ∈ S ↔ y - t - χS.ω.lat (diagLo χS.D (c0 + j), diagLo χS.D (c0 + j) + (c0 + j)) ∈
        χS.ω.E) := by
    intro j hj y h1 h2
    constructor
    · intro hy
      obtain ⟨d, hd, hz⟩ := (hmem _).mp hy
      have hb := content_mem_E hω hz
      rw [hcz] at hb
      have hcd : c0 ≤ content d := minContent_le (content_mem_contents hd)
      have hdj : content d = c0 + j := by
        rw [hw] at hb
        rcases lt_trichotomy (content d) (c0 + j) with h | h | h
        · exfalso
          have : content d + 1 ≤ c0 + j := h
          have : (content d + 1 - c0) * χS.ω.period ≤ (j : ℤ) * χS.ω.period :=
            mul_le_mul_of_nonneg_right (by omega) hp0
          nlinarith [hb.2]
        · exact h
        · exfalso
          have : c0 + j + 1 ≤ content d := h
          have : ((j : ℤ) + 1) * χS.ω.period ≤ (content d - c0) * χS.ω.period :=
            mul_le_mul_of_nonneg_right (by omega) hp0
          nlinarith [hb.1]
      have hdd := hcell_uniq d hd
      rw [hdj] at hdd
      rw [← hdd]; exact hz
    · intro hz
      exact (hmem _).mpr ⟨_, hcell_mem (c0 + j) (by omega) (by omega), hz⟩
  -- the displacement from copy `j` to copy `j + 1`
  set j := i / A with hjdef
  set r := i % A with hrdef
  have hir : i = j * A + r := by rw [hjdef, hrdef]; have := Nat.div_add_mod i A; rw [mul_comm]; exact this.symm
  have hrA : r < A := Nat.mod_lt _ hA
  have hr0 : 0 < r := Nat.pos_of_ne_zero hm
  have hjm : (j : ℤ) + 1 + c0 ≤ maxContent χS.D := by
    have h1 : j + 1 < span χS.D := by
      by_contra hc
      have : span χS.D ≤ j + 1 := by omega
      have : span χS.D * A ≤ (j + 1) * A := Nat.mul_le_mul_right A this
      nlinarith
    omega
  refine ⟨χS.ω.lat (diagLo χS.D (c0 + (j + 1 : ℕ)), diagLo χS.D (c0 + (j + 1 : ℕ)) + (c0 + (j + 1 : ℕ))) -
    χS.ω.lat (diagLo χS.D (c0 + j), diagLo χS.D (c0 + j) + (c0 + j)), ?_, fun y h1 h2 => ?_⟩
  · rw [content_sub, content_lat, content_lat, hcont, hcont, hp]
    push_cast; ring
  · rw [hmin] at h1 h2
    have e1 : ((i * g : ℕ) : ℤ) = (j : ℤ) * ((A * g : ℕ) : ℤ) + (r : ℤ) * g := by
      rw [hir]; push_cast; ring
    have e2 : (g : ℤ) ≤ (r : ℤ) * g := by nlinarith
    have e3 : (r : ℤ) * g + g ≤ ((A * g : ℕ) : ℤ) := by
      have : ((r : ℤ) + 1) * g ≤ (A : ℤ) * g :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      push_cast; nlinarith
    have hug' : (u : ℤ) + 1 ≤ g := by omega
    rw [hp] at hone
    set P : ℤ := ((A * g : ℕ) : ℤ) with hPdef
    set V : ℤ × ℤ := χS.ω.lat (diagLo χS.D (c0 + (j + 1 : ℕ)), diagLo χS.D (c0 + (j + 1 : ℕ)) +
      (c0 + (j + 1 : ℕ))) - χS.ω.lat (diagLo χS.D (c0 + j), diagLo χS.D (c0 + j) + (c0 + j))
      with hVdef
    have hVc : content V = P := by
      rw [hVdef, content_sub, content_lat, content_lat, hcont, hcont, hp]
      push_cast; ring
    have hj1 : (((j + 1 : ℕ)) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
    have hy1 := hone j (by omega) y (by linarith) (by linarith)
    have hy2 := hone (j + 1) (by omega) (y + V)
      (by rw [content_add, hVc, hj1]; linarith) (by rw [content_add, hVc, hj1]; linarith)
    rw [hy1, hy2]
    have e : y + V - t - χS.ω.lat (diagLo χS.D (c0 + (j + 1 : ℕ)), diagLo χS.D (c0 + (j + 1 : ℕ)) +
        (c0 + (j + 1 : ℕ))) =
      y - t - χS.ω.lat (diagLo χS.D (c0 + j), diagLo χS.D (c0 + j) + (c0 + j)) := by
      rw [hVdef]; abel
    rw [e]

/-- **A shift on the window of the band `i` makes the class positions agree at `i` and `i + A`.** -/
theorem classCuts_iff_of_window {S : Diagram} {g u L A i : ℕ} {v : ℤ × ℤ} (hi : 0 < i)
    (hiA : i + A < L) (hv : content v = ((A * g : ℕ) : ℤ))
    (h : ∀ y, minContent S + ((i * g : ℕ) : ℤ) - 1 ≤ content y →
      content y ≤ minContent S + ((i * g : ℕ) : ℤ) + u → (y ∈ S ↔ y + v ∈ S)) (φ : Lambda) :
    i ∈ classCuts S g u L φ ↔ i + A ∈ classCuts S g u L φ := by
  have hv1 : content v = (((i + A) * g : ℕ) : ℤ) - ((i * g : ℕ) : ℤ) := by
    rw [hv]; push_cast; ring
  have hv2 : content (-v) = ((i * g : ℕ) : ℤ) - (((i + A) * g : ℕ) : ℤ) := by
    rw [content_neg_cell, hv]; push_cast; ring
  have hcv : ∀ y : ℤ × ℤ, content (y + -v) = content y - ((A * g : ℕ) : ℤ) := by
    intro y; rw [content_add, content_neg_cell, hv]; ring
  have hb : ∀ y, minContent S + (((i + A) * g : ℕ) : ℤ) - 1 ≤ content y →
      content y ≤ minContent S + (((i + A) * g : ℕ) : ℤ) + u → (y ∈ S ↔ y + -v ∈ S) := by
    intro y h1 h2
    have := h (y + -v) (by rw [hcv]; push_cast at *; linarith) (by rw [hcv]; push_cast at *; linarith)
    rw [neg_add_cancel_right] at this
    exact this.symm
  unfold classCuts
  simp only [mem_filter, mem_Ioo]
  constructor
  · rintro ⟨-, C, hC, hφ⟩
    exact ⟨⟨by omega, hiA⟩, translate v C, bandComponent_shift_local hv1 h hC,
      by rw [cellSchur_translate]; exact hφ⟩
  · rintro ⟨-, C, hC, hφ⟩
    exact ⟨⟨hi, by omega⟩, translate (-v) C, bandComponent_shift_local hv2 hb hC,
      by rw [cellSchur_translate]; exact hφ⟩

/-- **`TwoClassPeriodic`.**  The class positions of the source are `A`-periodic off the seams. -/
theorem twoClassPeriodic : TwoClassPeriodic := by
  intro n F H χ χ' c P Q S κ ρ χS A B g hyp φ i hi hiA hm
  obtain ⟨-, -, -, -, hSD, cf, hA, -, -, hug, -, -, -, -⟩ := hyp
  have hcf : CoinFrame S χS ((A * g : ℕ) : ℤ) κ.ω.width (span χS.D) := by
    rw [hSD]; rw [← hA]; exact cf
  obtain ⟨v, hv, h⟩ := coinFrame_window_shift hcf hug (by rw [hSD]; exact hiA) hm
  exact classCuts_iff_of_window hi hiA hv h φ

end SkewRibbonPeriod
