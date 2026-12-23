-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/SeamWindowMem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/SeamWindowMem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/SeamWindowMem.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.TwoSeamSame

/-!
# The source near an internal seam, in the coordinates of one copy of the inner

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:mark-pair`, "At an original source seam, the horizontal step contributes class `B` and the
vertical step class `A`"): on the contents of the seam band `t A`, the coincident source is the
union of the copy `E` and the copy `E + v - b e` of the inner, `b` the step bit of the outer at
`t`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- **The source near the seam `i`.**  On the contents `[m - 1, m + u]` of the seam band
`m = c_0(S) + i A g`, a cell `y` lies in the source exactly when `y - V` lies in `E` or in
`E + v - b e`, for the vector `V` placing the copy of the cell `i` of the outer, `b` the step bit
`wordA D i`. -/
theorem seam_window_mem {S : Diagram} {χS : Chart} {A g u : ℕ}
    (hcf : CoinFrame S χS ((A * g : ℕ) : ℤ) u (span χS.D)) (hug : u < g) (hA : 0 < A) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i < span χS.D) :
    ∃ V : ℤ × ℤ, content V = minContent S + (((i * A) * g : ℕ) : ℤ) - minContent χS.ω.E ∧
      ∀ y : ℤ × ℤ, minContent S + (((i * A) * g : ℕ) : ℤ) - 1 ≤ content y →
        content y ≤ minContent S + (((i * A) * g : ℕ) : ℤ) + u →
        (y ∈ S ↔ y - V ∈ χS.ω.E ∨
          y - V + (χS.ω.v - (wordA χS.D (i : ℤ)) • eCell) ∈ χS.ω.E) := by
  obtain ⟨⟨hD, -, hE2, hω⟩, ⟨t, hSt⟩, -⟩ := hcf.minimal
  have hord : ¬ χS.ω.case.IsMixed := by rw [hcf.case_a]; simp [AttachCase.IsMixed]
  have hDne : χS.D.Nonempty := hD.2.1
  have hDi : interior χS.D = ∅ := hcf.outer_ribbon
  have hp : χS.ω.period = ((A * g : ℕ) : ℤ) := hcf.period
  have hw : χS.ω.width = u := hcf.width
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
  -- the source on the contents of two consecutive copies
  have hP : (0 : ℤ) < ((A * g : ℕ) : ℤ) := by positivity
  have hug' : (u : ℤ) + 1 ≤ g := by omega
  have hugP : (u : ℤ) < ((A * g : ℕ) : ℤ) := by
    have : (g : ℤ) ≤ (A : ℤ) * g := by nlinarith
    push_cast; linarith
  have hspanD : (span χS.D : ℤ) = maxContent χS.D - c0 + 1 := span_eq_of_isConnectedSkew hD
  have htwo : ∀ i : ℕ, 1 ≤ i → i < span χS.D → ∀ y : ℤ × ℤ,
      minContent S + (((i * A) * g : ℕ) : ℤ) - 1 ≤ content y →
      content y ≤ minContent S + (((i * A) * g : ℕ) : ℤ) + u →
      (y ∈ S ↔ y - t - χS.ω.lat (diagLo χS.D (c0 + (i : ℤ) - 1), diagLo χS.D (c0 + (i : ℤ) - 1) +
          (c0 + (i : ℤ) - 1)) ∈ χS.ω.E ∨
        y - t - χS.ω.lat (diagLo χS.D (c0 + (i : ℤ)), diagLo χS.D (c0 + (i : ℤ)) +
          (c0 + (i : ℤ))) ∈ χS.ω.E) := by
    intro i hi him y h1 h2
    rw [hmin] at h1 h2
    have hiP : (((i * A) * g : ℕ) : ℤ) = (i : ℤ) * ((A * g : ℕ) : ℤ) := by push_cast; ring
    have hK' : K = content t + c0 * ((A * g : ℕ) : ℤ) + minContent χS.ω.E := by rw [hK, hp]
    rw [hiP] at h1 h2
    constructor
    · intro hy
      obtain ⟨d, hd, hz⟩ := (hmem _).mp hy
      have hb := content_mem_E hω hz
      rw [hcz, hp, hw] at hb
      have hcd : c0 ≤ content d := minContent_le (content_mem_contents hd)
      have hlo : c0 + (i : ℤ) - 1 ≤ content d := by
        by_contra hcon
        have : content d + 1 ≤ c0 + (i : ℤ) - 1 := by omega
        have : (content d + 1 - c0 - i + 1) * ((A * g : ℕ) : ℤ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by omega) hP.le
        nlinarith [hb.2, hugP, hK', h1]
      have hhi : content d ≤ c0 + (i : ℤ) := by
        by_contra hcon
        have : c0 + (i : ℤ) + 1 ≤ content d := by omega
        have : ((A * g : ℕ) : ℤ) ≤ (content d - c0 - i) * ((A * g : ℕ) : ℤ) :=
          le_mul_of_one_le_left hP.le (by omega)
        nlinarith [hb.1, hugP, hK', h2]
      have hdd := hcell_uniq d hd
      rcases (by omega : content d = c0 + (i : ℤ) - 1 ∨ content d = c0 + (i : ℤ)) with e | e
      · left; rw [e] at hdd; rw [← hdd]; exact hz
      · right; rw [e] at hdd; rw [← hdd]; exact hz
    · rintro (hz | hz)
      · exact (hmem _).mpr ⟨_, hcell_mem _ (by omega) (by omega), hz⟩
      · exact (hmem _).mpr ⟨_, hcell_mem _ (by omega) (by omega), hz⟩
  have hord1 : χS.ω.ordSign = 1 := by
    unfold MarkedInner.ordSign; rw [if_neg (by rw [hcf.case_a]; decide)]
  have hlat : ∀ k : ℤ, χS.ω.lat (diagLo χS.D k, diagLo χS.D k + k) =
      k • χS.ω.v + (diagLo χS.D k) • eCell := by
    intro k
    unfold MarkedInner.lat
    rw [hcont, hord1]; simp
  have hwd : ∀ i : ℕ, wordA χS.D (i : ℤ) = diagLo χS.D (c0 + (i : ℤ) - 1) - diagLo χS.D (c0 + (i : ℤ)) := by
    intro i; unfold wordA bitA; rw [← hc0]
  refine ⟨t + χS.ω.lat (diagLo χS.D (c0 + (i : ℤ)), diagLo χS.D (c0 + (i : ℤ)) + (c0 + (i : ℤ))), ?_, fun y h1 h2 => ?_⟩
  · rw [content_add, content_lat, hcont, hmin, hK, hp]
    push_cast; ring
  · rw [htwo i hi1 him y h1 h2]
    have e1 : y - (t + χS.ω.lat (diagLo χS.D (c0 + (i : ℤ)), diagLo χS.D (c0 + (i : ℤ)) +
        (c0 + (i : ℤ)))) = y - t - χS.ω.lat (diagLo χS.D (c0 + (i : ℤ)),
          diagLo χS.D (c0 + (i : ℤ)) + (c0 + (i : ℤ))) := by abel
    have e2 : y - t - χS.ω.lat (diagLo χS.D (c0 + (i : ℤ)), diagLo χS.D (c0 + (i : ℤ)) +
        (c0 + (i : ℤ))) + (χS.ω.v - (wordA χS.D (i : ℤ)) • eCell) =
        y - t - χS.ω.lat (diagLo χS.D (c0 + (i : ℤ)  - 1), diagLo χS.D (c0 + (i : ℤ) - 1) +
          (c0 + (i : ℤ) - 1)) := by
      rw [hlat, hlat, hwd]
      ext
      · simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, eCell]
        ring
      · simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, eCell]
        ring
    rw [e1, e2]
    exact or_comm

end SkewRibbonPeriod
