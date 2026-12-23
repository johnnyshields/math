-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/TopSeamProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/TopSeamProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/TopSeamProof.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.SeamAssemble

/-!
# The seam form of one diagram

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant", `eq:marked-floor`,
`eq:weighted-seam-ribbon`).

`topSeamForm`: **`TopSeamForm`**.  A diagram with `𝒫(g, u)` heights, span `L g + u` and one
span-`u` component `B_i` on every internal band is a translate of the cell diagram of a profile;
its specialized top component is the top-degree determinant of the natural beta lists
(`source_top_eval`), which `top_seam_split` writes as a nonzero `x`-free factor times `W_L(x; q)`.
The port of band `i` is attached to a Jacobi–Trudi block whose rows and columns are the betas in
`[i g, i g + u]`, and that block's determinant is `± s_{B_i}` (`block_cellSchur`), so the relation
`s q_i = ∂_{h_u} s` carries over to `s_{B_i}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Finset MvPolynomial SkewJacobiNegative

/-- The images of the natural beta lists are the images of the beta lists. -/
theorem image_natXi {n : ℕ} (P : Profile n) :
    (univ.image fun i => (natXi P i : ℤ)) = univ.image P.xi := by
  congr 1; funext i; exact (natXi_eq P i).symm

theorem image_natZeta {n : ℕ} (P : Profile n) :
    (univ.image fun i => (natZeta P i : ℤ)) = univ.image P.zeta := by
  congr 1; funext i; exact (natZeta_eq P i).symm

/-- **`TopSeamForm`.** -/
theorem topSeamForm : TopSeamForm := by
  intro X g u L hH hu2 hL hspan h1
  obtain ⟨n, P, v, hX⟩ := hH.1.exists_profile
  have hug := hH.2.1
  have hdiv : span X / g = L := by rw [hspan, span_div hug]
  have hsh := source_seamHeights hX hH hu2 hL hspan
  obtain ⟨Φ, q, hΦ, hq, hdet⟩ := top_seam_split hsh
    (fun a ha1 haL => by
      obtain ⟨C, hC, hsp⟩ := h1 a (by omega) haL
      exact (source_ports hX hH hu2 hL hspan ha1 haL hC hsp).1)
    (fun a ha1 haL => by
      obtain ⟨C, hC, hsp⟩ := h1 a (by omega) haL
      exact (source_ports hX hH hu2 hL hspan ha1 haL hC hsp).2)
  refine ⟨Φ, q, hΦ, fun i hi0 hiL C hC => ?_, ?_⟩
  · obtain ⟨T, _, _, rr, cc, hr, hc, hrow, hcol, hport⟩ := hq i (by omega) hiL
    rw [image_natXi] at hrow
    rw [image_natZeta] at hcol
    obtain ⟨C', hC', -⟩ := h1 i hi0 hiL
    rw [hC', mem_singleton] at hC
    subst hC
    have hb := block_cellSchur P v hX hH hdiv hug (by omega) hiL rr cc hr hc hrow hcol
    rw [hC', prod_singleton] at hb
    rcases hb with hb | hb
    · rw [hb] at hport; exact hport
    · rw [hb, map_neg, map_neg, map_neg, neg_mul, neg_inj] at hport; exact hport
  · rw [source_top_eval hX hH hu2 hL hspan, hdet]

/-- **`ClassSeamPorts`** from the two counterpart inputs alone. -/
theorem classSeamPorts_of_counterpart (hHt : CounterpartHeights) (h1 : CounterpartBandSingle) :
    ClassSeamPorts :=
  classSeamPorts_of_top topSeamForm hHt h1

/-- **`IndicatorSeamEquality`** from the three counterpart inputs alone. -/
theorem indicatorSeamEquality_of_counterpart (hHt : CounterpartHeights)
    (h1 : CounterpartBandSingle) (hSh : CounterpartShift) : IndicatorSeamEquality :=
  indicatorSeamEquality_of_top_shift topSeamForm hHt h1 hSh

end SkewRibbonPeriod
