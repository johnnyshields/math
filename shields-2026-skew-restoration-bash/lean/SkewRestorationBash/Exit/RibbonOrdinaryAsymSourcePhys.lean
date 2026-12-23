/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerAllPins
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBand

/-!
# The source bands at a pin in the physical field

The source's band at an interior pin is the live band or the zero band of its reading, which are
the images of two matrices over the physical field fixed at one live pin and one zero pin.  The
mate's two physical bands then sum to the source's pair in the physical field.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

/-- A band function constant on each bit class is the image of a live or a zero physical
matrix. -/
theorem band_phys_at_pin {M : ℕ} (band : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (bit : ℕ → Bool)
    (hPI : ∀ k k', 0 < k → k < M → 0 < k' → k' < M → bit k = bit k' → band k = band k')
    {pl pz : ℕ} (hpl : 0 < pl) (hplM : pl < M) (hpz : 0 < pz) (hpzM : pz < M)
    (hbl : bit pl = true) (hbz : bit pz = false)
    (Lm Zm : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
    (hLm : Lm.map positiveRawEmbedding = band pl) (hZm : Zm.map positiveRawEmbedding = band pz)
    {k : ℕ} (hk : 0 < k) (hkM : k < M) :
    band k = (if bit k = true then Lm else Zm).map positiveRawEmbedding := by
  by_cases h : bit k = true
  · rw [if_pos h, hLm]; exact hPI k pl hk hkM hpl hplM (h.trans hbl.symm)
  · rw [if_neg h, hZm]
    have : bit k = false := by simpa using h
    exact hPI k pz hk hkM hpz hpzM (this.trans hbz.symm)

/-- The mate's physical bands sum to the source's physical pair. -/
theorem hpair_of_bands {M : ℕ} (bandM bandF : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (Qf Qt Lf Lt Zf Zt : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
    (b₀ b₁ : Bool)
    (hQf : Qf.map positiveRawEmbedding = bandM false)
    (hQt : Qt.map positiveRawEmbedding = bandM true)
    (hpairBand : bandM false + bandM true = bandF false + bandF true)
    (hF0 : bandF false = (if b₀ = true then Lf else Zf).map positiveRawEmbedding)
    (hF1 : bandF true = (if b₁ = true then Lt else Zt).map positiveRawEmbedding) :
    Qf + Qt = (if b₀ = true then Lf else Zf) + (if b₁ = true then Lt else Zt) := by
  apply Matrix.map_injective positiveRawEmbedding.injective
  show (Qf + Qt).map positiveRawEmbedding =
    ((if b₀ = true then Lf else Zf) + (if b₁ = true then Lt else Zt)).map positiveRawEmbedding
  rw [Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), hQf, hQt, hpairBand, hF0, hF1]

end SkewRestorationBash
