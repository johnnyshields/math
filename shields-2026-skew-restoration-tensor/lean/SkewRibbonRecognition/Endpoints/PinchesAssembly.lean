-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/PinchesAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/PinchesAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/PinchesAssembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.Pinches
import SkewRibbonRecognition.Comparison.EndpointData

/-!
# The endpoint pinches on the landing data

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:pinches`).

`heightAt_pos` is positivity of every diagonal height of a connected diagram, and
`pinches_of_incidence` combines it with the endpoint incidence formulas and the singleton source
heights at the upper's private diagonals to give the four assertions `Comparison.Pinches`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewRibbonRecognition.Comparison

/-- A connected diagram has positive height on every content of its span. -/
theorem heightAt_pos {W : Diagram} (hW : IsConnectedSkew W) {k : ℤ} (h0 : 0 ≤ k)
    (hk : k < (span W : ℤ)) : 0 < heightAt W k := by
  have hb := isBitData_of_isConnectedSkew hW
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < span W := by exact_mod_cast hk
  unfold heightAt height
  rw [normalize_eq_fromBits hW, diagLo_fromBits hb hn, diagHi_fromBits hb hn,
    ← bitsLo_add_heightWord (fun k => bitA W (minContent W + k))
      (fun k => bitB W (minContent W + k)) n]
  have := hb.2.2.1 n hn
  omega

/-- `ph:pinches` on the landing data: the incidence formulas, the singleton source heights at the
private diagonals `w` and `Q - 1` and connectedness of the finer window give the four assertions.
`hw` and `hδ` place `w` and `δ - 1` inside the span of `W`. -/
theorem pinches_of_incidence (L : LandingData) (s t : ℤ) (hinc : EndpointIncidence L s t)
    (hE1 : heightAt L.E (L.w : ℤ) = 1) (hE2 : heightAt L.E (L.Q - 1) = 1)
    (hW : IsConnectedSkew L.μ.W) (hw : (L.w : ℤ) < span L.μ.W) (hδ0 : 1 ≤ L.δ)
    (hδ : L.δ - 1 < span L.μ.W) : Pinches L s t := by
  refine pinches (heightAt L.E) (heightAt L.μ.W) (L.w : ℤ) s t L.δ L.Q hinc.1 hinc.2 hE1 hE2
    (heightAt_pos hW (by omega) hw) (heightAt_pos hW (by omega) hδ)

end SkewRibbonRecognition.Endpoints
