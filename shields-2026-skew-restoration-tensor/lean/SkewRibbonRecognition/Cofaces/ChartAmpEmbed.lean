-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartAmpEmbed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartAmpEmbed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartAmpEmbed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpSpec
import SkewRibbonRecognition.Cofaces.ChartSpecialization

/-!
# The amplified chart at horizon two is the landing chart at a point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("In native series
this is the simultaneous substitution `R₀ ↦ R₀ + R₁u + R₂u²`, `x ↦ x + uα`"): a point `c` of the
horizon-two coordinates `AmpCoords μ 2` gives a point `ampEmbed L c` of the landing coordinates at
horizon `M ≥ 3`, with the depth-one waves at the depth-`M - 1` slots, the returned coefficients
`R_1`, `R_2` kept and the rest zero.  The landing chart at that point is the amplified chart at `c`.

* `ampEmbed`, `chartP_ampEmbed`, `chartG_ampEmbed`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {K : Type*} [CommRing K] {L : LandingData}

/-- The landing point of a horizon-two point. -/
noncomputable def ampEmbed (L : LandingData) (hM : 2 ≤ L.M) (c : AmpCoords L.μ 2 → K) :
    LandingCoords L → K
  | .inl x => c (.inl x)
  | .inr (.inl (a, o)) => if a.val + 1 = L.M then c (.inr (.inl (⟨1, by omega⟩, o))) else 0
  | .inr (.inr (.inl q)) => c (.inr (.inr (.inl q)))
  | .inr (.inr (.inr m)) => if m ≤ 2 then c (.inr (.inr (.inr m))) else 0

theorem returnedShift_ampEmbed (hM : 2 ≤ L.M) (c : AmpCoords L.μ 2 → K) (s : ℕ) :
    returnedShift L.M L.μ.period.toNat s (fun m => ampEmbed L hM c (.inr (.inr (.inr m)))) =
      returnedShift 2 L.μ.period.toNat s (fun m => c (.inr (.inr (.inr m)))) := by
  classical
  unfold returnedShift
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hM) ?_]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have : m ≤ 2 := (Finset.mem_Icc.mp hm).2
    simp [ampEmbed, this]
  · intro m _ hn
    have : ¬ m ≤ 2 := fun h => hn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ‹m ∈ Finset.Icc 1 L.M›).1, h⟩)
    simp [ampEmbed, this]

theorem waves_ampEmbed {ι : Type} [Fintype ι] (hM : 2 ≤ L.M) (r : ℕ) (w : ι → ℕ)
    (cw : Fin L.M → ι → K) (cw' : Fin 2 → ι → K)
    (h1 : ∀ a o, cw a o = if a.val + 1 = L.M then cw' ⟨1, by omega⟩ o else 0) :
    (∑ a : Fin L.M, ∑ o : ι, if 1 ≤ a.val then
        C (cw a o) * X ^ ((L.M - a.val) * r + w o) else 0 : K[X]) =
      ∑ a : Fin 2, ∑ o : ι, if 1 ≤ a.val then
        C (cw' a o) * X ^ ((2 - a.val) * r + w o) else 0 := by
  classical
  rw [Finset.sum_eq_single (⟨L.M - 1, by omega⟩ : Fin L.M), Finset.sum_eq_single (⟨1, by omega⟩ : Fin 2)]
  · refine Finset.sum_congr rfl fun o _ => ?_
    have e1 : 1 ≤ L.M - 1 := by omega
    rw [if_pos e1, if_pos le_rfl, h1, if_pos (by simp; omega)]
    have : L.M - (L.M - 1) = 2 - 1 := by omega
    simp only [this]
  · intro a _ ha
    have : a.val = 0 := by
      have := a.isLt
      have : a.val ≠ 1 := fun h => ha (Fin.ext h)
      omega
    exact Finset.sum_eq_zero fun o _ => by simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun o _ => ?_
    by_cases h1' : 1 ≤ a.val
    · rw [if_pos h1', h1, if_neg]
      · simp
      · intro h; apply ha; apply Fin.ext; simp; omega
    · rw [if_neg h1']
  · intro h; exact absurd (Finset.mem_univ _) h


theorem chartP_ampEmbed (hmix : ¬ L.μ.case.IsMixed) (hM : 2 ≤ L.M) (c : AmpCoords L.μ 2 → K)
    (s : ℕ) : chartP L (ampEmbed L hM c) s = ampPc L.μ 2 c s := by
  classical
  unfold chartP ampPc
  rw [if_neg hmix, returnedShift_ampEmbed hM c s,
    waves_ampEmbed (ι := OutsideP L.μ.E L.μ.width) hM L.μ.period.toNat
      (fun o => (outsidePosP L.μ.E L.μ.width o).toNat)
      (fun a o => ampEmbed L hM c (.inr (.inl (a, .inl o))))
      (fun a o => c (.inr (.inl (a, .inl o)))) (fun a o => rfl)]
  rfl

theorem chartG_ampEmbed (hmix : ¬ L.μ.case.IsMixed) (hM : 2 ≤ L.M) (c : AmpCoords L.μ 2 → K)
    (s t : ℕ) : chartG L (ampEmbed L hM c) s t = ampGc L.μ 2 c s t := by
  classical
  unfold chartG ampGc
  rw [if_neg hmix, sub_zero,
    waves_ampEmbed (ι := OutsideG L.μ.E L.μ.width) hM L.μ.period.toNat
      (fun o => (outsidePosG L.μ.E L.μ.width o).toNat)
      (fun a o => ampEmbed L hM c (.inr (.inl (a, .inr o))))
      (fun a o => c (.inr (.inl (a, .inr o)))) (fun a o => rfl)]
  rfl

end SkewRibbonRecognition
