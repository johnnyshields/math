/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.BoundaryInverse

/-!
# Classification under uniform thickening

Formalizes `thm:threshold` and `cor:drop` of
`shields-2026-skew-ribbon-thickening.tex` in the ambient skew class.
-/

namespace SkewRibbonThickening

open SkewGluing SkewRibbonCoarsenings

/-- A translation class is represented by the unique normalized connected profile.
An arbitrary skew mate is admitted before this representation is used. -/
def ambientClass (w : ℕ) (α : RibbonWord) : Set ((n : ℕ) × Profile n) :=
  {P | P.2.schur = wordSchur w α}

/-- The normalized thickening of an ordered ribbon word. -/
def thickenedProfile (w : ℕ) (β : RibbonWord) : (n : ℕ) × Profile n :=
  ⟨(wordProfile β).1, thickening w (wordProfile β).2⟩

/-- No two word representatives define the same translation class at a fixed width. -/
theorem thickenedProfile_injective (w : ℕ) : Function.Injective (thickenedProfile w) := by
  intro β γ he
  have hrow (α : RibbonWord) : rowWord (thickenedProfile w α).2 = α.val.map (· + w) := by
    change rowWord (thickening w (wordProfile α).2) = _
    rw [← rowWord_wordProfile α, rowWord, rowWord, List.map_ofFn]
    rfl
  have hr := congrArg (fun P : (n : ℕ) × Profile n => rowWord P.2) he
  change rowWord (thickenedProfile w β).2 = rowWord (thickenedProfile w γ).2 at hr
  rw [hrow, hrow] at hr
  exact Subtype.ext (List.map_injective_iff.mpr (fun _ _ => Nat.add_right_cancel) hr)

/-- The normalized ambient class is exactly the image of the surviving words. -/
theorem ambientClass_eq_image (w : ℕ) (α : RibbonWord) :
    ambientClass w α = thickenedProfile w '' survivingWords w α := by
  ext P
  constructor
  · intro hP
    change P.2.schur = wordSchur w α at hP
    have hD := P.2.isConnectedSkew_cells
    obtain ⟨β, hβ, v, hv⟩ := (cellSchur_eq_iff_exists_survivingWord w α hD.1).mp
      ((cellSchur_cells P.2).trans hP)
    refine ⟨β, hβ, ?_⟩
    have h := cellProfile_of_eq_translate hv
    simpa only [wordShape, cellProfile_cells, thickenedProfile] using h.symm
  · rintro ⟨β, hβ, rfl⟩
    exact hβ

/-- At and above the endpoint the class has exactly the original word and its reversal. -/
theorem survivingWords_eq_orbit (α : RibbonWord) {w : ℕ} (hw : endpointWidth α ≤ w) :
    survivingWords w α = {α, reverseWord α} :=
  survivingWords_eq_orbit_of_boundary_coverage α hw fixed_inner_inverse

/-- At every width, the ambient class among arbitrary skew diagrams is the stated
normalized fiber, with the exact canonical-factor count. -/
theorem endpoint_threshold (α : RibbonWord) {factors : List (List ℕ)}
    (hf : Reduced factors) (hp : compProd factors = α.val) (w : ℕ) :
    (w < endpointWidth α → ambientClass w α = thickenedProfile w '' survivingWords 0 α ∧
      (ambientClass w α).ncard = 2 ^ nonselfCount factors) ∧
    (endpointWidth α ≤ w →
      ambientClass w α = {thickenedProfile w α, thickenedProfile w (reverseWord α)} ∧
      (ambientClass w α).ncard = 2 ^ min (nonselfCount factors) 1) := by
  have hc : (ambientClass w α).ncard = (survivingWords w α).ncard := by
    rw [ambientClass_eq_image, Set.ncard_image_of_injective _ (thickenedProfile_injective w)]
  constructor
  · intro hw
    exact ⟨(ambientClass_eq_image w α).trans (congrArg _ (survivingWords_eq_zero_of_lt_endpoint α hw)),
      hc.trans (survivingWords_ncard_of_lt_endpoint hf hp hw)⟩
  · intro hw
    have h := survivingWords_eq_orbit α hw
    exact ⟨by rw [ambientClass_eq_image, h, Set.image_insert_eq, Set.image_singleton],
      hc.trans (h.symm ▸ reflection_orbit_ncard hf hp)⟩

/-- At the first excluded width, a strict decrease occurs exactly when at least
two canonical factors are nonselfreflecting. -/
theorem strict_drop_iff (α : RibbonWord) {factors : List (List ℕ)}
    (hf : Reduced factors) (hp : compProd factors = α.val) :
    (ambientClass (endpointWidth α) α).ncard < (ambientClass (endpointWidth α - 1) α).ncard ↔
      2 ≤ nonselfCount factors := by
  rw [((endpoint_threshold α hf hp _).2 le_rfl).2,
    ((endpoint_threshold α hf hp _).1 (Nat.sub_lt (endpointWidth_pos α) (by decide))).2]
  have h (i j : ℕ) : 2 ^ i < 2 ^ j ↔ i < j :=
    (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).lt_iff_lt
  rw [h]
  omega

/-- For a nonrotation ribbon mate, equality survives precisely below the endpoint. -/
theorem wordSchur_eq_iff_below_endpoint {α β : RibbonWord}
    (h₀ : wordSchur 0 β = wordSchur 0 α) (hn : β ≠ α) (hn' : β ≠ reverseWord α) (w : ℕ) :
    wordSchur w β = wordSchur w α ↔ w < endpointWidth α := by
  change β ∈ survivingWords w α ↔ _
  constructor
  · intro he
    by_contra hh
    rw [survivingWords_eq_orbit α (Nat.le_of_not_gt hh)] at he
    exact (Set.mem_insert_iff.mp he).elim hn (fun hs => hn' (Set.mem_singleton_iff.mp hs))
  · intro hw
    rw [survivingWords_eq_zero_of_lt_endpoint α hw]
    exact h₀

end SkewRibbonThickening
