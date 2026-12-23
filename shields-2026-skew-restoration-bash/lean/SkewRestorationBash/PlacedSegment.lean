/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# A placed segment of a flag list is the flag list of the placed component

Let `xi`, `zeta` be the strictly decreasing proper row and column lists of a profile, and let
`xiU`, `zU` be the full strictly decreasing row and column lists of a component of span `B`, placed
at position `q`: the rows and columns of the profile at positions `q + x`, `0 ≤ x ≤ B`, are exactly
the shifted lists of the component, and both square cuts, before `q` and before `q + B + 1`, hold.
Then the indices of the profile with column in `[q, q + B]` are the image of one strictly
increasing map from the component's indices, which carries the component's rows and columns onto the
profile's, shifted by `q`.

Sorry-free.
-/

namespace SkewRestorationBash

/-- **The placed segment.** -/
theorem placed_segment {n m : ℕ} (xi zeta : Fin n → ℤ) (hxi : StrictAnti xi)
    (hz : StrictAnti zeta) (xiU zU : Fin (m + 1) → ℤ) (hxU : StrictAnti xiU)
    (hzU : StrictAnti zU) (q B : ℤ) (hxU0 : ∀ l, 0 < xiU l ∧ xiU l ≤ B)
    (hzU0 : ∀ l, 0 ≤ zU l ∧ zU l < B)
    (hrows : ∀ x : ℤ, 0 ≤ x → x ≤ B → ((∃ k, xi k = q + x) ↔ ∃ l, xiU l = x))
    (hcols : ∀ x : ℤ, 0 ≤ x → x ≤ B → ((∃ k, zeta k = q + x) ↔ ∃ l, zU l = x))
    (hcut1 : ∀ k, xi k < q ↔ zeta k < q) (hcut2 : ∀ k, xi k < q + B + 1 ↔ zeta k < q + B + 1) :
    ∃ f : Fin (m + 1) → Fin n, StrictMono f ∧ (∀ l, xi (f l) = q + xiU l) ∧
      (∀ l, zeta (f l) = q + zU l) ∧ ∀ k, (q ≤ zeta k ∧ zeta k ≤ q + B) ↔ k ∈ Set.range f := by
  classical
  have hrowex : ∀ l, ∃ k, xi k = q + xiU l := fun l =>
    (hrows (xiU l) (hxU0 l).1.le (hxU0 l).2).mpr ⟨l, rfl⟩
  have hcolex : ∀ l, ∃ k, zeta k = q + zU l := fun l =>
    (hcols (zU l) (hzU0 l).1 (hzU0 l).2.le).mpr ⟨l, rfl⟩
  choose fr hfr using hrowex
  choose fc hfc using hcolex
  have hrmono : StrictMono fr := by
    intro a b hab
    by_contra h
    have : fr b ≤ fr a := not_lt.mp h
    have h1 := hxi.antitone this
    rw [hfr, hfr] at h1
    have := hxU hab
    omega
  have hcmono : StrictMono fc := by
    intro a b hab
    by_contra h
    have : fc b ≤ fc a := not_lt.mp h
    have h1 := hz.antitone this
    rw [hfc, hfc] at h1
    have := hzU hab
    omega
  let T : Finset (Fin n) := Finset.univ.filter fun k => q ≤ zeta k ∧ zeta k ≤ q + B
  have hrT : ∀ l, fr l ∈ T := by
    intro l
    have h1 := hfr l
    have h2 := hxU0 l
    have e1 := hcut1 (fr l)
    have e2 := hcut2 (fr l)
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · by_contra hc
      have : zeta (fr l) < q := not_le.mp hc
      have := e1.mpr this
      omega
    · by_contra hc
      have : ¬ zeta (fr l) < q + B + 1 := by omega
      have := (not_congr e2).mpr this
      apply this
      omega
  have hcT : ∀ l, fc l ∈ T := by
    intro l
    have := hfc l
    have := hzU0 l
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hTr : ∀ k ∈ T, k ∈ Set.range fr := by
    intro k hk
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have h1 : ¬ xi k < q := fun h => by have := (hcut1 k).mp h; omega
    have h2 : xi k < q + B + 1 := (hcut2 k).mpr (by omega)
    obtain ⟨l, hl⟩ := (hrows (xi k - q) (by omega) (by omega)).mp ⟨k, by ring⟩
    refine ⟨l, ?_⟩
    apply hxi.injective
    rw [hfr, hl]; ring
  have hTc : ∀ k ∈ T, k ∈ Set.range fc := by
    intro k hk
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨l, hl⟩ := (hcols (zeta k - q) (by omega) (by omega)).mp ⟨k, by ring⟩
    refine ⟨l, ?_⟩
    apply hz.injective
    rw [hfc, hl]; ring
  have hcard : T.card = m + 1 := by
    have : T = Finset.univ.image fr := by
      ext k
      constructor
      · intro hk
        obtain ⟨l, hl⟩ := hTr k hk
        exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩
      · intro hk
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hk
        exact hrT l
    rw [this, Finset.card_image_of_injective _ hrmono.injective]
    simp
  have e1 := Finset.orderEmbOfFin_unique hcard hrT hrmono
  have e2 := Finset.orderEmbOfFin_unique hcard hcT hcmono
  have hf : fr = fc := e1.trans e2.symm
  refine ⟨fr, hrmono, hfr, fun l => ?_, fun k => ?_⟩
  · rw [hf]; exact hfc l
  · constructor
    · intro hk
      exact hTr k (by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk)
    · rintro ⟨l, rfl⟩
      have := hrT l
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using this

end SkewRestorationBash
