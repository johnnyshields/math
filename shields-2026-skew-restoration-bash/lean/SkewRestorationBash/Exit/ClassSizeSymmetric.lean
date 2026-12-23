/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ComposeInjective

/-!
# A symmetric inner has equal composition maps (`rs:class-size`)

"If \(E=E^*\) up to translation, take the half-turn fixing \(E\).  The lower copy is
\(W_-=E\cap(E-v)\): the intersection is a skew diagram on the marked contents containing \(W_-\),
with its \(v\)-translate in \(E\), so legality condition (I) gives equality, and then
\(W_+=W_-+v=E\cap(E+v)\).  The half-turn exchanges these two full overlap copies ... Thus the two
composition maps coincide for a symmetric \(E\)."

`lower_eq_inter` is the maximality step.  The rotated mark and the translated mark of a legal mark
with a symmetric inner have the same `E`, `W` and `v`, and their stated attachment cases are both
the actual attachment of the same geometry, which is unique because the lower (and the upper)
attachment cannot be horizontal and vertical at once.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **The lower copy of a nonempty legal mark is `E ∩ (E - v)`.**  Maximality (condition I) applied
to the intersection. -/
theorem lower_eq_inter {ω : MarkedInner} (hω : ω.IsLegal) (hne : ω.IsNonemptyMark) :
    ω.W = ω.E.filter (fun x => x + ω.v ∈ ω.E) := by
  classical
  obtain ⟨hE, -⟩ := hω.1
  have hmax := hω.2.1
  have hne' := hne
  obtain ⟨hWne, hWc, hWE, hUE, hsw, hneU, -⟩ := hne
  have hEne : ω.E.Nonempty := hE.2.1
  have hWsub : ω.W ⊆ ω.E.filter (fun x => x + ω.v ∈ ω.E) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨hWE hx, ?_⟩
    apply hUE
    simp only [MarkedInner.upper, mem_translate]
    simpa using hx
  by_contra hneq
  have hss : ω.W ⊂ ω.E.filter (fun x => x + ω.v ∈ ω.E) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hWsub, hneq⟩
  -- the intersection is skew
  have hskew : IsSkew (ω.E.filter (fun x => x + ω.v ∈ ω.E)) := by
    intro x hx y hy h1 h2 i hi j hj
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hE.1 x hx1 y hy1 h1 h2 i hi j hj, ?_⟩
    have := hE.1 (x + ω.v) hx2 (y + ω.v) hy2 (by simpa using h1) (by simpa using h2)
      (i + ω.v.1) (by simp [Finset.mem_Icc] at hi ⊢; omega) (j + ω.v.2)
      (by simp [Finset.mem_Icc] at hj ⊢; omega)
    exact this
  -- it has the contents of `W`
  have hsub : ∀ {A B : Diagram}, A ⊆ B → contents A ⊆ contents B :=
    fun h => Finset.image_subset_image h
  have hmin : minContent ω.W = minContent ω.E := by
    apply le_antisymm
    · have : content (sw ω.E) ∈ contents ω.W := content_mem_contents hsw
      rw [content_sw hEne] at this
      exact minContent_le this
    · exact minContent_le (hsub hWE (minContent_mem hWne))
  have hmaxE := MarkedInner.IsNonemptyMark.maxContent_eq hE hne'
  have hcont : contents (ω.E.filter (fun x => x + ω.v ∈ ω.E)) = contents ω.W := by
    apply Finset.Subset.antisymm _ (hsub hWsub)
    intro k hk
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    have h1 : minContent ω.E ≤ content z := minContent_le (content_mem_contents hz1)
    have h2 : content (z + ω.v) ≤ maxContent ω.E := le_maxContent (content_mem_contents hz2)
    have h3 : content (z + ω.v) = content z + content ω.v := content_translate_add ω.v z
    have hmem := (isConnectedSkew_iff_diagonal.mp hWc).mem_contents_iff (k := content z)
    exact hmem.mpr ⟨by omega, by omega⟩
  have hx0 : ne ω.E - ω.v ∈ ω.E.filter (fun x => x + ω.v ∈ ω.E) := by
    apply hWsub
    have : ne ω.E ∈ ω.upper := hneU
    simpa [MarkedInner.upper, mem_translate] using this
  refine hmax _ (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hss hskew hcont _ hx0 ?_
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  have hz' := (Finset.mem_filter.mp hz).2
  have : ne ω.E - (ne ω.E - ω.v) = ω.v := by abel
  rw [this]
  exact hz'

/-- The stated case of a nonempty legal mark is determined by its sets `E`, `W` and `v`. -/
theorem case_eq_of_same_geometry {ω₁ ω₂ : MarkedInner} (h₁ : ω₁.IsLegal) (h₂ : ω₂.IsLegal)
    (hW : ω₁.W.Nonempty) (hE : ω₁.E = ω₂.E) (hWW : ω₁.W = ω₂.W) (hv : ω₁.v = ω₂.v) :
    ω₁.case = ω₂.case := by
  have hup : ω₁.upper = ω₂.upper := by simp [MarkedInner.upper, hWW, hv]
  have hm : ω₁.middle = ω₂.middle := by simp [MarkedInner.middle, hup, hE, hWW]
  have hLH : ω₁.LowerH ↔ ω₂.LowerH := by unfold MarkedInner.LowerH; rw [hm, hWW]
  have hLV : ω₁.LowerV ↔ ω₂.LowerV := by unfold MarkedInner.LowerV; rw [hm, hWW]
  have hUH : ω₁.UpperH ↔ ω₂.UpperH := by unfold MarkedInner.UpperH; rw [hm, hup]
  have hUV : ω₁.UpperV ↔ ω₂.UpperV := by unfold MarkedInner.UpperV; rw [hm, hup]
  have hW₂ : ω₂.W.Nonempty := hWW ▸ hW
  obtain ⟨-, -, -, -, -, -, ⟨a1, b1, c1, d1⟩⟩ := h₁.isNonemptyMark hW
  obtain ⟨-, -, -, -, -, -, ⟨a2, b2, c2, d2⟩⟩ := h₂.isNonemptyMark hW₂
  have n1 := h₁.not_lowerH_and_lowerV hW
  have n2 := h₁.not_upperH_and_upperV hW
  cases e1 : ω₁.case <;> cases e2 : ω₂.case <;> first | rfl | (exfalso; simp_all)

/-- **A legal mark whose inner is its own half-turn up to translation is its own rotation up to
translation.** -/
theorem rotate_eq_translate_of_symmetric {ω : MarkedInner} (hω : ω.IsLegal)
    (hs : ∃ c : ℤ × ℤ, ∀ y, y ∈ ω.rotate.E ↔ y - c ∈ ω.E) :
    ∃ c : ℤ × ℤ, ω.rotate = ω.translate c := by
  classical
  obtain ⟨c, hc⟩ := hs
  have hEq : ω.rotate.E = SkewGluing.translate c ω.E := by
    ext y; rw [hc, mem_translate]
  rcases hω.1.2 with hemp | hnon
  · obtain ⟨hW0, -, hcase⟩ := hemp
    refine ⟨c, ?_⟩
    have hU : ω.upper = ∅ := by simp [MarkedInner.upper, hW0, SkewGluing.translate]
    have hR : ω.rotate.W = ∅ := by
      change SkewGluing.rotate ω.upper = ∅
      rw [hU]; simp [SkewGluing.rotate]
    have hT : (ω.translate c).W = ∅ := by
      change SkewGluing.translate c ω.W = ∅
      rw [hW0]; simp [SkewGluing.translate]
    cases hrot : ω.rotate with
    | mk E₁ W₁ v₁ c₁ =>
      cases hcl : ω.translate c with
      | mk E₂ W₂ v₂ c₂ =>
        have e1 : E₁ = E₂ := by
          have := hEq; rw [hrot] at this; change E₁ = _ at this
          have h2 : (ω.translate c).E = E₂ := by rw [hcl]
          rw [this, ← h2]; rfl
        have e2 : W₁ = W₂ := by
          have a1 : ω.rotate.W = W₁ := by rw [hrot]
          have a2 : (ω.translate c).W = W₂ := by rw [hcl]
          rw [← a1, ← a2, hR, hT]
        have e3 : v₁ = v₂ := by
          have a1 : ω.rotate.v = v₁ := by rw [hrot]
          have a2 : (ω.translate c).v = v₂ := by rw [hcl]
          rw [← a1, ← a2]; rfl
        have e4 : c₁ = c₂ := by
          have a1 : ω.rotate.case = c₁ := by rw [hrot]
          have a2 : (ω.translate c).case = c₂ := by rw [hcl]
          rw [← a1, ← a2]
          change ω.case.rotate = ω.case
          rw [hcase]; rfl
        rw [e1, e2, e3, e4]
  · refine ⟨c, ?_⟩
    have hW : ω.W.Nonempty := hnon.1
    have hWint := lower_eq_inter hω hnon
    have hWr : ω.rotate.W = (ω.translate c).W := by
      ext x
      change x ∈ SkewGluing.rotate ω.upper ↔ x ∈ SkewGluing.translate c ω.W
      rw [mem_rotate, mem_translate]
      have hupper : ∀ y, y ∈ ω.upper ↔ y ∈ ω.E ∧ y - ω.v ∈ ω.E := by
        intro y
        rw [MarkedInner.upper, mem_translate, hWint, Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1⟩
          simpa using h2
        · rintro ⟨h1, h2⟩
          exact ⟨h2, by simpa using h1⟩
      rw [hupper, hWint, Finset.mem_filter]
      have key : ∀ y, -y ∈ ω.E ↔ y - c ∈ ω.E := fun y => by
        have := hc y
        rwa [show ω.rotate.E = SkewGluing.rotate ω.E from rfl, mem_rotate] at this
      have k1 := key x
      have k2 := key (x + ω.v)
      rw [show -(x + ω.v) = -x - ω.v by abel] at k2
      rw [show x + ω.v - c = x - c + ω.v by abel] at k2
      rw [k1, k2]
    have hE : ω.rotate.E = (ω.translate c).E := hEq
    have hv : ω.rotate.v = (ω.translate c).v := rfl
    have hcase : ω.rotate.case = (ω.translate c).case :=
      case_eq_of_same_geometry (MarkedInner.isLegal_rotate hω) (MarkedInner.isLegal_translate c hω)
        (MarkedInner.rotate_W_nonempty hW) hE hWr hv
    cases hrot : ω.rotate with
    | mk E₁ W₁ v₁ c₁ =>
      cases hcl : ω.translate c with
      | mk E₂ W₂ v₂ c₂ =>
        have a1 : E₁ = E₂ := by
          have h1 : ω.rotate.E = E₁ := by rw [hrot]
          have h2 : (ω.translate c).E = E₂ := by rw [hcl]
          rw [← h1, ← h2]; exact hE
        have a2 : W₁ = W₂ := by
          have h1 : ω.rotate.W = W₁ := by rw [hrot]
          have h2 : (ω.translate c).W = W₂ := by rw [hcl]
          rw [← h1, ← h2]; exact hWr
        have a3 : v₁ = v₂ := by
          have h1 : ω.rotate.v = v₁ := by rw [hrot]
          have h2 : (ω.translate c).v = v₂ := by rw [hcl]
          rw [← h1, ← h2]; exact hv
        have a4 : c₁ = c₂ := by
          have h1 : ω.rotate.case = c₁ := by rw [hrot]
          have h2 : (ω.translate c).case = c₂ := by rw [hcl]
          rw [← h1, ← h2]; exact hcase
        rw [a1, a2, a3, a4]

/-- **The two composition maps coincide for a symmetric inner (`rs:class-size`).** -/
theorem composeMapsCoincide_of_symmetric {ω : MarkedInner} (hω : ω.IsLegal)
    (hs : ∃ c : ℤ × ℤ, ∀ y, y ∈ ω.rotate.E ↔ y - c ∈ ω.E) (C : Set Diagram) :
    ComposeMapsCoincide ω ω.rotate C := by
  obtain ⟨c, hc⟩ := rotate_eq_translate_of_symmetric hω hs
  intro A _
  exact ⟨c, by rw [hc, MarkedInner.compose_translate]⟩

end SkewRestorationBash
