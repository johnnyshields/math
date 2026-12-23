/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import CornerGluing.CornerTransport

/-!
# Rows, columns and span of a connected skew diagram

A connected skew diagram with `R` rows and `K` columns has span `R + K - 1`: its rows and
columns are intervals, the southwest corner is `(last row, first column)` and the northeast
corner is `(first row, last column)`, and the contents form the interval between their contents.
-/

namespace SkewRestorationBash

open CornerGluing

/-- An integer-valued coordinate that moves by at most one along an edge takes every
intermediate value on an edge-connected diagram. -/
private theorem coord_interval {D : Diagram} (hD : IsEdgeConnected D) (g : ℤ × ℤ → ℤ)
    (hg : ∀ a b, CellAdj a b → g b = g a ∨ g b = g a + 1 ∨ g a = g b + 1) :
    ∀ x ∈ D, ∀ y ∈ D, ∀ k ∈ Finset.Icc (g x) (g y), k ∈ D.image g := by
  intro x hx y hy
  have key : ∀ z, Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ CellAdj a b) x z →
      ∀ k, (g x ≤ k ∧ k ≤ g z) ∨ (g z ≤ k ∧ k ≤ g x) → k ∈ D.image g := by
    intro z hz
    induction hz with
    | refl =>
      intro k hk
      have : k = g x := by omega
      subst this
      exact Finset.mem_image_of_mem _ hx
    | @tail b c _ hstep ih =>
      intro k hk
      have hc : c ∈ D := hstep.2.1
      have := hg _ _ hstep.2.2
      by_cases hkc : k = g c
      · subst hkc; exact Finset.mem_image_of_mem _ hc
      · exact ih k (by omega)
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact key y (hD.2 x hx y hy) k (Or.inl hk)

private theorem card_image_of_interval {S : Finset ℤ} (hS : S.Nonempty)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ k ∈ Finset.Icc a b, k ∈ S) :
    (S.card : ℤ) = S.max' hS - S.min' hS + 1 := by
  have hs : S = Finset.Icc (S.min' hS) (S.max' hS) := by
    ext k
    constructor
    · intro hk
      exact Finset.mem_Icc.mpr ⟨S.min'_le k hk, S.le_max' k hk⟩
    · intro hk
      exact h _ (S.min'_mem hS) _ (S.max'_mem hS) k hk
  conv_lhs => rw [hs]
  rw [Int.card_Icc]
  have := S.min'_le _ (S.max'_mem hS)
  omega

/-- The extreme rows and columns of a connected skew diagram, its southwest corner
`(r1, c0)` and northeast corner `(r0, c1)`, the row and column counts and the extreme
contents. -/
theorem connected_skew_corners {D : Diagram} (hD : IsConnectedSkew D) :
    ∃ r0 r1 c0 c1 : ℤ, ((D.image Prod.fst).card : ℤ) = r1 - r0 + 1 ∧
      ((D.image Prod.snd).card : ℤ) = c1 - c0 + 1 ∧ (r1, c0) ∈ D ∧ (r0, c1) ∈ D ∧
      (∀ x ∈ D, r0 ≤ x.1 ∧ x.1 ≤ r1 ∧ c0 ≤ x.2 ∧ x.2 ≤ c1) ∧
      (span D : ℤ) = (c1 - r0) - (c0 - r1) + 1 := by
  obtain ⟨hs, hc⟩ := hD
  have hne : D.Nonempty := hc.1
  have hR : (D.image Prod.fst).Nonempty := hne.image _
  have hK : (D.image Prod.snd).Nonempty := hne.image _
  have hI1 : ∀ a ∈ D.image Prod.fst, ∀ b ∈ D.image Prod.fst, ∀ k ∈ Finset.Icc a b,
      k ∈ D.image Prod.fst := by
    intro a ha b hb k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact coord_interval hc Prod.fst (fun a b h => by
      rcases cellAdj_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) x hx y hy k hk
  have hI2 : ∀ a ∈ D.image Prod.snd, ∀ b ∈ D.image Prod.snd, ∀ k ∈ Finset.Icc a b,
      k ∈ D.image Prod.snd := by
    intro a ha b hb k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact coord_interval hc Prod.snd (fun a b h => by
      rcases cellAdj_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) x hx y hy k hk
  set r0 := (D.image Prod.fst).min' hR
  set r1 := (D.image Prod.fst).max' hR
  set c0 := (D.image Prod.snd).min' hK
  set c1 := (D.image Prod.snd).max' hK
  have b1 : ∀ x ∈ D, x.1 ≤ r1 := fun x hx =>
    (D.image Prod.fst).le_max' _ (Finset.mem_image_of_mem _ hx)
  have b0 : ∀ x ∈ D, r0 ≤ x.1 := fun x hx =>
    (D.image Prod.fst).min'_le _ (Finset.mem_image_of_mem _ hx)
  have d1 : ∀ x ∈ D, x.2 ≤ c1 := fun x hx =>
    (D.image Prod.snd).le_max' _ (Finset.mem_image_of_mem _ hx)
  have d0 : ∀ x ∈ D, c0 ≤ x.2 := fun x hx =>
    (D.image Prod.snd).min'_le _ (Finset.mem_image_of_mem _ hx)
  obtain ⟨⟨p, q⟩, hpq, hp⟩ := Finset.mem_image.mp ((D.image Prod.fst).max'_mem hR)
  obtain ⟨⟨p', q'⟩, hpq', hq'⟩ := Finset.mem_image.mp ((D.image Prod.snd).min'_mem hK)
  have hsw : (r1, c0) ∈ D := by
    have h1 := b1 _ hpq'
    have h2 := d0 _ hpq
    have hp1 : p = r1 := hp
    have hq1 : q' = c0 := hq'
    simp only at h1 h2
    have := hs.mem (a := p') (b := q') (c := p) (d := q) hpq' hpq (by omega) (by omega)
      (by omega) (le_refl p) (le_refl q') (by omega)
    rw [hp1, hq1] at this
    exact this
  obtain ⟨⟨u, v⟩, huv, hu⟩ := Finset.mem_image.mp ((D.image Prod.fst).min'_mem hR)
  obtain ⟨⟨u', v'⟩, huv', hv'⟩ := Finset.mem_image.mp ((D.image Prod.snd).max'_mem hK)
  have hne' : (r0, c1) ∈ D := by
    have h1 := b0 _ huv'
    have h2 := d1 _ huv
    have hu1 : u = r0 := hu
    have hv1 : v' = c1 := hv'
    simp only at h1 h2
    have := hs.mem (a := u) (b := v) (c := u') (d := v') huv huv' (by omega) (by omega)
      (le_refl u) (by omega) (by omega) (le_refl v')
    rw [hu1, hv1] at this
    exact this
  have hCont : ∀ a ∈ contents D, ∀ b ∈ contents D, ∀ k ∈ Finset.Icc a b, k ∈ contents D := by
    intro a ha b hb k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact contents_interval_of_edgeConnected hc x hx y hy k hk
  have hCne : (contents D).Nonempty := hne.image _
  have hmin : (contents D).min' hCne = c0 - r1 := by
    apply le_antisymm
    · exact (contents D).min'_le _ (content_mem_contents hsw)
    · apply Finset.le_min'
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have := b1 x hx
      have := d0 x hx
      simp only [content]
      omega
  have hmax : (contents D).max' hCne = c1 - r0 := by
    apply le_antisymm
    · apply Finset.max'_le
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have := b0 x hx
      have := d1 x hx
      simp only [content]
      omega
    · exact (contents D).le_max' _ (content_mem_contents hne')
  have hspan : (span D : ℤ) = (contents D).max' hCne - (contents D).min' hCne + 1 :=
    card_image_of_interval hCne hCont
  refine ⟨r0, r1, c0, c1, ?_, ?_, hsw, hne', fun x hx => ⟨b0 x hx, b1 x hx, d0 x hx, d1 x hx⟩, ?_⟩
  · exact card_image_of_interval hR hI1
  · exact card_image_of_interval hK hI2
  · rw [hspan, hmin, hmax]

/-- A connected skew diagram has `R + K = span + 1`. -/
theorem rows_add_cols_eq_span_add_one {D : Diagram} (hD : IsConnectedSkew D) :
    ((D.image Prod.fst).card : ℤ) + (D.image Prod.snd).card = (span D : ℤ) + 1 := by
  obtain ⟨r0, r1, c0, c1, h1, h2, -, -, -, h3⟩ := connected_skew_corners hD
  omega

end SkewRestorationBash
