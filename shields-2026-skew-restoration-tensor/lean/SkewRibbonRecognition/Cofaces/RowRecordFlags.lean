-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/RowRecordFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/RowRecordFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/RowRecordFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordCoframe

/-!
# The row record at the private rows, from the flags of `J`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:ordinary-flags`) and appendix
"Cofaces, two-copy identities, and native residues" (`app:cofaces`, `ph:coface-data`): the
hypotheses of `leftRecord_private_eq_coframe` are read off the row and column flags `X`, `Y` of a
connected `J` of an ordinary finer of period `r`, width `v`, contact row `s` and contact column `t`.

The row flag is `X = B₀ ⊔ (r + W)` with `B₀ = X ∩ (0, r)` the native rows and `W = (X ∩ (0, v]) ∪ {s}`
the mark rows together with the contact; the left coframe `cf` of `J` is a vector on `X` with
`∑_{x ∈ X} cf_x h_{x - y} = 0` at every column `y ∈ Y`, `y ≠ 0`.  Given the nonvanishing of the
coframe coordinate `cf_{r + s}` and the equal numbers of private rows and columns, the first-order
left record at a private row is `-cf_{b} / cf_{r + s}`: `leftRecord_private_of_flags`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- The sum over the row flag splits into the native rows and the shifted mark rows. -/
theorem sum_flag_split (X W : Finset ℤ) (r : ℤ) (hXlow : ∀ x ∈ X, 0 < x) (hXr : r ∉ X)
    (hXhigh : ∀ x ∈ X, r < x → ∃ w ∈ W, x = r + w) (hWX : ∀ w ∈ W, r + w ∈ X)
    (hW0 : ∀ w ∈ W, 0 < w) (F : ℤ → K) :
    ∑ x ∈ X, F x = ∑ x ∈ X.filter (fun x => x < r), F x + ∑ w ∈ W, F (r + w) := by
  have hsplit : ∑ x ∈ X, F x = ∑ x ∈ X.filter (fun x => x < r), F x +
      ∑ x ∈ X.filter (fun x => ¬ x < r), F x := (Finset.sum_filter_add_sum_filter_not X _ F).symm
  rw [hsplit]
  congr 1
  have himg : X.filter (fun x => ¬ x < r) = W.image (fun w => r + w) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, not_lt]
    constructor
    · rintro ⟨hx, hrx⟩
      rcases eq_or_lt_of_le hrx with h | h
      · exact absurd (h ▸ hx) hXr
      · obtain ⟨w, hw, rfl⟩ := hXhigh x hx h
        exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hWX w hw, by linarith [hW0 w hw]⟩
  rw [himg, Finset.sum_image (fun a _ b _ h => by simpa using h)]

/-- The native rows, enumerated by `B₀`, sum as the rows of `X` below `r`. -/
theorem sum_native_rows (X : Finset ℤ) (r : ℤ) (hXlow : ∀ x ∈ X, 0 < x) (B₀ : Fin k → ℤ)
    (hBi : Function.Injective B₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ X ∧ 0 < x ∧ x < r) (F : ℤ → K) :
    ∑ x ∈ X.filter (fun x => x < r), F x = ∑ b, F (B₀ b) := by
  have : X.filter (fun x => x < r) = Finset.univ.image B₀ := by
    ext x
    rw [hB]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hr⟩; exact ⟨hx, hXlow x hx, hr⟩
    · rintro ⟨hx, -, hr⟩; exact ⟨hx, hr⟩
  rw [this, Finset.sum_image (fun a _ b _ hab => hBi hab)]

/-- **The first-order left record at a private row, from the flags of `J`.**  With `cf` the left
coframe of the proper Jacobi–Trudi matrix of `J` on the row flag `X`, `cf_{r + s} ≠ 0`, the
coefficient `[u¹] L_b` is `-cf_{B₀ b} / cf_{r + s}` at every private native row `v < B₀ b`. -/
theorem leftRecord_private_of_flags (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (s t v : ℤ) (hv : 0 ≤ v) (hsv : s ≤ v) (hvr : v < r) (hs0 : 0 < s)
    (X Y W : Finset ℤ) (hXlow : ∀ x ∈ X, 0 < x) (hXr : (r : ℤ) ∉ X)
    (hXhigh : ∀ x ∈ X, (r : ℤ) < x → ∃ w ∈ W, x = r + w) (hWX : ∀ w ∈ W, (r : ℤ) + w ∈ X)
    (hWdef : ∀ w, w ∈ W ↔ w = s ∨ (w ∈ X ∧ w ≤ v)) (hsX : s ∉ X)
    (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ X ∧ 0 < x ∧ x < r)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ Y ∧ 0 ≤ y ∧ y < r ∧ y ≠ t)
    (hYhigh : ∀ y ∈ Y, 0 ≤ y → y < r → y ≤ v → y ≠ t → (r : ℤ) + y ∈ Y)
    (h0 : (blockZero h B₀ C₀).det ≠ 0)
    (hcard : Fintype.card {b : Fin k // v < B₀ b} = Fintype.card {c : Fin k // v < C₀ c})
    (cf : ℤ → K) (hcf : ∀ y ∈ Y, y ≠ 0 → ∑ x ∈ X, cf x * h (x - y) = 0)
    (hcf0 : cf ((r : ℤ) + s) ≠ 0) (b : Fin k) (hb : v < B₀ b) :
    PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) = -cf (B₀ b) / cf ((r : ℤ) + s) := by
  have hW0 : ∀ w ∈ W, 0 < w := fun w hw => by
    rcases (hWdef w).1 hw with rfl | ⟨hx, -⟩
    · exact hs0
    · exact hXlow w hx
  have hr0 : (0 : ℤ) < r := by omega
  have hsplit := sum_flag_split (K := K) X W r hXlow hXr hXhigh hWX hW0
  have hnat := sum_native_rows (K := K) X r hXlow B₀ hBi hB
  have hsW : s ∈ W := (hWdef s).2 (Or.inl rfl)
  refine (leftRecord_private_eq_coframe h hneg r s v hv hsv B₀ C₀ h0 hcard cf
    (-1 / cf ((r : ℤ) + s)) W ?_ ?_ ?_ ?_ b hb).trans (by ring)
  · intro f
    rw [← Finset.add_sum_erase W f hsW, ← Finset.sum_filter, ← Finset.sum_image
      (fun a _ b _ hab => hBi hab)]
    congr 2
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxs, hxW⟩
      rcases (hWdef x).1 hxW with rfl | ⟨hx, hxv⟩
      · exact absurd rfl hxs
      · obtain ⟨b', hb'⟩ := Finset.mem_image.1 ((hB x).2 ⟨hx, hXlow x hx, by omega⟩)
        have hb'' := hb'.2
        exact ⟨b', by rw [hb'']; exact hxv, hb''⟩
    · rintro ⟨b', hb', rfl⟩
      obtain ⟨hx, hx0, -⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b'))
      exact ⟨fun h' => hsX (h' ▸ hx), (hWdef _).2 (Or.inr ⟨hx, hb'⟩)⟩
  · intro c hc
    have hcy := (hC (C₀ c)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    have := hcf (C₀ c) hcy.1 hc
    rw [hsplit, hnat] at this
    exact this
  · intro c hc
    have hcy := (hC (C₀ c)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    obtain ⟨hyY, hy0, hyr, hyt⟩ := hcy
    have hY' := hYhigh _ hyY hy0 hyr hc hyt
    have := hcf _ hY' (by omega)
    rw [hsplit, hnat] at this
    have hz : ∑ b, cf (B₀ b) * h (B₀ b - ((r : ℤ) + C₀ c)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      obtain ⟨-, -, hbr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      rw [hneg _ (by omega), mul_zero]
    rw [hz, zero_add] at this
    rw [← this]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 2; ring
  · field_simp

end SkewRibbonRecognition.Comparison

