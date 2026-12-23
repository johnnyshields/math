-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryLeftOrderZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryLeftOrderZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryLeftOrderZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordFlags

/-!
# The order-zero left record of an ordinary finer from the flags of `J`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:row-value`: with the
left coframe `cf` of `J`, `[u⁰] L_b = κ cf_{r + b}` on the mark rows `B₀ b ≤ v` and `0` on the private
rows, `κ = -1 / cf_{r+s}`.  This is the order-zero half of `leftRecord_private_of_flags`.

* `leftRecord_order_zero_val_of_flags`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

theorem leftRecord_order_zero_val_of_flags (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (s t v : ℤ) (hv : 0 ≤ v) (hsv : s ≤ v) (hvr : v < r) (hs0 : 0 < s)
    (X Y W : Finset ℤ) (hXlow : ∀ x ∈ X, 0 < x) (hXr : (r : ℤ) ∉ X)
    (hXhigh : ∀ x ∈ X, (r : ℤ) < x → ∃ w ∈ W, x = r + w) (hWX : ∀ w ∈ W, (r : ℤ) + w ∈ X)
    (hWdef : ∀ w, w ∈ W ↔ w = s ∨ (w ∈ X ∧ w ≤ v)) (hsX : s ∉ X)
    (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ X ∧ 0 < x ∧ x < r)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ Y ∧ 0 ≤ y ∧ y < r ∧ y ≠ t)
    (hYhigh : ∀ y ∈ Y, 0 ≤ y → y < r → y ≤ v → y ≠ t → (r : ℤ) + y ∈ Y)
    (h0 : (blockZero h B₀ C₀).det ≠ 0)
    (cf : ℤ → K) (hcf : ∀ y ∈ Y, y ≠ 0 → ∑ x ∈ X, cf x * h (x - y) = 0)
    (hcf0 : cf ((r : ℤ) + s) ≠ 0) (b : Fin k) :
    PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b) =
      if B₀ b ≤ v then (-1 / cf ((r : ℤ) + s)) * cf ((r : ℤ) + B₀ b) else 0 := by
  have hW0 : ∀ w ∈ W, 0 < w := fun w hw => by
    rcases (hWdef w).1 hw with rfl | ⟨hx, -⟩
    · exact hs0
    · exact hXlow w hx
  have hr0 : (0 : ℤ) < r := by omega
  have hsplit := sum_flag_split (K := K) X W r hXlow hXr hXhigh hWX hW0
  have hnat := sum_native_rows (K := K) X r hXlow B₀ hBi hB
  have hsW : s ∈ W := (hWdef s).2 (Or.inl rfl)
  refine leftRecord_order_zero_eq h hneg r s v hsv B₀ C₀ h0 cf (-1 / cf ((r : ℤ) + s)) W ?_ ?_ ?_ b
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
