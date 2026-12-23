-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseALeftRecordDefect.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseALeftRecordDefect.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseALeftRecordDefect.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBLeftRecordDefect
import SkewRibbonRecognition.Completion.JColumnDefect

/-!
# The order-one left record of `J` with a column-`0` defect

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:P-borders`.
`leftRecord_order_one_of_flags` assumes `t = 0`, so that the column `0` is not native.  Here the
coframe relation is allowed to fail at the column `0` by a constant `D`
(`hcf : ∑_x cf_x h(x-y) = [y = 0] D` on the columns of `J`); the order-one record is then
`-cf_b / cf_{r+s}` minus `(-1/cf_{r+s}) ∑_c [C_c = 0] D (D⁻¹)_{c b}`.  With `D` from
`J_column_zero_defect` this is the record of `J`'s own chart at the shifted point.

* `leftRecord_order_one_of_flags_defect`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- **The first-order left record at every native row (`t = 0`), from the flags of `J`.**  With `cf` the left
coframe of the proper Jacobi–Trudi matrix of `J` on the row flag `X`, `cf_{r + s} ≠ 0`, the
coefficient `[u¹] L_b` is `-cf_{B₀ b} / cf_{r + s}` at every private native row `v < B₀ b`. -/
theorem leftRecord_order_one_of_flags_defect (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (s t v : ℤ) (D : K) (hv : 0 ≤ v) (hsv : s ≤ v) (hvr : v < r) (hs0 : 0 < s)
    (X Y W : Finset ℤ) (hXlow : ∀ x ∈ X, 0 < x) (hXr : (r : ℤ) ∉ X)
    (hXhigh : ∀ x ∈ X, (r : ℤ) < x → ∃ w ∈ W, x = r + w) (hWX : ∀ w ∈ W, (r : ℤ) + w ∈ X)
    (hWdef : ∀ w, w ∈ W ↔ w = s ∨ (w ∈ X ∧ w ≤ v)) (hsX : s ∉ X)
    (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ X ∧ 0 < x ∧ x < r)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ Y ∧ 0 ≤ y ∧ y < r ∧ y ≠ t)
    (hYhigh : ∀ y ∈ Y, 0 ≤ y → y < r → y ≤ v → y ≠ t → (r : ℤ) + y ∈ Y)
    (h0 : (blockZero h B₀ C₀).det ≠ 0)
    (cf : ℤ → K) (hcf : ∀ y ∈ Y, ∑ x ∈ X, cf x * h (x - y) = if y = 0 then D else 0)
    (hcf0 : cf ((r : ℤ) + s) ≠ 0) (b : Fin k) :
    PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) =
      -cf (B₀ b) / cf ((r : ℤ) + s) - (-1 / cf ((r : ℤ) + s)) *
        ∑ c, (if C₀ c = 0 then D else 0) * (blockZero h B₀ C₀)⁻¹ c b := by
  have hW0 : ∀ w ∈ W, 0 < w := fun w hw => by
    rcases (hWdef w).1 hw with rfl | ⟨hx, -⟩
    · exact hs0
    · exact hXlow w hx
  have hr0 : (0 : ℤ) < r := by omega
  have hsplit := sum_flag_split (K := K) X W r hXlow hXr hXhigh hWX hW0
  have hnat := sum_native_rows (K := K) X r hXlow B₀ hBi hB
  have hsW : s ∈ W := (hWdef s).2 (Or.inl rfl)
  refine (leftRecord_order_one_defect h hneg r s v hv hsv B₀ C₀ h0 cf
    (-1 / cf ((r : ℤ) + s)) W ?_ (fun c => if C₀ c = 0 then D else 0) ?_ ?_ ?_ b).trans (by ring)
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
  · intro c
    have hcy := (hC (C₀ c)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    have := hcf (C₀ c) hcy.1
    rw [hsplit, hnat] at this
    exact this
  · intro c hc
    have hcy := (hC (C₀ c)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    obtain ⟨hyY, hy0, hyr, hyt⟩ := hcy
    have hY' := hYhigh _ hyY hy0 hyr hc hyt
    have := hcf _ hY'
    rw [if_neg (by omega)] at this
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
