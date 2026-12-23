-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ThetaOneFlagsG.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ThetaOneFlagsG.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ThetaOneFlagsG.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ThetaOneFlags

/-!
# The flag lemmas of the first response, with the row `r` allowed

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:ordinary-flags`:
the lemmas of `RowRecordFlags` and `ThetaOneFlags` with the contact row `s` allowed to be `0` and
the row `r` allowed to be a row of `J`.  At an empty finer `s = 0`, `W = {0}` and the top row
`N_J = r + s = r` is a row; the row flag is still `X = B₀ ⊔ (r + W)`.

* `sum_flag_splitG`, `leftRecord_private_of_flagsG`, `leftRecord_order_zero_of_flagsG`,
  `thetaOne_of_flagsG`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- The sum over the row flag splits into the native rows and the shifted mark rows. -/
theorem sum_flag_splitG (X W : Finset ℤ) (r : ℤ) (hXlow : ∀ x ∈ X, 0 < x)
    (hXhigh : ∀ x ∈ X, r ≤ x → ∃ w ∈ W, x = r + w) (hWX : ∀ w ∈ W, r + w ∈ X)
    (hW0 : ∀ w ∈ W, 0 ≤ w) (F : ℤ → K) :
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
      obtain ⟨w, hw, rfl⟩ := hXhigh x hx hrx
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hWX w hw, by linarith [hW0 w hw]⟩
  rw [himg, Finset.sum_image (fun a _ b _ h => by simpa using h)]

/-- **The first-order left record at a private row, from the flags of `J`.**  With `cf` the left
coframe of the proper Jacobi–Trudi matrix of `J` on the row flag `X`, `cf_{r + s} ≠ 0`, the
coefficient `[u¹] L_b` is `-cf_{B₀ b} / cf_{r + s}` at every private native row `v < B₀ b`. -/
theorem leftRecord_private_of_flagsG (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (s t v : ℤ) (hv : 0 ≤ v) (hsv : s ≤ v) (hvr : v < r) (hs0 : 0 ≤ s)
    (X Y W : Finset ℤ) (hXlow : ∀ x ∈ X, 0 < x)
    (hXhigh : ∀ x ∈ X, (r : ℤ) ≤ x → ∃ w ∈ W, x = r + w) (hWX : ∀ w ∈ W, (r : ℤ) + w ∈ X)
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
  have hW0 : ∀ w ∈ W, 0 ≤ w := fun w hw => by
    rcases (hWdef w).1 hw with rfl | ⟨hx, -⟩
    · exact hs0
    · exact (hXlow w hx).le
  have hr0 : (0 : ℤ) < r := by omega
  have hsplit := sum_flag_splitG (K := K) X W r hXlow hXhigh hWX hW0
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

/-- **The order-zero left record from the flags of `J`**: `-cf_{r+b} / cf_{r+s}` on the mark rows
and `0` on the private rows. -/
theorem leftRecord_order_zero_of_flagsG (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (s t v : ℤ) (hsv : s ≤ v) (hvr : v < r) (hs0 : 0 ≤ s)
    (X Y W : Finset ℤ) (hXlow : ∀ x ∈ X, 0 < x)
    (hXhigh : ∀ x ∈ X, (r : ℤ) ≤ x → ∃ w ∈ W, x = r + w) (hWX : ∀ w ∈ W, (r : ℤ) + w ∈ X)
    (hWdef : ∀ w, w ∈ W ↔ w = s ∨ (w ∈ X ∧ w ≤ v)) (hsX : s ∉ X)
    (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ X ∧ 0 < x ∧ x < r)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ Y ∧ 0 ≤ y ∧ y < r ∧ y ≠ t)
    (hYhigh : ∀ y ∈ Y, 0 ≤ y → y < r → y ≤ v → y ≠ t → (r : ℤ) + y ∈ Y)
    (h0 : (blockZero h B₀ C₀).det ≠ 0)
    (cf : ℤ → K) (hcf : ∀ y ∈ Y, y ≠ 0 → ∑ x ∈ X, cf x * h (x - y) = 0)
    (hcf0 : cf ((r : ℤ) + s) ≠ 0) (b : Fin k) :
    PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b) =
      if B₀ b ≤ v then -cf ((r : ℤ) + B₀ b) / cf ((r : ℤ) + s) else 0 := by
  have hW0 : ∀ w ∈ W, 0 ≤ w := fun w hw => by
    rcases (hWdef w).1 hw with rfl | ⟨hx, -⟩
    · exact hs0
    · exact (hXlow w hx).le
  have hsplit := sum_flag_splitG (K := K) X W r hXlow hXhigh hWX hW0
  have hnat := sum_native_rows (K := K) X r hXlow B₀ hBi hB
  have hsum := sum_W_split (K := K) v s X W hXlow hWdef hsX B₀ hBi r hB (by exact_mod_cast hvr)
  have key := leftRecord_order_zero_eq h hneg r s v hsv B₀ C₀ h0 cf (-1 / cf ((r : ℤ) + s)) W
    hsum ?_ (by field_simp : (-1 / cf ((r : ℤ) + s)) * cf ((r : ℤ) + s) = -1) b
  · rw [key]
    split_ifs
    · ring
    · rfl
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

/-- **The first-order residual `Θ_d` from the flags of `J`**: for `d > v`,
`[u¹] Θ_d = (∑_{x ∈ X} cf_x h_{x-d}) / cf_{r+s}`. -/
theorem thetaOne_of_flagsG (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (s t v : ℤ) (hv : 0 ≤ v) (hsv : s ≤ v) (hvr : v < r) (hs0 : 0 ≤ s)
    (X Y W : Finset ℤ) (hXlow : ∀ x ∈ X, 0 < x)
    (hXhigh : ∀ x ∈ X, (r : ℤ) ≤ x → ∃ w ∈ W, x = r + w) (hWX : ∀ w ∈ W, (r : ℤ) + w ∈ X)
    (hWdef : ∀ w, w ∈ W ↔ w = s ∨ (w ∈ X ∧ w ≤ v)) (hsX : s ∉ X)
    (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ X ∧ 0 < x ∧ x < r)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ Y ∧ 0 ≤ y ∧ y < r ∧ y ≠ t)
    (hYhigh : ∀ y ∈ Y, 0 ≤ y → y < r → y ≤ v → y ≠ t → (r : ℤ) + y ∈ Y)
    (h0 : (blockZero h B₀ C₀).det ≠ 0)
    (hcard : Fintype.card {b : Fin k // v < B₀ b} = Fintype.card {c : Fin k // v < C₀ c})
    (cf : ℤ → K) (hcf : ∀ y ∈ Y, y ≠ 0 → ∑ x ∈ X, cf x * h (x - y) = 0)
    (hcf0 : cf ((r : ℤ) + s) ≠ 0) (d : ℤ) (hd : v < d) :
    PowerSeries.coeff 1 (thetaSeries h r s B₀ C₀ d) =
      (∑ x ∈ X, cf x * h (x - d)) / cf ((r : ℤ) + s) := by
  have hW0 : ∀ w ∈ W, 0 ≤ w := fun w hw => by
    rcases (hWdef w).1 hw with rfl | ⟨hx, -⟩
    · exact hs0
    · exact (hXlow w hx).le
  have hsplit := sum_flag_splitG (K := K) X W r hXlow hXhigh hWX hW0
  have hnat := sum_native_rows (K := K) X r hXlow B₀ hBi hB
  have hsum := sum_W_split (K := K) v s X W hXlow hWdef hsX B₀ hBi r hB (by exact_mod_cast hvr)
  have hL0 := leftRecord_order_zero_of_flagsG h hneg r s t v hsv hvr hs0 X Y W hXlow hXhigh
    hWX hWdef hsX B₀ C₀ hBi hB hC hYhigh h0 cf hcf hcf0
  have hL1 := leftRecord_private_of_flagsG h hneg r s t v hv hsv hvr hs0 X Y W hXlow hXhigh
    hWX hWdef hsX B₀ C₀ hBi hB hC hYhigh h0 hcard cf hcf hcf0
  set c := cf ((r : ℤ) + s) with hcdef
  have hterm : ∀ β : Fin k,
      PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ β) * h (B₀ β - d) +
        PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ β) * h ((r : ℤ) + (B₀ β - d)) =
      -(cf (B₀ β) * h (B₀ β - d) +
        (if B₀ β ≤ v then cf ((r : ℤ) + B₀ β) * h ((r : ℤ) + B₀ β - d) else 0)) / c := by
    intro β
    rw [hL0 β]
    by_cases hb : B₀ β ≤ v
    · rw [if_pos hb, if_pos hb, hneg (B₀ β - d) (by omega)]
      rw [show (r : ℤ) + (B₀ β - d) = (r : ℤ) + B₀ β - d by ring]
      ring
    · rw [if_neg hb, if_neg hb, hL1 β (by omega)]
      ring
  rw [coeff_one_thetaSeries, Finset.sum_congr rfl fun β _ => hterm β, hsplit, hnat, hsum]
  simp only [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have hcne : c ≠ 0 := hcf0
  rw [show (r : ℤ) + (s - d) = (r : ℤ) + s - d by ring]
  field_simp
  ring


end SkewRibbonRecognition.Comparison
