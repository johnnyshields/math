-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CofactorLeftRecord.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CofactorLeftRecord.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CofactorLeftRecord.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolve
import SkewRibbonRecognition.Cofaces.RowRecordCoframe
import SkewRibbonRecognition.Cofaces.RowRecordCofaceF

/-!
# The order-zero left record is a ratio of mark cofactors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`): for the contact column `t = 0`, the complete
mark solve reads `L_w(0) = -A_{w,0}(W) / A_{s,0}(W)` at a mark row `w`.

* `sum_keyedAdj_col`: the cofactor expansion along the column `0` against another column of the
  same profile vanishes.
* `leftRecord_zero_cofactor`: for a mark `W` whose rows are `{s}` and the rows of `J` at most `v`,
  and whose columns are `0` and the columns of `J` at most `v`, the constant coefficient of the left
  record at a native row `b` is `-A_{b,0}(W) / A_{s,0}(W)` for `b ≤ v` and `0` above.  It follows
  from `leftRecord_order_zero_eq` with the coframe `cf_{r+x} = A_{x,0}(W)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

/-- **Cofactor expansion along the column `0`** against any other column `y` of the profile. -/
theorem sum_keyedAdj_col {n : ℕ} (P : Profile n) {y : ℤ} (hy : ∃ j, P.zeta j = y) (hy0 : y ≠ 0)
    (h0 : ∃ j, P.zeta j = 0) :
    ∑ i, algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi i) 0) * hF (P.xi i - y) = 0 := by
  classical
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨j0, hj0⟩ := h0
  have hne : j0 ≠ j := fun h => hy0 (by rw [← h, hj0])
  have hsum : ∀ i, algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi i) 0) =
      adjugate (jtF P.xi P.zeta) j0 i := fun i =>
    algebraMap_keyedAdj P i j0 rfl hj0
  simp_rw [hsum]
  have := congrFun (congrFun (Matrix.adjugate_mul (jtF P.xi P.zeta)) j0) j
  rw [Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero] at this
  rw [← this, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [jtF, SkewGluing.jtMatrix, hF]

/-- **The order-zero left record at a mark row** (contact column `t = 0`). -/
theorem leftRecord_zero_cofactor {nW k : ℕ} (PW : Profile nW) (r : ℕ) (s v : ℤ) (hsv : s ≤ v)
    (hvr : v < r) (X Y : Finset ℤ) (hXpos : ∀ x ∈ X, 0 < x) (hsX : s ∉ X)
    (hXW : ∀ y, (∃ i, PW.xi i = y) ↔ y = s ∨ (y ∈ X ∧ y ≤ v))
    (hYW : ∀ y, (∃ j, PW.zeta j = y) ↔ y = 0 ∨ (y ∈ Y ∧ y ≤ v ∧ y ≠ 0))
    (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ X ∧ 0 < x ∧ x < r)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ Y ∧ 0 ≤ y ∧ y < r ∧ y ≠ 0)
    (h0 : (blockZero hF B₀ C₀).det ≠ 0) (hA : keyedAdj PW s 0 ≠ 0) (b : Fin k) :
    PowerSeries.coeff 0 (leftRecord hF r s B₀ C₀ b) =
      if B₀ b ≤ v then
        -algebraMap Lambda (FractionRing Lambda) (keyedAdj PW (B₀ b) 0) /
          algebraMap Lambda (FractionRing Lambda) (keyedAdj PW s 0)
      else 0 := by
  classical
  have hA' : algebraMap Lambda (FractionRing Lambda) (keyedAdj PW s 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr hA
  set W : Finset ℤ := Finset.univ.image PW.xi with hW
  have hWmem : ∀ w, w ∈ W ↔ w = s ∨ (w ∈ X ∧ w ≤ v) := fun w => by
    rw [hW, Finset.mem_image]
    simpa using hXW w
  have hsW : s ∈ W := (hWmem s).2 (Or.inl rfl)
  have hsumW : ∀ F : ℤ → FractionRing Lambda, ∑ w ∈ W, F w = ∑ i, F (PW.xi i) := fun F =>
    Finset.sum_image fun a _ b _ hab => PW.xi_strictAnti.injective hab
  have hsum : ∀ f : ℤ → FractionRing Lambda,
      ∑ w ∈ W, f w = f s + ∑ b, if B₀ b ≤ v then f (B₀ b) else 0 := by
    intro f
    rw [← Finset.add_sum_erase W f hsW, ← Finset.sum_filter,
      ← Finset.sum_image (f := f) (fun a _ b _ hab => hBi hab)]
    congr 2
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxs, hxW⟩
      rcases (hWmem x).1 hxW with rfl | ⟨hx, hxv⟩
      · exact absurd rfl hxs
      · obtain ⟨b', hb'⟩ := Finset.mem_image.1 ((hB x).2 ⟨hx, hXpos x hx, by omega⟩)
        have hb'' := hb'.2
        exact ⟨b', by rw [hb'']; exact hxv, hb''⟩
    · rintro ⟨b', hb', rfl⟩
      obtain ⟨hx, hx0, -⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b'))
      exact ⟨fun h' => hsX (h' ▸ hx), (hWmem _).2 (Or.inr ⟨hx, hb'⟩)⟩
  have hmark : ∀ c, C₀ c ≤ v →
      ∑ w ∈ W, algebraMap Lambda (FractionRing Lambda)
        (keyedAdj PW (((r : ℤ) + w) - r) 0) * hF (w - C₀ c) = 0 := by
    intro c hc
    obtain ⟨hcY, hc0, hcr, hcne⟩ := (hC (C₀ c)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    rw [hsumW]
    simp only [add_sub_cancel_left]
    exact sum_keyedAdj_col PW ((hYW _).2 (Or.inr ⟨hcY, hc, hcne⟩)) hcne ((hYW 0).2 (Or.inl rfl))
  have key := leftRecord_order_zero_eq hF (fun n hn => by simp [hF, hh, hn]) r s v hsv B₀ C₀ h0
    (fun z => algebraMap Lambda (FractionRing Lambda) (keyedAdj PW (z - r) 0))
    (-1 / algebraMap Lambda (FractionRing Lambda) (keyedAdj PW s 0)) W hsum hmark
    (by simp only [add_sub_cancel_left]; field_simp) b
  rw [key]
  split_ifs
  · simp only [add_sub_cancel_left]; ring
  · rfl

end SkewRibbonRecognition
