-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplOrderOne.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplOrderOne.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplOrderOne.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordGen
import SkewRibbonRecognition.Cofaces.RowRecordFlags

/-!
# The order-one left record at every native row when `t = 0`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:P-borders`: for an
ordinary finer with `t = 0` the column `0` is not native, so the coframe relation holds at every
native column and the order-one left record equals `-cf_b / cf_{r+s}` at **every** native row, not
only at the private rows (`leftRecord_order_one_ordinary_gen`).  The private-row proofs are
`leftRecord_private_eq_coframe`, `leftRecord_private_of_flags` and
`leftRecord_private_ordinary_gen`; here the correction term `L_1 - κ cf` is the zero vector
because it has no `0`-column component.  Checked numerically first by
`scripts/check_order_one_native.py`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- **The order-one left record is `κ` times the left coframe at every native row, when the
column `0` is not native** (`t = 0`). -/
theorem leftRecord_order_one_eq_coframe (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (s v : ℤ) (hv : 0 ≤ v) (hsv : s ≤ v) (B₀ C₀ : Fin k → ℤ)
    (h0 : (blockZero h B₀ C₀).det ≠ 0)
    (hC0 : ∀ c, C₀ c ≠ 0)
    (cf : ℤ → K) (κ : K) (W : Finset ℤ)
    (hsum : ∀ f : ℤ → K, ∑ w ∈ W, f w = f s + ∑ b, if B₀ b ≤ v then f (B₀ b) else 0)
    (hcol : ∀ c, C₀ c ≠ 0 →
      ∑ b, cf (B₀ b) * h (B₀ b - C₀ c) + ∑ w ∈ W, cf ((r : ℤ) + w) * h ((r : ℤ) + w - C₀ c) = 0)
    (hmark : ∀ c, C₀ c ≤ v → ∑ w ∈ W, cf ((r : ℤ) + w) * h (w - C₀ c) = 0)
    (hκ : κ * cf ((r : ℤ) + s) = -1) (b : Fin k) :
    PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) = κ * cf (B₀ b) := by
  have hu : IsUnit (blockZero h B₀ C₀).det := isUnit_iff_ne_zero.mpr h0
  have hL0 := leftRecord_order_zero_eq h hneg r s v hsv B₀ C₀ h0 cf κ W hsum hmark hκ
  set D := blockZero h B₀ C₀ with hDdef
  set e : Fin k → K := fun b => PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) - κ * cf (B₀ b)
    with hedef
  set z : Fin k → K := fun c => ∑ b, e b * D b c with hzdef
  have hz : ∀ c, C₀ c ≠ 0 → z c = 0 := by
    intro c hc
    have o1 := leftRecord_order_one h r s B₀ C₀ hu c
    have h1 := hcol c hc
    rw [hsum (fun w => cf ((r : ℤ) + w) * h ((r : ℤ) + w - C₀ c))] at h1
    beta_reduce at h1
    simp only [hL0, Finset.sum_add_distrib] at o1
    have e1 : ∑ b, (if B₀ b ≤ v then κ * cf ((r : ℤ) + B₀ b) else 0) * h ((r : ℤ) + B₀ b - C₀ c)
        = κ * ∑ b, (if B₀ b ≤ v then cf ((r : ℤ) + B₀ b) * h ((r : ℤ) + B₀ b - C₀ c) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    have e2 : z c = ∑ b, PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) * h (B₀ b - C₀ c) -
        κ * ∑ b, cf (B₀ b) * h (B₀ b - C₀ c) := by
      simp only [hzdef, hedef, hDdef, blockZero, of_apply, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    rw [e2]
    have o1' : ∑ b, PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) * h (B₀ b - C₀ c) +
        κ * ∑ b, (if B₀ b ≤ v then cf ((r : ℤ) + B₀ b) * h ((r : ℤ) + B₀ b - C₀ c) else 0) =
        h ((r : ℤ) + s - C₀ c) := by rw [← e1]; exact o1
    have hsub : ∑ b, cf (B₀ b) * h (B₀ b - C₀ c) =
        -(cf ((r : ℤ) + s) * h ((r : ℤ) + s - C₀ c) +
          ∑ b, (if B₀ b ≤ v then cf ((r : ℤ) + B₀ b) * h ((r : ℤ) + B₀ b - C₀ c) else 0)) := by
      linear_combination h1
    rw [hsub]
    linear_combination o1' + (h ((r : ℤ) + s - C₀ c)) * hκ
  have hinv : e = Matrix.vecMul z D⁻¹ := by
    have : Matrix.vecMul e D = z := funext fun c => by simp [Matrix.vecMul, dotProduct, hzdef]
    rw [← this, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  have heb : e b = 0 := by
    rw [hinv]
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hz c (hC0 c), zero_mul]
  have := heb
  simp only [hedef] at this
  linear_combination this


/-- **The first-order left record at every native row (`t = 0`), from the flags of `J`.**  With `cf` the left
coframe of the proper Jacobi–Trudi matrix of `J` on the row flag `X`, `cf_{r + s} ≠ 0`, the
coefficient `[u¹] L_b` is `-cf_{B₀ b} / cf_{r + s}` at every private native row `v < B₀ b`. -/
theorem leftRecord_order_one_of_flags (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (s t v : ℤ) (ht : t = 0) (hv : 0 ≤ v) (hsv : s ≤ v) (hvr : v < r) (hs0 : 0 < s)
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
    PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) = -cf (B₀ b) / cf ((r : ℤ) + s) := by
  have hW0 : ∀ w ∈ W, 0 < w := fun w hw => by
    rcases (hWdef w).1 hw with rfl | ⟨hx, -⟩
    · exact hs0
    · exact hXlow w hx
  have hr0 : (0 : ℤ) < r := by omega
  have hsplit := sum_flag_split (K := K) X W r hXlow hXr hXhigh hWX hW0
  have hnat := sum_native_rows (K := K) X r hXlow B₀ hBi hB
  have hsW : s ∈ W := (hWdef s).2 (Or.inl rfl)
  refine (leftRecord_order_one_eq_coframe h hneg r s v hv hsv B₀ C₀ h0 ?_ cf
    (-1 / cf ((r : ℤ) + s)) W ?_ ?_ ?_ ?_ b).trans (by ring)
  · intro c hc0
    have hcy := (hC (C₀ c)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    exact hcy.2.2.2 (hc0.trans ht.symm)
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

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Gen

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph hdetK

include hneg in
/-- **The first-order left record of an ordinary finer at every native row, with `t = 0`, is
`-cf_b / cf_{r+s}`**, with `cf` the left coframe of `J`.  The listings `B₀`, `C₀` of the native rows and columns are arbitrary. -/
theorem leftRecord_order_one_ordinary_gen (ht : t = 0) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (hcf0 : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) ≠ 0)
    (b : Fin k) :
    PowerSeries.coeff 1 (leftRecord hk μ.period.toNat s B₀ C₀ b) =
      -cfK hk (cellProfile μ.E).2 (B₀ b) / cfK hk (cellProfile μ.E).2 (μ.period + s) := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hph
  have hcol := ordinary_col_flag hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hsW : s ∈ ordMarkRows μ s := mem_ordMarkRows.2 (Or.inl rfl)
  have h0 := ordinary_blockZero_det_ne_zero_gen hk hdetK hμ hW hca hph B₀ C₀ hBi hCi hB hC
  have key := leftRecord_order_one_of_flags hk hneg μ.period.toNat s t μ.width ht (by omega) hsv
    (by omega) (by omega) (betaX μ.E) (betaY μ.E) (ordMarkRows μ s) hXlow
    (by rw [hrz]; exact hXr) (by rw [hrz]; exact hXhigh) (by rw [hrz]; exact hWX)
    (fun w => mem_ordMarkRows) hsX B₀ C₀ hBi (by rw [hrz]; exact hB) (by rw [hrz]; exact hC)
    (by rw [hrz]; exact hcol) h0 (cfK hk (cellProfile μ.E).2) ?_ (by rw [hrz]; exact hcf0) b
  · rw [hrz] at key; exact key
  · intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    exact cfK_relation hk hdetK _ k''



end Gen

section LocalBlock

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph hneg

/-- **The first-order left record of an ordinary finer at every native row, `t = 0`, is
`-cf_b / cf_{r+s}`**, with `cf` the left coframe of `J`.  The listings `B₀`, `C₀` of the native rows and columns are arbitrary. -/
theorem leftRecord_order_one_ordinary_det (ht : t = 0) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (h0 : (blockZero hk B₀ C₀).det ≠ 0)
    (hdetT : (jtK hk (properRows (cellProfile μ.E).2.rotate)
      (properCols (cellProfile μ.E).2.rotate)).det ≠ 0)
    (hcf0 : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) ≠ 0)
    (b : Fin k) :
    PowerSeries.coeff 1 (leftRecord hk μ.period.toNat s B₀ C₀ b) =
      -cfK hk (cellProfile μ.E).2 (B₀ b) / cfK hk (cellProfile μ.E).2 (μ.period + s) := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hph
  have hcol := ordinary_col_flag hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hsW : s ∈ ordMarkRows μ s := mem_ordMarkRows.2 (Or.inl rfl)
  have key := leftRecord_order_one_of_flags hk hneg μ.period.toNat s t μ.width ht (by omega) hsv
    (by omega) (by omega) (betaX μ.E) (betaY μ.E) (ordMarkRows μ s) hXlow
    (by rw [hrz]; exact hXr) (by rw [hrz]; exact hXhigh) (by rw [hrz]; exact hWX)
    (fun w => mem_ordMarkRows) hsX B₀ C₀ hBi (by rw [hrz]; exact hB) (by rw [hrz]; exact hC)
    (by rw [hrz]; exact hcol) h0 (cfK hk (cellProfile μ.E).2) ?_ (by rw [hrz]; exact hcf0) b
  · rw [hrz] at key; exact key
  · intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    exact cfK_relation_det hk _ hdetT k''




end LocalBlock

end SkewRibbonRecognition
