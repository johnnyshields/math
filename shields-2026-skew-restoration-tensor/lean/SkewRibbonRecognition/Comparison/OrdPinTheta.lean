-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdPinTheta.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdPinTheta.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdPinTheta.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplLambdaOne
import SkewRibbonRecognition.Cofaces.LandingFirstOrdFull

/-!
# The order-one residual is the coframe sum

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: for an ordinary finer
with contacts `(v, 0)` and the left coframe `cf` of `J`,
`[u¹] Θ_d = ∑_{x ∈ X_J} cf_x h_{x-d}`.  The order-zero and order-one left records are
`-cf_{r+b}` on the mark rows and `-cf_b` on every native row, and the rows of `J` are the native
rows, the shifted mark rows `r + b` and the top row `N = r + v`.

* `coeff_one_thetaSeries_eq_coframe_sum`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints Matrix

section Theta

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph hneg

theorem coeff_one_thetaSeries_eq_coframe_sum (ht : t = 0) (hsv : s = μ.width) {k : ℕ}
    (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀) (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (h0 : (blockZero hk B₀ C₀).det ≠ 0)
    (hdetT : (jtK hk (properRows (cellProfile μ.E).2.rotate)
      (properCols (cellProfile μ.E).2.rotate)).det ≠ 0)
    (hcf0 : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) ≠ 0) (d : ℤ) :
    PowerSeries.coeff 1 (thetaSeries hk μ.period.toNat s B₀ C₀ d) =
      ∑ x ∈ betaX μ.E, cfK hk (cellProfile μ.E).2 x * hk (x - d) := by
  classical
  obtain ⟨hs1, hsv', ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hN : (cellProfile μ.E).2.xi 0 = (μ.period : ℤ) + μ.width := by
    have := span_eq_xi_zero hμ.1.1
    rw [← this]; exact hsp
  have hcf1 : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) = 1 := by
    rw [hsv, ← hN]; exact cfK_xi_zero _ _
  have hL1 : ∀ b, PowerSeries.coeff 1 (Comparison.leftRecord hk μ.period.toNat s B₀ C₀ b) = -cfK hk (cellProfile μ.E).2 (B₀ b) := by
    intro b
    have := leftRecord_order_one_ordinary_det (hk := hk) (hneg := hneg) hμ hW hca hph ht B₀ C₀
      hBi hCi hB hC h0 hdetT hcf0 b
    rw [this, hcf1, div_one]
  have hL0 : ∀ b, PowerSeries.coeff 0 (Comparison.leftRecord hk μ.period.toNat s B₀ C₀ b) =
      if B₀ b ≤ μ.width then -cfK hk (cellProfile μ.E).2 (μ.period + B₀ b) else 0 := by
    intro b
    have := leftRecord_zero_ordinary_det (hk := hk) (hneg := hneg) hμ hW hca hph B₀ C₀
      hBi hCi hB hC h0 hdetT hcf0 b
    rw [this, hcf1]
    split_ifs <;> simp
  obtain ⟨A, hA⟩ : ∃ A : Finset ℤ, A = Finset.univ.image B₀ := ⟨_, rfl⟩
  have hB' : ∀ x, x ∈ A ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period := fun x => by rw [hA]; exact hB x
  have hsumA : ∀ f : ℤ → K, ∑ x ∈ A, f x = ∑ b, f (B₀ b) := fun f => by
    rw [hA, Finset.sum_image (fun a _ b _ h => hBi h)]
  obtain ⟨Bp, hBp⟩ : ∃ Bp : Finset ℤ,
      Bp = (A.filter fun w => w ≤ (μ.width : ℤ)).image fun w => (μ.period : ℤ) + w := ⟨_, rfl⟩
  have hsr : s < μ.period := by omega
  have hpart : betaX μ.E = (A ∪ Bp) ∪ {(μ.period : ℤ) + s} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, hBp, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x μ.period with hlt | heq | hgt
      · exact Or.inl (Or.inl ((hB' x).2 ⟨hx, hXlow x hx, hlt⟩))
      · exact absurd (heq ▸ hx) hXr
      · obtain ⟨w, hw, rfl⟩ := hXhigh x hx hgt
        rcases mem_ordMarkRows.1 hw with rfl | ⟨hwX, hwv⟩
        · exact Or.inr rfl
        · refine Or.inl (Or.inr ⟨w, ⟨(hB' w).2 ⟨hwX, hXlow w hwX, by omega⟩, hwv⟩, rfl⟩)
    · rintro ((hxA | ⟨w, ⟨hwA, hwv⟩, rfl⟩) | rfl)
      · exact ((hB' x).1 hxA).1
      · have hwX := ((hB' w).1 hwA).1
        exact hWX w (mem_ordMarkRows.2 (Or.inr ⟨hwX, hwv⟩))
      · exact hWX s (mem_ordMarkRows.2 (Or.inl rfl))
  have hd1 : Disjoint A Bp := Finset.disjoint_left.2 fun x hxA hxB => by
    rw [hBp] at hxB
    obtain ⟨w, hwf, rfl⟩ := Finset.mem_image.1 hxB
    have hwA := (Finset.mem_filter.1 hwf).1
    have := ((hB' _).1 hxA).2.2
    have := ((hB' w).1 hwA).2.1
    omega
  have hd2 : Disjoint (A ∪ Bp) {(μ.period : ℤ) + s} := Finset.disjoint_left.2 fun x hx hxs => by
    rw [Finset.mem_singleton] at hxs
    subst hxs
    rcases Finset.mem_union.1 hx with hxA | hxB
    · have := ((hB' _).1 hxA).2.2; omega
    · rw [hBp] at hxB
      obtain ⟨w, hwf, hw⟩ := Finset.mem_image.1 hxB
      have hwA := (Finset.mem_filter.1 hwf).1
      have : w = s := by omega
      subst this
      exact hsX ((hB' w).1 hwA).1
  have hsumBp : ∀ f : ℤ → K, ∑ x ∈ Bp, f x = ∑ b, if B₀ b ≤ (μ.width : ℤ) then f (μ.period + B₀ b) else 0 := by
    intro f
    rw [hBp, Finset.sum_image (fun a _ b _ h => by simpa using h), Finset.sum_filter, hsumA]
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, hsumA, hsumBp]
  rw [coeff_one_thetaSeries hk μ.period.toNat s B₀ C₀ d]
  simp only [hL1, hL0, hrz]
  have e1 : (μ.period : ℤ) + (s - d) = μ.period + s - d := by ring
  have e2 : ∀ w : ℤ, (μ.period : ℤ) + (w - d) = μ.period + w - d := fun w => by ring
  simp only [e1, e2, hcf1, one_mul]
  rw [Finset.sum_congr rfl (fun x _ => by
    split_ifs <;> ring :
    ∀ x ∈ (Finset.univ : Finset (Fin k)),
      (-cfK hk (cellProfile μ.E).2 (B₀ x) * hk (B₀ x - d) +
        (if B₀ x ≤ (μ.width : ℤ) then -cfK hk (cellProfile μ.E).2 (μ.period + B₀ x) else 0) *
          hk (μ.period + B₀ x - d)) =
      -(cfK hk (cellProfile μ.E).2 (B₀ x) * hk (B₀ x - d)) -
        (if B₀ x ≤ (μ.width : ℤ) then
          cfK hk (cellProfile μ.E).2 (μ.period + B₀ x) * hk (μ.period + B₀ x - d) else 0)),
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

end Theta

end SkewRibbonRecognition
