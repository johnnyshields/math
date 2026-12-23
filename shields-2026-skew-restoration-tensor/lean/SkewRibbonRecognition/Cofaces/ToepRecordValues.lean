-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepRecordValues.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepRecordValues.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepRecordValues.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpToeplitz
import SkewRibbonRecognition.Cofaces.AmpLeftRecord
import SkewRibbonRecognition.Cofaces.FixedBlockConst

/-!
# The coefficients of the left record, indexed by row value

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the coefficient
equations of the left record `L = ℋ_{s - C₀} D(u)⁻¹`, in the value-indexed form
`∑_{b ∈ B₀} ∑_{m ≤ n} ℓ b m · h((n - m) r + b - c) = h(n r + s - c)` that `toeplitz_left_solve`
consumes, with `ℓ b m = [u^m] rowRecordAt b`.  The fixed block is invertible as soon as the
value matrix has no left kernel, which follows blockwise from the mark and private pieces.

* `KerTriv`: the value matrix on `Bs × Cs` has no left kernel.
* `det_valueMatrix_ne_zero`: the block lower-triangular assembly of two kernel-free pieces.
* `rowRecordAt_coeff_equation`: the value-indexed coefficient equations.
* `rowRecordAt_coeff_zero_private`: the constant coefficient vanishes on the private rows.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset SkewRibbonRecognition.Comparison

variable {F : Type*} [Field F]

/-- The value matrix `(h (b - c))` on `Bs × Cs` has no left kernel. -/
def KerTriv (h : ℤ → F) (Bs Cs : Finset ℤ) : Prop :=
  ∀ y : ℤ → F, (∀ c ∈ Cs, ∑ b ∈ Bs, y b * h (b - c) = 0) → ∀ b ∈ Bs, y b = 0

/-- Two kernel-free diagonal pieces and a vanishing upper corner give a kernel-free whole. -/
theorem kerTriv_union (h : ℤ → F) {Bp Bm Cp Cm : Finset ℤ} (hBd : Disjoint Bp Bm)
    (hzero : ∀ b ∈ Bp, ∀ c ∈ Cm, h (b - c) = 0)
    (hp : KerTriv h Bp Cp) (hm : KerTriv h Bm Cm) : KerTriv h (Bp ∪ Bm) (Cp ∪ Cm) := by
  intro y hy
  have hym : ∀ b ∈ Bm, y b = 0 := by
    refine hm y fun c hc => ?_
    have := hy c (Finset.mem_union_right _ hc)
    rw [Finset.sum_union hBd] at this
    rwa [Finset.sum_eq_zero (s := Bp) (fun b hb => by rw [hzero b hb c hc, mul_zero]),
      zero_add] at this
  have hyp : ∀ b ∈ Bp, y b = 0 := by
    refine hp y fun c hc => ?_
    have := hy c (Finset.mem_union_left _ hc)
    rw [Finset.sum_union hBd,
      Finset.sum_eq_zero (s := Bm) (fun b hb => by rw [hym b hb, zero_mul]), add_zero] at this
    exact this
  intro b hb
  rcases Finset.mem_union.mp hb with h1 | h1
  · exact hyp b h1
  · exact hym b h1

/-- The value matrix on injective listings of kernel-free sets is nonsingular. -/
theorem det_valueMatrix_ne_zero (h : ℤ → F) {k : ℕ} (B₀ C₀ : Fin k → ℤ)
    (hB : Function.Injective B₀) (Cs : Finset ℤ) (hCs : ∀ c, c ∈ Cs ↔ ∃ j, C₀ j = c)
    (hker : KerTriv h (Finset.univ.image B₀) Cs) :
    (Matrix.of fun b c => h (B₀ b - C₀ c)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv, hvm⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  apply hv
  set y : ℤ → F := fun x => ∑ b, if B₀ b = x then v b else 0 with hy
  have hyB : ∀ b, y (B₀ b) = v b := fun b => by
    simp only [hy]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      rw [if_neg (fun e => hb' (hB e))]
    · simp
  have key := hker y fun c hc => by
    obtain ⟨j, rfl⟩ := (hCs c).mp hc
    have := congrFun hvm j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [Finset.sum_image (fun a _ b _ hab => hB hab)]
    simpa only [hyB] using this
  funext b
  rw [← hyB b]
  exact key _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

variable (h : ℤ → F) (r : ℕ) (s : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ)

/-- The row record at a listed row is the listed component of the left record. -/
theorem rowRecordAt_listed (hB : Function.Injective B₀) (b : Fin k) :
    rowRecordAt h r s B₀ C₀ (B₀ b) = leftRecord h r s B₀ C₀ b := by
  classical
  have hex : ∃ b', B₀ b' = B₀ b := ⟨b, rfl⟩
  unfold rowRecordAt
  rw [dif_pos hex, hB hex.choose_spec]

/-- **The coefficient equations of the left record, indexed by row value.** -/
theorem rowRecordAt_coeff_equation (hB : Function.Injective B₀)
    (hu : IsUnit (fixedBlock h r B₀ C₀).det) (n : ℕ) (c : Fin k) :
    ∑ x ∈ Finset.univ.image B₀, ∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff m (rowRecordAt h r s B₀ C₀ x) * h (((n : ℤ) - m) * r + x - C₀ c) =
        h ((n : ℤ) * r + s - C₀ c) := by
  classical
  rw [← leftRecord_coeff h r s B₀ C₀ hu n c, Finset.sum_image (fun a _ b _ hab => hB hab)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [rowRecordAt_listed h r s B₀ C₀ hB b]
  simp only [Nat.cast_sub hmn]

/-- **The constant coefficient vanishes on the private rows.** -/
theorem rowRecordAt_coeff_zero_private (hB : Function.Injective B₀)
    (hu : IsUnit (fixedBlock h r B₀ C₀).det) (Bp Bm Cm : Finset ℤ)
    (hR : Finset.univ.image B₀ = Bp ∪ Bm) (hBd : Disjoint Bp Bm)
    (hCm : ∀ c ∈ Cm, ∃ j, C₀ j = c)
    (hzero : ∀ b ∈ Bp, ∀ c ∈ Cm, h (b - c) = 0) (hrhs : ∀ c ∈ Cm, h (s - c) = 0)
    (hker : KerTriv h Bm Cm) (b : ℤ) (hb : b ∈ Bm) :
    PowerSeries.coeff 0 (rowRecordAt h r s B₀ C₀ b) = 0 := by
  classical
  refine hker (fun x => PowerSeries.coeff 0 (rowRecordAt h r s B₀ C₀ x)) (fun c hc => ?_) b hb
  obtain ⟨j, rfl⟩ := hCm c hc
  have e := rowRecordAt_coeff_equation h r s B₀ C₀ hB hu 0 j
  rw [hR, Finset.sum_union hBd] at e
  simp only [Finset.sum_range_one, Nat.cast_zero, sub_zero, zero_mul, zero_add] at e
  rw [hrhs _ hc] at e
  have e1 : ∑ x ∈ Bp, PowerSeries.coeff 0 (rowRecordAt h r s B₀ C₀ x) * h (x - C₀ j) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [hzero x hx _ hc, mul_zero]
  rw [e1, zero_add] at e
  simpa using e

end SkewRibbonRecognition
