-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TwoCopyMatrix.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TwoCopyMatrix.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TwoCopyMatrix.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TwoCopyCoframes
import SkewRibbonRecognition.Cofaces.CofaceAlgebra
import SkewRibbonRecognition.Endpoints.SpliceEquality

/-!
# A Jacobi–Trudi matrix in two-copy block order

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:ordinary-two-copy`), the bookkeeping that puts the full matrix
of a diagram into the block order of the two-copy solve.

A full Jacobi–Trudi matrix `(H_{X - Y})` is read through row values `ρ` and column values `κ` on
the index type `(((n₁ ⊕ n₂) ⊕ (n₁ ⊕ n₂)) ⊕ k) ⊕ Unit`: an initial period split into a mark piece
`n₁` and a private piece `n₂`, its copy one period higher, a final mark block `k`, and one returned
port.

* `valMatrix_eq_bordered`: when the second period is the initial one shifted by `r` (in both row
  and column values) and every row value lies below every column value in the positions above the
  block diagonal, the value matrix is the bordered two-copy matrix with
  `D₀ = [[A, 0], [X, B]]`.
* `decEnum`, `decEnum_le_of_count_window`: the decreasing enumeration of a finite set of integers,
  and the interlacing `ζ_i ≤ ξ_i` of two equinumerous sets from the threshold counts
  `#{C ≥ θ} ≤ #{R ≥ θ}`.
* `det_letterMatrix_ne_zero`: an interlaced Jacobi–Trudi matrix over the fraction field of `Λ` is
  invertible.
* `exists_equiv_of_values`: an injective value map with the same values as the beta list is a
  reindexing of the beta list.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewCofactorIndependence SkewCoframeRigidity.Coframe

/-! ### Decreasing enumerations and interlacing -/

section Enum

/-- The decreasing enumeration of a finite set of integers. -/
noncomputable def decEnum (S : Finset ℤ) {m : ℕ} (hS : S.card = m) : Fin m → ℤ :=
  fun i => S.orderEmbOfFin hS i.rev

variable (S : Finset ℤ) {m : ℕ} (hS : S.card = m)

theorem decEnum_strictAnti : StrictAnti (decEnum S hS) := fun _ _ hij =>
  (S.orderEmbOfFin hS).strictMono (Fin.rev_lt_rev.mpr hij)

theorem decEnum_mem (i : Fin m) : decEnum S hS i ∈ S := Finset.orderEmbOfFin_mem _ _ _

theorem exists_decEnum {x : ℤ} (hx : x ∈ S) : ∃ i, decEnum S hS i = x := by
  have : x ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, hi⟩ := this
  exact ⟨i.rev, by simp [decEnum, hi]⟩

/-- **Interlacing from threshold counts.** -/
theorem decEnum_le_of_count {R C : Finset ℤ} (hR : R.card = m) (hC : C.card = m)
    (hcount : ∀ θ, (C.filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card) (i : Fin m) :
    decEnum C hC i ≤ decEnum R hR i := by
  by_contra hlt
  push Not at hlt
  set θ := decEnum C hC i
  have h1 : (Finset.Iic i).image (decEnum C hC) ⊆ C.filter (θ ≤ ·) := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨decEnum_mem C hC l,
      (decEnum_strictAnti C hC).antitone (Finset.mem_Iic.mp hl)⟩
  have h2 : R.filter (θ ≤ ·) ⊆ (Finset.Iio i).image (decEnum R hR) := by
    intro x hx
    obtain ⟨hxR, hθx⟩ := Finset.mem_filter.mp hx
    obtain ⟨l, rfl⟩ := exists_decEnum R hR hxR
    refine Finset.mem_image.mpr ⟨l, Finset.mem_Iio.mpr ?_, rfl⟩
    by_contra hli
    push Not at hli
    have := (decEnum_strictAnti R hR).antitone hli
    omega
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  rw [Finset.card_image_of_injective _ (decEnum_strictAnti C hC).injective, Fin.card_Iic] at c1
  have c3 := Finset.card_image_le (s := Finset.Iio i) (f := decEnum R hR)
  rw [Fin.card_Iio] at c3
  have := hcount θ
  omega

/-- **Interlacing from threshold counts on a window** containing both sets. -/
theorem decEnum_le_of_count_window {R C : Finset ℤ} (hR : R.card = m) (hC : C.card = m)
    {lo hi : ℤ} (hRw : ∀ x ∈ R, lo ≤ x ∧ x ≤ hi) (hCw : ∀ x ∈ C, lo ≤ x ∧ x ≤ hi)
    (hcount : ∀ θ, lo ≤ θ → θ ≤ hi → (C.filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card)
    (i : Fin m) : decEnum C hC i ≤ decEnum R hR i := by
  refine decEnum_le_of_count hR hC (fun θ => ?_) i
  by_cases h1 : θ < lo
  · rw [Finset.filter_true_of_mem fun x hx => by have := hCw x hx; omega,
      Finset.filter_true_of_mem fun x hx => by have := hRw x hx; omega, hR, hC]
  by_cases h2 : hi < θ
  · rw [Finset.filter_false_of_mem fun x hx => by have := hCw x hx; omega]
    exact Nat.zero_le _
  exact hcount θ (by omega) (by omega)

end Enum

/-- **Reindexing by values.** -/
theorem exists_equiv_of_values {ι : Type*} {M : ℕ} (ρ : ι → ℤ) (ξ : Fin M → ℤ)
    (hρ : Function.Injective ρ) (hξ : Function.Injective ξ)
    (hrange : ∀ v, (∃ x, ρ x = v) ↔ ∃ i, ξ i = v) : ∃ e : ι ≃ Fin M, ∀ x, ξ (e x) = ρ x := by
  choose f hf using fun x => (hrange (ρ x)).mp ⟨x, rfl⟩
  refine ⟨Equiv.ofBijective f ⟨fun x y hxy => hρ (by rw [← hf x, ← hf y, hxy]), fun i => ?_⟩, hf⟩
  obtain ⟨x, hx⟩ := (hrange (ξ i)).mpr ⟨i, rfl⟩
  exact ⟨x, hξ (by rw [hf, hx])⟩

/-- **An interlaced Jacobi–Trudi matrix over the fraction field of `Λ` is invertible.** -/
theorem det_letterMatrix_ne_zero {m : ℕ} {ξ ζ : Fin m → ℤ} (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hle : ∀ i, ζ i ≤ ξ i) :
    (Matrix.of fun i j => letterOf Endpoints.fracLetters (ξ i - ζ j)).det ≠ 0 := by
  have e : (Matrix.of fun i j => letterOf Endpoints.fracLetters (ξ i - ζ j)) = jtF ξ ζ := by
    ext i j
    simp only [jtF, SkewGluing.jtMatrix, Matrix.map_apply, of_apply, letterOf,
      Endpoints.fracLetters, Comparison.lambdaLetters, SkewGluing.hh]
    split_ifs <;> simp
  rw [e]
  exact det_jtF_ne_zero hξ hζ hle

/-! ### The value matrix in two-copy order -/

section Value

variable {L : Type*} [Field L] (h : ℕ → L) {n₁ n₂ k : Type*}

/-- The index type of the two-copy order. -/
abbrev TwoIdx (n₁ n₂ k : Type*) := (((n₁ ⊕ n₂) ⊕ (n₁ ⊕ n₂)) ⊕ k) ⊕ Unit

variable (ρ κ : TwoIdx n₁ n₂ k → ℤ)

/-- An initial-period index. -/
abbrev firstIdx (x : n₁ ⊕ n₂) : TwoIdx n₁ n₂ k := Sum.inl (Sum.inl (Sum.inl x))

/-- A second-period index. -/
abbrev secondIdx (x : n₁ ⊕ n₂) : TwoIdx n₁ n₂ k := Sum.inl (Sum.inl (Sum.inr x))

/-- A final-block index. -/
abbrev finalIdx (e : k) : TwoIdx n₁ n₂ k := Sum.inl (Sum.inr e)

/-- The returned port. -/
abbrev portIdx : TwoIdx n₁ n₂ k := Sum.inr ()

/-- The value matrix `(H_{ρ x - κ y})`. -/
def valMatrix : Matrix (TwoIdx n₁ n₂ k) (TwoIdx n₁ n₂ k) L :=
  Matrix.of fun x y => letterOf h (ρ x - κ y)

/-- The initial block `D₀`. -/
def valD₀ : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) L :=
  Matrix.of fun i j => letterOf h (ρ (firstIdx i) - κ (firstIdx j))

/-- The mark piece `A` of the initial block. -/
def valA : Matrix n₁ n₁ L :=
  Matrix.of fun i j => letterOf h (ρ (firstIdx (Sum.inl i)) - κ (firstIdx (Sum.inl j)))

/-- The crossing piece `X` of the initial block. -/
def valX : Matrix n₂ n₁ L :=
  Matrix.of fun i j => letterOf h (ρ (firstIdx (Sum.inr i)) - κ (firstIdx (Sum.inl j)))

/-- The private piece `B` of the initial block. -/
def valB : Matrix n₂ n₂ L :=
  Matrix.of fun i j => letterOf h (ρ (firstIdx (Sum.inr i)) - κ (firstIdx (Sum.inr j)))

/-- The crossing block `D₁`. -/
def valD₁ : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) L :=
  Matrix.of fun i j => letterOf h (ρ (secondIdx i) - κ (firstIdx j))

/-- The crossing block `E₂`. -/
def valE₂ : Matrix k (n₁ ⊕ n₂) L :=
  Matrix.of fun e j => letterOf h (ρ (finalIdx e) - κ (firstIdx j))

/-- The crossing block `E₁`. -/
def valE₁ : Matrix k (n₁ ⊕ n₂) L :=
  Matrix.of fun e j => letterOf h (ρ (finalIdx e) - κ (secondIdx j))

/-- The final block `K₀`. -/
def valK₀ : Matrix k k L :=
  Matrix.of fun e e' => letterOf h (ρ (finalIdx e) - κ (finalIdx e'))

/-- The returned column `b`. -/
def valb : ((n₁ ⊕ n₂) ⊕ (n₁ ⊕ n₂)) ⊕ k → L := fun x => letterOf h (ρ (Sum.inl x) - κ portIdx)

/-- The returned row `c`. -/
def valc : ((n₁ ⊕ n₂) ⊕ (n₁ ⊕ n₂)) ⊕ k → L := fun y => letterOf h (ρ portIdx - κ (Sum.inl y))

/-- The returned corner `d`. -/
def vald : L := letterOf h (ρ portIdx - κ portIdx)

/-- The initial block is block lower triangular when the mark rows lie below the private
columns. -/
theorem valD₀_eq_fromBlocks
    (h0 : ∀ i j, ρ (firstIdx (Sum.inl i)) < κ (firstIdx (Sum.inr j))) :
    valD₀ h ρ κ = fromBlocks (valA h ρ κ) 0 (valX h ρ κ) (valB h ρ κ) := by
  ext (i | i) (j | j)
  · rfl
  · simp only [valD₀, of_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
    exact letterOf_of_neg h (by have := h0 i j; omega)
  · rfl
  · rfl

/-- **The value matrix is the bordered two-copy matrix.** -/
theorem valMatrix_eq_bordered (r : ℤ)
    (hsr : ∀ i, ρ (secondIdx i) = r + ρ (firstIdx i))
    (hsc : ∀ j, κ (secondIdx j) = r + κ (firstIdx j))
    (h1 : ∀ i j, ρ (firstIdx i) < κ (secondIdx j))
    (h2 : ∀ x e, ρ (Sum.inl (Sum.inl x)) < κ (finalIdx e)) :
    valMatrix h ρ κ = bordered (twoCopyBlocks (valD₀ h ρ κ) (valD₁ h ρ κ) (valE₂ h ρ κ)
      (valE₁ h ρ κ) (valK₀ h ρ κ)) (valb h ρ κ) (valc h ρ κ) (vald h ρ κ) := by
  ext (((x | x) | x) | x) (((y | y) | y) | y)
  · rfl
  · simp only [valMatrix, bordered, twoCopyBlocks, of_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, Matrix.zero_apply]
    exact letterOf_of_neg h (sub_neg.mpr (h1 x y))
  · simp only [valMatrix, bordered, twoCopyBlocks, of_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, Matrix.zero_apply]
    exact letterOf_of_neg h (sub_neg.mpr (h2 (Sum.inl x) y))
  · rfl
  · rfl
  · simp only [valMatrix, valD₀, bordered, twoCopyBlocks, of_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₂₂]
    rw [hsr, hsc]; congr 1; ring
  · simp only [valMatrix, bordered, twoCopyBlocks, of_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, Matrix.zero_apply]
    exact letterOf_of_neg h (sub_neg.mpr (h2 (Sum.inr x) y))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end Value

end SkewRibbonRecognition
