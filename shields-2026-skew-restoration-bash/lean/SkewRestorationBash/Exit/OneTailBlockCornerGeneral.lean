/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailBlockCorner
import SkewRestorationBash.Exit.OneTailMiddleBlock

/-!
# The corner of a square block with top below the cap width

`single_block_corner` treats a block whose top row sits at the cap width \(w\).  The cap matrix
depends on positions only through their differences, so translating every position by \(w-b\)
moves a block with top \(b<w\) to one with top \(w\), and allows its first column to sit at any
nonnegative position.
-/

namespace SkewRestorationBash

open scoped Matrix

namespace BlockCorner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

theorem card_filter_image_shift (ρ : ι → ℤ) (hρ : Function.Injective ρ) (δ k : ℤ) :
    ((Finset.univ.image (fun i => ρ i + δ)).filter (fun x => k + δ ≤ x)).card =
      ((Finset.univ.image ρ).filter (fun x => k ≤ x)).card := by
  classical
  have hρ' : Function.Injective (fun i => ρ i + δ) := fun a b h => hρ (by simpa using h)
  rw [Finset.filter_image, Finset.filter_image, Finset.card_image_of_injective _ hρ',
    Finset.card_image_of_injective _ hρ]
  congr 1
  ext i
  simp

/-- **The corner of a block with top \(b<w\).**  All positions lie in \([0,b]\); the board is the
block. -/
theorem block_corner_below_top (hw : 0 < w) (ρ γ : ι → ℤ) (hρ : Function.Injective ρ)
    (hγ : Function.Injective γ) (N : Matrix ι ι (markedCapLowerField w))
    (h1 : capMat w ρ γ * N = 1) (h2 : N * capMat w ρ γ = 1)
    {b c : ℤ} (hc0 : 0 ≤ c) (hcb : c < b) (hbw : b < w)
    (hρb : ∀ i, ρ i ≤ b) (hγ0 : ∀ j, 0 ≤ γ j) (hγb : ∀ j, γ j ≤ b)
    (hbR : ∃ i0, ρ i0 = b) (hcC : ∃ j0, γ j0 = c)
    (hsq : ((Finset.univ.image ρ).filter (c ≤ ·)).card =
      ((Finset.univ.image γ).filter (c ≤ ·)).card)
    (hpos : ∀ k, c < k → k ≤ b → ((Finset.univ.image γ).filter (k ≤ ·)).card <
      ((Finset.univ.image ρ).filter (k ≤ ·)).card) :
    ∃ i0 j0, ρ i0 = b ∧ γ j0 = c ∧ ∃ α ∈ othersSubfield w (b - c).toNat,
      N j0 i0 = (markedCapLowerRaw w (b - c) - α)⁻¹ := by
  classical
  set δ : ℤ := (w : ℤ) - b with hδ
  have hδ1 : 1 ≤ δ := by omega
  let ρ' : ι → ℤ := fun i => ρ i + δ
  let γ' : ι → ℤ := fun j => γ j + δ
  have hρ' : Function.Injective ρ' := fun a b h => hρ (by simpa [ρ'] using h)
  have hγ' : Function.Injective γ' := fun a b h => hγ (by simpa [γ'] using h)
  have hcap : capMat w ρ' γ' = capMat w ρ γ := by
    ext i j
    simp only [capMat, Matrix.of_apply, ρ', γ']
    congr 1
    ring
  rw [← hcap] at h1 h2
  obtain ⟨i0, j0, hi0, hj0, α, hα, hN⟩ := single_block_corner hw ρ' γ' hρ' hγ' N h1 h2
    (c := c + δ) (by omega) (by omega) (fun i => by have := hρb i; simp only [ρ']; omega)
    (fun j => by have := hγ0 j; simp only [γ']; omega)
    (fun j => by have := hγb j; simp only [γ']; omega)
    (by obtain ⟨i0, hi0⟩ := hbR; exact ⟨i0, by simp only [ρ']; omega⟩)
    (by obtain ⟨j0, hj0⟩ := hcC; exact ⟨j0, by simp only [γ']; omega⟩)
    (by
      have := card_filter_image_shift ρ hρ δ c
      have h' := card_filter_image_shift γ hγ δ c
      rw [show (Finset.univ.image ρ' ) = Finset.univ.image (fun i => ρ i + δ) from rfl,
        show (Finset.univ.image γ') = Finset.univ.image (fun i => γ i + δ) from rfl, this, h']
      exact hsq)
    (by
      intro k hk1 hk2
      have h3 := hpos (k - δ) (by omega) (by omega)
      have e1 := card_filter_image_shift ρ hρ δ (k - δ)
      have e2 := card_filter_image_shift γ hγ δ (k - δ)
      simp only [sub_add_cancel] at e1 e2
      rw [show (Finset.univ.image ρ' ) = Finset.univ.image (fun i => ρ i + δ) from rfl,
        show (Finset.univ.image γ') = Finset.univ.image (fun i => γ i + δ) from rfl, e1, e2]
      exact h3)
  have hv : (w : ℤ) - (c + δ) = b - c := by rw [hδ]; ring
  refine ⟨i0, j0, by simp only [ρ'] at hi0; omega, by simp only [γ'] at hj0; omega, α, ?_, ?_⟩
  · rw [hv] at hα; exact hα
  · rw [hv] at hN; exact hN

/-- The cap matrix on separate row and column index types. -/
noncomputable def capMatR {I C : Type*} (w : ℕ) (ρ : I → ℤ) (γ : C → ℤ) :
    Matrix I C (markedCapLowerField w) :=
  Matrix.of fun i j => markedCapLowerRaw w (ρ i - γ j)

theorem card_filter_split (S : Finset ℤ) (k b : ℤ) (hkb : k ≤ b + 1) :
    (S.filter (fun x => k ≤ x)).card =
      (S.filter (fun x => k ≤ x ∧ x ≤ b)).card + (S.filter (fun x => b + 1 ≤ x)).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hk⟩
      by_cases h : x ≤ b
      · exact Or.inl ⟨hx, hk, h⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, hk, -⟩ | ⟨hx, hk⟩)
      · exact ⟨hx, hk⟩
      · exact ⟨hx, by omega⟩
  · rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega

theorem card_eq_image {X : Type*} [Fintype X] (f : X → ℤ) (hf : Function.Injective f) :
    Fintype.card X = (Finset.univ.image f).card := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ]

theorem card_lt_filter {X : Type*} [Fintype X] (f : X → ℤ) (hf : Function.Injective f) (c : ℤ) :
    Fintype.card {i // f i < c} = ((Finset.univ.image f).filter (fun x => ¬ c ≤ x)).card := by
  classical
  rw [Fintype.card_subtype, Finset.filter_image, Finset.card_image_of_injective _ hf]
  congr 1; ext i; simp

/-- **The corner of a block between two cuts.**  A board with row positions \(\rho\) and column
positions \(\gamma\) whose cap matrix has an inverse \(N\), with square diagonal blocks at the cuts
\(a\) and \(b+1\), a row at \(b\), a column at \(a\) and strictly more rows than columns in
\([k,b]\) for \(a<k\le b\): the inverse entry at output \(a\) and input \(b\) is
\((h_{b-a}-\alpha)^{-1}\) with \(\alpha\) in the field of the other letters. -/
theorem block_corner_cuts {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (hw : 0 < w) (ρ : I → ℤ) (γ : C → ℤ) (hρ : Function.Injective ρ) (hγ : Function.Injective γ)
    (N : Matrix C I (markedCapLowerField w))
    (h1 : capMatR w ρ γ * N = 1) (h2 : N * capMatR w ρ γ = 1)
    {a b : ℤ} (ha0 : 0 ≤ a) (hab : a < b) (hbw : b < w)
    (hbR : ∃ i0, ρ i0 = b) (haC : ∃ j0, γ j0 = a)
    (hsqa : ((Finset.univ.image ρ).filter (a ≤ ·)).card =
      ((Finset.univ.image γ).filter (a ≤ ·)).card)
    (hsqb : ((Finset.univ.image ρ).filter (b + 1 ≤ ·)).card =
      ((Finset.univ.image γ).filter (b + 1 ≤ ·)).card)
    (hpos : ∀ k, a < k → k ≤ b → ((Finset.univ.image γ).filter (k ≤ ·)).card <
      ((Finset.univ.image ρ).filter (k ≤ ·)).card) :
    ∃ i0 j0, ρ i0 = b ∧ γ j0 = a ∧ ∃ α ∈ othersSubfield w (b - a).toNat,
      N j0 i0 = (markedCapLowerRaw w (b - a) - α)⁻¹ := by
  classical
  have hcardIC : Fintype.card I = Fintype.card C := Matrix.square_of_invertible _ _ h1 h2
  have hcutcard : ∀ c : ℤ, ((Finset.univ.image ρ).filter (c ≤ ·)).card =
      ((Finset.univ.image γ).filter (c ≤ ·)).card →
      Fintype.card {i // ρ i < c} = Fintype.card {j // γ j < c} := by
    intro c hc
    rw [card_lt_filter ρ hρ, card_lt_filter γ hγ]
    have e1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.image ρ) (fun x : ℤ => c ≤ x)
    have e2 := Finset.card_filter_add_card_filter_not (s := Finset.univ.image γ) (fun x : ℤ => c ≤ x)
    rw [← card_eq_image ρ hρ] at e1
    rw [← card_eq_image γ hγ] at e2
    omega
  have hza : ∀ i j, ρ i < a → ¬ γ j < a → capMatR w ρ γ i j = 0 := fun i j hi hj => by
    simp only [capMatR, Matrix.of_apply]; exact lowerRaw_neg (by omega)
  have hzb : ∀ i j, ρ i < b + 1 → ¬ γ j < b + 1 → capMatR w ρ γ i j = 0 := fun i j hi hj => by
    simp only [capMatR, Matrix.of_apply]; exact lowerRaw_neg (by omega)
  obtain ⟨hA1, hA2⟩ := BlockInverse.middle_block_inverse (capMatR w ρ γ) N h1 h2
    (fun i => ρ i < a) (fun i => ρ i < b + 1) (fun j => γ j < a) (fun j => γ j < b + 1)
    hza (hcutcard a hsqa) hzb (hcutcard (b + 1) hsqb) (fun i hi => by omega) (fun j hj => by omega)
  set Am := (capMatR w ρ γ).submatrix (fun i : {i // ¬ ρ i < a ∧ ρ i < b + 1} => i.val)
    (fun j : {j // ¬ γ j < a ∧ γ j < b + 1} => j.val) with hAm
  set Nm := N.submatrix (fun j : {j // ¬ γ j < a ∧ γ j < b + 1} => j.val)
    (fun i : {i // ¬ ρ i < a ∧ ρ i < b + 1} => i.val) with hNm
  have hcardmid : Fintype.card {j : C // ¬ γ j < a ∧ γ j < b + 1} =
      Fintype.card {i : I // ¬ ρ i < a ∧ ρ i < b + 1} :=
    (Matrix.square_of_invertible Am Nm hA1 hA2).symm
  let e : {j : C // ¬ γ j < a ∧ γ j < b + 1} ≃ {i : I // ¬ ρ i < a ∧ ρ i < b + 1} :=
    Fintype.equivOfCardEq hcardmid
  let ρ2 : {i : I // ¬ ρ i < a ∧ ρ i < b + 1} → ℤ := fun i => ρ i.val
  let γ2 : {i : I // ¬ ρ i < a ∧ ρ i < b + 1} → ℤ := fun i => γ (e.symm i).val
  let N2 : Matrix {i : I // ¬ ρ i < a ∧ ρ i < b + 1} {i : I // ¬ ρ i < a ∧ ρ i < b + 1}
      (markedCapLowerField w) := Nm.submatrix e.symm id
  have hcap2 : capMat w ρ2 γ2 = Am.submatrix id e.symm := rfl
  have h1' : capMat w ρ2 γ2 * N2 = 1 := by
    rw [hcap2]
    have := Matrix.submatrix_mul_equiv Am Nm id e.symm id
    simp only [N2]
    rw [this, hA1]
    simp
  have h2' : N2 * capMat w ρ2 γ2 = 1 := by
    rw [hcap2]
    have := Matrix.submatrix_mul_equiv Nm Am e.symm (Equiv.refl _) e.symm
    simp only [N2]
    change (Nm.submatrix e.symm (Equiv.refl _)) * (Am.submatrix (Equiv.refl _) e.symm) = 1
    rw [this, hA2]
    simp
  have hρ2 : Function.Injective ρ2 := fun x y h => Subtype.ext (hρ h)
  have hγ2 : Function.Injective γ2 := fun x y h =>
    e.symm.injective (Subtype.ext (hγ h))
  have hmidR : Finset.univ.image ρ2 = (Finset.univ.image ρ).filter (fun x => a ≤ x ∧ x ≤ b) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, ρ2]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.val, rfl⟩, by have := i.property; omega, by have := i.property; omega⟩
    · rintro ⟨⟨i, rfl⟩, h1, h2⟩
      exact ⟨⟨i, by omega, by omega⟩, rfl⟩
  have hmidC : Finset.univ.image γ2 = (Finset.univ.image γ).filter (fun x => a ≤ x ∧ x ≤ b) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, γ2]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨(e.symm i).val, rfl⟩, by have := (e.symm i).property; omega,
        by have := (e.symm i).property; omega⟩
    · rintro ⟨⟨j, rfl⟩, h1, h2⟩
      exact ⟨e ⟨j, by omega, by omega⟩, by simp⟩
  have hfm : ∀ (S : Finset ℤ) (k : ℤ), a ≤ k →
      ((S.filter (fun x => a ≤ x ∧ x ≤ b)).filter (fun x => k ≤ x)).card =
        (S.filter (fun x => k ≤ x ∧ x ≤ b)).card := by
    intro S k hk
    rw [Finset.filter_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, ⟨_, h2⟩, h3⟩; exact ⟨hx, h3, h2⟩
    · rintro ⟨hx, h3, h2⟩; exact ⟨hx, ⟨by omega, h2⟩, h3⟩
  obtain ⟨i0'', j0'', hi0, hj0, α, hα, hN⟩ := block_corner_below_top hw ρ2 γ2 hρ2 hγ2 N2 h1' h2'
    (b := b) (c := a) ha0 hab hbw (fun i => by have := i.property; simp only [ρ2]; omega)
    (fun j => by have := (e.symm j).property; simp only [γ2]; omega)
    (fun j => by have := (e.symm j).property; simp only [γ2]; omega)
    (by obtain ⟨i0, hi0⟩ := hbR; exact ⟨⟨i0, by omega, by omega⟩, hi0⟩)
    (by
      obtain ⟨j0, hj0⟩ := haC
      exact ⟨e ⟨j0, by omega, by omega⟩, by simp [γ2, hj0]⟩)
    (by
      rw [hmidR, hmidC, hfm _ a le_rfl, hfm _ a le_rfl]
      have e1 := card_filter_split (Finset.univ.image ρ) a b (by omega)
      have e2 := card_filter_split (Finset.univ.image γ) a b (by omega)
      omega)
    (by
      intro k hk1 hk2
      rw [hmidR, hmidC, hfm _ k hk1.le, hfm _ k hk1.le]
      have e1 := card_filter_split (Finset.univ.image ρ) k b (by omega)
      have e2 := card_filter_split (Finset.univ.image γ) k b (by omega)
      have := hpos k hk1 hk2
      omega)
  refine ⟨i0''.val, (e.symm j0'').val, hi0, hj0, α, hα, ?_⟩
  exact hN

end BlockCorner

end SkewRestorationBash
