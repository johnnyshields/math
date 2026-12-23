/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.TerminalChildrenMarked
import SkewRibbonRecognition.Cofaces.PrivateProducts

/-!
# Full component products of marked cofaces

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data` and `ph:ordinary-two-copy`.

The paired quotients of `ph:coface-data` and `ph:ordinary-two-copy` retain the products at
the actual proper cuts. An equal connected numerator cancels before the two mark factors
are compared; equality of the two normalizers is not required.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

private theorem marked_quotient_products {S T A B : Diagram} {v e f : ℕ}
    (hS : IsConnectedSkew S) (hT : IsConnectedSkew T) (hA : IsSkew A) (hB : IsSkew B)
    (ha : ∀ C ∈ edgeComponents A, span C < span S)
    (hb : ∀ C ∈ edgeComponents B, span C < span T) (hvS : v < span S) (hvT : v < span T)
    {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hm₁v : m₁ ∈ lowLetters v) (hm₂v : m₂ ∈ lowLetters v) {c : ℚ}
    (h : (-1 : FractionRing Lambda) ^ e * algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur A) =
      (c : FractionRing Lambda) * (algebraMap Lambda (FractionRing Lambda) m₁ /
        algebraMap Lambda (FractionRing Lambda) m₂) *
        ((-1) ^ f * algebraMap Lambda (FractionRing Lambda) (cellSchur T) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur B))) :
    cellSchur S = cellSchur T ∧
      cellSchur B * m₂ = MvPolynomial.C ((-1 : ℚ) ^ (e + f) * c) * (m₁ * cellSchur A) := by
  refine child_equality_ceiling hS hT hA hB ha hb hvS hvT hm₁ hm₂ hm₁v hm₂v ?_
  have he : (-1 : FractionRing Lambda) ^ e * (-1) ^ e = 1 := by rw [← mul_pow]; simp
  have eh : algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
      algebraMap Lambda (FractionRing Lambda) (cellSchur A) =
      (-1 : FractionRing Lambda) ^ e * ((-1) ^ e *
        algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur A)) := by
    rw [mul_div_assoc, ← mul_assoc, he, one_mul]
  rw [eh, h]
  push_cast
  rw [pow_add]
  ring

/-- The actual retained blocks and the two counts include units, which do not affect `cellSchur`. -/
theorem cofaceP_marked_products {n n' v : ℕ} (P : Profile n) (P' : Profile n')
    {a a' : ℤ} (ha : (v : ℤ) < a) (ha' : (v : ℤ) < a')
    (hmiss : ∀ i, P.xi i ≠ a) (hmiss' : ∀ i, P'.xi i ≠ a')
    (htop : a < P.xi 0) (htop' : a' < P'.xi 0)
    {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hm₁v : m₁ ∈ lowLetters v) (hm₂v : m₂ ∈ lowLetters v) {c : ℚ}
    (h : cofaceP P' a' = (c : FractionRing Lambda) *
      (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
      cofaceP P a) :
    ∃ b b' : ℕ, b ≤ n ∧ b' ≤ n' ∧
      IsCut (properRows P) (properCols P) b ∧ IsCut (properRows P') (properCols P') b' ∧
      (∀ j : Fin n, j.val < b → a < properCols P j) ∧
      (∀ j : Fin n', j.val < b' → a' < properCols P' j) ∧ n - b = n' - b' ∧
      ∃ (m m' : ℕ) (S : Profile m) (S' : Profile m'),
        IsConnectedSkew S.cells ∧ IsConnectedSkew S'.cells ∧
        S.cells.card < P.cells.card ∧ S'.cells.card < P'.cells.card ∧
        cellSchur S.cells = cellSchur S'.cells ∧
        cellSchur (lowerCells P b) * m₂ =
          MvPolynomial.C ((-1 : ℚ) ^ ((Finset.univ.filter fun i : Fin n' => properRows P' i < a').card +
            (Finset.univ.filter fun i : Fin n => properRows P i < a).card) * c) *
              (m₁ * cellSchur (lowerCells P' b')) := by
  obtain ⟨b, _, m, S, hn, _, _, hcut, hcol, _, hS, _, _, hX, _, hA, hsp, hsk, hP⟩ :=
    coface_P_lists P a (by omega) hmiss htop
  obtain ⟨b', _, m', S', hn', _, _, hcut', hcol', _, hS', _, _, hX', _, hA', hsp', hsk', hP'⟩ :=
    coface_P_lists P' a' (by omega) hmiss' htop'
  obtain ⟨i, hi⟩ := (hX a).mpr (Or.inl rfl)
  obtain ⟨i', hi'⟩ := (hX' a').mpr (Or.inl rfl)
  have hSv : v < span S.cells := by
    have h1 := S.xi_strictAnti.antitone (Fin.zero_le i)
    have h2 := Profile.span_cells S
    omega
  have hSv' : v < span S'.cells := by
    have h1 := S'.xi_strictAnti.antitone (Fin.zero_le i')
    have h2 := Profile.span_cells S'
    omega
  rw [hP, hP'] at h
  obtain ⟨hST, hprod⟩ := marked_quotient_products hS' hS hsk' hsk hsp' hsp hSv' hSv
    hm₁ hm₂ hm₁v hm₂v h
  have hr := numRows_eq_of_cellSchur_eq hS' hS hST
  rw [numRows_cells, numRows_cells] at hr
  exact ⟨b, b', by omega, by omega, hcut, hcut', hcol, hcol', by omega, m, m', S, S', hS, hS',
    hA, hA', hST.symm, hprod⟩

/-- The full retained products in the denominator pair, with both mark factors retained. -/
theorem cofaceG_marked_products {n n' v : ℕ} (P : Profile n) (P' : Profile n') (j : Fin n) (j' : Fin n')
    (hj : (v : ℤ) < properCols P j) (hj' : (v : ℤ) < properCols P' j')
    {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hm₁v : m₁ ∈ lowLetters v) (hm₂v : m₂ ∈ lowLetters v) {c : ℚ}
    (h : cofaceG P' j' = (c : FractionRing Lambda) *
      (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
      cofaceG P j) :
    ∃ b b' : ℕ, b ≤ j.val ∧ b' ≤ j'.val ∧ IsCut (properRows P) (properCols P) b ∧
      IsCut (properRows P') (properCols P') b' ∧ n - b = n' - b' ∧
      ∃ (m m' : ℕ) (S : Profile m) (S' : Profile m'),
        IsConnectedSkew S.cells ∧ IsConnectedSkew S'.cells ∧
        S.cells.card < P.cells.card ∧ S'.cells.card < P'.cells.card ∧
        cellSchur S.cells = cellSchur S'.cells ∧
        cellSchur (lowerCells P b) * m₂ =
          MvPolynomial.C ((-1 : ℚ) ^ ((n' - j'.val) + (n - j.val)) * c) *
            (m₁ * cellSchur (lowerCells P' b')) := by
  obtain ⟨b, hbj, hcut, _, m, S, hn, hS, hhead, ht, hsp, hsk, hG⟩ := coface_G_block P j
  obtain ⟨b', hbj', hcut', _, m', S', hn', hS', hhead', ht', hsp', hsk', hG'⟩ := coface_G_block P' j'
  have hSv : v < span S.cells := by
    have hb : b < n := by have := j.isLt; omega
    have h1 := (properRows_strictAnti P).antitone (show (⟨b, hb⟩ : Fin n) ≤ j from hbj)
    have h2 := properCols_le_rows P j
    have h3 := Profile.span_cells S
    have h4 := hhead hb
    omega
  have hSv' : v < span S'.cells := by
    have hb : b' < n' := by have := j'.isLt; omega
    have h1 := (properRows_strictAnti P').antitone (show (⟨b', hb⟩ : Fin n') ≤ j' from hbj')
    have h2 := properCols_le_rows P' j'
    have h3 := Profile.span_cells S'
    have h4 := hhead' hb
    omega
  rw [hG, hG'] at h
  obtain ⟨hST, hprod⟩ := marked_quotient_products hS' hS hsk' hsk hsp' hsp hSv' hSv
    hm₁ hm₂ hm₁v hm₂v h
  have hr := numRows_eq_of_cellSchur_eq hS' hS hST
  rw [numRows_cells, numRows_cells] at hr
  exact ⟨b, b', hbj, hbj', hcut, hcut', by omega, m, m', S, S', hS, hS', ht, ht', hST.symm, hprod⟩

end SkewRibbonRecognition
