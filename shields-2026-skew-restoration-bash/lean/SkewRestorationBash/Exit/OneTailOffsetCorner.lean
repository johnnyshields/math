/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailBlockCornerGeneral
import SkewRestorationBash.Exit.OneTailBalanceNonneg

/-!
# Offset-\(d\) entries of an inverse cap matrix with short components

For a board whose components all have span at most \(d\), an entry of the inverse of the cap
matrix at offset \(d\) is zero or the corner of a whole block: a cut between the column and the
row kills it, and otherwise the column and the row bound a single component, so the entry is
\((h_d-\alpha)^{-1}\) with \(\alpha\) in the field of the other letters.

Sorry-free.
-/

namespace SkewRestorationBash

open scoped Matrix

open BlockCorner

section

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] {w : ℕ}

/-- The number of positions at or above \(k\). -/
def sufCount {X : Type*} [Fintype X] (f : X → ℤ) (k : ℤ) : ℕ :=
  ((Finset.univ.image f).filter (k ≤ ·)).card

theorem card_ge_eq {X : Type*} [Fintype X] (f : X → ℤ) (hf : Function.Injective f) (k : ℤ) :
    Fintype.card {i // k ≤ f i} = sufCount f k := by
  classical
  rw [Fintype.card_subtype, sufCount, Finset.filter_image, Finset.card_image_of_injective _ hf]

omit [DecidableEq I] in
/-- The balance at every position is nonnegative. -/
theorem sufCount_le (ρ : I → ℤ) (γ : C → ℤ) (hρ : Function.Injective ρ)
    (hγ : Function.Injective γ) (N : Matrix C I (markedCapLowerField w))
    (h2 : N * capMatR w ρ γ = 1) (k : ℤ) : sufCount γ k ≤ sufCount ρ k := by
  have := suffix_balance_nonneg (capMatR w ρ γ) N h2 ρ γ
    (fun i j h => by simp only [capMatR, Matrix.of_apply]; exact lowerRaw_neg (by omega)) k
  rwa [card_ge_eq γ hγ, card_ge_eq ρ hρ] at this

omit [DecidableEq I] [DecidableEq C] in
theorem cut_card_eq (ρ : I → ℤ) (γ : C → ℤ) (hρ : Function.Injective ρ)
    (hγ : Function.Injective γ) (hcardIC : Fintype.card I = Fintype.card C) {c : ℤ}
    (hc : sufCount ρ c = sufCount γ c) :
    Fintype.card {i // ρ i < c} = Fintype.card {j // γ j < c} := by
  classical
  rw [card_lt_filter ρ hρ, card_lt_filter γ hγ]
  have e1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.image ρ) (fun x : ℤ => c ≤ x)
  have e2 := Finset.card_filter_add_card_filter_not (s := Finset.univ.image γ) (fun x : ℤ => c ≤ x)
  rw [← card_eq_image ρ hρ] at e1
  rw [← card_eq_image γ hγ] at e2
  unfold sufCount at hc
  omega

/-- A cut between a column and a row kills the entry of the inverse. -/
theorem inverse_zero_of_cut (ρ : I → ℤ) (γ : C → ℤ) (hρ : Function.Injective ρ)
    (hγ : Function.Injective γ) (N : Matrix C I (markedCapLowerField w))
    (h1 : capMatR w ρ γ * N = 1) (h2 : N * capMatR w ρ γ = 1) {k : ℤ}
    (hk : sufCount ρ k = sufCount γ k) (i : I) (j : C) (hj : γ j < k) (hi : ¬ ρ i < k) :
    N j i = 0 :=
  BlockInverse.inverse_zero_block (capMatR w ρ γ) N h1 h2 (fun i => ρ i < k) (fun j => γ j < k)
    (fun i j hi hj => by simp only [capMatR, Matrix.of_apply]; exact lowerRaw_neg (by omega))
    (cut_card_eq ρ γ hρ hγ (Matrix.square_of_invertible _ _ h1 h2) hk) j i hj hi

/-- **Offset-\(d\) entries are zero or exactly block corners.**  If consecutive cuts of the board
are at most \(d+1\) apart, the inverse entry from the column at \(a\) to the row at \(a+d\) is zero
or \((h_d-\alpha)^{-1}\) with \(\alpha\) in the field of the other letters. -/
theorem offset_corner_dichotomy (hw : 0 < w) (ρ : I → ℤ) (γ : C → ℤ) (hρ : Function.Injective ρ)
    (hγ : Function.Injective γ) (N : Matrix C I (markedCapLowerField w))
    (h1 : capMatR w ρ γ * N = 1) (h2 : N * capMatR w ρ γ = 1)
    (hρ0 : ∀ i, 0 ≤ ρ i) (hγ0 : ∀ j, 0 ≤ γ j) (hρw : ∀ i, ρ i ≤ w) (hγw : ∀ j, γ j ≤ w)
    {d : ℕ} (hd : 0 < d)
    (hspan : ∀ c c' : ℤ, sufCount ρ c = sufCount γ c → c < c' →
      (∀ k, c < k → k < c' → sufCount γ k < sufCount ρ k) → c' ≤ c + d + 1)
    {a : ℤ} (ha0 : 0 ≤ a) (hbw : a + d < w) (i0 : I) (j0 : C) (hi : ρ i0 = a + d)
    (hj : γ j0 = a) :
    N j0 i0 = 0 ∨ ∃ α ∈ othersSubfield w d, N j0 i0 = (markedCapLowerRaw w d - α)⁻¹ := by
  classical
  have hcardIC : Fintype.card I = Fintype.card C := Matrix.square_of_invertible _ _ h1 h2
  have cut0 : sufCount ρ 0 = sufCount γ 0 := by
    rw [← card_ge_eq ρ hρ, ← card_ge_eq γ hγ, Fintype.card_congr (Equiv.subtypeUnivEquiv hρ0),
      Fintype.card_congr (Equiv.subtypeUnivEquiv hγ0), hcardIC]
  have cutT : sufCount ρ ((w : ℤ) + 1) = sufCount γ ((w : ℤ) + 1) := by
    rw [← card_ge_eq ρ hρ, ← card_ge_eq γ hγ]
    have : IsEmpty {i // (w : ℤ) + 1 ≤ ρ i} := ⟨fun ⟨i, h⟩ => by have := hρw i; omega⟩
    have : IsEmpty {j // (w : ℤ) + 1 ≤ γ j} := ⟨fun ⟨j, h⟩ => by have := hγw j; omega⟩
    rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
  have strict : ∀ k, ¬ sufCount ρ k = sufCount γ k → sufCount γ k < sufCount ρ k :=
    fun k hk => lt_of_le_of_ne (sufCount_le ρ γ hρ hγ N h2 k) (fun h => hk h.symm)
  -- the first cut above `a`
  have hneU : ((Finset.Ioc a ((w : ℤ) + 1)).filter
      (fun c => sufCount ρ c = sufCount γ c)).Nonempty :=
    ⟨(w : ℤ) + 1, by simp only [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨by omega, le_rfl⟩, cutT⟩⟩
  set c' := ((Finset.Ioc a ((w : ℤ) + 1)).filter
      (fun c => sufCount ρ c = sufCount γ c)).min' hneU with hc'def
  have hc'mem := Finset.min'_mem _ hneU
  rw [← hc'def] at hc'mem
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hc'mem
  obtain ⟨⟨hac', hc'T⟩, hcut'⟩ := hc'mem
  have hnoneU : ∀ k, a < k → k < c' → ¬ sufCount ρ k = sufCount γ k := by
    intro k hak hkc hk
    have : c' ≤ k := Finset.min'_le _ k (by
      simp only [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨hak, by omega⟩, hk⟩)
    omega
  by_cases hc'a : c' ≤ a + d
  · left
    exact inverse_zero_of_cut ρ γ hρ hγ N h1 h2 hcut' i0 j0 (by omega) (by omega)
  · right
    have hacut : sufCount ρ a = sufCount γ a := by
      by_contra hna
      have hne0 : ((Finset.Icc 0 a).filter (fun c => sufCount ρ c = sufCount γ c)).Nonempty :=
        ⟨0, by simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨le_rfl, ha0⟩, cut0⟩⟩
      set c := ((Finset.Icc 0 a).filter (fun c => sufCount ρ c = sufCount γ c)).max' hne0
        with hcdef
      have hcmem := Finset.max'_mem _ hne0
      rw [← hcdef] at hcmem
      simp only [Finset.mem_filter, Finset.mem_Icc] at hcmem
      obtain ⟨⟨hc0, hca⟩, hcut⟩ := hcmem
      have hca' : c < a := lt_of_le_of_ne hca (fun h => hna (h ▸ hcut))
      have hnone : ∀ k, c < k → k ≤ a → ¬ sufCount ρ k = sufCount γ k := by
        intro k hck hka hk
        have : k ≤ c := Finset.le_max' _ k (by
          simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, hka⟩, hk⟩)
        omega
      have := hspan c c' hcut (by omega) (fun k hk1 hk2 => by
        apply strict
        by_cases hka : k ≤ a
        · exact hnone k hk1 hka
        · exact hnoneU k (by omega) hk2)
      omega
    have hc'eq : c' = a + d + 1 := by
      have := hspan a c' hacut hac' (fun k hk1 hk2 => strict k (hnoneU k hk1 hk2))
      omega
    obtain ⟨i1, j1, hi1, hj1, α, hα, hN⟩ := block_corner_cuts hw ρ γ hρ hγ N h1 h2
      (a := a) (b := a + d) ha0 (by omega) hbw ⟨i0, hi⟩ ⟨j0, hj⟩ hacut
      (by rw [← hc'eq]; exact hcut')
      (fun k hk1 hk2 => strict k (hnoneU k hk1 (by omega)))
    have e1 : i1 = i0 := hρ (by rw [hi1, hi])
    have e2 : j1 = j0 := hγ (by rw [hj1, hj])
    subst e1 e2
    have hba : (a + d) - a = (d : ℤ) := by ring
    rw [hba, Int.toNat_natCast] at hα
    rw [hba] at hN
    exact ⟨α, hα, hN⟩

end

end SkewRestorationBash
