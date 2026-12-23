/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalSpectrumFlags
import Mathlib

/-!
# The terminal spectrum is an affine simplex (`a14renewal:simplex`)

Let `T` be a baseline with input flags `I` and output flags `C` of one size, `w ∉ I`, and `r` the
terminal row with `r_w = 1`.  Every other member `L` of the terminal spectrum has
`P_L = P_T + a_L r`, with the unique column `a_L = P_L e_w`.  The row replacements `D_i(T)` have
input flags `(I ∖ {i}) ∪ {w}` and output flags `C`, and the additions `A_c(T)`, `c ∉ C`, have input
flags `I ∪ {w}` and output flags `C ∪ {c}`.

The `|I|` columns `a_{D_i}` and the `w + 1 - |C|` columns `a_{A_c}` form a basis of `K^{w+1}`, and
the member `T` itself has column zero.  Over a field of characteristic zero, two sums of the same
number of spectrum columns are equal only when they sum the same multiset of members.
-/

open scoped Matrix

namespace SkewRestorationBash

open Finset
open scoped Classical

variable {K : Type*} [Field K] {w : ℕ}

/-- Sums of the same number of members are equal only for equal multisets, when the nonzero
members are linearly independent and the remaining member is zero. -/
theorem multiset_sum_eq_of_li {K V ι : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [Finite ι] (a : ι → V) (t0 : ι) (h0 : a t0 = 0)
    (hli : LinearIndependent K (fun j : {j // j ≠ t0} => a j.1)) (m1 m2 : Multiset ι)
    (hc : Multiset.card m1 = Multiset.card m2) (hs : (m1.map a).sum = (m2.map a).sum) :
    m1 = m2 := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ m : Multiset ι, (m.map a).sum = ∑ j : ι, (m.count j) • a j := by
    intro m
    rw [Finset.sum_multiset_map_count]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    rw [Multiset.count_eq_zero.mpr (by simpa using hj), zero_smul]
  rw [key, key] at hs
  have hcount : ∀ j, j ≠ t0 → m1.count j = m2.count j := by
    have h1 : ∑ j : {j // j ≠ t0}, ((m1.count j.1 : K) - (m2.count j.1 : K)) • a j.1 = 0 := by
      have hsum : ∑ j : ι, ((m1.count j : K) - (m2.count j : K)) • a j = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul]
        rw [hs, sub_self]
      rw [← hsum]
      symm
      rw [← Finset.sum_subtype (Finset.univ.erase t0) (fun j => by simp) (fun j =>
        ((m1.count j : K) - (m2.count j : K)) • a j)]
      rw [Finset.sum_erase _ (by simp [h0])]
    intro j hj
    have := Fintype.linearIndependent_iff.mp hli _ h1 ⟨j, hj⟩
    have h2 : (m1.count j : K) = (m2.count j : K) := sub_eq_zero.mp this
    exact_mod_cast h2
  have ht0 : m1.count t0 = m2.count t0 := by
    have e1 := Multiset.sum_count_eq_card (s := (Finset.univ : Finset ι)) (m := m1) (by simp)
    have e2 := Multiset.sum_count_eq_card (s := (Finset.univ : Finset ι)) (m := m2) (by simp)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)] at e1 e2
    have : ∑ j ∈ Finset.univ.erase t0, m1.count j = ∑ j ∈ Finset.univ.erase t0, m2.count j :=
      Finset.sum_congr rfl fun j hj => hcount j (Finset.ne_of_mem_erase hj)
    omega
  exact Multiset.ext.mpr fun j => by
    by_cases hj : j = t0
    · subst hj; exact ht0
    · exact hcount j hj

/-- The column of a member of the spectrum is its last column `P_L e_w`, because `P_T e_w = 0` and
`r_w = 1`. -/
theorem spectrum_column_eq_last (T L : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (a r : Fin (w + 1) → K) (hL : ∀ x y, L x y = T x y + a x * r y)
    (hr : r (Fin.last w) = 1) (hTlast : Fin.last w ∉ inFlags T) (x : Fin (w + 1)) :
    a x = L x (Fin.last w) := by
  have hTl : T x (Fin.last w) = 0 := by
    by_contra h
    exact hTlast (mem_inFlags.mpr ⟨x, h⟩)
  rw [hL, hTl, hr]; ring

/-- The `|I|` columns of the row replacements and the `w + 1 - |C|` columns of the additions of the
terminal spectrum of `T` are linearly independent, when the nonzero columns of `P_T` are. -/
theorem terminal_simplex_independent (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (r : Fin (w + 1) → K) (hr : r (Fin.last w) = 1) (hTlast : Fin.last w ∉ inFlags T)
    (hind : LinearIndependent K (fun i : ↥(inFlags T) => fun x => T x i.1))
    (aD : ↥(inFlags T) → Fin (w + 1) → K)
    (LD : ↥(inFlags T) → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hLD : ∀ i x y, LD i x y = T x y + aD i x * r y)
    (hDin : ∀ i, inFlags (LD i) = insert (Fin.last w) ((inFlags T).erase i.1))
    (hDout : ∀ i, outFlags (LD i) = outFlags T)
    (aA : ↥(outFlags T)ᶜ → Fin (w + 1) → K)
    (LA : ↥(outFlags T)ᶜ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hLA : ∀ c x y, LA c x y = T x y + aA c x * r y)
    (hAout : ∀ c, outFlags (LA c) = insert c.1 (outFlags T)) :
    LinearIndependent K (Sum.elim aD aA) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- the entries of each column
  have hAcol : ∀ c x, aA c x = LA c x (Fin.last w) := fun c x =>
    spectrum_column_eq_last T (LA c) (aA c) r (hLA c) hr hTlast x
  have hDcol : ∀ i x, aD i x = LD i x (Fin.last w) := fun i x =>
    spectrum_column_eq_last T (LD i) (aD i) r (hLD i) hr hTlast x
  have hrow0 : ∀ (M : Matrix (Fin (w + 1)) (Fin (w + 1)) K) x, x ∉ outFlags M →
      ∀ y, M x y = 0 := by
    intro M x hx y
    by_contra h
    exact hx (mem_outFlags.mpr ⟨y, h⟩)
  have hc0 : ∀ c : ↥(outFlags T)ᶜ, c.1 ∉ outFlags T := fun c => Finset.mem_compl.mp c.2
  -- the row-replacement columns are supported on the outputs of `T`
  have hDsupp : ∀ i x, x ∉ outFlags T → aD i x = 0 := by
    intro i x hx
    rw [hDcol]
    exact hrow0 _ x (by rw [hDout]; exact hx) _
  -- the addition columns are supported on the outputs of `T` and one new coordinate
  have hAsupp : ∀ c x, x ∉ outFlags T → x ≠ c.1 → aA c x = 0 := by
    intro c x hx hxc
    rw [hAcol]
    refine hrow0 _ x ?_ _
    rw [hAout]
    simp only [Finset.mem_insert, not_or]
    exact ⟨hxc, hx⟩
  -- the new coordinate of an addition column is nonzero
  have hAnew : ∀ c, aA c c.1 ≠ 0 := by
    intro c h
    have hmem : c.1 ∈ outFlags (LA c) := by rw [hAout]; exact Finset.mem_insert_self _ _
    obtain ⟨y, hy⟩ := mem_outFlags.mp hmem
    apply hy
    have hTc : T c.1 y = 0 := by
      by_contra h'
      exact hc0 c (mem_outFlags.mpr ⟨y, h'⟩)
    rw [hLA, hTc, h]; ring
  -- the addition coefficients vanish
  have hgA : ∀ c, g (Sum.inr c) = 0 := by
    intro c0
    have h1 := congrFun hg c0.1
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [Finset.sum_eq_zero (fun i _ => by rw [hDsupp i c0.1 (hc0 c0), mul_zero]), zero_add,
      Finset.sum_eq_single c0] at h1
    · exact (mul_eq_zero.mp h1).resolve_right (hAnew c0)
    · intro c _ hc
      rw [hAsupp c c0.1 (hc0 c0) (fun h => hc (Subtype.ext h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- the row-replacement columns are rescaled columns of `P_T`
  have hrel : ∀ i, r i.1 ≠ 0 ∧ aD i = (-(r i.1)⁻¹) • (fun x => T x i.1) := by
    intro i
    have hiL : i.1 ∉ inFlags (LD i) := by
      rw [hDin]
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hTlast (h ▸ i.2)
      · exact Finset.notMem_erase _ _ h
    have hcol : ∀ x, T x i.1 + aD i x * r i.1 = 0 := fun x => by
      by_contra h
      exact hiL (mem_inFlags.mpr ⟨x, by rw [hLD]; exact h⟩)
    have hr0 : r i.1 ≠ 0 := by
      intro h
      obtain ⟨x, hx⟩ := mem_inFlags.mp i.2
      apply hx
      have := hcol x
      rw [h, mul_zero, add_zero] at this
      exact this
    refine ⟨hr0, ?_⟩
    funext x
    have := hcol x
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  have hgD : ∀ i, g (Sum.inl i) = 0 := by
    have h1 : ∑ i, (g (Sum.inl i) * (-(r i.1)⁻¹)) • (fun x => T x i.1) = 0 := by
      have h2 := hg
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hgA, zero_smul,
        Finset.sum_const_zero, add_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hrel i).2, smul_smul]
    intro i
    have := Fintype.linearIndependent_iff.mp hind _ h1 i
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (inv_eq_zero.mp (neg_eq_zero.mp h)) (hrel i).1
  intro j
  rcases j with i | c
  · exact hgD i
  · exact hgA c

/-- The baseline `T` has the column zero `a_T = P_T e_w = 0`. -/
theorem spectrum_base_column_zero (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hTlast : Fin.last w ∉ inFlags T) (x : Fin (w + 1)) : T x (Fin.last w) = 0 := by
  by_contra h
  exact hTlast (mem_inFlags.mpr ⟨x, h⟩)

/-- **The simplex basis** (`a14renewal:simplex`, first part).  The `w + 1` nonzero columns of the
terminal spectrum form a basis of `K^{w+1}`. -/
theorem terminal_simplex_basis (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (r : Fin (w + 1) → K) (hr : r (Fin.last w) = 1) (hTlast : Fin.last w ∉ inFlags T)
    (hTsq : (inFlags T).card = (outFlags T).card)
    (hind : LinearIndependent K (fun i : ↥(inFlags T) => fun x => T x i.1))
    (aD : ↥(inFlags T) → Fin (w + 1) → K)
    (LD : ↥(inFlags T) → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hLD : ∀ i x y, LD i x y = T x y + aD i x * r y)
    (hDin : ∀ i, inFlags (LD i) = insert (Fin.last w) ((inFlags T).erase i.1))
    (hDout : ∀ i, outFlags (LD i) = outFlags T)
    (aA : ↥(outFlags T)ᶜ → Fin (w + 1) → K)
    (LA : ↥(outFlags T)ᶜ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hLA : ∀ c x y, LA c x y = T x y + aA c x * r y)
    (hAout : ∀ c, outFlags (LA c) = insert c.1 (outFlags T)) :
    LinearIndependent K (Sum.elim aD aA) ∧
      Fintype.card (↥(inFlags T) ⊕ ↥(outFlags T)ᶜ) = w + 1 ∧
      Submodule.span K (Set.range (Sum.elim aD aA)) = ⊤ := by
  have hli := terminal_simplex_independent T r hr hTlast hind aD LD hLD hDin hDout aA LA hLA hAout
  have hcard : Fintype.card (↥(inFlags T) ⊕ ↥(outFlags T)ᶜ) = w + 1 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Finset.card_compl, hTsq,
      Fintype.card_fin]
    have : (outFlags T).card ≤ w + 1 := by
      simpa using Finset.card_le_univ (outFlags T)
    omega
  refine ⟨hli, hcard, ?_⟩
  have : Nonempty (↥(inFlags T) ⊕ ↥(outFlags T)ᶜ) := by
    rw [← Fintype.card_pos_iff, hcard]; omega
  exact hli.span_eq_top_of_card_eq_finrank (by rw [hcard]; simp)

/-- The members of the terminal spectrum: the baseline `T` (`none`), the row replacements and the
additions. -/
abbrev SpectrumIdx (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :=
  Option (↥(inFlags T) ⊕ ↥(outFlags T)ᶜ)

/-- The column `a_A` of a member of the spectrum, with `a_T = 0`. -/
def spectrumColumn {T : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (aD : ↥(inFlags T) → Fin (w + 1) → K) (aA : ↥(outFlags T)ᶜ → Fin (w + 1) → K) :
    SpectrumIdx T → Fin (w + 1) → K
  | none => 0
  | some s => Sum.elim aD aA s

/-- **Equal sums of spectrum columns** (`a14renewal:simplex`, second part).  Over a field of
characteristic zero, two sums of spectrum columns with the same number of summands are equal only
when they sum the same multiset of literal spectrum members. -/
theorem terminal_simplex_multiset [CharZero K] (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (aD : ↥(inFlags T) → Fin (w + 1) → K) (aA : ↥(outFlags T)ᶜ → Fin (w + 1) → K)
    (hli : LinearIndependent K (Sum.elim aD aA)) (m₁ m₂ : Multiset (SpectrumIdx T))
    (hc : Multiset.card m₁ = Multiset.card m₂)
    (hs : (m₁.map (spectrumColumn aD aA)).sum = (m₂.map (spectrumColumn aD aA)).sum) :
    m₁ = m₂ := by
  refine multiset_sum_eq_of_li (K := K) (spectrumColumn aD aA) none rfl ?_ m₁ m₂ hc hs
  have e : (fun j : {j : SpectrumIdx T // j ≠ none} => spectrumColumn aD aA j.1) =
      Sum.elim aD aA ∘ fun j => (Option.get j.1 (Option.ne_none_iff_isSome.mp j.2)) := by
    funext j
    obtain ⟨_ | s, hj⟩ := j
    · exact absurd rfl hj
    · rfl
  have inj : Function.Injective
      (fun j : {j : SpectrumIdx T // j ≠ none} =>
        Option.get j.1 (Option.ne_none_iff_isSome.mp j.2)) := by
    intro j k hjk
    obtain ⟨_ | s, hj⟩ := j
    · exact absurd rfl hj
    obtain ⟨_ | t, hk⟩ := k
    · exact absurd rfl hk
    exact Subtype.ext (congrArg some hjk)
  rw [e]
  exact LinearIndependent.comp hli _ inj

end SkewRestorationBash
