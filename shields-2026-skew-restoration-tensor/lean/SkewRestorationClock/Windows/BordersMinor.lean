/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersMinor.lean (border matching and window readout)
import Mathlib

/-!
# Sorted minors of a lower triangular array

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): "This localization follows from triangularity on the intervening cuts."

For an array `m : ℕ → ℕ → R` with `m ρ c = 0` for `ρ < c`, `bd m S T` is the determinant of the
square submatrix with rows `S` and columns `T`, both listed in increasing order (zero when the
cardinalities differ).

* `bd_cut`: if a position `t` splits the rows and the columns into parts of equal sizes, the minor
  is the product of the minors below and above `t`.
* `bd_eq_zero_of_cut`: if more rows than columns lie below `t`, the minor vanishes.
* `bd_eq_sign_mul_det`: the minor is `±1` times the determinant of the same array in any other
  indexing of the rows and columns.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open Matrix Finset

section Minor

variable {R : Type*} [CommRing R]

/-- **The sorted minor** of `m` with row set `S` and column set `T`. -/
noncomputable def bd (m : ℕ → ℕ → R) (S T : Finset ℕ) : R :=
  if h : S.card = T.card then
    (Matrix.of fun (i j : Fin S.card) =>
      m (S.orderEmbOfFin rfl i) (T.orderEmbOfFin h.symm j)).det
  else 0

theorem bd_eq_det (m : ℕ → ℕ → R) {S T : Finset ℕ} {n : ℕ} (hS : S.card = n) (hT : T.card = n) :
    bd m S T = (Matrix.of fun (i j : Fin n) =>
      m (S.orderEmbOfFin hS i) (T.orderEmbOfFin hT j)).det := by
  subst hS
  unfold bd
  split_ifs with h
  · rfl
  · exact absurd hT.symm h

theorem bd_empty (m : ℕ → ℕ → R) : bd m ∅ ∅ = 1 := by
  rw [bd_eq_det m (n := 0) rfl rfl]
  exact Matrix.det_isEmpty

theorem bd_of_card_ne (m : ℕ → ℕ → R) {S T : Finset ℕ} (h : S.card ≠ T.card) : bd m S T = 0 := by
  unfold bd
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- The minor of an array listed by strictly increasing enumerations. -/
theorem bd_of_enum (m : ℕ → ℕ → R) {k : ℕ} (r c : Fin k → ℕ) (hr : StrictMono r)
    (hc : StrictMono c) :
    bd m (univ.image r) (univ.image c) = (Matrix.of fun (i j : Fin k) => m (r i) (c j)).det := by
  have hS : (univ.image r).card = k := by
    rw [card_image_of_injective _ hr.injective, card_univ, Fintype.card_fin]
  have hT : (univ.image c).card = k := by
    rw [card_image_of_injective _ hc.injective, card_univ, Fintype.card_fin]
  rw [bd_eq_det m hS hT]
  rw [← Finset.orderEmbOfFin_unique hS (fun x => mem_image_of_mem _ (mem_univ _)) hr,
    ← Finset.orderEmbOfFin_unique hT (fun x => mem_image_of_mem _ (mem_univ _)) hc]

/-- Pulling a ring homomorphism through a sorted minor. -/
theorem map_bd {R' : Type*} [CommRing R'] (φ : R →+* R') (m : ℕ → ℕ → R) (S T : Finset ℕ) :
    φ (bd m S T) = bd (fun a b => φ (m a b)) S T := by
  unfold bd
  split_ifs with h
  · rw [RingHom.map_det]
    congr 1
  · exact map_zero φ

end Minor

section Cut

variable {R : Type*} [CommRing R]

theorem det_split (m : ℕ → ℕ → R) {k₁ k₂ : ℕ} (r c : Fin (k₁ + k₂) → ℕ)
    (h : ∀ i j : Fin (k₁ + k₂), i.val < k₁ → k₁ ≤ j.val → m (r i) (c j) = 0) :
    (Matrix.of fun i j => m (r i) (c j)).det =
      (Matrix.of fun (i j : Fin k₁) => m (r (Fin.castAdd k₂ i)) (c (Fin.castAdd k₂ j))).det *
      (Matrix.of fun (i j : Fin k₂) => m (r (Fin.natAdd k₁ i)) (c (Fin.natAdd k₁ j))).det := by
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := k₁) (n := k₂))]
  have : ((Matrix.of fun i j => m (r i) (c j)).submatrix finSumFinEquiv finSumFinEquiv) =
      Matrix.fromBlocks
        (Matrix.of fun (i j : Fin k₁) => m (r (Fin.castAdd k₂ i)) (c (Fin.castAdd k₂ j)))
        0
        (Matrix.of fun (i : Fin k₂) (j : Fin k₁) => m (r (Fin.natAdd k₁ i)) (c (Fin.castAdd k₂ j)))
        (Matrix.of fun (i j : Fin k₂) => m (r (Fin.natAdd k₁ i)) (c (Fin.natAdd k₁ j))) := by
    ext (i | i) (j | j)
    · simp
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      exact h _ _ (by simp) (by simp)
    · simp
    · simp
  rw [this, Matrix.det_fromBlocks_zero₁₂]

theorem strictMono_append {k₁ k₂ : ℕ} (r₁ : Fin k₁ → ℕ) (r₂ : Fin k₂ → ℕ) (t : ℕ)
    (h₁ : StrictMono r₁) (h₂ : StrictMono r₂) (hl : ∀ i, r₁ i < t) (hh : ∀ i, t ≤ r₂ i) :
    StrictMono (Fin.append r₁ r₂) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact h₁ (Fin.lt_def.2 (by have := Fin.lt_def.1 hij; simpa using this))
    | right j =>
      simp only [Fin.append_left, Fin.append_right]
      exact lt_of_lt_of_le (hl i) (hh j)
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      exfalso
      have h1 : (Fin.natAdd k₁ i).val < (Fin.castAdd k₂ j).val := hij
      simp at h1
      omega
    | right j =>
      simp only [Fin.append_right]
      exact h₂ (Fin.lt_def.2 (by have := Fin.lt_def.1 hij; simpa using this))

/-- **A cut splits a sorted minor.**  If the rows and columns below `t` are equally many and the
array vanishes from a row below `t` to a column at or above `t`, the minor is the product of the
minors below and at or above `t`. -/
theorem bd_cut (m : ℕ → ℕ → R) (S T : Finset ℕ) (t : ℕ)
    (hm : ∀ ρ c, ρ < t → t ≤ c → m ρ c = 0) (hST : S.card = T.card)
    (hlow : (S.filter (· < t)).card = (T.filter (· < t)).card) :
    bd m S T = bd m (S.filter (· < t)) (T.filter (· < t)) *
      bd m (S.filter (t ≤ ·)) (T.filter (t ≤ ·)) := by
  set S₁ := S.filter (· < t) with hS₁
  set S₂ := S.filter (t ≤ ·) with hS₂
  set T₁ := T.filter (· < t) with hT₁
  set T₂ := T.filter (t ≤ ·) with hT₂
  have hSsplit : S₁.card + S₂.card = S.card := by
    rw [hS₁, hS₂, ← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hx; rcases lt_or_ge x t with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    · rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [mem_filter] at h1 h2
      omega
  have hTsplit : T₁.card + T₂.card = T.card := by
    rw [hT₁, hT₂, ← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hx; rcases lt_or_ge x t with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    · rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [mem_filter] at h1 h2
      omega
  have h2card : S₂.card = T₂.card := by omega
  rw [bd_eq_det m (S := S₁) (T := T₁) rfl hlow.symm,
    bd_eq_det m (S := S₂) (T := T₂) rfl h2card.symm]
  have hSk : S.card = S₁.card + S₂.card := hSsplit.symm
  have hTk : T.card = S₁.card + S₂.card := by omega
  rw [bd_eq_det m hSk hTk]
  have hr₁ : ∀ i, S₁.orderEmbOfFin rfl i < t := fun i => by
    have := Finset.orderEmbOfFin_mem S₁ rfl i
    simp only [hS₁, mem_filter] at this
    exact this.2
  have hr₂ : ∀ i, t ≤ S₂.orderEmbOfFin rfl i := fun i => by
    have := Finset.orderEmbOfFin_mem S₂ rfl i
    simp only [hS₂, mem_filter] at this
    exact this.2
  have hc₁ : ∀ i, T₁.orderEmbOfFin hlow.symm i < t := fun i => by
    have := Finset.orderEmbOfFin_mem T₁ hlow.symm i
    simp only [hT₁, mem_filter] at this
    exact this.2
  have hc₂ : ∀ i, t ≤ T₂.orderEmbOfFin h2card.symm i := fun i => by
    have := Finset.orderEmbOfFin_mem T₂ h2card.symm i
    simp only [hT₂, mem_filter] at this
    exact this.2
  have hrmono := strictMono_append (S₁.orderEmbOfFin rfl) (S₂.orderEmbOfFin rfl) t
    (S₁.orderEmbOfFin rfl).strictMono (S₂.orderEmbOfFin rfl).strictMono hr₁ hr₂
  have hcmono := strictMono_append (T₁.orderEmbOfFin hlow.symm) (T₂.orderEmbOfFin h2card.symm) t
    (T₁.orderEmbOfFin hlow.symm).strictMono (T₂.orderEmbOfFin h2card.symm).strictMono hc₁ hc₂
  have hrmem : ∀ i, Fin.append (S₁.orderEmbOfFin rfl) (S₂.orderEmbOfFin rfl) i ∈ S := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      have := Finset.orderEmbOfFin_mem S₁ rfl i
      exact (mem_filter.1 this).1
    | right i =>
      simp only [Fin.append_right]
      have := Finset.orderEmbOfFin_mem S₂ rfl i
      exact (mem_filter.1 this).1
  have hcmem : ∀ i,
      Fin.append (T₁.orderEmbOfFin hlow.symm) (T₂.orderEmbOfFin h2card.symm) i ∈ T := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      have := Finset.orderEmbOfFin_mem T₁ hlow.symm i
      exact (mem_filter.1 this).1
    | right i =>
      simp only [Fin.append_right]
      have := Finset.orderEmbOfFin_mem T₂ h2card.symm i
      exact (mem_filter.1 this).1
  have hre := Finset.orderEmbOfFin_unique hSk hrmem hrmono
  have hce := Finset.orderEmbOfFin_unique hTk hcmem hcmono
  rw [← hre, ← hce]
  rw [det_split m (k₁ := S₁.card) (k₂ := S₂.card)]
  · simp only [Fin.append_left, Fin.append_right]
  · intro i j hi hj
    have hi' : i = Fin.castAdd S₂.card ⟨i.val, hi⟩ := by ext; simp
    have hj' : j = Fin.natAdd S₁.card ⟨j.val - S₁.card, by omega⟩ := by ext; simp; omega
    rw [hi', hj']
    simp only [Fin.append_left, Fin.append_right]
    exact hm _ _ (hr₁ _) (hc₂ _)

/-- **Too many rows below a cut kill the minor.** -/
theorem bd_eq_zero_of_cut (m : ℕ → ℕ → R) (S T : Finset ℕ) (t : ℕ)
    (hm : ∀ ρ c, ρ < t → t ≤ c → m ρ c = 0)
    (h : (T.filter (· < t)).card < (S.filter (· < t)).card) : bd m S T = 0 := by
  by_cases hST : S.card = T.card
  swap
  · exact bd_of_card_ne m hST
  set n := S.card with hn
  have hT : T.card = n := hST.symm
  rw [bd_eq_det m rfl hT, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hI : (univ.filter fun i : Fin n => S.orderEmbOfFin rfl i < t).card =
      (S.filter (· < t)).card := by
    rw [← card_image_of_injective (univ.filter fun i : Fin n => S.orderEmbOfFin rfl i < t)
      (S.orderEmbOfFin rfl).injective]
    congr 1
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, hi⟩
    · rintro ⟨hx, hxt⟩
      have : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, hxt, rfl⟩
  have hJ : (univ.filter fun j : Fin n => T.orderEmbOfFin hT j < t).card =
      (T.filter (· < t)).card := by
    rw [← card_image_of_injective (univ.filter fun j : Fin n => T.orderEmbOfFin hT j < t)
      (T.orderEmbOfFin hT).injective]
    congr 1
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, hi⟩
    · rintro ⟨hx, hxt⟩
      have : x ∈ Set.range (T.orderEmbOfFin hT) := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, hxt, rfl⟩
  rw [← hI, ← hJ] at h
  obtain ⟨i, hi, hj⟩ : ∃ i ∈ univ.filter (fun i : Fin n => S.orderEmbOfFin rfl i < t),
      σ.symm i ∉ univ.filter (fun j : Fin n => T.orderEmbOfFin hT j < t) := by
    by_contra hno
    push Not at hno
    have := Finset.card_le_card_of_injOn (s := univ.filter fun i : Fin n =>
      S.orderEmbOfFin rfl i < t) (t := univ.filter fun j : Fin n => T.orderEmbOfFin hT j < t)
      (fun i => σ.symm i) (fun i hi => hno i hi) (fun a _ b _ hab => σ.symm.injective hab)
    omega
  have hz : (Matrix.of fun (i j : Fin n) => m (S.orderEmbOfFin rfl i) (T.orderEmbOfFin hT j))
      (σ (σ.symm i)) (σ.symm i) = 0 := by
    simp only [Matrix.of_apply, Equiv.apply_symm_apply]
    simp only [mem_filter, mem_univ, true_and, not_lt] at hi hj
    exact hm _ _ hi hj
  have : ∏ x : Fin n, (Matrix.of fun (i j : Fin n) =>
      m (S.orderEmbOfFin rfl i) (T.orderEmbOfFin hT j)) (σ x) x = 0 :=
    Finset.prod_eq_zero (i := σ.symm i) (mem_univ _) (by simpa using hz)
  rw [this, smul_zero]

end Cut

section Reindex

variable {R : Type*} [CommRing R]

/-- **A sorted minor is a signed determinant in any other indexing.** -/
theorem bd_eq_sign_mul_det {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ → ℕ → R)
    (S T : Finset ℕ) (rr cc : ι → ℕ) (hr : Function.Injective rr) (hc : Function.Injective cc)
    (hrS : ∀ i, rr i ∈ S) (hcT : ∀ i, cc i ∈ T) (hSc : S.card = Fintype.card ι)
    (hTc : T.card = Fintype.card ι) :
    ∃ s : ℤˣ, bd m S T = (s : R) * (Matrix.of fun i j => m (rr i) (cc j)).det := by
  set n := Fintype.card ι with hn
  have hSn : S.card = n := hSc
  have hTn : T.card = n := hTc
  -- the sorting equivalences
  have hσ : ∃ σ : ι ≃ Fin n, ∀ i, S.orderEmbOfFin hSn (σ i) = rr i := by
    let f : ι → Fin n := fun i => (S.orderIsoOfFin hSn).symm ⟨rr i, hrS i⟩
    have hf : ∀ i, S.orderEmbOfFin hSn (f i) = rr i := fun i => by
      have := (S.orderIsoOfFin hSn).apply_symm_apply ⟨rr i, hrS i⟩
      exact congrArg Subtype.val this
    have hinj : Function.Injective f := fun i j hij => hr (by rw [← hf i, ← hf j, hij])
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hinj, by simp [hn]⟩
    exact ⟨Equiv.ofBijective f hbij, hf⟩
  have hτ : ∃ τ : ι ≃ Fin n, ∀ i, T.orderEmbOfFin hTn (τ i) = cc i := by
    let f : ι → Fin n := fun i => (T.orderIsoOfFin hTn).symm ⟨cc i, hcT i⟩
    have hf : ∀ i, T.orderEmbOfFin hTn (f i) = cc i := fun i => by
      have := (T.orderIsoOfFin hTn).apply_symm_apply ⟨cc i, hcT i⟩
      exact congrArg Subtype.val this
    have hinj : Function.Injective f := fun i j hij => hc (by rw [← hf i, ← hf j, hij])
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hinj, by simp [hn]⟩
    exact ⟨Equiv.ofBijective f hbij, hf⟩
  obtain ⟨σ, hσ⟩ := hσ
  obtain ⟨τ, hτ⟩ := hτ
  set N : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
    m (S.orderEmbOfFin hSn i) (T.orderEmbOfFin hTn j) with hN
  have hG : (Matrix.of fun i j => m (rr i) (cc j)) = N.submatrix σ τ := by
    ext i j
    simp [hN, hσ, hτ]
  have hstep : N.submatrix σ τ = (N.submatrix σ σ).submatrix id (τ.trans σ.symm) := by
    ext i j
    simp
  refine ⟨(Equiv.Perm.sign (τ.trans σ.symm))⁻¹, ?_⟩
  have hdet : (Matrix.of fun i j => m (rr i) (cc j)).det =
      ((Equiv.Perm.sign (τ.trans σ.symm) : ℤˣ) : R) * N.det := by
    rw [hG, hstep, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  have hu : (((Equiv.Perm.sign (τ.trans σ.symm))⁻¹ : ℤˣ) : R) *
      ((Equiv.Perm.sign (τ.trans σ.symm) : ℤˣ) : R) = 1 := by
    have h := congrArg (fun u : ℤˣ => ((u : ℤ) : R))
      (inv_mul_cancel (Equiv.Perm.sign (τ.trans σ.symm)))
    simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using h
  rw [bd_eq_det m hSn hTn, hdet, ← mul_assoc, hu, one_mul]

end Reindex

end SkewRestorationClock.Windows
