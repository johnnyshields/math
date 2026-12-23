-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/TopFeas.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/TopFeas.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/TopFeas.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Frame
import SkewRibbonPeriod.Coincident.Clock.Feas
import SkewRibbonPeriod.Reduction.SeamFibers
import SkewRibbonPeriod.Reduction.SeamSource

/-!
# Feasibility of the private blocks, and the band-preserving split

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "every private block ... is nonzero".

* `feas_private_window`: over a height-one floor and a positive window, the residues of the rows
  of a private band and the residues of its columns form a feasible pair (`win_dom`).
* `det_split_exposed`: the determinant of the top matrix is `±` the marked block times the
  private diagonal blocks, in a pairing `e` that preserves the band of every index.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Matrix

section Window

variable {m : ℕ}

/-- The rows of the window of private band `b`, residues. -/
def privRes (ρ : Fin m → ℕ) (g u b : ℕ) : Finset ℤ :=
  (univ.filter fun i => ¬ ρ i % g ≤ u ∧ ρ i / g = b).image fun i => ((ρ i % g : ℕ) : ℤ)

theorem privRes_inj (ρ : Fin m → ℕ) (g u b : ℕ) (hρ : Function.Injective ρ)
    {i j : Fin m} (hi : ¬ ρ i % g ≤ u ∧ ρ i / g = b) (hj : ¬ ρ j % g ≤ u ∧ ρ j / g = b)
    (h : ((ρ i % g : ℕ) : ℤ) = ((ρ j % g : ℕ) : ℤ)) : i = j := by
  apply hρ
  have h1 := Nat.div_add_mod (ρ i) g
  have h2 := Nat.div_add_mod (ρ j) g
  rw [hi.2] at h1
  rw [hj.2] at h2
  have : ρ i % g = ρ j % g := by exact_mod_cast h
  omega

theorem privRes_card (ρ : Fin m → ℕ) (g u b : ℕ) (hρ : Function.Injective ρ) :
    (privRes ρ g u b).card = (univ.filter fun i => ¬ ρ i % g ≤ u ∧ ρ i / g = b).card := by
  unfold privRes
  refine Finset.card_image_of_injOn fun i hi j hj h => ?_
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hj
  exact privRes_inj ρ g u b hρ hi hj h

theorem card_filter_privRes (ρ : Fin m → ℕ) (g u b : ℕ) (hρ : Function.Injective ρ) (x : ℤ) :
    ((privRes ρ g u b).filter fun y => x ≤ y).card =
      (univ.filter fun i => (¬ ρ i % g ≤ u ∧ ρ i / g = b) ∧ x ≤ ((ρ i % g : ℕ) : ℤ)).card := by
  unfold privRes
  rw [Finset.filter_image, Finset.card_image_of_injOn, Finset.filter_filter]
  intro i hi j hj h
  have hi' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1).2
  have hj' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1).2
  exact privRes_inj ρ g u b hρ hi' hj' h

/-- **Residues of a private band are a feasible pair.** -/
theorem feas_private_window (ρ κ : Fin m → ℕ) {g u b : ℕ} (hu : u < g)
    (hρ : Function.Injective ρ) (hκ : Function.Injective κ)
    (h1 : hgtN ρ κ (u + b * g) = 1) (h2 : hgtN ρ κ ((b + 1) * g - 1) = 1)
    (hpos : ∀ t, u + b * g ≤ t → t ≤ (b + 1) * g - 1 → 1 ≤ hgtN ρ κ t) :
    Feas (privRes ρ g u b) (privRes κ g u b) := by
  have hg : 0 < g := by omega
  have hlh : u + b * g ≤ (b + 1) * g - 1 := by
    have : (b + 1) * g = b * g + g := by ring
    omega
  have hW : ∀ f : Fin m → ℕ, (univ.filter fun i => ¬ f i % g ≤ u ∧ f i / g = b) =
      univ.filter fun i => u + b * g < f i ∧ f i ≤ (b + 1) * g - 1 := fun f => by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [private_window_iff hu, Nat.add_comm u (b * g)]
  have hN : (univ.filter fun i => ¬ ρ i % g ≤ u ∧ ρ i / g = b).card =
      (univ.filter fun j => ¬ κ j % g ≤ u ∧ κ j / g = b).card := by
    rw [hW, hW]
    have := win_card ρ κ hlh
    rw [h1, h2] at this
    omega
  refine ⟨by rw [privRes_card κ g u b hκ, privRes_card ρ g u b hρ, hN], fun x => ?_⟩
  rw [card_filter_privRes κ g u b hκ, card_filter_privRes ρ g u b hρ]
  have hc : ∀ (f : Fin m → ℕ), Function.Injective f →
      (univ.filter fun i => (¬ f i % g ≤ u ∧ f i / g = b) ∧ x ≤ ((f i % g : ℕ) : ℤ)).card +
        (univ.filter fun i => (¬ f i % g ≤ u ∧ f i / g = b) ∧ ¬ x ≤ ((f i % g : ℕ) : ℤ)).card =
        (univ.filter fun i => ¬ f i % g ≤ u ∧ f i / g = b).card := fun f _ => by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
    · rw [Finset.disjoint_filter]; intro i _ h h'; exact h'.2 h.2
  have c1 := hc ρ hρ
  have c2 := hc κ hκ
  suffices hlow : (univ.filter fun i => (¬ ρ i % g ≤ u ∧ ρ i / g = b) ∧
      ¬ x ≤ ((ρ i % g : ℕ) : ℤ)).card ≤
      (univ.filter fun i => (¬ κ i % g ≤ u ∧ κ i / g = b) ∧
        ¬ x ≤ ((κ i % g : ℕ) : ℤ)).card by omega
  rcases le_or_gt x 0 with hx | hx
  · have e : (univ.filter fun i => (¬ ρ i % g ≤ u ∧ ρ i / g = b) ∧
        ¬ x ≤ ((ρ i % g : ℕ) : ℤ)) = ∅ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_not]
      intro _; have : (0 : ℤ) ≤ ((ρ i % g : ℕ) : ℤ) := by positivity
      omega
    rw [e]; exact Nat.zero_le _
  · obtain ⟨x', rfl⟩ : ∃ x' : ℕ, x = (x' : ℤ) + 1 := ⟨(x - 1).toNat, by omega⟩
    have key : ∀ f : Fin m → ℕ, (univ.filter fun i => (¬ f i % g ≤ u ∧ f i / g = b) ∧
        ¬ ((x' : ℤ) + 1) ≤ ((f i % g : ℕ) : ℤ)) =
        univ.filter fun i => (u + b * g < f i ∧ f i ≤ (b + 1) * g - 1) ∧ f i ≤ b * g + x' :=
      fun f => by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      have hiff := private_window_iff (g := g) (u := u) (a := b) (m := f i) hu
      have h3 := Nat.div_add_mod (f i) g
      have e3 : (b + 1) * g = b * g + g := by ring
      have e4 : u + b * g = b * g + u := by ring
      have hm := Nat.mod_lt (f i) hg
      have e5 : g * b = b * g := by ring
      constructor
      · rintro ⟨hh, h5⟩
        have hq := hh.2
        rw [hq] at h3
        have := hiff.mp hh
        rw [e4]
        refine ⟨⟨this.1, this.2⟩, ?_⟩
        omega
      · rintro ⟨hh, h5⟩
        rw [e4] at hh
        have hq : f i / g = b := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hq] at h3
        refine ⟨hiff.mpr hh, by omega⟩
    rw [key ρ, key κ]
    have hd := win_dom ρ κ (lo := u + b * g) (hi := (b + 1) * g - 1) h1 hpos (b * g + x')
    exact hd

end Window

section Split

variable {K : Type*} [Field K] {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
  [DecidableEq C]

/-- **The marked/private split, with the pairing exposed.**  The determinant of the top matrix is
`±` the marked block times the private diagonal blocks, in a band-preserving pairing. -/
theorem det_split_exposed (g u L : ℕ) (hg : 0 < g) (lo x : ℕ → K) (ρ : R → ℕ) (κ : C → ℕ)
    (hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L) (hbdκ : ∀ j, ¬ κ j % g ≤ u → κ j / g < L)
    (hmk : (Finset.univ.filter fun i => ρ i % g ≤ u).card =
      (Finset.univ.filter fun j => κ j % g ≤ u).card)
    (hpr : ∀ a < L, (Finset.univ.filter fun i => ¬ ρ i % g ≤ u ∧ ρ i / g = a).card =
      (Finset.univ.filter fun j => ¬ κ j % g ≤ u ∧ κ j / g = a).card)
    (e₀ : R ≃ C) :
    ∃ (e : R ≃ C) (ε : K), (ε = 1 ∨ ε = -1) ∧
      (∀ i, splitBand g u L κ (e i) = splitBand g u L ρ i) ∧
      ((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).submatrix id e₀).det =
        ε * (((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).submatrix id e).toSquareBlock
            (splitBand g u L ρ) (Fin.last L)).det *
          ∏ k : Fin L, (((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).submatrix id e).toSquareBlock
            (splitBand g u L ρ) k.castSucc).det := by
  classical
  obtain ⟨e, he⟩ : ∃ e : R ≃ C, ∀ i, splitBand g u L κ (e i) = splitBand g u L ρ i := by
    refine ⟨Equiv.ofFiberEquiv (f := splitBand g u L ρ) (g := splitBand g u L κ)
      fun k => Fintype.equivOfCardEq (band_card_eq g u L ρ κ hmk hpr hbdρ hbdκ k),
      fun i => Equiv.ofFiberEquiv_map _ i⟩
  set A : Matrix R C K := Matrix.of fun i j => topE g u lo x (ρ i) (κ j) with hA
  have hz : ∀ i j, splitBand g u L ρ j < splitBand g u L ρ i → (A.submatrix id e) i j = 0 := by
    intro i j hlt
    rw [← he j] at hlt
    exact topE_split_zero g u L hg lo x ρ κ hbdκ hbdρ i (e j) hlt
  have hdet := det_marked_floor (A.submatrix id e) (splitBand g u L ρ) hz
  let σ : Equiv.Perm R := e.trans e₀.symm
  have hperm : (A.submatrix id e).det = Equiv.Perm.sign σ * (A.submatrix id e₀).det := by
    have : A.submatrix id e = (A.submatrix id e₀).submatrix id σ := by
      ext i j; simp [σ]
    rw [this, Matrix.det_permute']
  refine ⟨e, ((Equiv.Perm.sign σ : ℤˣ) : ℤ), ?_, he, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · have h2 : ((Equiv.Perm.sign σ : ℤˣ) : K) * ((Equiv.Perm.sign σ : ℤˣ) : K) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have : (A.submatrix id e₀).det = ((Equiv.Perm.sign σ : ℤˣ) : K) * (A.submatrix id e).det := by
      rw [hperm, ← mul_assoc, h2, one_mul]
    rw [this, hdet]
    ring

end Split

end SkewRibbonPeriod
