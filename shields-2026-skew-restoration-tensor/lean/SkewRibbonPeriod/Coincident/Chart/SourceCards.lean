-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/SourceCards.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/SourceCards.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/SourceCards.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Chart.BetaWindow
import SkewRibbonPeriod.Coincident.Chart.TopSplit

/-!
# Band cardinalities of the beta lists of a periodic source

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:marked-floor`).

For a connected skew diagram `S` that is a translate of the cell diagram of a profile `P`, with
span `L g + u`, `u < g`, and singleton diagonals at the contents `u + b g` and `(b + 1) g - 1`
for `b < L`, the two beta lists of `P` have equally many entries in each private window
`(u + b g, (b + 1) g - 1]` (`private_count_profile`), and consequently equally many entries with
residue at most `u` (`marked_count_profile`), and no private entry above the band `L`
(`private_band_lt`).  These are the hypotheses of `top_component_split_general`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem residue_le_of_top {g u L m : ℕ} (hu : u < g) (hm : m ≤ L * g + u) (hL : L ≤ m / g) :
    m % g ≤ u := by
  have hg : 0 < g := by omega
  have h1 := Nat.div_add_mod m g
  have h4 : m / g * g ≤ m := Nat.div_mul_le_self m g
  have h2 : m / g ≤ L := by
    by_contra h
    have h5 : (L + 1) * g ≤ (m / g) * g := Nat.mul_le_mul_right g (by omega)
    have e : (L + 1) * g = L * g + g := by ring
    omega
  have h3 : m / g = L := le_antisymm h2 hL
  rw [h3] at h1
  have : g * L = L * g := by ring
  omega

theorem private_band_lt {g u L m : ℕ} (hu : u < g) (hm : m ≤ L * g + u) (h : ¬ m % g ≤ u) :
    m / g < L := by
  by_contra hc
  exact h (residue_le_of_top hu hm (not_lt.mp hc))

/-- A natural number lies in the private window of band `a` exactly when it has residue above
`u` and quotient `a`. -/
theorem private_window_iff {g u a m : ℕ} (hu : u < g) :
    (¬ m % g ≤ u ∧ m / g = a) ↔ (a * g + u < m ∧ m ≤ (a + 1) * g - 1) := by
  have hg : 0 < g := by omega
  have h1 := Nat.div_add_mod m g
  have h2 := Nat.mod_lt m hg
  have e : (a + 1) * g = a * g + g := by ring
  constructor
  · rintro ⟨h, rfl⟩
    have e2 : g * (m / g) = m / g * g := by ring
    omega
  · rintro ⟨hl, hr⟩
    have hq : m / g = a := Nat.div_eq_of_lt_le (by omega) (by omega)
    refine ⟨?_, hq⟩
    rw [hq] at h1
    have e2 : g * a = a * g := by ring
    omega

theorem private_card_sum (g u L : ℕ) (ρ : ι → ℕ) (hbd : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L) :
    (Finset.univ.filter fun i => ¬ ρ i % g ≤ u).card =
      ∑ a ∈ Finset.range L, (Finset.univ.filter fun i => ¬ ρ i % g ≤ u ∧ ρ i / g = a).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => ρ i / g) (t := Finset.range L)
    (by intro i hi; simp only [Finset.coe_filter, Finset.mem_univ, true_and,
      Finset.coe_range, Set.mem_Iio] at hi ⊢; exact hbd i hi)]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The marked count is the total minus the private count, and the private count is the sum over
the bands. -/
theorem marked_card_eq (g u L : ℕ) (ρ κ : ι → ℕ)
    (hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L) (hbdκ : ∀ j, ¬ κ j % g ≤ u → κ j / g < L)
    (hpr : ∀ a < L, (Finset.univ.filter fun i => ¬ ρ i % g ≤ u ∧ ρ i / g = a).card =
      (Finset.univ.filter fun j => ¬ κ j % g ≤ u ∧ κ j / g = a).card) :
    (Finset.univ.filter fun i => ρ i % g ≤ u).card =
      (Finset.univ.filter fun j => κ j % g ≤ u).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i => ρ i % g ≤ u)
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i => κ i % g ≤ u)
  have h3 : (Finset.univ.filter fun i => ¬ ρ i % g ≤ u).card =
      (Finset.univ.filter fun i => ¬ κ i % g ≤ u).card := by
    rw [private_card_sum g u L ρ hbdρ, private_card_sum g u L κ hbdκ]
    exact Finset.sum_congr rfl fun a ha => hpr a (Finset.mem_range.mp ha)
  omega

theorem card_beta {m : ℕ} (f : Fin m → ℤ) (hf : Function.Injective f) (p : ℤ → Prop)
    [DecidablePred p] :
    ((Finset.univ.image f).filter p).card = (Finset.univ.filter fun i => p (f i)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf]

/-- The private windows of a periodic source are square: for each band `a < L` the two beta
lists have equally many entries of residue above `u` and quotient `a`. -/
theorem private_count_profile {n : ℕ} (P : Profile n) (v : ℤ × ℤ) (g u L : ℕ) (hu : u < g)
    (hspan : P.xi 0 = ((L * g + u : ℕ) : ℤ))
    (hsing : ∀ b < L, IsSingletonAt (translate v P.cells) ((u + b * g : ℕ) : ℤ) ∧
      IsSingletonAt (translate v P.cells) ((((b + 1) * g - 1 : ℕ)) : ℤ))
    (ρ κ : Fin (n + 1) → ℕ) (hρ : ∀ i, P.xi i = ρ i) (hκ : ∀ i, P.zeta i = κ i) :
    ∀ a < L, (Finset.univ.filter fun i => ¬ ρ i % g ≤ u ∧ ρ i / g = a).card =
      (Finset.univ.filter fun j => ¬ κ j % g ≤ u ∧ κ j / g = a).card := by
  intro a ha
  have hg : 0 < g := by omega
  have e : (a + 1) * g = a * g + g := by ring
  have hLg : (a + 1) * g ≤ L * g := Nat.mul_le_mul_right g ha
  obtain ⟨s1, s2⟩ := hsing a ha
  have hw := window_counts_profile P v (a := ((u + a * g : ℕ) : ℤ))
    (b := (((a + 1) * g - 1 : ℕ) : ℤ)) (by positivity)
    (by have : u + a * g ≤ (a + 1) * g - 1 := by omega
        exact_mod_cast this)
    (by rw [hspan]; have : (a + 1) * g - 1 < L * g + u := by omega
        exact_mod_cast this) s1 s2
  rw [card_beta P.xi P.xi_strictAnti.injective, card_beta P.zeta P.zeta_strictAnti.injective] at hw
  have key : ∀ (f : Fin (n + 1) → ℤ) (r : Fin (n + 1) → ℕ), (∀ i, f i = r i) →
      (Finset.univ.filter fun i => ((u + a * g : ℕ) : ℤ) < f i ∧
        f i ≤ (((a + 1) * g - 1 : ℕ) : ℤ)) =
      (Finset.univ.filter fun i => ¬ r i % g ≤ u ∧ r i / g = a) := by
    intro f r hf
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf i, private_window_iff hu]
    have : u + a * g = a * g + u := by ring
    rw [this]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [key P.xi ρ hρ, key P.zeta κ hκ] at hw
  exact hw

theorem schur_eq_belt {n : ℕ} (P : Profile n) (ρ κ : Fin (n + 1) → ℕ) (hρ : ∀ i, P.xi i = ρ i)
    (hκ : ∀ j, P.zeta j = κ j) : P.schur = (beltMat ρ κ).det := by
  have h1 : P.xi = fun i => (ρ i : ℤ) := funext hρ
  have h2 : P.zeta = fun j => (κ j : ℤ) := funext hκ
  rw [← boardDet_profile P, h1, h2]
  rfl

section Source

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **`eq:marked-floor` on an actual periodic source.**  For a connected skew diagram `S` of span
`L g + u` with singleton diagonals at the contents `u + b g` and `(b + 1) g - 1`, the specialized
`g`-graded top component of `cellSchur S` is `±` the marked determinant times the product of the
private band determinants of the beta lists of its profile. -/
theorem source_top_split {S : Diagram} {g u L : ℕ} (hg : 0 < g) (hS : IsConnectedSkew S)
    (hu : u < g) (hspan : span S = L * g + u)
    (hsing : ∀ b < L, IsSingletonAt S ((u + b * g : ℕ) : ℤ) ∧
      IsSingletonAt S ((((b + 1) * g - 1 : ℕ)) : ℤ)) (lo x : ℕ → K) :
    ∃ (n : ℕ) (ρ κ : Fin (n + 1) → ℕ) (e : Fin (n + 1) ≃ Fin (n + 1)) (ε : K),
      (ε = 1 ∨ ε = -1) ∧
      evalHn g u lo x (weightedHomogeneousComponent (gWeight g) (topDegreeL g ρ κ)
          (cellSchur S)) =
        ε * (((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).submatrix id e).toSquareBlock
            (splitBand g u L ρ) (Fin.last L)).det *
          ∏ k : Fin L, (((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).submatrix id e).toSquareBlock
            (splitBand g u L ρ) k.castSucc).det := by
  obtain ⟨n, P, v, rfl⟩ := hS.exists_profile
  have hsp : P.xi 0 = ((L * g + u : ℕ) : ℤ) := by
    have h1 : (span (translate v P.cells) : ℤ) = P.xi 0 := by
      rw [span_translate, Profile.span_cells]
    rw [← h1, hspan]
  have hnn : ∀ i, 0 ≤ P.xi i := fun i => (P.xi_pos i).le
  have hnn' : ∀ i, 0 ≤ P.zeta i := P.zeta_nonneg
  set ρ : Fin (n + 1) → ℕ := fun i => (P.xi i).toNat with hρd
  set κ : Fin (n + 1) → ℕ := fun i => (P.zeta i).toNat with hκd
  have hρ : ∀ i, P.xi i = ρ i := fun i => (Int.toNat_of_nonneg (hnn i)).symm
  have hκ : ∀ i, P.zeta i = κ i := fun i => (Int.toNat_of_nonneg (hnn' i)).symm
  have hρle : ∀ i, ρ i ≤ L * g + u := fun i => by
    have := P.xi_strictAnti.antitone (Fin.zero_le i)
    have h2 : (ρ i : ℤ) ≤ ((L * g + u : ℕ) : ℤ) := by rw [← hρ i, ← hsp]; exact this
    exact_mod_cast h2
  have hκle : ∀ i, κ i ≤ L * g + u := fun i => by
    have h1 := P.xi_strictAnti.antitone (Fin.zero_le i)
    have h3 := P.xi_sub_zeta i
    have h4 := P.r_pos i
    have h2 : (κ i : ℤ) ≤ ((L * g + u : ℕ) : ℤ) := by
      rw [← hκ i, ← hsp]; omega
    exact_mod_cast h2
  have hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L := fun i h => private_band_lt hu (hρle i) h
  have hbdκ : ∀ i, ¬ κ i % g ≤ u → κ i / g < L := fun i h => private_band_lt hu (hκle i) h
  have hsing' : ∀ b < L, IsSingletonAt (translate v P.cells) ((u + b * g : ℕ) : ℤ) ∧
      IsSingletonAt (translate v P.cells) ((((b + 1) * g - 1 : ℕ)) : ℤ) := hsing
  have hpr := private_count_profile P v g u L hu hsp hsing' ρ κ hρ hκ
  have hmk := marked_card_eq g u L ρ κ hbdρ hbdκ hpr
  obtain ⟨e, ε, hε, h⟩ := top_component_split_general hg u L lo x ρ κ hbdρ hbdκ hmk hpr
  refine ⟨n, ρ, κ, e, ε, hε, ?_⟩
  rw [cellSchur_translate, cellSchur_cells, schur_eq_belt P ρ κ hρ hκ]
  exact h

end Source

end SkewRibbonPeriod
