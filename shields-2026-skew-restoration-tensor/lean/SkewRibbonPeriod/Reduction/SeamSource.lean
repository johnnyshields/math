-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/SeamSource.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/SeamSource.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/SeamSource.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.SeamBlock
import SkewRibbonPeriod.Response.Producers.Connectedness

/-!
# The beta lists of a diagram with `𝒫(g, u)` heights

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"): "An original coincident
ribbon seam has whole height `Ω_r + 1` on its marked band ... Each such band is consequently one
connected actual proper component `B_i` of span `u`", and "Assign `h_j` degree `⌊j/g⌋`.  For a
whole matching the exact degree is `L - #{x : x mod g < π(x) mod g}`".

For a translate `S = v + cells(P)` of span `L g + u` with `𝒫(g, u)` heights and one span-`u`
component on each internal band, the natural beta lists `ρ = ξ`, `κ = ζ` of `P`:

* `source_seamHeights`: satisfy `SeamHeights ρ κ g u L`;
* `source_ports`: carry the row `a g + u` and the column `a g` for every internal band
  `1 ≤ a < L`: the band component fills the window `[a g, a g + u - 1]`, so the height is at least
  two there and drops to the singleton `a g + u` on each side;
* `source_top_eval`: the specialized degree-`L` component of `s_S` is the determinant of the
  top-degree matrix `(topE (ρ i) (κ j))`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Finset MvPolynomial SkewJacobiNegative

variable {n : ℕ}

/-- The natural row betas of a profile. -/
def natXi (P : Profile n) (i : Fin (n + 1)) : ℕ := (P.xi i).toNat

/-- The natural column betas of a profile. -/
def natZeta (P : Profile n) (i : Fin (n + 1)) : ℕ := (P.zeta i).toNat

theorem natXi_eq (P : Profile n) (i : Fin (n + 1)) : P.xi i = natXi P i :=
  (Int.toNat_of_nonneg (P.xi_pos i).le).symm

theorem natZeta_eq (P : Profile n) (i : Fin (n + 1)) : P.zeta i = natZeta P i :=
  (Int.toNat_of_nonneg (P.zeta_nonneg i)).symm

variable {P : Profile n} {v : ℤ × ℤ} {S : Diagram} {g u L : ℕ}

theorem span_div {g u L : ℕ} (hu : u < g) : (L * g + u) / g = L := band_div hu

/-- The height of the source at a relative content, as the beta height. -/
theorem source_hgt' (hS : S = translate v P.cells) {t : ℕ} (ht : t < span S) :
    hgtN (natXi P) (natZeta P) t = SkewGluing.height S (minContent S + t) := by
  subst hS
  have h0 : (t : ℤ) < P.xi 0 := by
    rw [← Profile.span_cells, ← span_translate v]; exact_mod_cast ht
  exact source_hgt P v _ _ (natXi_eq P) (natZeta_eq P) h0

/-- **The band component fills its window.** -/
theorem band_fill {C : Diagram} {a : ℕ} (hC : bandComponents S g u a = {C}) (hsp : span C = u)
    {t : ℕ} (h1 : a * g ≤ t) (h2 : t ≤ a * g + u - 1) (hu : 1 ≤ u) :
    2 ≤ SkewGluing.height S (minContent S + t) := by
  have hmem : C ∈ bandComponents S g u a := by rw [hC]; exact mem_singleton_self C
  unfold bandComponents at hmem
  rw [mem_filter] at hmem
  obtain ⟨hcomp, -, hwin⟩ := hmem
  have hsub : contents C ⊆ Finset.Icc (minContent S + ((a * g : ℕ) : ℤ))
      (minContent S + ((a * g : ℕ) : ℤ) + u - 1) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr (hwin x hx)
  have hcard : (contents C).card = (Finset.Icc (minContent S + ((a * g : ℕ) : ℤ))
      (minContent S + ((a * g : ℕ) : ℤ) + u - 1)).card := by
    rw [Int.card_Icc]; unfold span at hsp; rw [hsp]; omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have ht : minContent S + (t : ℤ) ∈ contents C := by
    rw [heq, Finset.mem_Icc]; push_cast; omega
  obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp ht
  rw [← hxc]
  exact two_le_height_of_interior (component_subset hcomp hx)

/-- **The heights of a source with `𝒫(g, u)`.** -/
theorem source_seamHeights (hS : S = translate v P.cells) (hH : HasPHeights S g u)
    (hu2 : 2 ≤ u) (hL : 0 < L) (hspan : span S = L * g + u) :
    SeamHeights (natXi P) (natZeta P) g u L := by
  obtain ⟨hconn, hug, -, -, hsing⟩ := hH
  have hdiv : span S / g = L := by rw [hspan, span_div hug]
  rw [hdiv] at hsing
  have hsp : P.xi 0 = ((L * g + u : ℕ) : ℤ) := by
    rw [← hspan, hS, span_translate]; exact (Profile.span_cells P).symm
  have hρle : ∀ i, natXi P i ≤ L * g + u := fun i => by
    have := P.xi_strictAnti.antitone (Fin.zero_le i)
    have h2 : (natXi P i : ℤ) ≤ ((L * g + u : ℕ) : ℤ) := by rw [← natXi_eq, ← hsp]; exact this
    exact_mod_cast h2
  have hhgt : ∀ t, t < L * g + u → hgtN (natXi P) (natZeta P) t =
      SkewGluing.height S (minContent S + t) := fun t ht => source_hgt' hS (by omega)
  refine
    { hu := hug
      hu2 := hu2
      hL := hL
      ρinj := fun i j h => P.xi_strictAnti.injective (by rw [natXi_eq, natXi_eq, h])
      κinj := fun i j h => P.zeta_strictAnti.injective (by rw [natZeta_eq, natZeta_eq, h])
      ρle := hρle
      ρpos := fun i => by have := P.xi_pos i; rw [natXi_eq] at this; exact_mod_cast this
      ρtop := ⟨0, by have := hsp; rw [natXi_eq] at this; exact_mod_cast this⟩
      κlt := fun j => by
        have h1 := P.xi_sub_zeta j
        have h2 := P.r_pos j
        have h3 := P.xi_strictAnti.antitone (Fin.zero_le j)
        have : (natZeta P j : ℤ) < ((L * g + u : ℕ) : ℤ) := by rw [← natZeta_eq, ← hsp]; omega
        exact_mod_cast this
      κzero := ⟨Fin.last n, by have := P.zeta_last; rw [natZeta_eq] at this; exact_mod_cast this⟩
      sing := fun a ha => by
        have hg : 0 < g := by omega
        have hLg : (a + 1) * g ≤ L * g := Nat.mul_le_mul_right g ha
        have : (a + 1) * g = a * g + g := by ring
        obtain ⟨s1, s2⟩ := hsing a ha
        rw [isSingletonAt_iff_height] at s1 s2
        refine ⟨by rw [hhgt _ (by omega)]; exact_mod_cast s1, ?_⟩
        rw [hhgt _ (by have : 1 ≤ (a + 1) * g := Nat.mul_pos (by omega) hg; omega)]
        exact_mod_cast s2
      pos := fun t ht => by
        rw [hhgt t ht]
        exact Response.height_pos_of_mem hconn (by positivity) (by rw [hspan]; exact_mod_cast ht) }

/-- **The ports of an internal band.** -/
theorem source_ports (hS : S = translate v P.cells) (hH : HasPHeights S g u)
    (hu2 : 2 ≤ u) (hL : 0 < L) (hspan : span S = L * g + u) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    {C : Diagram} (hC : bandComponents S g u a = {C}) (hsp : span C = u) :
    (∃ i, natXi P i = a * g + u) ∧ ∃ j, natZeta P j = a * g := by
  have hsh := source_seamHeights hS hH hu2 hL hspan
  have hg : 0 < g := by have := hsh.hu; omega
  have hag : g ≤ a * g := Nat.le_mul_of_pos_left g (by omega)
  have haLg : a * g + g ≤ L * g := by
    have := Nat.mul_le_mul_right g haL; rwa [Nat.succ_mul] at this
  have hlt : ∀ t, t ≤ a * g + u → t < span S := fun t ht => by rw [hspan]; omega
  constructor
  · refine row_of_drop _ (natZeta P) (t := a * g + u) (by omega) ?_
    have h1 := (hsh.sing a haL).1
    rw [show u + a * g = a * g + u by ring] at h1
    rw [h1, source_hgt' hS (hlt _ (by omega))]
    have := band_fill hC hsp (t := a * g + u - 1) (by omega) le_rfl (by omega)
    omega
  · refine col_of_rise (natXi P) _ (t := a * g) (by omega) ?_
    have h1 := (hsh.sing (a - 1) (by omega)).2
    rw [show a - 1 + 1 = a by omega] at h1
    rw [h1, source_hgt' hS (hlt _ (by omega))]
    have := band_fill hC hsp (t := a * g) le_rfl (by omega) (by omega)
    omega

section Eval

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **The specialized top component is the top-degree determinant.** -/
theorem source_top_eval (hS : S = translate v P.cells) (hH : HasPHeights S g u)
    (hu2 : 2 ≤ u) (hL : 0 < L) (hspan : span S = L * g + u) (lo x : ℕ → K) :
    evalHn g u lo x (weightedHomogeneousComponent (gWeight g) (L : ℤ) (cellSchur S)) =
      (Matrix.of fun i j => topE g u lo x (natXi P i) (natZeta P j)).det := by
  have hsh := source_seamHeights hS hH hu2 hL hspan
  have hg : 0 < g := by have := hsh.hu; omega
  have hdeg : topDegreeL g (natXi P) (natZeta P) = L := by
    refine topDegreeL_eq hg _ _ (fun i => ?_) (fun j => ?_) (fun a h1 h2 => ?_)
    · have := Nat.div_le_div_right (c := g) (hsh.ρle i); rwa [span_div hsh.hu] at this
    · have := Nat.div_le_div_right (c := g) (hsh.κlt j).le; rwa [span_div hsh.hu] at this
    · have := (hsh.sing (a - 1) (by omega)).2
      rwa [show a - 1 + 1 = a by omega] at this
  rw [hS, cellSchur_translate, cellSchur_cells, schur_eq_belt P _ _ (natXi_eq P) (natZeta_eq P),
    ← hdeg, top_component_belt hg, ← evalHn_topMat g u lo x]
  exact RingHom.map_det (evalHn g u lo x).toRingHom (topMat g _ _)

end Eval

end SkewRibbonPeriod
