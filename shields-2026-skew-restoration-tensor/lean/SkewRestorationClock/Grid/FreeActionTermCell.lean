/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermCell.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionTermSpanOne

/-!
# The terminal head of a one-cell outer: the exact derivative on its own board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t = 1`).

For `a = span A` the head window `[a p, a p + w]` ends the board of `ω ∘ A` itself, so the board has
the cut after the head trivially and `dlog_head` gives the log derivative of `diagU (ω ∘ A)` on the head
exactly, as the head block of its own board, `neutralHead ω A p a` (`dlog_own_terminal`).  This holds
for every `A`; no monic is involved.  The strip chain needs the head block of the row strip,
`neutralHead ω R p a`.  `ownChild` is the `ChildDlog` of the signal `diagU (ω ∘ A)` with the neutral
head of the strip, over the named congruence `hcong` between the two head blocks modulo the prime on
the test vectors over `Λ` (not over the field: `FSmall` is not closed under scaling by field elements,
and the direction scales); for `span A = 1`, where `TermData` does not exist (`not_termData_span_one`), this is the
form of the terminal derivative.

The two blocks do not agree modulo the prime: their difference is a rank-one multiple of the functional
`ρ_W` (numerically at the `N = 20` pair, `N = 2, 3, 4`), so the congruence holds on `R_0 = ker ρ_W`
only.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- **The log derivative of the signal of `ω ∘ A` on its terminal head is the head block of its own
board.** -/
theorem dlog_own_terminal {p : ℕ} {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p)
    {A : Diagram} (hA : IsConnectedSkew A) {D : DerOn LambdaField} {f : LambdaField⟦X⟧}
    (hD : IsVariation D (Prof.span (cellProfile (ω.compose A)).2) jtSeries f)
    (hf0 : ∀ l, l < span A * p → coeff l f = 0) (j : Fin (ω.width + 1)) :
    coeff (span A * p + (j : ℕ)) ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) =
      -(neutralHead ω A p (span A) *ᵥ
        fun i : Fin (ω.width + 1) => coeff (span A * p + (i : ℕ)) f) j := by
  obtain ⟨hL, h0, hlast⟩ := bdL_facts (ω.compose A)
  have hC := hω.isConnectedSkew_compose hA
  have hm : Prof.span (cellProfile (ω.compose A)).2 = span A * p + ω.width := by
    rw [span_bd hC, span_compose_nat hω hp hA]
  have hw : span A * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
  have hcut : IsCut (bdL (ω.compose A)) (span A * p + (ω.width + 1)) := by
    intro k l hk hl
    unfold Operators.ext
    rw [dif_neg]
    rintro ⟨-, h2⟩
    omega
  exact dlog_head hL h0 hlast hD hw hcut hf0 j

/-- **The child of a terminal head with the neutral head of the strip, over the congruence of the
two head blocks.**  The head blocks differ by a multiple of the functional `ρ_W` modulo the prime:
`hcong` asks `neutralHead ω R p a - neutralHead ω A p a ≡ u ρ_W^t (mod fpr)` for some column `u`
(the difference is not small on its own: it vanishes only on `R_0 = ker ρ_W`).  `Dir` is the variation
on the board of `ω ∘ A`, the vanishing of `f` below the head, and a head `lamVec y` in `R_0`. -/
noncomputable def ownChild {p : ℕ} (fpr : Lambda) (hf : Prime fpr) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) {A : Diagram} (hA : IsConnectedSkew A) (R : Diagram)
    (W : LambdaField⟦X⟧)
    (hcong : ∃ u : Fin (ω.width + 1) → LambdaField, ∀ i j : Fin (ω.width + 1),
      FSmall fpr ((neutralHead ω R p (span A) - neutralHead ω A p (span A)) i j -
        u i * rhoRow ω.width W j)) :
    ChildDlog fpr p (span A) where
  n := ω.width
  U := diagU (ω.compose A)
  Bm := neutralHead ω R p (span A)
  Dir D f := IsVariation D (Prof.span (cellProfile (ω.compose A)).2) jtSeries f ∧
    (∀ l, l < span A * p → coeff l f = 0) ∧
    ∃ y : Fin (ω.width + 1) → Lambda,
      (∀ i : Fin (ω.width + 1), coeff (span A * p + (i : ℕ)) f = lamVec y i) ∧
        rhoRow ω.width W ⬝ᵥ lamVec y = 0
  dlog D f h j := by
    obtain ⟨hv, hz, y, hy, hρ⟩ := h
    obtain ⟨u, hu⟩ := hcong
    have h1 := dlog_own_terminal hω hp hA hv hz j
    have hfv : (fun i : Fin (ω.width + 1) => coeff (span A * p + (i : ℕ)) f) = lamVec y :=
      funext hy
    rw [h1, hfv]
    have hsum : ((neutralHead ω R p (span A) - neutralHead ω A p (span A)) *ᵥ lamVec y) j =
        u j * (rhoRow ω.width W ⬝ᵥ lamVec y) +
          ∑ i, ((neutralHead ω R p (span A) - neutralHead ω A p (span A)) j i -
            u j * rhoRow ω.width W i) * lamVec y i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsm : FSmall fpr (∑ i, ((neutralHead ω R p (span A) - neutralHead ω A p (span A)) j i -
        u j * rhoRow ω.width W i) * lamVec y i) := by
      refine Finset.sum_induction _ (FSmall fpr) (fun a b => FSmall.add' hf) (FSmall.zero hf) ?_
      intro i _
      exact FSmall.mul_reg hf (hu j i) (by simpa [lamVec] using Reg.of_lambda hf (y i))
    rw [hρ, mul_zero, zero_add] at hsum
    have e : -((neutralHead ω A p (span A)) *ᵥ lamVec y) j +
        (neutralHead ω R p (span A) *ᵥ lamVec y) j =
        ((neutralHead ω R p (span A) - neutralHead ω A p (span A)) *ᵥ lamVec y) j := by
      simp only [Matrix.sub_mulVec, Pi.sub_apply]; ring
    rw [e, hsum]
    exact hsm

/-- **`Dir` of `ownChild` on the test direction of a reference strip.** -/
theorem ownChild_dir {p : ℕ} {fpr : Lambda} (hf : Prime fpr) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) {A : Diagram} (hA : IsConnectedSkew A) (R : Diagram)
    (W : LambdaField⟦X⟧) (hcong : ∃ u : Fin (ω.width + 1) → LambdaField, ∀ i j : Fin (ω.width + 1),
      FSmall fpr ((neutralHead ω R p (span A) - neutralHead ω A p (span A)) i j -
        u i * rhoRow ω.width W j))
    {HG : LambdaField⟦X⟧} (hHG : constantCoeff HG ≠ 0)
    (hW : ∀ n ≤ ω.width, coeff n HG = coeff n W) {m : ℕ}
    (hm : Prof.span (cellProfile (ω.compose A)).2 ≤ m) (x : Fin (ω.width + 1) → Lambda)
    (hx : rhoRow ω.width W ⬝ᵥ lamVec x = 0) {D : DerOn LambdaField}
    (hvar : IsVariation D m jtSeries (fcirc HG W ω.width (span A) p (lamVec x))) :
    (ownChild fpr hf hω hp hA R W hcong).Dir D (fcirc HG W ω.width (span A) p (lamVec x)) :=
  ⟨isVariation_mono hvar hm, fun l hl => coeff_fcirc_lt _ _ _ _ _ _ hl,
    x, fun i => coeff_fcirc_head hHG (fun n hn => hW n hn) _ _ _ i, hx⟩

end SkewRestorationClock.Grid
