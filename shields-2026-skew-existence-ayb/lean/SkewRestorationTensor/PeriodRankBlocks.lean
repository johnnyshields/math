/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PeriodRankBlocks.lean (cited tensor)
import SkewRestorationTensor.ActualRankDivisor

/-!
# From the promoted period to the rank blocks

Formalizes the passage from `lem:promotion` to `lem:divisor-test` in `sec:starts`. A shifted row
stays before the cut at `p`, whereas every column beyond its own divisor block crosses that cut.
The shift stays within the physical two-period horizon.
-/

namespace SkewRestorationTensor

variable {K : Type*} [Field K]

/-- Upper entries of a neutral strip with the promoted period yield the required ordered blocks
in the actual first-period projection. All neutral observations are through the given horizon. -/
theorem positiveBlockRows_of_neutral_period {p g N : ℕ} (hdiv : g ∣ p)
    (horizon : 2 * p ≤ N + 1) (Q : Matrix (Fin p) (Fin p) K) (neutral : ℕ → ℕ → K)
    (head : ∀ i j : Fin p, 0 < i.val → i.val ≤ j.val → Q i j = neutral i.val j.val)
    (period : ∀ r c t : ℕ, 0 < r % g → r ≤ c → c + t * g ≤ N →
      neutral (r + t * g) (c + t * g) = neutral r c)
    (cut : ∀ r c : ℕ, r < p → p ≤ c → c ≤ N → neutral r c = 0) :
    PositiveBlockRows Q g := by
  constructor
  · intro a hmod hap r hr0 hrg c hc0 hc hrc
    have ha : a / g * g = a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have hca : c.val - a + a = c.val := Nat.sub_add_cancel hc0
    have hf : neutral (a + r.val) c.val = neutral r.val (c.val - a) := by
      have he := period r.val (c.val - a) (a / g) (by rwa [Nat.mod_eq_of_lt hrg]) hrc
        (by rw [ha, hca]; have := c.isLt; omega)
      rwa [ha, hca, add_comm r.val a] at he
    exact (head ⟨a + r.val, by omega⟩ c (by change 0 < a + r.val; omega)
      (by change a + r.val ≤ c.val; omega)).trans
      (hf.trans (head r ⟨c.val - a, by omega⟩ hr0 hrc).symm)
  · intro a hmod hap r hr0 hrg c hc
    have hdvd : g ∣ p - (a + g) := Nat.dvd_sub hdiv (Nat.dvd_add (Nat.dvd_of_mod_eq_zero hmod)
      (Nat.dvd_refl g))
    let t := (p - (a + g)) / g
    have ht : t * g = p - (a + g) := Nat.div_mul_cancel hdvd
    have hrow : (a + r.val) + t * g < p := by omega
    have hcol : p ≤ c.val + t * g := by omega
    have hcolN : c.val + t * g ≤ N := by have := c.isLt; omega
    have hrg' : (a + r.val) % g = r.val := by
      rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hrg]
    have hrphase : 0 < (a + r.val) % g := hrg'.symm ▸ hr0
    have he := period (a + r.val) c.val t hrphase (by omega) hcolN
    exact (head _ _ (by change 0 < a + r.val; omega)
      (by change a + r.val ≤ c.val; omega)).trans
      (he.symm.trans (cut _ _ hrow hcol hcolN))

/-- Complementation preserves the ordered upper-block conditions. -/
theorem PositiveBlockRows.sub_from_one {p g : ℕ} {Q : Matrix (Fin p) (Fin p) K}
    (h : PositiveBlockRows Q g) : PositiveBlockRows (1 - Q) g := by
  classical
  constructor
  · intro a ha hab r hr0 hrg c hc0 hc hrc
    have hdiag : (⟨a + r.val, by omega⟩ : Fin p) = c ↔
        r = (⟨c.val - a, by omega⟩ : Fin p) := by
      simp only [Fin.ext_iff]
      omega
    simp only [Matrix.sub_apply, Matrix.one_apply, hdiag, h.copy a ha hab r hr0 hrg c hc0 hc hrc]
  · intro a ha hab r hr0 hrg c hc
    have hne : (⟨a + r.val, by omega⟩ : Fin p) ≠ c := by
      intro he
      have hv := congrArg Fin.val he
      change a + r.val = c.val at hv
      omega
    rw [Matrix.sub_apply, Matrix.one_apply, ite_eq_right hne, h.tail a ha hab r hr0 hrg c hc,
      sub_zero]

/-- The exact remaining neutral-strip observations needed for the rank test on one reading. -/
structure PromotedPeriodInput {p : ℕ} (Q : Matrix (Fin p) (Fin p) K) (g N : ℕ) where
  /-- The entries of the neutral strip, used only through its horizon. -/
  entries : ℕ → ℕ → K
  /-- Positive upper rows in the first period are the actual proper projection rows. -/
  head : ∀ i j : Fin p, 0 < i.val → i.val ≤ j.val → Q i j = entries i.val j.val
  /-- Upper entries in the private rows are periodic under a simultaneous shift. -/
  period : ∀ r c t : ℕ, 0 < r % g → r ≤ c → c + t * g ≤ N →
    entries (r + t * g) (c + t * g) = entries r c
  /-- The neutral strip is cut before `p`. -/
  cut : ∀ r c : ℕ, r < p → p ≤ c → c ≤ N → entries r c = 0

/-- The promoted-period observations give the upper-block condition on the actual projection. -/
theorem PromotedPeriodInput.block_test {p g N : ℕ} {Q : Matrix (Fin p) (Fin p) K}
    (D : PromotedPeriodInput Q g N) (hdiv : g ∣ p)
    (horizon : 2 * p ≤ N + 1) : PositiveBlockRows Q g :=
  positiveBlockRows_of_neutral_period hdiv horizon Q D.entries D.head D.period D.cut

private theorem complementary_block_test {p g : ℕ} {Q : Matrix (Fin p) (Fin p) K}
    (h : PositiveBlockRows (1 - Q) g) (l : SkewRestorationClock.Words.Label) :
    PositiveBlockRows (complementaryRows Q l) g := by
  cases l
  · simpa only [complementaryRows, sub_sub_cancel] using h.sub_from_one
  · exact h

open SkewGluing SkewRestorationClock.Operators

/-- The printed upper-block conditions on the two actual proper projection windows suffice.
The complementary block conditions follow from those on the projections. -/
theorem divisor_charts_of_proper_upper_test {B : Diagram} {χ : Chart} {k g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hg : 2 ≤ g) (hgp : g < k + 1) (hdiv : g ∣ k + 1)
    (plus : PositiveBlockRows (1 - chartRankMatrix hB hχ hch hper) g)
    (minus : PositiveBlockRows
      (1 - chartRankMatrix (isConnectedSkew_rotate hB) hχ.rotate (TwoRoots.chart_rotate hχ hch)
        (by change χ.ω.rotate.period = k + 1; rw [MarkedInner.period_rotate]; exact hper)) g) :
    HasProperPitch B g ∧ HasProperPitch χ.ω.E g ∧
      (∀ ψ ξ : Chart, ψ.IsProperLegal → ψ.IsChartOf B → ψ.period = g →
        ξ.IsProperLegal → ξ.IsChartOf χ.ω.E → ξ.period = g →
        ∃ v, ξ.ω.E = translate v ψ.ω.E) :=
  divisor_charts_of_actual_block_test hB hχ hch hper hg hgp hdiv
    (complementary_block_test plus) (complementary_block_test minus)

/-- An actual chart and the promoted neutral-period observations in both readings produce
divisor charts on its parent and inner (`sec:starts`). -/
theorem divisor_charts_of_promoted_period {B : Diagram} {χ : Chart} {k g N : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hg : 2 ≤ g) (hgp : g < k + 1) (hdiv : g ∣ k + 1)
    (horizon : 2 * (k + 1) ≤ N + 1)
    (plus : PromotedPeriodInput (1 - chartRankMatrix hB hχ hch hper) g N)
    (minus : PromotedPeriodInput
      (1 - chartRankMatrix (isConnectedSkew_rotate hB) hχ.rotate (TwoRoots.chart_rotate hχ hch)
        (by change χ.ω.rotate.period = k + 1; rw [MarkedInner.period_rotate]; exact hper)) g N) :
    HasProperPitch B g ∧ HasProperPitch χ.ω.E g := by
  have h := divisor_charts_of_proper_upper_test hB hχ hch hper hg hgp hdiv
    (plus.block_test hdiv horizon) (minus.block_test hdiv horizon)
  exact ⟨h.1, h.2.1⟩

end SkewRestorationTensor
