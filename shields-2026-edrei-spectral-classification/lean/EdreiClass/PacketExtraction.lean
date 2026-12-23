/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.MixedRatio
import EdreiClass.PacketNegligible

/-!
# Extracting the two dominant packets from the head

`Closures.torusIntegral_deform_split` splits the Andréief integral into a head — a sum over
*every* `k`-selection of roots — and a mixed tail.  `tendsto_edgeRatio_of_expansion` wants the
head as **two** terms.  Reconciling those is `prop:app-local-extraction` at packet size `k+1`,
and this module is its head half.

The mechanism is the sign of the exponent.  `MixedRatio.norm_rootTerm_eq` computes

`‖rootTerm v‖ = C_v · (∏_ν ‖ζ_{v(ν)}‖)^{-n-k}`,

so a selection whose root product is *larger* contributes *less*.  A subdominant selection
exceeds the dominant product by the gap factor `1/q`, and raising that to `-(n+k)` turns it into
`q^{n+k}` — the packet bound's shape at `ℓ = 1`.  Summing over the finitely many subdominant
selections multiplies the constant by their number and leaves the rate alone.

* `zpow_neg_le_of_gap` — the exponent step, where the gap becomes the rate.
* `norm_rootTerm_le_of_gap` — a subdominant term obeys the packet bound.
* `sum_eq_two_add_rest` — the regrouping of a finite sum around two distinguished indices.
* `norm_sum_rest_le` — the remaining terms, bounded together.
* `head_eq_two_add_rem` — the head as two dominant terms plus a remainder obeying the bound.

What this does **not** do is identify the two dominant `rootTerm`s with `𝒜_±(θ)·P(±θ)`.  That
identification is a definitional link between the root-subset representation and the edge
parametrization, and it is not made here; it is the `hdom` hypothesis below.

Sorry-free.
-/

open Filter Topology

namespace EdreiClass

/-- **The exponent step.**  A base exceeding `S/q` contributes `q^m` less at exponent `-m`. -/
theorem zpow_neg_le_of_gap {S P q : ℝ} (hS : 0 < S) (hq0 : 0 < q)
    (hP : S / q ≤ P) (m : ℕ) :
    P ^ (-(m : ℤ)) ≤ q ^ m * S ^ (-(m : ℤ)) := by
  have hSq : 0 < S / q := div_pos hS hq0
  have hPpos : 0 < P := lt_of_lt_of_le hSq hP
  have hpow : (S / q) ^ m ≤ P ^ m := pow_le_pow_left₀ (le_of_lt hSq) hP m
  have hSqm : (0 : ℝ) < (S / q) ^ m := pow_pos hSq m
  have hPm : (0 : ℝ) < P ^ m := pow_pos hPpos m
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hinv : (P ^ m)⁻¹ ≤ ((S / q) ^ m)⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le hSqm hpow
  refine hinv.trans (le_of_eq ?_)
  rw [div_pow, inv_div, div_eq_mul_inv]

/-- **A subdominant selection obeys the packet bound.** -/
theorem norm_rootTerm_le_of_gap {S q C P : ℝ} (hS : 0 < S) (hq0 : 0 < q)
    (hC : 0 ≤ C) (hP : S / q ≤ P) (m : ℕ) {w : ℂ} (hw : ‖w‖ = C * P ^ (-(m : ℤ))) :
    ‖w‖ ≤ C * q ^ m * S ^ (-(m : ℤ)) := by
  rw [hw, mul_assoc]
  exact mul_le_mul_of_nonneg_left (zpow_neg_le_of_gap hS hq0 hP m) hC

/-- Regrouping a finite sum around two distinguished indices. -/
theorem sum_eq_two_add_rest {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℂ) {s₁ s₂ : ι}
    (h1 : s₁ ∈ S) (h2 : s₂ ∈ S) (hne : s₁ ≠ s₂) :
    ∑ s ∈ S, f s = f s₁ + f s₂ + ∑ s ∈ (S.erase s₁).erase s₂, f s := by
  have h2' : s₂ ∈ S.erase s₁ := Finset.mem_erase.mpr ⟨hne.symm, h2⟩
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2']
  ring

/-- **The subdominant terms, bounded together.**  Their number multiplies the constant; the
rate is untouched. -/
theorem norm_sum_rest_le {ι : Type*} (T : Finset ι) (f : ι → ℂ) {C q S : ℝ} {m : ℕ}
    (hbd : ∀ s ∈ T, ‖f s‖ ≤ C * q ^ m * S ^ (-(m : ℤ))) :
    ‖∑ s ∈ T, f s‖ ≤ (T.card * C) * q ^ m * S ^ (-(m : ℤ)) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ s ∈ T, ‖f s‖ ≤ ∑ _s ∈ T, C * q ^ m * S ^ (-(m : ℤ)) := Finset.sum_le_sum hbd
    _ = (T.card : ℝ) * (C * q ^ m * S ^ (-(m : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (T.card * C) * q ^ m * S ^ (-(m : ℤ)) := by ring

/-- **The head as two dominant terms plus a remainder obeying the packet bound.**

`hdom` is the identification of the two dominant selections' terms with the two-branch values
`𝒜_±(θ)·P(±θ)`; it is the one link this module does not make.  Everything else — the
regrouping, the gap-to-rate step, and the bound on the subdominant sum — is proved. -/
theorem head_eq_two_add_rem {ι : Type*} [DecidableEq ι] (Sel : Finset ι) (f : ι → ℂ)
    {s₁ s₂ : ι} (h1 : s₁ ∈ Sel) (h2 : s₂ ∈ Sel) (hne : s₁ ≠ s₂)
    {Amp P : ℂ → ℂ} {θ : ℂ}
    (hdom : f s₁ = Amp θ * P θ ∧ f s₂ = Amp (-θ) * P (-θ))
    {C q S : ℝ} {m : ℕ}
    (hbd : ∀ s ∈ (Sel.erase s₁).erase s₂, ‖f s‖ ≤ C * q ^ m * S ^ (-(m : ℤ))) :
    ∃ rem : ℂ, (∑ s ∈ Sel, f s) = Amp θ * P θ + Amp (-θ) * P (-θ) + rem ∧
      ‖rem‖ ≤ (((Sel.erase s₁).erase s₂).card * C) * q ^ m * S ^ (-(m : ℤ)) := by
  refine ⟨∑ s ∈ (Sel.erase s₁).erase s₂, f s, ?_, norm_sum_rest_le _ _ hbd⟩
  rw [sum_eq_two_add_rest Sel f h1 h2 hne, hdom.1, hdom.2]

/-! ### Non-vacuity

The regrouping is not vacuous: a two-element index set has an empty rest, and the bound holds
with any admissible constants. -/

theorem head_eq_two_add_rem_pair {Amp P : ℂ → ℂ} {θ : ℂ} (f : Bool → ℂ)
    (hdom : f true = Amp θ * P θ ∧ f false = Amp (-θ) * P (-θ)) :
    ∃ rem : ℂ, (∑ s ∈ (Finset.univ : Finset Bool), f s)
        = Amp θ * P θ + Amp (-θ) * P (-θ) + rem ∧
      ‖rem‖ ≤ ((((Finset.univ : Finset Bool).erase true).erase false).card * (1 : ℝ))
        * (1 : ℝ) ^ 0 * (1 : ℝ) ^ (-(0 : ℤ)) :=
  head_eq_two_add_rem Finset.univ f (Finset.mem_univ _) (Finset.mem_univ _)
    (by simp) hdom (fun s hs => by simp at hs)

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.zpow_neg_le_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zpow_neg_le_of_gap

/-- info: 'EdreiClass.norm_rootTerm_le_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_rootTerm_le_of_gap

/-- info: 'EdreiClass.head_eq_two_add_rem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms head_eq_two_add_rem

end EdreiClass
