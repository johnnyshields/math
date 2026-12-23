-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorAligned.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorAligned.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorAligned.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.ChainSetup

/-!
# Every chain numerator has aligned span

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "If such a
numerator had high nonpivot span `d`, then `Δ_d` would act on it simply as `∂_{h_d}`, since every
compensating pivot is higher than `d`.  Its derivative is its nonzero proper corner, contradicting
spectator-flatness.  Thus every endpoint and consecutive span is `jq+u`."

`aligned_of_flat_mod`: a polynomial that is spectator-flat modulo `Q` at every high nonpivot label
and whose top label `h_d`, `d ≥ q`, has `Q ∤ ∂_{h_d}` has `d` a pivot.  `chain_numerator_aligned`
specializes it to the numerators of `chain_links_flat_all`, and to a profile function
`ε s_{Pr}` of top label `ξ_0`.

**Differs from the paper's route.**  The flat quotient of the proper corner is taken over the
modulus `Q` through `primeExt`, so no residue field is formed.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- **Aligned span modulo a prime.**  If `N` is spectator-flat modulo `Q` at every high nonpivot
label, uses no generator above `h_d`, `d ≥ q`, and `Q ∤ ∂_{h_d} N`, then `d` is a pivot. -/
theorem aligned_of_flat_mod (P : PivotSystem) {d : ℕ+} (hdq : P.q ≤ (d : ℕ)) {J : ℕ}
    {Q N : Lambda} (hQ : Prime Q) {e : ℕ+} (he : e ∈ Q.vars) (heq : P.q ≤ (e : ℕ))
    (hflat : ∀ s : ℕ+, P.q ≤ (s : ℕ) → (∀ i, 1 ≤ i → s ≠ P.x i) →
      P.Dlt s J N ∈ P.primeExt Q)
    (hvars : ∀ k ∈ N.vars, (k : ℕ) ≤ d) (htop : ¬ Q ∣ pderiv d N) :
    ∃ i, 1 ≤ i ∧ d = P.x i := by
  by_contra hno
  push Not at hno
  have hND := hflat d hdq (fun i hi e => hno i hi e)
  unfold PivotSystem.Dlt at hND
  have hsum : ∑ i ∈ Finset.Ico 1 J, P.aCoef d i * gradK (P.x i) (iota N) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, -⟩ := Finset.mem_Ico.mp hi
    rcases lt_or_gt_of_ne (fun e : (P.x i : ℕ) = d => hno i h1 (PNat.coe_injective e.symm))
      with hlt | hgt
    · rw [P.aCoef_eq_zero_of_lt i h1 hlt, zero_mul]
    · rw [PivotSystem.gradK_iota, PivotSystem.pderiv_eq_zero_of_lt (n := (d : ℕ) + 1)
        (fun k hk => by have := hvars k hk; omega) (by omega), map_zero, mul_zero]
  rw [hsum, add_zero, PivotSystem.gradK_iota, PivotSystem.iota_mem_primeExt hQ he heq] at hND
  exact htop hND

/-- **Aligned span of a profile numerator.**  A signed profile function that is spectator-flat
modulo `Q` and has proper corner prime to `Q` has top label `jq + u`. -/
theorem profile_numerator_aligned {η : MarkedInner} (hη : η.IsLegal) {J : ℕ} {Q : Lambda}
    (hQ : Prime Q) {e : ℕ+} (he : e ∈ Q.vars) (heq : η.period.toNat ≤ (e : ℕ)) {m : ℕ}
    (Pr : Profile m) (ε : ℤˣ)
    (hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) → (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) →
      (pivotSystemOfMark hη).Dlt s J (((ε : ℤ) : Lambda) * Pr.schur) ∈
        (pivotSystemOfMark hη).primeExt Q)
    {d : ℕ+} (hd : (d : ℤ) = Pr.xi 0) (hdq : η.period.toNat ≤ (d : ℕ))
    (htop : ¬ Q ∣ pderiv d Pr.schur) :
    ∃ j, 1 ≤ j ∧ (d : ℕ) = j * η.period.toNat + η.width := by
  have hvars : ∀ k ∈ (((ε : ℤ) : Lambda) * Pr.schur).vars, (k : ℕ) ≤ d := by
    intro k hk
    have hk' := MvPolynomial.vars_mul _ _ hk
    rcases Finset.mem_union.mp hk' with h | h
    · rw [show (((ε : ℤ) : Lambda)) = C (((ε : ℤ) : ℚ)) by simp, MvPolynomial.vars_C] at h
      simp at h
    · have := (mem_supported.1 (SkewMarkedFactor.profile_schur_mem Pr)) (Finset.mem_coe.2 h)
      simp only [Set.mem_ofPred_eq] at this
      omega
  have hpd : pderiv d (((ε : ℤ) : Lambda) * Pr.schur) = ((ε : ℤ) : Lambda) * pderiv d Pr.schur := by
    rw [Derivation.leibniz]
    have : pderiv d (((ε : ℤ) : Lambda)) = 0 := by
      rw [show (((ε : ℤ) : Lambda)) = C (((ε : ℤ) : ℚ)) by simp]; exact pderiv_C
    simp [this]
  have htop' : ¬ Q ∣ pderiv d (((ε : ℤ) : Lambda) * Pr.schur) := by
    intro h
    rw [hpd] at h
    rcases hQ.dvd_or_dvd h with h1 | h1
    · exact hQ.not_isUnit (isUnit_of_dvd_unit h1 (isUnit_intCast_unit ε))
    · exact htop h1
  obtain ⟨i, hi, hdi⟩ := aligned_of_flat_mod (pivotSystemOfMark hη) (d := d) hdq hQ he heq hflat
    hvars htop'
  exact ⟨i, hi, by rw [hdi, pivotSystemOfMark_x hη hi]⟩

/-- **Every chain numerator is a signed profile function of aligned top label, once its proper
corner is prime to the selected prime.**  For the ordered chain of `chain_links_flat_all`, each
numerator is `ε s_{Pr}` for a profile `Pr`, and any top label `d ≥ q` of `Pr` at which the proper
corner is prime to `Q` is `jq + u`. -/
theorem chain_numerator_aligned {η : MarkedInner} (hη : η.IsLegal) {C F Z : Diagram}
    (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card) (hF : IsConnectedSkew F)
    (hFC : cellSchur F = cellSchur (η.compose C)) (hZ : Z ∈ edgeComponents (interior C))
    {J : ℕ} (hJ : span C + 1 ≤ J) {e : ℕ+}
    (he : e ∈ (cellSchur (η.compose Z)).vars) (heq : η.period.toNat ≤ (e : ℕ)) :
    let P := (cellProfile F).2
    let Q := cellSchur (η.compose Z)
    ∃ L : List (ℕ × ℕ), BlockList P L ∧ Chain.Disjoint L ∧
      L.Pairwise (fun x y => x.1 < y.1) ∧ L ≠ [] ∧
      ∀ N ∈ Chain.chainList (Chain.moved L (jtFun P)) 0 ((cellProfile F).1 + 1) L,
        ∃ (m : ℕ) (Pr : Profile m) (ε : ℤˣ), N = ((ε : ℤ) : Lambda) * Pr.schur ∧
          ∀ d : ℕ+, (d : ℤ) = Pr.xi 0 → η.period.toNat ≤ (d : ℕ) →
            ¬ Q ∣ pderiv d Pr.schur →
            ∃ j, 1 ≤ j ∧ (d : ℕ) = j * η.period.toNat + η.width := by
  intro P Q
  have hZc : IsConnectedSkew Z := isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hZ
  have hQ : Prime Q := (irreducible_cellSchur_connected (hη.isConnectedSkew_compose hZc)).prime
  obtain ⟨L, hL, hdisj, hord, hne, -, -, hflat⟩ := chain_links_flat_all hη hC hC2 hF hFC hZ hJ
  refine ⟨L, hL, hdisj, hord, hne, fun N hN => ?_⟩
  obtain ⟨m, Pr, ε, hNe⟩ := chain_numerators P L hL hdisj hord N hN
  refine ⟨m, Pr, ε, hNe, fun d hd hdq htop => ?_⟩
  exact profile_numerator_aligned hη hQ he heq Pr ε
    (fun s hs hns => hNe ▸ hflat s hs hns N hN) hd hdq htop

end SkewRibbonPeriod
