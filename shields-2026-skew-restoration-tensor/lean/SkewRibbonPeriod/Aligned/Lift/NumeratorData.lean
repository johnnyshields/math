-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorData.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorData.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NumeratorAligned
import SkewRibbonPeriod.Aligned.Lift.NumeratorPrime

/-!
# The chain numerators: flat, prime corner, aligned top label

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): for the
ordered conormal chain of the occurrences of a component prime `Q = s_{Z ∘_η U}` in the proper
matrix of `F`, each numerator is `ε s_{Pr}`, its top label is `d`, the proper corner `∂_d s_{Pr}`
is prime to `Q`, and, when `d ≥ q`, the label is aligned: `d = jq + u`.  The top variable of `Q`
is a variable of `Q` at least `q` (`he`), so no hypothesis on `Q` remains.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- **The top pivot of a component prime occurs in it.** -/
theorem pivot_span_mem_vars {η : MarkedInner} (hη : η.IsLegal) {Z : Diagram}
    (hZc : IsConnectedSkew Z) :
    (pivotSystemOfMark hη).x (span Z) ∈ (cellSchur (η.compose Z)).vars := by
  have hZc' := hη.isConnectedSkew_compose hZc
  have hZsp : 1 ≤ span Z := by have := SkewGluing.span_pos hZc; omega
  rw [mem_vars_iff_degreeOf_ne_zero]
  have hQp : cellSchur (η.compose Z) = (cellProfile (η.compose Z)).2.schur :=
    cellSchur_of_isConnectedSkew hZc'
  rw [hQp, ← topVar_compose_eq hη hZc]
  refine degreeOf_span_schur_ne_zero _ _ ?_
  rw [Profile.zeta_last]
  have := Profile.topVar_coe (cellProfile (η.compose Z)).2
  omega

/-- The derivative of a profile function at its top label is its complementary minor, up to
sign. -/
theorem pderiv_top_prime {m : ℕ} (Pr : Profile m) {Q : Lambda} (hQ : Prime Q) {d : ℕ+}
    (hd : (d : ℤ) = Pr.xi 0)
    (h : ¬ Q ∣ betaDet (fun i : Fin m => Pr.xi i.succ) (fun i : Fin m => Pr.zeta i.castSucc)) :
    ¬ Q ∣ pderiv d Pr.schur := by
  rw [pderiv_schur_top Pr d (by rw [hd, Pr.zeta_last]; ring)]
  intro hdv
  rcases hQ.dvd_or_dvd hdv with h1 | h1
  · exact hQ.not_isUnit (isUnit_of_dvd_unit h1
      ((isUnit_neg_one (α := Lambda)).pow m |> fun u => by simpa using u))
  · exact h h1

/-- **The chain numerators.**  For the ordered conormal chain of the occurrences of
`Q = s_{Z ∘_η U}` in the proper matrix of `F`, every numerator is `ε s_{Pr}` with proper corner
prime to `Q`, and its top label `d ≥ q` is `jq + u`. -/
theorem chain_numerators_data {η : MarkedInner} (hη : η.IsLegal) {C F Z : Diagram}
    (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card) (hF : IsConnectedSkew F)
    (hFC : cellSchur F = cellSchur (η.compose C)) (hZ : Z ∈ edgeComponents (interior C))
    {J : ℕ} (hJ : span C + 1 ≤ J) :
    let P := (cellProfile F).2
    let Q := cellSchur (η.compose Z)
    ∃ L : List (ℕ × ℕ), BlockList P L ∧ Chain.Disjoint L ∧
      L.Pairwise (fun x y => x.1 < y.1) ∧ L ≠ [] ∧
      (∀ x ∈ L, Q ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2) ∧
      (∀ s e : Fin (cellProfile F).1,
        IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e →
        Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
        ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L) ∧
      ∀ N ∈ Chain.chainList (Chain.moved L (jtFun P)) 0 ((cellProfile F).1 + 1) L,
        ∃ (m : ℕ) (Pr : Profile m) (ε : ℤˣ), N = ((ε : ℤ) : Lambda) * Pr.schur ∧
          ¬ Q ∣ betaDet (fun i : Fin m => Pr.xi i.succ) (fun i : Fin m => Pr.zeta i.castSucc) ∧
          ∀ d : ℕ+, (d : ℤ) = Pr.xi 0 → η.period.toNat ≤ (d : ℕ) →
            ∃ j, 1 ≤ j ∧ (d : ℕ) = j * η.period.toNat + η.width := by
  intro P Q
  have hZc : IsConnectedSkew Z := isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hZ
  have hQ : Prime Q := (irreducible_cellSchur_connected (hη.isConnectedSkew_compose hZc)).prime
  have hZne : 1 ≤ span Z := by have := SkewGluing.span_pos hZc; omega
  have he := pivot_span_mem_vars hη hZc
  have heq : η.period.toNat ≤ (((pivotSystemOfMark hη).x (span Z) : ℕ+) : ℕ) :=
    (pivotSystemOfMark hη).q_le (span Z) hZne
  obtain ⟨L, hL, hdisj, hord, hne, hQL, hcomp, hflat⟩ :=
    chain_links_flat_all hη hC hC2 hF hFC hZ hJ
  refine ⟨L, hL, hdisj, hord, hne, hQL, hcomp, fun N hN => ?_⟩
  obtain ⟨m, Pr, ε, hNe⟩ := chain_numerators P L hL hdisj hord N hN
  have hprime := chain_numerators_prime P hQ L hL hdisj hord hne hQL hcomp N hN
  obtain ⟨m', Pr', ε', hNe', hmin⟩ := hprime
  refine ⟨m', Pr', ε', hNe', hmin, fun d hd hdq => ?_⟩
  exact profile_numerator_aligned hη hQ he heq Pr' ε'
    (fun s hs hns => hNe' ▸ hflat s hs hns N hN) hd hdq (pderiv_top_prime Pr' hQ hd hmin)

end SkewRibbonPeriod
