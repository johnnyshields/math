/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.Bridge
import SkewExistenceAyb.Top.Singular
import SkewExistenceAyb.Boundary.PrefixRows
import SkewExistenceAyb.Reach.PrincipalSquare

/-!
# The prefix rows of the two lists

The premise on the rows below a vanishing principal square in `Coequal.exists_topLists`
(`shields-2026-skew-existence-ayb.tex`, `lem:principal-prefix`), reduced to the vanishing of the
post-switch signal `R[p+s]`.

* `Coequal.exists_topLists_of_signal`: `TopLists` for every `q`, conditional on the signal when
  `q = p`.
* `Coequal.regular_induction`: the regular induction on the matrices.
-/

namespace SkewExistenceAyb.Top

open SkewGluing SkewRestorationClock.Words Matrix Function Finset
open PowerSeries (coeff X)

variable {F G : Diagram} {N : ℕ}

/-- **The data of `TopLists` from a coequal pair, for every `q`.**  As
`Coequal.exists_topLists`, with the premise used when `q = p` replaced by the signal: for every
`c < p` with no principal entry of cost `≤ c`, `R[p+s] = 0` for `0 < s ≤ c`. -/
theorem _root_.SkewExistenceAyb.Coequal.exists_topLists_of_signal (h : Coequal F G N) {n q : ℕ}
    (hn : n ≤ N) (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N n)
    (hq : diagList (ent h.xM) N q ≠ 0) (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (ht : ∃ t < q, diagList (ent h.turn.xM) n t ≠ 0)
    (hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) :
    ∃ (φ : PowerSeries HField) (p d : ℤ) (G₀ : ℤ → HField),
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      AddSubgroup.closure (support (intList (diagList (ent h.xM) N))) =
        AddSubgroup.zmultiples p ∧
      (((q : ℤ) = p → ∀ c : ℕ, c < q →
          (∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ c → p ≤ i → i + u ≤ N - p → xList h φ u i = 0) →
          ∀ s, 0 < s → s ≤ c → coeff (q + s) h.ratio = 0) →
        TopLists N p d ((N - n : ℕ) : ℤ) q G₀ (xList h φ) (yList h φ (N - n))) := by
  obtain ⟨φ, p, d, G₀, h0, h1, hA, hT⟩ := h.exists_topLists hn vX vY hq hmin ht hint
  refine ⟨φ, p, d, G₀, h0, h1, hA, fun hsig => hT fun hqp c hc hpr u l hl0 hlc => ?_⟩
  have hqN : q ≤ N := by
    by_contra c'
    exact hq (ite_eq_right c')
  have hq0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun c' => hq ?_
    rw [c']
    exact h.diagList_zero le_rfl
  have H : ActiveFirst h q := h.activeFirst_of_top vX hq0 hqN hq hmin
  -- the grid of the leading list
  have hmem : ∀ i ≤ N, diagList (ent h.xM) N i ≠ 0 → (q : ℤ) ∣ i := fun i _ hi => by
    have h2 : (i : ℤ) ∈ AddSubgroup.zmultiples p := by
      rw [← hA]
      refine AddSubgroup.subset_closure ?_
      rwa [mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]
    rw [hqp]
    exact Int.mem_zmultiples_iff.1 h2
  have hqNdvd : q ∣ N := by
    have h2 : diagList (ent h.xM) N (N - q) ≠ 0 := by
      rw [h.diagList_odd hqN]
      exact neg_ne_zero.2 hq
    have h3 := Int.natCast_dvd_natCast.1 (hmem _ (Nat.sub_le _ _) h2)
    have h4 := Nat.dvd_add h3 (dvd_refl q)
    rwa [Nat.sub_add_cancel hqN] at h4
  have hroom : 3 * q ≤ N := by
    obtain ⟨a, h2, h3, h4⟩ := hint
    have h5 := Int.natCast_dvd_natCast.1 (hmem a (by omega) h4)
    have h6 := Nat.le_of_dvd (by omega) (Nat.dvd_sub h5 (dvd_refl q))
    omega
  -- the inverse substitution
  obtain ⟨V, hV, hinv⟩ := exists_subst_inverse h0 h1
  have hψ : PowerSeries.constantCoeff (X * V) = 0 := by simp
  have hcq : c < q := by omega
  have vX' : ∀ i j, i + j < N → ent h.xM i j = 0 := fun i j hij =>
    vX i j (by omega) (by omega) hij
  have key := (H.prefix_of_signal hqNdvd hcq (by omega) hV (substXY φ (ent h.xM))
    (fun i _ j _ => (substXY_inverse h0 hψ hinv (ent h.xM) i j).symm)
    (fun a b hab => substXY_eq_zero vX' hab)
    (fun a b ha hb hN hc' => by
      have e := hpr (a + b - N) ((N : ℤ) - a) (by omega) (by omega) (by omega) (by omega)
      rw [xList, ite_eq_left (by omega), show ((N : ℤ) - ((N : ℤ) - a)).toNat = a by omega,
        show ((N : ℤ) - a + ((a + b - N : ℕ) : ℤ)).toNat = b by omega] at e
      exact e)
    (fun i hi hk => by
      have : diagList (ent h.xM) N i ≠ 0 := by
        rwa [← h.diagK_eq_diagList hi]
      exact Int.natCast_dvd_natCast.1 (hmem i hi this))
    (hsig hqp c hcq hpr)).2
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hl0.le
  unfold xList
  split_ifs with hc'
  · have := (key m (by omega) (by omega) (((N : ℤ) - p - m + u).toNat) (by omega)).2
    rwa [show ((N : ℤ) - ((N : ℤ) - p - m)).toNat = q + m by omega]
  · rfl

/-- **The regular induction on a coequal pair.**  `p` generates the subgroup of the
support of `X` on its first diagonal and `d` is the least period of the opposite profile.  The
signal premise is vacuous when `q ≠ p`. -/
theorem _root_.SkewExistenceAyb.Coequal.regular_induction (h : Coequal F G N) {n q : ℕ}
    (hn : n ≤ N) (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N n)
    (hq : diagList (ent h.xM) N q ≠ 0) (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (ht : ∃ t < q, diagList (ent h.turn.xM) n t ≠ 0)
    (hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) :
    ∃ (φ : PowerSeries HField) (p d : ℤ),
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      AddSubgroup.closure (support (intList (diagList (ent h.xM) N))) =
        AddSubgroup.zmultiples p ∧
      (((q : ℤ) = p → ∀ c : ℕ, c < q →
          (∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ c → p ≤ i → i + u ≤ N - p → xList h φ u i = 0) →
          ∀ s, 0 < s → s ≤ c → coeff (q + s) h.ratio = 0) →
        ∀ r : ℕ, 0 < r → (r : ℤ) < p →
        XRegular d (xList h φ) r ∧ YRegular N p d ((N - n : ℕ) : ℤ) (yList h φ (N - n)) r ∧
          XGrid N p d q (xList h φ) r ∧
          YSingular N p d ((N - n : ℕ) : ℤ) q (yList h φ (N - n)) r) := by
  obtain ⟨φ, p, d, G₀, h0, h1, hA, hT⟩ :=
    h.exists_topLists_of_signal hn vX vY hq hmin ht hint
  exact ⟨φ, p, d, h0, h1, hA, fun hsig => (hT hsig).regular_induction⟩

end SkewExistenceAyb.Top
