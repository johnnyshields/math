/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Exchange

/-!
# The bridge between contexts and pairs, and balance

Formalizes `shields-2026-skew-ribbon-cuts.tex`, the proof of `thm:positions`(i) (`eq:bridge` and the
balance of the contexts on the components of `H_t`), and the weighted form used in `sec:transport`.

For part weights `wt g s` in a commutative semiring with cancellation of addition, constant on the
components of the graphs `H_u` (the births of `P, Q`) at the offsets `u`, `u + g ≤ n`, the weighted
contexts `ctxW n wt P t K` of `[P, P^*]` and `ctxW n wt Q t K` agree on every union `K` of components
of `H_t`, provided they agree over all starts at every smaller total and at `t` (`ctxW_balanced`).
The induction: the three-arm sums `[P, P^*, Q]`, `[P, Q, P^*]` are regrouped by the last arm
(`triSumW_regroup`), the exchange `joinW_births` replaces the pairs `[P, Q]` by `[Q, P]`, and the
hypothesis over all starts replaces `[Q, Q^*, Q]` by `[Q, P, P^*]` (`bridge_stepW`).

For ribbons `P, Q` of weight `n` with equal inventories the weights `part g` (the monomial of one part
of length `g`, independent of the start) give `ctxPoly` and `joinPoly` (`ctxW_part`, `joinW_part`), and
the hypothesis over all starts is `eq:marked` (`ctxPoly_univ_eq`): on a union `K` of components of
`H_t^-` the contexts and pairs satisfy `C_P(K) + J_Q(K) = C_Q(K) + J_P(K)` (`bridge`); on a union `K`
of components of `H_t` the contexts are equinumerous (`ctx_balanced`).
-/

namespace SkewRibbonCuts
namespace Marked

open SkewRibbonCoarsenings Finset Exchange

variable {R : Type*}

/-- The part weights at the absolute starts, read on the reversed ribbon: a part of length `g` at
the offset `s` of the right arm starts at `n - g - s`. -/
def wtR (n : ℕ) (wt : ℕ → ℕ → R) : ℕ → ℕ → R := fun g s => wt g (n - g - s)

section Semiring
variable [CommSemiring R]

/-- `C_P(K)` with weights: the contexts `[P, P^*]` of total weight `t` with first weight in `K`,
the parts of the right arm weighted at their absolute starts. -/
noncomputable def ctxW (n : ℕ) (wt : ℕ → ℕ → R) (P : Finset ℕ) (t : ℕ) (K : Finset ℕ) : R :=
  ∑ a ∈ K, pfxW wt P a * pfxW (wtR n wt) (revCuts n P) (t - a)

/-- The weighted three-arm sums. -/
noncomputable def triSumW (f g h : ℕ → R) (t : ℕ) (K : Finset ℕ) : R :=
  ∑ a ∈ K, f a * ∑ c ∈ range (t - a + 1), g (t - a - c) * h c

lemma conv_comm_W (g h : ℕ → R) (m : ℕ) :
    ∑ c ∈ range (m + 1), g (m - c) * h c = ∑ c ∈ range (m + 1), h (m - c) * g c := by
  calc ∑ c ∈ range (m + 1), g (m - c) * h c
      = ∑ c ∈ range (m + 1), (fun c => g (m - c) * h c) (m + 1 - 1 - c) :=
        (Finset.sum_range_reflect _ _).symm
    _ = ∑ c ∈ range (m + 1), h (m - c) * g c := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have := Finset.mem_range.1 hc
        simp only []
        rw [show m + 1 - 1 - c = m - c by omega, show m - (m - c) = c by omega, mul_comm]

lemma triSumW_comm (f g h : ℕ → R) (t : ℕ) (K : Finset ℕ) :
    triSumW f g h t K = triSumW f h g t K := by
  unfold triSumW
  exact Finset.sum_congr rfl fun a _ => by rw [conv_comm_W g h]

lemma triSumW_regroup (f g h : ℕ → R) {t : ℕ} {K : Finset ℕ} (hK : ∀ a ∈ K, a ≤ t) :
    triSumW f g h t K =
      ∑ c ∈ range (t + 1), h c * ∑ a ∈ K.filter (fun a => a ≤ t - c), f a * g (t - c - a) := by
  unfold triSumW
  simp_rw [Finset.mul_sum]
  have hiff : ∀ a c : ℕ, (a ∈ K ∧ c ∈ range (t - a + 1)) ↔
      (a ∈ K.filter (fun a => a ≤ t - c) ∧ c ∈ range (t + 1)) := by
    intro a c
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hc⟩
      have := hK a ha
      exact ⟨⟨ha, by omega⟩, by omega⟩
    · rintro ⟨⟨ha, hac⟩, hc⟩
      have := hK a ha
      exact ⟨ha, by omega⟩
  rw [Finset.sum_comm' hiff]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  rw [show t - a - c = t - c - a by omega]
  ring

lemma pfxW_zero (wt : ℕ → ℕ → R) (P : Finset ℕ) : pfxW wt P 0 = 1 := by
  classical
  simp [pfxW, gfw_zero]

/-- The weighted exchange at the births, for weights constant on the components of the graphs
`H_u` at the offsets `u`, `u + g ≤ t`. -/
theorem joinW_births (wt : ℕ → ℕ → R) (P Q : Finset ℕ) (t : ℕ) {K : Finset ℕ}
    (hK : IsClosed (births P Q t) t K)
    (hW : ∀ g u s s', u + g ≤ t → Reach (births P Q u) u s s' → wt g s = wt g s') :
    joinW wt P Q t K = joinW wt Q P t K :=
  joinW_exchange (hcp_births P Q t) hK wt fun g u s s' h hr =>
    hW g u s s' h ((reach_births_restrict (by omega : u ≤ t)).1 hr)

end Semiring

section Ring
variable [CommSemiring R] [IsRightCancelAdd R]

omit [IsRightCancelAdd R] in
/-- The weight of every start of a context, the third arm excluded: the full sum `ctxW` at total
`m` over all starts equals the sum over the last two arms of the triple. -/
lemma inner_ctxW (n : ℕ) (wt : ℕ → ℕ → R) (P : Finset ℕ) (m : ℕ) :
    ∑ c ∈ range (m + 1), pfxW (wtR n wt) (revCuts n P) (m - c) * pfxW wt P c =
      ctxW n wt P m (range (m + 1)) := by
  unfold ctxW
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [IsRightCancelAdd R] in
lemma inner_ctxW' (n : ℕ) (wt : ℕ → ℕ → R) (P : Finset ℕ) (m : ℕ) :
    ∑ c ∈ range (m + 1), pfxW wt P (m - c) * pfxW (wtR n wt) (revCuts n P) c =
      ctxW n wt P m (range (m + 1)) := by
  rw [conv_comm_W]
  exact inner_ctxW n wt P m

/-- The bridge step with weights. -/
lemma bridge_stepW {n : ℕ} {P Q : Finset ℕ} (wt : ℕ → ℕ → R)
    (hW : ∀ g u s s', u + g ≤ n → Reach (births P Q u) u s s' → wt g s = wt g s')
    (hU : ∀ m < n, ctxW n wt P m (range (m + 1)) = ctxW n wt Q m (range (m + 1)))
    {t : ℕ} (ht : t < n)
    (hih : ∀ t' < t, ∀ K, IsClosed (births P Q t') t' K →
      ctxW n wt P t' K = ctxW n wt Q t' K)
    {K : Finset ℕ} (hK : IsClosed (births P Q (t - 1)) t K) :
    ctxW n wt P t K + joinW wt Q P t K = ctxW n wt Q t K + joinW wt P Q t K := by
  have hKt : ∀ a ∈ K, a ≤ t := fun a ha => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hK.1 ha))
  have hKc : ∀ c, 1 ≤ c → c ≤ t →
      IsClosed (births P Q (t - c)) (t - c) (K.filter fun a => a ≤ t - c) :=
    fun c h1 h2 => isClosed_restrict (s := t - 1) (by omega) (by omega) hK
  have hK0 : K.filter (fun a => a ≤ t) = K :=
    Finset.filter_true_of_mem fun a ha => by have := hKt a ha; omega
  set pL : Finset ℕ → ℕ → R := fun P a => pfxW wt P a with hpL
  set pR : Finset ℕ → ℕ → R := fun P a => pfxW (wtR n wt) (revCuts n P) a with hpR
  have R1 : triSumW (pL P) (pR P) (pL Q) t K =
      ∑ c ∈ range (t + 1), pL Q c * ctxW n wt P (t - c) (K.filter fun a => a ≤ t - c) :=
    triSumW_regroup _ _ _ hKt
  have R2 : triSumW (pL P) (pL Q) (pR P) t K =
      ∑ c ∈ range (t + 1), pR P c * joinW wt P Q (t - c) (K.filter fun a => a ≤ t - c) :=
    triSumW_regroup _ _ _ hKt
  have R3 : triSumW (pL Q) (pR Q) (pL Q) t K =
      ∑ c ∈ range (t + 1), pL Q c * ctxW n wt Q (t - c) (K.filter fun a => a ≤ t - c) :=
    triSumW_regroup _ _ _ hKt
  have R4 : triSumW (pL Q) (pL P) (pR P) t K =
      ∑ c ∈ range (t + 1), pR P c * joinW wt Q P (t - c) (K.filter fun a => a ≤ t - c) :=
    triSumW_regroup _ _ _ hKt
  rw [Finset.sum_range_succ'] at R1 R2 R3 R4
  simp only [hpL, hpR, pfxW_zero, one_mul, Nat.sub_zero] at R1 R2 R3 R4
  simp only [hK0] at R1 R2 R3 R4
  have hRC : ∑ i ∈ range t, pL Q (i + 1) *
        ctxW n wt P (t - (i + 1)) (K.filter fun a => a ≤ t - (i + 1)) =
      ∑ i ∈ range t, pL Q (i + 1) *
        ctxW n wt Q (t - (i + 1)) (K.filter fun a => a ≤ t - (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [hih (t - (i + 1)) (by omega) _ (hKc (i + 1) (by omega) (by omega))]
  have hRJ : ∑ i ∈ range t, pR P (i + 1) *
        joinW wt P Q (t - (i + 1)) (K.filter fun a => a ≤ t - (i + 1)) =
      ∑ i ∈ range t, pR P (i + 1) *
        joinW wt Q P (t - (i + 1)) (K.filter fun a => a ≤ t - (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [joinW_births wt P Q (t - (i + 1)) (hKc (i + 1) (by omega) (by omega))
      (fun g u s s' h hr => hW g u s s' (by omega) hr)]
  have E1 := triSumW_comm (pL P) (pR P) (pL Q) t K
  have E2 : triSumW (pL Q) (pR Q) (pL Q) t K = triSumW (pL Q) (pL P) (pR P) t K := by
    unfold triSumW
    refine Finset.sum_congr rfl fun a ha => ?_
    have hat := hKt a ha
    simp only [hpL, hpR]
    rw [inner_ctxW, inner_ctxW', hU (t - a) (by omega)]
  have h1 := R1.symm.trans (E1.trans R2)
  have h2 := R3.symm.trans (E2.trans R4)
  rw [hRC, hRJ] at h1
  generalize (∑ i ∈ range t, pL Q (i + 1) *
        ctxW n wt Q (t - (i + 1)) (K.filter fun a => a ≤ t - (i + 1))) = RQ at h1 h2
  generalize (∑ i ∈ range t, pR P (i + 1) *
        joinW wt Q P (t - (i + 1)) (K.filter fun a => a ≤ t - (i + 1))) = RJ at h1 h2
  refine add_right_cancel (b := RQ + RJ) ?_
  calc ctxW n wt P t K + joinW wt Q P t K + (RQ + RJ)
      = (RQ + ctxW n wt P t K) + (RJ + joinW wt Q P t K) := by abel
    _ = (RJ + joinW wt P Q t K) + (RQ + ctxW n wt Q t K) := by rw [h1, ← h2]
    _ = ctxW n wt Q t K + joinW wt P Q t K + (RQ + RJ) := by abel

/-- Balance of the weighted contexts on every union of components of `H_t`, from the weighted
contexts over all starts. -/
theorem ctxW_balanced {n : ℕ} {P Q : Finset ℕ} (wt : ℕ → ℕ → R)
    (hW : ∀ g u s s', u + g ≤ n → Reach (births P Q u) u s s' → wt g s = wt g s')
    (hU : ∀ m < n, ctxW n wt P m (range (m + 1)) = ctxW n wt Q m (range (m + 1))) :
    ∀ t, t < n → ∀ K, IsClosed (births P Q t) t K → ctxW n wt P t K = ctxW n wt Q t K := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht K hK
    have hb := bridge_stepW wt hW hU ht (fun t' ht' K hK' => ih t' ht' (by omega) K hK')
      (isClosed_pred hK)
    rw [joinW_births wt P Q t hK (fun g u s s' h hr => hW g u s s' (by omega) hr)] at hb
    exact add_right_cancel hb

end Ring

end Marked

/-! ### The unweighted contexts -/

section Poly

open SkewRibbonCoarsenings Exchange Marked

/-- The weight of a gap of length `g`, independent of its start: the monomial `part g`. -/
noncomputable abbrev partWt : ℕ → ℕ → Poly := fun g _ => part g

lemma ctxW_part (n : ℕ) (P : Finset ℕ) (t : ℕ) (K : Finset ℕ) :
    ctxW n partWt P t K = ctxPoly n P t K := by
  unfold ctxW ctxPoly
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : wtR n partWt = partWt := rfl
  simp only [pfxW, h, partWt, prefPoly_eq_gf]

lemma joinW_part (P Q : Finset ℕ) (t : ℕ) (K : Finset ℕ) :
    joinW partWt P Q t K = joinPoly P Q t K := by
  unfold joinW joinPoly
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [pfxW, partWt, prefPoly_eq_gf]

/-- Balance of the contexts on every union of components of `H_t`. -/
theorem ctx_balanced {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {t : ℕ} (ht : t < n) {K : Finset ℕ}
    (hK : IsClosed (births P Q t) t K) : ctxPoly n P t K = ctxPoly n Q t K := by
  have := ctxW_balanced (n := n) (P := P) (Q := Q) partWt (fun _ _ _ _ _ _ => rfl)
    (fun m hm => by rw [ctxW_part, ctxW_part]; exact ctxPoly_univ_eq hP hQ hG hm) t ht K hK
  rwa [ctxW_part, ctxW_part] at this

/-- `eq:bridge`: on a union of components of `H_t^-`, `C_P(K) - C_Q(K) = J_P(K) - J_Q(K)`, stated
without subtraction. -/
theorem bridge {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {t : ℕ} (ht : t < n) {K : Finset ℕ}
    (hK : IsClosed (births P Q (t - 1)) t K) :
    ctxPoly n P t K + joinPoly Q P t K = ctxPoly n Q t K + joinPoly P Q t K := by
  have := bridge_stepW (n := n) (P := P) (Q := Q) partWt (fun _ _ _ _ _ _ => rfl)
    (fun m hm => by rw [ctxW_part, ctxW_part]; exact ctxPoly_univ_eq hP hQ hG hm) ht
    (fun t' ht' K hK' => by
      rw [ctxW_part, ctxW_part]; exact ctx_balanced hP hQ hG (by omega) hK') hK
  rwa [ctxW_part, ctxW_part, joinW_part, joinW_part] at this

end Poly

open SkewRibbonCoarsenings Finset

open Classical in
/-- The marked coarsenings with a marked start in `S ⊆ {0, …, t}` and exterior `M` are the
coefficient at `M` of `C_P(S)`. -/
lemma classCount_eq_ctx {n : ℕ} {P : Finset ℕ} (hP : IsCutSet n P) {t : ℕ} (ht : t < n)
    (R : Fam) (M : Multiset ℕ) (a : ℕ) :
    classCount n P R t M a =
      (ctxPoly n P t ((range (t + 1)).filter (R t a))).coeff M := by
  unfold classCount ctxPoly
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbt : b ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hb).1)
  rw [markedCount_eq, markedPoly_eq hP ht hbt]

/-- `thm:positions`(i), balance: the family `finest P Q` is balanced for `P, Q`. -/
theorem finest_balanced' {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) : BalancedThrough n P Q (finest P Q) (n - 1) := by
  intro t ht M a _
  by_cases htn : t < n
  · rw [classCount_eq_ctx hP htn, classCount_eq_ctx hQ htn]
    classical
    have hS : IsClosed (births P Q t) t ((range (t + 1)).filter (finest P Q t a)) :=
      isClosed_component (births P Q t) t a
    rw [ctx_balanced hP hQ hG htn hS]
  · -- `n = 0`: no gap has length `n - t = 0`
    have hn : n = 0 := by omega
    subst hn
    have hz : ∀ (R : Finset ℕ) (b : ℕ), markedCount 0 R t M b = 0 := by
      intro R b
      simp [markedCount, IsGap]
    unfold classCount
    simp [hz]

end SkewRibbonCuts
