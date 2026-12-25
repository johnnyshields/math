/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.WiderItem
import SkewExistenceAyb.Wrapped.SingleStop
import SkewExistenceAyb.Wrapped.SingleRows
import SkewExistenceAyb.Induction.NoDrop

/-!
# The stopped ratio of a single visible layer

`shields-2026-skew-existence-ayb.tex`, `app:cutoffs`, "A single visible layer" at `D = s = p`.
Below the first counted cost `κ` the only positive posts are the caps of `eq:one-cap`, so the
principal square vanishes through `κ - 1`, and an interior active position gives the two stopped
powers.  With only the two active sites `p`, `m - p` the losses are at most two, so such a position
exists whenever both readings lose more than two.  The width `γ = N - m` is positive, since
`m < n ≤ N`.

* `exists_interior_of_lose`: the interior active position.
* `stoppedRatio_single`: `Wrapped.StoppedRatio`.
* `physical_rows_single`: the physical rows `p + i`, `0 < i < κ`, which
  `Wrapped.single_layer_window` takes as input.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewExistenceAyb.Boxes SkewExistenceAyb.Wrapped SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F B : Diagram} {N m n Q t D q₀ p l₀ R γ κ : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- A change of variable leaves the entries through the lowest total unchanged. -/
private theorem substXY_lowest {Ψ : PowerSeries HField}
    (h0 : PowerSeries.constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1) (mN : m ≤ N)
    (vX : VanishesBelow (ent h.xM) N m) {i j : ℕ} (d : i + j ≤ m) :
    substXY Ψ (ent h.xM) i j = ent h.xM i j := by
  unfold substXY
  rw [sum_eq_single i, sum_eq_single j]
  · rw [powC_self h0 h1, powC_self h0 h1, one_mul, one_mul]
  · intro q hq e
    rw [mem_range] at hq
    rw [vX i q (by omega) (by omega) (by omega), mul_zero]
  · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c
  · intro q hq e
    rw [mem_range] at hq
    refine sum_eq_zero fun r hr => ?_
    rw [mem_range] at hr
    rw [vX q r (by omega) (by omega) (by omega), mul_zero]
  · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c

/-- **The two-site case is excluded** (`subsec:no-drop`, "with only two active sites use
`lem:losses`"): if the changed carrier vanishes in the totals `(m, N]` and both readings lose more
than two, there is an active position strictly between `Q` and `m - Q`. -/
theorem exists_interior_of_lose {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1) (mN : m ≤ N)
    (vX : VanishesBelow (ent h.xM) N m)
    (vis : ∀ i j, m < i + j → i + j ≤ N → substXY Ψ (ent h.xM) i j = 0)
    (least : ∀ i < Q, ent h.xM i (m - i) = 0) (lose : TwoReadingsLose F B) :
    ∃ a, Q < a ∧ a < m - Q ∧ ent h.xM a (m - a) ≠ 0 := by
  classical
  by_contra none
  set Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
    Matrix.of fun i j => powC Ψ i.val j.val with hΦ
  have low : ∀ i j : Fin (N + 1), i < j → Φ i j = 0 := fun i j c => powC_of_lt zero c
  have diag : ∀ i : Fin (N + 1), Φ i i = 1 := fun i => powC_self zero one _
  have short : ∀ (i : Fin (N + 1)) (f : ℕ → HField),
      ∑ p : Fin (N + 1), powC Ψ i.val p.val * f p.val
        = ∑ p ∈ range (i.val + 1), powC Ψ i.val p * f p := by
    intro i f
    rw [Fin.sum_univ_eq_sum_range (fun p => powC Ψ i.val p * f p)]
    refine (sum_subset (range_mono (by omega)) fun p _ hp => ?_).symm
    rw [mem_range] at hp
    rw [powC_of_lt zero (by omega), zero_mul]
  have value : ∀ i j : Fin (N + 1),
      (Φ * h.xM * Φ.transpose) i j = substXY Ψ (ent h.xM) i.val j.val := by
    intro i j
    have e : (Φ * h.xM * Φ.transpose) i j = ∑ p : Fin (N + 1), powC Ψ i.val p.val
        * ∑ q : Fin (N + 1), powC Ψ j.val q.val * ent h.xM p.val q.val := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      rw [ent_of_lt _ p.isLt q.isLt, hΦ, Matrix.of_apply, Matrix.of_apply, Fin.eta, Fin.eta]
      ring
    rw [e, short i (fun p => ∑ q : Fin (N + 1), powC Ψ j.val q.val * ent h.xM p q.val), substXY]
    refine sum_congr rfl fun p _ => ?_
    rw [short j (fun q => ent h.xM p q), mul_sum]
    exact sum_congr rfl fun q _ => by ring
  have count := losses_le_active h mN vX Φ low diag fun i j lo hi => by
    rw [value]
    exact vis _ _ lo hi
  have two : ((range (m + 1)).filter fun a => diagList (ent h.xM) m a ≠ 0)
      ⊆ {Q, m - Q} := by
    intro a ha
    rw [mem_filter, mem_range] at ha
    have ne : ent h.xM a (m - a) ≠ 0 := by
      have := ha.2
      rwa [diagList, ite_eq_left (by omega : a ≤ m)] at this
    have Qa : Q ≤ a := by
      by_contra c
      exact ne (least a (by omega))
    have am : a ≤ m - Q := by
      by_contra c
      refine ne ?_
      rw [h.ent_skew, neg_eq_zero]
      have := least (m - a) (by omega)
      rwa [show m - (m - a) = a by omega] at this
    rw [mem_insert, mem_singleton]
    by_contra c
    rw [not_or] at c
    exact none ⟨a, by omega, by omega, ne⟩
  have := (card_le_card two).trans card_le_two
  have := lose.1
  omega

/-- **`Wrapped.StoppedRatio` at `D = s = p`.** -/
theorem stoppedRatio_single (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l₀ W')
    (pre : Prepared h m Q p X Y) (dat : SingleData X N m n Q p R γ 0)
    (norm : ∀ u, γ < u → u < p → X (m - Q) (Q + u) = 0)
    (Qp : Q = p) (pD : p ≤ D) (κp : κ < p)
    (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I)
    (lose : TwoReadingsLose F B) :
    StoppedRatio h p κ := by
  have double := data.double
  have DQ := data.lag_le
  obtain rfl : D = Q := by omega
  subst Qp
  have mR := dat.mR
  have NR := dat.NR
  have γp := dat.γp
  have mN : m ≤ N := by omega
  have γ0 : 0 < γ := by
    have := dat.mn
    have := dat.nN
    omega
  have Qm : D ∣ m := by
    rw [mR]
    exact dvd_mul_left _ _
  obtain ⟨Ψ, Ψ0, Ψ1, eX⟩ := changed_subst pre.1
  -- totals strictly between `m` and `N` carry no multiple of the period
  have gap : ∀ i j, m < i + j → i + j ≤ N → X i j = 0 := by
    intro i j lo hi
    by_contra z
    obtain ⟨di, dj⟩ := dat.grid i j (by omega) z
    have d := Nat.dvd_sub (Nat.dvd_add di dj) Qm
    have := Nat.le_of_dvd (by omega) d
    omega
  have lead : ∀ i j, i + j ≤ N →
      substXY Ψ (ent h.xM) i j = if i + j = m then ent h.xM i j else 0 := by
    intro i j tot
    split_ifs with e
    · exact substXY_lowest Ψ0 Ψ1 mN data.vX e.le
    rcases lt_or_gt_of_ne e with d | d
    · rw [substXY_lowest Ψ0 Ψ1 mN data.vX d.le, data.vX i j (by omega) (by omega) d]
    · rw [← eX]
      exact gap i j d tot
  have period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → D ∣ i := by
    intro i im ne
    have s : (i : ℤ) ∈ Function.support (intList (diagList (ent h.xM) m)) := by
      rw [Function.mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast,
        diagList, ite_eq_left im]
      exact ne
    have := AddSubgroup.subset_closure s
    rw [LD.gen, SetLike.mem_coe, Int.mem_zmultiples_iff] at this
    exact_mod_cast this
  have vanish : ∀ i j, i + D ≤ m → j + D ≤ m → m < i + j → i + j ≤ m + (κ - 1) →
      substXY Ψ (ent h.xM) i j = 0 := by
    intro i j iP jP lo hi
    rw [← eX]
    rcases Nat.lt_or_ge (i + j) (N + 1) with c | c
    · exact gap i j lo (by omega)
    by_contra z
    obtain ⟨u, hu⟩ : ∃ u, u = i + j - m := ⟨_, rfl⟩
    have mate : R * D + u - i = j := by omega
    refine first u (by omega) (by omega) i ⟨by omega, by rwa [mate], ?_⟩
    rw [mate]
    have two : ∀ k, D ∣ k → D < k → ∃ y, 2 ≤ y ∧ k = y * D := by
      intro k dk kD
      obtain ⟨y, rfl⟩ := dk
      refine ⟨y, ?_, mul_comm _ _⟩
      by_contra c'
      have : y ≤ 1 := by omega
      have := Nat.mul_le_mul_left D this
      omega
    by_cases di : D ∣ i
    · exact Or.inr (Or.inl (two i di (by omega)))
    by_cases dj : D ∣ j
    · exact Or.inr (Or.inr (two j dj (by omega)))
    exact Or.inl ⟨di, dj⟩
  obtain ⟨a, Qa, am, activeA⟩ := exists_interior_of_lose Ψ0 Ψ1 mN data.vX
    (fun i j lo hi => by rw [lead i j hi, ite_eq_right (by omega)]) data.minX lose
  have ratio := ratio_of_interior (h := h) (H := γ) (c := κ - 1) Ψ0 Ψ1 (by omega) γ0 γp Qm
    double data.vX lead data.activeX data.minX period data.lag_eq data.lag_ne (by omega) vanish
    Qa am activeA
  exact fun i i0 iκ => ratio i i0 (by omega)

/-- **The physical rows `p + i`, `0 < i < κ`, of a single visible layer vanish.** -/
theorem physical_rows_single (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l₀ W')
    (pre : Prepared h m Q p X Y) (dat : SingleData X N m n Q p R γ 0)
    (norm : ∀ u, γ < u → u < p → X (m - Q) (Q + u) = 0)
    (Qp : Q = p) (pD : p ≤ D) (κp : κ < p)
    (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I)
    (lose : TwoReadingsLose F B) :
    ∀ i, 0 < i → i < κ → ∀ a ≤ N, ent h.xM (p + i) a = 0 := by
  have double := data.double
  have DQ := data.lag_le
  have mN : m ≤ N := by
    have := dat.mR
    have := dat.NR
    omega
  exact physical_rows_of_stopped h LD.p_pos κp.le (by omega)
    (fun i hi => data.lag_eq i (by omega))
    (stoppedRatio_single data LD pre dat norm Qp pD κp first lose)

end SkewExistenceAyb.OneShort
