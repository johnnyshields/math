/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.LaterInduction
import SkewExistenceAyb.Boundary.TopEntry
import SkewExistenceAyb.Boundary.Pure
import SkewExistenceAyb.Boundary.Pivot
import SkewExistenceAyb.Boundary.Active
import SkewExistenceAyb.Algebra.LowestBridge

/-!
# The two lists of a coequal pair with a full first diagonal

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:full-coordinates`: the substitution
clearing `X'_{N-q,q+u}`, the lists `eq:full-lists`, their oddness and supports, and
`eq:full-sum`; and, when `q ≠ p`, the regular induction of `sec:top` on them.

* `exists_normalization`: the change of variable.
* `Coequal.exists_topLists`: the data of `TopLists` from a coequal pair.
* `Coequal.regular_vanishing`: the regular vanishing of the matrix entries when `q ≠ p`.
-/

namespace SkewExistenceAyb.Top

open SkewGluing SkewRestorationClock.Words Matrix Function Finset
open PowerSeries (coeff X)

variable {F G : Diagram} {N : ℕ}

/-! ## The substitution -/

/-- A substitution `z + O(z^2)` clearing `X'_{N-q,q+u}` for `0 < u < p`. -/
theorem exists_normalization (h : Coequal F G N) (vX : VanishesBelow (ent h.xM) N N)
    {p q : ℕ} (hq0 : 0 < q) (hqN : q ≤ N) (hpq : p ∣ q) (hpN : p ∣ N)
    (hq : diagList (ent h.xM) N q ≠ 0)
    (grid : ∀ i ≤ N, diagList (ent h.xM) N i ≠ 0 → p ∣ i) :
    ∃ φ : PowerSeries HField, PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      ∀ u, 0 < u → u < p → substXY φ (ent h.xM) (N - q) (q + u) = 0 := by
  have vX' : ∀ i j, i + j < N → ent h.xM i j = 0 := fun i j hij =>
    vX i j (by omega) (by omega) hij
  have hM : ent h.xM (N - q) q ≠ 0 := by
    rw [h.ent_skew, neg_ne_zero]
    rwa [diagList, ite_eq_left hqN] at hq
  -- the entries of total `N` which a change at degree `r + 1` can see vanish
  have hsrc : ∀ r, 0 < r → r < p → r ≤ N - q → ent h.xM (N - q - r) (q + r) = 0 := by
    intro r hr0 hrp hr
    by_contra c
    have h1 : diagList (ent h.xM) N (N - q - r) ≠ 0 := by
      rw [diagList, ite_eq_left (by omega), show N - (N - q - r) = q + r by omega]
      exact c
    have h2 := grid _ (by omega) h1
    have h3 : p ∣ r := by
      have h4 := Nat.dvd_sub (Nat.dvd_sub hpN hpq) h2
      rwa [show N - q - (N - q - r) = r by omega] at h4
    exact absurd (Nat.le_of_dvd hr0 h3) (by omega)
  have main : ∀ k, ∃ φ : PowerSeries HField, PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      ∀ u, 0 < u → u ≤ k → u < p → substXY φ (ent h.xM) (N - q) (q + u) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨X, PowerSeries.constantCoeff_X, by simp, fun u hu hu' => by omega⟩
    | succ k ih =>
      obtain ⟨φ, h0, h1, hz⟩ := ih
      by_cases hk : k + 1 < p
      swap
      · exact ⟨φ, h0, h1, fun u hu _ hup => hz u hu (by omega) hup⟩
      set δ : HField := -substXY φ (ent h.xM) (N - q) (q + (k + 1))
        / ((q : HField) * ent h.xM (N - q) q) with hδ
      set ψ : PowerSeries HField := φ + PowerSeries.monomial (k + 2) δ with hψ
      have hcoeff : ∀ j, j ≠ k + 2 → coeff j ψ = coeff j φ := fun j hj => by
        rw [hψ, map_add, PowerSeries.coeff_monomial, ite_eq_right hj, add_zero]
      have hψ0 : PowerSeries.constantCoeff ψ = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff 0 (by omega),
          PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
      have hψ1 : coeff 1 ψ = 1 := by rw [hcoeff 1 (by omega), h1]
      refine ⟨ψ, hψ0, hψ1, fun u hu huk hup => ?_⟩
      rcases lt_or_eq_of_le huk with huk | rfl
      · have := substXY_fresh (φ := ψ) (ψ := φ) hψ0 h0 hψ1 h1 (r := u) hu (δ := 0)
          (fun j hj => hcoeff j (by omega)) (by rw [add_zero, hcoeff _ (by omega)])
          (M := ent h.xM) (m := N) (Q := q) hqN vX' (hsrc u hu hup)
        rw [zero_mul, zero_mul, sub_eq_zero] at this
        rw [this]
        exact hz u hu (by omega) hup
      · have := substXY_fresh (φ := ψ) (ψ := φ) hψ0 h0 hψ1 h1 (r := k + 1) hu (δ := δ)
          (fun j hj => hcoeff j (by omega))
          (by rw [hψ, map_add, PowerSeries.coeff_monomial_same])
          (M := ent h.xM) (m := N) (Q := q) hqN vX' (hsrc _ hu hup)
        have hq' : (q : HField) ≠ 0 := Nat.cast_ne_zero.2 hq0.ne'
        have e : δ * (q : HField) * ent h.xM (N - q) q
            = -substXY φ (ent h.xM) (N - q) (q + (k + 1)) := by
          rw [mul_assoc, hδ, div_mul_cancel₀ _ (mul_ne_zero hq' hM)]
        rw [e] at this
        linear_combination this
  obtain ⟨φ, h0, h1, hz⟩ := main p
  exact ⟨φ, h0, h1, fun u hu hup => hz u hu hup.le hup⟩

/-! ## The lists -/

/-- `x^u_i = X'_{N-i,i+u}`, zero when an exponent leaves `[0, N]`. -/
noncomputable def xList (h : Coequal F G N) (φ : PowerSeries HField) (u : ℕ) (i : ℤ) : HField :=
  if 0 ≤ i ∧ i ≤ N ∧ i + u ≤ N then substXY φ (ent h.xM) (N - i).toNat (i + u).toNat else 0

/-- `y^v_i = Y'_{N-i,i+v-H}`, zero when an exponent leaves `[0, N]`. -/
noncomputable def yList (h : Coequal F G N) (φ : PowerSeries HField) (H v : ℕ) (i : ℤ) : HField :=
  if 0 ≤ i ∧ i ≤ N ∧ (H : ℤ) ≤ i + v ∧ i + v - H ≤ N then
    substXY φ (ent h.turn.xM) (N - i).toNat (i + v - H).toNat
  else 0

/-- A substitution of a skew array is skew. -/
private theorem substXY_skew {φ : PowerSeries HField} {M : ℕ → ℕ → HField}
    (hM : ∀ i j, M i j = -M j i) (i j : ℕ) : substXY φ M i j = -substXY φ M j i := by
  rw [substXY, substXY, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [hM]
  ring

/-- Vanishing rows of `M` below `q` stay vanishing. -/
private theorem substXY_row {φ : PowerSeries HField} {M : ℕ → ℕ → HField} {q : ℕ}
    (hM : ∀ i < q, ∀ j, M i j = 0) {i : ℕ} (hi : i < q) (j : ℕ) : substXY φ M i j = 0 :=
  sum_eq_zero fun a ha => sum_eq_zero fun b _ => by
    have := mem_range.1 ha
    rw [hM a (by omega), mul_zero]

private theorem ent_zero_row (h : Coequal F G N) (j : ℕ) : ent h.xM 0 j = 0 := by
  by_cases hj : j < N + 1
  · rw [ent_of_lt _ (Nat.succ_pos N) hj]
    exact h.xM_zero_row _
  · exact dite_eq_right fun c => hj c.2

theorem xList_skew (h : Coequal F G N) (φ : PowerSeries HField) (u : ℕ) (i : ℤ) :
    xList h φ u (N - u - i) = -xList h φ u i := by
  unfold xList
  by_cases hc : 0 ≤ i ∧ i ≤ N ∧ i + u ≤ N
  · rw [ite_eq_left (by omega), ite_eq_left hc, substXY_skew h.ent_skew]
    congr 3 <;> omega
  · rw [ite_eq_right (by omega), ite_eq_right hc, neg_zero]

theorem yList_skew (h : Coequal F G N) (φ : PowerSeries HField) (H v : ℕ) (i : ℤ) :
    yList h φ H v (N + H - v - i) = -yList h φ H v i := by
  unfold yList
  by_cases hc : 0 ≤ i ∧ i ≤ N ∧ (H : ℤ) ≤ i + v ∧ i + v - H ≤ N
  · rw [ite_eq_left (by omega), ite_eq_left hc, substXY_skew h.turn.ent_skew]
    congr 3 <;> omega
  · rw [ite_eq_right (by omega), ite_eq_right hc, neg_zero]

/-- One half of a cyclic coefficient of `eq:polarized`, in the lists. -/
private theorem polTerm_lists (h : Coequal F G N) {φ : PowerSeries HField} {n H : ℕ}
    (hH : n + H = N) (vX : ∀ i j, i + j < N → substXY φ (ent h.xM) i j = 0)
    (vY : ∀ i j, i + j < n → substXY φ (ent h.turn.xM) i j = 0)
    {r a j k : ℕ} (ha : a ≤ N) (hj : j ≤ N) (hk : k ≤ N) (hsum : a + j + k + r = N + H) :
    polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) (N - a) (N - j) (N - k)
      = ∑ u ∈ range (r + 1),
          (xList h φ u a * yList h φ H (r - u) (j + a + u)
            - xList h φ u j * yList h φ H (r - u) k) := by
  set X' := substXY φ (ent h.xM) with hX'
  set Y' := substXY φ (ent h.turn.xM) with hY'
  rw [sum_sub_distrib, sub_eq_add_neg, polTerm]
  have key : ∀ (L s : ℕ) (g f : ℕ → HField), L + 1 ≤ s + (N + r + 1) → (∀ p < s, g p = 0) →
      (∀ u ≤ r, f u = if s + u ≤ L then g (s + u) else 0) →
      (∀ u, r < u → s + u ≤ L → g (s + u) = 0) →
      ∑ p ∈ range (L + 1), g p = ∑ u ∈ range (r + 1), f u := by
    intro L s g f hL hg hf hg0
    have h1 : ∑ p ∈ range (L + 1), g p
        = ∑ p ∈ range (s + (N + r + 1)), if p ≤ L then g p else 0 := by
      rw [← sum_subset (range_mono hL)]
      · exact sum_congr rfl fun p hp => (ite_eq_left (by have := mem_range.1 hp; omega)).symm
      · intro p _ hp
        rw [mem_range] at hp
        exact ite_eq_right (by omega)
    have h2 : ∑ p ∈ range s, (if p ≤ L then g p else 0) = 0 :=
      sum_eq_zero fun p hp => by rw [hg p (mem_range.1 hp), ite_self]
    have h3 : ∑ u ∈ range (r + 1), f u
        = ∑ u ∈ range (r + 1), if s + u ≤ L then g (s + u) else 0 :=
      sum_congr rfl fun u hu => hf u (by have := mem_range.1 hu; omega)
    rw [h1, sum_range_add, h2, zero_add, h3]
    symm
    refine sum_subset (range_mono (by omega)) fun u _ hu => ?_
    rw [mem_range] at hu
    split_ifs with hc
    · exact hg0 u (by omega) hc
    · rfl
  congr 1
  · refine key (N - j) a (fun p => X' (N - a) p * Y' (N - j - p) (N - k))
      (fun u => xList h φ u a * yList h φ H (r - u) (j + a + u)) (by omega)
      (fun p hp => by rw [vX _ _ (by omega), zero_mul]) (fun u hu => ?_) (fun u hu hc => ?_)
    · unfold xList yList
      rw [← hX', ← hY']
      by_cases hc : a + u ≤ N - j
      · rw [ite_eq_left hc, ite_eq_left (by omega), ite_eq_left (by omega)]
        congr 2 <;> omega
      · rw [ite_eq_right hc]
        refine mul_eq_zero_of_right _ (ite_eq_right (by omega))
    · exact mul_eq_zero_of_right _ (vY _ _ (by omega))
  · rw [← sum_neg_distrib]
    refine key (N - a) j (fun p => X' p (N - j) * Y' (N - k) (N - a - p))
      (fun u => -(xList h φ u j * yList h φ H (r - u) k)) (by omega)
      (fun p hp => by rw [vX _ _ (by omega), zero_mul]) (fun u hu => ?_) (fun u hu hc => ?_)
    · unfold xList yList
      rw [← hX', ← hY']
      by_cases hc : j + u ≤ N - a
      · rw [ite_eq_left hc, ite_eq_left (by omega), ite_eq_left (by omega), hX',
          substXY_skew h.ent_skew (j + u), neg_mul]
        congr 4 <;> omega
      · rw [ite_eq_right hc, neg_eq_zero]
        refine mul_eq_zero_of_right _ (ite_eq_right (by omega))
    · exact mul_eq_zero_of_right _ (vY _ _ (by omega))

/-- **`eq:full-sum`.** -/
theorem full_sum_lists (h : Coequal F G N) {φ : PowerSeries HField}
    (hφ : PowerSeries.constantCoeff φ = 0) {n H : ℕ} (hH : n + H = N)
    (vX : ∀ i j, i + j < N → substXY φ (ent h.xM) i j = 0)
    (vY : ∀ i j, i + j < n → substXY φ (ent h.turn.xM) i j = 0)
    {r : ℕ} {a j k : ℤ} (ha0 : 0 ≤ a) (ha : a ≤ N) (hj0 : 0 ≤ j) (hj : j ≤ N) (hk0 : 0 ≤ k)
    (hk : k ≤ N) (hsum : a + j + k = N + H - r) :
    ∑ u ∈ range (r + 1),
      (xList h φ u a * (yList h φ H (r - u) j - yList h φ H (r - u) (j + a + u))
        + xList h φ u j * (yList h φ H (r - u) k - yList h φ H (r - u) (k + j + u))
        + xList h φ u k * (yList h φ H (r - u) a - yList h φ H (r - u) (a + k + u))) = 0 := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  have ha' : a ≤ N := by omega
  have hj' : j ≤ N := by omega
  have hk' : k ≤ N := by omega
  have hpol := polarized_subst (φ := φ) hφ (ent h.xM) (ent h.turn.xM) (N := N)
    (fun a ha b hb c hc => h.polarized ha hb hc)
    (a := N - a) (b := N - j) (c := N - k) (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _)
  change polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) (N - a) (N - j) (N - k)
    + polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) (N - j) (N - k) (N - a)
    + polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) (N - k) (N - a) (N - j)
    = 0 at hpol
  rw [polTerm_lists h hH vX vY (r := r) ha' hj' hk' (by omega),
    polTerm_lists h hH vX vY (r := r) hj' hk' ha' (by omega),
    polTerm_lists h hH vX vY (r := r) hk' ha' hj' (by omega),
    ← sum_add_distrib, ← sum_add_distrib] at hpol
  rw [← neg_eq_zero, ← sum_neg_distrib, ← hpol]
  exact sum_congr rfl fun u _ => by ring

/-! ## The data of `TopLists` -/

/-- The rows of `X` below the lag `q` vanish. -/
private theorem rows_below_lag (h : Coequal F G N) {q : ℕ} (H : ActiveFirst h q) :
    ∀ i < q, ∀ j, ent h.xM i j = 0 := by
  obtain ⟨D, -, -, hu, hune, hrows, -⟩ := h.exists_pivot_row cutWindow H.not_translate
  obtain ⟨-, hu', hune', -⟩ := H.lag
  have hDq : D = q := by
    rcases lt_trichotomy D q with c | c | c
    · exact absurd (hu' D c) hune
    · exact c
    · exact absurd (hu q c) hune'
  intro i hi j
  by_cases hj : j ≤ N
  · exact hrows i (hDq ▸ hi) j hj
  · exact dite_eq_right fun c => hj (by omega)

private theorem exists_zmultiples (s : Set ℤ) {x : ℤ} (hx : x ∈ s) (hx0 : x ≠ 0) :
    ∃ p : ℤ, 0 < p ∧ AddSubgroup.closure s = AddSubgroup.zmultiples p := by
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (AddSubgroup.closure s)
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hd
  refine ⟨d.natAbs, Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_), hd⟩
  have h1 : x ∈ AddSubgroup.zmultiples (d.natAbs : ℤ) := hd ▸ AddSubgroup.subset_closure hx
  rw [c, Nat.cast_zero, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at h1
  exact hx0 h1

/-- **`subsec:full-coordinates`.**  Let `F`, `G` be coequal with no entry of `X` of total below `N`
and no entry of `Y` of total below `n`.  Let `q` be the least active first index of `X`, larger
than some active first index of `Y`, and suppose there is an active pair strictly inside
`(q, N - q)`.  Then a substitution `φ` clearing `X'_{N-q,q+u}` makes the lists `eq:full-lists`
satisfy `TopLists`, once the rows below a vanishing principal square vanish
(`lem:principal-prefix`; this premise is vacuous when `q ≠ p`). -/
theorem _root_.SkewExistenceAyb.Coequal.exists_topLists (h : Coequal F G N) {n q : ℕ}
    (hn : n ≤ N) (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N n)
    (hq : diagList (ent h.xM) N q ≠ 0) (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (ht : ∃ t < q, diagList (ent h.turn.xM) n t ≠ 0)
    (hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) :
    ∃ (φ : PowerSeries HField) (p d : ℤ) (G₀ : ℤ → HField),
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      AddSubgroup.closure (support (intList (diagList (ent h.xM) N))) =
        AddSubgroup.zmultiples p ∧
      ((((q : ℤ) = p → ∀ c : ℕ, (c : ℤ) < p →
          (∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ c → p ≤ i → i + u ≤ N - p → xList h φ u i = 0) →
          ∀ (u : ℕ) (l : ℤ), 0 < l → l ≤ c → xList h φ u (N - p - l) = 0)) →
        TopLists N p d ((N - n : ℕ) : ℤ) q G₀ (xList h φ) (yList h φ (N - n))) := by
  set a := diagList (ent h.xM) N with ha
  set b := diagList (ent h.turn.xM) n with hb
  obtain ⟨skA, skB, hE⟩ := h.lowest_data le_rfl hn vX vY
  rw [← ha] at skA hE
  rw [← hb] at skB hE
  have hA : ∀ i : ℕ, intList a i = a i := fun i => by
    rw [intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]
  have hB : ∀ i : ℕ, intList b i = b i := fun i => by
    rw [intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]
  have hqN : q ≤ N := by
    by_contra c
    exact hq (ite_eq_right c)
  have hq0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun c => hq ?_
    rw [c]
    exact h.diagList_zero le_rfl
  have haq : intList a q ≠ 0 := by rwa [hA]
  obtain ⟨p, hp, hAp⟩ := exists_zmultiples (support (intList a)) (x := q) haq (by omega)
  -- the two minima
  classical
  have hex : ∃ t : ℕ, b t ≠ 0 := by
    obtain ⟨t, -, h1⟩ := ht
    exact ⟨t, h1⟩
  have hbt := Nat.find_spec hex
  set t := Nat.find hex with htd
  have htq : t < q := by
    obtain ⟨t', h1, h2⟩ := ht
    exact lt_of_le_of_lt (Nat.find_min' hex h2) h1
  have hbt' : intList b t ≠ 0 := by rwa [hB]
  have ht0 : (t : ℤ) ≠ 0 := by
    have := skB.pos t hbt'
    omega
  obtain ⟨q₀, hq₀, hBq⟩ := exists_zmultiples (support (intList b)) (x := t) hbt' ht0
  have hnat : ∀ (f : ℕ → HField) (i : ℤ), intList f i ≠ 0 →
      ∃ m : ℕ, (m : ℤ) = i ∧ f m ≠ 0 := fun f i hi => by
    unfold intList at hi
    split_ifs at hi with h0
    · exact ⟨i.toNat, by omega, hi⟩
    · exact absurd rfl hi
  obtain ⟨B, l, -, hBp, hl0, hBl, hlmin, -, hlp, hpq, -, -, hpN, hroom, hBodd, hrep, hdvdn,
      hblank, -, -⟩ :=
    lowest_profile skA skB hE le_rfl (by exact_mod_cast hn) hp hq₀ hAp hBq haq
      (fun x hx => by
        obtain ⟨m, rfl, hm⟩ := hnat a x hx
        exact_mod_cast not_lt.1 fun c => hm (hmin m c))
      hbt' (fun y hy => by
        obtain ⟨m, rfl, hm⟩ := hnat b y hy
        exact_mod_cast Nat.find_min' hex hm)
      (by exact_mod_cast htq)
  obtain ⟨pn, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  have hpNn : pn ∣ N := Int.natCast_dvd_natCast.1 hpN
  have hpqn : pn ∣ q := Int.natCast_dvd_natCast.1 hpq
  have hgrid : ∀ i ≤ N, a i ≠ 0 → pn ∣ i := fun i _ hi => by
    have h1 : (i : ℤ) ∈ AddSubgroup.zmultiples (pn : ℤ) :=
      hAp ▸ AddSubgroup.subset_closure (by rwa [mem_support, hA])
    exact Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 h1)
  obtain ⟨φ, h0, h1, hz⟩ := exists_normalization h vX hq0 hqN hpqn hpNn hq hgrid
  have hAF : ActiveFirst h q := h.activeFirst_of_top vX hq0 hqN hq hmin
  have vX' : ∀ i j, i + j < N → ent h.xM i j = 0 := fun i j hij =>
    vX i j (by omega) (by omega) hij
  have vY' : ∀ i j, i + j < n → ent h.turn.xM i j = 0 := fun i j hij =>
    vY i j (by omega) (by omega) hij
  have sX : ∀ i j, i + j < N → substXY φ (ent h.xM) i j = 0 := fun i j hij =>
    substXY_eq_zero vX' hij
  have sY : ∀ i j, i + j < n → substXY φ (ent h.turn.xM) i j = 0 := fun i j hij =>
    substXY_eq_zero vY' hij
  have hrow : ∀ i < q, ∀ j, substXY φ (ent h.xM) i j = 0 := fun i hi j =>
    substXY_row (rows_below_lag h hAF) hi j
  set H : ℕ := N - n with hHd
  have hHn : n + H = N := by omega
  have hHZ : (H : ℤ) = N - n := by omega
  -- periodicity of the profile
  have hBper : ∀ i j : ℤ, (pn : ℤ) ∣ i - j → B i = B j := by
    rintro i j ⟨c, hc⟩
    have := Periodic.int_mul hBp c j
    simp only [Int.cast_id] at this
    rwa [show j + c * pn = i by linear_combination -hc] at this
  have hHl : (H : ℤ) < l := by
    rcases lt_or_eq_of_le hn with c | c
    · have := (hblank (by exact_mod_cast c)).2
      omega
    · omega
  have hBblank : ∀ i : ℤ, 0 ≤ i → i ≤ H → B (i - H) = 0 := by
    intro i hi0 hiH
    rw [hBper (i - H) (i - H + N) (by
      rw [show i - (H : ℤ) - (i - H + N) = -(N : ℤ) by ring]
      exact hpN.neg_right)]
    rcases lt_or_eq_of_le hn with c | c
    · exact (hblank (by exact_mod_cast c)).1 _ (by omega) (by omega)
    · have e : i - (H : ℤ) + N = n := by omega
      rw [e, hBper n 0 (by rw [sub_zero, c]; exact hpN)]
      exact (hdvdn (by rw [c]; exact hpN)).2.1
  have hBodd' : ∀ i : ℤ, B (-i) = -B (i - H) := fun i => by
    rw [← hBodd (i - H)]
    refine hBper _ _ ?_
    rw [show -i - ((n : ℤ) - (i - H)) = -(N : ℤ) by omega]
    exact hpN.neg_right
  refine ⟨φ, pn, l, fun i => B (i - H), h0, h1, hAp, fun hpre => ?_⟩
  -- the lists
  have hx : ∀ (u : ℕ) (i : ℤ), xList h φ u i ≠ 0 → (q : ℤ) - u ≤ i ∧ i ≤ N - q := by
    intro u i hi
    unfold xList at hi
    split_ifs at hi with hc
    swap
    · exact absurd rfl hi
    constructor
    · by_contra c
      refine hi ?_
      rw [substXY_skew h.ent_skew, hrow _ (by omega), neg_zero]
    · by_contra c
      exact hi (hrow _ (by omega) _)
  have hx0 : ∀ i, xList h φ 0 i = -intList a i := by
    intro i
    by_cases hc : 0 ≤ i ∧ i ≤ N
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hc.1
      have hm : m ≤ N := by omega
      rw [hA, xList, ite_eq_left (by omega), show ((N : ℤ) - m).toNat = N - m by omega,
        show ((m : ℤ) + ((0 : ℕ) : ℤ)).toNat = m by omega,
        substXY_diag h0 h1 vX' (by omega), h.ent_skew, ha, diagList, ite_eq_left hm]
    · have : intList a i = 0 := by
        by_contra c'
        have h1 := skA.pos i c'
        have h2 := skA.lt i c'
        omega
      rw [this, neg_zero, xList, ite_eq_right (by omega)]
  have hzero_row : ∀ j, substXY φ (ent h.turn.xM) 0 j = 0 := fun j =>
    substXY_row (M := ent h.turn.xM) (q := 1) (fun i hi j => by
      obtain rfl : i = 0 := by omega
      exact ent_zero_row h.turn j) Nat.one_pos j
  exact
    { d_pos := hl0
      d_dvd := hlp
      p_pos := hp
      p_dvd_N := hpN
      p_dvd_q := hpq
      p_le_q := Int.le_of_dvd (by omega) hpq
      room := hroom
      H_nonneg := Int.natCast_nonneg _
      H_lt := hHl
      G_periodic := fun i => by
        change B (i + l - H) = B (i - H)
        rw [show i + l - (H : ℤ) = i - H + l by ring]
        exact hBl _
      G_least := fun s hs => hlmin s fun i => by
        have := hs (i + H)
        simp only at this
        rwa [show i + H + s - (H : ℤ) = i + s by ring,
          show i + (H : ℤ) - H = i by ring] at this
      G_odd := fun i => by
        change B (H - i - H) = -B (i - H)
        rw [show (H : ℤ) - i - H = -i by ring, hBodd']
      G_blank := hBblank
      x_odd := xList_skew h φ
      y_odd := yList_skew h φ H
      x_supp := hx
      y_supp := fun v i hi => by
        unfold yList at hi
        split_ifs at hi with hc
        swap
        · exact absurd rfl hi
        have h1 : i ≠ N := fun e => hi (by
          rw [e, sub_self, Int.toNat_zero, hzero_row])
        have h2 : i + v - H ≠ 0 := fun e => hi (by
          rw [e, Int.toNat_zero, substXY_skew h.turn.ent_skew, hzero_row, neg_zero])
        omega
      x_zero := fun i hi => by
        rw [hx0, neg_ne_zero] at hi
        have h1 : i ∈ AddSubgroup.zmultiples (pn : ℤ) :=
          hAp ▸ AddSubgroup.subset_closure hi
        exact Int.mem_zmultiples_iff.1 h1
      x_zero_lag := by rwa [hx0, neg_ne_zero]
      x_zero_gen := by
        rw [show xList h φ 0 = fun i => -intList a i from funext hx0]
        rw [show (support fun i => -intList a i) = support (intList a) from support_neg _]
        exact hAp
      interior := by
        obtain ⟨c, h1, h2, h3⟩ := hint
        exact ⟨c, by exact_mod_cast h1, by omega, by rwa [hx0, neg_ne_zero, hA]⟩
      x_norm := fun u hu hup => by
        rw [xList, ite_eq_left (by omega), show ((N : ℤ) - q).toNat = N - q by omega,
          show ((q : ℤ) + u).toNat = q + u by omega]
        exact hz u hu (by omega)
      y_zero := fun i hi0 hiN hex => by
        by_cases hiH : i < H
        · rw [yList, ite_eq_right (by omega), hBblank i hi0 hiH.le, neg_zero]
        obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = i - H := ⟨(i - H).toNat, by omega⟩
        have hjn : j ≤ n := by omega
        rw [yList, ite_eq_left (by omega), show ((N : ℤ) - i).toNat = n - j by omega,
          show (i + ((0 : ℕ) : ℤ) - H).toNat = j by omega,
          substXY_diag h0 h1 vY' (by omega), h.turn.ent_skew, ← hj]
        have hbj : ent h.turn.xM j (n - j) = b j := by rw [hb, diagList, ite_eq_left hjn]
        rw [hbj, neg_inj, ← hB]
        -- the ends of the list
        by_cases hend : j = 0 ∨ j = n
        · have hbz : intList b j = 0 := by
            by_contra c'
            have h1 := skB.pos j c'
            have h2 := skB.lt j c'
            omega
          have hB0 : B ((j : ℤ)) = 0 := by
            rcases hend with rfl | rfl
            · have := hBblank H (Int.natCast_nonneg _) le_rfl
              rwa [sub_self] at this
            · have h2 := hBblank 0 le_rfl (Int.natCast_nonneg _)
              rw [zero_sub] at h2
              rw [show (j : ℤ) = N - H by omega, hBper (N - H) (-H) (by
                rw [show (N : ℤ) - H - -H = N by ring]
                exact hpN)]
              exact h2
          rw [hbz, hB0]
        have hj0 : (0 : ℤ) < j := by omega
        have hjn' : (j : ℤ) < n := by omega
        by_cases hpn : (pn : ℤ) ∣ (n : ℤ)
        · refine (hdvdn hpn).2.2.1 j hj0 hjn' fun c => ?_
          have hH0 : (H : ℤ) = 0 := by
            have h1 : (pn : ℤ) ∣ (H : ℤ) := by
              have := hpN.sub hpn
              rwa [← hHZ] at this
            by_contra c'
            have := Int.le_of_dvd (by omega) h1
            have := Int.le_of_dvd hp hlp
            omega
          exact hex hH0 (by
            have e : i = j := by omega
            rw [e]
            exact c)
        · exact hrep hpn j hj0 hjn'
      full_sum := fun r _ a j k ha0 ha1 hj0 hj1 hk0 hk1 hs =>
        full_sum_lists h h0 hHn sX sY ha0 ha1 hj0 hj1 hk0 hk1 hs
      prefix_rows := hpre }

/-- **The regular induction on a coequal pair, at a later first site.**  Under the hypotheses of
`Coequal.exists_topLists`, if `q` is not the gcd `p` of the leading support, the normalized lists
satisfy at every grade `0 < r < p` the vanishing of the regular `x^r`, the gridding of `x^r` and
the `p`-period of `y^r`.  `p` generates the subgroup of the support of `X` on its first
diagonal. -/
theorem _root_.SkewExistenceAyb.Coequal.later_first_site (h : Coequal F G N) {n q : ℕ}
    (hn : n ≤ N) (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N n)
    (hq : diagList (ent h.xM) N q ≠ 0) (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (ht : ∃ t < q, diagList (ent h.turn.xM) n t ≠ 0)
    (hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) :
    ∃ (φ : PowerSeries HField) (p d : ℤ),
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      AddSubgroup.closure (support (intList (diagList (ent h.xM) N))) =
        AddSubgroup.zmultiples p ∧
      ((q : ℤ) ≠ p → ∀ r : ℕ, 0 < r → (r : ℤ) < p →
        XRegular d (xList h φ) r ∧ YRegular N p d ((N - n : ℕ) : ℤ) (yList h φ (N - n)) r ∧
          XGrid N p d q (xList h φ) r ∧
          YSingular N p d ((N - n : ℕ) : ℤ) q (yList h φ (N - n)) r) := by
  obtain ⟨φ, p, d, G₀, h0, h1, hA, hT⟩ := h.exists_topLists hn vX vY hq hmin ht hint
  exact ⟨φ, p, d, h0, h1, hA, fun hqp =>
    (hT fun c => absurd c hqp).later_induction hqp⟩

end SkewExistenceAyb.Top
