/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Partners

/-!
# Support before counting

The paragraph of `prop:stopped-period` run at `b₀ = g`: the first list at a new cost is gridded on
`g` on both axes, given the grid at smaller costs, the profile of the second history and one zero
of the new list on each regular class.  The zeros are what `subsec:clock-lag` supplies.

`X_i^v = U_i^{γ+v}` and `Y_i^s = V_i^{a+s}` as in `ChronPair.terminal_equation`; `g` divides `γ`,
the period `p` and `M₀`.  Classes of sites modulo `p` are read through their representatives in
`[1, p]`.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K]

/-- The representative in `[1, p]` of a class modulo `p`. -/
def rep1 {p : ℕ} (s : ZMod p) : ℤ := ((s - 1).val : ℤ) + 1

theorem rep1_bounds {p : ℕ} [NeZero p] (s : ZMod p) : 0 < rep1 s ∧ rep1 s ≤ p := by
  have := ZMod.val_lt (s - 1)
  unfold rep1
  omega

theorem rep1_cast {p : ℕ} [NeZero p] (s : ZMod p) : ((rep1 s : ℤ) : ZMod p) = s := by
  unfold rep1
  push_cast
  rw [ZMod.natCast_zmod_val, sub_add_cancel]

/-- The inputs of the support paragraph at the cost `c`.  `h` is the preceding step, `λ` below is
`γ + a + c`. -/
structure SupportData (U V : ℤ → ℤ → K) (M₀ N : ℕ) (hU hV : ℤ) (γ a c g p h R : ℕ)
    (φ : ZMod g → K) : Prop where
  pair : ChronPair U V M₀ N hU hV
  age_first : -hU ≤ (γ : ℤ)
  age_second : -hV ≤ (a : ℤ)
  step_gt : 1 < g
  step_period : g ∣ p
  period_pos : 0 < p
  step_age : g ∣ γ
  step_base : g ∣ M₀
  step_prior : g ∣ h
  prior_base : h ∣ M₀
  prior_period : h ∣ p
  /-- All the placements used are pairs with positive exponents. -/
  fit_first : a + 2 * p < M₀
  fit_second : γ + c + 2 * p < M₀
  fit_span : γ + a + c + 2 * p ≤ N
  fit_window : 2 * p + γ + a + c ≤ R
  /-- The grid at the smaller costs, through the span at `g`. -/
  earlier : ∀ v < c, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (γ + v : ℕ) w ≠ 0 →
    (g : ℤ) ∣ w ∧ g ∣ v
  /-- The new list is supported on the pairs with positive exponents inside the box. -/
  new_proper : ∀ w : ℤ, U (γ + c : ℕ) w ≠ 0 →
    -((γ + c : ℕ) : ℤ) < w ∧ w < M₀ ∧ w + (γ + c : ℕ) ≤ N
  /-- The full `p`-period of the new list on those pairs. -/
  new_period : ∀ w w' : ℤ, -((γ + c : ℕ) : ℤ) < w → w < M₀ → w + (γ + c : ℕ) ≤ N →
    -((γ + c : ℕ) : ℤ) < w' → w' < M₀ → w' + (γ + c : ℕ) ≤ N → (p : ℤ) ∣ w - w' →
    U (γ + c : ℕ) w = U (γ + c : ℕ) w'
  /-- The prescribed profile of least step `g`, off the simultaneous pairs. -/
  profile : ∀ w : ℤ, -(a : ℤ) < w → w < M₀ → ¬ ((g : ℤ) ∣ w ∧ (g : ℤ) ∣ w + a) →
    V a w = φ (w : ZMod g)
  /-- The `p`-step of the partners at the smaller costs. -/
  period : ∀ s ≤ c, PeriodOffPairs (V (a + s : ℕ)) (a + s : ℕ) p g R
  older_first : OlderGrid U γ h
  older_second : OlderGrid V a h
  partner_second : ∀ u, -hU ≤ u → u < (γ : ℤ) →
    PeriodReg (V ((γ + a + c : ℕ) - u)) ((γ + a + c : ℕ) - u) p h R
  partner_first : ∀ v, -hV ≤ v → v < (a : ℤ) →
    PeriodReg (U ((γ + a + c : ℕ) - v)) ((γ + a + c : ℕ) - v) p h R
  neg_first : ∀ u w, w + u < 0 → U u w = 0
  neg_second : ∀ v w, w + v < 0 → V v w = 0
  /-- On three private arguments, two private residues with a nonzero sum of profile levels. -/
  private_pair : ∀ z0 : ZMod g, z0 ≠ 0 → z0 + (c : ZMod g) ≠ 0 → ∃ y0 : ZMod g, y0 ≠ 0 ∧
    -((γ + a + c : ℕ) : ZMod g) - z0 - y0 ≠ 0 ∧
      φ y0 + φ (-((γ + a + c : ℕ) : ZMod g) - z0 - y0) ≠ 0
  /-- On one gridded and two private arguments, when `g ∤ c`. -/
  mixed_pair : (c : ZMod g) ≠ 0 → ∃ y0 : ZMod g, y0 ≠ 0 ∧
    -((γ + a + c : ℕ) : ZMod g) - y0 ≠ 0 ∧
    ((a : ZMod g) = 0 → y0 + (c : ZMod g) ≠ 0 ∧
      -((γ + a + c : ℕ) : ZMod g) - y0 + (c : ZMod g) ≠ 0) ∧
    φ y0 + φ (-((γ + a + c : ℕ) : ZMod g) - y0) ≠ 0

variable {U V : ℤ → ℤ → K} {M₀ N : ℕ} {hU hV : ℤ} {γ a c g p h R : ℕ} {φ : ZMod g → K}

/-- A sum over a class of a list of period `p` is unchanged by a shift on `g`. -/
private theorem sum_fiber_shift {p g : ℕ} [NeZero p] {π : ZMod p →+* ZMod g} {F : ℤ → K}
    {y0 : ZMod g} {s : ℤ} (hs : π (s : ZMod p) = 0)
    (per : ∀ y : ZMod p, π y = y0 → F (rep1 y + s) = F (rep1 (y + (s : ZMod p)))) :
    ∑ y ∈ univ.filter (fun y : ZMod p => π y = y0), (F (rep1 y + s) - F (rep1 y)) = 0 := by
  rw [sum_sub_distrib, sub_eq_zero,
    sum_congr rfl fun y hy => per y (mem_filter.1 hy).2]
  refine sum_nbij' (fun y => y + (s : ZMod p)) (fun y => y - (s : ZMod p)) (fun y hy => ?_)
    (fun y hy => ?_) (fun y _ => by ring) (fun y _ => by ring) fun _ _ => rfl
  · rw [mem_filter] at hy ⊢
    exact ⟨mem_univ _, by rw [map_add, hs, add_zero, hy.2]⟩
  · rw [mem_filter] at hy ⊢
    exact ⟨mem_univ _, by rw [map_sub, hs, sub_zero, hy.2]⟩

set_option linter.unusedVariables false in
/-- The older sums on the leg of a fixed site have zero mean over a class of partners off `g`
whose third sites are off `g` too. -/
private theorem SupportData.older_fiber [NeZero p]
    (D : SupportData U V M₀ N hU hV γ a c g p h R φ) {π : ZMod p →+* ZMod g}
    (π_rep : ∀ s : ZMod p, ((rep1 s : ℤ) : ZMod g) = π s) {y0 : ZMod g} {i : ℤ}
    (hi : 0 < i) (hip : i ≤ p) (hy0 : y0 ≠ 0)
    (third : ∀ y : ZMod p, π y = y0 →
      ¬ (g : ℤ) ∣ M₀ - (γ + a + c : ℕ) - i - rep1 y) :
    ∑ y ∈ univ.filter (fun y : ZMod p => π y = y0),
      legSum U V hU hV (γ + a + c : ℕ) γ a i (rep1 y) = 0 := by
  by_cases hhi : (h : ℤ) ∣ i
  swap
  · exact sum_eq_zero fun y _ => older_leg_eq_zero D.older_first D.older_second hhi _
  set lam : ℕ := γ + a + c with hlam
  have gh : (g : ℤ) ∣ h := Int.natCast_dvd_natCast.2 D.step_prior
  have hhp : (h : ℤ) ∣ p := Int.natCast_dvd_natCast.2 D.prior_period
  have hhM : (h : ℤ) ∣ M₀ := Int.natCast_dvd_natCast.2 D.prior_base
  have sw := D.fit_window
  -- the common step for an older entry of either table
  have leg : ∀ (F : ℤ → K) (u : ℤ), PeriodReg F ((lam : ℤ) - u) p h R → (h : ℤ) ∣ u →
      (h : ℤ) ∣ i + u → 0 ≤ i + u → i + u ≤ p + γ + a →
      ∑ y ∈ univ.filter (fun y : ZMod p => π y = y0),
        (F (rep1 y) - F (i + rep1 y + u)) = 0 := by
    intro F u per hu hiu s0 sle
    have gs : π (((i + u : ℤ)) : ZMod p) = 0 := by
      rw [map_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (gh.trans hiu)
    have := sum_fiber_shift (F := F) (y0 := y0) (s := i + u) gs (fun y hy => by
      have r1 := rep1_bounds y
      have r2 := rep1_bounds (y + ((i + u : ℤ) : ZMod p))
      have off : ¬ (h : ℤ) ∣ rep1 y := fun c' => hy0 (by
        rw [← hy, ← π_rep]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (gh.trans c'))
      refine per _ _ (by omega) (by omega) (by omega) (by omega)
        (fun c' => off ((dvd_add_left hiu).1 c')) (fun c' => ?_) ?_
      · refine third y hy (gh.trans ?_)
        have h1 : (h : ℤ) ∣ rep1 y + lam := by
          have := dvd_sub c' hiu
          rw [show rep1 y + (i + u) + ((lam : ℤ) - u) - (i + u) = rep1 y + lam - u by ring] at this
          have := dvd_add this hu
          rwa [sub_add_cancel] at this
        have := dvd_sub (dvd_sub hhM hhi) h1
        rwa [show (M₀ : ℤ) - i - (rep1 y + lam) = M₀ - lam - i - rep1 y by ring] at this
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [rep1_cast, rep1_cast]
        ring)
    rw [← neg_eq_zero, ← sum_neg_distrib]
    refine Eq.trans (sum_congr rfl fun y _ => ?_) this
    rw [neg_sub, show i + rep1 y + u = rep1 y + (i + u) by ring]
  unfold legSum firstOld secondOld
  rw [sum_add_distrib, sum_comm, sum_comm (s := univ.filter fun y : ZMod p => π y = y0)]
  have h1 : ∀ u ∈ (Icc (-hU) ((lam : ℤ) + hV)).filter (· < (γ : ℤ)),
      ∑ y ∈ univ.filter (fun y : ZMod p => π y = y0),
        U u i * (V (lam - u) (rep1 y) - V (lam - u) (i + rep1 y + u)) = 0 := by
    intro u hu
    rw [mem_filter, mem_Icc] at hu
    rw [← mul_sum]
    by_cases hne : U u i = 0
    · rw [hne, zero_mul]
    have o := D.older_first u hu.2 i hne
    have s0 : 0 ≤ i + u := by
      by_contra hc
      exact hne (D.neg_first u i (by omega))
    rw [leg _ u (D.partner_second u hu.1.1 hu.2) ((dvd_add_right o.1).1 o.2) o.2 s0 (by omega),
      mul_zero]
  have h2 : ∀ v ∈ (Icc (-hV) ((lam : ℤ) + hU)).filter
        (fun v => v < (a : ℤ) ∧ v ≤ (lam : ℤ) - γ),
      ∑ y ∈ univ.filter (fun y : ZMod p => π y = y0),
        V v i * (U (lam - v) (rep1 y) - U (lam - v) (i + rep1 y + v)) = 0 := by
    intro v hv
    rw [mem_filter, mem_Icc] at hv
    rw [← mul_sum]
    by_cases hne : V v i = 0
    · rw [hne, zero_mul]
    have o := D.older_second v hv.2.1 i hne
    have s0 : 0 ≤ i + v := by
      by_contra hc
      exact hne (D.neg_second v i (by omega))
    rw [leg _ v (D.partner_first v hv.1.1 hv.2.1) ((dvd_add_right o.1).1 o.2) o.2 s0 (by omega),
      mul_zero]
  rw [sum_eq_zero h1, sum_eq_zero h2, add_zero]

/-- **Support before counting.**  If the new list has a zero on each regular class modulo `g`,
it is gridded on `g` on both axes. -/
theorem SupportData.grid_step [CharZero K] [NeZero p]
    (D : SupportData U V M₀ N hU hV γ a c g p h R φ)
    (lag : ∀ z0 : ZMod g, z0 ≠ 0 → z0 + (c : ZMod g) ≠ 0 →
      ∃ w : ℤ, -((γ + c : ℕ) : ℤ) < w ∧ w < M₀ ∧ w + (γ + c : ℕ) ≤ N ∧ (w : ZMod g) = z0 ∧
        U (γ + c : ℕ) w = 0) :
    ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (γ + c : ℕ) w ≠ 0 → (g : ℤ) ∣ w ∧ g ∣ c := by
  have : NeZero g := ⟨by have := D.step_gt; omega⟩
  set π : ZMod p →+* ZMod g := ZMod.castHom D.step_period (ZMod g) with hπ
  set x : ZMod p → K := fun s => U (γ + c : ℕ) (rep1 s) with hx
  set lam : ℕ := γ + a + c with hlam
  have pa := D.fit_first
  have pc := D.fit_second
  have sp := D.fit_span
  have sw := D.fit_window
  have le := D.pair.le
  have π_rep : ∀ s : ZMod p, ((rep1 s : ℤ) : ZMod g) = π s := fun s => by
    rw [← map_intCast π, rep1_cast]
  have gM : ((M₀ : ℕ) : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.step_base
  have gγ : ((γ : ℕ) : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.step_age
  have off : ∀ (w : ℤ), (w : ZMod g) ≠ 0 → ¬ (g : ℤ) ∣ w := fun w hw hd =>
    hw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd)
  have offh : ∀ (w : ℤ), ¬ (g : ℤ) ∣ w → ¬ (h : ℤ) ∣ w := fun w hw hd =>
    hw ((Int.natCast_dvd_natCast.2 D.step_prior).trans hd)
  -- the new list is read through classes
  have xval : ∀ w : ℤ, -((γ + c : ℕ) : ℤ) < w → w < M₀ → w + (γ + c : ℕ) ≤ N →
      U (γ + c : ℕ) w = x (w : ZMod p) := by
    intro w w0 w1 w2
    have r := rep1_bounds (w : ZMod p)
    refine D.new_period w _ w0 w1 w2 (by omega) (by omega) (by omega) ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [rep1_cast, sub_self]
  have card : ∀ y0 : ZMod g, ((univ.filter fun s : ZMod p => π s = y0).card : K) ≠ 0 := by
    intro y0
    obtain ⟨s, hs⟩ := ZMod.castHom_surjective D.step_period y0
    exact Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨s, mem_filter.2 ⟨mem_univ _, hs⟩⟩)
  -- the profile at a private site
  have prof : ∀ w : ℤ, -(a : ℤ) < w → w < M₀ → (w : ZMod g) ≠ 0 →
      V a w = φ (w : ZMod g) := fun w w0 w1 hw =>
    D.profile w w0 w1 fun c' => off w hw c'.1
  -- the smaller costs vanish at a private site
  have early : ∀ v < c, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → ¬ (g : ℤ) ∣ w →
      U (γ + v : ℕ) w = 0 := fun v hv w w0 w1 hw =>
    by_contra fun hne => hw (D.earlier v hv w w0 w1 hne).1
  -- the third class
  set W : ZMod p → ZMod p → ZMod p := fun z y => M₀ - lam - z - y with hW
  have πW : ∀ z y, π (W z y) = -(lam : ZMod g) - π z - π y := fun z y => by
    simp only [hW, map_sub, map_natCast, gM, zero_sub]
  -- the equation with the new list separated
  have eqn : ∀ z y : ZMod p,
      let i := rep1 z
      let j := rep1 y
      let l := (M₀ : ℤ) - lam - rep1 z - rep1 y
      (∑ v ∈ range c,
          (U (γ + v : ℕ) i * (V (a + (c - v) : ℕ) (i + j + γ + v) - V (a + (c - v) : ℕ) j)
            + U (γ + v : ℕ) j * (V (a + (c - v) : ℕ) (i + j + γ + v) - V (a + (c - v) : ℕ) i)))
        - (∑ v ∈ range c, U (γ + v : ℕ) l * (V (a + (c - v) : ℕ) i + V (a + (c - v) : ℕ) j))
        - (x z * (V a l + V a j) + x y * (V a l + V a i) + x (W z y) * (V a i + V a j))
        - (legSum U V hU hV lam γ a i j + legSum U V hU hV lam γ a j l
          + legSum U V hU hV lam γ a l i) = 0 := by
    intro z y i j l
    have bi := rep1_bounds z
    have bj := rep1_bounds y
    have hl : (l : ZMod p) = W z y := by
      simp only [l, hW]
      push_cast
      rw [rep1_cast, rep1_cast]
    have E := D.pair.terminal_equation (c := c) D.age_first D.age_second (i := i) (j := j)
      (l := l) (by simp only [i]; omega) (by simp only [i]; omega) (by simp only [j]; omega)
      (by simp only [j]; omega) (by simp only [l]; omega) (by simp only [l]; omega)
      (by simp only [l, i, j, hlam]; ring)
    simp only [← hlam] at E
    rw [sum_range_succ, sum_range_succ, Nat.sub_self, Nat.add_zero] at E
    have rf : V a (i + j + γ + c) = -V a l := by
      rw [D.pair.reflV (a : ℤ) l]
      rw [neg_neg]
      congr 1
      simp only [l, hlam]
      push_cast
      ring
    have xl : U (γ + c : ℕ) l = x (W z y) := by
      rw [← hl]
      exact xval l (by simp only [l]; omega) (by simp only [l]; omega)
        (by simp only [l]; omega)
    have xi : U (γ + c : ℕ) i = x z := rfl
    have xj : U (γ + c : ℕ) j = x y := rfl
    rw [rf, xl, xi, xj] at E
    have o : olderSum U V hU hV lam γ a i j l = legSum U V hU hV lam γ a i j
        + legSum U V hU hV lam γ a j l + legSum U V hU hV lam γ a l i := rfl
    rw [o] at E
    linear_combination E
  have leg0 : ∀ i j : ℤ, ¬ (g : ℤ) ∣ i → legSum U V hU hV lam γ a i j = 0 := fun i j hi =>
    older_leg_eq_zero D.older_first D.older_second (offh i hi) j
  have thirdoff : ∀ z y : ZMod p, π (W z y) ≠ 0 →
      ¬ (g : ℤ) ∣ (M₀ : ℤ) - lam - rep1 z - rep1 y := fun z y hw => by
    refine off _ ?_
    push_cast
    rw [π_rep, π_rep, gM, zero_sub, ← πW]
    exact hw
  have boxl : ∀ z y : ZMod p, (M₀ : ℤ) - N ≤ (M₀ : ℤ) - lam - rep1 z - rep1 y
      ∧ (M₀ : ℤ) - lam - rep1 z - rep1 y ≤ M₀ := fun z y => by
    have bi := rep1_bounds z
    have bj := rep1_bounds y
    omega
  have boxr : ∀ z : ZMod p, (M₀ : ℤ) - N ≤ rep1 z ∧ rep1 z ≤ M₀ := fun z => by
    have bi := rep1_bounds z
    omega
  have profr : ∀ z : ZMod p, π z ≠ 0 → V a (rep1 z) = φ (π z) := fun z hz => by
    rw [← π_rep]
    have bi := rep1_bounds z
    exact prof _ (by omega) (by omega) (by rw [π_rep]; exact hz)
  have profl : ∀ z y : ZMod p, π (W z y) ≠ 0 →
      V a ((M₀ : ℤ) - lam - rep1 z - rep1 y) = φ (π (W z y)) := fun z y hw => by
    have e : (((M₀ : ℤ) - lam - rep1 z - rep1 y : ℤ) : ZMod g) = π (W z y) := by
      push_cast
      rw [π_rep, π_rep, gM, zero_sub, ← πW]
    rw [← e]
    have bi := rep1_bounds z
    have bj := rep1_bounds y
    exact prof _ (by omega) (by omega) (by rw [e]; exact hw)
  -- three private arguments
  have private3 : ∀ z : ZMod p, π z ≠ 0 → π z + (c : ZMod g) ≠ 0 → x z = 0 := by
    intro z z1 z2
    obtain ⟨y0, hy0, hw0, hsum⟩ := D.private_pair (π z) z1 z2
    set w0 : ZMod g := -(lam : ZMod g) - π z - y0 with hw0d
    set S : ZMod g → K := fun t => ∑ s ∈ univ.filter (fun s : ZMod p => π s = t), x s with hS
    have const : ∀ z' : ZMod p, π z' = π z →
        ((univ.filter fun s : ZMod p => π s = y0).card : K) * (x z' * (φ w0 + φ y0))
          + S y0 * (φ w0 + φ (π z)) + S w0 * (φ (π z) + φ y0) = 0 := by
      intro z' hz'
      have point : ∀ y ∈ univ.filter (fun y : ZMod p => π y = y0),
          x z' * (φ w0 + φ y0) + x y * (φ w0 + φ (π z))
            + x (W z' y) * (φ (π z) + φ y0) = 0 := by
        intro y hy
        have hy' := (mem_filter.1 hy).2
        have pw : π (W z' y) = w0 := by rw [πW, hz', hy', hw0d]
        have oi : ¬ (g : ℤ) ∣ rep1 z' := off _ (by rw [π_rep, hz']; exact z1)
        have oj : ¬ (g : ℤ) ∣ rep1 y := off _ (by rw [π_rep, hy']; exact hy0)
        have ol := thirdoff z' y (by rw [pw]; exact hw0)
        have E := eqn z' y
        simp only at E
        rw [sum_eq_zero fun v hv => by
            rw [early v (mem_range.1 hv) _ (boxr z').1 (boxr z').2 oi,
              early v (mem_range.1 hv) _ (boxr y).1 (boxr y).2 oj, zero_mul, zero_mul, add_zero],
          sum_eq_zero fun v hv => by
            rw [early v (mem_range.1 hv) _ (boxl z' y).1 (boxl z' y).2 ol, zero_mul],
          leg0 _ _ oi, leg0 _ _ oj, leg0 _ _ ol,
          profr z' (by rw [hz']; exact z1), profr y (by rw [hy']; exact hy0),
          profl z' y (by rw [pw]; exact hw0), hz', hy', pw] at E
        linear_combination -E
      have total := sum_eq_zero point
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← sum_mul]
        at total
      have e : ∑ y ∈ univ.filter (fun y : ZMod p => π y = y0), x (W z' y) = S w0 := by
        refine sum_nbij' (fun y => W z' y) (fun t => W z' t) (fun y hy => ?_) (fun t ht => ?_)
          (fun y _ => by simp only [hW]; ring) (fun t _ => by simp only [hW]; ring)
          fun _ _ => rfl
        · rw [mem_filter] at hy ⊢
          exact ⟨mem_univ _, by rw [πW, hz', hy.2, hw0d]⟩
        · rw [mem_filter] at ht ⊢
          refine ⟨mem_univ _, ?_⟩
          rw [πW, hz', ht.2, hw0d]
          ring
      rw [e] at total
      exact total
    obtain ⟨w, w0', w1', w2', wz, wx⟩ := lag (π z) z1 z2
    have pw : π (w : ZMod p) = π z := by rw [map_intCast, wz]
    have xw : x (w : ZMod p) = 0 := by rw [← xval w w0' w1' w2']; exact wx
    have h1 := const z rfl
    have h2 := const _ pw
    rw [xw, zero_mul, mul_zero] at h2
    have : ((univ.filter fun s : ZMod p => π s = y0).card : K) * (x z * (φ w0 + φ y0)) = 0 := by
      linear_combination h1 - h2
    rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (card y0)) with h0 | h0
    · exact h0
    · exact absurd (by rw [add_comm]; exact h0) hsum
  intro w _ _ hne
  obtain ⟨p0, p1, p2⟩ := D.new_proper w hne
  rw [xval w p0 p1 p2] at hne
  have πw : π (w : ZMod p) = (w : ZMod g) := map_intCast π w
  by_cases hc : (c : ZMod g) = 0
  · refine ⟨?_, (ZMod.natCast_eq_zero_iff _ _).1 hc⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← πw]
    by_contra hz
    exact hne (private3 _ hz (by rwa [hc, add_zero]))
  -- at `g ∤ c` the new list vanishes identically
  exfalso
  -- one gridded and two private arguments
  have gridded : ∀ z : ZMod p, π z = 0 → x z = 0 := by
    intro z z0
    obtain ⟨y0, hy0, hw0, ha, hsum⟩ := D.mixed_pair hc
    rw [← hlam] at hw0 ha hsum
    set w0 : ZMod g := -(lam : ZMod g) - y0 with hw0d
    have gi : (g : ℤ) ∣ rep1 z :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [π_rep, z0])
    have pw : ∀ y : ZMod p, π y = y0 → π (W z y) = w0 := fun y hy => by
      rw [πW, z0, sub_zero, hy]
    have elam : (lam : ZMod g) = a + c := by
      rw [hlam]
      push_cast
      rw [gγ, zero_add]
    have bi := rep1_bounds z
    have point : ∀ y ∈ univ.filter (fun y : ZMod p => π y = y0),
        (∑ v ∈ range c, U (γ + v : ℕ) (rep1 z)
            * (V (a + (c - v) : ℕ) (rep1 y + (rep1 z + γ + v)) - V (a + (c - v) : ℕ) (rep1 y)))
          - x z * (φ w0 + φ y0) - legSum U V hU hV lam γ a (rep1 z) (rep1 y) = 0 := by
      intro y hy
      have hy' := (mem_filter.1 hy).2
      have oj : ¬ (g : ℤ) ∣ rep1 y := off _ (by rw [π_rep, hy']; exact hy0)
      have ol := thirdoff z y (by rw [pw y hy']; exact hw0)
      have vj := profr y (by rw [hy']; exact hy0)
      have vl := profl z y (by rw [pw y hy']; exact hw0)
      rw [hy'] at vj
      rw [pw y hy'] at vl
      -- the two other new terms vanish
      have viz : (a : ZMod g) ≠ 0 → V a (rep1 z) = φ 0 := fun a0 => by
        have e : ((rep1 z : ℤ) : ZMod g) = 0 := by rw [π_rep, z0]
        rw [← e]
        refine D.profile _ (by omega) (by omega) fun c' => a0 ?_
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 c'.2
        push_cast at this
        rwa [e, zero_add] at this
      -- reflection of a private site whose class is `-a` to a gridded one
      have refl : (a : ZMod g) ≠ 0 → ∀ s : ℤ, -(a : ℤ) < s → s < M₀ →
          (s : ZMod g) = -(a : ZMod g) → V a s = -φ 0 := by
        intro a0 s s0 s1 es
        have e : (((M₀ : ℤ) - a - s : ℤ) : ZMod g) = 0 := by
          push_cast
          rw [gM, es]
          ring
        rw [D.pair.reflV (a : ℤ) s, ← e]
        congr 1
        refine D.profile _ (by omega) (by omega) fun c' => a0 ?_
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 c'.2
        push_cast at this
        rw [gM] at this
        rw [es] at this
        linear_combination this
      have ty : x y * (V a ((M₀ : ℤ) - lam - rep1 z - rep1 y) + V a (rep1 z)) = 0 := by
        by_cases hyc : y0 + (c : ZMod g) = 0
        swap
        · rw [private3 y (by rw [hy']; exact hy0) (by rw [hy']; exact hyc), zero_mul]
        have a0 : (a : ZMod g) ≠ 0 := fun a0 => (ha a0).1 hyc
        have el : (((M₀ : ℤ) - lam - rep1 z - rep1 y : ℤ) : ZMod g) = -(a : ZMod g) := by
          push_cast
          rw [π_rep, π_rep, gM, z0, hy', elam]
          linear_combination -hyc
        have bj := rep1_bounds y
        rw [viz a0, refl a0 _ (by omega) (by omega) el]
        ring
      have tw : x (W z y) * (V a (rep1 z) + V a (rep1 y)) = 0 := by
        by_cases hwc : w0 + (c : ZMod g) = 0
        swap
        · rw [private3 (W z y) (by rw [pw y hy']; exact hw0) (by rw [pw y hy']; exact hwc),
            zero_mul]
        have a0 : (a : ZMod g) ≠ 0 := fun a0 => (ha a0).2 hwc
        have ej : ((rep1 y : ℤ) : ZMod g) = -(a : ZMod g) := by
          rw [π_rep, hy']
          rw [hw0d, elam] at hwc
          linear_combination -hwc
        have bj := rep1_bounds y
        rw [viz a0, refl a0 _ (by omega) (by omega) ej]
        ring
      have E := eqn z y
      simp only at E
      have ls : ∑ v ∈ range c, U (γ + v : ℕ) ((M₀ : ℤ) - lam - rep1 z - rep1 y)
          * (V (a + (c - v) : ℕ) (rep1 z) + V (a + (c - v) : ℕ) (rep1 y)) = 0 :=
        sum_eq_zero fun v hv => by
          rw [early v (mem_range.1 hv) _ (boxl z y).1 (boxl z y).2 ol, zero_mul]
      rw [ls, leg0 _ _ oj, leg0 _ _ ol, vj, vl] at E
      rw [vl] at ty
      rw [vj] at tw
      have e : ∑ v ∈ range c,
          (U (γ + v : ℕ) (rep1 z) * (V (a + (c - v) : ℕ) (rep1 z + rep1 y + γ + v)
              - V (a + (c - v) : ℕ) (rep1 y))
            + U (γ + v : ℕ) (rep1 y) * (V (a + (c - v) : ℕ) (rep1 z + rep1 y + γ + v)
              - V (a + (c - v) : ℕ) (rep1 z)))
          = ∑ v ∈ range c, U (γ + v : ℕ) (rep1 z)
            * (V (a + (c - v) : ℕ) (rep1 y + (rep1 z + γ + v))
              - V (a + (c - v) : ℕ) (rep1 y)) := by
        refine sum_congr rfl fun v hv => ?_
        rw [early v (mem_range.1 hv) _ (boxr y).1 (boxr y).2 oj, zero_mul, add_zero,
          show rep1 z + rep1 y + γ + v = rep1 y + (rep1 z + γ + v) by ring]
      rw [e] at E
      linear_combination E + ty + tw
    have total := sum_eq_zero point
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at total
    have older : ∑ y ∈ univ.filter (fun y : ZMod p => π y = y0),
        legSum U V hU hV lam γ a (rep1 z) (rep1 y) = 0 :=
      D.older_fiber π_rep bi.1 bi.2 hy0 fun y hy => thirdoff z y (by rw [pw y hy]; exact hw0)
    have new : ∑ y ∈ univ.filter (fun y : ZMod p => π y = y0), (∑ v ∈ range c,
        U (γ + v : ℕ) (rep1 z) * (V (a + (c - v) : ℕ) (rep1 y + (rep1 z + γ + v))
          - V (a + (c - v) : ℕ) (rep1 y))) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun v hv => ?_
      rw [mem_range] at hv
      rw [← mul_sum]
      by_cases hne' : U (γ + v : ℕ) (rep1 z) = 0
      · rw [hne', zero_mul]
      have gv := (D.earlier v hv _ (boxr z).1 (boxr z).2 hne').2
      have gs : π (((rep1 z + γ + v : ℤ)) : ZMod p) = 0 := by
        rw [map_intCast]
        push_cast
        rw [π_rep, z0, gγ, (ZMod.natCast_eq_zero_iff _ _).2 gv, add_zero, add_zero]
      rw [sum_fiber_shift (F := V (a + (c - v) : ℕ)) (y0 := y0) gs (fun y hyπ => ?_), mul_zero]
      have r1 := rep1_bounds y
      have r2 := rep1_bounds (y + ((rep1 z + γ + v : ℤ) : ZMod p))
      have wg : ¬ (g : ℤ) ∣ rep1 y := off (rep1 y) (by rw [π_rep, hyπ]; exact hy0)
      refine D.period (c - v) (by omega) _ _ (by omega) (by omega) (by omega) (by omega)
        (fun hs => wg ?_) ?_
      · have gs' : (g : ℤ) ∣ rep1 z + γ + v := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast π]
          exact gs
        exact (dvd_add_left gs').1 hs.1
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, rep1_cast]
      ring
    rw [new, older, zero_sub, sub_zero, neg_eq_zero] at total
    rcases mul_eq_zero.1 ((mul_eq_zero.1 total).resolve_left (card y0)) with h0 | h0
    · exact h0
    · exact absurd (by rw [add_comm]; exact h0) hsum
  -- the three kinds of class
  apply hne
  by_cases hz : π (w : ZMod p) = 0
  · exact gridded _ hz
  by_cases hzc : π (w : ZMod p) + (c : ZMod g) ≠ 0
  · exact private3 _ hz hzc
  rw [not_not] at hzc
  set z : ZMod p := (w : ZMod p) with hzd
  have bi := rep1_bounds z
  have e : (((M₀ : ℤ) - (γ + c : ℕ) - rep1 z : ℤ) : ZMod g) = 0 := by
    push_cast
    rw [π_rep, gM, gγ]
    linear_combination -hzc
  have r := D.pair.reflU ((γ + c : ℕ) : ℤ) (rep1 z)
  have v := xval ((M₀ : ℤ) - (γ + c : ℕ) - rep1 z) (by omega) (by omega) (by omega)
  change U (γ + c : ℕ) (rep1 z) = 0
  rw [r, v, gridded _ (by rw [map_intCast]; exact e), neg_zero]

/-- **The grid through every cost.**  Given the grid through the span `Ω`, the support paragraph
extends it one cost at a time through `C`. -/
theorem grid_of_support [CharZero K] [NeZero p] {Ω C : ℕ}
    (base : ∀ v ≤ Ω, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (γ + v : ℕ) w ≠ 0 →
      (g : ℤ) ∣ w ∧ g ∣ v)
    (step : ∀ c, Ω < c → c ≤ C →
      (∀ v < c, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (γ + v : ℕ) w ≠ 0 →
        (g : ℤ) ∣ w ∧ g ∣ v) →
      SupportData U V M₀ N hU hV γ a c g p h R φ ∧
        ∀ z0 : ZMod g, z0 ≠ 0 → z0 + (c : ZMod g) ≠ 0 →
          ∃ w : ℤ, -((γ + c : ℕ) : ℤ) < w ∧ w < M₀ ∧ w + (γ + c : ℕ) ≤ N ∧
            (w : ZMod g) = z0 ∧ U (γ + c : ℕ) w = 0) :
    ∀ v ≤ C, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (γ + v : ℕ) w ≠ 0 →
      (g : ℤ) ∣ w ∧ g ∣ v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hΩ : v ≤ Ω
    · exact base v hΩ
    obtain ⟨D, lag⟩ := step v (by omega) hv fun u hu => ih u hu (by omega)
    exact D.grid_step lag

/-! ## A consistency instance -/

/-- The odd profile of step `3`. -/
private def witnessPhi : ZMod 3 → ℚ := (![0, 1, -1] : Fin 3 → ℚ)

private theorem witnessPhi_neg (s : ZMod 3) : witnessPhi (-s) = -witnessPhi s := by
  change Fin 3 at s
  fin_cases s
  · change (0 : ℚ) = -0
    rw [neg_zero]
  · rfl
  · change (1 : ℚ) = -(-1)
    rw [neg_neg]

/-- The profile on the proper sites of grade `3`. -/
private def witnessY (v w : ℤ) : ℚ :=
  if v = 3 ∧ -3 < w ∧ w < 15 then witnessPhi w else 0

/-- The inputs of `SupportData` are jointly satisfiable with a nonzero profile, at a cost not
divisible by `g`.  The first table is zero, so the conclusion is trivial here. -/
example : SupportData (fun _ _ => (0 : ℚ)) witnessY 15 15 0 0 3 3 1 3 3 3 13 witnessPhi := by
  have zero_of : ∀ v w : ℤ, v ≠ 3 → witnessY v w = 0 := fun v w hv =>
    ite_eq_right fun c => hv c.1
  have refl : ∀ v i, witnessY v i = -witnessY v ((15 : ℕ) - v - i) := by
    intro v i
    by_cases hv : v = 3
    swap
    · rw [zero_of _ _ hv, zero_of _ _ hv, neg_zero]
    subst hv
    have e : ((15 : ℕ) : ℤ) - 3 - i = 12 - i := by push_cast; ring
    rw [e]
    unfold witnessY
    by_cases h : -3 < i ∧ i < 15
    · have c1 : (3 : ℤ) = 3 ∧ -3 < i ∧ i < 15 := ⟨rfl, h⟩
      have c2 : (3 : ℤ) = 3 ∧ -3 < 12 - i ∧ 12 - i < 15 := ⟨rfl, by omega, by omega⟩
      rw [ite_eq_left c1, ite_eq_left c2]
      have : ((12 - i : ℤ) : ZMod 3) = -(i : ZMod 3) := by
        have z : (12 : ZMod 3) = 0 := by decide
        push_cast
        rw [z, zero_sub]
      rw [this, witnessPhi_neg, neg_neg]
    · rw [ite_eq_right (fun c => h c.2), ite_eq_right (fun c => h (by omega)), neg_zero]
  refine
    { pair := ⟨le_rfl, fun _ _ => by simp, refl, fun _ _ _ _ _ _ _ _ _ _ _ => by
        simp [pairSum]⟩
      age_first := by omega
      age_second := by omega
      step_gt := by omega
      step_period := by omega
      period_pos := by omega
      step_age := by omega
      step_base := by omega
      step_prior := by omega
      prior_base := by omega
      prior_period := by omega
      fit_first := by omega
      fit_second := by omega
      fit_span := by omega
      fit_window := by omega
      earlier := fun _ _ _ _ _ h => absurd rfl h
      new_proper := fun _ h => absurd rfl h
      new_period := fun _ _ _ _ _ _ _ _ _ => rfl
      profile := fun w w0 w1 _ => ?_
      period := fun s _ w w' w0 wR w0' wR' _ d => ?_
      older_first := fun _ _ _ h => absurd rfl h
      older_second := fun v hv w h => ?_
      partner_second := fun u u0 u1 w w' _ _ _ _ _ _ _ => ?_
      partner_first := fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      neg_first := fun _ _ _ => rfl
      neg_second := fun v w h => ?_
      private_pair := ?_
      mixed_pair := ?_ }
  · exact ite_eq_left ⟨rfl, by omega, w1⟩
  · by_cases hs : s = 0
    · subst hs
      have c1 : ((3 + 0 : ℕ) : ℤ) = 3 ∧ -3 < w ∧ w < 15 := ⟨rfl, by omega, by omega⟩
      have c2 : ((3 + 0 : ℕ) : ℤ) = 3 ∧ -3 < w' ∧ w' < 15 := ⟨rfl, by omega, by omega⟩
      unfold witnessY
      rw [ite_eq_left c1, ite_eq_left c2]
      have : (w : ZMod 3) = (w' : ZMod 3) := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 d
        push_cast at this
        exact sub_eq_zero.1 this
      rw [this]
    · rw [zero_of _ _ (by omega), zero_of _ _ (by omega)]
  · exact absurd (zero_of v w (by omega)) h
  · rw [zero_of _ _ (by push_cast; omega), zero_of _ _ (by push_cast; omega)]
  · unfold witnessY
    exact ite_eq_right fun c => by omega
  · intro z0 z1 z2
    have key : ∀ z0 : ZMod 3, z0 ≠ 0 → z0 + ((1 : ℕ) : ZMod 3) ≠ 0 →
        (2 : ZMod 3) ≠ 0 ∧ -((3 + 3 + 1 : ℕ) : ZMod 3) - z0 - 2 ≠ 0
          ∧ -((3 + 3 + 1 : ℕ) : ZMod 3) - z0 - 2 = 2 := by decide
    obtain ⟨k1, k2, k3⟩ := key z0 z1 z2
    refine ⟨2, k1, k2, ?_⟩
    rw [k3]
    change (-1 : ℚ) + -1 ≠ 0
    norm_num
  · intro _
    have k : (1 : ZMod 3) ≠ 0 ∧ -((3 + 3 + 1 : ℕ) : ZMod 3) - 1 ≠ 0
        ∧ -((3 + 3 + 1 : ℕ) : ZMod 3) - 1 = 1 ∧ (1 : ZMod 3) + ((1 : ℕ) : ZMod 3) ≠ 0 := by
      decide
    obtain ⟨k1, k2, k3, k4⟩ := k
    refine ⟨1, k1, k2, fun _ => ⟨k4, by rw [k3]; exact k4⟩, ?_⟩
    rw [k3]
    change (1 : ℚ) + 1 ≠ 0
    norm_num

end SkewExistenceAyb
