/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Tables
import SkewExistenceAyb.Clocks.OneLeg
import SkewExistenceAyb.Periods.GriddedInduction
import SkewExistenceAyb.Periods.FirstMean

/-!
# The terminal equations from the chronological tables

`eq:terminal-square` and `eq:clock-one-leg`, derived from `eq:higher-histories`.  The first list
is `X_i^v = U_i^{γ+v}`, the second `Y_i^s = V_i^{a+s}`, where `U` is the table of the gridded
reading and `V` that of the live one, in either order on the two words.

With `p = b q` the gridded sites are the multiples of `b`, read in the cycle `ZMod q` through
their representatives in `(0, p]`, and `γ = b g`.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K]

/-- Two chronological tables at the base length `M₀`, of words of span `N`: the skew reflections
and the cyclic identity of `eq:polarized`.  The grades of `U` start at `-hU`, those of `V` at
`-hV`. -/
structure ChronPair (U V : ℤ → ℤ → K) (M₀ N : ℕ) (hU hV : ℤ) : Prop where
  /-- The base length is at most the span. -/
  le : M₀ ≤ N
  reflU : ∀ u i, U u i = -U u (M₀ - u - i)
  reflV : ∀ v i, V v i = -V v (M₀ - v - i)
  cyc : ∀ lam i j l : ℤ, (M₀ : ℤ) - N ≤ i → i ≤ M₀ → (M₀ : ℤ) - N ≤ j → j ≤ M₀ →
    (M₀ : ℤ) - N ≤ l → l ≤ M₀ → i + j + l = M₀ - lam →
    let P := pairSum U V hU hV lam
    (P i j + P i l) + (P j l + P j i) + (P l i + P l j) = 0

theorem pairSum_swap (U V : ℤ → ℤ → K) (hU hV lam i j : ℤ) :
    pairSum V U hV hU lam i j = pairSum U V hU hV lam j i := by
  refine sum_nbij' (fun u => lam - u) (fun u => lam - u) (fun u hu => ?_) (fun u hu => ?_)
    (fun u _ => by ring) (fun u _ => by ring) (fun u _ => by rw [sub_sub_cancel, mul_comm]) <;>
  (rw [mem_Icc] at hu ⊢; omega)

/-- The two readings may be taken in either order. -/
theorem ChronPair.swap {U V : ℤ → ℤ → K} {M₀ N : ℕ} {hU hV : ℤ}
    (h : ChronPair U V M₀ N hU hV) : ChronPair V U M₀ N hV hU := by
  refine ⟨h.le, h.reflV, h.reflU, fun lam i j l hi hi' hj hj' hl hl' sum => ?_⟩
  intro P
  have c := h.cyc lam i j l hi hi' hj hj' hl hl' sum
  simp only at c
  simp only [P, pairSum_swap U V]
  linear_combination c

/-- A coefficient table cut to the box of exponents at most `N`: the value outside each actual
list is zero. -/
def boxTab (X : ℕ → ℕ → K) (N i j : ℕ) : K := if i ≤ N ∧ j ≤ N then X i j else 0

theorem boxTab_of_le (X : ℕ → ℕ → K) {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    boxTab X N i j = X i j :=
  ite_eq_left ⟨hi, hj⟩

theorem boxTab_skew {X : ℕ → ℕ → K} (hX : ∀ i j, X i j = -X j i) (N i j : ℕ) :
    boxTab X N i j = -boxTab X N j i := by
  unfold boxTab
  by_cases h : i ≤ N ∧ j ≤ N
  · rw [ite_eq_left h, ite_eq_left h.symm, hX]
  · rw [ite_eq_right h, ite_eq_right fun c => h c.symm, neg_zero]

/-- The boxed chronological table vanishes where an exponent exceeds the span. -/
theorem chronTab_box_eq_zero (X : ℕ → ℕ → K) {N M₀ : ℕ} {u i : ℤ}
    (h : i + u > N ∨ (M₀ : ℤ) - i > N) : chronTab (boxTab X N) M₀ u i = 0 := by
  unfold chronTab zent
  split_ifs with c
  · exact ite_eq_right fun d => by omega
  · rfl

open SkewGluing in
/-- **The chronological tables of actual words**, for `F`, `G` connected with equal cell Schur
functions, a common change of variable `φ`, least totals `mX`, `mY` of the changed differences
of the two headings and a base length `M₀` up to the span.  The tables are cut to the box. -/
theorem Coequal.chronPair {F G : Diagram} {N M₀ mX mY : ℕ} (h : Coequal F G N)
    {φ : PowerSeries HField} (hφ : PowerSeries.constantCoeff φ = 0) (hM₀ : M₀ ≤ N)
    (lowX : ∀ i j, i + j < mX → substXY φ (ent h.xM) i j = 0)
    (lowY : ∀ i j, i + j < mY → substXY φ (ent h.turn.xM) i j = 0) :
    ChronPair (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀)
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀)
      M₀ N ((M₀ : ℤ) - mX) ((M₀ : ℤ) - mY) := by
  have sX := boxTab_skew (substXY_skew φ h.ent_skew) N
  have sY := boxTab_skew (substXY_skew φ h.turn.ent_skew) N
  have low : ∀ (M : ℕ → ℕ → HField) (m : ℕ), (∀ i j, i + j < m → M i j = 0) →
      ∀ i j, i + j < m → boxTab M N i j = 0 := fun M m hM i j hij => by
    unfold boxTab
    split_ifs
    · exact hM i j hij
    · rfl
  refine ⟨hM₀, chronTab_reflect sX M₀, chronTab_reflect sY M₀,
    fun lam i j l hi hi' hj hj' hl hl' sum => pairSum_cyclic sX sY hM₀ (low _ _ lowX)
      (low _ _ lowY) (fun a ha b hb c hc => ?_) hi hi' hj hj' hl hl' sum⟩
  have P := polarized_subst hφ (ent h.xM) (ent h.turn.xM)
    (fun a ha b hb c hc => h.polarized ha hb hc) ha hb hc
  simp only at P
  refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
    (congrArg₂ (· + ·) ?_ ?_)) (congrArg₂ (· + ·) ?_ ?_)) P
  all_goals
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    rw [boxTab_of_le _ (by omega) (by omega), boxTab_of_le _ (by omega) (by omega)]

/-- The older sums of `eq:higher-histories` at the thresholds `γ`, `a`: the three cyclic
placements of the two histories.  This is what the terminal lists have to remove. -/
def olderSum (U V : ℤ → ℤ → K) (hU hV lam γ a i j l : ℤ) : K :=
  (firstOld U V hU hV lam γ i j + secondOld U V hU hV lam γ a i j)
    + (firstOld U V hU hV lam γ j l + secondOld U V hU hV lam γ a j l)
    + (firstOld U V hU hV lam γ l i + secondOld U V hU hV lam γ a l i)

/-- The products past both ages, at the total `γ + a + c`, in the two terminal lists. -/
theorem midSum_terminal {U V : ℤ → ℤ → K} {M₀ : ℕ} {hU hV : ℤ}
    (reflV : ∀ v i, V v i = -V v (M₀ - v - i)) {γ a c : ℕ} (hγ : -hU ≤ γ) (ha : -hV ≤ a)
    {i j l : ℤ} (sum : i + j + l = M₀ - (γ + a + c : ℕ)) :
    midSum U V hU hV (γ + a + c : ℕ) γ a i j l
      = ∑ v ∈ range (c + 1), U (γ + v : ℕ) i
          * (V (a + (c - v) : ℕ) j - V (a + (c - v) : ℕ) (i + j + γ + v)) := by
  unfold midSum
  have e : (Icc (-hU) (((γ + a + c : ℕ) : ℤ) + hV)).filter
        (fun u => (γ : ℤ) ≤ u ∧ u ≤ ((γ + a + c : ℕ) : ℤ) - a)
      = (range (c + 1)).map (Nat.castEmbedding.trans (addLeftEmbedding (γ : ℤ))) := by
    ext u
    simp only [mem_filter, mem_Icc, mem_map, mem_range, Function.Embedding.trans_apply,
      Nat.castEmbedding_apply, addLeftEmbedding_apply]
    constructor
    · intro h
      exact ⟨(u - γ).toNat, by omega, by omega⟩
    · rintro ⟨v, hv, rfl⟩
      omega
  rw [e, sum_map]
  refine sum_congr rfl fun v hv => ?_
  rw [mem_range] at hv
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  rw [show ((γ + a + c : ℕ) : ℤ) - ((γ : ℤ) + v) = ((a + (c - v) : ℕ) : ℤ) by omega,
    show (γ : ℤ) + v = ((γ + v : ℕ) : ℤ) by push_cast; ring,
    reflV ((a + (c - v) : ℕ) : ℤ) l,
    show (M₀ : ℤ) - ((a + (c - v) : ℕ) : ℤ) - l = i + j + γ + v by omega,
    ← sub_eq_add_neg]

/-- **The full equation at one total**, with the terminal lists on the three legs. -/
theorem ChronPair.terminal_equation {U V : ℤ → ℤ → K} {M₀ N : ℕ} {hU hV : ℤ}
    (D : ChronPair U V M₀ N hU hV) {γ a c : ℕ} (hγ : -hU ≤ γ) (ha : -hV ≤ a)
    {i j l : ℤ} (hi : (M₀ : ℤ) - N ≤ i) (hi' : i ≤ M₀) (hj : (M₀ : ℤ) - N ≤ j)
    (hj' : j ≤ M₀) (hl : (M₀ : ℤ) - N ≤ l) (hl' : l ≤ M₀)
    (sum : i + j + l = M₀ - (γ + a + c : ℕ)) :
    let X : ℕ → ℤ → K := fun v w => U (γ + v : ℕ) w
    let Y : ℕ → ℤ → K := fun s w => V (a + s : ℕ) w
    ∑ v ∈ range (c + 1),
        (X v i * (Y (c - v) (i + j + γ + v) - Y (c - v) j)
          + X v j * (Y (c - v) (i + j + γ + v) - Y (c - v) i))
      - ∑ v ∈ range (c + 1), X v l * (Y (c - v) i + Y (c - v) j)
      - olderSum U V hU hV (γ + a + c : ℕ) γ a i j l = 0 := by
  intro X Y
  have h := histories_of_pairSum (α := γ) (β := a) D.reflU D.reflV sum
    (D.cyc _ i j l hi hi' hj hj' hl hl' sum)
  have m1 := midSum_terminal (U := U) D.reflV hγ ha (i := i) (j := j) (l := l) sum
  have m2 : midSum U V hU hV (γ + a + c : ℕ) γ a j l i
      = ∑ v ∈ range (c + 1), X v j * (Y (c - v) i - Y (c - v) (i + j + γ + v)) := by
    have e : midSum U V hU hV (γ + a + c : ℕ) γ a j l i
        = midSum U V hU hV (γ + a + c : ℕ) γ a j i l := by
      unfold midSum
      exact sum_congr rfl fun u _ => by rw [add_comm (V _ l)]
    rw [e, midSum_terminal (U := U) D.reflV hγ ha (i := j) (j := i) (l := l) (by omega),
      add_comm j i]
  have m3 : midSum U V hU hV (γ + a + c : ℕ) γ a l i j
      = ∑ v ∈ range (c + 1), X v l * (Y (c - v) i + Y (c - v) j) := by
    have e : (Icc (-hU) (((γ + a + c : ℕ) : ℤ) + hV)).filter
          (fun u => (γ : ℤ) ≤ u ∧ u ≤ ((γ + a + c : ℕ) : ℤ) - a)
        = (range (c + 1)).map (Nat.castEmbedding.trans (addLeftEmbedding (γ : ℤ))) := by
      ext u
      simp only [mem_filter, mem_Icc, mem_map, mem_range, Function.Embedding.trans_apply,
        Nat.castEmbedding_apply, addLeftEmbedding_apply]
      constructor
      · intro h
        exact ⟨(u - γ).toNat, by omega, by omega⟩
      · rintro ⟨v, hv, rfl⟩
        omega
    unfold midSum
    rw [e, sum_map]
    refine sum_congr rfl fun v hv => ?_
    rw [mem_range] at hv
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
      X, Y]
    rw [show ((γ + a + c : ℕ) : ℤ) - ((γ : ℤ) + v) = ((a + (c - v) : ℕ) : ℤ) by omega,
      show (γ : ℤ) + v = ((γ + v : ℕ) : ℤ) by push_cast; ring]
  rw [m1, m2, m3] at h
  unfold olderSum
  have e : ∑ v ∈ range (c + 1),
        (X v i * (Y (c - v) (i + j + γ + v) - Y (c - v) j)
          + X v j * (Y (c - v) (i + j + γ + v) - Y (c - v) i))
      = -(∑ v ∈ range (c + 1), X v i * (Y (c - v) j - Y (c - v) (i + j + γ + v))
        + ∑ v ∈ range (c + 1), X v j * (Y (c - v) i - Y (c - v) (i + j + γ + v))) := by
    rw [← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [e]
  linear_combination -h

/-! ## Restriction to the gridded sites -/

/-- The list of grade `t` has the period `p` on the sites `(0, R]` off the simultaneous `b`-pairs,
those at which both exponents are multiples of `b`. -/
def PeriodOffPairs (F : ℤ → K) (t : ℤ) (p b R : ℕ) : Prop :=
  ∀ w w' : ℤ, 0 < w → w ≤ R → 0 < w' → w' ≤ R → ¬ ((b : ℤ) ∣ w ∧ (b : ℤ) ∣ w + t) →
    (p : ℤ) ∣ w - w' → F w = F w'

/-- The costs `v ≤ r + n b` on which a list gridded at `b` lives are the `b k` with `k ≤ n`. -/
private theorem sum_grid {b n r : ℕ} (hb : 0 < b) (hr : r < b) (F : ℕ → K)
    (h : ∀ v ≤ r + n * b, ¬ b ∣ v → F v = 0) :
    ∑ v ∈ range (r + n * b + 1), F v = ∑ k ∈ range (n + 1), F (b * k) := by
  have sub : (range (n + 1)).map ⟨fun k => b * k, mul_right_injective₀ hb.ne'⟩
      ⊆ range (r + n * b + 1) := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_map.1 hv
    rw [mem_range] at hk ⊢
    have : b * k ≤ n * b := by
      rw [mul_comm n]; exact Nat.mul_le_mul_left _ (by omega)
    change b * k < _
    omega
  rw [← sum_subset sub, sum_map]
  · rfl
  intro v hv hv'
  rw [mem_range] at hv
  refine h v (by omega) fun ⟨k, hk⟩ => hv' (mem_map.2 ⟨k, mem_range.2 ?_, hk.symm⟩)
  by_contra hcon
  have : b * (n + 1) ≤ b * k := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add, mul_one, mul_comm b n, ← hk] at this
  omega

omit [Field K] in
/-- A landing and the representative of its class agree on a list of period `p = b q`. -/
private theorem list_landing {b q R : ℕ} [NeZero q] (hb : 0 < b) (F : ℤ → K)
    (y0 : ℕ) (per : ∀ w w' : ℤ, 0 < w → w ≤ R → 0 < w' → w' ≤ R → (b : ℤ) ∣ w - y0 →
      ((b * q : ℕ) : ℤ) ∣ w - w' → F w = F w') (hy0 : y0 ≤ b * q) (g γ k : ℕ) (hγ : γ = b * g) (x
          y : ZMod q)
    (hR : 3 * (b * q) + γ + b * k ≤ R) :
    F (y0 + siteRep b (x - (g : ZMod q)) + siteRep b (y - (g : ZMod q)) + γ + (b * k : ℕ) : ℤ)
      = F (y0 + siteRep b (y + x + (k : ZMod q) - (g : ZMod q))) := by
  have B := fun z : ZMod q => siteRep_bounds (M := q) (q := b) hb z
  have h1 := B (x - (g : ZMod q))
  have h2 := B (y - (g : ZMod q))
  have h3 := B (y + x + (k : ZMod q) - (g : ZMod q))
  obtain ⟨tx, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨ty, rfl⟩ := ZMod.intCast_surjective y
  have S := fun t : ℤ => siteRep_intCast (M := q) (q := b) t
  have s1 := S (tx - g)
  have s2 := S (ty - g)
  have s3 := S (ty + tx + k - g)
  push_cast at s1 s2 s3
  have cls : (b : ℤ) ∣ y0 + siteRep b ((tx : ZMod q) - (g : ZMod q))
      + siteRep b ((ty : ZMod q) - (g : ZMod q)) + γ + (b * k : ℕ) - y0 := by
    have e : ∀ A B : ℤ, (y0 : ℤ) + A + B + γ + (b * k : ℕ) - y0
        = A + B + (γ + (b * k : ℕ)) := fun A B => by ring
    rw [e]
    refine dvd_add (dvd_add h1.2.2 h2.2.2) (dvd_add ?_ ?_)
    · exact Int.natCast_dvd_natCast.2 (hγ ▸ Nat.dvd_mul_right _ _)
    · exact Int.natCast_dvd_natCast.2 (Nat.dvd_mul_right _ _)
  refine per _ _ (by omega) (by omega) (by omega) (by omega) cls ?_
  subst hγ
  have := dvd_sub s3 (dvd_add s1 s2)
  push_cast
  convert this using 1
  ring

omit [Field K] in
/-- A list whose grade is `a + r` modulo `b` steps by `p` from the class of `y₀`. -/
private theorem step_off {V : ℤ → ℤ → K} {a r b q n m R y0 : ℕ}
    (per : ∀ s ≤ r + n * b, PeriodOffPairs (V (a + s : ℕ)) (a + s : ℕ) (b * q) b R)
    (nsim : ¬ (b ∣ y0 ∧ b ∣ a + r)) (hm : r + m * b ≤ r + n * b) :
    ∀ w w' : ℤ, 0 < w → w ≤ R → 0 < w' → w' ≤ R → (b : ℤ) ∣ w - y0 →
      ((b * q : ℕ) : ℤ) ∣ w - w' →
      V (a + (r + m * b) : ℕ) w = V (a + (r + m * b) : ℕ) w' := by
  intro w w' w0 wR w0' wR' cls d
  refine per _ hm w w' w0 wR w0' wR' (fun hs => nsim ?_) d
  have h1 : (b : ℤ) ∣ y0 := by
    have := dvd_sub hs.1 cls
    rwa [sub_sub_cancel] at this
  refine ⟨Int.natCast_dvd_natCast.1 h1, ?_⟩
  have h2 : (b : ℤ) ∣ (a + (r + m * b) : ℕ) := by
    have := dvd_sub hs.2 hs.1
    rwa [add_sub_cancel_left] at this
  have h3 := Int.natCast_dvd_natCast.1 h2
  rw [show a + (r + m * b) = a + r + m * b by ring] at h3
  exact (Nat.dvd_add_left (Nat.dvd_mul_left _ _)).1 h3

/-- **The two-leg restriction.**  On the gridded sites, with the first list gridded at `b` and
the partners of period `p = b q`, the full equation at cost `r + n b` is the equation of the
cycle `ZMod q`, with the transposed leg and the older sums. -/
private theorem restrict {U V : ℤ → ℤ → K} {M₀ N : ℕ} {hU hV : ℤ}
    (D : ChronPair U V M₀ N hU hV) {γ a r b q g n y0 R : ℕ} [NeZero q] (hγU : -hU ≤ γ)
    (haV : -hV ≤ a) (hb : 0 < b) (hr : r < b) (hγ : γ = b * g) (hy0 : y0 ≤ b * q)
    (hM : 2 * (b * q) ≤ M₀) (hN : γ + a + (r + n * b) + 3 * (b * q) ≤ N)
    (hR : 3 * (b * q) + γ + (r + n * b) ≤ R)
    (grid : ∀ v ≤ r + n * b, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (γ + v : ℕ) w ≠ 0 →
      (b : ℤ) ∣ w ∧ b ∣ v)
    (per : ∀ s ≤ r + n * b, PeriodOffPairs (V (a + s : ℕ)) (a + s : ℕ) (b * q) b R)
    (nsim : ¬ (b ∣ y0 ∧ b ∣ a + r))
    (x y : ZMod q) :
    let i := siteRep b (x - (g : ZMod q))
    let j := (y0 : ℤ) + siteRep b (y - (g : ZMod q))
    let l := (M₀ : ℤ) - (γ + a + (r + n * b) : ℕ) - i - j
    let X : ℕ → ℤ → K := fun k w => U (γ + b * k : ℕ) w
    let W : ℕ → ZMod q → K := fun m z => V (a + (r + m * b) : ℕ) (y0 + siteRep b (z - (g : ZMod q)))
    ∑ k ∈ range (n + 1), X k i * (W (n - k) (y + x + k) - W (n - k) y)
      + (∑ v ∈ range (r + n * b + 1), U (γ + v : ℕ) j
          * (V (a + (r + n * b - v) : ℕ) (i + j + γ + v) - V (a + (r + n * b - v) : ℕ) i))
      - (∑ v ∈ range (r + n * b + 1), U (γ + v : ℕ) l
          * (V (a + (r + n * b - v) : ℕ) i + V (a + (r + n * b - v) : ℕ) j))
      - olderSum U V hU hV (γ + a + (r + n * b) : ℕ) γ a i j l = 0 := by
  intro i j l X W
  have B := fun z : ZMod q => siteRep_bounds (M := q) (q := b) hb z
  have bi := B (x - (g : ZMod q))
  have bj := B (y - (g : ZMod q))
  obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
  rw [← hp] at bi bj hM hN hR hy0
  have hle := D.le
  have h := D.terminal_equation (c := r + n * b) hγU haV (i := i) (j := j) (l := l)
    (by simp only [i]; omega) (by simp only [i]; omega) (by simp only [j]; omega)
    (by simp only [j]; omega) (by simp only [l, i, j]; omega) (by simp only [l, i, j]; omega)
    (by simp only [l]; ring)
  simp only at h
  rw [sum_add_distrib] at h
  have e : ∑ v ∈ range (r + n * b + 1), U (γ + v : ℕ) i
        * (V (a + (r + n * b - v) : ℕ) (i + j + γ + v) - V (a + (r + n * b - v) : ℕ) j)
      = ∑ k ∈ range (n + 1), X k i * (W (n - k) (y + x + k) - W (n - k) y) := by
    rw [sum_grid hb hr]
    · refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := by rw [mem_range] at hk; omega
      have hbk : b * k ≤ n * b := by
        rw [mul_comm n]; exact Nat.mul_le_mul_left _ hk'
      have c : r + n * b - b * k = r + (n - k) * b := by
        rw [Nat.sub_mul, mul_comm k]; omega
      rw [c]
      have L := list_landing (R := R) hb (V (a + (r + (n - k) * b) : ℕ))
        y0
        (step_off per nsim (by rw [← c]; omega)) (hp ▸ hy0) g γ k hγ x y
        (by rw [← hp]; omega)
      simp only [X, W]
      rw [show i + j + (γ : ℤ) + ((b * k : ℕ) : ℤ)
          = (y0 : ℤ) + siteRep b (x - (g : ZMod q)) + siteRep b (y - (g : ZMod q)) + γ + ((b * k
              : ℕ) : ℤ) by
            simp only [i, j]; ring, L]
    · intro v hv hbv
      rw [show U (γ + v : ℕ) i = 0 from by_contra fun hne =>
        hbv (grid v hv i (by simp only [i]; omega) (by simp only [i]; omega) hne).2, zero_mul]
  rw [e] at h
  exact h

/-- On a site off the grid the list of the gridded reading vanishes at every cost. -/
private theorem off_grid {U : ℤ → ℤ → K} {γ c b : ℕ}
    {lo hi : ℤ} (grid : ∀ v ≤ c, ∀ w : ℤ, lo ≤ w → w ≤ hi → U (γ + v : ℕ) w ≠ 0 →
      (b : ℤ) ∣ w ∧ b ∣ v) {w : ℤ} (w0 : lo ≤ w) (w1 : w ≤ hi)
    (hw : ¬ (b : ℤ) ∣ w) (F : ℕ → K) : ∑ v ∈ range (c + 1), U (γ + v : ℕ) w * F v = 0 :=
  sum_eq_zero fun v hv => by
    rw [mem_range] at hv
    rw [show U (γ + v : ℕ) w = 0 from by_contra fun hne => hw (grid v (by omega) w w0 w1 hne).1,
      zero_mul]

/-- **`eq:terminal-square` from the tables.**  Let the first list be gridded on `b` on both axes,
`b ∣ γ`, the partners have period `p = b q` off the simultaneous `b`-pairs, and
`b ∤ u` for the third leg.  Then the lists
restricted to the gridded sites satisfy the data of the induction on two gridded starts, with
the older sums of `eq:higher-histories` as its older terms, provided the leading cycle has the
properties of `eq:terminal-data` and the older sums pass the three tests. -/
theorem ChronPair.griddedData {U V : ℤ → ℤ → K} {M₀ N : ℕ} {hU hV : ℤ}
    (D : ChronPair U V M₀ N hU hV) {γ a r b q g T R : ℕ} [NeZero q] (hγU : -hU ≤ γ)
    (haV : -hV ≤ a) (hb : 0 < b) (hr : r < b) (hγ : γ = b * g) (hbM : b ∣ M₀)
    (hbu : ¬ b ∣ a + r) (hM : 2 * (b * q) ≤ M₀)
    (hN : γ + a + (r + T * b) + 3 * (b * q) ≤ N) (hR : 3 * (b * q) + γ + (r + T * b) ≤ R)
    (grid : ∀ v ≤ r + T * b, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (γ + v : ℕ) w ≠ 0 →
      (b : ℤ) ∣ w ∧ b ∣ v)
    (per : ∀ s ≤ r + T * b, PeriodOffPairs (V (a + s : ℕ)) (a + s : ℕ) (b * q) b R)
    (H : AddSubgroup (ZMod q)) [Fintype H] :
    let f : ZMod q → K := fun x => U γ (siteRep b (x - (g : ZMod q)))
    let X : ℕ → ZMod q → K := fun k x => U (γ + b * k : ℕ) (siteRep b (x - (g : ZMod q)))
    let W : ℕ → ZMod q → K := fun m y => V (a + (r + m * b) : ℕ) (siteRep b (y - (g : ZMod q)))
    let old : ℕ → ZMod q → ZMod q → K := fun n x y =>
      -olderSum U V hU hV (γ + a + (r + n * b) : ℕ) γ a (siteRep b (x - (g : ZMod q)))
        (siteRep b (y - (g : ZMod q))) ((M₀ : ℤ) - (γ + a + (r + n * b) : ℕ) - siteRep b (x - (g
            : ZMod q))
          - siteRep b (y - (g : ZMod q)))
    ∀ [Fintype (periodGroup H f)], (∀ h ∈ H, ∀ x, f (x + h) = f x) →
      (∀ x, f ((g : ZMod q) - x) = -f x) → (∃ x, f x ≠ 0) →
      (∀ n ≤ T, ∀ x y, x - (g : ZMod q) ∉ H → y - (g : ZMod q) ∉ H → old n x y = 0) →
      (∀ n ≤ T, ∀ x y, y ∉ periodGroup H f → ∑ k : periodGroup H f, old n x (y + k) = 0) →
      (∀ n ≤ T, ∀ x y, x - (g : ZMod q) ∈ H → y - (g : ZMod q) ∉ H → ∑ k : H, old n x (y + k) = 0) →
      GriddedData H (g : ZMod q) f X W (fun k => (k : ZMod q)) old T := by
  intro f X W old _ period odd nonzero old_safe old_mean_period old_mean_step
  refine
    { period := period
      odd := odd
      nonzero := nonzero
      leading := by
        funext x
        simp [X, f]
      shift_zero := Nat.cast_zero
      equation := fun n hn x y => ?_
      old_safe := old_safe
      old_mean_period := old_mean_period
      old_mean_step := old_mean_step }
  have hnb : n * b ≤ T * b := Nat.mul_le_mul_right _ hn
  have hle := D.le
  have grid' : ∀ v ≤ r + n * b, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (γ + v : ℕ) w ≠ 0 →
      (b : ℤ) ∣ w ∧ b ∣ v :=
    fun v hv => grid v (by omega)
  have E := restrict D (y0 := 0) (R := R) (n := n) hγU haV hb hr hγ (Nat.zero_le _) hM
    (by omega) (by omega) grid' (fun s hs => per s (by omega)) (fun c => hbu c.2) x y
  simp only [Nat.cast_zero, zero_add] at E
  have bi := siteRep_bounds (M := q) (q := b) hb (x - (g : ZMod q))
  have bj := siteRep_bounds (M := q) (q := b) hb (y - (g : ZMod q))
  -- the third site is off the grid
  have hl : ¬ (b : ℤ) ∣ (M₀ : ℤ) - (γ + a + (r + n * b) : ℕ) - siteRep b (x - (g : ZMod q))
      - siteRep b (y - (g : ZMod q)) := by
    intro h
    apply hbu
    have h1 : (b : ℤ) ∣ (M₀ : ℤ) - γ - (n * b : ℕ) := by
      refine dvd_sub (dvd_sub (Int.natCast_dvd_natCast.2 hbM) ?_) ?_
      · exact Int.natCast_dvd_natCast.2 (hγ ▸ dvd_mul_right _ _)
      · exact Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)
    have h2 := dvd_sub (dvd_sub (dvd_sub h1 h) bi.2.2) bj.2.2
    refine Int.natCast_dvd_natCast.1 ?_
    convert h2 using 1
    push_cast
    ring
  have boxl : (M₀ : ℤ) - N ≤ ((M₀ : ℤ) - (γ + a + (r + n * b) : ℕ) - siteRep b (x - (g : ZMod q))
      - siteRep b (y - (g : ZMod q))) ∧ ((M₀ : ℤ) - (γ + a + (r + n * b) : ℕ) - siteRep b (x - (g
          : ZMod q))
      - siteRep b (y - (g : ZMod q))) ≤ M₀ := by
    have h1 := bi
    have h2 := bj
    have h3 := hM
    have h4 := hN
    have h5 := D.le
    obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
    rw [← hp] at h1 h2 h3 h4
    omega
  have boxj : (M₀ : ℤ) - N ≤ (siteRep b (y - (g : ZMod q))) ∧ (siteRep b (y - (g : ZMod q))) ≤ M₀
      := by
    have h1 := bi
    have h2 := bj
    have h3 := hM
    have h4 := hN
    have h5 := D.le
    obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
    rw [← hp] at h1 h2 h3 h4
    omega
  rw [off_grid grid' boxl.1 boxl.2 hl (fun v => V (a + (r + n * b - v) : ℕ) (siteRep b (x - (g :
      ZMod q)))
    + V (a + (r + n * b - v) : ℕ) (siteRep b (y - (g : ZMod q)))), sub_zero] at E
  -- the transposed leg
  have E' := restrict D (y0 := 0) (R := R) (n := n) hγU haV hb hr hγ (Nat.zero_le _) hM
    (by omega) (by omega) grid' (fun s hs => per s (by omega)) (fun c => hbu c.2) y x
  have t : ∑ v ∈ range (r + n * b + 1), U (γ + v : ℕ) (siteRep b (y - (g : ZMod q)))
        * (V (a + (r + n * b - v) : ℕ) (siteRep b (x - (g : ZMod q)) + siteRep b (y - (g : ZMod
            q)) + γ + v)
          - V (a + (r + n * b - v) : ℕ) (siteRep b (x - (g : ZMod q))))
      = ∑ k ∈ range (n + 1), X k y * (W (n - k) (x + y + k) - W (n - k) x) := by
    rw [sum_grid hb hr]
    · refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := by rw [mem_range] at hk; omega
      have hbk : b * k ≤ n * b := by
        rw [mul_comm n]; exact Nat.mul_le_mul_left _ hk'
      have c : r + n * b - b * k = r + (n - k) * b := by
        rw [Nat.sub_mul, mul_comm k]; omega
      rw [c]
      have L := list_landing (R := R) hb (V (a + (r + (n - k) * b) : ℕ)) 0
        (step_off (n := n) (fun s hs => per s (by omega)) (fun c => hbu c.2)
          (by rw [← c]; omega)) (Nat.zero_le _) g γ k hγ y x (by omega)
      simp only [Nat.cast_zero, zero_add] at L
      simp only [X, W]
      rw [add_comm (siteRep b (x - (g : ZMod q))), L]
    · intro v hv hbv
      rw [show U (γ + v : ℕ) (siteRep b (y - (g : ZMod q))) = 0 from
        by_contra fun hne => hbv (grid' v hv _ boxj.1 boxj.2 hne).2, zero_mul]
  rw [t] at E
  rw [sum_add_distrib]
  simp only [old]
  rw [← sub_eq_add_neg]
  exact E

/-- **`eq:clock-one-leg` from the tables.**  Under the hypotheses of `ChronPair.griddedData` on
the lists, with the partners read on the class `y₀ + bℤ` off the grid and the third leg off the
grid too, only the leg of the gridded argument and the older sums remain. -/
theorem ChronPair.oneLegData {U V : ℤ → ℤ → K} {M₀ N : ℕ} {hU hV : ℤ}
    (D : ChronPair U V M₀ N hU hV) {γ a r b q g T R y0 : ℕ} [NeZero q] (hγU : -hU ≤ γ)
    (haV : -hV ≤ a) (hb : 0 < b) (hr : r < b) (hγ : γ = b * g) (hbM : b ∣ M₀)
    (hy : ¬ b ∣ y0) (hbu : ¬ b ∣ a + r + y0) (hy0 : y0 ≤ b * q) (hM : 2 * (b * q) ≤ M₀)
    (hN : γ + a + (r + T * b) + 3 * (b * q) ≤ N) (hR : 3 * (b * q) + γ + (r + T * b) ≤ R)
    (grid : ∀ v ≤ r + T * b, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (γ + v : ℕ) w ≠ 0 →
      (b : ℤ) ∣ w ∧ b ∣ v)
    (per : ∀ s ≤ r + T * b, PeriodOffPairs (V (a + s : ℕ)) (a + s : ℕ) (b * q) b R)
    (H : AddSubgroup (ZMod q)) [Fintype H] :
    let f : ZMod q → K := fun x => U γ (siteRep b (x - (g : ZMod q)))
    let X : ℕ → ZMod q → K := fun k x => U (γ + b * k : ℕ) (siteRep b (x - (g : ZMod q)))
    let W : ℕ → ZMod q → K := fun m y => V (a + (r + m * b) : ℕ) (y0 + siteRep b (y - (g : ZMod q)))
    let old : ℕ → ZMod q → ZMod q → K := fun n x y =>
      -olderSum U V hU hV (γ + a + (r + n * b) : ℕ) γ a (siteRep b (x - (g : ZMod q)))
        (y0 + siteRep b (y - (g : ZMod q))) ((M₀ : ℤ) - (γ + a + (r + n * b) : ℕ)
          - siteRep b (x - (g : ZMod q)) - (y0 + siteRep b (y - (g : ZMod q))))
    ∀ [Fintype (periodGroup H f)], (∀ h ∈ H, ∀ x, f (x + h) = f x) →
      (∀ x, f ((g : ZMod q) - x) = -f x) → (∃ x, x ∉ H ∧ f x ≠ 0) →
      (∀ n ≤ T, ∀ x y, x - (g : ZMod q) ∉ H → f x ≠ 0 → old n x y = 0) →
      (∀ n ≤ T, ∀ y, (g : ZMod q) ∉ H → f (g : ZMod q) ≠ 0 →
        ∑ h : H, old n (g : ZMod q) (y + h) = 0) →
      (∀ n ≤ T, ∀ x y, ∑ k : periodGroup H f, old n x (y + k) = 0) →
      OneLegData H (g : ZMod q) f X W (fun k => (k : ZMod q)) old T := by
  intro f X W old _ period odd proper old_safe old_mean_step old_mean
  refine
    { period := period
      odd := odd
      proper := proper
      leading := fun x _ => by simp [X, f]
      shift_zero := Nat.cast_zero
      equation := fun n hn x y => ?_
      old_safe := old_safe
      old_mean_step := old_mean_step
      old_mean := old_mean }
  have hnb : n * b ≤ T * b := Nat.mul_le_mul_right _ hn
  have hle := D.le
  have grid' : ∀ v ≤ r + n * b, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (γ + v : ℕ) w ≠ 0 →
      (b : ℤ) ∣ w ∧ b ∣ v :=
    fun v hv => grid v (by omega)
  have E := restrict D (y0 := y0) (R := R) (n := n) hγU haV hb hr hγ hy0 hM (by omega)
    (by omega) grid' (fun s hs => per s (by omega)) (fun c => hy c.1) x y
  simp only at E
  have bi := siteRep_bounds (M := q) (q := b) hb (x - (g : ZMod q))
  have bj := siteRep_bounds (M := q) (q := b) hb (y - (g : ZMod q))
  have hj : ¬ (b : ℤ) ∣ (y0 : ℤ) + siteRep b (y - (g : ZMod q)) := fun h =>
    hy (Int.natCast_dvd_natCast.1 ((dvd_add_left bj.2.2).1 h))
  have hl : ¬ (b : ℤ) ∣ (M₀ : ℤ) - (γ + a + (r + n * b) : ℕ) - siteRep b (x - (g : ZMod q))
      - (y0 + siteRep b (y - (g : ZMod q))) := by
    intro h
    apply hbu
    have h1 : (b : ℤ) ∣ (M₀ : ℤ) - γ - (n * b : ℕ) := by
      refine dvd_sub (dvd_sub (Int.natCast_dvd_natCast.2 hbM) ?_) ?_
      · exact Int.natCast_dvd_natCast.2 (hγ ▸ dvd_mul_right _ _)
      · exact Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)
    have h2 := dvd_sub (dvd_sub (dvd_sub h1 h) bi.2.2) bj.2.2
    refine Int.natCast_dvd_natCast.1 ?_
    convert h2 using 1
    push_cast
    ring
  have boxl : (M₀ : ℤ) - N ≤ ((M₀ : ℤ) - (γ + a + (r + n * b) : ℕ) - siteRep b (x - (g : ZMod q))
      - (y0 + siteRep b (y - (g : ZMod q)))) ∧ ((M₀ : ℤ) - (γ + a + (r + n * b) : ℕ) - siteRep b
          (x - (g : ZMod q))
      - (y0 + siteRep b (y - (g : ZMod q)))) ≤ M₀ := by
    have h1 := bi
    have h2 := bj
    have h3 := hM
    have h4 := hN
    have h5 := D.le
    have h6 := hy0
    obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
    rw [← hp] at h1 h2 h3 h4 h6
    omega
  have boxj : (M₀ : ℤ) - N ≤ ((y0 : ℤ) + siteRep b (y - (g : ZMod q))) ∧ ((y0 : ℤ) + siteRep b (y
      - (g : ZMod q))) ≤ M₀ := by
    have h1 := bi
    have h2 := bj
    have h3 := hM
    have h4 := hN
    have h5 := D.le
    have h6 := hy0
    obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
    rw [← hp] at h1 h2 h3 h4 h6
    omega
  rw [off_grid grid' boxj.1 boxj.2 hj (fun v => V (a + (r + n * b - v) : ℕ)
      (siteRep b (x - (g : ZMod q)) + (y0 + siteRep b (y - (g : ZMod q))) + γ + v)
        - V (a + (r + n * b - v) : ℕ) (siteRep b (x - (g : ZMod q)))),
    off_grid grid' boxl.1 boxl.2 hl (fun v => V (a + (r + n * b - v) : ℕ) (siteRep b (x - (g :
        ZMod q)))
      + V (a + (r + n * b - v) : ℕ) (y0 + siteRep b (y - (g : ZMod q)))), add_zero, sub_zero] at E
  simp only [old]
  rw [← sub_eq_add_neg]
  exact E

end SkewExistenceAyb
