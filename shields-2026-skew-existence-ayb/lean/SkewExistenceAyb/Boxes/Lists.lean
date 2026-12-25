/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.FirstFailure
import SkewExistenceAyb.Cases.WholeLayer
import SkewExistenceAyb.Cases.Later

/-!
# The two-box lists on a coequal pair

The lists `x_i^w = X'_{n-i, i-H+w}`, `y_j^v = Y'_{n-j, j+v}` of `eq:two-box-lists` on the matrices
of a coequal pair after any common change of variable, the identity `eq:two-box-term`, and the
data of `subsec:two-boxes` at the first grade with a carrier pair off the grid.

* `Reduced`: what is used of `X'`, `Y'`; `reduced_of_changed`: they hold after any common change
  of variable.
* `Reduced.two_box`: `eq:two-box-term`.
* `two_box_profile`: the leading cycle `B` and its divisors, from `lem:lowest`.
* `regularLifts_of_grid`: `eq:small-triple`, as the data `RegularLifts`.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers

/-! ## The arrays -/

/-- The properties of the arrays `X'`, `Y'` on the box `[0, N]` used by `sec:departures`: skew,
zero row, no entry below the first totals `m`, `n`, and `eq:polarized`. -/
structure Reduced (N m n : ℕ) (X Y : ℕ → ℕ → HField) : Prop where
  skewX : ∀ i j, X i j = -X j i
  skewY : ∀ i j, Y i j = -Y j i
  rowX : ∀ j, X 0 j = 0
  rowY : ∀ j, Y 0 j = 0
  belowX : ∀ i j, i ≤ N → j ≤ N → i + j < m → X i j = 0
  belowY : ∀ i j, i ≤ N → j ≤ N → i + j < n → Y i j = 0
  pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
    (∑ p ∈ range (b + 1), X a p * Y (b - p) c + ∑ p ∈ range (a + 1), X p b * Y c (a - p))
      + (∑ p ∈ range (c + 1), X b p * Y (c - p) a + ∑ p ∈ range (b + 1), X p c * Y a (b - p))
      + (∑ p ∈ range (a + 1), X c p * Y (a - p) b + ∑ p ∈ range (c + 1), X p a * Y b (c - p)) = 0

/-- A change of variable keeps everything below and on a first diagonal. -/
private theorem subst_low {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : PowerSeries.coeff 1 φ = 1) {N m : ℕ} {M : ℕ → ℕ → HField}
    (hM : ∀ i j, i ≤ N → j ≤ N → i + j < m → M i j = 0) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    (i + j < m → substXY φ M i j = 0) ∧ (i + j = m → substXY φ M i j = M i j) := by
  constructor
  · intro c
    refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
    rw [mem_range] at hp hq
    rw [hM p q (by omega) (by omega) (by omega), mul_zero]
  · intro c
    rw [substXY, sum_eq_single i, sum_eq_single j, powC_self h0 h1, powC_self h0 h1, one_mul,
      one_mul]
    · intro q hq ne
      rw [mem_range] at hq
      rw [hM i q hi (by omega) (by omega), mul_zero]
    · exact fun c' => absurd (mem_range.mpr (by omega)) c'
    · intro p hp ne
      rw [mem_range] at hp
      refine sum_eq_zero fun q hq => ?_
      rw [mem_range] at hq
      rw [hM p q (by omega) (by omega) (by omega), mul_zero]
    · exact fun c' => absurd (mem_range.mpr (by omega)) c'

/-- **After any common change of variable** the arrays of a coequal pair are `Reduced`, and their
first diagonals are those of the pair. -/
theorem reduced_of_changed {F B : Diagram} {N m n : ℕ} (h : Coequal F B N)
    (vX : VanishesBelow (ent h.xM) N m) (vY : VanishesBelow (ent h.turn.xM) N n)
    {X' Y' : ℕ → ℕ → HField} (c : Changed (ent h.xM) (ent h.turn.xM) X' Y') :
    Reduced N m n X' Y' ∧ (∀ i j, i ≤ N → j ≤ N → i + j = m → X' i j = ent h.xM i j) ∧
      (∀ i j, i ≤ N → j ≤ N → i + j = n → Y' i j = ent h.turn.xM i j) := by
  induction c with
  | refl =>
    have row : ∀ (A A' : Diagram) (e : Coequal A A' N) (j : ℕ), ent e.xM 0 j = 0 := by
      intro A A' e j
      unfold ent
      split_ifs
      exacts [e.xM_zero_row _, rfl]
    refine ⟨⟨h.ent_skew, h.turn.ent_skew, row _ _ h, row _ _ h.turn, vX, vY, ?_⟩,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    intro a ha b hb c hc
    exact h.polarized ha hb hc
  | @step X₁ Y₁ θ r hr _ ih =>
    obtain ⟨red, dX, dY⟩ := ih
    have h0 := constantCoeff_shift θ r
    have h1 := coeff_one_shift θ hr
    refine ⟨⟨substXY_skew _ _ red.skewX, substXY_skew _ _ red.skewY,
      substXY_row (q := 1) (fun i hi j => by
        obtain rfl : i = 0 := by omega
        exact red.rowX j) Nat.one_pos,
      substXY_row (q := 1) (fun i hi j => by
        obtain rfl : i = 0 := by omega
        exact red.rowY j) Nat.one_pos,
      fun i j hi hj c => (subst_low h0 h1 red.belowX hi hj).1 c,
      fun i j hi hj c => (subst_low h0 h1 red.belowY hi hj).1 c, ?_⟩,
      fun i j hi hj e => ((subst_low h0 h1 red.belowX hi hj).2 e).trans (dX i j hi hj e),
      fun i j hi hj e => ((subst_low h0 h1 red.belowY hi hj).2 e).trans (dY i j hi hj e)⟩
    intro a ha b hb c hc
    exact polarized_subst h0 X₁ Y₁ red.pol ha hb hc

/-! ## The lists -/

/-- `x_i^w = X'_{n-i, i-H+w}` with `H = n - m`, zero at a negative exponent. -/
noncomputable def xw (X : ℕ → ℕ → HField) (m n i w : ℕ) : HField :=
  if i ≤ n ∧ n - m ≤ i + w then X (n - i) (i + w - (n - m)) else 0

/-- `y_j^v = Y'_{n-j, j+v}`. -/
noncomputable def yv (Y : ℕ → ℕ → HField) (n j v : ℕ) : HField := Y (n - j) (j + v)

variable {N m n : ℕ} {X Y : ℕ → ℕ → HField}

/-- One cyclic term of `eq:polarized` in complementary coordinates. -/
private theorem pol_term (R : Reduced N m n X Y) (mn : m ≤ n) (nN : n ≤ N) {r i j k : ℕ}
    (hr : r ≤ n - m) (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (s : i + j + k = n + (n - m - r)) :
    ∑ p ∈ range (n - j + 1), X (n - i) p * Y (n - j - p) (n - k)
        + ∑ p ∈ range (n - i + 1), X p (n - j) * Y (n - k) (n - i - p)
      = -∑ w ∈ range (r + 1), (xw X m n i w + xw X m n j w) * yv Y n k (r - w) := by
  -- one half, for an arbitrary ordered pair of the first two positions
  have half : ∀ i j : ℕ, i ≤ n → j ≤ n → i + j + k = n + (n - m - r) →
      ∑ p ∈ range (n - j + 1), X (n - i) p * Y (n - j - p) (n - k)
        = -∑ w ∈ range (r + 1), xw X m n i w * yv Y n k (r - w) := by
    intro i j hi hj s
    -- the terms which survive are those of cost `w ≤ r`
    set f : ℕ → HField := fun p => X (n - i) p * Y (n - j - p) (n - k) with hf
    have small : ∀ p, p ≤ n - j → f p ≠ 0 →
        m ≤ n - i + p ∧ n - i + p - m ≤ r := by
      intro p hp ne
      have pN : p ≤ N := by omega
      constructor
      · by_contra c
        exact ne (by rw [hf]; dsimp only; rw [R.belowX _ _ (by omega) pN (by omega), zero_mul])
      · by_contra c
        exact ne (by
          rw [hf]; dsimp only
          rw [R.belowY _ _ (by omega) (by omega) (by omega), mul_zero])
    have term : ∀ w, w ≤ r → n - m ≤ i + w →
        f (i + w - (n - m)) = -(xw X m n i w * yv Y n k (r - w)) := by
      intro w hw c
      have e : n - j - (i + w - (n - m)) = k + (r - w) := by omega
      rw [hf]
      dsimp only
      rw [e, xw, ite_eq_left ⟨hi, c⟩, yv, R.skewY (k + (r - w)), mul_neg]
    have cond : ∀ w, -(xw X m n i w * yv Y n k (r - w)) ≠ 0 → n - m ≤ i + w := by
      intro w ne
      by_contra c
      exact ne (by rw [xw, ite_eq_right (fun h => c h.2), zero_mul, neg_zero])
    rw [← sum_neg_distrib]
    symm
    refine sum_bij_ne_zero (fun w _ _ => i + w - (n - m)) ?_ ?_ ?_ ?_
    · intro w hw _
      rw [mem_range] at hw ⊢
      omega
    · intro a _ ha b _ hb e
      have := cond a ha
      have := cond b hb
      omega
    · intro p hp ne
      rw [mem_range] at hp
      obtain ⟨c1, c2⟩ := small p (by omega) ne
      have c : n - m ≤ i + (n - i + p - m) := by omega
      have ep : i + (n - i + p - m) - (n - m) = p := by omega
      have t := term (n - i + p - m) c2 c
      rw [ep] at t
      exact ⟨n - i + p - m, mem_range.2 (by omega), t ▸ ne, ep⟩
    · intro w hw ne
      rw [mem_range] at hw
      exact (term w (by omega) (cond w ne)).symm
  have h1 := half i j hi hj s
  have h2 := half j i hj hi (by omega)
  have e : ∑ p ∈ range (n - i + 1), X p (n - j) * Y (n - k) (n - i - p)
      = ∑ p ∈ range (n - i + 1), X (n - j) p * Y (n - i - p) (n - k) := by
    refine sum_congr rfl fun p _ => ?_
    rw [R.skewX p, R.skewY (n - k), neg_mul_neg]
  rw [h1, e, h2, ← neg_add, ← sum_add_distrib]
  simp only [add_mul]

/-- **`eq:two-box-term`.**  For `i + j + k = n + λ` with `λ = n - m - r`, the sum over
`0 ≤ w ≤ r` of the cyclic placements of `x_i^w (y_j^{r-w} + y_k^{r-w})` vanishes. -/
theorem Reduced.two_box (R : Reduced N m n X Y) (mn : m ≤ n) (nN : n ≤ N) {r i j k : ℕ}
    (hr : r ≤ n - m) (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (s : i + j + k = n + (n - m - r)) :
    ∑ w ∈ range (r + 1), (xw X m n i w * (yv Y n j (r - w) + yv Y n k (r - w))
      + xw X m n j w * (yv Y n k (r - w) + yv Y n i (r - w))
      + xw X m n k w * (yv Y n i (r - w) + yv Y n j (r - w))) = 0 := by
  have H := R.pol (n - i) (by omega) (n - j) (by omega) (n - k) (by omega)
  rw [pol_term R mn nN hr hi hj hk s, pol_term R mn nN hr hj hk hi (by omega),
    pol_term R mn nN hr hk hi hj (by omega), ← neg_add, ← neg_add, neg_eq_zero,
    ← sum_add_distrib, ← sum_add_distrib] at H
  rw [← H]
  exact sum_congr rfl fun w _ => by ring

/-! ## The leading cycle -/

/-- The leading cycle of `lem:lowest` on the two first diagonals: `B` has least period `L`, is
odd about `n`, carries the first diagonal of `Y` on the private and small positions, and the
first diagonal of `X` lies on `L ℤ`. -/
structure Profile (N m n : ℕ) (X Y : ℕ → ℕ → HField) (L : ℕ) (B : ZMod L → HField) : Prop where
  least : ∀ p, Periodic B p → p = 0
  odd : ∀ r, B ((n : ZMod L) - r) = -B r
  dvd_m : L ∣ m
  three : 3 * L ≤ m
  grid : ∀ u v, u ≤ N → v ≤ N → u + v = m → X u v ≠ 0 → L ∣ u ∧ L ∣ v
  value : ∀ j, 0 < j → j < n → (¬L ∣ n - j ∨ j < L) → diagList Y n j = B (j : ZMod L)
  blank : ∀ j : ℕ, 1 ≤ j → j ≤ N - n → B (-(j : ZMod L)) = 0

/-- **The leading cycle** of the two-box lists, after any common change of variable, when
`m < n`: the data of `LeadingData` give a `Profile` at the least period `l`, with
`q₀ ∣ l ∣ Q` and `q₀ ≤ t < l` (`eq:first-divisors`). -/
theorem two_box_profile {F B : Diagram} {N m n Q t D q₀ : ℕ} {h : Coequal F B N}
    (data : Entry h m n Q t D q₀) (mn : m < n) {p l : ℕ} {V : ℤ → HField}
    (LD : LeadingData h m n p l V) {X' Y' : ℕ → ℕ → HField}
    (c : Changed (ent h.xM) (ent h.turn.xM) X' Y') [NeZero l] :
    Profile N m n X' Y' l (fun r => V r.val) ∧ q₀ ∣ l ∧ l ∣ Q ∧ q₀ ≤ t ∧ t < l := by
  have mN := data.mN
  have nN := data.nN
  obtain ⟨-, dX, dY⟩ := reduced_of_changed h data.vX data.vY c
  set a := intList (diagList (ent h.xM) m) with ha
  set b := intList (diagList (ent h.turn.xM) n) with hb
  obtain ⟨skA, skB, hE⟩ := h.lowest_data mN nN data.vX data.vY
  rw [← ha] at skA hE
  rw [← hb] at skB hE
  have Qm : Q ≤ m := by have := data.double; omega
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have tn : t ≤ n := by
    by_contra c'
    have R := (reduced_of_changed h data.vX data.vY Changed.refl).1
    exact data.activeY (by rw [show n - t = 0 by omega, R.skewY, R.rowY, neg_zero])
  have hcast : ∀ (f : ℕ → HField) (i : ℕ), intList f i = f i := fun f i => by
    rw [intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]
  have aQ : a Q ≠ 0 := by
    rw [ha, hcast, diagList, ite_eq_left Qm]
    exact data.activeX
  have bt : b t ≠ 0 := by
    rw [hb, hcast, diagList, ite_eq_left tn]
    exact data.activeY
  have least : ∀ (f : ℕ → HField) (Q : ℕ), (∀ i < Q, f i = 0) →
      ∀ x : ℤ, intList f x ≠ 0 → (Q : ℤ) ≤ x := by
    intro f Q hf x hx
    unfold intList at hx
    split_ifs at hx with x0
    · have : ¬x.toNat < Q := fun c' => hx (hf _ c')
      omega
    · exact absurd rfl hx
  have aQmin : ∀ x, a x ≠ 0 → (Q : ℤ) ≤ x := by
    refine least _ Q fun i hi => ?_
    unfold diagList
    split_ifs
    exacts [data.minX i hi, rfl]
  have btmin : ∀ x, b x ≠ 0 → (t : ℤ) ≤ x := by
    refine least _ t fun i hi => ?_
    unfold diagList
    split_ifs
    exacts [data.minY i hi, rfl]
  have hp : AddSubgroup.closure (support a) = AddSubgroup.zmultiples (p : ℤ) := by
    rw [ha]; exact LD.gen
  have mem : ∀ x, a x ≠ 0 → (p : ℤ) ∣ x := fun x hx =>
    Int.mem_zmultiples_iff.1 (hp ▸ AddSubgroup.subset_closure hx)
  have p0 : 0 < p := LD.p_pos
  have q00 : 0 < q₀ := by
    refine Nat.pos_of_ne_zero fun c' => ?_
    have : (t : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) := by
      rw [← data.gcdY, ← hb]
      exact AddSubgroup.subset_closure bt
    rw [c', Int.mem_zmultiples_iff, Nat.cast_zero, zero_dvd_iff] at this
    have t0 : t = 0 := by omega
    exact skB.pos t bt |>.ne' (by rw [t0, Nat.cast_zero])
  have gcdY := data.gcdY
  rw [← hb] at gcdY
  obtain ⟨W, l', -, Wp, l0, Wl, lmin, q0l, lp, pq, q0t, tl, pm, room, Wodd, Wne, Weq, -, Wblank,
      -⟩ :=
    lowest_profile skA skB (by exact_mod_cast hE) (by exact_mod_cast mN) (by exact_mod_cast nN)
      (p := (p : ℤ)) (q₀ := (q₀ : ℤ)) (by exact_mod_cast p0) (by exact_mod_cast q00) hp gcdY
      aQ aQmin bt btmin (by exact_mod_cast data.order)
  have pn : p < n := by
    have : (2 : ℤ) * Q + p ≤ m := by exact_mod_cast room
    omega
  -- the profile is determined by the second diagonal
  have VW : V = W := by
    have off : ∀ j : ℕ, 0 < j → j < n → (p ∣ n → ¬p ∣ j) → V j = W j := by
      intro j j0 jn cond
      by_cases c' : p ∣ n
      · have e1 := (LD.grid c').2 j (by exact_mod_cast j0) (by exact_mod_cast jn)
          (fun d => cond c' (by exact_mod_cast d))
        have e2 := (Weq (by exact_mod_cast c')).2.2.1 j (by exact_mod_cast j0)
          (by exact_mod_cast jn) (fun d => cond c' (by exact_mod_cast d))
        rw [← e1, ← e2, hb]
      · have e1 := LD.free c' j (by exact_mod_cast j0) (by exact_mod_cast jn)
        have e2 := Wne (fun d => c' (by exact_mod_cast d)) j (by exact_mod_cast j0)
          (by exact_mod_cast jn)
        rw [← e1, ← e2, hb]
    funext z
    have pz : (0 : ℤ) < p := by exact_mod_cast p0
    have r0 := Int.emod_nonneg z pz.ne'
    have r1 := Int.emod_lt_of_pos z pz
    have red : ∀ G : ℤ → HField, Periodic G p → G z = G (z % p) := by
      intro G hG
      conv_lhs => rw [← Int.emod_add_ediv_mul z p]
      exact hG.int_mul (z / p) _
    rw [red V LD.periodic, red W Wp]
    obtain ⟨j, hj⟩ : ∃ j : ℕ, z % (p : ℤ) = j := ⟨(z % (p : ℤ)).toNat, by omega⟩
    rw [hj]
    have jp : j < p := by omega
    rcases Nat.eq_zero_or_pos j with j0 | j0
    · subst j0
      by_cases c' : p ∣ n
      · rw [Nat.cast_zero, (LD.grid c').1, (Weq (by exact_mod_cast c')).2.1]
      · have := off p p0 pn (fun d => absurd d c')
        have e1 := LD.periodic 0
        have e2 := Wp 0
        rw [zero_add] at e1 e2
        rw [Nat.cast_zero, ← e1, ← e2]
        exact this
    · refine off j j0 (by omega) fun _ d => ?_
      exact absurd (Nat.eq_zero_of_dvd_of_lt d jp) j0.ne'
  subst VW
  obtain rfl : l' = (l : ℤ) := by
    have h1 := lmin _ LD.least_periodic
    have h2 := LD.least _ Wl
    exact Int.dvd_antisymm l0.le (Int.natCast_nonneg l) h1 h2
  have L0 : 0 < l := LD.l_pos
  set C : ZMod l → HField := fun r => V r.val with hC
  have CW : ∀ z : ℤ, C (z : ZMod l) = V z := by
    intro z
    have e : z = ((z : ZMod l).val : ℤ) + (z / l) * l := by
      rw [ZMod.val_intCast, Int.emod_add_ediv_mul]
    conv_rhs => rw [e]
    exact (Wl.int_mul (z / l) _).symm
  have CWn : ∀ j : ℕ, C (j : ZMod l) = V j := fun j => by simpa using CW j
  have Lm : l ∣ m := by exact_mod_cast lp.trans pm
  have LQ : l ∣ Q := by exact_mod_cast lp.trans pq
  have pmN : p ∣ m := by exact_mod_cast pm
  refine ⟨⟨?_, ?_, Lm, ?_, ?_, ?_, ?_⟩, by exact_mod_cast q0l, LQ,
    by exact_mod_cast q0t, by exact_mod_cast tl⟩
  · intro d hd
    have per : Periodic V (d.val : ℤ) := fun z => by
      have := hd (z : ZMod l)
      rw [← CW, ← CW, ← this]
      push_cast
      rw [ZMod.natCast_zmod_val]
    have dv := Int.natCast_dvd_natCast.1 (lmin _ per)
    exact (ZMod.val_eq_zero d).1 (Nat.eq_zero_of_dvd_of_lt dv (ZMod.val_lt d))
  · intro r
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective r
    have e : (n : ZMod l) - z = (((n : ℤ) - z : ℤ) : ZMod l) := by push_cast; rfl
    rw [e, CW, CW, Wodd]
  · have : l ≤ Q := Nat.le_of_dvd Q0 LQ
    have pL : l ≤ p := Nat.le_of_dvd p0 (by exact_mod_cast lp)
    have : (2 : ℤ) * Q + p ≤ m := by exact_mod_cast room
    omega
  · intro u v hu hv uv ne
    rw [dX u v hu hv uv] at ne
    have au : a u ≠ 0 := by
      rw [ha, hcast, diagList, ite_eq_left (by omega : u ≤ m), show m - u = v by omega]
      exact ne
    have pu : p ∣ u := by exact_mod_cast mem _ au
    have Lp : l ∣ p := by exact_mod_cast lp
    refine ⟨Lp.trans pu, Lp.trans ?_⟩
    rw [show v = m - u by omega]
    exact Nat.dvd_sub pmN pu
  · intro j j0 jn cond
    have e : diagList Y' n j = b j := by
      rw [hb, hcast, diagList, diagList, ite_eq_left jn.le, ite_eq_left jn.le,
        dY j (n - j) (by omega) (by omega) (by omega)]
    rw [e, CWn]
    by_cases pn : (p : ℤ) ∣ n
    · obtain ⟨-, -, val, -⟩ := Weq pn
      refine val j (by exact_mod_cast j0) (by exact_mod_cast jn) fun c' => ?_
      have pj : p ∣ j := by exact_mod_cast c'
      have Lp : l ∣ p := by exact_mod_cast lp
      have Lj := Lp.trans pj
      have Ln : l ∣ n := Lp.trans (by exact_mod_cast pn)
      rcases cond with c1 | c1
      · exact c1 (Nat.dvd_sub Ln Lj)
      · exact absurd (Nat.eq_zero_of_dvd_of_lt Lj c1) j0.ne'
    · exact Wne pn j (by exact_mod_cast j0) (by exact_mod_cast jn)
  · intro j j1 je
    have z : V ((n : ℤ) + j) = 0 := by
      by_contra ne
      have := Wblank j (by exact_mod_cast j1) (by
        rwa [max_eq_right (by exact_mod_cast mn.le : (m : ℤ) ≤ n)])
      rw [max_eq_right (by exact_mod_cast mn.le : (m : ℤ) ≤ n)] at this
      omega
    have e : (-(j : ZMod l)) = ((-(j : ℤ) : ℤ) : ZMod l) := by push_cast; rfl
    rw [e, CW]
    have := Wodd (-(j : ℤ))
    rw [sub_neg_eq_add, z] at this
    exact neg_eq_zero.1 this.symm

/-! ## The first grade off the grid -/

/-- **`eq:small-triple`.**  Let `1 ≤ r ≤ n - m` and let every carrier entry of total below `m + r`
lie on `L ℤ`.  Then the lists `x_i = x_i^r` and the leading cycle are the data `RegularLifts`
with `ρ = n mod L` and `δ = n - m - r`. -/
theorem regularLifts_of_grid {L : ℕ} [NeZero L] {C : ZMod L → HField} (R : Reduced N m n X Y)
    (P : Profile N m n X Y L C) (mn : m < n) (nN : n ≤ N) {r : ℕ} (r1 : 1 ≤ r)
    (rH : r ≤ n - m)
    (grid : ∀ u v, u ≤ N → v ≤ N → u + v < m + r → X u v ≠ 0 → L ∣ u ∧ L ∣ v) :
    RegularLifts L (n % L) (n - m - r) n C (fun i => xw X m n i r) := by
  have L0 := NeZero.pos L
  have three := P.three
  have colX : ∀ u, X u 0 = 0 := fun u => by rw [R.skewX, R.rowX, neg_zero]
  have rl := Nat.mod_lt n L0
  have cρ : ((n % L : ℕ) : ZMod L) = n := ZMod.natCast_mod n L
  set x : ℕ → HField := fun i => xw X m n i r with hx
  have zero : ∀ i, i ≤ n - m - r ∨ n ≤ i → x i = 0 := by
    intro i hi
    simp only [hx, xw]
    split_ifs with c'
    swap
    · rfl
    rcases hi with hi | hi
    · rw [show i + r - (n - m) = 0 by omega, colX]
    · rw [show n - i = 0 by omega, R.rowX]
  have skew : ∀ i, n - m - r < i → i < n → x i + x (n + (n - m - r) - i) = 0 := by
    intro i id il
    simp only [hx, xw]
    rw [ite_eq_left (by omega : i ≤ n ∧ n - m ≤ i + r),
      ite_eq_left (by omega : n + (n - m - r) - i ≤ n ∧ n - m ≤ n + (n - m - r) - i + r),
      show n - (n + (n - m - r) - i) = i + r - (n - m) by omega,
      show n + (n - m - r) - i + r - (n - m) = n - i by omega, R.skewX (n - i), neg_add_cancel]
  have skew_all : ∀ i ≤ n + (n - m - r), x (n + (n - m - r) - i) = -x i := by
    intro i hi
    rcases le_or_gt i (n - m - r) with h1 | h1
    · rw [zero i (Or.inl h1), zero _ (Or.inr (by omega)), neg_zero]
    rcases le_or_gt n i with h2 | h2
    · rw [zero i (Or.inr h2), zero _ (Or.inl (by omega)), neg_zero]
    linear_combination skew i h1 h2
  -- lower grades vanish at the sites used
  have low : ∀ s ≤ n, (s = n % L ∨ (s : ZMod L) ≠ n) → ∀ w < r, xw X m n s w = 0 := by
    intro s sn good w wr
    unfold xw
    split_ifs with c'
    swap
    · rfl
    by_contra ne
    obtain ⟨d1, d2⟩ := grid _ _ (by omega) (by omega) (by omega) ne
    rcases good with e | e
    · have mod : (n - m) % L = n % L := by
        have := Nat.sub_add_cancel mn.le
        conv_rhs => rw [← this]
        obtain ⟨k, hk⟩ := P.dvd_m
        rw [hk, Nat.add_mul_mod_self_left]
      have sH : s ≤ n - m := e ▸ mod ▸ Nat.mod_le _ _
      have : s + w - (n - m) = 0 := by
        refine Nat.eq_zero_of_dvd_of_lt d2 ?_
        omega
      exact ne (by rw [this, colX])
    · refine e ?_
      have := (ZMod.natCast_eq_zero_iff (n - s) L).2 d1
      rw [Nat.cast_sub sn, sub_eq_zero] at this
      exact this.symm
  set b : ℕ → HField := diagList Y n with hb
  have b0 : b 0 = 0 := by rw [hb, diagList, ite_eq_left (Nat.zero_le n), R.rowY]
  have y0 : ∀ j ≤ n, yv Y n j 0 = -b j := by
    intro j jn
    rw [yv, Nat.add_zero, R.skewY, hb, diagList, ite_eq_left jn]
  have val : ∀ s ≤ n, 0 < s → (s = n % L ∨ (s : ZMod L) ≠ n) → b s = C (s : ZMod L) := by
    intro s sn s0 good
    have snn : s < n := by
      refine lt_of_le_of_ne sn fun e => ?_
      rcases good with g | g
      · omega
      · exact g (by rw [e])
    refine P.value s s0 snn ?_
    rcases good with g | g
    · exact Or.inr (by omega)
    · refine Or.inl fun d => g ?_
      have := (ZMod.natCast_eq_zero_iff (n - s) L).2 d
      rw [Nat.cast_sub sn, sub_eq_zero] at this
      exact this.symm
  refine
    { rho_lt := rl
      least := P.least
      odd := fun i => by rw [cρ]; exact P.odd i
      center := cρ.symm
      long := by omega
      zero := zero
      skew := skew
      triple := fun i j k s i1 j1 k1 gi gj gk => ?_ }
  rw [cρ] at gi gj gk
  have gj' : j = n % L ∨ (j : ZMod L) ≠ n := Or.inr gj
  have gk' : k = n % L ∨ (k : ZMod L) ≠ n := Or.inr gk
  have leading : x i * (b j + b k) + x j * (b k + b i) + x k * (b i + b j) = 0 := by
    have H := R.two_box mn.le nN rH i1 j1 k1 s
    rw [sum_eq_single r] at H
    · rw [Nat.sub_self, y0 i i1, y0 j j1, y0 k k1] at H
      simp only [hx]
      linear_combination -H
    · intro w hw ne
      rw [mem_range] at hw
      rw [low i i1 gi w (by omega), low j j1 gj' w (by omega), low k k1 gk' w (by omega),
        zero_mul, zero_mul, zero_mul, add_zero, add_zero]
    · exact fun c' => absurd (mem_range.2 (by omega)) c'
  -- a literal zero cancels, and elsewhere the diagonal is the cycle
  have nn : ¬(n = n % L ∨ ((n : ℕ) : ZMod L) ≠ n) := by
    rintro (e | e)
    · omega
    · exact e rfl
  have pair : ∀ a c : ℕ, a ≤ n → c ≤ n → a + c = n + (n - m - r) →
      (a = n % L ∨ (a : ZMod L) ≠ n) → (c = n % L ∨ (c : ZMod L) ≠ n) →
      x a * (C c + C 0) + x c * (C 0 + C a) = x a * (b c + b 0) + x c * (b 0 + b a) := by
    intro a c an cn ac ga gc
    have a0 : 0 < a := Nat.pos_of_ne_zero fun e => nn (by
      have : c = n := by omega
      rwa [this] at gc)
    have c0 : 0 < c := Nat.pos_of_ne_zero fun e => nn (by
      have : a = n := by omega
      rwa [this] at ga)
    have xc : x c = -x a := by
      rw [show c = n + (n - m - r) - a by omega]
      exact skew_all a (by omega)
    rw [val a an a0 ga, val c cn c0 gc, xc, b0]
    ring
  have x0 : x 0 = 0 := zero 0 (Or.inl (Nat.zero_le _))
  change x i * (C j + C k) + x j * (C k + C i) + x k * (C i + C j) = 0
  by_cases i0 : i = 0
  · subst i0
    simp only [x0, zero_mul, zero_add, Nat.cast_zero] at leading ⊢
    rw [pair j k j1 k1 (by omega) gj' gk']
    exact leading
  by_cases j0 : j = 0
  · subst j0
    simp only [x0, zero_mul, add_zero, Nat.cast_zero] at leading ⊢
    have p := pair k i k1 i1 (by omega) gk' gi
    linear_combination leading + p
  by_cases k0 : k = 0
  · subst k0
    simp only [x0, zero_mul, add_zero, Nat.cast_zero] at leading ⊢
    rw [pair i j i1 j1 (by omega) gi gj']
    exact leading
  rw [← val i i1 (Nat.pos_of_ne_zero i0) gi, ← val j j1 (Nat.pos_of_ne_zero j0) gj',
    ← val k k1 (Nat.pos_of_ne_zero k0) gk']
  exact leading

end SkewExistenceAyb.Boxes
