/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.Larger

/-!
# The reduced period: `subsec:lower-choice` and `subsec:at-projection`

The arithmetic opening of the two subsections, on the normalized matrix, and the reduction of
`EarlyChangeStatement` and `EndpointChangeStatement` (`Cases/Later.lean`) to two statements about
the physical comparison, `EarlyPulseStatement` and `EndpointPulseStatement`, **neither proved
here**, together with the three statements at `P = l`.

* `Pulse`: the first change off `l`, with its pulse of period `q`.
* `exists_pulse`: a change off `l` through total `n` gives a `Pulse`.
* `Pulse.gap`: for a change below `n`, every `g` dividing `p` and both exponents of all nonzero
  entries below `n` divides `q` and `δ`, with `δ + 3 g ≤ q`.
* `gridded_of_no_change`: with no change off `l` through total `n`, the grid at `l` reaches the
  span.

**Differs from the paper's route.**  The branch is decided on the normalized matrix, not on an
arbitrary substitution, and the case of no change off `l` through total `n` is returned to the
statements at `P = l`.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N} {W : ℤ → HField}
  {X Y : ℕ → ℕ → HField}

/-- **The first change off `l`**: at total `m + r ≤ n` above a grid, with the pulse of least
period `q ∣ l, n - m` of the completed component. -/
structure Pulse (h : Coequal F B N) (m n D l : ℕ) (X : ℕ → ℕ → HField) (r q : ℕ) : Prop where
  one_le : 1 ≤ r
  le : r ≤ n - m
  grid : Grid N l (m + r) X
  off : ∃ u v, u + v = m + r ∧ ¬l ∣ u ∧ ¬l ∣ v ∧ X u v ≠ 0
  one_lt : 1 < q
  lt : q < l
  dvd : q ∣ l
  dvd_offset : q ∣ n - m
  gap_lt : n - m - r < q
  lag_lt : D < q
  component : ∃ G : ZMod l → HField, G ≠ 0 ∧ (∀ a, Periodic G a ↔ (q : ZMod l) ∣ a) ∧
    (∀ a : ℕ, a ≤ n - m - r → G a = 0) ∧
    (∀ i : ℕ, 0 < i → i < n → (i : ZMod l) ≠ n → (i : ZMod l) ≠ (n - m - r : ℕ) →
      G i = xw X m n i r)

/-- **The first change.**  A nonzero entry off `l` of total at most `n` gives a `Pulse`. -/
theorem exists_pulse (S : Setting h m n Q t D q₀ p l W) (pre : Prepared h m Q p X Y)
    (change : ∃ i j, i + j ≤ n ∧ X i j ≠ 0 ∧ ¬(l ∣ i ∧ l ∣ j)) :
    ∃ r q, Pulse h m n D l X r q ∧ ∀ i j, i + j < m + r → X i j ≠ 0 → l ∣ i ∧ l ∣ j := by
  classical
  have data := S.entry
  have mn := S.lt
  have nN := data.nN
  have LD := S.leading
  have : NeZero l := ⟨LD.l_pos.ne'⟩
  obtain ⟨R, -, -⟩ := reduced_of_changed h data.vX data.vY pre.1
  obtain ⟨prof, q0l, -, -, tl⟩ := two_box_profile data mn LD pre.1
  have St : Stage N m n t q₀ l l X Y (fun r => W r.val) :=
    ⟨prof, dvd_rfl, q0l, tl, fun c => absurd c (lt_irrefl _)⟩
  -- the least total with an entry off `l`
  have ex : ∃ s, ∃ i j, i + j = s ∧ X i j ≠ 0 ∧ ¬(l ∣ i ∧ l ∣ j) := by
    obtain ⟨i, j, -, ne, off⟩ := change
    exact ⟨_, i, j, rfl, ne, off⟩
  set s := Nat.find ex with hs
  obtain ⟨i, j, ij, ne, off⟩ := Nat.find_spec ex
  have sn : s ≤ n := by
    obtain ⟨i, j, le, ne, off⟩ := change
    exact le_trans (Nat.find_min' ex ⟨i, j, rfl, ne, off⟩) le
  have below : ∀ i j, i + j < s → X i j ≠ 0 → l ∣ i ∧ l ∣ j := by
    intro i j c ne
    by_contra off
    exact Nat.find_min ex c ⟨i, j, rfl, ne, off⟩
  have ms : m < s := by
    by_contra c
    have iN : i ≤ N := by omega
    have jN : j ≤ N := by omega
    exact off (grid_one R prof i j iN jN (by omega) ne)
  obtain ⟨r, hr⟩ : ∃ r, s = m + r := ⟨s - m, by omega⟩
  have r1 : 1 ≤ r := by omega
  have rn : r ≤ n - m := by omega
  have grid : Grid N l (m + r) X := fun u v _ _ c ne => below u v (by omega) ne
  have offoff : ∃ u v, u + v = m + r ∧ ¬l ∣ u ∧ ¬l ∣ v ∧ X u v ≠ 0 := by
    by_contra none
    push Not at none
    have g := clear_grade S pre St r1 (by omega) grid none
    exact off (g i j (by omega) (by omega) (by omega) ne)
  obtain ⟨u, v, uv, hu, hv, xne⟩ := offoff
  obtain ⟨q, q1, qL, qd, qH, δq, Dq, avg, -, G, pG, G0, -, -, val, Gne⟩ :=
    two_box_first_failure S.pair.not_same data mn pre.1 prof r1 rn grid uv hu hv xne
  -- the component of the first failure, with its least period and blank
  have RL := regularLifts_of_grid R prof mn nN r1 rn grid
  obtain ⟨G', val', -, -, fail⟩ := RL.first_failure
  have G'0 : G' ≠ 0 := by
    intro c
    have δ0 : ((n % l : ℕ) : ZMod l) = n := ZMod.natCast_mod n l
    set δ : ℕ := n - m - r with hδ
    have un : u < n := by
      have : v ≠ 0 := fun e => hv (e ▸ dvd_zero l)
      omega
    have v0 : v ≠ 0 := fun e => hv (e ▸ dvd_zero l)
    have u0 : u ≠ 0 := fun e => hu (e ▸ dvd_zero l)
    have a1 : ((δ + v : ℕ) : ZMod l) ≠ (n % l : ℕ) := by
      rw [δ0, show δ + v = n - u by omega, Nat.cast_sub un.le]
      intro e
      exact hu ((ZMod.natCast_eq_zero_iff u l).1 (by linear_combination -e))
    have a2 : ((δ + v : ℕ) : ZMod l) ≠ δ := by
      rw [Nat.cast_add]
      intro e
      exact hv ((ZMod.natCast_eq_zero_iff v l).1 (by linear_combination e))
    have := val' (δ + v) (by omega) (by omega) a1 a2
    rw [c, xw, ite_eq_left (by omega : δ + v ≤ n ∧ n - m ≤ δ + v + r),
      show n - (δ + v) = u by omega, show δ + v + r - (n - m) = v by omega] at this
    exact xne this.symm
  obtain ⟨q', q'1, q'L, q'd, q'ρ, δq', per, blank, avg'⟩ := fail G'0
  -- the two periods bound the same lag
  have q'H : q' ∣ n - m := by
    have h1 : q' ∣ n % l := by
      have := map_dvd (ZMod.castHom q'd (ZMod q')) q'ρ
      rwa [map_natCast, map_natCast, ZMod.natCast_self, zero_dvd_iff,
        ZMod.natCast_eq_zero_iff] at this
    exact Nat.dvd_sub ((Nat.dvd_mod_iff q'd).1 h1) (q'd.trans prof.dvd_m)
  have pG' : Periodic G' (q' : ZMod l) := (per _).2 dvd_rfl
  have Dq' : D < q' := by
    obtain ⟨a, aq, Ga⟩ : ∃ a < q', G' (a : ZMod l) ≠ 0 := by
      by_contra none
      push Not at none
      refine G'0 (funext fun y => ?_)
      have e : y = (y.val % q' : ℕ) + (y.val / q' : ℕ) * (q' : ZMod l) := by
        rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]
      rw [e, pG'.nat_mul (y.val / q'), none _ (Nat.mod_lt _ (by omega))]
      rfl
    have aδ : n - m - r < a := by
      by_contra c
      exact Ga (blank a (by omega))
    have Gρ : G' ((n % l : ℕ) : ZMod l) = 0 := by
      have p' : Periodic G' ((n % l : ℕ) : ZMod l) := (per _).2 q'ρ
      have := p' 0
      rw [zero_add] at this
      rw [this, ← Nat.cast_zero]
      exact blank 0 (Nat.zero_le _)
    have a1 : (a : ZMod l) ≠ (n % l : ℕ) := fun e => Ga (e ▸ Gρ)
    have a2 : (a : ZMod l) ≠ (n - m - r : ℕ) := fun e => Ga (e ▸ blank _ le_rfl)
    have an : a < n := by
      have := RL.long
      omega
    have xa := val' a (by omega) an a1 a2
    have xa0 : xw X m n a r ≠ 0 := xa ▸ Ga
    rw [xw, ite_eq_left (by omega : a ≤ n ∧ n - m ≤ a + r), R.skewX] at xa0
    have : D ≤ a + r - (n - m) := by
      by_contra c
      exact xa0 (by rw [rows_of_changed S.pair.not_same data pre.1 _ (by omega), neg_zero])
    omega
  refine ⟨r, q', ⟨r1, rn, grid, ⟨u, v, uv, hu, hv, xne⟩, q'1, q'L, q'd, q'H, δq', Dq',
    G', G'0, per, blank, fun i i0 il a1 a2 => ?_⟩, fun i j c ne => below i j (by omega) ne⟩
  exact val' i i0 il (by rwa [ZMod.natCast_mod]) a2

/-- **The gap below the pulse** (`subsec:lower-choice`, the displayed divisibilities).  For a change
below `n`, let `g` divide `p` and both exponents of every nonzero entry of total below `n`.  Then
`g ∣ q`, `g ∣ δ` and `δ + 3 g ≤ q`. -/
theorem Pulse.gap (S : Setting h m n Q t D q₀ p l W) (pre : Prepared h m Q p X Y) {r q : ℕ}
    (P : Pulse h m n D l X r q) (rn : r < n - m) (qD : q₀ ≤ D) {g : ℕ} (gp : g ∣ p)
    (low : ∀ i j, i + j < n → X i j ≠ 0 → g ∣ i ∧ g ∣ j) :
    g ∣ q ∧ g ∣ n - m - r ∧ n - m - r + 3 * g ≤ q := by
  classical
  have data := S.entry
  have mn := S.lt
  have nN := data.nN
  have LD := S.leading
  have : NeZero l := ⟨LD.l_pos.ne'⟩
  obtain ⟨R, -, -⟩ := reduced_of_changed h data.vX data.vY pre.1
  obtain ⟨prof, q0l, -, -, tl⟩ := two_box_profile data mn LD pre.1
  have St : Stage N m n t q₀ l l X Y (fun r => W r.val) :=
    ⟨prof, dvd_rfl, q0l, tl, fun c => absurd c (lt_irrefl _)⟩
  obtain ⟨u, v, uv, hu, hv, xne⟩ := P.off
  have RL := regularLifts_of_grid R prof mn nN P.one_le P.le P.grid
  obtain ⟨G, val, odd, full, fail⟩ := RL.first_failure
  set δ : ℕ := n - m - r with hδ
  have δ0 : 0 < δ := by omega
  have cρ : ((n % l : ℕ) : ZMod l) = n := ZMod.natCast_mod n l
  have G0 : G ≠ 0 := by
    intro c
    have un : u < n := by
      have : v ≠ 0 := fun e => hv (e ▸ dvd_zero l)
      omega
    have v0 : v ≠ 0 := fun e => hv (e ▸ dvd_zero l)
    have u0 : u ≠ 0 := fun e => hu (e ▸ dvd_zero l)
    have a1 : ((δ + v : ℕ) : ZMod l) ≠ (n % l : ℕ) := by
      rw [cρ, show δ + v = n - u by omega, Nat.cast_sub un.le]
      intro e
      exact hu ((ZMod.natCast_eq_zero_iff u l).1 (by linear_combination -e))
    have a2 : ((δ + v : ℕ) : ZMod l) ≠ δ := by
      rw [Nat.cast_add]
      intro e
      exact hv ((ZMod.natCast_eq_zero_iff v l).1 (by linear_combination e))
    have := val (δ + v) (by omega) (by omega) a1 a2
    rw [c, xw, ite_eq_left (by omega : δ + v ≤ n ∧ n - m ≤ δ + v + r),
      show n - (δ + v) = u by omega, show δ + v + r - (n - m) = v by omega] at this
    exact xne this.symm
  obtain ⟨q', q'1, q'L, q'd, q'ρ, δq', per, blank, avg⟩ := fail G0
  have : NeZero q' := ⟨by omega⟩
  -- the period of this component is `q`
  have qq : q' = q := by
    obtain ⟨H, -, Hper, Hblank, Hval⟩ := P.component
    -- both components vanish at `n`
    have zn : ∀ (d : ℕ) (K : ZMod l → HField), d ∣ n → Periodic K (d : ZMod l) → K 0 = 0 →
        K (n : ZMod l) = 0 := by
      intro d K ⟨k, hk⟩ per0 K0
      have := per0.nat_mul k 0
      rw [zero_add, K0] at this
      rwa [hk, Nat.cast_mul, mul_comm]
    have qnH : q ∣ n := by
      have := dvd_add (P.dvd.trans prof.dvd_m) P.dvd_offset
      rwa [Nat.add_sub_cancel' mn.le] at this
    have qnG : q' ∣ n := by
      have h1 : q' ∣ n % l := by
        have := map_dvd (ZMod.castHom q'd (ZMod q')) q'ρ
        rwa [map_natCast, map_natCast, ZMod.natCast_self, zero_dvd_iff,
          ZMod.natCast_eq_zero_iff] at this
      exact (Nat.dvd_mod_iff q'd).1 h1
    have G00 : G 0 = 0 := by simpa using blank 0 (Nat.zero_le _)
    have H00 : H 0 = 0 := by simpa using Hblank 0 (Nat.zero_le _)
    have Gn : G (n : ZMod l) = 0 := zn q' G qnG ((per _).2 dvd_rfl) G00
    have Hn : H (n : ZMod l) = 0 := zn q H qnH ((Hper _).2 dvd_rfl) H00
    have same : G = H := by
      funext y
      have pos := NeZero.pos l
      by_cases y1 : y = (n : ZMod l)
      · rw [y1, Gn, Hn]
      by_cases y2 : y = (δ : ZMod l)
      · rw [y2, blank δ le_rfl, Hblank δ le_rfl]
      · -- a regular residue
        have j0 := RegularLifts.rep_pos (y - (δ : ZMod l))
        have j1 := RegularLifts.rep_le (y - (δ : ZMod l))
        have long := RL.long
        have c : ((δ + RegularLifts.rep (y - (δ : ZMod l)) : ℕ) : ZMod l) = y := by
          rw [Nat.cast_add, RegularLifts.rep_cast]; ring
        have a := val (δ + RegularLifts.rep (y - (δ : ZMod l))) (by omega) (by omega)
          (by rw [c, cρ]; exact y1) (by rw [c]; exact y2)
        have b := Hval (δ + RegularLifts.rep (y - (δ : ZMod l))) (by omega) (by omega)
          (by rw [c]; exact y1) (by rw [c]; exact y2)
        rw [c] at a b
        rw [a, b]
    refine Nat.dvd_antisymm ?_ ?_
    · have := (per (q : ZMod l)).1 (same ▸ (Hper _).2 dvd_rfl)
      have := map_dvd (ZMod.castHom q'd (ZMod q')) this
      rwa [map_natCast, map_natCast, ZMod.natCast_self, zero_dvd_iff,
        ZMod.natCast_eq_zero_iff] at this
    · have := (Hper (q' : ZMod l)).1 (same ▸ (per _).2 dvd_rfl)
      have := map_dvd (ZMod.castHom P.dvd (ZMod q)) this
      rwa [map_natCast, map_natCast, ZMod.natCast_self, zero_dvd_iff,
        ZMod.natCast_eq_zero_iff] at this
  subst qq
  have pG : Periodic G (q' : ZMod l) := (per _).2 dvd_rfl
  have qn : q' ∣ n := by
    have := dvd_add (q'd.trans prof.dvd_m) P.dvd_offset
    rwa [Nat.add_sub_cancel' mn.le] at this
  -- `g` divides `q`: two lifts of one active residue are genuine entries below `n`
  have entry : ∀ i : ℕ, δ < i → i < n → (i : ZMod l) ≠ n → (i : ZMod l) ≠ δ →
      G i ≠ 0 → g ∣ n - i ∧ g ∣ i - δ := by
    intro i iδ il a1 a2 ne
    have e := val i (by omega) il (by rwa [cρ]) a2
    rw [xw, ite_eq_left (by omega : i ≤ n ∧ n - m ≤ i + r),
      show i + r - (n - m) = i - δ by omega] at e
    exact low _ _ (by omega) (e ▸ ne)
  have Gρ : G (n : ZMod l) = 0 := by
    have p' : Periodic G ((n % l : ℕ) : ZMod l) := (per _).2 q'ρ
    have := p' 0
    rw [zero_add, cρ] at this
    rw [this, ← Nat.cast_zero]
    exact blank 0 (Nat.zero_le _)
  have active : ∀ y : ZMod l, G y ≠ 0 → y ≠ (n : ZMod l) ∧ y ≠ (δ : ZMod l) := fun y ne =>
    ⟨fun e => ne (e ▸ Gρ), fun e => ne (e ▸ blank δ le_rfl)⟩
  have long := RL.long
  have lift : ∀ y : ZMod l, G y ≠ 0 → ∃ i : ℕ, δ < i ∧ i + q' < n ∧ (i : ZMod l) = y ∧
      g ∣ n - i ∧ g ∣ i - δ ∧ g ∣ n - (i + q') ∧ g ∣ i + q' - δ := by
    intro y ne
    have j0 := RegularLifts.rep_pos (y - (δ : ZMod l))
    have j1 := RegularLifts.rep_le (y - (δ : ZMod l))
    set i := δ + RegularLifts.rep (y - (δ : ZMod l)) with hi
    have c : (i : ZMod l) = y := by rw [hi, Nat.cast_add, RegularLifts.rep_cast]; ring
    have iq : i + q' < n := by omega
    have c' : G ((i + q' : ℕ) : ZMod l) = G y := by rw [Nat.cast_add, pG, c]
    have a := active y ne
    have b := active _ (c' ▸ ne : G ((i + q' : ℕ) : ZMod l) ≠ 0)
    have e1 := entry i (by omega) (by omega) (c ▸ a.1) (c ▸ a.2) (c.symm ▸ ne)
    have e2 := entry (i + q') (by omega) iq b.1 b.2 (c' ▸ ne)
    exact ⟨i, by omega, iq, c, e1.1, e1.2, e2.1, e2.2⟩
  obtain ⟨y0, hy0⟩ := Function.ne_iff.1 G0
  have gq : g ∣ q' := by
    obtain ⟨i, iδ, iq, -, -, a, -, b⟩ := lift y0 hy0
    have := Nat.dvd_sub b a
    rwa [show i + q' - δ - (i - δ) = q' by omega] at this
  have gn : g ∣ n := by
    have := dvd_add (gp.trans LD.p_dvd) (gq.trans P.dvd_offset)
    rwa [Nat.add_sub_cancel' mn.le] at this
  have gδ : g ∣ δ := by
    obtain ⟨i, iδ, iq, -, a, b, -, -⟩ := lift y0 hy0
    have := Nat.dvd_sub gn (dvd_add a b)
    rwa [show n - (n - i + (i - δ)) = δ by omega] at this
  -- the support gcd of the component on its period
  set a0 : ℕ := Nat.gcd q' (((range q').filter fun x : ℕ => G x ≠ 0).gcd id) with ha0
  have a0q : a0 ∣ q' := Nat.gcd_dvd_left _ _
  have redG : ∀ x : ℕ, G ((x % q' : ℕ) : ZMod l) = G x := by
    intro x
    have e : (x : ZMod l) = ((x % q' : ℕ) : ZMod l) + ((x / q' : ℕ) : ZMod l) * q' := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div']
    rw [e]
    exact (pG.nat_mul _ _).symm
  have a0x : ∀ x : ℕ, G x ≠ 0 → a0 ∣ x := by
    intro x ne
    have m1 : x % q' ∈ (range q').filter fun x : ℕ => G x ≠ 0 := by
      rw [mem_filter, mem_range, redG]
      exact ⟨Nat.mod_lt _ (by omega), ne⟩
    have d1 : a0 ∣ x % q' := (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd m1)
    exact (Nat.dvd_mod_iff a0q).1 d1
  have a0max : ∀ d : ℕ, d ∣ q' → (∀ x : ℕ, G x ≠ 0 → d ∣ x) → d ∣ a0 := by
    intro d dq dx
    exact Nat.dvd_gcd dq (Finset.dvd_gcd fun x hx => dx x (mem_filter.1 hx).2)
  -- the lift average is nonzero
  have van : ¬∀ y : ZMod l, ¬(q' : ZMod l) ∣ y → W y.val = 0 := fun c => by
    have := lt_small S pre St q'd P.dvd_offset P.lag_lt c
    omega
  push Not at van
  have av : liftSum q' (fun r : ZMod l => W r.val) ≠ 0 := by
    intro e
    obtain ⟨y, hy, Cy⟩ := van
    have z : ∑ j ∈ range (l / q'), W (y - j * q').val = 0 := by
      have r' : ∑ j ∈ range (l / q'), W (y - j * q').val
          = liftSum q' (fun r : ZMod l => W r.val)
            (y - ((l / q' - 1 : ℕ) : ZMod l) * q') := by
        rw [← sum_range_reflect]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have e' : y - ((l / q' - 1 - j : ℕ) : ZMod l) * q'
            = y - ((l / q' - 1 : ℕ) : ZMod l) * q' + j * q' := by
          rw [Nat.cast_sub (show j ≤ l / q' - 1 by omega)]
          ring
        rw [e']
      rw [r', e]
      rfl
    rw [← avg y hy] at z
    refine Cy ((mul_eq_zero.1 z).resolve_left (Nat.cast_ne_zero.2 ?_))
    have := Nat.div_pos q'L.le (by omega : 0 < q')
    omega
  obtain ⟨P', _, _, _, _, _, _, bounds⟩ :=
    next_period q'd (fun r : ZMod l => W r.val) G ((n % l : ℕ) : ZMod l) δ δ0 δq' q'ρ RL.odd odd
      G0 per blank full av
  obtain ⟨-, -, b3⟩ := bounds a0 a0q a0x a0max
  have gx : ∀ x : ℕ, G x ≠ 0 → g ∣ x := by
    intro x ne
    obtain ⟨i, iδ, iq, c, -, b, -, -⟩ := lift x ne
    have gi : g ∣ i := by
      have := dvd_add b gδ
      rwa [Nat.sub_add_cancel iδ.le] at this
    have gl : g ∣ l := gq.trans q'd
    rw [ZMod.natCast_eq_natCast_iff] at c
    exact (Nat.ModEq.dvd_iff c gl).1 gi
  have a0pos : 0 < a0 := Nat.pos_of_dvd_of_pos a0q (by omega)
  have ga : g ≤ a0 := Nat.le_of_dvd a0pos (a0max g gq gx)
  exact ⟨gq, gδ, by omega⟩

/-! ## No change through total `n` -/

/-- **With no change off `l` through total `n`** the grid at `l` reaches the span. -/
theorem gridded_of_no_change (S : Setting h m n Q t D q₀ p l W) (pre : Prepared h m Q p X Y)
    (qD : q₀ ≤ D) (none : ¬∃ i j, i + j ≤ n ∧ X i j ≠ 0 ∧ ¬(l ∣ i ∧ l ∣ j)) :
    ∃ φ : PowerSeries HField, Gridded h m n l D q₀ l φ := by
  have data := S.entry
  have mn := S.lt
  have LD := S.leading
  have : NeZero l := ⟨LD.l_pos.ne'⟩
  obtain ⟨prof, q0l, -, -, tl⟩ := two_box_profile data mn LD pre.1
  have St : Stage N m n t q₀ l l X Y (fun r => W r.val) :=
    ⟨prof, dvd_rfl, q0l, tl, fun c => absurd c (lt_irrefl _)⟩
  have grid : Grid N l (n + 1) X := by
    intro i j _ _ c ne
    by_contra off
    exact none ⟨i, j, by omega, ne, off⟩
  rcases advance_grid S S.le pre St grid with c | g
  · omega
  exact gridded_of S pre St g

/-! ## The two physical statements -/

/-- The case of a reduced grid on the normalized matrix, with its first change off `l` at total
`m + r`, in the branch `C` on `r`. -/
def PulseCase (C : (m n r : ℕ) → Prop) : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      n < N → m < n → q₀ ≤ D → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W →
      ∀ (P : ℕ) (φ : PowerSeries HField), Gridded h m n l D q₀ P φ → P < l →
        CentredProfile h n P → 2 * (N - n) + 3 ≤ P →
      ∀ (X Y : ℕ → ℕ → HField), Prepared h m Q p X Y →
      ∀ r q, Pulse h m n D l X r q →
        (∀ i j, i + j < m + r → X i j ≠ 0 → l ∣ i ∧ l ∣ j) → C m n r →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- `subsec:lower-choice`, after the divisibilities: the first change is below `n`.  Not proved
here. -/
def EarlyPulseStatement : Prop := PulseCase fun m n r => r < n - m

/-- `subsec:at-projection`: the first change is at total `n`.  Not proved here. -/
def EndpointPulseStatement : Prop := PulseCase fun m n r => r = n - m

/-- A reduced grid from the two physical statements and the three ranges at `P = l`. -/
theorem reduced_of (early : EarlyPulseStatement) (endpoint : EndpointPulseStatement)
    (ha : AlignedGridStatement) (ho : OverhangGridStatement) (hs : ShortHistoryGridStatement)
    (C : Prop → Prop) : ReducedCase C := by
  intro N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD P φ G Pl prof wide _
  have S : Setting h m n Q t D q₀ p l W := ⟨FM, EB, pair, lose, data, mn, nN.le, LD⟩
  obtain ⟨X, Y, pre⟩ := exists_prepared S
  by_cases change : ∃ i j, i + j ≤ n ∧ X i j ≠ 0 ∧ ¬(l ∣ i ∧ l ∣ j)
  · obtain ⟨r, q, pulse, below⟩ := exists_pulse S pre change
    rcases pulse.le.lt_or_eq with c | c
    · exact early N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD P φ G Pl prof
        wide X Y pre r q pulse below c
    · exact endpoint N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD P φ G Pl prof
        wide X Y pre r q pulse below c
  obtain ⟨ψ, G'⟩ := gridded_of_no_change S pre qD change
  have run : ∀ C : (N m n p l P : ℕ) → Prop, GridCase C → C N m n p l l →
      ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B) := fun C k c =>
    k N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD (LD.remainder_lt mn nN.le)
      l ψ G' c
  rcases le_or_gt p (n - m) with c | c
  · exact run _ ha ⟨rfl, c⟩
  rcases le_or_gt p (N - m) with c' | c'
  · exact run _ ho ⟨rfl, c, c'⟩
  · exact run _ hs ⟨rfl, c'⟩

/-- **`EarlyChangeStatement` and `EndpointChangeStatement`** from the two physical statements and
the three ranges at `P = l`. -/
theorem early_endpoint_of (early : EarlyPulseStatement) (endpoint : EndpointPulseStatement)
    (ha : AlignedGridStatement) (ho : OverhangGridStatement) (hs : ShortHistoryGridStatement) :
    EarlyChangeStatement ∧ EndpointChangeStatement :=
  ⟨reduced_of early endpoint ha ho hs _, reduced_of early endpoint ha ho hs _⟩

end SkewExistenceAyb.Boxes
