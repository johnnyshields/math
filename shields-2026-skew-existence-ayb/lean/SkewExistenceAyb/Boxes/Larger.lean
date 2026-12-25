/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.Centre
import SkewExistenceAyb.Layers.PositiveExcess
import SkewExistenceAyb.Layers.Separation

/-!
# The larger box, and `prop:two-boxes`

`LargerBoxStatement`, the end of `sec:departures` (`subsec:extra-strip`): from a grid through total
`n` the grid advances to the span, or `D_X < q₀`.  At a total `n + u` an off-grid entry gives the
data of `lem:positive-excess`, whose completion has a period `k ∣ q₀` with a nonzero row below `k`;
without one, `clear_grade` advances the grid.  With `gridStep` and `centre` this gives
`twoBoxes : TwoBoxesStatement`, **`prop:two-boxes`**.

**Differs from the paper's route.**  The first failure above total `n` gives `k ∣ q₀` directly from
the support of the known list.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers

/-- The actual positive-excess strip at the first total above the old grid. -/
theorem actualStrip_stop {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (S : StopSetting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) {σ : ℕ} (σ0 : 1 ≤ σ) (σe : σ ≤ N - n)
    (grid : Grid N L (n + σ) X) :
    ∃ T : Strip HField L, T.A = n ∧ T.w = (N - n : ℕ) ∧ T.σ = σ ∧
      T.C = (fun i : ℤ => if 0 < i ∧ i < n then diagList Y n i.toNat else 0) ∧
      T.x = (fun i : ℤ => if -(σ : ℤ) < i ∧ i < n then
        X ((n : ℤ) - i).toNat (i + σ).toNat else 0) ∧ T.B = C := by
  have data := S.entry
  have mn := S.lt
  have nN := data.nN
  have basis := basis_of_stop S pre.1 St
  have eL := basis.strip
  have R := basis.red
  have P := basis.prof
  have L0 := NeZero.pos L
  have colX : ∀ u, X u 0 = 0 := fun u => by rw [R.skewX, R.rowX, neg_zero]
  set Cl : ℤ → HField := fun i => if 0 < i ∧ i < n then diagList Y n i.toNat else 0 with hCl
  set x : ℤ → HField := fun i =>
    if -(σ : ℤ) < i ∧ i < n then X ((n : ℤ) - i).toNat (i + σ).toNat else 0 with hx
  have Cdiag : ∀ j : ℕ, j ≤ n → Cl j = diagList Y n j := by
    intro j jn
    by_cases c : 0 < j ∧ j < n
    · rw [hCl]
      dsimp only
      rw [ite_eq_left (by omega : (0 : ℤ) < j ∧ (j : ℤ) < n), Int.toNat_natCast]
    · rw [hCl]
      dsimp only
      rw [ite_eq_right (by omega : ¬((0 : ℤ) < j ∧ (j : ℤ) < n)), diagList, ite_eq_left jn]
      rcases (show j = 0 ∨ j = n by omega) with e | e
      · rw [e, R.rowY]
      · rw [e, Nat.sub_self, R.skewY, R.rowY, neg_zero]
  have strip : ∃ T : Strip HField L, T.A = n ∧ T.w = (N - n : ℕ) ∧ T.σ = σ ∧ T.C = Cl ∧
      T.x = x ∧ T.B = C := by
    refine ⟨
      { A := n
        w := (N - n : ℕ)
        σ := σ
        C := Cl
        x := x
        B := C
        hA := ?_
        hσ := by omega
        hσw := by omega
        hw := by omega
        C_skew := fun i => ?_
        C_zero := fun i hi => ite_eq_right (by omega)
        x_skew := fun i => ?_
        x_zero := fun i hi => ite_eq_right (by omega)
        B_per := P.least
        B_odd := fun r => by rw [Int.cast_natCast]; exact P.odd r
        B_blank := fun i i1 i2 => ?_
        C_eq := fun i i0 il off => ?_
        tested := fun i j k i1 i2 j1 j2 k1 k2 s nj nk ni => ?_ },
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have := P.three
      omega
    · simp only [hCl]
      by_cases c : 0 < i ∧ i < n
      · rw [ite_eq_left (by omega : (0 : ℤ) < n - i ∧ (n : ℤ) - i < n), ite_eq_left c,
          diagList, diagList, ite_eq_left (by omega : ((n : ℤ) - i).toNat ≤ n),
          ite_eq_left (by omega : i.toNat ≤ n), R.skewY,
          show n - ((n : ℤ) - i).toNat = i.toNat by omega,
          show ((n : ℤ) - i).toNat = n - i.toNat by omega]
      · rw [ite_eq_right (by omega : ¬((0 : ℤ) < n - i ∧ (n : ℤ) - i < n)), ite_eq_right c,
          neg_zero]
    · simp only [hx]
      by_cases c : -(σ : ℤ) < i ∧ i < n
      · rw [ite_eq_left (by omega : -(σ : ℤ) < n - σ - i ∧ (n : ℤ) - σ - i < n), ite_eq_left c,
          R.skewX, show ((n : ℤ) - σ - i + σ).toNat = ((n : ℤ) - i).toNat by omega,
          show ((n : ℤ) - (n - σ - i)).toNat = (i + σ).toNat by omega]
      · rw [ite_eq_right (by omega : ¬(-(σ : ℤ) < n - σ - i ∧ (n : ℤ) - σ - i < n)),
          ite_eq_right c, neg_zero]
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, i = -(j : ℤ) := ⟨(-i).toNat, by omega⟩
      rw [hj, Int.cast_neg, Int.cast_natCast]
      exact P.blank j (by omega) (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat, by omega⟩
      have j0 : 0 < j := by omega
      have jn : j < n := by omega
      rw [Cdiag j jn.le, Int.cast_natCast]
      by_cases c : L ∣ n - j
      swap
      · exact P.value j j0 jn (Or.inl c)
      have Lj : ¬L ∣ j := fun d => off ⟨Int.natCast_dvd_natCast.2 d, by
        rw [← Nat.cast_sub jn.le]
        exact Int.natCast_dvd_natCast.2 c⟩
      have rho : ¬L ∣ n := fun d => Lj (by
        have := Nat.dvd_sub d c
        rwa [Nat.sub_sub_self jn.le] at this)
      have := diag_site basis (I := n - j) (by omega) (by omega) c rho
      rwa [Nat.sub_sub_self jn.le] at this
    · obtain ⟨ai, hai⟩ : ∃ z : ℕ, (z : ℤ) = n - i := ⟨((n : ℤ) - i).toNat, by omega⟩
      obtain ⟨bj, hbj⟩ : ∃ z : ℕ, (z : ℤ) = n - j := ⟨((n : ℤ) - j).toNat, by omega⟩
      obtain ⟨ck, hck⟩ : ∃ z : ℕ, (z : ℤ) = n - k := ⟨((n : ℤ) - k).toNat, by omega⟩
      set r : ℕ := n - m + σ with hr
      have H := two_box_ext R (r := r) (a := ai) (b := bj) (c := ck) (by omega) (by omega)
        (by omega) (by omega)
      have priv : ∀ (z : ℤ) (e : ℕ), (e : ℤ) = n - z → (z : ZMod L) ≠ n → ¬L ∣ e := by
        intro z e he nz d
        have := congrArg (fun y : ℤ => (y : ZMod L)) he
        simp only [Int.cast_natCast, Int.cast_sub, (ZMod.natCast_eq_zero_iff e L).2 d] at this
        exact nz (sub_eq_zero.1 this.symm).symm
      have low : ∀ e, e ≤ N → ¬L ∣ e → ∀ w < r, xx X m e w = 0 := by
        intro e eN Le w wr
        unfold xx
        split_ifs with c
        swap
        · rfl
        by_contra nz
        exact Le (grid _ _ eN (by omega) (by omega) nz).1
      -- the site `i`, also at the residue of `ρ`
      have lowi : ∀ w < r, xx X m ai w = 0 := by
        intro w wr
        by_cases ci : (i : ZMod L) = n
        swap
        · exact low ai (by omega) (priv i ai hai (by exact_mod_cast ci)) w wr
        unfold xx
        split_ifs with c
        swap
        · rfl
        by_contra nz
        have small := ni (by exact_mod_cast ci)
        have d := (grid _ _ (by omega) (by omega) (by omega) nz).2
        have : m + w - ai = 0 := Nat.eq_zero_of_dvd_of_lt d (by omega)
        exact nz (by rw [this, colX])
      have top : ∀ (z : ℤ) (e : ℕ), (e : ℤ) = n - z → -((N - n : ℕ) : ℤ) ≤ z → z ≤ n →
          xx X m e r = x z := by
        intro z e he z1 z2
        unfold xx
        simp only [hx]
        by_cases c : -(σ : ℤ) < z ∧ z < n
        · rw [ite_eq_left (by omega : e ≤ m + r), ite_eq_left c,
            show ((n : ℤ) - z).toNat = e by omega, show (z + σ).toNat = m + r - e by omega]
        · rw [ite_eq_right c]
          split_ifs with d
          · rcases (show e = 0 ∨ m + r - e = 0 by omega) with f | f
            · rw [f, R.rowX]
            · rw [f, colX]
          · rfl
      have val : ∀ (z : ℤ) (e : ℕ), (e : ℤ) = n - z → z ≤ n → yy Y n e 0 = -Cl z := by
        intro z e he z2
        unfold yy
        by_cases c : e ≤ n + 0
        · rw [ite_eq_left c]
          obtain ⟨s, rfl⟩ : ∃ s : ℕ, z = s := ⟨z.toNat, by omega⟩
          rw [Cdiag s (by omega), diagList, ite_eq_left (by omega : s ≤ n), R.skewY,
            show n + 0 - e = s by omega, show e = n - s by omega]
        · rw [ite_eq_right c]
          simp only [hCl]
          rw [ite_eq_right (by omega : ¬(0 < z ∧ z < n)), neg_zero]
      rw [sum_eq_single r] at H
      · rw [Nat.sub_self, top i ai hai i1 i2, top j bj hbj j1 j2, top k ck hck k1 k2,
          val i ai hai i2, val j bj hbj j2, val k ck hck k2] at H
        unfold Triple
        linear_combination -H
      · intro w hw wr
        rw [mem_range] at hw
        have wr' : w < r := by omega
        rw [lowi w wr', low bj (by omega) (priv j bj hbj (by exact_mod_cast nj)) w wr',
          low ck (by omega) (priv k ck hck (by exact_mod_cast nk)) w wr', zero_mul, zero_mul,
          zero_mul, add_zero, add_zero]
      · exact fun c => absurd (mem_range.2 (by omega)) c
  simpa only [hCl, hx] using strip

/-- The actual strip for the general two-box setting. -/
theorem actualStrip {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (S : Setting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) {σ : ℕ} (σ0 : 1 ≤ σ) (σe : σ ≤ N - n)
    (grid : Grid N L (n + σ) X) :
    ∃ T : Strip HField L, T.A = n ∧ T.w = (N - n : ℕ) ∧ T.σ = σ ∧
      T.C = (fun i : ℤ => if 0 < i ∧ i < n then diagList Y n i.toNat else 0) ∧
      T.x = (fun i : ℤ => if -(σ : ℤ) < i ∧ i < n then
        X ((n : ℤ) - i).toNat (i + σ).toNat else 0) ∧ T.B = C :=
  actualStrip_stop S.stopSetting pre St σ0 σe grid

/-- **A failure above total `n` gives `D_X < q₀`.** -/
theorem failure_above {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (S : Setting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) {σ : ℕ} (σ0 : 1 ≤ σ) (σe : σ ≤ N - n)
    (grid : Grid N L (n + σ) X) {a v : ℕ} (av : a + v = n + σ) (La : ¬L ∣ a) (Lv : ¬L ∣ v)
    (ne : X a v ≠ 0) : D < q₀ := by
  have data := S.entry
  have mn := S.lt
  have nN := data.nN
  have basis := basis_of S pre St
  have eL := basis.strip
  have R := basis.red
  have P := basis.prof
  have L0 := NeZero.pos L
  set Cl : ℤ → HField := fun i => if 0 < i ∧ i < n then diagList Y n i.toNat else 0 with hCl
  set x : ℤ → HField := fun i =>
    if -(σ : ℤ) < i ∧ i < n then X ((n : ℤ) - i).toNat (i + σ).toNat else 0 with hx
  have Cdiag : ∀ j : ℕ, j ≤ n → Cl j = diagList Y n j := by
    intro j jn
    by_cases c : 0 < j ∧ j < n
    · rw [hCl]
      dsimp only
      rw [ite_eq_left (by omega : (0 : ℤ) < j ∧ (j : ℤ) < n), Int.toNat_natCast]
    · rw [hCl]
      dsimp only
      rw [ite_eq_right (by omega : ¬((0 : ℤ) < j ∧ (j : ℤ) < n)), diagList, ite_eq_left jn]
      rcases (show j = 0 ∨ j = n by omega) with e | e
      · rw [e, R.rowY]
      · rw [e, Nat.sub_self, R.skewY, R.rowY, neg_zero]
  obtain ⟨T, TA, Tw, Tσ, TC, Tx, TB⟩ := by
    simpa only [← hCl, ← hx] using actualStrip S pre St σ0 σe grid
  obtain ⟨xF, Fodd, Fcen, Fax, period, -, -⟩ := positive_excess cyclicSeparation T
  have an : a ≤ N := by omega
  have a0 : a ≠ 0 := fun e => La (e ▸ dvd_zero L)
  have v0 : v ≠ 0 := fun e => Lv (e ▸ dvd_zero L)
  have nT : ((T.A : ℤ) : ZMod L) = (n : ZMod L) := by rw [TA, Int.cast_natCast]
  have σT : (T.σ : ZMod L) = (σ : ZMod L) := by rw [Tσ, Int.cast_natCast]
  have F0 : T.F ≠ 0 := by
    intro c
    set i : ℤ := (n : ℤ) - a with hi
    have e1 : (i : ZMod L) ≠ (T.A : ZMod L) := by
      rw [nT, hi, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      intro d
      exact La ((ZMod.natCast_eq_zero_iff a L).1 (by linear_combination -d))
    have e2 : (i : ZMod L) ≠ -(T.σ : ZMod L) := by
      rw [σT, hi, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      intro d
      have s : (a : ZMod L) + v = n + σ := by exact_mod_cast congrArg (fun z : ℕ => (z : ZMod L)) av
      exact Lv ((ZMod.natCast_eq_zero_iff v L).1 (by linear_combination s + d))
    have := xF i (by rw [Tw]; omega) (by rw [TA]; omega) e1 e2
    rw [c, Tx] at this
    simp only [hx] at this
    rw [ite_eq_left (by omega : -(σ : ℤ) < i ∧ i < n),
      show ((n : ℤ) - i).toNat = a by omega, show (i + σ).toNat = v by omega] at this
    exact ne this
  obtain ⟨k, k1, kd, kL, kA, Fper, -, supp, -, -, -⟩ := period F0
  have kn : k ∣ n := by
    rw [TA] at kA
    exact_mod_cast kA
  have kn0 : (k : ZMod L) ∣ (n : ZMod L) := map_dvd (Nat.castRingHom (ZMod L)) kn
  have kq : k ∣ q₀ := by
    have : (q₀ : ℤ) ∈ AddSubgroup.zmultiples (k : ℤ) := by
      have le : AddSubgroup.closure (support (intList (diagList (ent h.turn.xM) n)))
          ≤ AddSubgroup.zmultiples (k : ℤ) := by
        rw [AddSubgroup.closure_le]
        intro z hz
        rw [mem_support, intList] at hz
        split_ifs at hz with z0
        swap
        · exact absurd rfl hz
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = j := ⟨z.toNat, by omega⟩
        rw [Int.toNat_natCast] at hz
        rw [SetLike.mem_coe, Int.mem_zmultiples_iff]
        have jn : j ≤ n := not_lt.1 fun c => hz (ite_eq_right (by omega))
        refine supp j ?_
        obtain ⟨-, -, dY⟩ := reduced_of_changed h data.vX data.vY pre.1
        have e : diagList Y n j = diagList (ent h.turn.xM) n j := by
          rw [diagList, diagList, ite_eq_left jn, ite_eq_left jn,
            dY j (n - j) (by omega) (by omega) (by omega)]
        rw [TC, Cdiag j jn, e]
        exact hz
      refine le ?_
      rw [data.gcdY]
      exact AddSubgroup.mem_zmultiples _
    exact_mod_cast Int.mem_zmultiples_iff.1 this
  have q₀0 : 0 < q₀ := Nat.pos_of_ne_zero fun e => by
    have := St.q₀_dvd
    rw [e, zero_dvd_iff] at this
    exact NeZero.ne L this
  -- a nonzero value of the completion below `k`
  have k0 : 0 < k := by omega
  have pk : ∀ y z : ZMod L, T.F (y + z * k) = T.F y := fun y z => by
    have : Periodic T.F (k : ZMod L) := Fper
    have := this.nat_mul z.val y
    rwa [ZMod.natCast_zmod_val] at this
  have low : ∃ j : ℕ, 0 < j ∧ j < k ∧ T.F ((n : ZMod L) - j) ≠ 0 := by
    by_contra none
    push Not at none
    -- every value is one of the values at `n - j` with `j < k`
    have red : ∀ y : ZMod L, ∃ j : ℕ, j < k ∧ ∃ z : ZMod L, y = (n : ZMod L) - j + z * k := by
      intro y
      set w := (n : ZMod L) - y with hw
      refine ⟨w.val % k, Nat.mod_lt _ k0, -((w.val / k : ℕ) : ZMod L), ?_⟩
      have e : w = ((w.val % k : ℕ) : ZMod L) + ((w.val / k : ℕ) : ZMod L) * k := by
        rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]
      linear_combination hw - e
    have zero : T.F (n : ZMod L) = 0 := by
      have o := Fodd (n : ZMod L)
      rw [nT, σT] at o
      have two : ∀ b : HField, b = -b → b = 0 := fun b e => by
        have : (2 : HField) * b = 0 := by linear_combination e
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      rw [show (n : ZMod L) - σ - n = -(σ : ZMod L) by ring] at o
      obtain ⟨j, jk, z, e⟩ := red (-(σ : ZMod L))
      rcases Nat.eq_zero_or_pos j with j0 | j0
      · rw [e, pk, j0, Nat.cast_zero, sub_zero] at o
        exact two _ o
      · rw [e, pk, none j j0 jk] at o
        exact neg_eq_zero.1 o.symm
    refine F0 (funext fun y => ?_)
    obtain ⟨j, jk, z, e⟩ := red y
    rw [e, pk]
    rcases Nat.eq_zero_or_pos j with j0 | j0
    · rw [j0, Nat.cast_zero, sub_zero, zero]
      rfl
    · exact none j j0 jk
  obtain ⟨j, j0, jk, Fj⟩ := low
  have jL : j < L := by omega
  have rows := rows_of_changed S.pair.not_same data pre.1
  have Dj : D ≤ j := by
    by_contra c
    have zr : ∀ w, X j w = 0 := rows j (by omega)
    by_cases ax : (n : ZMod L) - j = -(σ : ZMod L)
    · have e : T.F (-(T.σ : ZMod L)) ≠ 0 := by rwa [σT, ← ax]
      rw [Fax] at e
      have xs : T.x T.s ≠ 0 := neg_ne_zero.1 e
      have sb := T.s_bounds
      have sc := T.s_cast
      rw [Tσ] at sb
      rw [nT] at sc
      rw [Tx] at xs
      simp only [hx] at xs
      split_ifs at xs with d
      swap
      · exact xs rfl
      have sj : (T.s + σ).toNat = j := by
        have h1 : (((T.s + σ).toNat : ℕ) : ZMod L) = j := by
          have : (((T.s + σ).toNat : ℕ) : ℤ) = T.s + σ := by omega
          have := congrArg (fun z : ℤ => (z : ZMod L)) this
          simp only [Int.cast_natCast, Int.cast_add, sc] at this
          rw [this]
          linear_combination ax
        rw [ZMod.natCast_eq_natCast_iff] at h1
        exact h1.eq_of_lt_of_lt (by omega) jL
      rw [R.skewX, sj, zr, neg_zero] at xs
      exact xs rfl
    · have e1 : (((n : ℤ) - j : ℤ) : ZMod L) ≠ (T.A : ZMod L) := by
        rw [nT, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        intro d
        have : (j : ZMod L) = 0 := by linear_combination -d
        have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff j L).1 this) jL
        omega
      have e2 : (((n : ℤ) - j : ℤ) : ZMod L) ≠ -(T.σ : ZMod L) := by
        rw [σT, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        exact ax
      have Ln : L < n := by
        have := P.three
        omega
      have := xF ((n : ℤ) - j) (by rw [Tw]; omega) (by rw [TA]; omega) e1 e2
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Tx] at this
      simp only [hx] at this
      rw [ite_eq_left (by omega : -(σ : ℤ) < (n : ℤ) - j ∧ (n : ℤ) - j < n),
        show ((n : ℤ) - (n - j)).toNat = j by omega, zr] at this
      exact Fj this.symm
  exact lt_of_le_of_lt Dj (lt_of_lt_of_le jk (Nat.le_of_dvd q₀0 kq))

/-- A grid through total `n` reaches the span, unless `D_X < q₀`. -/
theorem advance_grid {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (S : Setting h m n Q t D q₀ p l W) (nN : n ≤ N)
    {X Y : ℕ → ℕ → HField} (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L]
    {C : ZMod L → HField} (St : Stage N m n t q₀ l L X Y C) (grid : Grid N L (n + 1) X) :
    D < q₀ ∨ Grid N L (N + 1) X := by
  have data := S.entry
  have mn := S.lt
  have advance : ∀ u ≤ N - n, D < q₀ ∨ Grid N L (n + 1 + u) X := by
    intro u
    induction u with
    | zero => exact fun _ => Or.inr grid
    | succ u ih =>
      intro ue
      rcases ih (by omega) with c | g
      · exact Or.inl c
      by_cases off : ∃ a v, a + v = n + 1 + u ∧ ¬L ∣ a ∧ ¬L ∣ v ∧ X a v ≠ 0
      · obtain ⟨a, v, av, La, Lv, ne⟩ := off
        exact Or.inl (failure_above S pre St (σ := u + 1) (by omega) ue
          (by rwa [show n + (u + 1) = n + 1 + u by omega]) (a := a) (v := v) (by omega) La Lv ne)
      push Not at off
      have e : m + (n - m + u + 1) = n + 1 + u := by omega
      have := clear_grade S pre St (r := n - m + u + 1) (by omega) (by omega) (e.symm ▸ g)
        (fun a v av La Lv => off a v (by omega) La Lv)
      exact Or.inr (by rwa [show m + (n - m + u + 1) + 1 = n + 1 + (u + 1) by omega] at this)
  rcases advance (N - n) le_rfl with c | g
  · exact Or.inl c
  rw [show n + 1 + (N - n) = N + 1 by omega] at g
  exact Or.inr g

/-- **`LargerBoxStatement`** holds. -/
theorem larger : LargerBoxStatement := by
  intro F B N m n Q t D q₀ p l W h S nN X Y pre L _ C St grid
  rcases advance_grid S nN.le pre St grid with c | g
  · exact Or.inl c
  exact conclude S pre St g

/-- **`prop:two-boxes`**, with the clause on the centered profile. -/
theorem twoBoxes : TwoBoxesStatement :=
  twoBoxes_of gridStep centre larger

/-- **`prop:two-boxes`** as stated in `Cases/Later.lean`. -/
theorem twoBoxes_induction : Induction.TwoBoxesStatement :=
  induction_of_twoBoxes twoBoxes

end SkewExistenceAyb.Boxes
