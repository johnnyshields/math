/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.PrimaryPulseProfile
import SkewExistenceAyb.OriginalStop.PulseResidualClear
import SkewExistenceAyb.Boxes.Larger

/-!
# Assembly of the original positive pulse

The current postcomposition is kept distinct from the older `Prepared` pair.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset Function SkewGluing SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Layers PowerSeries

/-- The first diagonal support in natural and integer indexing is the same set. -/
theorem diagSites_eq_support (Y : ℕ → ℕ → HField) (n : ℕ) :
    diagSites Y n = Function.support (intList (diagList Y n)) := by
  ext z
  constructor
  · rintro ⟨u, rfl, un, ne⟩
    rw [Function.mem_support, intList, ite_eq_left (Int.natCast_nonneg u), Int.toNat_natCast,
      diagList, ite_eq_left un]
    exact ne
  · intro hz
    rw [Function.mem_support, intList] at hz
    split_ifs at hz with z0
    swap
    · exact absurd rfl hz
    have eq : (z.toNat : ℤ) = z := by omega
    rw [diagList] at hz
    split_ifs at hz with un
    swap
    · exact absurd rfl hz
    exact ⟨z.toNat, eq.symm, un, hz⟩

/-- The actual leading-support generator is `q₀`, including the zero case. -/
theorem leading_base_eq {F B : Diagram} {N m n Q t D q₀ : ℕ} {co : Coequal F B N}
    (data : Entry co m n Q t D q₀) {φ : PowerSeries HField}
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (rawY : ∀ i j, i + j < n → ent co.turn.xM i j = 0)
    {b : ℕ} (hg : AddSubgroup.closure (diagSites (substXY φ (ent co.turn.xM)) n) =
      AddSubgroup.zmultiples (b : ℤ)) : b = q₀ := by
  have sites : diagSites (substXY φ (ent co.turn.xM)) n = diagSites (ent co.turn.xM) n := by
    ext z
    simp only [diagSites, Set.mem_ofPred_eq]
    apply exists_congr
    intro u
    apply and_congr_right'
    apply and_congr_right
    intro un
    rw [substXY_diag φ0 φ1 rawY (by omega)]
  have groups : AddSubgroup.zmultiples (b : ℤ) = AddSubgroup.zmultiples (q₀ : ℤ) := by
    rw [← hg, sites, diagSites_eq_support, data.gcdY]
  have bq : b ∣ q₀ := by
    have member : (q₀ : ℤ) ∈ AddSubgroup.zmultiples (b : ℤ) := by
      rw [groups]
      exact AddSubgroup.mem_zmultiples _
    exact Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 member)
  have qb : q₀ ∣ b := by
    have member : (b : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) := by
      rw [← groups]
      exact AddSubgroup.mem_zmultiples _
    exact Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 member)
  exact Nat.dvd_antisymm bq qb

/-- The actual leading slice only reads the first diagonal. -/
theorem leadingSlice_congr {Y Y' : ℕ → ℕ → HField} {n : ℕ}
    (same : ∀ i j, i + j = n → Y' i j = Y i j) : leadingSlice Y' n = leadingSlice Y n := by
  funext s
  unfold leadingSlice
  split_ifs with h
  · unfold diagList
    rw [ite_eq_left (by omega : s.toNat ≤ n), ite_eq_left (by omega : s.toNat ≤ n)]
    exact same _ _ (by omega)
  · rfl

/-- A genuine off-grid coefficient forces the completion itself to be nonzero. -/
theorem strip_nonzero_of_failure {L n a e u v : ℕ} [NeZero L]
    {X : ℕ → ℕ → HField} (T : Strip HField L)
    (TA : T.A = n) (Tw : T.w = e) (Tσ : T.σ = a) (ae : a ≤ e)
    (Tx : T.x = fun s => if -(a : ℤ) < s ∧ s < n then
      X ((n : ℤ) - s).toNat (s + a).toNat else 0)
    (uv : u + v = n + a) (ou : ¬L ∣ u) (ov : ¬L ∣ v) (ne : X u v ≠ 0) :
    T.F ≠ 0 := by
  intro zero
  have u0 : 0 < u := Nat.pos_of_ne_zero fun h => ou (h ▸ dvd_zero L)
  have v0 : 0 < v := Nat.pos_of_ne_zero fun h => ov (h ▸ dvd_zero L)
  let s : ℤ := (n : ℤ) - u
  have sn : s < n := by dsimp [s]; omega
  have sa : 0 < s + a := by dsimp [s]; omega
  have h1 : (s : ZMod L) ≠ (T.A : ZMod L) := by
    rw [TA]
    intro eq
    have dv : (L : ℤ) ∣ (n : ℤ) - s := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
      simpa only [Int.cast_natCast] using eq
    dsimp only [s] at dv
    rw [sub_sub_cancel] at dv
    exact ou (Int.natCast_dvd_natCast.1 dv)
  have h2 : (s : ZMod L) ≠ -(T.σ : ZMod L) := by
    rw [Tσ]
    intro eq
    have dv : (L : ℤ) ∣ s + a := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      simp only [Int.cast_natCast] at eq
      rw [Int.cast_add, Int.cast_natCast, eq, neg_add_cancel]
    have e : s + a = v := by dsimp [s]; omega
    rw [e] at dv
    exact ov (Int.natCast_dvd_natCast.1 dv)
  have f := T.x_eq_F s (by rw [Tw]; dsimp [s]; omega) (by rw [TA]; omega) h1 h2
  rw [zero, Pi.zero_apply, Tx] at f
  dsimp only at f
  rw [ite_eq_left (by omega : -(a : ℤ) < s ∧ s < n),
    show ((n : ℤ) - s).toNat = u by dsimp [s]; omega,
    show (s + a).toNat = v by dsimp [s]; omega] at f
  exact ne f

/-- A nonzero completed pulse descends to its genuine least-period cycle.
The lifted function is compared on its actual proper interval. -/
theorem completed_pulse_cycle {L n a : ℕ} [NeZero L] (T : Strip HField L)
    (TA : T.A = n) (Tσ : T.σ = a) (nonzero : T.F ≠ 0) :
    ∃ k : ℕ, ∃ P : ZMod k → HField, 1 < k ∧ k < L ∧ k ∣ L ∧ k ∣ n ∧
      T.w - T.σ < k ∧
      (∀ z, P (-(a : ZMod k) - z) = -P z) ∧
      (∀ s : ZMod k, (∀ z, P (z + s) = P z) → s = 0) ∧
      (∀ s : ℤ, -(a : ℤ) < s → s < n → T.lift s = P s) := by
  obtain ⟨_, odd, _, _, period, _, _⟩ := positive_excess cyclicSeparation T
  obtain ⟨k, k1, kL, kd, kA, per, least, _, _, _, small⟩ := period nonzero
  have kn : k ∣ n := by rw [TA] at kA; exact_mod_cast kA
  have : NeZero k := ⟨by omega⟩
  let red := ZMod.castHom kd (ZMod k)
  let P : ZMod k → HField := fun z => T.F (z.val : ZMod L)
  have descend : ∀ z : ZMod L, T.F z = P (red z) := fun z =>
    (periodic_val_castHom kd T.F per z).symm
  have surj : ∀ z : ZMod k, red (z.val : ZMod L) = z := fun z => by
    change ZMod.castHom kd (ZMod k) (z.val : ZMod L) = z
    rw [map_natCast, ZMod.natCast_zmod_val]
  have nk : (n : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff n k).2 kn
  refine ⟨k, P, k1, kL, kd, kn, small, ?_, ?_, ?_⟩
  · intro z
    have h := odd (z.val : ZMod L)
    rw [descend, descend (z.val : ZMod L), surj] at h
    have arg : red ((T.A : ZMod L) - T.σ - (z.val : ZMod L)) =
        -(a : ZMod k) - z := by
      rw [TA, Tσ, map_sub, map_sub, Int.cast_natCast, Int.cast_natCast,
        map_natCast, map_natCast, surj, nk, zero_sub]
    rwa [arg] at h
  · intro s hs
    have h := least s.val fun z => by
      rw [descend, descend z, map_add, map_natCast, ZMod.natCast_zmod_val, hs]
    have hz := (ZMod.natCast_eq_zero_iff s.val k).2 h
    rwa [ZMod.natCast_zmod_val] at hz
  · intro s s0 s1
    rw [Strip.lift, ite_eq_left (by rw [Tσ, TA]; omega), descend, map_intCast]

/-- Commonly anchor an actual positive-excess strip, clear its mixed residual,
and preserve all strictly earlier support and the visible opposite grid. -/
theorem anchor_and_clear_strip_stop {F B : Diagram} {n e a H m Q t D q₀ p l L d : ℕ}
    {W : ℤ → HField} [NeZero L] {co : Coequal F B (n + e)}
    (S : Boxes.StopSetting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (a0 : 0 < a) (ae : a ≤ e) (er : e < H + a) (off : ¬L ∣ H + a)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    (visible : ∀ i j, Y i j ≠ 0 → i + j ≤ n + e → d ∣ i ∧ d ∣ j)
    (T : Strip HField L) (TA : T.A = n) (Tw : T.w = e) (Tσ : T.σ = a)
    (TC : T.C = leadingSlice Y n)
    (Tx : T.x = fun s => if -(a : ℤ) < s ∧ s < n then
      X ((n : ℤ) - s).toNat (s + a).toNat else 0) :
    ∃ X' Y' : ℕ → ℕ → HField,
      Changed (ent co.xM) (ent co.turn.xM) X' Y' ∧
      (∀ i j, i + j < n + a → X' i j = X i j) ∧
      (∀ i j, i + j < n + (H + a) → Y' i j = Y i j) ∧
      (∀ i j, i + j ≤ n + e → Y' i j = Y i j) ∧
      (∀ i j, Y' i j ≠ 0 → i + j ≤ n + e → d ∣ i ∧ d ∣ j) ∧
      (∀ i ≤ n + e, ∀ j ≤ n + e, i + j = n + a → X' i j = T.lift ((n : ℤ) - i)) := by
  obtain ⟨φ, φ0, φ1, ex, ey, rawX, rawY, pm, pQ, Q0, mQ, colLow, colLead, colSupp,
    colPeriod, colGen⟩ := primary_column S.entry S.leading Hm ae pre
  have H0 : 0 < H := by have := S.lt; omega
  have Lp : L ∣ p := St.dvd.trans S.leading.l_dvd
  have Lm : L ∣ m := St.profile.dvd_m
  have LQ : L ∣ Q := Lp.trans pQ
  have Qm : Q ≤ m := by omega
  have lowX : ∀ i j, i + j < m → X i j = 0 := by
    intro i j ij
    rw [ex]
    exact substXY_low φ rawX i j (by omega)
  have lowY : ∀ i j, i + j < n → Y i j = 0 := by
    intro i j ij
    rw [ey]
    exact substXY_low φ rawY i j ij
  have colL : ∀ u, X (m - u) u ≠ 0 → L ∣ u := by
    intro u ne
    have := colSupp u (by simpa [show n - H = m by omega] using ne)
    exact Lp.trans this
  have pivot : X (m - Q) Q ≠ 0 := by simpa [show n - H = m by omega] using colLead
  obtain ⟨X', Y', changed, anchor, Xagree, Yagree, privateAgree⟩ :=
    pulse_anchor Hm H0 pre.1 lowX lowY Lm LQ Q0 Qm colL pivot off (T.lift ((n : ℤ) - (m - Q)))
  have firstX : ∀ i j, i ≤ n + e → j ≤ n + e → i + j = m → X' i j = X i j := by
    intro i j hi hj sum
    exact Xagree i j (by omega)
  have firstY : ∀ i j, i ≤ n + e → j ≤ n + e → i + j = n → Y' i j = Y i j := by
    intro i j hi hj sum
    exact Yagree i j (by omega)
  have St' := stage_of_first_diagonals St firstX firstY (by omega)
  have basis := Boxes.basis_of_stop S changed St'
  obtain ⟨R, diag, -⟩ := Boxes.reduced_of_changed co S.entry.vX S.entry.vY changed
  have grid' : Boxes.Grid (n + e) L (m + (H + a)) X' := by
    intro i j hi hj lt ne
    exact grid i j hi hj (by omega) (by rwa [Xagree i j (by omega)] at ne)
  have lead : T.C = leadingSlice Y' n := by
    rw [TC]
    exact (leadingSlice_congr (fun i j sum => Yagree i j (by omega))).symm
  have aeq : X' (m - Q) (Q + (H + a)) = pulseSlice T n a (m - Q) (Q + (H + a)) := by
    rw [anchor]
    unfold pulseSlice
    rw [ite_eq_left (by omega : m - Q + (Q + (H + a)) = n + a), Nat.cast_sub Qm]
  have reg : ∀ i j, i + j = n + a → ¬L ∣ i → ¬L ∣ j → X' i j = T.lift ((n : ℤ) - i) := by
    intro i j sum oi oj
    have i0 : 0 < i := Nat.pos_of_ne_zero fun h => oi (h ▸ dvd_zero L)
    have j0 : 0 < j := Nat.pos_of_ne_zero fun h => oj (h ▸ dvd_zero L)
    set s : ℤ := (n : ℤ) - i with hs
    have sn : s < n := by omega
    have sa : 0 < s + a := by omega
    have snL : ¬(L : ℤ) ∣ (n : ℤ) - s := by
      rw [hs, sub_sub_cancel]
      exact fun h => oi (Int.natCast_dvd_natCast.1 h)
    have saL : ¬(L : ℤ) ∣ s + a := by
      have eq : s + a = j := by omega
      rw [eq]
      exact fun h => oj (Int.natCast_dvd_natCast.1 h)
    have align := privateAgree s sa sn snL saL
    unfold tabZ zent at align
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show ((n : ℤ) - s).toNat = i by omega,
      show (s + (a : ℤ) + ((0 : ℕ) : ℤ)).toNat = j by omega] at align
    have ne1 : (s : ZMod L) ≠ (T.A : ZMod L) := by
      rw [TA]
      intro h
      apply snL
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
      simpa only [Int.cast_natCast] using h
    have ne2 : (s : ZMod L) ≠ -(T.σ : ZMod L) := by
      rw [Tσ]
      intro h
      apply saL
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      simp only [Int.cast_natCast] at h
      rw [Int.cast_add, Int.cast_natCast, h, neg_add_cancel]
    have eqF := T.x_eq_F s (by rw [Tw]; omega) (by rw [TA]; omega) ne1 ne2
    rw [Tx] at eqF
    dsimp only at eqF
    rw [ite_eq_left (by omega : -(a : ℤ) < s ∧ s < n),
      show ((n : ℤ) - s).toNat = i by omega, show (s + a).toNat = j by omega] at eqF
    rw [Strip.lift, ite_eq_left (by rw [Tσ, TA]; omega)]
    exact align.trans eqF
  have all := clear_actual_pulse_stop S basis R T TA Tσ Tw Hm (by omega) (by omega) Qm off lead
    diag pre.2 (fun i j lt => Xagree i j (by omega)) aeq grid' reg
  exact ⟨X', Y', changed, Xagree, Yagree, fun i j fit => Yagree i j (by omega),
    fun i j ne fit => visible i j (by rwa [Yagree i j (by omega)] at ne) fit, all⟩

/-- The anchored pulse in the general two-box setting. -/
theorem anchor_and_clear_strip {F B : Diagram} {n e a H m Q t D q₀ p l L d : ℕ}
    {W : ℤ → HField} [NeZero L] {co : Coequal F B (n + e)}
    (S : Boxes.Setting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (a0 : 0 < a) (ae : a ≤ e) (er : e < H + a) (off : ¬L ∣ H + a)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    (visible : ∀ i j, Y i j ≠ 0 → i + j ≤ n + e → d ∣ i ∧ d ∣ j)
    (T : Strip HField L) (TA : T.A = n) (Tw : T.w = e) (Tσ : T.σ = a)
    (TC : T.C = leadingSlice Y n)
    (Tx : T.x = fun s => if -(a : ℤ) < s ∧ s < n then
      X ((n : ℤ) - s).toNat (s + a).toNat else 0) :
    ∃ X' Y' : ℕ → ℕ → HField,
      Changed (ent co.xM) (ent co.turn.xM) X' Y' ∧
      (∀ i j, i + j < n + a → X' i j = X i j) ∧
      (∀ i j, i + j ≤ n + e → Y' i j = Y i j) ∧
      (∀ i j, Y' i j ≠ 0 → i + j ≤ n + e → d ∣ i ∧ d ∣ j) ∧
      (∀ i ≤ n + e, ∀ j ≤ n + e, i + j = n + a → X' i j = T.lift ((n : ℤ) - i)) := by
  obtain ⟨X', Y', changed, agreeX, _, agreeY, vis, full⟩ :=
    anchor_and_clear_strip_stop S.stopSetting Hm pre St a0 ae er off grid visible T TA Tw Tσ TC Tx
  exact ⟨X', Y', changed, agreeX, agreeY, vis, full⟩

/-- The off-cost pulse adapter on the newly anchored actual pair. The profile's
period is the least period of this strip completion, not an externally supplied divisor. -/
theorem profile_of_anchored_strip {F B : Diagram} {n e a H m Q t D q₀ p l L d : ℕ}
    {W : ℤ → HField} [NeZero L] {co : Coequal F B (n + e)}
    (S : Boxes.Setting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (a0 : 0 < a) (ae : a ≤ e) (er : e < H + a) (off : ¬L ∣ H + a)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    (visible : ∀ i j, Y i j ≠ 0 → i + j ≤ n + e → d ∣ i ∧ d ∣ j)
    (T : Strip HField L) (TA : T.A = n) (Tw : T.w = e) (Tσ : T.σ = a)
    (TC : T.C = leadingSlice Y n)
    (Tx : T.x = fun s => if -(a : ℤ) < s ∧ s < n then
      X ((n : ℤ) - s).toNat (s + a).toNat else 0)
    (nonzero : T.F ≠ 0) :
    ∃ k : ℕ, ∃ P : ZMod k → HField, 1 < k ∧ k < L ∧ k ∣ L ∧ k ∣ n ∧ e < a + k ∧
      (∀ z, P (-(a : ZMod k) - z) = -P z) ∧
      (∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0) ∧
      ∃ X' Y' : ℕ → ℕ → HField,
        Changed (ent co.xM) (ent co.turn.xM) X' Y' ∧
        (∀ i j, i + j < n + a → X' i j = X i j) ∧
        (∀ i j, i + j ≤ n + e → Y' i j = Y i j) ∧
        (∀ i j, Y' i j ≠ 0 → i + j ≤ n + e → d ∣ i ∧ d ∣ j) ∧
        (∀ s : ℤ, 0 < s + a → s < n → tabZ X' n a 0 s = P s) := by
  obtain ⟨k, P, k1, kL, kd, kn, small, odd, least, lift⟩ :=
    completed_pulse_cycle T TA Tσ nonzero
  have e_lt : e < a + k := by rw [Tw, Tσ] at small; omega
  obtain ⟨X', Y', changed, agreeX, agreeY, vis, full⟩ :=
    anchor_and_clear_strip S Hm pre St a0 ae er off grid visible T TA Tw Tσ TC Tx
  refine ⟨k, P, k1, kL, kd, kn, e_lt, odd, least, X', Y', changed, agreeX, agreeY, vis, ?_⟩
  intro s sa sn
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = n - s := ⟨((n : ℤ) - s).toNat, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = s + a := ⟨(s + a).toNat, by omega⟩
  have sum : i + j = n + a := by omega
  have eq := full i (by omega) j (by omega) sum
  rw [show ((n : ℤ) - i) = s by omega, lift s (by omega) sn] at eq
  unfold tabZ zent
  rw [ite_eq_left (by omega), show ((n : ℤ) - s).toNat = i by omega,
    show (s + (a : ℤ) + ((0 : ℕ) : ℤ)).toNat = j by omega]
  exact eq

/-- At a genuine off-grid failure the real strip, its nonzero completion, the
new common change and its entire proper profile all come from the original data. -/
theorem original_stop_pulse_off {F B : Diagram} {n e a H m Q t D q₀ p l L : ℕ}
    {W : ℤ → HField} [NeZero L] {co : Coequal F B (n + e)}
    (S : Boxes.Setting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (a0 : 0 < a) (ae : a ≤ e) (er : e < H + a) (off : ¬L ∣ H + a)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    {u v : ℕ} (uv : u + v = n + a) (ou : ¬L ∣ u) (ov : ¬L ∣ v) (ne : X u v ≠ 0) :
    ∃ k : ℕ, ∃ P : ZMod k → HField, 1 < k ∧ k < L ∧ k ∣ L ∧ k ∣ n ∧ e < a + k ∧
      (∀ z, P (-(a : ZMod k) - z) = -P z) ∧
      (∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0) ∧
      ∃ X' Y' : ℕ → ℕ → HField,
        Changed (ent co.xM) (ent co.turn.xM) X' Y' ∧
        (∀ i j, i + j < n + a → X' i j = X i j) ∧
        (∀ i j, i + j ≤ n + e → Y' i j = Y i j) ∧
        (∀ s : ℤ, 0 < s + a → s < n → tabZ X' n a 0 s = P s) := by
  obtain ⟨T, TA, Tw, Tσ, TC, Tx, -⟩ := Boxes.actualStrip S pre St (σ := a) (by omega) (by omega) grid
  have lead : T.C = leadingSlice Y n := by
    change T.C = (fun i : ℤ => if 0 < i ∧ i < n then diagList Y n i.toNat else 0)
    exact TC
  have nz := strip_nonzero_of_failure T TA (by simpa using Tw) Tσ ae Tx uv ou ov ne
  obtain ⟨k, P, k1, kL, kd, kn, e_lt, odd, least, X', Y', changed, agreeX, agreeY, -, prof⟩ :=
    profile_of_anchored_strip S Hm pre St a0 ae er off grid
      (d := 1) (fun i j ne fit => ⟨one_dvd i, one_dvd j⟩)
      T TA (by simpa using Tw) Tσ lead Tx nz
  exact ⟨k, P, k1, kL, kd, kn, e_lt, odd, least, X', Y', changed, agreeX, agreeY, prof⟩

/-- The original-stop theorem from an actually anchored profile. The original
`Prepared` data is used only for the old column; the new table is merely `Changed`. -/
theorem stop_of_anchored_profile_with_dates {F B : Diagram} {n e a H m Q t D q₀ p l L k : ℕ}
    {W : ℤ → HField} [NeZero L] [NeZero k] {co : Coequal F B (n + e)}
    (S : Boxes.StopSetting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y X' Y' : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (ae : a ≤ e) (e_lt : e < a + k) (k_le : k ≤ e)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    (changed : Changed (ent co.xM) (ent co.turn.xM) X' Y')
    (agreeX : ∀ i j, i + j < n + a → X' i j = X i j)
    (agreeY : ∀ i j, i + j ≤ n + e → Y' i j = Y i j)
    (P : ZMod k → HField) (oddP : ∀ z, P (-(a : ZMod k) - z) = -P z)
    (leastP : ∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0)
    (prof : ∀ s : ℤ, 0 < s + a → s < n →
      ¬((L : ℤ) ∣ (n : ℤ) - s ∧ (L : ℤ) ∣ s + a) → tabZ X' n a 0 s = P s)
    (visible : ∀ i j, Y' i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j) :
    ∃ ℓ kk : ℕ, L = k * ℓ ∧ p = k * (ℓ * kk) ∧
      ∃ φ : PowerSeries HField, ∃ BB K U₀ j₀ J E ℓ' h' : ℕ,
      ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
      constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ i j, X' i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, Y' i j = substXY φ (ent co.turn.xM) i j) ∧
      BB = q₀ ∧
      ExactStopDates (substXY φ (ent co.turn.xM)) n e BB K U₀ J ∧
      countedDivisor (substXY φ (ent co.turn.xM)) n e BB (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
      U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e BB J ∧
      k ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = k * ℓ ∧ H = E * h' ∧
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ i j, i + j ≤ n + a → substXY ψ (ent co.xM) i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, i + j ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) i j = substXY φ (ent co.turn.xM) i j) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) E ℓ' kk h'
        j₀ c' ∧
      (∀ r < J, ∀ i j, substXY φ (ent co.turn.xM) i j ≠ 0 → i + j ≤ n + r →
        E ∣ i ∧ E ∣ j) ∧
      (∀ v < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v) → -(e : ℤ) ≤ y →
        y + E + a + v ≤ n + e → y ≠ n → y + E ≠ n → y + a + v ≠ 0 → y + E + a + v ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a v (y + E) =
          tabZ (substXY ψ (ent co.xM)) n a v y) := by
  have Hpos : 0 < H := by have := S.lt; omega
  have visibleOld : ∀ i j, Y i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j := by
    intro i j ne fit
    exact visible i j (by rwa [agreeY i j fit]) fit
  obtain ⟨ℓ, kk, h, ℓ0, kk0, hL, hp, hH, eL, c, leading, odd, least⟩ :=
    primary_profiles S.entry S.leading Hm pre St k_le visibleOld
  have : NeZero ℓ := ℓ0
  have : NeZero kk := kk0
  obtain ⟨φold, φold0, φold1, exold, eyold, rawX, rawY, pm, pQ, Q0, mBig,
    colLow, colLead, colSupp, colPeriod, colGen⟩ := primary_column S.entry S.leading Hm ae pre
  obtain ⟨φ, φ0, φ1, ex, ey⟩ := changed_subst_both changed
  have nm : n - H = m := by omega
  obtain ⟨Rold, -, -⟩ := Boxes.reduced_of_changed co S.entry.vX S.entry.vY pre.1
  obtain ⟨Rnew, -, -⟩ := Boxes.reduced_of_changed co S.entry.vX S.entry.vY changed
  have column : ∀ u, X' (n - H - u) u = X (n - H - u) u := by
    intro u
    by_cases um : u ≤ m
    · exact agreeX _ _ (by rw [nm]; omega)
    · rw [show n - H - u = 0 by rw [nm]; omega, Rnew.rowX, Rold.rowX]
  have period' : ∀ y, 0 < y → y < H + a → X' (n - H - Q) (Q + y) ≠ 0 → p ∣ y := by
    intro y y0 yr ne
    exact colPeriod y y0 yr (by rwa [agreeX _ _ (by rw [nm]; omega)] at ne)
  have gen' : AddSubgroup.closure
      {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧ X' (n - H - i * p) (i * p) ≠ 0 ∧
        (i : ZMod ((n - H) / p)) = z} = ⊤ := by
    simpa only [column] using colGen
  have old : ∀ i j, X' i j ≠ 0 → i + j < n + a → k * ℓ ∣ i ∧ k * ℓ ∣ j := by
    intro i j ne lt
    exact hL ▸ grid i j (by omega) (by omega) lt (by rwa [agreeX i j lt] at ne)
  have lead' : ∀ s : ℤ, -(e : ℤ) ≤ s → s < n → s ≠ 0 → (k : ℤ) ∣ s →
      (¬((k * ℓ : ℕ) : ℤ) ∣ s - H ∨ (h : ZMod ℓ) ≠ 0) →
      tabC Y' n 0 s = c ((s / k : ℤ) : ZMod ℓ) := by
    intro s s0 sn sne ks safe
    rw [← leading s s0 sn sne ks safe]
    unfold tabC zent
    split_ifs with fit
    · exact agreeY _ _ (by omega)
    · rfl
  have colLow' : ∀ u < Q, X' (n - H - u) u = 0 := fun u hu => by
    rw [column, colLow u hu]
  have colLead' : X' (n - H - Q) Q ≠ 0 := by rwa [column]
  have colSupp' : ∀ u, X' (n - H - u) u ≠ 0 → p ∣ u :=
    fun u ne => colSupp u (by rwa [column] at ne)
  have eX : X' = substXY φ (ent co.xM) := funext fun i => funext fun j => ex i j
  have eY : Y' = substXY φ (ent co.turn.xM) := funext fun i => funext fun j => ey i j
  refine ⟨ℓ, kk, hL, hp, φ, ?_⟩
  subst eX eY hp
  obtain ⟨BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, baseGcd, dates, tail⟩ :=
    original_stop_of_primary_with_dates (N := kk) S.pair co φ0 φ1 rawX rawY Hpos (by omega) hH pm pQ Q0
      mBig ae e_lt (hL ▸ eL) (by omega) colLow' colLead' colSupp' period' gen' old lead'
      odd least P oddP leastP (fun s s0 sn safe => prof s s0 sn (by simpa [hL] using safe)) visible k_le
  have baseEq := leading_base_eq S.entry φ0 φ1 rawY baseGcd
  exact ⟨BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, fun _ _ => rfl, fun _ _ => rfl,
    baseEq, dates, tail⟩

/-- The anchored stop with its original base-divisor certificate. -/
theorem stop_of_anchored_profile_with_base {F B : Diagram} {n e a H m Q t D q₀ p l L k : ℕ}
    {W : ℤ → HField} [NeZero L] [NeZero k] {co : Coequal F B (n + e)}
    (S : Boxes.StopSetting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y X' Y' : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (ae : a ≤ e) (e_lt : e < a + k) (k_le : k ≤ e)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    (changed : Changed (ent co.xM) (ent co.turn.xM) X' Y')
    (agreeX : ∀ i j, i + j < n + a → X' i j = X i j)
    (agreeY : ∀ i j, i + j ≤ n + e → Y' i j = Y i j)
    (P : ZMod k → HField) (oddP : ∀ z, P (-(a : ZMod k) - z) = -P z)
    (leastP : ∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0)
    (prof : ∀ s : ℤ, 0 < s + a → s < n →
      ¬((L : ℤ) ∣ (n : ℤ) - s ∧ (L : ℤ) ∣ s + a) → tabZ X' n a 0 s = P s)
    (visible : ∀ i j, Y' i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j) :
    ∃ ℓ kk : ℕ, L = k * ℓ ∧ p = k * (ℓ * kk) ∧
      ∃ φ : PowerSeries HField, ∃ BB K U₀ j₀ J E ℓ' h' : ℕ,
      ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
      constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ i j, X' i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, Y' i j = substXY φ (ent co.turn.xM) i j) ∧
      BB = q₀ ∧
      countedDivisor (substXY φ (ent co.turn.xM)) n e BB (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
      U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e BB J ∧
      k ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = k * ℓ ∧ H = E * h' ∧
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ i j, i + j ≤ n + a → substXY ψ (ent co.xM) i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, i + j ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) i j = substXY φ (ent co.turn.xM) i j) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) E ℓ' kk h'
        j₀ c' ∧
      (∀ r < J, ∀ i j, substXY φ (ent co.turn.xM) i j ≠ 0 → i + j ≤ n + r →
        E ∣ i ∧ E ∣ j) ∧
      (∀ v < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v) → -(e : ℤ) ≤ y →
        y + E + a + v ≤ n + e → y ≠ n → y + E ≠ n → y + a + v ≠ 0 → y + E + a + v ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a v (y + E) =
          tabZ (substXY ψ (ent co.xM)) n a v y) := by
  obtain ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, ex, ey, base, _, tail⟩ :=
    stop_of_anchored_profile_with_dates S Hm pre St ae e_lt k_le grid changed agreeX agreeY
      P oddP leastP prof visible
  exact ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, ex, ey, base, tail⟩

/-- The narrow anchored-profile stop, projecting the base-divisor certificate. -/
theorem stop_of_anchored_profile_stop {F B : Diagram} {n e a H m Q t D q₀ p l L k : ℕ}
    {W : ℤ → HField} [NeZero L] [NeZero k] {co : Coequal F B (n + e)}
    (S : Boxes.StopSetting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y X' Y' : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (ae : a ≤ e) (e_lt : e < a + k) (k_le : k ≤ e)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    (changed : Changed (ent co.xM) (ent co.turn.xM) X' Y')
    (agreeX : ∀ i j, i + j < n + a → X' i j = X i j)
    (agreeY : ∀ i j, i + j ≤ n + e → Y' i j = Y i j)
    (P : ZMod k → HField) (oddP : ∀ z, P (-(a : ZMod k) - z) = -P z)
    (leastP : ∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0)
    (prof : ∀ s : ℤ, 0 < s + a → s < n → tabZ X' n a 0 s = P s)
    (visible : ∀ i j, Y' i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j) :
    ∃ ℓ kk : ℕ, L = k * ℓ ∧ p = k * (ℓ * kk) ∧
      ∃ φ : PowerSeries HField, ∃ BB K U₀ j₀ J E ℓ' h' : ℕ,
      ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
      constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ i j, X' i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, Y' i j = substXY φ (ent co.turn.xM) i j) ∧
      countedDivisor (substXY φ (ent co.turn.xM)) n e BB (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
      U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e BB J ∧
      k ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = k * ℓ ∧ H = E * h' ∧
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ i j, i + j ≤ n + a → substXY ψ (ent co.xM) i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, i + j ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) i j = substXY φ (ent co.turn.xM) i j) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) E ℓ' kk h'
        j₀ c' ∧
      (∀ r < J, ∀ i j, substXY φ (ent co.turn.xM) i j ≠ 0 → i + j ≤ n + r →
        E ∣ i ∧ E ∣ j) ∧
      (∀ v < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v) → -(e : ℤ) ≤ y →
        y + E + a + v ≤ n + e → y ≠ n → y + E ≠ n → y + a + v ≠ 0 → y + E + a + v ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a v (y + E) =
          tabZ (substXY ψ (ent co.xM)) n a v y) := by
  obtain ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, ex, ey, _, tail⟩ :=
    stop_of_anchored_profile_with_base S Hm pre St ae e_lt k_le grid changed agreeX agreeY
      P oddP leastP (fun s s0 sn _ => prof s s0 sn) visible
  exact ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, ex, ey, tail⟩

/-- The anchored-profile stop in the general two-box setting. -/
theorem stop_of_anchored_profile {F B : Diagram} {n e a H m Q t D q₀ p l L k : ℕ}
    {W : ℤ → HField} [NeZero L] [NeZero k] {co : Coequal F B (n + e)}
    (S : Boxes.Setting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y X' Y' : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (ae : a ≤ e) (e_lt : e < a + k) (k_le : k ≤ e)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    (changed : Changed (ent co.xM) (ent co.turn.xM) X' Y')
    (agreeX : ∀ i j, i + j < n + a → X' i j = X i j)
    (agreeY : ∀ i j, i + j ≤ n + e → Y' i j = Y i j)
    (P : ZMod k → HField) (oddP : ∀ z, P (-(a : ZMod k) - z) = -P z)
    (leastP : ∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0)
    (prof : ∀ s : ℤ, 0 < s + a → s < n → tabZ X' n a 0 s = P s)
    (visible : ∀ i j, Y' i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j) :
    ∃ ℓ kk : ℕ, L = k * ℓ ∧ p = k * (ℓ * kk) ∧
      ∃ φ : PowerSeries HField, ∃ BB K U₀ j₀ J E ℓ' h' : ℕ,
      ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
      constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ i j, X' i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, Y' i j = substXY φ (ent co.turn.xM) i j) ∧
      countedDivisor (substXY φ (ent co.turn.xM)) n e BB (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
      U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e BB J ∧
      k ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = k * ℓ ∧ H = E * h' ∧
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ i j, i + j ≤ n + a → substXY ψ (ent co.xM) i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, i + j ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) i j = substXY φ (ent co.turn.xM) i j) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) E ℓ' kk h'
        j₀ c' ∧
      (∀ r < J, ∀ i j, substXY φ (ent co.turn.xM) i j ≠ 0 → i + j ≤ n + r →
        E ∣ i ∧ E ∣ j) ∧
      (∀ v < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v) → -(e : ℤ) ≤ y →
        y + E + a + v ≤ n + e → y ≠ n → y + E ≠ n → y + a + v ≠ 0 → y + E + a + v ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a v (y + E) =
          tabZ (substXY ψ (ent co.xM)) n a v y) :=
  stop_of_anchored_profile_stop S.stopSetting Hm pre St ae e_lt k_le grid changed agreeX agreeY
    P oddP leastP prof visible

/-- **`eq:original-stop` at an off-grid positive primary.** The divisor is
the least period produced by the actual strip; the subsequent conditions are
the original-stop standing bounds and visible grid at that divisor. -/
theorem original_stop_of_pulse_off {F B : Diagram} {n e a H m Q t D q₀ p l L : ℕ}
    {W : ℤ → HField} [NeZero L] {co : Coequal F B (n + e)}
    (S : Boxes.Setting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (a0 : 0 < a) (ae : a ≤ e) (er : e < H + a) (off : ¬L ∣ H + a)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    {u v : ℕ} (uv : u + v = n + a) (ou : ¬L ∣ u) (ov : ¬L ∣ v) (ne : X u v ≠ 0) :
    ∃ k : ℕ, 1 < k ∧ k < L ∧ k ∣ L ∧ k ∣ n ∧ e < a + k ∧
      (k ≤ e →
        (∀ i j, Y i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j) →
        ∃ ℓ kk : ℕ, L = k * ℓ ∧ p = k * (ℓ * kk) ∧
        ∃ φ : PowerSeries HField, ∃ BB K U₀ j₀ J E ℓ' h' : ℕ,
        ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
        constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
        (∀ i j, i + j < n + a → substXY φ (ent co.xM) i j = X i j) ∧
        (∀ i j, i + j ≤ n + e → substXY φ (ent co.turn.xM) i j = Y i j) ∧
        countedDivisor (substXY φ (ent co.turn.xM)) n e BB (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
        U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e BB J ∧
        k ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = k * ℓ ∧ H = E * h' ∧
        constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
        (∀ i j, i + j ≤ n + a → substXY ψ (ent co.xM) i j = substXY φ (ent co.xM) i j) ∧
        (∀ i j, i + j ≤ n + (H + a) →
          substXY ψ (ent co.turn.xM) i j = substXY φ (ent co.turn.xM) i j) ∧
        StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q
          (J - 1) E ℓ' kk h' j₀ c' ∧
        (∀ r < J, ∀ i j, substXY φ (ent co.turn.xM) i j ≠ 0 → i + j ≤ n + r →
          E ∣ i ∧ E ∣ j) ∧
        (∀ w < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + w) → -(e : ℤ) ≤ y →
          y + E + a + w ≤ n + e → y ≠ n → y + E ≠ n → y + a + w ≠ 0 → y + E + a + w ≠ 0 →
          tabZ (substXY ψ (ent co.xM)) n a w (y + E) =
            tabZ (substXY ψ (ent co.xM)) n a w y)) := by
  obtain ⟨k, P, k1, kL, kd, kn, e_lt, odd, least, X', Y', changed, agreeX, agreeY, prof⟩ :=
    original_stop_pulse_off S Hm pre St a0 ae er off grid uv ou ov ne
  have : NeZero k := ⟨by omega⟩
  refine ⟨k, k1, kL, kd, kn, e_lt, ?_⟩
  intro k_le visible
  have vis' : ∀ i j, Y' i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j := by
    intro i j nonzero fit
    exact visible i j (by rwa [agreeY i j fit] at nonzero) fit
  obtain ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ,
    φ0, φ1, ex, ey, tail⟩ :=
    stop_of_anchored_profile S Hm pre St ae e_lt k_le grid changed agreeX agreeY
      P odd least prof vis'
  refine ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, ?_, ?_, tail⟩
  · intro i j fit
    rw [← ex i j]
    exact agreeX i j fit
  · intro i j fit
    rw [← ey i j]
    exact agreeY i j fit

end SkewExistenceAyb.OriginalStop
