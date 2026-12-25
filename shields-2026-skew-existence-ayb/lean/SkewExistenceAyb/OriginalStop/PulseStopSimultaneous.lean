/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.PulseStopAssembly

/-!
# The simultaneous-cost original pulse

At `L ∣ H+a`, the two excluded residues of the actual positive-excess strip
coincide.  They are exactly the simultaneous `L`-pairs; their actual values
are retained, and no anchor is imposed.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset Function SkewGluing SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Layers PowerSeries

/-- At a simultaneous cost the two physical exponents are on `L` together. -/
theorem simultaneous_pair_iff {L m n H a i j : ℕ}
    (Hm : m + H = n) (Lm : L ∣ m) (cost : L ∣ H + a) (ij : i + j = n + a) :
    L ∣ i ↔ L ∣ j := by
  have total : L ∣ i + j := by rw [ij, ← Hm, Nat.add_assoc]; exact dvd_add Lm cost
  constructor
  · intro hi
    exact (Nat.dvd_add_right hi).1 total
  · intro hj
    exact (Nat.dvd_add_left hj).1 total

/-- The two omitted cyclic residues are exactly one simultaneous physical class. -/
theorem simultaneous_excluded_iff {L m n H a : ℕ} (Hm : m + H = n)
    (Lm : L ∣ m) (cost : L ∣ H + a) (s : ℤ) :
    ((L : ℤ) ∣ (n : ℤ) - s) ↔ ((L : ℤ) ∣ s + a) := by
  have total : (L : ℤ) ∣ (n : ℤ) + a := by
    have z := dvd_add (Int.natCast_dvd_natCast.2 Lm) (Int.natCast_dvd_natCast.2 cost)
    convert z using 1
    push_cast
    omega
  constructor
  · intro h
    have z := dvd_sub total h
    rwa [show (n : ℤ) + a - (n - s) = s + a by ring] at z
  · intro h
    have z := dvd_sub total h
    rwa [show (n : ℤ) + a - (s + a) = n - s by ring] at z

/-- The two negative and positive blank arcs of the actual completion descend
to the same least-period cycle selected from its proper lift. -/
theorem completion_cycle_blanks {L n a e k : ℕ} [NeZero L] [NeZero k]
    (T : Strip HField L) (TA : T.A = n) (Tw : T.w = e) (Tσ : T.σ = a)
    (a0 : 0 < a) (kd : k ∣ L) (P : ZMod k → HField) (nz : T.F ≠ 0)
    (lift : ∀ s : ℤ, -(a : ℤ) < s → s < n → T.lift s = P s) :
    (∀ s : ℤ, -(e : ℤ) ≤ s → s ≤ -(a : ℤ) - 1 → P s = 0) ∧
    (∀ s : ℤ, 1 ≤ s → s ≤ (e : ℤ) - a → P s = 0) := by
  let red := ZMod.castHom kd (ZMod k)
  have readF : ∀ z : ZMod L, T.F z = P (red z) := by
    intro z
    have zs : (z.val : ℤ) < n := by
      have bound := T.bounds
      have zl := ZMod.val_lt z
      rw [TA] at bound
      omega
    have h := lift (z.val : ℤ) (by omega) zs
    unfold Strip.lift at h
    rw [ite_eq_left (by rw [Tσ, TA]; omega), Int.cast_natCast,
      ZMod.natCast_zmod_val] at h
    have arg : red z = (z.val : ZMod k) := by
      change ZMod.castHom kd (ZMod k) z = (z.val : ZMod k)
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [arg]
    simpa only [Int.cast_natCast] using h
  have readInt : ∀ s : ℤ, T.F s = P s := by
    intro s
    have h := readF (s : ZMod L)
    change T.F s = P (ZMod.castHom kd (ZMod k) (s : ZMod L)) at h
    simpa only [map_intCast] using h
  obtain ⟨_, _, _, _, period, _, _⟩ := positive_excess cyclicSeparation T
  obtain ⟨j, j1, jL, jd, jA, per, least, supp, negblank, posblank, small⟩ := period nz
  constructor
  · intro s lo hi
    rw [← readInt]
    exact negblank s (by rw [Tw]; exact lo) (by rw [Tσ]; exact hi)
  · intro s lo hi
    rw [← readInt]
    exact posblank s lo (by rw [Tw, Tσ]; exact hi)

/-- An odd least-period cycle with a blank of radius `w` needs two distinct
nonzero reflected levels beyond that blank. -/
theorem centered_odd_blank_size {k w : ℕ} [NeZero k] (P : ZMod k → HField)
    (k1 : 1 < k) (odd : ∀ z, P (-z) = -P z)
    (least : ∀ z, (∀ x, P (x + z) = P x) → z = 0)
    (blank : ∀ s : ℤ, 1 ≤ s → s ≤ w → P s = 0) :
    2 * w + 3 ≤ k := by
  by_contra hsize
  have zero_of_self : ∀ z, -z = z → P z = 0 := by
    intro z hz
    have h := odd z
    rw [hz] at h
    have h2 : (2 : HField) * P z = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have p0 : P 0 = 0 := zero_of_self 0 (by simp)
  have all : ∀ z : ZMod k, P z = 0 := by
    intro z
    have bound := ZMod.val_lt z
    have zcast : (z.val : ZMod k) = z := ZMod.natCast_zmod_val z
    by_cases z0 : z.val = 0
    · have : z = 0 := (ZMod.val_eq_zero z).1 z0
      rw [this, p0]
    by_cases low : z.val ≤ w
    · have b := blank (z.val : ℤ) (by omega) (by exact_mod_cast low)
      simpa only [Int.cast_natCast, zcast] using b
    by_cases high : k - z.val ≤ w
    · have p : 0 < k - z.val := by omega
      have b := blank ((k - z.val : ℕ) : ℤ) (by exact_mod_cast p) (by exact_mod_cast high)
      have neg : -((k - z.val : ℕ) : ZMod k) = z := by
        rw [Nat.cast_sub (by omega : z.val ≤ k), ZMod.natCast_self, zero_sub, neg_neg, zcast]
      have o := odd ((k - z.val : ℕ) : ZMod k)
      rw [neg] at o
      have b' : P ((k - z.val : ℕ) : ZMod k) = 0 := by
        simpa only [Int.cast_natCast] using b
      rw [b', neg_zero] at o
      exact o
    have twice : z.val + z.val = k := by omega
    have add0 : z + z = 0 := by
      rw [← zcast, ← Nat.cast_add, twice, ZMod.natCast_self]
    have self : -z = z := by linear_combination -add0
    exact zero_of_self z self
  have one : (1 : ZMod k) = 0 := least 1 fun z => by rw [all, all]
  have keq : k = 1 := Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 k).1 (by simpa using one))
  omega

/-- The actual positive-excess completion is a least-period profile at every
proper pair except the simultaneous pairs. The actual tables are unchanged. -/
theorem simultaneous_actual_profile {F B : Diagram} {n e a H m Q t D q₀ p l L : ℕ}
    {W : ℤ → HField} [NeZero L] {co : Coequal F B (n + e)}
    (S : Boxes.Setting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (a0 : 0 < a) (ae : a ≤ e) (cost : L ∣ H + a)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    {u v : ℕ} (uv : u + v = n + a) (ou : ¬L ∣ u) (ov : ¬L ∣ v) (ne : X u v ≠ 0) :
    ∃ k : ℕ, ∃ P : ZMod k → HField, 1 < k ∧ k < L ∧ k ∣ L ∧ k ∣ n ∧ k ∣ a ∧
      2 * (e - a) + 3 ≤ k ∧ e < a + k ∧
      (∀ z, P (-(a : ZMod k) - z) = -P z) ∧
      (∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0) ∧
      (∀ s : ℤ, -(e : ℤ) ≤ s → s ≤ -(a : ℤ) - 1 → P s = 0) ∧
      (∀ s : ℤ, 1 ≤ s → s ≤ (e : ℤ) - a → P s = 0) ∧
      (∀ s : ℤ, 0 < s + a → s < n →
        ¬((L : ℤ) ∣ (n : ℤ) - s ∧ (L : ℤ) ∣ s + a) → tabZ X n a 0 s = P s) ∧
      (∀ i j, i + j = n + a → (L ∣ i ↔ L ∣ j)) := by
  obtain ⟨T, TA, Tw, Tσ, TC, Tx, -⟩ := Boxes.actualStrip S pre St (σ := a) (by omega) (by omega) grid
  have nz := strip_nonzero_of_failure T TA (by simpa using Tw) Tσ ae Tx uv ou ov ne
  obtain ⟨k, P, k1, kL, kd, kn, small, odd, least, lift⟩ := completed_pulse_cycle T TA Tσ nz
  have e_lt : e < a + k := by rw [Tw, Tσ] at small; omega
  have : NeZero k := ⟨by omega⟩
  have ⟨negblank, posblank⟩ :=
    completion_cycle_blanks (e := e) T TA (by simpa using Tw) Tσ a0 kd P nz lift
  have km : k ∣ m := kd.trans St.profile.dvd_m
  have kH : k ∣ H := (Nat.dvd_add_right km).1 (Hm.symm ▸ kn)
  have ka : k ∣ a := (Nat.dvd_add_right kH).1 (kd.trans cost)
  have centered : ∀ z, P (-z) = -P z := by
    intro z
    have h := odd z
    rw [(ZMod.natCast_eq_zero_iff a k).2 ka, neg_zero, zero_sub] at h
    exact h
  have size : 2 * (e - a) + 3 ≤ k :=
    centered_odd_blank_size P k1 centered least (fun s lo hi => posblank s lo (by
      rw [Nat.cast_sub ae] at hi
      exact hi))
  refine ⟨k, P, k1, kL, kd, kn, ka, size, e_lt, odd, least, negblank, posblank, ?_, ?_⟩
  · intro s s0 sn nonsim
    have same := simultaneous_excluded_iff Hm St.profile.dvd_m cost s
    have one : ¬(L : ℤ) ∣ (n : ℤ) - s := fun h => nonsim ⟨h, same.1 h⟩
    have two : ¬(L : ℤ) ∣ s + a := fun h => nonsim ⟨same.2 h, h⟩
    have ne1 : (s : ZMod L) ≠ (T.A : ZMod L) := by
      rw [TA]
      intro eq
      apply one
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
      simpa only [Int.cast_natCast] using eq
    have ne2 : (s : ZMod L) ≠ -(T.σ : ZMod L) := by
      rw [Tσ]
      intro eq
      apply two
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      simp only [Int.cast_natCast] at eq
      rw [Int.cast_add, Int.cast_natCast, eq, neg_add_cancel]
    have reg := T.x_eq_F s (by rw [Tw]; omega) (by rw [TA]; omega) ne1 ne2
    have v : T.x s = T.lift s := by
      rw [Strip.lift, ite_eq_left (by rw [Tσ, TA]; omega)]
      exact reg
    rw [Tx] at v
    dsimp only at v
    rw [ite_eq_left (by omega : -(a : ℤ) < s ∧ s < n)] at v
    unfold tabZ zent
    rw [ite_eq_left (by omega), show (s + (a : ℤ) + ((0 : ℕ) : ℤ)).toNat = (s + a).toNat by omega]
    exact v.trans (lift s (by omega) sn)
  · intro i j sum
    exact simultaneous_pair_iff Hm St.profile.dvd_m cost sum

/-- **`eq:original-stop` at a simultaneous positive primary.** No new
normalization is applied and both original tables, including exceptional
simultaneous pairs, are represented by the returned substitution. -/
theorem original_stop_of_pulse_simultaneous {F B : Diagram} {n e a H m Q t D q₀ p l L : ℕ}
    {W : ℤ → HField} [NeZero L] {co : Coequal F B (n + e)}
    (S : Boxes.Setting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (a0 : 0 < a) (ae : a ≤ e) (cost : L ∣ H + a)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    {u v : ℕ} (uv : u + v = n + a) (ou : ¬L ∣ u) (ov : ¬L ∣ v) (ne : X u v ≠ 0) :
    ∃ k : ℕ, 1 < k ∧ k < L ∧ k ∣ L ∧ k ∣ n ∧ k ∣ a ∧
      2 * (e - a) + 3 ≤ k ∧ e < a + k ∧
      (k ≤ e →
        (∀ i j, Y i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j) →
        ∃ ℓ kk : ℕ, L = k * ℓ ∧ p = k * (ℓ * kk) ∧
        ∃ φ : PowerSeries HField, ∃ BB K U₀ j₀ J E ℓ' h' : ℕ,
        ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
        constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
        (∀ i j, X i j = substXY φ (ent co.xM) i j) ∧
        (∀ i j, Y i j = substXY φ (ent co.turn.xM) i j) ∧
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
  obtain ⟨k, P, k1, kL, kd, kn, ka, size, e_lt, odd, least, _, _, prof, _⟩ :=
    simultaneous_actual_profile S Hm pre St a0 ae cost grid uv ou ov ne
  have : NeZero k := ⟨by omega⟩
  refine ⟨k, k1, kL, kd, kn, ka, size, e_lt, ?_⟩
  intro k_le visible
  have Hpos : 0 < H := by have := S.lt; omega
  exact original_stop_of_stage S.pair S.entry S.leading Hm pre St Hpos ae e_lt grid P odd
    least prof visible k_le

end SkewExistenceAyb.OriginalStop
