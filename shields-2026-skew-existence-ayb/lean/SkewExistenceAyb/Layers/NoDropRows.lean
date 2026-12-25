/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.WholeLayer
import SkewExistenceAyb.Layers.WholeLayerLag
import SkewExistenceAyb.Layers.StoppedPower
import SkewExistenceAyb.Prefix.Inputs
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The rows below a vanishing principal square at `p = Q`

`NoDropRowsStatement` of `subsec:no-drop`, reduced to the vanishing of the physical rows `Q + l`,
`0 < l ≤ c`.  The changes of variable compose to one substitution, which the normalization at
`Q` forces to be the identity through order `c` once those rows vanish.  The natural drives which
give the rows are `NaturalDriveStatement`, proved in `OneShort/WiderItem.lean`.  The last step of a
drive, two distinct powers of one series, is `trivial_of_two_powers`.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Induction
  SkewExistenceAyb.Classification Finset
open PowerSeries (coeff)

/-- A substitution which is the identity through order `c + 1` moves no entry by at most `c`. -/
theorem powC_near {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) {c : ℕ}
    (triv : ∀ k, 1 ≤ k → k ≤ c + 1 → coeff k φ = if k = 1 then 1 else 0) {i p : ℕ}
    (h : i ≤ p + c) : powC φ i p = if i = p then 1 else 0 := by
  rcases lt_or_ge i p with hip | hip
  · rw [powC_of_lt h0 hip, if_neg (by omega)]
  obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.2 h0
  have v1 : (PowerSeries.X : PowerSeries HField) ^ (c + 1) ∣ v - 1 := by
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
    have e := triv (k + 1) (by omega) (by omega)
    rw [hv, PowerSeries.coeff_succ_X_mul] at e
    rw [map_sub, e, PowerSeries.coeff_one]
    simp
  have vp : (PowerSeries.X : PowerSeries HField) ^ (c + 1) ∣ v ^ p - 1 := by
    have := sub_dvd_pow_sub_pow v 1 p
    rw [one_pow] at this
    exact v1.trans this
  have key : coeff (i - p) (v ^ p - 1) = 0 := PowerSeries.X_pow_dvd_iff.1 vp _ (by omega)
  rw [map_sub, sub_eq_zero, PowerSeries.coeff_one] at key
  rw [powC, hv, mul_pow, PowerSeries.coeff_X_pow_mul', if_pos hip, key]
  by_cases e : i = p
  · rw [if_pos e, if_pos (by omega)]
  · rw [if_neg e, if_neg (by omega)]

/-- **The rows from the drives.**  If the rows of `X'` below `Q` and the rows `Q + l`,
`0 < l ≤ c`, vanish, and `φ` is the identity through order `c + 1`, then the box lists vanish at
`m - Q - l`. -/
theorem boxX_row_zero {X' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    (h0 : PowerSeries.constantCoeff φ = 0) {N m Q c : ℕ} (mN : m ≤ N) (cQ : c < Q)
    (triv : ∀ k, 1 ≤ k → k ≤ c + 1 → coeff k φ = if k = 1 then 1 else 0)
    (below : ∀ a < Q, ∀ j ≤ N, X' a j = 0)
    (rows : ∀ l, 1 ≤ l → l ≤ c → ∀ j ≤ N, X' (Q + l) j = 0)
    (u : ℕ) (l : ℤ) (l0 : 0 < l) (lc : l ≤ c) :
    boxX X' m φ u ((m : ℤ) - Q - l) = 0 := by
  unfold boxX
  split_ifs with h
  swap
  · rfl
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = l := ⟨l.toNat, by omega⟩
  rw [show ((m : ℤ) - ((m : ℤ) - Q - n)).toNat = Q + n by omega]
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  rw [mem_range] at hp hq
  have qN : q ≤ N := by omega
  rcases lt_trichotomy p Q with c' | c' | c'
  · rw [below p c' q qN, mul_zero]
  · rw [powC_near h0 triv (show Q + n ≤ p + c by omega), if_neg (by omega), zero_mul,
      zero_mul]
  · by_cases e : p = Q + n
    · rw [e, rows n (by omega) (by omega) q qN, mul_zero]
    · rw [powC_near h0 triv (show Q + n ≤ p + c by omega), if_neg (by omega), zero_mul,
        zero_mul]

theorem intList_cast (f : ℕ → HField) (i : ℕ) : intList f i = f i := by
  unfold intList
  rw [if_pos (by positivity), Int.toNat_natCast]

/-! ### Composing the changes of variable -/

theorem powC_subst {φ χ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (i a : ℕ) :
    powC (PowerSeries.subst φ χ) i a = ∑ p ∈ range (i + 1), powC φ i p * powC χ p a := by
  have hs : PowerSeries.HasSubst φ := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  rw [powC, ← PowerSeries.subst_pow hs, PowerSeries.coeff_subst' hs,
    finsum_eq_sum_of_support_subset _ (s := range (i + 1)) (fun d hd => ?_)]
  · exact sum_congr rfl fun d _ => by
      rw [smul_eq_mul, mul_comm]
      rfl
  · rw [mem_coe, mem_range]
    by_contra c
    refine hd ?_
    change _ • powC φ i d = 0
    rw [powC_of_lt h0 (by omega), smul_zero]

/-- Two substitutions in succession are the composite substitution. -/
theorem substXY_comp {φ χ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (hχ : PowerSeries.constantCoeff χ = 0) (M : ℕ → ℕ → HField) (i j : ℕ) :
    substXY φ (substXY χ M) i j = substXY (PowerSeries.subst φ χ) M i j := by
  have ext : ∀ p n : ℕ, p ≤ n → ∀ f : ℕ → HField,
      ∑ a ∈ range (p + 1), powC χ p a * f a = ∑ a ∈ range (n + 1), powC χ p a * f a := by
    intro p n hp f
    refine sum_subset (range_mono (by omega)) fun a _ ha => ?_
    rw [mem_range] at ha
    rw [powC_of_lt hχ (by omega), zero_mul]
  have inner : ∀ p ∈ range (i + 1), ∀ q ∈ range (j + 1), substXY χ M p q
      = ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1), powC χ p a * powC χ q b * M a b := by
    intro p hp q hq
    rw [mem_range] at hp hq
    have e : substXY χ M p q
        = ∑ a ∈ range (p + 1), powC χ p a * ∑ b ∈ range (q + 1), powC χ q b * M a b := by
      unfold substXY
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [e, ext p i (by omega)]
    refine sum_congr rfl fun a _ => ?_
    rw [ext q j (by omega), mul_sum]
    exact sum_congr rfl fun b _ => by ring
  have left : substXY φ (substXY χ M) i j = ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
      ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
        (powC φ i p * powC χ p a) * (powC φ j q * powC χ q b) * M a b := by
    change ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
      powC φ i p * powC φ j q * substXY χ M p q = _
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    rw [inner p hp q hq, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  have right : substXY (PowerSeries.subst φ χ) M i j = ∑ a ∈ range (i + 1),
      ∑ b ∈ range (j + 1), ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
        (powC φ i p * powC χ p a) * (powC φ j q * powC χ q b) * M a b := by
    unfold substXY
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [powC_subst h0, powC_subst h0, sum_mul_sum, sum_mul]
    exact sum_congr rfl fun p _ => by rw [sum_mul]
  rw [left, right]
  calc _ = ∑ p ∈ range (i + 1), ∑ a ∈ range (i + 1), ∑ q ∈ range (j + 1), ∑ b ∈ range (j + 1),
          (powC φ i p * powC χ p a) * (powC φ j q * powC χ q b) * M a b :=
        sum_congr rfl fun p _ => sum_comm
    _ = ∑ a ∈ range (i + 1), ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1), ∑ b ∈ range (j + 1),
          (powC φ i p * powC χ p a) * (powC φ j q * powC χ q b) * M a b := sum_comm
    _ = ∑ a ∈ range (i + 1), ∑ p ∈ range (i + 1), ∑ b ∈ range (j + 1), ∑ q ∈ range (j + 1),
          (powC φ i p * powC χ p a) * (powC φ j q * powC χ q b) * M a b :=
        sum_congr rfl fun a _ => sum_congr rfl fun p _ => sum_comm
    _ = _ := sum_congr rfl fun a _ => sum_comm

/-- The changes of variable compose to one substitution. -/
theorem changed_subst {X Y X' Y' : ℕ → ℕ → HField} (ch : Changed X Y X' Y') :
    ∃ Ψ : PowerSeries HField, PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
      ∀ i j, X' i j = substXY Ψ X i j := by
  induction ch with
  | refl =>
    exact ⟨PowerSeries.X, PowerSeries.constantCoeff_X, PowerSeries.coeff_one_X,
      fun i j => (substXY_X X i j).symm⟩
  | @step M _ θ r hr _ ih =>
    obtain ⟨Ψ, h0, h1, e⟩ := ih
    have s0 := constantCoeff_shift θ r
    have eM : M = substXY Ψ X := funext fun i => funext fun j => e i j
    have val : ∀ i a, powC (PowerSeries.subst (shift θ r) Ψ) i a
        = ∑ p ∈ range (i + 1), powC (shift θ r) i p * powC Ψ p a := powC_subst s0
    refine ⟨PowerSeries.subst (shift θ r) Ψ, ?_, ?_, fun i j => ?_⟩
    · have h := val 0 1
      rw [sum_range_one, show powC Ψ 0 1 = 0 from powC_of_lt h0 (by omega), mul_zero] at h
      rwa [powC, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    · have h := val 1 1
      rw [sum_range_succ, sum_range_one, show powC Ψ 0 1 = 0 from powC_of_lt h0 (by omega),
        mul_zero, zero_add, powC_self s0 (coeff_one_shift θ hr), one_mul] at h
      simp only [powC, pow_one] at h
      rw [h, h1]
    · rw [eM, substXY_comp s0 h0]

/-- The normalization at `Q`, with the physical entries at those positions zero, forces the
substitution to be the identity through order `c`. -/
theorem trivial_of_normalized {M : ℕ → ℕ → HField} {Ψ : PowerSeries HField}
    (h0 : PowerSeries.constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1) {m Q c : ℕ} (cQ : c < Q)
    (Qm : Q ≤ m) (below : ∀ i j, i + j < m → M i j = 0) (act : M (m - Q) Q ≠ 0)
    (grid : ∀ u, 0 < u → u ≤ c → M (m - Q - u) (Q + u) = 0)
    (phys : ∀ u, 0 < u → u ≤ c → M (m - Q) (Q + u) = 0)
    (norm : ∀ u, 0 < u → u ≤ c → substXY Ψ M (m - Q) (Q + u) = 0) :
    ∀ k, 1 ≤ k → k ≤ c + 1 → coeff k Ψ = if k = 1 then 1 else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro k1 kc
    by_cases e : k = 1
    · rw [if_pos e, e, h1]
    rw [if_neg e]
    obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
    have u0 : 0 < u := by omega
    have uc : u ≤ c := by omega
    have h := substXY_fresh (φ := Ψ) (ψ := PowerSeries.X) h0 PowerSeries.constantCoeff_X h1
      PowerSeries.coeff_one_X (r := u) (by omega) (δ := coeff (u + 1) Ψ)
      (fun j hj => by
        rcases Nat.eq_zero_or_pos j with rfl | j0
        · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
            PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, PowerSeries.constantCoeff_X]
        rw [ih j (by omega) j0 (by omega), PowerSeries.coeff_X])
      (by rw [PowerSeries.coeff_X, if_neg (by omega), zero_add])
      (M := M) (m := m) (Q := Q) Qm below (fun _ => grid u u0 uc)
    rw [norm u u0 uc, substXY_X, phys u u0 uc, sub_zero] at h
    have Q0 : (Q : HField) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rcases mul_eq_zero.1 h.symm with h | h
    · exact (mul_eq_zero.1 h).resolve_right Q0
    · exact absurd h act

/-! ### The two powers -/

/-- **Two distinct powers of one series** (`subsec:natural-heads`, by `lem:first-coefficient`).
If two words have inputs `T U` and `T^q U` through `s`, `q ≥ 2`, where `U` is the input of a
word, then `T = 1` through `s`. -/
theorem trivial_of_two_powers {A W W' : Diagram} (hA : IsConnectedSkew A)
    (hW : IsConnectedSkew W) (hW' : IsConnectedSkew W') (T : PowerSeries HField)
    (T0 : coeff 0 T = 1) (q s : ℕ) (hq : 2 ≤ q) (sA : s < span A) (sW : s < span W)
    (sW' : s < span W') (one : ∀ k ≤ s, uA hW k = coeff k (T * uS hA))
    (two : ∀ k ≤ s, uA hW' k = coeff k (T ^ q * uS hA)) :
    ∀ k, 0 < k → k ≤ s → coeff k T = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro k0 ks
    have T0' : PowerSeries.constantCoeff T = 1 := by
      rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have low : PowerSeries.X ^ k ∣ T - 1 := by
      refine PowerSeries.X_pow_dvd_iff.2 fun j hj => ?_
      rw [map_sub, PowerSeries.coeff_one]
      split_ifs with e
      · rw [e, T0, sub_self]
      · rw [ih j hj (by omega) (by omega), sub_zero]
    -- the first terms of `T U - U` and `T^q U - U`
    have first : ∀ n : ℕ, (∀ j < k, coeff j (T ^ n * uS hA) = coeff j (uS hA)) ∧
        coeff k (T ^ n * uS hA) - coeff k (uS hA) = n * coeff k T := by
      intro n
      have dn : PowerSeries.X ^ k ∣ T ^ n - 1 := by
        have := sub_dvd_pow_sub_pow T 1 n
        rw [one_pow] at this
        exact low.trans this
      have lown : ∀ j < k, coeff j (T ^ n - 1) = 0 := PowerSeries.X_pow_dvd_iff.1 dn
      have split : T ^ n * uS hA - uS hA = (T ^ n - 1) * uS hA := by ring
      constructor
      · intro j hj
        rw [← sub_eq_zero, ← map_sub, split]
        exact coeff_mul_eq_zero_below (a := k) (b := 0) lown (fun _ h => absurd h (by omega)) j
          (by omega)
      have top : coeff k (T ^ n - 1) = n * coeff k T := by
        have sq : ∀ n : ℕ, PowerSeries.X ^ (k + 1) ∣ T ^ n - 1 - (n : PowerSeries HField) * (T - 1)
            := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            have e : T ^ (n + 1) - 1 - ((n + 1 : ℕ) : PowerSeries HField) * (T - 1)
                = (T ^ n - 1 - (n : PowerSeries HField) * (T - 1)) * T
                  + (n : PowerSeries HField) * ((T - 1) * (T - 1)) := by
              rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
            rw [e]
            refine dvd_add (ihn.mul_right _) (Dvd.dvd.mul_left ?_ _)
            have := mul_dvd_mul low low
            rw [← pow_add] at this
            exact (pow_dvd_pow _ (by omega)).trans this
        have h := PowerSeries.X_pow_dvd_iff.1 (sq n) k (by omega)
        rw [map_sub, sub_eq_zero] at h
        rw [h, ← map_natCast (PowerSeries.C (R := HField)), PowerSeries.coeff_C_mul, map_sub,
          PowerSeries.coeff_one, if_neg (by omega), sub_zero]
      have u0 : PowerSeries.constantCoeff (uS hA) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
      have rest : coeff k ((T ^ n - 1) * (uS hA - 1)) = 0 :=
        coeff_mul_eq_zero_below (a := k) (b := 1) lown (fun j hj => by
          rw [show j = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, u0,
            map_one, sub_self]) k (by omega)
      rw [mul_sub, mul_one, map_sub, sub_eq_zero] at rest
      rw [← map_sub, split, rest, top]
    have a1 := first 1
    rw [pow_one, Nat.cast_one, one_mul] at a1
    have aq := first q
    have coeffA : ∀ j, coeff j (uS hA) = uA hA j := fun j => by rw [uS, PowerSeries.coeff_mk]
    refine coeff_of_ratio (s := k) hA hW hA hW' (by omega) (by omega) (by omega) (by omega)
      (fun j hj => ?_) (fun j hj => ?_) (x := coeff k T) (q := q) hq ?_ ?_
    · rw [one j (by omega), a1.1 j hj, coeffA]
    · rw [two j (by omega), aq.1 j hj, coeffA]
    · rw [one k ks, ← coeffA]
      exact a1.2
    · rw [two k ks, ← coeffA]
      exact aq.2

/-! ### The reduction -/

/-- **The natural drives at `p = Q`** (`subsec:natural-heads`, `lem:stopped-power`): under the
hypotheses of `NoDropRowsStatement` and the vanishing principal square through `c < Q`, the
physical rows `Q + l`, `0 < l ≤ c`, vanish.  Proved as `OneShort.naturalDrive`. -/
def NaturalDriveStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t q₀ : ℕ),
      m < N → n ≤ m → TwoReadingsLose F B → Entry h m n Q t Q q₀ →
      (∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0) →
      ∀ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField),
        Changed (ent h.xM) (ent h.turn.xM) X' Y' →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0) →
        PowerSeries.constantCoeff φ = 0 → PowerSeries.coeff 1 φ = 1 →
        AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
          AddSubgroup.zmultiples (Q : ℤ) →
        (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) →
        ∀ c < Q,
          (∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ c → (Q : ℤ) ≤ i → i + u ≤ (m : ℤ) - Q →
            boxX X' m φ u i = 0) →
          ∀ l, 1 ≤ l → l ≤ c → ∀ j ≤ N, ent h.xM (Q + l) j = 0

/-- `NoDropRowsStatement` from the natural drives. -/
theorem noDropRows_of_drive (drive : NaturalDriveStatement) : NoDropRowsStatement := by
  intro N FM OB F B pair h m n Q t q₀ mN nm lose data interior X' Y' φ ch low h0 h1 sub norm
    c cQ square u l l0 lc
  have cQ' : c < Q := by exact_mod_cast cQ
  have rows := drive N FM OB F B pair h m n Q t q₀ mN nm lose data interior X' Y' φ ch low h0
    h1 sub norm c cQ' square
  -- the changes of variable and `φ` are one substitution of the physical matrix
  obtain ⟨Ψ₀, a0, a1, eX⟩ := changed_subst ch
  set Ψ := PowerSeries.subst φ Ψ₀ with hΨ
  have comp : ∀ i j, substXY φ X' i j = substXY Ψ (ent h.xM) i j := fun i j => by
    have e : X' = substXY Ψ₀ (ent h.xM) := funext fun i => funext fun j => eX i j
    rw [e, substXY_comp h0 a0]
  have val : ∀ i a, powC Ψ i a = ∑ p ∈ range (i + 1), powC φ i p * powC Ψ₀ p a := powC_subst h0
  have Ψ0 : PowerSeries.constantCoeff Ψ = 0 := by
    have h := val 0 1
    rw [sum_range_one, show powC Ψ₀ 0 1 = 0 from powC_of_lt a0 (by omega), mul_zero] at h
    rwa [powC, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  have Ψ1 : coeff 1 Ψ = 1 := by
    have h := val 1 1
    rw [sum_range_succ, sum_range_one, show powC Ψ₀ 0 1 = 0 from powC_of_lt a0 (by omega),
      mul_zero, zero_add, powC_self h0 h1, one_mul] at h
    simp only [powC, pow_one] at h
    rw [h, a1]
  -- the rows below the lag `Q` vanish
  obtain ⟨D, -, -, hu, hune, below, -⟩ := h.exists_pivot_row cutWindow pair.not_same
  have e : D = Q := by
    rcases lt_trichotomy D Q with c' | c' | c'
    · exact absurd (data.lag_eq D c') hune
    · exact c'
    · exact absurd (hu Q c') data.lag_ne
  -- the active site `Q`
  have act : ent h.xM (m - Q) Q ≠ 0 := by
    rw [h.ent_skew]
    exact neg_ne_zero.2 data.activeX
  have Qm : 2 * Q ≤ m := by
    obtain ⟨a, a1, a2, -⟩ := interior
    omega
  have mdvd : Q ∣ m := by
    have mem : (Q : ℤ) ∈ AddSubgroup.zmultiples (Q : ℤ) := AddSubgroup.mem_zmultiples _
    have h2 : ((m - Q : ℕ) : ℤ) ∈ AddSubgroup.zmultiples (Q : ℤ) := by
      rw [← sub]
      refine AddSubgroup.subset_closure ?_
      rw [Function.mem_support, intList_cast, diagList, if_pos (by omega),
        show m - (m - Q) = Q by omega]
      exact act
    have h3 : Q ∣ m - Q := Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 h2)
    have := Nat.dvd_add h3 (dvd_refl Q)
    rwa [show m - Q + Q = m by omega] at this
  have vX : ∀ i j, i + j < m → ent h.xM i j = 0 := by
    intro i j hij
    exact data.vX i j (by omega) (by omega) hij
  have triv := trivial_of_normalized Ψ0 Ψ1 cQ' (show Q ≤ m by omega) vX act
    (fun u u0 uc => by
      by_contra hne
      have mem : ((m - Q - u : ℕ) : ℤ) ∈ AddSubgroup.zmultiples (Q : ℤ) := by
        rw [← sub]
        refine AddSubgroup.subset_closure ?_
        rw [Function.mem_support, intList_cast, diagList, if_pos (by omega),
          show m - (m - Q - u) = Q + u by omega]
        exact hne
      have h1 : Q ∣ m - Q - u := Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 mem)
      have h2 := Nat.dvd_sub (Nat.dvd_sub mdvd (dvd_refl Q)) h1
      rw [show m - Q - (m - Q - u) = u by omega] at h2
      exact absurd (Nat.le_of_dvd u0 h2) (by omega))
    (fun u u0 uc => by
      rw [h.ent_skew, rows u u0 uc (m - Q) (by omega), neg_zero])
    (fun u u0 uc => by
      rw [← comp]
      exact norm u u0 (by omega))
  have box := boxX_row_zero Ψ0 (X' := ent h.xM) mN.le cQ' triv (e ▸ below) rows u l l0 lc
  have same : boxX X' m φ u ((m : ℤ) - Q - l) = boxX (ent h.xM) m Ψ u ((m : ℤ) - Q - l) := by
    unfold boxX
    split_ifs
    · exact comp _ _
    · rfl
  rw [same]
  exact box

end SkewExistenceAyb.Layers
