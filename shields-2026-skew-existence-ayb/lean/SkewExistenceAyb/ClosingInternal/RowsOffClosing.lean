/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Domains

/-!
# The ordered subtraction off the closing column

`rows_off_closing`: as `rows_of_orientation`, with `eq:shorter-response` asked only off the closing
column.  On that column the second multiplier `P_u(x + c mod D - e) + P_u(h)` vanishes by the
skewness of the lists.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' e b c d D D' p p' : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- **The ordered subtraction at one site and step**, in the form of `RowEquations`.  `resp` is the
family of responses: `higher` puts an entry of reach larger than `c mod D` on `D'`, and `shorter`
(`eq:shorter-response`) splits a shorter entry into two responses. -/
theorem rows_off_closing [NeZero b] {Q : ℕ → ZMod b → HField} {ι : Type*}
    {resp : ι → ℕ → HField} (hQ : SlabLists b d c e Q)
    (S : SlabDomains h h' hreach hreach' b c (D + (c - c % D)) (2 * b) p p' Q)
    (free : ∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      (h.board e hreach).arm u (l - c) = -Q u ((c : ZMod b) - e) ∧
      (h'.board e hreach').arm u (l' - c) = -Q u ((c : ZMod b) - e))
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    (phase : ((p + 1 : ℕ) : ZMod b) = 0) (phase' : ((p' + 1 : ℕ) : ZMod b) = 0)
    (cb : c < b) (Db : D ∣ b) (DD' : D ∣ D') (ltD : D < b) (heD : e < D) (eρ : e ≤ c % D)
    (higher : ∀ i j : ℤ, -(b : ℤ) ≤ i → i < 3 * b → (c % D : ℕ) < j - i → j - i ≤ c →
      winDiff h h' hreach hreach' p p' i j ≠ 0 → (D' : ℤ) ∣ i ∧ (D' : ℤ) ∣ c - j)
    (shorter : ∀ (i j : ℤ) (a : ℕ), a < D → j + a = i + (c % D : ℕ) → 0 ≤ i → i < 3 * b →
      ¬(D : ℤ) ∣ i → ¬(b : ℤ) ∣ c - j →
      winDiff h h' hreach hreach' p p' i j ≠ 0 → (i % D).toNat ≤ a ∧
        (0 < (i % D).toNat → ∃ y, resp y (i % D).toNat ≠ 0) ∧
        (0 < a - (i % D).toNat → ∃ y, resp y (a - (i % D).toNat) ≠ 0))
    {x k : ℕ} (x0 : 0 < x) (xb : x < b) (Dx : D ∣ x) (xa : x ≠ c - c % D) (hk : k < D)
    {r : ℕ → HField}
    (hr : ∀ u ≤ k, winDiff h h' hreach hreach' p p' ((x : ℤ) + k - u) ((x : ℤ) + (c % D : ℕ))
      = r (k - u)) :
    ∃ (μ : ℕ) (z : ℕ → HField) (m : ℕ → ZMod b → HField),
      ((c % D : ℕ) : ℤ) - e ≤ μ ∧
      (∀ u ≤ k, z u = r (k - u)) ∧
      (∀ u < b, k < u → z u ≠ 0 → (D' : ℤ) ∣ (x : ℤ) + k - u) ∧
      (∀ u ≤ k, ∀ s : ZMod b, m u s ≠ 0 →
        (s + (k : ZMod b)).val % D + (-s - (u : ZMod b)).val % D = k - u ∧
        (0 < (s + (k : ZMod b)).val % D → ∃ y, resp y ((s + (k : ZMod b)).val % D) ≠ 0) ∧
        (0 < (-s - (u : ZMod b)).val % D → ∃ y, resp y ((-s - (u : ZMod b)).val % D) ≠ 0)) ∧
      (∀ s : ZMod b, s + (k : ZMod b) ∉ H b D →
        (∀ j, j + μ ≤ k → s ≠ ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b)) →
        0 = firstSum Q z (fun u => (x : ZMod b) + k - u) s
          + ∑ u ∈ range (k + 1),
              m u s * (Q u ((x : ZMod b) + ((c % D : ℕ) : ZMod b) - e) + Q u s)) := by
  classical
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have D0 : 0 < D := by omega
  have ρD : c % D < D := Nat.mod_lt _ D0
  set ρ := c % D with hρ
  have DD : 2 * D ≤ b := by
    obtain ⟨q, hq⟩ := Db
    rcases q with _ | _ | q
    · omega
    · omega
    rw [hq, mul_comm 2 D]
    exact Nat.mul_le_mul_left D (by omega)
  set Δ := winDiff h h' hreach hreach' p p' with hΔ
  set arc : ZMod b → Prop := fun s => s + (k : ZMod b) ∉ H b D ∧
    ∀ j, j + (ρ - e) ≤ k → s ≠ (((ρ : ℤ) - e - k + j : ℤ) : ZMod b) with harc
  have row : ∀ s, arc s → ∃ t : ℕ, (t : ZMod b) = s + e ∧ e < t ∧ t + k < b + ρ ∧
      0 = ∑ u ∈ range b,
        (Δ ((x : ℤ) + k - u) ((x : ℤ) + ρ) * (Q u (s + ((x : ZMod b) + k - u)) - Q u s)
          + Δ ((x : ℤ) + k + t - e) ((x : ℤ) + k + t - e + ρ - k + u)
            * (Q u ((x : ZMod b) + ρ - e) + Q u s)) := by
    intro s hs
    have hI : s + x + k ≠ 0 := by
      intro z
      refine hs.1 ?_
      have : s + (k : ZMod b) = -(x : ZMod b) := by linear_combination z
      rw [this]
      exact neg_mem ((mem_H_nat Db x).2 Dx)
    exact corner_row hQ S (by omega) free letters phase phase' cb Db ltD heD eρ x0 xb Dx xa hk
      hI hs.2
  choose τ τres τe τb τrow using row
  set z : ℕ → HField := fun u => Δ ((x : ℤ) + k - u) ((x : ℤ) + ρ) with hz
  set m : ℕ → ZMod b → HField := fun u s =>
    if hs : arc s ∧ s + (x : ZMod b) + (ρ : ℕ) + u ≠ c then
      Δ ((x + k + τ s hs.1 - e : ℕ) : ℤ) (((x + k + τ s hs.1 - e : ℕ) : ℤ) + ρ - k + u)
    else 0 with hm
  -- the row residue of the second entry
  have res : ∀ (s : ZMod b) (hs : arc s),
      ((x + k + τ s hs - e : ℕ) : ZMod b) = s + x + k := by
    intro s hs
    have := τe s hs
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, τres s hs]
    ring
  refine ⟨ρ - e, z, m, by omega, fun u hu => hr u hu, fun u ub ku ne => ?_,
    fun u uk s ne => ?_, fun s hs0 hs1 => ?_⟩
  · by_cases far : (c : ℤ) < ((x : ℤ) + ρ) - ((x : ℤ) + k - u)
    · exact absurd (winDiff_high S cb phase phase' far (by omega) (by omega)) ne
    exact (higher _ _ (by omega) (by omega) (by omega) (by omega) ne).1
  · by_cases hs' : arc s ∧ s + (x : ZMod b) + (ρ : ℕ) + u ≠ c
    swap
    · exact absurd (dite_eq_right hs') ne
    have hs := hs'.1
    have em : m u s = Δ ((x + k + τ s hs - e : ℕ) : ℤ)
        (((x + k + τ s hs - e : ℕ) : ℤ) + ρ - k + u) := dite_eq_left hs'
    rw [em] at ne
    have Ie := res s hs
    have Ib : x + k + τ s hs - e < 3 * b := by
      have := τb s hs
      omega
    have Ioff : ¬(D : ℤ) ∣ ((x + k + τ s hs - e : ℕ) : ℤ) := by
      intro dv
      refine hs.1 ?_
      have m1 : ((x + k + τ s hs - e : ℕ) : ZMod b) ∈ H b D :=
        (mem_H_nat Db _).2 (Int.natCast_dvd_natCast.1 dv)
      have := sub_mem m1 ((mem_H_nat Db x).2 Dx)
      rwa [Ie, show s + (x : ZMod b) + k - x = s + k by ring] at this
    have Jc : ¬(b : ℤ) ∣ c - (((x + k + τ s hs - e : ℕ) : ℤ) + ρ - k + u) := by
      intro dv
      refine hs'.2 ?_
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 dv
      rw [Int.cast_sub, Int.cast_add, Int.cast_sub, Int.cast_add, Int.cast_natCast,
        Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Ie] at h0
      linear_combination -h0
    have H := shorter _ _ (k - u) (by omega) (by omega) (by omega) (by omega) Ioff Jc ne
    generalize x + k + τ s hs - e = I at H Ie
    have imod : ((I : ℤ) % (D : ℤ)).toNat = I % D := by
      rw [← Int.natCast_emod, Int.toNat_natCast]
    rw [imod] at H
    set π := ZMod.castHom Db (ZMod D) with hπ
    have πval : ∀ v : ZMod b, ((v.val : ℕ) : ZMod D) = π v := fun v => by
      conv_rhs => rw [← ZMod.natCast_zmod_val v]
      rw [map_natCast]
    have πx : (x : ZMod D) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Dx
    have πI : (I : ZMod D) = π s + k := by
      have := congrArg π Ie
      rwa [map_natCast, map_add, map_add, map_natCast, map_natCast, πx, add_zero] at this
    have first : (s + (k : ZMod b)).val % D = I % D := by
      refine (CharP.natCast_eq_natCast (ZMod D) D).1 ?_
      rw [πval, map_add, map_natCast, πI]
    have second : (-s - (u : ZMod b)).val % D = k - u - I % D := by
      have : (((-s - (u : ZMod b)).val : ℕ) : ZMod D) = ((k - u - I % D : ℕ) : ZMod D) := by
        rw [πval, map_sub, map_neg, map_natCast, Nat.cast_sub H.1, Nat.cast_sub uk,
          ZMod.natCast_mod, πI]
        ring
      exact Eq.trans ((CharP.natCast_eq_natCast (ZMod D) D).1 this) (Nat.mod_eq_of_lt (by omega))
    rw [first, second]
    exact ⟨by omega, H.2.1, H.2.2⟩
  · have hs : arc s := ⟨hs0, hs1⟩
    have eq := τrow s hs
    rw [sum_add_distrib] at eq
    have e1 : ∑ u ∈ range b,
        Δ ((x : ℤ) + k - u) ((x : ℤ) + ρ) * (Q u (s + ((x : ZMod b) + k - u)) - Q u s)
          = firstSum Q z (fun u => (x : ZMod b) + k - u) s := rfl
    have cast : ((x : ℤ) + k + τ s hs - e) = ((x + k + τ s hs - e : ℕ) : ℤ) := by
      have := τe s hs
      omega
    have e2 : ∑ u ∈ range b,
        Δ ((x : ℤ) + k + τ s hs - e) ((x : ℤ) + k + τ s hs - e + ρ - k + u)
          * (Q u ((x : ZMod b) + ρ - e) + Q u s)
        = ∑ u ∈ range (k + 1), m u s * (Q u ((x : ZMod b) + ρ - e) + Q u s) := by
      have mult : ∀ u < b, s + (x : ZMod b) + (ρ : ℕ) + u = c →
          Q u ((x : ZMod b) + ρ - e) + Q u s = 0 := by
        intro u ub eq
        have r0 : (((c : ℤ) - e : ℤ) : ZMod b) = c - e := by push_cast; ring
        have es : s = (((c : ℤ) - e : ℤ) : ZMod b) - u - ((x : ZMod b) + ρ - e) := by
          rw [r0]
          linear_combination eq
        rcases Nat.eq_zero_or_pos u with rfl | u0
        · rw [es, Nat.cast_zero, sub_zero, hQ.lead_skew, add_neg_cancel]
        rw [es, hQ.skew u _ u0 ub, add_neg_cancel]
        rintro ⟨-, col⟩
        rw [r0] at col
        have e1 : (((x + ρ : ℕ)) : ZMod b) = (c : ZMod b) := by
          push_cast
          linear_combination col
        rw [CharP.natCast_eq_natCast (ZMod b) b] at e1
        have ρc : ρ ≤ c := hρ ▸ Nat.mod_le _ _
        have h1 : (x + ρ) % b = c := Eq.trans e1 (Nat.mod_eq_of_lt cb)
        have h2 := Nat.div_add_mod (x + ρ) b
        have h3 : (x + ρ) / b < 2 := Nat.div_lt_of_lt_mul (by omega)
        rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h4 | h4
        · rw [Nat.lt_one_iff.1 h4] at h2
          omega
        · rw [h4] at h2
          have Dc : D ∣ c - ρ := hρ ▸ Nat.dvd_sub_mod c
          have : D ∣ b + (c - ρ) - x := Nat.dvd_sub (dvd_add Db Dc) Dx
          have e2 : b + (c - ρ) - x = 0 := by omega
          omega
      have em : ∀ u < b, m u s * (Q u ((x : ZMod b) + (ρ : ℕ) - e) + Q u s)
          = Δ ((x : ℤ) + k + τ s hs - e) ((x : ℤ) + k + τ s hs - e + ρ - k + u)
            * (Q u ((x : ZMod b) + (ρ : ℕ) - e) + Q u s) := by
        intro u ub
        by_cases q : s + (x : ZMod b) + (ρ : ℕ) + u = c
        · rw [mult u ub q, mul_zero, mul_zero]
        · rw [cast]
          exact congrArg (· * _) (dite_eq_left (show arc s ∧ _ from ⟨hs, q⟩))
      rw [sum_congr rfl fun u hu => (em u (by rw [mem_range] at hu; omega))]
      refine (sum_subset (range_mono (show k + 1 ≤ b by omega)) fun u hu hu' => ?_).symm
      rw [mem_range] at hu hu'
      suffices Δ ((x : ℤ) + k + τ s hs - e) ((x : ℤ) + k + τ s hs - e + ρ - k + u) = 0 by
        rw [this, zero_mul]
      by_contra ne
      -- the row of this entry is off `D`
      have off : ¬(D : ℤ) ∣ ((x + k + τ s hs - e : ℕ) : ℤ) := by
        intro dv
        refine hs0 ?_
        have m1 : ((x + k + τ s hs - e : ℕ) : ZMod b) ∈ H b D :=
          (mem_H_nat Db _).2 (Int.natCast_dvd_natCast.1 dv)
        have := sub_mem m1 ((mem_H_nat Db x).2 Dx)
        rwa [res s hs, show s + (x : ZMod b) + k - x = s + k by ring] at this
      rw [cast] at ne
      by_cases far : (c : ℤ) < (ρ : ℤ) - k + u
      · refine ne (winDiff_high S cb phase phase' (by omega) (by omega) ?_)
        have bound := τb s hs
        have : ρ ≤ c := hρ ▸ Nat.mod_le _ _
        omega
      have Ib : x + k + τ s hs - e < 3 * b := by
        have := τb s hs
        have : ρ ≤ c := hρ ▸ Nat.mod_le _ _
        omega
      exact off ((Int.natCast_dvd_natCast.2 DD').trans
        (higher _ _ (by omega) (by omega) (by omega) (by omega) ne).1)
    rw [← e2, ← e1]
    exact eq

end SkewExistenceAyb.ClosingInternal
