/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Rows

/-!
# The internal comparisons from two domains (`subsec:refine-column`)

* `winDiff_high`: entries of reach larger than `c` agree.
* `rows_of_orientation`: the data of `RowEquations` at one site and step, in one orientation.
* `ShorterResponse`, `two_residues`: `eq:shorter-response` for the pair and its turn.
* `DomainInputs`, `internal_vanish_of_domains`: the difference of the compared windows vanishes at
  `0 < i ≤ j < c` and `c < i ≤ j < b`.

Both orientations use windows of length `2b` for the distance to the ends.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' e b c d D D' p p' : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- **`eq:shorter-response`**, one side, in residue form: near the windows, a nonzero entry on a
row off `D` at reach `c mod D - a` has `i mod D ≤ a`, and `i mod D` is a response. -/
def ShorterResponse (b c D : ℕ) (Δ : ℤ → ℤ → HField) {ι : Type*} (resp : ι → ℕ → HField) :
    Prop :=
  ∀ (i j : ℤ) (a : ℕ), a < D → j + a = i + (c % D : ℕ) → -(3 * b : ℤ) ≤ i → i < 3 * b →
    ¬(D : ℤ) ∣ i → Δ i j ≠ 0 → (i % D).toNat ≤ a ∧ ∃ y, resp y (i % D).toNat ≠ 0

theorem turned_turned (m : ℕ) (Δ : ℤ → ℤ → HField) : turned m (turned m Δ) = Δ := by
  funext i j
  simp [turned]

/-- The one-sided statements for `Δ` and its turn give both least residues of an entry.  The turn
is about `m / 2` with `m ≡ c mod D`, `c ≤ m ≤ b + c`. -/
theorem two_residues {Δ : ℤ → ℤ → HField} {ι : Type*} {resp : ι → ℕ → HField} {m : ℕ}
    (cb : c < b) (D0 : 0 < D) (DD : 2 * D ≤ b) (cm : c ≤ m) (mb : m ≤ b + c)
    (Dm : (D : ℤ) ∣ (m : ℤ) - (c % D : ℕ))
    (one : ShorterResponse b c D Δ resp) (other : ShorterResponse b c D (turned m Δ) resp) :
    ∀ (i j : ℤ) (a : ℕ), a < D → j + a = i + (c % D : ℕ) → 0 ≤ i → i < 3 * b →
      ¬(D : ℤ) ∣ i → Δ i j ≠ 0 → (i % D).toNat ≤ a ∧
        (0 < (i % D).toNat → ∃ y, resp y (i % D).toNat ≠ 0) ∧
        (0 < a - (i % D).toNat → ∃ y, resp y (a - (i % D).toNat) ≠ 0) := by
  intro i j a aD ha i0 ib off ne
  have ρc : c % D ≤ c := Nat.mod_le _ _
  have ρD : c % D < D := Nat.mod_lt _ D0
  obtain ⟨le, r1⟩ := one i j a aD ha (by omega) ib off ne
  refine ⟨le, fun _ => r1, fun q => ?_⟩
  have DZ : (D : ℤ) ≠ 0 := by omega
  have n0 := Int.emod_nonneg i DZ
  have md : ((m : ℤ) - j) % D = (a - (i % D).toNat : ℕ) := by
    have modeq : (m : ℤ) - j ≡ ((a - (i % D).toNat : ℕ) : ℤ) [ZMOD D] := by
      refine Int.modEq_iff_dvd.2 ?_
      have e1 : ((a - (i % D).toNat : ℕ) : ℤ) - ((m : ℤ) - j)
          = D * (i / D) - ((m : ℤ) - (c % D : ℕ)) := by
        have := Int.emod_add_mul_ediv i D
        omega
      rw [e1]
      exact dvd_sub (dvd_mul_right _ _) Dm
    exact modeq.eq.trans (Int.emod_eq_of_lt (by omega) (by omega))
  have off' : ¬(D : ℤ) ∣ (m : ℤ) - j := fun dv => by
    rw [Int.emod_eq_zero_of_dvd dv] at md
    omega
  have e : turned m Δ ((m : ℤ) - j) ((m : ℤ) - i) = Δ i j := by simp [turned]
  have back := other ((m : ℤ) - j) ((m : ℤ) - i) a aD (by omega) (by omega) (by omega) off'
    (by rwa [e])
  rw [md, Int.toNat_natCast] at back
  exact back.2

/-- Entries of reach larger than `c` agree between the two compared windows. -/
theorem winDiff_high {n : ℕ} {Q : ℕ → ZMod b → HField}
    (S : SlabDomains h h' hreach hreach' b c n (2 * b) p p' Q) (cb : c < b)
    (phase : ((p + 1 : ℕ) : ZMod b) = 0) (phase' : ((p' + 1 : ℕ) : ZMod b) = 0)
    {i j : ℤ} (reach : (c : ℤ) < j - i) (low : -(2 * b : ℤ) ≤ i) (high : i ≤ 2 * b + c) :
    winDiff h h' hreach hreach' p p' i j = 0 := by
  have l0 := S.low
  have l0' := S.low'
  have r0 := S.room
  have r0' := S.room'
  have H := ent_high_eq (h := h) (h' := h') (hreach := hreach) (hreach' := hreach')
    S.cuts S.cuts' cb S.slabs (x := (p : ℤ) + 1 + i) (x' := (p' : ℤ) + 1 + i) (r := j - i) (by
      have a := congrArg (fun z : ZMod b => z + (i : ZMod b)) (phase.trans phase'.symm)
      push_cast at a ⊢
      exact a) reach (by omega) (by omega) (by omega) (by omega)
  unfold winDiff
  rw [show (p : ℤ) + 1 + j = (p : ℤ) + 1 + i + (j - i) by ring,
    show (p' : ℤ) + 1 + j = (p' : ℤ) + 1 + i + (j - i) by ring]
  exact sub_eq_zero.2 H

/-- **The ordered subtraction at one site and step**, in the form of `RowEquations`.  `resp` is the
family of responses: `higher` puts an entry of reach larger than `c mod D` on `D'`, and `shorter`
(`eq:shorter-response`) splits a shorter entry into two responses. -/
theorem rows_of_orientation [NeZero b] {Q : ℕ → ZMod b → HField} {ι : Type*}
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
      ¬(D : ℤ) ∣ i → winDiff h h' hreach hreach' p p' i j ≠ 0 → (i % D).toNat ≤ a ∧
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
  set m : ℕ → ZMod b → HField := fun u s => if hs : arc s then
      Δ ((x + k + τ s hs - e : ℕ) : ℤ) (((x + k + τ s hs - e : ℕ) : ℤ) + ρ - k + u)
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
  · by_cases hs : arc s
    swap
    · exact absurd (dite_eq_right hs) ne
    have em : m u s = Δ ((x + k + τ s hs - e : ℕ) : ℤ)
        (((x + k + τ s hs - e : ℕ) : ℤ) + ρ - k + u) := dite_eq_left hs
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
    have H := shorter _ _ (k - u) (by omega) (by omega) (by omega) (by omega) Ioff ne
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
      have em : ∀ u, m u s = Δ ((x : ℤ) + k + τ s hs - e)
          ((x : ℤ) + k + τ s hs - e + ρ - k + u) := fun u => by
        rw [cast]
        exact dite_eq_left hs
      simp only [em]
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

/-- The inputs of the internal comparisons from the domains of two compared windows.  The turned
orientation carries the negated lists. -/
structure DomainInputs (h : Coequal F G l) (h' : Coequal F' G' l')
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0)
    (b c d p p' : ℕ) (Q : ℕ → ZMod b → HField) : Prop where
  lists : SlabLists b d c e Q
  cb : c < b
  growth : SlabStep b d c e Q b
  letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0
  phase : ((p + 1 : ℕ) : ZMod b) = 0
  phase' : ((p' + 1 : ℕ) : ZMod b) = 0
  base : OnGrid b c (winDiff h h' hreach hreach' p p') d
  steps : ∀ D D', SlabStep b d c e Q D → IsSucc c e Q D D' → D < b →
    OnGrid b c (winDiff h h' hreach hreach' p p') D →
    e ≤ c % D ∧
    SlabDomains h h' hreach hreach' b c (D + (c - c % D)) (2 * b) p p' Q ∧
    SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c (D + (c - c % D))
      (2 * b) (l - (p + (c + 1) + 1)) (l' - (p' + (c + 1) + 1)) (fun u s => -Q u s) ∧
    SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c (D + (c - c % D))
      (2 * b) (l - (p + (b + c + 1) + 1)) (l' - (p' + (b + c + 1) + 1)) (fun u s => -Q u s) ∧
    (∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      (h.board e hreach).arm u (l - c) = -Q u ((c : ZMod b) - e) ∧
      (h'.board e hreach').arm u (l' - c) = -Q u ((c : ZMod b) - e)) ∧
    (∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      (h.rot.board e (reach_rot hreach)).arm u (l - c) = Q u ((c : ZMod b) - e) ∧
      (h'.rot.board e (reach_rot hreach')).arm u (l' - c) = Q u ((c : ZMod b) - e)) ∧
    (∀ i j : ℤ, -(3 * b : ℤ) ≤ i → i < 3 * b → (c % D : ℕ) < j - i → j - i ≤ c →
      winDiff h h' hreach hreach' p p' i j ≠ 0 → (D' : ℤ) ∣ i ∧ (D' : ℤ) ∣ c - j) ∧
    ShorterResponse b c D (winDiff h h' hreach hreach' p p')
      (response b c D (winDiff h h' hreach hreach' p p')) ∧
    ShorterResponse b c D (turned c (winDiff h h' hreach hreach' p p'))
      (response b c D (winDiff h h' hreach hreach' p p')) ∧
    ShorterResponse b c D (turned (b + c) (winDiff h h' hreach hreach' p p'))
      (response b c D (winDiff h h' hreach hreach' p p'))

/-- The ordered subtraction of the orientation turned about `m / 2`, `m = c` or `b + c`. -/
private theorem rows_of_turn [NeZero b] {Q : ℕ → ZMod b → HField} {ι : Type*}
    {resp : ι → ℕ → HField} {m : ℕ} (hQ : SlabLists b d c e Q)
    (S : SlabDomains h h' hreach hreach' b c (D + (c - c % D)) (2 * b) p p' Q)
    (T : SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c (D + (c - c % D))
      (2 * b) (l - (p + (m + 1) + 1)) (l' - (p' + (m + 1) + 1)) (fun u s => -Q u s))
    (free' : ∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      (h.rot.board e (reach_rot hreach)).arm u (l - c) = Q u ((c : ZMod b) - e) ∧
      (h'.rot.board e (reach_rot hreach')).arm u (l' - c) = Q u ((c : ZMod b) - e))
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    (phase : ((p + 1 : ℕ) : ZMod b) = 0) (phase' : ((p' + 1 : ℕ) : ZMod b) = 0)
    (cb : c < b) (Db : D ∣ b) (DD' : D ∣ D') (D'b : D' ∣ b) (ltD : D < b) (heD : e < D)
    (eρ : e ≤ c % D) (hm : m = c ∨ m = b + c)
    (higher : ∀ i j : ℤ, -(3 * b : ℤ) ≤ i → i < 3 * b → (c % D : ℕ) < j - i → j - i ≤ c →
      winDiff h h' hreach hreach' p p' i j ≠ 0 → (D' : ℤ) ∣ i ∧ (D' : ℤ) ∣ c - j)
    (one : ShorterResponse b c D (winDiff h h' hreach hreach' p p') resp)
    (other : ShorterResponse b c D (turned m (winDiff h h' hreach hreach' p p')) resp)
    {x k : ℕ} (x0 : 0 < x) (xb : x < b) (Dx : D ∣ x) (xa : x ≠ c - c % D) (hk : k < D)
    {r : ℕ → HField}
    (hr : ∀ u ≤ k, turned m (winDiff h h' hreach hreach' p p') ((x : ℤ) + k - u)
      ((x : ℤ) + (c % D : ℕ)) = r (k - u)) :
    ∃ (μ : ℕ) (z : ℕ → HField) (mm : ℕ → ZMod b → HField),
      ((c % D : ℕ) : ℤ) - e ≤ μ ∧
      (∀ u ≤ k, z u = r (k - u)) ∧
      (∀ u < b, k < u → z u ≠ 0 → (D' : ℤ) ∣ (x : ℤ) + k - u) ∧
      (∀ u ≤ k, ∀ s : ZMod b, mm u s ≠ 0 →
        (s + (k : ZMod b)).val % D + (-s - (u : ZMod b)).val % D = k - u ∧
        (0 < (s + (k : ZMod b)).val % D → ∃ y, resp y ((s + (k : ZMod b)).val % D) ≠ 0) ∧
        (0 < (-s - (u : ZMod b)).val % D → ∃ y, resp y ((-s - (u : ZMod b)).val % D) ≠ 0)) ∧
      (∀ s : ZMod b, s + (k : ZMod b) ∉ H b D →
        (∀ j, j + μ ≤ k → s ≠ ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b)) →
        0 = firstSum Q z (fun u => (x : ZMod b) + k - u) s
          + ∑ u ∈ range (k + 1),
              mm u s * (Q u ((x : ZMod b) + ((c % D : ℕ) : ZMod b) - e) + Q u s)) := by
  have D0 : 0 < D := by omega
  have DD : 2 * D ≤ b := by
    obtain ⟨q, hq⟩ := Db
    rcases q with _ | _ | q
    · omega
    · omega
    rw [hq, mul_comm 2 D]
    exact Nat.mul_le_mul_left D (by omega)
  have cm : c ≤ m := by omega
  have mb : m ≤ b + c := by omega
  have ρc : c % D ≤ c := Nat.mod_le _ _
  have Dρ : (D : ℤ) ∣ (c : ℤ) - (c % D : ℕ) := by
    rw [← Nat.cast_sub ρc]
    exact Int.natCast_dvd_natCast.2 (Nat.dvd_sub_mod c)
  have mcb : (b : ℤ) ∣ (m : ℤ) - c := by
    rcases hm with rfl | rfl
    · simp
    · push_cast
      rw [add_sub_cancel_right]
  have mcD : (D : ℤ) ∣ (m : ℤ) - c := (Int.natCast_dvd_natCast.2 Db).trans mcb
  have mcD' : (D' : ℤ) ∣ (m : ℤ) - c := (Int.natCast_dvd_natCast.2 D'b).trans mcb
  have Dm : (D : ℤ) ∣ (m : ℤ) - (c % D : ℕ) := by
    have := dvd_add mcD Dρ
    rwa [sub_add_sub_cancel] at this
  have room := S.room
  have room' := S.room'
  have low := S.low
  have low' := S.low'
  have Tlow := T.low
  have Tlow' := T.low'
  have turn : winDiff h.rot h'.rot (reach_rot hreach) (reach_rot hreach')
      (l - (p + (m + 1) + 1)) (l' - (p' + (m + 1) + 1)) (e := e)
      = turned m (winDiff h h' hreach hreach' p p') :=
    winDiff_rot (by omega) (by omega)
  have phaseT : ∀ {n q : ℕ} {E : Diagram}, HeadCuts E n b c → ((q + 1 : ℕ) : ZMod b) = 0 →
      q + m + 2 ≤ n → ((n - (q + (m + 1) + 1) + 1 : ℕ) : ZMod b) = 0 := by
    intro n q E H hq le
    have hn : (n : ZMod b) = c := by
      obtain ⟨t, ht⟩ := H.form
      rw [ht]
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    have hm' : (m : ZMod b) = c := by
      rcases hm with rfl | rfl
      · rfl
      · rw [Nat.cast_add, ZMod.natCast_self, zero_add]
    have e1 : n - (q + (m + 1) + 1) + 1 + (q + 1) + m = n := by omega
    have := congrArg (Nat.cast : ℕ → ZMod b) e1
    rw [Nat.cast_add, Nat.cast_add, hq, add_zero, hm', hn] at this
    linear_combination this
  have rows := rows_of_orientation (D' := D') (resp := resp) hQ.neg T
    (fun u ub u0 z => by
      obtain ⟨a, a'⟩ := free' u ub u0 z
      exact ⟨a.trans (neg_neg _).symm, a'.trans (neg_neg _).symm⟩)
    (fun v vb z n hn => by rw [dh_neg, letters v vb z n hn, neg_zero])
    (phaseT S.cuts phase (by omega)) (phaseT S.cuts' phase' (by omega)) cb Db DD' ltD heD eρ
    (fun i j lo hi far near ne => by
      rw [turn] at ne
      have far' : (c % D : ℕ) < ((m : ℤ) - i) - ((m : ℤ) - j) := by omega
      have : -(3 * b : ℤ) ≤ (m : ℤ) - j ∧ (m : ℤ) - j < 3 * b := by omega
      obtain ⟨a, b'⟩ := higher (m - j) (m - i) this.1 this.2 far' (by omega) ne
      refine ⟨?_, ?_⟩
      · have := dvd_sub b' mcD'
        rwa [show (c : ℤ) - (m - i) - (m - c) = i - 2 * (m - c) by ring,
          dvd_sub_left (dvd_mul_of_dvd_right mcD' 2)] at this
      · have := dvd_sub a mcD'
        rwa [show (m : ℤ) - j - (m - c) = c - j by ring] at this)
    (fun i j a aD ha i0 ib off ne => by
      rw [turn] at ne
      exact two_residues cb D0 DD cm mb Dm other (by rwa [turned_turned]) i j a aD ha i0 ib off
        ne)
    x0 xb Dx xa hk (r := r) (fun u uk => by
      rw [turn]
      exact hr u uk)
  obtain ⟨μ, z, mm, hμ, hz, high, second, eqn⟩ := rows
  refine ⟨μ, z, mm, hμ, hz, high, second, fun s hs0 hs1 => ?_⟩
  have E := eqn s hs0 hs1
  have n1 : firstSum (fun u s => -Q u s) z (fun u => (x : ZMod b) + k - u) s
      = -firstSum Q z (fun u => (x : ZMod b) + k - u) s := by
    unfold firstSum
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by ring
  have n2 : ∑ u ∈ range (k + 1), mm u s
        * (-Q u ((x : ZMod b) + ((c % D : ℕ) : ZMod b) - e) + -Q u s)
      = -∑ u ∈ range (k + 1), mm u s
        * (Q u ((x : ZMod b) + ((c % D : ℕ) : ZMod b) - e) + Q u s) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by ring
  rw [n1, n2, ← neg_add, eq_comm, neg_eq_zero] at E
  exact E.symm

/-- **The internal comparisons from the two orientations.** -/
theorem internal_vanish_of_domains [NeZero b] {Q : ℕ → ZMod b → HField}
    (I : DomainInputs h h' hreach hreach' b c d p p' Q) {i j : ℤ} (hij : Internal b c i j) :
    winDiff h h' hreach hreach' p p' i j = 0 := by
  obtain ⟨hQ, cb, growth, letters, phase, phase', base, steps⟩ := I
  set Δ := winDiff h h' hreach hreach' p p' with hΔ
  refine RefineData.internal_vanish (d := d) (e := e) (Q := Q)
    ⟨cb, hQ, growth, base, fun D D' hD hs ltD grid i j hij far ne => ?_,
      fun D D' hD hs ltD grid => ?_⟩ hij
  · obtain ⟨-, S, -, -, -, -, higher, -, -, -⟩ := steps D D' hD hs ltD grid
    by_cases big : (c : ℤ) < j - i
    · refine absurd (winDiff_high S cb phase phase' big ?_ ?_) ne
      · unfold Internal at hij; omega
      · unfold Internal at hij; omega
    have : -(3 * b : ℤ) ≤ i ∧ i < 3 * b := by unfold Internal at hij; omega
    exact higher i j this.1 this.2 (by omega) (by omega) ne
  obtain ⟨eρ, S, T, T₂, free, free', higher, one, other, other₂⟩ := steps D D' hD hs ltD grid
  obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
  have D0 : 0 < D := Nat.pos_of_dvd_of_pos Db (by omega)
  have heD : e < D := hQ.e_lt.trans_le (Nat.le_of_dvd D0 dD)
  have DD : 2 * D ≤ b := by
    obtain ⟨q, hq⟩ := Db
    rcases q with _ | _ | q
    · omega
    · omega
    rw [hq, mul_comm 2 D]
    exact Nat.mul_le_mul_left D (by omega)
  have ρc : c % D ≤ c := Nat.mod_le _ _
  have Dρ : (D : ℤ) ∣ (c : ℤ) - (c % D : ℕ) := by
    rw [← Nat.cast_sub ρc]
    exact Int.natCast_dvd_natCast.2 (Nat.dvd_sub_mod c)
  have col : ∀ y : Sites b c D, D ∣ column y := by
    rintro (y | y | y) <;> exact y.2.2.2.1
  refine ⟨col, column_ne_zero cb, ?_⟩
  rintro (⟨x, x0, xb, Dx, xa⟩ | ⟨x, x0, xb, Dx, xa⟩ | ⟨x, x0, xb, Dx, xa⟩) k k0 kD
  · refine rows_of_orientation (resp := response b c D Δ) hQ S free letters phase phase' cb Db
      hs.dvd ltD heD eρ (fun i j lo hi => higher i j (by omega) hi)
      (two_residues cb D0 DD le_rfl (by omega) Dρ one other)
      x0 xb Dx xa kD (r := response b c D Δ (.inl ⟨x, x0, xb, Dx, xa⟩)) fun u uk => ?_
    change Δ ((x : ℤ) + k - u) ((x : ℤ) + (c % D : ℕ))
      = Δ ((x : ℤ) + (k - u : ℕ)) ((x : ℤ) + (c % D : ℕ))
    rw [Nat.cast_sub uk, add_sub_assoc]
  · refine rows_of_turn (D' := D') (resp := response b c D Δ) hQ S T free' letters phase phase'
      cb Db hs.dvd hs.dvd_b ltD heD eρ (.inl rfl) higher one other
      x0 xb Dx xa kD (r := response b c D Δ (.inr (.inl ⟨x, x0, xb, Dx, xa⟩))) fun u uk => ?_
    change turned c Δ ((x : ℤ) + k - u) ((x : ℤ) + (c % D : ℕ))
      = turned c Δ ((x : ℤ) + (k - u : ℕ)) ((x : ℤ) + (c % D : ℕ))
    rw [Nat.cast_sub uk, add_sub_assoc]
  · refine rows_of_turn (D' := D') (resp := response b c D Δ) hQ S T₂ free' letters phase phase'
      cb Db hs.dvd hs.dvd_b ltD heD eρ (.inr rfl) higher one other₂
      x0 xb Dx xa kD (r := response b c D Δ (.inr (.inr ⟨x, x0, xb, Dx, xa⟩))) fun u uk => ?_
    change turned (b + c) Δ ((x : ℤ) + k - u) ((x : ℤ) + (c % D : ℕ))
      = turned (b + c) Δ ((x : ℤ) + (k - u : ℕ)) ((x : ℤ) + (c % D : ℕ))
    rw [Nat.cast_sub uk, add_sub_assoc]

end SkewExistenceAyb.ClosingInternal
