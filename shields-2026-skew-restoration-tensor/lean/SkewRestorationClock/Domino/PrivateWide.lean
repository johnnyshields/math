/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateWide.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateCost2
import SkewRestorationClock.Domino.PrivateFourier

/-!
# `lem:two-input`: the columns `j ≥ m`

Formalizes the last paragraph of the proof of `lem:two-input` in `shields-2026-skew-restoration-clock.tex`:
"Finally fix `j ≥ m` and use `K = C + j ≤ T + 1` against `0 ≤ l < m`. Then `i = l + K ≤ m + T ≤ b_*`.
For `k > b_*` the first reach is at least `b_* - T ≥ m`, ... In the reverse order `C ≤ T + 1 - m` gives
`k - l - C ≥ -T`, so the low-column test kills that order. In the first order `k - K < -T` forces
`k ≤ 0`. Transforming just in `l` now gives the preceding scalar times `z^j V_ν` zero through `T + 1`."

* `wide_row`: on a private row `i = l + K`, `K ≤ T + 1`, `l < m ≤ j`, the bracket identity reduces
  (reverse order killed by `CostIH (T + 1)` on the low column `l`) to the first order over `k > 0`.
* `lam_preserves_wide`: the transform in `l` over the characters of `ℤ/(m/g)` on each residue
  class mod `g` (`fourier_conv`) gives that a retained nonzero `Λ(k, j)` preserves every level `v ≤ T`
  with `k + v ≤ T + 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem sum_filter_dvd_reindex {M : Type*} [AddCommMonoid M] {g b : ℕ} (hg : 0 < g) (f : ℕ → M) :
    ∑ k ∈ (Finset.range (b + 1)).filter (fun k => g ∣ k), f k =
      ∑ κ ∈ Finset.range (b / g + 1), f (g * κ) := by
  have himg : (Finset.range (b / g + 1)).image (fun κ => g * κ) =
      (Finset.range (b + 1)).filter (fun k => g ∣ k) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨κ, hκ, rfl⟩
      refine ⟨?_, dvd_mul_right _ _⟩
      have := (Nat.le_div_iff_mul_le hg).1 (Nat.lt_succ_iff.1 hκ)
      nlinarith
    · rintro ⟨hk, ⟨κ, rfl⟩⟩
      refine ⟨κ, ?_, rfl⟩
      have : κ ≤ b / g := (Nat.le_div_iff_mul_le hg).2 (by nlinarith)
      omega
  rw [← himg, Finset.sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hg h

/-- On a private row `i = l + K` with `K ≤ T + 1` and a column `l < m ≤ j`, the bracket identity
reduces to the first order over `k > 0`. -/
theorem wide_row (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b : ℕ}
    (hL : LeastJoint g m T P) (hpos : Positioned P Q g b) (hbr : BracketData P Q g b)
    (hT : T + 2 ≤ m) (hb : m + T ≤ b) (hIH : CostIH P Q g m T b ((T : ℤ) + 1))
    {j l i : ℕ} (hj : m ≤ j) (hl : l < m) (hig : ¬ g ∣ i) (hiK : (i : ℤ) ≤ l + T + 1) :
    ∑ k ∈ (Finset.range (b + 1)).filter (fun k => g ∣ k),
      (if 0 < k then lamEnt P Q k j * brk P i k l else 0) = 0 := by
  have hib : i ≤ b := by omega
  have hbj : i + m ≤ j + b + 2 := by omega
  have hbl : i + m ≤ l + b + 2 := by omega
  have hn : 1 - (m : ℤ) ≤ T := by omega
  have hsum : ∑ k ∈ (Finset.range (b + 1)).filter (fun k => g ∣ k),
      (lamEnt P Q k j * brk P i k l + lamEnt P Q k l * brk P i k j) = 0 := by
    exact bracket_restricted hp j l hpos hL.2.1 hL.1 hL.2.2.1 hn hib hig hbj hbl (hbr j l i hib hig)
  refine Eq.trans (Finset.sum_congr rfl fun k hk => ?_) hsum
  have hk' := Finset.mem_filter.1 hk
  have hkb : k ≤ b := by have := Finset.mem_range.1 hk'.1; omega
  have hgk : g ∣ k := hk'.2
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [brk_zero_left]
  · rw [if_pos hk0]
    have hsec : lamEnt P Q k l * brk P i k j = 0 := by
      by_cases hne : lamEnt P Q k l = 0
      · rw [hne, zero_mul]
      rw [brk_eq hp]
      have hpriv : ¬ (g : ℤ) ∣ ((j : ℤ) + ((i : ℤ) - k - j)) := by
        rw [show (j : ℤ) + ((i : ℤ) - k - j) = i - k by ring]
        intro h
        apply hig
        have h2 := dvd_add h (Int.natCast_dvd_natCast.2 hgk)
        simpa using Int.natCast_dvd_natCast.1 (by simpa using h2)
      have hlp := hIH k l ((i : ℤ) - k - j) hgk hkb hl hne (by omega) (by omega)
      rw [hlp j hpriv, sub_self, mul_zero]
    rw [hsec, add_zero]

/-- The first-order sum of `wide_row` in the coordinates of one residue class modulo `g`. -/
theorem wide_heq (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b : ℕ}
    (hL : LeastJoint g m T P) (hpos : Positioned P Q g b) (hbr : BracketData P Q g b)
    (hT : T + 2 ≤ m) (hb : m + T ≤ b) (hIH : CostIH P Q g m T b ((T : ℤ) + 1))
    {j : ℕ} (hj : m ≤ j) {n β κ0 : ℕ} (hg0 : 0 < g) (hn : m = g * n) (hβ : β < g)
    (hpr : ¬ g ∣ β + κ0) {K : ℤ} (hK : K ≤ T + 1) (hKc : ∃ K' : ℤ, K = κ0 + g * K')
    {y' : ℕ} (hy' : y' < n) :
    ∑ κ ∈ Finset.range (b / g + 1),
      (if 0 < g * κ then lamEnt P Q (g * κ) j *
        (sLevel P (K - ((g * κ : ℕ) : ℤ)) (β + g * y') -
          sLevel P (K - ((g * κ : ℕ) : ℤ)) (β + g * y' + g * κ)) else 0) = 0 := by
  obtain ⟨K', hK'⟩ := hKc
  have hlm : β + g * y' < m := by
    rw [hn]
    have : g * (y' + 1) ≤ g * n := Nat.mul_le_mul_left g hy'
    nlinarith
  by_cases hi0 : 0 ≤ ((β + g * y' : ℕ) : ℤ) + K
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = ((β + g * y' : ℕ) : ℤ) + K := ⟨_, (Int.toNat_of_nonneg hi0)⟩
    have hig : ¬ g ∣ i := by
      intro h
      apply hpr
      have h1 : (g : ℤ) ∣ (i : ℤ) := Int.natCast_dvd_natCast.2 h
      rw [hi] at h1
      have h2 : (g : ℤ) ∣ ((β + κ0 : ℕ) : ℤ) := by
        have e : ((β + κ0 : ℕ) : ℤ) = ((β + g * y' : ℕ) : ℤ) + K - g * (y' + K') := by
          push_cast; rw [hK']; ring
        rw [e]
        exact dvd_sub h1 ⟨_, rfl⟩
      exact Int.natCast_dvd_natCast.1 h2
    have hrow := wide_row hp hL hpos hbr hT hb hIH hj hlm hig (by omega)
    rw [sum_filter_dvd_reindex hg0] at hrow
    refine Eq.trans (Finset.sum_congr rfl fun κ _ => ?_) hrow
    by_cases hκ : 0 < g * κ
    · rw [if_pos hκ, if_pos hκ, brk_eq hp]
      congr 3
      · push_cast; omega
      · push_cast; omega
    · rw [if_neg hκ, if_neg hκ]
  · refine Finset.sum_eq_zero fun κ _ => ?_
    by_cases hκ : 0 < g * κ
    · rw [if_pos hκ, sLevel_neg_zero P (by push_cast; omega), sLevel_neg_zero P (by push_cast; omega)]
      ring
    · rw [if_neg hκ]

theorem lam_preserves_wide (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b : ℕ}
    (hL : LeastJoint g m T P) (hpos : Positioned P Q g b) (hbr : BracketData P Q g b)
    (hT : T + 2 ≤ m) (hb : m + T ≤ b) (hIH : CostIH P Q g m T b ((T : ℤ) + 1))
    {j k : ℕ} (hj : m ≤ j) (hgk : g ∣ k) (hkb : k ≤ b) (hne : lamEnt P Q k j ≠ 0) {v : ℤ}
    (hv : v ≤ T) (hkv : (k : ℤ) + v ≤ T + 1) : LevelPer g P v k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · intro i _
    simp
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · exfalso
      have := hL.2.1
      rw [h, zero_dvd_iff] at this
      exact hL.1.ne' this
    · exact h
  obtain ⟨n, hn⟩ := hL.2.1
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso; have := hL.1; rw [hn, h] at this; simp at this
    · exact h
  obtain ⟨κ, rfl⟩ := hgk
  have hκ0 : 0 < κ := by
    rcases Nat.eq_zero_or_pos κ with h | h
    · exfalso; rw [h] at hk0; simp at hk0
    · exact h
  intro i hpriv
  -- decomposition of `i` and of the level `v` modulo `g`
  obtain ⟨β, y, hβ, hi⟩ : ∃ β y : ℕ, β < g ∧ i = β + g * y :=
    ⟨i % g, i / g, Nat.mod_lt _ hg0, (Nat.mod_add_div i g).symm⟩
  obtain ⟨κ0, v0, hκ0lt, hvd⟩ : ∃ (κ0 : ℕ) (v0 : ℤ), κ0 < g ∧ v = κ0 + g * v0 := by
    refine ⟨(v % (g : ℤ)).toNat, v / g, ?_, ?_⟩
    · have h1 := Int.emod_lt_of_pos v (show (0 : ℤ) < g by exact_mod_cast hg0)
      have h2 := Int.emod_nonneg v (show (g : ℤ) ≠ 0 by exact_mod_cast hg0.ne')
      omega
    · have h2 := Int.emod_nonneg v (show (g : ℤ) ≠ 0 by exact_mod_cast hg0.ne')
      rw [Int.toNat_of_nonneg h2]
      exact (Int.emod_add_mul_ediv v g).symm
  have hpr : ¬ g ∣ β + κ0 := by
    intro h
    apply hpriv
    have h1 : (g : ℤ) ∣ ((β + κ0 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 h
    have e : ((i : ℤ) + v) = ((β + κ0 : ℕ) : ℤ) + g * (y + v0) := by
      rw [hi, hvd]; push_cast; ring
    rw [e]
    exact dvd_add h1 ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℤ → ℕ → LambdaField, ∀ v' y',
      W v' y' = if (κ0 : ℤ) + g * v' ≤ T then sLevel P ((κ0 : ℤ) + g * v') (β + g * y') else 0 :=
    ⟨fun v' y' => if (κ0 : ℤ) + g * v' ≤ T then sLevel P ((κ0 : ℤ) + g * v') (β + g * y') else 0,
      fun _ _ => rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → LambdaField, ∀ κ',
      lam κ' = if 0 < κ' ∧ κ' ≤ b / g then lamEnt P Q (g * κ') j else 0 :=
    ⟨fun κ' => if 0 < κ' ∧ κ' ≤ b / g then lamEnt P Q (g * κ') j else 0, fun _ => rfl⟩
  have hper : ∀ v' y', W v' (y' + n) = W v' y' := by
    intro v' y'
    rw [hW, hW]
    split_ifs with hc
    · have hp' : ¬ (g : ℤ) ∣ (((β + g * y' : ℕ) : ℤ) + ((κ0 : ℤ) + g * v')) := by
        intro h
        apply hpr
        have e : (((β + g * y' : ℕ) : ℤ) + ((κ0 : ℤ) + g * v')) =
            ((β + κ0 : ℕ) : ℤ) + g * (y' + v') := by push_cast; ring
        rw [e] at h
        have h2 := (dvd_add_left (⟨_, rfl⟩ : (g : ℤ) ∣ g * (y' + v'))).1 h
        exact Int.natCast_dvd_natCast.1 h2
      have := hL.2.2.1 ((κ0 : ℤ) + g * v') (β + g * y') hc hp'
      rw [show β + g * (y' + n) = β + g * y' + m by rw [hn]; ring]
      exact this
    · rfl
  have hvmin : ∃ vmin : ℤ, ∀ v' < vmin, ∀ y', W v' y' = 0 := by
    refine ⟨-(m : ℤ), fun v' hv' y' => ?_⟩
    rw [hW]
    split_ifs with hc
    · have hp' : ¬ (g : ℤ) ∣ (((β + g * y' : ℕ) : ℤ) + ((κ0 : ℤ) + g * v')) := by
        intro h
        apply hpr
        have e : (((β + g * y' : ℕ) : ℤ) + ((κ0 : ℤ) + g * v')) =
            ((β + κ0 : ℕ) : ℤ) + g * (y' + v') := by push_cast; ring
        rw [e] at h
        have h2 := (dvd_add_left (⟨_, rfl⟩ : (g : ℤ) ∣ g * (y' + v'))).1 h
        exact Int.natCast_dvd_natCast.1 h2
      refine priv_reach_zero hL.2.1 hL.1 hL.2.2.1 (by nlinarith) hc _ hp'
    · rfl
  have hWq : ∀ v' y' q, W v' (y' + n * q) = W v' y' := by
    intro v' y' q
    induction q with
    | zero => simp
    | succ q ih => rw [show y' + n * (q + 1) = (y' + n * q) + n by ring, hper, ih]
  have heq : ∀ K' : ℤ, K' ≤ ((T : ℤ) + 1 - κ0) / g → ∀ y', ∑ κ' ∈ range (b / g + 1),
      lam κ' * (W (K' - κ') y' - W (K' - κ') (y' + κ')) = 0 := by
    intro K' hK' y'
    have hK : (κ0 : ℤ) + g * K' ≤ T + 1 := by
      have := (Int.le_ediv_iff_mul_le (show (0 : ℤ) < g by exact_mod_cast hg0)).1 hK'
      linarith [mul_comm (K' : ℤ) (g : ℤ)]
    have hy'' : y' % n < n := Nat.mod_lt _ hn0
    have hmain := wide_heq hp hL hpos hbr hT hb hIH hj hg0 hn hβ hpr hK ⟨K', rfl⟩ hy''
    have hdiv := Nat.mod_add_div y' n
    have hAy : ∀ v', W v' y' = W v' (y' % n) := fun v' => by
      have := hWq v' (y' % n) (y' / n)
      rw [hdiv] at this
      exact this
    have hBy : ∀ (v' : ℤ) (κ' : ℕ), W v' (y' + κ') = W v' (y' % n + κ') := fun v' κ' => by
      have := hWq v' (y' % n + κ') (y' / n)
      rw [show y' % n + κ' + n * (y' / n) = y' + κ' by linarith [hdiv]] at this
      exact this
    refine Eq.trans (Finset.sum_congr rfl fun κ' hκ' => ?_) hmain
    rw [hAy, hBy]
    by_cases hκ : 0 < g * κ'
    · have hκ'0 : 0 < κ' := Nat.pos_of_mul_pos_left hκ
      rw [if_pos hκ, hlam, if_pos ⟨hκ'0, Nat.lt_succ_iff.1 (Finset.mem_range.1 hκ')⟩, hW, hW]
      have hc : (κ0 : ℤ) + g * (K' - κ') ≤ T := by
        have h1 : (g : ℤ) * (K' - κ') = g * K' - g * κ' := by ring
        have h2 : (g : ℤ) ≤ g * κ' := by nlinarith
        linarith
      rw [if_pos hc, if_pos hc]
      have e1 : (κ0 : ℤ) + g * (K' - κ') = ((κ0 : ℤ) + g * K') - ((g * κ' : ℕ) : ℤ) := by
        push_cast; ring
      rw [e1, show β + g * (y' % n + κ') = β + g * (y' % n) + g * κ' by ring]
    · have : κ' = 0 := by
        rcases Nat.eq_zero_or_pos κ' with h | h
        · exact h
        · exact absurd (Nat.mul_pos hg0 h) hκ
      subst this
      rw [hlam]
      simp
  have hκv : (κ : ℤ) + v0 ≤ ((T : ℤ) + 1 - κ0) / g := by
    rw [Int.le_ediv_iff_mul_le (show (0 : ℤ) < g by exact_mod_cast hg0)]
    have : (g : ℤ) * κ + g * v0 = ((g * κ : ℕ) : ℤ) + (v - κ0) := by push_cast; rw [hvd]; ring
    nlinarith
  have hkey := fourier_conv hn0 (((T : ℤ) + 1 - κ0) / g) (b / g) lam
    (fun κ' hκ' => by rw [hlam, if_neg (fun h => absurd h.2 (not_le.2 hκ'))]) W hper hvmin heq κ v0 hκv y
  rw [hlam, if_pos ⟨hκ0, (Nat.le_div_iff_mul_le hg0).2 (by nlinarith)⟩] at hkey
  have hz := (mul_eq_zero.1 hkey).resolve_left hne
  have hvT : (κ0 : ℤ) + g * v0 ≤ T := by rw [← hvd]; exact hv
  rw [hW, hW, if_pos hvT, if_pos hvT, ← hvd] at hz
  rw [hi, show β + g * y + g * κ = β + g * (y + κ) by ring]
  exact (sub_eq_zero.1 hz).symm

/-- **Second assertion of `lem:two-input`, every positive column**: a retained nonzero `Λ(k, j)`,
`j > 0`, preserves every private level `v ≤ T` with `k + v ≤ T + 1` (`p_t` with `t ≥ -T`,
`k - t ≤ T + 1`). -/
theorem lam_preserves_all (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {g m T b : ℕ} (hL : LeastJoint g m T P) (hpos : Positioned P Q g b)
    (hbr : BracketData P Q g b) (hT : T + 2 ≤ m) (hb : m + T ≤ b)
    (hIH : CostIH P Q g m T b ((T : ℤ) + 1)) {j k : ℕ} (hj0 : 0 < j) (hgk : g ∣ k) (hkb : k ≤ b)
    (hne : lamEnt P Q k j ≠ 0) {v : ℤ} (hv : v ≤ T) (hkv : (k : ℤ) + v ≤ T + 1) :
    LevelPer g P v k := by
  rcases lt_or_ge j m with hj | hj
  · exact lam_preserves hIH hj0 hj hgk hkb hne hv hkv
  · exact lam_preserves_wide hp hL hpos hbr hT hb hIH hj hgk hkb hne hv hkv

end SkewRestorationClock.Domino
