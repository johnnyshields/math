/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Later
import SkewExistenceAyb.Layers.WholeLayerAnchor

/-!
# The last measured layer: the two divisors

`shields-2026-skew-existence-ayb.tex`, `subsec:last-visible`, `eq:last-visible`.  With
`g = N mod l` and `U = H - g`, the layer of total `m + U` is the last multiple `N - g` of `l`
below `N`.  `lastE` is the gcd of `p` and of the indices of the normalized entries strictly below
that layer, and `lastB` adds the second indices of the entries on the layer whose first index is
nonleading.  The statement `l ∣ b₀ ∣ D_X` is `dvd_lastB_dvd_lag`.

The rest of the subsection (the `b₀`-step of the opposite lists) is not formalized here.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Function

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N} {W : ℤ → HField}
  {φ : PowerSeries HField}

/-- The support minimum of the first diagonal is a multiple of `p`, and `2 Q + p ≤ m`. -/
theorem dvd_min_and_room (data : Entry h m n Q t D q₀) (L : LeadingData h m n p l W) :
    p ∣ Q ∧ 2 * Q + p ≤ m := by
  have hQm : 2 * Q + 1 ≤ m := data.double
  have mem : ∀ i : ℕ, i ≤ m → ent h.xM i (m - i) ≠ 0 → p ∣ i := by
    intro i im ne
    have s : (i : ℤ) ∈ support (intList (diagList (ent h.xM) m)) := by
      rw [mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast, diagList,
        ite_eq_left im]
      exact ne
    have := AddSubgroup.subset_closure s
    rw [L.gen, SetLike.mem_coe, Int.mem_zmultiples_iff] at this
    exact_mod_cast this
  have h1 : p ∣ Q := mem Q (by omega) data.activeX
  have mirror : ent h.xM (m - Q) (m - (m - Q)) ≠ 0 := by
    rw [show m - (m - Q) = Q by omega, h.ent_skew]
    exact neg_ne_zero.mpr data.activeX
  have h2 : p ∣ m - Q := mem (m - Q) (by omega) mirror
  have h3 : p ∣ m - Q - Q := Nat.dvd_sub h2 h1
  have := Nat.le_of_dvd (by omega) h3
  exact ⟨h1, by omega⟩

/-- **`E` of `eq:last-visible`**: the gcd of `p` and of all indices of the nonzero normalized
entries of total below the last multiple `N - N % l` of `l`. -/
noncomputable def lastE (h : Coequal F B N) (φ : PowerSeries HField) (p l : ℕ) : ℕ := by
  classical
  exact Nat.gcd p
    (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun ij =>
      ij.1 + ij.2 < N - N % l ∧ substXY φ (ent h.xM) ij.1 ij.2 ≠ 0).gcd
        fun ij => Nat.gcd ij.1 ij.2)

/-- **`b₀` of `eq:last-visible`**: the gcd of `E` and of the `z` with `X'_{I,z} ≠ 0`,
`I + z = N - N % l`, `I > p` and `I` outside the support of the leading list. -/
noncomputable def lastB (h : Coequal F B N) (φ : PowerSeries HField) (m p l : ℕ) : ℕ := by
  classical
  exact Nat.gcd (lastE h φ p l)
    (((Finset.range (N + 1)).filter fun z =>
      z ≤ N - N % l ∧ p < N - N % l - z ∧ diagList (ent h.xM) m (N - N % l - z) = 0 ∧
        substXY φ (ent h.xM) (N - N % l - z) z ≠ 0).gcd fun z => z)

theorem lastB_dvd_lastE : lastB h φ m p l ∣ lastE h φ p l := by
  unfold lastB
  exact Nat.gcd_dvd_left _ _

theorem lastE_dvd_p : lastE h φ p l ∣ p := by
  unfold lastE
  exact Nat.gcd_dvd_left _ _

/-- `l ∣ E`: below the last multiple of `l` the grid applies. -/
theorem dvd_lastE (L : LeadingData h m n p l W) (G : Gridded h m n l D q₀ l φ) :
    l ∣ lastE h φ p l := by
  classical
  unfold lastE
  refine Nat.dvd_gcd L.l_dvd (Finset.dvd_gcd fun ij hij => ?_)
  obtain ⟨-, lt, ne⟩ := Finset.mem_filter.1 hij
  have := G.grid ij.1 ij.2 (by omega) ne
  exact Nat.dvd_gcd this.1 this.2

/-- `l ∣ b₀`. -/
theorem dvd_lastB (L : LeadingData h m n p l W) (G : Gridded h m n l D q₀ l φ) :
    l ∣ lastB h φ m p l := by
  classical
  unfold lastB
  refine Nat.dvd_gcd (dvd_lastE L G) (Finset.dvd_gcd fun z hz => ?_)
  obtain ⟨-, le, -, -, ne⟩ := Finset.mem_filter.1 hz
  exact (G.grid _ z (by omega) ne).2

/-- **`b₀ ∣ D_X`.**  The first entry of the pivot row lies no later than the last multiple of
`l`; below it, it is counted by `E`, and on it the skew mate is counted by `b₀`.  The head is at
least as wide as the period: `l ≤ N - m`. -/
theorem lastB_dvd_lag (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (L : LeadingData h m n p l W) (G : Gridded h m n l D q₀ l φ) (wide : l ≤ N - m) :
    lastB h φ m p l ∣ D := by
  classical
  obtain ⟨hpQ, room⟩ := dvd_min_and_room data L
  obtain ⟨D', D0, DN, hu, hune, rows, j₀, hj₀, ne₀⟩ :=
    h.exists_pivot_row cutWindow pair.not_same
  have eD : D' = D := by
    rcases lt_trichotomy D' D with c | c | c
    · exact absurd (data.lag_eq D' c) hune
    · exact c
    · exact absurd (hu D c) data.lag_ne
  rw [eD] at rows hj₀ ne₀ D0 DN
  -- the first entry of the pivot row
  have ex : ∃ j, D + j ≤ N ∧ ent h.xM D j ≠ 0 := ⟨j₀, hj₀, ne₀⟩
  set j := Nat.find ex with hj
  obtain ⟨jN, jne⟩ := Nat.find_spec ex
  have below : ∀ r < j, ent h.xM D r = 0 := fun r hr => by
    by_contra c
    exact Nat.find_min ex hr ⟨by omega, c⟩
  -- it is unchanged by the substitution
  have pow : ∀ k, powC φ k k = 1 := powC_self G.zero G.one
  have entry : substXY φ (ent h.xM) D j = ent h.xM D j := by
    rw [substXY, Finset.sum_eq_single D, Finset.sum_eq_single j, pow, pow, one_mul, one_mul]
    · intro r hr ne
      have := Finset.mem_range.1 hr
      rw [below r (by omega), mul_zero]
    · exact fun c => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) c
    · intro i hi ne
      have := Finset.mem_range.1 hi
      refine Finset.sum_eq_zero fun r hr => ?_
      have := Finset.mem_range.1 hr
      rw [rows i (by omega) r (by omega), mul_zero]
    · exact fun c => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) c
  have ne' : substXY φ (ent h.xM) D j ≠ 0 := by rwa [entry]
  obtain ⟨lD, lj⟩ := G.grid D j jN ne'
  -- its total is at most the last multiple of `l`
  have last : l ∣ N - N % l := Nat.dvd_sub_mod N
  have modl : N % l < l := Nat.mod_lt _ L.l_pos
  have le : D + j ≤ N - N % l := by
    by_contra c
    have d1 : l ∣ D + j - (N - N % l) := Nat.dvd_sub (Nat.dvd_add lD lj) last
    have := Nat.le_of_dvd (by omega) d1
    omega
  rcases lt_or_eq_of_le le with lt | eq
  · have mem : (D, j) ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun ij =>
        ij.1 + ij.2 < N - N % l ∧ substXY φ (ent h.xM) ij.1 ij.2 ≠ 0 := by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, lt, ne'⟩
    have hE : lastE h φ p l ∣ D := by
      unfold lastE
      exact (Nat.gcd_dvd_right _ _).trans ((Finset.gcd_dvd mem).trans (Nat.gcd_dvd_left _ _))
    exact lastB_dvd_lastE.trans hE
  · have hDQ : D ≤ Q := data.lag_le
    have mN : m ≤ N := data.mN
    have e1 : N - N % l - D = j := by omega
    have big : m - Q < j := by omega
    have lead : diagList (ent h.xM) m j = 0 := by
      unfold diagList
      split_ifs with jm
      · rw [h.ent_skew, neg_eq_zero]
        have := data.minX (m - j) (by omega)
        rwa [show m - (m - j) = j by omega] at this
      · rfl
    have ne'' : substXY φ (ent h.xM) j D ≠ 0 := by
      rw [Layers.substXY_skew φ (ent h.xM) h.ent_skew]
      exact neg_ne_zero.mpr ne'
    have mem : D ∈ (Finset.range (N + 1)).filter fun z =>
        z ≤ N - N % l ∧ p < N - N % l - z ∧ diagList (ent h.xM) m (N - N % l - z) = 0 ∧
          substXY φ (ent h.xM) (N - N % l - z) z ≠ 0 := by
      rw [Finset.mem_filter, Finset.mem_range, e1]
      exact ⟨by omega, by omega, by omega, lead, ne''⟩
    unfold lastB
    exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd mem)

/-- **`l ∣ b₀ ∣ D_X`** (`subsec:last-visible`), for a head at least as wide as the period. -/
theorem dvd_lastB_dvd_lag (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (L : LeadingData h m n p l W) (G : Gridded h m n l D q₀ l φ) (wide : l ≤ N - m) :
    l ∣ lastB h φ m p l ∧ lastB h φ m p l ∣ D :=
  ⟨dvd_lastB L G, lastB_dvd_lag pair data L G wide⟩

end SkewExistenceAyb.OneShort
