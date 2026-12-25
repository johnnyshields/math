/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.FirstFull

/-!
# The chronological tables and the two histories

The tables `U_i^u = X'_{M₀-i, i+u}`, `V_i^v = Y'_{M₀-i, i+v}` of `eq:higher-chronological` and
`eq:lower-exchange`, and the identity `eq:higher-histories`, derived from `eq:polarized` for
actual words.  Both degree orders are covered: `M₀` is any base length up to the span.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K]

/-- `U_i^u = X'_{M₀-i, i+u}`, grade `u` and site `i`, zero at a negative exponent. -/
def chronTab (X : ℕ → ℕ → K) (M₀ : ℕ) (u i : ℤ) : K := zent X (M₀ - i) (i + u)

/-- At grade `u` the skew reflection is `i ↦ M₀ - u - i`. -/
theorem chronTab_reflect {X : ℕ → ℕ → K} (hX : ∀ i j, X i j = -X j i) (M₀ : ℕ) (u i : ℤ) :
    chronTab X M₀ u i = -chronTab X M₀ u (M₀ - u - i) := by
  unfold chronTab
  rw [zent_skew hX]
  congr 2 <;> ring

/-- A table with no entry below the total `m` has no grade below `m - M₀`. -/
theorem chronTab_eq_zero {X : ℕ → ℕ → K} {m M₀ : ℕ} (hX : ∀ i j, i + j < m → X i j = 0)
    {u : ℤ} (hu : u < (m : ℤ) - M₀) (i : ℤ) : chronTab X M₀ u i = 0 :=
  zent_eq_zero hX (by omega)

/-- All products of a grade `u` of `U` at site `i` with the complementary grade of `V` at
site `j`, at the total `2M₀ + lam`. -/
def pairSum (U V : ℤ → ℤ → K) (hU hV lam i j : ℤ) : K :=
  ∑ u ∈ Icc (-hU) (lam + hV), U u i * V (lam - u) j

set_option linter.unusedVariables false in
/-- One cyclic term of `eq:polarized` in the chronological tables: the products gathered at the
grade of `V` on the leg `i`. -/
private theorem pol_leg {X Y : ℕ → ℕ → K} (hX : ∀ i j, X i j = -X j i)
    (hY : ∀ i j, Y i j = -Y j i) {N M₀ mX mY : ℕ} (hM₀ : M₀ ≤ N)
    (lowX : ∀ i j, i + j < mX → X i j = 0) (lowY : ∀ i j, i + j < mY → Y i j = 0)
    {lam i j l : ℤ} (hi : (M₀ : ℤ) - N ≤ i) (hi' : i ≤ M₀) (hj : (M₀ : ℤ) - N ≤ j)
    (hj' : j ≤ M₀) (hl : (M₀ : ℤ) - N ≤ l) (hl' : l ≤ M₀) (sum : i + j + l = M₀ - lam) :
    ∑ p ∈ range ((M₀ - l).toNat + 1),
          X (M₀ - j).toNat p * Y ((M₀ - l).toNat - p) (M₀ - i).toNat
        + ∑ p ∈ range ((M₀ - j).toNat + 1),
          X p (M₀ - l).toNat * Y (M₀ - i).toNat ((M₀ - j).toNat - p)
      = -∑ u ∈ Icc (-((M₀ : ℤ) - mY)) (lam + ((M₀ : ℤ) - mX)),
          chronTab Y M₀ u i
            * (chronTab X M₀ (lam - u) j + chronTab X M₀ (lam - u) l) := by
  rw [polTerm_eq hY (N := N) (by omega) (by omega),
    Int.toNat_of_nonneg (show (0 : ℤ) ≤ M₀ - i by omega),
    Int.toNat_of_nonneg (show (0 : ℤ) ≤ M₀ - j by omega),
    Int.toNat_of_nonneg (show (0 : ℤ) ≤ M₀ - l by omega)]
  set f : ℤ → K := fun t => zent Y (M₀ - i) t
    * (zent X (M₀ - j - t) (M₀ - l) - zent X (M₀ - j) (M₀ - l - t)) with hf
  have supp : ∀ t, f t ≠ 0 → t ∈ Icc (0 : ℤ) N
      ∧ t ∈ (Icc (-((M₀ : ℤ) - mY)) (lam + ((M₀ : ℤ) - mX))).map (addLeftEmbedding i) := by
    intro t ht
    have h0 : 0 ≤ t := by
      by_contra h
      exact ht (by simp only [hf, zent_neg_right Y (show t < 0 by omega), zero_mul])
    have h2 : t ≤ N := by
      by_contra h
      exact ht (by
        simp only [hf]
        rw [zent_neg_left X (by omega), zent_neg_right X (by omega), sub_zero, mul_zero])
    have h1 : -((M₀ : ℤ) - mY) ≤ t - i := by
      by_contra h
      exact ht (by
        simp only [hf]
        rw [zent_eq_zero lowY (by omega), zero_mul])
    have h3 : t - i ≤ lam + ((M₀ : ℤ) - mX) := by
      by_contra h
      exact ht (by
        simp only [hf]
        rw [zent_eq_zero lowX (by omega), zent_eq_zero lowX (by omega), sub_zero, mul_zero])
    refine ⟨mem_Icc.2 ⟨h0, h2⟩, mem_map.2 ⟨t - i, mem_Icc.2 ⟨h1, h3⟩, ?_⟩⟩
    change i + (t - i) = t
    ring
  rw [sum_eq_of_support supp, sum_map, ← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  simp only [addLeftEmbedding_apply, hf, chronTab]
  rw [show (M₀ : ℤ) - j - (i + u) = l + (lam - u) by omega,
    show (M₀ : ℤ) - l - (i + u) = j + (lam - u) by omega,
    zent_skew hX (l + (lam - u))]
  ring

/-- **The cyclic identity of the chronological tables**: at three sites with
`i + j + l = M₀ - lam` the six products of the two tables on distinct legs cancel. -/
theorem pairSum_cyclic {X Y : ℕ → ℕ → K} (hX : ∀ i j, X i j = -X j i)
    (hY : ∀ i j, Y i j = -Y j i) {N M₀ mX mY : ℕ} (hM₀ : M₀ ≤ N)
    (lowX : ∀ i j, i + j < mX → X i j = 0) (lowY : ∀ i j, i + j < mY → Y i j = 0)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      (∑ p ∈ range (b + 1), X a p * Y (b - p) c + ∑ p ∈ range (a + 1), X p b * Y c (a - p))
        + (∑ p ∈ range (c + 1), X b p * Y (c - p) a
          + ∑ p ∈ range (b + 1), X p c * Y a (b - p))
        + (∑ p ∈ range (a + 1), X c p * Y (a - p) b
          + ∑ p ∈ range (c + 1), X p a * Y b (c - p)) = 0)
    {lam i j l : ℤ} (hi : (M₀ : ℤ) - N ≤ i) (hi' : i ≤ M₀) (hj : (M₀ : ℤ) - N ≤ j)
    (hj' : j ≤ M₀) (hl : (M₀ : ℤ) - N ≤ l) (hl' : l ≤ M₀) (sum : i + j + l = M₀ - lam) :
    let P := pairSum (chronTab X M₀) (chronTab Y M₀) ((M₀ : ℤ) - mX) ((M₀ : ℤ) - mY) lam
    (P i j + P i l) + (P j l + P j i) + (P l i + P l j) = 0 := by
  intro P
  -- reindex a leg by the grade of `U`
  have leg : ∀ i j l : ℤ,
      ∑ u ∈ Icc (-((M₀ : ℤ) - mY)) (lam + ((M₀ : ℤ) - mX)),
          chronTab Y M₀ u i * (chronTab X M₀ (lam - u) j + chronTab X M₀ (lam - u) l)
        = P j i + P l i := by
    intro i j l
    simp only [P, pairSum, mul_add, sum_add_distrib]
    congr 1 <;>
      refine sum_nbij' (fun u => lam - u) (fun u => lam - u) (fun u hu => ?_) (fun u hu => ?_)
        (fun u _ => by ring) (fun u _ => by ring) (fun u _ => by
          rw [sub_sub_cancel, mul_comm]) <;>
      (rw [mem_Icc] at hu ⊢; omega)
  have total := pol (M₀ - j).toNat (by omega) (M₀ - l).toNat (by omega) (M₀ - i).toNat
    (by omega)
  rw [pol_leg (lam := lam) hX hY hM₀ lowX lowY hi hi' hj hj' hl hl' sum,
    pol_leg (lam := lam) hX hY hM₀ lowX lowY hj hj' hl hl' hi hi' (by omega),
    pol_leg (lam := lam) hX hY hM₀ lowX lowY hl hl' hi hi' hj hj' (by omega),
    leg, leg, leg] at total
  linear_combination -total

/-! ## The split at two thresholds -/

/-- The older grades `u < α` of `U` on the leg `i`, with the difference of `V`. -/
def firstOld (U V : ℤ → ℤ → K) (hU hV lam α i j : ℤ) : K :=
  ∑ u ∈ (Icc (-hU) (lam + hV)).filter (· < α),
    U u i * (V (lam - u) j - V (lam - u) (i + j + u))

/-- The older grades `v < β` of `V`, `v ≤ lam - α`, on the leg `i`, with the difference
of `U`. -/
def secondOld (U V : ℤ → ℤ → K) (hU hV lam α β i j : ℤ) : K :=
  ∑ v ∈ (Icc (-hV) (lam + hU)).filter (fun v => v < β ∧ v ≤ lam - α),
    V v i * (U (lam - v) j - U (lam - v) (i + j + v))

/-- The products whose two grades reach the thresholds. -/
def midSum (U V : ℤ → ℤ → K) (hU hV lam α β i j l : ℤ) : K :=
  ∑ u ∈ (Icc (-hU) (lam + hV)).filter (fun u => α ≤ u ∧ u ≤ lam - β),
    U u i * (V (lam - u) j + V (lam - u) l)

theorem pairSum_split (U V : ℤ → ℤ → K) (hU hV lam α β i j : ℤ) :
    pairSum U V hU hV lam i j
      = ∑ u ∈ (Icc (-hU) (lam + hV)).filter (· < α), U u i * V (lam - u) j
        + ∑ v ∈ (Icc (-hV) (lam + hU)).filter (fun v => v < β ∧ v ≤ lam - α),
            V v j * U (lam - v) i
        + ∑ u ∈ (Icc (-hU) (lam + hV)).filter (fun u => α ≤ u ∧ u ≤ lam - β),
            U u i * V (lam - u) j := by
  have e : ∑ v ∈ (Icc (-hV) (lam + hU)).filter (fun v => v < β ∧ v ≤ lam - α),
        V v j * U (lam - v) i
      = ∑ u ∈ (Icc (-hU) (lam + hV)).filter (fun u => α ≤ u ∧ lam - β < u),
        U u i * V (lam - u) j := by
    refine sum_nbij' (fun v => lam - v) (fun u => lam - u) (fun v hv => ?_) (fun u hu => ?_)
      (fun v _ => by ring) (fun u _ => by ring) (fun v _ => by rw [sub_sub_cancel, mul_comm])
    · rw [mem_filter, mem_Icc] at hv ⊢
      omega
    · rw [mem_filter, mem_Icc] at hu ⊢
      omega
  rw [e, pairSum, ← sum_filter_add_sum_filter_not (Icc (-hU) (lam + hV)) (· < α), add_assoc]
  congr 1
  rw [← sum_filter_add_sum_filter_not ((Icc (-hU) (lam + hV)).filter fun u => ¬u < α)
    (fun u => lam - β < u), filter_filter, filter_filter]
  congr 1 <;> refine sum_congr (filter_congr fun u _ => ?_) fun _ _ => rfl <;> omega

/-- **`eq:higher-histories`** for two tables with the skew reflection at `M₀` which satisfy the
cyclic identity at the three sites.  It is symmetric in the two tables, so it serves both
orders of the readings. -/
theorem histories_of_pairSum {U V : ℤ → ℤ → K} {M₀ hU hV lam α β i j l : ℤ}
    (reflU : ∀ u i, U u i = -U u (M₀ - u - i)) (reflV : ∀ v i, V v i = -V v (M₀ - v - i))
    (sum : i + j + l = M₀ - lam)
    (cyc : let P := pairSum U V hU hV lam
      (P i j + P i l) + (P j l + P j i) + (P l i + P l j) = 0) :
    (firstOld U V hU hV lam α i j + secondOld U V hU hV lam α β i j
        + midSum U V hU hV lam α β i j l)
      + (firstOld U V hU hV lam α j l + secondOld U V hU hV lam α β j l
        + midSum U V hU hV lam α β j l i)
      + (firstOld U V hU hV lam α l i + secondOld U V hU hV lam α β l i
        + midSum U V hU hV lam α β l i j) = 0 := by
  have rV : ∀ i j l : ℤ, i + j + l = M₀ - lam → ∀ u : ℤ,
      V (lam - u) l = -V (lam - u) (i + j + u) := by
    intro i j l h u
    rw [reflV]
    congr 2
    omega
  have rU : ∀ i j l : ℤ, i + j + l = M₀ - lam → ∀ v : ℤ,
      U (lam - v) l = -U (lam - v) (i + j + v) := by
    intro i j l h v
    rw [reflU]
    congr 2
    omega
  have leg : ∀ i j l : ℤ, i + j + l = M₀ - lam →
      firstOld U V hU hV lam α i j + secondOld U V hU hV lam α β i j
          + midSum U V hU hV lam α β i j l
        = (∑ u ∈ (Icc (-hU) (lam + hV)).filter (· < α), U u i * V (lam - u) j
          + ∑ u ∈ (Icc (-hU) (lam + hV)).filter (· < α), U u i * V (lam - u) l)
          + (∑ v ∈ (Icc (-hV) (lam + hU)).filter (fun v => v < β ∧ v ≤ lam - α),
              V v i * U (lam - v) j
            + ∑ v ∈ (Icc (-hV) (lam + hU)).filter (fun v => v < β ∧ v ≤ lam - α),
              V v i * U (lam - v) l)
          + (∑ u ∈ (Icc (-hU) (lam + hV)).filter (fun u => α ≤ u ∧ u ≤ lam - β),
              U u i * V (lam - u) j
            + ∑ u ∈ (Icc (-hU) (lam + hV)).filter (fun u => α ≤ u ∧ u ≤ lam - β),
              U u i * V (lam - u) l) := by
    intro i j l h
    unfold firstOld secondOld midSum
    simp only [mul_add, ← sum_add_distrib]
    congr 1
    congr 1
    · refine sum_congr rfl fun u _ => ?_
      rw [rV i j l h]
      ring
    · refine sum_congr rfl fun v _ => ?_
      rw [rU i j l h]
      ring
  have c := cyc
  simp only [pairSum_split U V hU hV lam α β] at c
  rw [leg i j l sum, leg j l i (by omega), leg l i j (by omega)]
  linear_combination c

open SkewGluing

variable {F G : Diagram}

/-- **`eq:higher-histories` from actual words.**  `F`, `G` are connected with equal cell Schur
functions, `φ` is a common change of variable, the changed differences of the two headings have
least totals at least `mX`, `mY`, and `M₀` is a base length up to the span. -/
theorem higher_histories {N M₀ mX mY : ℕ} (h : Coequal F G N) {φ : PowerSeries HField}
    (hφ : PowerSeries.constantCoeff φ = 0) (hM₀ : M₀ ≤ N)
    (lowX : ∀ i j, i + j < mX → substXY φ (ent h.xM) i j = 0)
    (lowY : ∀ i j, i + j < mY → substXY φ (ent h.turn.xM) i j = 0)
    {lam α β i j l : ℤ} (hi : (M₀ : ℤ) - N ≤ i) (hi' : i ≤ M₀) (hj : (M₀ : ℤ) - N ≤ j)
    (hj' : j ≤ M₀) (hl : (M₀ : ℤ) - N ≤ l) (hl' : l ≤ M₀) (sum : i + j + l = M₀ - lam) :
    let U := chronTab (substXY φ (ent h.xM)) M₀
    let V := chronTab (substXY φ (ent h.turn.xM)) M₀
    let hU := (M₀ : ℤ) - mX
    let hV := (M₀ : ℤ) - mY
    (firstOld U V hU hV lam α i j + secondOld U V hU hV lam α β i j
        + midSum U V hU hV lam α β i j l)
      + (firstOld U V hU hV lam α j l + secondOld U V hU hV lam α β j l
        + midSum U V hU hV lam α β j l i)
      + (firstOld U V hU hV lam α l i + secondOld U V hU hV lam α β l i
        + midSum U V hU hV lam α β l i j) = 0 := by
  intro U V hU hV
  have sX := substXY_skew φ h.ent_skew
  have sY := substXY_skew φ h.turn.ent_skew
  exact histories_of_pairSum (chronTab_reflect sX M₀) (chronTab_reflect sY M₀) sum
    (pairSum_cyclic sX sY hM₀ lowX lowY
      (fun a ha b hb c hc => polarized_subst hφ (ent h.xM) (ent h.turn.xM)
        (fun a ha b hb c hc => h.polarized ha hb hc) ha hb hc) hi hi' hj hj' hl hl' sum)

end SkewExistenceAyb
