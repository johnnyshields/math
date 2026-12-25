/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowLowOnlyTests

/-!
# Physical score links for low-only tests

The current producer is fitted only through score `R-1`.  Thus its actual
extension reads the table of age `R-ell` for `a < ell < R`, not the age
`R-a` attached to the leading score `ell=a`.
-/

namespace SkewExistenceAyb.History

open Finset
open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {Y : ℕ → ℕ → HField}

/-- For two true short-row starts separated by `P`, both readings of a
strictly later score are in the fitted interval.  Only then is the linked
`P`-period applied. -/
theorem preterminal_score_periodic_difference
    {a q P R W : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField} {n v s τ : ℕ}
    (h : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    [NeZero q] {ell y i : ℕ} (aell : a < ell) (ellR : ell ≤ R) (yl : y ≤ ell)
    (start : R - y + 1 ≤ i) (finish : i + P ≤ R - 1) :
    cycleY Y n (v + (R - ell) * s) (((i * s + τ : ℕ) : ℤ) - ((ell - y) * s : ℕ)) -
        cycleY Y n (v + (R - ell) * s) ((i * s + τ : ℕ) : ℤ) =
    cycleY Y n (v + (R - ell) * s) ((((i + P) * s + τ : ℕ) : ℤ) - ((ell - y) * s : ℕ)) -
        cycleY Y n (v + (R - ell) * s) (((i + P) * s + τ : ℕ) : ℤ) := by
  have reads : ∀ j : ℕ, R - y + 1 ≤ j → j ≤ R - 1 →
      cycleY Y n (v + (R - ell) * s) (((j * s + τ : ℕ) : ℤ)) =
          gridTableCompletion Y n v s τ 1 P q (R - ell) (j : ZMod q) ∧
      cycleY Y n (v + (R - ell) * s)
          (((j * s + τ : ℕ) : ℤ) - ((ell - y) * s : ℕ)) =
          gridTableCompletion Y n v s τ 1 P q (R - ell) ((j : ZMod q) + y - ell) := by
    intro j st fi
    have yR : y ≤ R := by omega
    have wW : R - ell ≤ W := by have := h.total; omega
    have rd : ((R - y : ℕ) : ℤ) = R - y := Nat.cast_sub yR
    have le : ((R - ell : ℕ) : ℤ) = R - ell := Nat.cast_sub ellR
    have r1 : ((R - 1 : ℕ) : ℤ) = R - 1 := by omega
    have st' : ((R - y + 1 : ℕ) : ℤ) ≤ j := by exact_mod_cast st
    have fi' : (j : ℤ) ≤ ((R - 1 : ℕ) : ℤ) := by exact_mod_cast fi
    have bounds := grid_earlier_linked_reads (R := R) h yl wW (j : ℤ)
      (by push_cast at st'; omega) (by omega)
      (by push_cast at st'; omega) (by omega)
    simpa only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast] using bounds
  have r₀ := reads i start (by omega)
  have r₁ := reads (i + P) (by omega) finish
  have per : ∀ z : ℤ, gridTableCompletion Y n v s τ 1 P q (R - ell) ((z + P : ℤ) : ZMod q) =
      gridTableCompletion Y n v s τ 1 P q (R - ell) (z : ZMod q) := by
    intro z
    rw [gridTableCompletion_read _ _ _ _ _ _ _ _ _ h.P_dvd,
      gridTableCompletion_read _ _ _ _ _ _ _ _ _ h.P_dvd]
    exact tableExt_periodic (table Y n v s τ) 1 P (R - ell) z
  have p₀ := per (i : ℤ)
  have p₁ := per ((i : ℤ) + y - ell)
  have iz : ((i + P : ℕ) : ZMod q) = (i : ZMod q) + P := by simp
  rw [iz] at r₁
  have p₀' : gridTableCompletion Y n v s τ 1 P q (R - ell) ((i : ZMod q) + P) =
      gridTableCompletion Y n v s τ 1 P q (R - ell) (i : ZMod q) := by simpa using p₀
  have p₁' : gridTableCompletion Y n v s τ 1 P q (R - ell) ((i : ZMod q) + P + y - ell) =
      gridTableCompletion Y n v s τ 1 P q (R - ell) ((i : ZMod q) + y - ell) := by
    convert p₁ using 1 <;> congr 2 <;> push_cast <;> ring
  rw [r₀.1, r₀.2, r₁.1, r₁.2, p₀', p₁']

/-- On two physical starts separated by `P`, every score after `a`,
including the terminal score `R`, cancels.  The leading-score age `R-a`
is outside the preterminal producer and is retained exactly. -/
theorem physical_score_difference_is_leading
    {a q P R W : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    {X : ℕ → ℕ → HField} {n v s τ : ℕ}
    (h : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    [NeZero q] {y i : ℕ} (aR : a < R)
    (start : R - y + 1 ≤ i) (finish : i + P ≤ R - 1) :
    earlyScore X Y n a R s v y (i * s + τ) -
        earlyScore X Y n a R s v y ((i + P) * s + τ) =
      if y < a then X (y * s) ((a - y) * s) *
        ((cycleY Y n (v + (R - a) * s)
              (((i * s + τ : ℕ) : ℤ) - ((a - y) * s : ℕ)) -
            cycleY Y n (v + (R - a) * s) ((i * s + τ : ℕ) : ℤ)) -
         (cycleY Y n (v + (R - a) * s)
              ((((i + P) * s + τ : ℕ) : ℤ) - ((a - y) * s : ℕ)) -
            cycleY Y n (v + (R - a) * s) (((i + P) * s + τ : ℕ) : ℤ))) else 0 := by
  unfold earlyScore
  rw [← sum_sub_distrib, sum_eq_single a]
  · split_ifs <;> ring
  · intro ell hell ne
    have ar := mem_Icc.mp hell
    by_cases yl : y < ell
    · have per := preterminal_score_periodic_difference h (ell := ell) (y := y) (i := i)
        (by omega) ar.2 yl.le start finish
      rw [ite_eq_left yl, ite_eq_left yl, per, sub_self]
    · simp [yl]
  · intro na
    exact (na (mem_Icc.mpr ⟨le_rfl, aR.le⟩)).elim

/-- The exact remaining equation after the producer cancels every later
score.  The leading-score term and all three post-leg differences are kept. -/
theorem physical_paired_leading_residual
    {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField}
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ κ y i τ c₀ c₁ : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    (lists : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n κ s τ))
    [NeZero q] (aR : a < R) (start : R - y + 1 ≤ i) (finish : i + P ≤ R - 1)
    (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ ≤ s)
    (NR : N = R * s + γ) (am : a * s = m)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ)
    (t₀ : FittedRegular N n R s γ κ y (i * s + τ) c₀)
    (t₁ : FittedRegular N n R s γ κ y ((i + P) * s + τ) c₁) :
    (if y < a then X (y * s) ((a - y) * s) *
        ((cycleY Y n (κ + (R - a) * s)
              (((i * s + τ : ℕ) : ℤ) - ((a - y) * s : ℕ)) -
            cycleY Y n (κ + (R - a) * s) ((i * s + τ : ℕ) : ℤ)) -
         (cycleY Y n (κ + (R - a) * s)
              ((((i + P) * s + τ : ℕ) : ℤ) - ((a - y) * s : ℕ)) -
            cycleY Y n (κ + (R - a) * s) (((i + P) * s + τ : ℕ) : ℤ))) else 0) =
      (firstPostLeg X Y n R s κ (y * s) (i * s + τ) -
        firstPostLeg X Y n R s κ (y * s) ((i + P) * s + τ)) +
      (firstPostLeg X Y n R s κ (i * s + τ) c₀ -
        firstPostLeg X Y n R s κ ((i + P) * s + τ) c₁) +
      (firstPostLeg X Y n R s κ c₀ ((y * s : ℕ) : ℤ) -
        firstPostLeg X Y n R s κ c₁ ((y * s : ℕ) : ℤ)) := by
  have before := physical_score_difference_is_leading (X := X) lists aR start finish
  have tests := paired_fitted_tests H s0 γs γκ κs NR am grid first t₀ t₁
  exact before.symm.trans tests

/-- If the leading score is absent at this actual grid argument, the whole
pair of physical score sums agrees without any linked-score premise. -/
theorem physical_scores_equal_of_leading_zero
    {a q P R W : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    {X : ℕ → ℕ → HField} {n v s τ : ℕ}
    (h : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    [NeZero q] {y i : ℕ} (aR : a < R)
    (start : R - y + 1 ≤ i) (finish : i + P ≤ R - 1)
    (leading_zero : X (y * s) ((a - y) * s) = 0) :
    earlyScore X Y n a R s v y (i * s + τ) =
      earlyScore X Y n a R s v y ((i + P) * s + τ) := by
  have row := physical_score_difference_is_leading (X := X) h aR start finish
  have eq : earlyScore X Y n a R s v y (i * s + τ) -
      earlyScore X Y n a R s v y ((i + P) * s + τ) = 0 := by
    simpa [leading_zero] using row
  exact sub_eq_zero.mp eq

/-- Both tests at starts `R-1-P` and `R-1` fit physically, for
`P+2≤y<R`.  Their other exponents move oppositely by `P s`. -/
theorem early_period_fitted {N n R s γ κ P y τ σ : ℕ}
    (s0 : 0 < s) (NR : N = R * s + γ) (Py : P + 2 ≤ y) (yR : y < R)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + κ = (R - 1) * s + τ + σ) :
    FittedRegular N n R s γ κ y ((R - 1 - P) * s + τ) ((R - y + P) * s + σ) ∧
    FittedRegular N n R s γ κ y ((R - 1) * s + τ) ((R - y) * s + σ) := by
  have second := early_regular_triple s0 NR (show 0 < y by omega) yR τ0 τs σ0 σs split
  have bstep : (R - 1 - P) * s + P * s = (R - 1) * s := by
    rw [← add_mul]
    congr 1
    omega
  have cstep : (R - y) * s + P * s = (R - y + P) * s := by rw [add_mul]
  have lowerB : s ≤ (R - 1 - P) * s := by
    have := Nat.mul_le_mul_right s (show 1 ≤ R - 1 - P by omega)
    simpa using this
  have lowerC : s ≤ (R - y) * s := by
    have := Nat.mul_le_mul_right s (show 1 ≤ R - y by omega)
    simpa using this
  have boundC : (R - y + P) * s ≤ (R - 1) * s :=
    Nat.mul_le_mul_right s (by omega)
  have boundRs : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have pb : ¬s ∣ (R - 1 - P) * s + τ := by
    intro d
    have : s ∣ τ := (Nat.dvd_add_right (dvd_mul_left s (R - 1 - P))).1 d
    exact (Nat.not_dvd_of_pos_of_lt τ0 τs) this
  have pc : ¬s ∣ (R - y + P) * s + σ := by
    intro d
    have : s ∣ σ := (Nat.dvd_add_right (dvd_mul_left s (R - y + P))).1 d
    exact (Nat.not_dvd_of_pos_of_lt σ0 σs) this
  rcases second with ⟨sum, yN, bN, cN, pb1, pc1, yb, bb, cb⟩
  constructor
  · exact ⟨by omega, yN, by omega, by omega, pb, pc, yb, by omega, by omega⟩
  · exact ⟨sum, yN, bN, cN, pb1, pc1, yb, bb, cb⟩

/-- The producer from the actual arrays yields physical score equality
when the leading score is absent.  No table equality is assumed. -/
theorem scores_equal_from_arrays
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ v τ σ y i : ℕ} (s0 : 0 < s) (sp : s ∣ p) (aR : m / s < R)
    (_γs : γ < s) (vs : v < s) (_NR : N = R * s + γ)
    {l' : ℤ} (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ R γ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (start : R - y + 1 ≤ i) (finish : i + p / s ≤ R - 1)
    (leading_zero : X (y * s) ((m / s - y) * s) = 0) :
    earlyScore X Y n (m / s) R s v y (i * s + τ) =
      earlyScore X Y n (m / s) R s v y ((i + p / s) * s + τ) := by
  have R0 : 0 < R := Nat.pos_of_ne_zero (fun e => by subst R; exact (Nat.not_lt_zero _) aR)
  have step : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have grid' : ∀ u u', u + u' ≤ (R - 1) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' :=
    fun u u' le => grid u u' (by omega)
  have lists := current_lists_of_arrays data LD pQ lowm mN pre s0 sp aR split grid'
  have q0 := (leadScore_facts data LD pQ lowm mN s0 sp).2.1
  let : NeZero (Q / s) := ⟨q0.ne'⟩
  exact physical_scores_equal_of_leading_zero lists aR start finish leading_zero

/-- The leading-score multiplier is automatically zero at or beyond its
score; this does not assert vanishing at a proper active leading site. -/
theorem leading_score_zero_at_or_after
    {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField}
    (H : ArrayFacts N m n (ent h.xM) X Y) {a s y : ℕ} (ay : a ≤ y) :
    X (y * s) ((a - y) * s) = 0 := by
  rw [Nat.sub_eq_zero_of_le ay, zero_mul, H.X_skew, H.X_row, neg_zero]

/-- Remainder two: its unique positive split avoids the cost exactly when
the cost is not one. -/
theorem remainder_two_fitted_split {s κ : ℕ} (s2 : 2 < s) (κ1 : κ ≠ 1) :
    ∃ τ σ, 0 < τ ∧ τ < s ∧ 0 < σ ∧ σ < s ∧
      τ + σ = 2 ∧ τ ≠ κ ∧ σ ≠ κ := by
  exact ⟨1, 1, by omega⟩

/-- At remainder two and cost one, both private legs lie on the cost
residue, so an off-cost elimination is unavailable. -/
theorem remainder_two_cost_residue :
    ¬∃ τ σ : ℕ, 0 < τ ∧ 0 < σ ∧ τ + σ = 2 ∧ τ ≠ 1 ∧ σ ≠ 1 := by
  rintro ⟨τ, σ, τ0, σ0, sum, τκ, σκ⟩
  omega

/-- The two physical period-separated tests at remainder two.  No
nonvanishing or elimination of either private post leg is assumed. -/
theorem remainder_two_period_tests {N n R s γ κ P y : ℕ}
    (s2 : 2 < s) (NR : N = R * s + γ) (Py : P + 2 ≤ y) (yR : y < R)
    (split : n + κ = (R - 1) * s + 2) :
    FittedRegular N n R s γ κ y ((R - 1 - P) * s + 1) ((R - y + P) * s + 1) ∧
    FittedRegular N n R s γ κ y ((R - 1) * s + 1) ((R - y) * s + 1) := by
  exact early_period_fitted (by omega) NR Py yR (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The two physical period-separated tests at remainder three, with the
orientation `(τ,σ)=(1,2)`. -/
theorem remainder_three_period_tests {N n R s γ κ P y : ℕ}
    (s3 : 3 < s) (NR : N = R * s + γ) (Py : P + 2 ≤ y) (yR : y < R)
    (split : n + κ = (R - 1) * s + 3) :
    FittedRegular N n R s γ κ y ((R - 1 - P) * s + 1) ((R - y + P) * s + 2) ∧
    FittedRegular N n R s γ κ y ((R - 1) * s + 1) ((R - y) * s + 2) := by
  exact early_period_fitted (by omega) NR Py yR (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Remainder three: its two positive splits both use residues one and two. -/
theorem remainder_three_fitted_split {s κ : ℕ} (s3 : 3 < s)
    (κ1 : κ ≠ 1) (κ2 : κ ≠ 2) :
    ∃ τ σ, 0 < τ ∧ τ < s ∧ 0 < σ ∧ σ < s ∧
      τ + σ = 3 ∧ τ ≠ κ ∧ σ ≠ κ := by
  exact ⟨1, 2, by omega⟩

/-- When either residue one or two is the cost, no off-cost split of three
exists; the private legs must instead remain in the paired equation. -/
theorem remainder_three_cost_residue {κ : ℕ} (cost : κ = 1 ∨ κ = 2) :
    ¬∃ τ σ : ℕ, 0 < τ ∧ 0 < σ ∧ τ + σ = 3 ∧ τ ≠ κ ∧ σ ≠ κ := by
  rintro ⟨τ, σ, τ0, σ0, sum, τκ, σκ⟩
  rcases cost with h | h <;> omega

/-- An actual low-only active post gives the scalar relation without any
assumed linked-score equality when the leading score at `y` is absent.  The
two starts are separated by the period `P=p/s`, not by an unjustified unit. -/
theorem low_post_scalar_from_arrays
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e κ L y τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (aR : m / s < R)
    (γs : γ < s) (es : e < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ) (nN : n + e = N)
    (Py : p / s + 2 ≤ y) (yR : y < R)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (τκ : τ ≠ κ) (σκ : σ ≠ κ)
    (split : n + κ = (R - 1) * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (low : LowOnlyAt X N R s L κ)
    (leading_zero : X (y * s) ((m / s - y) * s) = 0)
    (active : X (y * s) (R * s + κ - y * s) ≠ 0) :
    let b₀ := (R - 1 - p / s) * s + τ
    let b₁ := (R - 1) * s + τ
    cycleY Y n 0 b₀ - cycleY Y n 0 ((b₀ : ℤ) + y * s - R * s - κ) =
    cycleY Y n 0 b₁ - cycleY Y n 0 ((b₁ : ℤ) + y * s - R * s - κ) := by
  have am : m / s * s = m := Nat.div_mul_cancel (sp.trans LD.p_dvd)
  have reg : RegularSplit s n ((N : ℤ) - n) κ ((R - 1 : ℕ) : ℤ) τ σ R γ :=
    { s_pos := by exact_mod_cast s0
      v0 := by omega
      vs := by exact_mod_cast κs
      e0 := by omega
      es := by omega
      γ0 := by omega
      γs := by exact_mod_cast γs
      total := by
        have nr := congrArg (fun z : ℕ => (z : ℤ)) NR
        push_cast at nr
        omega
      split := by exact_mod_cast split
      τ0 := by exact_mod_cast τ0
      τs := by exact_mod_cast τs
      σ0 := by exact_mod_cast σ0
      σs := by exact_mod_cast σs }
  have fit := early_period_fitted s0 NR Py yR τ0 τs σ0 σs split
  have ieq : R - 1 - p / s + p / s = R - 1 := by omega
  have same := scores_equal_from_arrays data LD pQ lowm mN pre s0 sp aR γs κs NR reg grid
    (i := R - 1 - p / s) (y := y) (by omega) (by omega) leading_zero
  rw [ieq] at same
  obtain ⟨t₀, t₁⟩ := fit
  have row := paired_tests_off_cost (arrayFacts data pre) s0 γs γκ κs NR am grid first
    (low_only_grid_private low) t₀ t₁
    (by simpa [Nat.add_mod, Nat.mod_eq_of_lt τs] using τκ)
    (by simpa [Nat.add_mod, Nat.mod_eq_of_lt σs] using σκ)
    (by simpa [Nat.add_mod, Nat.mod_eq_of_lt τs] using τκ)
    (by simpa [Nat.add_mod, Nat.mod_eq_of_lt σs] using σκ)
  rw [same, sub_self] at row
  have active' : postCoeff X R s κ (y * s) ≠ 0 := by
    unfold postCoeff
    rw [ite_eq_left (by
      have := Nat.mul_le_mul_right s yR.le
      omega)]
    exact active
  unfold firstPostLeg at row
  have z : postCoeff X R s κ (y * s) *
      ((cycleY Y n 0 (((R - 1 - p / s) * s + τ : ℕ) : ℤ) -
          cycleY Y n 0 ((((R - 1 - p / s) * s + τ : ℕ) : ℤ) + (y * s : ℕ) - R * s - κ)) -
       (cycleY Y n 0 (((R - 1) * s + τ : ℕ) : ℤ) -
          cycleY Y n 0 ((((R - 1) * s + τ : ℕ) : ℤ) + (y * s : ℕ) - R * s - κ))) = 0 := by
    linear_combination -row
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left active')
  simpa only [Nat.cast_mul] using eq

end SkewExistenceAyb.History
