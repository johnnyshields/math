/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowLowScoreLinks

/-!
# The true terminal-age anchor at the first all-argument post

The anchor test is made at the physical score `a-q`.  No value of the age
`R-a` table is read from the producer fitted only through `R-1-a`.
-/

namespace SkewExistenceAyb.History

open Finset
open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

/-- At any real fitted regular anchor triple off the cost residue, the actual
first-post terms on both private legs vanish and normalization kills the
anchor post.  The resulting `q`-step concerns the true table at age `R-a`.
This does not require the high-protected residual or the terminal fitted list. -/
theorem early_anchor_step_fitted
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (above : Normalized (m + p) m Q p X)
    {R s γ κ τ i c : ℕ} (s0 : 0 < s) (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (support : GridPrivateAt X N R s κ)
    (fit : FittedRegular N n R s γ κ (m / s - Q / s) (i * s + τ) c)
    (rb : (i * s + τ) % s ≠ κ) (rc : c % s ≠ κ) :
    table Y n κ s τ (R - m / s) i =
      table Y n κ s τ (R - m / s) ((i : ℤ) - (Q / s : ℕ)) := by
  obtain ⟨total, yN, bN, cN, pb, pc, yb, bb, cb⟩ := fit
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  set a := m / s with ha
  set q := Q / s with hq
  have am : a * s = m := Nat.div_mul_cancel (sp.trans LD.p_dvd)
  have qs : q * s = Q := Nat.div_mul_cancel (sp.trans pQ)
  have qa : q < a := by omega
  have width : (R - a + 1) * s ≤ p := by
    have h := Nat.mul_le_mul_right s (show R - a + 1 ≤ p / s by omega)
    rwa [Nat.div_mul_cancel sp] at h
  have RN : R * s ≤ N := by omega
  set y := a - q with hy
  have later : ∀ c ∈ Icc (a + 1) R, X (y * s) ((c - y) * s) = 0 := by
    intro c hc
    exact anchor_later pre s0 am qs qa.le RN width c (by have := mem_Icc.mp hc; omega)
      (mem_Icc.mp hc).2
  have post : ∀ u ∈ Ioc γ κ, postCoeff X R s u (y * s) = 0 := by
    intro u hu
    have u' := mem_Ioc.mp hu
    exact anchor_post above am qs qa.le aR.le u'.1 (by omega) width
  have active : X (y * s) ((a - y) * s) ≠ 0 := by
    have e1 : y * s = m - Q := by rw [hy, Nat.sub_mul, am, qs]
    have e2 : (a - y) * s = Q := by rw [show a - y = q by omega, qs]
    rw [e1, e2, H.diag _ _ (by omega), h.ent_skew]
    exact neg_ne_zero.2 data.activeX
  have zb : charge X Y n R s γ κ (i * s + τ) c = 0 := by
    rw [first_post_charge γκ first bN (first_leg_fits κs.le NR bb)]
    unfold firstPostLeg
    rw [private_post_zero_off_cost κs NR support bN bb pb rb, zero_mul]
  have zc : charge X Y n R s γ κ c (y * s : ℕ) = 0 := by
    rw [first_post_charge γκ first cN (first_leg_fits κs.le NR cb)]
    unfold firstPostLeg
    rw [private_post_zero_off_cost κs NR support cN cb pc rc, zero_mul]
  have step := grid_anchor_physical_step H s0 γs am aR.le (show y < a by omega)
    total grid pb pc yN bN cN active later post zb zc
  have shift : (i : ℤ) + (y : ℤ) - (a : ℤ) = (i : ℤ) - q := by
    rw [hy, Nat.cast_sub qa.le]
    ring
  rwa [shift] at step

/-- The unabridged actual anchor equation, including both private first-post
terms.  It remains valid on the cost residues where they cannot be discarded. -/
theorem early_anchor_measured
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (above : Normalized (m + p) m Q p X)
    {R s γ κ τ i c : ℕ} (s0 : 0 < s) (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ)
    (fit : FittedRegular N n R s γ κ (m / s - Q / s) (i * s + τ) c) :
    let a := m / s
    let y := a - Q / s
    X (y * s) ((a - y) * s) *
      (cycleY Y n (κ + (R - a) * s)
          (((i * s + τ : ℕ) : ℤ) - ((a - y) * s : ℕ)) -
       cycleY Y n (κ + (R - a) * s) ((i * s + τ : ℕ) : ℤ)) =
      firstPostLeg X Y n R s κ (i * s + τ) c +
      firstPostLeg X Y n R s κ c ((y * s : ℕ) : ℤ) := by
  obtain ⟨total, yN, bN, cN, pb, pc, yb, bb, cb⟩ := fit
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  set a := m / s with ha
  set q := Q / s with hq
  have am : a * s = m := Nat.div_mul_cancel (sp.trans LD.p_dvd)
  have qs : q * s = Q := Nat.div_mul_cancel (sp.trans pQ)
  have qa : q < a := by omega
  have width : (R - a + 1) * s ≤ p := by
    have h := Nat.mul_le_mul_right s (show R - a + 1 ≤ p / s by omega)
    rwa [Nat.div_mul_cancel sp] at h
  have RN : R * s ≤ N := by omega
  set y := a - q with hy
  have later := anchor_later pre s0 am qs qa.le RN width
  have post : postCoeff X R s κ (y * s) = 0 :=
    anchor_post above am qs qa.le aR.le γκ κs width
  have row := first_all_post_fitted_row H s0 γs γκ κs.le NR am total grid pb pc yN bN cN first yb bb cb
  have only :
      ∑ j ∈ Icc a R, (if y < j then X (y * s) ((j - y) * s) *
        (cycleY Y n (κ + (R - j) * s) (((i * s + τ : ℕ) : ℤ) - ((j - y) * s : ℕ)) -
          cycleY Y n (κ + (R - j) * s) (i * s + τ : ℕ)) else 0) =
      X (y * s) ((a - y) * s) *
        (cycleY Y n (κ + (R - a) * s) (((i * s + τ : ℕ) : ℤ) - ((a - y) * s : ℕ)) -
          cycleY Y n (κ + (R - a) * s) (i * s + τ : ℕ)) := by
    rw [sum_eq_single a]
    · rw [ite_eq_left (show y < a by omega)]
    · intro j hj ne
      have jr := mem_Icc.mp hj
      by_cases yj : y < j
      · rw [ite_eq_left yj, later j (by omega) jr.2, zero_mul]
      · rw [ite_eq_right yj]
    · intro absent
      exact (absent (mem_Icc.mpr ⟨le_rfl, aR.le⟩)).elim
  rw [only] at row
  unfold firstPostLeg at row
  rw [post, zero_mul, zero_add] at row
  exact row

/-- The early regular row has the extra true start `R-y`.  At every start
through `R-1` both private exponents and the grid exponent are physical. -/
theorem early_anchor_regular_fit
    {N n R s γ κ y τ σ i : ℕ} (_s0 : 0 < s) (NR : N = R * s + γ)
    (y0 : 0 < y) (yR : y < R) (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + κ = (R - 1) * s + τ + σ)
    (start : R - y ≤ i) (finish : i ≤ R - 1) :
    FittedRegular N n R s γ κ y (i * s + τ) (((R - y) + (R - 1 - i)) * s + σ) := by
  have ysum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_of_le yR.le]
  have is : i * s + (R - 1 - i) * s = (R - 1) * s := by
    rw [← add_mul, Nat.add_sub_of_le finish]
  have step : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have ilo : 1 ≤ i := by omega
  have jlo : 1 ≤ R - y + (R - 1 - i) := by omega
  have jhi : R - y + (R - 1 - i) ≤ R - 1 := by omega
  have ylo : 1 ≤ y := by omega
  have ib := Nat.mul_le_mul_right s finish
  have jb := Nat.mul_le_mul_right s jhi
  have yl := Nat.mul_le_mul_right s ylo
  have il := Nat.mul_le_mul_right s ilo
  have jl := Nat.mul_le_mul_right s jlo
  have bp : ¬s ∣ i * s + τ := by
    intro d
    exact (Nat.not_dvd_of_pos_of_lt τ0 τs) ((Nat.dvd_add_right (dvd_mul_left s i)).1 d)
  have cp : ¬s ∣ (R - y + (R - 1 - i)) * s + σ := by
    intro d
    exact (Nat.not_dvd_of_pos_of_lt σ0 σs)
      ((Nat.dvd_add_right (dvd_mul_left s _)).1 d)
  change y * s + (i * s + τ) + ((R - y + (R - 1 - i)) * s + σ) =
      R * s + (n + κ) ∧ y * s ≤ N ∧ i * s + τ ≤ N ∧
      (R - y + (R - 1 - i)) * s + σ ≤ N ∧ ¬s ∣ i * s + τ ∧
      ¬s ∣ (R - y + (R - 1 - i)) * s + σ ∧
      s ≤ y * s ∧ s ≤ i * s + τ ∧ s ≤ (R - y + (R - 1 - i)) * s + σ
  refine ⟨?_, ?_, ?_, ?_, bp, cp, ?_, ?_, ?_⟩
  · rw [add_mul]
    omega
  · omega
  · omega
  · omega
  · simpa using yl
  · omega
  · omega

/-- The exact off-cost residue hypotheses for all starts on the anchor row
come from the two genuine residues, not from a profile completion. -/
theorem early_anchor_q_step
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (above : Normalized (m + p) m Q p X)
    {R s γ κ τ σ i : ℕ} (s0 : 0 < s) (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (τκ : τ ≠ κ) (σκ : σ ≠ κ)
    (split : n + κ = (R - 1) * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (support : GridPrivateAt X N R s κ)
    (start : R - (m / s - Q / s) ≤ i) (finish : i ≤ R - 1) :
    table Y n κ s τ (R - m / s) i =
      table Y n κ s τ (R - m / s) ((i : ℤ) - (Q / s : ℕ)) := by
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have y0 : 0 < m / s - Q / s := by omega
  have yR : m / s - Q / s < R := by omega
  have fit := early_anchor_regular_fit s0 NR y0 yR τ0 τs σ0 σs split start finish
  apply early_anchor_step_fitted data LD pQ lowm mN pre above s0 sp aR RP γs γκ κs NR grid first support fit
  · simpa [Nat.add_mod, Nat.mod_eq_of_lt τs] using τκ
  · simpa [Nat.add_mod, Nat.mod_eq_of_lt σs] using σκ

/-- The true age-`R-a` table has an independent `q`-periodic extension on
its entire actual interval `[R-a,R-1]`.  It is obtained from the physical
anchor tests, not the preterminal producer. -/
theorem early_anchor_q_extension
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (above : Normalized (m + p) m Q p X)
    {R s γ κ τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (τκ : τ ≠ κ) (σκ : σ ≠ κ)
    (split : n + κ = (R - 1) * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (support : GridPrivateAt X N R s κ) :
    ∃ U : ℤ → HField, Function.Periodic U (Q / s : ℕ) ∧
      ∀ i, ((R - m / s : ℕ) : ℤ) ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
        U i = table Y n κ s τ (R - m / s) i := by
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have qa : Q / s ≤ m / s := by omega
  have ra : m / s ≤ R := aR.le
  have anchor : R - (m / s - Q / s) = R - m / s + Q / s := by omega
  apply exists_periodic_extension (table Y n κ s τ (R - m / s)) (Q / s) q0
    ((R - m / s : ℕ) : ℤ) ((R - 1 : ℕ) : ℤ)
  intro z lo hi
  have z0 : 0 ≤ z := by omega
  set i := z.toNat with hi'
  have iz : (i : ℤ) = z := Int.toNat_of_nonneg z0
  have ihi : i ≤ R - 1 := by exact_mod_cast (show (i : ℤ) ≤ ((R - 1 : ℕ) : ℤ) by omega)
  have ilow : R - (m / s - Q / s) ≤ i := by
    rw [anchor]
    exact_mod_cast (show (((R - m / s + Q / s : ℕ) : ℤ)) ≤ i by push_cast; omega)
  have step := early_anchor_q_step data LD pQ lowm mN pre above s0 sp aR RP γs γκ κs NR
    τ0 τs σ0 σs τκ σκ split grid first support ilow ihi
  rwa [iz] at step

/-- On the same true short interval, every score after the leading score
has equal differences at starts separated by the anchor step `q`. -/
theorem later_scores_q_difference
    {a q P R W : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    {Y : ℕ → ℕ → HField} {n v s τ : ℕ}
    (h : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    [NeZero q] {ell y i : ℕ} (aell : a < ell) (ellR : ell ≤ R) (yl : y ≤ ell)
    (start : R - y + 1 ≤ i) (finish : i + q ≤ R - 1) :
    cycleY Y n (v + (R - ell) * s) (((i * s + τ : ℕ) : ℤ) - ((ell - y) * s : ℕ)) -
        cycleY Y n (v + (R - ell) * s) ((i * s + τ : ℕ) : ℤ) =
    cycleY Y n (v + (R - ell) * s) ((((i + q) * s + τ : ℕ) : ℤ) - ((ell - y) * s : ℕ)) -
        cycleY Y n (v + (R - ell) * s) (((i + q) * s + τ : ℕ) : ℤ) := by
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
  have r₁ := reads (i + q) (by omega) finish
  have iz : ((i + q : ℕ) : ZMod q) = (i : ZMod q) := by simp
  rw [iz] at r₁
  rw [r₀.1, r₀.2, r₁.1, r₁.2]

/-- The true leading-age table gives the same difference at two fitted
starts separated by `q`.  Both shifted positions must also lie in its actual
interval; no completion is read before those bounds are proved. -/
theorem leading_age_q_difference
    {a q R n v s τ y i : ℕ} {Y : ℕ → ℕ → HField}
    (U : ℤ → HField) (per : Function.Periodic U (q : ℤ))
    (read : ∀ z, ((R - a : ℕ) : ℤ) ≤ z → z ≤ ((R - 1 : ℕ) : ℤ) →
      U z = table Y n v s τ (R - a) z)
    (aR : a < R) (ya : y < a) (start : R - y ≤ i) (finish : i + q ≤ R - 1) :
    cycleY Y n (v + (R - a) * s) (((i * s + τ : ℕ) : ℤ) - ((a - y) * s : ℕ)) -
        cycleY Y n (v + (R - a) * s) ((i * s + τ : ℕ) : ℤ) =
    cycleY Y n (v + (R - a) * s) ((((i + q) * s + τ : ℕ) : ℤ) - ((a - y) * s : ℕ)) -
        cycleY Y n (v + (R - a) * s) (((i + q) * s + τ : ℕ) : ℤ) := by
  have yR : y ≤ R := by omega
  have aR' : a ≤ R := aR.le
  have cast_a : ((R - a : ℕ) : ℤ) = R - a := Nat.cast_sub aR'
  have cast_y : ((R - y : ℕ) : ℤ) = R - y := Nat.cast_sub yR
  have cast_r : ((R - 1 : ℕ) : ℤ) = R - 1 := by omega
  have st : ((R - y : ℕ) : ℤ) ≤ i := by exact_mod_cast start
  have fi : (((i + q : ℕ) : ℤ)) ≤ ((R - 1 : ℕ) : ℤ) := by exact_mod_cast finish
  have r₀ := grid_table_read Y n v s τ (R - a) (i : ℤ)
  have r₁ := grid_table_read Y n v s τ (R - a) ((i + q : ℕ) : ℤ)
  have t₀ := grid_table_shift_read Y n v s τ R a y ya.le (i : ℤ)
  have t₁ := grid_table_shift_read Y n v s τ R a y ya.le ((i + q : ℕ) : ℤ)
  have u₀ := read (i : ℤ) (by omega) (by omega)
  have u₁ := read ((i + q : ℕ) : ℤ) (by omega) (by omega)
  have v₀ := read ((i : ℤ) + y - a) (by omega) (by omega)
  have v₁ := read (((i + q : ℕ) : ℤ) + y - a) (by omega) (by omega)
  have p₀ := per (i : ℤ)
  have p₁ := per ((i : ℤ) + y - a)
  push_cast at r₀ r₁ t₀ t₁ u₀ u₁ v₀ v₁ fi ⊢
  rw [r₀, r₁, t₀, t₁, ← u₀, ← u₁, ← v₀, ← v₁]
  have pe : (i : ℤ) + q + y - a = (i : ℤ) + y - a + q := by ring
  rw [pe, p₀, p₁]

/-- Every score, including an active leading score, cancels in the two
physical `q`-separated tests once the anchor supplies its own age period. -/
theorem all_scores_q_equal
    {a q P R W : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    {X Y : ℕ → ℕ → HField} {n v s τ : ℕ}
    (h : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    [NeZero q] (U : ℤ → HField) (per : Function.Periodic U (q : ℤ))
    (read : ∀ z, ((R - a : ℕ) : ℤ) ≤ z → z ≤ ((R - 1 : ℕ) : ℤ) →
      U z = table Y n v s τ (R - a) z)
    {y i : ℕ} (aR : a < R) (start : R - y + 1 ≤ i) (finish : i + q ≤ R - 1) :
    earlyScore X Y n a R s v y (i * s + τ) =
      earlyScore X Y n a R s v y ((i + q) * s + τ) := by
  unfold earlyScore
  apply sum_congr rfl
  intro ell hell
  have ar := mem_Icc.mp hell
  by_cases yl : y < ell
  · rw [ite_eq_left yl, ite_eq_left yl]
    by_cases ea : ell = a
    · subst ell
      rw [leading_age_q_difference U per read aR yl (by omega) finish]
    · rw [later_scores_q_difference h (by omega) ar.2 yl.le start finish]
  · simp [yl]

/-- The named `q+2 ≤ y < R` range supplies two actual tests and, with
off-cost residues, cancels all earlier scores including the active leading
multiplier.  The resulting scalar relation involves the genuine grid post. -/
theorem low_post_q_scalar_from_arrays
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (above : Normalized (m + p) m Q p X)
    {R s γ e κ L y τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (γs : γ < s) (es : e < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ) (nN : n + e = N)
    (qy : Q / s + 2 ≤ y) (yR : y < R)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (τκ : τ ≠ κ) (σκ : σ ≠ κ)
    (split : n + κ = (R - 1) * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (low : LowOnlyAt X N R s L κ)
    (active : X (y * s) (R * s + κ - y * s) ≠ 0) :
    let b₀ := (R - 1 - Q / s) * s + τ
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
  have step : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have grid' : ∀ u u', u + u' ≤ (R - 1) * s + κ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' :=
    fun u u' le => grid u u' (by omega)
  have lists := current_lists_of_arrays data LD pQ lowm mN pre s0 sp aR reg grid'
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  let : NeZero (Q / s) := ⟨q0.ne'⟩
  obtain ⟨U, per, read⟩ := early_anchor_q_extension data LD pQ lowm mN pre above s0 sp aR RP
    γs γκ κs NR τ0 τs σ0 σs τκ σκ split grid first (low_only_grid_private low)
  have ieq : R - 1 - Q / s + Q / s = R - 1 := by omega
  have same := all_scores_q_equal (X := X) lists U per read (i := R - 1 - Q / s) (y := y)
    aR (by omega) (by omega)
  rw [ieq] at same
  obtain ⟨t₀, t₁⟩ := early_period_fitted s0 NR qy yR τ0 τs σ0 σs split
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
      ((cycleY Y n 0 (((R - 1 - Q / s) * s + τ : ℕ) : ℤ) -
          cycleY Y n 0 ((((R - 1 - Q / s) * s + τ : ℕ) : ℤ) + (y * s : ℕ) - R * s - κ)) -
       (cycleY Y n 0 (((R - 1) * s + τ : ℕ) : ℤ) -
          cycleY Y n 0 ((((R - 1) * s + τ : ℕ) : ℤ) + (y * s : ℕ) - R * s - κ))) = 0 := by
    linear_combination -row
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left active')
  simpa only [Nat.cast_mul] using eq

/-- In the genuine early remainder range `T≥4`, an off-cost regular
phase exists and the preceding active-post scalar follows without assuming
a residue split, an active-leading zero, or an age-table period. -/
theorem low_post_q_scalar_wide_early
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (above : Normalized (m + p) m Q p X)
    {R s γ e κ L y : ℕ} (s0 : 0 < s) (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (γs : γ < s) (es : e < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ) (nN : n + e = N)
    (qy : Q / s + 2 ≤ y) (yR : y < R)
    (early : n + κ < R * s) (wide : 4 ≤ s + γ + κ - e)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (low : LowOnlyAt X N R s L κ)
    (active : X (y * s) (R * s + κ - y * s) ≠ 0) :
    ∃ τ σ, 0 < τ ∧ τ < s ∧ 0 < σ ∧ σ < s ∧
      n + κ = (R - 1) * s + τ + σ ∧ τ ≠ κ ∧ σ ≠ κ ∧
      let b₀ := (R - 1 - Q / s) * s + τ
      let b₁ := (R - 1) * s + τ
      cycleY Y n 0 b₀ - cycleY Y n 0 ((b₀ : ℤ) + y * s - R * s - κ) =
      cycleY Y n 0 b₁ - cycleY Y n 0 ((b₁ : ℤ) + y * s - R * s - κ) := by
  have R0 : 0 < R := Nat.pos_of_ne_zero (fun e => by subst R; exact (Nat.not_lt_zero _) aR)
  obtain ⟨τ, σ, τ0, τs, σ0, σs, split, τκ, σκ⟩ :=
    early_off_cost_split R0 NR nN es early wide
  refine ⟨τ, σ, τ0, τs, σ0, σs, split, τκ, σκ, ?_⟩
  exact low_post_q_scalar_from_arrays data LD pQ lowm mN pre above s0 sp aR RP γs es γκ κs NR nN
    qy yR τ0 τs σ0 σs τκ σκ split grid first low active

end SkewExistenceAyb.History
