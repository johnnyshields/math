/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowAllAnchor

/-!
# The first post under the all-argument choice

The first cost below is genuinely first among *all* physical post pairs, including
low and unprotected grid arguments.  The terminal test retains all three post
legs and every earlier direct score.  It does not assume the high-protected
choice, nor that an early terminal table has a full cycle.
-/

namespace SkewExistenceAyb.History

open Finset
open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction SkewExistenceAyb.Layers

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField}

/-- No physical post pair occurs at an earlier cost, with no restriction on its legs. -/
def FirstAllPost (X : ℕ → ℕ → HField) (N R s γ κ : ℕ) : Prop :=
  ∀ u, γ < u → u < κ → ∀ I J, I + J = R * s + u → I ≤ N → J ≤ N → X I J = 0

/-- The contribution of one leg to the actual terminal test at the first post. -/
noncomputable def firstPostLeg (X Y : ℕ → ℕ → HField)
    (n R s κ I : ℕ) (x : ℤ) : HField :=
  postCoeff X R s κ I *
    (cycleY Y n 0 x - cycleY Y n 0 (x + I - R * s - κ))

/-- The paper's `eq:cost-charge` specializes to the single first-cost term,
provided every earlier mate of this leg is physical. -/
theorem first_post_charge {R s γ κ I : ℕ} (γκ : γ < κ)
    (first : FirstAllPost X N R s γ κ) (IN : I ≤ N)
    (fit : ∀ u, γ < u → u < κ → I ≤ R * s + u → R * s + u - I ≤ N)
    (x : ℤ) : charge X Y n R s γ κ I x = firstPostLeg X Y n R s κ I x := by
  unfold charge firstPostLeg
  rw [sum_eq_single κ]
  · simp
  · intro u hu une
    obtain ⟨γu, uκ⟩ := mem_Ioc.mp hu
    have uκ' : u < κ := lt_of_le_of_ne uκ une
    have z : postCoeff X R s u I = 0 := by
      unfold postCoeff
      split_ifs with le
      · exact first u γu uκ' I (R * s + u - I) (by omega) IN (fit u γu uκ' le)
      · rfl
    rw [z, zero_mul]
  · intro hn
    exact (hn (mem_Ioc.mpr ⟨γκ, le_rfl⟩)).elim

/-- The unshortened measured equation at the first counted cost.  The ranges
and paddings are the actual ones; all three first-post terms remain visible.
It is valid equally at a low or unprotected grid argument. -/
theorem first_all_post_measured_row
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ κ y b c : ℕ} (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ)
    (am : a * s = m)
    (total : y * s + b + c = R * s + (n + κ))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c)
    (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (first : FirstAllPost X N R s γ κ)
    (fit : ∀ I ∈ ({y * s, b, c} : Finset ℕ), ∀ u, γ < u → u < κ →
      I ≤ R * s + u → R * s + u - I ≤ N) :
    ∑ l ∈ Icc a R, (if y < l then X (y * s) ((l - y) * s) *
        (cycleY Y n (κ + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) -
          cycleY Y n (κ + (R - l) * s) b) else 0) =
      firstPostLeg X Y n R s κ (y * s) b + firstPostLeg X Y n R s κ b c +
        firstPostLeg X Y n R s κ c ((y * s : ℕ) : ℤ) := by
  have row := grid_terminal_score_row H s0 γs am total grid pb pc yN bN cN
  rw [first_post_charge γκ first yN (fit _ (by simp)) b,
      first_post_charge γκ first bN (fit _ (by simp)) c,
      first_post_charge γκ first cN (fit _ (by simp)) ((y * s : ℕ) : ℤ)] at row
  exact row

/-- Grid-leg physical fit is automatic for a positive proper grid argument. -/
theorem first_grid_leg_fits {R s γ κ y : ℕ} (κs : κ ≤ s)
    (NR : N = R * s + γ) (y0 : 0 < y) :
    ∀ u, γ < u → u < κ → y * s ≤ R * s + u → R * s + u - y * s ≤ N := by
  intro u _ uκ _
  have ys : s ≤ y * s := by nlinarith
  omega

/-- Every earlier mate is physical for a leg at least one grid step long. -/
theorem first_leg_fits {R s γ κ I : ℕ} (κs : κ ≤ s)
    (NR : N = R * s + γ) (lower : s ≤ I) :
    ∀ u, γ < u → u < κ → I ≤ R * s + u → R * s + u - I ≤ N := by
  intro u _ uκ _
  omega

/-- The true three-leg first-cost equation when each leg has at least one
grid step.  No fit condition and no high-protected condition remain. -/
theorem first_all_post_fitted_row
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ κ y b c : ℕ} (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ ≤ s)
    (NR : N = R * s + γ) (am : a * s = m)
    (total : y * s + b + c = R * s + (n + κ))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c)
    (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (first : FirstAllPost X N R s γ κ)
    (yb : s ≤ y * s) (bb : s ≤ b) (cb : s ≤ c) :
    ∑ l ∈ Icc a R, (if y < l then X (y * s) ((l - y) * s) *
        (cycleY Y n (κ + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) -
          cycleY Y n (κ + (R - l) * s) b) else 0) =
      firstPostLeg X Y n R s κ (y * s) b + firstPostLeg X Y n R s κ b c +
        firstPostLeg X Y n R s κ c ((y * s : ℕ) : ℤ) := by
  apply first_all_post_measured_row H s0 γs γκ am total grid pb pc yN bN cN first
  intro I hI
  simp only [mem_insert, mem_singleton] at hI
  rcases hI with rfl | rfl | rfl
  · exact first_leg_fits κs NR yb
  · exact first_leg_fits κs NR bb
  · exact first_leg_fits κs NR cb

/-- A real regular triple below the terminal grid total.  These are actual
physical exponents, not a completed `R`-cycle: the two residues need a
positive split of the early remainder. -/
theorem early_regular_triple {R s γ κ y τ σ : ℕ}
    (_s0 : 0 < s) (NR : N = R * s + γ) (y0 : 0 < y) (yR : y < R)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + κ = (R - 1) * s + τ + σ) :
    let b := (R - 1) * s + τ
    let c := (R - y) * s + σ
    y * s + b + c = R * s + (n + κ) ∧
      y * s ≤ N ∧ b ≤ N ∧ c ≤ N ∧
      ¬s ∣ b ∧ ¬s ∣ c ∧ s ≤ y * s ∧ s ≤ b ∧ s ≤ c := by
  dsimp only
  have yb : s ≤ y * s := by nlinarith
  have rpos : 1 ≤ R - 1 := by omega
  have dpos : 1 ≤ R - y := by omega
  have rb : s ≤ (R - 1) * s := by nlinarith
  have db : s ≤ (R - y) * s := by nlinarith
  have rmul : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have ymul : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_of_le (by omega)]
  have bp : ¬s ∣ (R - 1) * s + τ := by
    intro d
    have : s ∣ τ := (Nat.dvd_add_right (dvd_mul_left s (R - 1))).1 d
    exact (Nat.not_dvd_of_pos_of_lt τ0 τs) this
  have cp : ¬s ∣ (R - y) * s + σ := by
    intro d
    have : s ∣ σ := (Nat.dvd_add_right (dvd_mul_left s (R - y))).1 d
    exact (Nat.not_dvd_of_pos_of_lt σ0 σs) this
  exact ⟨by omega, by omega, by omega, by omega, bp, cp, yb, by omega, by omega⟩

/-- The physical early regular triple satisfies the actual fitted equation. -/
theorem early_regular_measured_row
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ κ y τ σ : ℕ}
    (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ ≤ s)
    (NR : N = R * s + γ) (am : a * s = m)
    (y0 : 0 < y) (yR : y < R)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + κ = (R - 1) * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) :
    let b := (R - 1) * s + τ
    let c := (R - y) * s + σ
    ∑ l ∈ Icc a R, (if y < l then X (y * s) ((l - y) * s) *
        (cycleY Y n (κ + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) -
          cycleY Y n (κ + (R - l) * s) b) else 0) =
      firstPostLeg X Y n R s κ (y * s) b + firstPostLeg X Y n R s κ b c +
        firstPostLeg X Y n R s κ c ((y * s : ℕ) : ℤ) := by
  obtain ⟨total, yN, bN, cN, pb, pc, yb, bb, cb⟩ :=
    early_regular_triple s0 NR y0 yR τ0 τs σ0 σs split
  exact first_all_post_fitted_row H s0 γs γκ κs NR am total grid pb pc yN bN cN first yb bb cb

/-- The complement of a high-protected argument is exactly the low or
unprotected alternative; no separate geometric case is silently omitted. -/
theorem not_high_iff_low {L R y : ℕ} :
    ¬HighArg L R y ↔ y ≤ L ∨ (L ∣ y ∧ y ≤ R - L) := by
  classical
  simp only [HighArg, not_and_or, not_or, not_not, not_lt]

/-- At a positive cost below `s` the mate of a grid leg is private. -/
theorem first_post_grid_mate_private {R s κ I J : ℕ}
    (κ0 : 0 < κ) (κs : κ < s) (sum : I + J = R * s + κ)
    (gridI : s ∣ I) : ¬s ∣ J := by
  intro gridJ
  have d : s ∣ κ := by
    have d' : s ∣ R * s + κ := sum ▸ dvd_add gridI gridJ
    exact (Nat.dvd_add_right (dvd_mul_left s R)).1 d'
  exact (Nat.not_dvd_of_pos_of_lt κ0 κs) d

/-- The residual after the high-witness case is genuinely grid-private:
one of the two legs is low or unprotected and its mate is private. -/
theorem first_post_low_or_unprotected {R s κ L I J : ℕ}
    (κ0 : 0 < κ) (κs : κ < s) (sum : I + J = R * s + κ)
    (not_high_counted : ¬((s ∣ I → HighArg L R (I / s)) ∧
      (s ∣ J → HighArg L R (J / s)))) :
    (s ∣ I ∧ (I / s ≤ L ∨ (L ∣ I / s ∧ I / s ≤ R - L)) ∧ ¬s ∣ J) ∨
    (s ∣ J ∧ (J / s ≤ L ∨ (L ∣ J / s ∧ J / s ≤ R - L)) ∧ ¬s ∣ I) := by
  classical
  by_cases hI : s ∣ I → HighArg L R (I / s)
  · have hJ : ¬(s ∣ J → HighArg L R (J / s)) :=
      fun hJ => not_high_counted ⟨hI, hJ⟩
    obtain ⟨d, nh⟩ := not_imp.mp hJ
    exact Or.inr ⟨d, not_high_iff_low.mp nh,
      first_post_grid_mate_private (R := R) κ0 κs (by omega) d⟩
  · obtain ⟨d, nh⟩ := not_imp.mp hI
    exact Or.inl ⟨d, not_high_iff_low.mp nh, first_post_grid_mate_private κ0 κs sum d⟩

/-- The numerical target is exactly the statement that the measured first
cost reaches the terminal grid total. -/
theorem first_cost_reaches_grid {R s γ e κ : ℕ} (NR : N = R * s + γ)
    (nN : n + e = N) : R * s ≤ n + κ ↔ e ≤ γ + κ := by omega

/-- If a first all-argument pair is also high-counted (or private-private),
the established coefficient window already forces the desired inequality.
This is a case split on an actual pair, not a high-choice assumption. -/
theorem first_all_post_high_witness
    {Q t D q₀ p l : ℕ} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e κ I J : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (large : 5 ≤ R)
    (γs : γ < s) (es : e < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ)
    (sum : I + J = R * s + κ) (IN : I ≤ N) (JN : J ≤ N) (active : X I J ≠ 0)
    (hI : s ∣ I → HighArg (earlierGcd X R s (p / s)) R (I / s))
    (hJ : s ∣ J → HighArg (earlierGcd X R s (p / s)) R (J / s))
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J →
      I + J < R * s + (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) → X I J = 0)
    (f : ℕ → ZMod s → HField)
    (read : OffJoint Y N n R e (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ - 1) f)
    (zero : ZeroCompleted n R f)
    (least : ∀ u : ℕ, 0 < u → Function.Periodic (f 0) (u : ZMod s) → e < u) :
    R * s ≤ n + κ := by
  have firstHigh : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κ := by
    intro u γu uκ i j ij iN jN _ _
    exact first u γu uκ i j ij iN jN
  have ne : (countedSet X N R s (earlierGcd X R s (p / s)) κ).Nonempty := by
    refine ⟨I, mem_countedSet.mpr ⟨IN, by omega, by omega, ?_, hI, ?_⟩⟩
    · simpa [show R * s + κ - I = J by omega] using active
    · simpa [show R * s + κ - I = J by omega] using hJ
  have eκ := first_cost_gt data LD pQ lowm mN pre sp aR large γs es γκ κs NR nN
    grid firstHigh ne rows f read zero least
  omega

end SkewExistenceAyb.History
