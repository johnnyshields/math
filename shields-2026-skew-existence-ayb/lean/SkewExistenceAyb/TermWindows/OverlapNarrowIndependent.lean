/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapNarrowAnchorSource
import SkewExistenceAyb.TermWindows.Words
import SkewExistenceAyb.Layers.NoDropRows

/-! # Physical short rows in the overlap induction

For `eq:overlap-old`, the lower rows of all reached tables are multiples of the
actual lag row. A settled short band kills a whole such row at the leading pivot.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]
variable {X Y X' Y' : ℕ → ℕ → K} {n e δ d t p L Q N z : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- The actual common substitution chain preserves proportionality to the current lag row
for every row in the initial one-row interval. It does not preserve the initial zero scalars. -/
theorem Substituted.rows_proportional_to_lag {R : ℕ}
    (G : Substituted R N X Y X' Y')
    (rows : ∀ x q, x < t + d → x ≠ t → Y x q = 0) :
    ∀ x < t + d, ∃ c : K, ∀ q, Y' x q = c * Y' t q := by
  classical
  have main : (∀ a < t, ∀ b, Y' a b = 0) ∧
      ∀ x < t + d, ∃ c : K, ∀ q, Y' x q = c * Y' t q := by
    induction G with
    | refl =>
      refine ⟨fun a ha b => rows a b (by omega) (by omega), ?_⟩
      intro x xd
      by_cases h : x = t
      · exact ⟨1, fun q => by simp [h]⟩
      · exact ⟨0, fun q => by rw [rows x q xd h, zero_mul]⟩
    | @step X₀ Y₀ θ w lo hi _ ih =>
      let c : ℕ → K := fun a => if h : a < t + d then Classical.choose (ih.2 a h) else 0
      have row : ∀ a < t + d, ∀ b, Y₀ a b = c a * Y₀ t b := by
        intro a ha b
        simpa only [c, dite_eq_left ha] using Classical.choose_spec (ih.2 a ha) b
      have lag (q : ℕ) :
          substXY (shift θ w) Y₀ t q = ∑ b ∈ range (q + 1), powC (shift θ w) q b * Y₀ t b := by
        change (∑ a ∈ range (t + 1), ∑ b ∈ range (q + 1),
          powC (shift θ w) t a * powC (shift θ w) q b * Y₀ a b) = _
        rw [sum_eq_single t]
        · rw [powC_shift θ w (show t < t + w by omega), ite_eq_left rfl]
          simp only [one_mul]
        · intro a ha ne
          exact sum_eq_zero fun b _ => by rw [ih.1 a (by have := mem_range.mp ha; omega), mul_zero]
        · intro ht
          exact (ht (mem_range.mpr (by omega))).elim
      constructor
      · intro x xt q
        exact sum_eq_zero fun a ha => sum_eq_zero fun b _ => by
          rw [ih.1 a (by have := mem_range.mp ha; omega), mul_zero]
      intro x xd
      refine ⟨∑ a ∈ range (x + 1), powC (shift θ w) x a * c a, fun q => ?_⟩
      rw [lag q]
      change (∑ a ∈ range (x + 1), ∑ b ∈ range (q + 1),
        powC (shift θ w) x a * powC (shift θ w) q b * Y₀ a b) = _
      rw [sum_mul]
      refine sum_congr rfl fun a ha => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [row a (by have := mem_range.mp ha; omega)]
      ring
  exact main.2

/-- At a settled positive short cost, the vertical entry at the leading pivot vanishes.
Proportionality then kills the entire physical row, not merely the tested entry. -/
theorem Stage.short_row_zero_of_settled_band
    (G : Stage X Y X' Y' n e d δ d t p L Q N f F z)
    (rows : ∀ x q, x < t + d → x ≠ t → Y x q = 0)
    {u : ℕ} (u0 : 0 < u) (ud : u < d) (uz : u < z) (uN : u + (d - δ) ≤ N) :
    ∀ q, Y' (t + u) q = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := G.cycle.sizes
  obtain ⟨c, hc⟩ := G.reached.rows_proportional_to_lag rows (t + u) (by omega)
  have vert : tabC Y' n u (t : ℤ) = Y' (n - t) (t + u) := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    congr 1; omega
  have lead : tabC Y' n 0 (t : ℤ) = Y' (n - t) t := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    congr 1; omega
  have zero := short_current_band_zero (G.band u uz uN) (by omega) u0 ud (t : ℤ)
  rw [vert, G.cycle.band.Y_skew, neg_eq_zero, hc] at zero
  have pivot := G.cycle.pivot
  rw [lead, G.cycle.band.Y_skew, neg_ne_zero] at pivot
  have c0 := (mul_eq_zero.mp zero).resolve_right pivot
  intro q
  rw [hc, c0, zero_mul]

/-- No unseen later-gauge impulse is discarded: a short post test lies strictly below the
lag, or its physical row has already been paid for by a strictly earlier band. -/
theorem Stage.postRowsUpTo_of_short_rows
    (G : Stage X Y X' Y' n e d δ d t p L Q N f F z)
    (zN : z + (d - δ) ≤ N) (NT : N ≤ t + e)
    (rows : ∀ x q, x < t + d → x ≠ t → Y x q = 0) : PostRowsUpTo Y' n e d t z := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := G.cycle.sizes
  have td : 2 * d ≤ t := by
    have h := Nat.le_of_dvd (show 0 < t - d by omega) (Nat.dvd_sub dt (dvd_refl d))
    omega
  intro r rz _ i _ off low
  unfold tabC zent
  split_ifs with fit
  · obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le fit.2
    rw [hx, Int.toNat_natCast, G.cycle.band.Y_skew]
    rcases lt_trichotomy x t with xt | rfl | tx
    · rw [G.cycle.below x xt, neg_zero]
    · exact (off (hx ▸ Int.natCast_dvd_natCast.2 dt)).elim
    · have ux : t + (x - t) = x := by omega
      have vanish := G.short_row_zero_of_settled_band rows (u := x - t)
        (by omega) (by omega) (by omega) (by omega) ((n : ℤ) - i).toNat
      rw [ux] at vanish
      rw [vanish, neg_zero]
  · rfl

/-- The actual overlap cost induction when `H=d`, including `2R<d`. The physical input
rows are those of the starting table only; no persistence is required at an unpaid grade. -/
theorem Cycle.stages_of_short_input_rows [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q) (dp : d ∣ p)
    (gen : AddSubgroup.closure {v : ZMod ((n - d) / p) | ∃ a, a < (n - d) / p ∧
        X (n - d - a * p) (a * p) ≠ 0 ∧ (a : ZMod ((n - d) / p)) = v} = ⊤)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt Y n d t 0) (RN : d - δ ≤ N) (NT : N ≤ t + e)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0)
    (rows : ∀ x q, x < t + d → x ≠ t → Y x q = 0) :
    ∃ X' Y' : ℕ → ℕ → K, Stage X Y X' Y' n e d δ d t p L Q N f F (N + 1) :=
  S.stages T dp gen grid band0 RN NT fun _ _ _ z0 zN G per _ =>
    G.support_through z0 zN NT dp S.band.Y_low grid grades
      (G.postRowsUpTo_of_short_rows zN NT rows) per

section Words

open SkewGluing PowerSeries

/-- Combining the original change of variable with any reached common shift chain keeps
the second table a physical word table, with a normalized single change of variable. -/
private theorem Substituted.word_series {A B M M' : ℕ → ℕ → HField}
    {R : ℕ} {φ : PowerSeries HField} (h0 : constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (G : Substituted R N A (substXY φ M) B M') :
    ∃ ψ : PowerSeries HField, constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      M' = substXY ψ M := by
  have changed : Changed (substXY φ M) A M' B := by
    induction G with
    | refl => exact .refl
    | step θ lo hi _ ih => exact .step θ _ (by omega) ih
  obtain ⟨χ, c0, c1, χeq⟩ := changed_subst changed
  let ψ := PowerSeries.subst χ φ
  have val (i : ℕ) :
      powC ψ i 1 = ∑ a ∈ range (i + 1), powC χ i a * powC φ a 1 := powC_subst c0 i 1
  have zero : powC φ 0 1 = 0 := powC_of_lt h0 (by omega)
  refine ⟨ψ, ?_, ?_, funext fun i => funext fun j => ?_⟩
  · have h := val 0
    rwa [sum_range_one, zero, mul_zero, powC, pow_one,
      coeff_zero_eq_constantCoeff_apply] at h
  · have h := val 1
    rw [sum_range_succ, sum_range_one, zero, mul_zero, zero_add, powC_self c0 c1, one_mul] at h
    simpa only [powC, pow_one, h1] using h
  · rw [χeq, substXY_comp c0 h0]

/-- All reached physical word tables satisfy precisely the conditional post tests used by
the support induction. Their low grades are unchanged, and the word argument uses only
earlier bands to pay for each row it reads. -/
theorem Cycle.postRows_of_reached_physical_words_signed
    {A B : Diagram} (h : Coequal A B (n + e)) {φ : PowerSeries HField} {H : ℕ}
    {X X₀ Y₀ : ℕ → ℕ → HField} {f : ZMod d → HField} {F : ZMod L → HField}
    (S : Cycle X (substXY φ (ent h.turn.xM)) n e H δ d t p L f F)
    (G : Substituted (H - δ) N X (substXY φ (ent h.turn.xM)) X₀ Y₀)
    (band0 : BandAt (substXY φ (ent h.turn.xM)) n d t 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC (substXY φ (ent h.turn.xM)) n s i = 0)
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : constantCoeff φ = 0) (linear : coeff 1 φ = 1) : PostRows Y₀ n e d t := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have low := G.low_costs S.band.Y_low
  obtain ⟨ψ, ψ0, ψ1, hψ⟩ := G.word_series constant linear
  subst Y₀
  refine postRows_words h lag_low lag_ne ψ0 ψ1 dt (by omega) (by omega) ed low.1
    (fun i j total ne => ?_) (fun g i j g0 ge total => ?_) ?_
  · have val : tabC (substXY ψ (ent h.turn.xM)) n 0 ((n : ℤ) - i) =
        substXY ψ (ent h.turn.xM) i j := by
      unfold tabC zent
      rw [ite_eq_left (by omega)]
      congr 1 <;> omega
    have nz : tabC (substXY φ (ent h.turn.xM)) n 0 ((n : ℤ) - i) ≠ 0 := by
      rwa [← low.2 0 (by omega), val]
    have div := (band0.1 (Nat.zero_le t) _ nz).2
    have dn : (d : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.2 S.band.d_n
    apply Int.natCast_dvd_natCast.1
    convert dn.sub div using 1
    omega
  · have val : tabC (substXY ψ (ent h.turn.xM)) n g ((n : ℤ) - i) =
        substXY ψ (ent h.turn.xM) i j := by
      unfold tabC zent
      rw [ite_eq_left (by omega)]
      congr 1 <;> omega
    have off : ¬d ∣ g := fun dv => by have := Nat.le_of_dvd g0 dv; omega
    rw [← val, low.2 g (by omega), grades g ge off]
  · have val : tabC (substXY ψ (ent h.turn.xM)) n 0 (t : ℤ) =
        substXY ψ (ent h.turn.xM) (n - t) t := by
      unfold tabC zent
      rw [ite_eq_left (by omega)]
      congr 1; omega
    have nz := S.pivot
    rw [← low.2 0 (by omega), val, Layers.substXY_skew ψ _ h.turn.ent_skew, neg_ne_zero] at nz
    simpa only [Int.toNat_natCast] using nz

/-- The overlap cost induction on physical word tables, with post tests produced from the
low grades and earlier bands in the reached coordinates. -/
theorem Cycle.stages_of_physical_words_signed
    {A B : Diagram} (h : Coequal A B (n + e)) {φ : PowerSeries HField} {H : ℕ}
    {X : ℕ → ℕ → HField} {f : ZMod d → HField} {F : ZMod L → HField}
    (S : Cycle X (substXY φ (ent h.turn.xM)) n e H δ d t p L f F)
    (T : Sites X n H p Q) (dp : d ∣ p)
    (gen : AddSubgroup.closure {v : ZMod ((n - H) / p) | ∃ a, a < (n - H) / p ∧
        X (n - H - a * p) (a * p) ≠ 0 ∧ (a : ZMod ((n - H) / p)) = v} = ⊤)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt (substXY φ (ent h.turn.xM)) n d t 0) (RN : H - δ ≤ N) (NT : N ≤ t + e)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC (substXY φ (ent h.turn.xM)) n s i = 0)
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : constantCoeff φ = 0) (linear : coeff 1 φ = 1) :
    ∃ X' Y' : ℕ → ℕ → HField,
      Stage X (substXY φ (ent h.turn.xM)) X' Y' n e H δ d t p L Q N f F (N + 1) :=
  S.stages_of_post T dp gen grid band0 RN NT grades fun _ _ G =>
    S.postRows_of_reached_physical_words_signed h G band0 grades lag_low lag_ne constant linear

/-- The conditional post tests for the overlap of height `d`. -/
theorem Cycle.postRows_of_reached_physical_words
    {A B : Diagram} (h : Coequal A B (n + e)) {φ : PowerSeries HField}
    {X X₀ Y₀ : ℕ → ℕ → HField} {f : ZMod d → HField} {F : ZMod L → HField}
    (S : Cycle X (substXY φ (ent h.turn.xM)) n e d δ d t p L f F)
    (G : Substituted (d - δ) N X (substXY φ (ent h.turn.xM)) X₀ Y₀)
    (band0 : BandAt (substXY φ (ent h.turn.xM)) n d t 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC (substXY φ (ent h.turn.xM)) n s i = 0)
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : constantCoeff φ = 0) (linear : coeff 1 φ = 1) : PostRows Y₀ n e d t :=
  S.postRows_of_reached_physical_words_signed h G band0 grades lag_low lag_ne constant linear

/-- The overlap cost induction on physical word tables at height `d`. -/
theorem Cycle.stages_of_physical_words
    {A B : Diagram} (h : Coequal A B (n + e)) {φ : PowerSeries HField}
    {X : ℕ → ℕ → HField} {f : ZMod d → HField} {F : ZMod L → HField}
    (S : Cycle X (substXY φ (ent h.turn.xM)) n e d δ d t p L f F)
    (T : Sites X n d p Q) (dp : d ∣ p)
    (gen : AddSubgroup.closure {v : ZMod ((n - d) / p) | ∃ a, a < (n - d) / p ∧
        X (n - d - a * p) (a * p) ≠ 0 ∧ (a : ZMod ((n - d) / p)) = v} = ⊤)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt (substXY φ (ent h.turn.xM)) n d t 0) (RN : d - δ ≤ N) (NT : N ≤ t + e)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC (substXY φ (ent h.turn.xM)) n s i = 0)
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : constantCoeff φ = 0) (linear : coeff 1 φ = 1) :
    ∃ X' Y' : ℕ → ℕ → HField,
      Stage X (substXY φ (ent h.turn.xM)) X' Y' n e d δ d t p L Q N f F (N + 1) :=
  S.stages_of_physical_words_signed h T dp gen grid band0 RN NT grades lag_low lag_ne
    constant linear

end Words

end SkewExistenceAyb.TermWindows
