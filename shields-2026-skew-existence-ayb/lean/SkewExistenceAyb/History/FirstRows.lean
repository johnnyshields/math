/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.LagTests
import SkewExistenceAyb.History.PrivateSpanArrays
import SkewExistenceAyb.Layers.WholeLayerAnchor

/-!
# `subsec:lag-row`: the rows before the first counted cost, trivial tangent

At `D = s < p` with trivial tangent, `lem:lag-marker` with cutoff `s` kills the whole normalized
rows `s + i`, `0 < i < κ`.  The normalized array is a substitution `X = substXY Ψ (ent h.xM)` of
the physical entries; a trivial tangent below `s` lets vanishing rows be read on either side.
This discharges the row hypothesis of the three private legs.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Boxes
open PowerSeries (coeff)

/-- A substitution tangent to the identity below `T` has no coefficients just below the
diagonal. -/
theorem powC_eq_zero_of_flat {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {T : ℕ} (flat : ∀ t, 2 ≤ t → t ≤ T → coeff t φ = 0) {a p : ℕ}
    (pa : p < a) (close : a < p + T) : powC φ a p = 0 := by
  have low : (PowerSeries.X : PowerSeries HField) ^ (T + 1) ∣ φ - PowerSeries.X := by
    refine PowerSeries.X_pow_dvd_iff.2 fun t ht => ?_
    rw [map_sub, PowerSeries.coeff_X]
    rcases t with _ | _ | t
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, ite_eq_right (by omega), sub_zero]
    · rw [ite_eq_left rfl]
      exact sub_eq_zero.2 h1
    · rw [ite_eq_right (by omega), sub_zero]
      exact flat _ (by omega) (by omega)
  have dv : PowerSeries.X ∣ φ := PowerSeries.X_dvd_iff.2 h0
  -- `φ ^ p - z ^ p` starts at degree `p + T`
  have pw : ∀ p : ℕ, (PowerSeries.X : PowerSeries HField) ^ (p + T)
      ∣ φ ^ p - PowerSeries.X ^ p := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      have e : φ ^ (p + 1) - PowerSeries.X ^ (p + 1)
          = (φ ^ p - PowerSeries.X ^ p) * φ + PowerSeries.X ^ p * (φ - PowerSeries.X) := by
        ring
      rw [e]
      refine dvd_add ?_ ?_
      · rw [show p + 1 + T = p + T + 1 by omega, pow_succ]
        exact mul_dvd_mul ih dv
      · rw [show p + 1 + T = p + (T + 1) by omega, pow_add]
        exact mul_dvd_mul_left _ low
  have := PowerSeries.X_pow_dvd_iff.1 (pw p) a close
  rwa [map_sub, PowerSeries.coeff_X_pow, ite_eq_right (by omega), sub_zero] at this

/-- **One row of a substituted array.**  If the rows at least `T` below the row `a` vanish
through the column `b`, only the row `a` contributes. -/
theorem substXY_row {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {T : ℕ} (flat : ∀ t, 2 ≤ t → t ≤ T → coeff t φ = 0)
    {M : ℕ → ℕ → HField} {a b : ℕ} (below : ∀ p, p < a → p + T ≤ a → ∀ q ≤ b, M p q = 0) :
    substXY φ M a b = ∑ q ∈ range (b + 1), powC φ b q * M a q := by
  unfold substXY
  rw [sum_range_succ, sum_eq_zero, zero_add, powC_self h0 h1]
  · simp only [one_mul]
  intro p hp
  have pa := mem_range.1 hp
  refine sum_eq_zero fun q hq => ?_
  rcases Nat.lt_or_ge a (p + T) with c | c
  · rw [powC_eq_zero_of_flat h0 h1 flat pa c, zero_mul, zero_mul]
  · rw [below p pa c q (Nat.lt_succ_iff.1 (mem_range.1 hq)), mul_zero]

/-- A row which vanishes after the substitution vanishes before it. -/
theorem row_of_substXY {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {T : ℕ} (flat : ∀ t, 2 ≤ t → t ≤ T → coeff t φ = 0)
    {M : ℕ → ℕ → HField} {a b : ℕ} (below : ∀ p, p < a → p + T ≤ a → ∀ q ≤ b, M p q = 0)
    (zero : ∀ q ≤ b, substXY φ M a q = 0) : ∀ q ≤ b, M a q = 0 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro qb
    have e := substXY_row h0 h1 flat (b := q) (fun p pa pT c cq => below p pa pT c (by omega))
    rw [zero q qb, sum_range_succ, sum_eq_zero, zero_add, powC_self h0 h1, one_mul] at e
    · exact e.symm
    intro c hc
    have := mem_range.1 hc
    rw [ih c this (by omega), mul_zero]

variable {F G : Diagram} {N : ℕ}

/-- **The rows before the first counted cost, trivial tangent.**  `X = substXY Ψ (ent h.xM)` is
the normalized array, `Ψ` the identity below `s`; `N = R s + γ` with lag span `s` and lag reach
`γ`; `grid` is the direct support of `X` on `s ℤ²`; `input` and `last` are the lag row; `counted`
is the vanishing of the post at the counted site `R - 1` below the first counted cost `κ`.  The
whole rows `s + i`, `0 < i < κ`, of `X` vanish. -/
theorem first_rows_vanish (h : Coequal F G N) {R s γ κ : ℕ} (large : 3 ≤ R) (γs : γ < s)
    (NR : N = R * s + γ) (κs : κ ≤ s)
    (low : ∀ i < s, uA h.left i = uA h.right i) (ne : uA h.left s ≠ uA h.right s)
    {Ψ : PowerSeries HField} (h0 : PowerSeries.constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ s → coeff t Ψ = 0)
    {X : ℕ → ℕ → HField} (hX : ∀ a b, X a b = substXY Ψ (ent h.xM) a b)
    (grid : ∀ a b, a + b ≤ N → X a b ≠ 0 → s ∣ a ∧ s ∣ b)
    (input : X s ((R - 1) * s) ≠ 0) (last : ∀ b < (R - 1) * s, X s b = 0)
    (counted : ∀ i, γ < i → i < κ → X (s + i) ((R - 1) * s) = 0) :
    ∀ i, 0 < i → i < κ → ∀ a ≤ N, X (s + i) a = 0 := by
  intro i i0 iκ
  obtain ⟨M, rfl⟩ : ∃ M, R = M + 1 := ⟨R - 1, by omega⟩
  rw [Nat.add_sub_cancel] at input last counted
  have Ms : 2 * s ≤ M * s := Nat.mul_le_mul_right s (by omega)
  have NR' : N = M * s + s + γ := by rw [NR, add_mul, one_mul]
  have V : N - (s + γ) = M * s := by omega
  have lagRows : ∀ p < s, ∀ q, ent h.xM p q = 0 := by
    intro p ps q
    by_cases qN : q ≤ N
    · exact Coefficient.rows_below_lag h (by omega) low ps (by omega) q qN
    · exact dite_eq_right (by omega)
  have priv : ∀ q, 0 < q → q < s → ¬s ∣ s + q ∧ ¬s ∣ 2 * s + q := fun q q0 qs => by
    have nd := Nat.not_dvd_of_pos_of_lt q0 qs
    exact ⟨fun d => nd ((Nat.dvd_add_right dvd_rfl).1 d),
      fun d => nd ((Nat.dvd_add_right (dvd_mul_left s 2)).1 d)⟩
  have gridZero : ∀ a b, a + b ≤ N → ¬s ∣ a → X a b = 0 := fun a b ab na =>
    by_contra fun nz => na (grid a b ab nz).1
  -- the physical rows `s + d` vanish as far as the normalized ones
  have physical : ∀ d, 0 < d → d < s → ∀ B, s + d + B ≤ N → ∀ q ≤ B, ent h.xM (s + d) q = 0 := by
    intro d d0 ds B hB
    refine row_of_substXY h0 h1 flat (fun p pa pT q _ => lagRows p (by omega) q) (fun q qB => ?_)
    rw [← hX]
    exact gridZero _ _ (by omega) (priv d d0 ds).1
  -- the lag row
  have lagRow : ∀ b ≤ M * s, X s b = ∑ q ∈ range (b + 1), powC Ψ b q * ent h.xM s q := by
    intro b _
    rw [hX]
    exact substXY_row h0 h1 flat fun p pa pT q _ => lagRows p (by omega) q
  have lagLast : ∀ q < M * s, ent h.xM s q = 0 := by
    intro q qV
    refine row_of_substXY h0 h1 flat (b := M * s - 1)
      (fun p pa pT c _ => lagRows p (by omega) c) (fun c cV => ?_) q (by omega)
    rw [← hX]
    exact last c (by omega)
  have lagInput : ent h.xM s (M * s) ≠ 0 := by
    intro z
    apply input
    rw [lagRow _ le_rfl, sum_range_succ, z, mul_zero, add_zero]
    exact sum_eq_zero fun q hq => by rw [lagLast q (mem_range.1 hq), mul_zero]
  have vertical : X (s + i) (M * s) = 0 := by
    rcases le_or_gt i γ with iγ | γi
    · exact gridZero _ _ (by omega) (priv i i0 (by omega)).1
    · exact counted i γi iκ
  have conc := (Coefficient.vertical_row h (D := s) (J₀ := γ) (j := i) (by omega) γs i0
    (by omega) low ne (fun y y1 y2 y3 => ?_) (fun q c q1 q2 q3 q4 => ?_) (V ▸ lagInput)
    (V ▸ lagLast) (φ := Ψ) h0 h1 (fun t t2 ti => flat t t2 (by omega))
    (by rw [V, ← hX]; exact vertical)).2
  · exact fun a aN => (hX _ _).trans (conc a aN)
  · -- the far rows `2 s + d`
    obtain ⟨d, rfl⟩ : ∃ d, y = s + d := ⟨y - s, by omega⟩
    have d0 : 0 < d := by omega
    have ds : d < s := by omega
    rw [show s + d + s = 2 * s + d by omega,
      show N - (s + d + (s + γ)) = M * s - s - d by omega]
    refine row_of_substXY h0 h1 flat (b := M * s - s - d) (fun p pa pT q qB => ?_)
      (fun q qB => ?_) _ le_rfl
    · rcases lt_trichotomy p s with c | rfl | c
      · exact lagRows p c q
      · exact lagLast q (by omega)
      · obtain ⟨e, rfl⟩ : ∃ e, p = s + e := ⟨p - s, by omega⟩
        exact physical e (by omega) (by omega) (M * s - s - d) (by omega) q qB
    · rw [← hX]
      exact gridZero _ _ (by omega) (priv d d0 ds).2
  · obtain ⟨d, rfl⟩ : ∃ d, q = s + d := ⟨q - s, by omega⟩
    exact physical d (by omega) (by omega) (N - c) (by omega) _ le_rfl

/-- **The private charges vanish, trivial tangent.**  `private_charges_vanish` with its row
hypothesis discharged: below the lag the rows of the normalized array vanish with the physical
ones, and the rows `s + i`, `0 < i < κ`, by `first_rows_vanish`. -/
theorem private_charges_vanish_of_lag {h : Coequal F G N} {m n : ℕ} {X Y : ℕ → ℕ → HField}
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g β : ℕ} [NeZero s] (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ) (βg : β < g)
    (NR : N = R * s + γ) (nN : n + e = N)
    (lagLow : ∀ i < s, uA h.left i = uA h.right i) (ne : uA h.left s ≠ uA h.right s)
    {Ψ : PowerSeries HField} (h0 : PowerSeries.constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ s → coeff t Ψ = 0)
    (hX : ∀ a b, X a b = substXY Ψ (ent h.xM) a b)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (input : X s ((R - 1) * s) ≠ 0) (last : ∀ b < (R - 1) * s, X s b = 0)
    (counted : ∀ i, γ < i → i < κ → X (s + i) ((R - 1) * s) = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField) (period : ∀ j < β, ∀ x, f j (x + g) = f j x)
    (cycle : ∀ j ≤ κ + β, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    {I x : ℕ} (priv : ¬s ∣ I) (IN : I ≤ N) (xN : x ≤ N)
    (third : R * s + n + (κ + β) ≤ I + x + N) (total : I + x ≤ R * s + n + (κ + β)) :
    charge X Y n R s γ (κ + β) I x = 0 := by
  have g0 : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) βg
  have s0 : 0 < s := by omega
  refine private_charges_vanish H large γs es gs gκ sum_le γκ βg NR nN grid ?_ low f period cycle
    priv IN xN third total
  intro I J pI Is above upto
  rcases lt_trichotomy I s with c | rfl | c
  · rw [hX]
    refine sum_eq_zero fun p hp => sum_eq_zero fun q _ => ?_
    have pI' : p < s := by have := mem_range.1 hp; omega
    have z : ent h.xM p q = 0 := by
      by_cases qN : q ≤ N
      · have : p ≤ N := by
          have := Nat.le_mul_of_pos_left s (show 0 < R by omega)
          omega
        exact Coefficient.rows_below_lag h s0 lagLow pI' this q qN
      · exact dite_eq_right (by omega)
    rw [z, mul_zero]
  · exact absurd dvd_rfl pI
  · obtain ⟨i, rfl⟩ : ∃ i, I = s + i := ⟨I - s, by omega⟩
    have : J ≤ N := by omega
    exact first_rows_vanish h (by omega) γs NR (by omega) lagLow ne h0 h1 flat hX
      (NR ▸ grid) input last
      counted i (by omega) (by omega) J this

end SkewExistenceAyb.History
