/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.StripRows
import SkewExistenceAyb.Coefficient.LagCorner
import SkewExistenceAyb.History.CenteredPair
import SkewExistenceAyb.History.PitchStop

/-!
# `subsec:lag-row`: the period of the pitch at the grades below it

The log rows of the centered pair against the turn of its mate move by `f` off the pitch
(`eq:static-log` and the period motion).  Read through `eq:log-row` with the compensating unit of
the parent, the entries of `[Y]` on consecutive grades translate by `f`; the substitution is
trivial below `f`, so the same holds for the normalized entries, and the completed cycles of grade
`v < f` have period `f` on the admitted classes.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Boxes SkewExistenceAyb.Clocks
open PowerSeries (coeff constantCoeff)

/-- **Compensated entries translate.**  `M` vanishes below the total `n` and `u 0 = 1`.  If the
compensated sums translate by `f` at the outputs `x`, `x + f` on every grade through `v`, so do
the entries. -/
theorem entries_translate (M : ℕ → ℕ → HField) (u : ℕ → HField) (u0 : u 0 = 1) {n x f v : ℕ}
    (xf : x + f ≤ n) (below : ∀ i b, i + b < n → M i b = 0)
    (sums : ∀ w ≤ v, ∑ b ∈ range (n + w - x - f + 1), M (x + f) b * u (n + w - x - f - b)
      = ∑ b ∈ range (n + w - x + 1), M x b * u (n + w - x - b)) :
    M (x + f) (n + v - x - f) = M x (n + v - x) := by
  have read : ∀ i w, i ≤ n → ∑ b ∈ range (n + w - i + 1), M i b * u (n + w - i - b)
      = ∑ c ∈ range (w + 1), M i (n + c - i) * u (w - c) := by
    intro i w i_n
    rw [show n + w - i + 1 = (n - i) + (w + 1) by omega, sum_range_add, sum_eq_zero, zero_add]
    · refine sum_congr rfl fun c hc => ?_
      have := mem_range.1 hc
      rw [show n - i + c = n + c - i by omega, show n + w - i - (n + c - i) = w - c by omega]
    · intro b hb
      have := mem_range.1 hb
      rw [below i b (by omega), zero_mul]
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    have e := sums v le_rfl
    rw [show n + v - x - f = n + v - (x + f) by omega, read (x + f) v xf,
      read x v (by omega), sum_range_succ, sum_range_succ, Nat.sub_self, u0, mul_one,
      mul_one, sum_congr rfl fun c hc => ?_] at e
    · rw [show n + v - x - f = n + v - (x + f) by omega]
      exact add_left_cancel e
    · have cv := mem_range.1 hc
      have := ih c cv fun w wc => sums w (by omega)
      rw [show n + c - (x + f) = n + c - x - f by omega, this]

/-- A substitution trivial below `T` fixes the entries of total below `n + T`. -/
theorem substXY_eq_of_flat {φ : PowerSeries HField} (h0 : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {T : ℕ} (flat : ∀ t, 2 ≤ t → t ≤ T → coeff t φ = 0)
    {M : ℕ → ℕ → HField} {n : ℕ} (below : ∀ i b, i + b < n → M i b = 0) {i b : ℕ}
    (ib : i + b < n + T) : substXY φ M i b = M i b := by
  have zero : ∀ p ≤ i, ∀ q ≤ b, (p ≠ i ∨ q ≠ b) → powC φ i p * powC φ b q * M p q = 0 := by
    intro p pi q qb ne
    by_cases low : p + q < n
    · rw [below p q low, mul_zero]
    rcases pi.lt_or_eq with c | c
    · rw [powC_eq_zero_of_flat h0 h1 flat c (by omega), zero_mul, zero_mul]
    have d : q < b := lt_of_le_of_ne qb (ne.resolve_left (not_not.2 c))
    rw [powC_eq_zero_of_flat h0 h1 flat d (by omega), mul_zero, zero_mul]
  unfold substXY
  rw [sum_eq_single i, sum_eq_single b, powC_self h0 h1, powC_self h0 h1, one_mul, one_mul]
  · intro q hq ne
    exact zero i le_rfl q (by have := mem_range.1 hq; omega) (Or.inr ne)
  · exact fun c => absurd (mem_range.2 (by omega)) c
  · intro p hp ne
    refine sum_eq_zero fun q hq => ?_
    exact zero p (by have := mem_range.1 hp; omega) q (by have := mem_range.1 hq; omega)
      (Or.inl ne)
  · exact fun c => absurd (mem_range.2 (by omega)) c

variable {F G : Diagram} {N : ℕ}

/-- **Translation of the normalized entries of `[Y]`** at an output `x` whose log row moves by
`f`, on the grades `v < T`. -/
theorem translation_of_move (h : Coequal F G N) {f n e T x v : ℕ} (NR : N = n + e)
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ T → coeff t Ψ = 0)
    (below : ∀ i b, i + b < n → ent h.turn.xM i b = 0)
    {Y : ℕ → ℕ → HField} (hY : ∀ i b, Y i b = substXY Ψ (ent h.turn.xM) i b)
    (vT : v < T) (x0 : 0 < x) (vx : v < x + e) (xn : x + f ≤ n)
    (move : ∀ j j' : ℕ+, (j' : ℕ) = j + f →
      dh j' (logRow h.left (isConnectedSkew_rotate h.right) (x + f))
        = dh j (logRow h.left (isConnectedSkew_rotate h.right) x)) :
    Y (x + f) (n + v - x - f) = Y x (n + v - x) := by
  have phys : ent h.turn.xM (x + f) (n + v - x - f) = ent h.turn.xM x (n + v - x) := by
    refine entries_translate (ent h.turn.xM) (fun k => coeff k (wS h.turn.left)) ?_
      xn below fun w wv => ?_
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one]
    have logc : ∀ i, 0 < i → coeff i (zlog h.turn.right) - coeff i (zlog h.turn.left)
        = i * logRow h.left (isConnectedSkew_rotate h.right) i := fun i i0 => by
      unfold logRow
      rw [mul_div_cancel₀]
      exact Nat.cast_ne_zero.2 i0.ne'
    set j : ℕ+ := ⟨N - (n + w - x), by omega⟩ with hj
    set j' : ℕ+ := ⟨N - (n + w - x) + f, by omega⟩ with hj'
    have jv : (j : ℕ) = N - (n + w - x) := rfl
    have jv' : (j' : ℕ) = N - (n + w - x) + f := rfl
    have one := Coefficient.dh_row h.turn j (by omega) (i := x) (by omega) x0 (logc x x0)
    have two := Coefficient.dh_row h.turn j' (by omega) (i := x + f) (by omega) (by omega)
      (logc (x + f) (by omega))
    have m := move j j' (by rw [jv', jv])
    rw [one, two, jv, jv',
      show N - (N - (n + w - x) + f) = n + w - x - f by omega,
      show N - (N - (n + w - x)) = n + w - x by omega] at m
    exact m
  have belowT : ∀ i b, i + b < n + T → Y i b = ent h.turn.xM i b := fun i b ib => by
    rw [hY]
    exact substXY_eq_of_flat h0 h1 flat below ib
  rw [belowT _ _ (by omega), belowT _ _ (by omega), phys]

/-- **The normalized entries of `[Y]` translate by the pitch** at the grades `v < T ≤ f`. -/
theorem pitch_translation (h : Coequal F G N) {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) {χ χ' : Chart} {f : ℕ} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (chA : χ.IsChartOf A) (chB : χ'.IsChartOf B)
    (hf : χ.period = f) (spanD : span χ'.D = span χ.D) {s n e T : ℕ}
    (NR : N = n + e) (large : 3 * s ≤ n) (fs : f ≤ s) (reach : s + 2 * f ≤ span χ.D * f)
    (transfer : ∀ i < s + 2 * f, logRow h.left (isConnectedSkew_rotate h.right) i
      = logRow hA (isConnectedSkew_rotate hB) i)
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ T → coeff t Ψ = 0)
    (below : ∀ i b, i + b < n → ent h.turn.xM i b = 0)
    {Y : ℕ → ℕ → HField} (hY : ∀ i b, Y i b = substXY Ψ (ent h.turn.xM) i b)
    {x v : ℕ} (vT : v < T) (x0 : 0 < x) (xf : ¬f ∣ x) (vx : v < x + e) (xs : x + f < s + 2 * f) :
    Y (x + f) (n + v - x - f) = Y x (n + v - x) := by
  refine translation_of_move h NR h0 h1 flat below hY vT x0 vx (by omega) fun j j' jj => ?_
  rw [transfer x (by omega), transfer (x + f) xs]
  exact StripRows.motion Cited.pitch hA hB hχ hχ' hω chA chB hf spanD x x0 xf (by omega) j j' jj

/-- **The pitch is stable**: the completed `s`-cycles of grade below `f` have period `f` on the
admitted classes. -/
theorem stable_of_translation {Y : ℕ → ℕ → HField} {Yc : ℕ → ℤ → HField} {s n e f : ℕ}
    (_large : 3 * s ≤ n) (s0 : 0 < s) (fs : f ∣ s)
    (periodic : ∀ v x, Yc v (x + s) = Yc v x)
    (skew : ∀ v x, Yc v ((n : ℤ) + v - x) = -Yc v x)
    (agree : ∀ v < f, ∀ x : ℕ, 1 + (v - e) ≤ x → x < 1 + (v - e) + s + f →
      Yc v x = Y x (n + v - x))
    (translate : ∀ v < f, ∀ x : ℕ, 0 < x → ¬f ∣ x → v < x + e → x + f < s + 2 * f →
      Y (x + f) (n + v - x - f) = Y x (n + v - x)) :
    Stable Yc n f := by
  intro v _ vf x adm
  have fle : f ≤ s := Nat.le_of_dvd s0 fs
  have fsZ : (f : ℤ) ∣ s := Int.natCast_dvd_natCast.2 fs
  -- off the pitch
  have off : ∀ y : ℤ, ¬(f : ℤ) ∣ y → Yc v (y + f) = Yc v y := by
    intro y yf
    set a := 1 + (v - e) with ha
    set q := (y - a) / s with hq
    set r := (y - a) % s with hr
    have r0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have rs : r < s := Int.emod_lt_of_pos _ (by omega)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le r0
    have ye : y = (a + k : ℕ) + q * s := by
      have := Int.mul_ediv_add_emod (y - a) s
      rw [← hq, ← hr, hk] at this
      push_cast
      linear_combination -this
    have per : Function.Periodic (Yc v) (s : ℤ) := periodic v
    have e1 : Yc v y = Yc v (a + k : ℕ) := by rw [ye]; exact per.int_mul q _
    have e2 : Yc v (y + f) = Yc v (a + k + f : ℕ) := by
      rw [ye, show ((a + k : ℕ) : ℤ) + q * s + f = (a + k + f : ℕ) + q * s by push_cast; ring]
      exact per.int_mul q _
    have nf : ¬f ∣ a + k := fun d => yf (by
      rw [ye]
      exact dvd_add (Int.natCast_dvd_natCast.2 d) (fsZ.mul_left q))
    rw [e1, e2, agree v vf (a + k + f) (by omega) (by omega),
      agree v vf (a + k) (by omega) (by omega),
      show n + v - (a + k + f) = n + v - (a + k) - f by omega]
    exact translate v vf (a + k) (by omega) nf (by omega) (by omega)
  by_cases xf : (f : ℤ) ∣ x
  · have partner : ¬(f : ℤ) ∣ (n : ℤ) + v - x := fun d => adm ⟨xf, d⟩
    have y : ¬(f : ℤ) ∣ (n : ℤ) + v - x - f := fun d => partner (by
      have := dvd_add d (dvd_refl (f : ℤ))
      rwa [sub_add_cancel] at this)
    have t := off _ y
    rw [sub_add_cancel] at t
    have a := skew v x
    have b := skew v (x + f)
    rw [show (n : ℤ) + v - (x + f) = (n : ℤ) + v - x - f by ring] at b
    rw [← neg_inj, ← a, ← b, t]
  · exact off x xf

/-- **`subsec:lag-row`, the branch `f ≤ κ`.**  `(A, B)` is the centered pair, `transfer` and
`opposedTransfer` are the agreement of its direct and opposed log rows with the parent's.  There
is a pitch `f ∣ s` such that the rows `s + i`, `0 < i < min κ f`, vanish and, if `f ≤ κ`, every
completed cycle of `[Y]` is stable at the step `f`. -/
theorem pitch_stable_of_centered_pair (h : Coequal F G N) {R s γ κ M : ℕ} (large : 4 ≤ R)
    (γs : γ < s) (NR : N = R * s + γ) (κs : κ ≤ s)
    (low : ∀ i < s, uA h.left i = uA h.right i)
    {A B : Diagram} (P : IsNonrotationPair A B) (hM : span A ≤ M) (hF : FirstMarkBelow M)
    (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A) (width : 4 * s ≤ span A)
    (lowP : ∀ i < s, uA P.right i = uA P.left i) (neP : uA P.right s ≠ uA P.left s)
    (opposed : ∃ τ < s, uA (isConnectedSkew_rotate P.right) τ ≠ uA P.left τ)
    (transfer : ∀ k < 2 * s, coeff k (zlog h.right) - coeff k (zlog h.left)
      = coeff k (zlog P.right) - coeff k (zlog P.left))
    (opposedTransfer : ∀ i < 3 * s, logRow h.left (isConnectedSkew_rotate h.right) i
      = logRow P.left (isConnectedSkew_rotate P.right) i)
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    {X Y : ℕ → ℕ → HField} (hX : ∀ a c, X a c = substXY Ψ (ent h.xM) a c)
    (hY : ∀ a c, Y a c = substXY Ψ (ent h.turn.xM) a c)
    (grid : ∀ a c, a + c ≤ N → X a c ≠ 0 → s ∣ a ∧ s ∣ c)
    (input : X s ((R - 1) * s) ≠ 0)
    (counted : ∀ i, γ < i → i < κ → X (s + i) ((R - 1) * s) = 0)
    {n e : ℕ} (Nn : N = n + e) (_es : e < s) (nlarge : 3 * s ≤ n)
    (belowY : ∀ i b, i + b < n → ent h.turn.xM i b = 0) :
    ∃ f, 2 ≤ f ∧ f ∣ s ∧
      (∀ i, 0 < i → i < min κ f → ∀ a ≤ N, X (s + i) a = 0) ∧
      (f ≤ κ → ∀ Yc : ℕ → ℤ → HField, (∀ v x, Yc v (x + s) = Yc v x) →
        (∀ v x, Yc v ((n : ℤ) + v - x) = -Yc v x) →
        (∀ v < f, ∀ x : ℕ, 1 + (v - e) ≤ x → x < 1 + (v - e) + s + f →
          Yc v x = Y x (n + v - x)) → Stable Yc n f) := by
  obtain ⟨f, f0, f2, fs, -, ⟨χ, χ', p, p', om, chA, chB, per, spanD⟩, S, ratio⟩ :=
    pitch_of_lags P hM hF hχ lowP neP opposed
  have s0 : 0 < s := by omega
  have fle : f ≤ s := Nat.le_of_dvd s0 fs
  have Rs : 4 * s ≤ R * s := Nat.mul_le_mul_right s large
  have rows := rows_of_physical_rows h (by omega) γs NR (min_le_left κ f) κs low h0 h1 hX grid
    input counted fun i i0 ib a aN => by
      refine (h.row_eq_zero_iff (by omega) (by omega)).2 (sub_eq_zero.1 ?_) a aN
      rw [transfer _ (by omega), sub_eq_zero]
      exact zlog_coeff_of_ratio P.left P.right (b := s + i + 1) f0 S
        (fun k hk => ratio k (by omega)) (by omega) fun d =>
          Nat.not_dvd_of_pos_of_lt i0 (by omega) ((Nat.dvd_add_right fs).1 d)
  refine ⟨f, f2, fs, fun i i0 ib => (rows i i0 ib).2, fun fκ Yc periodic skew agree => ?_⟩
  have flat : ∀ t, 2 ≤ t → t ≤ f → coeff t Ψ = 0 := fun t t2 tf => by
    have := (rows (t - 1) (by omega) (by omega)).1
    rwa [show t - 1 + 1 = t by omega] at this
  have reach : s + 2 * f ≤ span χ.D * f := by
    obtain ⟨sp, -, -, wf⟩ := chart_numbers p chA per
    omega
  exact stable_of_translation nlarge s0 fs periodic skew agree fun v vf x x0 xf vx xs =>
    pitch_translation h P.left P.right p p' om chA chB per spanD Nn nlarge fle reach
      (fun i hi => opposedTransfer i (by omega)) h0 h1 flat belowY hY vf x0 xf vx xs

end SkewExistenceAyb.History
