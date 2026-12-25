/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Batteries.Tactic.OpenPrivate
import SkewExistenceAyb.DescLoad.PriorReads
import SkewExistenceAyb.ForceInputs.Witness
import SkewExistenceAyb.History.HeadForward
import SkewExistenceAyb.Forces.Whole

/-!
# The zero-row form of `eq:post-functional` and the losses `e < l < i`

At a loss `h = -l`, `e < l < i`, the offset `i - l` of `eq:post-split` is positive and its
coefficient lies in the zero run. The two placements are `A_j` and `b`, the fresh date is
`a = R_j + n` and the distance from the bases is `p = l - e`.

* `entry_eq_of_rows` is the core: two kernel columns whose solutions before two gaps differ by a
  multiple of the initial unit have equal entries at offset `w` in the gaps as soon as the two rows
  of `eq:post-row` with `η = 0` agree.
* `entry_eq_of_window` gets that multiple from the windows before the date, which are only included
  in one another (`eq:ending-inclusion`). `ZeroRows` bundles one application.
* The negative solutions agree when the preceding blocks agree through length `p`
  (`negative_of_blocks`), and otherwise by the zero row at `p - n` on the turned word
  (`negative_of_turned_rows`).
* `prior_period_of_zero_rows` is `prior_period_of_facing` with the losses paid in this way. The
  address `l = n + e` is not asked.

The zero rows are those of `subsec:force-propagation`; `postRow_eq_of_wholeForce` takes them from
`WholeForceStatement`.
-/

namespace SkewExistenceAyb.DescLoad

open private twoBumps_connected span_twoBumps from SkewExistenceAyb.ForceInputs.Witness

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Slab SkewExistenceAyb.ForceInputs SkewExistenceAyb.ClosingColumn
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-! ### Solutions before a date -/

/-- The solution of the column `j` as a sequence. -/
noncomputable def solSeq (hX : IsConnectedSkew X) (hN : span X = N) (j q : ℕ) : HField :=
  if h : q < N + 1 then colSol hX hN j ⟨q, h⟩ else 0

/-- The part of a row at `t + k` of the series `f` on the solution of column `j` before `t`. -/
noncomputable def pastSum (hX : IsConnectedSkew X) (hN : span X = N) (j t : ℕ)
    (f : PowerSeries HField) (k : ℕ) : HField :=
  ∑ r ∈ Icc 1 t, coeff (k + r) f * solSeq hX hN j (t - r)

/-- The same part on the initial unit truncated at `a`. -/
noncomputable def unitPast (u : PowerSeries HField) (a : ℕ) (f : PowerSeries HField) (k : ℕ) :
    HField :=
  ∑ r ∈ Icc 1 a, coeff (k + r) f * coeff (a - r) u

private theorem colSol_eq_solSeq (j : ℕ) :
    colSol hX hN j = fun q : Fin (N + 1) => solSeq hX hN j q.val :=
  funext fun q => by rw [solSeq, dite_eq_left q.isLt]

/-- A row of the unit inverse on a column, split at `t`. -/
private theorem toep_colSol (f : PowerSeries HField) (j : ℕ) {t M : ℕ} (h : t + M ≤ N)
    (k : Fin (M + 1)) :
    (toep N f *ᵥ colSol hX hN j) ⟨t + k.val, by have := k.isLt; omega⟩
      = pastSum hX hN j t f k.val
        + (toep M f *ᵥ fun x : Fin (M + 1) => solSeq hX hN j (t + x.val)) k := by
  rw [colSol_eq_solSeq]
  exact toep_split f (solSeq hX hN j) h k

/-- A vector supported on the inputs is recovered from its tests. -/
private theorem eq_inverse_mulVec {M : ℕ} (W : WeakMask M) (v g : Fin (M + 1) → HField)
    (supp : ∀ x, x ∉ W.S → v x = 0) (test : ∀ q ∈ W.P, (heatSquare M *ᵥ v) q = g q) :
    v = W.inverse *ᵥ g := by
  have hW := W.isPaddedInverse
  have outside : ∀ x, x ∉ W.S → (W.inverse *ᵥ g) x = 0 := by
    intro x hx
    change ∑ q, W.inverse x q * g q = 0
    refine sum_eq_zero fun q _ => ?_
    rw [show W.inverse x q = 0 from by_contra fun c => hx (hW.support _ _ c).1, zero_mul]
  have tests : ∀ q ∈ W.P, (heatSquare M *ᵥ (W.inverse *ᵥ g)) q = g q := by
    intro q hq
    rw [mulVec_mulVec]
    change ∑ q', (heatSquare M * W.inverse) q q' * g q' = g q
    rw [sum_eq_single q]
    · rw [hW.right q hq q hq, ite_eq_left rfl, one_mul]
    · intro q' _ hq'
      by_cases mem : q' ∈ W.P
      · rw [hW.right q hq q' mem, ite_eq_right hq'.symm, zero_mul]
      · rw [mul_apply, sum_eq_zero fun y _ => ?_, zero_mul]
        rw [show W.inverse y q' = 0 from by_contra fun c => mem (hW.support _ _ c).2, mul_zero]
    · simp
  refine sub_eq_zero.1 (eq_zero_of_paddedInverse hW (v - W.inverse *ᵥ g) (fun x hx => ?_)
    fun q hq => ?_)
  · rw [Pi.sub_apply, supp x hx, outside x hx, sub_zero]
  · rw [mulVec_sub, Pi.sub_apply, test q hq, tests q hq, sub_self]

/-- The solution on a block which starts at `t` is the weak solution of the block under the load
minus what was solved before. -/
private theorem colSol_on_block {j t M : ℕ} (h : t + M < N) (W : WeakMask M)
    (hS' : W.S = gapS X t M) (hP : W.P = gapP X t M) :
    (fun x : Fin (M + 1) => solSeq hX hN j (t + x.val))
      = W.inverse *ᵥ fun q : Fin (M + 1) =>
          coeff (t + q.val) ((rightUnit hX)⁻¹ * PowerSeries.X ^ j)
            - pastSum hX hN j t hS q.val := by
  refine eq_inverse_mulVec W _ _ (fun x hx => ?_) fun q hq => ?_
  · have := x.isLt
    change solSeq hX hN j (t + x.val) = 0
    rw [solSeq, dite_eq_left (show t + x.val < N + 1 by omega)]
    exact colSol_support hX hN _ _ fun c => hx (hS' ▸ mem_filter.2 ⟨mem_univ _, c⟩)
  · have ql := q.isLt
    have mem : q ∈ gapP X t M := hP ▸ hq
    have test := colSol_test hX hN j ⟨t + q.val, by omega⟩
      (mem_filter.1 mem).2 (show t + q.val ≠ N by omega)
    rw [toep_colSol _ _ (show t + M ≤ N by omega) q, ← heatSquare_eq_toep] at test
    exact eq_sub_of_add_eq' test

/-! ### The core -/

/-- **The zero-row form of `eq:post-functional`.** Two columns `j₁`, `j₂` at the same position
relative to the blocks `[t_i, t_i + M]`. Before the blocks their rows differ by `μ` times the initial
unit truncated at `a`; if `μ ≠ 0` the second block continues the unit. When the rows of
`eq:post-row` at `w` with `η = 0` agree, so do the entries at `t_i + w`. -/
theorem entry_eq_of_rows {t₁ t₂ j₁ j₂ a M : ℕ} {μ : HField} (a0 : 0 < a)
    (W₁ W₂ : WeakMask M) (S₁ : W₁.S = gapS X t₁ M) (P₁ : W₁.P = gapP X t₁ M)
    (S₂ : W₂.S = gapS X t₂ M) (P₂ : W₂.P = gapP X t₂ M)
    (end₁ : t₁ + M < N) (end₂ : t₂ + M < N) (j1 : j₁ ≤ N) (j2 : j₂ ≤ N)
    (column : j₁ + t₂ = j₂ + t₁)
    (past : ∀ f k, pastSum hX hN j₁ t₁ f k
      = pastSum hX hN j₂ t₂ f k + μ * unitPast (uS hX) a f k)
    (cont : μ = 0 ∨ (∀ x : Fin (M + 1), x ∉ W₂.S → coeff (a + x.val) (uS hX) = 0) ∧
      ∀ q ∈ W₂.P, coeff (a + q.val) (hS * uS hX) = 0)
    (w : Fin (M + 1)) (rows : postRow (uS hX) W₁.inverse w 0 = postRow (uS hX) W₂.inverse w 0) :
    kernelEntry hX hN (t₁ + w.val) j₁ = kernelEntry hX hN (t₂ + w.val) j₂ := by
  have wl := w.isLt
  set g : Fin (M + 1) → HField := fun q =>
    coeff (t₂ + q.val) ((rightUnit hX)⁻¹ * PowerSeries.X ^ j₂) - pastSum hX hN j₂ t₂ hS q.val
    with hg
  set h : Fin (M + 1) → HField := fun q => unitPast (uS hX) a hS q.val with hh'
  have load : ∀ q : ℕ, coeff (t₁ + q) ((rightUnit hX)⁻¹ * PowerSeries.X ^ j₁)
      = coeff (t₂ + q) ((rightUnit hX)⁻¹ * PowerSeries.X ^ j₂) := by
    intro q
    rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
    by_cases low : j₁ ≤ t₁ + q
    · rw [ite_eq_left low, ite_eq_left (show j₂ ≤ t₂ + q by omega),
        show t₁ + q - j₁ = t₂ + q - j₂ by omega]
    · rw [ite_eq_right low, ite_eq_right (show ¬j₂ ≤ t₂ + q by omega)]
  have block₁ : (fun x : Fin (M + 1) => solSeq hX hN j₁ (t₁ + x.val))
      = W₁.inverse *ᵥ (g - μ • h) := by
    rw [colSol_on_block end₁ W₁ S₁ P₁]
    refine congrArg _ (funext fun q => ?_)
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, load, past]
    simp only [hg, hh']
    ring
  have block₂ : (fun x : Fin (M + 1) => solSeq hX hN j₂ (t₂ + x.val)) = W₂.inverse *ᵥ g :=
    colSol_on_block end₂ W₂ S₂ P₂
  set ρ : (Fin (M + 1) → HField) → HField := fun v =>
    (toep M (uS hX)⁻¹ *ᵥ (W₂.inverse *ᵥ v)) w with hρ
  have row : ∀ v, (toep M (uS hX)⁻¹ *ᵥ (W₁.inverse *ᵥ v)) w = ρ v := by
    intro v
    simp only [hρ]
    rw [mulVec_mulVec, mulVec_mulVec]
    refine congrArg (fun r : Fin (M + 1) → HField => r ⬝ᵥ v) (funext fun l => ?_)
    have := congrFun rows l
    simpa only [postRow, zero_mul, sub_zero] using this
  have unit : μ * unitPast (uS hX) a (uS hX)⁻¹ w.val = μ * ρ h := by
    rcases cont with rfl | ⟨supp, test⟩
    · rw [zero_mul, zero_mul]
    refine congrArg (μ * ·) ?_
    set v : Fin (M + 1) → HField := fun x => coeff (a + x.val) (uS hX) with hv
    have u0 : coeff 0 (uS hX) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
    have solved : v = W₂.inverse *ᵥ (-h) := by
      refine eq_inverse_mulVec W₂ v (-h) supp fun q hq => ?_
      have split := toep_split (N := a + M) hS (fun n => coeff n (uS hX)) (s := a) (m := M)
        le_rfl q
      change (toep (a + M) hS *ᵥ SkewExistenceAyb.vec (a + M) (uS hX)) _ = _ at split
      rw [toep_mulVec_vec, ← heatSquare_eq_toep] at split
      change coeff (a + q.val) (hS * uS hX) = h q + (heatSquare M *ᵥ v) q at split
      rw [test q hq] at split
      rw [Pi.neg_apply]
      exact eq_neg_of_add_eq_zero_right split.symm
    have split := toep_split (N := a + M) (uS hX)⁻¹ (fun n => coeff n (uS hX)) (s := a) (m := M)
      le_rfl w
    change (toep (a + M) (uS hX)⁻¹ *ᵥ SkewExistenceAyb.vec (a + M) (uS hX)) _ = _ at split
    rw [toep_mulVec_vec, PowerSeries.inv_mul_cancel _ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]; exact one_ne_zero)] at split
    change coeff (a + w.val) (1 : PowerSeries HField)
      = unitPast (uS hX) a (uS hX)⁻¹ w.val + (toep M (uS hX)⁻¹ *ᵥ v) w at split
    rw [PowerSeries.coeff_one, ite_eq_right (by omega), solved, mulVec_neg, mulVec_neg,
      Pi.neg_apply] at split
    exact add_neg_eq_zero.1 split.symm
  have entry : ∀ t j : ℕ, t + M < N → j ≤ N →
      kernelEntry hX hN (t + w.val) j = -(pastSum hX hN j t (uS hX)⁻¹ w.val
        + (toep M (uS hX)⁻¹ *ᵥ fun x : Fin (M + 1) => solSeq hX hN j (t + x.val)) w) := by
    intro t j ht hj
    rw [kernelEntry_eq hX hN (by omega) hj, toep_colSol _ _ (show t + M ≤ N by omega) w]
  rw [entry t₁ j₁ end₁ j1, entry t₂ j₂ end₂ j2, block₁, block₂, past, row]
  have lin : ρ (g - μ • h) = ρ g - μ * ρ h := by
    simp only [hρ, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [lin, unit]
  simp only [hρ]
  ring

/-! ### The windows before the date -/

/-- The windows of length `a` after two placements, the first included in the second
(`eq:ending-inclusion`), the second of total excess one, weak, carrying the left unit. -/
structure Window (hX : IsConnectedSkew X) (N s₁ s₂ a : ℕ) : Prop where
  windowS : gapS X s₁ (a - 1) ⊆ gapS X s₂ (a - 1)
  windowP : gapP X s₂ (a - 1) ⊆ gapP X s₁ (a - 1)
  total : (gapS X s₂ (a - 1)).card = (gapP X s₂ (a - 1)).card + 1
  weak : ∀ k, ((gapP X s₂ (a - 1)).filter (· ≤ k)).card
    ≤ ((gapS X s₂ (a - 1)).filter (· ≤ k)).card
  unit : SkewExistenceAyb.vec (a - 1) (uS hX) ∈ homog (gapS X s₂ (a - 1)) (gapP X s₂ (a - 1))
  end₁ : s₁ + (a - 1) < N
  end₂ : s₂ + (a - 1) < N

/-- **`eq:post-functional` with coefficient zero**, for two columns at the same position relative to
the placements and with the same contribution before them: the windows of length `a` after the
placements are included in one another and the gaps at `s_i + a` continue the initial unit. If the
rows of `eq:post-row` at `w` agree, so do the entries at `s_i + a + w`. -/
theorem entry_eq_of_window {s₁ s₂ j₁ j₂ a M : ℕ} (a0 : 0 < a) (win : Window hX N s₁ s₂ a)
    (j1 : j₁ ≤ N) (j2 : j₂ ≤ N) (column : j₁ + s₂ = j₂ + s₁)
    (below : ∀ (f : PowerSeries HField) (k : ℕ),
      pastSum hX hN j₁ s₁ f k = pastSum hX hN j₂ s₂ f k)
    (W₁ W₂ : WeakMask M) (S₁ : W₁.S = gapS X (s₁ + a) M) (P₁ : W₁.P = gapP X (s₁ + a) M)
    (S₂ : W₂.S = gapS X (s₂ + a) M) (P₂ : W₂.P = gapP X (s₂ + a) M)
    (end₁ : s₁ + a + M < N) (end₂ : s₂ + a + M < N)
    (supp : ∀ x : Fin (M + 1), x ∉ W₂.S → coeff (a + x.val) (uS hX) = 0)
    (test : ∀ q ∈ W₂.P, coeff (a + q.val) (hS * uS hX) = 0)
    (w : Fin (M + 1)) (rows : postRow (uS hX) W₁.inverse w 0 = postRow (uS hX) W₂.inverse w 0) :
    kernelEntry hX hN (s₁ + a + w.val) j₁ = kernelEntry hX hN (s₂ + a + w.val) j₂ := by
  have e₁ := win.end₁
  have e₂ := win.end₂
  have same : ∀ q : ℕ, coeff (s₁ + q) ((rightUnit hX)⁻¹ * PowerSeries.X ^ j₁)
      = coeff (s₂ + q) ((rightUnit hX)⁻¹ * PowerSeries.X ^ j₂) := by
    intro q
    rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
    by_cases low : j₁ ≤ s₁ + q
    · rw [ite_eq_left low, ite_eq_left (show j₂ ≤ s₂ + q by omega),
        show s₁ + q - j₁ = s₂ + q - j₂ by omega]
    · rw [ite_eq_right low, ite_eq_right (show ¬j₂ ≤ s₂ + q by omega)]
  -- the windows
  set v : ℕ → ℕ → Fin (a - 1 + 1) → HField := fun s j x => solSeq hX hN j (s + x.val) with hv
  have supported : ∀ s j, s + (a - 1) < N → ∀ x, x ∉ gapS X s (a - 1) → v s j x = 0 := by
    intro s j h x hx
    have := x.isLt
    simp only [hv]
    rw [solSeq, dite_eq_left (show s + x.val < N + 1 by omega)]
    exact colSol_support hX hN _ _ fun c => hx (mem_filter.2 ⟨mem_univ _, c⟩)
  have load : ∀ s j, s + (a - 1) < N → ∀ q ∈ gapP X s (a - 1),
      (heatSquare (a - 1) *ᵥ v s j) q
        = coeff (s + q.val) ((rightUnit hX)⁻¹ * PowerSeries.X ^ j)
          - pastSum hX hN j s hS q.val := by
    intro s j h q hq
    have ql := q.isLt
    have t := colSol_test hX hN j ⟨s + q.val, by omega⟩ (mem_filter.1 hq).2
      (show s + q.val ≠ N by omega)
    rw [toep_colSol _ _ (show s + (a - 1) ≤ N by omega) q, ← heatSquare_eq_toep] at t
    exact eq_sub_of_add_eq' t
  have diff : v s₁ j₁ - v s₂ j₂ ∈ homog (gapS X s₂ (a - 1)) (gapP X s₂ (a - 1)) := by
    refine mem_homog.2 ⟨fun x hx => ?_, fun q hq => ?_⟩
    · rw [Pi.sub_apply, supported s₁ j₁ e₁ x fun c => hx (win.windowS c),
        supported s₂ j₂ e₂ x hx, sub_zero]
    · rw [mulVec_sub, Pi.sub_apply, load s₁ j₁ e₁ q (win.windowP hq), load s₂ j₂ e₂ q hq,
        below, same, sub_self]
  obtain ⟨μ, line⟩ : ∃ μ : HField, v s₁ j₁ - v s₂ j₂ = μ • SkewExistenceAyb.vec (a - 1) (uS hX) := by
    obtain ⟨g, -, -, span⟩ := homog_line win.total win.weak
    obtain ⟨c, hc⟩ := span _ win.unit
    obtain ⟨c', hc'⟩ := span _ diff
    have c0 : c ≠ 0 := by
      rintro rfl
      have := congrFun hc 0
      rw [zero_smul] at this
      simp [SkewExistenceAyb.vec, uS, uA_zero] at this
    exact ⟨c' * c⁻¹, by rw [hc', hc, smul_smul, inv_mul_cancel_right₀ c0]⟩
  have past : ∀ (f : PowerSeries HField) (k : ℕ), pastSum hX hN j₁ (s₁ + a) f k
      = pastSum hX hN j₂ (s₂ + a) f k + μ * unitPast (uS hX) a f k := by
    intro f k
    have split : ∀ s j, pastSum hX hN j (s + a) f k
        = (∑ r ∈ Icc 1 a, coeff (k + r) f * solSeq hX hN j (s + a - r))
          + pastSum hX hN j s f (k + a) := by
      intro s j
      have cover : Icc 1 (s + a) = Icc 1 a ∪ (Icc 1 s).image (a + ·) := by
        ext r
        simp only [mem_union, mem_image, mem_Icc]
        constructor
        · intro hr
          rcases le_or_gt r a with h | h
          · exact Or.inl ⟨hr.1, h⟩
          · exact Or.inr ⟨r - a, by omega, by omega⟩
        · rintro (h | ⟨r', h, rfl⟩) <;> omega
      have disj : Disjoint (Icc 1 a) ((Icc 1 s).image (a + ·)) :=
        disjoint_left.2 fun r h1 h2 => by
          obtain ⟨r', h, rfl⟩ := mem_image.1 h2
          rw [mem_Icc] at h h1
          omega
      unfold pastSum
      rw [cover, sum_union disj, sum_image fun _ _ _ _ h => Nat.add_left_cancel h]
      refine congrArg _ (sum_congr rfl fun r _ => ?_)
      rw [add_assoc, show s + a - (a + r) = s - r by omega]
    have window : ∀ r ∈ Icc 1 a, solSeq hX hN j₁ (s₁ + a - r)
        = solSeq hX hN j₂ (s₂ + a - r) + μ * coeff (a - r) (uS hX) := by
      intro r hr
      rw [mem_Icc] at hr
      have at' := congrFun line ⟨a - r, by omega⟩
      simp only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, SkewExistenceAyb.vec] at at'
      rw [show s₁ + a - r = s₁ + (a - r) by omega, show s₂ + a - r = s₂ + (a - r) by omega]
      exact sub_eq_iff_eq_add'.1 at'
    have sums : (∑ r ∈ Icc 1 a, coeff (k + r) f * solSeq hX hN j₁ (s₁ + a - r))
        = (∑ r ∈ Icc 1 a, coeff (k + r) f * solSeq hX hN j₂ (s₂ + a - r))
          + μ * unitPast (uS hX) a f k := by
      rw [unitPast, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r hr => ?_
      rw [window r hr]
      ring
    rw [split, split, sums, below]
    ring
  exact entry_eq_of_rows a0 W₁ W₂ S₁ P₁ S₂ P₂ end₁ end₂ j1 j2 (by omega) past
    (Or.inr ⟨supp, test⟩) w rows

/-! ### The zero rows at a pair of placements -/

/-- The data of one zero row at the placements `s₁`, `s₂` and the fresh date `a`: included windows,
the two gaps at `s_i + a`, the continuation of the initial unit on the second, and equal rows of
`eq:post-row` at `w` with `η = 0`. -/
structure ZeroRows (hX : IsConnectedSkew X) (N s₁ s₂ a : ℕ) {M : ℕ} (W₁ W₂ : WeakMask M)
    (w : Fin (M + 1)) : Prop where
  date : 0 < a
  window : Window hX N s₁ s₂ a
  S₁ : W₁.S = gapS X (s₁ + a) M
  P₁ : W₁.P = gapP X (s₁ + a) M
  S₂ : W₂.S = gapS X (s₂ + a) M
  P₂ : W₂.P = gapP X (s₂ + a) M
  end₁ : s₁ + a + M < N
  end₂ : s₂ + a + M < N
  supp : ∀ x : Fin (M + 1), x ∉ W₂.S → coeff (a + x.val) (uS hX) = 0
  test : ∀ q ∈ W₂.P, coeff (a + q.val) (hS * uS hX) = 0
  rows : postRow (uS hX) W₁.inverse w 0 = postRow (uS hX) W₂.inverse w 0

/-- `ZeroRows` holds on `twoBumps` at the placements `3`, `7` with date `1` and empty gaps. -/
example : ∃ (W : WeakMask 0), ZeroRows (X := twoBumps) (by exact twoBumps_connected) 10 3 7 1 W W 0 :=
    by
  have sp : span twoBumps = 10 := by exact span_twoBumps
  have Y : ∀ k, k ≤ 10 → (k ∈ boundaryY twoBumps ↔ k = 0 ∨ k = 3 ∨ k = 7) := by
    intro k hk
    unfold boundaryY
    rw [mem_filter, mem_range, sp]
    interval_cases k <;> (unfold twoBumps; decide)
  have X' : ∀ k, k ≤ 10 → (k ∈ boundaryX twoBumps ↔ k = 5 ∨ k = 9 ∨ k = 10) := by
    intro k hk
    unfold boundaryX
    rw [mem_filter, mem_range, sp]
    interval_cases k <;> (unfold twoBumps; decide)
  have S : ∀ t, t = 0 ∨ t = 3 ∨ t = 7 → gapS twoBumps t 0 = {0} := by
    intro t ht
    ext k
    fin_cases k
    rcases ht with rfl | rfl | rfl <;> simp [gapS, Y]
  have P : ∀ t, t = 0 ∨ t = 3 ∨ t = 7 → gapP twoBumps t 0 = ∅ := by
    intro t ht
    ext k
    fin_cases k
    rcases ht with rfl | rfl | rfl <;> simp [gapP, X']
  have S' : ∀ t, t = 4 ∨ t = 8 → gapS twoBumps t 0 = ∅ := by
    intro t ht
    ext k
    fin_cases k
    rcases ht with rfl | rfl <;> simp [gapS, Y]
  have P' : ∀ t, t = 4 ∨ t = 8 → gapP twoBumps t 0 = ∅ := by
    intro t ht
    ext k
    fin_cases k
    rcases ht with rfl | rfl <;> simp [gapP, X']
  let W : WeakMask 0 := ⟨∅, ∅, rfl, fun k => by simp⟩
  have s3 := S 3 (by omega)
  have p3 := P 3 (by omega)
  have s7 := S 7 (by omega)
  have p7 := P 7 (by omega)
  refine ⟨W, by omega, ⟨by rw [s3, s7], by rw [p3, p7], by rw [s7, p7]; rfl,
    fun k => by rw [p7]; simp, initial_mem_homog _ (by rw [sp]; omega)
      (by rw [s7, S 0 (by omega)]) (by rw [p7, P 0 (by omega)]), by omega, by omega⟩,
    (S' 4 (by omega)).symm, (P' 4 (by omega)).symm, (S' 8 (by omega)).symm,
    (P' 8 (by omega)).symm, by omega, by omega, fun x _ => ?_, fun q hq => by simp [W] at hq, rfl⟩
  have zero : uA (A := twoBumps) (by exact twoBumps_connected) 1 = 0 :=
    (isInput_uA _).support 1 (by rw [Y 1 (by omega)]; omega)
  rw [show (1 + x.val) = 1 by omega, uS, PowerSeries.coeff_mk, zero]

/-- **The incoming distance `p`**: the columns `s_i - p` behind the placements, given equal negative
solutions on the portions of length `Q + 1` cut off before them. -/
theorem ZeroRows.entry_behind {s₁ s₂ a Q p M : ℕ} {W₁ W₂ : WeakMask M} {w : Fin (M + 1)}
    (Z : ZeroRows hX N s₁ s₂ a W₁ W₂ w) (room₁ : Q + 1 < s₁) (room₂ : Q + 1 < s₂)
    (cut₁ : IsCut X (s₁ - Q - 2)) (cut₂ : IsCut X (s₂ - Q - 2)) (p0 : 0 < p) (pQ : p ≤ Q + 1)
    (negative : ∀ r, 1 ≤ r → r ≤ Q + 1 →
      solSeq hX hN (s₁ - p) (s₁ - r) = solSeq hX hN (s₂ - p) (s₂ - r)) :
    kernelEntry hX hN (s₁ + a + w.val) (s₁ - p) = kernelEntry hX hN (s₂ + a + w.val) (s₂ - p) := by
  have e₁ := Z.window.end₁
  have e₂ := Z.window.end₂
  refine entry_eq_of_window Z.date Z.window (by omega) (by omega) (by omega) (fun f k => ?_)
    W₁ W₂ Z.S₁ Z.P₁ Z.S₂ Z.P₂ Z.end₁ Z.end₂ Z.supp Z.test w Z.rows
  have short : ∀ s, Q + 1 < s → s < N → IsCut X (s - Q - 2) →
      pastSum hX hN (s - p) s f k
        = ∑ r ∈ Icc 1 (Q + 1), coeff (k + r) f * solSeq hX hN (s - p) (s - r) := by
    intro s room sN cut
    refine (sum_subset (Icc_subset_Icc le_rfl (by omega)) fun r hr hr' => ?_).symm
    rw [mem_Icc] at hr hr'
    rw [solSeq, dite_eq_left (show s - r < N + 1 by omega),
      colSol_eq_zero_of_cut hX hN cut (by omega) _ (show s - r ≤ s - Q - 2 by omega), mul_zero]
  rw [short s₁ room₁ (by omega) cut₁, short s₂ room₂ (by omega) cut₂]
  refine sum_congr rfl fun r hr => ?_
  have := mem_Icc.1 hr
  rw [negative r this.1 this.2]

/-- The columns `s_i + r` ahead of placements with initial cuts before them. -/
theorem ZeroRows.entry_ahead {s₁ s₂ a r M : ℕ} {W₁ W₂ : WeakMask M} {w : Fin (M + 1)}
    (Z : ZeroRows hX N s₁ s₂ a W₁ W₂ w) (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁ : IsCut X (s₁ - 1)) (cut₂ : IsCut X (s₂ - 1)) (r0 : 0 < r)
    (r₁ : s₁ + r ≤ N) (r₂ : s₂ + r ≤ N) :
    kernelEntry hX hN (s₁ + a + w.val) (s₁ + r) = kernelEntry hX hN (s₂ + a + w.val) (s₂ + r) := by
  refine entry_eq_of_window Z.date Z.window r₁ r₂ (by omega) (fun f k => ?_)
    W₁ W₂ Z.S₁ Z.P₁ Z.S₂ Z.P₂ Z.end₁ Z.end₂ Z.supp Z.test w Z.rows
  have nothing : ∀ s, 0 < s → s + r ≤ N → IsCut X (s - 1) → pastSum hX hN (s + r) s f k = 0 := by
    intro s s0 sN cut
    refine sum_eq_zero fun x hx => ?_
    rw [mem_Icc] at hx
    rw [solSeq, dite_eq_left (show s - x < N + 1 by omega),
      colSol_eq_zero_of_cut hX hN cut (by omega) _ (show s - x ≤ s - 1 by omega), mul_zero]
  rw [nothing s₁ s₁0 r₁ cut₁, nothing s₂ s₂0 r₂ cut₂]

/-! ### The negative solutions -/

/-- Preceding blocks agreeing through length `p` give equal negative solutions. -/
theorem negative_of_blocks {s₁ s₂ Q p : ℕ} (room₁ : Q + 1 < s₁) (room₂ : Q + 1 < s₂)
    (cut₁₀ : IsCut X (s₁ - Q - 2)) (cut₁₁ : IsCut X (s₁ - 1))
    (cut₂₀ : IsCut X (s₂ - Q - 2)) (cut₂₁ : IsCut X (s₂ - 1))
    (blockS : gapS X (s₁ - Q - 1) Q = gapS X (s₂ - Q - 1) Q)
    (blockP : gapP X (s₁ - Q - 1) Q = gapP X (s₂ - Q - 1) Q)
    (end₁ : s₁ - 1 < N) (end₂ : s₂ - 1 < N) (pQ : p ≤ Q + 1) (r : ℕ) (r0 : 1 ≤ r) (rQ : r ≤ Q + 1) :
    solSeq hX hN (s₁ - p) (s₁ - r) = solSeq hX hN (s₂ - p) (s₂ - r) := by
  have block : ∀ s (_ : Q + 1 < s), s - 1 < N → ∀ (c₀ : IsCut X (s - Q - 1 - 1))
      (c₁ : IsCut X (s - Q - 1 + Q)), solSeq hX hN (s - p) (s - r)
        = ((gapMask hX (show 0 < s - Q - 1 by omega) c₀ c₁).inverse *ᵥ
          fun y => coeff y.val ((rightUnit hX)⁻¹ * PowerSeries.X ^ (Q + 1 - p)))
            ⟨Q + 1 - r, by omega⟩ := by
    intro s room sN c₀ c₁
    have h := colSol_block hX hN (show 0 < s - Q - 1 by omega) c₀ c₁ (by omega) pQ
      ⟨Q + 1 - r, by omega⟩
    rw [solSeq, dite_eq_left (show s - r < N + 1 by omega)]
    simpa only [show s - Q - 1 + Q + 1 - p = s - p by omega,
      show s - Q - 1 + (Q + 1 - r) = s - r by omega] using h
  have c₁₀ : IsCut X (s₁ - Q - 1 - 1) := by rwa [show s₁ - Q - 1 - 1 = s₁ - Q - 2 by omega]
  have c₁₁ : IsCut X (s₁ - Q - 1 + Q) := by rwa [show s₁ - Q - 1 + Q = s₁ - 1 by omega]
  have c₂₀ : IsCut X (s₂ - Q - 1 - 1) := by rwa [show s₂ - Q - 1 - 1 = s₂ - Q - 2 by omega]
  have c₂₁ : IsCut X (s₂ - Q - 1 + Q) := by rwa [show s₂ - Q - 1 + Q = s₂ - 1 by omega]
  rw [block s₁ room₁ end₁ c₁₀ c₁₁, block s₂ room₂ end₂ c₂₀ c₂₁,
    inverse_congr (W := gapMask hX (show 0 < s₁ - Q - 1 by omega) c₁₀ c₁₁)
      (W' := gapMask hX (show 0 < s₂ - Q - 1 by omega) c₂₀ c₂₁) blockS blockP]

/-- Kernel entries of the turned word. -/
theorem kernelEntry_turn (hN' : span (rotate X) = N) {i j : ℕ} (iN : i ≤ N) (jN : j ≤ N) :
    kernelEntry (isConnectedSkew_rotate hX) hN' (N - j) (N - i) = kernelEntry hX hN i j := by
  unfold kernelEntry
  rw [show N - (N - i) = i by omega, ent_of_lt _ (by omega) (by omega),
    ent_of_lt _ (by omega) (by omega), cM_rotate hX hN hN', transpose_apply]

/-- **The turned zero row.** The negative solutions agree as soon as the turned word has equal
entries at distance `p` from the turned bases, for every input distance `r`; `entry_eq_of_rows` on
the turned word gives these from the zero row at `p - n`. -/
theorem negative_of_turned (hN' : span (rotate X) = N) {s₁ s₂ Q p : ℕ}
    (room₁ : Q + 1 < s₁) (room₂ : Q + 1 < s₂) (s₁N : s₁ ≤ N) (s₂N : s₂ ≤ N)
    (cut₁ : IsCut X (s₁ - Q - 2)) (cut₂ : IsCut X (s₂ - Q - 2)) (pQ : p ≤ Q + 1)
    (turned : ∀ r, 1 ≤ r → r ≤ Q + 1 →
      kernelEntry (isConnectedSkew_rotate hX) hN' (N - s₁ + p) (N - s₁ + r)
        = kernelEntry (isConnectedSkew_rotate hX) hN' (N - s₂ + p) (N - s₂ + r))
    (r : ℕ) (r0 : 1 ≤ r) (rQ : r ≤ Q + 1) :
    solSeq hX hN (s₁ - p) (s₁ - r) = solSeq hX hN (s₂ - p) (s₂ - r) := by
  have entry : ∀ r, 1 ≤ r → r ≤ Q + 1 →
      kernelEntry hX hN (s₁ - r) (s₁ - p) = kernelEntry hX hN (s₂ - r) (s₂ - p) := by
    intro r r0 rQ
    rw [← kernelEntry_turn (hX := hX) (hN := hN) hN' (show s₁ - r ≤ N by omega)
        (show s₁ - p ≤ N by omega),
      ← kernelEntry_turn (hX := hX) (hN := hN) hN' (show s₂ - r ≤ N by omega)
        (show s₂ - p ≤ N by omega),
      show N - (s₁ - p) = N - s₁ + p by omega, show N - (s₁ - r) = N - s₁ + r by omega,
      show N - (s₂ - p) = N - s₂ + p by omega, show N - (s₂ - r) = N - s₂ + r by omega]
    exact turned r r0 rQ
  have u0 : coeff 0 (uS hX) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have cancel : uS hX * (uS hX)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]; exact one_ne_zero)
  have solved : ∀ s, Q + 1 < s → s ≤ N → IsCut X (s - Q - 2) →
      solSeq hX hN (s - p) (s - r) = -∑ x ∈ Icc 1 (Q + 1 - r + 1),
        coeff (x - 1) (uS hX) * kernelEntry hX hN (s - (r + x - 1)) (s - p) := by
    intro s room sN cut
    set y : ℕ → HField := fun q => -kernelEntry hX hN q (s - p) with hy
    have column : toep N (uS hX)⁻¹ *ᵥ colSol hX hN (s - p) = fun q : Fin (N + 1) => y q.val := by
      funext q
      simp only [hy]
      rw [kernelEntry_eq hX hN (by omega) (by omega), neg_neg]
    have invert : colSol hX hN (s - p)
        = toep N (uS hX) *ᵥ fun q : Fin (N + 1) => y q.val := by
      rw [← column, mulVec_mulVec, toep_mul, cancel, toep_one, one_mulVec]
    have low : ∀ q, q < s - Q - 1 → y q = 0 := by
      intro q hq
      have at' := congrFun column ⟨q, by omega⟩
      rw [colSol_eq_solSeq, History.toep_mulVec_range] at at'
      rw [← at']
      refine sum_eq_zero fun x hx => ?_
      rw [mem_range] at hx
      simp only at hx
      rw [solSeq, dite_eq_left (show x < N + 1 by omega),
        colSol_eq_zero_of_cut hX hN cut (by omega) _ (show x ≤ s - Q - 2 by omega), mul_zero]
    rw [solSeq, dite_eq_left (show s - r < N + 1 by omega), invert, History.toep_mulVec_range]
    change ∑ q ∈ range (s - r + 1), coeff (s - r - q) (uS hX) * y q = _
    rw [← sum_subset (show Ico (s - Q - 1) (s - r + 1) ⊆ range (s - r + 1) from
        fun q hq => mem_range.2 (mem_Ico.1 hq).2) (fun q hq out => by
      rw [mem_range] at hq
      rw [mem_Ico] at out
      rw [low q (by omega), mul_zero]), ← sum_neg_distrib]
    refine sum_nbij' (fun q => s - r - q + 1) (fun x => s - (r + x - 1)) (fun q hq => ?_)
      (fun x hx => ?_) (fun q hq => ?_) (fun x hx => ?_) (fun q hq => ?_)
    · rw [mem_Ico] at hq
      exact mem_Icc.2 (by omega)
    · rw [mem_Icc] at hx
      exact mem_Ico.2 (by omega)
    · rw [mem_Ico] at hq
      omega
    · rw [mem_Icc] at hx
      omega
    · rw [mem_Ico] at hq
      simp only [hy]
      rw [show s - (r + (s - r - q + 1) - 1) = q by omega, show s - r - q + 1 - 1 = s - r - q by omega,
        mul_neg]
  rw [solved s₁ room₁ s₁N cut₁, solved s₂ room₂ s₂N cut₂]
  refine congrArg Neg.neg (sum_congr rfl fun x hx => ?_)
  rw [mem_Icc] at hx
  rw [entry (r + x - 1) (by omega) (by omega)]

/-- **The negative solutions beyond the date**, `p = n + v`: from the zero row at `v` of the turned
word, at the turned bases `N - s_i`. -/
theorem negative_of_turned_rows (hN' : span (rotate X) = N) {s₁ s₂ Q n M : ℕ}
    {W₁ W₂ : WeakMask M} {v : Fin (M + 1)}
    (Z : ZeroRows (isConnectedSkew_rotate hX) N (N - s₁) (N - s₂) n W₁ W₂ v)
    (room₁ : Q + 1 < s₁) (room₂ : Q + 1 < s₂) (s₁N : s₁ < N) (s₂N : s₂ < N)
    (cut₁ : IsCut X (s₁ - Q - 2)) (cut₂ : IsCut X (s₂ - Q - 2))
    (turn₁ : IsCut (rotate X) (N - s₁ - 1)) (turn₂ : IsCut (rotate X) (N - s₂ - 1))
    (pQ : n + v.val ≤ Q + 1) (r : ℕ) (r0 : 1 ≤ r) (rQ : r ≤ Q + 1) :
    solSeq hX hN (s₁ - (n + v.val)) (s₁ - r) = solSeq hX hN (s₂ - (n + v.val)) (s₂ - r) := by
  refine negative_of_turned hN' room₁ room₂ s₁N.le s₂N.le cut₁ cut₂ pQ (fun r r0 rQ => ?_) r r0 rQ
  rw [show N - s₁ + (n + v.val) = N - s₁ + n + v.val by omega,
    show N - s₂ + (n + v.val) = N - s₂ + n + v.val by omega]
  exact Z.entry_ahead (by omega) (by omega) turn₁ turn₂ r0 (by omega) (by omega)

/-! ### The zero rows from `lem:whole-force` -/

/-- **The zero rows from `subsec:force-propagation`.** At `a = z`, a gap and the slab of the force
data have the same row at `w` with coefficient zero, in the zero run. -/
theorem postRow_eq_of_wholeForce {M : ℕ} {Setting : ForceData M → Prop}
    (whole : WholeForceStatement Setting) (F : ForceData M) (set : Setting F) (az : F.a = F.z)
    {w : Fin (M + 1)} (w0 : 0 < w.val) (wz : w.val < F.z)
    (zeros : ∀ i, 0 < i → i ≤ w.val → F.α i = 0) {i : ℕ} (hi : F.level ≤ i) (hik : i ≤ F.data.k) :
    postRow F.unit F.slab.inverse w 0 = postRow F.unit (F.gap i).inverse w 0 := by
  have zero : F.α w.val = 0 := zeros _ w0 le_rfl
  have h := whole F set az w.val w w0 le_rfl wz (fun i i0 iw => zeros i i0 iw.le)
    (fun y _ => by rw [zero, dh_zero]) (Or.inl rfl) i hi hik
  rw [zero, stopPostRow_eq, stopPostRow_eq] at h
  exact h.symm

/-! ### The visible losses -/

variable {F G : Diagram} {b c e i n : ℕ} [NeZero b] {w : ℕ → HField} {J : Finset ℕ} {A R : ℕ → ℕ}

/-- **The visible sum at a loss `e < l < i`** vanishes when, on both words and every visible row,
the entries at the date `a = R_j + n`, offset `i - l` and distance `l - e` agree at the two
placements. The address `l = n + e` is not asked. -/
theorem visible_low_eq_zero (h : Coequal F G N) (per : PeriodicBelow (facingY h) N b c e)
    (ec : e ≤ c) (cb : c < b) (eb : e < b) (long : 3 * b ≤ N) (top : c + n + i < b)
    (row : ∀ j ∈ J, A j + R j = c) {l : ℕ} (el : e < l) (li : l < i)
    (room : ∀ j ∈ J, w (A j) ≠ 0 → l < A j)
    (post : ∀ j ∈ J, w (A j) ≠ 0 →
      kernelEntry h.right h.span_right (A j + (R j + n) + (i - l)) (A j - (l - e))
          = kernelEntry h.right h.span_right (b + (R j + n) + (i - l)) (b - (l - e)) ∧
        kernelEntry h.left h.span_left (A j + (R j + n) + (i - l)) (A j - (l - e))
          = kernelEntry h.left h.span_left (b + (R j + n) + (i - l)) (b - (l - e)))
    (T : ℕ) :
    visiblePart (columnProfile (facingY h) b e) w J A R T n i (-(l : ZMod b)) = 0 := by
  refine sum_eq_zero fun j hj => ?_
  by_cases wj : w (A j) = 0
  · simp [wj]
  have rj := row j hj
  have lj := room j hj wj
  obtain ⟨p, rfl⟩ : ∃ p, l = p + e := ⟨l - e, by omega⟩
  have r := columnProfile_tested per ec cb eb long rj (show p + e < A j from lj)
    (show R j + n + i < b by omega) (show 0 < p by omega)
    (show 0 < R j + n + i - (p + e) by omega) (by omega)
  have q := post j hj wj
  rw [show p + e - e = p by omega,
    show A j + (R j + n) + (i - (p + e)) = A j + (R j + n + i - (p + e)) by omega,
    show b + (R j + n) + (i - (p + e)) = b + (R j + n + i - (p + e)) by omega] at q
  unfold delta
  rw [neg_add_eq_sub, r.1, r.2]
  unfold facingY
  rw [q.1, q.2, sub_self, mul_zero]

/-- **The data paying one loss** on one word: a zero row at offset `v` for the placements `s₁`, `s₂`
and the date `a`, and equal negative solutions at the incoming distance `p`. The negative solutions
come from `negative_of_blocks` when `p < n`, and from `negative_of_turned_rows` when `n < p`. -/
def LossPaid (hX : IsConnectedSkew X) (hN : span X = N) (s₁ s₂ a p v : ℕ) : Prop :=
  ∃ (Q M : ℕ) (W₁ W₂ : WeakMask M) (o : Fin (M + 1)), o.val = v ∧
    ZeroRows hX N s₁ s₂ a W₁ W₂ o ∧ Q + 1 < s₁ ∧ Q + 1 < s₂ ∧ IsCut X (s₁ - Q - 2) ∧
    IsCut X (s₂ - Q - 2) ∧ 0 < p ∧ p ≤ Q + 1 ∧
    ∀ r, 1 ≤ r → r ≤ Q + 1 → solSeq hX hN (s₁ - p) (s₁ - r) = solSeq hX hN (s₂ - p) (s₂ - r)

theorem LossPaid.entry_eq {s₁ s₂ a p v : ℕ} (P : LossPaid hX hN s₁ s₂ a p v) :
    kernelEntry hX hN (s₁ + a + v) (s₁ - p) = kernelEntry hX hN (s₂ + a + v) (s₂ - p) := by
  obtain ⟨Q, M, W₁, W₂, o, rfl, Z, room₁, room₂, cut₁, cut₂, p0, pQ, negative⟩ := P
  exact Z.entry_behind room₁ room₂ cut₁ cut₂ p0 pQ negative

/-- **The prior transfer of `subsec:charge-derivative` with its losses paid.** At each loss
`e < l < i`, `l ≠ n + e`, with an offset off the `z`-grid, both words carry `LossPaid` at the
placements `A_j`, `b`, the date `R_j + n`, the distance `l - e` and the offset `i - l`. -/
theorem prior_period_of_zero_rows (h : Coequal F G N) (per : PeriodicBelow (facingY h) N b c e)
    (long : 3 * b ≤ N) (cb : c < b) (eb : e < b) {d z D a q : ℕ} {m : ℕ → ℕ}
    (lists : SlabLists b d c e (columnProfile (facingY h) b e)) (site : PostSite w c n J A R)
    (room : ∀ j ∈ J, n + e ≤ A j) (fits : ∀ j ∈ J, i ≤ A j)
    (placedG : ∀ j ∈ J, w (A j) ≠ 0 → Included (N := N) h.right (A j) b q (m j))
    (placedF : ∀ j ∈ J, w (A j) ≠ 0 → Included (N := N) h.left (A j) b q (m j))
    (block : n ≤ q + 2) (window : ∀ j ∈ J, R j + n ≤ m j + 1)
    (hec : e ≤ c) (hex : e < a) (ca : c = a + c % D)
    (below : c % D + n + i < D) (top : c + n + i < b) (fit : e + (c % D + n + i) < b)
    (dirs : ColumnDirections b c e D a (columnProfile (facingY h) b e) w)
    (ends : closingSum (columnProfile (facingY h) b e) w (c + n + i) (-(e : ZMod b)) = 0)
    (quiet : closingSum (columnProfile (facingY h) b e) w (c + n + i)
      ((c - e : ℕ) : ZMod b) = 0)
    (zD : z ∣ D) (Db : D ∣ b) (Db' : D < b) (zT : z ∣ c + n)
    (shift : (z : ZMod b) - (c + n : ℕ) ∈ Slab.H b D) (dz : d ∣ z) (ipos : 0 < i)
    (zero : ∀ j, 0 < j → j < i → w (c + n + j) = 0)
    (last : w (c + n + i) = 0 ∨ d ∣ i)
    (period : Preserves c e D (columnProfile (facingY h) b e) (D : ZMod b))
    (visible : ∀ l ∈ J, w (A l) ≠ 0 → (A l : ZMod b) ∈ Slab.H b D)
    (paid : ∀ l, e < l → l < i → l ≠ n + e →
      (i : ZMod b) - l ∉ Slab.H b z ∨ (l : ZMod b) - n - e ∉ Slab.H b z →
      ∀ j ∈ J, w (A j) ≠ 0 →
        LossPaid h.right h.span_right (A j) b (R j + n) (l - e) (i - l) ∧
          LossPaid h.left h.span_left (A j) b (R j + n) (l - e) (i - l))
    {x : ZMod b}
    (off : ¬((z : ℤ) ∣ (c : ℤ) - e + i ∧
      x - (((c : ℤ) - e : ℤ) : ZMod b) ∈ Slab.H b z)) :
    columnProfile (facingY h) b e i (x + z) = columnProfile (facingY h) b e i x := by
  refine prior_period_of_facing h per long cb eb lists site room placedG placedF block window hec
    hex ca below top fit dirs ends quiet zD Db Db' zT shift dz ipos zero last period visible
    (fun l el li edge tested => ?_) off
  refine visible_low_eq_zero h per hec cb eb long top site.row el li (fun j hj _ => ?_)
    (fun j hj wj => ?_) _
  · exact li.trans_le (fits j hj)
  · have q := paid l el li edge tested j hj wj
    exact ⟨q.1.entry_eq, q.2.entry_eq⟩

end SkewExistenceAyb.DescLoad
