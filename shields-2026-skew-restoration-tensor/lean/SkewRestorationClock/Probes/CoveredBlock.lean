/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CoveredBlock.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.StripSelf2
import SkewRestorationClock.Probes.BlockLocal

/-!
# The block of the mate on a whole large interval is the trial's entry (grid reduction)

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`): "On each whole large interval ... `P_H = M_{1/R} P_{T_K} M_R`" with `R` gridded,
and the trial's strip restrictions (`lem:strip`).

If the block of `P` on `[b, b + s]`, `b = a₀ p`, is `M_S B_T M_R` for the block `B_T` of a matrix `T` with
`StripRows` and `StripPeriodicFrom … p`, `S`, `R` gridded with `S R = 1`, and `T` has a cut at `b + s + 1`,
then for a nongrid `x` and a column `y ≥ p` inside the block
`P[b + x][b + y] = T[x][y]` (`mate_block_base`): the coarse convolution `Σ_{α+β=γ} S_α R_β = δ_{γ0}`
collapses the sum over the shifted trial entries.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries

variable {K : Type*} [Field K] {m : ℕ}

theorem ext_blk (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {b s : ℕ} (hb : b + (s + 1) ≤ m + 1)
    {x y : ℕ} (hx : x ≤ s) (hy : y ≤ s) : ext (blk X b b (s + 1)) x y = ext X (b + x) (b + y) := by
  have h1 : x < s + 1 ∧ y < s + 1 := ⟨by omega, by omega⟩
  simp [ext, blk, h1]

/-- The sum over `k ≤ x` against a gridded coefficient is the sum over the grid. -/
theorem sum_grid_left {p : ℕ} (hp : 0 < p) (x : ℕ) (c φ : ℕ → K)
    (hc : ∀ d, d ≤ x → ¬ p ∣ d → c d = 0) :
    ∑ k ∈ range (x + 1), c (x - k) * φ k = ∑ α ∈ range (x / p + 1), c (α * p) * φ (x - α * p) := by
  have h1 : ∑ k ∈ range (x + 1), c (x - k) * φ k = ∑ d ∈ range (x + 1), c d * φ (x - d) := by
    rw [← Finset.sum_range_reflect (fun d => c d * φ (x - d)) (x + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have : k ≤ x := by simpa [Nat.lt_succ_iff] using hk
    simp only [Nat.add_sub_cancel]
    rw [show x - (x - k) = k by omega]
  rw [h1]
  have hinj : Set.InjOn (fun α : ℕ => α * p) (range (x / p + 1) : Set ℕ) := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_right hp h
  rw [← Finset.sum_image (f := fun d => c d * φ (x - d)) (g := fun α : ℕ => α * p) hinj]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hd
    have : α ≤ x / p := by simpa [Nat.lt_succ_iff] using hα
    have := (Nat.le_div_iff_mul_le hp).1 this
    simp only [Finset.mem_range]; omega
  · intro d hd hnd
    have hdx : d ≤ x := by simpa [Nat.lt_succ_iff] using hd
    have hnd' : ¬ p ∣ d := fun h => by
      obtain ⟨α, rfl⟩ := h
      exact hnd (Finset.mem_image.2 ⟨α, by
        simp only [Finset.mem_range]
        have : α ≤ x / p := (Nat.le_div_iff_mul_le hp).2 (by rw [Nat.mul_comm]; exact hdx)
        omega, by ring⟩)
    rw [hc d hdx hnd', zero_mul]

/-- The sum over a bounded range against a gridded coefficient is the sum over the grid. -/
theorem sum_grid_right {p : ℕ} (hp : 0 < p) (N H : ℕ) (hHN : H < N) (ψ c : ℕ → K)
    (hc : ∀ h, h ≤ H → ¬ p ∣ h → c h = 0) (hψ : ∀ h, H < h → ψ h = 0) :
    ∑ h ∈ range N, ψ h * c h = ∑ β ∈ range (H / p + 1), ψ (β * p) * c (β * p) := by
  have hinj : Set.InjOn (fun β : ℕ => β * p) (range (H / p + 1) : Set ℕ) := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_right hp h
  rw [← Finset.sum_image (f := fun h => ψ h * c h) (g := fun β : ℕ => β * p) hinj]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hd
    have : β ≤ H / p := by simpa [Nat.lt_succ_iff] using hβ
    have := (Nat.le_div_iff_mul_le hp).1 this
    simp only [Finset.mem_range]; omega
  · intro h hh hnd
    by_cases hH : h ≤ H
    · have hnd' : ¬ p ∣ h := fun hd => by
        obtain ⟨β, rfl⟩ := hd
        exact hnd (Finset.mem_image.2 ⟨β, by
          simp only [Finset.mem_range]
          have : β ≤ H / p := (Nat.le_div_iff_mul_le hp).2 (by rw [Nat.mul_comm]; exact hH)
          omega, by ring⟩)
      rw [hc h hH hnd', mul_zero]
    · rw [hψ h (by omega), zero_mul]

/-- A convolution over the triangle. -/
theorem double_sum (f g G : ℕ → K) (n : ℕ) (hG : ∀ γ, n < γ → G γ = 0) :
    ∑ α ∈ range (n + 1), ∑ β ∈ range (n + 1), f α * g β * G (α + β) =
      ∑ γ ∈ range (n + 1), G γ * ∑ α ∈ range (γ + 1), f α * g (γ - α) := by
  have h1 : ∀ α ∈ range (n + 1), ∑ β ∈ range (n + 1), f α * g β * G (α + β) =
      ∑ γ ∈ Finset.Ico α (n + 1), f α * g (γ - α) * G γ := by
    intro α hα
    have hα' : α ≤ n := by simpa [Nat.lt_succ_iff] using hα
    have e : ∑ β ∈ range (n + 1), f α * g β * G (α + β) =
        ∑ γ ∈ Finset.Ico α (α + (n + 1)), f α * g (γ - α) * G γ := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Nat.add_sub_cancel_left]
    rw [e]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro γ hγ
      simp only [Finset.mem_Ico] at hγ ⊢
      omega
    · intro γ hγ hnot
      simp only [Finset.mem_Ico, not_and, not_lt] at hγ hnot
      rw [hG γ (by omega), mul_zero]
  rw [Finset.sum_congr rfl h1]
  have h2 := Finset.sum_Ico_Ico_comm 0 (n + 1) (fun α γ => f α * g (γ - α) * G γ)
  simp only [Finset.range_eq_Ico]
  rw [h2]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- The trial's entry on a shifted grid position is the entry at the base. -/
theorem trial_shift (T : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {p Mt a0 x y α β : ℕ}
    (H2 : StripPeriodicFrom T p Mt p) (hx : ¬ p ∣ x) (hy : p ≤ y)
    (hxb : a0 * p + x < Mt * p) (hγ : (α + β) * p ≤ x) :
    ext T (a0 * p + x - α * p) (a0 * p + y + β * p) = ext T (x - (α + β) * p) y := by
  obtain ⟨x', hx'⟩ : ∃ x', x = x' + (α + β) * p := ⟨x - (α + β) * p, by omega⟩
  subst hx'
  have hnd : ¬ p ∣ x' := fun h => hx (by
    have := Nat.dvd_add h (dvd_mul_left p (α + β))
    exact this)
  have e1 : a0 * p + (x' + (α + β) * p) - α * p = x' + (a0 + β) * p := by
    have h1 : (α + β) * p = α * p + β * p := by ring
    have h2 : (a0 + β) * p = a0 * p + β * p := by ring
    omega
  have e2 : a0 * p + y + β * p = y + (a0 + β) * p := by ring
  rw [e1, e2, Nat.add_sub_cancel]
  refine H2.shift x' y hnd hy (a0 + β) ?_
  have h2 : (a0 + β) * p = a0 * p + β * p := by ring
  have h1 : (α + β) * p = α * p + β * p := by ring
  omega

/-- Beyond the band the trial's entry vanishes. -/
theorem trial_shift_zero (T : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {p Mt a0 x y α β : ℕ}
    (hp : 0 < p) (H1 : StripRows T p Mt) (hx : ¬ p ∣ x) (hy : p ≤ y)
    (hxb : a0 * p + x < Mt * p) (hα : α * p ≤ x) (hγ : x < (α + β) * p) :
    ext T (a0 * p + x - α * p) (a0 * p + y + β * p) = 0 := by
  obtain ⟨q, e, hqe, hep, hxq⟩ : ∃ q e, x = q * p + e ∧ e < p ∧ q = x / p :=
    ⟨x / p, x % p, by rw [Nat.mul_comm]; exact (Nat.div_add_mod x p).symm, Nat.mod_lt _ hp, rfl⟩
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exact absurd (by rw [hqe, h, Nat.add_zero]; exact dvd_mul_left p q) hx
    · exact h
  have hαq : α ≤ q := by
    by_contra hc
    have : (q + 1) * p ≤ α * p := Nat.mul_le_mul_right p (by omega)
    have h3 : (q + 1) * p = q * p + p := by ring
    omega
  have hqαβ : q < α + β := by
    by_contra hc
    have : (α + β) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
    omega
  obtain ⟨q', hq'⟩ : ∃ q', q = q' + α := ⟨q - α, by omega⟩
  have hrow : a0 * p + x - α * p = (a0 + q') * p + e := by
    have h1 : (q' + α) * p = q' * p + α * p := by ring
    have h2 : (a0 + q') * p = a0 * p + q' * p := by ring
    rw [hqe, hq']
    omega
  rw [hrow]
  refine H1.band_zero hp he0 hep ?_ ?_
  · have h1 : (q' + α) * p = q' * p + α * p := by ring
    have h3 : (a0 + q') * p = a0 * p + q' * p := by ring
    by_contra hc
    have : Mt * p ≤ (a0 + q') * p := Nat.mul_le_mul_right p (by omega)
    rw [hqe, hq'] at hxb
    omega
  · have hβ : q' + 1 ≤ β := by omega
    have h2 : (a0 + q' + 1) * p = a0 * p + q' * p + p := by ring
    have h5 : (q' + 1) * p ≤ β * p := Nat.mul_le_mul_right p hβ
    have h6 : (q' + 1) * p = q' * p + p := by ring
    have h7 : (β + a0 * 0) * p = β * p := by ring
    omega

theorem sum_range_eq_of_vanish (f : ℕ → K) (B n : ℕ) (hB : ∀ β, B < β → f β = 0)
    (hn : ∀ β, n < β → f β = 0) : ∑ β ∈ range (B + 1), f β = ∑ β ∈ range (n + 1), f β := by
  have h1 : ∑ β ∈ range (B + 1), f β = ∑ β ∈ range (B + n + 1), f β := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun β _ hb => ?_
    exact hB β (by simpa using hb)
  have h2 : ∑ β ∈ range (n + 1), f β = ∑ β ∈ range (B + n + 1), f β := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun β _ hb => ?_
    exact hn β (by simpa using hb)
  rw [h1, h2]

/-- **The block of the mate is the trial's entry**: `P[b + x][b + y] = T[x][y]` for `b = a₀ p`, `x`
nongrid, `y ≥ p`, inside the block. -/
theorem mate_block_base (P T : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {S R : K⟦X⟧}
    {p a0 s x y Mt : ℕ} (hp : 0 < p) (hbs : a0 * p + (s + 1) ≤ m + 1)
    (hproj : blk P (a0 * p) (a0 * p) (s + 1) =
      mulMat s S * blk T (a0 * p) (a0 * p) (s + 1) * mulMat s R)
    (hcutT : ∀ k l, k < a0 * p + s + 1 → a0 * p + s + 1 ≤ l → ext T k l = 0)
    (H1 : StripRows T p Mt) (H2 : StripPeriodicFrom T p Mt p) (hTM : a0 * p + s < Mt * p)
    (hSg : ∀ d, d ≤ x → ¬ p ∣ d → coeff d S = 0) (hRg : ∀ h, h ≤ s - y → ¬ p ∣ h → coeff h R = 0)
    (hSR : ∀ γ, γ ≤ x / p →
      ∑ α ∈ range (γ + 1), coeff (α * p) S * coeff ((γ - α) * p) R = if γ = 0 then 1 else 0)
    (hx : ¬ p ∣ x) (hxs : x ≤ s) (hy : p ≤ y) (hys : y ≤ s) :
    ext P (a0 * p + x) (a0 * p + y) = ext T x y := by
  set b := a0 * p with hb
  have hall : ∀ k l, k ≤ s → ext (blk T b b (s + 1)) k l = ext T (b + k) (b + l) := by
    intro k l hk
    by_cases hl : l ≤ s
    · exact ext_blk T hbs hk hl
    · rw [ext_of_ge_right _ (by omega : s + 1 ≤ l), hcutT (b + k) (b + l) (by omega) (by omega)]
  have hin : ∀ h, ext (mulMat s S * blk T b b (s + 1)) x (y + h) =
      ∑ α ∈ range (x / p + 1), coeff (α * p) S * ext T (b + (x - α * p)) (b + (y + h)) := by
    intro h
    rw [ext_mulMat_mul_eq S _ hxs,
      Finset.sum_congr rfl (fun k hk => by
        rw [hall k (y + h) (by have : k ≤ x := by simpa [Nat.lt_succ_iff] using hk
                               omega)]),
      sum_grid_left hp x (fun d => coeff d S) (fun k => ext T (b + k) (b + (y + h))) hSg]
  rw [← ext_blk P hbs hxs hys, hproj, ext_mul_mulMat_eq]
  simp only [hin]
  rw [sum_grid_right hp (s + 1) (s - y) (by omega) _ (fun h => coeff h R) hRg ?_]
  swap
  · intro h hh
    refine Finset.sum_eq_zero fun α hα => ?_
    have hα' : α ≤ x / p := by simpa [Nat.lt_succ_iff] using hα
    have : α * p ≤ x := (Nat.le_div_iff_mul_le hp).1 hα'
    rw [hcutT (b + (x - α * p)) (b + (y + h)) (by omega) (by omega), mul_zero]
  -- the sum over the grid
  set n := x / p with hn
  have hrew : ∀ β α, α ∈ range (n + 1) →
      coeff (α * p) S * ext T (b + (x - α * p)) (b + (y + β * p)) =
        coeff (α * p) S * ext T (b + x - α * p) (b + y + β * p) := by
    intro β α hα
    have hα' : α ≤ n := by simpa [Nat.lt_succ_iff] using hα
    have : α * p ≤ x := (Nat.le_div_iff_mul_le hp).1 hα'
    rw [show b + (x - α * p) = b + x - α * p by omega, show b + (y + β * p) = b + y + β * p by omega]
  -- term vanishes beyond the grid
  have hvan : ∀ α, α ≤ n → ∀ β, n < α + β → ext T (b + x - α * p) (b + y + β * p) = 0 := by
    intro α hα β hβ
    have h1 : α * p ≤ x := (Nat.le_div_iff_mul_le hp).1 hα
    have h2 : x < (α + β) * p := by
      have : x < (n + 1) * p := by
        have := Nat.div_add_mod x p
        have := Nat.mod_lt x hp
        rw [hn, Nat.add_mul, one_mul]; nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right p (by omega))
    exact trial_shift_zero T hp H1 hx hy (by omega) h1 h2
  set B := (s - y) / p with hB
  have hcolB : ∀ β, B < β → b + s + 1 ≤ b + y + β * p := by
    intro β hβ
    have h1 : (B + 1) * p ≤ β * p := Nat.mul_le_mul_right p hβ
    have h2 := Nat.div_add_mod (s - y) p
    have h3 := Nat.mod_lt (s - y) hp
    have h4 : (B + 1) * p = B * p + p := by ring
    rw [hB] at h4 h1
    have h5 : p * ((s - y) / p) = (s - y) / p * p := Nat.mul_comm _ _
    omega
  let t : ℕ → ℕ → K := fun α β =>
    coeff (α * p) S * coeff (β * p) R * ext T (b + x - α * p) (b + y + β * p)
  have e1 : ∑ β ∈ range (B + 1), (∑ α ∈ range (n + 1),
        coeff (α * p) S * ext T (b + (x - α * p)) (b + (y + β * p))) * coeff (β * p) R =
      ∑ α ∈ range (n + 1), ∑ β ∈ range (B + 1), t α β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hrew β α hα]
    simp only [t]; ring
  rw [e1]
  have e2 : ∀ α ∈ range (n + 1), ∑ β ∈ range (B + 1), t α β = ∑ β ∈ range (n + 1), t α β := by
    intro α hα
    have hα' : α ≤ n := by simpa [Nat.lt_succ_iff] using hα
    have hαx : α * p ≤ x := (Nat.le_div_iff_mul_le hp).1 hα'
    refine sum_range_eq_of_vanish _ B n (fun β hβ => ?_) (fun β hβ => ?_)
    · simp only [t]
      rw [hcutT (b + x - α * p) (b + y + β * p) (by omega) (hcolB β hβ), mul_zero]
    · simp only [t]
      rw [hvan α hα' β (by omega), mul_zero]
  rw [Finset.sum_congr rfl e2]
  let G : ℕ → K := fun γ => if γ ≤ n then ext T (x - γ * p) y else 0
  have e3 : ∀ α ∈ range (n + 1), ∑ β ∈ range (n + 1), t α β =
      ∑ β ∈ range (n + 1), coeff (α * p) S * coeff (β * p) R * G (α + β) := by
    intro α hα
    have hα' : α ≤ n := by simpa [Nat.lt_succ_iff] using hα
    refine Finset.sum_congr rfl fun β hβ => ?_
    simp only [t, G]
    by_cases hγ : α + β ≤ n
    · rw [if_pos hγ, trial_shift T H2 hx hy (by omega)
        ((Nat.le_div_iff_mul_le hp).1 hγ)]
    · rw [if_neg hγ, hvan α hα' β (by omega), mul_zero]
  rw [Finset.sum_congr rfl e3]
  rw [double_sum (fun α => coeff (α * p) S) (fun β => coeff (β * p) R) G n
    (fun γ hγ => by simp only [G]; rw [if_neg (by omega)])]
  rw [Finset.sum_eq_single 0]
  · simp only [G]
    rw [if_pos (Nat.zero_le _), hSR 0 (Nat.zero_le _), if_pos rfl]
    simp
  · intro γ hγ hne
    have hγn : γ ≤ n := by simpa [Nat.lt_succ_iff] using hγ
    rw [hSR γ hγn, if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

end SkewRestorationClock.Operators
