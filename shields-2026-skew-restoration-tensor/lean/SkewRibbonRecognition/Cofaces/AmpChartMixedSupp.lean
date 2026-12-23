-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpChartMixedSupp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpChartMixedSupp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpChartMixedSupp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpChartMixed
import SkewRibbonRecognition.Cofaces.MixedBaselineZ
import SkewRibbonRecognition.Cofaces.MixedBaselineSolution
import SkewRibbonRecognition.Cofaces.MixedBaselineCounts
import SkewRibbonRecognition.Cofaces.MixedZCoframes

/-!
# The support of the mixed dense denominator

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: every position of the
dense denominator `G_full = G' - R₁ z^{r+s} - R₂ z^{2r+s} + ∑ α_{G_j} z^{r+j}` of the amplified chart
at horizon `2` of a case-(d) finer is the position `t` or a column of the baseline `B_s`:

* the low positions `Y_J ∩ [0, v] \ {t}` are `s` or columns of `C₊`;
* the outside positions `Y_J ∩ (v, N_J)` are private columns, or `r` (when `t ≥ 1`) or `r + x`
  with `x ∈ C₊`, by `Y_J(r + x) = [x ≠ s, t] Y_J(x)`;
* the waves at `r + o` are the shifts of these;
* the returned positions are `r + s` and `2r + s`.

* `ampGcm`: the mixed denominator at an assignment.
* `mem_mixCols_lowG`, `mem_mixCols_outside`, `mem_mixCols_wave`, `ampGcm_supp`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

section Supp

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

theorem mem_mixCols_lowG {k : ℤ} (hk0 : 0 ≤ k) (hkv : k ≤ μ.width) (hk : k ∈ betaY μ.E)
    (hkt : k ≠ t) : k ∈ mixCols μ s t := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  have hY := ((mem_betaY_iff_Yw hE k).mp hk).2.2
  rw [mem_mixCols hl hc hph]
  by_cases hks : k = s
  · right; right; right; left; exact hks
  · right; right; right; right
    exact mem_mixCp.mpr ⟨⟨hk0, hkv⟩, hY, hks, hkt⟩

theorem mem_mixCols_outside {x : ℤ} (hx : x ∈ betaY μ.E) (hv : (μ.width : ℤ) < x)
    (hN : x < (span μ.E : ℤ)) : x ∈ mixCols μ s t ∧ x + μ.period ∈ mixCols μ s t := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hE := hl.1.1
  have hY := ((mem_betaY_iff_Yw hE x).mp hx).2.2
  have hh := fun y (h0 : 0 ≤ y) (h1 : y ≤ (μ.width : ℤ)) => mixed_Yw_high hl hc hph h0 h1
  rw [mem_mixCols hl hc hph, mem_mixCols hl hc hph]
  rcases lt_trichotomy x μ.period with hxr | hxr | hxr
  · have hcm : x ∈ ordCm μ := by
      unfold ordCm; rw [Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨hv, hxr⟩, hY⟩
    exact ⟨Or.inr (Or.inr (Or.inl hcm)), Or.inr (Or.inl (Or.inl (by rwa [add_sub_cancel_right])))⟩
  · subst hxr
    have h0 := hh 0 le_rfl (by omega)
    rw [add_zero, Yw_zero] at h0
    have ht1 : t ≠ 0 := by
      intro h; rw [if_pos (Or.inr h.symm)] at h0; omega
    have h0m : (0 : ℤ) ∈ mixCp μ s t :=
      mem_mixCp.mpr ⟨⟨le_rfl, by omega⟩, Yw_zero _, by omega, fun h => ht1 h.symm⟩
    exact ⟨Or.inr (Or.inl (Or.inr (Or.inr (by rwa [sub_self])))),
      Or.inl (Or.inr (by rwa [show μ.period + μ.period - 2 * μ.period = 0 by ring]))⟩
  · have e := hh (x - μ.period) (by omega) (by omega)
    rw [show μ.period + (x - μ.period) = x by ring, hY] at e
    have hx' : ¬ (x - μ.period = s ∨ x - μ.period = t) := by
      intro h; rw [if_pos h] at e; omega
    rw [if_neg hx'] at e
    have hm : x - μ.period ∈ mixCp μ s t :=
      mem_mixCp.mpr ⟨⟨by omega, by omega⟩, e.symm, by tauto, by tauto⟩
    exact ⟨Or.inr (Or.inl (Or.inr (Or.inr hm))),
      Or.inl (Or.inr (by rwa [show x + μ.period - 2 * μ.period = x - μ.period by ring]))⟩

theorem mem_mixCols_returned : μ.period + s ∈ mixCols μ s t ∧ 2 * μ.period + s ∈ mixCols μ s t := by
  rw [mem_mixCols hl hc hph, mem_mixCols hl hc hph]
  exact ⟨Or.inr (Or.inl (Or.inr (Or.inl (by ring)))), Or.inl (Or.inl (by ring))⟩


end Supp

section Poly

variable {A : Type*} [CommRing A] (μ : MarkedInner)

/-- The mixed denominator at an assignment `c` of the coordinates, horizon `M`. -/
noncomputable def ampGcm (M : ℕ) (c : AmpCoords μ M → A) (s t : ℕ) : A[X] :=
  ampGc μ M c s t - returnedShift M μ.period.toNat s (fun m => c (.inr (.inr (.inr m))))

/-- The mixed numerator at an assignment `c`, horizon `M`. -/
noncomputable def ampPcm (M : ℕ) (c : AmpCoords μ M → A) (s : ℕ) : A[X] :=
  ampPc μ M c s - returnedShift M μ.period.toNat s (fun m => c (.inr (.inr (.inr m))))

variable {μ} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℕ} (hph : μ.HasPhases (s : ℤ) (t : ℤ))
include hl hc hph

/-- **Every position of the mixed dense denominator at horizon `2` is `t` or a baseline column.** -/
theorem ampGcm_supp (c : AmpCoords μ 2 → A) (y : ℕ) (hy : (ampGcm μ 2 c s t).coeff y ≠ 0) :
    (y : ℤ) = t ∨ (y : ℤ) ∈ mixCols μ s t := by
  by_contra hno
  push_neg at hno
  obtain ⟨hyt, hym⟩ := hno
  apply hy
  obtain ⟨hr, hsp⟩ := period_span hl
  obtain ⟨hret1, hret2⟩ := mem_mixCols_returned hl hc hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  unfold ampGcm ampGc returnedShift
  simp only [coeff_sub, coeff_add, finset_sum_coeff, coeff_C_mul_X_pow, coeff_X_pow]
  have h1 : (if y = t then (1 : A) else 0) = 0 := if_neg (by omega)
  have h2 : ∑ k ∈ ampLowG μ t, (if y = k then c (.inr (.inr (.inl (.inr k)))) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    unfold ampLowG at hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [if_neg]
    intro h; subst h
    exact hym (mem_mixCols_lowG hl hc hph (by omega) (by omega) hk.2.2 (by
      intro h; apply hk.2.1; omega))
  have h3 : ∑ g : OutsideG μ.E μ.width, (if y = g.val.toNat then c (.inl (.inr g)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [if_neg]
    intro h
    have hg := (Finset.mem_filter.mp g.2)
    have hgp := availableCols_pos' μ g.1 g.2
    exact hym (by
      have := (mem_mixCols_outside hl hc hph hg.2 (Finset.mem_Ioo.mp hg.1).1 (Finset.mem_Ioo.mp hg.1).2).1
      rw [h, Int.toNat_of_nonneg (by omega)]; exact this)
  have h4 : ∑ a : Fin 2, ∑ o : OutsideG μ.E μ.width, (if 1 ≤ a.val then
      C (c (.inr (.inl (a, Sum.inr o)))) * X ^ ((2 - a.val) * μ.period.toNat + o.val.toNat)
      else 0).coeff y = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun o _ => ?_
    by_cases ha : 1 ≤ a.val
    · rw [if_pos ha, coeff_C_mul_X_pow, if_neg]
      intro h
      have hg := (Finset.mem_filter.mp o.2)
      have hgp := availableCols_pos' μ o.1 o.2
      have ha1 : a.val = 1 := by have := a.2; omega
      exact hym (by
        have := (mem_mixCols_outside hl hc hph hg.2 (Finset.mem_Ioo.mp hg.1).1
          (Finset.mem_Ioo.mp hg.1).2).2
        rw [h, ha1]
        push_cast
        rw [hrz, Int.toNat_of_nonneg (by omega)]
        simpa [add_comm] using this)
    · rw [if_neg ha, coeff_zero]
  have h5 : ∑ j ∈ Finset.Icc 1 2, (if y = s + j * μ.period.toNat then
      c (.inr (.inr (.inr j))) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [if_neg]
    intro h
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · exact hym (by rw [h]; push_cast; rw [hrz]; simpa [add_comm] using hret1)
    · exact hym (by rw [h]; push_cast; rw [hrz]; simpa [add_comm, mul_comm] using hret2)
  rw [h1, h2, h3, h4, h5]
  simp

/-- **The mixed dense numerator vanishes at every row of `Z`.** -/
theorem ampPcm_rows_zero (c : AmpCoords μ 2 → A) (y : ℕ)
    (hy : (y : ℤ) ∈ betaX (twoCopy μ)) : (ampPcm μ 2 c s).coeff y = 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  have hh := fun x (h0 : 0 ≤ x) (h1 : x ≤ (μ.width : ℤ)) => mixed_Xw_high hl hc hph h0 h1
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hX : ∀ x : ℤ, 1 ≤ x → x ≤ μ.period + μ.width → Xw μ.E x = 1 → x ∈ betaX μ.E := fun x h1 h2 h3 =>
    (mem_betaX_iff_Xw hE x).mpr ⟨h1, by omega, h3⟩
  rw [mem_betaX_twoCopy_d hl hc hph] at hy
  simp only [ordBp, ordBm, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo] at hy
  have hxm : ∀ p ∈ availableRows μ.E μ.width, (μ.width : ℤ) < p ∧ p < μ.period + μ.width ∧
      p ∉ betaX μ.E := fun p hp => by
    have := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_Ioo.mp this.1).1, by have := (Finset.mem_Ioo.mp this.1).2; omega, this.2⟩
  unfold ampPcm ampPc returnedShift
  simp only [coeff_sub, coeff_add, finset_sum_coeff, coeff_C_mul_X_pow]
  have h2 : ∑ k ∈ ampLowP μ, (if y = k then c (.inr (.inr (.inl (.inl k)))) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    unfold ampLowP at hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [if_neg]
    intro h; subst h
    rcases hy with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact hk.2 (hX _ h1 (by omega) h3)
    · omega
    · omega
    · omega
    · omega
  have h3 : ∑ p : OutsideP μ.E μ.width, (if y = p.val.toNat then c (.inl (.inl p)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    obtain ⟨hp1, hp2, hp3⟩ := hxm p.1 p.2
    have hpp := availableRows_pos' μ p.1 p.2
    rw [if_neg]
    intro h
    have hyp : (y : ℤ) = p.1 := by rw [h]; exact Int.toNat_of_nonneg (by omega)
    rcases hy with ⟨⟨h1, h2⟩, h4⟩ | ⟨⟨h1, h2⟩, h4⟩ | ⟨⟨h1, h2⟩, h4⟩ | ⟨⟨h1, h2⟩, h4⟩ | ⟨⟨h1, h2⟩, h4⟩
    · omega
    · exact hp3 (by rw [← hyp]; exact hX _ (by omega) (by omega) h4)
    · have := hh (y - μ.period) (by omega) (by omega)
      rw [show μ.period + (y - μ.period) = y by ring, h4] at this
      exact hp3 (by rw [← hyp]; exact hX _ (by omega) (by omega) this)
    · omega
    · omega
  have h4 : ∑ a : Fin 2, ∑ o : OutsideP μ.E μ.width, (if 1 ≤ a.val then
      C (c (.inr (.inl (a, Sum.inl o)))) * X ^ ((2 - a.val) * μ.period.toNat + o.val.toNat)
      else 0).coeff y = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun o _ => ?_
    by_cases ha : 1 ≤ a.val
    · rw [if_pos ha, coeff_C_mul_X_pow, if_neg]
      intro h
      obtain ⟨hp1, hp2, hp3⟩ := hxm o.1 o.2
      have hpp := availableRows_pos' μ o.1 o.2
      have ha1 : a.val = 1 := by have := a.2; omega
      have hyo : (y : ℤ) = μ.period + o.1 := by
        rw [h, ha1]; push_cast; rw [hrz, Int.toNat_of_nonneg (by omega)]
        norm_num
      rcases hy with ⟨⟨h1, h2⟩, h4⟩ | ⟨⟨h1, h2⟩, h4⟩ | ⟨⟨h1, h2⟩, h4⟩ | ⟨⟨h1, h2⟩, h4⟩ | ⟨⟨h1, h2⟩, h4⟩
      · omega
      · omega
      · exact hp3 (hX _ (by omega) (by omega) (by
          have : o.1 = y - μ.period := by omega
          rw [this]; exact h4))
      · exact hp3 (hX _ (by omega) (by omega) (by
          have : o.1 = y - μ.period := by omega
          rw [this]; exact h4))
      · have := hh (y - 2 * μ.period) (by omega) (by omega)
        rw [show μ.period + (y - 2 * μ.period) = y - μ.period by ring, h4] at this
        exact hp3 (hX _ (by omega) (by omega) (by
          have e : o.1 = y - μ.period := by omega
          rw [e]; exact this))
    · rw [if_neg ha, coeff_zero]
  rw [h2, h3, h4]
  simp

/-- The coefficient of the mixed dense denominator at `t` is `1`. -/
theorem ampGcm_coeff_t (c : AmpCoords μ 2 → A) : (ampGcm μ 2 c s t).coeff t = 1 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  unfold ampGcm ampGc returnedShift
  simp only [coeff_sub, coeff_add, finset_sum_coeff, coeff_C_mul_X_pow, coeff_X_pow]
  have h2 : ∑ k ∈ ampLowG μ t, (if t = k then c (.inr (.inr (.inl (.inr k)))) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    unfold ampLowG at hk
    rw [Finset.mem_filter] at hk
    rw [if_neg (fun h => hk.2.1 h.symm)]
  have h3 : ∑ g : OutsideG μ.E μ.width, (if t = g.val.toNat then c (.inl (.inr g)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun g _ => ?_
    have hg := (Finset.mem_filter.mp g.2)
    have := (Finset.mem_Ioo.mp hg.1).1
    rw [if_neg]
    omega
  have h4 : ∑ a : Fin 2, ∑ o : OutsideG μ.E μ.width, (if 1 ≤ a.val then
      C (c (.inr (.inl (a, Sum.inr o)))) * X ^ ((2 - a.val) * μ.period.toNat + o.val.toNat)
      else 0).coeff t = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun o _ => ?_
    by_cases ha : 1 ≤ a.val
    · rw [if_pos ha, coeff_C_mul_X_pow, if_neg]
      have ha1 : a.val = 1 := by have := a.2; omega
      have hg := (Finset.mem_filter.mp o.2)
      have := (Finset.mem_Ioo.mp hg.1).1
      intro h
      have h' : ((t : ℕ) : ℤ) = (((2 - a.val) * μ.period.toNat + o.val.toNat : ℕ) : ℤ) := by
        exact_mod_cast h
      rw [ha1] at h'
      push_cast at h'
      rw [hrz, Int.toNat_of_nonneg (by omega)] at h'
      omega
    · rw [if_neg ha, coeff_zero]
  have h5 : ∑ j ∈ Finset.Icc 1 2, (if t = s + j * μ.period.toNat then
      c (.inr (.inr (.inr j))) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [if_neg]
    intro h
    have h' : ((t : ℕ) : ℤ) = ((s + j * μ.period.toNat : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h'
    rw [hrz] at h'
    nlinarith
  rw [h2, h3, h4, h5]
  simp

theorem mixCols_nonneg {x : ℤ} (hx : x ∈ mixCols μ (s : ℤ) (t : ℤ)) : 0 ≤ x := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hb1 := mixCs_bounds hl hc hph
  have hb2 := ordCm_bounds (ω := μ)
  unfold mixCols at hx
  simp only [Finset.mem_union, Finset.mem_image] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy | hy, rfl⟩ | hy | hy
  · have := hb1 y hy; omega
  · have := hb2 y hy; have := (hb2 y hy).2; omega
  · have := hb1 y hy; omega
  · have := hb2 x hy; have := hb2 x hy; omega
  · have := hb1 x hy; omega

theorem mixRows_nonneg {x : ℤ} (hx : x ∈ mixRows μ) : 0 ≤ x := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hb1 := ordBp_bounds (ω := μ)
  have hb2 := ordBm_bounds (ω := μ)
  unfold mixRows at hx
  simp only [Finset.mem_union, Finset.mem_image] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy | hy, rfl⟩ | hy | hy
  · have := hb1 y hy; omega
  · have := hb2 y hy; omega
  · have := hb1 y hy; omega
  · have := hb2 x hy; omega
  · have := hb1 x hy; omega

set_option maxHeartbeats 1600000 in
-- the baseline matrix of `Z` and its dense chart are elaborated together
/-- **The baseline solve recovers the denominator of the mixed dense chart of `Z`.** -/
theorem Z_solution_d {K : Type*} [Field K] (c : AmpCoords μ 2 → K)
    (hG0 : (ampGcm μ 2 c s t).coeff 0 ≠ 0) {m : ℕ} (hX : (mixRows μ).card = m)
    (hY : (mixCols μ (s : ℤ) (t : ℤ)).card = m)
    (hB : IsUnit (jtLab (Endpoints.denseAlphabet (ampPcm μ 2 c s) (ampGcm μ 2 c s t))
      (decEnum (mixRows μ) hX) (decEnum (mixCols μ (s : ℤ) (t : ℤ)) hY)).det) :
    (fun j => (ampGcm μ 2 c s t).coeff (decEnum (mixCols μ (s : ℤ) (t : ℤ)) hY j).toNat) =
      -((jtLab (Endpoints.denseAlphabet (ampPcm μ 2 c s) (ampGcm μ 2 c s t))
          (decEnum (mixRows μ) hX) (decEnum (mixCols μ (s : ℤ) (t : ℤ)) hY))⁻¹ *ᵥ
        fun i => Endpoints.denseAlphabet (ampPcm μ 2 c s) (ampGcm μ 2 c s t)
          (decEnum (mixRows μ) hX i - t)) := by
  have htm := t_notMem_mixCols hl hc hph
  have hGt := ampGcm_coeff_t hl hc hph c
  set P := ampPcm μ 2 c s with hP
  set G := ampGcm μ 2 c s t with hG
  have h1 : Function.Injective (decEnum (mixCols μ (s : ℤ) (t : ℤ)) hY) :=
    (decEnum_strictAnti _ _).injective
  have h2 : ∀ j, decEnum (mixCols μ (s : ℤ) (t : ℤ)) hY j ≠ (t : ℤ) := fun j h => by
    have := decEnum_mem (mixCols μ (s : ℤ) (t : ℤ)) hY j
    rw [h] at this
    exact htm this
  have h3 : ∀ j, 0 ≤ decEnum (mixCols μ (s : ℤ) (t : ℤ)) hY j := fun j =>
    mixCols_nonneg hl hc hph (decEnum_mem _ _ j)
  have h4 : ∀ i, 0 ≤ decEnum (mixRows μ) hX i := fun i =>
    mixRows_nonneg hl hc hph (decEnum_mem _ _ i)
  have h5 : G.coeff ((t : ℤ).toNat) = 1 := by rw [Int.toNat_natCast]; exact hGt
  have h6 : ∀ y : ℕ, G.coeff y ≠ 0 → (y : ℤ) = t ∨ ∃ j, decEnum (mixCols μ (s : ℤ) (t : ℤ)) hY j = y := by
    intro y hy
    rcases ampGcm_supp hl hc hph c y hy with h | h
    · exact Or.inl h
    · obtain ⟨j, hj⟩ := exists_decEnum _ hY h
      exact Or.inr ⟨j, hj⟩
  have h7 : ∀ i, P.coeff (decEnum (mixRows μ) hX i).toNat = 0 := by
    intro i
    apply ampPcm_rows_zero hl hc hph c
    rw [betaX_twoCopy_d_eq hl hc hph, Int.toNat_of_nonneg (h4 i)]
    exact decEnum_mem _ _ i
  exact solution_of_dense_chart P G hG0 _ _ (t : ℤ) h1 h2 h3 (by positivity) h4 h5 h6 h7 hB

end Poly

end SkewRibbonRecognition
