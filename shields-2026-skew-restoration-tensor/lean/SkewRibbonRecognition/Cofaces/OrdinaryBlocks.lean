-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryBlocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryBlocks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryBlocks.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedBlocks
import SkewRibbonRecognition.Comparison.OrdinaryFlags
import SkewRibbonRecognition.Comparison.ActualFlags

/-!
# The ordinary blocks of the actual source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-flags`, `ph:source-chart`): for an ordinary
finer `J` of case (a) with period `r`, width `v` and phases `(s, t)`, the rows of the actual
source `E = V ∘_μ J` are the coarse rows `x r + s` (`x ∈ X_V`) and the fixed rows `q r + b`, `b` a
row of `J` in `(0, r)`, `0 ≤ q ≤ M`, `b ≤ v` at `q = M`; its columns are the coarse columns
`y r + t` (`y ∈ Y_V`) and the fixed columns `q r + c`, `c ≠ t` a column of `J` in `[0, r)`,
`c ≤ v` at `q = M`.

* `ordinary_end_steps`: `a(r) - a(v) = [s < v] + [0 < t]` for `a = Y_J - X_J`, from the heights
  `1` at `v`, `r - 1`, `r + v - 1` and the period of the two words off the slots.
* `ordinary_ends`: hence `r ∉ X_J`, `r ∈ Y_J` when `t > 0`, `v ∈ X_J` when `s < v`, `v ∉ Y_J`.
* `ordinary_rows_iff`, `ordinary_cols_iff`: the rows and columns of the source.
* `empty_rows_iff`, `empty_cols_iff`: the same at an empty finer (`ph:empty-chart`), with phases
  `s = t = 0` and no partial end block; `caseA_rows_iff`, `caseA_cols_iff` take either.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section Finer

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)
include hl hc hph hW

theorem ordinary_phases : 1 ≤ s ∧ s ≤ μ.width ∧ 0 ≤ t ∧ t < μ.width := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hph
  unfold MarkedInner.widthZ at h2 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The slot values of the ordinary finer: `X_J(s) = 0`, `Y_J(t) = 1`, `X_J(r + s) = 1`,
`Y_J(r + t) = 0`. -/
theorem ordinary_slots :
    Xw μ.E s = 0 ∧ Yw μ.E t = 1 ∧ Xw μ.E (μ.period + s) = 1 ∧ Yw μ.E (μ.period + t) = 0 := by
  have hph' : μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  have h0 := port_zero hl hph'
  have h1 := port_one hl hph'
  rw [hc] at h0 h1
  simp only [portDecode, Prod.mk.injEq, zero_mul, zero_add, one_mul] at h0 h1
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

/-- The closed words of the finer repeat with the period off the slots, on `0 < x < v`. -/
theorem ordinary_period {x : ℤ} (h1 : 1 ≤ x) (h2 : x ≤ μ.width - 1) :
    (x ≠ s → Xw μ.E x = Xw μ.E (μ.period + x)) ∧
      (x ≠ t → Yw μ.E x = Yw μ.E (μ.period + x)) := by
  have hph' : μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hxr : x % μ.period = x := Int.emod_eq_of_lt (by omega) (by omega)
  have h := finer_period hl hph' (x := x) h1 (by omega)
  rw [hc, hxr] at h
  refine ⟨fun hxs => ?_, fun hxt => ?_⟩
  · rw [Xw_of_mem h1 (by omega), Xw_of_mem (by omega) (by omega), add_comm]
    exact h.1 (by simpa [holesB] using hxs)
  · rw [Yw_of_mem h1 (by omega), Yw_of_mem (by omega) (by omega), add_comm]
    exact h.2 (by simpa [holesA] using hxt)

/-- The upper-window identity `a(r) - a(v) = [s < v] + [0 < t]` for `a = Y_J - X_J`. -/
theorem ordinary_end_steps :
    (Yw μ.E μ.period - Xw μ.E μ.period) - (Yw μ.E μ.width - Xw μ.E μ.width)
      = (if s < μ.width then 1 else 0) + (if 0 < t then 1 else 0) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, hY1, hX2, hY2⟩ := ordinary_slots hl hc hph hW
  obtain ⟨hv1, hr1, htop⟩ := mixed_heights hl
  set v : ℤ := (μ.width : ℤ)
  set r := μ.period
  have e1 := hwd_sub μ.E (k₁ := 0) (k₂ := v) le_rfl (by omega)
  rw [hv1, hwd_zero, zero_add, sub_self] at e1
  have e2 := hwd_sub μ.E (k₁ := r - 1) (k₂ := r + v - 1) (by omega) (by omega)
  rw [htop, hr1, sub_self, show r - 1 + 1 = r by ring] at e2
  have hI1 : Finset.Icc (1 : ℤ) v = insert v (Finset.Icc 1 (v - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hI2 : Finset.Icc r (r + v - 1) =
      insert r ((Finset.Icc (1 : ℤ) (v - 1)).map (addLeftEmbedding r)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, addLeftEmbedding_apply]
    constructor
    · intro hx
      by_cases hxr : x = r
      · exact Or.inl hxr
      · exact Or.inr ⟨x - r, ⟨by omega, by omega⟩, by ring⟩
    · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
  rw [hI1, Finset.sum_insert (by simp)] at e1
  rw [hI2, Finset.sum_insert (by simp), Finset.sum_map] at e2
  simp only [addLeftEmbedding_apply] at e2
  have hdiff : ∑ x ∈ Finset.Icc (1 : ℤ) (v - 1), (Yw μ.E x - Xw μ.E x)
      - ∑ x ∈ Finset.Icc (1 : ℤ) (v - 1), (Yw μ.E (r + x) - Xw μ.E (r + x))
      = ∑ x ∈ Finset.Icc (1 : ℤ) (v - 1),
          ((if x = s then 1 else 0) + (if x = t then 1 else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_Icc] at hx
    obtain ⟨hXp, hYp⟩ := ordinary_period hl hc hph hW (x := x) hx.1 hx.2
    by_cases hxs : x = s
    · subst hxs
      by_cases hxt : x = t
      · subst hxt; simp only [ite_true]; rw [hX1, hX2, hY1, hY2]; ring
      · rw [ite_eq_left rfl, ite_eq_right hxt, hX1, hX2, hYp hxt]; ring
    · by_cases hxt : x = t
      · subst hxt; rw [ite_eq_right hxs, ite_eq_left rfl, hY1, hY2, hXp hxs]; ring
      · rw [ite_eq_right hxs, ite_eq_right hxt, hXp hxs, hYp hxt]; ring
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hdiff
  simp only [Finset.mem_Icc] at hdiff
  have : (if 1 ≤ s ∧ s ≤ v - 1 then (1 : ℤ) else 0) = if s < v then 1 else 0 := by
    by_cases h : s < v
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  rw [this] at hdiff
  have : (if 1 ≤ t ∧ t ≤ v - 1 then (1 : ℤ) else 0) = if 0 < t then 1 else 0 := by
    by_cases h : 0 < t
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  rw [this] at hdiff
  linarith

/-- **The ends of the ordinary finer.**  `r ∉ X_J`; `r ∈ Y_J` when `t > 0`; `v ∈ X_J` when
`s < v`; `v ∉ Y_J`. -/
theorem ordinary_ends :
    Xw μ.E μ.period = 0 ∧ (0 < t → Yw μ.E μ.period = 1) ∧
      (s < μ.width → Xw μ.E μ.width = 1) ∧ Yw μ.E μ.width = 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, hY1, hX2, hY2⟩ := ordinary_slots hl hc hph hW
  have hst := ordinary_end_steps hl hc hph hW
  have b1 := Xw_bit hE (k := μ.period) (by omega) (by omega)
  have b2 := Xw_bit hE (k := (μ.width : ℤ)) (by omega) (by omega)
  have b3 := Yw_bit hE (k := μ.period) (by omega) (by omega)
  have b4 := Yw_bit hE (k := (μ.width : ℤ)) (by omega) (by omega)
  have hYr : t = 0 → Yw μ.E μ.period = 0 := fun h => by rw [h, add_zero] at hY2; exact hY2
  have hXv : s = μ.width → Xw μ.E μ.width = 0 := fun h => by rw [← h]; exact hX1
  split_ifs at hst with h5 h6 h6
  · omega
  · have := hYr (by omega); omega
  · have := hXv (by omega); omega
  · have := hXv (by omega); have := hYr (by omega); omega

include hV in
/-- **`ph:source-chart`, the ordinary rows.**  The rows of the actual source `E = V ∘_μ J` of an
ordinary (a) finer are the coarse rows `x r + s`, `x ∈ X_V`, and the fixed rows `q r + b`,
`b ∈ X_J ∩ (0, r)`, `0 ≤ q ≤ M`, with `b ≤ v` at `q = M`. -/
theorem ordinary_rows_iff (k : ℤ) :
    k ∈ betaX (μ.compose V) ↔
      (∃ x ∈ betaX V, k = x * μ.period + s) ∨
        (∃ q : ℕ, q ≤ span V ∧ ∃ b ∈ betaX μ.E, b < μ.period ∧
          ((q : ℤ) < span V ∨ b ≤ μ.width) ∧ k = q * μ.period + b) := by
  have hph' : μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, hY1, hX2, hY2⟩ := ordinary_slots hl hc hph hW
  obtain ⟨eXr, -, eXv, -⟩ := ordinary_ends hl hc hph hW
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  have hF := hl.isConnectedSkew_compose hV
  have hS := MarkedInner.span_compose hV hl
  have hM := span_pos hV
  have hspJ := (period_span hl).2
  have hf : 2 ≤ μ.period := by omega
  have hnat := fun k h0 h1 (hk : k % μ.period ≠ s) =>
    (hl.compose_native hph' hf hV k h0 h1).1 (by rw [hc]; simpa [holesB] using hk)
  have hport := fun j h0 h1 => congrArg Prod.fst (hl.compose_ports hph' hV j h0 h1)
  rw [hc] at hport
  simp only [portDecode] at hport
  have hmod : ∀ (j : ℤ) y, 0 ≤ y → y < μ.period → (j * μ.period + y) % μ.period = y :=
    fun j y h1 h2 => by rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1 h2]
  set r := μ.period
  set M : ℤ := (span V : ℤ)
  set v : ℤ := (μ.width : ℤ)
  have hXJ : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ r + v ∧ Xw μ.E x = 1 := fun x => by
    rw [mem_betaX_iff_Xw hE, hspJ]
  -- the upper window repeats the lower one off the slot
  have hup : ∀ x, 1 ≤ x → x ≤ v → x ≠ s → Xw μ.E (r + x) = Xw μ.E x := by
    intro x h1 h2 hxs
    rcases (show x < v ∨ x = v by omega) with h | rfl
    · exact ((ordinary_period hl hc hph hW (x := x) h1 (by omega)).1 hxs).symm
    · rw [show r + v = (span μ.E : ℤ) by omega, Xw_span (span_pos hE), eXv (by omega)]
  rw [mem_betaX_iff_Xw hF, hS]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨j, x, hj, hx1, hxr, rfl⟩ := exists_block (by omega : 0 < r) h1
    have hjM : j ≤ M := by
      by_contra h
      have : (M + 1) * r ≤ j * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith
    by_cases hxs : x = s
    · subst hxs
      rw [hport j hj hjM] at h3
      refine Or.inl ⟨j, (mem_betaX_iff_Xw hV j).mpr ⟨?_, hjM, h3⟩, rfl⟩
      by_contra h0
      rw [show j = 0 by omega, Xw_zero] at h3
      omega
    · have hres : (j * r + x) % r ≠ s := by
        rcases (show x < r ∨ x = r by omega) with h | rfl
        · rw [hmod j x (by omega) h]; exact hxs
        · rw [show j * r + r = (j + 1) * r + 0 by ring, hmod _ 0 le_rfl (by omega)]; omega
      rw [hnat _ (by omega) (by rw [hS]; exact h2) hres, natPos_block (by omega) hj hx1 hxr] at h3
      rcases (show j ≤ M - 1 ∨ j = M by omega) with hj' | rfl
      · rw [min_eq_left hj', show j * r + x - r * j = x by ring] at h3
        have hxr' : x ≠ r := by rintro rfl; omega
        exact Or.inr ⟨j.toNat, by omega, x, (hXJ x).mpr ⟨hx1, by omega, h3⟩, by omega,
          Or.inl (by omega), by rw [Int.toNat_of_nonneg hj]⟩
      · rw [min_eq_right (by omega), show M * r + x - r * (M - 1) = r + x by ring] at h3
        have hxv : x ≤ v := by nlinarith
        rw [hup x hx1 hxv hxs] at h3
        exact Or.inr ⟨span V, le_rfl, x, (hXJ x).mpr ⟨hx1, by omega, h3⟩, by omega,
          Or.inr hxv, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, b, hb, hbr, hqb, rfl⟩)
    · obtain ⟨hx1, hxM, hxX⟩ := (mem_betaX_iff_Xw hV x).mp hx
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [hport x (by omega) hxM]; exact hxX
    · obtain ⟨hb1, -, hbX⟩ := (hXJ b).mp hb
      have hbs : b ≠ s := by
        rintro rfl
        exact ordinary_s_not_mem_betaX hl hph' hc hb
      have hqM : (q : ℤ) ≤ M := by simp only [M]; exact_mod_cast hq
      have hle : (q : ℤ) * r + b ≤ M * r + v := by
        rcases hqb with h | h
        · have : ((q : ℤ) + 1) * r ≤ M * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
          nlinarith
        · nlinarith
      refine ⟨by nlinarith, hle, ?_⟩
      rw [hnat _ (by nlinarith) (by rw [hS]; exact hle)
        (by rw [hmod _ b (by omega) hbr]; exact hbs),
        natPos_block (by omega) (by positivity) hb1 (by omega)]
      rcases (show (q : ℤ) ≤ M - 1 ∨ (q : ℤ) = M by omega) with hq' | hq'
      · rw [min_eq_left hq', show (q : ℤ) * r + b - r * q = b by ring]; exact hbX
      · have hbv : b ≤ v := by rcases hqb with h | h <;> omega
        rw [min_eq_right (by omega), hq', show M * r + b - r * (M - 1) = r + b by ring,
          hup b hb1 hbv hbs]
        exact hbX

include hV in
/-- **`ph:source-chart`, the ordinary columns.**  The columns of the actual source
`E = V ∘_μ J` of an ordinary (a) finer are the coarse columns `y r + t`, `y ∈ Y_V`, and the fixed
columns `q r + c`, `c ∈ Y_J ∩ [0, r)`, `c ≠ t`, `0 ≤ q ≤ M`, with `c ≤ v` at `q = M`. -/
theorem ordinary_cols_iff (k : ℤ) :
    k ∈ betaY (μ.compose V) ↔
      (∃ y ∈ betaY V, k = y * μ.period + t) ∨
        (∃ q : ℕ, q ≤ span V ∧ ∃ c ∈ betaY μ.E, c < μ.period ∧ c ≠ t ∧
          ((q : ℤ) < span V ∨ c ≤ μ.width) ∧ k = q * μ.period + c) := by
  have hph' : μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨-, eYr, -, eYv⟩ := ordinary_ends hl hc hph hW
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  have hF := hl.isConnectedSkew_compose hV
  have hS := MarkedInner.span_compose hV hl
  have hM := span_pos hV
  have hspJ := (period_span hl).2
  have hf : 2 ≤ μ.period := by omega
  have hnat := fun k h0 h1 (hk : k % μ.period ≠ t) =>
    (hl.compose_native hph' hf hV k h0 h1).2 (by rw [hc]; simpa [holesA] using hk)
  have hport := fun j h0 h1 => congrArg Prod.snd (hl.compose_ports hph' hV j h0 h1)
  rw [hc] at hport
  simp only [portDecode] at hport
  have hmod : ∀ (j : ℤ) y, 0 ≤ y → y < μ.period → (j * μ.period + y) % μ.period = y :=
    fun j y h1 h2 => by rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1 h2]
  set r := μ.period
  set M : ℤ := (span V : ℤ)
  set v : ℤ := (μ.width : ℤ)
  have hYJ : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < r + v ∧ Yw μ.E y = 1 := fun y => by
    rw [mem_betaY_iff_Yw hE, hspJ]
  have hYV := mem_betaY_iff_Yw hV
  have hY0 : (0 : ℤ) ∈ betaY μ.E := (hYJ 0).mpr ⟨le_rfl, by omega, Yw_zero _⟩
  rw [mem_betaY_iff_Yw hF, hS]
  constructor
  · rintro ⟨h0, h2, h3⟩
    rcases h0.lt_or_eq with h1 | rfl
    · obtain ⟨j, x, hj, hx1, hxr, rfl⟩ := exists_block (by omega : 0 < r) h1
      have hjM : j ≤ M := by
        by_contra h
        have : (M + 1) * r ≤ j * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
        nlinarith
      by_cases hxt : x = t
      · subst hxt
        rw [hport j hj hjM] at h3
        refine Or.inl ⟨j, (hYV j).mpr ⟨hj, ?_, h3⟩, rfl⟩
        by_contra h
        rw [show j = M by omega, Yw_span hM] at h3
        omega
      · by_cases hrt : x = r ∧ t = 0
        · obtain ⟨rfl, ht⟩ := hrt
          have hj1 : j + 1 ≤ M := by
            by_contra h
            have : (M + 1) * r ≤ (j + 1) * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
            nlinarith
          have e : j * r + r = (j + 1) * r + t := by rw [ht]; ring
          rw [e, hport (j + 1) (by omega) hj1] at h3
          refine Or.inl ⟨j + 1, (hYV _).mpr ⟨by omega, ?_, h3⟩, e⟩
          by_contra h
          rw [show j + 1 = M by omega, Yw_span hM] at h3
          omega
        · have hres : (j * r + x) % r ≠ t := by
            rcases (show x < r ∨ x = r by omega) with h | rfl
            · rw [hmod j x (by omega) h]; exact hxt
            · rw [show j * r + r = (j + 1) * r + 0 by ring, hmod _ 0 le_rfl (by omega)]
              intro h; exact hrt ⟨rfl, h.symm⟩
          rw [hnat _ (by omega) (by rw [hS]; exact h2.le) hres,
            natPos_block (by omega) hj hx1 hxr] at h3
          rcases (show j ≤ M - 1 ∨ j = M by omega) with hj' | rfl
          · rw [min_eq_left hj', show j * r + x - r * j = x by ring] at h3
            rcases (show x < r ∨ x = r by omega) with hx | rfl
            · exact Or.inr ⟨j.toNat, by omega, x, (hYJ x).mpr ⟨by omega, by omega, h3⟩, hx, hxt,
                Or.inl (by omega), by rw [Int.toNat_of_nonneg hj]⟩
            · have ht : t ≠ 0 := fun h => hrt ⟨rfl, h⟩
              exact Or.inr ⟨(j + 1).toNat, by omega, 0, hY0, by omega, fun h => ht h.symm,
                Or.inr (by omega), by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
          · rw [min_eq_right (by omega), show M * r + x - r * (M - 1) = r + x by ring] at h3
            have hxv : x < v := by nlinarith
            rw [← (ordinary_period hl hc hph hW (x := x) hx1 (by omega)).2 hxt] at h3
            exact Or.inr ⟨span V, le_rfl, x, (hYJ x).mpr ⟨by omega, by omega, h3⟩, by omega,
              hxt, Or.inr hxv.le, rfl⟩
    · by_cases ht : t = 0
      · exact Or.inl ⟨0, (hYV 0).mpr ⟨le_rfl, by omega, Yw_zero _⟩, by rw [ht]; ring⟩
      · exact Or.inr ⟨0, by omega, 0, hY0, by omega, fun h => ht h.symm, Or.inl (by omega),
          by simp⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨q, hq, c, hc', hcr, hct, hqc, rfl⟩)
    · obtain ⟨hy0, hyM, hyY⟩ := (hYV y).mp hy
      have : (y + 1) * r ≤ M * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [hport y hy0 hyM.le]; exact hyY
    · obtain ⟨hc0, -, hcY⟩ := (hYJ c).mp hc'
      have hqM : (q : ℤ) ≤ M := by simp only [M]; exact_mod_cast hq
      by_cases hk0 : (q : ℤ) * r + c = 0
      · rw [hk0]; exact ⟨le_rfl, by nlinarith, Yw_zero _⟩
      rcases hc0.lt_or_eq with hc1 | rfl
      · -- a positive phase
        have hcv : (q : ℤ) < M ∨ c < v := by
          rcases hqc with h | h
          · exact Or.inl h
          · rcases h.lt_or_eq with h | rfl
            · exact Or.inr h
            · exact absurd hcY (by rw [eYv]; omega)
        have hlt : (q : ℤ) * r + c < M * r + v := by
          rcases hcv with h | h
          · have : ((q : ℤ) + 1) * r ≤ M * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
            nlinarith
          · nlinarith
        refine ⟨by nlinarith, hlt, ?_⟩
        rw [hnat _ (by nlinarith) (by rw [hS]; exact hlt.le)
          (by rw [hmod _ c (by omega) hcr]; exact hct),
          natPos_block (by omega) (by positivity) hc1 (by omega)]
        rcases (show (q : ℤ) ≤ M - 1 ∨ (q : ℤ) = M by omega) with hq' | hq'
        · rw [min_eq_left hq', show (q : ℤ) * r + c - r * q = c by ring]; exact hcY
        · have hcv' : c < v := by rcases hcv with h | h <;> omega
          rw [min_eq_right (by omega), hq', show M * r + c - r * (M - 1) = r + c by ring,
            ← (ordinary_period hl hc hph hW (x := c) hc1 (by omega)).2 hct]
          exact hcY
      · -- the phase zero, in block `q - 1`
        have hq1 : 1 ≤ (q : ℤ) := by
          by_contra h; exact hk0 (by rw [show (q : ℤ) = 0 by omega]; ring)
        have ht : 0 < t := by omega
        have hlt : (q : ℤ) * r + 0 < M * r + v := by nlinarith
        refine ⟨by nlinarith, hlt, ?_⟩
        have e : (q : ℤ) * r + 0 = ((q : ℤ) - 1) * r + r := by ring
        rw [e, hnat _ (by nlinarith) (by rw [hS]; nlinarith)
          (by rw [show ((q : ℤ) - 1) * r + r = (q : ℤ) * r + 0 by ring,
            hmod _ 0 le_rfl (by omega)]; exact hct),
          natPos_block (by omega) (by omega) (by omega) le_rfl, min_eq_left (by omega),
          show ((q : ℤ) - 1) * r + r - r * ((q : ℤ) - 1) = r by ring]
        exact eYr ht

end Finer

section Empty

variable {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W = ∅) {V : Diagram} (hV : IsConnectedSkew V)
include hl hW hV

/-- **`ph:empty-chart`, the rows.**  The rows of the actual source `E = V ∘_μ J` of an empty finer
are the coarse rows `x r`, `x ∈ X_V`, and the fixed rows `q r + b`, `b ∈ X_J ∩ (0, r)`,
`0 ≤ q < M`. -/
theorem empty_rows_iff (k : ℤ) :
    k ∈ betaX (μ.compose V) ↔
      (∃ x ∈ betaX V, k = x * μ.period + 0) ∨
        (∃ q : ℕ, q ≤ span V ∧ ∃ b ∈ betaX μ.E, b < μ.period ∧
          ((q : ℤ) < span V ∨ b ≤ μ.width) ∧ k = q * μ.period + b) := by
  have he : μ.IsLegalEmpty := ⟨hl, hW⟩
  have hph' : μ.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
  have hw0 : (μ.width : ℤ) = 0 := he.width_zero
  have hr0 := he.period_pos
  have hc := he.case_a
  have hE := hl.1.1
  have hF := hl.isConnectedSkew_compose hV
  have hS := MarkedInner.span_compose hV hl
  have hM := span_pos hV
  have hspJ := (period_span hl).2
  have hport := fun j h0 h1 => congrArg Prod.fst (hl.compose_ports hph' hV j h0 h1)
  rw [hc] at hport
  simp only [portDecode] at hport
  have hmod : ∀ (j : ℤ) y, 0 ≤ y → y < μ.period → (j * μ.period + y) % μ.period = y :=
    fun j y h1 h2 => by rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1 h2]
  set r := μ.period
  set M : ℤ := (span V : ℤ)
  have hXJ : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ r ∧ Xw μ.E x = 1 := fun x => by
    rw [mem_betaX_iff_Xw hE, hspJ, hw0, add_zero]
  have hnat : ∀ (j x : ℤ), 0 ≤ j → j ≤ M - 1 → 1 ≤ x → x < r →
      Xw (μ.compose V) (j * r + x) = Xw μ.E x := by
    intro j x hj hjM hx1 hxr
    have hf : 2 ≤ r := by omega
    have hle : j * r + x ≤ M * r := by
      have : (j + 1) * r ≤ M * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith
    rw [(hl.compose_native hph' hf hV _ (by nlinarith) (by rw [hS, hw0]; omega)).1
      (by rw [hc, hmod j x (by omega) hxr]; simp [holesB]; omega),
      natPos_block (by omega) hj hx1 hxr.le, min_eq_left hjM,
      show j * r + x - r * j = x by ring]
  rw [mem_betaX_iff_Xw hF, hS, hw0, add_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨j, x, hj, hx1, hxr, rfl⟩ := exists_block (by omega : 0 < r) h1
    rcases (show x < r ∨ x = r by omega) with hx | rfl
    · have hjM : j ≤ M - 1 := by
        by_contra h
        have : M * r ≤ j * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      rw [hnat j x hj hjM hx1 hx] at h3
      exact Or.inr ⟨j.toNat, by omega, x, (hXJ x).mpr ⟨hx1, by omega, h3⟩, hx, Or.inl (by omega),
        by rw [Int.toNat_of_nonneg hj]⟩
    · have hjM : j + 1 ≤ M := by
        by_contra h
        have : (M + 1) * r ≤ (j + 1) * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
        nlinarith
      have e : j * r + r = (j + 1) * r + 0 := by ring
      rw [e, hport (j + 1) (by omega) hjM] at h3
      exact Or.inl ⟨j + 1, (mem_betaX_iff_Xw hV _).mpr ⟨by omega, hjM, h3⟩, e⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, b, hb, hbr, hqb, rfl⟩)
    · obtain ⟨hx1, hxM, hxX⟩ := (mem_betaX_iff_Xw hV x).mp hx
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [hport x (by omega) hxM]; exact hxX
    · obtain ⟨hb1, -, hbX⟩ := (hXJ b).mp hb
      have hqM : (q : ℤ) < M := by rcases hqb with h | h <;> omega
      have : ((q : ℤ) + 1) * r ≤ M * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [hnat q b (by positivity) (by omega) hb1 hbr]; exact hbX

/-- **`ph:empty-chart`, the columns.**  The columns of the actual source `E = V ∘_μ J` of an empty
finer are the coarse columns `y r`, `y ∈ Y_V`, and the fixed columns `q r + c`,
`c ∈ Y_J ∩ (0, r)`, `0 ≤ q < M`. -/
theorem empty_cols_iff (k : ℤ) :
    k ∈ betaY (μ.compose V) ↔
      (∃ y ∈ betaY V, k = y * μ.period + 0) ∨
        (∃ q : ℕ, q ≤ span V ∧ ∃ c ∈ betaY μ.E, c < μ.period ∧ c ≠ 0 ∧
          ((q : ℤ) < span V ∨ c ≤ μ.width) ∧ k = q * μ.period + c) := by
  have he : μ.IsLegalEmpty := ⟨hl, hW⟩
  have hph' : μ.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
  have hw0 : (μ.width : ℤ) = 0 := he.width_zero
  have hr0 := he.period_pos
  have hc := he.case_a
  have hE := hl.1.1
  have hF := hl.isConnectedSkew_compose hV
  have hS := MarkedInner.span_compose hV hl
  have hM := span_pos hV
  have hspJ := (period_span hl).2
  have hport := fun j h0 h1 => congrArg Prod.snd (hl.compose_ports hph' hV j h0 h1)
  rw [hc] at hport
  simp only [portDecode] at hport
  have hmod : ∀ (j : ℤ) y, 0 ≤ y → y < μ.period → (j * μ.period + y) % μ.period = y :=
    fun j y h1 h2 => by rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1 h2]
  set r := μ.period
  set M : ℤ := (span V : ℤ)
  have hYJ : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < r ∧ Yw μ.E y = 1 := fun y => by
    rw [mem_betaY_iff_Yw hE, hspJ, hw0, add_zero]
  have hYV := mem_betaY_iff_Yw hV
  have hnat : ∀ (j x : ℤ), 0 ≤ j → j ≤ M - 1 → 1 ≤ x → x < r →
      Yw (μ.compose V) (j * r + x) = Yw μ.E x := by
    intro j x hj hjM hx1 hxr
    have hf : 2 ≤ r := by omega
    have hle : j * r + x ≤ M * r := by
      have : (j + 1) * r ≤ M * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith
    rw [(hl.compose_native hph' hf hV _ (by nlinarith) (by rw [hS, hw0]; omega)).2
      (by rw [hc, hmod j x (by omega) hxr]; simp [holesA]; omega),
      natPos_block (by omega) hj hx1 hxr.le, min_eq_left hjM,
      show j * r + x - r * j = x by ring]
  rw [mem_betaY_iff_Yw hF, hS, hw0, add_zero]
  constructor
  · rintro ⟨h0, h2, h3⟩
    have hk := Int.emod_add_mul_ediv k r
    have hx0 := Int.emod_nonneg k (show r ≠ 0 by omega)
    have hxr := Int.emod_lt_of_pos k (show 0 < r by omega)
    set x := k % r
    set j := k / r
    have hj : 0 ≤ j := Int.ediv_nonneg h0 (by omega)
    have hjM : j ≤ M - 1 := by
      by_contra h
      have : M * r ≤ j * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith
    have e : k = j * r + x := by rw [← hk]; ring
    rw [e] at h3 ⊢
    rcases hx0.lt_or_eq with hx1 | hx1
    · rw [hnat j x hj hjM (by omega) hxr] at h3
      exact Or.inr ⟨j.toNat, by omega, x, (hYJ x).mpr ⟨by omega, hxr, h3⟩, hxr, by omega,
        Or.inl (by omega), by rw [Int.toNat_of_nonneg hj]⟩
    · rw [← hx1] at h3 ⊢
      rw [hport j hj (by omega)] at h3
      exact Or.inl ⟨j, (hYV j).mpr ⟨hj, by omega, h3⟩, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨q, hq, c, hc', hcr, hc0, hqc, rfl⟩)
    · obtain ⟨hy0, hyM, hyY⟩ := (hYV y).mp hy
      have : (y + 1) * r ≤ M * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [hport y hy0 hyM.le]; exact hyY
    · obtain ⟨hc0', -, hcY⟩ := (hYJ c).mp hc'
      have hqM : (q : ℤ) < M := by rcases hqc with h | h <;> omega
      have : ((q : ℤ) + 1) * r ≤ M * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [hnat q c (by positivity) (by omega) (by omega) hcr]; exact hcY

end Empty

/-- **The rows of an actual case-(a) source**, ordinary or empty. -/
theorem caseA_rows_iff {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ}
    (hph : μ.HasPhases s t) {V : Diagram} (hV : IsConnectedSkew V) (k : ℤ) :
    k ∈ betaX (μ.compose V) ↔
      (∃ x ∈ betaX V, k = x * μ.period + s) ∨
        (∃ q : ℕ, q ≤ span V ∧ ∃ b ∈ betaX μ.E, b < μ.period ∧
          ((q : ℤ) < span V ∨ b ≤ μ.width) ∧ k = q * μ.period + b) := by
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hp⟩
  · exact empty_rows_iff hl hW hV k
  · exact ordinary_rows_iff hl hc hp hW hV k

/-- **The columns of an actual case-(a) source**, ordinary or empty. -/
theorem caseA_cols_iff {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ}
    (hph : μ.HasPhases s t) {V : Diagram} (hV : IsConnectedSkew V) (k : ℤ) :
    k ∈ betaY (μ.compose V) ↔
      (∃ y ∈ betaY V, k = y * μ.period + t) ∨
        (∃ q : ℕ, q ≤ span V ∧ ∃ c ∈ betaY μ.E, c < μ.period ∧ c ≠ t ∧
          ((q : ℤ) < span V ∨ c ≤ μ.width) ∧ k = q * μ.period + c) := by
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hp⟩
  · exact empty_cols_iff hl hW hV k
  · exact ordinary_cols_iff hl hc hp hW hV k

end SkewRibbonRecognition.Comparison
