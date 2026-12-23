/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceHeadCover.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceCellBlocksK
import SkewRestorationClock.Probes.LargeHeightsHead
import SkewRestorationClock.Strip.WordsGridWitness
import SkewRestorationClock.Cell.SettingSourceComplete

/-!
# A height stretch of the outer at `1` of a chart source is a positive component starting at `p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).  When the outer `D` of a proper legal chart of the source has
`H_D(1) >= 2`, the heights of the source at the positions `p, …, 2 p - 1` are at least `2`
(head phases by `heightB_head_one_imp`, private phases by `heightB_compose_private_phase`) and the
height at `p - 1` is `1`; the first later position of height `1` closes a positive component
`[p, B]` of the flags of the source of span at least `p` (`isPosComp_of_heights`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Grid

/-- **`H_D(1) >= 2` gives a positive component of the source starting at `p`, of span at least
`p`.** -/
theorem source_comp_at_head1 {r p w M' : ℕ} {P₁ : Profile (r + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hH : 2 ≤ heightB χ.D 1) :
    ∃ B, IsPosComp (profRows P₁, profCols P₁) p B ∧ 2 * p ≤ B := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨u, hu⟩ := hch
  have hv : ∃ v, χ.ω.compose χ.D = translate v P₁.cells := ⟨-u, Windows.eq_translate_symm hu⟩
  have hsp : Prof.span P₁ = (M' + 1) * p + w := by
    have := prof_span_of_composite (P := P₁) hω hωp hD hu
    rw [hM, hwid] at this; exact this
  have hspc : span (χ.ω.compose χ.D) = Prof.span P₁ := by
    rw [span_compose_nat hω hωp hD, hM, hsp, hwid]
  obtain ⟨s', t', hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s' to ℕ using hs0
  lift t' to ℕ using ht0
  have hwp' : w < p := by rw [hwid] at hwp; exact hwp
  have hp0 : 0 < p := by omega
  have hM'2 : 2 ≤ M' := by
    rcases Nat.lt_or_ge M' 2 with h | h
    · exfalso
      have hM1 : M' = 1 := by omega
      subst hM1
      have := heightB_pred hD
      rw [hM] at this
      simp at this
      omega
    · exact h
  have hz : heightB (χ.ω.compose χ.D) (p - 1) = 1 := by
    have := heightB_compose_private hω hωp hp2 hD (j := 0) (by omega)
    rw [show (0 + 1) * p - 1 = p - 1 by omega, heightB_zero] at this
    exact this
  have hpos := fun k (hk : k < Prof.span P₁) => pos_heightB' hω hD (k := k) (by rw [hspc]; exact hk)
  have hstretch : ∀ x, p ≤ x → x < 2 * p → 2 ≤ heightB (χ.ω.compose χ.D) x := by
    intro x h1 h2
    obtain ⟨ρ, rfl⟩ : ∃ ρ, x = 1 * p + ρ := ⟨x - p, by omega⟩
    have hxs : 1 * p + ρ < Prof.span P₁ := by
      have : 2 * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
    by_cases hρ : ρ ≤ w
    · by_contra hlt
      have h1 : heightB (χ.ω.compose χ.D) (1 * p + ρ) = 1 := by
        have := hpos _ hxs
        omega
      have := heightB_head_one_imp hω hωp hp2 hph hD (j := 1) (ρ := ρ) le_rfl (by omega)
        (by rw [hwid]; exact hρ) h1
      omega
    · have hpr := heightB_compose_private_phase hω hωp hp2 hph hD (j := 1) (by omega) (r := ρ)
        (by rw [hwid]; omega) (by omega)
      have := hpos ρ (by omega)
      omega
  have hx₀ : 2 * p ≤ (M' + 1) * p - 1 ∧ heightB (χ.ω.compose χ.D) ((M' + 1) * p - 1) = 1 := by
    refine ⟨?_, ?_⟩
    · have : 3 * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
    · have := heightB_compose_private hω hωp hp2 hD (j := M') (by omega)
      rw [this]
      have := heightB_pred hD
      rwa [hM, Nat.add_sub_cancel] at this
  have hex : ∃ x, 2 * p ≤ x ∧ heightB (χ.ω.compose χ.D) x = 1 := ⟨_, hx₀⟩
  classical
  obtain ⟨hB1, hB2⟩ := Nat.find_spec hex
  have hBle : Nat.find hex ≤ (M' + 1) * p - 1 := Nat.find_min' hex hx₀
  have hBs : Nat.find hex < Prof.span P₁ := by
    have : 1 ≤ (M' + 1) * p := Nat.mul_pos (by omega) hp0
    omega
  refine ⟨Nat.find hex, isPosComp_of_heights P₁ hv (by omega) (by omega) hBs hz ?_ hB2, hB1⟩
  intro j hj1 hj2
  by_cases hj : j < 2 * p
  · exact hstretch j hj1 hj
  · by_contra hlt
    have hjs : j < Prof.span P₁ := by omega
    have := hpos j hjs
    have h1 : heightB (χ.ω.compose χ.D) j = 1 := by omega
    exact Nat.find_min hex hj2 ⟨by omega, h1⟩

/-- **The guard `H_D(1) >= 2 => O₁.a 1 != O₂.a 1`, from the function of the source component at `p`.**
For a large component `[A, B']` of the mate (head 1 free), the `Setting` of its prime with the source
occurrences complete (`setting_of_component_of_chart_src`): if the source component at `p` (given by
`source_comp_at_head1`) has the function `(compProfile hpc).schur` and span `B' - A`, it is an
occurrence of the source, so `O₁.a 1 <= p < 2 p <= O₂.a 1`. -/
theorem guard_of_function {r p w M' : ℕ} {P₁ P₂ : Profile (r + 1)} {χ : Chart}
    (hS : P₁.schur = P₂.schur) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1)
    (hH : 2 ≤ heightB χ.D 1)
    (hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
    {A B : ℕ} (hpc : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A)
    (hfn : ∀ B₁, IsPosComp (profRows P₁, profCols P₁) p B₁ → 2 * p ≤ B₁ →
      B₁ - p = B - A ∧ bd toep (window (profRows P₁) p (B₁ + 1)) (window (profCols P₁) p (B₁ + 1)) =
        (compProfile hpc).schur) :
    ∃ S : Setting p w (B - A) (compProfile hpc).schur P₁ P₂,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A) ∧ S.O₁.a 1 ≠ S.O₂.a 1 := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  obtain ⟨u, hu⟩ := hch
  have hP := Cell.properDet_eq_of_schur_eq hS (by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega)
  obtain ⟨S, hA, -, hO₁⟩ := setting_of_component_of_chart_src ⟨hχ, hper⟩ hu hwid hS hP hpc hlarge
  refine ⟨S, hA, ?_⟩
  obtain ⟨B₁, hB₁, hB₁2⟩ := source_comp_at_head1 hχ ⟨u, hu⟩ hper hwid hM hH
  obtain ⟨hsp, hbd⟩ := hfn B₁ hB₁ hB₁2
  have hB₁e : B₁ = p + (B - A) := by omega
  subst hB₁e
  obtain ⟨i, hi, hia⟩ := hO₁ p hB₁ hbd
  have hr : 0 < S.O₂.r := S.O₂.r_pos
  have hr1 : 0 < S.O₁.r := S.O₁.r_pos
  have h1p : S.O₁.a 1 ≤ p := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using hia.le
    · have := S.O₁.flags.a_lt (i := 1) (j := i + 1) (by omega) (by omega)
      omega
  -- the first mate occurrence opens at least at `2 p`
  obtain ⟨c, hc⟩ := hsw_of_chart (χ := χ) ⟨hχ, hper⟩ hu hP hpc hlarge hwid
  obtain ⟨t, ht1, hst⟩ : ∃ t, 1 ≤ t ∧ B - A = t * p + w := by
    have h1 : (p : ℤ) ≤ ((B - A : ℕ) : ℤ) := by exact_mod_cast hlarge
    have hc1 : 1 ≤ c := by
      by_contra hlt
      have : c ≤ 0 := by omega
      have h2 : (0 : ℤ) ≤ p := by positivity
      have : (w : ℤ) < p := by exact_mod_cast hwp
      nlinarith
    refine ⟨c.toNat, by omega, ?_⟩
    have hct : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have : ((B - A : ℕ) : ℤ) = ((c.toNat * p + w : ℕ) : ℤ) := by
      push_cast; rw [hct]; linarith
    exact_mod_cast this
  obtain ⟨j, hj⟩ := S.opens_on_grid S.matchingC (k := 1) (by omega)
  have hcomp := S.O₂.flags.comp 0 hr
  have he : S.O₂.e 0 = S.O₂.a 1 + (B - A) := S.O₂.e_eq 0 hr
  have hlc : LargeComp P₂ p w j t := by
    refine ⟨S.O₂.a 1, S.O₂.e 0, hcomp, by omega, hj, ?_⟩
    rw [he, hj]; rw [hst]; ring
  have h2 := largeComp_opening_ge_two rfl hfree hlc
  intro heq
  have : 2 * p ≤ S.O₂.a 1 := by rw [hj]; exact Nat.mul_le_mul_right p h2
  omega

end SkewRestorationClock.Cell
