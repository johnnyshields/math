-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBListing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBListing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBListing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBCoarse
import SkewRibbonRecognition.Completion.CaseBArray

/-!
# The full row and column listing of a case-(b) source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` and `ph:transpose`
(`X† = (0, N] \ Y`, `Y† = [0, N) \ X`).  For a finer of case `(b)` the rows of `μ ∘ V` are

* the coarse rows `x r + t`, `x` a row of the antitranspose `V†`, and
* the fixed rows `q r + b`, `b` a row of the inner `E` below the period,

and the columns are the coarse columns `y r + s`, `y` a column of `V†`, together with the fixed columns
`q r + c`, `c ∈ Y_E`, `c < r`, `c ≠ s`.  Source: `caseA_rows_iff` and `caseA_cols_iff` for the case-(a)
source `μ^{AT} ∘ V`, complemented through `caseB_rows_iff` and `caseB_cols_iff`.  The coarse pair of
the array and of the current is therefore `(V†, V'†)`; the phase `v - t` is not used.

* `block_eq_int`: uniqueness of `q r + a` for `0 ≤ a < r`.
* `caseB_rows_full`, `caseB_cols_full`: the listings.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

theorem block_eq_int {q q' a a' r : ℤ} (hr : 0 < r) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hal : a < r)
    (hal' : a' < r) (h : q * r + a = q' * r + a') : q = q' ∧ a = a' := by
  have h1 : (q - q') * r = a' - a := by linarith
  have hq : q - q' = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith
    · nlinarith
  refine ⟨by omega, ?_⟩
  rw [hq, zero_mul] at h1
  omega

section FullB

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .b) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)
include hl hc hph hW hV

theorem caseB_rows_full (k : ℤ) :
    k ∈ betaX (μ.compose V) ↔
      (∃ x ∈ betaX (antitranspose V), k = x * μ.period + t) ∨
        (∃ q : ℕ, q ≤ span V ∧ ∃ b ∈ betaX μ.E, b < μ.period ∧
          ((q : ℤ) < span V ∨ b ≤ μ.width) ∧ k = q * μ.period + b) := by
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases hl hc hph hW
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hAV : IsConnectedSkew (antitranspose V) := isConnectedSkew_antitranspose hV
  have hspan := MarkedInner.span_compose hV hl
  have hJA : IsConnectedSkew (antitranspose μ.E) := isConnectedSkew_antitranspose hJ
  have hF := hl.isConnectedSkew_compose hV
  have hMsp : (span (antitranspose V) : ℤ) = span V := by rw [span_antitranspose]
  obtain ⟨hl', hc', hph', hW', hE, hp, hw⟩ := caseB_anti_data hl hc hph hW
  have hcols := ordinary_cols_iff hl' hc' hph' hW' hV k
  simp only [hp, hw, hE] at hcols
  have hrows := caseB_rows_iff hl hc hph hW hV k
  have hXt : Xw μ.E t = 0 := (ordinaryB_slots hl hc hph hW).2.1
  have htX : t ∉ betaX μ.E := fun h => by
    have := ((mem_betaX_iff_Xw hJ t).mp h).2.2; omega
  obtain ⟨-, -, -, hv⟩ := ordinaryB_slots hl hc hph hW
  have hvX : (μ.width : ℤ) ∈ betaX μ.E := by
    rw [mem_betaX_iff_Xw hJ]
    exact ⟨by omega, by omega, (ordinaryB_ends hl hc hph hW).2.2.1⟩
  constructor
  · intro hk
    rcases hrows.mp hk with h | ⟨h1, h2, h3⟩
    · refine Or.inr ⟨span V, le_rfl, μ.width, hvX, by omega, Or.inr le_rfl, ?_⟩
      rw [h, hspan]
    · have hnc : ¬ ((∃ y ∈ betaY V, k = y * μ.period + t) ∨
          (∃ q : ℕ, q ≤ span V ∧ ∃ c ∈ betaY (antitranspose μ.E), c < μ.period ∧ c ≠ t ∧
            ((q : ℤ) < span V ∨ c ≤ μ.width) ∧ k = q * μ.period + c)) := by
        intro hh
        exact h3 (hcols.mpr hh)
      push Not at hnc
      obtain ⟨hn1, hn2⟩ := hnc
      set q := k / μ.period with hqdef
      set b := k % μ.period with hbdef
      have hkqb : k = q * μ.period + b := by
        rw [hqdef, hbdef]; linarith [Int.emod_def k μ.period, mul_comm μ.period (k / μ.period)]
      have hb0 : 0 ≤ b := Int.emod_nonneg _ (by omega)
      have hbr : b < μ.period := Int.emod_lt_of_pos _ (by omega)
      have hq0 : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
      have hqM : q ≤ span V := by
        by_contra hgt
        have : (span V + 1 : ℤ) * μ.period ≤ q * μ.period := by nlinarith
        rw [hspan] at h2
        nlinarith
      have hqc : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq0
      by_cases hbt : b = t
      · left
        refine ⟨q, ?_, by rw [hkqb, hbt]⟩
        rcases lt_or_eq_of_le hqM with hlt | heq
        · have hq1 : 1 ≤ q := by
            by_contra h0
            have hq00 : q = 0 := by omega
            apply hn1 0 (zero_mem_betaY _)
            rw [hq00] at hkqb; linarith
          rw [betaX_antitranspose_iff hV hq1 hlt]
          intro hy
          exact hn1 q hy (by rw [hkqb, hbt])
        · rw [heq, ← hMsp]
          exact span_mem_betaX hAV
      · right
        refine ⟨q.toNat, by omega, b, ?_, hbr, ?_, by rw [hqc]; exact hkqb⟩
        · by_contra hbX
          by_cases hb00 : b = 0
          · exact hn2 q.toNat (by omega) 0 (zero_mem_betaY _) (by omega) (by omega)
              (by rcases lt_or_eq_of_le hqM with h | h
                  · exact Or.inl (by omega)
                  · right; rw [hspan] at h2; rw [h] at hkqb; linarith)
              (by rw [hqc, hkqb, hb00])
          · exact hn2 q.toNat (by omega) b
              ((betaY_antitranspose_iff hJ (by omega) (by omega)).mpr hbX) hbr hbt
              (by rcases lt_or_eq_of_le hqM with h | h
                  · exact Or.inl (by omega)
                  · right; rw [hspan] at h2; rw [h] at hkqb; linarith)
              (by rw [hqc, hkqb])
        · rcases lt_or_eq_of_le hqM with h | h
          · exact Or.inl (by omega)
          · right; rw [hspan] at h2; rw [h] at hkqb; linarith
  · rintro (⟨x, hx, rfl⟩ | ⟨q, hqM, b, hbX, hbr, hcond, rfl⟩)
    · have hx1 : 1 ≤ x := ((mem_betaX_iff_Xw hAV x).mp hx).1
      have hxM : x ≤ span V := by have := ((mem_betaX_iff_Xw hAV x).mp hx).2.1; omega
      refine hrows.mpr (Or.inr ⟨by nlinarith, by rw [hspan]; nlinarith, ?_⟩)
      intro hmem
      rcases hcols.mp hmem with
        ⟨y, hy, hyk⟩ | ⟨q, hq, c, hcY, hcr, hct, -, hk⟩
      · have hyx := (block_eq_int (by omega) (by omega) (by omega) (by omega) (by omega)
          (show x * μ.period + t = y * μ.period + t from hyk)).1
        have hy0 := (mem_betaY_iff_Yw hV y).mp hy
        rcases lt_or_eq_of_le hxM with hlt | heq
        · rw [betaX_antitranspose_iff hV hx1 hlt] at hx
          exact hx (hyx ▸ hy)
        · omega
      · have hc0 : 0 ≤ c := ((mem_betaY_iff_Yw hJA c).mp hcY).1
        exact hct (block_eq_int (by omega) (by omega) hc0 (by omega) hcr
          (show x * μ.period + t = (q : ℤ) * μ.period + c from hk)).2.symm
    · have hb1 := ((mem_betaX_iff_Xw hJ b).mp hbX).1
      have hkpos : 1 ≤ (q : ℤ) * μ.period + b := by nlinarith
      have hkle : (q : ℤ) * μ.period + b ≤ span (μ.compose V) := by
        rw [hspan]
        rcases hcond with h | h
        · nlinarith
        · have : (q : ℤ) ≤ span V := by exact_mod_cast hqM
          nlinarith
      by_cases hkeq : (q : ℤ) * μ.period + b = span (μ.compose V)
      · exact hrows.mpr (Or.inl hkeq)
      have hklt := lt_of_le_of_ne hkle hkeq
      refine hrows.mpr (Or.inr ⟨hkpos, hklt, ?_⟩)
      intro hmem
      rcases hcols.mp hmem with
        ⟨y, hy, hyk⟩ | ⟨q', hq, c, hcY, hcr, hct, -, hk⟩
      · have := (block_eq_int (by omega) (by omega) (by omega) (by omega) (by omega)
          (show (q : ℤ) * μ.period + b = y * μ.period + t from hyk)).2
        exact htX (this ▸ hbX)
      · have hbc := (block_eq_int (by omega) (by omega)
          (((mem_betaY_iff_Yw hJA c).mp hcY).1) (by omega) hcr
          (show (q : ℤ) * μ.period + b = (q' : ℤ) * μ.period + c from hk)).2
        subst hbc
        have := (betaY_antitranspose_iff hJ hb1 (by omega)).mp hcY
        exact this hbX

theorem caseB_cols_full (k : ℤ) :
    k ∈ betaY (μ.compose V) ↔
      (∃ y ∈ betaY (antitranspose V), k = y * μ.period + s) ∨
        (∃ q : ℕ, q ≤ span V ∧ ∃ c ∈ betaY μ.E, c < μ.period ∧ c ≠ s ∧
          ((q : ℤ) < span V ∨ c ≤ μ.width) ∧ k = q * μ.period + c) := by
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases hl hc hph hW
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hJA : IsConnectedSkew (antitranspose μ.E) := isConnectedSkew_antitranspose hJ
  have hAV : IsConnectedSkew (antitranspose V) := isConnectedSkew_antitranspose hV
  have hspan := MarkedInner.span_compose hV hl
  have hMsp : (span (antitranspose V) : ℤ) = span V := by rw [span_antitranspose]
  obtain ⟨hl', hc', hph', hW', hE, hp, hw⟩ := caseB_anti_data hl hc hph hW
  have hrowsA := ordinary_rows_iff hl' hc' hph' hW' hV k
  simp only [hp, hw, hE] at hrowsA
  have hcolsB := caseB_cols_iff hl hc hph hW hV k
  have hsY : s ∈ betaY μ.E := caseB_s_mem_betaY hl hc hph hW
  have hsnX : s ∉ betaX (antitranspose μ.E) := fun h => by
    rw [betaX_antitranspose_iff hJ (by omega) (by omega)] at h
    exact h hsY
  have hY := (ordinaryB_ends hl hc hph hW).2.2.2
  have hvnY : ∀ c, c ≠ s → (c : ℤ) ∈ betaY μ.E → c ≠ μ.width := fun c hcs hcY hcv => by
    have h1 : s < μ.width := lt_of_le_of_ne hsv (fun h => hcs (by omega))
    have := ((mem_betaY_iff_Yw hJ c).mp hcY).2.2
    have h3 := hY h1
    rw [hcv] at this
    omega
  constructor
  · intro hk
    rcases hcolsB.mp hk with h0 | ⟨h1, h2, h3⟩
    · refine Or.inr ⟨0, by omega, 0, zero_mem_betaY _, by omega, by omega,
        Or.inl (by have := span_pos hV; exact_mod_cast this), by rw [h0]; ring⟩
    · have hnc : ¬ ((∃ x ∈ betaX V, k = x * μ.period + s) ∨
          (∃ q : ℕ, q ≤ span V ∧ ∃ b ∈ betaX (antitranspose μ.E), b < μ.period ∧
            ((q : ℤ) < span V ∨ b ≤ μ.width) ∧ k = q * μ.period + b)) := by
        intro hh
        exact h3 (hrowsA.mpr hh)
      push Not at hnc
      obtain ⟨hn1, hn2⟩ := hnc
      set q := k / μ.period with hqdef
      set b := k % μ.period with hbdef
      have hkqb : k = q * μ.period + b := by
        rw [hqdef, hbdef]; linarith [Int.emod_def k μ.period, mul_comm μ.period (k / μ.period)]
      have hb0 : 0 ≤ b := Int.emod_nonneg _ (by omega)
      have hbr : b < μ.period := Int.emod_lt_of_pos _ (by omega)
      have hq0 : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
      have hqM : q ≤ span V := by
        by_contra hgt
        have : (span V + 1 : ℤ) * μ.period ≤ q * μ.period := by nlinarith
        rw [hspan] at h2
        nlinarith
      have hqc : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq0
      by_cases hbs : b = s
      · left
        have hqlt : q < span V := by
          rcases lt_or_eq_of_le hqM with h | h
          · exact h
          · exact absurd (show k = (span V : ℤ) * μ.period + s by rw [h, hbs] at hkqb; exact hkqb)
              (hn1 _ (by exact_mod_cast span_mem_betaX hV))
        refine ⟨q, ?_, by rw [hkqb, hbs]⟩
        by_cases hq00 : q = 0
        · rw [hq00]; exact zero_mem_betaY _
        · rw [betaY_antitranspose_iff hV (by omega) hqlt]
          intro hx
          exact hn1 q hx (by rw [hkqb, hbs])
      · right
        refine ⟨q.toNat, by omega, b, ?_, hbr, hbs, ?_, by rw [hqc]; exact hkqb⟩
        · by_contra hbY
          by_cases hb00 : b = 0
          · exact hbY (hb00 ▸ zero_mem_betaY _)
          · refine hn2 q.toNat (by omega) b
              ((betaX_antitranspose_iff hJ (by omega) (by omega)).mpr hbY) hbr ?_ (by rw [hqc]; exact hkqb)
            rcases lt_or_eq_of_le hqM with h | h
            · exact Or.inl (by omega)
            · right; rw [hspan] at h2; rw [h] at hkqb; linarith
        · rcases lt_or_eq_of_le hqM with h | h
          · exact Or.inl (by omega)
          · right; rw [hspan] at h2; rw [h] at hkqb; linarith
  · rintro (⟨y, hy, rfl⟩ | ⟨q, hqM, c, hcY, hcr, hcs, hcond, rfl⟩)
    · have hy0 := (mem_betaY_iff_Yw hAV y).mp hy
      rw [hMsp] at hy0
      refine hcolsB.mpr (Or.inr ⟨by nlinarith, by rw [hspan]; nlinarith, ?_⟩)
      intro hmem
      rcases hrowsA.mp hmem with ⟨x, hx, hxk⟩ | ⟨q, hq, b, hbX, hbr, -, hk⟩
      · have hyx := (block_eq_int (by omega) (by omega) (by omega) (by omega) (by omega)
          (show y * μ.period + s = x * μ.period + s from hxk)).1
        have hx1 := ((mem_betaX_iff_Xw hV x).mp hx).1
        by_cases hy00 : y = 0
        · omega
        · rw [betaY_antitranspose_iff hV (by omega) hy0.2.1] at hy
          exact hy (hyx ▸ hx)
      · have hbs := (block_eq_int (by omega) (by omega)
          (by have := ((mem_betaX_iff_Xw hJA b).mp hbX).1; omega) (by omega) hbr
          (show y * μ.period + s = (q : ℤ) * μ.period + b from hk)).2
        exact hsnX (hbs ▸ hbX)
    · by_cases hk0 : (q : ℤ) * μ.period + c = 0
      · exact hcolsB.mpr (Or.inl hk0)
      have hc0 := ((mem_betaY_iff_Yw hJ c).mp hcY).1
      have hkpos : 1 ≤ (q : ℤ) * μ.period + c := by
        have : 0 ≤ (q : ℤ) * μ.period + c := by positivity
        omega
      have hcv := hvnY c hcs hcY
      refine hcolsB.mpr (Or.inr ⟨hkpos, ?_, ?_⟩)
      · rw [hspan]
        have hq' : (q : ℤ) ≤ span V := by exact_mod_cast hqM
        rcases hcond with h | h
        · nlinarith
        · nlinarith [lt_of_le_of_ne h hcv]
      · intro hmem
        rcases hrowsA.mp hmem with ⟨x, hx, hxk⟩ | ⟨q', hq, b, hbX, hbr, -, hk⟩
        · have := (block_eq_int (by omega) (by omega) (by omega) (by omega) (by omega)
            (show (q : ℤ) * μ.period + c = x * μ.period + s from hxk)).2
          exact hcs this
        · have hbc := (block_eq_int (by omega) hc0
            (by have := ((mem_betaX_iff_Xw hJA b).mp hbX).1; omega) hcr hbr
            (show (q : ℤ) * μ.period + c = (q' : ℤ) * μ.period + b from hk)).2
          have hb1 := ((mem_betaX_iff_Xw hJA b).mp hbX).1
          rw [betaX_antitranspose_iff hJ hb1 (by omega)] at hbX
          exact hbX (hbc ▸ hcY)

end FullB

section SourceListB

variable {L : LandingData}

/-- **The listings of an actual case-(b) source.**  For a first factor `V₀` of span `M`, the rows of
`μ ∘ V₀` are listed injectively by the coarse rows `x r + t` of the antitranspose `V₀†` and the
retained fixed rows `q r + B₀ b`, and its columns by `y r + s` of `V₀†` and `q r + C₀ c`.  This is
`ordinary_source_listing` for the phase pair `(t, s)` and the coarse profile `V₀†`. -/
theorem ordinary_source_listingB (hc : L.μ.case = .b) {s t : ℕ}
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀)
    (hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x)
    (hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase s ↔ ∃ c, C₀ c = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) {V₀ : Diagram} (hV₀ : IsConnectedSkew V₀)
    (hM : span V₀ = L.M) :
    Function.Injective (colVal (fun l => natZeta (cellProfile (antitranspose V₀)).2 l * r + s)
      (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2)) ∧
    ∃ eR eC : Fin ((cellProfile (L.μ.compose V₀)).1 + 1) ≃
        Fin ((cellProfile (antitranspose V₀)).1 + 1) ⊕ FixIdx L.M v B₀,
      (∀ i, ((Sum.elim (fun i => natXi (cellProfile (antitranspose V₀)).2 i * r + t)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + B₀ q.1.2) (eR i) : ℕ) : ℤ)
          = (cellProfile (L.μ.compose V₀)).2.xi i) ∧
      (∀ j, ((Sum.elim (fun l => natZeta (cellProfile (antitranspose V₀)).2 l * r + s)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) (eC j) : ℕ) : ℤ)
          = (cellProfile (L.μ.compose V₀)).2.zeta j) := by
  classical
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases L.legal hc hph hW
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hr1 := (period_span L.legal).1
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have hAV : IsConnectedSkew (antitranspose V₀) := isConnectedSkew_antitranspose hV₀
  have hrspan : (r : ℤ) ≤ span L.μ.E := by have := (period_span L.legal).2; omega
  have hBr : ∀ b, B₀ b < r ∧ 1 ≤ B₀ b ∧ ((B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E := fun b =>
    (mem_mixRowSet_iff hE hrspan).mp ((hBset _).mpr ⟨b, rfl⟩)
  have hCr : ∀ c, C₀ c ≠ s ∧ C₀ c < r ∧ ((C₀ c : ℕ) : ℤ) ∈ betaY L.μ.E := fun c => by
    have h := (hCset _).mpr ⟨c, rfl⟩
    rw [Finset.mem_erase, mem_nativeColSet_iff hE (by omega) hrspan] at h
    exact ⟨h.1, h.2⟩
  have htX : ((t : ℕ) : ℤ) ∉ betaX L.μ.E := fun h => by
    have := ((mem_betaX_iff_Xw hE _).mp h).2.2
    have h2 := (ordinaryB_slots L.legal hc hph hW).2.1
    omega
  set P := (cellProfile (antitranspose V₀)).2
  set PF := (cellProfile (L.μ.compose V₀)).2
  have hsr : s < r := by omega
  have htr : t < r := by omega
  have hfixinj : ∀ (B : Fin k' → ℕ), Function.Injective B → (∀ b, B b < r) →
      ∀ q q' : FixIdx L.M v B₀, q.1.1.val * r + B q.1.2 = q'.1.1.val * r + B q'.1.2 → q = q' := by
    intro B hB hBlt q q' h
    obtain ⟨h1, h2⟩ := block_eq (hBlt _) (hBlt _) h
    exact Subtype.ext (Prod.ext (Fin.ext h1) (hB h2))
  set fR : Fin ((cellProfile (antitranspose V₀)).1 + 1) ⊕ FixIdx L.M v B₀ → ℕ :=
    Sum.elim (fun i => natXi P i * r + t) (fun q : FixIdx L.M v B₀ => q.1.1.val * r + B₀ q.1.2)
  set fC : Fin ((cellProfile (antitranspose V₀)).1 + 1) ⊕ FixIdx L.M v B₀ → ℕ :=
    Sum.elim (fun l => natZeta P l * r + s) (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2)
  have hRinj : Function.Injective fR := by
    rintro (i | q) (i' | q') h <;> simp only [fR, Sum.elim_inl, Sum.elim_inr] at h
    · rw [natXi_injective P (block_eq htr htr h).1]
    · exact absurd ((block_eq htr (hBr _).1 h).2 ▸ (hBr q'.1.2).2.2) htX
    · exact absurd ((block_eq (hBr _).1 htr h).2 ▸ (hBr q.1.2).2.2) htX
    · rw [hfixinj B₀ hBinj (fun b => (hBr b).1) q q' h]
  have hCinj' : Function.Injective fC := by
    rintro (i | q) (i' | q') h <;> simp only [fC, Sum.elim_inl, Sum.elim_inr] at h
    · rw [natZeta_injective P (block_eq hsr hsr h).1]
    · exact absurd (block_eq hsr (hCr _).2.1 h).2.symm (hCr q'.1.2).1
    · exact absurd (block_eq (hCr _).2.1 hsr h).2 (hCr q.1.2).1
    · rw [hfixinj C₀ hCinj (fun b => (hCr b).2.1) q q' h]
  refine ⟨hCinj', ?_⟩
  have hFR := fun k => caseB_rows_full L.legal hc hph hW hV₀ k
  have hFC := fun k => caseB_cols_full L.legal hc hph hW hV₀ k
  have hMA : span (antitranspose V₀) = L.M := by rw [span_antitranspose, hM]
  rw [← hr, ← hv, hM] at hFR hFC
  obtain ⟨eR, hER⟩ := exists_equiv_of_image PF.xi fR PF.xi_strictAnti.injective hRinj
    fun k => by
      rw [← Endpoints.mem_betaX_iff, hFR]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, b, hb, hbr, hqb, rfl⟩)
        · obtain ⟨i, rfl⟩ := Endpoints.mem_betaX_iff.mp hx
          exact ⟨.inl i, by simp only [fR, Sum.elim_inl]; push_cast; rw [natXi_eq]⟩
        · have hb1 := ((mem_betaX_iff_Xw hE b).mp hb).1
          obtain ⟨c, hc'⟩ := (hBset b.toNat).mp ((mem_mixRowSet_iff hE hrspan).mpr
            ⟨by omega, by omega, by rwa [Int.toNat_of_nonneg (by omega)]⟩)
          refine ⟨.inr ⟨(⟨q, by omega⟩, c), ?_⟩, ?_⟩
          · rcases hqb with h | h
            · exact Or.inl (by simpa using h)
            · exact Or.inr (by rw [hc']; omega)
          · simp only [fR, Sum.elim_inr]; push_cast; rw [hc', Int.toNat_of_nonneg (by omega)]
      · rintro ⟨i | q, rfl⟩
        · exact Or.inl ⟨P.xi i, Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩, by
            simp only [fR, Sum.elim_inl]; push_cast; rw [natXi_eq]⟩
        · refine Or.inr ⟨q.1.1.val, by omega, B₀ q.1.2, (hBr _).2.2, by exact_mod_cast (hBr _).1,
            ?_, by simp only [fR, Sum.elim_inr]; push_cast; ring⟩
          rcases q.2 with h | h
          · exact Or.inl (by exact_mod_cast h)
          · exact Or.inr (by exact_mod_cast h)
  obtain ⟨eC, hEC⟩ := exists_equiv_of_image PF.zeta fC PF.zeta_strictAnti.injective hCinj'
    fun k => by
      rw [← Endpoints.mem_betaY_iff, hFC]
      constructor
      · rintro (⟨y, hy, rfl⟩ | ⟨q, hq, c, hc', hcr, hct, hqc, rfl⟩)
        · obtain ⟨l, rfl⟩ := Endpoints.mem_betaY_iff.mp hy
          exact ⟨.inl l, by simp only [fC, Sum.elim_inl]; push_cast; rw [natZeta_eq]⟩
        · have hc0 := ((mem_betaY_iff_Yw hE c).mp hc').1
          obtain ⟨c', hcc⟩ := (hCset c.toNat).mp (Finset.mem_erase.mpr ⟨by omega,
            (mem_nativeColSet_iff hE (by omega) hrspan).mpr
              ⟨by omega, by rwa [Int.toNat_of_nonneg hc0]⟩⟩)
          refine ⟨.inr ⟨(⟨q, by omega⟩, c'), ?_⟩, ?_⟩
          · rcases hqc with h | h
            · exact Or.inl (by simpa using h)
            · exact Or.inr ((hlo c').mpr (by rw [hcc]; omega))
          · simp only [fC, Sum.elim_inr]; push_cast; rw [hcc, Int.toNat_of_nonneg hc0]
      · rintro ⟨l | q, rfl⟩
        · exact Or.inl ⟨P.zeta l, Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩, by
            simp only [fC, Sum.elim_inl]; push_cast; rw [natZeta_eq]⟩
        · refine Or.inr ⟨q.1.1.val, by omega, C₀ q.1.2, (hCr _).2.2,
            by exact_mod_cast (hCr _).2.1, fun h => (hCr q.1.2).1 (by exact_mod_cast h), ?_,
            by simp only [fC, Sum.elim_inr]; push_cast; ring⟩
          rcases q.2 with h | h
          · exact Or.inl (by exact_mod_cast h)
          · exact Or.inr (by exact_mod_cast (hlo _).mp h)
  exact ⟨eR, eC, hER, hEC⟩

end SourceListB

end SkewRibbonRecognition.Comparison
