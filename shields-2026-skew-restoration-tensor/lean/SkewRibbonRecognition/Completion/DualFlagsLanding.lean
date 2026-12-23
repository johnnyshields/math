-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/DualFlagsLanding.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/DualFlagsLanding.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/DualFlagsLanding.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.DualFlagsAssembly
import SkewRibbonRecognition.Completion.WholeAntitranspose

/-!
# The dual left-record flags at the antitranspose landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:P-borders`.  For an
ordinary landing `L` (case `(a)`, phases `(s, t)`) the antitranspose `L' = L.anti` is a case-`(b)`
landing with the same phases, numerator phase `t` and erased column `s`.  `dualLeftRecordFlags_of_landing`
assembles `DualLeftRecordFlags` for the neutral dual alphabet
`h† = chartAlphabet (landingNeutralP L') (landingBaseG L' t s)` on the native lists of `L'`, mark set
`W = {t} ∪ (A ∩ [0, v])` and `κ = -1 / cf (r + t)`, from two named inputs about the dual left
coframe `cf` at `h†`:

* `hcfY`: `cf` kills every column `y ≠ 0` of `Y†`;
* `hcf0`: `cf (r + t) ≠ 0`.

Everything else (the lists, the row partition, the columns, the block determinant, the right null
vector) is proved.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {L : LandingData}

/-- The neutral alphabet of the antitranspose landing. -/
noncomputable def dualAlphabet (hW : L.μ.W.Nonempty) (s t : ℕ) : ℤ → CoordField (LandingCoords (L.anti hW)) :=
  chartAlphabet (landingNeutralP (L.anti hW)) (landingBaseG (L.anti hW) t s)

theorem anti_facts (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) {s t : ℕ}
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) :
    (L.anti hW).μ.case = .b ∧ (L.anti hW).μ.IsPhases (s : ℤ) (t : ℤ) ∧
      (L.anti hW).μ.W.Nonempty ∧ (L.anti hW).μ.E = antitranspose L.μ.E ∧
      (L.anti hW).μ.period = L.μ.period ∧ (L.anti hW).μ.width = L.μ.width := by
  have hLN : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  refine ⟨?_, hLN.isPhases_anti hph, ?_, rfl, MarkedInner.period_anti L.μ,
    MarkedInner.width_anti L.μ⟩
  · show L.μ.anti.case = .b
    rw [MarkedInner.anti_case, hca]; rfl
  · show L.μ.anti.W.Nonempty
    rw [MarkedInner.anti_W]; exact hW.image _


section Columns

variable {L' : LandingData} {s t : ℕ} (hc : L'.μ.case = .b) (hph : L'.μ.IsPhases (s : ℤ) (t : ℤ))
  (hW : L'.μ.W.Nonempty)
include hc hph hW

theorem natCols_mem_betaY (c : Fin (landingRows L').card) :
    ((natCols L' s c : ℕ) : ℤ) ∈ betaY L'.μ.E := by
  have nl := natListFactsB' hc hph hW
  have h := (nl.hκ ((natCols L' s c : ℕ) : ℤ)).mpr ⟨c, rfl⟩
  have h2 := Finset.mem_erase.mp h
  exact (Finset.mem_filter.mp h2.2).1

theorem natCols_shift_mem_betaY (c : Fin (landingRows L').card)
    (hcv : (natCols L' s c : ℤ) ≤ L'.μ.width) :
    (L'.μ.period : ℤ) + (natCols L' s c : ℤ) ∈ betaY L'.μ.E := by
  have hl := L'.legal
  have hJ : IsConnectedSkew L'.μ.E := hl.1.1
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases hl hc hph hW
  obtain ⟨hYr, -, -, hYv⟩ := ordinaryB_ends hl hc hph hW
  have nl := natListFactsB' hc hph hW
  have hy := natCols_mem_betaY hc hph hW c
  have hyY := (mem_betaY_iff_Yw hJ _).mp hy
  have hne : ((natCols L' s c : ℕ) : ℤ) ≠ s := by
    have h := (nl.hκ ((natCols L' s c : ℕ) : ℤ)).mpr ⟨c, rfl⟩
    exact (Finset.mem_erase.mp h).1
  rw [mem_betaY_iff_Yw hJ]
  rcases Nat.eq_zero_or_pos (natCols L' s c) with h0 | hpos
  · rw [h0]
    refine ⟨by omega, by omega, ?_⟩
    simpa using hYr
  · have hlt : ((natCols L' s c : ℕ) : ℤ) < L'.μ.width := by
      rcases lt_or_eq_of_le hcv with h | h
      · exact h
      · exfalso
        have hsv' : (s : ℤ) < L'.μ.width := lt_of_le_of_ne hsv (fun hh => hne (by omega))
        have := hYv hsv'
        have h3 := hyY.2.2
        rw [h] at h3
        omega
    have hper := (ordinaryB_period hl hc hph hW (x := ((natCols L' s c : ℕ) : ℤ)) (by omega)
      (by omega)).1 hne
    refine ⟨by omega, by omega, ?_⟩
    rw [← hper]; exact hyY.2.2

end Columns


set_option maxHeartbeats 1600000 in
-- the coordinate field of the antitranspose landing is elaborated several times
theorem dualLeftRecordFlags_of_landing (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) {s t : ℕ}
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (cf : ℤ → CoordField (LandingCoords (L.anti hW)))
    (hcfY : ∀ y ∈ betaY (L.anti hW).μ.E, y ≠ 0 →
      ∑ x ∈ betaX (L.anti hW).μ.E, cf x * dualAlphabet hW s t (x - y) = 0)
    (hcf0 : cf ((((L.anti hW).μ.period.toNat : ℕ) : ℤ) + t) ≠ 0) :
    DualLeftRecordFlags (dualAlphabet hW s t) (L.anti hW).μ.period.toNat (t : ℤ)
      ((L.anti hW).μ.width : ℤ) (fun b => ((natRows (L.anti hW) b : ℕ) : ℤ))
      (fun c => ((natCols (L.anti hW) s c : ℕ) : ℤ)) cf
      (insert (t : ℤ) ((Finset.univ.image fun b => ((natRows (L.anti hW) b : ℕ) : ℤ)).filter
        (fun w => w ≤ ((L.anti hW).μ.width : ℤ))))
      (-1 / cf ((((L.anti hW).μ.period.toNat : ℕ) : ℤ) + t)) := by
  classical
  obtain ⟨hc', hph', hW', hE, hp, hw⟩ := anti_facts hW hca hph
  have hl' : (L.anti hW).μ.IsLegal := (L.anti hW).legal
  have hJ' : IsConnectedSkew (L.anti hW).μ.E := hl'.1.1
  obtain ⟨hr1, hsp⟩ := period_span hl'
  have hnar := hl'.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases hl' hc' hph' hW'
  have hrz : ((((L.anti hW).μ.period.toNat : ℕ)) : ℤ) = (L.anti hW).μ.period := Int.toNat_of_nonneg (by omega)
  have nl := natListFactsB' hc' hph' hW'
  obtain ⟨-, -, -, hBt, -⟩ := ordinaryB_flags_of_lists hl' hc' hph' hW' hrz (v := (L.anti hW).μ.width) rfl
    (natRows (L.anti hW)) (natCols (L.anti hW) s) nl.hρ nl.hκ
  have hBinj : Function.Injective (fun b => ((natRows (L.anti hW) b : ℕ) : ℤ)) := fun a b h => by
    have h' : ((natRows (L.anti hW) a : ℕ) : ℤ) = ((natRows (L.anti hW) b : ℕ) : ℤ) := h
    exact nl.hBinj (by exact_mod_cast h')
  -- the row partition
  obtain ⟨A, Bs, hA, hBs, hd1, hd2, hX⟩ := dual_rows_partition L.legal hW hca hph
  have himg := natRows_image (L.anti hW) nl.hBset
  have hA' : A = Finset.univ.image (fun b => ((natRows (L.anti hW) b : ℕ) : ℤ)) := by
    rw [himg, hA]; rw [hE, hp]
  have htA : (t : ℤ) ∉ A := by
    rw [hA']
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun b hb => hBt b (by exact_mod_cast hb)
  have hsums := partition_sums (K := CoordField (LandingCoords (L.anti hW)))
    (fun b => ((natRows (L.anti hW) b : ℕ) : ℤ)) hBinj (L.μ.period : ℤ) (L.μ.width : ℤ) (t : ℤ) A Bs
    (betaX (L.anti hW).μ.E) hA' (by rw [hBs]) hd1 hd2 (by rw [hE]; exact hX) htA
  refine dualLeftRecordFlags_of_relations (dualAlphabet hW s t) (fun n hn => by
      unfold dualAlphabet chartAlphabet; simp [hn]) (L.anti hW).μ.period.toNat (by omega) (t : ℤ)
    ((L.anti hW).μ.width : ℤ) (by positivity) (by omega) _ _ ?_ cf (baseGZ (L.anti hW) t s) _ (betaX (L.anti hW).μ.E)
    (betaY (L.anti hW).μ.E) _ ?_ ?_ ?_ ?_ ?_ (zero_mem_betaY _) ?_ ?_ hcfY ?_ ?_
  · have e : dualAlphabet hW s t = alphabet ((landingNeutralP (L.anti hW) :
        PowerSeries (CoordField (LandingCoords (L.anti hW)))) *
        landingBaseGinv (L := L.anti hW) t s) := by
      funext n
      unfold dualAlphabet chartAlphabet alphabet landingBaseGinv
      by_cases h : n < 0
      · simp [h]
      · simp [h]
    rw [e]
    exact blockZero_det_ne_zero_caseB hc' hph' hW' t 0 (L.anti hW).μ.period.toNat
      (L.anti hW).μ.width hrz rfl (natRows (L.anti hW)) (natCols (L.anti hW) s) nl.hBinj nl.hCinj
      nl.hρ nl.hκ nl.hlo
  · intro f
    have := (hsums f).2
    rw [hA'] at this
    rw [hw]
    exact this
  · exact div_mul_cancel₀ _ hcf0
  · intro f
    have := (hsums f).1
    rw [hA'] at this
    rw [hrz, hp, hw]
    exact this
  · intro c; exact Int.natCast_nonneg _
  · intro b
    have := natRows_lt_period (L.anti hW) nl.hBset b
    exact_mod_cast this
  · intro c; exact natCols_mem_betaY hc' hph' hW' c
  · intro c hc
    rw [hrz]
    exact natCols_shift_mem_betaY hc' hph' hW' c hc
  · intro x hx
    have hx0 : 0 ≤ x := by have := ((mem_betaX_iff_Xw hJ' x).mp hx).1; omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
    have hnm : ¬ (L.anti hW).μ.case.IsMixed := by rw [hc']; simp [AttachCase.IsMixed]
    exact neutral_right_null hnm t s (caseB_s_mem_betaY hl' hc' hph' hW') n hx (by omega)
  · have := baseG_zero_ne_zero_of_ne (L := L.anti hW) t s (by omega)
    simpa [baseGZ] using this

end SkewRibbonRecognition.Comparison
