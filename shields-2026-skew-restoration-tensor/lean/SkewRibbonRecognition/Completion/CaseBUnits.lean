-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBUnits.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBUnits.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBUnits.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBFlags
import SkewRibbonRecognition.Comparison.OrdinaryPoint

/-!
# The fixed units of a case-(b) finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:killing`, the grade-zero fixed block of
a case-(b) ordinary finer.  Source: `ordinary_fixed_units` of `Comparison/OrdinaryPoint.lean`, whose
proof reads the case only through `t ∈ Y_J` and `t ≤ v` (`port_zero`) and then uses
`ordinary_counts` and `neutral_jt_det_ne_zero` at that phase; in case `(b)` the erased phase is `s`
with `s ∈ Y_J` (`caseB_s_mem_betaY`).  The statement is that of the case-(a) lemma with `t := s`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Polynomial
open scoped Matrix

section UnitsB

variable {L : LandingData}

theorem ordinaryB_fixed_units (hc : L.μ.case = .b) {s t : ℕ} (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hW : L.μ.W.Nonempty) (s₀ M r v : ℕ)
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) :
    IsUnit (fixedBlock (alphabet ((landingNeutralP L : PowerSeries
      (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ s)) r
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det ∧
    IsUnit (actualFixed ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
      landingBaseGinv (L := L) s₀ s) M r v B₀ C₀).det := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0', htv'⟩ := ordinaryB_phases L.legal hc hph hW
  have ht0 : 0 ≤ (s : ℤ) := by omega
  have htw : s ≤ L.μ.width := by omega
  have hmix : ¬ L.μ.case.IsMixed := by
    rw [hc]; simp [AttachCase.IsMixed]
  have htY : ((s : ℕ) : ℤ) ∈ betaY L.μ.E := caseB_s_mem_betaY L.legal hc hph hW
  have htv : s ≤ L.μ.width := htw
  have hBr : ∀ i, B₀ i < r := fun i => by
    have := (Finset.mem_filter.mp ((hρ _).mpr ⟨i, rfl⟩)).2; omega
  set H := (landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
    landingBaseGinv (L := L) s₀ s
  have hcard : (nativeCols L.μ (s : ℤ)).card = (nativeRows L.μ).card :=
    (ordinary_counts hJ hr1 (by omega) (mixed_heights hl).2.1 htY (by omega)).1
  have hcount : ∀ θ, ((nativeCols L.μ (s : ℤ)).filter (θ ≤ ·)).card ≤
      ((nativeRows L.μ).filter (θ ≤ ·)).card :=
    (ordinary_counts hJ hr1 (by omega) (mixed_heights hl).2.1 htY (by omega)).2
  have hBi : Function.Injective fun b => (B₀ b : ℤ) := fun x y h => hBinj (by simpa using h)
  have hCi : Function.Injective fun c => (C₀ c : ℤ) := fun x y h => hCinj (by simpa using h)
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have e : (PowerSeries.constantCoeff (R := CoordField (LandingCoords L))).mapMatrix
        (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))) =
        Matrix.of fun i j => alphabet H ((B₀ i : ℤ) - C₀ j) := by
      ext i j
      simp [fixedBlock, respSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [e]
    exact isUnit_iff_ne_zero.mpr (neutral_jt_det_ne_zero hr htY htv s₀ hmix
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (fun i => by have := hBr i; omega)
      (fun j => by positivity) hBi hCi hρ hκ hcount)
  · refine isUnit_iff_ne_zero.mpr (det_ne_zero_of_blocks _ (fun p q hpq => ?_) fun a => ?_)
    · simp only [actualFixed, Matrix.of_apply, hEntry]
      refine ite_eq_right fun h => absurd h ?_
      have h1 : p.1.1.val * r + r ≤ q.1.1.val * r := by
        have := Nat.mul_le_mul_right r (show p.1.1.val + 1 ≤ q.1.1.val from hpq)
        rwa [add_mul, one_mul] at this
      have := hBr p.1.2
      omega
    · set S := {p : FixIdx M v B₀ // p.1.1 = a}
      have hent : (Matrix.of fun (p q : S) => actualFixed H M r v B₀ C₀ p q) =
          Matrix.of fun (p q : S) => alphabet H ((B₀ p.1.1.2 : ℤ) - C₀ q.1.1.2) := by
        ext p q
        simp only [actualFixed, Matrix.of_apply, hEntry_eq_alphabet]
        rw [p.2, q.2]
        congr 1
        push_cast; ring
      rw [hent]
      have hρS : Function.Injective fun p : S => (B₀ p.1.1.2 : ℤ) := by
        intro p p' h
        have h2 : p.1.1.2 = p'.1.1.2 := hBinj (by simpa using h)
        exact Subtype.ext (Subtype.ext (Prod.ext (p.2.trans p'.2.symm) h2))
      have hκS : Function.Injective fun p : S => (C₀ p.1.1.2 : ℤ) := by
        intro p p' h
        have h2 : p.1.1.2 = p'.1.1.2 := hCinj (by simpa using h)
        exact Subtype.ext (Subtype.ext (Prod.ext (p.2.trans p'.2.symm) h2))
      by_cases haM : a.val < M
      · have mk : ∀ i : Fin k', ∃ p : S, p.1.1.2 = i := fun i =>
          ⟨⟨⟨(a, i), Or.inl haM⟩, rfl⟩, rfl⟩
        refine neutral_jt_det_ne_zero hr htY htv s₀ hmix _ _ (fun p => by
          have := hBr p.1.1.2; omega) (fun _ => by positivity) hρS hκS (R := nativeRows L.μ)
          (C := nativeCols L.μ (s : ℤ)) (fun y => ?_) (fun y => ?_) hcount
        · rw [hρ]
          constructor
          · rintro ⟨i, rfl⟩; obtain ⟨p, hp⟩ := mk i; exact ⟨p, by rw [hp]⟩
          · rintro ⟨p, rfl⟩; exact ⟨p.1.1.2, rfl⟩
        · rw [hκ]
          constructor
          · rintro ⟨i, rfl⟩; obtain ⟨p, hp⟩ := mk i; exact ⟨p, by rw [hp]⟩
          · rintro ⟨p, rfl⟩; exact ⟨p.1.1.2, rfl⟩
      · have haM' : a.val = M := by have := a.isLt; omega
        have hret : ∀ p : S, B₀ p.1.1.2 ≤ v := fun p => by
          have h := p.1.2
          simp only [Retained, p.2, haM', lt_self_iff_false, false_or] at h
          exact h
        have mk : ∀ i : Fin k', B₀ i ≤ v → ∃ p : S, p.1.1.2 = i := fun i hi =>
          ⟨⟨⟨(a, i), Or.inr hi⟩, rfl⟩, rfl⟩
        have hq1 : (1 : ℤ) ≤ (v : ℤ) + 1 := by omega
        have hqN : (v : ℤ) + 1 ≤ span L.μ.E := by omega
        have hq : hwd L.μ.E ((v : ℤ) + 1 - 1) = 1 := by
          rw [show (v : ℤ) + 1 - 1 = L.μ.width by omega]; exact (mixed_heights hl).1
        obtain ⟨-, hcnt⟩ := ordinary_counts hJ hq1 hqN hq htY (by omega)
        refine neutral_jt_det_ne_zero hr htY htv s₀ hmix _ _ (fun p => by
          have := hBr p.1.1.2; omega) (fun _ => by positivity) hρS hκS
          (R := (betaX L.μ.E).filter (· < (v : ℤ) + 1))
          (C := ((betaY L.μ.E).filter (· < (v : ℤ) + 1)).erase (s : ℤ)) (fun y => ?_)
          (fun y => ?_) hcnt
        · constructor
          · intro hy
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
            obtain ⟨i, hi⟩ := (hρ y).mp (Finset.mem_filter.mpr ⟨h1, by omega⟩)
            obtain ⟨p, hp⟩ := mk i (by omega)
            exact ⟨p, by rw [hp, hi]⟩
          · rintro ⟨p, rfl⟩
            have h := (hρ _).mpr ⟨p.1.1.2, rfl⟩
            have := hret p
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, by omega⟩
        · constructor
          · intro hy
            obtain ⟨hyt, hy2⟩ := Finset.mem_erase.mp hy
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy2
            obtain ⟨i, hi⟩ := (hκ y).mp
              (Finset.mem_erase.mpr ⟨hyt, Finset.mem_filter.mpr ⟨h1, by omega⟩⟩)
            obtain ⟨p, hp⟩ := mk i ((hlo i).mpr (by omega))
            exact ⟨p, by rw [hp, hi]⟩
          · rintro ⟨p, rfl⟩
            have h := Finset.mem_erase.mp ((hκ _).mpr ⟨p.1.1.2, rfl⟩)
            have := (hlo _).mp (hret p)
            exact Finset.mem_erase.mpr ⟨h.1, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp h.2).1, by omega⟩⟩

end UnitsB

end SkewRibbonRecognition.Comparison
