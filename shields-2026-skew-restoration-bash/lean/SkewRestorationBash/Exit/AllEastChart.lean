/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryBalancedChart

/-!
# The all-east spanning two-tail chart from the private stationarity

In the all-east two-tail sector with a spanning zero board, the extended diagram \(U\) of
`tts_allEast_word_package` is a calibrated overlap of the mate: its first window deletes the row
\(s'\) and its last window the column \(t'\).  Every calibrated overlap has the words of \(U\), and
at every interior pin the word of the mate is the word of \(U\) with the slot pair deleted.  The
private stationarity of the mate is then the only input of the chart.

The paper (`rs:spanning-zero`): "In both the separated and overlapping-tail cases the actual
assembled mark exists and satisfies I--IV as soon as the private words return literally
stationary; there is no cap-matching or head-return premise in this last consumer."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- Deleting the one position `e` from a bit list that carries `e`. -/
theorem ite_or_sub_single (P : Prop) [Decidable P] (c e : ℕ) (hP : c = e → ¬ P) :
    (if (P ∨ c = e) then (1 : ℤ) else 0) - (if c = e then 1 else 0) = if P then 1 else 0 := by
  by_cases h1 : P <;> by_cases h2 : c = e
  · exact absurd h1 (hP h2)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- **The calibrated overlap and the pin words of the all-east mate.** -/
theorem tts_allEast_calibration {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hz1 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) :
    (∃ (U : Diagram) (x y : ℤ), IsConnectedSkew U ∧ span U = χ.ω.width ∧
      0 < x ∧ x ≤ χ.ω.width ∧ 0 ≤ y ∧ y < χ.ω.width ∧
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y) ∧
    (∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y) := by
  classical
  obtain ⟨SX, SY, V, sx, tx, hV, hVs, hsx0, hsxw, htx0, htxw, hsxn, htxn, hVw, hH1, hH2, hH3⟩ :=
    tts_allEast_word_package hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1
  have hcalV : OrdinaryCapCalibratedWords H V (span χ.D) χ.ω.period.toNat χ.ω.width
      (sx : ℤ) (tx : ℤ) := by
    constructor
    · intro k hk0 hkw
      lift k to ℕ using hk0
      have hk : k ≤ χ.ω.width := by exact_mod_cast hkw
      obtain ⟨a1, a2⟩ := hH1 k hk
      obtain ⟨b1, b2⟩ := hVw k hk
      rw [a1, b1, a2, b2]
      refine ⟨?_, rfl⟩
      have := ite_or_sub_single ((k : ℤ) ∈ SX) k sx (fun h => by subst h; exact hsxn)
      simp only [Nat.cast_inj]
      exact this.symm
    · intro k hk0 hkw
      lift k to ℕ using hk0
      have hk : k ≤ χ.ω.width := by exact_mod_cast hkw
      obtain ⟨a1, a2⟩ := hH2 k hk
      obtain ⟨b1, b2⟩ := hVw k hk
      have e : ((span χ.D : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ) + (k : ℤ) =
          ((span χ.D * χ.ω.period.toNat + k : ℕ) : ℤ) := by push_cast; ring
      rw [e, a1, a2, b1, b2]
      refine ⟨rfl, ?_⟩
      have := ite_or_sub_single ((k : ℤ) ∈ SY) k tx (fun h => by subst h; exact htxn)
      simp only [Nat.cast_inj]
      exact this.symm
  constructor
  · exact ⟨V, (sx : ℤ), (tx : ℤ), hV, hVs, by exact_mod_cast hsx0, by exact_mod_cast hsxw.le,
      by positivity, by exact_mod_cast htxw, hcalV⟩
  · intro U x y hU hUs hcal
    let a : Fin (χ.ω.width + 1) := ⟨sx, by omega⟩
    let b : Fin (χ.ω.width + 1) := ⟨χ.ω.width - tx, by omega⟩
    have hb : (χ.ω.width : ℤ) - (b.val : ℤ) = (tx : ℤ) := by
      change (χ.ω.width : ℤ) - ((χ.ω.width - tx : ℕ) : ℤ) = _
      rw [Nat.cast_sub htxw.le]; ring
    have h' : ∀ k : ℤ, 0 ≤ k → k ≤ χ.ω.width →
        Xw H k = Xw V k - (if k = (a.val : ℤ) then 1 else 0) ∧ Yw H k = Yw V k :=
      fun k hk0 hkw => hcalV.1 k hk0 hkw
    have h'' : ∀ k : ℤ, 0 ≤ k → k ≤ χ.ω.width →
        Xw H ((span χ.D : ℤ) * χ.ω.period.toNat + k) = Xw V k ∧
        Yw H ((span χ.D : ℤ) * χ.ω.period.toNat + k) =
          Yw V k - (if k = (χ.ω.width : ℤ) - b.val then 1 else 0) := by
      intro k hk0 hkw
      rw [hb]
      exact hcalV.2 k hk0 hkw
    obtain ⟨hXY, hx, hy⟩ := calibration_unique hcal h' h''
    rw [hb] at hy
    have hx' : x = (sx : ℤ) := hx
    intro j hj hjM c hc0 hcw
    lift j to ℕ using hj.le
    lift c to ℕ using hc0
    have hj0 : 0 < j := by exact_mod_cast hj
    have hjM' : j < span χ.D := by exact_mod_cast hjM
    have hc' : c ≤ χ.ω.width := by exact_mod_cast hcw
    right
    obtain ⟨a1, a2⟩ := hH3 j hj0 hjM' c hc'
    obtain ⟨b1, b2⟩ := hVw c hc'
    obtain ⟨u1, u2⟩ := hXY (c : ℤ) (by positivity) hcw
    have e : (j : ℤ) * (χ.ω.period.toNat : ℤ) + (c : ℤ) =
        ((j * χ.ω.period.toNat + c : ℕ) : ℤ) := by push_cast; ring
    rw [e, a1, a2, u1, u2, b1, b2, hx', hy]
    refine ⟨?_, ?_⟩
    · have := ite_or_sub_single ((c : ℤ) ∈ SX) c sx (fun h => by subst h; exact hsxn)
      simp only [Nat.cast_inj]
      exact this.symm
    · have := ite_or_sub_single ((c : ℤ) ∈ SY) c tx (fun h => by subst h; exact htxn)
      simp only [Nat.cast_inj]
      exact this.symm

/-- **The chart of the all-east mate with a spanning zero board, from the private stationarity.**
Every interior pin of the source is zero in both readings, and `hpriv` is the single named input;
it is stated on `H`, `p` and `w` alone. -/
theorem tts_allEast_chart_of_private {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hz1 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false)
    (hpriv : OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) := by
  obtain ⟨hcal, hpins⟩ := tts_allEast_calibration hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1
  exact ordinary_chart_of_calibration_pin_private hχ hW hI hH hs hcal hpins hpriv

end SkewRestorationBash
