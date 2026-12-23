-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CellWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CellWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CellWords.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.BitsBetas
import SkewRibbonRecognition.Endpoints.ProfileBridge
import SkewRibbonRecognition.Endpoints.CapFlags

/-!
# Words of the cell diagram of a beta diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The cell diagram of a connected normalized beta diagram is the cell diagram of its profile.  Its
boundary words at the internal positions are the membership indicators of the two beta lists, so the
`betaWord` of the beta diagram is the pair of words of its cells.  Two connected diagrams with equal
span and equal internal words have the same southwest normalization.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Comparison

variable {n : ℕ}

theorem betaCells_betaDiagramOf (P : Profile n) : betaCells (betaDiagramOf P) = P.cells := rfl

theorem betaCells_eq_cells (D : BetaDiagram (n + 1)) (hN : IsNorm D) (hc : D.Connected) :
    betaCells D = (profileOfConnected D hN hc).cells := by
  conv_lhs => rw [← betaDiagramOf_profileOfConnected D hN hc]
  exact betaCells_betaDiagramOf _

theorem betaCells_connected (D : BetaDiagram (n + 1)) (hN : IsNorm D) (hc : D.Connected) :
    IsConnectedSkew (betaCells D) := by
  rw [betaCells_eq_cells D hN hc]; exact (profileOfConnected D hN hc).isConnectedSkew_cells

theorem span_betaCells (D : BetaDiagram (n + 1)) (hN : IsNorm D) (hc : D.Connected) :
    (span (betaCells D) : ℤ) = D.row 0 := by
  rw [betaCells_eq_cells D hN hc, Profile.span_cells]
  have := congrArg (fun x => x.row 0) (betaDiagramOf_profileOfConnected D hN hc)
  simpa [betaDiagramOf] using this

theorem minContent_betaCells (D : BetaDiagram (n + 1)) (hN : IsNorm D) (hc : D.Connected) :
    minContent (betaCells D) = 0 := by
  rw [betaCells_eq_cells D hN hc]
  exact SkewClassInflation.Profile.minContent_profileCells
    (SkewClassInflation.ofGluingProfile (profileOfConnected D hN hc))

open Classical in
theorem wordB_cells (P : Profile n) {k : ℤ} (h1 : 1 ≤ k) (h2 : k < P.xi 0) :
    SkewGluing.wordB P.cells k = if ∃ i, P.xi i = k then 1 else 0 := by
  have hmin : minContent P.cells = 0 :=
    SkewClassInflation.Profile.minContent_profileCells (SkewClassInflation.ofGluingProfile P)
  have h3 := SkewClassInflation.Profile.bitB_profileCells
    (SkewClassInflation.ofGluingProfile P) h1 h2
  unfold SkewGluing.wordB
  rw [hmin, zero_add]
  exact h3

open Classical in
theorem wordA_cells (P : Profile n) {k : ℤ} (h1 : 1 ≤ k) (h2 : k < P.xi 0) :
    SkewGluing.wordA P.cells k = if ∃ i, P.zeta i = k then 1 else 0 := by
  have hmin : minContent P.cells = 0 :=
    SkewClassInflation.Profile.minContent_profileCells (SkewClassInflation.ofGluingProfile P)
  have h3 := SkewClassInflation.Profile.bitA_profileCells
    (SkewClassInflation.ofGluingProfile P) h1 h2
  unfold SkewGluing.wordA
  rw [hmin, zero_add]
  exact h3

/-- The words of the cells of a connected normalized beta diagram are its `betaWord`. -/
theorem wordB_betaCells (D : BetaDiagram (n + 1)) (hN : IsNorm D) (hc : D.Connected) {k : ℤ}
    (h1 : 1 ≤ k) (h2 : k < D.row 0) :
    SkewGluing.wordB (betaCells D) k = (betaWord D k).2 := by
  have e := congrArg (fun x => x.row) (betaDiagramOf_profileOfConnected D hN hc)
  have e0 : (profileOfConnected D hN hc).xi 0 = D.row 0 := congrFun e 0
  rw [betaCells_eq_cells D hN hc, wordB_cells _ h1 (by omega)]
  unfold betaWord
  have ee : ∀ i, (profileOfConnected D hN hc).xi i = D.row i := fun i => congrFun e i
  simp only [ee]

theorem wordA_betaCells (D : BetaDiagram (n + 1)) (hN : IsNorm D) (hc : D.Connected) {k : ℤ}
    (h1 : 1 ≤ k) (h2 : k < D.row 0) :
    SkewGluing.wordA (betaCells D) k = (betaWord D k).1 := by
  have e := congrArg (fun x => x.row) (betaDiagramOf_profileOfConnected D hN hc)
  have e0 : (profileOfConnected D hN hc).xi 0 = D.row 0 := congrFun e 0
  have e' := congrArg (fun x => x.col) (betaDiagramOf_profileOfConnected D hN hc)
  rw [betaCells_eq_cells D hN hc, wordA_cells _ h1 (by omega)]
  unfold betaWord
  have ee : ∀ i, (profileOfConnected D hN hc).zeta i = D.col i := fun i => congrFun e' i
  simp only [ee]

/-- Connected diagrams of equal span with equal internal words have equal normalizations. -/
theorem normalize_eq_of_words {C₁ C₂ : Diagram} (h₁ : IsConnectedSkew C₁) (h₂ : IsConnectedSkew C₂)
    (hN : span C₁ = span C₂)
    (hA : ∀ k : ℤ, 1 ≤ k → k < span C₁ → SkewGluing.wordA C₁ k = SkewGluing.wordA C₂ k)
    (hB : ∀ k : ℤ, 1 ≤ k → k < span C₁ → SkewGluing.wordB C₁ k = SkewGluing.wordB C₂ k) :
    normalize C₁ = normalize C₂ := by
  obtain ⟨v, hv⟩ := eq_translate_of_bits h₁ h₂ hN
    (fun k hk1 hk2 => hA k (by exact_mod_cast hk1) (by exact_mod_cast hk2))
    (fun k hk1 hk2 => hB k (by exact_mod_cast hk1) (by exact_mod_cast hk2))
  rw [hv, normalize_translate h₁.2.1]

theorem normalize_normalize {X : Diagram} (hne : X.Nonempty) :
    normalize (normalize X) = normalize X :=
  normalize_translate hne (-(sw X))

theorem normalize_contentWindow {D : Diagram} {lo hi : ℤ}
    (hc : IsConnectedSkew (contentWindow D lo hi)) :
    normalize (contentWindow D lo hi) = contentWindow D lo hi := by
  unfold contentWindow at hc ⊢
  set X := (normalize D).filter fun x => lo ≤ content x ∧ content x ≤ hi with hX
  have hne : X.Nonempty := by
    have := hc.2.1
    unfold SkewGluing.normalize SkewGluing.translate at this
    exact Finset.image_nonempty.mp this
  exact normalize_normalize hne

open SkewRibbonRecognition.Comparison in
/-- Two content windows of connected diagrams with the same words on the window are equal. -/
theorem contentWindow_eq_of_words {Z Y : Diagram} {lo hi lo' hi' : ℤ}
    (hZ : IsConnectedSkew Z) (hY : IsConnectedSkew Y)
    (h0 : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi < (span Z : ℤ))
    (hl : heightAt Z lo = 1) (hh : heightAt Z hi = 1)
    (h0' : 0 ≤ lo') (hle' : lo' ≤ hi') (hhi' : hi' < (span Y : ℤ))
    (hl' : heightAt Y lo' = 1) (hh' : heightAt Y hi' = 1) (hlen : hi - lo = hi' - lo')
    (hA : ∀ k : ℤ, 1 ≤ k → k ≤ hi - lo → SkewGluing.wordA Z (lo + k) = SkewGluing.wordA Y (lo' + k))
    (hB : ∀ k : ℤ, 1 ≤ k → k ≤ hi - lo → SkewGluing.wordB Z (lo + k) = SkewGluing.wordB Y (lo' + k)) :
    contentWindow Z lo hi = contentWindow Y lo' hi' := by
  have c1 := contentWindow_connected hZ h0 hle hhi hl hh
  have c2 := contentWindow_connected hY h0' hle' hhi' hl' hh'
  have n1 := normalize_contentWindow c1.1
  have n2 := normalize_contentWindow c2.1
  have hsp : span (contentWindow Z lo hi) = span (contentWindow Y lo' hi') := by
    have : (span (contentWindow Z lo hi) : ℤ) = span (contentWindow Y lo' hi') := by
      rw [c1.2, c2.2]; omega
    exact_mod_cast this
  have := normalize_eq_of_words c1.1 c2.1 hsp
    (fun k hk1 hk2 => by
      rw [wordA_contentWindow hZ h0 hle hhi hl hh hk1 (by rw [c1.2] at hk2; omega),
        wordA_contentWindow hY h0' hle' hhi' hl' hh' hk1 (by rw [c1.2] at hk2; omega)]
      exact hA k hk1 (by rw [c1.2] at hk2; omega))
    (fun k hk1 hk2 => by
      rw [wordB_contentWindow hZ h0 hle hhi hl hh hk1 (by rw [c1.2] at hk2; omega),
        wordB_contentWindow hY h0' hle' hhi' hl' hh' hk1 (by rw [c1.2] at hk2; omega)]
      exact hB k hk1 (by rw [c1.2] at hk2; omega))
  rw [n1, n2] at this
  exact this

end SkewRibbonRecognition.Endpoints
