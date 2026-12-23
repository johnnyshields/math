/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedLiveSourcePair
import SkewRestorationBash.Exit.MixedLiveCapReturn

/-!
# The caps of the mate at a live pin

`mixed_live_caps_at_pin` composes `mixed_live_pin_branch_data` (the two-heads residue data of the mate
windows at a live pin) with `mixed_live_caps_of_two` (the flags of the two mate caps when both heads
carry the pole): the heads `E σ` of the two mate windows are connected of span `w`, and the mate has one
cap with exactly the proper columns of its head and all its rows but one, the other with all rows and one
inserted column.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (span rowSet colSet)
open SkewRibbonPeriod (betaX betaY)

section PinCaps

variable {w : ℕ}

/-- **The caps of the mate at a live pin, with the dictionary between the heads and the window
components.** -/
theorem mixed_live_caps_at_pin {N M p : ℕ} {F H : Diagram} {χ : Chart}
    (hwid : χ.ω.width = w) (hF₀ : F = χ.ω.compose χ.D) (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) {s t : ℤ}
    (hph : χ.ω.IsPhases s t) (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hFTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hcut : HasPhysicalSquareCutBefore F (w + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (Ds D : Bool → NoTailRead N)
    (hDs : ∀ σ, IsConnectedSkew (Ds σ).diagram) (hD : ∀ σ, IsConnectedSkew (D σ).diagram)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (cutsS : ∀ σ, TtsPinCuts (Ds σ).diagram p w j)
    (cuts : ∀ σ, TtsPinCuts (D σ).diagram p w j)
    (cap : ∀ σ, OneTailActualCap (Ds σ).diagram w)
    (hDg : ∀ σ, (D σ).diagram = if σ then rotate H else H)
    (A : ∀ σ, OneTailActualCap (if σ then rotate H else H) w)
    {US U' : Bool → Diagram} (hUS : ∀ σ, IsConnectedSkew (US σ))
    (hU' : ∀ σ, IsConnectedSkew (U' σ))
    (hWc : IsConnectedSkew χ.ω.W) (hspUS : ∀ σ, span (US σ) = w) (hspU : ∀ σ, span (U' σ) = w)
    (hspW : span χ.ω.W = w) (hSS : ∀ σ, cellSchur (US σ) = cellSchur χ.ω.W)
    (hS : ∀ σ, cellSchur (U' σ) = cellSchur χ.ω.W)
    (hwordS : ∀ σ (k : ℕ), k ≤ w → Xw (Ds σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (US σ) k ∧
      Yw (Ds σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (US σ) k)
    (hword : ∀ σ (k : ℕ), k ≤ w → Xw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (U' σ) k ∧
      Yw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (U' σ) k)
    (hcapX : ∀ σ (x : ℕ), 1 ≤ x → x ≤ w → Xw (Ds σ).diagram (x : ℤ) = 1 →
      Xw (Ds σ).diagram ((j * p + x : ℕ) : ℤ) = 1)
    (hcapY : ∀ σ (y : ℕ), 1 ≤ y → y ≤ w → Yw (Ds σ).diagram ((j * p + y : ℕ) : ℤ) = 1 →
      Yw (Ds σ).diagram (y : ℤ) = 1)
    (α : markedCapLowerField w) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hband : oneTailBand (D false) p w j + oneTailBand (D true) p w j =
      oneTailBand (Ds false) p w j + oneTailBand (Ds true) p w j)
    :
    ∃ E : Bool → SkewCofactorIndependence.BetaDiagram ((cellProfile χ.ω.W).1 + 1),
      (∀ σ, (E σ).Connected) ∧ (∀ σ, span (E σ) = w) ∧
      (∀ σ, (∀ x : ℕ, x ∈ insert w (rowSet (E σ)) ↔ (x : ℤ) ∈ betaX (U' σ)) ∧
        (∀ y : ℕ, y ∈ insert 0 (colSet (E σ)) ↔ (y : ℤ) ∈ betaY (U' σ))) ∧
      ∃ τ : Bool,
        (((A τ).cols.map Fin.valEmbedding = colSet (E τ) ∧
          ∃ a ∈ insert w (rowSet (E τ)), a ∉ (A τ).rows.map Fin.valEmbedding ∧
            (A τ).rows.map Fin.valEmbedding = (insert w (rowSet (E τ))).erase a)) ∧
        (∃ u, u ∉ colSet (E (!τ)) ∧
          (A (!τ)).cols.map Fin.valEmbedding = insert u (colSet (E (!τ))) ∧
          (A (!τ)).rows.map Fin.valEmbedding = insert w (rowSet (E (!τ)))) := by
  subst hwid
  obtain ⟨S, E, R, Fpair, Hhead, v, hE, hEw, hS0, hCoe, hPair, hF2, hh, hv, hprod, hdict⟩ :=
    mixed_live_pin_branch_data_flags Ds D hDs hD hN hw hp hj hjM cutsS cuts cap hDg A hUS hU' hWc
      hspUS hspU hspW hSS hS hwordS hword hcapX hcapY α hα hband
  exact ⟨E, hE, hEw, hdict, mixed_live_caps_of_two hF₀ hχ hW hc hI hH hs hph hNF hNH hFTop hcut hcutr
    α A E hE hEw R S hS0 hCoe Fpair Hhead hPair (v false) (v true) hF2 (hh false) (hh true)
    (hv false) (hv true) (hprod false) (hprod true)⟩

end PinCaps

end SkewRestorationBash
