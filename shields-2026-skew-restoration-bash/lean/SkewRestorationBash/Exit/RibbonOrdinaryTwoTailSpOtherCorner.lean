/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZPole
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceCorners

/-!
# The non-live head of a mixed pin carries the pole of the spanning zero board

At a pin where the two source bits differ, the source pair has exactly one head occupied at the
root of the spanning zero board.  The mate's pair has the same sum, so exactly one of its heads is
occupied there.  A head whose corner is the live pole is regular at that root, so the other head is
the occupied one and its corner is the pole of the zero board.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The other corner.** -/
theorem tts_other_corner {F H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew F) (hNF : span F = N + 1) (hNH : span H = N + 1)
    {k : ℕ} (hk : 0 < k) (hkM : k < span χ.D)
    (hdiff : ordinarySourceLiveBit χ.D k ≠ ordinarySourceLiveBit (rotate χ.D) k)
    (αW αZ : markedCapLowerField χ.ω.width)
    (hαW : noTailTopEval χ.ω.width (X - C αW) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hαZ : noTailTopEval χ.ω.width (X - C αZ) =
      noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)
    (σ : Bool)
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
      (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αW))⁻¹) :
    oneTailBand (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat χ.ω.width k 0
      (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hJ : k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have hcF := (by simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega) :
    HasPhysicalSquareCutBefore F (χ.ω.width + 1))
  have hcFr := (by simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega) :
    HasPhysicalSquareCutBefore (rotate F) (χ.ω.width + 1))
  have hcH := (by simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega) :
    HasPhysicalSquareCutBefore H (χ.ω.width + 1))
  have hcHr := (by simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega) :
    HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
  -- the four heads at the root of the zero board
  obtain ⟨Pf, Vf, hPf, hVf, dVf⟩ := tts_head_dichotomy (oneTailOriginalRead H hH hNH false) hN hw0
    hpw (by simpa [oneTailOriginalRead] using cH) hk hkM
    (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hcH)) αZ hJ
  obtain ⟨Pt, Vt, hPt, hVt, dVt⟩ := tts_head_dichotomy (oneTailOriginalRead H hH hNH true) hN hw0
    hpw (by simpa [oneTailOriginalRead] using cHr) hk hkM
    (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hcHr)) αZ hJ
  obtain ⟨Sf, Wf, hSf, hWf, dWf⟩ := tts_head_dichotomy (oneTailOriginalRead F hF hNF false) hN hw0
    hpw (by simpa [oneTailOriginalRead] using cF) hk hkM
    (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hcF)) αZ hJ
  obtain ⟨St, Wt, hSt, hWt, dWt⟩ := tts_head_dichotomy (oneTailOriginalRead F hF hNF true) hN hw0
    hpw (by simpa [oneTailOriginalRead] using cFr) hk hkM
    (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hcFr)) αZ hJ
  -- the sum of the physical heads
  have hpair := ordinary_one_tail_original_band_pair hF hH hEq hNF hNH hN hpw hkM
  dsimp only at hpair
  have hsum : Pf + Pt = Sf + St := by
    have e1 : (Pf + Pt).map positiveRawEmbedding =
        Pf.map positiveRawEmbedding + Pt.map positiveRawEmbedding :=
      Matrix.map_add _ (fun a b => map_add _ a b) _ _
    have e2 : (Sf + St).map positiveRawEmbedding =
        Sf.map positiveRawEmbedding + St.map positiveRawEmbedding :=
      Matrix.map_add _ (fun a b => map_add _ a b) _ _
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change (Pf + Pt).map positiveRawEmbedding = (Sf + St).map positiveRawEmbedding
    rw [e1, e2, hPf, hPt, hSf, hSt]
    exact hpair
  -- the pole of the mark differs from the pole of the zero board
  have hne : -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ ≠
      -(noTailTopEval χ.ω.width (X - C αW))⁻¹ := by
    rw [hαZ]
    exact tts_zero_corner_ne_live hω hχ.1.1 hHH hp hph hTT αW hαW
  have hvals := tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hk hkM
  -- classify each head: regular iff corner differs from the pole of the zero board
  have cls (V : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) (markedCapLowerField χ.ω.width))
      (c : CohField)
      (d : (V = 0 ∧ c ≠ -(noTailTopEval χ.ω.width (X - C αZ))⁻¹) ∨
        (V 0 (Fin.last χ.ω.width) = -1 ∧ c = -(noTailTopEval χ.ω.width (X - C αZ))⁻¹)) :
      (V = 0 ∨ V 0 (Fin.last χ.ω.width) = -1) ∧
        (V = 0 ↔ c ≠ -(noTailTopEval χ.ω.width (X - C αZ))⁻¹) := by
    rcases d with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, ⟨fun _ => h2, fun _ => h1⟩⟩
    · refine ⟨Or.inr h1, ⟨fun hV => ?_, fun hc => absurd h2 hc⟩⟩
      rw [hV] at h1; simp at h1
  obtain ⟨a₁, e₁⟩ := cls Vf _ dVf
  obtain ⟨a₂, e₂⟩ := cls Vt _ dVt
  obtain ⟨b₁, f₁⟩ := cls Wf _ dWf
  obtain ⟨b₂, f₂⟩ := cls Wt _ dWt
  have hcount := tts_occupied_count Vf Vt Wf Wt αZ hw0 hsum hVf hVt hWf hWt a₁ a₂ b₁ b₂
  -- the source side: exactly one occupied head
  have hsrc : ((if Wf = 0 then 0 else 1) + (if Wt = 0 then 0 else 1) : ℕ) = 1 := by
    obtain ⟨hv0, hv1⟩ := hvals
    have hWfz : Wf = 0 ↔ ordinarySourceLiveBit χ.D k = true := by
      rw [f₁, hv0]
      cases hb : ordinarySourceLiveBit χ.D k
      · constructor
        · intro h; exfalso; apply h; rw [if_neg (by simp), hαZ]
        · intro h; exact absurd h (by simp)
      · constructor
        · intro _; rfl
        · intro _; rw [if_pos rfl, ← hαW]; exact hne.symm
    have hWtz : Wt = 0 ↔ ordinarySourceLiveBit (rotate χ.D) k = true := by
      rw [f₂, hv1]
      cases hb : ordinarySourceLiveBit (rotate χ.D) k
      · constructor
        · intro h; exfalso; apply h; rw [if_neg (by simp), hαZ]
        · intro h; exact absurd h (by simp)
      · constructor
        · intro _; rfl
        · intro _; rw [if_pos rfl, ← hαW]; exact hne.symm
    by_cases h1 : ordinarySourceLiveBit χ.D k = true
    · have h2 : ordinarySourceLiveBit (rotate χ.D) k = false := by
        cases hb : ordinarySourceLiveBit (rotate χ.D) k
        · rfl
        · exact absurd (h1.trans hb.symm) hdiff
      have : Wf = 0 := hWfz.mpr h1
      have : ¬ Wt = 0 := fun h => by simp [hWtz.mp h] at h2
      simp [*]
    · have h1' : ordinarySourceLiveBit χ.D k = false := by simpa using h1
      have h2 : ordinarySourceLiveBit (rotate χ.D) k = true := by
        cases hb : ordinarySourceLiveBit (rotate χ.D) k
        · exact absurd (h1'.trans hb.symm) hdiff
        · rfl
      have : Wt = 0 := hWtz.mpr h2
      have : ¬ Wf = 0 := fun h => by simp [hWfz.mp h] at h1'
      simp [*]
  rw [hsrc] at hcount
  -- the live head of the mate is regular at the root of the zero board
  have hreg : ∀ τ : Bool, oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat
      χ.ω.width k 0 (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αW))⁻¹ →
      (τ = false → Vf = 0) ∧ (τ = true → Vt = 0) := by
    intro τ hτ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; exact e₁.mpr (by rw [hτ]; exact hne.symm)
    · subst h; exact e₂.mpr (by rw [hτ]; exact hne.symm)
  cases σ
  · have hVf0 : Vf = 0 := (hreg false hlive).1 rfl
    have hVt0 : ¬ Vt = 0 := by
      intro h; rw [hVf0, h] at hcount; simp at hcount
    have hc : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by
      by_contra h; exact hVt0 (e₂.mpr h)
    rw [hαZ] at hc
    simpa using hc
  · have hVt0 : Vt = 0 := (hreg true hlive).2 rfl
    have hVf0 : ¬ Vf = 0 := by
      intro h; rw [hVt0, h] at hcount; simp at hcount
    have hc : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by
      by_contra h; exact hVf0 (e₁.mpr h)
    rw [hαZ] at hc
    simpa using hc

end SkewRestorationBash
