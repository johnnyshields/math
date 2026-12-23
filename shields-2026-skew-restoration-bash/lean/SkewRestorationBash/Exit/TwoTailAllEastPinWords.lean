/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailAllEastMate
import SkewRestorationBash.Exit.RowSetWords

/-!
# One word at every zero pin of the all-east mate

At every interior pin where both source bits are zero, the row word of the mate is the indicator
of the row list of its first true cap, and the column word is the indicator of the reflected row
list of the turned true cap.  Neither list depends on the pin, so every such pin of the mate
carries one and the same word: the single \(Z'\) of the paper.

The paper (`rs:spanning-zero`): "There is a single actual connected \(Z'\) with \(s_{Z'}=s_Z\),
such that every actual marked interior of \(H\) is literally \(Z'\) in its common forward frame
and \((Z')^*\) in the opposite frame."

Sorry-free.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowSet colSet)

/-- **The mate carries one word at every zero pin.**  For a pin `j` that is zero in both readings
of the source, the row word of the mate at `j * p + k` is the indicator of the first true cap's
rows, and its column word is the indicator of the reflected rows of the turned true cap. -/
theorem tts_allEast_pin_words {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = false)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = false) :
    ∀ k : ℕ, k ≤ χ.ω.width →
      (Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔
        k ∈ (OneTailActualCap.ofCut H χ.ω.width hd₀).rows.map Fin.valEmbedding) ∧
      (Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔
        χ.ω.width - k ∈ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows.map
          Fin.valEmbedding) := by
  classical
  have hD : IsConnectedSkew χ.D := hχ.1.1
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  let αZ := ttAlpha (spZ χ.ω s t hTT.2.2) χ.ω.width
  have hαZ : noTailTopEval χ.ω.width (X - C αZ) =
      noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2 :=
    ttAlpha_spec hZc hw0 (hZs.trans rfl)
  -- the reflected pin
  have hrfl : ∀ k, 0 < k → k < span χ.D → ordinarySourceLiveBit (rotate χ.D) k =
      ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) := by
    intro k hk hkM
    rw [ordinary_source_live_bit_reflect hD hI hk hkM, Nat.cast_sub hkM.le]
  have hj' : 0 < span χ.D - j := by omega
  have hj'M : span χ.D - j < span χ.D := by omega
  have hlf' : ordinarySourceLiveBit χ.D (span χ.D - j : ℕ) = false := by
    rw [← hrfl j hj hjM]; exact hlt
  have hlt' : ordinarySourceLiveBit (rotate χ.D) (span χ.D - j : ℕ) = false := by
    rw [hrfl _ hj' hj'M, Nat.sub_sub_self hjM.le]; exact hlf
  obtain ⟨m₀, m₁, U₀, U₁, -, ⟨⟨hrows0, -⟩, -⟩,
      ⟨hU₀, hU₁, -, -, hsp₀, hsp₁, -, -, hwd₀, hwd₁⟩, -⟩ :=
    tts_allEast_mate_pin_flags hχ hW hHH hI hH hs hph hTT hNF hNH αZ hαZ hj hjM hlf hlt hd₀ hd₁
  obtain ⟨m₀', m₁', U₀', U₁', -, ⟨-, ⟨hrows1, -⟩⟩,
      ⟨hU₀', hU₁', -, -, hsp₀', hsp₁', -, -, hwd₀', hwd₁'⟩, -⟩ :=
    tts_allEast_mate_pin_flags hχ hW hHH hI hH hs hph hTT hNF hNH αZ hαZ hj' hj'M hlf' hlt'
      hd₀ hd₁
  have hUs₀ : SkewCoframeRigidity.Coframe.span U₀ = χ.ω.width :=
    (betaRealize_span U₀ hU₀).symm.trans hsp₀
  have hUs₁ : SkewCoframeRigidity.Coframe.span U₁' = χ.ω.width :=
    (betaRealize_span U₁' hU₁').symm.trans hsp₁'
  intro k hk
  constructor
  · rw [(hwd₀ k hk).1, betaRealize_Xw_iff U₀ hU₀ (by omega), hUs₀, hrows0]
  · have hv : ((j * χ.ω.period.toNat + k : ℕ) : ℤ) ≤ (span H : ℤ) := by
      have : j * χ.ω.period.toNat + k ≤ span H := by
        rw [hNH, hN]
        have := Nat.mul_le_mul_right χ.ω.period.toNat hjM.le
        omega
      exact_mod_cast this
    have hT := terminal_closed_words_rotate hH (x := ((j * χ.ω.period.toNat + k : ℕ) : ℤ))
      (by positivity) hv
    have hpos : (span H : ℤ) - ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        (((span χ.D - j) * χ.ω.period.toNat + (χ.ω.width - k) : ℕ) : ℤ) := by
      have hjle := hjM.le
      have hkle := hk
      have e : span H = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [hNH]; exact hN
      rw [e]
      push_cast [Nat.cast_sub hjle, Nat.cast_sub hkle]
      ring
    rw [hpos] at hT
    rw [← hT.1, (hwd₁' (χ.ω.width - k) (Nat.sub_le _ _)).1,
      betaRealize_Xw_iff U₁' hU₁' (by omega), hUs₁, hrows1]

end SkewRestorationBash
