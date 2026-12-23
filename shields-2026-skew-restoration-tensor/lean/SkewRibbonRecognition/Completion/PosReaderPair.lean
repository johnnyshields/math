-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosReaderPair.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosReaderPair.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosReaderPair.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosReader

/-!
# The reader pair of a positive self-rotational finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": if the full shift closure fails, there are a residue `d` outside the completed
native rows `𝓑` and a column `c` of the completed native columns `𝓒` with
`d + c ≡ 2 v - w (mod r)`.  The extraction of `rt:self-positive-scalar` reads `q_{d,ℓ}` there
(`c = t`: the direct reader; `c ≠ t`: the pair reader).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison Finset

/-- **The reader pair.** -/
theorem pos_reader_pair (L : LandingData) (hRef : Reflection L) (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .a) {s t : ℤ} (hph : L.μ.IsPhases s t)
    (hNF : ¬ FullShift L s) :
    ∃ d c : ℕ, d < L.μ.period.toNat ∧ d ∉ nativeRowSet L.μ.E L.μ.period.toNat s.toNat ∧
      c ∈ nativeColSet L.μ.E L.μ.period.toNat ∧
      L.μ.period ∣ (d : ℤ) + c - (2 * L.μ.width - L.w) := by
  classical
  have hl := L.legal
  obtain ⟨u, hu⟩ := hRef
  have ht : L.μ.E = translate u (SkewGluing.rotate L.μ.E) := by
    have := congrArg MarkedInner.E hu
    rw [← MarkedInner.translate_eq_translateBy, MarkedInner.translate_E,
      MarkedInner.rotate_E] at this
    exact this
  obtain ⟨hr, hsp⟩ := period_span hl
  have hrn : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  set r := L.μ.period.toNat with hrdef
  have hr0 : 0 < r := by omega
  have hRsub := nativeRowSet_sub ⟨hl, hW⟩ hc hph
  have hCsub := nativeColSet_sub ⟨hl, hW⟩ hc hph
  have hshift : ((shiftNat L : ℕ) : ℤ) = L.δ % L.μ.period :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hsh : ∃ k : ℤ, ((shiftNat L : ℕ) : ℤ) = (L.μ.width : ℤ) - L.w - L.μ.period * k := by
    refine ⟨L.δ / L.μ.period, ?_⟩
    rw [hshift, Int.emod_def, hδ]
  obtain ⟨k, hk⟩ := hsh
  unfold FullShift at hNF
  by_cases hA : ∀ b ∈ toZMod r (nativeRowSet L.μ.E r s.toNat),
      b + shiftNat L ∈ toZMod r (nativeRowSet L.μ.E r s.toNat)
  · -- the column closure fails
    have hB : ¬ ∀ c ∈ toZMod r (nativeColSet L.μ.E r),
        c - shiftNat L ∈ toZMod r (nativeColSet L.μ.E r) := fun hB => hNF ⟨hA, hB⟩
    push_neg at hB
    obtain ⟨c0, hc0, hc0n⟩ := hB
    obtain ⟨c0n, hc0nC, rfl⟩ := Finset.mem_image.1 hc0
    set X : ℤ := (L.μ.width : ℤ) - c0n + shiftNat L with hX
    have hdX : ((X % L.μ.period).toNat : ℤ) = X % L.μ.period :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hdlt : (X % L.μ.period).toNat < r := by
      have := Int.emod_lt_of_pos X (show 0 < L.μ.period by omega)
      omega
    have hXq : ((X % L.μ.period).toNat : ℤ) = X - L.μ.period * (X / L.μ.period) := by
      rw [hdX, Int.emod_def]
    refine ⟨(X % L.μ.period).toNat, c0n, hdlt, ?_, hc0nC, ?_⟩
    · intro hd
      obtain ⟨c2, hc2, hdv⟩ := pos_row_to_col hl hc hph hW ht hd
      apply hc0n
      refine Finset.mem_image.2 ⟨c2, hc2, ?_⟩
      have hz : (((c2 : ℤ) - ((c0n : ℤ) - shiftNat L) : ℤ) : ZMod r) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        obtain ⟨m, hm⟩ := hdv
        refine ⟨m + X / L.μ.period, ?_⟩
        rw [hrn]
        rw [hX] at hXq
        linear_combination hm - hXq
      have := sub_eq_zero.1 (by simpa using hz)
      simpa using this
    · refine ⟨-(X / L.μ.period) - k, ?_⟩
      rw [hXq, hX, hk]
      ring
  · push_neg at hA
    obtain ⟨b, hb, hbn⟩ := hA
    obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 hb
    have hdX : (((b0 + shiftNat L) % r : ℕ) : ℤ) = (b0 : ℤ) + shiftNat L -
        L.μ.period * (((b0 : ℤ) + shiftNat L) / L.μ.period) := by
      rw [Int.natCast_mod, hrn, Int.emod_def]; push_cast; ring
    obtain ⟨c, hcC, hdv⟩ := pos_row_to_col hl hc hph hW ht hb0
    refine ⟨(b0 + shiftNat L) % r, c, Nat.mod_lt _ hr0, ?_, hcC, ?_⟩
    · intro hd
      apply hbn
      exact Finset.mem_image.2 ⟨_, hd, by simp [ZMod.natCast_mod]⟩
    · obtain ⟨m, hm⟩ := hdv
      refine ⟨m - ((b0 : ℤ) + shiftNat L) / L.μ.period - k, ?_⟩
      rw [hdX, hk]
      linear_combination hm

end SkewRibbonRecognition
