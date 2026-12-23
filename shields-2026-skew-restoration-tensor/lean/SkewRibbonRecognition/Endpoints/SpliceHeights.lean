-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/SpliceHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/SpliceHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/SpliceHeights.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.CellWords
import SkewRibbonRecognition.Endpoints.SpliceWords
import SkewGluing.Decoder.Words

/-!
# Heights of a splice from its words

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary reflection"
(`app:endpoints`, `ph:endpoint-splice`).

The height of the cell diagram of a connected normalized beta diagram on the content `x` is
`1 + ∑_{y ≤ x} (A_y - B_y)` with the words of the beta diagram.  For a splice `K ◁ B` with `c` the
span of `B`, the height below `c` is that of `B`, and at `c + x` it is that of `K` at `x`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Comparison

/-- The height `1 + ∑_{1 ≤ y ≤ x} (A_y - B_y)` read off the words of a beta diagram. -/
noncomputable def bh {m : ℕ} (D : BetaDiagram m) (x : ℤ) : ℤ :=
  1 + ∑ y ∈ Finset.Icc 1 x, ((betaWord D y).1 - (betaWord D y).2)

theorem bh_succ {m : ℕ} (D : BetaDiagram m) (n : ℕ) :
    bh D ((n : ℤ) + 1) = bh D n + ((betaWord D ((n : ℤ) + 1)).1 - (betaWord D ((n : ℤ) + 1)).2) := by
  unfold bh
  have : Finset.Icc (1 : ℤ) ((n : ℤ) + 1) = insert ((n : ℤ) + 1) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [this, Finset.sum_insert (by simp)]
  ring

theorem hwd_betaCells {n : ℕ} (D : BetaDiagram (n + 1)) (hN : IsNorm D) (hc : D.Connected)
    {x : ℤ} (h0 : 0 ≤ x) (h1 : x < D.row 0) : hwd (betaCells D) x = bh D x := by
  have hsp := span_betaCells D hN hc
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  induction k with
  | zero =>
    simp [hwd, bh, Yw, Xw]
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [e] at h1 ⊢
    rw [bh_succ, ← ih (by omega) (by omega)]
    unfold hwd
    have : Finset.Icc (0 : ℤ) ((k : ℤ) + 1) = insert ((k : ℤ) + 1) (Finset.Icc (0 : ℤ) (k : ℤ)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]
    have hy1 : Yw (betaCells D) ((k : ℤ) + 1) = (betaWord D ((k : ℤ) + 1)).1 := by
      unfold Yw
      rw [if_neg (by omega), if_neg (by omega)]
      exact wordA_betaCells D hN hc (by omega) (by omega)
    have hx1 : Xw (betaCells D) ((k : ℤ) + 1) = (betaWord D ((k : ℤ) + 1)).2 := by
      unfold Xw
      rw [if_neg (by omega), if_neg (by omega)]
      exact wordB_betaCells D hN hc (by omega) (by omega)
    rw [hy1, hx1]; ring

variable {k b : ℕ} (K : BetaDiagram (k + 1)) (B : BetaDiagram (b + 1)) (hK : IsNorm K)
  (hB : IsNorm B)

theorem bh_splice_low {x : ℤ} (h0 : 0 ≤ x) (h1 : x < B.row 0) :
    bh (splice K B hK hB) x = bh B x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  induction n with
  | zero => simp [bh]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e] at h1 ⊢
    rw [bh_succ, bh_succ, ih (by omega) (by omega),
      betaWord_splice_low K B hK hB (by omega) (by omega)]

theorem bh_splice_seam : bh (splice K B hK hB) (B.row 0) = bh B (B.row 0 - 1) := by
  have h := top_pos B hB
  obtain ⟨n, hn⟩ : ∃ n : ℕ, B.row 0 = (n : ℤ) + 1 := ⟨(B.row 0 - 1).toNat, by omega⟩
  have hs := betaWord_splice_seam K B hK hB
  rw [hn] at hs
  rw [hn, bh_succ, hs]
  have := bh_splice_low K B hK hB (x := (n : ℤ)) (by omega) (by omega)
  simp only [add_sub_cancel_right, this]
  simp

theorem bh_splice_high (hB1 : bh B (B.row 0 - 1) = 1) {x : ℤ} (h0 : 0 ≤ x) :
    bh (splice K B hK hB) (x + B.row 0) = bh K x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    rw [bh_splice_seam K B hK hB, hB1]; simp [bh]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e]
    have e2 : ((n : ℤ) + 1 + B.row 0) = ((n : ℤ) + B.row 0) + 1 := by ring
    have hn : ∃ m : ℕ, (n : ℤ) + B.row 0 = (m : ℤ) := ⟨((n : ℤ) + B.row 0).toNat, by
      have := top_pos B hB; omega⟩
    obtain ⟨m, hm⟩ := hn
    have hw := betaWord_splice_high K B hK hB (x := (n : ℤ) + 1) (by omega)
    rw [e2, hm, bh_succ, ← hm, ih (by omega), bh_succ]
    rw [show (n : ℤ) + B.row 0 + 1 = ((n : ℤ) + 1) + B.row 0 by ring, hw]

end SkewRibbonRecognition.Endpoints
