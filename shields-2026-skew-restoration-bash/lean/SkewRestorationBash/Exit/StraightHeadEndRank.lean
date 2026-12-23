/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadEndHeads
import SkewRestorationBash.Exit.StraightHeadRankConst

/-!
# The two end heads of the mate and of its source have the same total rank
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

theorem properWindowRank_top_eq {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a b b' : ℕ) (hb : n + 1 ≤ b) (hb' : n + 1 ≤ b') :
    properWindowRank P hT a b = properWindowRank P hT a b' := by
  classical
  simp only [properWindowRank_eq_windowSet, windowSet]
  congr 1
  ext i
  have := (wholeProperRows P hT i).isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem end_heads_rank_eq {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) {n' M w₀ n : ℕ}
    (hTF : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFS : span F = n + 1) (hHS : span H = n + 1)
    (hN : n + 1 = M * (n' + 1) + w₀) (hM : 1 ≤ M) (hw : w₀ < n' + 1)
    (cFr : HasPhysicalSquareCutBefore (rotate F) (n' + 1))
    (cHr : HasPhysicalSquareCutBefore (rotate H) (n' + 1))
    (cF1 : HasPhysicalSquareCutBefore F (n' + 1)) (cH1 : HasPhysicalSquareCutBefore H (n' + 1))
    (ρ0 ρ1 : ℕ)
    (c0F : properWindowRank (cellProfile F).2 hTF (w₀ + 1) (n' + 1) = ρ0)
    (c1F : properWindowRank (cellProfile F).2 hTF ((M - 1) * (n' + 1) + w₀ + 1) (M * (n' + 1)) = ρ1)
    (x0 x1 : ℕ)
    (c0H : properWindowRank (cellProfile H).2 hTH (w₀ + 1) (n' + 1) = x0)
    (c1H : properWindowRank (cellProfile H).2 hTH ((M - 1) * (n' + 1) + w₀ + 1) (M * (n' + 1)) = x1)
    (hxx : x0 + x1 = ρ0 + ρ1) :
    properWindowRank (cellProfile H).2 hTH 0 (w₀ + 1) +
        properWindowRank (cellProfile H).2 hTH (M * (n' + 1)) (n + 1) =
      properWindowRank (cellProfile F).2 hTF 0 (w₀ + 1) +
        properWindowRank (cellProfile F).2 hTF (M * (n' + 1)) (n + 1) := by
  have hMM : (M - 1) * (n' + 1) + (n' + 1) = M * (n' + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hwF : span F = n' + 1 + ((M - 1) * (n' + 1) + w₀) := by omega
  have hwH : span H = n' + 1 + ((M - 1) * (n' + 1) + w₀) := by omega
  have hcap := (true_cap_pair_of_cuts hH hF hwhole.symm hwH hwF cH1 cF1 cHr cFr).2
  have hp : n' + 1 ≤ n + 1 := by
    have : n' + 1 ≤ M * (n' + 1) := Nat.le_mul_of_pos_left _ hM
    omega
  have lowD : ∀ (D : Diagram) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      (lowerCapSlots (profileProperCap (cellProfile D).2) (n' + 1)).card =
        properWindowRank (cellProfile D).2 hT 0 (n' + 1) := by
    intro D hT
    symm
    apply properWindowRank_eq_slots
    intro i
    have h1 := whole_proper_row_int (cellProfile D).2 hT i
    simp only [lowerCapSlots, Finset.mem_filter, Finset.mem_univ, true_and]
    have hX : (profileProperCap (cellProfile D).2).X i = wholeProperRowFlags (cellProfile D).2 i := rfl
    rw [hX]
    omega
  have upD : ∀ (D : Diagram) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      (upperCapSlots (profileProperCap (cellProfile D).2) ((M - 1) * (n' + 1) + w₀)).card =
        properWindowRank (cellProfile D).2 hT ((M - 1) * (n' + 1) + w₀ + 1) (n + 1) := by
    intro D hT
    symm
    apply properWindowRank_eq_slots
    intro i
    have h1 := whole_proper_row_int (cellProfile D).2 hT i
    have h2 := (wholeProperRows (cellProfile D).2 hT i).isLt
    simp only [upperCapSlots, Finset.mem_filter, Finset.mem_univ, true_and]
    have hX : (profileProperCap (cellProfile D).2).X i = wholeProperRowFlags (cellProfile D).2 i := rfl
    rw [hX]
    omega
  rw [lowD H hTH, upD H hTH, lowD F hTF, upD F hTF] at hcap
  have a1 := properWindowRank_add (cellProfile H).2 hTH 0 (w₀ + 1) (n' + 1) (by omega) (by omega)
  have a2 := properWindowRank_add (cellProfile F).2 hTF 0 (w₀ + 1) (n' + 1) (by omega) (by omega)
  have b1 := properWindowRank_add (cellProfile H).2 hTH ((M - 1) * (n' + 1) + w₀ + 1)
    (M * (n' + 1)) (n + 1) (by omega) (by omega)
  have b2 := properWindowRank_add (cellProfile F).2 hTF ((M - 1) * (n' + 1) + w₀ + 1)
    (M * (n' + 1)) (n + 1) (by omega) (by omega)
  omega

end SkewRestorationBash
