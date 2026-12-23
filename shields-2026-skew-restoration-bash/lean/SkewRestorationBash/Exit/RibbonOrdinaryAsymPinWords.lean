/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymExitWords

/-!
# Pin words from an equal upper triangle

Two interior windows of the forward reading with the same diagonal and upper entries carry the same
words.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- Two windows of one reading that agree on and above the diagonal have equal words. -/
theorem pin_words_eq_of_upper {H : Diagram} {N p w M : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hpw : w < p)
    (cH : OrdinaryRibbonGridCuts H M p w) {k k' : ℕ} (hk : 0 < k) (hkM : k < M) (hk' : 0 < k')
    (hk'M : k' < M)
    (hupper : ∀ i j : Fin (w + 1), i ≤ j →
      oneTailBand (oneTailOriginalRead H hH hNH false) p w k i j =
        oneTailBand (oneTailOriginalRead H hH hNH false) p w k' i j) :
    ∀ c : ℕ, c ≤ w → Xw H ((k * p + c : ℕ) : ℤ) = Xw H ((k' * p + c : ℕ) : ℤ) ∧
      Yw H ((k * p + c : ℕ) : ℤ) = Yw H ((k' * p + c : ℕ) : ℤ) := by
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  have hfit : ∀ j, j < M → j * p + (w + 1) ≤ N + 1 := by
    intro j hj
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have cutL : ∀ j, 0 < j → j < M → HasPhysicalSquareCutBefore H (j * p) :=
    fun j hj hjM => cH.1 j hj hjM.le
  have cutR : ∀ j, j < M → HasPhysicalSquareCutBefore H (j * p + (w + 1)) := by
    intro j hj; rw [← Nat.add_assoc]; exact cH.2 j hj
  have e : ∀ j (hb : j * p + (w + 1) ≤ N + 1),
      oneTailBand (oneTailOriginalRead H hH hNH false) p w j =
        (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hb) (strideWindow hb) :=
    fun j hb => dite_eq_left hb
  obtain ⟨hR, hC⟩ := ordinary_no_tail_native_flags_of_upper H hTop (hfit k hkM) (hfit k' hk'M)
    (cutL k hk hkM) (cutR k hkM) (cutL k' hk' hk'M) (cutR k' hk'M) (by
      intro i j hij
      have h := hupper i j hij
      rw [e k (hfit k hkM), e k' (hfit k' hk'M)] at h
      exact h)
  intro c hc
  have hp0 : 0 < p := by omega
  have hkp : 1 ≤ k * p := Nat.mul_pos hk hp0
  have hkp' : 1 ≤ k' * p := Nat.mul_pos hk' hp0
  have hlt := hfit k hkM
  have hlt' := hfit k' hk'M
  have rowIff : ∀ (j : ℕ) (hj : 1 ≤ j * p) (hb : j * p + (w + 1) ≤ N + 1),
      (⟨j * p + c, by omega⟩ : Fin (N + 1)) ∈ Set.range (wholeProperRows (cellProfile H).2 hTop) ↔
        Xw H ((j * p + c : ℕ) : ℤ) = 1 :=
    fun j hj hb => proper_row_mem_iff_Xw H hH hTop (by omega) (by omega) (by omega)
  have colIff : ∀ (j : ℕ) (hj : 1 ≤ j * p) (hb : j * p + (w + 1) ≤ N + 1),
      (⟨j * p + c, by omega⟩ : Fin (N + 1)) ∈ Set.range (wholeProperCols (cellProfile H).2 hTop) ↔
        Yw H ((j * p + c : ℕ) : ℤ) = 1 :=
    fun j hj hb => proper_col_mem_iff_Yw H hH hTop (by omega) (by omega) (by omega)
  have hspan : (span H : ℤ) = ((N + 1 : ℕ) : ℤ) := by exact_mod_cast hNH
  have bitX : ∀ j : ℕ, 1 ≤ j * p → j * p + (w + 1) ≤ N + 1 →
      Xw H ((j * p + c : ℕ) : ℤ) = 0 ∨ Xw H ((j * p + c : ℕ) : ℤ) = 1 := by
    intro j hj hb
    exact Xw_bit hH (by positivity) (by rw [hspan]; push_cast; omega)
  have bitY : ∀ j : ℕ, 1 ≤ j * p → j * p + (w + 1) ≤ N + 1 →
      Yw H ((j * p + c : ℕ) : ℤ) = 0 ∨ Yw H ((j * p + c : ℕ) : ℤ) = 1 := by
    intro j hj hb
    exact Yw_bit hH (by positivity) (by rw [hspan]; push_cast; omega)
  have hx := (hR ⟨c, by omega⟩)
  have hy := (hC ⟨c, by omega⟩)
  rw [show strideWindow (hfit k hkM) ⟨c, by omega⟩ = ⟨k * p + c, by omega⟩ from rfl,
    show strideWindow (hfit k' hk'M) ⟨c, by omega⟩ = ⟨k' * p + c, by omega⟩ from rfl,
    rowIff k hkp hlt, rowIff k' hkp' hlt'] at hx
  rw [show strideWindow (hfit k hkM) ⟨c, by omega⟩ = ⟨k * p + c, by omega⟩ from rfl,
    show strideWindow (hfit k' hk'M) ⟨c, by omega⟩ = ⟨k' * p + c, by omega⟩ from rfl,
    colIff k hkp hlt, colIff k' hkp' hlt'] at hy
  refine ⟨?_, ?_⟩
  · rcases bitX k hkp hlt with h1 | h1 <;> rcases bitX k' hkp' hlt' with h2 | h2 <;> omega
  · rcases bitY k hkp hlt with h1 | h1 <;> rcases bitY k' hkp' hlt' with h2 | h2 <;> omega

/-- **The interior pin words from the two reference pins.**  With zero upper defects, every window
of the forward reading has the words of the live reference pin if it is live there, and those of the
zero reference pin otherwise. -/
theorem pin_words_of_refs {H : Diagram} {N p w M : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hpw : w < p)
    (cH : OrdinaryRibbonGridCuts H M p w)
    (α : markedCapLowerField w)
    (r : Fin (w + 1) → Polynomial (markedCapLowerField w))
    (Zm : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hMD : MateDecomposition (M := M) (p := p) hH hNH α r Zm
      (readingCornerBits (oneTailOriginalRead H hH hNH) p w) X)
    (hKB : ∀ σ k, 0 < k → k < M →
      readingCornerBits (oneTailOriginalRead H hH hNH) p w σ k = true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) p w k = Zm σ - poleTensor α r)
    (hP : ∀ k₀, 0 < k₀ → k₀ < M →
      readingCornerBits (oneTailOriginalRead H hH hNH) p w false k₀ = false →
      readingCornerBits (oneTailOriginalRead H hH hNH) p w true k₀ = true →
      Zm false = oneTailBand (oneTailOriginalRead H hH hNH false) p w k₀)
    (hNE : ∀ j, 0 < j → j < M → ∀ i k : Fin (w + 1), i ≤ k → X j i k = 0)
    {kf kt : ℕ} (hkf : 0 < kf) (hkfM : kf < M) (hkt : 0 < kt) (hktM : kt < M)
    (hbf : readingCornerBits (oneTailOriginalRead H hH hNH) p w false kf = true)
    (hbt : readingCornerBits (oneTailOriginalRead H hH hNH) p w false kt = false)
    (hbt' : readingCornerBits (oneTailOriginalRead H hH hNH) p w true kt = true)
    (k : ℕ) (hk : 0 < k) (hkM : k < M) :
    (readingCornerBits (oneTailOriginalRead H hH hNH) p w false k = true →
      ∀ c : ℕ, c ≤ w → Xw H ((k * p + c : ℕ) : ℤ) = Xw H ((kf * p + c : ℕ) : ℤ) ∧
        Yw H ((k * p + c : ℕ) : ℤ) = Yw H ((kf * p + c : ℕ) : ℤ)) ∧
    (readingCornerBits (oneTailOriginalRead H hH hNH) p w false k = false →
      ∀ c : ℕ, c ≤ w → Xw H ((k * p + c : ℕ) : ℤ) = Xw H ((kt * p + c : ℕ) : ℤ) ∧
        Yw H ((k * p + c : ℕ) : ℤ) = Yw H ((kt * p + c : ℕ) : ℤ)) := by
  have hdecomp := hMD false k hk hkM
  constructor
  · intro hb
    refine pin_words_eq_of_upper hH hNH hN hpw cH hk hkM hkf hkfM (fun i j hij => ?_)
    have h1 := congrFun (congrFun hdecomp i) j
    have h2 := congrFun (congrFun (hKB false kf hkf hkfM hbf) i) j
    rw [hb] at h1
    simp only [eloopBit, if_true, one_smul, Bool.false_eq_true, if_false, Matrix.add_apply,
      Matrix.sub_apply] at h1
    rw [h1, h2, hNE k hk hkM i j hij, add_zero]
    simp
  · intro hb
    refine pin_words_eq_of_upper hH hNH hN hpw cH hk hkM hkt hktM (fun i j hij => ?_)
    have h1 := congrFun (congrFun hdecomp i) j
    have h2 := congrFun (congrFun (hP kt hkt hktM hbt hbt') i) j
    rw [hb] at h1
    simp only [eloopBit, Bool.false_eq_true, if_false, zero_smul, sub_zero, Matrix.add_apply] at h1
    rw [h1, ← h2, hNE k hk hkM i j hij, add_zero]

end SkewRestorationBash
