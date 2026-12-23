/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWCut
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBandRange
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# Proper flag positions of a whole diagram are its closed words

A position \(p\) with \(1\le p\le n\) of a connected diagram of span \(n+1\) is a row position
of the whole proper board exactly when \(X_D(p)=1\), and a column position exactly when
\(Y_D(p)=1\).  Hence windows with equal words have equal relative flags and equal bands.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (rowPos colPos)

variable {n : ℕ}

/-- A row position of the whole proper board is an `Xw` one, in the interior. -/
theorem proper_row_mem_iff_Xw (D : Diagram) (hD : IsConnectedSkew D)
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ n)
    (hp : p < n + 1) :
    (⟨p, hp⟩ : Fin (n + 1)) ∈ Set.range (wholeProperRows (cellProfile D).2 hN) ↔
      Xw D p = 1 := by
  have hspan : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) := (span_eq_xi_zero hD).trans hN
  obtain ⟨hr, -⟩ := asym_proper_embedding_positions D hN
  have hnb := native_beta_words hD (k := (p : ℤ)) (by omega) (by omega)
  have hm : ∀ k : ℤ, k ∈ SkewRibbonPeriod.betaX D ↔ ∃ i, (cellProfile D).2.xi i = k := fun k => by
    unfold SkewRibbonPeriod.betaX; simp
  rw [← hnb.1, hm]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.succ, ?_⟩
    have h := hr i
    rw [hi] at h
    change (p : ℕ) = rowPos (profileBetaDiagram (cellProfile D).2) i at h
    have : rowPos (profileBetaDiagram (cellProfile D).2) i =
        ((cellProfile D).2.xi i.succ - (cellProfile D).2.zeta (Fin.last _)).toNat := rfl
    rw [this, (cellProfile D).2.zeta_last, sub_zero] at h
    have hpos := (cellProfile D).2.xi_pos i.succ
    omega
  · rintro ⟨j, hj⟩
    induction j using Fin.cases with
    | zero => omega
    | succ i =>
      refine ⟨i, Fin.ext ?_⟩
      have h := hr i
      change (wholeProperRows (cellProfile D).2 hN i).val = rowPos (profileBetaDiagram (cellProfile D).2) i at h
      have : rowPos (profileBetaDiagram (cellProfile D).2) i =
          ((cellProfile D).2.xi i.succ - (cellProfile D).2.zeta (Fin.last _)).toNat := rfl
      rw [this, (cellProfile D).2.zeta_last, sub_zero] at h
      rw [h, hj]
      simp

/-- A column position of the whole proper board is a `Yw` one, in the interior. -/
theorem proper_col_mem_iff_Yw (D : Diagram) (hD : IsConnectedSkew D)
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ n)
    (hp : p < n + 1) :
    (⟨p, hp⟩ : Fin (n + 1)) ∈ Set.range (wholeProperCols (cellProfile D).2 hN) ↔
      Yw D p = 1 := by
  have hspan : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) := (span_eq_xi_zero hD).trans hN
  obtain ⟨-, hc⟩ := asym_proper_embedding_positions D hN
  have hnb := native_beta_words hD (k := (p : ℤ)) (by omega) (by omega)
  have hm : ∀ k : ℤ, k ∈ SkewRibbonPeriod.betaY D ↔ ∃ i, (cellProfile D).2.zeta i = k := fun k => by
    unfold SkewRibbonPeriod.betaY; simp
  rw [← hnb.2, hm]
  have hcp : ∀ i : Fin (cellProfile D).1,
      colPos (profileBetaDiagram (cellProfile D).2) i = ((cellProfile D).2.zeta i.castSucc).toNat := by
    intro i
    change ((cellProfile D).2.zeta i.castSucc - (cellProfile D).2.zeta (Fin.last _)).toNat = _
    rw [(cellProfile D).2.zeta_last, sub_zero]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.castSucc, ?_⟩
    have h := hc i
    rw [hi] at h
    change (p : ℕ) = colPos (profileBetaDiagram (cellProfile D).2) i at h
    rw [hcp] at h
    have hpos := (cellProfile D).2.zeta_nonneg i.castSucc
    omega
  · rintro ⟨j, hj⟩
    induction j using Fin.lastCases with
    | last =>
      rw [(cellProfile D).2.zeta_last] at hj
      omega
    | cast i =>
      refine ⟨i, Fin.ext ?_⟩
      have h := hc i
      change (wholeProperCols (cellProfile D).2 hN i).val =
        colPos (profileBetaDiagram (cellProfile D).2) i at h
      rw [hcp] at h
      rw [h, hj]
      simp

/-- Windows of one whole diagram with equal closed words have equal bands. -/
theorem band_eq_of_window_words (D : Diagram) (hD : IsConnectedSkew D)
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {t t' d : ℕ} (h1 : 1 ≤ t) (h1' : 1 ≤ t')
    (ht : t + d ≤ n + 1) (ht' : t' + d ≤ n + 1)
    (hl : HasPhysicalSquareCutBefore D t) (hr : HasPhysicalSquareCutBefore D (t + d))
    (hl' : HasPhysicalSquareCutBefore D t') (hr' : HasPhysicalSquareCutBefore D (t' + d))
    (hw : ∀ x : ℕ, x < d → Xw D ((t + x : ℕ) : ℤ) = Xw D ((t' + x : ℕ) : ℤ) ∧
      Yw D ((t + x : ℕ) : ℤ) = Yw D ((t' + x : ℕ) : ℤ)) :
    (emptyRibbonPhysicalQ D hN).submatrix (strideWindow ht) (strideWindow ht) =
      (emptyRibbonPhysicalQ D hN).submatrix (strideWindow ht') (strideWindow ht') := by
  apply band_eq_of_window_flags D hN ht ht' hl hr hl' hr'
  · intro x
    have hx := hw x x.isLt
    have a := proper_row_mem_iff_Xw D hD hN (p := t + x.val) (by omega) (by omega) (by omega)
    have b := proper_row_mem_iff_Xw D hD hN (p := t' + x.val) (by omega) (by omega) (by omega)
    exact a.trans ((by rw [hx.1] : Xw D ((t + x.val : ℕ) : ℤ) = 1 ↔
      Xw D ((t' + x.val : ℕ) : ℤ) = 1).trans b.symm)
  · intro x
    have hx := hw x x.isLt
    have a := proper_col_mem_iff_Yw D hD hN (p := t + x.val) (by omega) (by omega) (by omega)
    have b := proper_col_mem_iff_Yw D hD hN (p := t' + x.val) (by omega) (by omega) (by omega)
    exact a.trans ((by rw [hx.2] : Yw D ((t + x.val : ℕ) : ℤ) = 1 ↔
      Yw D ((t' + x.val : ℕ) : ℤ) = 1).trans b.symm)

/-- Two pins of a read with equal window words have equal bands. -/
theorem oneTailBand_eq_of_words {N M p w : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (hcuts : OrdinaryRibbonGridCuts D.diagram M p w) {k k' : ℕ} (hk : 0 < k) (hk' : 0 < k')
    (hkM : k < M) (hk'M : k' < M)
    (hw : ∀ c : ℕ, c ≤ w → Xw D.diagram ((k * p + c : ℕ) : ℤ) = Xw D.diagram ((k' * p + c : ℕ) : ℤ) ∧
      Yw D.diagram ((k * p + c : ℕ) : ℤ) = Yw D.diagram ((k' * p + c : ℕ) : ℤ))
    (hfit : ∀ j, j < M → j * p + (w + 1) ≤ N + 1) (hp : 0 < p) :
    oneTailBand D p w k = oneTailBand D p w k' := by
  have hfk := hfit k hkM
  have hfk' := hfit k' hk'M
  have e1 : oneTailBand D p w k = D.Q.submatrix (strideWindow hfk) (strideWindow hfk) :=
    dite_eq_left hfk
  have e2 : oneTailBand D p w k' = D.Q.submatrix (strideWindow hfk') (strideWindow hfk') :=
    dite_eq_left hfk'
  rw [e1, e2]
  have c1 := hcuts.1 k hk hkM.le
  have c2 : HasPhysicalSquareCutBefore D.diagram (k * p + (w + 1)) := by
    have := hcuts.2 k hkM
    rwa [← Nat.add_assoc]
  have c1' := hcuts.1 k' hk' hk'M.le
  have c2' : HasPhysicalSquareCutBefore D.diagram (k' * p + (w + 1)) := by
    have := hcuts.2 k' hk'M
    rwa [← Nat.add_assoc]
  exact band_eq_of_window_words D.diagram hD D.top (Nat.mul_pos hk hp) (Nat.mul_pos hk' hp)
    hfk hfk' c1 c2 c1' c2' (fun x hx => hw x (by omega))

end SkewRestorationBash
