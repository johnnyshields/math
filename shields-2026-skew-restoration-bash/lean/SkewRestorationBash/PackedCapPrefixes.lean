/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PackedWords
import SkewAreaInduction.HalfBand

/-!
# Actual bounded cap prefixes

The weak cap keeps both flags at a common coordinate and uses the entire proper
matrix. Adjoining the fresh upper row and the true column zero realizes it as a
connected diagram without changing its creation solve. Agreement of measured
coframe coefficients then returns both word prefixes in `a22discrete:actual-central-cuts`
and `a25mixed:all-margin-cuts`.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (properMatrixOf topVecOf letterOf colPos coframeOf coframeVecOf)
open SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)

/-- A bounded square weak cap with decreasing row and column lists. Weak diagonal
inequalities allow true units, including common flags. -/
structure BoundedWeakCap (p r : ℕ) where
  row : Fin r → ℤ
  col : Fin r → ℤ
  row_strictAnti : StrictAnti row
  col_strictAnti : StrictAnti col
  row_lt : ∀ i, row i < (p : ℤ)
  col_pos : ∀ i, 0 < col i
  weak_diagonal : ∀ i, col i ≤ row i

namespace BoundedWeakCap

variable {p r : ℕ} (K : BoundedWeakCap p r)

/-- Complete the cap by a fresh row at `p` and the last column zero. -/
def profile (hp : 0 < p) : Profile r :=
  Profile.equivBetaPair.symm {
    xi := Fin.cases (p : ℤ) K.row
    zeta := Fin.lastCases 0 K.col
    xi_strictAnti := by
      intro i j
      induction j using Fin.cases with
      | zero => exact fun h => (not_lt_of_ge (Fin.zero_le i) h).elim
      | succ j =>
        induction i using Fin.cases with
        | zero => intro _; simpa only [Fin.cases_zero, Fin.cases_succ] using K.row_lt j
        | succ i =>
          intro h
          simpa only [Fin.cases_succ] using K.row_strictAnti (Fin.succ_lt_succ_iff.mp h)
    zeta_strictAnti := by
      intro i j
      induction i using Fin.lastCases with
      | last => exact fun h => (not_lt_of_ge (Fin.le_last j) h).elim
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          intro _
          simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using K.col_pos i
        | cast j =>
          intro h
          simpa only [Fin.lastCases_castSucc] using
            K.col_strictAnti (Fin.castSucc_lt_castSucc_iff.mp h)
    zeta_last := by simp only [Fin.lastCases_last]
    zeta_le_xi_succ := fun i => by
      simpa only [Fin.lastCases_castSucc, Fin.cases_succ] using K.weak_diagonal i
    xi_last_pos := by
      generalize Fin.last r = i
      induction i using Fin.cases with
      | zero =>
        simpa only [Fin.cases_zero] using (show (0 : ℤ) < p by exact_mod_cast hp)
      | succ i =>
        simpa only [Fin.cases_succ] using (K.col_pos i).trans_le (K.weak_diagonal i) }

private theorem profile_flags (hp : 0 < p) :
    (K.profile hp).xi = Fin.cases (p : ℤ) K.row ∧
      (K.profile hp).zeta = Fin.lastCases 0 K.col := by
  exact ⟨congrArg Profile.BetaPair.xi (Profile.equivBetaPair.apply_symm_apply _),
    congrArg Profile.BetaPair.zeta (Profile.equivBetaPair.apply_symm_apply _)⟩

/-- At all proper sites the completion retains the exact raw index, and the creation
column has the original row indices. The directed coframe is therefore the complete weak
solve with exactly the original exponent at each output slot. -/
theorem completion_data (hp : 0 < p) :
    let D := profileBetaDiagram (K.profile hp)
    properMatrixOf physicalCoframeLetters D =
      Matrix.of (fun i j => letterOf physicalCoframeLetters (K.row i - K.col j)) ∧
    topVecOf physicalCoframeLetters D = (fun i => letterOf physicalCoframeLetters (K.row i)) ∧
    (∀ j, colPos D j = (K.col j).toNat) ∧ span (K.profile hp).cells = p := by
  obtain ⟨hx, hy⟩ := K.profile_flags hp
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [properMatrixOf, profileBetaDiagram, hx, hy, Fin.cases_succ, Fin.lastCases_castSucc]
  · funext i
    change letterOf physicalCoframeLetters
      ((K.profile hp).xi i.succ - (K.profile hp).zeta (Fin.last r)) =
      letterOf physicalCoframeLetters (K.row i)
    rw [hx, hy]
    change letterOf physicalCoframeLetters
      (Fin.cases (p : ℤ) K.row i.succ - Fin.lastCases 0 K.col (Fin.last r)) = _
    rw [Fin.cases_succ, Fin.lastCases_last, sub_zero]
  · intro j
    simp only [colPos, profileBetaDiagram, hy, Fin.lastCases_castSucc, Fin.lastCases_last, sub_zero]
  · have hs := Profile.span_cells (K.profile hp)
    rw [hx] at hs
    change (span (K.profile hp).cells : ℤ) = Fin.cases (p : ℤ) K.row 0 at hs
    rw [Fin.cases_zero] at hs
    exact_mod_cast hs

/-- The cap coframe is exactly the physical creation solve of the original weak
matrix, with zeros at unoccupied columns. -/
theorem completion_coframe (hp : 0 < p) :
    cellPhysicalCoframe (K.profile hp).cells =
      1 + ∑ j : Fin r, Polynomial.C
        ((-((Matrix.of (fun i j => letterOf physicalCoframeLetters (K.row i - K.col j)))⁻¹
          *ᵥ (fun i => letterOf physicalCoframeLetters (K.row i)))) j) *
        Polynomial.X ^ (K.col j).toNat := by
  obtain ⟨hT, hv, hc, _⟩ := K.completion_data hp
  rw [cellPhysicalCoframe, cellProfile_cells]
  simp only [physicalCoframe, coframeOf, coframeVecOf, hT, hv, hc]

end BoundedWeakCap

/-- At an actual unit-height cut keep the two native lists below `p`, including column
zero, and replace the discarded upper rows by the single fresh row at `p`. -/
theorem exists_actual_bounded_cap {H : Diagram} (hH : IsConnectedSkew H) {p : ℕ}
    (hp : 0 < p) (hpH : p ≤ span H) (hcut : hwd H ((p : ℤ) - 1) = 1) :
    ∃ C : Diagram, IsConnectedSkew C ∧ span C = p ∧
      betaX C = insert (p : ℤ) ((betaX H).filter (· < (p : ℤ))) ∧
      betaY C = (betaY H).filter (· < (p : ℤ)) := by
  classical
  let X := (betaX H).filter (· < (p : ℤ))
  let Y := (betaY H).filter (· < (p : ℤ))
  let Z := insert (p : ℤ) X
  have eqX (k : ℤ) (hk : k < (p : ℤ)) : Z.filter (· ≤ k) = (betaX H).filter (· ≤ k) := by
    ext x
    simp only [Z, X, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | ⟨hx, _⟩, hxk⟩
      · omega
      · exact ⟨hx, hxk⟩
    · exact fun ⟨hx, hxk⟩ => ⟨Or.inr ⟨hx, hxk.trans_lt hk⟩, hxk⟩
  have eqY (k : ℤ) (hk : k < (p : ℤ)) : Y.filter (· ≤ k) = (betaY H).filter (· ≤ k) := by
    ext x
    simp only [Y, Finset.mem_filter]
    exact ⟨fun ⟨⟨hx, _⟩, hxk⟩ => ⟨hx, hxk⟩,
      fun ⟨hx, hxk⟩ => ⟨⟨hx, hxk.trans_lt hk⟩, hxk⟩⟩
  have heights (k : ℤ) (hk : k < (p : ℤ)) :
      SkewRibbonPeriod.height Z Y k = SkewRibbonPeriod.height (betaX H) (betaY H) k := by
    unfold SkewRibbonPeriod.height
    rw [eqX k hk, eqY k hk]
  have hlabel : SkewRibbonPeriod.height (betaX H) (betaY H) ((p : ℤ) - 1) = 1 := by
    have hk : p - 1 < span H := by omega
    have h := SkewRibbonPeriod.height_eq_labels hH hk
    rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one] at h
    change _ = SkewRibbonPeriod.height (betaX H) (betaY H) ((p : ℤ) - 1) at h
    rw [← h, ← hwd_eq_height hH (by omega) (by omega)]
    exact hcut
  have hcard : Y.card = X.card + 1 := by
    have eX : (betaX H).filter (· ≤ (p : ℤ) - 1) = X := by
      ext x
      simp only [X, Finset.mem_filter]
      exact ⟨fun ⟨hx, hk⟩ => ⟨hx, by omega⟩, fun ⟨hx, hk⟩ => ⟨hx, by omega⟩⟩
    have eY : (betaY H).filter (· ≤ (p : ℤ) - 1) = Y := by
      ext x
      simp only [Y, Finset.mem_filter]
      exact ⟨fun ⟨hx, hk⟩ => ⟨hx, by omega⟩, fun ⟨hx, hk⟩ => ⟨hx, by omega⟩⟩
    unfold SkewRibbonPeriod.height at hlabel
    rw [eX, eY] at hlabel
    omega
  have hZcard : Z.card = X.card + 1 :=
    Finset.card_insert_of_notMem (by simp [X])
  have hYzero : 0 ∈ Y := by
    refine Finset.mem_filter.mpr ⟨(SkewRibbonPeriod.betaY_iff_word hH 0).mpr (Or.inl rfl), ?_⟩
    exact_mod_cast hp
  have hYpos : ∀ y ∈ Y, 0 ≤ y := by
    intro y hy
    rcases (SkewRibbonPeriod.betaY_iff_word hH y).mp (Finset.mem_filter.mp hy).1
      with h | h <;> omega
  have hZpos : ∀ x ∈ Z, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact_mod_cast hp
    · rcases (SkewRibbonPeriod.betaX_iff_word hH x).mp (Finset.mem_filter.mp hx).1 with h | h
      · have hpos := span_pos hH
        omega
      · omega
  have hZmax : ∀ x ∈ Z, x ≤ (p : ℤ) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · exact (Finset.mem_filter.mp hx).2.le
  obtain ⟨P, hX, hY, htop⟩ := SkewRibbonPeriod.exists_profile_of_height hZcard hcard
    hYzero hYpos hZpos (Finset.mem_insert_self _ _) hZmax (fun k h0 hk => by
      rw [heights k hk]
      change 0 < SkewRibbonPeriod.height (Finset.univ.image (cellProfile H).2.xi)
        (Finset.univ.image (cellProfile H).2.zeta) k
      exact SkewRibbonPeriod.height_pos_of_profile _ h0
        (by rw [← SkewRibbonPeriod.span_eq_xi_zero hH]; omega))
  refine ⟨P.cells, P.isConnectedSkew_cells, ?_, ?_, ?_⟩
  · have hs := Profile.span_cells P
    rw [htop] at hs
    exact_mod_cast hs
  · exact (SkewRibbonPeriod.betaX_cells P).trans hX
  · exact (SkewRibbonPeriod.betaY_cells P).trans hY

private theorem words_of_matching_betas {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) {k : ℤ} (hk : 0 < k) (hd : k < (span D : ℤ))
    (he : k < (span E : ℤ)) (hx : k ∈ betaX D ↔ k ∈ betaX E)
    (hy : k ∈ betaY D ↔ k ∈ betaY E) : Xw D k = Xw E k ∧ Yw D k = Yw E k := by
  rw [SkewRibbonPeriod.betaX_iff_word hD, SkewRibbonPeriod.betaX_iff_word hE,
    ← Xw_of_mem (by omega) hd, ← Xw_of_mem (by omega) he] at hx
  rw [SkewRibbonPeriod.betaY_iff_word hD, SkewRibbonPeriod.betaY_iff_word hE,
    ← Yw_of_mem (by omega) hd, ← Yw_of_mem (by omega) he] at hy
  simp only [show k ≠ (span D : ℤ) by omega, show k ≠ (span E : ℤ) by omega, hk.ne',
    show 1 ≤ k by omega, hd, he, false_or, true_and] at hx hy
  constructor
  · rcases Xw_bit hD hk.le hd.le with h | h <;> rcases Xw_bit hE hk.le he.le with g | g
    · exact h.trans g.symm
    · have := hx.mpr g; omega
    · have := hx.mp h; omega
    · exact h.trans g.symm
  · rcases Yw_bit hD hk.le hd.le with h | h <;> rcases Yw_bit hE hk.le he.le with g | g
    · exact h.trans g.symm
    · have := hy.mpr g; omega
    · have := hy.mp h; omega
    · exact h.trans g.symm

/-- The measured physical coframe prefix determines the child's entire corresponding
closed-word prefix. The cap's flags are the actual parent flags, not generic slots. -/
theorem child_words_of_bounded_cap {Y H C : Diagram} (hY : IsConnectedSkew Y)
    (hH : IsConnectedSkew H) (hC : IsConnectedSkew C) {p : ℕ}
    (hpY : p ≤ span Y) (hpH : p ≤ span H) (hs : span C = p)
    (hX : betaX C = insert (p : ℤ) ((betaX H).filter (· < (p : ℤ))))
    (hZ : betaY C = (betaY H).filter (· < (p : ℤ)))
    (h : ∀ j < p, (cellPhysicalCoframe Y).coeff j = (cellPhysicalCoframe C).coeff j)
    (k : ℤ) (hk0 : 0 ≤ k) (hk : k < (p : ℤ)) : Xw Y k = Xw H k ∧ Yw Y k = Yw H k := by
  by_cases hz : k = 0
  · subst k; simp only [Xw_zero, Yw_zero, and_self]
  have hCk : k < (span C : ℤ) := by rwa [hs]
  have hlow (j : ℕ) (hj : j ≤ k.toNat) :
      (cellPhysicalCoframe Y).coeff j = (cellPhysicalCoframe C).coeff j := h j (by omega)
  have hYC := cell_words_eq_of_coframe_prefix hY hC (k := k.toNat) (by omega) (by omega) hlow
  rw [Int.toNat_of_nonneg hk0] at hYC
  have hCH := words_of_matching_betas hC hH (by omega) hCk (by omega)
    (by simp [hX, hk, ne_of_lt hk]) (by simp [hZ, hk])
  exact ⟨hYC.1.trans hCH.1, hYC.2.trans hCH.2⟩

/-- Both actual coframe measurements, with their directed cut caps, give the complete
central square cuts and charges; no literal child-word hypothesis is needed. -/
theorem child_central_cuts_of_bounded_caps {Y H C D : Diagram}
    (hY : IsConnectedSkew Y) (hH : IsConnectedSkew H)
    (hC : IsConnectedSkew C) (hD : IsConnectedSkew D) {p w : ℕ}
    (hwp : w < p) (hYspan : span Y = p + w) (hpH : p ≤ span H)
    (hcap : hwd H ((p : ℤ) - 1) = 1) (hcap' : hwd (rotate H) ((p : ℤ) - 1) = 1)
    (hCs : span C = p) (hDs : span D = p)
    (hCX : betaX C = insert (p : ℤ) ((betaX H).filter (· < (p : ℤ))))
    (hCY : betaY C = (betaY H).filter (· < (p : ℤ)))
    (hDX : betaX D = insert (p : ℤ) ((betaX (rotate H)).filter (· < (p : ℤ))))
    (hDY : betaY D = (betaY (rotate H)).filter (· < (p : ℤ)))
    (hlo : ∀ k < p, (cellPhysicalCoframe Y).coeff k = (cellPhysicalCoframe C).coeff k)
    (hhi : ∀ k < p, (cellPhysicalCoframe (rotate Y)).coeff k = (cellPhysicalCoframe D).coeff k) :
    hwd Y w = 1 ∧ hwd Y ((p : ℤ) - 1) = 1 ∧ properBandCharge Y 1 w = 0 ∧
      properBandCharge Y ((w : ℤ) + 1) ((p : ℤ) - 1) = 0 ∧
      properBandCharge Y p ((span Y : ℤ) - 1) = 0 := by
  have hpY : p ≤ span Y := by omega
  refine child_central_cut_words hY (by omega) (by omega) (by exact_mod_cast hYspan)
    hcap hcap' (child_words_of_bounded_cap hY hH hC hpY hpH hCs hCX hCY hlo) ?_
  exact child_words_of_bounded_cap (isConnectedSkew_rotate hY) (isConnectedSkew_rotate hH) hD
    (by rwa [span_rotate]) (by rwa [span_rotate]) hDs hDX hDY hhi

end SkewRestorationBash
