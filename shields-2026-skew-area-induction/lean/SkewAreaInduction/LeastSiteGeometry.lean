import SkewAreaInduction.PhysicalObservations

/-!
# Strict least-site geometry

A least positive raw strictly below the row minimum has no flag in its open interval.
Deleting its two flags realizes the physical minor as a connected profile of unchanged span.
-/

namespace SkewAreaInduction

open SkewGluing

/-- A least positive site strictly below the row minimum lies below the matrix diagonal.
No flag lies strictly between its two flags, and the native height on the half-open interval is the exact
number of rows from the column index through the row index. -/
theorem strict_least_site_geometry {n : ℕ} (P : Profile n) (a b : Fin (n + 1))
    (hab : rawIndex P a b = minPositiveRawIndex P)
    (hstrict : minPositiveRawIndex P < minDiagonalIndex P) :
    b < a ∧
      (∀ i, P.xi i ≤ P.zeta b ∨ P.xi a ≤ P.xi i) ∧
      (∀ j, P.zeta j ≤ P.zeta b ∨ P.xi a ≤ P.zeta j) ∧
      ∀ k : ℤ, P.zeta b ≤ k → k < P.xi a →
        height P.cells k = (a.val : ℤ) - b.val + 1 ∧ 2 ≤ height P.cells k := by
  obtain ⟨_, _, hleast⟩ := min_positive_raw_index_spec P
  have hba : b < a := by
    by_contra! hle
    have hz := P.zeta_strictAnti.antitone hle
    have hd := (min_diagonal_index_spec P).2 a
    simp only [rawIndex] at hd hab
    omega
  have hx (i : Fin (n + 1)) : P.xi i ≤ P.zeta b ∨ P.xi a ≤ P.xi i := by
    by_contra! hin
    have hm := hleast i b (by unfold rawIndex; omega)
    simp only [rawIndex] at hm hab
    omega
  have hy (j : Fin (n + 1)) : P.zeta j ≤ P.zeta b ∨ P.xi a ≤ P.zeta j := by
    by_contra! hin
    have hm := hleast a j (by unfold rawIndex; omega)
    simp only [rawIndex] at hm hab
    omega
  refine ⟨hba, hx, hy, ?_⟩
  intro k hkx hky
  have hcell (i : Fin (n + 1)) (hli : b ≤ i) (hir : i ≤ a) :
      ((i : ℤ), (i : ℤ) + k) ∈ P.cells := by
    apply (P.mem_cells_fin i _).2
    have hleft := P.zeta_strictAnti.antitone hli
    have hright := P.xi_strictAnti.antitone hir
    exact ⟨by omega, by omega⟩
  have hlo : diagLo P.cells k = (b : ℤ) := by
    apply diagLo_eq_of (hcell b le_rfl hba.le)
    intro i hi
    obtain ⟨j, hj, hjl, _⟩ := Profile.mem_cells.mp hi
    by_contra! hlt
    have hjb : j < b := by
      change j.val < b.val
      omega
    have hlt' := P.zeta_strictAnti hjb
    rcases hy j with h | h <;> omega
  have hhi : diagHi P.cells k = (a : ℤ) := by
    apply diagHi_eq_of (hcell a hba.le le_rfl)
    intro i hi
    obtain ⟨j, hj, _, hjr⟩ := Profile.mem_cells.mp hi
    by_contra! hlt
    have haj : a < j := by
      change a.val < j.val
      omega
    have hlt' := P.xi_strictAnti haj
    rcases hx j with h | h <;> omega
  have hidx : b.val < a.val := hba
  rw [height, hlo, hhi]
  exact ⟨rfl, by omega⟩

private theorem succAbove_val {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  have he : i.castSucc < p ↔ i.val < p.val := Iff.rfl
  by_cases h : i.val < p.val
  · simp only [Fin.succAbove_of_castSucc_lt _ _ (he.mpr h), ite_eq_left h, Fin.val_castSucc]
  · simp only [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt (mt he.mp h)), ite_eq_right h,
      Fin.val_succ]

private theorem image_succAbove_eq_erase {n : ℕ} (f : Fin (n + 1) → ℤ)
    (hf : Function.Injective f) (p : Fin (n + 1)) :
    Finset.univ.image (f ∘ p.succAbove) = (Finset.univ.image f).erase (f p) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨fun he => Fin.succAbove_ne p i (hf he), ⟨p.succAbove i, rfl⟩⟩
  · rintro ⟨hne, j, rfl⟩
    have hj : j ≠ p := fun he => hne (congrArg f he)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    exact ⟨i, rfl⟩

private theorem nativeRows_cells {n : ℕ} (P : Profile n) :
    nativeRows P.cells = Finset.univ.image P.xi :=
  congrArg (fun S : AnyProfile => Finset.univ.image S.2.xi) (cellProfile_cells P)

private theorem nativeColumns_cells {n : ℕ} (P : Profile n) :
    nativeColumns P.cells = Finset.univ.image P.zeta :=
  congrArg (fun S : AnyProfile => Finset.univ.image S.2.zeta) (cellProfile_cells P)

/-- The physical complementary minor at a strictly least short site has an actual connected
child, with the exact surviving lists, unchanged terminal span, and area deficit equal to the
deleted raw. No uniqueness is needed for this geometry; selecting a single summand of a
derivative is a separate assertion. -/
theorem strict_least_site_realization {n : ℕ} (P : Profile (n + 1)) (a b : Fin (n + 2))
    (hab : rawIndex P a b = minPositiveRawIndex P)
    (hstrict : minPositiveRawIndex P < minDiagonalIndex P) :
    ∃ Q : Profile n,
      Q.xi = P.xi ∘ a.succAbove ∧ Q.zeta = P.zeta ∘ b.succAbove ∧
      IsConnectedSkew Q.cells ∧
      Q.schur = ((jtMatrix P.xi P.zeta).submatrix a.succAbove b.succAbove).det ∧
      span Q.cells = span P.cells ∧
      (P.cells.card : ℤ) = Q.cells.card + minPositiveRawIndex P ∧
      Q.cells.card < P.cells.card := by
  have hba := (strict_least_site_geometry P a b hab hstrict).1
  have hidx : b.val < a.val := hba
  have ha0 : a.succAbove (0 : Fin (n + 1)) = 0 :=
    Fin.succAbove_ne_zero_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le b) hba))
  have hbLast : b.succAbove (Fin.last n) = Fin.last (n + 1) :=
    Fin.succAbove_ne_last_last (ne_of_lt (lt_of_lt_of_le hba (Fin.le_last a)))
  let B : Profile.BetaPair n := {
    xi := P.xi ∘ a.succAbove
    zeta := P.zeta ∘ b.succAbove
    xi_strictAnti := P.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove _)
    zeta_strictAnti := P.zeta_strictAnti.comp_strictMono (Fin.strictMono_succAbove _)
    zeta_last := by simp [hbLast, P.zeta_last]
    xi_last_pos := P.xi_pos _
    zeta_le_xi_succ u := by
      have hu := u.isLt
      have hc : (b.succAbove u.castSucc).val < n + 1 := by
        rw [succAbove_val]
        simp only [Fin.val_castSucc]
        split_ifs <;> omega
      let j : Fin (n + 1) := ⟨(b.succAbove u.castSucc).val, hc⟩
      have hj : j.castSucc = b.succAbove u.castSucc := Fin.ext rfl
      have hr : a.succAbove u.succ ≤ j.succ := by
        change (a.succAbove u.succ).val ≤ (b.succAbove u.castSucc).val + 1
        rw [succAbove_val, succAbove_val]
        simp only [Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> omega
      change P.zeta (b.succAbove u.castSucc) ≤ P.xi (a.succAbove u.succ)
      rw [← hj]
      exact (P.zeta_le_xi_succ j).trans (P.xi_strictAnti.antitone hr)
  }
  let Q : Profile n := Profile.ofBetaPair B
  have hB : Q.toBetaPair = B := (Profile.equivBetaPair (n := n)).right_inv B
  have hX : Q.xi = P.xi ∘ a.succAbove := congrArg Profile.BetaPair.xi hB
  have hY : Q.zeta = P.zeta ∘ b.succAbove := congrArg Profile.BetaPair.zeta hB
  have hXR : nativeRows Q.cells = (nativeRows P.cells).erase (P.xi a) := by
    rw [nativeRows_cells, nativeRows_cells, hX]
    exact image_succAbove_eq_erase P.xi P.xi_strictAnti.injective a
  have hYC : nativeColumns Q.cells = (nativeColumns P.cells).erase (P.zeta b) := by
    rw [nativeColumns_cells, nativeColumns_cells, hY]
    exact image_succAbove_eq_erase P.zeta P.zeta_strictAnti.injective b
  have hxa : P.xi a ∈ nativeRows P.cells := by
    rw [nativeRows_cells]
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have hyb : P.zeta b ∈ nativeColumns P.cells := by
    rw [nativeColumns_cells]
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  have harea := area_of_native_flag_deletion P.isConnectedSkew_cells Q.isConnectedSkew_cells
    hxa hyb hXR hYC
  change (P.cells.card : ℤ) = Q.cells.card + rawIndex P a b at harea
  rw [hab] at harea
  refine ⟨Q, hX, hY, Q.isConnectedSkew_cells, ?_, ?_, harea, ?_⟩
  · rw [schur_eq_det_jtMatrix, hX, hY, jtMatrix_submatrix]
  · exact_mod_cast (show (span Q.cells : ℤ) = (span P.cells : ℤ) by
      rw [Q.span_cells, P.span_cells, hX, Function.comp_apply, ha0])
  · have hpos := (min_positive_raw_index_spec P).1
    omega

end SkewAreaInduction
