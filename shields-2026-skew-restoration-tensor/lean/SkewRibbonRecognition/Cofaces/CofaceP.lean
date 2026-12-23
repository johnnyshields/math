-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceP.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceP.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceP.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceNumerator
import SkewRibbonRecognition.Cofaces.CofaceBlocks

/-!
# The numerator coefficients `P_a` as quotients of skew Schur functions

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`), the closed form of `P_a`.

`P_a = [HG]_a = h_a - r T⁻¹ b` with `r = (h_{a - ζ_j})`.  For an insertion value `a` that is not a
row, it is `(-1)^{|X_J ∩ (0,a)|}` times the Schur function of an actual connected diagram (rows
`X ∪ {a}`, columns `Y`, both restricted to the retained blocks) over the Schur function of the
retained blocks.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing
open scoped Matrix

/-- The beta cells of two lists of any length. -/
def betaCellsG {m : ℕ} (ξ ζ : Fin m → ℤ) : Diagram :=
  Finset.univ.biUnion fun i : Fin m =>
    (Finset.Ico (ζ i + i) (ξ i + i)).image fun j => ((i : ℤ), j)

theorem det_lowerBlock_eq_cellSchurG {m : ℕ} {ξC ζC : Fin m → ℤ} (hξ : StrictAnti ξC)
    (hζ : StrictAnti ζC) (hζpos : ∀ j, 0 < ζC j) (hle : ∀ j, ζC j ≤ ξC j) :
    (jtMatrix ξC ζC).det = cellSchur (betaCellsG ξC ζC) := by
  cases m with
  | zero =>
    have : betaCellsG ξC ζC = ∅ := by simp [betaCellsG]
    rw [this, cellSchur_empty]; simp
  | succ m => exact det_lowerBlock_eq_cellSchur hξ hζ hζpos hle

/-- **`ph:coface-data`, the coefficients `P_a`, at the list level.** -/
theorem coface_P {c m : ℕ} {ξ ζ : Fin (c + m) → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) (hζpos : ∀ j, 0 < ζ j) (hξpos : ∀ i, 0 < ξ i)
    (hcut : ∀ (i : Fin m) (j : Fin c), ξ (Fin.natAdd c i) < ζ (Fin.castAdd m j)) (a : ℤ)
    (ha0 : 0 < a) (hr : ∀ j : Fin c, a < ζ (Fin.castAdd m j)) (p : Fin (m + 1))
    (hp : ∀ i : Fin m, i.val < p.val ↔ a < ξ (Fin.natAdd c i))
    (hne : ∀ i : Fin m, ξ (Fin.natAdd c i) ≠ a)
    (E1 : ∀ j : Fin m, j.val + 1 = p.val → ζ (Fin.natAdd c j) ≤ a)
    (E2 : ∀ j : Fin m, ∀ hj : j.val + 1 < m, j.val + 1 < p.val →
      ζ (Fin.natAdd c j) ≤ ξ (Fin.natAdd c ⟨j.val + 1, hj⟩)) :
    ∃ S : Profile m, IsConnectedSkew S.cells ∧
      S.xi = sortedRows (fun i => ξ (Fin.natAdd c i)) a p ∧
      S.zeta = borderedCols (fun j => ζ (Fin.natAdd c j)) ∧
      algebraMap Lambda (FractionRing Lambda) (hh a) -
          rowVecF ζ a ⬝ᵥ ((jtF ξ ζ)⁻¹ *ᵥ zeroCol ξ) =
        (-1) ^ (m - p.val) * algebraMap Lambda (FractionRing Lambda) (cellSchur S.cells) /
          algebraMap Lambda (FractionRing Lambda)
            (cellSchur (betaCellsG (fun i => ξ (Fin.natAdd c i)) fun j => ζ (Fin.natAdd c j))) := by
  set ξC : Fin m → ℤ := fun i => ξ (Fin.natAdd c i) with hξC
  set ζC : Fin m → ℤ := fun j => ζ (Fin.natAdd c j) with hζC
  have hlt : ∀ (i j : Fin m), i < j → Fin.natAdd c i < Fin.natAdd c j := fun i j hij =>
    Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
  have hξC' : StrictAnti ξC := fun i j hij => hξ (hlt i j hij)
  have hζC' : StrictAnti ζC := fun i j hij => hζ (hlt i j hij)
  have hleC : ∀ j, ζC j ≤ ξC j := fun j => hle _
  let BS := numeratorPairA ξC ζC a p hξC' hζC' (fun j => hζpos _) (fun i => hξpos _) ha0 hp hne
    hleC E1 E2
  refine ⟨Profile.ofBetaPair BS, Profile.isConnectedSkew_cells _, ?_, ?_, ?_⟩
  · exact congrArg Profile.BetaPair.xi (Profile.equivBetaPair.right_inv BS)
  · exact congrArg Profile.BetaPair.zeta (Profile.equivBetaPair.right_inv BS)
  · have hx := congrArg Profile.BetaPair.xi (Profile.equivBetaPair.right_inv BS)
    have hz := congrArg Profile.BetaPair.zeta (Profile.equivBetaPair.right_inv BS)
    have hSchur : cellSchur (Profile.ofBetaPair BS).cells =
        (jtMatrix (sortedRows ξC a p) (borderedCols ζC)).det := by
      rw [cellSchur_cells, schur_eq_det_jtMatrix]
      exact congrArg₂ (fun x y => (jtMatrix x y).det) hx hz
    have hnum := numerator_coefficient hξ hζ hle hcut a hr
    have hdet := det_bordered_sorted ξC ζC a p
    have hCdet : (lowerBlock ξ ζ).det ≠ 0 := det_jtF_ne_zero hξC' hζC' hleC
    have hden := det_lowerBlock_eq_cellSchurG hξC' hζC' (fun j => hζpos _) hleC
    have e1 : lowerBlock ξ ζ = jtF ξC ζC := rfl
    rw [hnum, hdet, hSchur, ← hden, det_jtF, e1, det_jtF]

/-- The coefficient `P_a = [HG]_a = h_a - r T⁻¹ b` of the numerator. -/
noncomputable def cofaceP {n : ℕ} (P : Profile n) (a : ℤ) : FractionRing Lambda :=
  algebraMap Lambda (FractionRing Lambda) (hh a) -
    rowVecF (properCols P) a ⬝ᵥ
      ((jtF (properRows P) (properCols P))⁻¹ *ᵥ zeroCol (properRows P))

theorem span_component_betaCellsG_lt {m : ℕ} {ξ ζ : Fin m → ℤ} (hξ : StrictAnti ξ)
    (hζpos : ∀ j, 0 < ζ j) (hle : ∀ j, ζ j ≤ ξ j) {C : Diagram}
    (hC : C ∈ edgeComponents (betaCellsG ξ ζ)) (hm : 0 < m) :
    (span C : ℤ) < ξ ⟨0, hm⟩ := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact span_component_betaCells_lt hξ hζpos hle hC

theorem sum_borderedRows {m : ℕ} (ξ : Fin m → ℤ) (a : ℤ) :
    ∑ i, borderedRows ξ a i = ∑ i, ξ i + a := by
  rw [Fin.sum_univ_castSucc]
  simp [borderedRows]

theorem sum_borderedCols {m : ℕ} (ζ : Fin m → ℤ) : ∑ i, borderedCols ζ i = ∑ i, ζ i := by
  rw [Fin.sum_univ_castSucc]
  simp [borderedCols]

/-- The profile's area exceeds the numerator board's: the difference is
`N - a + ∑_{i<c}(ξ_i - ζ_i) > 0`. -/
theorem card_numeratorA_lt {c m : ℕ} (P : Profile (c + m)) (S : Profile m) (a : ℤ)
    (p : Fin (m + 1)) (haN : a < P.xi 0)
    (hSx : S.xi = sortedRows (fun i => properRows P (Fin.natAdd c i)) a p)
    (hSz : S.zeta = borderedCols (fun j => properCols P (Fin.natAdd c j))) :
    S.cells.card < P.cells.card := by
  have hS := card_cells_int S
  rw [Finset.sum_sub_distrib] at hS
  have hsr : ∑ i, S.xi i = ∑ i, properRows P (Fin.natAdd c i) + a := by
    rw [hSx]
    unfold sortedRows
    rw [show (∑ i, (borderedRows (fun i => properRows P (Fin.natAdd c i)) a ∘ moveLast p) i) =
      ∑ i, borderedRows (fun i => properRows P (Fin.natAdd c i)) a i from
      Equiv.sum_comp (moveLast p) _]
    exact sum_borderedRows _ _
  have hsz : ∑ i, S.zeta i = ∑ i, properCols P (Fin.natAdd c i) := by
    rw [hSz]; exact sum_borderedCols _
  have hP2 : (P.cells.card : ℤ) = P.xi 0 + ∑ i : Fin (c + m), properRows P i -
      ∑ i : Fin (c + m), properCols P i := by
    have := Fin.sum_univ_succ (fun i => P.xi i) (n := c + m)
    have h2 := Fin.sum_univ_castSucc (fun i => P.zeta i) (n := c + m)
    simp only [properRows, properCols]
    rw [P.zeta_last] at h2
    rw [card_cells_int, Finset.sum_sub_distrib]
    omega
  rw [Fin.sum_univ_add (fun i => properRows P i), Fin.sum_univ_add (fun i => properCols P i)] at hP2
  have hnn : 0 ≤ ∑ i : Fin c, (properRows P (Fin.castAdd m i) - properCols P (Fin.castAdd m i)) :=
    Finset.sum_nonneg fun i _ => by have := properCols_le_rows P (Fin.castAdd m i); omega
  rw [Finset.sum_sub_distrib] at hnn
  rw [hsr, hsz] at hS
  have : (S.cells.card : ℤ) < P.cells.card := by omega
  exact_mod_cast this

/-- **`ph:coface-data`, the coefficients `P_a`.**  For a value `a` strictly between `0` and the top
label that is not a row of the profile, `P_a = (-1)^e` times the function of an actual connected
diagram `S` (rows `X ∪ {a}` and columns `Y` of the retained blocks) over the function of the
retained blocks `D`, where `e` counts the rows below `a`. -/
theorem coface_P_actual {n : ℕ} (P : Profile n) (a : ℤ) (ha0 : 0 < a)
    (hne : ∀ i, P.xi i ≠ a) (haN : a < P.xi 0) :
    ∃ (m : ℕ) (S : Profile m) (D : Diagram), IsConnectedSkew S.cells ∧
      S.cells.card < P.cells.card ∧ (∀ C ∈ edgeComponents D, span C < span S.cells) ∧ IsSkew D ∧
      cofaceP P a = (-1) ^ (Finset.univ.filter fun i : Fin n => properRows P i < a).card *
        algebraMap Lambda (FractionRing Lambda) (cellSchur S.cells) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur D) := by
  obtain ⟨c, t, hct, htn, hcut, hr, hrow, E1, E2⟩ := exists_insertion_block
    (properRows_strictAnti P) (properCols_strictAnti P) (properCols_le_rows P) a
    (fun i => hne i.succ)
  obtain ⟨m, rfl⟩ : ∃ m, n = c + m := ⟨n - c, by omega⟩
  have hpm : t - c ≤ m := by omega
  set p : Fin (m + 1) := ⟨t - c, by omega⟩ with hpdef
  have hv : ∀ i : Fin m, (Fin.natAdd c i).val = c + i.val := fun i => by simp
  obtain ⟨S, hS, hSx, hSz, hEq⟩ := coface_P (ξ := properRows P) (ζ := properCols P)
    (properRows_strictAnti P) (properCols_strictAnti P) (properCols_le_rows P)
    (properCols_pos P) (fun i => P.xi_pos _)
    (fun i j => hcut _ _ (by simp) (by simp)) a ha0
    (fun j => hr _ (by simp)) p
    (fun i => by rw [← hrow]; simp only [hpdef, hv]; omega)
    (fun i => hne _)
    (fun j hj => E1 _ (by simp) (by simp only [hpdef] at hj; simp; omega))
    (fun j hj hjp => by
      have := E2 (Fin.natAdd c j) (by simp; omega) (by simp) (by simp only [hpdef] at hjp; simp; omega)
      have e : (⟨(Fin.natAdd c j).val + 1, by simp; omega⟩ : Fin (c + m)) =
          Fin.natAdd c ⟨j.val + 1, hj⟩ := Fin.ext (by simp; omega)
      simpa only [e] using this)
  refine ⟨m, S, betaCellsG (fun i => properRows P (Fin.natAdd c i))
    fun j => properCols P (Fin.natAdd c j), hS,
    card_numeratorA_lt P S a p haN hSx hSz, ?_, ?_, ?_⟩
  · intro C hC
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · subst hm0
      have : betaCellsG (fun i : Fin 0 => properRows P (Fin.natAdd c i))
          (fun j : Fin 0 => properCols P (Fin.natAdd c j)) = ∅ := by simp [betaCellsG]
      rw [this] at hC
      simp [edgeComponents_empty] at hC
    · have hlt : ∀ (i j : Fin m), i < j → Fin.natAdd c i < Fin.natAdd c j := fun i j hij =>
        Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
      have h1 := span_component_betaCellsG_lt
        (ξ := fun i => properRows P (Fin.natAdd c i)) (ζ := fun j => properCols P (Fin.natAdd c j))
        (fun i j hij => properRows_strictAnti P (hlt i j hij)) (fun j => properCols_pos P _)
        (fun j => properCols_le_rows P _) hC hm
      have h2 := Profile.span_cells S
      have h3 : (properRows P (Fin.natAdd c ⟨0, hm⟩) : ℤ) ≤ S.xi 0 := by
        rw [hSx]
        by_cases hp0 : 0 < p.val
        · rw [sortedRows_of_lt _ a p 0 (by simpa using hp0) hm]; exact le_rfl
        · have hp0' : (0 : Fin (m + 1)) = p := Fin.ext (by simp only [hpdef] at hp0 ⊢; simp; omega)
          rw [hp0', sortedRows_self]
          have hnot : ¬ a < properRows P (Fin.natAdd c ⟨0, hm⟩) := by
            rw [← hrow]; simp only [hpdef] at hp0; simp; omega
          omega
      have : (span C : ℤ) < span S.cells := by rw [h2]; omega
      exact_mod_cast this
  · rcases Nat.eq_zero_or_pos m with hm0 | hm
    · subst hm0
      have : betaCellsG (fun i : Fin 0 => properRows P (Fin.natAdd c i))
          (fun j : Fin 0 => properCols P (Fin.natAdd c j)) = ∅ := by simp [betaCellsG]
      rw [this]
      intro x hx; simp at hx
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hlt : ∀ (i j : Fin (m' + 1)), i < j → Fin.natAdd c i < Fin.natAdd c j := fun i j hij =>
        Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
      exact isSkew_betaCells (fun i j hij => properRows_strictAnti P (hlt i j hij))
        (fun i j hij => properCols_strictAnti P (hlt i j hij)) fun j => (properCols_pos P _).le
  · have hcard : (Finset.univ.filter fun i : Fin (c + m) => properRows P i < a).card =
        m - p.val := by
      have h1 : (Finset.univ.filter fun i : Fin (c + m) => properRows P i < a) =
          Finset.univ.filter fun i : Fin (c + m) => ¬ (i.val < t) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hrow i]
        have := hne i.succ
        have h2 : properRows P i ≠ a := this
        constructor
        · intro h; omega
        · intro h; exact lt_of_le_of_ne (not_lt.mp h) h2
      have h3 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (c + m)))) (fun i : Fin (c + m) => i.val < t)
      have h4 : (Finset.univ.filter fun i : Fin (c + m) => i.val < t).card = t := by
        have := Fin.card_filter_val_lt (n := c + m) (m := t)
        rw [this]; omega
      rw [h1]
      simp only [Finset.card_univ, Fintype.card_fin] at h3
      simp only [hpdef]
      omega
    rw [hcard]
    exact hEq

end SkewRibbonRecognition
