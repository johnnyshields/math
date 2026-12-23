-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CapRelations.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CapRelations.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CapRelations.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.CapCoframe
import SkewRibbonRecognition.Endpoints.CapLeftCoframe
import SkewRibbonRecognition.Comparison.EndpointData

/-!
# Caps as caps of beta diagrams

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The flag formulas of a content window, read on the profiles, say that the beta diagram of the cap `B`
is a cap of the beta diagram of `W` in the sense of `IsCapOf`, and that of `D` is a left cap shifted
by `w`.  This is the bookkeeping that connects the profile lists to the truncation theorems.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewRibbonRecognition.Comparison

variable {n n' : ℕ}

theorem exists_succ_xi_iff (P : Profile n) (x : ℤ) :
    (∃ i : Fin n, P.xi i.succ = x) ↔ (∃ i, P.xi i = x) ∧ x < P.xi 0 := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨i.succ, hi⟩, by rw [← hi]; exact P.xi_strictAnti (Fin.succ_pos i)⟩
  · rintro ⟨⟨i, hi⟩, hx⟩
    have hi0 : i ≠ 0 := by rintro rfl; omega
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    exact ⟨j, hi⟩

theorem exists_castSucc_zeta_iff (P : Profile n) (y : ℤ) :
    (∃ j : Fin n, P.zeta j.castSucc = y) ↔ (∃ j, P.zeta j = y) ∧ 0 < y := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨⟨j.castSucc, hj⟩, ?_⟩
    have := P.zeta_strictAnti (Fin.castSucc_lt_last j)
    rw [P.zeta_last] at this
    omega
  · rintro ⟨⟨j, hj⟩, hy⟩
    have hjl : j ≠ Fin.last n := by rintro rfl; rw [P.zeta_last] at hj; omega
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
    exact ⟨k, hj⟩

theorem zeta_lt_xi_zero (P : Profile n) (j : Fin (n + 1)) : P.zeta j < P.xi 0 := by
  have := P.xi_sub_zeta j
  have := P.r_pos j
  have := P.xi_strictAnti.antitone (Fin.zero_le j)
  omega

/-- The flags of a cap `PB` of `PW` below the span `δ = PB.xi 0` agree with those of `PW`. -/
theorem isCapOf_of_flags (PW : Profile n) (PB : Profile n') (hδ : PB.xi 0 ≤ PW.xi 0)
    (hX : ∀ k : ℤ, 1 ≤ k → k < PB.xi 0 → ((∃ i, PB.xi i = k) ↔ ∃ i, PW.xi i = k))
    (hY : ∀ k : ℤ, 1 ≤ k → k < PB.xi 0 → ((∃ j, PB.zeta j = k) ↔ ∃ j, PW.zeta j = k)) :
    IsCapOf (betaDiagramOf PW) (betaDiagramOf PB) where
  rowsSub i := by
    have h1 : PB.xi i.succ < PB.xi 0 := PB.xi_strictAnti (Fin.succ_pos i)
    have h2 := PB.xi_pos i.succ
    have := (hX _ h2 h1).mp ⟨_, rfl⟩
    exact (exists_succ_xi_iff PW (PB.xi i.succ)).mpr ⟨this, by omega⟩
  rowsLt i' hlt := by
    have h2 := PW.xi_pos i'.succ
    have : ∃ i, PB.xi i = PW.xi i'.succ := (hX _ h2 hlt).mpr ⟨_, rfl⟩
    exact (exists_succ_xi_iff PB (PW.xi i'.succ)).mpr ⟨this, hlt⟩
  colsSub j := by
    have h1 : 0 < PB.zeta j.castSucc := by
      have := PB.zeta_strictAnti (Fin.castSucc_lt_last j)
      rw [PB.zeta_last] at this; exact this
    have h2 := zeta_lt_xi_zero PB j.castSucc
    have := (hY _ h1 h2).mp ⟨_, rfl⟩
    exact (exists_castSucc_zeta_iff PW (PB.zeta j.castSucc)).mpr ⟨this, h1⟩
  colsLt j' hlt := by
    have h1 : 0 < PW.zeta j'.castSucc := by
      have := PW.zeta_strictAnti (Fin.castSucc_lt_last j')
      rw [PW.zeta_last] at this; exact this
    have : ∃ j, PB.zeta j = PW.zeta j'.castSucc := (hY _ h1 hlt).mpr ⟨_, rfl⟩
    exact (exists_castSucc_zeta_iff PB (PW.zeta j'.castSucc)).mpr ⟨this, h1⟩
  normW := PW.zeta_last
  normB := PB.zeta_last

/-- The shifted version: the proper rows and columns of `PD`, moved up by `s`, are those of `PW`
above `s`. -/
theorem isLeftCapOf_of_flags (PW : Profile n) (PD : Profile n') (s : ℤ) (hs : 0 ≤ s)
    (htop : PW.xi 0 = PD.xi 0 + s)
    (hX : ∀ k : ℤ, 1 ≤ k → k < PD.xi 0 → ((∃ i, PD.xi i = k) ↔ ∃ i, PW.xi i = k + s))
    (hY : ∀ k : ℤ, 1 ≤ k → k < PD.xi 0 → ((∃ j, PD.zeta j = k) ↔ ∃ j, PW.zeta j = k + s)) :
    IsLeftCapOf (betaDiagramOf PW) (betaDiagramOf PD) s where
  rowsSub i := by
    have h1 : PD.xi i.succ < PD.xi 0 := PD.xi_strictAnti (Fin.succ_pos i)
    have h2 := PD.xi_pos i.succ
    have := (hX _ h2 h1).mp ⟨_, rfl⟩
    exact (exists_succ_xi_iff PW (PD.xi i.succ + s)).mpr ⟨this, by omega⟩
  rowsGt i' hgt := by
    have h2 : PW.xi i'.succ < PW.xi 0 := PW.xi_strictAnti (Fin.succ_pos i')
    have : ∃ i, PD.xi i = PW.xi i'.succ - s := by
      refine (hX _ (by simp only [betaDiagramOf] at hgt ⊢; omega) (by omega)).mpr ⟨_, by ring⟩
    obtain ⟨i, hi⟩ := (exists_succ_xi_iff PD (PW.xi i'.succ - s)).mpr ⟨this, by omega⟩
    exact ⟨i, by simp only [betaDiagramOf]; omega⟩
  colsSub j := by
    have h1 : 0 < PD.zeta j.castSucc := by
      have := PD.zeta_strictAnti (Fin.castSucc_lt_last j)
      rw [PD.zeta_last] at this; exact this
    have h2 := zeta_lt_xi_zero PD j.castSucc
    have := (hY _ h1 h2).mp ⟨_, rfl⟩
    exact (exists_castSucc_zeta_iff PW (PD.zeta j.castSucc + s)).mpr ⟨this, by omega⟩
  colsGt j' hgt := by
    have h1 : 0 < PW.zeta j'.castSucc := by
      have := PW.zeta_strictAnti (Fin.castSucc_lt_last j')
      rw [PW.zeta_last] at this; exact this
    have h2 := zeta_lt_xi_zero PW j'.castSucc
    have : ∃ j, PD.zeta j = PW.zeta j'.castSucc - s := by
      refine (hY _ (by simp only [betaDiagramOf] at hgt ⊢; omega) (by omega)).mpr ⟨_, by ring⟩
    obtain ⟨j, hj⟩ := (exists_castSucc_zeta_iff PD (PW.zeta j'.castSucc - s)).mpr ⟨this, by simp only [betaDiagramOf] at hgt; omega⟩
    exact ⟨j, by simp only [betaDiagramOf]; omega⟩
  top := by simp only [betaDiagramOf]; exact htop
  normW := PW.zeta_last
  normD := PD.zeta_last

end SkewRibbonRecognition.Endpoints
