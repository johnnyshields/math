/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedOffsetBirthCounts
import SkewRestorationBash.Exit.StraightHeadCapPair
import SkewRestorationBash.Exit.SingleFaithfulBeta
import SkewRestorationBash.Exit.BalancedCapMultiplicity

/-!
# The determinant of an actual cap is the determinant of its weak cap

A determinant of a matrix indexed by an injective flag list depends only on the range of the list,
when the same list indexes rows and columns.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewCoframeRigidity.Coframe (CohField)

/-- **The principal minor on an injective list depends only on its range.** -/
theorem det_submatrix_range {R : Type*} [CommRing R] {r n : ℕ} (M : Matrix (Fin r) (Fin r) R)
    (T : Finset (Fin r)) (f : Fin n → Fin r) (hf : Function.Injective f)
    (hrange : Set.range f = ↑T) :
    (M.submatrix f f).det =
      (M.submatrix (Subtype.val : T → Fin r) (Subtype.val : T → Fin r)).det := by
  classical
  let e : Fin n ≃ T := Equiv.ofBijective (fun i => ⟨f i, by
      have : f i ∈ Set.range f := ⟨i, rfl⟩
      rw [hrange] at this; exact this⟩)
    ⟨fun a b h => hf (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      have : x ∈ Set.range f := by rw [hrange]; exact hx
      obtain ⟨i, hi⟩ := this
      exact ⟨i, Subtype.ext hi⟩⟩
  have h := Matrix.det_submatrix_equiv_self e
    (M.submatrix (Subtype.val : T → Fin r) (Subtype.val : T → Fin r))
  rw [← h]
  rfl

/-- The profile Jacobi–Trudi matrix of a profile `P`: the entry `(i, j)` is `h_{ξ_{i+1} - ζ_j}`. -/
noncomputable def profileJT {r : ℕ} (P : Profile r) : Matrix (Fin r) (Fin r) Lambda :=
  Matrix.of fun i j => hh (P.xi i.succ - P.zeta j.castSucc)

/-- **The determinant of the lower weak cap is a principal minor of the profile matrix.** -/
theorem lowerWeakCap_detA {r : ℕ} (P : Profile r) (p : ℕ) :
    (lowerWeakCap (profileProperCap P) p).detA =
      ((profileJT P).submatrix
        (Subtype.val : (lowerCapSlots (profileProperCap P) p) → Fin r)
        (Subtype.val : (lowerCapSlots (profileProperCap P) p) → Fin r)).det := by
  classical
  have hmat : SkewCofactorIndependence.betaBoard (lowerWeakCap (profileProperCap P) p).X
      (lowerWeakCap (profileProperCap P) p).Y =
      (profileJT P).submatrix ((lowerCapSlots (profileProperCap P) p).orderEmbOfFin rfl)
        ((lowerCapSlots (profileProperCap P) p).orderEmbOfFin rfl) := by
    ext a b
    simp only [SkewCofactorIndependence.betaBoard, Matrix.of_apply, Matrix.submatrix_apply,
      profileJT]
    rw [SkewRibbonRecognition.Endpoints.complete_eq_hh]
    rfl
  unfold WeakCap.detA
  rw [hmat]
  exact det_submatrix_range (profileJT P) (lowerCapSlots (profileProperCap P) p) _
    (RelEmbedding.injective _) (by simp [Finset.range_orderEmbOfFin])

section CapSide

open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast rowPos_strictAnti
  rowPos_sub_colPos)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))

theorem colPos_strictAnti {n : ℕ} (D : SkewCofactorIndependence.BetaDiagram (n + 1)) :
    StrictAnti (colPos D) := by
  intro i j hij
  have h := D.col_strictAnti (show i.castSucc < j.castSucc from by simpa using hij)
  have hi := colPos_cast D i
  have hj := colPos_cast D j
  have : (colPos D j : ℤ) < colPos D i := by omega
  exact_mod_cast this

/-- **The determinant of an actual cap board is a principal minor of the profile matrix.**  For a
board `C` over the physical raw matrix with the rows and columns of the actual cap of `D`, the
coherent determinant, fixed at the unit and read in the original raws, is the principal minor of
`profileJT` on the slots before the cut. -/
theorem cap_coherentDet_minor {D : Diagram} {w : ℕ} (A : OneTailActualCap D w)
    (C : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (hrows : C.rows = A.rows)
    (hcols : C.cols = A.cols) :
    MvPolynomial.map (Int.castRingHom ℚ) (biasFixUnit w C.toBias.coherentDet) =
      ((profileJT (cellProfile D).2).submatrix
        (Subtype.val : (Finset.univ.filter fun i : Fin (cellProfile D).1 =>
            rowPos (nativeBeta D) i < w + 1) → Fin (cellProfile D).1)
        (Subtype.val : (Finset.univ.filter fun i : Fin (cellProfile D).1 =>
            rowPos (nativeBeta D) i < w + 1) → Fin (cellProfile D).1)).det := by
  classical
  set T : Finset (Fin (cellProfile D).1) := Finset.univ.filter fun i : Fin (cellProfile D).1 =>
    rowPos (nativeBeta D) i < w + 1 with hT
  have hmemR : ∀ a, C.rowEmb a ∈ A.rows := fun a => by
    rw [← hrows]; exact (C.rowIso a).property
  have hmemC : ∀ a, C.colEmb a ∈ A.cols := fun a => by
    rw [← hcols]; exact (C.colIso a).property
  let s : Fin C.rank → MarkedCapSeat D w := fun a => A.rowEquiv.symm ⟨C.rowEmb a, hmemR a⟩
  let t : Fin C.rank → MarkedCapSeat D w := fun a => A.colEquiv.symm ⟨C.colEmb a, hmemC a⟩
  have hs : ∀ a, rowPos (nativeBeta D) (s a).val = (C.rowEmb a).val := fun a => by
    have h := A.row_position (s a)
    simp only [s, Equiv.apply_symm_apply] at h
    exact h.symm
  have ht : ∀ a, colPos (nativeBeta D) (t a).val = (C.colEmb a).val := fun a => by
    have h := A.col_position (t a)
    simp only [t, Equiv.apply_symm_apply] at h
    exact h.symm
  -- both lists are strictly decreasing in the profile index
  have hgs : StrictAnti (fun a => (s a).val) := by
    intro a b hab
    change (s b).val < (s a).val
    by_contra hle
    push Not at hle
    have h1 := (rowPos_strictAnti (nativeBeta D)).antitone hle
    have h2 : (C.rowEmb a).val < (C.rowEmb b).val := C.rowEmb_strictMono hab
    rw [hs, hs] at h1
    omega
  have hgt : StrictAnti (fun a => (t a).val) := by
    intro a b hab
    change (t b).val < (t a).val
    by_contra hle
    push Not at hle
    have h1 := (colPos_strictAnti (nativeBeta D)).antitone hle
    have h2 : (C.colEmb a).val < (C.colEmb b).val := C.colEmb_strictMono hab
    rw [ht, ht] at h1
    omega
  have hTcard : T.card = C.rank := by
    have h1 : T.card = Fintype.card (MarkedCapSeat D w) := by
      rw [Fintype.card_subtype]
    have h2 : Fintype.card (MarkedCapSeat D w) = A.rows.card := by
      rw [← Fintype.card_coe A.rows]
      exact Fintype.card_congr A.rowEquiv
    rw [h1, h2, ← hrows]
  have hsT : ∀ a, (s a).val ∈ T := fun a => by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (s a).property
  have htT : ∀ a, (t a).val ∈ T := fun a => by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (t a).property
  -- the two lists coincide
  have hst : ∀ a, (s a).val = (t a).val := by
    have e1 := Finset.orderEmbOfFin_unique hTcard (f := fun a => (s (Fin.rev a)).val)
      (fun a => hsT _) (by
        intro a b hab
        exact hgs (Fin.rev_lt_rev.mpr hab))
    have e2 := Finset.orderEmbOfFin_unique hTcard (f := fun a => (t (Fin.rev a)).val)
      (fun a => htT _) (by
        intro a b hab
        exact hgt (Fin.rev_lt_rev.mpr hab))
    intro a
    have := congrFun (e1.trans e2.symm) (Fin.rev a)
    simpa using this
  -- the determinant
  have hdet := CornerGluing.map_integralBetaDet (k := C.rank)
    (fun a => ((C.rowEmb a).val : ℤ)) (fun a => ((C.colEmb a).val : ℤ))
  have hfix : biasFixUnit w C.toBias.coherentDet = CornerGluing.integralBetaDet
      (fun a => ((C.rowEmb a).val : ℤ)) (fun a => ((C.colEmb a).val : ℤ)) :=
    BiasBoard.fixUnit_coherentDet C.toBias
  have hent : ∀ a b, ((C.rowEmb a).val : ℤ) - (C.colEmb b).val =
      (cellProfile D).2.xi (s a).val.succ - (cellProfile D).2.zeta (s b).val.castSucc := by
    intro a b
    have h := rowPos_sub_colPos (nativeBeta D) (s a).val (s b).val
    have hb : colPos (nativeBeta D) (s b).val = (C.colEmb b).val := by
      rw [hst b]; exact ht b
    rw [hs a, hb] at h
    exact h
  have hmat : (Matrix.of fun a b : Fin C.rank =>
      hh (((C.rowEmb a).val : ℤ) - ((C.colEmb b).val : ℤ))) =
      (profileJT (cellProfile D).2).submatrix (fun a => (s a).val) (fun a => (s a).val) := by
    apply Matrix.ext
    intro a b
    exact congrArg hh (hent a b)
  have hinj : Function.Injective (fun a => (s a).val) := hgs.injective
  have hrange : Set.range (fun a => (s a).val) = ↑T := by
    have hsub : Finset.univ.image (fun a => (s a).val) ⊆ T := fun x hx => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact hsT a
    have hcard : (Finset.univ.image (fun a => (s a).val)).card = T.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hTcard]
    have := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact hsT a
    · intro hx
      have : x ∈ Finset.univ.image (fun a => (s a).val) := by rw [← this] at hx; exact hx
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp this
      exact ⟨a, ha⟩
  rw [hfix, hdet]
  unfold CornerGluing.betaDet
  change (Matrix.of fun a b : Fin C.rank =>
      hh (((C.rowEmb a).val : ℤ) - ((C.colEmb b).val : ℤ))).det = _
  rw [hmat]
  exact det_submatrix_range (profileJT (cellProfile D).2) T _ hinj hrange

/-- The seats before the cut are the slots of the lower weak cap. -/
theorem seats_eq_lowerCapSlots (D : Diagram) (w : ℕ) :
    (Finset.univ.filter fun i : Fin (cellProfile D).1 => rowPos (nativeBeta D) i < w + 1) =
      lowerCapSlots (profileProperCap (cellProfile D).2) (w + 1) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lowerCapSlots]
  have h := rowPos_cast (nativeBeta D) i
  have hz : (nativeBeta D).col (Fin.last (cellProfile D).1) = 0 := (cellProfile D).2.zeta_last
  change rowPos (nativeBeta D) i < w + 1 ↔
    (profileProperCap (cellProfile D).2).X i < ((w + 1 : ℕ) : ℤ)
  have hx : (profileProperCap (cellProfile D).2).X i = (cellProfile D).2.xi i.succ := rfl
  rw [hx]
  have h' : (rowPos (nativeBeta D) i : ℤ) = (cellProfile D).2.xi i.succ := by
    rw [h]; change (cellProfile D).2.xi i.succ - (cellProfile D).2.zeta (Fin.last _) = _
    rw [(cellProfile D).2.zeta_last]; ring
  omega

/-- **The determinant of an actual cap is the determinant of the lower weak cap.** -/
theorem cap_capRational_eq_lowerWeakCap_detA {D : Diagram} {w : ℕ} (A : OneTailActualCap D w)
    (C : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (hrows : C.rows = A.rows)
    (hcols : C.cols = A.cols) :
    capRational C.toBias.coherentDet =
      (lowerWeakCap (profileProperCap (cellProfile D).2) (w + 1)).detA := by
  rw [lowerWeakCap_detA]
  unfold capRational
  rw [cap_coherentDet_minor A C hrows hcols, seats_eq_lowerCapSlots]

/-- **The determinant of the mapped actual cap is the determinant of the lower weak cap.** -/
theorem ofCut_capRational_eq_lowerWeakCap_detA {D : Diagram} {w : ℕ}
    (hc : HasPhysicalSquareCutBefore D (w + 1)) :
    capRational ((((OneTailActualCap.ofCut D w hc).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      (lowerWeakCap (profileProperCap (cellProfile D).2) (w + 1)).detA :=
  cap_capRational_eq_lowerWeakCap_detA (OneTailActualCap.ofCut D w hc) _ rfl rfl

end CapSide

end SkewRestorationBash
