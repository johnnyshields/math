-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedFlagsFromCoframes.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedFlagsFromCoframes.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedFlagsFromCoframes.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedCoframeSupport
import SkewRibbonRecognition.Cofaces.MatrixPowersChain
import SkewRibbonRecognition.Cofaces.FinePointCoframe
import SkewRibbonRecognition.Comparison.ActualSupport
import SkewRibbonRecognition.Children.SplProductEq

/-!
# Flags from the coframes at the landing letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the right and left
coframes of a profile over the landing letters are nonzero exactly at the flag positions, so an
equality of coframes is an equality of flags.

* `colSet_mem`, `colSet_rotate_mem`: the column sets in terms of the profile.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap

section Generic

variable {n : ℕ} (P : Profile n)

theorem betaYmem_iff (y : ℤ) :
    (∃ j : Fin (n + 1), P.zeta j = y) ↔ y = 0 ∨ (0 < y ∧ ∃ j : Fin n, P.zeta j.castSucc = y) := by
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = Fin.last n
    · left; rw [hj, P.zeta_last]
    · right
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      refine ⟨?_, j', rfl⟩
      have := P.zeta_nonneg j'.castSucc
      have h2 : P.zeta j'.castSucc ≠ 0 := SkewRibbonRecognition.zeta_castSucc_ne_zero P j'
      omega
  · rintro (h | ⟨-, j, hj⟩)
    · exact ⟨Fin.last n, by rw [P.zeta_last, h]⟩
    · exact ⟨j.castSucc, hj⟩

theorem betaXmem_iff (x : ℤ) :
    (∃ i : Fin (n + 1), P.xi i = x) ↔ x = P.xi 0 ∨ ∃ i : Fin n, P.xi i.succ = x := by
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => left; rfl
    | succ i => right; exact ⟨i, rfl⟩
  · rintro (h | ⟨i, hi⟩)
    · exact ⟨0, h.symm⟩
    · exact ⟨i.succ, hi⟩

theorem colSet_mem (k : ℕ) (hk : 0 < k) :
    k ∈ colSet (betaDiagramOf P) ↔ ∃ j : Fin n, P.zeta j.castSucc = k := by
  have hpos : ∀ j : Fin n, colPos (betaDiagramOf P) j = (P.zeta j.castSucc).toNat := by
    intro j
    simp only [colPos, betaDiagramOf]
    rw [Profile.zeta_last, sub_zero]
  unfold colSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, -, hj⟩
    refine ⟨j, ?_⟩
    rw [hpos] at hj
    have := P.zeta_nonneg j.castSucc
    omega
  · rintro ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hpos, hj]; simp

theorem colSet_rotate_mem (k : ℕ) (hk : 0 < k) :
    k ∈ colSet (betaDiagramOf P.rotate) ↔ ∃ i : Fin n, P.xi i.succ = P.xi 0 - k := by
  rw [colSet_mem P.rotate k hk]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j.rev, ?_⟩
    rw [Profile.zeta_rotate, Fin.rev_castSucc] at hj
    omega
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    rw [Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev]
    omega

end Generic

section Landing

variable {L : LandingData} {n : ℕ} (s : ℕ) (P : Profile n)

theorem colFlag_iff (y : ℤ) :
    (∃ j : Fin n, P.zeta j.castSucc = y) ↔
      (0 < y ∧ (coframeOf (hMix L s) (betaDiagramOf P)).coeff y.toNat ≠ 0) := by
  constructor
  · rintro ⟨j, hj⟩
    have h1 := P.zeta_nonneg j.castSucc
    have h2 : P.zeta j.castSucc ≠ 0 := SkewRibbonRecognition.zeta_castSucc_ne_zero P j
    have hy : 0 < y := by omega
    refine ⟨hy, ?_⟩
    rw [coeff_coframeOf_hMix_ne_zero_iff s (SkewRibbonRecognition.Endpoints.betaDiagramOf_connected P)
      (by omega), colSet_mem P _ (by omega)]
    exact ⟨j, by rw [hj]; omega⟩
  · rintro ⟨hy, hc⟩
    rw [coeff_coframeOf_hMix_ne_zero_iff s (SkewRibbonRecognition.Endpoints.betaDiagramOf_connected P)
      (by omega), colSet_mem P _ (by omega)] at hc
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, by rw [hj]; omega⟩

theorem rowFlag_iff (x : ℤ) :
    (∃ i : Fin n, P.xi i.succ = x) ↔
      (0 < x ∧ x < P.xi 0 ∧
        (leftCoframeOf (hMix L s) (betaDiagramOf P)).coeff (P.xi 0 - x).toNat ≠ 0) := by
  have hD := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected P
  have hDr := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected P.rotate
  constructor
  · rintro ⟨i, hi⟩
    have h1 := P.xi_pos i.succ
    have h2 : P.xi i.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
    refine ⟨by omega, by omega, ?_⟩
    rw [coeff_leftCoframeOf_hMix_ne_zero_iff s P hD hDr (by omega), colSet_rotate_mem P _ (by omega)]
    exact ⟨i, by omega⟩
  · rintro ⟨hx, hxM, hc⟩
    rw [coeff_leftCoframeOf_hMix_ne_zero_iff s P hD hDr (by omega),
      colSet_rotate_mem P _ (by omega)] at hc
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, by omega⟩

end Landing

section Outcomes

variable {L : LandingData} {n m : ℕ} (s : ℕ) (P : Profile n) (P' : Profile m)

theorem flags_eq_of_coframes_eq
    (hG : coframeOf (hMix L s) (betaDiagramOf P) = coframeOf (hMix L s) (betaDiagramOf P'))
    (hC : leftCoframeOf (hMix L s) (betaDiagramOf P) = leftCoframeOf (hMix L s) (betaDiagramOf P'))
    (hM : P.xi 0 = P'.xi 0) :
    (∀ y : ℤ, (∃ j, P.zeta j = y) ↔ ∃ j, P'.zeta j = y) ∧
      (∀ x : ℤ, (∃ i, P.xi i = x) ↔ ∃ i, P'.xi i = x) := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · rw [betaYmem_iff P y, betaYmem_iff P' y, colFlag_iff (L := L) s P y,
      colFlag_iff (L := L) s P' y, hG]
  · rw [betaXmem_iff P x, betaXmem_iff P' x, rowFlag_iff (L := L) s P x,
      rowFlag_iff (L := L) s P' x, hC, hM]

theorem flags_swap_of_coframes
    (hG : coframeOf (hMix L s) (betaDiagramOf P) = leftCoframeOf (hMix L s) (betaDiagramOf P'))
    (hC : leftCoframeOf (hMix L s) (betaDiagramOf P) = coframeOf (hMix L s) (betaDiagramOf P'))
    (hM : P.xi 0 = P'.xi 0) :
    (∀ x : ℤ, (∃ i, P'.xi i = x) ↔ ∃ j, P.zeta j = P.xi 0 - x) ∧
      (∀ y : ℤ, (∃ j, P'.zeta j = y) ↔ ∃ i, P.xi i = P.xi 0 - y) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [betaXmem_iff P' x, betaYmem_iff P (P.xi 0 - x)]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · left; omega
      · right
        have h1 := (rowFlag_iff (L := L) s P' x).mp ⟨i, hi⟩
        refine ⟨by omega, ?_⟩
        refine (colFlag_iff (L := L) s P (P.xi 0 - x)).mpr ⟨by omega, ?_⟩
        rw [hG, show (P.xi 0 - x).toNat = (P'.xi 0 - x).toNat by rw [hM]]
        exact h1.2.2
    · rintro (h | ⟨h0, j, hj⟩)
      · left; omega
      · right
        have h1 := (colFlag_iff (L := L) s P (P.xi 0 - x)).mp ⟨j, hj⟩
        have h2 : P.zeta j.castSucc ≤ P.xi j.succ := P.zeta_le_xi_succ j
        have h3 : P.xi j.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos j)
        have h4 := P'.xi_pos
        refine (rowFlag_iff (L := L) s P' x).mpr ⟨?_, ?_, ?_⟩
        · by_contra hx
          have := P.xi_pos j.succ
          omega
        · omega
        · rw [hG] at h1
          rw [show (P'.xi 0 - x).toNat = (P.xi 0 - x).toNat by rw [hM]]
          exact h1.2
  · rw [betaYmem_iff P' y, betaXmem_iff P (P.xi 0 - y)]
    constructor
    · rintro (h | ⟨h0, j, hj⟩)
      · left; omega
      · right
        have h1 := (colFlag_iff (L := L) s P' y).mp ⟨j, hj⟩
        have h2 : P'.zeta j.castSucc ≤ P'.xi j.succ := P'.zeta_le_xi_succ j
        have h3 : P'.xi j.succ < P'.xi 0 := P'.xi_strictAnti (Fin.succ_pos j)
        refine (rowFlag_iff (L := L) s P (P.xi 0 - y)).mpr ⟨by omega, by omega, ?_⟩
        rw [hC, show (P.xi 0 - (P.xi 0 - y)).toNat = y.toNat by omega]
        exact h1.2
    · rintro (h | ⟨i, hi⟩)
      · left; omega
      · right
        have h1 := (rowFlag_iff (L := L) s P (P.xi 0 - y)).mp ⟨i, hi⟩
        refine ⟨by omega, (colFlag_iff (L := L) s P' y).mpr ⟨by omega, ?_⟩⟩
        rw [← hC, show y.toNat = (P.xi 0 - (P.xi 0 - y)).toNat by omega]
        exact h1.2.2

/-- **`MatrixPowersOutcome` from the `p = 0` dichotomy of the coframes.**  Either the right and
left coframes of `V'` equal those of `V` (the outcome 1), or they are exchanged (the outcome 4). -/
theorem matrixPowersOutcome_of_coframes (L : LandingData) (s : ℕ)
    (h : (coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2) =
          coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2) ∧
        leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2) =
          leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2)) ∨
      (coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2) =
          leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2) ∧
        leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2) =
          coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2))) :
    SkewRibbonRecognition.MatrixPowersOutcome L := by
  classical
  have hM : (cellProfile L.V).2.xi 0 = (cellProfile L.V').2.xi 0 := by
    rw [← span_eq_xi_zero L.connV, ← span_eq_xi_zero L.connV', L.span_eq]
  rcases h with ⟨hG, hC⟩ | ⟨hG, hC⟩
  · left
    obtain ⟨hY, hX⟩ := flags_eq_of_coframes_eq s _ _ hG hC hM
    refine ⟨?_, ?_⟩
    · ext x
      rw [Endpoints.mem_betaX_iff, Endpoints.mem_betaX_iff]
      exact (hX x).symm
    · ext y
      rw [Endpoints.mem_betaY_iff, Endpoints.mem_betaY_iff]
      exact (hY y).symm
  · right; right; right
    obtain ⟨hX, hY⟩ := flags_swap_of_coframes s _ _ hG hC hM
    have hMM : (span L.V : ℤ) = (cellProfile L.V).2.xi 0 := span_eq_xi_zero L.connV
    refine ⟨?_, ?_⟩
    · ext x
      rw [Endpoints.mem_betaX_iff, Finset.mem_image]
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := (hX x).mp hx
        exact ⟨(cellProfile L.V).2.zeta j, Endpoints.mem_betaY_iff.mpr ⟨j, rfl⟩, by omega⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨j, hj⟩ := Endpoints.mem_betaY_iff.mp hy
        exact (hX _).mpr ⟨j, by omega⟩
    · ext y
      rw [Endpoints.mem_betaY_iff, Finset.mem_image]
      constructor
      · intro hy
        obtain ⟨i, hi⟩ := (hY y).mp hy
        exact ⟨(cellProfile L.V).2.xi i, Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩, by omega⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hx
        exact (hY _).mpr ⟨i, by omega⟩


theorem tprod_delta {K : Type*} [Field K] (M : ℕ) (C : Polynomial K)
    (hC : ∀ k, M ≤ k → C.coeff k = 0) :
    SkewRibbonRecognition.tprod M (fun k => if k = 0 then (1 : K) else 0) C = C := by
  ext j
  rw [SkewRibbonRecognition.coeff_tprod]
  by_cases hj : j < M
  · rw [if_pos hj, Finset.sum_eq_single (0, j)]
    · simp
    · intro y hy hne
      have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
      have : y.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by show y.2 = j; omega))
      simp [this]
    · intro h; exact absurd (by simp) h
  · rw [if_neg hj, hC j (by omega)]

/-- **The `p = 0` case of the crossed-assignment dichotomy.**  With the series `h = 1` the
truncated products are the coframes themselves, and the dichotomy is the equality or exchange of
the right and left coframes. -/
theorem matrixPowersOutcome_of_dichotomy_p0 (L : LandingData) (s : ℕ)
    (G C G' C' : Polynomial (CoordField (LandingCoords L)))
    (hGe : G = coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2))
    (hCe : C = leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2))
    (hGe' : G' = coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2))
    (hCe' : C' = leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2))
    (hC : ∀ k, L.M ≤ k → C.coeff k = 0) (hC' : ∀ k, L.M ≤ k → C'.coeff k = 0)
    (hd : (G = G' ∧ SkewRibbonRecognition.tprod L.M (fun k => if k = 0 then (1 : CoordField (LandingCoords L)) else 0) C =
          SkewRibbonRecognition.tprod L.M (fun k => if k = 0 then (1 : CoordField (LandingCoords L)) else 0) C') ∨
        (G = SkewRibbonRecognition.tprod L.M (fun k => if k = 0 then (1 : CoordField (LandingCoords L)) else 0) C' ∧
          SkewRibbonRecognition.tprod L.M (fun k => if k = 0 then (1 : CoordField (LandingCoords L)) else 0) C = G')) :
    SkewRibbonRecognition.MatrixPowersOutcome L := by
  rw [tprod_delta _ _ hC, tprod_delta _ _ hC'] at hd
  refine matrixPowersOutcome_of_coframes L s ?_
  subst hGe hCe hGe' hCe'
  exact hd

end Outcomes

end SkewRibbonRecognition.Comparison
