/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairProfile.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairAssembly
import SkewRestorationClock.Compensation.Comp2HeadTwoSided
import SkewRestorationClock.Compensation.Comp2SumProfiles
import SkewRestorationClock.Ribbon.BoardTurn

/-!
# `lem:native-pair`: the paired sum of `K` for a mate and a source profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "The paired sum of the two-sided matrices on the free pair agrees with
the corresponding native sum", and `lem:paired`: "Ordinary equality gives common \(G,W\) through the
terminal degree, and common \(P^++P^-\), \(\mathcal K^++\mathcal K^-\)."

* `properPairing_mono`, `properPairing_weak`: the order data `he`, `hweak` of
  `HeadBoard.ofWindow` for the proper padded inverse of any profile.
* `BoardPair`, `properBoardPair`: a board with its flags, pairing and order data; the proper
  padded inverse of a profile is one.
* `proj_block_two_sided`: the head block of the projection of a board and of its turn, as the
  two-sided matrix of the window block times the raw matrix.
* `K_sum_of_boards`: if the paired projection sums of two boards agree and their `G` agree through
  degree `w`, the sums of the matrices `-K` of the two readings agree.
* `K_sum_of_profiles`: the instance for a source profile and a mate profile of equal span and
  Schur function.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing

section Pairing

theorem selectEquiv_apply_val {ι n : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq n]
    (u v : ι → n) (hu : Function.Injective u) (hv : Function.Injective v) (i : ι) :
    ((selectEquiv u v hu hv ⟨v i, by simp⟩ : Finset.univ.image u) : n) = u i := by
  let fC : ι ≃ (Finset.univ.image v) :=
    Equiv.ofBijective (fun i : ι => (⟨v i, by simp⟩ : Finset.univ.image v))
      ⟨fun a b h => hv (congrArg Subtype.val h), fun ⟨c, hc⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨i, rfl⟩⟩
  have : (⟨v i, by simp⟩ : Finset.univ.image v) = fC i := rfl
  rw [this]
  simp [selectEquiv, fC]
  rfl

theorem properPairing_apply {n : ℕ} (P : Profile n) (i : Fin n) (h : Prof.properCol P i ∈
    Finset.univ.image (Prof.properCol P)) :
    ((Prof.properPairing P ⟨Prof.properCol P i, h⟩ : Finset.univ.image (Prof.properRow P)) :
      Fin (Prof.span P + 1)) = Prof.properRow P i :=
  selectEquiv_apply_val (Prof.properRow P) (Prof.properCol P) (Prof.properRow_injective P)
    (Prof.properCol_injective P) i

theorem properCol_val {n : ℕ} (P : Profile n) (i : Fin n) :
    ((Prof.properCol P i : Fin (Prof.span P + 1)) : ℕ) = (P.zeta i.castSucc).toNat := rfl

theorem properRow_val {n : ℕ} (P : Profile n) (i : Fin n) :
    ((Prof.properRow P i : Fin (Prof.span P + 1)) : ℕ) = (P.xi i.succ).toNat := rfl

/-- **The pairing of the proper padded inverse is order preserving** (`he` of
`HeadBoard.ofWindow`): the column `ζ_i` is paired with the row `ξ_{i+1}`, and both lists
decrease. -/
theorem properPairing_mono {n : ℕ} (P : Profile n)
    (c d : Finset.univ.image (Prof.properCol P))
    (h : ((c : Fin (Prof.span P + 1)) : ℕ) < (d : Fin (Prof.span P + 1))) :
    (((Prof.properPairing P c : Finset.univ.image (Prof.properRow P)) :
        Fin (Prof.span P + 1)) : ℕ) <
      ((Prof.properPairing P d : Finset.univ.image (Prof.properRow P)) :
        Fin (Prof.span P + 1)) := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨d, hd⟩ := d
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd
  simp only at h ⊢
  rw [properPairing_apply P i hc, properPairing_apply P j hd]
  rw [properCol_val, properCol_val] at h
  rw [properRow_val, properRow_val]
  have hzi := P.zeta_nonneg i.castSucc
  have hzj := P.zeta_nonneg j.castSucc
  have hxi := P.xi_pos i.succ
  have hxj := P.xi_pos j.succ
  have hji : j < i := by
    by_contra hij
    push Not at hij
    have := P.zeta_strictAnti.antitone (Fin.castSucc_le_castSucc_iff.mpr hij)
    omega
  have := P.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hji)
  omega

/-- **The pairing of the proper padded inverse is weakly increasing** (`hweak`): `ζ_i ≤ ξ_{i+1}`. -/
theorem properPairing_weak {n : ℕ} (P : Profile n) (c : Finset.univ.image (Prof.properCol P)) :
    ((c : Fin (Prof.span P + 1)) : ℕ) ≤
      ((Prof.properPairing P c : Finset.univ.image (Prof.properRow P)) :
        Fin (Prof.span P + 1)) := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
  simp only
  rw [properPairing_apply P i hc, properCol_val, properRow_val]
  have := P.zeta_le_xi_succ i
  have hz := P.zeta_nonneg i.castSucc
  omega

end Pairing

section Boards

/-- **A board with its flags, pairing and order data.** -/
structure BoardPair (m : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField) where
  C : Finset (Fin (m + 1))
  I : Finset (Fin (m + 1))
  e : C ≃ I
  hL : IsPaddedInverse (mulMat m jtSeries) L C I
  h0 : (0 : Fin (m + 1)) ∉ C
  hlast : Fin.last m ∉ I
  he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
    ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)
  hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)

/-- **The proper padded inverse of a profile is a board with order data.** -/
noncomputable def properBoardPair {n : ℕ} (P : Profile n) :
    BoardPair (Prof.span P) (Prof.properPaddedInverse P) where
  C := Finset.univ.image (Prof.properCol P)
  I := Finset.univ.image (Prof.properRow P)
  e := Prof.properPairing P
  hL := Prof.isPaddedInverse_properPaddedInverse P
  h0 := Prof.properPadded_zero_notMem P
  hlast := Prof.properPadded_last_notMem P
  he := fun c d h => properPairing_mono P c d h
  hweak := fun c => properPairing_weak P c

/-- **The head blocks of a board and of its turn are two-sided matrices times the raw matrix.** -/
theorem proj_block_two_sided {m w a : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField} (B : BoardPair m L)
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (hc1' : IsCut (antiT L) a) (hc2' : IsCut (antiT L) (a + (w + 1))) :
    blk (projOp m L jtSeries) a a (w + 1) =
        twoSided w (unitU m L jtSeries) (blk L a a (w + 1)) * mulMat w jtSeries ∧
      blk (projOp m (antiT L) jtSeries) a a (w + 1) =
        twoSided w (unitU m (antiT L) jtSeries) (blk (antiT L) a a (w + 1)) *
          mulMat w jtSeries := by
  refine ⟨projHead_eq_twoSided_mul B.he B.hweak B.hL B.h0 hw hc1 hc2, ?_⟩
  obtain ⟨hL', h0', -⟩ := board_antiT B.hL B.h0 B.hlast
  exact projHead_eq_twoSided_mul (turnPair_mono B.e B.he) (turnPair_weak B.e B.hweak) hL' h0'
    hw hc1' hc2'

theorem unitU_const_antiT {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    (B : BoardPair m L) : PowerSeries.constantCoeff (unitU m (antiT L) jtSeries) = 1 := by
  obtain ⟨hL', h0', -⟩ := board_antiT B.hL B.h0 B.hlast
  exact unitU_const hL' h0'

/-- **The sums of `-K` of the two readings agree when the projection sums and the `G` agree.** -/
theorem K_sum_of_boards {mF mH w a : ℕ}
    {LF : Matrix (Fin (mF + 1)) (Fin (mF + 1)) PhysicalCoframeField}
    {LH : Matrix (Fin (mH + 1)) (Fin (mH + 1)) PhysicalCoframeField}
    (BF : BoardPair mF LF) (BH : BoardPair mH LH)
    (hwF : a + (w + 1) ≤ mF + 1) (hwH : a + (w + 1) ≤ mH + 1)
    (cF1 : IsCut LF a) (cF2 : IsCut LF (a + (w + 1)))
    (cF1' : IsCut (antiT LF) a) (cF2' : IsCut (antiT LF) (a + (w + 1)))
    (cH1 : IsCut LH a) (cH2 : IsCut LH (a + (w + 1)))
    (cH1' : IsCut (antiT LH) a) (cH2' : IsCut (antiT LH) (a + (w + 1)))
    (hsum : blk (projOp mF LF jtSeries) a a (w + 1) +
        blk (projOp mF (antiT LF) jtSeries) a a (w + 1) =
      blk (projOp mH LH jtSeries) a a (w + 1) +
        blk (projOp mH (antiT LH) jtSeries) a a (w + 1))
    (hG : ∀ n ≤ w, PowerSeries.coeff n (unitU mH (antiT LH) jtSeries * unitU mH LH jtSeries) =
      PowerSeries.coeff n (unitU mF (antiT LF) jtSeries * unitU mF LF jtSeries)) :
    -(twoSided w (unitU mH LH jtSeries) (blk LH a a (w + 1)) *
        (mulMat w (unitU mH LH jtSeries)⁻¹ * mulMat w (unitU mH (antiT LH) jtSeries)⁻¹)) +
      -(twoSided w (unitU mH (antiT LH) jtSeries) (blk (antiT LH) a a (w + 1)) *
        (mulMat w (unitU mH (antiT LH) jtSeries)⁻¹ * mulMat w (unitU mH LH jtSeries)⁻¹)) =
    -(twoSided w (unitU mF LF jtSeries) (blk LF a a (w + 1)) *
        (mulMat w (unitU mF LF jtSeries)⁻¹ * mulMat w (unitU mF (antiT LF) jtSeries)⁻¹)) +
      -(twoSided w (unitU mF (antiT LF) jtSeries) (blk (antiT LF) a a (w + 1)) *
        (mulMat w (unitU mF (antiT LF) jtSeries)⁻¹ * mulMat w (unitU mF LF jtSeries)⁻¹)) := by
  obtain ⟨pF1, pF2⟩ := proj_block_two_sided BF hwF cF1 cF2 cF1' cF2'
  obtain ⟨pH1, pH2⟩ := proj_block_two_sided BH hwH cH1 cH2 cH1' cH2'
  rw [pF1, pF2, pH1, pH2] at hsum
  have hT := twoSided_sum_eq_of_proj_sum_eq hsum
  have hUF : PowerSeries.constantCoeff (unitU mF LF jtSeries) ≠ 0 := by
    rw [unitU_const BF.hL BF.h0]; exact one_ne_zero
  have hUF' : PowerSeries.constantCoeff (unitU mF (antiT LF) jtSeries) ≠ 0 := by
    rw [unitU_const_antiT BF]; exact one_ne_zero
  have hUH : PowerSeries.constantCoeff (unitU mH LH jtSeries) ≠ 0 := by
    rw [unitU_const BH.hL BH.h0]; exact one_ne_zero
  have hUH' : PowerSeries.constantCoeff (unitU mH (antiT LH) jtSeries) ≠ 0 := by
    rw [unitU_const_antiT BH]; exact one_ne_zero
  have hM := gauge_pair_matrix_eq hUH hUH' hUF hUF' hG
  have hcomm : ∀ A B : PhysicalCoframeField⟦X⟧,
      mulMat w A⁻¹ * mulMat w B⁻¹ = mulMat w B⁻¹ * mulMat w A⁻¹ := fun A B => by
    rw [← mulMat_mul, ← mulMat_mul, mul_comm]
  rw [hcomm (unitU mH (antiT LH) jtSeries) (unitU mH LH jtSeries),
    hcomm (unitU mF (antiT LF) jtSeries) (unitU mF LF jtSeries), ← hM]
  exact K_sum_eq hT.symm

end Boards

section Profiles

theorem blk_projOp_properCast {n' : ℕ} (P : Profile n') (n : ℕ) (h : Prof.span P = n) (a ℓ : ℕ) :
    blk (projOp n (h ▸ Prof.properPaddedInverse P) jtSeries) a a ℓ =
      blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a ℓ := by
  subst h; rfl

theorem blk_projOp_antiT_properCast {n' : ℕ} (P : Profile n') (n : ℕ) (h : Prof.span P = n)
    (a ℓ : ℕ) :
    blk (projOp n (antiT (h ▸ Prof.properPaddedInverse P)) jtSeries) a a ℓ =
      blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) a a ℓ := by
  subst h; rfl

/-- **The sums of `-K` of the two readings of a source and of a Schur-equal mate agree.**  The
boards are the proper padded inverses of the two profiles; the window `[a, a + w]` is cut in both
readings of both. -/
theorem K_sum_of_profiles {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    {a w : ℕ} (hwF : a + (w + 1) ≤ Prof.span PF + 1)
    (cF1 : IsCut (Prof.properPaddedInverse PF) a)
    (cF2 : IsCut (Prof.properPaddedInverse PF) (a + (w + 1)))
    (cF1' : IsCut (antiT (Prof.properPaddedInverse PF)) a)
    (cF2' : IsCut (antiT (Prof.properPaddedInverse PF)) (a + (w + 1)))
    (cH1 : IsCut (Prof.properPaddedInverse PH) a)
    (cH2 : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cH1' : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cH2' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1))) :
    let LF := Prof.properPaddedInverse PF;
    let LH := Prof.properPaddedInverse PH;
    -(twoSided w (unitU (Prof.span PH) LH jtSeries) (blk LH a a (w + 1)) *
        (mulMat w (unitU (Prof.span PH) LH jtSeries)⁻¹ *
          mulMat w (unitU (Prof.span PH) (antiT LH) jtSeries)⁻¹)) +
      -(twoSided w (unitU (Prof.span PH) (antiT LH) jtSeries) (blk (antiT LH) a a (w + 1)) *
        (mulMat w (unitU (Prof.span PH) (antiT LH) jtSeries)⁻¹ *
          mulMat w (unitU (Prof.span PH) LH jtSeries)⁻¹)) =
    -(twoSided w (unitU (Prof.span PF) LF jtSeries) (blk LF a a (w + 1)) *
        (mulMat w (unitU (Prof.span PF) LF jtSeries)⁻¹ *
          mulMat w (unitU (Prof.span PF) (antiT LF) jtSeries)⁻¹)) +
      -(twoSided w (unitU (Prof.span PF) (antiT LF) jtSeries) (blk (antiT LF) a a (w + 1)) *
        (mulMat w (unitU (Prof.span PF) (antiT LF) jtSeries)⁻¹ *
          mulMat w (unitU (Prof.span PF) LF jtSeries)⁻¹)) := by
  intro LF LH
  have hwH : a + (w + 1) ≤ Prof.span PH + 1 := by rw [hm]; exact hwF
  have hsum := hsum_of_profiles' PF PH hm hS hw0 a (w + 1)
  rw [blk_projOp_properCast PH _ hm, blk_projOp_antiT_properCast PH _ hm] at hsum
  exact K_sum_of_boards (properBoardPair PF) (properBoardPair PH) hwF hwH cF1 cF2 cF1' cF2'
    cH1 cH2 cH1' cH2' hsum fun j hj =>
      common_G_of_schur_eq PF PH hm hS hw0 j (by omega)

end Profiles

end SkewRestorationClock.Compensation
