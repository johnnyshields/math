/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ConjProfile.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.ConjBeta
import SkewRestorationClock.Operators.Diagram

/-!
# The conjugate profile

For a profile `P` of span `m` with beta sets `A = {ζ_i}` (columns) and `B = {ξ_i}` (rows), the
conjugate profile `conjProfile P` has the beta lists `ξ' = [0, m] \ A`, `ζ' = [0, m] \ B` (sorted
decreasingly).  `ξ'_0 = m`, so the span is unchanged.

* `profile_zeta_ge_iff`, `profile_xi_ge_iff`: `t ≤ ζ_j ↔ j < cntGe A t` (and for `ξ`, `B`);
* `profile_overlap_count`: `cntGe A t + 1 ≤ cntGe B t` for `1 ≤ t ≤ m`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset SkewGluing

variable {n : ℕ} (P : Profile n)

/-- The span of the diagram as a natural number. -/
def pSpan : ℕ := (P.xi 0).toNat

/-- The column beta set. -/
def aSet : Finset ℕ := univ.image fun i => (P.zeta i).toNat

/-- The row beta set. -/
def bSet : Finset ℕ := univ.image fun i => (P.xi i).toNat

theorem zeta_toNat_inj : Function.Injective fun i => (P.zeta i).toNat := fun i j h => by
  have := P.zeta_nonneg i; have := P.zeta_nonneg j
  exact P.zeta_strictAnti.injective (by simp only at h; omega)

theorem xi_toNat_inj : Function.Injective fun i => (P.xi i).toNat := fun i j h => by
  have := P.xi_pos i; have := P.xi_pos j
  exact P.xi_strictAnti.injective (by simp only at h; omega)

theorem aSet_card : (aSet P).card = n + 1 := by
  unfold aSet; rw [Finset.card_image_of_injective _ (zeta_toNat_inj P)]; simp

theorem bSet_card : (bSet P).card = n + 1 := by
  unfold bSet; rw [Finset.card_image_of_injective _ (xi_toNat_inj P)]; simp

theorem xi_le_span (i : Fin (n + 1)) : (P.xi i).toNat ≤ pSpan P := by
  have := P.xi_strictAnti.antitone (Fin.zero_le i)
  have := P.xi_pos i
  unfold pSpan; omega

theorem zeta_lt_span (i : Fin (n + 1)) : (P.zeta i).toNat < pSpan P := by
  have h1 := P.xi_sub_zeta i
  have h2 := P.r_pos i
  have h3 := P.xi_strictAnti.antitone (Fin.zero_le i)
  have := P.zeta_nonneg i
  have := P.xi_pos i
  unfold pSpan; omega

theorem aSet_sub : aSet P ⊆ range (pSpan P + 1) := fun x hx => by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  exact mem_range.mpr (by have := zeta_lt_span P i; omega)

theorem bSet_sub : bSet P ⊆ range (pSpan P + 1) := fun x hx => by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  exact mem_range.mpr (by have := xi_le_span P i; omega)

theorem zero_mem_aSet : 0 ∈ aSet P := Finset.mem_image.mpr
  ⟨Fin.last n, mem_univ _, by simp [P.zeta_last]⟩

theorem zero_notMem_bSet : 0 ∉ bSet P := fun h => by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
  have := P.xi_pos i; omega

theorem span_mem_bSet : pSpan P ∈ bSet P := Finset.mem_image.mpr ⟨0, mem_univ _, rfl⟩

theorem span_notMem_aSet : pSpan P ∉ aSet P := fun h => by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
  have := zeta_lt_span P i; omega

theorem profile_zeta_ge_iff (t : ℕ) (j : Fin (n + 1)) :
    t ≤ (P.zeta j).toNat ↔ j.val < cntGe (aSet P) t := by
  have hf : (fun i : Fin (n + 1) => (P.zeta i).toNat) = decEnum (aSet P) (aSet_card P) := by
    have := Finset.orderEmbOfFin_unique (s := aSet P) (aSet_card P)
      (f := fun i : Fin (n + 1) => (P.zeta i.rev).toNat)
      (fun i => Finset.mem_image.mpr ⟨_, mem_univ _, rfl⟩)
      (fun i j hij => by
        have := P.zeta_strictAnti (Fin.rev_lt_rev.mpr hij)
        have := P.zeta_nonneg i.rev; have := P.zeta_nonneg j.rev
        simp only; omega)
    funext i
    simp only [decEnum]
    rw [← this]
    simp
  rw [← le_decEnum_iff (aSet P) (aSet_card P) t j, ← hf]

theorem profile_xi_ge_iff (t : ℕ) (j : Fin (n + 1)) :
    t ≤ (P.xi j).toNat ↔ j.val < cntGe (bSet P) t := by
  have hf : (fun i : Fin (n + 1) => (P.xi i).toNat) = decEnum (bSet P) (bSet_card P) := by
    have := Finset.orderEmbOfFin_unique (s := bSet P) (bSet_card P)
      (f := fun i : Fin (n + 1) => (P.xi i.rev).toNat)
      (fun i => Finset.mem_image.mpr ⟨_, mem_univ _, rfl⟩)
      (fun i j hij => by
        have := P.xi_strictAnti (Fin.rev_lt_rev.mpr hij)
        have := P.xi_pos i.rev; have := P.xi_pos j.rev
        simp only; omega)
    funext i
    simp only [decEnum]
    rw [← this]
    simp
  rw [← le_decEnum_iff (bSet P) (bSet_card P) t j, ← hf]

theorem profile_overlap_count {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ pSpan P) :
    cntGe (aSet P) t + 1 ≤ cntGe (bSet P) t := by
  set k := cntGe (aSet P) t with hk
  have hkn : k ≤ n + 1 := by
    have := Finset.card_le_card (Finset.filter_subset (fun x => t ≤ x) (aSet P))
    rw [aSet_card] at this; exact this
  by_cases h0 : k = 0
  · have : t ≤ (P.xi 0).toNat := by unfold pSpan at htm; exact htm
    have := (profile_xi_ge_iff P t 0).mp this
    simp at this; omega
  · have hk1 : k - 1 < n + 1 := by omega
    have hz : t ≤ (P.zeta ⟨k - 1, hk1⟩).toNat :=
      (profile_zeta_ge_iff P t _).mpr (by simp only; omega)
    have hlt : k - 1 < n := by
      by_contra hn
      have : (⟨k - 1, hk1⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
      rw [this, P.zeta_last] at hz
      simp at hz; omega
    have hle := P.zeta_le_xi_succ ⟨k - 1, hlt⟩
    have hnn := P.zeta_nonneg ⟨k - 1, hk1⟩
    have hh : ((⟨k - 1, hlt⟩ : Fin n).castSucc : Fin (n + 1)) = ⟨k - 1, hk1⟩ := rfl
    rw [hh] at hle
    have hx : t ≤ (P.xi (⟨k - 1, hlt⟩ : Fin n).succ).toNat := by omega
    have := (profile_xi_ge_iff P t _).mp hx
    simp only [Fin.val_succ] at this; omega


theorem n_succ_le_span : n + 1 ≤ pSpan P := by
  have h : aSet P ⊆ range (pSpan P) := fun x hx => by
    have := mem_range.mp (aSet_sub P hx)
    have : x ≠ pSpan P := fun h => span_notMem_aSet P (h ▸ hx)
    exact mem_range.mpr (by omega)
  have := Finset.card_le_card h
  rwa [aSet_card, card_range] at this

/-- The number of rows minus one of the conjugate diagram. -/
def conjN : ℕ := pSpan P - n - 1

theorem compl_a_card : (range (pSpan P + 1) \ aSet P).card = conjN P + 1 := by
  rw [Finset.card_sdiff_of_subset (aSet_sub P), card_range, aSet_card]
  have := n_succ_le_span P
  unfold conjN; omega

theorem compl_b_card : (range (pSpan P + 1) \ bSet P).card = conjN P + 1 := by
  rw [Finset.card_sdiff_of_subset (bSet_sub P), card_range, bSet_card]
  have := n_succ_le_span P
  unfold conjN; omega

/-- **The conjugate beta pair of a profile.** -/
noncomputable def conjBeta : Profile.BetaPair (conjN P) :=
  conjBetaPair (aSet_sub P) (bSet_sub P) (zero_mem_aSet P) (zero_notMem_bSet P)
    (span_mem_bSet P) (span_notMem_aSet P)
    (fun _ h1 htm => profile_overlap_count P h1 htm) (compl_a_card P) (compl_b_card P)

/-- **The conjugate profile.** -/
noncomputable def conjProfile : Profile (conjN P) := Profile.ofBetaPair (conjBeta P)

theorem conjProfile_xi (j : Fin (conjN P + 1)) :
    (conjProfile P).xi j = (decEnum (range (pSpan P + 1) \ aSet P) (compl_a_card P) j : ℤ) :=
  congrFun (congrArg Profile.BetaPair.xi (Profile.equivBetaPair.right_inv (conjBeta P))) j

theorem conjProfile_zeta (j : Fin (conjN P + 1)) :
    (conjProfile P).zeta j = (decEnum (range (pSpan P + 1) \ bSet P) (compl_b_card P) j : ℤ) :=
  congrFun (congrArg Profile.BetaPair.zeta (Profile.equivBetaPair.right_inv (conjBeta P))) j


theorem aSet_conjProfile : aSet (conjProfile P) = range (pSpan P + 1) \ bSet P := by
  ext x
  simp only [aSet, Finset.mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [conjProfile_zeta]
    simpa using decEnum_mem _ (compl_b_card P) i
  · intro hx
    obtain ⟨j, hj⟩ := exists_decEnum _ (compl_b_card P) hx
    exact ⟨j, by rw [conjProfile_zeta, hj]; simp⟩

theorem bSet_conjProfile : bSet (conjProfile P) = range (pSpan P + 1) \ aSet P := by
  ext x
  simp only [bSet, Finset.mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [conjProfile_xi]
    simpa using decEnum_mem _ (compl_a_card P) i
  · intro hx
    obtain ⟨j, hj⟩ := exists_decEnum _ (compl_a_card P) hx
    exact ⟨j, by rw [conjProfile_xi, hj]; simp⟩

theorem pSpan_conjProfile : pSpan (conjProfile P) = pSpan P := by
  have hm : pSpan P ∈ range (pSpan P + 1) \ aSet P := by
    simp [span_notMem_aSet P]
  obtain ⟨j, hj⟩ := exists_decEnum _ (compl_a_card P) hm
  have h0 := (decEnum_strictAnti _ (compl_a_card P)).antitone (Fin.zero_le j)
  have hle : ∀ x ∈ range (pSpan P + 1) \ aSet P, x ≤ pSpan P := fun x hx => by
    have := mem_range.mp (mem_sdiff.mp hx).1; omega
  have := hle _ (decEnum_mem _ (compl_a_card P) 0)
  have hgoal : pSpan (conjProfile P) = decEnum _ (compl_a_card P) 0 := by
    show ((conjProfile P).xi 0).toNat = _
    rw [conjProfile_xi]; simp
  omega

end SkewRestorationClock.Operators
