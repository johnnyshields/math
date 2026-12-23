/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedPairBandGradient
import SkewRestorationBash.Exit.LiveSiteGradient
import SkewRestorationBash.MixedFlagReturn

/-!
# Flag-list lemmas for the link of the first-row connection difference to the cap log-gradient

`mixed_caps_included`: the deleting cap and the keeping cap of a live head are included in the head
and its reflection.  `fin_mem_img`, `fin_sub_of_img`, `fin_rev_val`: flags on the seats against their
integer images.  `toBias_coherentDet_eq_of_flags`, `capLogGradient_eq_of_flags`: the determinant of
a board and the cap log-gradient depend only on the flag lists.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Flags

/-- The deleting and the keeping cap of a live head are included in the head and its reflection. -/
theorem mixed_caps_included {X Y L I R C U : Finset ℤ} {w t₀ s₀ : ℤ}
    (hdel : MixedCapDeletes X Y L I) (hkeep : MixedCapKeepsRows (mixedReflectFlags w Y)
      (mixedReflectFlags w X) R C)
    (hLt₀ : L = X.erase t₀) (hU : insert s₀ (X.erase t₀) = U)
    (hCc : (s₀ = w ∧ C = mixedReflectFlags w X) ∨
      (s₀ < w ∧ w ∈ X ∧ C = insert (w - s₀) ((mixedReflectFlags w X).erase 0))) :
    L ⊆ U ∧ (∀ z ∈ Y, z ≠ 0 → z ∈ I) ∧ R = mixedReflectFlags w Y ∧
      (∀ z ∈ mixedReflectFlags w U, z ≠ 0 → z ∈ C) := by
  refine ⟨?_, fun z hz hz0 => ?_, hkeep.rows_eq, fun z hz hz0 => ?_⟩
  · rw [hLt₀, ← hU]
    exact fun a ha => Finset.mem_insert_of_mem ha
  · rw [hdel.cols_eq]
    exact Finset.mem_erase.mpr ⟨hz0, hz⟩
  · rw [mem_mixedReflectFlags, ← hU] at hz
    rcases Finset.mem_insert.mp hz with h | h
    · rcases hCc with ⟨hs, _⟩ | ⟨_, _, hC⟩
      · exfalso
        apply hz0
        omega
      · rw [hC]
        exact Finset.mem_insert.mpr (Or.inl (by omega))
    · have hzX : z ∈ (mixedReflectFlags w X).erase 0 :=
        Finset.mem_erase.mpr ⟨hz0, mem_mixedReflectFlags.mpr (Finset.mem_of_mem_erase h)⟩
      rcases hCc with ⟨_, hC⟩ | ⟨_, _, hC⟩
      · rw [hC]; exact Finset.mem_of_mem_erase hzX
      · rw [hC]; exact Finset.mem_insert_of_mem hzX

variable {w : ℕ}

/-- Membership of a seat in a flag list against its image in the integers. -/
theorem fin_mem_img {S : Finset (Fin (w + 1))} {i : Fin (w + 1)} :
    (i.val : ℤ) ∈ S.image (fun i : Fin (w + 1) => (i.val : ℤ)) ↔ i ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, e⟩
    have : a = i := Fin.ext (by exact_mod_cast e)
    rwa [← this]
  · exact fun h => ⟨i, h, rfl⟩

theorem fin_sub_of_img {S T : Finset (Fin (w + 1))}
    (h : S.image (fun i : Fin (w + 1) => (i.val : ℤ)) ⊆ T.image (fun i : Fin (w + 1) => (i.val : ℤ))) :
    S ⊆ T := fun i hi => fin_mem_img.mp (h (fin_mem_img.mpr hi))

theorem fin_rev_val (i : Fin (w + 1)) : ((i.rev : Fin (w + 1)).val : ℤ) = (w : ℤ) - i.val := by
  rw [Fin.val_rev]
  have := i.isLt
  omega

/-- The boards of the same flags have the same coherent determinant. -/
theorem toBias_coherentDet_eq_of_flags (B B' : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hr : B.rows = B'.rows) (hc : B.cols = B'.cols) :
    B.toBias.coherentDet = B'.toBias.coherentDet := by
  cases B
  cases B'
  simp only at hr hc
  subst hr hc
  rfl

/-- The cap log-gradient depends on the two caps only through their flags. -/
theorem capLogGradient_eq_of_flags (Ca Cb : OrdinaryGapBoard (rawBeforePole w))
    (C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hr₁ : Ca.rows = C₁.rows) (hc₁ : Ca.cols = C₁.cols)
    (hr₂ : Cb.rows = C₂.rows) (hc₂ : Cb.cols = C₂.cols) (q : Fin (w + 1)) :
    capLogGradient Ca Cb q =
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
        C₁.toBias.coherentDet C₂.toBias.coherentDet q := by
  unfold capLogGradient
  rw [toBias_coherentDet_eq_of_flags _ C₁ hr₁ hc₁]
  rw [toBias_coherentDet_eq_of_flags
    (Cb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)) C₂ hr₂ hc₂]

end Flags

end SkewRestorationBash
