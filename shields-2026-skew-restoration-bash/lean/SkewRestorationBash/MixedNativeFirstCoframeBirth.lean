/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedProductNative

/-!
# First pole of one intact coframe

`rs:coframe-birth` for a fixed connected prime \(\pi\) of positive span.  The complete creation
vector of the original Jacobi--Trudi solve, with true constant one, has coefficients whose
\(\pi\)-pole orders never exceed the number of placed \(\pi\)-components, and the first degree where
the pole order reaches \(j\) is exactly the \(j\)-th placed start, where the order is exactly \(j\).
The statement is read off the native receipt `selected_native_birth_receipt`; the starts are the
determinant-selected least columns `selectedNativeBirthStarts`, in increasing physical order, for an
arbitrary profile with arbitrary other components and units.

Sorry-free.
-/

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity.Coframe

attribute [local instance] Classical.propDecidable

variable {D : Diagram} {hD : IsConnectedSkew D}

private noncomputable def firstCoframeBeta {n : ℕ} (P : Profile n) :=
  profileBetaDiagram (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)

/-- The true creation coframe of a profile in its original physical alphabet. -/
noncomputable def nativeCreationCoframe {n : ℕ} (P : Profile n) : Polynomial actualField :=
  physicalCoframe (firstCoframeBeta P)

/-- **First pole of an intact coframe.**  At the \(j\)-th placed \(\pi\)-start, a positive degree,
the coefficient has exact \(\pi\)-pole order \(j\), and every earlier coefficient has pole order
below \(j\). -/
theorem selected_native_first_coframe_birth (c : SelectedCoordinate D hD) {n : ℕ} (P : Profile n)
    {j : ℕ} (hj0 : 1 ≤ j) (hj : j ≤ originalSelectedCount (hD := hD) P) :
    ∃ d : ℕ, (d : ℤ) = mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) j ∧
      (∀ e < d, coframePoleOrder (selectedCoframeValuation c)
        ((nativeCreationCoframe P).coeff e) < j) ∧
      coframePoleOrder (selectedCoframeValuation c) ((nativeCreationCoframe P).coeff d) = j := by
  have hstrict := selected_native_birth_starts_strict (hD := hD) P
  have hrec : MixedBirthCoframe c.regularResidue c.regularEmbedding (selectedBirthMonic c)
      MonomialOrder.lex (birthPhysicalAlphabet c.top)
      (coframePoleOrder (selectedCoframeValuation c)) (nativeCreationCoframe P)
      (selectedNativeBirthStarts (hD := hD) P) :=
    selected_native_birth_receipt c P
  have hlen := selected_native_birth_starts_length (hD := hD) P
  have hjl : j ≤ (selectedNativeBirthStarts (hD := hD) P).length := hlen ▸ hj
  have hpos : 0 < mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) j := by
    simpa [mixedBirthAt] using hstrict (Nat.lt_of_lt_of_le Nat.zero_lt_one hj0) hjl
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) j :=
    ⟨_, Int.toNat_of_nonneg hpos.le⟩
  refine ⟨d, hd, fun e he => ?_, (hrec.at_birth j hjl d hd.symm).1⟩
  by_contra! hge
  obtain ⟨hle, hcut⟩ := hrec.bounded e
  have hmono : mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) j ≤
      mixedBirthAt (selectedNativeBirthStarts (hD := hD) P)
        (coframePoleOrder (selectedCoframeValuation c)
          ((nativeCreationCoframe P).coeff e)) := by
    rcases lt_or_eq_of_le hge with h | h
    · exact (hstrict h hle).le
    · rw [h]
  omega

/-- **`rs:coframe-birth`.**  For a fixed connected prime of positive span and an arbitrary profile
(arbitrary intervening components and units), the true creation coframe has \(\pi\)-pole order
at most the number of placed \(\pi\)-components at every degree.  The first degree where the pole
order is at least \(j\) is exactly the \(j\)-th placed least column, in increasing physical order,
and its coefficient has exact order \(j\).  No higher order occurs, so there is no such degree
for \(j\) beyond the count. -/
theorem selected_native_coframe_birth_statement (c : SelectedCoordinate D hD) {n : ℕ}
    (P : Profile n) :
    (∀ d : ℕ, coframePoleOrder (selectedCoframeValuation c)
        ((nativeCreationCoframe P).coeff d) ≤ originalSelectedCount (hD := hD) P) ∧
      (∀ j, 1 ≤ j → j ≤ originalSelectedCount (hD := hD) P →
        ∃ d : ℕ, (d : ℤ) = mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) j ∧
          coframePoleOrder (selectedCoframeValuation c) ((nativeCreationCoframe P).coeff d) = j ∧
          ∀ e : ℕ, j ≤ coframePoleOrder (selectedCoframeValuation c)
            ((nativeCreationCoframe P).coeff e) → d ≤ e) := by
  refine ⟨fun d => ?_, fun j hj0 hj => ?_⟩
  · have h := (show MixedBirthCoframe c.regularResidue c.regularEmbedding (selectedBirthMonic c)
        MonomialOrder.lex (birthPhysicalAlphabet c.top)
        (coframePoleOrder (selectedCoframeValuation c)) (nativeCreationCoframe P)
        (selectedNativeBirthStarts (hD := hD) P) from
      selected_native_birth_receipt c P).bounded d
    exact h.1.trans_eq (selected_native_birth_starts_length (hD := hD) P)
  · obtain ⟨d, hd, hlt, heq⟩ := selected_native_first_coframe_birth c P hj0 hj
    refine ⟨d, hd, heq, fun e he => ?_⟩
    by_contra! hed
    exact absurd (hlt e hed) (not_lt.mpr he)

end SkewRestorationBash
