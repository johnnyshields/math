/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedNativeFirstCoframeBirth

/-!
# First pole of the intact product of two directed coframes

`rs:product-birth` for a fixed connected prime \(\pi\) of positive span.  For the true creation
coframes of two directed proper boards, with placed \(\pi\)-starts \(\alpha^-\) and \(\alpha^+\)
(the determinant-selected least columns, with \(\alpha_0=0\)), put
\(T_k=\min_{j+\ell=k}(\alpha^-_j+\alpha^+_\ell)\) over the pairs inside the actual counts.  The
first coefficient of the complete product of pole order at least \(k\) sits at degree \(T_k\), and
its order there is exactly \(k\).  The threshold \(T_k\) exists exactly when \(k\) is at most the
total count.  The boards are arbitrary profiles, in particular the two readings of one connected
parent.

Sorry-free.
-/

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity.Coframe

attribute [local instance] Classical.propDecidable

variable {D : Diagram} {hD : IsConnectedSkew D}

/-- The threshold \(T_k\) exists as soon as a split \(j+\ell=k\) lies inside the counts. -/
theorem mixedBirthMinimum_exists {xs ys : List ℤ} (hx : MixedBirthStartsStrict xs)
    (hy : MixedBirthStartsStrict ys) {k : ℕ} (hk : k ≤ xs.length + ys.length) :
    ∃ T : ℕ, MixedBirthMinimum xs ys k T := by
  classical
  let S := ((Finset.Iic xs.length) ×ˢ (Finset.Iic ys.length)).filter (fun z => z.1 + z.2 = k)
  let deg (z : ℕ × ℕ) := mixedBirthAt xs z.1 + mixedBirthAt ys z.2
  have hS : (min k xs.length, k - min k xs.length) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    refine ⟨⟨min_le_right _ _, ?_⟩, ?_⟩
    · have := min_le_left k xs.length
      have h2 : k - min k xs.length ≤ ys.length := by
        rcases le_total k xs.length with h | h
        · rw [min_eq_left h]; omega
        · rw [min_eq_right h]; omega
      exact h2
    · have := min_le_left k xs.length
      omega
  let m := (S.image deg).min' ⟨_, Finset.mem_image_of_mem _ hS⟩
  have hm : m ∈ S.image deg := Finset.min'_mem _ _
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hm
  have hz' : z.1 ≤ xs.length ∧ z.2 ≤ ys.length ∧ z.1 + z.2 = k := by
    simpa only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, and_assoc] using hz
  have hnonneg (zs : List ℤ) (hs : MixedBirthStartsStrict zs) {a : ℕ} (ha : a ≤ zs.length) :
      0 ≤ mixedBirthAt zs a := by
    by_cases h : a = 0
    · simp [h, mixedBirthAt]
    · exact (hs (Nat.pos_of_ne_zero h) ha).le
  have hd₁ := hnonneg xs hx hz'.1
  have hd₂ := hnonneg ys hy hz'.2.1
  have hm0 : 0 ≤ m := by rw [← he]; dsimp [deg]; omega
  refine ⟨m.toNat, ⟨?_, ?_⟩⟩
  · exact ⟨z.1, z.2, hz'.1, hz'.2.1, hz'.2.2, by
      rw [Int.toNat_of_nonneg hm0, ← he]⟩
  · intro a b ha hb hab
    have hmb : (a, b) ∈ S := by simp [S, ha, hb, hab]
    rw [Int.toNat_of_nonneg hm0]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmb)

/-- **`rs:product-birth`.**  For two directed profiles with placed \(\pi\)-starts \(\alpha^-\) and
\(\alpha^+\), every \(k\) up to the total count has a threshold \(T_k=\min_{j+\ell=k}
(\alpha^-_j+\alpha^+_\ell)\), and wherever \(T\) is that threshold the product of the two true
creation coframes has exact \(\pi\)-pole order \(k\) at degree \(T\), and no degree below \(T\)
has order \(k\) or more.  Both readings of one connected parent are the case of a profile and its
reflection. -/
theorem selected_native_product_birth_statement (c : SelectedCoordinate D hD) {n m : ℕ}
    (P : Profile n) (Q : Profile m) :
    (∀ k : ℕ, k ≤ (selectedNativeBirthStarts (hD := hD) P).length +
        (selectedNativeBirthStarts (hD := hD) Q).length →
      ∃ T : ℕ, MixedBirthMinimum (selectedNativeBirthStarts (hD := hD) P)
        (selectedNativeBirthStarts (hD := hD) Q) k T) ∧
    (∀ k T : ℕ, MixedBirthMinimum (selectedNativeBirthStarts (hD := hD) P)
        (selectedNativeBirthStarts (hD := hD) Q) k T →
      coframePoleOrder (selectedCoframeValuation c)
        ((nativeCreationCoframe P * nativeCreationCoframe Q).coeff T) = k ∧
      ∀ d : ℕ, k ≤ coframePoleOrder (selectedCoframeValuation c)
        ((nativeCreationCoframe P * nativeCreationCoframe Q).coeff d) → T ≤ d) := by
  refine ⟨fun k hk => mixedBirthMinimum_exists (selected_native_birth_starts_strict P)
    (selected_native_birth_starts_strict Q) hk, fun k T hT => ?_⟩
  obtain ⟨hlt, heq⟩ := selected_native_first_product_order c P Q hT
  have hlt' : ∀ d < T, coframePoleOrder (selectedCoframeValuation c)
      ((nativeCreationCoframe P * nativeCreationCoframe Q).coeff d) ≤ k - 1 := hlt
  have heq' : coframePoleOrder (selectedCoframeValuation c)
      ((nativeCreationCoframe P * nativeCreationCoframe Q).coeff T) = k := heq
  refine ⟨heq', fun d hd => ?_⟩
  by_contra! hdT
  have hk : 1 ≤ k := by
    by_contra! hk0
    obtain ⟨i, j, -, -, hij, hsum⟩ := hT.attained
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi hj
    simp [mixedBirthAt] at hsum
    omega
  have := hlt' d hdT
  omega

end SkewRestorationBash
