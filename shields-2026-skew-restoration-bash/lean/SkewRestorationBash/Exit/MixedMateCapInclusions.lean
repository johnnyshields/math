/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceFirstRow
import SkewRestorationBash.Exit.CellsD0Facts
import SkewRestorationBash.MixedFlagReturn
import SkewRestorationBash.Exit.StraightHeadBoardDet

/-!
# The two flag inclusions of a mate head and its cap, from the upper comparison

`subsec:two-mixed-tails-e51`: "the physical upper sector of the cap-to-head difference gives the two
literal inclusions" (`mixed_cap_inclusions_of_upper`).  For a mate read whose cap board \(C\) and
interior head board \(Z\) have normalized inverses, in the actual cap gauge \(G\), that agree on
and above the diagonal except in the first row, the difference of the raw inverses on and above the
diagonal is the rank-one tensor of the creation column with the first row of \(P_Z\).  The
hypothesis `hup` is the upper stationarity of the mate that the private-suffix strain delivers; the
cap has no output at column zero.  The conclusion is \(C.\mathrm{rows}\subseteq Z.\mathrm{rows}\) and
\(Z.\mathrm{cols}\setminus\{0\}\subseteq C.\mathrm{cols}\).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- **The raw upper difference of a cap and a head is the creation-column tensor.** -/
theorem raw_upper_difference_of_normalized {w : ℕ}
    (C Z : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (g : (PowerSeries CohField)ˣ)
    (hg : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single 0 1 : Fin (w + 1) → CohField) =
      creationColumn C.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (h0 : (0 : Fin (w + 1)) ∉ C.cols)
    (hup : ∀ i j : Fin (w + 1), i ≤ j → i ≠ 0 →
      normalizedInverse (capSeriesGauge w g) Z.physicalInverse i j =
        normalizedInverse (capSeriesGauge w g) C.physicalInverse i j) :
    ∀ i j : Fin (w + 1), i ≤ j →
      Z.physicalInverse i j - C.physicalInverse i j =
        creationColumn C.physicalInverse (physicalRawMatrix (w + 1))
            (fun k => if k = 0 then 1 else 0) i * Z.physicalInverse 0 j := by
  classical
  set G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := ((capSeriesGauge w g : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) with hGdef
  set Gi : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := ((↑((capSeriesGauge w g)⁻¹) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) with hGi
  have hGl : G.IsLowerTriangular := gauge_lower g
  have hGil : Gi.IsLowerTriangular := gauge_inv_lower g
  have hGGi : G * Gi = 1 := by
    rw [hGdef, hGi]; exact_mod_cast Units.mul_inv (capSeriesGauge w g)
  have hGiG : Gi * G = 1 := by
    rw [hGdef, hGi]; exact_mod_cast Units.inv_mul (capSeriesGauge w g)
  have hcre : creationColumn C.physicalInverse (physicalRawMatrix (w + 1))
      (fun k => if k = 0 then 1 else 0) = G *ᵥ (Pi.single 0 1) := by
    rw [hg]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [Pi.single_apply, hk]
  rw [show (fun k : Fin (w + 1) => if k = 0 then (1 : CohField) else 0) =
    (Pi.single 0 1 : Fin (w + 1) → CohField) from by funext k; by_cases hk : k = 0 <;> simp [Pi.single_apply, hk]] at hcre ⊢
  -- Δ and its first-row part
  set Δ := normalizedInverse (capSeriesGauge w g) Z.physicalInverse -
    normalizedInverse (capSeriesGauge w g) C.physicalInverse with hΔ
  have hconj : ∀ P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField, G * (Gi * P * G) * Gi = P := by
    intro P
    calc G * (Gi * P * G) * Gi = (G * Gi) * P * (G * Gi) := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hGGi]; simp
  have hD : Z.physicalInverse - C.physicalInverse = G * Δ * Gi := by
    rw [hΔ]
    unfold normalizedInverse
    change _ = G * (Gi * Z.physicalInverse * G - Gi * C.physicalInverse * G) * Gi
    rw [Matrix.mul_sub, Matrix.sub_mul, hconj, hconj]
  let Δ' : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    Δ - Matrix.vecMulVec (Pi.single 0 1) (Δ.row 0)
  have hΔ'low : ∀ k l : Fin (w + 1), k ≤ l → Δ' k l = 0 := by
    intro k l hkl
    simp only [Δ', Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.row_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · have := hup k l hkl hk
      simp [Pi.single_apply, hk, hΔ, Matrix.sub_apply, this]
  have hsplit : G * Δ * Gi = G * Matrix.vecMulVec (Pi.single 0 1) (Δ.row 0) * Gi + G * Δ' * Gi := by
    have e : Δ = Matrix.vecMulVec (Pi.single 0 1) (Δ.row 0) + Δ' := by simp only [Δ']; abel
    conv_lhs => rw [e]
    rw [Matrix.mul_add, Matrix.add_mul]
  have hE : ∀ i j : Fin (w + 1), i ≤ j → (G * Δ' * Gi) i j = 0 := by
    intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : i < k
    · rw [hGl hki, zero_mul, zero_mul]
    · by_cases hlj : l < j
      · rw [hGil hlj, mul_zero]
      · rw [hΔ'low k l (by omega), mul_zero, zero_mul]
  have hrank : G * Matrix.vecMulVec (Pi.single 0 1) (Δ.row 0) * Gi =
      Matrix.vecMulVec (G *ᵥ (Pi.single 0 1 : Fin (w + 1) → CohField)) (Δ.row 0 ᵥ* Gi) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  -- the first row of the difference
  have hGe0 : (G *ᵥ (Pi.single 0 1 : Fin (w + 1) → CohField)) 0 = 1 := by
    rw [hg]
    simp [creationColumn, Matrix.mulVec, dotProduct, C.output_absent h0]
  have hrow0 : ∀ j, (Δ.row 0 ᵥ* Gi) j = Z.physicalInverse 0 j := by
    intro j
    have h1 := congrFun (congrFun hD 0) j
    rw [hsplit, hrank, Matrix.add_apply, hE 0 j (Fin.zero_le _), add_zero, Matrix.vecMulVec_apply,
      hGe0, one_mul] at h1
    rw [← h1, Matrix.sub_apply, C.output_absent h0, sub_zero]
  intro i j hij
  have h1 := congrFun (congrFun hD i) j
  rw [hsplit, hrank, Matrix.add_apply, hE i j hij, add_zero, Matrix.vecMulVec_apply] at h1
  rw [Matrix.sub_apply] at h1
  rw [hcre, h1, hrow0 j]

/-- **The flag inclusions of a mate head and its cap.** -/
theorem mixed_mate_cap_inclusions {w : ℕ}
    (C Z : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (g : (PowerSeries CohField)ˣ)
    (hg : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single 0 1 : Fin (w + 1) → CohField) =
      creationColumn C.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (h0 : (0 : Fin (w + 1)) ∉ C.cols)
    (hup : ∀ i j : Fin (w + 1), i ≤ j → i ≠ 0 →
      normalizedInverse (capSeriesGauge w g) Z.physicalInverse i j =
        normalizedInverse (capSeriesGauge w g) C.physicalInverse i j) :
    MixedCapInclusions (Z.rows.image fun i => (i.val : ℤ)) (Z.cols.image fun i => (i.val : ℤ))
      (C.rows.image fun i => (i.val : ℤ)) (C.cols.image fun i => (i.val : ℤ)) := by
  classical
  have hlow : (physicalRawMatrix (w + 1)).IsLowerTriangular := physicalRawMatrix_lowerTriangular _
  obtain ⟨hr, hc⟩ := mixed_cap_inclusions_of_upper Z.rows Z.cols C.rows C.cols
    (physicalRawMatrix (w + 1)) hlow Z.inverse C.inverse Z.inverse_mul_raw C.raw_mul_inverse 0
    (raw_upper_difference_of_normalized C Z g hg h0 hup)
  have hinj : Function.Injective (fun i : Fin (w + 1) => (i.val : ℤ)) :=
    fun a b h => Fin.ext (by exact_mod_cast (show (a.val : ℤ) = b.val from h))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (hr hi)
  · intro x hx
    obtain ⟨hx0, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi0 : i ≠ 0 := fun h => hx0 (by simp [h])
    exact Finset.mem_image_of_mem _ (hc (Finset.mem_erase.mpr ⟨hi0, hi⟩))
  · intro hz
    obtain ⟨i, hi, hi0⟩ := Finset.mem_image.mp hz
    have : i = 0 := Fin.ext (by simpa using (show (i.val : ℤ) = 0 from hi0))
    exact h0 (this ▸ hi)
  · intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    exact Int.natCast_nonneg _
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
    exact Z.card_rows_eq_card_cols
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
    exact C.card_rows_eq_card_cols

/-- **The paired cut rank separates the two mate caps.**  Given the upper stationarity `hup` of both
readings of the mate (the output of the private-suffix strain), the head rank \(r\) of each reading
and the paired cap rank \(2r-1\), exactly one cap deletes column zero and one row and the other
keeps the rows (`mixed_cap_rank_split`).  The upper stationarity, the head ranks and the paired
cap rank are the inputs not derived here. -/
theorem mixed_mate_cap_rank_split {w r : ℕ}
    (C₁ Z₁ C₂ Z₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (g₁ g₂ : (PowerSeries CohField)ˣ)
    (hg₁ : (capSeriesGauge w g₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single 0 1 : Fin (w + 1) → CohField) =
      creationColumn C₁.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (hg₂ : (capSeriesGauge w g₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single 0 1 : Fin (w + 1) → CohField) =
      creationColumn C₂.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (h0₁ : (0 : Fin (w + 1)) ∉ C₁.cols) (h0₂ : (0 : Fin (w + 1)) ∉ C₂.cols)
    (hup₁ : ∀ i j : Fin (w + 1), i ≤ j → i ≠ 0 →
      normalizedInverse (capSeriesGauge w g₁) Z₁.physicalInverse i j =
        normalizedInverse (capSeriesGauge w g₁) C₁.physicalInverse i j)
    (hup₂ : ∀ i j : Fin (w + 1), i ≤ j → i ≠ 0 →
      normalizedInverse (capSeriesGauge w g₂) Z₂.physicalInverse i j =
        normalizedInverse (capSeriesGauge w g₂) C₂.physicalInverse i j)
    (hr₁ : Z₁.rows.card = r) (hr₂ : Z₂.rows.card = r)
    (htotal : (C₁.rows.card : ℤ) + C₂.rows.card = 2 * (r : ℤ) - 1) :
    let cast := fun (S : Finset (Fin (w + 1))) => S.image fun i => (i.val : ℤ)
    (C₁.rows.card + 1 = r ∧ C₂.rows.card = r ∧
        MixedCapDeletes (cast Z₁.rows) (cast Z₁.cols) (cast C₁.rows) (cast C₁.cols) ∧
        MixedCapKeepsRows (cast Z₂.rows) (cast Z₂.cols) (cast C₂.rows) (cast C₂.cols)) ∨
      (C₂.rows.card + 1 = r ∧ C₁.rows.card = r ∧
        MixedCapDeletes (cast Z₂.rows) (cast Z₂.cols) (cast C₂.rows) (cast C₂.cols) ∧
        MixedCapKeepsRows (cast Z₁.rows) (cast Z₁.cols) (cast C₁.rows) (cast C₁.cols)) := by
  intro cast
  have hinj : Function.Injective (fun i : Fin (w + 1) => (i.val : ℤ)) :=
    fun a b h => Fin.ext (by exact_mod_cast (show (a.val : ℤ) = b.val from h))
  have hc : ∀ S : Finset (Fin (w + 1)), (cast S).card = S.card :=
    fun S => Finset.card_image_of_injective _ hinj
  have h₁ := mixed_mate_cap_inclusions C₁ Z₁ g₁ hg₁ h0₁ hup₁
  have h₂ := mixed_mate_cap_inclusions C₂ Z₂ g₂ hg₂ h0₂ hup₂
  have := mixed_cap_rank_split h₁ h₂ (r := r) (by rw [hc, hr₁]) (by rw [hc, hr₂])
    (by rw [hc, hc]; exact htotal)
  rcases this with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨by rwa [hc] at a, by rwa [hc] at b, c, d⟩
  · exact Or.inr ⟨by rwa [hc] at a, by rwa [hc] at b, c, d⟩

end SkewRestorationBash
