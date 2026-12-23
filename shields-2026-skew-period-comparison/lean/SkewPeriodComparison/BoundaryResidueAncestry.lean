/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.MixedEndpointBoundary
import SkewPeriodComparison.BoundaryResidueCuts
import SkewCornerDescent.Matrix.OriginalWindowSelectedRanks
import SkewCornerDescent.Matrix.InteriorBlockDeterminants
import SkewCornerDescent.Matrix.NormalResidue
import SkewCornerDescent.Matrix.PrimeOrder
import SkewCornerDescent.Matrix.ResidueProtectedTop
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Boundary residues for endpoint ancestry

The regular high cofactors keep the whole middle product. At an exposed endpoint the
signed minor factors at the first row of the obstructing corner block; rotation
carries this identity to the other endpoint without changing the cofactor sign.
-/

noncomputable section

namespace SkewPeriodComparison.BoundaryResidueAncestry

open Finset MvPolynomial CornerGluing SkewCornerDescent.Matrix
open MixedEndpointBoundary

/-- The actual signed Jacobi--Trudi cofactor. -/
def signedMinor {n : ℕ} (P : Profile n) (i j : Fin (n + 1)) : Lambda :=
  (-1 : Lambda) ^ (i.val + j.val) * minor P i j

private theorem finRev_sign {R : Type*} [CommRing R] {n : ℕ} (i j : Fin (n + 1)) :
    (-1 : R) ^ (j.rev.val + i.rev.val) = (-1 : R) ^ (i.val + j.val) := by
  have he : (j.rev.val + i.rev.val) + (i.val + j.val) = 2 * n := by
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.val_rev]
    omega
  have h₁ : (-1 : R) ^ (j.rev.val + i.rev.val) * (-1 : R) ^ (i.val + j.val) = 1 := by
    rw [← pow_add, he, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : R) ^ (j.rev.val + i.rev.val) = (-1 : R) ^ (j.rev.val + i.rev.val) * 1 :=
      (mul_one _).symm
    _ = (-1 : R) ^ (j.rev.val + i.rev.val) *
        ((-1 : R) ^ (i.val + j.val) * (-1 : R) ^ (i.val + j.val)) := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    _ = (-1 : R) ^ (i.val + j.val) := by rw [← mul_assoc, h₁, one_mul]

/-- Reversal of both beta lists and transpose preserve the signed minor. -/
theorem signedMinor_rotate {n : ℕ} (P : Profile n) (i j : Fin (n + 1)) :
    signedMinor P.rotate j.rev i.rev = signedMinor P i j := by
  unfold signedMinor
  rw [finRev_sign]
  congr 1
  unfold minor betaDet
  have h : (Matrix.of fun a b : Fin n =>
        CornerGluing.hh ((P.rotate.xi ∘ j.rev.succAbove) a -
          (P.rotate.zeta ∘ i.rev.succAbove) b)) =
      ((Matrix.of fun a b : Fin n => CornerGluing.hh ((P.xi ∘ i.succAbove) a -
        (P.zeta ∘ j.succAbove) b)).transpose).submatrix Fin.revPerm Fin.revPerm := by
    apply Matrix.ext
    intro a b
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Fin.revPerm_apply, Function.comp_apply, Fin.succAbove_rev_left, Fin.rev_rev,
      Profile.xi_rotate, Profile.zeta_rotate]
    apply congrArg CornerGluing.hh
    ring
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-- The right endpoint cofactor is the left endpoint cofactor of the rotated diagram. -/
theorem right_signedMinor_eq_rotated_left {n : ℕ} (P : Profile n) (i : Fin (n + 1)) :
    signedMinor P.rotate 0 i.rev = signedMinor P i (Fin.last n) := by
  simpa only [Fin.rev_last] using signedMinor_rotate P i (Fin.last n)

/-- For a positive collar width the two exceptional entries are disjoint. -/
theorem boundaryHall_eq_left_add_right {n : ℕ} (P : Profile n) {m : ℕ} (hm : 0 < m) :
    boundaryHall P m =
      (∑ j : Fin (n + 1), if P.zeta j = (m : ℤ) then signedMinor P 0 j else 0) +
      ∑ i : Fin (n + 1), if P.xi i = P.xi 0 - m then signedMinor P i (Fin.last n) else 0 := by
  classical
  have hsplit (i j : Fin (n + 1)) :
      (if IsBoundaryEntry P m i j then signedMinor P i j else 0) =
        (if i = 0 ∧ P.zeta j = (m : ℤ) then signedMinor P i j else 0) +
        (if j = Fin.last n ∧ P.xi i = P.xi 0 - m then signedMinor P i j else 0) := by
    by_cases hL : i = 0 ∧ P.zeta j = (m : ℤ)
    · have hR : ¬ (j = Fin.last n ∧ P.xi i = P.xi 0 - m) := by
        rintro ⟨hj, _⟩
        have hz := hL.2
        rw [hj, P.zeta_last] at hz
        omega
      have hB : IsBoundaryEntry P m i j := Or.inl hL
      rw [ite_eq_left hB, ite_eq_left hL, ite_eq_right hR, add_zero]
    · by_cases hR : j = Fin.last n ∧ P.xi i = P.xi 0 - m
      · have hB : IsBoundaryEntry P m i j := Or.inr hR
        rw [ite_eq_left hB, ite_eq_right hL, ite_eq_left hR, zero_add]
      · simp [IsBoundaryEntry, hL, hR]
  change (∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
    if IsBoundaryEntry P m i j then signedMinor P i j else 0) = _
  simp_rw [hsplit, sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro j _
    by_cases h : P.zeta j = (m : ℤ)
    · simp only [h, and_true, ite_true, sum_ite_eq', mem_univ]
    · simp [h]
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases h : P.xi i = P.xi 0 - m
    · simp only [h, and_true, ite_true, sum_ite_eq', mem_univ]
    · simp [h]

section PoleArithmetic

private theorem factor_exact_order {π f : Lambda} (hπ : Prime π) (hf : f ≠ 0) :
    ∃ g : Lambda, f = π ^ primeOrder π f * g ∧ ¬ π ∣ g := by
  have hfin := (FiniteMultiplicity.of_prime_left hπ hf).emultiplicity_eq_multiplicity
  have he : emultiplicity π f = (primeOrder π f : ℕ∞) := by
    rw [primeOrder, hfin, ENat.toNat_natCast]
  obtain ⟨g, hg⟩ := pow_dvd_of_le_emultiplicity (le_of_eq he.symm)
  refine ⟨g, hg, ?_⟩
  rintro ⟨u, hu⟩
  have hd : π ^ (primeOrder π f + 1) ∣ f := by
    refine ⟨u, ?_⟩
    calc
      f = π ^ primeOrder π f * g := hg
      _ = π ^ (primeOrder π f + 1) * u := by rw [hu, pow_succ, mul_assoc]
  have h := (pow_dvd_iff_le_emultiplicity.mp hd)
  rw [he, Nat.cast_le] at h
  omega

/-- Divisibility by the actual middle product puts the nonexceptional part at most
at the order of the collar. This statement never assigns a finite order to zero. -/
theorem middle_pole_bound {π M E Cₙ N : Lambda} (hπ : Prime π)
    (hM : M ≠ 0) (hE : E ≠ 0) (hME : Cₙ = M * E) (hN : M ∣ N) :
    π ^ (primeOrder π Cₙ - primeOrder π E) ∣ N := by
  obtain ⟨g, hg, -⟩ := factor_exact_order hπ hM
  rw [hME, primeOrder_mul hπ hM hE, Nat.add_sub_cancel]
  exact (show π ^ primeOrder π M ∣ M from ⟨g, hg⟩).trans hN

/-- If each numerator is divisible by the common order minus `e+1`, a long identity
with relatively prime top factor cannot have a pole larger than `e+1`. -/
theorem order_le_of_cleared_long_identity {π K Γ A g : Lambda} (hπ : Prime π)
    (hK : K ≠ 0) (hΓ : Γ ≠ 0) (hg : ¬ π ∣ g) {e : ℕ}
    (hA : π ^ (primeOrder π K - e) ∣ A)
    (hLong : Γ * A = g * K) :
    primeOrder π Γ ≤ e := by
  have hg0 : g ≠ 0 := fun h => hg (h ▸ dvd_zero π)
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, mul_zero] at hLong
    exact mul_ne_zero hg0 hK hLong.symm
  have ho := congrArg (primeOrder π) hLong
  rw [primeOrder_mul hπ hΓ hA0, primeOrder_mul hπ hg0 hK,
    primeOrder_eq_zero_of_not_dvd hg, zero_add] at ho
  obtain ⟨B, hB⟩ := hA
  have hB0 : B ≠ 0 := fun h => hA0 (by rw [hB, h, mul_zero])
  have he := congrArg (primeOrder π) hB
  rw [primeOrder_mul hπ (pow_ne_zero _ hπ.ne_zero) hB0, primeOrder_pow hπ,
    primeOrder_self hπ, mul_one] at he
  omega

end PoleArithmetic

section ResidueSigns

private abbrev corner {n : ℕ} (P : Profile n) : Lambda :=
  cellSchur (diagramInterior P.cells) P.isSkew_cells.interior

private theorem corner_mem_below {n : ℕ} (P : Profile n) :
    corner P ∈ supported ℚ {j : ℕ+ | j < P.topVar} := by
  change cellSchur (diagramInterior P.cells) P.isSkew_cells.interior ∈ _
  rw [← map_integralCellSchur]
  apply mem_supported.mpr
  intro j hj
  exact mem_supported.mp P.integralInterior_mem_below (vars_map _ _ hj)

set_option maxHeartbeats 700000 in
-- The dependent corner uses both the original and the selected profile.
/-- Dividing a connected Schur function by its surviving corner gives the protected
generator with the actual row sign, and a fraction strictly below that generator. -/
theorem corner_ratio_affine {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {n : ℕ} (P : Profile n) (hJ : c.top < P.topVar)
    (hK : c.residueMap (corner P) ≠ 0) :
    ∃ r ∈ residueLowerField c.top P.topVar,
      c.residueMap P.schur / c.residueMap (corner P) =
        residueGenerator c.top ⟨P.topVar, ne_of_gt hJ⟩ * (-1) ^ n + r := by
  obtain ⟨R, hR, he⟩ := P.schur_corner_integralRemainder
  let B : Lambda := map (Int.castRingHom ℚ) R
  have hB : B ∈ supported ℚ {j : ℕ+ | j < P.topVar} := by
    apply mem_supported.mpr
    intro j hj
    exact mem_supported.mp hR (vars_map _ _ hj)
  let F := residueLowerField c.top P.topVar
  refine ⟨c.residueMap B / c.residueMap (corner P),
    F.div_mem (c.residue_supported_below P.topVar hJ hB)
      (c.residue_supported_below P.topVar hJ (corner_mem_below P)), ?_⟩
  change P.schur = (-1 : Lambda) ^ n * X P.topVar * corner P + B at he
  have hmul : c.residueMap (((-1 : Lambda) ^ n * X P.topVar) * corner P) =
      ((-1 : OtherField c.top) ^ n * residueGenerator c.top
        ⟨P.topVar, ne_of_gt hJ⟩) * c.residueMap (corner P) := by
    rw [map_mul, map_mul, map_pow, map_neg, map_one, c.residueMap_other P.topVar (ne_of_gt hJ)]
    rfl
  rw [he, map_add, add_div, hmul, mul_div_cancel_right₀ _ hK]
  rw [mul_comm ((-1 : OtherField c.top) ^ n)]

/-- For a block between rows `a+1` and `j+1`, the cofactor sign and the suffix
top sign combine to the sign determined by the block row count (and the fixed
unsigned-corner convention). -/
theorem exceptional_top_sign {R : Type*} [CommRing R] {n a j : ℕ}
    (haj : a ≤ j) (hjn : j < n) :
    (-1 : R) ^ j * (-1) ^ (n - a - 1) = (-1) ^ (n + (j - a + 1)) := by
  have he : n + (j - a + 1) = (j + (n - a - 1)) + 2 := by omega
  calc
    _ = (-1 : R) ^ (j + (n - a - 1)) := (pow_add _ _ _).symm
    _ = (-1 : R) ^ (j + (n - a - 1)) * (-1) ^ 2 := by rw [neg_one_sq, mul_one]
    _ = _ := by rw [← pow_add, ← he]

/-- Equal signed top coefficients add, rather than cancel, in the two-ended case. -/
theorem same_signed_ends_not_lower {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (J : ℕ+) (hJ : c.top < J)
    {a r₁ r₂ : OtherField c.top} (ha : a ∈ residueLowerField c.top J) (ha0 : a ≠ 0)
    (h₁ : r₁ ∈ residueLowerField c.top J) (h₂ : r₂ ∈ residueLowerField c.top J) :
    (residueGenerator c.top ⟨J, ne_of_gt hJ⟩ * a + r₁) +
      (residueGenerator c.top ⟨J, ne_of_gt hJ⟩ * a + r₂) ∉
      residueLowerField c.top J := by
  have h2a : a + a ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero ha0
  have he : (residueGenerator c.top ⟨J, ne_of_gt hJ⟩ * a + r₁) +
      (residueGenerator c.top ⟨J, ne_of_gt hJ⟩ * a + r₂) =
      residueGenerator c.top ⟨J, ne_of_gt hJ⟩ * (a + a) + (r₁ + r₂) := by ring
  rw [he]
  exact c.residue_protected_affine_not_lower J hJ (a + a) (r₁ + r₂)
    ((residueLowerField c.top J).add_mem ha ha) h2a
    ((residueLowerField c.top J).add_mem h₁ h₂)

end ResidueSigns

section ResidueOfLongIdentity

/-- After clearing matching exact prime powers, the leading residue equation is
the original long identity with all three surviving units retained. -/
theorem residue_of_cleared_long_identity {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {K Γ A g K₀ Γ₀ A₀ : Lambda} {d e : ℕ} (he : e ≤ d)
    (hK : K = cellSchur D hD.1 ^ d * K₀)
    (hΓ : Γ = cellSchur D hD.1 ^ e * Γ₀)
    (hA : A = cellSchur D hD.1 ^ (d - e) * A₀)
    (hLong : Γ * A = g * K)
    (hK₀ : c.residueMap K₀ ≠ 0) (hΓ₀ : c.residueMap Γ₀ ≠ 0) :
    c.residueMap A₀ / c.residueMap K₀ = c.residueMap g / c.residueMap Γ₀ := by
  let π := cellSchur D hD.1
  have hπ : π ≠ 0 := cellSchur_ne_zero _ _
  have h' : Γ₀ * A₀ = g * K₀ := by
    apply mul_left_cancel₀ (pow_ne_zero d hπ)
    calc
      π ^ d * (Γ₀ * A₀) =
          (π ^ e * Γ₀) * (π ^ (d - e) * A₀) := by
        have hd : π ^ d = π ^ e * π ^ (d - e) := by rw [← pow_add, Nat.add_sub_of_le he]
        rw [hd]
        ring
      _ = g * K := hΓ.symm ▸ hA.symm ▸ hLong
      _ = π ^ d * (g * K₀) := by rw [hK]; ring
  apply (div_eq_div_iff hK₀ hΓ₀).mpr
  have h := congrArg c.residueMap h'
  simpa only [map_mul, mul_comm] using h

end ResidueOfLongIdentity

section ExceptionalGeometry

open MixedEndpointAncestry (cofactorCells cofactor_agrees_on_band)

private theorem component_of_agreement {D E A : Diagram} (hA : A ∈ edgeComponents D)
    (he : ∀ x, (x ∈ A ∨ ∃ y ∈ A, CellAdj y x) → (x ∈ E ↔ x ∈ D)) :
    A ∈ edgeComponents E := by
  classical
  have hAc := isEdgeConnected_component hA
  obtain ⟨a, ha⟩ := hAc.1
  have hs : A ⊆ E := fun x hx => (he x (Or.inl hx)).mpr (component_subset hA hx)
  have hstep {x y : ℤ × ℤ} (hx : x ∈ A) (hy : y ∈ E) (hxy : CellAdj x y) : y ∈ A := by
    have hd := (he y (Or.inr ⟨x, hx, hxy⟩)).mp hy
    rw [component_eq_of_mem hA hx, mem_filter]
    exact ⟨hd, Relation.ReflTransGen.single ⟨component_subset hA hx, hd, hxy⟩⟩
  refine mem_edgeComponents.mpr ⟨a, hs ha, ?_⟩
  ext x
  rw [mem_filter]
  constructor
  · intro hx
    exact ⟨hs hx, DiagReach.mono hs (hAc.2 a ha x hx)⟩
  · rintro ⟨-, hr⟩
    induction hr with
    | refl => exact ha
    | tail _ hlast ih => exact hstep ih hlast.2.1 hlast.2.2

/-- The left exceptional cofactor retains any middle component whose cells all lie
strictly above its cut. No buffer at the opposite end of the middle is needed. -/
theorem left_retains_component {n m : ℕ} (P : Profile n) (j : Fin (n + 1))
    (hm : 0 < m) (hj : P.zeta j = (m : ℤ)) {A : Diagram}
    (hA : A ∈ edgeComponents (diagramInterior P.cells))
    (hmid : ∀ x ∈ A, (m : ℤ) < content x ∧ content x < P.xi 0 - m) :
    A ∈ edgeComponents (cofactorCells P 0 j) := by
  apply component_of_agreement hA
  intro x hx
  apply cofactor_agrees_on_band P 0 j
  · change P.zeta j ≤ content x
    rw [hj]
    rcases hx with hx | ⟨y, hy, hadj⟩
    · exact ((hmid x hx).1).le
    · have hh := (hmid y hy).1
      rw [cellAdj_iff] at hadj
      unfold content at *
      rcases hadj with ⟨h, e | e⟩ | ⟨h, e | e⟩ <;> omega
  · change content x < P.xi 0
    rcases hx with hx | ⟨y, hy, hadj⟩
    · have hh := (hmid x hx).2
      omega
    · have hh := (hmid y hy).2
      rw [cellAdj_iff] at hadj
      unfold content at *
      rcases hadj with ⟨h, e | e⟩ | ⟨h, e | e⟩ <;> omega

private theorem interior_translate_rotate (T : Diagram) (v : ℤ × ℤ) :
    diagramInterior (translate v (rotate T)) =
      translate (v - (1, 1)) (rotate (diagramInterior T)) := by
  ext x
  simp only [diagramInterior, mem_filter, mem_translate, mem_rotate]
  change (-(x - v) ∈ T ∧ -(x + (1, 1) - v) ∈ T) ↔
    (-(x - (v - (1, 1))) ∈ T ∧ -(x - (v - (1, 1))) + (1, 1) ∈ T)
  have h₁ : -(x - (v - (1, 1))) = -(x + (1, 1) - v) := by abel
  have h₂ : -(x - (v - (1, 1))) + (1, 1) = -(x - v) := by abel
  rw [h₂, h₁, and_comm]

private def reflectedComponent {n : ℕ} (P : Profile n) (A : Diagram) : Diagram :=
  translate ((n : ℤ) - 1, P.xi 0 + (n : ℤ) - 2) (rotate A)

private theorem components_rotate {n : ℕ} (P : Profile n) :
    edgeComponents (diagramInterior P.rotate.cells) =
      (edgeComponents (diagramInterior P.cells)).image (reflectedComponent P) := by
  let v : ℤ × ℤ := (n, P.xi 0 + (n : ℤ) - 1)
  have hcells : P.rotate.cells = translate v (rotate P.cells) :=
    GluingCore.Profile.cells_rotate P.toGluing
  rw [hcells, interior_translate_rotate, edgeComponents_translate]
  have hrot : edgeComponents (rotate (diagramInterior P.cells)) =
      (edgeComponents (diagramInterior P.cells)).image rotate :=
    GluingCore.edgeComponents_rotate _
  rw [hrot, image_image]
  congr 1
  funext A
  unfold reflectedComponent Function.comp
  congr 1
  change ((n : ℤ) - 1, P.xi 0 + (n : ℤ) - 1 - 1) =
    ((n : ℤ) - 1, P.xi 0 + (n : ℤ) - 2)
  congr 1
  ring

private theorem reflectedComponent_injective {n : ℕ} (P : Profile n) :
    Function.Injective (reflectedComponent P) := by
  intro A B h
  apply GluingCore.rotate_injective
  exact Finset.image_injective (add_left_injective _) h

private theorem reflectedComponent_contents {n : ℕ} (P : Profile n) (A : Diagram)
    {z : ℤ} :
    z ∈ contents (reflectedComponent P A) ↔ P.xi 0 - 1 - z ∈ contents A := by
  rw [reflectedComponent, mem_contents_translate, mem_contents_rotate]
  change -(z - ((P.xi 0 + (n : ℤ) - 2) - ((n : ℤ) - 1))) ∈ contents A ↔ _
  rw [show -(z - (P.xi 0 + (n : ℤ) - 2 - ((n : ℤ) - 1))) = P.xi 0 - 1 - z by ring]

private theorem rotate_top {n : ℕ} (P : Profile n) : P.rotate.xi 0 = P.xi 0 := by
  rw [P.xi_rotate, Fin.rev_zero, P.zeta_last, sub_zero]

/-- The reflected component is in the middle exactly when the original is.
The content reflection has offset `N-1`, not `N`. -/
theorem reflected_middle_iff {n m : ℕ} (P : Profile n) (A : Diagram) :
    (∀ x ∈ reflectedComponent P A, (m : ℤ) ≤ content x ∧
      content x < P.rotate.xi 0 - m) ↔
      ∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m := by
  rw [rotate_top]
  have he (B : Diagram) : (∀ x ∈ B, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m) ↔
      ∀ t ∈ contents B, (m : ℤ) ≤ t ∧ t < P.xi 0 - m := by
    constructor
    · intro h t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      exact h x hx
    · exact fun h x hx => h (content x) (content_mem_contents hx)
  rw [he, he]
  constructor
  · intro h t ht
    have h' := h (P.xi 0 - 1 - t) ((reflectedComponent_contents P A).mpr (by
      rwa [show P.xi 0 - 1 - (P.xi 0 - 1 - t) = t by ring]))
    omega
  · intro h t ht
    have h' := h (P.xi 0 - 1 - t) ((reflectedComponent_contents P A).mp ht)
    omega

/-- Rotation preserves the actual product of collar component polynomials. -/
theorem collarProduct_rotate {n : ℕ} (P : Profile n) (m : ℕ) :
    collarProduct P.rotate m = collarProduct P m := by
  classical
  let C := edgeComponents (diagramInterior P.cells)
  let p (P : Profile n) (A : Diagram) := ∃ x ∈ A, content x < (m : ℤ) ∨
    P.xi 0 - m ≤ content x
  have hp (A : Diagram) : p P.rotate (reflectedComponent P A) ↔ p P A := by
    have hnot (Q : Profile n) (B : Diagram) :
        p Q B ↔ ¬ (∀ x ∈ B, (m : ℤ) ≤ content x ∧ content x < Q.xi 0 - m) := by
      constructor
      · rintro ⟨x, hx, hl | hr⟩ he
        · exact (not_lt_of_ge (he x hx).1) hl
        · exact (not_le_of_gt (he x hx).2) hr
      · intro he
        by_contra hh
        apply he
        intro x hx
        exact ⟨le_of_not_gt (fun h => hh ⟨x, hx, Or.inl h⟩),
          lt_of_not_ge (fun h => hh ⟨x, hx, Or.inr h⟩)⟩
    rw [hnot, hnot, reflected_middle_iff]
  have hfilter : ((C.image (reflectedComponent P)).filter (p P.rotate)) =
      (C.filter (p P)).image (reflectedComponent P) := by
    ext Z
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, h⟩
      exact ⟨A, ⟨hA, (hp A).mp h⟩, rfl⟩
    · rintro ⟨A, ⟨hA, h⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, (hp A).mpr h⟩
  change (∏ A ∈ (edgeComponents (diagramInterior P.rotate.cells)).filter (p P.rotate),
      SkewGluing.cellSchur A) = ∏ A ∈ C.filter (p P), SkewGluing.cellSchur A
  rw [components_rotate, hfilter, prod_image (fun _ _ _ _ h =>
    reflectedComponent_injective P h)]
  apply prod_congr rfl
  intro A _
  change SkewGluing.cellSchur (SkewGluing.translate _ (SkewGluing.rotate A)) = _
  rw [SkewGluing.cellSchur_translate, SkewGluing.cellSchur_rotate]


private abbrev oldComponents {n : ℕ} (P : Profile n) :=
  edgeComponents (diagramInterior P.cells)

private def middleSet {n : ℕ} (P : Profile n) (m : ℕ) : Finset Diagram := by
  classical
  exact (oldComponents P).filter
    (fun A => ∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m)

private theorem old_component_prime {n : ℕ} (P : Profile n) {A : Diagram}
    (hA : A ∈ oldComponents P) : Prime (SkewGluing.cellSchur A) :=
  (SkewRibbonPeriod.irreducible_cellSchur_connected
    (isConnectedSkew_component P.isSkew_cells.interior hA)).prime

private theorem component_product {D : Diagram} (hD : IsSkew D) :
    SkewGluing.cellSchur D = ∏ A ∈ edgeComponents D, SkewGluing.cellSchur A := by
  rw [SkewGluing.cellSchur_eq_prod hD]
  refine prod_congr rfl fun A hA => ?_
  exact (SkewGluing.cellSchur_of_isConnectedSkew (isConnectedSkew_component hD hA)).symm

private theorem corner_eq_middle_mul_collar {n : ℕ} (P : Profile n) (m : ℕ) :
    corner P = middleProduct P m * collarProduct P m := by
  classical
  have hI : corner P = SkewGluing.cellSchur (diagramInterior P.cells) :=
    (SkewRibbonPeriod.skewCellSchur_eq_corner P.isSkew_cells.interior).symm
  rw [hI, component_product P.isSkew_cells.interior]
  unfold middleProduct collarProduct
  rw [← prod_filter_mul_prod_filter_not (oldComponents P)
    (fun A => ∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m)
    SkewGluing.cellSchur]
  congr 1
  apply prod_congr _ fun _ _ => rfl
  ext A
  simp only [mem_filter]
  constructor
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    by_contra! hn
    exact h hn
  · rintro ⟨hA, x, hx, h | h⟩
    · exact ⟨hA, fun he => (not_lt.mpr (he x hx).1) h⟩
    · exact ⟨hA, fun he => (not_le.mpr (he x hx).2) h⟩

private theorem middleProduct_ne_zero {n : ℕ} (P : Profile n) (m : ℕ) :
    middleProduct P m ≠ 0 := by
  classical
  unfold middleProduct
  exact prod_ne_zero_iff.mpr fun A hA => (old_component_prime P (mem_filter.mp hA).1).ne_zero

private theorem collarProduct_ne_zero {n : ℕ} (P : Profile n) (m : ℕ) :
    collarProduct P m ≠ 0 := by
  classical
  unfold collarProduct
  exact prod_ne_zero_iff.mpr fun A hA => (old_component_prime P (mem_filter.mp hA).1).ne_zero

private theorem corner_rotate {n : ℕ} (P : Profile n) : corner P.rotate = corner P := by
  have h := signedMinor_rotate P (0 : Fin (n + 1)) (Fin.last n)
  rw [Fin.rev_last, Fin.rev_zero] at h
  have hr (Q : Profile n) : signedMinor Q 0 (Fin.last n) = (-1 : Lambda) ^ n * corner Q := by
    unfold signedMinor
    simp only [Fin.val_zero, Fin.val_last, zero_add, minor, Fin.succAbove_zero, Fin.succAbove_last]
    have hQ : betaDet (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc) = corner Q :=
      Q.minorDet_eq_interiorSchur
    rw [hQ]
  rw [hr, hr] at h
  exact mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) h

private theorem left_minor_dominance {n : ℕ} (P : Profile n) (j : Fin (n + 1))
    (k : Fin n) : P.zeta (j.succAbove k) ≤ P.xi k.succ := by
  by_cases hk : k.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ hk]
    exact P.zeta_le_xi_succ k
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hk)]
    have hp := P.xi_sub_zeta k.succ
    have hr := P.r_pos k.succ
    omega

private theorem left_component_product_dvd {n : ℕ} (P : Profile n) (j : Fin (n + 1))
    (I : Finset Diagram) (hI : I ⊆ edgeComponents (cofactorCells P 0 j)) :
    (∏ A ∈ I, SkewGluing.cellSchur A) ∣ signedMinor P 0 j := by
  classical
  apply dvd_mul_of_dvd_right
  cases n with
  | zero =>
    have he : cofactorCells P 0 j = ∅ := by simp [cofactorCells]
    have hzero : I = ∅ := by
      apply subset_empty.mp
      exact hI.trans (by rw [he]; simp [edgeComponents])
    rw [hzero, prod_empty]
    exact one_dvd _
  | succ n =>
    let ξ := P.xi ∘ (0 : Fin (n + 2)).succAbove
    let ζ := P.zeta ∘ j.succAbove
    have hξ := P.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove 0)
    have hζ := P.zeta_strictAnti.comp_strictMono (Fin.strictMono_succAbove j)
    have hn (k : Fin (n + 1)) : 0 ≤ ζ k := P.zeta_nonneg _
    have he : cofactorCells P 0 j = betaCells ξ ζ := rfl
    have hs : IsSkew (cofactorCells P 0 j) := by
      rw [he, betaCells_eq_skewDiagram hξ hζ hn]
      exact isSkew_skewDiagram _ _
    have hd : ∀ k, ζ k ≤ ξ k := by
      intro k
      change P.zeta (j.succAbove k) ≤ P.xi ((0 : Fin (n + 2)).succAbove k)
      rw [Fin.succAbove_zero]
      exact left_minor_dominance P j k
    have h := betaDet_eq_cellSchur hξ hζ hn hd
    have h' : betaDet ξ ζ = cellSchur (cofactorCells P 0 j) hs :=
      h.trans (cellSchur_congr he.symm _ _)
    change _ ∣ betaDet ξ ζ
    rw [h', ← SkewRibbonPeriod.skewCellSchur_eq_corner hs, component_product hs]
    exact prod_dvd_prod_of_subset _ _ _ hI

private theorem middle_touch_unique {n m : ℕ} (P : Profile n)
    {A B : Diagram} (hA : A ∈ oldComponents P) (hB : B ∈ oldComponents P)
    (ha : ∃ x ∈ A, content x = (m : ℤ)) (hb : ∃ x ∈ B, content x = (m : ℤ)) :
    A = B := by
  obtain ⟨x, hx, hx'⟩ := ha
  obtain ⟨y, hy, hy'⟩ := hb
  exact component_eq_of_content P.isSkew_cells.interior hA hB hx hy (hx'.trans hy'.symm)

private theorem left_all_but_touch_dvd {n m : ℕ} (P : Profile n) (j : Fin (n + 1))
    (hm : 0 < m) (hj : P.zeta j = (m : ℤ)) (I : Finset Diagram) (hI : I ⊆ middleSet P m)
    (hbal : ∀ A ∈ I, ¬ ∃ x ∈ A, content x = (m : ℤ)) :
    (∏ A ∈ I, SkewGluing.cellSchur A) ∣ signedMinor P 0 j := by
  apply left_component_product_dvd
  intro A hA
  have hmid := mem_filter.mp (hI hA)
  apply left_retains_component P j hm hj hmid.1
  intro x hx
  obtain ⟨h₁, h₂⟩ := hmid.2 x hx
  exact ⟨lt_of_le_of_ne h₁ (fun he => hbal A hA ⟨x, hx, he.symm⟩), h₂⟩

private theorem primeOrder_old_component {D : Diagram} (hD : IsConnectedSkew D)
    {n : ℕ} (P : Profile n) {A : Diagram} (hA : A ∈ oldComponents P) :
    let π := cellSchur D hD.1
    primeOrder π (SkewGluing.cellSchur A) = if SkewGluing.cellSchur A = π then 1 else 0 := by
  classical
  let π := cellSchur D hD.1
  have hp : Prime π := (irreducible_cellSchur hD).prime
  change primeOrder π (SkewGluing.cellSchur A) = _
  by_cases h : SkewGluing.cellSchur A = π
  · rw [ite_eq_left h, h, primeOrder_self hp]
  · rw [ite_eq_right h]
    apply primeOrder_eq_zero_of_not_dvd
    intro hd
    let hsk := isSkew_component P.isSkew_cells.interior hA
    have ha := hp.irreducible.associated_of_dvd (old_component_prime P hA).irreducible hd
    have he : SkewGluing.cellSchur A = cellSchur A hsk :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hsk
    rw [he] at ha
    exact h (he.trans (cellSchur_eq_of_associated hD.1 hsk ha).symm)

private theorem primeOrder_component_product {D : Diagram} (hD : IsConnectedSkew D)
    {n : ℕ} (P : Profile n) (I : Finset Diagram) (hI : I ⊆ oldComponents P) :
    let π := cellSchur D hD.1
    primeOrder π (∏ A ∈ I, SkewGluing.cellSchur A) =
      (I.filter (fun A => SkewGluing.cellSchur A = π)).card := by
  classical
  let π := cellSchur D hD.1
  have hπ : Prime π := (irreducible_cellSchur hD).prime
  change primeOrder π (∏ A ∈ I, SkewGluing.cellSchur A) =
    (I.filter (fun A => SkewGluing.cellSchur A = π)).card
  induction I using Finset.induction_on with
  | empty => simp [primeOrder_eq_zero_of_not_dvd hπ.not_dvd_one]
  | @insert A I hAI ih =>
    have hA := hI (mem_insert_self _ _)
    have hI' : I ⊆ oldComponents P := fun B hB => hI (mem_insert_of_mem hB)
    have hI0 : (∏ B ∈ I, SkewGluing.cellSchur B) ≠ 0 :=
      prod_ne_zero_iff.mpr fun B hB => (old_component_prime P (hI' hB)).ne_zero
    rw [prod_insert hAI, primeOrder_mul hπ (old_component_prime P hA).ne_zero hI0,
      ih hI', primeOrder_old_component hD P hA, filter_insert]
    split
    · rw [card_insert_of_notMem (fun h => hAI (mem_filter.mp h).1)]
      omega
    · simp

private def leftHall {n : ℕ} (P : Profile n) (m : ℕ) : Lambda :=
  ∑ j : Fin (n + 1), if P.zeta j = (m : ℤ) then signedMinor P 0 j else 0

private theorem leftHall_eq {n m : ℕ} (P : Profile n) (j : Fin (n + 1))
    (hj : P.zeta j = (m : ℤ)) : leftHall P m = signedMinor P 0 j := by
  unfold leftHall
  rw [sum_eq_single j]
  · rw [ite_eq_left hj]
  · intro i _ hi
    rw [ite_eq_right fun hz => hi (P.zeta_strictAnti.injective (hz.trans hj.symm))]
  · exact fun h => (h (mem_univ j)).elim

private theorem boundaryHall_left_rotated {n m : ℕ} (P : Profile n) (hm : 0 < m) :
    boundaryHall P m = leftHall P m + leftHall P.rotate m := by
  rw [boundaryHall_eq_left_add_right P hm]
  congr 1
  unfold leftHall
  conv_rhs => rw [← Equiv.sum_comp (Fin.revPerm : Fin (n + 1) ≃ Fin (n + 1))]
  apply sum_congr rfl
  intro i _
  simp only [Fin.revPerm_apply, right_signedMinor_eq_rotated_left, P.zeta_rotate, Fin.rev_rev]
  have he : P.xi i = P.xi 0 - (m : ℤ) ↔ P.xi 0 - P.xi i = (m : ℤ) := by omega
  simp only [he]

private theorem schur_prime_selects_touch {D : Diagram} (hD : IsConnectedSkew D)
    {n m : ℕ} (P : Profile n) {A : Diagram}
    (hA : A ∈ middleSet P m) (hx : ∃ x ∈ A, content x = (m : ℤ))
    (hFun : SkewGluing.cellSchur A = cellSchur D hD.1) :
    ∃ b : SelectedCoordinate.OriginalSelectedBlocks (hD := hD) P,
      interiorBlockCells P b.val.val = A ∧
      P.zeta (interiorBlockLast P b.val.val).castSucc = (m : ℤ) := by
  have hmid := (show A ∈ (oldComponents P).filter
    (fun A => ∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m) from hA)
  have hs := isSkew_component P.isSkew_cells.interior (mem_filter.mp hmid).1
  have hEq : cellSchur D hD.1 = cellSchur A hs :=
    hFun.symm.trans (SkewRibbonPeriod.skewCellSchur_eq_corner hs)
  obtain ⟨b, hb⟩ := SelectedCoordinate.exists_originalSelectedBlock_of_component
    (hD := hD) P A (mem_filter.mp hmid).1 hEq
  have hsel := SelectedCoordinate.originalBlockSelected_nonempty P b.val b.property
  refine ⟨b, hb, ?_⟩
  rw [← interiorBlockCells_minContent P b.val.val hsel, hb]
  obtain ⟨x, hx, hcx⟩ := hx
  have h₁ := minContent_le (content_mem_contents hx)
  obtain ⟨y, hy, hcy⟩ := mem_image.mp (minContent_mem ⟨x, hx⟩)
  have h₂ := ((mem_filter.mp hmid).2 y hy).1
  omega

private theorem left_regular_or_selected {D : Diagram} (hD : IsConnectedSkew D)
    {n m : ℕ} (P : Profile n) (hm : 0 < m) :
    let π := cellSchur D hD.1
    (π ^ primeOrder π (middleProduct P m) ∣ leftHall P m) ∨
      ∃ b : SelectedCoordinate.OriginalSelectedBlocks (hD := hD) P,
        interiorBlockCells P b.val.val ∈ middleSet P m ∧
        P.zeta (interiorBlockLast P b.val.val).castSucc = (m : ℤ) := by
  classical
  let π := cellSchur D hD.1
  let M := middleSet P m
  have hπ : Prime π := (irreducible_cellSchur hD).prime
  by_cases hb : ∃ j : Fin (n + 1), P.zeta j = (m : ℤ)
  · obtain ⟨j, hj⟩ := hb
    by_cases ht : ∃ A ∈ M, ∃ x ∈ A, content x = (m : ℤ)
    · obtain ⟨A, hA, hx⟩ := ht
      by_cases hFun : SkewGluing.cellSchur A = π
      · obtain ⟨b, hb, hz⟩ := schur_prime_selects_touch hD P hA hx hFun
        exact Or.inr ⟨b, hb ▸ hA, hz⟩
      · let T := ∏ B ∈ M.erase A, SkewGluing.cellSchur B
        have hprod : SkewGluing.cellSchur A * T = middleProduct P m := mul_prod_erase _ _ hA
        have hsub : M ⊆ oldComponents P := filter_subset _ _
        have hT0 : T ≠ 0 := prod_ne_zero_iff.mpr fun B hB =>
          (old_component_prime P (hsub (mem_of_mem_erase hB))).ne_zero
        have hord : primeOrder π (middleProduct P m) = primeOrder π T := by
          rw [← hprod, primeOrder_mul hπ (old_component_prime P (hsub hA)).ne_zero hT0]
          rw [primeOrder_old_component hD P (hsub hA), ite_eq_right hFun, zero_add]
        have hdiv : T ∣ signedMinor P 0 j := by
          apply left_all_but_touch_dvd P j hm hj _ (erase_subset _ _)
          intro B hB hTouch
          exact (mem_erase.mp hB).1
            (middle_touch_unique P (hsub (mem_of_mem_erase hB)) (hsub hA) hTouch hx)
        obtain ⟨Q, hQ, -⟩ := factor_exact_order hπ hT0
        left
        rw [leftHall_eq P j hj, hord]
        exact (show π ^ primeOrder π T ∣ T from ⟨Q, hQ⟩).trans hdiv
    · have hdiv : middleProduct P m ∣ signedMinor P 0 j :=
        left_all_but_touch_dvd P j hm hj M Subset.rfl fun A hA he => ht ⟨A, hA, he⟩
      obtain ⟨Q, hQ, -⟩ := factor_exact_order hπ (middleProduct_ne_zero P m)
      left
      rw [leftHall_eq P j hj]
      exact (show π ^ primeOrder π (middleProduct P m) ∣ middleProduct P m from ⟨Q, hQ⟩).trans
        hdiv
  · left
    have hz : leftHall P m = 0 := sum_eq_zero
      fun j _ => ite_eq_right (fun h => hb ⟨j, h⟩)
    rw [hz]
    exact dvd_zero _

end ExceptionalGeometry

section SideInventory

open SelectedCoordinate BoundaryResidueCuts

private def westSelected {n : ℕ} (P : Profile n) (m : ℕ) (π : Lambda) : Finset Diagram := by
  classical
  exact (oldComponents P).filter
    (fun A => SkewGluing.cellSchur A = π ∧ ∀ x ∈ A, content x < (m : ℤ))

private def collarSelected {n : ℕ} (P : Profile n) (m : ℕ) (π : Lambda) : Finset Diagram := by
  classical
  exact (oldComponents P).filter (fun A => SkewGluing.cellSchur A = π ∧
    ∃ x ∈ A, content x < (m : ℤ) ∨ P.xi 0 - m ≤ content x)

private theorem order_collar_eq_card {D : Diagram} (hD : IsConnectedSkew D)
    {n : ℕ} (P : Profile n) (m : ℕ) :
    primeOrder (cellSchur D hD.1) (collarProduct P m) =
      (collarSelected P m (cellSchur D hD.1)).card := by
  classical
  unfold collarProduct
  rw [primeOrder_component_product hD P _ (filter_subset _ _)]
  unfold collarSelected
  rw [filter_filter]
  congr 1
  ext A
  simp only [mem_filter, and_comm]
  rfl

private theorem west_subset_collar {n : ℕ} (P : Profile n) (m : ℕ) (π : Lambda) :
    westSelected P m π ⊆ collarSelected P m π := by
  intro A hA
  have hh := mem_filter.mp hA
  obtain ⟨x, hx⟩ := (isEdgeConnected_component hh.1).1
  exact mem_filter.mpr ⟨hh.1, hh.2.1, x, hx, Or.inl (hh.2.2 x hx)⟩

open Classical in
private theorem order_block_product {D : Diagram} (hD : IsConnectedSkew D)
    {n : ℕ} (P : Profile n) (I : Finset (OriginalBlocks P)) :
    primeOrder (cellSchur D hD.1) (∏ b ∈ I, originalBlockPolynomial P b) =
      (I.filter (originalBlockSelected (hD := hD) P)).card := by
  classical
  let π := cellSchur D hD.1
  have hπ : Prime π := (irreducible_cellSchur hD).prime
  change primeOrder π _ = _
  induction I using Finset.induction_on with
  | empty => simp [primeOrder_eq_zero_of_not_dvd hπ.not_dvd_one]
  | @insert b I hb ih =>
    have hI0 : (∏ d ∈ I, originalBlockPolynomial P d) ≠ 0 :=
      prod_ne_zero_iff.mpr fun d _ => originalBlockPolynomial_ne_zero P d
    rw [prod_insert hb, primeOrder_mul hπ (originalBlockPolynomial_ne_zero P b) hI0, ih,
      originalBlock_primeOrder (hD := hD) P b, filter_insert]
    split
    · rw [card_insert_of_notMem (fun h => hb (mem_filter.mp h).1)]
      omega
    · simp

private theorem southwest_order_le_west_card {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {n m : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P)
    (hb : P.zeta (interiorBlockLast P b.val.val).castSucc = (m : ℤ)) :
    primeOrder (cellSchur D hD.1) (southwestCorner P b) ≤
      (westSelected P m (cellSchur D hD.1)).card := by
  classical
  let F := (univ : Finset (OriginalBlocks P)).filter (fun d =>
    interiorBlock P b.val.val < interiorBlock P d.val)
  let T := F.filter (originalBlockSelected (hD := hD) P)
  have hT : primeOrder (cellSchur D hD.1) (southwestCorner P b) = T.card := by
    rw [southwestCorner_product, order_block_product hD]
  rw [hT]
  apply card_le_card_of_injOn (fun d => interiorBlockCells P d.val)
  · intro d hd
    have hd' := mem_filter.mp (show d ∈ T from hd)
    let d' : OriginalSelectedBlocks (hD := hD) P := ⟨d, hd'.2⟩
    have hnon := originalBlockSelected_nonempty P d hd'.2
    have hcomp := interiorBlockCells_mem_components P d.val hnon
    have hdSchur := (dvd_originalBlock_iff (hD := hD) P d.val hnon).mp hd'.2
    have he : SkewGluing.cellSchur (interiorBlockCells P d.val) = cellSchur D hD.1 :=
      (SkewRibbonPeriod.skewCellSchur_eq_corner _).trans hdSchur.symm
    refine mem_filter.mpr ⟨hcomp, he, ?_⟩
    intro x hx
    have hsep := c.originalSelected_gap_gt_top P b d' (mem_filter.mp hd'.1).2
    have hmax := originalSelected_maxContent P d'
    have hmin := interiorBlockCells_minContent P d.val hnon
    have hx' := le_maxContent (content_mem_contents hx)
    have ht := c.span_eq
    change maxContent (interiorBlockCells P d.val) =
      minContent (interiorBlockCells P d.val) + (span D : ℤ) - 1 at hmax
    rw [hmin] at hmax
    rw [hb] at hsep
    change (c.top : ℤ) < (m : ℤ) - P.zeta (interiorBlockLast P d.val).castSucc at hsep
    change content x ≤ maxContent (interiorBlockCells P d.val) at hx'
    have ht' : ((c.top : ℕ) : ℤ) = (span D : ℤ) := congrArg (fun i : ℕ => (i : ℤ)) ht
    omega
  · intro d hd e he h
    have hd' := (mem_filter.mp (show d ∈ T from hd)).2
    have he' := (mem_filter.mp (show e ∈ T from he)).2
    have heq := originalSelectedBlock_cells_injective P
      (show interiorBlockCells P (⟨d, hd'⟩ : OriginalSelectedBlocks (hD := hD) P).val.val =
        interiorBlockCells P (⟨e, he'⟩ : OriginalSelectedBlocks (hD := hD) P).val.val from h)
    exact congrArg Subtype.val heq

private theorem reflected_schur {n : ℕ} (P : Profile n) (A : Diagram) :
    SkewGluing.cellSchur (reflectedComponent P A) = SkewGluing.cellSchur A := by
  change SkewGluing.cellSchur (SkewGluing.translate _ (SkewGluing.rotate A)) = _
  rw [SkewGluing.cellSchur_translate, SkewGluing.cellSchur_rotate]

set_option maxHeartbeats 900000 in
-- The reflected and original inventories use separate dependent profile instances.
private theorem west_saturations_force_zero {D : Diagram} (hD : IsConnectedSkew D)
    {n m : ℕ} (P : Profile n) (hclock : (m : ℤ) ≤ P.xi 0 - m)
    (hL : primeOrder (cellSchur D hD.1) (collarProduct P m) ≤
      (westSelected P m (cellSchur D hD.1)).card)
    (hR : primeOrder (cellSchur D hD.1) (collarProduct P m) ≤
      (westSelected P.rotate m (cellSchur D hD.1)).card) :
    primeOrder (cellSchur D hD.1) (collarProduct P m) = 0 := by
  classical
  let π := cellSchur D hD.1
  have hL' : (collarSelected P m π).card ≤ (westSelected P m π).card :=
    (order_collar_eq_card hD P m) ▸ hL
  have hR' : (collarSelected P.rotate m π).card ≤ (westSelected P.rotate m π).card :=
    (order_collar_eq_card hD P.rotate m) ▸ ((collarProduct_rotate P m).symm ▸ hR)
  have hl := eq_of_subset_of_card_le (west_subset_collar P m π) hL'
  have hr := eq_of_subset_of_card_le (west_subset_collar P.rotate m π) hR'
  rw [order_collar_eq_card hD]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro A hA
  have hw := mem_filter.mp (hl.symm ▸ hA)
  obtain ⟨x, hx⟩ := (isEdgeConnected_component hw.1).1
  have hcx := hw.2.2 x hx
  have hn : reflectedComponent P A ∈ oldComponents P.rotate := by
    change reflectedComponent P A ∈ edgeComponents (diagramInterior P.rotate.cells)
    rw [components_rotate]
    exact mem_image_of_mem _ hw.1
  have ht := (reflectedComponent_contents P A).mpr (show
      P.xi 0 - 1 - (P.xi 0 - 1 - content x) ∈ contents A by
    rw [show P.xi 0 - 1 - (P.xi 0 - 1 - content x) = content x by ring]
    exact content_mem_contents hx)
  obtain ⟨y, hy, hcy⟩ := mem_image.mp ht
  have hcR : reflectedComponent P A ∈ collarSelected P.rotate m π := by
    refine mem_filter.mpr ⟨hn, (reflected_schur P A).trans hw.2.1, y, hy, Or.inr ?_⟩
    rw [rotate_top, hcy]
    omega
  have hRy := (mem_filter.mp (show reflectedComponent P A ∈ westSelected P.rotate m π from
    hr.symm ▸ hcR)).2.2 y hy
  omega

end SideInventory

section ScaledSides

open SelectedCoordinate BoundaryResidueCuts

variable {D : Diagram} {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD)

private abbrev π : Lambda := cellSchur D hD.1

private abbrev κπ : Lambda := cellSchur (diagramInterior D) hD.1.interior

private theorem κπ_low : c.residueMap (κπ (hD := hD)) ∈ residueLowerField c.top c.top :=
  c.residue_lower_polynomial (interiorSchur_mem_below hD c.top c.span_eq)

private theorem κπ_ne : c.residueMap (κπ (hD := hD)) ≠ 0 :=
  (c.residueMap_ne_zero_iff _).mpr (c.not_dvd_lower (cellSchur_ne_zero _ _)
    (interiorSchur_mem_below hD c.top c.span_eq))

private theorem profile_prime_absent {n : ℕ} (P : Profile n) (h : (c.top : ℤ) < P.xi 0) :
    ¬ (π (hD := hD)) ∣ P.schur := by
  intro hd
  have hass := (irreducible_cellSchur hD).associated_of_dvd (irreducible_schur _ P) hd
  have he := MarkedInner.polynomialSpan_eq_of_associated (irreducible_schur _ P).ne_zero hass
  rw [polynomialSpan_cellSchur hD, ← c.span_eq, Profile.polynomialSpan_schur] at he
  have ht := P.topVar_coe
  omega

private theorem southwest_ne_zero {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) :
    southwestCorner P b ≠ 0 := by
  rw [southwestCorner_product]
  exact prod_ne_zero_iff.mpr fun d _ => originalBlockPolynomial_ne_zero P d

private theorem leftHall_cross {n m : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hD) P)
    (hb : P.zeta (interiorBlockLast P b.val.val).castSucc = (m : ℤ)) :
    leftHall P m * (π (hD := hD) * corner (suffixProfile P b)) =
      ((-1 : Lambda) ^ (interiorBlockLast P b.val.val).val * κπ (hD := hD)) *
        (corner P * (suffixProfile P b).schur) := by
  rw [leftHall_eq P _ hb, signedMinor, Fin.val_zero, zero_add]
  have he := suffix_cofactor_cross P b
  change minor P 0 (interiorBlockLast P b.val.val).castSucc * π (hD := hD) *
    corner (suffixProfile P b) = _ at he
  simp only [Fin.val_castSucc]
  linear_combination ((-1 : Lambda) ^ (interiorBlockLast P b.val.val).val) * he

include c in
private theorem suffix_order {n : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hD) P) :
    originalSelectedCount (hD := hD) (suffixProfile P b) =
      primeOrder (π (hD := hD)) (southwestCorner P b) := by
  have hp := (irreducible_cellSchur hD).prime
  rw [originalSelectedCount_eq_primeOrder]
  change primeOrder (π (hD := hD))
    (betaDet (fun i => (suffixProfile P b).xi i.succ)
      (fun j => (suffixProfile P b).zeta j.castSucc)) = _
  rw [(suffixProfile P b).minorDet_eq_interiorSchur]
  have hQ : corner (suffixProfile P b) = κπ (hD := hD) * southwestCorner P b :=
    suffix_corner P b
  change primeOrder (π (hD := hD)) (corner (suffixProfile P b)) = _
  rw [hQ, primeOrder_mul hp (cellSchur_ne_zero _ _) (southwest_ne_zero P b),
    primeOrder_eq_zero_of_not_dvd ((c.residueMap_ne_zero_iff _).mp (κπ_ne c)), zero_add]

include c in
private theorem leftHall_order {n m : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hD) P)
    (hb : P.zeta (interiorBlockLast P b.val.val).castSucc = (m : ℤ)) :
    leftHall P m ≠ 0 ∧ primeOrder (π (hD := hD)) (corner P) =
      primeOrder (π (hD := hD)) (leftHall P m) + 1 +
        primeOrder (π (hD := hD)) (southwestCorner P b) := by
  let Q := suffixProfile P b
  let U := northeastCorner P b
  let W := southwestCorner P b
  let j := interiorBlockLast P b.val.val
  have hp := (irreducible_cellSchur hD).prime
  have hK : corner P = U * π (hD := hD) * W := corner_single_cut P b
  have hU : U ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at hK
    exact cellSchur_ne_zero _ _ hK
  have hW := southwest_ne_zero P b
  have hQ := (irreducible_schur _ Q).ne_zero
  have hB : leftHall P m = (-1 : Lambda) ^ j.val * (U * Q.schur) := by
    rw [leftHall_eq P j.castSucc hb, signedMinor, Fin.val_zero, zero_add]
    simp only [Fin.val_castSucc]
    congr 1
    exact suffix_cofactor P b
  have hsign : (-1 : Lambda) ^ j.val ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hu : IsUnit ((-1 : Lambda) ^ j.val) := (isUnit_one.neg).pow _
  have hS : ¬ π (hD := hD) ∣ Q.schur := profile_prime_absent c Q (suffix_span_gt c P b)
  refine ⟨hB.symm ▸ mul_ne_zero hsign (mul_ne_zero hU hQ), ?_⟩
  rw [hK, hB, primeOrder_mul hp (mul_ne_zero hU hp.ne_zero) hW,
    primeOrder_mul hp hU hp.ne_zero, primeOrder_mul hp hsign (mul_ne_zero hU hQ),
    primeOrder_mul hp hU hQ, primeOrder_eq_zero_of_not_dvd hS,
    primeOrder_eq_zero_of_not_dvd (fun h => hp.not_isUnit (isUnit_of_dvd_unit h hu)),
    primeOrder_self hp, add_zero, zero_add]

private theorem unit_scaled_zero {G U : Lambda} {a b : ℕ}
    (hG : G = π (hD := hD) ^ a * U) (hb : b < a) :
    ∃ Q : Lambda, G = π (hD := hD) ^ b * Q ∧ c.residueMap Q = 0 := by
  let t := a - b
  have ht : 0 < t := by omega
  have he : π (hD := hD) ^ a = π (hD := hD) ^ b * π (hD := hD) ^ t := by
    rw [← pow_add, show b + t = a by omega]
  have hπ0 := (c.residueMap_eq_zero_iff _).mpr (dvd_refl (π (hD := hD)))
  refine ⟨π (hD := hD) ^ t * U, ?_, ?_⟩
  · rw [hG, he, mul_assoc]
  · rw [map_mul, map_pow, hπ0, zero_pow ht.ne', zero_mul]

private theorem side_scaled_ratio {n m : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P)
    (hb : P.zeta (interiorBlockLast P b.val.val).castSucc = (m : ℤ))
    {d e : ℕ} (hde : e + 1 ≤ d)
    (hSW : primeOrder (π (hD := hD)) (southwestCorner P b) = e)
    {K₀ H₀ : Lambda} (hK : corner P = π (hD := hD) ^ d * K₀)
    (hH : leftHall P m = π (hD := hD) ^ (d - (e + 1)) * H₀)
    (hK₀ : c.residueMap K₀ ≠ 0) :
    let Q := suffixProfile P b
    c.residueMap H₀ / c.residueMap K₀ =
      c.residueMap ((-1 : Lambda) ^ (interiorBlockLast P b.val.val).val * κπ (hD := hD)) *
        (c.residueMap Q.schur / c.residueMap (cornerWithoutPrime (hD := hD) Q)) := by
  let Q := suffixProfile P b
  let G := cornerWithoutPrime (hD := hD) Q
  let r := (-1 : Lambda) ^ (interiorBlockLast P b.val.val).val * κπ (hD := hD)
  let p := π (hD := hD)
  have hQ : corner Q = p ^ e * G := by
    have H := corner_eq_prime_pow_mul (hD := hD) Q
    change corner Q = p ^ originalSelectedCount (hD := hD) Q * G at H
    rwa [suffix_order c P b, hSW] at H
  have hC := leftHall_cross P b hb
  rw [hH, hQ, hK] at hC
  have hE : H₀ * G = r * (K₀ * Q.schur) := by
    apply mul_left_cancel₀ (pow_ne_zero d ((irreducible_cellSchur hD).ne_zero))
    have hD' : p ^ d = p ^ (d - (e + 1)) * p * p ^ e := by
      rw [← pow_succ, ← pow_add, show d - (e + 1) + 1 + e = d by omega]
    calc
      p ^ d * (H₀ * G) = (p ^ (d - (e + 1)) * H₀) * (p * (p ^ e * G)) := by
        rw [hD']; ring
      _ = r * (p ^ d * K₀ * Q.schur) := by
        exact hC.trans (by ring)
      _ = _ := by ring
  have hG : c.residueMap G ≠ 0 := cornerWithoutPrime_residue_ne_zero c Q
  have he := congrArg c.residueMap hE
  simp only [map_mul] at he
  change c.residueMap H₀ / c.residueMap K₀ =
    c.residueMap r * (c.residueMap Q.schur / c.residueMap G)
  field_simp [hG, hK₀]
  linear_combination he


private theorem phase_ne_zero (j : ℕ) :
    c.residueMap ((-1 : Lambda) ^ j * κπ (hD := hD)) ≠ 0 := by
  rw [map_mul, map_pow, map_neg, map_one]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (κπ_ne c)

private theorem phase_low (j : ℕ) :
    c.residueMap ((-1 : Lambda) ^ j * κπ (hD := hD)) ∈ residueLowerField c.top c.top := by
  rw [map_mul, map_pow, map_neg, map_one]
  let F := residueLowerField c.top c.top
  exact F.mul_mem (F.pow_mem (F.neg_mem F.one_mem) _) (κπ_low c)

private def LiveSide {n : ℕ} (P : Profile n) (m e : ℕ) (x : OtherField c.top) : Prop :=
  ∃ b : OriginalSelectedBlocks (hD := hD) P,
    interiorBlockCells P b.val.val ∈ middleSet P m ∧
    P.zeta (interiorBlockLast P b.val.val).castSucc = (m : ℤ) ∧
    primeOrder (π (hD := hD)) (southwestCorner P b) = e ∧
    x = c.residueMap ((-1 : Lambda) ^ (interiorBlockLast P b.val.val).val * κπ (hD := hD)) *
      (c.residueMap (suffixProfile P b).schur /
        c.residueMap (cornerWithoutPrime (hD := hD) (suffixProfile P b)))

private theorem left_scaled {n m : ℕ} (P : Profile n) (hm : 0 < m)
    {d e : ℕ} (hd : d = primeOrder (π (hD := hD)) (corner P))
    (he : e = primeOrder (π (hD := hD)) (collarProduct P m)) (hde : e + 1 ≤ d)
    {K₀ : Lambda} (hK : corner P = π (hD := hD) ^ d * K₀)
    (hK₀ : c.residueMap K₀ ≠ 0) :
    ∃ H₀ : Lambda, leftHall P m = π (hD := hD) ^ (d - (e + 1)) * H₀ ∧
      (c.residueMap H₀ = 0 ∨ LiveSide c P m e (c.residueMap H₀ / c.residueMap K₀)) := by
  let p := π (hD := hD)
  have hp := (irreducible_cellSchur hD).prime
  have hmOrd : d = primeOrder p (middleProduct P m) + e := by
    rw [hd, he, corner_eq_middle_mul_collar, primeOrder_mul hp
      (middleProduct_ne_zero P m) (collarProduct_ne_zero P m)]
  rcases left_regular_or_selected hD P hm with H | ⟨b, hb, hj⟩
  · obtain ⟨B, hB⟩ := H
    obtain ⟨H₀, hH, hzero⟩ := unit_scaled_zero c hB
      (show d - (e + 1) < primeOrder p (middleProduct P m) by omega)
    exact ⟨H₀, hH, Or.inl hzero⟩
  · let a := primeOrder p (southwestCorner P b)
    have ha : a ≤ e := by
      refine (southwest_order_le_west_card c P b hj).trans ?_
      rw [he, order_collar_eq_card hD]
      exact card_le_card (west_subset_collar P m p)
    obtain ⟨hleft, hold⟩ := leftHall_order c P b hj
    obtain ⟨B, hB, -⟩ := factor_exact_order hp hleft
    have hsum : d = primeOrder p (leftHall P m) + 1 + a := hd.trans hold
    rcases lt_or_eq_of_le ha with hlt | heq
    · obtain ⟨H₀, hH, hn⟩ := unit_scaled_zero c hB
        (show d - (e + 1) < primeOrder p (leftHall P m) by omega)
      exact ⟨H₀, hH, Or.inl hn⟩
    · have hb' : primeOrder p (leftHall P m) = d - (e + 1) := by omega
      rw [hb'] at hB
      exact ⟨B, hB, Or.inr ⟨b, hb, hj, heq, side_scaled_ratio c P b hj hde heq hK hB hK₀⟩⟩

private theorem LiveSide.exponent {n m e : ℕ} {P : Profile n} {x : OtherField c.top}
    (h : LiveSide c P m e x) : HasLeadingExponent c.top x ((e : ℤ) + 1) := by
  obtain ⟨b, -, -, he, rfl⟩ := h
  have hq := normalized_residue_leading_exponent c (suffixProfile P b) (suffix_span_gt c P b)
  rw [suffix_order c P b, he] at hq
  simpa only [zero_add] using
    (exponent_low (phase_low c _) (phase_ne_zero c _)).mul hq

private def commonTop (m : ℕ) : ℕ+ := ⟨m + c.top, Nat.add_pos_right _ c.top.pos⟩

private theorem commonTop_gt {m : ℕ} (hm : 0 < m) : c.top < commonTop c m := by
  change (c.top : ℕ) < m + c.top
  omega

private theorem suffix_top_eq {n m : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hD) P)
    (hj : P.zeta (interiorBlockLast P b.val.val).castSucc = (m : ℤ)) :
    (suffixProfile P b).topVar = commonTop c m := by
  apply Subtype.ext
  apply Nat.cast_injective (R := ℤ)
  change ((suffixProfile P b).topVar : ℤ) = (commonTop c m : ℤ)
  rw [(suffixProfile P b).topVar_coe, (suffix_endpoints P b).1]
  have hh := c.originalSelected_endpoint_distance P b
  rw [hj] at hh
  change P.xi b.val.val.succ = ((m + (c.top : ℕ) : ℕ) : ℤ)
  push_cast
  omega

private theorem live_zero_affine {n m : ℕ} (P : Profile n) (hm : 0 < m)
    (b : OriginalSelectedBlocks (hD := hD) P)
    (hj : P.zeta (interiorBlockLast P b.val.val).castSucc = (m : ℤ))
    (hzero : primeOrder (π (hD := hD)) (southwestCorner P b) = 0)
    {x : OtherField c.top}
    (hx : x = c.residueMap ((-1 : Lambda) ^ (interiorBlockLast P b.val.val).val * κπ (hD := hD)) *
      (c.residueMap (suffixProfile P b).schur /
        c.residueMap (cornerWithoutPrime (hD := hD) (suffixProfile P b)))) :
    ∃ r ∈ residueLowerField c.top (commonTop c m),
      x = residueGenerator c.top ⟨commonTop c m, (commonTop_gt c hm).ne'⟩ *
        ((-1) ^ (n + (interiorBlockLength P b.val.val + 1)) *
          c.residueMap (κπ (hD := hD))) + r := by
  let Q := suffixProfile P b
  let j := interiorBlockLast P b.val.val
  let J := commonTop c m
  let a := c.residueMap ((-1 : Lambda) ^ j.val * κπ (hD := hD))
  have hQ : corner Q = cornerWithoutPrime (hD := hD) Q := by
    have H := corner_eq_prime_pow_mul (hD := hD) Q
    change corner Q = π (hD := hD) ^ originalSelectedCount (hD := hD) Q *
      cornerWithoutPrime (hD := hD) Q at H
    rwa [suffix_order c P b, hzero, pow_zero, one_mul] at H
  have hJ : c.top < Q.topVar := by rw [suffix_top_eq c P b hj]; exact commonTop_gt c hm
  obtain ⟨r, hr, hR⟩ := corner_ratio_affine c Q hJ
    (hQ.symm ▸ cornerWithoutPrime_residue_ne_zero c Q)
  have hTop : Q.topVar = J := suffix_top_eq c P b hj
  have heR : c.residueMap Q.schur / c.residueMap (corner Q) =
      residueGenerator c.top ⟨J, (commonTop_gt c hm).ne'⟩ *
        (-1) ^ (n - b.val.val.val - 1) + r := by
    refine hR.trans ?_
    have he : (⟨Q.topVar, hJ.ne'⟩ : {i : ℕ+ // i ≠ c.top}) =
        ⟨J, (commonTop_gt c hm).ne'⟩ := Subtype.ext hTop
    rw [he]
  let F := residueLowerField c.top J
  have ha : a ∈ F := residueLowerField_mono (commonTop_gt c hm).le (phase_low c j.val)
  have hr' : r ∈ F := by
    change r ∈ residueLowerField c.top J
    rwa [← hTop]
  refine ⟨a * r, F.mul_mem ha hr', ?_⟩
  have hs : a * (-1 : OtherField c.top) ^ (n - b.val.val.val - 1) =
      (-1) ^ (n + (interiorBlockLength P b.val.val + 1)) * c.residueMap (κπ (hD := hD)) := by
    have hab := interiorBlockFirst_le_last P b.val.val
    rw [b.val.property] at hab
    have hlen : interiorBlockLength P b.val.val = j.val - b.val.val.val := by
      unfold interiorBlockLength j
      rw [b.val.property]
    have hs := exceptional_top_sign (R := OtherField c.top) (Fin.le_def.mp hab) j.isLt
    dsimp only [a]
    rw [map_mul, map_pow, map_neg, map_one, hlen]
    calc
      _ = ((-1) ^ j.val * (-1) ^ (n - b.val.val.val - 1)) *
          c.residueMap (κπ (hD := hD)) := by ring
      _ = _ := by rw [hs]
  rw [hx, ← hQ, heR]
  rw [mul_add, show c.residueMap ((-1 : Lambda) ^ j.val * κπ (hD := hD)) = a from rfl]
  linear_combination (residueGenerator c.top ⟨J, (commonTop_gt c hm).ne'⟩) * hs

private theorem const_residue (r : ℚ) : c.residueMap (C r) = (r : OtherField c.top) := by
  exact map_ratCast (c.residueMap.comp (C : ℚ →+* Lambda)) r

private theorem leading_exponent_ne_zero {x : OtherField c.top} {v : ℤ}
    (h : HasLeadingExponent c.top x v) : x ≠ 0 := by
  obtain ⟨p, q, hp, hq, he, -⟩ := h
  rw [he]
  exact div_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hp)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq)

private theorem two_live_side_not_lower {n m e : ℕ} (P : Profile n) (hm : 0 < m)
    {x y : OtherField c.top} (hx : LiveSide c P m e x) (hy : LiveSide c P.rotate m e y)
    (he : e = primeOrder (π (hD := hD)) (collarProduct P m)) :
    x + y ∉ residueLowerField c.top (commonTop c m) := by
  obtain ⟨b, hb, hj, hl, hxe⟩ := hx
  obtain ⟨d, -, hd, ht, hye⟩ := hy
  have hL := southwest_order_le_west_card c P b hj
  have hR := southwest_order_le_west_card c P.rotate d hd
  rw [hl, he] at hL
  rw [ht, he] at hR
  have hB := mem_filter.mp hb
  obtain ⟨z, hz⟩ := (isEdgeConnected_component hB.1).1
  have hmid := hB.2 z hz
  have hcut : (m : ℤ) ≤ P.xi 0 - m := by omega
  have hzero : e = 0 := he.trans (west_saturations_force_zero hD P hcut hL hR)
  have hlen : interiorBlockLength P b.val.val = interiorBlockLength P.rotate d.val.val :=
    (Profile.rows_eq_of_schur_eq ((originalSelectedProfile_schur P b).trans
      (originalSelectedProfile_schur P.rotate d).symm)).1
  obtain ⟨r, hr, hr'⟩ := live_zero_affine c P hm b hj (hl.trans hzero) hxe
  obtain ⟨s, hs, hs'⟩ := live_zero_affine c P.rotate hm d hd (ht.trans hzero) hye
  let F := residueLowerField c.top (commonTop c m)
  let a := (-1 : OtherField c.top) ^ (n + (interiorBlockLength P b.val.val + 1)) *
    c.residueMap (κπ (hD := hD))
  have ha : a ∈ F := F.mul_mem (F.pow_mem (F.neg_mem F.one_mem) _)
    (residueLowerField_mono (commonTop_gt c hm).le (κπ_low c))
  have ha' : a ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (κπ_ne c)
  rw [← hlen] at hs'
  rw [hr', hs']
  exact same_signed_ends_not_lower c _ (commonTop_gt c hm) ha ha' hr hs

set_option maxHeartbeats 1700000 in
-- The two reflected suffixes share one selected normal coordinate.
/-- The long identity bounds the multiplicity of an actual selected prime by
its multiplicity in the whole collar components, without buffer assumptions. -/
theorem endpoint_prime_order_le {n t m k : ℕ} (P : Profile n) (W : Profile t)
    (hk : 0 < k) (hclock : (k : ℤ) = P.xi 0 - m) (hmW : (m : ℤ) = W.xi 0)
    (hspan : (c.top : ℤ) < W.xi 0) (p θ : ℚ) {A : ℚ} (hA : A ≠ 0)
    (hLong : corner W * SkewMarkedFactor.mixedOp p θ k P.schur =
      C A * W.schur * corner P) :
    primeOrder (π (hD := hD)) (corner W) ≤
      primeOrder (π (hD := hD)) (collarProduct P m) := by
  let ψ := π (hD := hD)
  let d := primeOrder ψ (corner P)
  let v := primeOrder ψ (corner W)
  let e := primeOrder ψ (collarProduct P m)
  let B := SkewMarkedFactor.mixedOp p θ k P.schur
  let g := C A * W.schur
  let G := cornerWithoutPrime (hD := hD) W
  have hp : Prime ψ := (irreducible_cellSchur hD).prime
  change corner W * B = g * corner P at hLong
  change v ≤ e
  by_contra! hbad
  have hm : 0 < m := by have := W.xi_pos (0 : Fin (t + 1)); omega
  have hP0 : corner P ≠ 0 := cellSchur_ne_zero _ _
  have hW0 : corner W ≠ 0 := cellSchur_ne_zero _ _
  have hg : ¬ ψ ∣ g := by
    intro hd
    rcases hp.dvd_or_dvd hd with h | h
    · exact hp.not_isUnit (isUnit_of_dvd_unit h ((isUnit_iff_ne_zero.mpr hA).map C))
    · exact (profile_prime_absent c W hspan) h
  have hg0 : g ≠ 0 := fun H => hg (H ▸ dvd_zero _)
  have hB0 : B ≠ 0 := fun H => mul_ne_zero hg0 hP0 (by rw [← hLong, H, mul_zero])
  have hOrd := congrArg (primeOrder ψ) hLong
  rw [primeOrder_mul hp hW0 hB0, primeOrder_mul hp hg0 hP0,
    primeOrder_eq_zero_of_not_dvd hg, zero_add] at hOrd
  have hdv : v ≤ d := by change v + primeOrder ψ B = d at hOrd; omega
  have hde : e + 1 ≤ d := by omega
  obtain ⟨K₀, hK, hK₀'⟩ := factor_exact_order hp hP0
  have hK₀ := (c.residueMap_ne_zero_iff _).mpr hK₀'
  have hCnt : originalSelectedCount (hD := hD) W = v := by
    rw [originalSelectedCount_eq_primeOrder]
    exact congrArg (primeOrder ψ) W.minorDet_eq_interiorSchur
  have hG : corner W = ψ ^ v * G := by
    have h := corner_eq_prime_pow_mul (hD := hD) W
    change corner W = ψ ^ originalSelectedCount (hD := hD) W * G at h
    rwa [hCnt] at h
  have hG₀ : c.residueMap G ≠ 0 := cornerWithoutPrime_residue_ne_zero c W
  have hReg : middleProduct P m ∣ B - C θ * boundaryHall P m := by
    apply middle_dvd_derivative_sub_boundary P hk hclock p θ (middleSet P m)
      (filter_subset _ _)
    exact fun _ h => (mem_filter.mp h).2
  obtain ⟨U, hU⟩ := hReg
  obtain ⟨M, hM, -⟩ := factor_exact_order hp (middleProduct_ne_zero P m)
  have hMO : d = primeOrder ψ (middleProduct P m) + e := by
    dsimp only [d, e]
    rw [corner_eq_middle_mul_collar, primeOrder_mul hp
      (middleProduct_ne_zero P m) (collarProduct_ne_zero P m)]
  have hU' : B - C θ * boundaryHall P m =
      ψ ^ primeOrder ψ (middleProduct P m) * (M * U) := by
    calc
      _ = middleProduct P m * U := hU
      _ = _ := (congrArg (· * U) hM).trans (mul_assoc _ _ _)
  obtain ⟨T, hT, hT₀⟩ := unit_scaled_zero c hU'
    (show d - (e + 1) < primeOrder ψ (middleProduct P m) by omega)
  obtain ⟨L, hL, hL'⟩ := left_scaled c P hm rfl rfl hde hK hK₀
  obtain ⟨R, hR, hR'⟩ := left_scaled c P.rotate hm
    (by rw [corner_rotate]) (by rw [collarProduct_rotate]) hde
    ((corner_rotate P).trans hK) hK₀
  let B₀ := T + C θ * (L + R)
  have hB : B = ψ ^ (d - (e + 1)) * B₀ := by
    have h := hT
    rw [boundaryHall_left_rotated P hm, hL, hR] at h
    dsimp only [B₀]
    linear_combination h
  have hv : v = e + 1 := by
    have h := order_le_of_cleared_long_identity hp hP0 hW0 hg ⟨B₀, hB⟩ hLong
    change v ≤ e + 1 at h
    omega
  have hRes := residue_of_cleared_long_identity c hdv hK hG
    (show B = ψ ^ (d - v) * B₀ by rwa [hv]) hLong hK₀ hG₀
  let x := c.residueMap L / c.residueMap K₀
  let y := c.residueMap R / c.residueMap K₀
  let Z := c.residueMap W.schur / c.residueMap G
  have hRes' : (θ : OtherField c.top) * (x + y) = (A : OtherField c.top) * Z := by
    dsimp only [B₀, g] at hRes
    rw [map_add, hT₀, zero_add, map_mul, map_add, map_mul, const_residue, const_residue,
      mul_div_assoc, add_div, mul_div_assoc] at hRes
    exact hRes
  have hZ : HasLeadingExponent c.top Z ((v : ℤ) + 1) := by
    simpa only [hCnt] using normalized_residue_leading_exponent c W hspan
  have hA0 : (A : OtherField c.top) ≠ 0 := Rat.cast_ne_zero.mpr hA
  have hRight0 := mul_ne_zero hA0 (leading_exponent_ne_zero c hZ)
  have hθ0 : (θ : OtherField c.top) ≠ 0 := by
    intro H
    rw [H, zero_mul] at hRes'
    exact hRight0 hRes'.symm
  have hRight : HasLeadingExponent c.top ((A : OtherField c.top) * Z) ((v : ℤ) + 1) := by
    simpa only [zero_add] using
      (exponent_low (SubfieldClass.ratCast_mem (residueLowerField c.top c.top) A) hA0).mul hZ
  have hsingle {u : OtherField c.top} (h : HasLeadingExponent c.top u ((e : ℤ) + 1))
      (heq : (θ : OtherField c.top) * u = (A : OtherField c.top) * Z) : False := by
    have hL : HasLeadingExponent c.top ((θ : OtherField c.top) * u) ((e : ℤ) + 1) := by
      simpa only [zero_add] using
        (exponent_low (SubfieldClass.ratCast_mem (residueLowerField c.top c.top) θ) hθ0).mul h
    rw [heq] at hL
    have h := hL.unique hRight
    omega
  rcases hL' with h | hL
  · have hx : x = 0 := by dsimp only [x]; rw [h, zero_div]
    rcases hR' with h | hR
    · have hy : y = 0 := by dsimp only [y]; rw [h, zero_div]
      rw [hx, hy, add_zero, mul_zero] at hRes'
      exact hRight0 hRes'.symm
    · exact hsingle (LiveSide.exponent c hR) (by rwa [hx, zero_add] at hRes')
  · rcases hR' with h | hR
    · have hy : y = 0 := by dsimp only [y]; rw [h, zero_div]
      exact hsingle (LiveSide.exponent c hL) (by rwa [hy, add_zero] at hRes')
    · let J := commonTop c m
      let F := residueLowerField c.top J
      have hWJ : W.topVar < J := by
        have he := W.topVar_coe
        change (W.topVar : ℕ) < m + c.top
        have hs := c.top.pos
        omega
      have hWlow := c.residue_supported_below J (commonTop_gt c hm)
        ((supported_mono (fun _ hj => lt_of_le_of_lt hj hWJ)) W.schur_mem_atMost_top)
      have hGdvd : G ∣ corner W := ⟨ψ ^ v, hG.trans (mul_comm _ _)⟩
      have hS := polynomialSpan_le_of_dvd hW0 hGdvd
      have hGW : G ∈ supported ℚ {j : ℕ+ | j < J} := by
        apply mem_supported.mpr
        intro j hj
        have h₁ := (Finset.le_sup hj).trans hS
        have h₂ := mem_supported.mp (corner_mem_below W)
        have hBound : polynomialSpan (corner W) < (W.topVar : ℕ) :=
          (Finset.sup_lt_iff W.topVar.pos).mpr (fun _ h => h₂ h)
        exact lt_of_lt_of_le (h₁.trans_lt hBound) hWJ.le
      have hZlow : Z ∈ F := F.div_mem hWlow
        (c.residue_supported_below J (commonTop_gt c hm) hGW)
      have heq : x + y = (A : OtherField c.top) * Z / (θ : OtherField c.top) :=
        (eq_div_iff hθ0).mpr (by simpa only [mul_comm (x + y)] using hRes')
      have hl : x + y ∈ F := heq.symm ▸ F.div_mem
        (F.mul_mem (SubfieldClass.ratCast_mem F A) hZlow) (SubfieldClass.ratCast_mem F θ)
      exact two_live_side_not_lower c P hm hL hR rfl hl

end ScaledSides

set_option maxHeartbeats 900000 in
-- The chosen associate and its profile share a dependent skewness proof.
/-- The unbuffered whole-component conclusion of `lem:endpoint-ancestry`.
The only identity required is the actual mixed long derivative from the preceding lemma. -/
theorem endpoint_ancestry {n t m k : ℕ} (P : Profile n) (W : Profile t)
    (hk : 0 < k) (hclock : (k : ℤ) = P.xi 0 - m) (hmW : (m : ℤ) = W.xi 0)
    (p θ : ℚ) {A : ℚ} (hA : A ≠ 0)
    (hLong : corner W * SkewMarkedFactor.mixedOp p θ k P.schur =
      C A * W.schur * corner P) :
    corner W ∣ collarProduct P m := by
  classical
  have hW0 : corner W ≠ 0 := cellSchur_ne_zero _ _
  have hE0 := collarProduct_ne_zero P m
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hW0).mpr
  intro q hq
  by_cases hqW : q ∣ corner W
  · have hWprod : corner W = ∏ X ∈ oldComponents W, SkewGluing.cellSchur X :=
      (SkewRibbonPeriod.skewCellSchur_eq_corner W.isSkew_cells.interior).symm.trans
        (component_product W.isSkew_cells.interior)
    have hdiv := hqW
    rw [hWprod] at hdiv
    obtain ⟨D, hD, hd⟩ := (hq.dvd_finsetProd_iff SkewGluing.cellSchur).mp hdiv
    have hc := isConnectedSkew_component W.isSkew_cells.interior hD
    let ψ := cellSchur D hc.1
    have hqψ : q ∣ ψ := by
      change q ∣ cellSchur D hc.1
      rwa [← SkewRibbonPeriod.skewCellSchur_eq_corner hc.1]
    have hψ := (irreducible_cellSchur hc).prime
    have hass := hq.irreducible.associated_of_dvd hψ.irreducible hqψ
    obtain ⟨c⟩ := exists_selectedCoordinate hc
    have hs := polynomialSpan_le_of_dvd hW0 (component_cellSchur_dvd W.isSkew_cells.interior hD)
    rw [polynomialSpan_cellSchur hc, ← c.span_eq] at hs
    have htop : polynomialSpan (corner W) < (W.topVar : ℕ) :=
      (Finset.sup_lt_iff W.topVar.pos).mpr (fun _ hi => mem_supported.mp (corner_mem_below W) hi)
    have hspan : (c.top : ℤ) < W.xi 0 := by
      rw [← W.topVar_coe]
      exact_mod_cast (hs.trans_lt htop)
    have he := endpoint_prime_order_le c P W hk hclock hmW hspan p θ hA hLong
    have h' (B : Lambda) (hB : B ≠ 0) :
        emultiplicity ψ B = (primeOrder ψ B : ℕ∞) := by
      rw [primeOrder, (FiniteMultiplicity.of_prime_left hψ hB).emultiplicity_eq_multiplicity,
        ENat.toNat_natCast]
    calc
      emultiplicity q (corner W) = emultiplicity ψ (corner W) :=
        (emultiplicity_eq_of_associated_left hass).symm
      _ = (primeOrder ψ (corner W) : ℕ∞) := h' _ hW0
      _ ≤ (primeOrder ψ (collarProduct P m) : ℕ∞) := by exact_mod_cast he
      _ = emultiplicity ψ (collarProduct P m) := (h' _ hE0).symm
      _ = emultiplicity q (collarProduct P m) := emultiplicity_eq_of_associated_left hass
  · rw [emultiplicity_eq_zero.mpr hqW]
    exact zero_le

private theorem profile_normalization {X : Diagram} (hX : IsConnectedSkew X)
    {n : ℕ} (P : Profile n) (v : ℤ × ℤ) (hv : X = translate v P.cells) :
    SkewGluing.cellSchur X = P.schur ∧
      SkewGluing.cellSchur (diagramInterior X) = corner P ∧
      (span X : ℤ) = P.xi 0 ∧ minContent X = content v := by
  refine ⟨(SkewRibbonPeriod.skewCellSchur_eq_corner hX.1).trans
    (cellSchur_eq_profile hX P v hv), ?_, ?_, ?_⟩
  · rw [hv, interior_translate]
    change SkewGluing.cellSchur (SkewGluing.translate v (diagramInterior P.cells)) = _
    rw [SkewGluing.cellSchur_translate, SkewRibbonPeriod.skewCellSchur_eq_corner
      P.isSkew_cells.interior]
  · rw [hv, span_translate, P.span_cells_eq_topVar, P.topVar_coe]
  · rw [hv, minContent_translate P.isConnectedSkew_cells.2.1, P.minContent_cells, zero_add]

/-- The unbuffered endpoint-ancestry divisibility for literal connected skew diagrams,
with collars measured from the actual southwest content. -/
theorem endpoint_ancestry_of_diagrams {X V : Diagram}
    (hX : IsConnectedSkew X) (hV : IsConnectedSkew V)
    {k : ℕ} (hk : 0 < k) (hclock : (k : ℤ) = (span X : ℤ) - span V)
    (p θ : ℚ) {a : ℚ} (ha : a ≠ 0)
    (hLong : SkewGluing.cellSchur (diagramInterior V) *
        SkewMarkedFactor.mixedOp p θ k (SkewGluing.cellSchur X) =
      C a * SkewGluing.cellSchur V * SkewGluing.cellSchur (diagramInterior X)) :
    SkewGluing.cellSchur (diagramInterior V) ∣
      ∏ A ∈ (edgeComponents (diagramInterior X)).filter (fun A =>
        ∃ z ∈ A, content z - minContent X < (span V : ℤ) ∨
          (span X : ℤ) - span V ≤ content z - minContent X), SkewGluing.cellSchur A := by
  classical
  obtain ⟨n, P, u, hu⟩ := hX.exists_profile_cells
  obtain ⟨t, W, v, hv⟩ := hV.exists_profile_cells
  obtain ⟨hPX, hPK, hPs, hPm⟩ := profile_normalization hX P u hu
  obtain ⟨hVW, hWK, hVs, -⟩ := profile_normalization hV W v hv
  rw [hPX, hPK, hVW, hWK] at hLong
  have hd := endpoint_ancestry P W hk (hPs ▸ hclock) hVs p θ ha hLong
  rw [hWK]
  refine hd.trans (dvd_of_eq ?_)
  let I := edgeComponents (diagramInterior P.cells)
  have hI : edgeComponents (diagramInterior X) = I.image (CornerGluing.translate u) := by
    rw [hu, interior_translate, edgeComponents_translate]
  have hfilter :
      ((I.image (CornerGluing.translate u)).filter (fun A =>
        ∃ z ∈ A, content z - minContent X < (span V : ℤ) ∨
          (span X : ℤ) - span V ≤ content z - minContent X)) =
      (I.filter (fun A => ∃ z ∈ A, content z < (span V : ℤ) ∨
        P.xi 0 - span V ≤ content z)).image (CornerGluing.translate u) := by
    ext A
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨B, hB, rfl⟩, z, hz, h⟩
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      rw [content_add, hPm, add_sub_cancel_right, hPs] at h
      exact ⟨B, ⟨hB, w, hw, h⟩, rfl⟩
    · rintro ⟨B, ⟨hB, w, hw, h⟩, rfl⟩
      refine ⟨⟨B, hB, rfl⟩, w + u, mem_image_of_mem _ hw, ?_⟩
      rwa [content_add, hPm, add_sub_cancel_right, hPs]
  rw [hI, hfilter, prod_image (fun _ _ _ _ he => translate_injective u he)]
  unfold collarProduct
  apply prod_congr
  · ext A
    rfl
  · intro A _
    change SkewGluing.cellSchur A = SkewGluing.cellSchur (SkewGluing.translate u A)
    rw [SkewGluing.cellSchur_translate]



end SkewPeriodComparison.BoundaryResidueAncestry
