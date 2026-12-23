/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.ChainTransferTemplate
import SkewPeriodComparison.EmptyParentCross
import SkewPeriodComparison.EmptyParentBands
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The first two empty-composition layers

The first layer is the geometric hook specialization. For the second layer, a row operation on
the straight shape `(a,2,1^l)` leaves a single entry, with a hook as its complementary minor.
-/

noncomputable section

namespace SkewPeriodComparison.TwoLayers

open Finset MvPolynomial CornerGluing CornerGluing.MarkedInner
open ChainTransfer

local notation "hgen" => CornerGluing.hh

private abbrev second (n : ℕ) : Fin (n + 2) := (0 : Fin (n + 1)).succ

/-- The southwest-normalized straight diagram with positive, weakly decreasing row lengths. -/
def straightProfile {n : ℕ} (r : Fin (n + 1) → ℕ) (hr : ∀ i, 0 < r i)
    (hm : Antitone r) : Profile n where
  r := r
  g i := r i.succ - 1
  r_pos := hr
  g_lt_castSucc i := by
    have he := hm (show i.castSucc ≤ i.succ by
      change (i : ℕ) ≤ (i : ℕ) + 1
      omega)
    have h := hr i.succ
    omega
  g_lt_succ i := by have h := hr i.succ; omega

private theorem straight_zeta {n : ℕ} (r : Fin (n + 1) → ℕ) (hr : ∀ i, 0 < r i)
    (hm : Antitone r) (i : Fin (n + 1)) :
    (straightProfile r hr hm).zeta i = (n : ℤ) - (i : ℕ) := by
  induction i using Fin.reverseInduction with
  | last => simp only [Profile.zeta_last, Fin.val_last, sub_self]
  | cast j ih =>
      rw [Profile.zeta_castSucc, ih]
      have h := hr j.succ
      simp only [straightProfile, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      rw [Nat.cast_sub (show 1 ≤ r j.succ by omega), Nat.cast_one]
      ring

private theorem straight_matrix {n : ℕ} (r : Fin (n + 1) → ℕ) (hr : ∀ i, 0 < r i)
    (hm : Antitone r) :
    (straightProfile r hr hm).schur =
      (Matrix.of fun i j : Fin (n + 1) => hgen ((r i : ℤ) + (j : ℕ) - (i : ℕ))).det := by
  unfold Profile.schur
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp only [Matrix.of_apply, Profile.xi, straight_zeta]
  change hgen ((n : ℤ) - (i : ℕ) + r i - ((n : ℤ) - (j : ℕ))) = _
  apply congrArg hgen
  ring

section Matrix

variable {R : Type*} [CommRing R]

private theorem det_of_scaled_row {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (s : R) (h : M 0 = s • M (second n)) : M.det = 0 := by
  have he : M.updateRow 0 (M 0) = M := by ext i j; simp
  rw [← he, h, Matrix.det_updateRow_smul,
    Matrix.det_updateRow_eq_zero (Fin.succ_ne_zero (0 : Fin (n + 1))), mul_zero]

private theorem det_of_scaled_row_plus_entry {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (s t : R)
    (h : M 0 = s • M (second n) + fun j => if j = 0 then t else 0) :
    M.det = t * (M.submatrix Fin.succ Fin.succ).det := by
  classical
  let e (j : Fin (n + 2)) := if j = 0 then t else 0
  have he : M.updateRow 0 (M 0) = M := by ext i j; simp
  have hu : (M.updateRow 0 (M (second n))).det = 0 :=
    Matrix.det_updateRow_eq_zero (Fin.succ_ne_zero (0 : Fin (n + 1)))
  have hh : (M.updateRow 0 e).det = t * (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hminor : (M.updateRow 0 e).submatrix Fin.succ Fin.succ =
        M.submatrix Fin.succ Fin.succ := by
      ext i j
      simp [Matrix.submatrix_apply]
    simp [e, hminor]
  calc
    M.det = (M.updateRow 0 (s • M (second n) + e)).det := by rw [← h, he]
    _ = _ := by rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hu, mul_zero, zero_add, hh]

/-- Every straight nonhook vanishes at the geometric complete generators. -/
theorem straight_nonhook_specialization (φ : Lambda →+* R) (u : R)
    (hg : ∀ j : ℕ+, φ (X j) = u ^ ((j : ℕ) - 1))
    {n : ℕ} (r : Fin (n + 2) → ℕ) (hr : ∀ i, 0 < r i) (hm : Antitone r)
    (h : 2 ≤ r (second n)) : φ (straightProfile r hr hm).schur = 0 := by
  rw [straight_matrix, RingHom.map_det]
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
    Matrix.of fun i j => φ (hgen ((r i : ℤ) + (j : ℕ) - (i : ℕ)))
  change M.det = 0
  have h01 : r (second n) ≤ r 0 := hm (Fin.zero_le _)
  have hH (k : ℕ) (hk : 0 < k) : φ (hgen (k : ℤ)) = u ^ (k - 1) := by
    let j : ℕ+ := ⟨k, hk⟩
    exact (congrArg φ (hh_pnat j)).trans (hg j)
  apply det_of_scaled_row M (u ^ (r 0 + 1 - r (second n)))
  funext j
  have hfirst : ((r (0 : Fin (n + 2)) : ℤ) + (j : ℕ) - ((0 : Fin (n + 2)) : ℕ)) =
      ((r 0 + (j : ℕ) : ℕ) : ℤ) := by simp
  have hsecond : ((r (second n) : ℤ) + (j : ℕ) - (second n : ℕ)) =
      ((r (second n) + (j : ℕ) - 1 : ℕ) : ℤ) := by
    have hn : 1 ≤ r (second n) + (j : ℕ) := by omega
    rw [Nat.cast_sub hn, Nat.cast_add]
    rfl
  change φ (hgen _) = u ^ (r 0 + 1 - r (second n)) * φ (hgen _)
  rw [hfirst, hsecond, hH _ (by omega), hH _ (by omega), ← pow_add]
  congr 1
  omega

private def layerRows (a l : ℕ) (i : Fin (l + 2)) : ℕ :=
  if i.val = 0 then a else if i.val = 1 then 2 else 1

private theorem layerRows_pos {a l : ℕ} (ha : 2 ≤ a) (i : Fin (l + 2)) :
    0 < layerRows a l i := by
  unfold layerRows
  split_ifs <;> omega

private theorem layerRows_anti {a l : ℕ} (ha : 2 ≤ a) : Antitone (layerRows a l) := by
  intro i j hij
  change (i : ℕ) ≤ (j : ℕ) at hij
  unfold layerRows
  split_ifs <;> omega

/-- The straight shape `(a,2,1^l)` with one southeast interior cell. -/
def layerProfile (a l : ℕ) (ha : 2 ≤ a) : Profile (l + 1) :=
  straightProfile (layerRows a l) (layerRows_pos ha) (layerRows_anti ha)

private theorem layer_row_zero {a l : ℕ} (ha : 2 ≤ a) : (layerProfile a l ha).r 0 = a := by
  simp [layerProfile, straightProfile, layerRows]

private theorem layer_row_succ {a l : ℕ} (ha : 2 ≤ a) (i : Fin (l + 1)) :
    (layerProfile a l ha).r i.succ = (ChainTransfer.hookProfile (l + 2) l (by omega)).r i := by
  simp [layerProfile, straightProfile, layerRows, ChainTransfer.hookProfile]

end Matrix

private theorem straight_interior_count {n : ℕ} (r : Fin (n + 1) → ℕ) (hr : ∀ i, 0 < r i)
    (hm : Antitone r) :
    (diagramInterior (straightProfile r hr hm).cells).card = ∑ i : Fin n, (r i.succ - 1) := by
  let P := straightProfile r hr hm
  have hspan : span P.cells = r 0 + n := by
    rw [P.span_cells_eq_topVar]
    apply Nat.cast_injective (R := ℤ)
    rw [P.topVar_coe, Profile.xi, show P.zeta 0 = (n : ℤ) - (0 : ℕ) from
      straight_zeta r hr hm 0]
    change (n : ℤ) - 0 + (r 0 : ℤ) = ((r 0 + n : ℕ) : ℤ)
    push_cast
    ring
  have hCard := GluingCore.Profile.card_cells P.toGluing
  change P.cells.card = ∑ i, r i at hCard
  have hPart := card_eq_span_add_interior P.isSkew_cells
  rw [hspan, hCard, Fin.sum_univ_succ] at hPart
  have hs : (∑ i : Fin n, r i.succ) = ∑ i : Fin n, ((r i.succ - 1) + 1) :=
    sum_congr rfl fun i _ => (Nat.sub_add_cancel (hr i.succ)).symm
  have hun : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
  rw [hs, sum_add_distrib, hun] at hPart
  change (diagramInterior P.cells).card = _
  omega

/-- Among positive-weight straight shapes, the empty-interior shapes are precisely the hooks. -/
theorem straight_of_empty_interior {n : ℕ} (r : Fin (n + 1) → ℕ) (hr : ∀ i, 0 < r i)
    (hm : Antitone r) (h : (diagramInterior (straightProfile r hr hm).cells).card = 0) :
    straightProfile r hr hm = ChainTransfer.hookProfile (r 0 + n) n (by have := hr 0; omega) := by
  rw [straight_interior_count] at h
  have htail (i : Fin n) : r i.succ = 1 := by
    have he := single_le_sum (f := fun j : Fin n => r j.succ - 1)
      (fun j _ => Nat.zero_le _) (mem_univ i)
    rw [h] at he
    have := hr i.succ
    omega
  apply Profile.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [straightProfile, ChainTransfer.hookProfile]
    · simp [straightProfile, ChainTransfer.hookProfile, htail]
  · funext i
    exact (congrArg (· - 1) (htail i)).trans rfl

/-- A straight shape with one interior cell is exactly `(a,2,1^l)`. -/
theorem straight_of_one_interior {l : ℕ} (r : Fin (l + 2) → ℕ)
    (hr : ∀ i, 0 < r i) (hm : Antitone r)
    (h : (diagramInterior (straightProfile r hr hm).cells).card = 1) :
    ∃ ha : 2 ≤ r 0, straightProfile r hr hm = layerProfile (r 0) l ha := by
  rw [straight_interior_count] at h
  have hle (i : Fin (l + 1)) : r i.succ - 1 ≤ 1 := by
    exact (single_le_sum (f := fun j : Fin (l + 1) => r j.succ - 1)
      (fun j _ => Nat.zero_le _) (mem_univ i)).trans (le_of_eq h)
  have hsecond' : r (second l) = 2 := by
    have hs := hle 0
    have hp := hr (second l)
    change r (second l) - 1 ≤ 1 at hs
    by_contra hn
    have hOne : r (second l) = 1 := by omega
    have hzero : ∑ i : Fin (l + 1), (r i.succ - 1) = 0 := by
      apply sum_eq_zero
      intro i _
      have he := hm (show second l ≤ i.succ by
        change 0 + 1 ≤ (i : ℕ) + 1
        omega)
      omega
    omega
  have ha : 2 ≤ r 0 := by
    have hs := hm (Fin.zero_le (second l))
    rwa [hsecond'] at hs
  have htail (i : Fin l) : r i.succ.succ = 1 := by
    rw [Fin.sum_univ_succ, show r ((0 : Fin (l + 1)).succ) = 2 from hsecond'] at h
    have he := single_le_sum (f := fun j : Fin l => r j.succ.succ - 1)
      (fun j _ => Nat.zero_le _) (mem_univ i)
    have := hr i.succ.succ
    omega
  have hrEq : r = layerRows (r 0) l := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [layerRows]
    · simpa only [layerRows, Fin.val_succ, Fin.val_zero, zero_add, one_ne_zero, ite_false,
        ite_true] using hsecond'
    · have he : (k.succ.succ : ℕ) ≠ 0 ∧ (k.succ.succ : ℕ) ≠ 1 := by
        simp only [Fin.val_succ]
        omega
      simpa only [layerRows, ite_eq_right he.1, ite_eq_right he.2] using htail k
  exact ⟨ha, Profile.ext hrEq (congrArg (fun g (i : Fin (l + 1)) => g i.succ - 1) hrEq)⟩

section Matrix

variable {R : Type*} [CommRing R]

/-- Exact reduction of the second-layer determinant at a normalized geometric tail. The
complementary minor is the actual hook `(2,1^l)`, before taking any further residue. -/
theorem layer_factor (φ : Lambda →+* R) (u v : R)
    (h₁ : φ (X (1 : ℕ+)) = 1)
    (hTail : ∀ j : ℕ+, 2 ≤ (j : ℕ) → φ (X j) = u * v ^ ((j : ℕ) - 2))
    {a l : ℕ} (ha : 2 ≤ a) :
    φ (layerProfile a l ha).schur = v ^ (a - 2) * (u - v) *
      φ (ChainTransfer.hookProfile (l + 2) l (by omega)).schur := by
  let P := layerProfile a l ha
  let Q := ChainTransfer.hookProfile (l + 2) l (by omega)
  let M : Matrix (Fin (l + 2)) (Fin (l + 2)) R :=
    Matrix.of fun i j => φ (hgen ((P.r i : ℤ) + (j : ℕ) - (i : ℕ)))
  have hM : φ P.schur = M.det := by
    rw [show P.schur = _ from straight_matrix (layerRows a l) (layerRows_pos ha)
      (layerRows_anti ha), RingHom.map_det]
    rfl
  have hQ : φ Q.schur = (M.submatrix Fin.succ Fin.succ).det := by
    let r (i : Fin (l + 1)) := Q.r i
    have hr (i : Fin (l + 1)) : 0 < r i := Q.r_pos i
    have hm : Antitone r := by
      intro i j hij
      by_cases hi : i = 0
      · simp only [r, Q, ChainTransfer.hookProfile, hi, ite_true, add_tsub_cancel_left]
        split_ifs <;> omega
      · have hj : j ≠ 0 := fun h => hi (by simpa [h] using hij)
        simp [r, Q, ChainTransfer.hookProfile, hi, hj]
    have hsame : straightProfile r hr hm = Q := by
      apply Profile.ext rfl
      funext i
      simp [r, Q, straightProfile, ChainTransfer.hookProfile, Fin.succ_ne_zero]
    rw [← hsame, straight_matrix, RingHom.map_det]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    change φ (hgen ((Q.r i : ℤ) + (j : ℕ) - (i : ℕ))) =
      φ (hgen ((P.r i.succ : ℤ) + (j.succ : ℕ) - (i.succ : ℕ)))
    rw [show P.r i.succ = Q.r i from layer_row_succ ha i]
    apply congrArg (fun z => φ (hgen z))
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hH (n : ℕ) (hn : 2 ≤ n) : φ (hgen (n : ℤ)) = u * v ^ (n - 2) := by
    let j : ℕ+ := ⟨n, by omega⟩
    exact (congrArg φ (hh_pnat j)).trans (hTail j hn)
  have hOne : φ (hgen 1) = 1 := (congrArg φ (hh_pnat (1 : ℕ+))).trans h₁
  have hP₀ : P.r 0 = a := layer_row_zero ha
  have hP₁ : P.r (second l) = 2 := by
    simp [P, layerProfile, straightProfile, layerRows, second]
  rw [hM, hQ]
  apply det_of_scaled_row_plus_entry M (v ^ (a - 1))
  funext j
  change φ (hgen _) = v ^ (a - 1) * φ (hgen _) + if j = 0 then _ else 0
  simp only [hP₀, hP₁, second, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
    zero_add, Nat.cast_one, sub_zero]
  by_cases hj : j = 0
  · subst j
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, ite_true]
    rw [hH a ha, show ((2 : ℕ) : ℤ) - 1 = 1 by decide, hOne,
      show a - 1 = (a - 2) + 1 by omega, pow_succ]
    ring
  · have hj' : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
    rw [ite_eq_right hj, add_zero,
      show (a : ℤ) + (j : ℕ) = ((a + (j : ℕ) : ℕ) : ℤ) by simp,
      show ((2 : ℕ) : ℤ) + (j : ℕ) - 1 = (((j : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
      hH _ (by omega), hH _ (by omega)]
    rw [show a + (j : ℕ) - 2 = (a - 1) + ((j : ℕ) + 1 - 2) by omega, pow_add]
    ring

end Matrix

section ActualRows

private theorem rowSchur_one {η : MarkedInner} (hη : η.IsLegal) :
    η.rowSchur hη 1 = cellSchur η.E hη.1.1.1 :=
  cellSchur_congr ((η.compose_horizontalRow (by decide : 1 ≤ (1 : ℕ))).trans rowCopies_one) _ _

/-- The actual image of a connected profile contains its full interior power. -/
theorem empty_profile_image {η : MarkedInner} (hη : η.IsLegalEmpty)
    {n : ℕ} (P : Profile n) :
    ∃ s : ℕ, η.modifiedCompositionMap hη.1 P.schur =
      (-1 : Lambda) ^ s *
        (cellSchur (diagramInterior η.E) hη.1.1.1.1.interior ^
          (diagramInterior P.cells).card *
          cellSchur (η.compose P.cells) (hη.1.connected_compose P.isConnectedSkew_cells).1) := by
  obtain ⟨s, hs⟩ := modified_map hη.1 P.isConnectedSkew_cells
  rw [cellSchur_cells] at hs
  have he : ¬ η.W.Nonempty := by simp [hη.2]
  simp only [normalA, normalB, normalC, dite_eq_right he, one_pow, one_mul] at hs
  rw [card_eq_span_add_interior P.isSkew_cells, Nat.add_sub_cancel_left] at hs
  exact ⟨s, hs⟩

/-- Interior area bounds the corner-power divisibility of the actual Schur image. -/
theorem empty_profile_power_dvd {η : MarkedInner} (hη : η.IsLegalEmpty)
    {n e : ℕ} (P : Profile n) (he : e ≤ (diagramInterior P.cells).card) :
    (cellSchur (diagramInterior η.E) hη.1.1.1.1.interior) ^ e ∣
      η.modifiedCompositionMap hη.1 P.schur := by
  obtain ⟨s, hs⟩ := empty_profile_image hη P
  rw [hs]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ he) _) _

/-- Every finite Schur sum supported on shapes with at least `e` interior cells has
image divisible by the `e`th corner power. -/
theorem empty_schur_sum_power_dvd {η : MarkedInner} (hη : η.IsLegalEmpty)
    {ι : Type*} (I : Finset ι) (P : ι → Σ n : ℕ, Profile n) (c : ι → ℚ)
    {e : ℕ} (he : ∀ i ∈ I, e ≤ (diagramInterior (P i).2.cells).card) :
    (cellSchur (diagramInterior η.E) hη.1.1.1.1.interior) ^ e ∣
      η.modifiedCompositionMap hη.1 (∑ i ∈ I, MvPolynomial.C (c i) * (P i).2.schur) := by
  rw [map_sum]
  apply dvd_sum
  intro i hi
  rw [map_mul]
  exact dvd_mul_of_dvd_right (empty_profile_power_dvd hη (P i).2 (he i hi)) _

private def twoRowLengths (k m : ℕ) (i : Fin 2) : ℕ := if i = 0 then k + m else m

private theorem twoRowLengths_pos {k m : ℕ} (hm : 2 ≤ m) (i : Fin 2) :
    0 < twoRowLengths k m i := by
  unfold twoRowLengths
  split_ifs <;> omega

private theorem twoRowLengths_anti (k m : ℕ) : Antitone (twoRowLengths k m) := by
  intro i j hij
  by_cases hi : i = 0
  · simp only [twoRowLengths, hi, ite_true]
    split_ifs <;> omega
  · have hj : j ≠ 0 := fun e => hi (by simpa [e] using hij)
    simp [twoRowLengths, hi, hj]

private def twoRow (k m : ℕ) (hm : 2 ≤ m) : Profile 1 :=
  straightProfile (twoRowLengths k m) (twoRowLengths_pos hm) (twoRowLengths_anti k m)

private theorem twoRow_zeta_zero (k m : ℕ) (hm : 2 ≤ m) : (twoRow k m hm).zeta 0 = 1 :=
  (straight_zeta (twoRowLengths k m) (twoRowLengths_pos hm) (twoRowLengths_anti k m) 0).trans rfl

private theorem twoRow_gap_count (k m : ℕ) (hm : 2 ≤ m) :
    (diagramInterior (twoRow k m hm).cells).card = m - 1 := by
  let P := twoRow k m hm
  have hz : P.zeta 0 = 1 := twoRow_zeta_zero k m hm
  have hx : P.xi 1 = (m : ℤ) := by
    rw [Profile.xi, show (1 : Fin 2) = Fin.last 1 by decide, P.zeta_last]
    simp [P, twoRow, straightProfile, twoRowLengths]
  rw [Profile.interior_cells_eq_minorCells]
  change P.minorCells.card = _
  have hu : (univ : Finset (Fin 1)) = {0} := by decide
  unfold Profile.minorCells
  rw [hu, singleton_biUnion, show (0 : Fin 1).castSucc = (0 : Fin 2) by decide,
    show (0 : Fin 1).succ = (1 : Fin 2) by decide]
  change ((Ico (P.zeta 0 + 0) (P.xi 1 + 0)).image (fun b : ℤ => ((0 : ℤ), b))).card = _
  have hinj : Function.Injective (fun b : ℤ => ((0 : ℤ), b)) :=
    fun _ _ hh => congrArg Prod.snd hh
  rw [hz, hx, add_zero, add_zero, card_image_of_injective _ hinj, Int.card_Ico]
  omega

private theorem twoRow_schur (k m : ℕ) (hm : 2 ≤ m) :
    (twoRow k m hm).schur =
      X (⟨k + m, by omega⟩ : ℕ+) * X (⟨m, by omega⟩ : ℕ+) -
      X (⟨k + m + 1, by omega⟩ : ℕ+) * X (⟨m - 1, by omega⟩ : ℕ+) := by
  rw [show (twoRow k m hm).schur = _ from straight_matrix (twoRowLengths k m)
    (twoRowLengths_pos hm) (twoRowLengths_anti k m), Matrix.det_fin_two]
  change hgen ((↑(k + m) : ℤ) + 0 - 0) * hgen ((m : ℤ) + 1 - 1) -
    hgen ((↑(k + m) : ℤ) + 1 - 0) * hgen ((m : ℤ) + 0 - 1) = _
  simp only [add_zero, sub_zero, add_sub_cancel_right]
  have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  rw [show (↑(k + m) : ℤ) + 1 = (↑(k + m + 1) : ℤ) by push_cast; rfl, ← hcast]
  have hH (j : ℕ) (hj : 0 < j) : hgen (j : ℤ) = X (⟨j, hj⟩ : ℕ+) :=
    hh_pnat ⟨j, hj⟩
  rw [hH (k + m) (by omega), hH m (by omega), hH (k + m + 1) (by omega),
    hH (m - 1) (by omega)]
  rfl

/-- The actual two-row determinant of lengths `k+m,m` has exactly `m-1` interior cells.
For `m=2` this is the first-layer recurrence; for `m=3` it is the second-layer recurrence. -/
theorem empty_two_row_identity {η : MarkedInner} (hη : η.IsLegalEmpty) (k m : ℕ)
    (hm : 2 ≤ m) :
    let β := η.rowSchur hη.1
    let K := cellSchur (diagramInterior η.E) hη.1.1.1.1.interior
    ∃ s : ℕ, ∃ C : Diagram, ∃ hC : IsConnectedSkew C,
      β ⟨k + m, by omega⟩ * β ⟨m, by omega⟩ -
        β ⟨k + m + 1, by omega⟩ * β ⟨m - 1, by omega⟩ =
          (-1 : Lambda) ^ s * (K ^ (m - 1) * cellSchur C hC.1) ∧
      (span C : ℤ) = ((k + m + 1 : ℕ) : ℤ) * η.period := by
  let P := twoRow k m hm
  let Φ := η.modifiedCompositionMap hη.1
  have he : ¬ η.W.Nonempty := by simp [hη.2]
  have hβ (j : ℕ+) : Φ (X j) = η.rowSchur hη.1 j := by
    rw [modified_map_generator]
    simp only [normalA, dite_eq_right he, one_pow, one_mul]
  let i : ℕ+ := ⟨k + m, by omega⟩
  let j : ℕ+ := ⟨m, by omega⟩
  let i' : ℕ+ := ⟨k + m + 1, by omega⟩
  let j' : ℕ+ := ⟨m - 1, by omega⟩
  have hprod (a b : ℕ+) : Φ (X a * X b) = η.rowSchur hη.1 a * η.rowSchur hη.1 b :=
    (map_mul Φ _ _).trans (congrArg₂ (· * ·) (hβ a) (hβ b))
  have hmap : Φ (X i * X j - X i' * X j') =
      η.rowSchur hη.1 i * η.rowSchur hη.1 j - η.rowSchur hη.1 i' * η.rowSchur hη.1 j' :=
    (map_sub Φ _ _).trans (congrArg₂ (· - ·) (hprod i j) (hprod i' j'))
  obtain ⟨s, hs⟩ := empty_profile_image hη P
  change Φ P.schur = _ at hs
  rw [show P.schur = X i * X j - X i' * X j' from twoRow_schur k m hm, hmap,
    show (diagramInterior P.cells).card = m - 1 from twoRow_gap_count k m hm] at hs
  have hC := hη.1.connected_compose P.isConnectedSkew_cells
  refine ⟨s, η.compose P.cells, hC, hs, ?_⟩
  have hSpan : span P.cells = k + m + 1 := by
    rw [P.span_cells_eq_topVar]
    apply Nat.cast_injective (R := ℤ)
    rw [P.topVar_coe, Profile.xi]
    have hz : P.zeta 0 = 1 := twoRow_zeta_zero k m hm
    rw [hz]
    change 1 + (↑(k + m) : ℤ) = _
    push_cast
    ring
  have h := MarkedInner.span_compose P.isConnectedSkew_cells hη.1
  have hw : (η.width : ℤ) = 0 := hη.width_zero
  rw [hSpan, hw, add_zero] at h
  exact h

/-- The literal empty composition of a hook evaluated modulo the corner, in any target in
which the inner is a unit. Its `u` is the normalized value of the actual row of length two. -/
theorem actual_hook_evaluation {R : Type*} [CommRing R] (φ : Lambda →+* R)
    {η : MarkedInner} (hη : η.IsLegalEmpty) (f : Rˣ)
    (hf : (f : R) = φ (cellSchur η.E hη.1.1.1.1))
    (hK : φ (cellSchur (diagramInterior η.E) hη.1.1.1.1.interior) = 0)
    {J l : ℕ} (hl : l < J) :
    let u := φ (η.rowSchur hη.1 2) * (↑f⁻¹ : R) ^ 2
    φ (η.modifiedCompositionMap hη.1 (ChainTransfer.hookProfile J l hl).schur) =
      (f : R) ^ J * u ^ (J - 1 - l) * (1 - u) ^ l := by
  let Φ := η.modifiedCompositionMap hη.1
  let u := φ (η.rowSchur hη.1 2) * (↑f⁻¹ : R) ^ 2
  let ψ := φ.comp Φ.toRingHom
  have he : ¬ η.W.Nonempty := by simp [hη.2]
  have hg (j : ℕ+) : ψ (X j) = (f : R) ^ (j : ℕ) * u ^ ((j : ℕ) - 1) := by
    have h := map_dvd φ (SquareCapRoot.empty_row_generator_congruence hη j)
    simp only [hK, zero_dvd_iff, map_mul, map_sub, map_pow, ← hf, sub_eq_zero] at h
    let m := (j : ℕ) - 1
    have he₁ : (f : R) ^ (2 * m) * (↑f⁻¹ : R) ^ (2 * m) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    change φ (Φ (X j)) = _
    rw [modified_map_generator, normalA, dite_eq_right he, one_pow, one_mul]
    calc
      _ = (φ (η.rowSchur hη.1 j) * (f : R) ^ (2 * m)) * (↑f⁻¹ : R) ^ (2 * m) := by
        rw [mul_assoc, he₁, mul_one]
      _ = _ := by rw [h]; simp only [u, m, mul_pow, ← pow_mul, mul_assoc]
  exact hook_specialization ψ f u hg hl

/-- The row value scaled by the inverse of its full degree in the inner. -/
def normalizedRow {R : Type*} [CommRing R] (φ : Lambda →+* R) {η : MarkedInner}
    (hη : η.IsLegal) (f : Rˣ) (j : ℕ+) : R :=
  φ (η.rowSchur hη j) * (↑f⁻¹ : R) ^ (j : ℕ)

/-- Modulo the square of the actual corner, the normalized rows from size two onward form a
geometric tail. Only the normalized row of length two is inverted. -/
theorem actual_second_tail {R : Type*} [CommRing R] (φ : Lambda →+* R)
    {η : MarkedInner} (hη : η.IsLegalEmpty) (f u : Rˣ)
    (hu : (u : R) = normalizedRow φ hη.1 f 2)
    (hK : φ (cellSchur (diagramInterior η.E) hη.1.1.1.1.interior) ^ 2 = 0)
    (j : ℕ+) (hj : 2 ≤ (j : ℕ)) :
    let v := normalizedRow φ hη.1 f 3 * (↑u⁻¹ : R)
    normalizedRow φ hη.1 f j = (u : R) * v ^ ((j : ℕ) - 2) := by
  let a := normalizedRow φ hη.1 f
  let v := a 3 * (↑u⁻¹ : R)
  have hrec (k : ℕ) : a ⟨k + 2, by omega⟩ * a 3 = a ⟨k + 3, by omega⟩ * a 2 := by
    cases k with
    | zero => exact mul_comm _ _
    | succ k =>
      obtain ⟨s, C, hC, he, -⟩ := empty_two_row_identity hη k 3 (by decide)
      have hh := congrArg φ he
      simp only [map_sub, map_mul, map_pow, show (3 : ℕ) - 1 = 2 by decide,
        hK, zero_mul, mul_zero, sub_eq_zero] at hh
      change (φ (η.rowSchur hη.1 ⟨k + 3, by omega⟩) * (↑f⁻¹ : R) ^ (k + 3)) *
          (φ (η.rowSchur hη.1 3) * (↑f⁻¹ : R) ^ 3) =
        (φ (η.rowSchur hη.1 ⟨k + 4, by omega⟩) * (↑f⁻¹ : R) ^ (k + 4)) *
          (φ (η.rowSchur hη.1 2) * (↑f⁻¹ : R) ^ 2)
      calc
        _ = (φ (η.rowSchur hη.1 ⟨k + 3, by omega⟩) * φ (η.rowSchur hη.1 3)) *
            (↑f⁻¹ : R) ^ (k + 6) := by rw [show k + 6 = k + 3 + 3 by omega, pow_add]; ring
        _ = (φ (η.rowSchur hη.1 ⟨k + 4, by omega⟩) * φ (η.rowSchur hη.1 2)) *
            (↑f⁻¹ : R) ^ (k + 6) := congrArg (· * (↑f⁻¹ : R) ^ (k + 6)) hh
        _ = _ := by rw [show k + 6 = k + 4 + 2 by omega, pow_add]; ring
  have hstep (k : ℕ) : a ⟨k + 3, by omega⟩ = a ⟨k + 2, by omega⟩ * v := by
    have h := congrArg (· * (↑u⁻¹ : R)) (hrec k).symm
    change a ⟨k + 3, by omega⟩ * a 2 * (↑u⁻¹ : R) =
      a ⟨k + 2, by omega⟩ * a 3 * (↑u⁻¹ : R) at h
    rw [← show (u : R) = a 2 from hu, mul_assoc, Units.mul_inv, mul_one, mul_assoc] at h
    exact h
  have ht (k : ℕ) : a ⟨k + 2, by omega⟩ = (u : R) * v ^ k := by
    induction k with
    | zero => simpa using hu.symm
    | succ k ih =>
      change a ⟨k + 3, by omega⟩ = (u : R) * v ^ (k + 1)
      rw [hstep, ih, pow_succ, mul_assoc]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
  have hj' : j = (⟨k + 2, by omega⟩ : ℕ+) := Subtype.ext (hk.trans (Nat.add_comm _ _))
  change a j = (u : R) * v ^ ((j : ℕ) - 2)
  rw [hj']
  change a ⟨k + 2, by omega⟩ = (u : R) * v ^ (k + 2 - 2)
  rw [Nat.add_sub_cancel]
  exact ht k

end ActualRows

open TrivSqZeroExt

/-- The actual normalized second-layer determinant is a hook times `u-v`, after reducing
modulo the square of the full corner. -/
theorem actual_second_layer_factor {R : Type*} [CommRing R] [Algebra ℚ R]
    (φ : Lambda →+* R) {η : MarkedInner} (hη : η.IsLegalEmpty) (f u : Rˣ)
    (hf : (f : R) = φ (cellSchur η.E hη.1.1.1.1))
    (hu : (u : R) = normalizedRow φ hη.1 f 2)
    (hK : φ (cellSchur (diagramInterior η.E) hη.1.1.1.1.interior) ^ 2 = 0)
    {a l : ℕ} (ha : 2 ≤ a) :
    let Ψ := MvPolynomial.aeval (normalizedRow φ hη.1 f)
    let v := normalizedRow φ hη.1 f 3 * (↑u⁻¹ : R)
    Ψ (layerProfile a l ha).schur = v ^ (a - 2) * ((u : R) - v) *
      Ψ (ChainTransfer.hookProfile (l + 2) l (by omega)).schur := by
  let Ψ : Lambda →ₐ[ℚ] R := MvPolynomial.aeval (normalizedRow φ hη.1 f)
  let v := normalizedRow φ hη.1 f 3 * (↑u⁻¹ : R)
  have h₁ : Ψ.toRingHom (X (1 : ℕ+)) = 1 := by
    change Ψ (X (1 : ℕ+)) = 1
    rw [MvPolynomial.aeval_X, normalizedRow, rowSchur_one, ← hf]
    change (f : R) * (↑f⁻¹ : R) ^ 1 = 1
    exact (by simpa only [pow_one] using Units.mul_inv f)
  apply layer_factor Ψ.toRingHom u v h₁ _ ha
  intro j hj
  change Ψ (X j) = _
  rw [MvPolynomial.aeval_X]
  exact actual_second_tail φ hη f u hu hK j hj

/-- First-order Schur evaluation works in any square-zero thickening, not only dual numbers
over a field. The complementary hook is evaluated modulo `ε` before multiplying by `ε`. -/
theorem layer_square_zero {R : Type*} [CommRing R] (φ : Lambda →+* R)
    (u : Rˣ) (ε : R) (hε : ε * ε = 0) (h₁ : φ (X (1 : ℕ+)) = 1)
    (hTail : ∀ j : ℕ+, 2 ≤ (j : ℕ) →
      φ (X j) = (u : R) * ((u : R) + ε * (↑u⁻¹ : R)) ^ ((j : ℕ) - 2))
    {a l : ℕ} (ha : 2 ≤ a) :
    φ (layerProfile a l ha).schur = -ε * ((u : R) ^ (a - 2) * (1 - (u : R)) ^ l) := by
  let v : R := (u : R) + ε * (↑u⁻¹ : R)
  let H := (ChainTransfer.hookProfile (l + 2) l (by omega)).schur
  let I := Ideal.span ({ε} : Set R)
  let q := Ideal.Quotient.mk I
  have hqε : q ε = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hqv : q v = q u := by simp only [v, map_add, map_mul, hqε, zero_mul, add_zero]
  have hg (j : ℕ+) : (q.comp φ) (X j) =
      (1 : R ⧸ I) ^ (j : ℕ) * q (u : R) ^ ((j : ℕ) - 1) := by
    change q (φ (X j)) = _
    by_cases hj : (j : ℕ) = 1
    · have he : j = (1 : ℕ+) := Subtype.ext hj
      subst j
      rw [h₁, map_one]
      simp
    · have hj₂ : 2 ≤ (j : ℕ) := by have := j.pos; omega
      have he := hTail j hj₂
      change φ (X j) = (u : R) * v ^ ((j : ℕ) - 2) at he
      rw [he, map_mul, map_pow, hqv, one_pow, one_mul, ← pow_succ',
        show (j : ℕ) - 2 + 1 = (j : ℕ) - 1 by omega]
  have hh := hook_specialization (q.comp φ) (1 : R ⧸ I) (q u) hg (by omega : l < l + 2)
  have hH : q (φ H) = q ((u : R) * (1 - (u : R)) ^ l) := by
    change q (φ H) = _ at hh
    simpa only [map_mul, map_pow, map_sub, map_one, one_pow, one_mul,
      show l + 2 - 1 - l = 1 by omega, pow_one] using hh
  have hdiv : ε ∣ v ^ (a - 2) * φ H -
      ((u : R) ^ (a - 2) * ((u : R) * (1 - (u : R)) ^ l)) := by
    have hh' : q (v ^ (a - 2) * φ H) = q ((u : R) ^ (a - 2) *
        ((u : R) * (1 - (u : R)) ^ l)) := by
      simp only [map_mul, map_pow, hqv, hH, map_sub, map_one]
    exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mp hh')
  obtain ⟨z, hz⟩ := hdiv
  have he : ε * (v ^ (a - 2) * φ H) =
      ε * ((u : R) ^ (a - 2) * ((u : R) * (1 - (u : R)) ^ l)) := by
    apply sub_eq_zero.mp
    rw [← mul_sub, hz, ← mul_assoc, hε, zero_mul]
  calc
    φ (layerProfile a l ha).schur = v ^ (a - 2) * ((u : R) - v) * φ H :=
      layer_factor φ u v h₁ hTail ha
    _ = -(↑u⁻¹ : R) * (ε * (v ^ (a - 2) * φ H)) := by dsimp [v]; ring
    _ = _ := by
      rw [he]
      calc
        _ = -ε * ((u : R) ^ (a - 2) * ((↑u⁻¹ : R) * (u : R)) * (1 - (u : R)) ^ l) := by
          ring
        _ = _ := by rw [Units.inv_mul, mul_one]

private theorem normalized_error_cleared {R : Type*} [CommRing R] (φ : Lambda →+* R)
    {η : MarkedInner} (hη : η.IsLegalEmpty) (f u : Rˣ)
    (hf : (f : R) = φ (cellSchur η.E hη.1.1.1.1))
    (hu : (u : R) = normalizedRow φ hη.1 f 2) :
    let β := η.rowSchur hη.1
    normalizedRow φ hη.1 f 3 - (u : R) ^ 2 =
      -(φ (β 2 * β 2 - β 3 * β 1)) * (↑f⁻¹ : R) ^ 4 := by
  let β := η.rowSchur hη.1
  have hf₁ : (f : R) = φ (β 1) := hf.trans (congrArg φ (rowSchur_one hη.1)).symm
  change normalizedRow φ hη.1 f 3 - (u : R) ^ 2 = _
  simp only [hu, normalizedRow, map_mul, map_sub, mul_pow, ← pow_mul]
  change φ (β 3) * (↑f⁻¹ : R) ^ 3 - (φ (β 2) ^ 2 * (↑f⁻¹ : R) ^ 4) =
    -(φ (β 2) * φ (β 2) - φ (β 3) * φ (β 1)) * (↑f⁻¹ : R) ^ 4
  rw [← hf₁]
  have he : (f : R) * (↑f⁻¹ : R) ^ 4 = (↑f⁻¹ : R) ^ 3 := by
    rw [show (4 : ℕ) = 1 + 3 by decide, pow_add, pow_one, ← mul_assoc, Units.mul_inv, one_mul]
  calc
    _ = -(φ (β 2) * φ (β 2)) * (↑f⁻¹ : R) ^ 4 +
        φ (β 3) * ((f : R) * (↑f⁻¹ : R) ^ 4) := by rw [he]; ring
    _ = _ := by ring

set_option maxHeartbeats 800000 in -- Transport all four actual row values before cancellation.
/-- The first correction for the actual normalized generators, reduced modulo `K²`. -/
theorem actual_second_layer_coefficient {R : Type*} [CommRing R] [Algebra ℚ R]
    (φ : Lambda →+* R) {η : MarkedInner} (hη : η.IsLegalEmpty) (f u : Rˣ)
    (hf : (f : R) = φ (cellSchur η.E hη.1.1.1.1))
    (hu : (u : R) = normalizedRow φ hη.1 f 2)
    (hK : φ (cellSchur (diagramInterior η.E) hη.1.1.1.1.interior) ^ 2 = 0)
    {a l : ℕ} (ha : 2 ≤ a) :
    let Ψ := MvPolynomial.aeval (normalizedRow φ hη.1 f)
    let ε := normalizedRow φ hη.1 f 3 - (u : R) ^ 2
    Ψ (layerProfile a l ha).schur = -ε * ((u : R) ^ (a - 2) * (1 - (u : R)) ^ l) := by
  let β := η.rowSchur hη.1
  let K := cellSchur (diagramInterior η.E) hη.1.1.1.1.interior
  let Ψ : Lambda →ₐ[ℚ] R := MvPolynomial.aeval (normalizedRow φ hη.1 f)
  let ε := normalizedRow φ hη.1 f 3 - (u : R) ^ 2
  have hErr : ε = -(φ (β 2 * β 2 - β 3 * β 1)) * (↑f⁻¹ : R) ^ 4 :=
    normalized_error_cleared φ hη f u hf hu
  obtain ⟨s, C, hC, hS, -⟩ := empty_two_row_identity hη 0 2 (by decide)
  have hpoly : β 2 * β 2 - β 3 * β 1 = (-1 : Lambda) ^ s * (K * cellSchur C hC.1) := by
    change β 2 * β 2 - β 3 * β 1 = (-1 : Lambda) ^ s * (K ^ 1 * cellSchur C hC.1) at hS
    rw [pow_one] at hS
    exact hS
  have hε : ε * ε = 0 := by
    rw [hErr, hpoly, map_mul, map_mul]
    calc
      _ = φ K ^ 2 * (φ ((-1 : Lambda) ^ s) * φ (cellSchur C hC.1) *
          (↑f⁻¹ : R) ^ 4) ^ 2 := by ring
      _ = _ := by rw [hK, zero_mul]
  have hV : normalizedRow φ hη.1 f 3 * (↑u⁻¹ : R) = (u : R) + ε * (↑u⁻¹ : R) := by
    change normalizedRow φ hη.1 f 3 * (↑u⁻¹ : R) = (u : R) +
      (normalizedRow φ hη.1 f 3 - (u : R) ^ 2) * (↑u⁻¹ : R)
    rw [sub_mul, pow_two, mul_assoc (u : R), Units.mul_inv, mul_one]
    ring
  have h₁ : Ψ.toRingHom (X (1 : ℕ+)) = 1 := by
    change Ψ (X (1 : ℕ+)) = 1
    rw [MvPolynomial.aeval_X, normalizedRow, rowSchur_one, ← hf]
    change (f : R) * (↑f⁻¹ : R) ^ 1 = 1
    simpa only [pow_one] using Units.mul_inv f
  apply layer_square_zero Ψ.toRingHom u ε hε h₁ _ ha
  intro j hj
  change Ψ (X j) = _
  rw [MvPolynomial.aeval_X, ← hV]
  exact actual_second_tail φ hη f u hu hK j hj

private theorem normalized_weight_evaluation {R : Type*} [CommRing R] [Algebra ℚ R]
    (φ : Lambda →+* R) {η : MarkedInner} (hη : η.IsLegalEmpty) (f : Rˣ)
    {P : Lambda} {J : ℕ}
    (hP : P.IsWeightedHomogeneous (fun i : ℕ+ => (i : ℕ)) J) :
    φ (η.modifiedCompositionMap hη.1 P) =
      (f : R) ^ J * MvPolynomial.aeval (normalizedRow φ hη.1 f) P := by
  let A := φ.toRatAlgHom.comp (η.modifiedCompositionMap hη.1)
  let y := normalizedRow φ hη.1 f
  have hA : A = MvPolynomial.aeval (fun i : ℕ+ => (f : R) ^ (i : ℕ) * y i) := by
    apply MvPolynomial.algHom_ext
    intro j
    change φ (η.modifiedCompositionMap hη.1 (X j)) =
      MvPolynomial.aeval (fun i : ℕ+ => (f : R) ^ (i : ℕ) * y i) (X j)
    have hW : ¬ η.W.Nonempty := by simp [hη.2]
    rw [modified_map_generator, normalA, dite_eq_right hW, one_pow, one_mul, MvPolynomial.aeval_X]
    symm
    calc
      _ = φ (η.rowSchur hη.1 j) * ((f : R) ^ (j : ℕ) * (↑f⁻¹ : R) ^ (j : ℕ)) := by
        dsimp only [y, normalizedRow]
        ring
      _ = _ := by rw [← mul_pow, Units.mul_inv, one_pow, mul_one]
  change A P = _
  rw [hA]
  change MvPolynomial.aeval (fun i : ℕ+ => (f : R) ^ (i : ℕ) * y i) P =
    (f : R) ^ J * MvPolynomial.aeval y P
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP (MvPolynomial.mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial]
  simp only [Finsupp.prod, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← he]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [show (∑ j ∈ d.support, (j : ℕ) * d j) = ∑ j ∈ d.support, d j * (j : ℕ) by
    exact sum_congr rfl fun j _ => Nat.mul_comm _ _]
  ring

private theorem layer_weight {a l : ℕ} (ha : 2 ≤ a) :
    ((layerProfile a l ha).schur).IsWeightedHomogeneous (fun i : ℕ+ => (i : ℕ)) (a + l + 2) := by
  let P := layerProfile a l ha
  have hCard := GluingCore.Profile.card_cells P.toGluing
  change P.cells.card = ∑ i, P.r i at hCard
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hCard
  have hP₀ : P.r 0 = a := layer_row_zero ha
  have hP₁ : P.r ((0 : Fin (l + 1)).succ) = 2 := by
    simp [P, layerProfile, straightProfile, layerRows]
  have hP₂ (i : Fin l) : P.r i.succ.succ = 1 := by
    have hi : (i.succ.succ : ℕ) ≠ 0 ∧ (i.succ.succ : ℕ) ≠ 1 := by
      simp only [Fin.val_succ]
      omega
    simp only [P, layerProfile, straightProfile, layerRows, ite_eq_right hi.1, ite_eq_right hi.2]
  simp only [hP₀, hP₁, hP₂] at hCard
  have hs : (∑ _ : Fin l, (1 : ℕ)) = l := by simp
  rw [hs] at hCard
  have hn : P.cells.card = a + l + 2 := by omega
  have h := GluingCore.isWeightedHomogeneous_cellSchur P.isSkew_cells
  rw [← cellSchur_eq_gluing P.cells P.isSkew_cells, cellSchur_cells, hn] at h
  exact h

/-- The actual unnormalized Schur image has the first correction with its full degree in
the inner factor restored. -/
theorem actual_second_layer_image {R : Type*} [CommRing R] [Algebra ℚ R]
    (φ : Lambda →+* R) {η : MarkedInner} (hη : η.IsLegalEmpty) (f u : Rˣ)
    (hf : (f : R) = φ (cellSchur η.E hη.1.1.1.1))
    (hu : (u : R) = normalizedRow φ hη.1 f 2)
    (hK : φ (cellSchur (diagramInterior η.E) hη.1.1.1.1.interior) ^ 2 = 0)
    {a l : ℕ} (ha : 2 ≤ a) :
    let ε := normalizedRow φ hη.1 f 3 - (u : R) ^ 2
    φ (η.modifiedCompositionMap hη.1 (layerProfile a l ha).schur) =
      (f : R) ^ (a + l + 2) * (-ε * ((u : R) ^ (a - 2) * (1 - (u : R)) ^ l)) := by
  rw [normalized_weight_evaluation φ hη f (layer_weight ha)]
  exact congrArg ((f : R) ^ (a + l + 2) * ·)
    (actual_second_layer_coefficient φ hη f u hf hu hK ha)

section Coefficient

variable {F : Type*} [Field F]

private theorem mul_inr_value (x : TrivSqZeroExt F F) (δ : F) :
    x * inr δ = inr (x.fst * δ) := by
  apply TrivSqZeroExt.ext <;> simp [smul_eq_mul]

private theorem inr_mul_value (δ : F) (x : TrivSqZeroExt F F) :
    inr δ * x = inr (δ * x.fst) := by
  rw [mul_comm, mul_inr_value, mul_comm δ]

variable [Algebra ℚ F]

/-- In the square-zero specialization, `h₁=1`, `h₂=u`, and the ratio of the tail
is `u+ε/u`. -/
def firstNormal (u : F) : Lambda →ₐ[ℚ] TrivSqZeroExt F F :=
  MvPolynomial.aeval fun j : ℕ+ =>
    if (j : ℕ) = 1 then 1 else inl u * (inl u + inr u⁻¹) ^ ((j : ℕ) - 2)

/-- The coefficient of the first correction in the actual straight determinant
`(a,2,1^l)` is `-u^(a-2)(1-u)^l`. Its constant coefficient is zero. -/
theorem layer_first_coefficient (u : F) (hu : u ≠ 0) {a l : ℕ} (ha : 2 ≤ a) :
    firstNormal u (layerProfile a l ha).schur = inr (-(u ^ (a - 2) * (1 - u) ^ l)) := by
  let φ := firstNormal u
  let U : TrivSqZeroExt F F := inl u
  let v : TrivSqZeroExt F F := U + inr u⁻¹
  let π := (TrivSqZeroExt.fstHom F F F).toRingHom
  have h₁ : φ.toRingHom (X (1 : ℕ+)) = 1 := by simp [φ, firstNormal]
  have ht (j : ℕ+) (hj : 2 ≤ (j : ℕ)) :
      φ.toRingHom (X j) = U * v ^ ((j : ℕ) - 2) := by
    change firstNormal u (X j) = _
    rw [firstNormal, MvPolynomial.aeval_X, ite_eq_right (show (j : ℕ) ≠ 1 by omega)]
  have hU : π U = u := rfl
  have hv : π v = u := by simp [π, v, U]
  have hg (j : ℕ+) : (π.comp φ.toRingHom) (X j) =
      (1 : F) ^ (j : ℕ) * u ^ ((j : ℕ) - 1) := by
    change π (φ.toRingHom (X j)) = _
    by_cases hj : (j : ℕ) = 1
    · have hj' : j = 1 := Subtype.ext hj
      subst j
      rw [h₁, map_one]
      simp
    · rw [ht j (by have := j.pos; omega), map_mul, map_pow, hU, hv, one_pow, one_mul]
      rw [← pow_succ', show (j : ℕ) - 2 + 1 = (j : ℕ) - 1 by have := j.pos; omega]
  let H := (ChainTransfer.hookProfile (l + 2) l (by omega)).schur
  have hH : (φ H).fst = u * (1 - u) ^ l := by
    have hh := ChainTransfer.hook_specialization (π.comp φ.toRingHom) 1 u hg
      (show l < l + 2 by omega)
    change (φ H).fst = _ at hh
    simpa only [one_pow, one_mul, show l + 2 - 1 - l = 1 by omega, pow_one] using hh
  have hsub : U - v = inr (-u⁻¹) := by
    apply TrivSqZeroExt.ext <;> simp [v, U]
  change φ (layerProfile a l ha).schur = _
  rw [show φ (layerProfile a l ha).schur = _ from layer_factor φ.toRingHom U v h₁ ht ha,
    hsub, mul_inr_value, inr_mul_value]
  change inr ((v ^ (a - 2)).fst * -u⁻¹ * (φ H).fst) = _
  rw [hH]
  have hv' : (v ^ (a - 2)).fst = u ^ (a - 2) := map_pow π _ _ |>.trans (congrArg (· ^ (a - 2)) hv)
  rw [hv']
  congr 1
  calc
    _ = -(u ^ (a - 2) * (u⁻¹ * u) * (1 - u) ^ l) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hu, mul_one]

end Coefficient

open SkewCornerDescent.Matrix in
/-- The cleared first correction has exactly the corner's order at every prime
whose span is strictly below that of the actual square child. -/
theorem square_error_order {η : MarkedInner} (hη : η.IsLegalEmpty) {π : Lambda}
    (hπ : Prime π) (hspan : (polynomialSpan π : ℤ) < 3 * η.period) :
    let β := η.rowSchur hη.1
    let K := cellSchur (diagramInterior η.E) hη.1.1.1.1.interior
    primeOrder π (β 2 * β 2 - β 3 * β 1) = primeOrder π K := by
  let β := η.rowSchur hη.1
  let K := cellSchur (diagramInterior η.E) hη.1.1.1.1.interior
  obtain ⟨s, C, hC, he, hCs⟩ := empty_two_row_identity hη 0 2 (by decide)
  change β 2 * β 2 - β 3 * β 1 = (-1 : Lambda) ^ s * (K ^ 1 * cellSchur C hC.1) at he
  change (span C : ℤ) = 3 * η.period at hCs
  have hC₀ := cellSchur_ne_zero C hC.1
  have hCd : ¬ π ∣ cellSchur C hC.1 := by
    intro hd
    have hass := hπ.irreducible.associated_of_dvd (irreducible_cellSchur hC) hd
    have h := MarkedInner.polynomialSpan_eq_of_associated hC₀ hass
    rw [polynomialSpan_cellSchur hC] at h
    have hz : (polynomialSpan π : ℤ) = span C := by exact_mod_cast h
    omega
  have hu : IsUnit (-1 : Lambda) := isUnit_one.neg
  have hud : ¬ π ∣ (-1 : Lambda) := fun h => hπ.not_isUnit (isUnit_of_dvd_unit h hu)
  have hK₀ : K ≠ 0 := cellSchur_ne_zero _ _
  change primeOrder π (β 2 * β 2 - β 3 * β 1) = primeOrder π K
  rw [he, pow_one, primeOrder_mul hπ (pow_ne_zero _ hu.ne_zero) (mul_ne_zero hK₀ hC₀),
    primeOrder_mul hπ hK₀ hC₀, primeOrder_pow hπ, primeOrder_eq_zero_of_not_dvd hud,
    primeOrder_eq_zero_of_not_dvd hCd, mul_zero, zero_add, add_zero]

/-- The unscaled Bernstein factors detect all rational coefficients at a transcendental
residue. No assumption about the degrees of the evaluated coefficients is needed. -/
theorem bernstein_residue_zero {F : Type*} [Field F] [Algebra ℚ F] {u : F}
    (hu : Transcendental ℚ u) (n : ℕ) (c : Fin (n + 1) → ℚ)
    (he : ∑ i, algebraMap ℚ F (c i) * u ^ (i : ℕ) * (1 - u) ^ (n - i) = 0) :
    ∀ i, c i = 0 := by
  let d (i : Fin (n + 1)) := c i / (n.choose i : ℚ)
  have hd (i : Fin (n + 1)) : (n.choose i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'
  have hP : (∑ i : Fin (n + 1), d i • bernsteinPolynomial ℚ n i) = 0 := by
    apply (transcendental_iff_injective.mp hu)
    simp only [map_sum, map_zero, Algebra.smul_def, bernsteinPolynomial, map_mul, map_sub,
      map_one, map_pow, Polynomial.aeval_X, Polynomial.aeval_natCast, AlgHom.commutes]
    convert he using 1
    apply Finset.sum_congr rfl
    intro i _
    have hc : algebraMap ℚ F (d i) * (n.choose i : F) = algebraMap ℚ F (c i) := by
      rw [← map_natCast (algebraMap ℚ F), ← map_mul]
      exact congrArg (algebraMap ℚ F) (div_mul_cancel₀ _ (hd i))
    rw [← hc]
    ring
  have hzero := Fintype.linearIndependent_iff.mp (bernsteinPolynomial.linearIndependent n) d hP
  intro i
  exact (div_eq_zero_iff.mp (hzero i)).resolve_right (hd i)

section Selected

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

noncomputable local instance residueRatAlgebra (N : ℕ+) :
    Algebra ℚ (OtherField N) := OreLocalization.instAlgebra

/-- A nonunit corner supplies an actual prime of maximal span at which the normalized
two-row quotient is transcendental. This one prime detects both surviving layers. -/
theorem maximal_corner_residue {n : ℕ} (U : Profile n)
    (hK : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ≠ 1) :
    ∃ (D : Diagram) (hD : IsConnectedSkew D) (c : SelectedCoordinate D hD),
      D ∈ edgeComponents (diagramInterior U.cells) ∧
      c.residueMap U.schur ≠ 0 ∧
      Transcendental ℚ (c.residueMap
        ((emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells) 2) /
          c.residueMap U.schur ^ 2) := by
  classical
  let I := diagramInterior U.cells
  have hI : I.Nonempty := by
    by_contra! h
    have hi : I = ∅ := h
    apply hK
    exact (cellSchur_congr hi _ (by simp [IsSkew])).trans (cellSchur_empty _)
  have hComponents : (edgeComponents I).Nonempty := by
    obtain ⟨x, hx⟩ := hI
    rw [← biUnion_edgeComponents I, Finset.mem_biUnion] at hx
    obtain ⟨C, hC, -⟩ := hx
    exact ⟨C, hC⟩
  obtain ⟨D, hDi, hmax⟩ := exists_max_image (edgeComponents I) span hComponents
  have hD := isConnectedSkew_component U.isSkew_cells.interior hDi
  obtain ⟨c⟩ := exists_selectedCoordinate hD
  have hm : ∀ C ∈ edgeComponents I, span C ≤ (c.top : ℕ) := by
    simpa only [c.span_eq] using hmax
  have hDdvd := component_cellSchur_dvd U.isSkew_cells.interior hDi
  have hprime := (irreducible_cellSchur hD).prime
  have hK₀ := cellSchur_ne_zero I U.isSkew_cells.interior
  have hb : 0 < originalSelectedCount (hD := hD) U := by
    rw [originalSelectedCount_eq_primeOrder]
    have h := U.minorDet_eq_interiorSchur
    change (jtMatrix (fun j : Fin n => U.xi j.succ)
      (fun j => U.zeta j.castSucc)).det = cellSchur I U.isSkew_cells.interior at h
    rw [h]
    exact Nat.pos_of_ne_zero fun hz => ((primeOrder_eq_zero_iff hprime hK₀).mp hz) hDdvd
  obtain ⟨m, Q, z, hz⟩ := (originalHorizontalClosure_connected U).exists_profile_cells
  have hβ : (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells) 2 =
      Q.schur := cellSchur_eq_profile (originalHorizontalClosure_connected U) Q z hz
  refine ⟨D, hD, c, hDi, c.originalSchur_residue_ne_zero U hb hm, ?_⟩
  rw [hβ]
  exact c.originalHorizontalClosure_residue_transcendental U Q z hz hb hm

private theorem bernstein_residue_zero_reverse {F : Type*} [Field F] [Algebra ℚ F] {u : F}
    (hu : Transcendental ℚ u) (n : ℕ) (c : Fin (n + 1) → ℚ)
    (he : ∑ i, algebraMap ℚ F (c i) * u ^ (n - i) * (1 - u) ^ (i : ℕ) = 0) :
    ∀ i, c i = 0 := by
  let d (i : Fin (n + 1)) := c i.rev
  have hsum : ∑ i, algebraMap ℚ F (d i) * u ^ (i : ℕ) * (1 - u) ^ (n - i) = 0 := by
    rw [← he, ← Equiv.sum_comp Fin.revPerm
      (fun i : Fin (n + 1) => algebraMap ℚ F (c i) * u ^ (n - i) * (1 - u) ^ (i : ℕ))]
    apply sum_congr rfl
    intro i _
    have hi : n - (i.rev : ℕ) = (i : ℕ) := by rw [Fin.val_rev]; omega
    have hj : (i.rev : ℕ) = n - (i : ℕ) := by rw [Fin.val_rev]; omega
    change _ = algebraMap ℚ F (c i.rev) * u ^ (n - (i.rev : ℕ)) * (1 - u) ^ (i.rev : ℕ)
    rw [hi, hj]
  have hz := bernstein_residue_zero hu n d hsum
  intro i
  simpa only [d, Fin.rev_rev] using hz i.rev

/-- The explicitly indexed hooks in positive weight `n+1`, with rational coefficients. -/
def hookCombination (n : ℕ) (c : Fin (n + 1) → ℚ) : Lambda :=
  ∑ l : Fin (n + 1), MvPolynomial.C (c l) * (ChainTransfer.hookProfile (n + 1) l l.isLt).schur

/-- At an actual empty chart a homogeneous hook combination cannot cancel a remainder
whose image is divisible by the corner. The remainder may be a sum of arbitrary nonhooks. -/
theorem hook_layer_dvd_iff {m : ℕ} (U : Profile m) (n : ℕ) (c : Fin (n + 1) → ℚ)
    (hK : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ≠ 1)
    (P : Lambda)
    (hP : let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ∣
        η.modifiedCompositionMap hη P) :
    (let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ∣
        η.modifiedCompositionMap hη (hookCombination n c + P)) ↔ ∀ l, c l = 0 := by
  let η := emptyMarkH U.cells
  let hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let Φ := η.modifiedCompositionMap hη.1
  change (K ∣ Φ (hookCombination n c + P)) ↔ _
  constructor
  · intro h
    obtain ⟨D, hD, coord, hDi, hf, hu⟩ := maximal_corner_residue U hK
    let R := OtherField coord.top
    let f : Rˣ := Units.mk0 (coord.residueMap U.schur) hf
    let u : R := coord.residueMap (η.rowSchur hη.1 2) * (↑f⁻¹ : R) ^ 2
    let ψ := coord.residueMap.toRatAlgHom.comp Φ
    have hf' : (f : R) = coord.residueMap (cellSchur η.E hη.1.1.1.1) := by
      change coord.residueMap U.schur =
        coord.residueMap (cellSchur U.cells U.isSkew_cells)
      rw [cellSchur_cells]
    have hu' : Transcendental ℚ u := by
      change Transcendental ℚ (coord.residueMap (η.rowSchur hη.1 2) *
        (coord.residueMap U.schur)⁻¹ ^ 2)
      simpa only [div_eq_mul_inv, inv_pow] using hu
    have hK₀ : coord.residueMap K = 0 :=
      (coord.residueMap_eq_zero_iff K).mpr (component_cellSchur_dvd U.isSkew_cells.interior hDi)
    have hkill {Q : Lambda} (hQ : K ∣ Φ Q) : ψ Q = 0 := by
      obtain ⟨S, hS⟩ := hQ
      change coord.residueMap (Φ Q) = 0
      rw [hS, map_mul, hK₀, zero_mul]
    have hh := hkill h
    rw [map_add, hkill hP, add_zero] at hh
    have hEval (i : Fin (n + 1)) :
        ψ (ChainTransfer.hookProfile (n + 1) i i.isLt).schur =
          (f : R) ^ (n + 1) * u ^ (n - i) * (1 - u) ^ (i : ℕ) := by
      exact actual_hook_evaluation coord.residueMap hη f hf' hK₀ i.isLt
    have hC (a : ℚ) : ψ (MvPolynomial.C a) = algebraMap ℚ R a := ψ.commutes a
    rw [hookCombination, map_sum] at hh
    simp only [map_mul, hC, hEval] at hh
    have he : (f : R) ^ (n + 1) *
        (∑ i, algebraMap ℚ R (c i) * u ^ (n - i) * (1 - u) ^ (i : ℕ)) = 0 := by
      rw [mul_sum, ← hh]
      exact sum_congr rfl fun i _ => by ring
    exact bernstein_residue_zero_reverse hu' n c
      ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ f.ne_zero))
  · intro hc
    have hh : hookCombination n c = 0 := by simp [hookCombination, hc]
    simpa only [hh, zero_add] using hP

/-- The empty partition survives each positive corner-power quotient unless its
rational coefficient vanishes. -/
theorem constant_corner_power_dvd_iff {m : ℕ} (U : Profile m)
    (hK : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ≠ 1) {e : ℕ}
    (he : 0 < e) (a : ℚ) :
    cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ e ∣
      (emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells)
        (MvPolynomial.C a) ↔ a = 0 := by
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let η := emptyMarkH U.cells
  let Φ := η.modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells)
  change (K ^ e ∣ Φ (MvPolynomial.C a)) ↔ _
  have hΦ : Φ (MvPolynomial.C a) = MvPolynomial.C a := Φ.commutes a
  rw [hΦ]
  constructor
  · intro h
    obtain ⟨D, hD, coord, hDi, -, -⟩ := maximal_corner_residue U hK
    have hK₀ : coord.residueMap K = 0 :=
      (coord.residueMap_eq_zero_iff K).mpr (component_cellSchur_dvd U.isSkew_cells.interior hDi)
    have hh := map_dvd coord.residueMap h
    rw [map_pow, hK₀, zero_pow he.ne', zero_dvd_iff] at hh
    change coord.residueMap.toRatAlgHom (MvPolynomial.C a) = 0 at hh
    have he' : algebraMap ℚ (OtherField coord.top) a = 0 :=
      (coord.residueMap.toRatAlgHom.commutes a).symm.trans hh
    exact (algebraMap ℚ (OtherField coord.top)).injective (he'.trans (map_zero _).symm)
  · rintro rfl
    simp

/-- The actual one-interior-cell shapes in positive weight `n+4`, indexed by their legs. -/
def oneLayerCombination (n : ℕ) (c : Fin (n + 1) → ℚ) : Lambda :=
  ∑ l : Fin (n + 1), MvPolynomial.C (c l) *
    (layerProfile (n - l + 2) l (Nat.le_add_left _ _)).schur

/-- In the first normal model the one-interior-cell coefficients are detected individually
at every transcendental specialization of `u`. -/
theorem one_layer_firstNormal_zero_iff {F : Type*} [Field F] [Algebra ℚ F] {u : F}
    (hu : Transcendental ℚ u) (n : ℕ) (c : Fin (n + 1) → ℚ) :
    firstNormal u (oneLayerCombination n c) = 0 ↔ ∀ i, c i = 0 := by
  constructor
  · intro h
    have hu₀ : u ≠ 0 := fun h₀ => by
      apply Polynomial.X_ne_zero (R := ℚ)
      apply (transcendental_iff_injective.mp hu)
      simpa only [Polynomial.aeval_X, map_zero] using h₀
    have hC (r : ℚ) : firstNormal u (MvPolynomial.C r) = inl (algebraMap ℚ F r) :=
      (firstNormal u).commutes r
    have hh := congrArg TrivSqZeroExt.snd h
    rw [oneLayerCombination, map_sum, snd_sum, snd_zero] at hh
    simp only [map_mul, hC, layer_first_coefficient _ hu₀, Nat.add_sub_cancel,
      mul_inr_value, fst_inl, snd_inr] at hh
    have hs : ∑ i, algebraMap ℚ F (c i) * u ^ (n - i) * (1 - u) ^ (i : ℕ) = 0 := by
      apply neg_eq_zero.mp
      rw [← hh, ← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring
    exact bernstein_residue_zero_reverse hu n c hs
  · intro hc
    simp [oneLayerCombination, hc]

set_option maxHeartbeats 2400000 in -- The selected localization and its square quotient coexist.
/-- An actual homogeneous one-interior-cell combination can be divisible by the square
of the corner only when its coefficients vanish, provided the remainder already has
square-divisible image. No formal square-zero model is assumed to be the actual local ring. -/
theorem one_layer_corner_square_dvd_iff {m : ℕ} (U : Profile m) (n : ℕ)
    (c : Fin (n + 1) → ℚ) (hK : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ≠ 1)
    (P : Lambda)
    (hP : let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ 2 ∣
        η.modifiedCompositionMap hη P) :
    (let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ 2 ∣
        η.modifiedCompositionMap hη (oneLayerCombination n c + P)) ↔ ∀ l, c l = 0 := by
  classical
  let η := emptyMarkH U.cells
  let hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let Φ := η.modifiedCompositionMap hη.1
  let β := η.rowSchur hη.1
  let E := cellSchur U.cells U.isSkew_cells
  change (K ^ 2 ∣ Φ (oneLayerCombination n c + P)) ↔ _
  constructor
  · intro h
    obtain ⟨D, hD, coord, hDi, hfRes, huRes⟩ := maximal_corner_residue U hK
    let R := coord.RegularRing
    let : Algebra ℚ R := OreLocalization.instAlgebra
    let F := OtherField coord.top
    let φ := algebraMap Lambda R
    let ρ : R →+* F := coord.regularResidue
    have hr (T : Lambda) : ρ (φ T) = coord.residueMap T := coord.regularResidue_polynomial T
    have hE₀ : coord.residueMap E ≠ 0 := by simpa only [E, cellSchur_cells] using hfRes
    have hu₀ : coord.residueMap (β 2) ≠ 0 := by
      intro he
      have hh : coord.residueMap (β 2) / coord.residueMap U.schur ^ 2 = 0 := by rw [he, zero_div]
      change Transcendental ℚ (coord.residueMap (β 2) / coord.residueMap U.schur ^ 2) at huRes
      rw [hh] at huRes
      exact huRes isAlgebraic_zero
    have regular_unit (T : Lambda) (hT : coord.residueMap T ≠ 0) : IsUnit (φ T) := by
      apply IsLocalization.map_units R (⟨T, ?_⟩ : coord.selectedIdeal.primeCompl)
      change T ∉ coord.selectedIdeal
      exact fun hT' => hT (RingHom.mem_ker.mp hT')
    let f : Rˣ := (regular_unit E hE₀).unit
    have hf : (f : R) = φ E := (regular_unit E hE₀).unit_spec
    have hUnit : IsUnit (normalizedRow φ hη.1 f 2) :=
      (regular_unit (β 2) hu₀).mul ((f⁻¹).isUnit.pow 2)
    let u : Rˣ := hUnit.unit
    have hu : (u : R) = normalizedRow φ hη.1 f 2 := hUnit.unit_spec
    let k : R := φ K
    let ε : R := normalizedRow φ hη.1 f 3 - (u : R) ^ 2
    have hDdvd := component_cellSchur_dvd U.isSkew_cells.interior hDi
    have hrk : ρ k = 0 := (hr K).trans ((coord.residueMap_eq_zero_iff K).mpr hDdvd)
    have hK₀ : K ≠ 0 := cellSchur_ne_zero _ _
    have hk : k ≠ 0 := fun h0 =>
      hK₀ ((FaithfulSMul.algebraMap_injective Lambda R) (h0.trans (map_zero φ).symm))
    obtain ⟨s, C, hC, hSquare, hCspan⟩ := empty_two_row_identity hη 0 2 (by decide)
    change (span C : ℤ) = 3 * η.period at hCspan
    change β 2 * β 2 - β 3 * β 1 = (-1 : Lambda) ^ s * (K ^ 1 * cellSchur C hC.1)
      at hSquare
    rw [pow_one] at hSquare
    have hπspan := polynomialSpan_le_of_dvd hK₀ hDdvd
    have hKspan := hη.1.empty_cofactor_span_le hη.2
    have hqpos := hη.period_pos
    have hCres : coord.residueMap (cellSchur C hC.1) ≠ 0 := by
      intro he
      have hd := (coord.residueMap_eq_zero_iff _).mp he
      have hass := (irreducible_cellSchur hD).associated_of_dvd (irreducible_cellSchur hC) hd
      have hsp := MarkedInner.polynomialSpan_eq_of_associated (cellSchur_ne_zero C hC.1) hass
      rw [polynomialSpan_cellSchur hC] at hsp
      have hsp' : (polynomialSpan (cellSchur D hD.1) : ℤ) = span C := by exact_mod_cast hsp
      have hπsp : (polynomialSpan (cellSchur D hD.1) : ℤ) ≤ polynomialSpan K := by
        exact_mod_cast hπspan
      change (polynomialSpan K : ℤ) ≤ max 0 (η.period - 2) at hKspan
      omega
    let e := -φ ((-1 : Lambda) ^ s) * φ (cellSchur C hC.1) * (↑f⁻¹ : R) ^ 4
    have hε : ε = k * e := by
      change normalizedRow φ hη.1 f 3 - (u : R) ^ 2 = _
      rw [normalized_error_cleared φ hη f u hf hu, hSquare, map_mul, map_mul]
      dsimp [k, e]
      ring
    have her : ρ e ≠ 0 := by
      dsimp only [e]
      rw [map_mul, map_mul, map_neg, map_pow, hr]
      exact mul_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr (by
          simp only [map_pow, map_neg, map_one]
          exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
          hCres) (by
            rw [map_pow]
            exact pow_ne_zero 4
              (show ρ (↑f⁻¹ : R) ≠ 0 from ((f⁻¹).map ρ.toMonoidHom).ne_zero))
    have hfr : ρ (f : R) = coord.residueMap U.schur := by
      rw [hf, hr, show E = U.schur from cellSchur_cells U]
    have hInv : ρ (↑f⁻¹ : R) = (ρ (f : R))⁻¹ := by
      have he := congrArg ρ (Units.inv_mul f)
      rw [map_mul, map_one] at he
      have hfr₀ : ρ (f : R) ≠ 0 := by rw [hfr]; exact hfRes
      simpa only [one_div] using (eq_div_iff hfr₀).mpr he
    have hut : Transcendental ℚ (ρ (u : R)) := by
      rw [hu, normalizedRow, map_mul, map_pow, hr, hInv, hfr]
      change Transcendental ℚ (coord.residueMap (β 2) * (coord.residueMap U.schur)⁻¹ ^ (2 : ℕ))
      simpa only [div_eq_mul_inv, inv_pow] using huRes
    let I := Ideal.span ({k ^ 2} : Set R)
    let q := Ideal.Quotient.mk I
    let ψ := q.comp φ
    have hqk : ψ K ^ 2 = 0 := by
      change q k ^ 2 = 0
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have hNorm (j : ℕ+) : normalizedRow ψ hη.1 (f.map q) j =
        q (normalizedRow φ hη.1 f j) := by
      change q (φ (β j)) * q (↑f⁻¹ : R) ^ (j : ℕ) = q (φ (β j) * (↑f⁻¹ : R) ^ (j : ℕ))
      rw [map_mul, map_pow]
    have hfq : ((f.map q : (R ⧸ I)ˣ) : R ⧸ I) = ψ (cellSchur η.E hη.1.1.1.1) :=
      congrArg q hf
    have huq : ((u.map q : (R ⧸ I)ˣ) : R ⧸ I) = normalizedRow ψ hη.1 (f.map q) 2 :=
      (congrArg q hu).trans (hNorm 2).symm
    have hEval (i : Fin (n + 1)) :
        ψ (Φ (layerProfile (n - i + 2) i (Nat.le_add_left _ _)).schur) =
          q ((f : R) ^ (n + 4) * (-ε * ((u : R) ^ (n - i) * (1 - (u : R)) ^ (i : ℕ)))) := by
      have hiNat : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
      have hi : n - (i : ℕ) + 2 + (i : ℕ) + 2 = n + 4 := by omega
      have hK' : ψ (cellSchur (diagramInterior η.E) hη.1.1.1.1.interior) ^ 2 = 0 := hqk
      have hE := actual_second_layer_image (R := R ⧸ I) ψ hη (f.map q) (u.map q) hfq huq hK'
        (a := n - (i : ℕ) + 2) (l := i) (Nat.le_add_left _ _)
      dsimp only at hE
      rw [hE, hi, Nat.add_sub_cancel, hNorm]
      change q (f : R) ^ (n + 4) *
          (-(q (normalizedRow φ hη.1 f 3) - q (u : R) ^ 2) *
            (q (u : R) ^ (n - i) * (1 - q (u : R)) ^ (i : ℕ))) = _
      dsimp only [ε]
      simp only [map_mul, map_sub, map_pow, map_one]
      rw [map_neg q, map_sub q, map_pow q]
    have kill {T : Lambda} (hT : K ^ 2 ∣ Φ T) : ψ (Φ T) = 0 := by
      obtain ⟨A, hA⟩ := hT
      rw [hA, map_mul, map_pow, hqk, zero_mul]
    have hh := kill h
    rw [map_add, map_add, kill hP, add_zero] at hh
    let B : R := ∑ i, algebraMap ℚ R (c i) * (u : R) ^ (n - i) * (1 - (u : R)) ^ (i : ℕ)
    have hC (a : ℚ) : ψ (Φ (MvPolynomial.C a)) = q (algebraMap ℚ R a) := by
      change q (φ (Φ (MvPolynomial.C a))) = _
      rw [show Φ (MvPolynomial.C a) = MvPolynomial.C a from Φ.commutes a]
      exact congrArg q (φ.toRatAlgHom.commutes a)
    have hSum : ψ (Φ (oneLayerCombination n c)) = q ((f : R) ^ (n + 4) * -ε * B) := by
      rw [oneLayerCombination]
      dsimp only [B]
      rw [mul_sum]
      simp only [map_sum, map_mul, hC, hEval, map_pow, map_sub, map_one]
      apply sum_congr rfl
      intro i _
      ring
    rw [hSum] at hh
    have hDiv : k ^ 2 ∣ (f : R) ^ (n + 4) * -ε * B :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh)
    obtain ⟨T, hT⟩ := hDiv
    have hT' : (f : R) ^ (n + 4) * -e * B = k * T := by
      apply mul_left_cancel₀ hk
      rw [hε] at hT
      linear_combination hT
    have hs : ρ (f : R) ^ (n + 4) * -ρ e * ρ B = 0 := calc
      _ = ρ ((f : R) ^ (n + 4) * -e) * ρ B := by
        rw [map_mul ρ ((f : R) ^ (n + 4)) (-e), map_pow ρ (f : R), map_neg ρ e]
      _ = ρ ((f : R) ^ (n + 4) * -e * B) := (map_mul ρ _ _).symm
      _ = ρ (k * T) := congrArg ρ hT'
      _ = 0 := by rw [map_mul, hrk, zero_mul]
    have hB₀ := (mul_eq_zero.mp hs).resolve_left
      (mul_ne_zero (pow_ne_zero _ (by rw [hfr]; exact hfRes)) (neg_ne_zero.mpr her))
    have hBern : ∑ i, algebraMap ℚ F (c i) * (ρ (u : R)) ^ (n - i) *
        (1 - ρ (u : R)) ^ (i : ℕ) = 0 := by
      simpa only [B, map_sum, map_mul, map_pow, map_sub, map_one,
        show ∀ a : ℚ, ρ (algebraMap ℚ R a) = algebraMap ℚ F a from fun a =>
          ρ.toRatAlgHom.commutes a] using hB₀
    exact bernstein_residue_zero_reverse hut n c hBern
  · intro hc
    have hh : oneLayerCombination n c = 0 := by simp [oneLayerCombination, hc]
    simpa only [hh, zero_add] using hP

private theorem layer_interior_count {a l : ℕ} (ha : 2 ≤ a) :
    (diagramInterior (layerProfile a l ha).cells).card = 1 := by
  have h := straight_interior_count (layerRows a l) (layerRows_pos ha) (layerRows_anti ha)
  change (diagramInterior (layerProfile a l ha).cells).card = _ at h
  rw [h, Fin.sum_univ_succ]
  have hOne : layerRows a l ((0 : Fin (l + 1)).succ) - 1 = 1 := by simp [layerRows]
  have hZero (i : Fin l) : layerRows a l i.succ.succ - 1 = 0 := by
    have hi : (i.succ.succ : ℕ) ≠ 0 ∧ (i.succ.succ : ℕ) ≠ 1 := by
      simp only [Fin.val_succ]
      omega
    simp only [layerRows, ite_eq_right hi.1, ite_eq_right hi.2, Nat.sub_self]
  simp only [hOne, hZero, sum_const_zero, add_zero]

private theorem oneLayerCombination_dvd {η : MarkedInner} (hη : η.IsLegalEmpty)
    (n : ℕ) (c : Fin (n + 1) → ℚ) :
    cellSchur (diagramInterior η.E) hη.1.1.1.1.interior ∣
      η.modifiedCompositionMap hη.1 (oneLayerCombination n c) := by
  rw [oneLayerCombination, map_sum]
  apply dvd_sum
  intro i _
  rw [map_mul]
  have hh := empty_profile_power_dvd hη
    (layerProfile (n - i + 2) i (Nat.le_add_left _ _))
    (e := 1) (by rw [layer_interior_count])
  rw [pow_one] at hh
  exact dvd_mul_of_dvd_right hh _

/-- The full corner-square criterion for an explicit Schur split in weight `n+4`.
The higher-interior remainder contributes no first or second layer. -/
theorem corner_square_dvd_iff_of_split {m : ℕ} (U : Profile m) (n : ℕ)
    (ch : Fin (n + 4) → ℚ) (c₁ : Fin (n + 1) → ℚ)
    (hK : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ≠ 1)
    (P : Lambda)
    (hP : let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ 2 ∣
        η.modifiedCompositionMap hη P) :
    (let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ 2 ∣
        η.modifiedCompositionMap hη (hookCombination (n + 3) ch + (oneLayerCombination n c₁ + P)))
      ↔ (∀ i, ch i = 0) ∧ ∀ i, c₁ i = 0 := by
  let η := emptyMarkH U.cells
  let hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let Φ := η.modifiedCompositionMap hη.1
  change (K ^ 2 ∣ Φ (hookCombination (n + 3) ch + (oneLayerCombination n c₁ + P))) ↔ _
  have hP' : K ^ 2 ∣ Φ P := hP
  have hOne : K ∣ Φ (oneLayerCombination n c₁) := oneLayerCombination_dvd hη n c₁
  have hKK : K ∣ K ^ 2 := by simpa only [pow_one] using pow_dvd_pow K (by decide : 1 ≤ 2)
  have hRest : K ∣ Φ (oneLayerCombination n c₁ + P) := by
    rw [map_add]
    exact dvd_add hOne (hKK.trans hP')
  constructor
  · intro h
    have hch := (hook_layer_dvd_iff U (n + 3) ch hK _ hRest).mp (hKK.trans h)
    have hHook₀ : hookCombination (n + 3) ch = 0 := by simp [hookCombination, hch]
    rw [hHook₀, zero_add] at h
    exact ⟨hch, (one_layer_corner_square_dvd_iff U n c₁ hK P hP).mp h⟩
  · rintro ⟨hch, hc₁⟩
    have hHook₀ : hookCombination (n + 3) ch = 0 := by simp [hookCombination, hch]
    have hOne₀ : oneLayerCombination n c₁ = 0 := by simp [oneLayerCombination, hc₁]
    simpa only [hHook₀, hOne₀, zero_add] using hP'

end Selected

section Grading

private theorem dvd_weight_component {A B : Lambda} {w : ℕ}
    (hA : A.IsWeightedHomogeneous GluingCore.degWeight w) (h : A ∣ B) (j : ℕ) :
    A ∣ weightedHomogeneousComponent GluingCore.degWeight j B := by
  obtain ⟨C, rfl⟩ := h
  let p := weightedHomogeneousComponent (R := ℚ) GluingCore.degWeight
  let hFin := weightedHomogeneousComponent_finsupp (w := GluingCore.degWeight) C
  have hC : (∑ i ∈ hFin.toFinset, p i C) = C :=
    (finsum_eq_sum _ hFin).symm.trans (finsum_weightedHomogeneousComponent _ C)
  change A ∣ p j (A * C)
  rw [← hC, mul_sum, map_sum]
  apply dvd_sum
  intro i _
  have hAi := hA.mul (weightedHomogeneousComponent_isWeightedHomogeneous
    (w := GluingCore.degWeight) i C)
  by_cases hi : j = w + i
  · subst j
    rw [hAi.weightedHomogeneousComponent_same]
    exact dvd_mul_right A _
  · rw [hAi.weightedHomogeneousComponent_ne _ hi]
    exact dvd_zero A

set_option maxHeartbeats 600000 in -- The two concrete generator maps share a dependent legality proof.
/-- The actual empty composition and any corner power can be tested weight by weight,
including the weight-zero component of an inhomogeneous input. -/
theorem corner_pow_dvd_iff_weight_components {m : ℕ} (U : Profile m) (e : ℕ) (P : Lambda) :
    let η := emptyMarkH U.cells
    let Φ := η.modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells)
    let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
    K ^ e ∣ Φ P ↔
      ∀ j : ℕ, K ^ e ∣ Φ (weightedHomogeneousComponent GluingCore.degWeight j P) := by
  let η := emptyMarkH U.cells
  let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  let Φ := η.modifiedCompositionMap hη
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  change K ^ e ∣ Φ P ↔ ∀ j : ℕ, K ^ e ∣ Φ (weightedHomogeneousComponent _ j P)
  have hK : K.IsWeightedHomogeneous GluingCore.degWeight (diagramInterior U.cells).card := by
    dsimp only [K]
    rw [cellSchur_eq_gluing]
    exact GluingCore.isWeightedHomogeneous_cellSchur U.isSkew_cells.interior
  constructor
  · intro h j
    have hc := dvd_weight_component (hK.pow e) h (U.cells.card * j)
    have hproj := SquareCapRoot.image_weight_projection (η.rowSchur hη) U.cells.card j
      (card_pos.mpr U.isConnectedSkew_cells.2.1) (EmptyParentBands.empty_row_weight U) P
    have hm : Φ = MvPolynomial.aeval (η.rowSchur hη) := by
      apply MvPolynomial.algHom_ext
      intro k
      change η.modifiedCompositionMap hη (X k) = _
      have he : ¬η.W.Nonempty := Finset.not_nonempty_empty
      rw [modified_map_generator, normalA, dite_eq_right he, one_pow, one_mul,
        MvPolynomial.aeval_X]
    rw [hm] at hc ⊢
    exact hproj ▸ hc
  · intro h
    let hFin := weightedHomogeneousComponent_finsupp (w := GluingCore.degWeight) P
    have hP : (∑ j ∈ hFin.toFinset, weightedHomogeneousComponent GluingCore.degWeight j P) = P :=
      (finsum_eq_sum _ hFin).symm.trans (finsum_weightedHomogeneousComponent _ P)
    rw [← hP, map_sum]
    exact dvd_sum (fun j _ => h j)

/-- The one-interior-cell contribution in weight `n+1`, which vanishes below weight four. -/
def secondLayerInWeight (c : ∀ n, Fin (n + 1) → ℚ) (n : ℕ) : Lambda :=
  if 3 ≤ n then oneLayerCombination (n - 3) (c (n - 3)) else 0

/-- The simultaneous layer criteria for an arbitrary polynomial whose weighted components
are given by their hook and one-interior-cell contributions and a square-divisible remainder.
The `n`th hook component has weight `n+1`; the `n`th one-interior-cell component has weight
`n+4`. The constant coefficient is read from the polynomial itself. -/
theorem two_layers_of_weight_split {m : ℕ} (U : Profile m) (P : Lambda)
    (c₀ c₁ : ∀ n, Fin (n + 1) → ℚ) (T : ℕ → Lambda)
    (hK : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ≠ 1)
    (hSplit : ∀ n, weightedHomogeneousComponent GluingCore.degWeight (n + 1) P =
      hookCombination n (c₀ n) + (secondLayerInWeight c₁ n + T n))
    (hT : let η := emptyMarkH U.cells
      let Φ := η.modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
      ∀ n, K ^ 2 ∣ Φ (T n)) :
    let η := emptyMarkH U.cells
    let Φ := η.modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells)
    let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
    (K ∣ Φ P ↔ P.coeff 0 = 0 ∧ ∀ n i, c₀ n i = 0) ∧
      (K ^ 2 ∣ Φ P ↔ P.coeff 0 = 0 ∧ (∀ n i, c₀ n i = 0) ∧ ∀ n i, c₁ n i = 0) := by
  let η := emptyMarkH U.cells
  let hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  let Φ := η.modifiedCompositionMap hη.1
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  change (K ∣ Φ P ↔ _) ∧ (K ^ 2 ∣ Φ P ↔ _)
  have hKK : K ∣ K ^ 2 := by simpa only [pow_one] using pow_dvd_pow K (by decide : 1 ≤ 2)
  have hFirst (n : ℕ) : K ∣ Φ (weightedHomogeneousComponent GluingCore.degWeight (n + 1) P)
      ↔ ∀ i, c₀ n i = 0 := by
    rw [hSplit]
    apply hook_layer_dvd_iff U n (c₀ n) hK
    change K ∣ Φ (secondLayerInWeight c₁ n + T n)
    rw [map_add]
    apply dvd_add _ (hKK.trans (hT n))
    unfold secondLayerInWeight
    split
    · exact oneLayerCombination_dvd hη _ _
    · rw [map_zero]
      exact dvd_zero K
  have hConst {e : ℕ} (he : 0 < e) :
      K ^ e ∣ Φ (weightedHomogeneousComponent GluingCore.degWeight 0 P) ↔ P.coeff 0 = 0 := by
    rw [weightedHomogeneousComponent_zero (w := GluingCore.degWeight) P
      (fun i : ℕ+ => i.pos.ne')]
    exact constant_corner_power_dvd_iff U hK he _
  have hGrade (e : ℕ) : K ^ e ∣ Φ P ↔
      ∀ j : ℕ, K ^ e ∣ Φ (weightedHomogeneousComponent GluingCore.degWeight j P) :=
    corner_pow_dvd_iff_weight_components U e P
  constructor
  · rw [← pow_one K, hGrade 1, pow_one]
    constructor
    · intro h
      exact ⟨(hConst (by decide : 0 < 1)).mp (by simpa only [pow_one] using h 0),
        fun n => (hFirst n).mp (h (n + 1))⟩
    · rintro ⟨hc, h₀⟩ (j | j)
      · simpa only [pow_one] using (hConst (by decide : 0 < 1)).mpr hc
      · exact (hFirst j).mpr (h₀ j)
  · rw [hGrade 2]
    have hHigh (n : ℕ) :
        K ^ 2 ∣ Φ (weightedHomogeneousComponent GluingCore.degWeight (n + 4) P) ↔
          (∀ i, c₀ (n + 3) i = 0) ∧ ∀ i, c₁ n i = 0 := by
      rw [hSplit (n + 3), secondLayerInWeight, ite_eq_left (Nat.le_add_left 3 n),
        Nat.add_sub_cancel]
      exact corner_square_dvd_iff_of_split U n (c₀ (n + 3)) (c₁ n) hK
        (T (n + 3)) (hT (n + 3))
    constructor
    · intro h
      exact ⟨(hConst (by decide : 0 < 2)).mp (h 0),
        fun n => (hFirst n).mp (hKK.trans (h (n + 1))),
        fun n => ((hHigh n).mp (h (n + 4))).2⟩
    · rintro ⟨hc, h₀, h₁⟩ (j | j)
      · exact (hConst (by decide : 0 < 2)).mpr hc
      · by_cases hj : 3 ≤ j
        · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
          exact (hHigh n).mpr ⟨h₀ (n + 3), h₁ n⟩
        · rw [hSplit, secondLayerInWeight, ite_eq_right hj, zero_add,
            show hookCombination j (c₀ j) = 0 by simp [hookCombination, h₀ j], zero_add]
          exact hT j

end Grading

end SkewPeriodComparison.TwoLayers
