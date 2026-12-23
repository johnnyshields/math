/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.BoundaryResponse
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.WellFounded

/-!
# Equal-span base Jacobians

Use a single rational point of the physical alphabet: the letters below the
common row length are one, the diagonal letter is minus one, and higher
letters vanish. Every component is upper triangular here; all entries on
and above the diagonal of its inverse are strictly negative. Consequently a
forcing letter unique to one read separates the two cap derivatives. For a
connected block an additional low letter detects the inverse corner itself.
-/

namespace SkewRibbonThickening.BoundaryResponse

open Matrix BoundaryBoard SkewCofactorIndependence SkewCoframeRigidity.RowCap
open scoped BigOperators Matrix

/-- One value per signed index, in particular one single fixed unit at zero. -/
def capPoint (a j : ℤ) : ℚ := if j < 0 then 0 else if j < a then 1 else if j = a then -1 else 0

/-- Compute a component in a signed alphabet without separating equal entries. -/
def readMatrix {F : Type*} {n : ℕ} (J : Flags n) (h : ℤ → F) : Matrix (Fin (n+1)) (Fin (n+1)) F :=
  Matrix.of fun i j => h (J.x i - J.y j)

/-- Inverse sign of an upper triangular matrix with diagonal `-1`, nonnegative
strict upper triangle and strictly positive first superdiagonal. -/
private theorem neg_inverse_upper {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (ht : M.IsUpperTriangular) (hd : ∀ j, M j j = -1)
    (hu : ∀ i j, i < j → 0 ≤ M i j) (hs : ∀ j : Fin n, 0 < M j.castSucc j.succ) :
    ∀ i j, M⁻¹ i j ≤ 0 ∧ (i ≤ j → M⁻¹ i j < 0) := by
  classical
  have hdet : M.det ≠ 0 := by
    rw [M.det_of_isUpperTriangular ht]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => by rw [hd]; norm_num)
  have hmul := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  intro i j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    let s := Finset.univ.erase j
    let f := fun k => M⁻¹ i k * M k j
    have hterm (k) (hk : k ∈ s) : f k ≤ 0 := by
      have hne := (Finset.mem_erase.mp hk).1
      rcases lt_or_gt_of_ne hne with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (ih k h).1 (hu k j h)
      · simp [f, ht h]
    have hsum : ∑ k ∈ s, f k ≤ 0 := Finset.sum_nonpos hterm
    have he : (∑ k ∈ s, f k) - M⁻¹ i j = if i = j then 1 else 0 := by
      have hentry := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ => A i j) hmul
      change (∑ k, f k) = _ at hentry
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hentry
      simpa [s, f, hd, Matrix.one_apply, sub_eq_add_neg] using hentry
    by_cases hij : i = j
    · simp only [ite_eq_left hij] at he
      exact ⟨by linarith, fun _ => by linarith⟩
    simp only [ite_eq_right hij] at he
    refine ⟨by linarith, fun hle => ?_⟩
    have hlt : i < j := lt_of_le_of_ne hle hij
    let p : Fin n := ⟨j.val - 1, by have := j.isLt; have := hlt; omega⟩
    have hp : p.succ = j := Fin.ext (by have := hlt; change j.val - 1 + 1 = j.val; omega)
    have hpj : p.castSucc < j := hp ▸ (show p.castSucc < p.succ from Nat.lt_succ_self _)
    have hip : i ≤ p.castSucc := by change i.val ≤ j.val - 1; exact Nat.le_pred_of_lt hlt
    have hm : p.castSucc ∈ s := Finset.mem_erase.mpr ⟨hpj.ne, Finset.mem_univ _⟩
    have hneg : f p.castSucc < 0 := mul_neg_of_neg_of_pos ((ih _ hpj).2 hip) (hp ▸ hs p)
    have hrest : ∑ k ∈ s.erase p.castSucc, f k ≤ 0 :=
      Finset.sum_nonpos fun k hk => hterm k (Finset.mem_erase.mp hk).2
    have hsplit := Finset.sum_erase_add s f hm
    linarith

variable {n m : ℕ} {a : ℤ}

private theorem first_flag (J : Flags n) (h : ∀ i, J.x i - J.y i = a) : J.x 0 = a := by
  simpa [J.y_zero] using h 0

/-- The actual specialized board is nonsingular, and every inverse entry on
or above its diagonal is strictly negative, also across gaps of exactly `a`. -/
theorem capPoint_board (J : Flags n) (h : ∀ i, J.x i - J.y i = a) :
    let M := readMatrix J (capPoint a)
    M.det ≠ 0 ∧ ∀ i j, M⁻¹ i j ≤ 0 ∧ (i ≤ j → M⁻¹ i j < 0) := by
  let M := readMatrix J (capPoint a)
  have ha : 0 < a := first_flag J h ▸ J.x_zero_pos
  have hd (j) : M j j = -1 := by
    change capPoint a (J.x j - J.y j) = -1
    rw [h j]
    simp [capPoint, ha.le]
  have ht : M.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have hx := J.x_strictMono hji
    have hj := h j
    change capPoint a (J.x i - J.y j) = 0
    simp [capPoint, show ¬ J.x i - J.y j < 0 by omega,
      show ¬ J.x i - J.y j < a by omega, show J.x i - J.y j ≠ a by omega]
  have hu (i j) (hij : i < j) : 0 ≤ M i j := by
    have hx := J.x_strictMono hij
    have hj := h j
    change 0 ≤ capPoint a (J.x i - J.y j)
    simp only [capPoint, ite_eq_left (show J.x i - J.y j < a by omega)]
    split <;> norm_num
  have hs (j : Fin n) : 0 < M j.castSucc j.succ := by
    have hx := J.x_strictMono (show j.castSucc < j.succ from Nat.lt_succ_self _)
    have hj := h j.succ
    have hy := J.adjacent j
    change 0 < capPoint a (J.x j.castSucc - J.y j.succ)
    simp [capPoint, show ¬ J.x j.castSucc - J.y j.succ < 0 by omega,
      show J.x j.castSucc - J.y j.succ < a by omega]
  refine ⟨?_, neg_inverse_upper M ht hd hu hs⟩
  change M.det ≠ 0
  rw [M.det_of_isUpperTriangular ht]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => by rw [hd]; norm_num)

/-- Change one physical letter, simultaneously at all its occurrences. -/
def capDelta (F : Type*) [Zero F] [One F] (v j : ℤ) : F := if j = v then 1 else 0

/-- Complete Jacobian entry of a cap complement. Both the forcing and the
moving inverse are differentiated. -/
noncomputable def capJac {F : Type*} [CommRing F] (J : Flags n) (a : ℤ) (h : ℤ → F) (v : ℤ) : F :=
  let N := (readMatrix J h)⁻¹
  let H := fun i => h (a + J.x i)
  let dH := fun i => capDelta F v (a + J.x i)
  capDelta F v a - (N *ᵥ dH) 0 + (N *ᵥ (readMatrix J (capDelta F v) *ᵥ (N *ᵥ H))) 0

private theorem point_forcing (J : Flags n) (h : ∀ i, J.x i - J.y i = a) :
    (fun i => capPoint a (a + J.x i)) = 0 := by
  funext i
  have hi := J.x_zero_pos.trans_le (J.x_strictMono.monotone (Fin.zero_le i))
  have ha : 0 < a := first_flag J h ▸ J.x_zero_pos
  simp [capPoint, show ¬ a + J.x i < 0 by omega, show ¬ a + J.x i < a by omega, hi.ne']

private theorem point_jac (J : Flags n) (h : ∀ i, J.x i - J.y i = a) (v : ℤ) :
    capJac J a (capPoint a) v = capDelta ℚ v a -
      ((readMatrix J (capPoint a))⁻¹ *ᵥ fun i => capDelta ℚ v (a + J.x i)) 0 := by
  simp only [capJac, point_forcing J h, Matrix.mulVec_zero, Pi.zero_apply, add_zero]

private theorem point_jac_present (J : Flags n) (h : ∀ i, J.x i - J.y i = a) (i : Fin (n+1)) :
    0 < capJac J a (capPoint a) (a + J.x i) := by
  have hi := J.x_zero_pos.trans_le (J.x_strictMono.monotone (Fin.zero_le i))
  have hd : (fun k => capDelta ℚ (a + J.x i) (a + J.x k)) = Pi.single i 1 := by
    funext k
    by_cases hk : k = i
    · subst k; simp [capDelta]
    · simp [capDelta, hk, J.x_strictMono.injective.ne hk]
  rw [point_jac J h, hd]
  simp only [Matrix.mulVec, dotProduct_single_one]
  simpa [capDelta, show a ≠ a + J.x i by omega] using
    (neg_pos.mpr (((capPoint_board J h).2 0 i).2 (Fin.zero_le i)))

private theorem point_jac_absent (J : Flags n) (h : ∀ i, J.x i - J.y i = a)
    {x : ℤ} (hx : 0 < x) (hn : x ∉ Set.range J.x) : capJac J a (capPoint a) (a + x) = 0 := by
  have hd : (fun k => capDelta ℚ (a+x) (a+J.x k)) = 0 := by
    funext k
    simp [capDelta, show J.x k ≠ x from fun he => hn ⟨k, he⟩]
  rw [point_jac J h, hd]
  simp [capDelta, show a ≠ a + x by omega]

private theorem sameFlags_of_range (J : Flags n) (L : Flags m)
    (hj : ∀ i, J.x i - J.y i = a) (hl : ∀ i, L.x i - L.y i = a)
    (he : Set.range J.x = Set.range L.x) : J.SameFlags L := by
  classical
  have hs : Finset.univ.image J.x = Finset.univ.image L.x := by
    ext x
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using Set.ext_iff.mp he x
  have hn := congrArg Finset.card hs
  rw [Finset.card_image_of_injective _ J.x_strictMono.injective,
    Finset.card_image_of_injective _ L.x_strictMono.injective] at hn
  simp only [Finset.card_univ, Fintype.card_fin] at hn
  obtain rfl : n = m := by omega
  have hxx := (J.x_strictMono.range_inj_of_wellFoundedLT L.x_strictMono).mp he
  refine ⟨rfl, fun i => congrFun hxx i, fun i => ?_⟩
  change J.y i = L.y i
  have := hj i; have := hl i; have := congrFun hxx i; omega

/-- A common top forcing and a flag unique to one outside read give a nonzero
minor at a single regular rational point (`lem:distinct-rank`). -/
theorem distinct_cap_point_minor (J : Flags n) (L : Flags m)
    (hj : ∀ i, J.x i - J.y i = a) (hl : ∀ i, L.x i - L.y i = a)
    (ht : J.x (Fin.last n) = L.x (Fin.last m)) (hd : ¬ J.SameFlags L) :
    ∃ u : ℤ, a < u ∧ u < a + J.x (Fin.last n) ∧
      capJac J a (capPoint a) u ≠ capJac L a (capPoint a) u ∧
      capJac J a (capPoint a) u * capJac L a (capPoint a) (a + J.x (Fin.last n)) -
      capJac L a (capPoint a) u * capJac J a (capPoint a) (a + J.x (Fin.last n)) ≠ 0 := by
  have hne : Set.range J.x ≠ Set.range L.x := fun he => hd (sameFlags_of_range J L hj hl he)
  obtain ⟨x, hx⟩ := Set.ext_iff.not.mp hne |> Classical.not_forall.mp
  have htJ := point_jac_present J hj (Fin.last n)
  have htL := point_jac_present L hl (Fin.last m)
  rw [← ht] at htL
  by_cases h : x ∈ Set.range J.x
  · have hlx : x ∉ Set.range L.x := fun h' => hx ⟨fun _ => h', fun _ => h⟩
    obtain ⟨i, rfl⟩ := h
    have hi := J.x_zero_pos.trans_le (J.x_strictMono.monotone (Fin.zero_le i))
    have hle := J.x_strictMono.monotone (Fin.le_last i)
    have hlt : J.x i < J.x (Fin.last n) := lt_of_le_of_ne hle (fun e => hlx ⟨_, (e.trans ht).symm⟩)
    refine ⟨a + J.x i, by omega, by omega, ?_, ?_⟩
    · rw [point_jac_absent L hl hi hlx]
      exact (point_jac_present J hj i).ne'
    rw [point_jac_absent L hl hi hlx, zero_mul, sub_zero]
    exact mul_ne_zero (point_jac_present J hj i).ne' htL.ne'
  · have hlx : x ∈ Set.range L.x := by by_contra h'; exact hx ⟨fun hx => (h hx).elim, fun hx => (h' hx).elim⟩
    obtain ⟨i, rfl⟩ := hlx
    have hi := L.x_zero_pos.trans_le (L.x_strictMono.monotone (Fin.zero_le i))
    have hle := L.x_strictMono.monotone (Fin.le_last i)
    have hlt : L.x i < L.x (Fin.last m) := lt_of_le_of_ne hle (fun e => h ⟨_, ht.trans e.symm⟩)
    refine ⟨a + L.x i, by omega, by omega, ?_, ?_⟩
    · rw [point_jac_absent J hj hi h]
      exact (point_jac_present L hl i).ne
    rw [point_jac_absent J hj hi h, zero_mul, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (point_jac_present L hl i).ne' htJ.ne')

/-- Entry of the differential of the negative inverse corner. -/
noncomputable def cornerJac {F : Type*} [CommRing F] (J : Flags n) (h : ℤ → F) (v : ℤ) : F :=
  let N := (readMatrix J h)⁻¹
  (N * readMatrix J (capDelta F v) * N) 0 (Fin.last n)

private theorem point_corner_pos (J : Flags n) (hj : ∀ i, J.x i - J.y i = a)
    (p : Fin n) :
    0 < cornerJac J (capPoint a) (J.x p.castSucc - J.y p.succ) := by
  let N := (readMatrix J (capPoint a))⁻¹
  let v := J.x p.castSucc - J.y p.succ
  let f := fun (j i : Fin (n+1)) => N 0 i * capDelta ℚ v (J.x i - J.y j) * N j (Fin.last n)
  have hN := (capPoint_board J hj).2
  have hnon (i j : Fin (n+1)) : 0 ≤ f j i := by
    have he : 0 ≤ capDelta ℚ v (J.x i - J.y j) := by unfold capDelta; split <;> norm_num
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (hN 0 i).1 he)
      (hN j (Fin.last n)).1
  have hs : 0 < f p.succ p.castSucc := by
    change 0 < N 0 p.castSucc * capDelta ℚ v v * N p.succ (Fin.last n)
    rw [show capDelta ℚ v v = 1 by simp [capDelta], mul_one]
    exact mul_pos_of_neg_of_neg ((hN _ _).2 (Fin.zero_le _)) ((hN _ _).2 (Fin.le_last _))
  change 0 < ((N * readMatrix J (capDelta ℚ v)) * N) 0 (Fin.last n)
  simp only [Matrix.mul_apply, Finset.sum_mul]
  change 0 < ∑ j, ∑ i, f j i
  exact Finset.sum_pos' (fun j _ => Finset.sum_nonneg (fun i _ => hnon i j))
    ⟨p.succ, Finset.mem_univ _, Finset.sum_pos' (fun i _ => hnon i _)
      ⟨p.castSucc, Finset.mem_univ _, hs⟩⟩

private theorem point_jac_low (J : Flags n) (hj : ∀ i, J.x i - J.y i = a) {v : ℤ}
    (hv : v < a) : capJac J a (capPoint a) v = 0 := by
  have hd : (fun i => capDelta ℚ v (a+J.x i)) = 0 := by
    funext i
    have hi := J.x_zero_pos.trans_le (J.x_strictMono.monotone (Fin.zero_le i))
    simp [capDelta, show a + J.x i ≠ v by omega]
  rw [point_jac J hj, hd]
  simp [capDelta, hv.ne']

section Regular

private noncomputable def pointEval (a : ℤ) : CompleteRing →+* ℚ :=
  MvPolynomial.eval fun j : ℕ+ => capPoint a j

private theorem pointEval_complete (ha : 0 < a) (j : ℤ) : pointEval a (complete j) = capPoint a j := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · simp [capPoint, h]
  · simp [capPoint, ha]
  · let k : ℕ+ := ⟨j.toNat, by omega⟩
    have hk : (k : ℤ) = j := Int.toNat_of_nonneg h.le
    rw [← hk, complete_nat]
    exact MvPolynomial.eval_X k

private noncomputable def capDenoms (a : ℤ) : Submonoid CompleteRing where
  carrier := {p | pointEval a p ≠ 0}
  one_mem' := by simp
  mul_mem' := fun hx hy => by change pointEval a (_ * _) ≠ 0; rw [map_mul]; exact mul_ne_zero hx hy

private abbrev Regular (a : ℤ) := Localization (capDenoms a)

private noncomputable def localAlphabet (a j : ℤ) : Regular a :=
  algebraMap CompleteRing (Regular a) (complete j)

private noncomputable def specializeRegular (a : ℤ) : Regular a →+* ℚ :=
  IsLocalization.lift (g := pointEval a) (fun p : capDenoms a => isUnit_iff_ne_zero.mpr p.2)

private noncomputable def includeRegular (a : ℤ) : Regular a →+* K :=
  IsLocalization.lift (g := toFrac) (fun p : capDenoms a => isUnit_iff_ne_zero.mpr <|
    toFrac_ne_zero.mpr (fun hz => p.2 (by simp [hz])))

private theorem includeRegular_injective (a : ℤ) : Function.Injective (includeRegular a) := by
  apply IsLocalization.injective_of_map_algebraMap_zero (M := capDenoms a)
  intro p hp
  change IsLocalization.lift _ (algebraMap CompleteRing (Regular a) p) = 0 at hp
  rw [IsLocalization.lift_eq] at hp
  have hz : p = 0 := toFrac_injective (by simpa only [map_zero] using hp)
  rw [hz, map_zero]

private theorem local_to_native (a j : ℤ) :
    includeRegular a (localAlphabet a j) = completeFrac j := IsLocalization.lift_eq _ _

private theorem local_to_point (ha : 0 < a) (j : ℤ) :
    specializeRegular a (localAlphabet a j) = capPoint a j :=
  (IsLocalization.lift_eq _ _).trans (pointEval_complete ha j)

private theorem map_read {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (J : Flags n) (h : ℤ → R) :
    f.mapMatrix (readMatrix J h) = readMatrix J (f ∘ h) := rfl

private theorem regular_det_unit (J : Flags n) (hj : ∀ i, J.x i - J.y i = a) :
    IsUnit (readMatrix J (localAlphabet a)).det := by
  have ha : 0 < a := first_flag J hj ▸ J.x_zero_pos
  let p := (readMatrix J complete).det
  have h : p ∈ capDenoms a := by
    change pointEval a (readMatrix J complete).det ≠ 0
    rw [(pointEval a).map_det, map_read, show pointEval a ∘ complete = capPoint a from
      funext (pointEval_complete ha)]
    exact (capPoint_board J hj).1
  have hu := IsLocalization.map_units (Regular a) (⟨p,h⟩ : capDenoms a)
  change IsUnit ((algebraMap CompleteRing (Regular a)) (readMatrix J complete).det) at hu
  rw [RingHom.map_det] at hu
  exact hu

private theorem map_regular_inverse {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    [DecidableEq ι] (f : R →+* S) (M : Matrix ι ι R) (hu : IsUnit M.det) :
    f.mapMatrix M⁻¹ = (f.mapMatrix M)⁻¹ := by
  have hu' : IsUnit (f.mapMatrix M).det := by rw [← f.map_det]; exact hu.map f
  have he : f.mapMatrix M * f.mapMatrix M⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hu, map_one]
  have hh := congrArg (fun A : Matrix ι ι S => (f.mapMatrix M)⁻¹ * A) he
  simpa only [← mul_assoc, Matrix.nonsing_inv_mul _ hu', one_mul, mul_one] using hh

private theorem map_delta {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v j : ℤ) :
    f (capDelta R v j) = capDelta S v j := by simp [capDelta, apply_ite f]

private theorem map_capJac {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (J : Flags n) (h : ℤ → R) (v : ℤ) (hu : IsUnit (readMatrix J h).det) :
    f (capJac J a h v) = capJac J a (f ∘ h) v := by
  have hi : ((readMatrix J h)⁻¹).map f = (readMatrix J (f ∘ h))⁻¹ :=
    map_regular_inverse f _ hu
  have hd : f ∘ capDelta R v = capDelta S v := funext (map_delta f v)
  simp only [capJac, map_sub, map_add, map_delta, RingHom.map_mulVec, Function.comp_def,
    hi, show (readMatrix J (capDelta R v)).map f = readMatrix J (capDelta S v) from
      (map_read f _ _).trans (congrArg (readMatrix J) hd)]

private theorem map_cornerJac {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (J : Flags n) (h : ℤ → R) (v : ℤ) (hu : IsUnit (readMatrix J h).det) :
    f (cornerJac J h v) = cornerJac J (f ∘ h) v := by
  have hd : f ∘ capDelta R v = capDelta S v := funext (map_delta f v)
  change f.mapMatrix (_ * _ * _) 0 (Fin.last n) = _
  simp only [map_mul, map_regular_inverse f _ hu, map_read, hd, cornerJac]

private theorem local_capJac {S : Type*} [CommRing S] (f : Regular a →+* S)
    {h : ℤ → S} (hf : ∀ j, f (localAlphabet a j) = h j)
    (J : Flags n) (hj : ∀ i, J.x i - J.y i = a) (v : ℤ) :
    f (capJac J a (localAlphabet a) v) = capJac J a h v := by
  rw [map_capJac f _ _ _ (regular_det_unit J hj), show f ∘ localAlphabet a = h from funext hf]

private theorem local_cornerJac {S : Type*} [CommRing S] (f : Regular a →+* S)
    {h : ℤ → S} (hf : ∀ j, f (localAlphabet a j) = h j)
    (J : Flags n) (hj : ∀ i, J.x i - J.y i = a) (v : ℤ) :
    f (cornerJac J (localAlphabet a) v) = cornerJac J h v := by
  rw [map_cornerJac f _ _ _ (regular_det_unit J hj), show f ∘ localAlphabet a = h from funext hf]

end Regular

/-- Actual common-span minor in the rational alphabet. The first row of the
three-column Jacobian is `(1,0,0)`; the displayed minor is its determinant. -/
theorem distinct_cap_minor (J : Flags n) (L : Flags m)
    (hj : ∀ i, J.x i - J.y i = a) (hl : ∀ i, L.x i - L.y i = a)
    (ht : J.x (Fin.last n) = L.x (Fin.last m)) (hd : ¬ J.SameFlags L) :
    ∃ u : ℤ, a < u ∧ u < a + J.x (Fin.last n) ∧
      capJac J a completeFrac u * capJac L a completeFrac (a + J.x (Fin.last n)) -
      capJac L a completeFrac u * capJac J a completeFrac (a + J.x (Fin.last n)) ≠ 0 := by
  obtain ⟨u, hu, hu', _, hm⟩ := distinct_cap_point_minor J L hj hl ht hd
  have ha : 0 < a := first_flag J hj ▸ J.x_zero_pos
  refine ⟨u, hu, hu', fun hz => hm ?_⟩
  let v := a + J.x (Fin.last n)
  let z := capJac J a (localAlphabet a) u * capJac L a (localAlphabet a) v -
    capJac L a (localAlphabet a) u * capJac J a (localAlphabet a) v
  have hz' : z = 0 := by
    apply includeRegular_injective a
    simpa only [z, map_zero, map_sub, map_mul, local_capJac _ (local_to_native a) J hj,
      local_capJac _ (local_to_native a) L hl] using hz
  have h := congrArg (specializeRegular a) hz'
  simpa only [z, map_zero, map_sub, map_mul, local_capJac _ (local_to_point ha) J hj,
    local_capJac _ (local_to_point ha) L hl] using h

private theorem short_gap_of_asymmetry {B : Period (n+1)} (hb : B.Valid)
    (hc : ConnectedCuts B) (he : B.cut (Fin.last n) + B.a = B.d)
    (hd : ¬ (connectedFlags hb hc).SameFlags
      (connectedFlags (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc))) :
    ∃ i : Fin n, B.cut i.succ < B.cut i.castSucc + B.a := by
  by_contra! hall
  have hg (i : Fin n) := le_antisymm (hc i) (hall i)
  have hx (i : Fin (n+1)) : B.cut i = (i.val+1) * B.a := by
    induction i using Fin.induction with
    | zero => simp [hb.first]
    | succ j ih => rw [hg, ih]; simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_mul]
  have hs (i : Fin (n+1)) : B.cut i + B.cut i.rev = B.d := by
    rw [← he, hx i, hx i.rev, hx (Fin.last n), ← add_mul]
    have hidx : (i.val + 1 + (i.rev.val + 1)) = n + 1 + 1 := by
      simp only [Fin.val_rev]; have := i.isLt; omega
    rw [hidx, Nat.succ_mul]; rfl
  apply hd
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    change (B.cut i : ℤ) = ((B.d - B.cut i.rev : ℕ) : ℤ)
    have := hs i; omega
  · intro i
    change (B.cut i : ℤ) - B.a = ((B.d - B.cut i.rev : ℕ) : ℤ) - B.a
    have := hs i; omega

/-- For one connected block and its opposite read, the nonzero minor uses a low
letter on a genuine adjacent overlap and a high forcing letter absent from one
read. It belongs to the open base period (`lem:connected-rank`). -/
theorem connected_cap_minor {B : Period (n+1)} (hb : B.Valid)
    (hc : ConnectedCuts B) (he : B.cut (Fin.last n) + B.a = B.d)
    (hd : ¬ (connectedFlags hb hc).SameFlags
      (connectedFlags (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc))) :
    let J := connectedFlags hb hc
    let L := connectedFlags (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc)
    ∃ b u : ℤ, 0 < b ∧ b < B.a ∧ (B.a : ℤ) < u ∧ u < B.d ∧
      cornerJac J completeFrac b * (capJac J B.a completeFrac u - capJac L B.a completeFrac u) -
      cornerJac J completeFrac u * (capJac J B.a completeFrac b - capJac L B.a completeFrac b) ≠ 0 := by
  let J := connectedFlags hb hc
  let L := connectedFlags (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc)
  have hj (i) : J.x i - J.y i = B.a := by change (B.cut i : ℤ) - (B.cut i - B.a) = _; ring
  have hl (i) : L.x i - L.y i = B.a := by
    change (((reflectedPeriod B).cut i : ℕ) : ℤ) - (((reflectedPeriod B).cut i : ℤ) - B.a) = _
    ring
  have ht : J.x (Fin.last n) = L.x (Fin.last n) := by
    change (B.cut (Fin.last n) : ℤ) = ((B.d - B.cut (Fin.last n).rev : ℕ) : ℤ)
    rw [Fin.rev_last, hb.first]; omega
  obtain ⟨p, hp⟩ := short_gap_of_asymmetry hb hc he hd
  let b := J.x p.castSucc - J.y p.succ
  have hb0 : 0 < b := by change 0 < (B.cut p.castSucc : ℤ) - (B.cut p.succ - B.a); omega
  have hba : b < B.a := by
    have hh := hb.mono (show p.castSucc < p.succ from Nat.lt_succ_self _)
    change (B.cut p.castSucc : ℤ) - (B.cut p.succ - B.a) < B.a; omega
  obtain ⟨u, hau, hut, hw, _⟩ := distinct_cap_point_minor J L hj hl ht hd
  have hud : u < B.d := by change u < (B.a : ℤ) + B.cut (Fin.last n) at hut; omega
  refine ⟨b, u, hb0, hba, hau, hud, fun hz => ?_⟩
  have ha : (0 : ℤ) < B.a := by exact_mod_cast hb.pos
  let h := localAlphabet (B.a : ℤ)
  let z := cornerJac J h b * (capJac J B.a h u - capJac L B.a h u) -
    cornerJac J h u * (capJac J B.a h b - capJac L B.a h b)
  have hz' : z = 0 := by
    apply includeRegular_injective (B.a : ℤ)
    simpa only [z, h, map_sub, map_mul, map_zero, local_capJac _ (local_to_native _) J hj,
      local_capJac _ (local_to_native _) L hl, local_cornerJac _ (local_to_native _) J hj] using hz
  have hsp := congrArg (specializeRegular (B.a : ℤ)) hz'
  simp only [z, h, map_sub, map_mul, map_zero, local_capJac _ (local_to_point ha) J hj,
    local_capJac _ (local_to_point ha) L hl, local_cornerJac _ (local_to_point ha) J hj,
    point_jac_low J hj hba, point_jac_low L hl hba, sub_self, mul_zero, sub_zero] at hsp
  exact mul_ne_zero (point_corner_pos J hj p).ne' (sub_ne_zero.mpr hw) hsp

section Differential

private abbrev Dual := TrivSqZeroExt K K

private noncomputable def jetLetter (v : ℤ) (j : ℕ+) : Dual :=
  (toFrac (MvPolynomial.X j), capDelta K v j)

/-- Polynomial evaluation in the first-order neighborhood of the actual
alphabet in one signed coordinate. -/
private noncomputable def polyJet (v : ℤ) : CompleteRing →+* Dual :=
  MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom K K).comp (toFrac.comp MvPolynomial.C))
    (jetLetter v)

private theorem polyJet_fst (v : ℤ) (p : CompleteRing) : (polyJet v p).fst = toFrac p := by
  have he : (TrivSqZeroExt.fstHom K K K).toRingHom.comp (polyJet v) = toFrac := by
    apply MvPolynomial.ringHom_ext
    · intro q
      change (polyJet v (MvPolynomial.C q)).fst = _
      rw [polyJet, MvPolynomial.eval₂Hom_C]
      rfl
    · intro i
      change (polyJet v (MvPolynomial.X i)).fst = _
      rw [polyJet, MvPolynomial.eval₂Hom_X']
      rfl
  exact RingHom.congr_fun he p

private noncomputable def rationalJet (v : ℤ) : K →+* Dual :=
  IsLocalization.lift (g := polyJet v) (fun p : nonZeroDivisors CompleteRing =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr <| isUnit_iff_ne_zero.mpr <| by
      rw [polyJet_fst]
      exact toFrac_ne_zero.mpr (nonZeroDivisors.ne_zero p.2))

private theorem rationalJet_poly (v : ℤ) (p : CompleteRing) :
    rationalJet v (toFrac p) = polyJet v p := IsLocalization.lift_eq _ _

private theorem rationalJet_fst (v : ℤ) (x : K) : (rationalJet v x).fst = x := by
  have he : (TrivSqZeroExt.fstHom K K K).toRingHom.comp (rationalJet v) = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors CompleteRing)
    apply RingHom.ext
    intro p
    change (rationalJet v (toFrac p)).fst = toFrac p
    rw [rationalJet_poly, polyJet_fst]
  exact RingHom.congr_fun he x

/-- Formal partial derivative on the full native rational field. Only the
positive physical letters are independent variables. -/
noncomputable def rawPartial (v : ℤ) : K →+ K :=
  (TrivSqZeroExt.sndHom K K).toAddMonoidHom.comp (rationalJet v).toAddMonoidHom

theorem rawPartial_mul (v : ℤ) (x y : K) :
    rawPartial v (x*y) = x * rawPartial v y + rawPartial v x * y := by
  change (rationalJet v (x*y)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, rationalJet_fst, rationalJet_fst]
  rfl

private theorem partial_const (v : ℤ) (q : ℚ) : rawPartial v (algebraMap ℚ K q) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℚ CompleteRing K q, MvPolynomial.algebraMap_eq]
  change (rationalJet v (toFrac (MvPolynomial.C q))).snd = 0
  rw [rationalJet_poly, polyJet, MvPolynomial.eval₂Hom_C]
  rfl

theorem rawPartial_complete {v : ℤ} (hv : 0 < v) (j : ℤ) :
    rawPartial v (completeFrac j) = capDelta K v j := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · simp [completeFrac_of_neg hj, capDelta, show j ≠ v by omega]
  · rw [completeFrac_zero, ← (algebraMap ℚ K).map_one, partial_const]
    simp [capDelta, hv.ne]
  · let k : ℕ+ := ⟨j.toNat, by omega⟩
    have hk : (k : ℤ) = j := Int.toNat_of_nonneg hj.le
    change (rationalJet v (toFrac (complete j))).snd = _
    rw [← hk, complete_nat, rationalJet_poly, polyJet, MvPolynomial.eval₂Hom_X']
    rfl

private theorem partial_mat_mul {s : ℕ} (v : ℤ) (M N : Matrix (Fin s) (Fin s) K) :
    (M*N).map (rawPartial v) = M * N.map (rawPartial v) + M.map (rawPartial v) * N := by
  ext i j
  simp [Matrix.mul_apply, rawPartial_mul, Finset.sum_add_distrib]

private theorem partial_mat_inv {s : ℕ} (v : ℤ) (M : Matrix (Fin s) (Fin s) K)
    (hu : IsUnit M.det) : M⁻¹.map (rawPartial v) = -(M⁻¹ * M.map (rawPartial v) * M⁻¹) := by
  have h1 : (1 : Matrix (Fin s) (Fin s) K).map (rawPartial v) = 0 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split <;> simp [show rawPartial v 1 = 0 by simpa using partial_const v 1]
  have he := partial_mat_mul v M M⁻¹
  rw [Matrix.mul_nonsing_inv _ hu, h1] at he
  have hh := congrArg (fun A : Matrix (Fin s) (Fin s) K => M⁻¹ * A) he
  simp only [mul_zero, mul_add, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul] at hh
  exact eq_neg_of_add_eq_zero_left hh.symm

private theorem partial_mulVec {s : ℕ} (v : ℤ) (M : Matrix (Fin s) (Fin s) K) (x : Fin s → K) :
    rawPartial v ∘ (M *ᵥ x) = M *ᵥ (rawPartial v ∘ x) + M.map (rawPartial v) *ᵥ x := by
  funext i
  simp [Matrix.mulVec, dotProduct, rawPartial_mul, Finset.sum_add_distrib]

private theorem partial_read {v : ℤ} (hv : 0 < v) (J : Flags n) :
    (componentMatrix J).map (rawPartial v) = readMatrix J (capDelta K v) := by
  ext i j
  exact rawPartial_complete hv _

/-- The inverse/forcing formula is the derivative of the actual cap ratio, not
the derivative of a cap with its repeated letters split. -/
theorem rawPartial_cap {v : ℤ} (hv : 0 < v) (J : Flags n) :
    rawPartial v (completeFrac a - J.ratio a) = capJac J a completeFrac v := by
  let M := componentMatrix J
  let H := fun i => completeFrac (a+J.x i)
  have hH : rawPartial v ∘ H = fun i => capDelta K v (a+J.x i) :=
    funext (fun _ => rawPartial_complete hv _)
  have he := congrFun (partial_mulVec v M⁻¹ H) 0
  rw [partial_mat_inv v M (isUnit_iff_ne_zero.mpr (det_componentMatrix_ne_zero J)),
    show M.map (rawPartial v) = _ from partial_read hv J, hH,
    Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at he
  rw [map_sub, rawPartial_complete hv, cap_ratio_eq_inverse_mulVec]
  change capDelta K v a - (rawPartial v ∘ (M⁻¹ *ᵥ H)) 0 = _
  rw [he]
  simp only [Pi.add_apply, Pi.neg_apply, capJac]
  abel

theorem rawPartial_neg_corner {v : ℤ} (hv : 0 < v) (J : Flags n) :
    rawPartial v (-(componentMatrix J)⁻¹ 0 (Fin.last n)) = cornerJac J completeFrac v := by
  have hh := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) K => A 0 (Fin.last n))
    (partial_mat_inv v (componentMatrix J) (isUnit_iff_ne_zero.mpr (det_componentMatrix_ne_zero J)))
  rw [partial_read hv J] at hh
  change rawPartial v ((componentMatrix J)⁻¹ 0 (Fin.last n)) = -(cornerJac J completeFrac v) at hh
  rw [map_neg, hh, neg_neg]

end Differential

section Independence

open MvPolynomial

/-- The raw-coordinate Jacobian, with one column per physical index. -/
noncomputable def rawJacobian {ι : Type*} (x : ι → K) (v : ι → ℤ) : Matrix ι ι K :=
  Matrix.of fun i j => rawPartial (v j) (x i)

private theorem partial_aeval {ι : Type*} [Fintype ι] (x : ι → K) (v : ℤ)
    (p : MvPolynomial ι ℚ) :
    rawPartial v (aeval x p) = ∑ i, aeval x (pderiv i p) * rawPartial v (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C q => simpa only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero] using partial_const v q
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X, rawPartial_mul, hp]
    simp only [pderiv_mul, map_add, map_mul, MvPolynomial.aeval_X, add_mul,
      Finset.sum_add_distrib]
    rw [add_comm (aeval x p * rawPartial v (x j))]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [pderiv_X_of_ne hij.symm]
      · simp

private theorem partial_degree_lt {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℚ}
    (hp : 0 < p.totalDegree) (i : ι) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  apply (Finset.sup_lt_iff hp).mpr
  intro d hd
  have hc := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_pderiv] at hc
  have hdeg := le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg ⊢
  simp [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply] at hdeg
  omega

/-- The elementary characteristic-zero implication used here: differentiating
a relation in selected raw coordinates annihilates its full gradient. -/
theorem independent_of_rawJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → K) (v : ι → ℤ) (hJ : (rawJacobian x v).det ≠ 0) :
    AlgebraicIndependent ℚ x := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p
  induction hdeg : p.totalDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    intro hp
    have hvan (he : p = C (p.coeff 0)) : p = 0 := by
      rw [he, aeval_C] at hp
      rw [he, (algebraMap ℚ K).injective (show algebraMap ℚ K (p.coeff 0) = algebraMap ℚ K 0 by
        simpa using hp), map_zero]
    by_cases h0 : d = 0
    · exact hvan (totalDegree_eq_zero_iff_eq_C.mp (hdeg.trans h0))
    have hgrad : (fun i => aeval x (pderiv i p)) ᵥ* rawJacobian x v = 0 := by
      funext j
      change (∑ i, aeval x (pderiv i p) * rawPartial (v j) (x i)) = 0
      rw [← partial_aeval, hp, map_zero]
    have hzero : (fun i => aeval x (pderiv i p)) = 0 :=
      Matrix.vecMul_injective_of_isUnit ((rawJacobian x v).isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr hJ)) (hgrad.trans (Matrix.zero_vecMul _).symm)
    have hz (i : ι) : pderiv i p = 0 :=
      ih _ (hdeg ▸ partial_degree_lt (by omega) i) _ rfl (congrFun hzero i)
    apply hvan
    ext d'
    by_cases hd : d' = 0
    · subst d'; simp
    have hs := Finsupp.support_nonempty_iff.mpr hd
    obtain ⟨i,hi⟩ := hs
    have hi' : Finsupp.single i 1 ≤ d' :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    let b := d' - Finsupp.single i 1
    have hb : b + Finsupp.single i 1 = d' := tsub_add_cancel_of_le hi'
    have hh := congrArg (fun f : MvPolynomial ι ℚ => f.coeff b) (hz i)
    change (pderiv i p).coeff b = (0 : MvPolynomial ι ℚ).coeff b at hh
    rw [coeff_pderiv, hb] at hh
    change p.coeff d' * (_ + 1) = 0 at hh
    simpa [coeff_C, hd, Ne.symm hd] using
      (mul_eq_zero.mp hh).resolve_right (by positivity)

private theorem three_raw_det (ha : 0 < a) {b c : ℤ} (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (p q : K) :
    (rawJacobian ![completeFrac a, p, q] ![a,b,c]).det =
      rawPartial b p * rawPartial c q - rawPartial b q * rawPartial c p := by
  simp [Matrix.det_fin_three, rawJacobian, rawPartial_complete ha, rawPartial_complete hb,
    rawPartial_complete hc, capDelta, hab, hac, mul_comm]

/-- The paper's three cap functions in their common physical rational field
(`lem:distinct-rank`). -/
theorem distinct_rank (J : Flags n) (L : Flags m)
    (hj : ∀ i, J.x i - J.y i = a) (hl : ∀ i, L.x i - L.y i = a)
    (ht : J.x (Fin.last n) = L.x (Fin.last m)) (hd : ¬ J.SameFlags L) :
    AlgebraicIndependent ℚ ![completeFrac a, completeFrac a - J.ratio a,
      completeFrac a - L.ratio a] := by
  obtain ⟨u, hu, hut, hm⟩ := distinct_cap_minor J L hj hl ht hd
  have ha : 0 < a := first_flag J hj ▸ J.x_zero_pos
  have htt : a < a + J.x (Fin.last n) := lt_trans hu hut
  apply independent_of_rawJacobian _ ![a,u,a+J.x (Fin.last n)]
  rw [three_raw_det ha (ha.trans hu) (ha.trans htt) hu.ne htt.ne]
  simpa only [rawPartial_cap (ha.trans hu), rawPartial_cap (ha.trans htt)] using hm

/-- Connected base rank with the selected columns retained. -/
theorem connected_rank_columns {B : Period (n+1)} (hb : B.Valid)
    (hc : ConnectedCuts B) (he : B.cut (Fin.last n) + B.a = B.d)
    (hd : ¬ (connectedFlags hb hc).SameFlags
      (connectedFlags (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc))) :
    let W := stream B completeFrac true false 0 - stream B completeFrac false true 0
    let Z := stream B completeFrac true true (-1)
    ∃ b u : ℤ, 0 < b ∧ b < B.a ∧ (B.a : ℤ) < u ∧ u < B.d ∧
      rawPartial b Z * rawPartial u W - rawPartial b W * rawPartial u Z ≠ 0 := by
  let J := connectedFlags hb hc
  let L := connectedFlags (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc)
  obtain ⟨b,u,hb0,hba,hau,hud,hm⟩ := connected_cap_minor hb hc he hd
  have hu : 0 < u := lt_trans (by exact_mod_cast hb.pos) hau
  have hneg (j : ℤ) (hj : j < 0) : completeFrac j = 0 := completeFrac_of_neg hj
  have hz : stream B completeFrac true true (-1) = -(componentMatrix J)⁻¹ 0 (Fin.last n) := by
    rw [Z_neg_one hb hneg, C_zero hb hneg completeFrac_zero, A_neg_one hb hneg completeFrac_zero,
      ite_eq_left he, G_zero_eq_connected_matrix hb hc, single_dotProduct, one_mul]
    exact congrArg Neg.neg (dotProduct_single_one _ _)
  have hw (v : ℤ) (hv : 0 < v) :
      rawPartial v (stream B completeFrac true false 0 - stream B completeFrac false true 0) =
        capJac J B.a completeFrac v - capJac L B.a completeFrac v := by
    rw [map_sub, Q_zero_eq_reflected_P hb he hneg completeFrac_zero, P_zero_eq_connected_cap hb hc,
      P_zero_eq_connected_cap (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc)]
    exact congrArg₂ (· - ·) (rawPartial_cap hv J) (rawPartial_cap hv L)
  refine ⟨b,u,hb0,hba,hau,hud,?_⟩
  rw [hw b hb0, hw u hu, hz, rawPartial_neg_corner hb0, rawPartial_neg_corner hu]
  simpa only [mul_comm] using hm

/-- The detected connected triple consists of the actual base stream entries,
including the interior negative coefficient (`lem:connected-rank`). -/
theorem connected_rank {B : Period (n+1)} (hb : B.Valid)
    (hc : ConnectedCuts B) (he : B.cut (Fin.last n) + B.a = B.d)
    (hd : ¬ (connectedFlags hb hc).SameFlags
      (connectedFlags (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc))) :
    AlgebraicIndependent ℚ ![completeFrac B.a, stream B completeFrac true true (-1),
      stream B completeFrac true false 0 - stream B completeFrac false true 0] := by
  obtain ⟨b,u,hb0,hba,hau,_,hm⟩ := connected_rank_columns hb hc he hd
  have ha : (0 : ℤ) < B.a := by exact_mod_cast hb.pos
  apply independent_of_rawJacobian _ ![(B.a : ℤ),b,u]
  rwa [three_raw_det ha hb0 (ha.trans hau) hba.ne' hau.ne]

end Independence

section Translation

variable {r : ℕ} {B : Period (r+1)}

/-- The four rows with the negative interior stream shifted forward one lap. -/
noncomputable def jetRows {F : Type*} [Field F] (B : Period (r+1)) (h : ℤ → F) (k : ℤ) :
    Fin 4 → F := ![stream B h false false k, stream B h true false k,
      stream B h false true k, stream B h true true (k-1)]

/-- Alter one physical letter, without changing any other occurrence convention. -/
def lapBump {F : Type*} [Field F] (h : ℤ → F) (k d v : ℤ) (c : F) (j : ℤ) : F :=
  h j + c * capDelta F v (j-k*d)

private theorem bump_agree {F : Type*} [Field F] (h : ℤ → F) (k d : ℤ) {v : ℤ}
    (hv : 0 < v) (c : F) : AgreeThrough (k*d) h (lapBump h k d v c) := by
  intro j hj
  simp [lapBump, capDelta, show j-k*d ≠ v by omega]

private theorem partial_dot {s : ℕ} (v : ℤ) (u w : Fin s → K) :
    rawPartial v (u ⬝ᵥ w) = (rawPartial v ∘ u) ⬝ᵥ w + u ⬝ᵥ (rawPartial v ∘ w) := by
  simp only [dotProduct, map_sum, rawPartial_mul, Finset.sum_add_distrib, Function.comp_apply]
  abel

private theorem partial_contraction {s : ℕ} (j : ℤ) (u w : Fin s → K)
    (G₀ : Matrix (Fin s) (Fin s) K) (hu : IsUnit G₀.det) :
    rawPartial j (u ⬝ᵥ (G₀⁻¹ *ᵥ w)) =
      (rawPartial j ∘ u) ⬝ᵥ (G₀⁻¹ *ᵥ w) +
      (u ᵥ* G₀⁻¹) ⬝ᵥ (rawPartial j ∘ w) -
      (u ᵥ* G₀⁻¹) ⬝ᵥ ((G₀.map (rawPartial j)) *ᵥ (G₀⁻¹ *ᵥ w)) := by
  rw [partial_dot, partial_mulVec, partial_mat_inv _ _ hu, Matrix.neg_mulVec]
  simp only [← Matrix.mulVec_mulVec, ← sub_eq_add_neg, dotProduct_sub]
  rw [dotProduct_mulVec u G₀⁻¹ (rawPartial j ∘ w),
    dotProduct_mulVec u G₀⁻¹ ((G₀.map (rawPartial j)) *ᵥ (G₀⁻¹ *ᵥ w))]
  abel

private noncomputable def jetColumn {F : Type*} [Field F] (B : Period (r+1))
    (h : ℤ → F) (v : ℤ) : Fin 4 → F :=
  let D := (G B h 0)⁻¹
  let e := capDelta F v
  let l := C B h 0 ᵥ* D
  let w := D *ᵥ A B h (-1)
  ![e B.a,
    e B.a - l ⬝ᵥ A B e 0 + l ⬝ᵥ (G B e 0 *ᵥ (D *ᵥ A B h 0)),
    e B.a - C B e 1 ⬝ᵥ w + (C B h 1 ᵥ* D) ⬝ᵥ (G B e 0 *ᵥ w),
    l ⬝ᵥ (G B e 0 *ᵥ w)]

private theorem native_column (hb : B.Valid) {v : ℤ} (hv : 0 < v) (i : Fin 4) :
    rawPartial v (jetRows B completeFrac 0 i) = jetColumn B completeFrac v i := by
  let e := capDelta K v
  have hc (k : ℤ) : rawPartial v ∘ C B completeFrac k = C B e k :=
    funext (fun _ => rawPartial_complete hv _)
  have ha (k : ℤ) : rawPartial v ∘ A B completeFrac k = A B e k :=
    funext (fun _ => rawPartial_complete hv _)
  have hg : (G B completeFrac 0).map (rawPartial v) = G B e 0 :=
    Matrix.ext (fun _ _ => rawPartial_complete hv _)
  have hz₁ : C B e 0 = 0 := by
    funext j
    have := hb.cut_bounds j
    simp [C,e,capDelta,show (B.a : ℤ) - B.cut j ≠ v by omega]
  have hz₂ : A B e (-1) = 0 := by
    funext j
    have := hb.cut_bounds j
    simp [A,e,capDelta,show -(B.d : ℤ) + B.a + B.cut j ≠ v by omega]
  have hdet := isUnit_iff_ne_zero.mpr (G_zero_det_ne_zero hb)
  fin_cases i <;> simp only [jetRows, jetColumn, Matrix.cons_val_zero', Matrix.cons_val_succ',
    T_zero, P_zero, Q_zero, zero_sub,
    Z_neg_one hb (fun _ h => completeFrac_of_neg h), map_sub, map_neg, partial_contraction _ _ _ _ hdet,
    hc, ha, hg, hz₁, hz₂, zero_dotProduct, dotProduct_zero, rawPartial_complete hv] <;> abel

private theorem column_congr {F : Type*} [Field F] (hb : B.Valid) {h h' : ℤ → F}
    (he : AgreeThrough (B.d : ℤ) h h') (v : ℤ) : jetColumn B h' v = jetColumn B h v := by
  have hG : G B h' 0 = G B h 0 := by
    ext i j; apply he; have hh := G_period_bound hb 0 i j
    simp only [zero_mul, zero_add, one_mul] at hh ⊢
    omega
  have hC (k : ℤ) (hk : k ≤ 1) : C B h' k = C B h k := by
    funext j; apply he
    refine (C_index_le hb _ _).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (show (0 : ℤ) ≤ B.d by positivity)
  have hA (k : ℤ) (hk : k ≤ 0) : A B h' k = A B h k := by
    funext j; apply he
    refine (A_period_bound hb _ _).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show k+1 ≤ 1 by omega)
      (show (0 : ℤ) ≤ B.d by positivity)
  simp only [jetColumn, hG, hC 0 (by decide), hC 1 le_rfl, hA 0 le_rfl, hA (-1) (by decide)]

private theorem map_native_column {F : Type*} [Field F] (f : K →+* F) (hb : B.Valid) (v : ℤ)
    (i : Fin 4) : f (jetColumn B completeFrac v i) = jetColumn B (f ∘ completeFrac) v i := by
  have hD : ((G B completeFrac 0)⁻¹).map f = (G B (f ∘ completeFrac) 0)⁻¹ :=
    map_regular_inverse f _ (isUnit_iff_ne_zero.mpr (G_zero_det_ne_zero hb))
  have hn i j : f ((G B completeFrac 0)⁻¹ i j) = (G B (f ∘ completeFrac) 0)⁻¹ i j :=
    congrArg (fun N : Matrix (Fin (r+1)) (Fin (r+1)) F => N i j) hD
  simp only [G, Function.comp_apply] at hn
  fin_cases i <;> simp only [jetColumn, Matrix.cons_val_zero', Matrix.cons_val_succ',
    dotProduct, Matrix.mulVec, Matrix.vecMul, map_sub, map_add, map_sum, map_mul,
    hn, A, C, G, Matrix.of_apply, map_delta, Function.comp_apply]

/-- Exact finite response to an arbitrary change of one translated coordinate.
All four rows, including the moving inverse, use the actual base derivative. -/
theorem jetRows_bump {F : Type*} [Field F] (f : K →+* F) (hb : B.Valid)
    {h : ℤ → F} (hbase : AgreeThrough (B.d : ℤ) (f ∘ completeFrac) h)
    {k v : ℤ} (hk : 0 < k) (hv : 0 < v) (c : F) (i : Fin 4) :
    jetRows B (lapBump h k B.d v c) k i - jetRows B h k i =
      f (rawPartial v (jetRows B completeFrac 0 i)) * c := by
  let h' := lapBump h k B.d v c
  let e := capDelta F v
  have hag := bump_agree h k B.d hv c
  have hU : U B h' k - U B h k = c * e B.a := by simp [h',e,U,lapBump]
  have hA : A B h' k - A B h k = c • A B e 0 := by
    funext j
    simp [h',e,A,lapBump,add_sub_cancel_left,add_assoc]
  have hC : C B h' (k+1) - C B h (k+1) = c • C B e 1 := by
    funext j
    have hj : (k+1)*(B.d : ℤ)+B.a-B.cut j-k*B.d = B.d+B.a-B.cut j := by ring
    simp [h',e,C,lapBump,hj]
  have hG : G B h' k - G B h k = c • G B e 0 := by
    ext p q
    have hj : k*(B.d : ℤ)+B.a+B.cut p-B.cut q-k*B.d = B.a+B.cut p-B.cut q := by ring
    simp [h',e,G,lapBump,hj]
  dsimp only [h',e] at hU hA hC hG
  rw [native_column hb hv, map_native_column f hb, ← column_congr hb hbase]
  fin_cases i <;> simp only [jetRows, jetColumn, Matrix.cons_val_zero', Matrix.cons_val_succ',
    T_period_response hb hag, P_affine_response hb hk hag,
    Q_affine_response hb hk hag, Z_prev_affine_response hb hk hag, hU, hA, hC, hG,
    Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul] <;> ring

private theorem jetRows_stable {F : Type*} [Field F] (hb : B.Valid) {h h' : ℤ → F} {k : ℤ}
    (hk : 0 < k) (he : AgreeThrough ((k+1)*B.d) h h') : jetRows B h' k = jetRows B h k := by
  have hbase : AgreeThrough (k*B.d) h h' := by
    intro j hj; apply he; rw [add_mul, one_mul]; omega
  have hU : U B h' k = U B h k := by
    apply he; rw [add_mul, one_mul]; have := hb.last; omega
  have hG : G B h' k = G B h k := by
    ext i j; apply he; have := G_period_bound hb k i j; omega
  have hA : A B h' k = A B h k := by funext i; apply he; exact A_period_bound hb k i
  have hC : C B h' (k+1) = C B h (k+1) := by funext i; apply he; exact C_index_le hb _ i
  funext i
  apply sub_eq_zero.mp
  fin_cases i <;> simp [jetRows, T_period_response hb hbase, P_affine_response hb hk hbase,
    Q_affine_response hb hk hbase, Z_prev_affine_response hb hk hbase, hU,hG,hA,hC]

private def triple {F : Type*} [Field F] (conn : Bool) (x : Fin 4 → F) : Fin 3 → F :=
  if conn then ![x 0,x 3,x 1-x 2] else ![x 0,x 1,x 2]

private theorem triple_congr_linear {F : Type*} [Field F] {x y a : Fin 4 → F} (c : F)
    (conn : Bool) (he : ∀ j, y j - x j = a j*c) (i : Fin 3) :
    triple conn y i - triple conn x i = triple conn a i*c := by
  cases conn <;> fin_cases i <;> simp [triple] <;> first | apply he | linear_combination he 1 - he 2

private theorem base_triple {F : Type*} [Field F] (f : K →+* F) (conn : Bool)
    (x : Fin 4 → K) (v : ℤ) (i : Fin 3) :
    triple conn (fun j => f (rawPartial v (x j))) i = f (rawPartial v (triple conn x i)) := by
  cases conn <;> fin_cases i <;> simp [triple, map_sub]

private theorem base_le_band (_ : B.Valid) {k : ℤ} (hk : 0 < k) :
    (B.d : ℤ) ≤ k*B.d := by
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ k by omega)
    (show 0 ≤ (B.d:ℤ) by positivity)

private theorem agree_trans {F : Type*} [Field F] {h h' h'' : ℤ → F} {u v : ℤ}
    (hu : u ≤ v) (ha : AgreeThrough u h h') (hb : AgreeThrough v h' h'') :
    AgreeThrough u h h'' := fun j hj => (hb j (hj.trans hu)).trans (ha j hj)

private theorem prescribe_triple {F : Type*} [Field F] (f : K →+* F) (hb : B.Valid)
    (conn : Bool) {k : ℤ} (hk : 0 < k) (raw : Fin 3 → ℤ) (hr : ∀ i, 0 < raw i)
    (hdet : (rawJacobian (triple conn (jetRows B completeFrac 0)) raw).det ≠ 0)
    (h : ℤ → F) (hbase : AgreeThrough (B.d : ℤ) (f ∘ completeFrac) h)
    (target : Fin 3 → F) :
    ∃ h', AgreeThrough (k*B.d) h h' ∧ triple conn (jetRows B h' k) = target := by
  let J := rawJacobian (triple conn (jetRows B completeFrac 0)) raw
  have hu : (f.mapMatrix J).det ≠ 0 := by rw [← f.map_det]; exact (map_ne_zero_iff f f.injective).2 hdet
  obtain ⟨c, hc⟩ := (affine_response_bijective (f.mapMatrix J) (triple conn (jetRows B h k)) hu).2 target
  let h₁ := lapBump h k B.d (raw 0) (c 0)
  let h₂ := lapBump h₁ k B.d (raw 1) (c 1)
  let h₃ := lapBump h₂ k B.d (raw 2) (c 2)
  have ha := bump_agree h k B.d (hr 0) (c 0)
  have hb' := bump_agree h₁ k B.d (hr 1) (c 1)
  have hc' := bump_agree h₂ k B.d (hr 2) (c 2)
  have step (g : ℤ → F) (hg : AgreeThrough (B.d : ℤ) (f ∘ completeFrac) g) (j : Fin 3) (i : Fin 3) :
      triple conn (jetRows B (lapBump g k B.d (raw j) (c j)) k) i -
        triple conn (jetRows B g k) i = f (J i j) * c j := by
    exact (triple_congr_linear (c j) conn (jetRows_bump f hb hg hk (hr j) (c j)) i).trans
      (congrArg (· * c j) (base_triple f conn _ _ i))
  have hb₁ := agree_trans (base_le_band hb hk) hbase ha
  have hb₂ := agree_trans (base_le_band hb hk) hb₁ hb'
  refine ⟨h₃, agree_trans le_rfl (agree_trans le_rfl ha hb') hc', ?_⟩
  funext i
  have ht := congrFun hc i
  change triple conn (jetRows B h k) i + ∑ j, f (J i j)*c j = target i at ht
  rw [Fin.sum_univ_three] at ht
  have h1 := step h hbase 0 i
  have h2 := step h₁ hb₁ 1 i
  have h3 := step h₂ hb₂ 2 i
  change triple conn (jetRows B h₁ k) i - _ = _ at h1
  change triple conn (jetRows B h₂ k) i - _ = _ at h2
  change triple conn (jetRows B h₃ k) i - _ = _ at h3
  linear_combination ht + h1 + h2 + h3

/-- The four stream entries consumed by the bounded cut selector. In the connected case
one prescribes the interior sequence starting at degree zero, one lap behind the others. -/
noncomputable def periodRead {F : Type*} [Field F] (conn : Bool) (B : Period (r+1))
    (h : ℤ → F) (k : ℤ) : Fin 4 → F :=
  if conn then jetRows B h k else ![stream B h false false k, stream B h true false k,
    stream B h false true k, stream B h true true k]

private theorem finite_prescribe {F : Type*} [Field F] (f : K →+* F) (hb : B.Valid) (conn : Bool)
    (oneLap : ∀ k : ℤ, 0 < k → ∀ h : ℤ → F, AgreeThrough (B.d : ℤ) (f ∘ completeFrac) h →
      ∀ t, ∃ h', AgreeThrough (k * B.d) h h' ∧ periodRead conn B h' k = t)
    (stable : ∀ k : ℤ, 0 < k → ∀ h h' : ℤ → F, AgreeThrough (B.d : ℤ) (f ∘ completeFrac) h →
      AgreeThrough ((k+1)*B.d) h h' → periodRead conn B h' k = periodRead conn B h k)
    (m : ℕ) (target : ℕ → Fin 4 → F) :
    ∃ h, AgreeThrough (B.d : ℤ) (f ∘ completeFrac) h ∧
      ∀ k : ℕ, 0 < k → k ≤ m → periodRead conn B h k = target k := by
  induction m with
  | zero => exact ⟨f ∘ completeFrac, fun _ _ => rfl, fun _ hk hle => by omega⟩
  | succ m ih =>
    obtain ⟨h,hh,hm⟩ := ih
    have hk : 0 < ((m+1 : ℕ) : ℤ) := by positivity
    obtain ⟨h',hh',ht⟩ := oneLap _ hk h hh (target (m+1))
    refine ⟨h',agree_trans (base_le_band hb hk) hh hh',fun k hk' hle => ?_⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ht
    · refine (stable k (by exact_mod_cast hk') h h' hh fun j hj => hh' j (hj.trans ?_)).trans
        (hm _ hk' (by omega))
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

private theorem columns_at_endpoint (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d) :
    let z := stream B completeFrac true true (-1)
    jetColumn B completeFrac B.d = ![0,z,z,0] := by
  let D := (G B completeFrac 0)⁻¹
  have hd := hb.cut_bounds (Fin.last r)
  have hp := hb.pos
  have hfirst := hb.cut_bounds (0 : Fin (r+1))
  have had : (B.a : ℤ) < B.d := by omega
  have hG : G B (capDelta K B.d) 0 = 0 := by
    ext i j
    have hg := G_period_bound hb 0 i j
    simp only [zero_mul,zero_add,one_mul] at hg
    change capDelta K B.d (0*B.d+B.a+B.cut i-B.cut j) = 0
    simp [capDelta, show (B.a : ℤ)+B.cut i-B.cut j ≠ B.d by omega]
  have hA : A B (capDelta K B.d) 0 = A B completeFrac (-1) := by
    funext i
    have hi := hb.cut_bounds i
    change capDelta K B.d (0*B.d+B.a+B.cut i) = completeFrac ((-1)*B.d+B.a+B.cut i)
    by_cases h : B.cut i + B.a = B.d
    · simp [capDelta,show (B.a : ℤ)+B.cut i = B.d by omega,
        show -(B.d : ℤ)+B.a+B.cut i = 0 by omega]
    · simp [capDelta, show (B.a : ℤ)+B.cut i ≠ B.d by omega,
        completeFrac_of_neg (show -(B.d : ℤ)+B.a+B.cut i < 0 by omega)]
  have hC : C B (capDelta K B.d) 1 = C B completeFrac 0 := by
    funext i
    have hi := hb.cut_bounds i
    by_cases h : B.cut i = B.a
    · simp [C,capDelta,h]
    · simp [C,capDelta,show (B.d : ℤ)+B.a-B.cut i ≠ B.d by omega,
        completeFrac_of_neg (show (B.a : ℤ)-B.cut i < 0 by omega)]
  funext i
  fin_cases i <;> simp [jetColumn,hG,hA,hC,capDelta,had.ne,
    Z_neg_one hb (fun _ h => completeFrac_of_neg h), dotProduct_mulVec]

theorem connected_prescription {F : Type*} [Field F] (f : K →+* F) (hb : B.Valid)
    (hc : ConnectedCuts B) (he : B.cut (Fin.last r) + B.a = B.d)
    (hd : ¬ (connectedFlags hb hc).SameFlags
      (connectedFlags (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc)))
    (m : ℕ) (target : ℕ → Fin 4 → F) :
    ∃ h, AgreeThrough (B.d : ℤ) (f ∘ completeFrac) h ∧
      ∀ k : ℕ, 0 < k → k ≤ m → periodRead true B h k = target k := by
  obtain ⟨b,u,hb0,hba,hau,_,hm⟩ := connected_rank_columns hb hc he hd
  have ha : (0:ℤ) < B.a := by exact_mod_cast hb.pos
  let raw : Fin 3 → ℤ := ![(B.a : ℤ),b,u]
  have hr (i) : 0 < raw i := by fin_cases i <;> first | exact ha | exact hb0 | exact ha.trans hau
  have hdet : (rawJacobian (triple true (jetRows B completeFrac 0)) raw).det ≠ 0 := by
    change (rawJacobian ![stream B completeFrac false false 0,stream B completeFrac true true (0-1),
      stream B completeFrac true false 0-stream B completeFrac false true 0] raw).det ≠ 0
    rw [T_zero,show (0-1 : ℤ) = -1 by decide,show raw = _ from rfl,
      three_raw_det ha hb0 (ha.trans hau) hba.ne' hau.ne]
    exact hm
  let z := stream B completeFrac true true (-1)
  have hzne : z ≠ 0 := by
    change stream B completeFrac true true (-1) ≠ 0
    rw [Z_neg_one hb (fun _ h => completeFrac_of_neg h),
      C_zero hb (fun _ h => completeFrac_of_neg h) completeFrac_zero,
      A_neg_one hb (fun _ h => completeFrac_of_neg h) completeFrac_zero, ite_eq_left he,
      single_dotProduct,one_mul,G_zero_eq_connected_matrix hb hc]
    exact neg_ne_zero.mpr (by rw [Matrix.mulVec_single_one]; exact component_corner_ne_zero _)
  apply finite_prescribe f hb true _ (fun _ hk _ _ _ hh => jetRows_stable hb hk hh) m target
  intro k hk h hh t
  obtain ⟨g,hg,ht⟩ := prescribe_triple f hb true hk raw hr hdet h hh (triple true t)
  let c := (t 1 - jetRows B g k 1) / f z
  let g' := lapBump g k B.d B.d c
  have hdp : (0:ℤ) < B.d := by have := hb.last; omega
  have hD := jetRows_bump f hb (agree_trans (base_le_band hb hk) hh hg) hk hdp c
  have hcol := columns_at_endpoint hb he
  have hdif (i) : jetRows B g' k i - jetRows B g k i = f (![0,z,z,0] i) * c := by
    rw [hD i, native_column hb hdp, hcol]
  have hnew : f z * c = t 1 - jetRows B g k 1 := by
    dsimp [c]
    field_simp [(map_ne_zero_iff f f.injective).mpr hzne]
  refine ⟨g',agree_trans le_rfl hg (bump_agree g k B.d hdp c),?_⟩
  have hT := congrFun ht 0
  have hZ := congrFun ht 1
  have hW := congrFun ht 2
  change jetRows B g k 0 = t 0 at hT
  change jetRows B g k 3 = t 3 at hZ
  change jetRows B g k 1 - jetRows B g k 2 = t 1 - t 2 at hW
  funext i
  change jetRows B g' k i = t i
  have hT' : jetRows B g' k 0 = t 0 := by
    have he : jetRows B g' k 0 - jetRows B g k 0 = f 0 * c := hdif 0
    simp only [map_zero, zero_mul, sub_eq_zero] at he
    exact he.trans hT
  have hp' : jetRows B g' k 1 = t 1 := by
    have he : jetRows B g' k 1 - jetRows B g k 1 = f z*c := hdif 1
    linear_combination he + hnew
  have hq' : jetRows B g' k 2 = t 2 := by
    have he : jetRows B g' k 2 - jetRows B g k 2 = f z*c := hdif 2
    linear_combination he + hnew - hW
  have hz' : jetRows B g' k 3 = t 3 := by
    have he : jetRows B g' k 3 - jetRows B g k 3 = f 0 * c := hdif 3
    simp only [map_zero, zero_mul, sub_eq_zero] at he
    exact he.trans hZ
  fin_cases i <;> first | exact hT' | exact hp' | exact hq' | exact hz'

private theorem base_faces {F : Type*} [Field F] (f : K →+* F) (hb : B.Valid)
    {h : ℤ → F} (hh : AgreeThrough (B.d : ℤ) (f ∘ completeFrac) h) :
    C B h 0 ᵥ* (G B h 0)⁻¹ = f ∘ (C B completeFrac 0 ᵥ* (G B completeFrac 0)⁻¹) ∧
    (G B h 0)⁻¹ *ᵥ A B h (-1) = f ∘ ((G B completeFrac 0)⁻¹ *ᵥ A B completeFrac (-1)) := by
  have hG : G B h 0 = f.mapMatrix (G B completeFrac 0) := by
    ext i j; apply hh
    have hx := G_period_bound hb 0 i j
    simp only [zero_mul, zero_add, one_mul] at hx ⊢
    omega
  have hC : C B h 0 = f ∘ C B completeFrac 0 := by
    funext i; apply hh; have hx := C_index_le hb 0 i; simp only [zero_mul, zero_add] at hx ⊢; omega
  have hA : A B h (-1) = f ∘ A B completeFrac (-1) := by
    funext i; apply hh
    have hx := A_period_bound hb (-1) i
    simp only [neg_add_cancel, zero_mul] at hx
    omega
  rw [hG,hA,hC,← map_regular_inverse f _ (isUnit_iff_ne_zero.mpr (G_zero_det_ne_zero hb))]
  exact ⟨funext (fun i => (f.map_vecMul _ _ i).symm),
    funext (fun i => (f.map_mulVec _ _ i).symm)⟩

/-- Finite physical realization for distinct equispan end components. `left`
and `right` are their inner-facing tips on the original board. The only
component input is its native cap and the support of its native inverse row
or column; there is no rank or response assumption. -/
theorem distinct_prescription {F : Type*} [Field F] (f : K →+* F) (hb : B.Valid)
    (J : Flags n) (L : Flags m) (left right : Fin (r+1))
    (hj : ∀ i, J.x i - J.y i = B.a) (hl : ∀ i, L.x i - L.y i = B.a)
    (hjx : J.x (Fin.last n) = B.cut left) (hlx : L.x (Fin.last m) = J.x (Fin.last n))
    (hspan : (B.cut left : ℤ) + B.cut right = B.d)
    (hgap : B.cut left + B.a < B.cut right) (hd : ¬ J.SameFlags L)
    (hP : stream B completeFrac true false 0 = completeFrac B.a - J.ratio B.a)
    (hQ : stream B completeFrac false true 0 = completeFrac B.a - L.ratio B.a)
    (hL : (∀ i, left < i → (C B completeFrac 0 ᵥ* (G B completeFrac 0)⁻¹) i = 0) ∧
      (C B completeFrac 0 ᵥ* (G B completeFrac 0)⁻¹) left ≠ 0)
    (hR : (∀ i, i < right → ((G B completeFrac 0)⁻¹ *ᵥ A B completeFrac (-1)) i = 0) ∧
      ((G B completeFrac 0)⁻¹ *ᵥ A B completeFrac (-1)) right ≠ 0)
    (bound : ℕ) (target : ℕ → Fin 4 → F) :
    ∃ h, AgreeThrough (B.d : ℤ) (f ∘ completeFrac) h ∧
      ∀ k : ℕ, 0 < k → k ≤ bound → periodRead false B h k = target k := by
  obtain ⟨u,hau,hut,hm⟩ := distinct_cap_minor J L hj hl hlx.symm hd
  let a := (B.a : ℤ)
  let top := a + B.cut left
  let high := top + B.cut left
  have ha : 0 < a := by change (0 : ℤ) < B.a; exact_mod_cast hb.pos
  have hcut := hb.cut_bounds left
  have htop : u < top := by simpa only [hjx] using hut
  have hhigh : top < high := by dsimp [top,high,a]; omega
  have hhd : high < B.d := by dsimp [top,high,a]; omega
  let raw : Fin 3 → ℤ := ![a,u,top]
  have hr (i) : 0 < raw i := by
    fin_cases i <;> simp [raw] <;> omega
  have hdet : (rawJacobian (triple false (jetRows B completeFrac 0)) raw).det ≠ 0 := by
    change (rawJacobian ![stream B completeFrac false false 0,stream B completeFrac true false 0,
      stream B completeFrac false true 0] ![a,u,top]).det ≠ 0
    rw [T_zero,hP,hQ,three_raw_det ha (ha.trans hau) ((ha.trans hau).trans htop) hau.ne (hau.trans htop).ne]
    simpa only [hjx,rawPartial_cap (ha.trans hau),rawPartial_cap ((ha.trans hau).trans htop)] using hm
  let l := C B completeFrac 0 ᵥ* (G B completeFrac 0)⁻¹
  let w := (G B completeFrac 0)⁻¹ *ᵥ A B completeFrac (-1)
  let slope := f (l left) * f (w right)
  have hslope : slope ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff f f.injective).mpr hL.2) ((map_ne_zero_iff f f.injective).mpr hR.2)
  have lead (k : ℤ) (hk : 0 < k) (h h' : ℤ → F)
      (hh : AgreeThrough (B.d : ℤ) (f ∘ completeFrac) h)
      (hag : AgreeThrough (k*B.d+high-1) h h') :
      stream B h' true true k - stream B h true true k =
        slope * (h' (k*B.d+high) - h (k*B.d+high)) := by
    have eq : (k+1)*(B.d:ℤ)+B.a+B.cut left-B.cut right = k*B.d+high := by
      dsimp [high,top,a]; rw [add_mul,one_mul]; omega
    have ⟨hl',hr'⟩ := base_faces f hb hh
    have hL' i (hi : left < i) : (C B h 0 ᵥ* (G B h 0)⁻¹) i = 0 := by simp [hl',hL.1 i hi]
    have hR' i (hi : i < right) : ((G B h 0)⁻¹ *ᵥ A B h (-1)) i = 0 := by simp [hr',hR.1 i hi]
    have hs := Z_leading_response hb hk left right hL' hR' (by rwa [eq] : AgreeThrough _ h h')
    simpa only [eq,hl',hr',Function.comp_apply] using hs
  have low3 (k : ℤ) (hk : 0 < k) (h h' : ℤ → F)
      (hh : AgreeThrough (B.d : ℤ) (f ∘ completeFrac) h)
      (hag : AgreeThrough (k*B.d+high-1) h h') (i : Fin 3) :
      triple false (jetRows B h' k) i = triple false (jetRows B h k) i := by
    have ⟨hl',hr'⟩ := base_faces f hb hh
    have hL' j (hj : left < j) : (C B h 0 ᵥ* (G B h 0)⁻¹) j = 0 := by simp [hl',hL.1 _ hj]
    have hR' j (hj : j < right) : ((G B h 0)⁻¹ *ᵥ A B h (-1)) j = 0 := by simp [hr',hR.1 _ hj]
    have eq : (k+1)*(B.d:ℤ)+B.a-B.cut right = k*B.d+top := by
      dsimp [top,a]; rw [add_mul,one_mul]; omega
    fin_cases i
    · apply sub_eq_zero.mp
      change stream B h' false false k - stream B h false false k = 0
      rw [T_index_response hb (fun j hj => hag j (by omega)), hag _ (by omega), sub_self]
    · apply sub_eq_zero.mp
      change stream B h' true false k - stream B h true false k = 0
      rw [P_leading_response hb hk left hL' (fun j hj => hag j (by dsimp [top,a] at hhigh; omega)),
        hag _ (by dsimp [top,a] at hhigh; omega),sub_self,mul_zero]
    · apply sub_eq_zero.mp
      change stream B h' false true k - stream B h false true k = 0
      rw [Q_leading_response hb hk right hR' (fun j hj => hag j (by rw [eq] at hj; omega)),
        eq,hag _ (by omega),sub_self,mul_zero]
  apply finite_prescribe f hb false _ _ bound target
  · intro k hk h hh t
    obtain ⟨g,hg,ht⟩ := prescribe_triple f hb false hk raw hr hdet h hh (triple false t)
    have hgb := agree_trans (base_le_band hb hk) hh hg
    let c := (t 3 - stream B g true true k) / slope
    let g' := lapBump g k B.d high c
    have hhi : 0 < high := ((ha.trans hau).trans htop).trans hhigh
    have hag : AgreeThrough (k*B.d+high-1) g g' := by
      intro j hj
      simp [g',lapBump,capDelta,show j-k*B.d ≠ high by omega]
    have hi : g' (k*B.d+high) - g (k*B.d+high) = c := by simp [g',lapBump,capDelta]
    have hhZ := lead k hk g g' hgb hag
    rw [hi,show slope*c = t 3 - stream B g true true k by dsimp [c]; field_simp [hslope]] at hhZ
    refine ⟨g', agree_trans le_rfl hg (bump_agree g k B.d hhi c), ?_⟩
    funext i
    fin_cases i
    · exact (low3 k hk g g' hgb hag 0).trans (congrFun ht 0)
    · exact (low3 k hk g g' hgb hag 1).trans (congrFun ht 1)
    · exact (low3 k hk g g' hgb hag 2).trans (congrFun ht 2)
    · exact sub_left_inj.mp hhZ
  · intro k hk h h' hh hag
    have hh' : AgreeThrough (k*B.d+high-1) h h' := by
      intro j hj; apply hag; rw [add_mul,one_mul]; omega
    have hhZ := lead k hk h h' hh hh'
    rw [hag _ (by rw [add_mul,one_mul]; omega),sub_self,mul_zero] at hhZ
    funext i
    fin_cases i
    · exact low3 k hk h h' hh hh' 0
    · exact low3 k hk h h' hh hh' 1
    · exact low3 k hk h h' hh hh' 2
    · exact sub_eq_zero.mp hhZ

end Translation

end SkewRibbonThickening.BoundaryResponse
