/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.Pencil
import SkewExistenceAyb.Algebra.SignedIndicators
import SkewExistenceAyb.Boundary.PairedInput
import SkewExistenceAyb.Components.Leading
import SkewExistenceAyb.Components.Factorization

/-!
# The first insertion: opposite color lists

`eq:sign-opposite`, first equality: if the signed indicator `Z` on the neutral positions of the
erasure `E` preserves the output pairs of the board of `c = U_{E^*}/U_E`, then the installations
of its positive and negative parts have the same skew Schur function.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing

section Irreducible

variable {N a : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The pencil is homogeneous in the index weight. -/
theorem pencil_isWeightedHomogeneous (rB cA : Fin a → Fin (N + 1)) (p : σ → Fin (N + 1))
    (z : σ → Bool) : ∃ w, MvPolynomial.IsWeightedHomogeneous lambdaWeight (pencil rB cA p z) w := by
  set row : Fin a ⊕ σ → ℕ := fun r => (Sum.elim rB p r).val with hrow
  set col : Fin a ⊕ σ → ℕ := fun c => (Sum.elim cA p c).val with hcol
  set W := fun n : ℕ => MvPolynomial.weightedHomogeneousSubmodule (Polynomial ℚ) lambdaWeight n
  set good : PencilRing → ℕ → ℕ → Prop := fun q i j =>
    q ∈ W (i - j) ∧ (i < j → q = 0) with hgood
  have hT : ∀ i j : Fin (N + 1), good ((pencilT N - 1) i j) i.val j.val := by
    intro i j
    have one : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) PencilRing) i j ∈ W (i.val - j.val)
        ∧ (i.val < j.val → (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) PencilRing) i j = 0) := by
      rw [one_apply]
      split_ifs with h
      · subst h
        rw [Nat.sub_self]
        exact ⟨MvPolynomial.isWeightedHomogeneous_one _ _, fun h => absurd h (lt_irrefl _)⟩
      · exact ⟨zero_mem _, fun _ => rfl⟩
    have T : pencilT N i j ∈ W (i.val - j.val) ∧ (i.val < j.val → pencilT N i j = 0) := by
      refine ⟨?_, pencilT_apply_of_lt⟩
      rcases lt_or_ge i.val j.val with h | h
      · rw [pencilT_apply_of_lt h]
        exact zero_mem _
      rw [pencilT_apply_of_le h, hPos]
      split_ifs with h0
      · have e := MvPolynomial.map_X (Polynomial.C : ℚ →+* Polynomial ℚ)
          (⟨i.val - j.val, h0⟩ : ℕ+)
        exact e.symm ▸ MvPolynomial.isWeightedHomogeneous_X (Polynomial ℚ) lambdaWeight
          (⟨i.val - j.val, h0⟩ : ℕ+)
      · rw [map_one, show i.val - j.val = 0 by omega]
        exact MvPolynomial.isWeightedHomogeneous_one _ _
    rw [Matrix.sub_apply]
    exact ⟨sub_mem T.1 one.1, fun h => by rw [T.2 h, one.2 h, sub_zero]⟩
  have hM : ∀ r c, good (installW (pencilT N) rB cA p (pencilZ z) r c) (row r) (col c) := by
    intro r c
    rcases r with b | s
    · exact hT (rB b) (Sum.elim cA p c)
    · have h1 := hT (p s) (Sum.elim cA p c)
      have hz : pencilZ z s ∈ W 0 := by
        rw [pencilZ]
        split_ifs
        exacts [MvPolynomial.isWeightedHomogeneous_C _ _, zero_mem _]
      have one : good ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) PencilRing) (p s) (Sum.elim cA p c))
          (p s).val (Sum.elim cA p c).val := by
        rw [hgood, one_apply]
        dsimp only
        split_ifs with h
        · rw [h, Nat.sub_self]
          exact ⟨MvPolynomial.isWeightedHomogeneous_one _ _, fun h => absurd h (lt_irrefl _)⟩
        · exact ⟨zero_mem _, fun _ => rfl⟩
      refine ⟨add_mem one.1 ?_, fun h => ?_⟩
      · have := MvPolynomial.IsWeightedHomogeneous.mul hz h1.1
        rwa [zero_add] at this
      · change (1 : Matrix _ _ PencilRing) _ _ + _ * (pencilT N - 1) _ _ = 0
        rw [one.2 h, h1.2 h, mul_zero, add_zero]
  refine ⟨∑ r, row r - ∑ c, col c, ?_⟩
  change _ ∈ W _
  rw [pencil, det_apply]
  refine sum_mem fun τ _ => ?_
  have hp : ∏ i, installW (pencilT N) rB cA p (pencilZ z) (τ i) i
      ∈ W (∑ r, row r - ∑ c, col c) := by
    by_cases h : ∀ i, col i ≤ row (τ i)
    · have e : ∑ r, row r - ∑ c, col c = ∑ i, (row (τ i) - col i) := by
        rw [sum_tsub_distrib _ fun i _ => h i, Equiv.sum_comp τ row]
      rw [e]
      exact MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => (hM (τ i) i).1
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [prod_eq_zero (f := fun k => installW (pencilT N) rB cA p (pencilZ z) (τ k) k)
        (mem_univ i) ((hM (τ i) i).2 hi)]
      exact zero_mem _
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact neg_mem hp

/-- Scaling every letter by `2`. -/
private noncomputable def scaleLetters : PencilRing →+* PencilRing :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun k => 2 * MvPolynomial.X k

/-- Scaling `t` by `2`. -/
private noncomputable def scaleT : PencilRing →+* PencilRing :=
  MvPolynomial.map (Polynomial.compRingHom (Polynomial.C 2 * Polynomial.X))

private theorem coeff_scaleLetters (g : PencilRing) (d : ℕ+ →₀ ℕ) :
    (scaleLetters g).coeff d = 2 ^ d.degree * g.coeff d := by
  classical
  have mono : ∀ (e : ℕ+ →₀ ℕ) (b : Polynomial ℚ),
      scaleLetters (MvPolynomial.monomial e b)
        = MvPolynomial.monomial e (2 ^ e.degree * b) := by
    intro e b
    rw [scaleLetters, MvPolynomial.eval₂Hom_monomial, mul_comm (2 ^ e.degree) b,
      MvPolynomial.monomial_eq (s := e), map_mul, map_pow, map_ofNat, mul_assoc]
    congr 1
    rw [Finsupp.prod, Finsupp.prod, Finsupp.degree_apply, ← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => mul_pow _ _ _
  induction g using MvPolynomial.induction_on' with
  | monomial e b =>
    rw [mono, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]

private theorem scale_pencil (rB cA : Fin a → Fin (N + 1)) (p : σ → Fin (N + 1)) (z : σ → Bool) :
    scaleLetters (pencil rB cA p z) = 2 ^ a * scaleT (pencil rB cA p z) := by
  have hz1 : ∀ s, scaleLetters (pencilZ z s) = pencilZ z s := by
    intro s
    rw [pencilZ]
    split_ifs
    exacts [MvPolynomial.eval₂Hom_C _ _ _, map_zero _]
  have hz2 : ∀ s, scaleT (pencilZ z s) = 2 * pencilZ z s := by
    intro s
    rw [pencilZ]
    split_ifs
    · rw [scaleT, MvPolynomial.map_C, Polynomial.coe_compRingHom_apply, Polynomial.X_comp,
        map_mul, show (Polynomial.C (2 : ℚ)) = 2 from map_ofNat _ _, map_ofNat]
    · rw [map_zero, mul_zero]
  have hT : ∀ i j : Fin (N + 1),
      scaleLetters ((pencilT N - 1) i j) = 2 * (pencilT N - 1) i j
        ∧ scaleT ((pencilT N - 1) i j) = (pencilT N - 1) i j := by
    intro i j
    rw [Matrix.sub_apply, one_apply]
    rcases lt_trichotomy i.val j.val with h | h | h
    · rw [pencilT_apply_of_lt h, ite_eq_right (fun e => by rw [e] at h; omega), sub_zero,
        map_zero, map_zero, mul_zero]
      exact ⟨rfl, rfl⟩
    · have e : i = j := Fin.ext h
      rw [ite_eq_left e, pencilT_apply_of_le h.ge, show i.val - j.val = 0 by omega, hPos,
        dite_eq_right (lt_irrefl 0), map_one, sub_self, map_zero, map_zero, mul_zero]
      exact ⟨rfl, rfl⟩
    · have h0 : 0 < i.val - j.val := by omega
      have eX : pencilT N i j = MvPolynomial.X ⟨i.val - j.val, h0⟩ := by
        rw [pencilT_apply_of_le h.le, hPos, dite_eq_left h0]
        exact MvPolynomial.map_X _ _
      rw [ite_eq_right (fun e => by rw [e] at h; omega), sub_zero, eX]
      exact ⟨MvPolynomial.eval₂Hom_X' _ _ _, MvPolynomial.map_X _ _⟩
  have one : ∀ (φ : PencilRing →+* PencilRing) (i j : Fin (N + 1)),
      φ ((1 : Matrix _ _ PencilRing) i j) = (1 : Matrix _ _ PencilRing) i j := by
    intro φ i j
    rw [one_apply, apply_ite φ, map_one, map_zero]
  set M := installW (pencilT N) rB cA p (pencilZ z) with hM
  have key : M.map scaleLetters = Matrix.of fun r c =>
      (Sum.elim (fun _ => (2 : PencilRing)) (fun _ => 1) r) * (M.map scaleT) r c := by
    ext1 r c
    rw [map_apply, of_apply, map_apply, hM]
    rcases r with b | s
    · change scaleLetters ((pencilT N - 1) _ _) = 2 * scaleT ((pencilT N - 1) _ _)
      rw [(hT _ _).1, (hT _ _).2]
    · change scaleLetters ((1 : Matrix _ _ PencilRing) _ _ + _ * (pencilT N - 1) _ _)
        = 1 * scaleT ((1 : Matrix _ _ PencilRing) _ _ + _ * (pencilT N - 1) _ _)
      rw [one_mul, map_add, map_add, map_mul, map_mul, one, one, (hT _ _).1, (hT _ _).2, hz1, hz2]
      ring
  rw [pencil, ← hM, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, key, det_mul_column, Fintype.prod_sum_type]
  simp

/-- **The pencil of a connected erasure is irreducible.** -/
theorem irreducible_pencil {rB cA : Fin a → Fin (N + 1)} {p : σ → Fin (N + 1)} (z : σ → Bool)
    (hrB : Function.Injective rB) (hcA : Function.Injective cA) (hp : Function.Injective p)
    (hBA : ∀ b c, rB b ≠ cA c) (hBS : ∀ b s, rB b ≠ p s) (hSA : ∀ s c, p s ≠ cA c)
    {E : Diagram} (hE : IsConnectedSkew E)
    (hX : Set.range (fun b => (rB b).val) = ↑(boundaryX E))
    (hY : Set.range (fun c => (cA c).val) = ↑(boundaryY E)) :
    Irreducible (pencil rB cA p z) := by
  have range_false : ∀ g : Fin a → ℕ, Set.range (Sum.elim g
      (fun s : {s : σ // (fun _ => false) s = true} => (p s.1).val)) = Set.range g := by
    intro g
    have : IsEmpty {s : σ // (fun _ => false) s = true} := ⟨fun s => Bool.false_ne_true s.2⟩
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun s : {s : σ // (fun _ => false) s = true} =>
      (p s.1).val), Set.union_empty]
  obtain ⟨ε, hε, hdet⟩ := det_installMatrix_lamT (f := fun _ => false) hrB hcA hp hBA hBS hSA hE
    ((range_false _).trans hX) ((range_false _).trans hY)
  have h0 := map_eval_pencil rB cA p z 0 (fun _ => false) (fun s => by simp)
  rw [hdet] at h0
  obtain ⟨S⟩ := nonempty_seats hE
  set d := sortedExp S.x S.y with hd
  have ha : a = S.rows + 1 := by
    have h1 : Set.range (fun b => (rB b).val) = Set.range S.x := by
      rw [hX, ← S.image_x, coe_image, coe_univ, Set.image_univ]
    have h2 := congrArg Set.ncard h1
    have h3 : Function.Injective fun b => (rB b).val := fun x y h => hrB (Fin.ext h)
    rw [Set.ncard_range_of_injective h3, Set.ncard_range_of_injective S.x_mono.injective,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_fin] at h2
    exact h2
  have hdeg : d.degree = a := by
    have h1 : ∀ i, (hExp (S.x i - S.y i)).degree = 1 := fun i => by
      have := S.y_lt_x i
      rw [hExp, dite_eq_left (by omega)]
      exact Finsupp.degree_single _ _
    rw [hd, sortedExp, map_sum, sum_congr rfl fun i _ => h1 i, ha]
    simp
  -- the sorted coefficient does not depend on `t`
  set c := (pencil rB cA p z).coeff d with hc
  have hcomp : c.comp (Polynomial.C 2 * Polynomial.X) = c := by
    have h1 := congrArg (fun P : PencilRing => P.coeff d) (scale_pencil rB cA p z)
    have h2 : (2 ^ a : PencilRing) = MvPolynomial.C (2 ^ a) := by
      rw [map_pow, map_ofNat]
    simp only [coeff_scaleLetters, h2, MvPolynomial.coeff_C_mul, hdeg] at h1
    rw [scaleT, MvPolynomial.coeff_map, Polynomial.coe_compRingHom_apply] at h1
    exact (mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h1).symm
  have hconst : c = Polynomial.C (c.eval 0) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    refine Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.1
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_))
    have h1 := congrArg (fun P : Polynomial ℚ => P.coeff n) hcomp
    simp only [Polynomial.comp_C_mul_X_coeff] at h1
    have h2 : (1 : ℚ) < 2 ^ n := one_lt_pow₀ one_lt_two (by omega)
    have h3 : c.coeff n * (2 ^ n - 1) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
    exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h2.ne')
  have heval : c.eval 0 = ε := by
    have h1 := congrArg (fun P : MvPolynomial ℕ+ ℚ => P.coeff d) h0
    rw [MvPolynomial.coeff_map, ← hc, MvPolynomial.coeff_smul, hd, S.coeff_sorted,
      smul_eq_mul, mul_one] at h1
    exact h1
  have hε0 : ε ≠ 0 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  obtain ⟨w, hw⟩ := pencil_isWeightedHomogeneous rB cA p z
  refine irreducible_of_pencil lambdaWeight (fun k => k.pos) hw ?_ hε0 (d := d) ?_
  · rw [h0, MvPolynomial.smul_eq_C_mul]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.2 hε0).map MvPolynomial.C)).2
      (Components.irreducible_cellSchur hE)
  · rw [← hc, hconst, heval]

end Irreducible

/-! ### The supports of the two ratios -/

/-- The scaled letters `t l_k` are independent over `ℚ` when `l_k(0) = h_k`. -/
theorem injective_scaledLetters (l : ℕ+ → PowerSeries HField)
    (hl : ∀ k : ℕ+, PowerSeries.constantCoeff (l k) = hK k) :
    Function.Injective (MvPolynomial.eval₂Hom (algebraMap ℚ (PowerSeries HField))
      fun k => PowerSeries.X * l k) := by
  rw [injective_iff_map_eq_zero]
  intro R hR
  set sc : Lambda →+* PencilRing :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
      (fun k => MvPolynomial.C Polynomial.X * MvPolynomial.X k) with hsc
  have hcomp : (specialize l).comp sc
      = MvPolynomial.eval₂Hom (algebraMap ℚ (PowerSeries HField))
        fun k => PowerSeries.X * l k := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun k => ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        (((specialize l).comp sc).comp MvPolynomial.C)
        ((MvPolynomial.eval₂Hom (algebraMap ℚ (PowerSeries HField))
          fun k => PowerSeries.X * l k).comp MvPolynomial.C)) r
    · rw [RingHom.comp_apply, hsc, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', map_mul,
        specialize_C_X, specialize, MvPolynomial.eval₂Hom_X']
  have h1 : specialize l (sc R) = 0 := by
    rw [← RingHom.comp_apply, hcomp]
    exact hR
  set N := R.vars.sup (fun k => (k : ℕ)) + 1 with hN
  have hmem : sc R ∈ earlier N := by
    have : ∀ P : Lambda, (∀ k ∈ P.vars, (k : ℕ) < N) → sc P ∈ earlier N := by
      intro P hP
      rw [hsc, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
      refine sum_mem fun d hd => mul_mem ?_ (prod_mem fun k hk => pow_mem (mul_mem ?_ ?_) _)
      · exact Subalgebra.algebraMap_mem (earlier N) _
      · exact Subalgebra.algebraMap_mem (earlier N) Polynomial.X
      · refine MvPolynomial.X_mem_supported.2 (hP k ?_)
        exact (MvPolynomial.mem_vars k).2 ⟨d, hd, hk⟩
    exact this R fun k hk => Nat.lt_succ_of_le (le_sup (f := fun k : ℕ+ => (k : ℕ)) hk)
  have h2 := eq_zero_of_specialize l (fun k _ => hl k) hmem h1
  have h3 : (MvPolynomial.map (Polynomial.evalRingHom (1 : ℚ))).comp sc = RingHom.id Lambda := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun k => ?_
    · rw [RingHom.comp_apply, hsc, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        MvPolynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, RingHom.id_apply]
    · rw [RingHom.comp_apply, hsc, MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.map_C,
        MvPolynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one, one_mul,
        RingHom.id_apply]
  have h4 := RingHom.congr_fun h3 R
  rwa [RingHom.comp_apply, h2, map_zero, RingHom.id_apply, eq_comm] at h4

/-- **A solution of the specialized input equations is the specialized input.**  `τ` carries the
complete letters to those of the heat `1 + t G`, and `V` solves the equations of `D` up to its
head. -/
theorem map_uA_eq {D : Diagram} (hD : IsConnectedSkew D) {N : ℕ} (hN : span D = N)
    {L : Type*} [Field L] [Algebra (PowerSeries HField) L]
    [FaithfulSMul (PowerSeries HField) L] (τ : HField →+* L)
    (G V : PowerSeries (PowerSeries HField)) (hG : PowerSeries.coeff 0 G = 0)
    (hτ : ∀ m, m < N → τ (hK m) = algebraMap (PowerSeries HField) L
      (PowerSeries.coeff m (1 + PowerSeries.C PowerSeries.X * G)))
    (h0 : PowerSeries.coeff 0 V ≠ 0)
    (hsupp : ∀ k, k ≤ N → k ∉ boundaryY D → PowerSeries.coeff k V = 0)
    (htest : ∀ k ∈ boundaryX D, k ≠ N →
      PowerSeries.coeff k V + PowerSeries.X * PowerSeries.coeff k (G * V) = 0)
    {k : ℕ} (hk : k ≤ N) :
    τ (uA hD k) = algebraMap (PowerSeries HField) L (PowerSeries.coeff k V)
      / algebraMap (PowerSeries HField) L (PowerSeries.coeff 0 V) := by
  obtain ⟨S⟩ := nonempty_seats hD
  set κ := algebraMap (PowerSeries HField) L with hκ
  have hκ0 : κ (PowerSeries.coeff 0 V) ≠ 0 :=
    (map_ne_zero_iff κ (FaithfulSMul.algebraMap_injective _ _)).2 h0
  set v : ℕ → L := fun j => τ (uA hD j) - κ (PowerSeries.coeff j V)
    / κ (PowerSeries.coeff 0 V) with hv
  suffices v k = 0 from sub_eq_zero.1 this
  have vsupp : ∀ j, j ≤ N → j ∉ boundaryY D → v j = 0 := by
    intro j hj hjY
    rw [hv]
    dsimp only
    rw [(isInput_uA hD).support j hjY, hsupp j hj hjY, map_zero, map_zero, zero_div, sub_zero]
  have v0 : v 0 = 0 := by
    rw [hv]
    dsimp only
    rw [uA_zero, map_one, div_self hκ0, sub_self]
  -- the proper tests
  have test : ∀ x ∈ boundaryX D, x ≠ N →
      ∑ j ∈ range (x + 1), τ (hK (x - j)) * v j = 0 := by
    intro x hx hxN
    have hxlt : x < N := by
      obtain ⟨i, rfl⟩ := S.mem_boundaryX.1 hx
      exact lt_of_le_of_ne (hN ▸ S.x_le i) hxN
    have h1 : ∑ j ∈ range (x + 1), τ (hK (x - j)) * τ (uA hD j) = 0 := by
      have h := (isInput_uA hD).test x hx (hN.symm ▸ hxN)
      rw [heat] at h
      have h' := congrArg τ h
      rwa [map_sum, map_zero, sum_congr rfl fun j _ => map_mul τ _ _] at h'
    have h2 : ∑ j ∈ range (x + 1), τ (hK (x - j)) * κ (PowerSeries.coeff j V) = 0 := by
      have e : PowerSeries.coeff x ((1 + PowerSeries.C PowerSeries.X * G) * V) = 0 := by
        rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul]
        exact htest x hx hxN
      rw [mul_comm, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
      have e' := congrArg κ e
      rw [map_sum, map_zero] at e'
      rw [← e']
      refine sum_congr rfl fun j _ => ?_
      rw [hτ _ (by omega), map_mul, mul_comm]
    simp only [hv, mul_sub, mul_div_assoc', sum_sub_distrib, ← sum_div, h1, h2, zero_div,
      sub_zero]
  -- the proper square is invertible
  set M : Matrix (Fin S.rows) (Fin S.rows) Lambda :=
    Matrix.of fun i j => hh ((S.properX i : ℤ) - S.properY j) with hM
  have hdet : (M.map (τ.comp (algebraMap Lambda HField))).det ≠ 0 := by
    have e : (M.map (τ.comp (algebraMap Lambda HField))).det
        = τ (algebraMap Lambda HField M.det) := by
      rw [← RingHom.comp_apply, RingHom.map_det]
      rfl
    rw [e, Ne, map_eq_zero, map_eq_zero_iff _ (IsFractionRing.injective Lambda HField)]
    exact S.properDet_ne_zero
  have hker : M.map (τ.comp (algebraMap Lambda HField)) *ᵥ (fun j => v (S.y j.succ)) = 0 := by
    funext i
    have hxi : S.properX i ∈ boundaryX D := S.mem_boundaryX.2 ⟨_, rfl⟩
    have hxiN : S.properX i < N := hN ▸ S.properX_lt i
    have h := test _ hxi hxiN.ne
    set x := S.properX i with hxdef
    have term : ∀ j : Fin S.rows, (M.map (τ.comp (algebraMap Lambda HField))) i j
        = if S.y j.succ ≤ x then τ (hK (x - S.y j.succ)) else 0 := by
      intro j
      rw [map_apply, hM, of_apply, RingHom.comp_apply, ← hxdef]
      change τ (algebraMap Lambda HField (hh ((x : ℤ) - S.y j.succ))) = _
      split_ifs with hj
      · rw [← Nat.cast_sub hj, hh_natCast, hK]
      · rw [hh_of_neg (by omega), map_zero, map_zero]
    change ∑ j : Fin S.rows, (M.map (τ.comp (algebraMap Lambda HField))) i j
      * v (S.y j.succ) = 0
    simp only [term, ite_mul, zero_mul]
    rw [← sum_filter, ← h]
    have inj : Function.Injective fun j : Fin S.rows => S.y j.succ :=
      S.y_mono.injective.comp (Fin.succ_injective _)
    rw [← sum_image (f := fun j => τ (hK (x - j)) * v j) (g := fun j : Fin S.rows => S.y j.succ)
      (s := univ.filter fun j => S.y j.succ ≤ x) inj.injOn]
    refine sum_subset (fun j hj => ?_) fun j hj hj' => ?_
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hj
      exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 ha).2)
    · have hjx := mem_range.1 hj
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [v0, mul_zero]
      rw [vsupp j (by omega) fun hjY => ?_, mul_zero]
      obtain ⟨a, ha⟩ := S.mem_boundaryY.1 hjY
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ 0 from fun e =>
        hj0 (by rw [← ha, e, S.y_zero]))
      exact hj' (mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, by omega⟩, ha⟩)
  have hzero := eq_zero_of_mulVec_eq_zero hdet hker
  by_cases hkY : k ∈ boundaryY D
  · obtain ⟨a, ha⟩ := S.mem_boundaryY.1 hkY
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [← ha, S.y_zero, v0]
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 ha0
    rw [← ha]
    exact congrFun hzero b
  · exact vsupp k hk hkY

/-! ### The comparison -/

/-- The symmetric board `M_{ij} = c[N - i - j]` of the series `c`. -/
noncomputable def antiBoard (N : ℕ) (c : PowerSeries HField) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  Matrix.of fun i j => if i.val + j.val ≤ N then PowerSeries.coeff (N - i.val - j.val) c else 0

theorem antiBoard_transpose (N : ℕ) (c : PowerSeries HField) :
    (antiBoard N c)ᵀ = antiBoard N c := by
  ext i j
  simp only [transpose_apply, antiBoard, of_apply, add_comm j.val, Nat.sub_right_comm N j.val]

theorem antiBoard_mulVec (N : ℕ) (c : PowerSeries HField) (v : ℕ → HField) (i : Fin (N + 1)) :
    (antiBoard N c *ᵥ fun j => v j.val) i
      = PowerSeries.coeff (N - i.val) (c * PowerSeries.mk v) := by
  have hi := i.isLt
  change ∑ j : Fin (N + 1), antiBoard N c i j * v j.val = _
  rw [mul_comm c, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [antiBoard, of_apply, ite_mul, zero_mul, PowerSeries.coeff_mk]
  rw [Fin.sum_univ_eq_sum_range (fun j => if i.val + j ≤ N then
    PowerSeries.coeff (N - i.val - j) c * v j else 0) (N + 1), ← sum_filter]
  refine sum_congr ?_ fun j _ => mul_comm _ _
  ext j
  rw [mem_filter, mem_range, mem_range]
  omega

/-- The series `c = U_{E^*}/U_E`. -/
noncomputable def reflectedRatio {E : Diagram} (hE : IsConnectedSkew E) : PowerSeries HField :=
  uS (isConnectedSkew_rotate hE) * (uS hE)⁻¹

set_option maxHeartbeats 1600000 in
-- one assembly of the two pencils; the elaboration cost is in the size of the context
/-- **`eq:sign-opposite`**: `s_D = s_F`, and on `[0, N]` the series `U_{F^*}/U_D - 1` and `c - 1`
have the same support.  `E` is the erasure, `S` its neutral
positions, `Z` a signed indicator on `S` whose operator `diag(Z, -Z)` preserves the output pairs
of the board of `c`, and `D = E + Z_+`, `F = E + Z_-`. -/
theorem sign_opposite {E D F : Diagram} (hE : IsConnectedSkew E) (hD : IsConnectedSkew D)
    (hF : IsConnectedSkew F) {N : ℕ} (hNE : span E = N) (hspanD : span D = N)
    (hspanF : span F = N)
    (hAB : Disjoint (boundaryY E) (boundaryX E))
    (A S : Finset (Fin (N + 1))) (hA : ∀ j, j ∈ A ↔ j.val ∈ boundaryY E)
    (hSmem : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)
    (Z : Fin (N + 1) → ℤ) (hZ : ∀ j ∈ S, Z j = 0 ∨ Z j = 1 ∨ Z j = -1)
    (hDX : ∀ k, k ∈ boundaryX D ↔ k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = 1 ∧ j.val = k)
    (hDY : ∀ k, k ∈ boundaryY D ↔ k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = 1 ∧ j.val = k)
    (hFX : ∀ k, k ∈ boundaryX F ↔ k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = -1 ∧ j.val = k)
    (hFY : ∀ k, k ∈ boundaryY F ↔ k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = -1 ∧ j.val = k)
    (hT : ∀ q ∈ (boardSpace (antiBoard N (reflectedRatio hE)) A S).map
        (boardOutput (antiBoard N (reflectedRatio hE)) S),
      ((fun s : S => (Z s.1 : HField) * q.1 s), (fun s : S => -(Z s.1 : HField) * q.2 s))
        ∈ (boardSpace (antiBoard N (reflectedRatio hE)) A S).map
          (boardOutput (antiBoard N (reflectedRatio hE)) S)) :
    cellSchur D = cellSchur F ∧ ∀ n, n ≤ N →
      (PowerSeries.coeff n (uS (isConnectedSkew_rotate hF) * (uS hD)⁻¹) = 0
        ↔ PowerSeries.coeff n (reflectedRatio hE) = 0) := by
  have hN : 0 < N := by
    have := span_pos hE
    omega
  set hE' := isConnectedSkew_rotate hE
  have hspan' : span (rotate E) = N := span_rotate.trans hNE
  set c := reflectedRatio hE with hcdef
  set M := antiBoard N c with hMdef
  obtain ⟨T⟩ := nonempty_seats hE
  have mX : ∀ {k}, k ∈ boundaryX E ↔ ∃ i, T.x i = k := T.mem_boundaryX
  have mY : ∀ {k}, k ∈ boundaryY E ↔ ∃ i, T.y i = k := T.mem_boundaryY
  have notBA : ∀ {k}, k ∈ boundaryY E → k ∉ boundaryX E := fun h => disjoint_left.1 hAB h
  set rB : Fin (T.rows + 1) → Fin (N + 1) := fun i => ⟨T.x i, Nat.lt_succ_of_le (hNE ▸ T.x_le i)⟩
    with hrBdef
  set cA : Fin (T.rows + 1) → Fin (N + 1) := fun i => ⟨T.y i, (hNE ▸ T.y_lt i).trans (Nat.lt_succ_self _)⟩
    with hcAdef
  set p : {j // j ∈ S} → Fin (N + 1) := Subtype.val with hpdef
  set z1 : {j // j ∈ S} → Bool := fun s => decide (Z s.1 = 1) with hz1
  set z2 : {j // j ∈ S} → Bool := fun s => decide (Z s.1 = -1) with hz2
  have hrB : Function.Injective rB := fun i j h => T.x_mono.injective (congrArg Fin.val h)
  have hcA : Function.Injective cA := fun i j h => T.y_mono.injective (congrArg Fin.val h)
  have hp : Function.Injective p := Subtype.val_injective
  have rBX : ∀ b, (rB b).val ∈ boundaryX E := fun b => mX.2 ⟨b, rfl⟩
  have cAY : ∀ i, (cA i).val ∈ boundaryY E := fun i => mY.2 ⟨i, rfl⟩
  have hBA : ∀ b i, rB b ≠ cA i := fun b i h => notBA (cAY i) (h ▸ rBX b)
  have hBS : ∀ b s, rB b ≠ p s := fun b s h => by
    have e : (rB b).val = s.1.val := congrArg Fin.val h
    exact ((hSmem s.1).1 s.2).2 (by rw [← e]; exact rBX b)
  have hSA : ∀ s i, p s ≠ cA i := fun s i h => by
    have e : s.1.val = (cA i).val := congrArg Fin.val h
    exact ((hSmem s.1).1 s.2).1 (by rw [e]; exact cAY i)
  have cases3 : ∀ j : Fin (N + 1), j.val ∈ boundaryY E ∨ j.val ∈ boundaryX E ∨ j ∈ S := by
    intro j
    by_cases h1 : j.val ∈ boundaryY E
    · exact Or.inl h1
    by_cases h2 : j.val ∈ boundaryX E
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ((hSmem j).2 ⟨h1, h2⟩))
  -- the reflected seats
  set rB' : Fin (T.rows + 1) → Fin (N + 1) := fun i => (cA i).rev with hrB'def
  set cA' : Fin (T.rows + 1) → Fin (N + 1) := fun i => (rB i).rev with hcA'def
  set p' : {j // j ∈ S} → Fin (N + 1) := fun s => (p s).rev with hp'def
  have hrB' : Function.Injective rB' := Fin.rev_injective.comp hcA
  have hcA' : Function.Injective cA' := Fin.rev_injective.comp hrB
  have hp' : Function.Injective p' := Fin.rev_injective.comp hp
  have hBA' : ∀ b i, rB' b ≠ cA' i := fun b i h => hBA i b (Fin.rev_injective h).symm
  have hBS' : ∀ b s, rB' b ≠ p' s := fun b s h => hSA s b (Fin.rev_injective h).symm
  have hSA' : ∀ s i, p' s ≠ cA' i := fun s i h => hBS i s (Fin.rev_injective h).symm
  have revval : ∀ j : Fin (N + 1), j.rev.val = N - j.val := fun j => by
    rw [Fin.val_rev]
    omega
  have hxlast : (rB (Fin.last _)).val = N := T.x_last.trans hNE
  have hyzero : (cA 0).val = 0 := T.y_zero
  -- the output heads `Q`
  set Q : ℕ → HField := fun k => if k < N then vA hE k - uA hE k else 0 with hQdef
  have hQX : ∀ k ∈ boundaryX E, Q k = 0 := by
    intro k hk
    rw [hQdef]
    dsimp only
    split_ifs with h
    · rw [vA_test hE hk (hNE ▸ h.ne), (isInput_uA hE).support k fun h' => notBA h' hk, sub_zero]
    · rfl
  have hcu : c * uS hE = uS hE' := by
    rw [hcdef, reflectedRatio, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hE),
      mul_one]
  have hc0 : PowerSeries.constantCoeff c = 1 := by
    have h := congrArg PowerSeries.constantCoeff hcu
    simp only [map_mul, uS, PowerSeries.constantCoeff_mk, uA_zero, mul_one] at h
    exact h
  set Qt := PowerSeries.mk Q with hQt
  have htrunc : (PowerSeries.X : PowerSeries HField) ^ (N + 1) ∣
      Qt - ((hS - 1) * uS hE - PowerSeries.monomial N (chi hE)) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, map_sub, sub_mul, one_mul, map_sub, coeff_hS_mul_uS, PowerSeries.coeff_monomial,
      hQt, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk, hQdef]
    dsimp only
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hn) with h | h
    · rw [ite_eq_left h, ite_eq_right h.ne, sub_zero, sub_self]
    · have hv : vA hE N = chi hE := hNE ▸ vA_span hE
      rw [ite_eq_right (by omega), ite_eq_left h, h, hv, uA_of_le hE hNE.le, sub_zero,
        sub_self, sub_zero]
  have hQA : ∀ i ∈ A, (M *ᵥ fun j => Q j.val) i = 0 := by
    intro i hi
    have hiY := (hA i).1 hi
    have hile := i.isLt
    rw [hMdef, antiBoard_mulVec, ← hQt]
    have h1 : PowerSeries.coeff (N - i.val) (c * Qt) = PowerSeries.coeff (N - i.val)
        (c * ((hS - 1) * uS hE - PowerSeries.monomial N (chi hE))) := by
      have h2 := dvd_mul_of_dvd_right htrunc c
      rw [PowerSeries.X_pow_dvd_iff] at h2
      have h3 := h2 (N - i.val) (by omega)
      rwa [mul_sub, map_sub, sub_eq_zero] at h3
    have h4 : c * ((hS - 1) * uS hE - PowerSeries.monomial N (chi hE))
        = (hS * uS hE' - uS hE') - c * PowerSeries.monomial N (chi hE) := by
      rw [← hcu]
      ring
    have h5 : PowerSeries.coeff (N - i.val) (c * PowerSeries.monomial N (chi hE))
        = if i.val = 0 then chi hE else 0 := by
      rw [PowerSeries.monomial_eq_C_mul_X_pow,
        show c * (PowerSeries.C (chi hE) * PowerSeries.X ^ N)
          = (PowerSeries.C (chi hE) * c) * PowerSeries.X ^ N by ring,
        PowerSeries.coeff_mul_X_pow']
      by_cases h : i.val = 0
      · rw [ite_eq_left (by omega), ite_eq_left h, h, Nat.sub_zero, Nat.sub_self,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hc0,
          PowerSeries.constantCoeff_C, mul_one]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    rw [h1, h4, map_sub, map_sub, coeff_hS_mul_uS, h5, uS, PowerSeries.coeff_mk]
    have hrefl : N - (N - i.val) = i.val := by omega
    have hu0 : uA hE' (N - i.val) = 0 := by
      refine (isInput_uA hE').support _ fun h => ?_
      rw [mem_boundaryY_rotate hE, hNE, hrefl] at h
      exact notBA hiY h.2
    rw [hu0, sub_zero]
    by_cases h : i.val = 0
    · have hv : vA hE' N = chi hE' := hspan' ▸ vA_span hE'
      rw [ite_eq_left h, h, Nat.sub_zero, hv, chi_rotate hE, sub_self]
    · rw [ite_eq_right h, sub_zero]
      refine vA_test hE' ?_ (by omega)
      rw [mem_boundaryX_rotate hE, hNE, hrefl]
      exact ⟨by omega, hiY⟩
  have hqmem : (fun j : Fin (N + 1) => Q j.val) ∈ boardSpace M A S := by
    refine ⟨fun j h1 h2 => hQX _ ?_, hQA⟩
    rcases cases3 j with h | h | h
    exacts [absurd ((hA j).2 h) h1, h, absurd h h2]
  -- the preimage of `(Z_+ Q, Z_- MQ)`
  set I := (boardSpace M A S).map (boardOutput M S) with hI
  set q := boardOutput M S (fun j => Q j.val) with hq
  have hqI : q ∈ I := Submodule.mem_map_of_mem hqmem
  have h2 := I.smul_mem (2⁻¹ : HField) (I.add_mem (hT _ (hT q hqI)) (hT q hqI))
  obtain ⟨w, hw, hwq⟩ := h2
  have hw1 : ∀ s : {j // j ∈ S}, w s.1 = if z1 s then Q s.1.val else 0 := by
    intro s
    have h := congrFun (congrArg Prod.fst hwq) s
    change w s.1 = (2⁻¹ : HField) * ((Z s.1 : HField) * ((Z s.1 : HField) * Q s.1.val)
      + (Z s.1 : HField) * Q s.1.val) at h
    rw [h, hz1]
    rcases hZ s.1 s.2 with e | e | e <;> simp [e]
    ring
  have hw2 : ∀ s : {j // j ∈ S}, (M *ᵥ w) s.1
      = if z2 s then (M *ᵥ fun j => Q j.val) s.1 else 0 := by
    intro s
    have h := congrFun (congrArg Prod.snd hwq) s
    change (M *ᵥ w) s.1 = (2⁻¹ : HField) * (-(Z s.1 : HField) * (-(Z s.1 : HField)
      * (M *ᵥ fun j => Q j.val) s.1) + -(Z s.1 : HField) * (M *ᵥ fun j => Q j.val) s.1) at h
    rw [h, hz2]
    rcases hZ s.1 s.2 with e | e | e <;> simp [e]
    ring
  -- the series over `K⟦t⟧`
  set ι := PowerSeries.map (PowerSeries.C (R := HField)) with hι
  set w' : ℕ → HField := fun k => if h : k < N + 1 then w ⟨k, h⟩ else 0 with hw'
  have hww : w = fun j : Fin (N + 1) => w' j.val := by
    funext j
    simp only [hw', dite_eq_left j.isLt, Fin.eta]
  set u : PowerSeries (PowerSeries HField) :=
    ι (uS hE) - PowerSeries.C PowerSeries.X * ι (PowerSeries.mk w') with hu
  set Qs := ι Qt with hQs
  have hu0 : IsUnit (PowerSeries.constantCoeff u) := by
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    have : PowerSeries.constantCoeff (PowerSeries.constantCoeff u) = 1 := by
      rw [hu, hι]
      simp only [map_sub, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map]
      simp [uS, uA_zero]
    rw [this]
    exact isUnit_one
  obtain ⟨un, hun⟩ := hu0
  set G := Qs * PowerSeries.invOfUnit u un with hGdef
  have hGu : G * u = Qs := by
    rw [hGdef, mul_assoc, mul_comm (PowerSeries.invOfUnit u un),
      PowerSeries.mul_invOfUnit u un hun.symm, mul_one]
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    have : PowerSeries.constantCoeff Qs = 0 := by
      rw [hQs, hι, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hQt,
        PowerSeries.coeff_mk, hQdef]
      dsimp only
      rw [ite_eq_left hN, vA, heat, sum_range_one, uA_zero, mul_one, Nat.sub_zero, hK, hPos,
        dite_eq_right (lt_irrefl 0), map_one, sub_self, map_zero]
    rw [hGdef, map_mul, this, zero_mul]
  set l : ℕ+ → PowerSeries HField := fun k => PowerSeries.coeff k G with hldef
  have hl0 : ∀ k : ℕ+, (k : ℕ) < N → PowerSeries.constantCoeff (l k) = hK k := by
    intro k hk
    set π := PowerSeries.map (PowerSeries.constantCoeff (R := HField)) with hπ
    have πι : ∀ f, π (ι f) = f := by
      intro f
      ext n
      rw [hπ, hι, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.constantCoeff_C]
    have πu : π u = uS hE := by
      have : π (PowerSeries.C PowerSeries.X) = 0 := by
        rw [hπ, PowerSeries.map_C, PowerSeries.constantCoeff_X, map_zero]
      rw [hu, map_sub, map_mul, πι, πι, this, zero_mul, sub_zero]
    have h1 : π G * uS hE = Qt := by
      rw [← πu, ← map_mul, hGu, hQs, πι]
    have h2 : (PowerSeries.X : PowerSeries HField) ^ N ∣ π G - (hS - 1) := by
      have e : π G - (hS - 1) = (Qt - (hS - 1) * uS hE) * (uS hE)⁻¹ := by
        rw [← h1, sub_mul, mul_assoc, mul_assoc, uS_mul_inv, mul_one, mul_one]
      rw [e]
      refine dvd_mul_of_dvd_left ?_ _
      have h3 : (PowerSeries.X : PowerSeries HField) ^ N ∣ PowerSeries.monomial N (chi hE) := by
        rw [PowerSeries.monomial_eq_C_mul_X_pow]
        exact dvd_mul_left _ _
      have h4 := dvd_sub ((pow_dvd_pow _ (Nat.le_succ N)).trans htrunc) h3
      rwa [sub_sub, sub_add_cancel] at h4
    rw [PowerSeries.X_pow_dvd_iff] at h2
    have h5 := h2 k hk
    rw [map_sub, map_sub, sub_eq_zero, hS, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right k.pos.ne', sub_zero, hπ, PowerSeries.coeff_map] at h5
    exact h5
  have coeff_u : ∀ n, PowerSeries.coeff n u
      = PowerSeries.C (uA hE n) - PowerSeries.X * PowerSeries.C (w' n) := by
    intro n
    rw [hu, map_sub, PowerSeries.coeff_C_mul, hι, PowerSeries.coeff_map, PowerSeries.coeff_map,
      uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have coeff_Qs : ∀ n, PowerSeries.coeff n Qs = PowerSeries.C (Q n) := by
    intro n
    rw [hQs, hι, PowerSeries.coeff_map, hQt, PowerSeries.coeff_mk]
  have w'val : ∀ j : Fin (N + 1), w' j.val = w j := fun j => (congrFun hww j).symm
  -- the direct pencil
  have colrange : ∀ (f : Fin (T.rows + 1) → Fin (N + 1)) (g : {j // j ∈ S} → Fin (N + 1)) j,
      (∃ i, f i = j) ∨ (∃ s, g s = j) → j ∈ Set.range (Sum.elim f g) := by
    rintro f g j (⟨i, h⟩ | ⟨s, h⟩)
    exacts [⟨Sum.inl i, h⟩, ⟨Sum.inr s, h⟩]
  have ker1 : specialize l (pencil rB cA p z1) = 0 := by
    refine specialize_pencil_eq_zero (Function.Injective.sumElim hcA hp
      fun i s h => hSA s i h.symm) G u hG0 l (fun _ => rfl) (fun j hj => ?_) (fun b => ?_)
      (fun s => ?_) ⟨Sum.inl 0, ?_⟩
    · have hjA : j.val ∉ boundaryY E := fun h => hj (by
        obtain ⟨i, hi⟩ := mY.1 h
        exact colrange _ _ _ (Or.inl ⟨i, Fin.ext hi⟩))
      have hjS : j ∉ S := fun h => hj (colrange _ _ _ (Or.inr ⟨⟨j, h⟩, rfl⟩))
      rw [coeff_u, (isInput_uA hE).support _ hjA, w'val,
        hw.1 j (fun h => hjA ((hA j).1 h)) hjS, map_zero, mul_zero, sub_zero]
    · rw [hGu, coeff_Qs, hQX _ (rBX b), map_zero]
    · rw [hGu, coeff_u, coeff_Qs, (isInput_uA hE).support _ ((hSmem s.1).1 s.2).1, map_zero,
        zero_sub, w'val, hw1]
      split_ifs <;> simp [hpdef]
    · change PowerSeries.coeff (cA 0).val u ≠ 0
      rw [hyzero, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hun]
      exact un.ne_zero
  -- the reflected pencil
  have coeff_cu : ∀ i : Fin (N + 1), PowerSeries.coeff i.rev.val (ι c * u)
      = PowerSeries.C (uA hE' (N - i.val)) - PowerSeries.X * PowerSeries.C ((M *ᵥ w) i) := by
    intro i
    have e : ι c * u = ι (uS hE')
        - PowerSeries.C PowerSeries.X * ι (c * PowerSeries.mk w') := by
      rw [hu, ← hcu, map_mul, map_mul]
      ring
    have e2 : (M *ᵥ w) i = PowerSeries.coeff (N - i.val) (c * PowerSeries.mk w') := by
      conv_lhs => rw [hww]
      exact antiBoard_mulVec N c w' i
    rw [e, revval, e2, map_sub, PowerSeries.coeff_C_mul, hι, PowerSeries.coeff_map,
      PowerSeries.coeff_map, uS, PowerSeries.coeff_mk]
  have coeff_cQ : ∀ i : Fin (N + 1), PowerSeries.coeff i.rev.val (ι c * Qs)
      = PowerSeries.C ((M *ᵥ fun j => Q j.val) i) := by
    intro i
    rw [hQs, ← map_mul, hι, PowerSeries.coeff_map, revval, hMdef, antiBoard_mulVec, hQt]
  have hGcu : G * (ι c * u) = ι c * Qs := by
    rw [← hGu]
    ring
  have hu'S : ∀ i : Fin (N + 1), i.val ∉ boundaryX E → uA hE' (N - i.val) = 0 := by
    intro i hi
    refine (isInput_uA hE').support _ fun h => ?_
    rw [mem_boundaryY_rotate hE, hNE, show N - (N - i.val) = i.val by omega] at h
    exact hi h.2
  have ker2 : specialize l (pencil rB' cA' p' z2) = 0 := by
    refine specialize_pencil_eq_zero (Function.Injective.sumElim hcA' hp'
      fun i s h => hSA' s i h.symm) G (ι c * u) hG0 l (fun _ => rfl) (fun j hj => ?_)
      (fun b => ?_) (fun s => ?_) ⟨Sum.inl (Fin.last _), ?_⟩
    · have hjB : j.rev.val ∉ boundaryX E := fun h => hj (by
        obtain ⟨i, hi⟩ := mX.1 h
        refine colrange _ _ _ (Or.inl ⟨i, ?_⟩)
        rw [hcA'def]
        exact Fin.rev_eq_iff.2 (Fin.ext hi))
      have hjS : j.rev ∉ S := fun h => hj (colrange _ _ _ (Or.inr ⟨⟨j.rev, h⟩, Fin.rev_rev j⟩))
      have hjA : j.rev ∈ A := by
        rcases cases3 j.rev with h | h | h
        exacts [(hA _).2 h, absurd h hjB, absurd h hjS]
      have := coeff_cu j.rev
      rw [Fin.rev_rev] at this
      rw [this, hu'S _ hjB, hw.2 _ hjA, map_zero, mul_zero, sub_zero]
    · rw [hGcu]
      change PowerSeries.coeff (cA b).rev.val (ι c * Qs) = 0
      rw [coeff_cQ, hQA _ ((hA _).2 (cAY b)), map_zero]
    · rw [hGcu]
      change PowerSeries.coeff s.1.rev.val (ι c * u)
        + _ * PowerSeries.coeff s.1.rev.val (ι c * Qs) = 0
      rw [coeff_cu, coeff_cQ, hu'S _ ((hSmem s.1).1 s.2).2, map_zero, zero_sub, hw2]
      split_ifs <;> simp
    · change PowerSeries.coeff (rB (Fin.last _)).rev.val (ι c * u) ≠ 0
      rw [revval, hxlast, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← hun]
      refine mul_ne_zero ?_ un.ne_zero
      rw [hι, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0, map_one]
      exact one_ne_zero
  -- the two pencils agree up to a rational constant
  have hXE : Set.range (fun b => (rB b).val) = ↑(boundaryX E) := by
    rw [← T.image_x, coe_image, coe_univ, Set.image_univ]
  have hYE : Set.range (fun i => (cA i).val) = ↑(boundaryY E) := by
    rw [← T.image_y, coe_image, coe_univ, Set.image_univ]
  have hXE' : Set.range (fun b => (rB' b).val) = ↑(boundaryX (rotate E)) := by
    ext k
    rw [mem_coe, mem_boundaryX_rotate hE, hNE, mY]
    simp only [Set.mem_range, hrB'def, revval]
    constructor
    · rintro ⟨i, rfl⟩
      have := (cA i).isLt
      exact ⟨by omega, i, by change T.y i = N - (N - T.y i); have := hNE ▸ T.y_lt i; omega⟩
    · rintro ⟨hk, i, hi⟩
      exact ⟨i, by change N - T.y i = k; omega⟩
  have hYE' : Set.range (fun i => (cA' i).val) = ↑(boundaryY (rotate E)) := by
    ext k
    rw [mem_coe, mem_boundaryY_rotate hE, hNE, mX]
    simp only [Set.mem_range, hcA'def, revval]
    constructor
    · rintro ⟨i, rfl⟩
      have := (rB i).isLt
      exact ⟨by omega, i, by change T.x i = N - (N - T.x i); have := hNE ▸ T.x_le i; omega⟩
    · rintro ⟨hk, i, hi⟩
      exact ⟨i, by change N - T.x i = k; omega⟩
  have irr1 := irreducible_pencil z1 hrB hcA hp hBA hBS hSA hE hXE hYE
  have irr2 := irreducible_pencil z2 hrB' hcA' hp' hBA' hBS' hSA' hE' hXE' hYE'
  obtain ⟨U, hU, V, hV, hf⟩ := exists_pencil_linear hN z1 hrB hcA hBS hSA
    ⟨_, hxlast⟩ ⟨_, hyzero⟩
  obtain ⟨U', hU', V', hV', hf'⟩ := exists_pencil_linear hN z2 hrB' hcA' hBS' hSA'
    ⟨0, by rw [hrB'def]; change (cA 0).rev.val = N; rw [revval, hyzero, Nat.sub_zero]⟩
    ⟨Fin.last _, by
      rw [hcA'def]
      change (rB (Fin.last _)).rev.val = 0
      rw [revval, hxlast, Nat.sub_self]⟩
  set f := pencil rB cA p z1 with hfdef
  set f' := pencil rB' cA' p' z2 with hf'def
  have hcross : U * V' - U' * V = 0 := by
    refine eq_zero_of_specialize l hl0 (sub_mem (mul_mem hU hV') (mul_mem hU' hV)) ?_
    have h1 := ker1
    have h2 := ker2
    rw [hf, map_add, map_mul] at h1
    rw [hf', map_add, map_mul] at h2
    rw [map_sub, map_mul, map_mul]
    linear_combination (specialize l U) * h2 - (specialize l U') * h1
  have hprop : f * U' = f' * U := by
    rw [hf, hf']
    linear_combination (-1 : PencilRing) * hcross
  -- `f` does not divide `U`
  have hfU : ¬f ∣ U := by
    intro hdvd
    set ev := MvPolynomial.map (σ := ℕ+) (Polynomial.evalRingHom (0 : ℚ)) with hev
    have range_false : ∀ g : Fin (T.rows + 1) → ℕ, Set.range (Sum.elim g
        (fun s : {s : {j // j ∈ S} // (fun _ => false) s = true} => (p s.1).val))
          = Set.range g := by
      intro g
      have : IsEmpty {s : {j // j ∈ S} // (fun _ => false) s = true} :=
        ⟨fun s => Bool.false_ne_true s.2⟩
      rw [Set.Sum.elim_range, Set.range_eq_empty
        (fun s : {s : {j // j ∈ S} // (fun _ => false) s = true} => (p s.1).val), Set.union_empty]
    obtain ⟨ε, hε, hdet⟩ := det_installMatrix_lamT (f := fun _ => false) hrB hcA hp hBA hBS hSA
      hE ((range_false _).trans hXE) ((range_false _).trans hYE)
    have h0 : ev f = ε • cellSchur E := by
      rw [hfdef, map_eval_pencil rB cA p z1 0 (fun _ => false) (fun s => by simp), hdet]
    have hε0 : ε ≠ 0 := by
      rcases hε with h | h <;> rw [h] <;> norm_num
    have hlast : lastLetter hE ∈ (cellSchur E).vars := T.lastLetter_mem_vars hE
    have hLN : lastLetter hE = ⟨N, hN⟩ := Subtype.ext hNE
    have hnv : ∀ P ∈ earlier N, lastLetter hE ∉ (ev P).vars := by
      intro P hP h
      have h' := MvPolynomial.vars_map (f := Polynomial.evalRingHom (0 : ℚ)) P h
      have h'' := MvPolynomial.mem_supported.1 hP h'
      exact lt_irrefl N (hNE ▸ h'')
    have hs : cellSchur E ≠ 0 := T.cellSchur_ne_zero
    have hU0 : ev U ≠ 0 := by
      intro h
      have h1 : ε • cellSchur E = ev V := by
        rw [← h0, hf, map_add, map_mul, h, zero_mul, zero_add]
      apply hnv V hV
      rw [← h1, MvPolynomial.smul_eq_C_mul]
      rw [MvPolynomial.mem_vars] at hlast ⊢
      obtain ⟨d, hd, hk⟩ := hlast
      refine ⟨d, ?_, hk⟩
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero hε0 (MvPolynomial.mem_support_iff.1 hd)
    obtain ⟨g, hg⟩ := map_dvd ev hdvd
    have hs' : ε • cellSchur E ≠ 0 := smul_ne_zero hε0 hs
    have hg0 : g ≠ 0 := fun h => hU0 (by rw [hg, h, mul_zero])
    rw [h0] at hg
    have h1 := congrArg (MvPolynomial.degreeOf (lastLetter hE)) hg
    rw [MvPolynomial.degreeOf_mul_eq hs' hg0] at h1
    have h2 : MvPolynomial.degreeOf (lastLetter hE) (ev U) = 0 := by
      by_contra h
      apply hnv U hU
      rw [MvPolynomial.mem_vars]
      rw [MvPolynomial.degreeOf_eq_sup, ← Nat.bot_eq_zero, ← Ne, Ne, Finset.sup_eq_bot_iff] at h
      push Not at h
      obtain ⟨d, hd, hk⟩ := h
      exact ⟨d, hd, Finsupp.mem_support_iff.2 hk⟩
    have h3 : MvPolynomial.degreeOf (lastLetter hE) (ε • cellSchur E) ≠ 0 := by
      intro h
      rw [MvPolynomial.degreeOf_eq_sup, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff] at h
      rw [MvPolynomial.mem_vars] at hlast
      obtain ⟨d, hd, hk⟩ := hlast
      refine Finsupp.mem_support_iff.1 hk (h d ?_)
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul]
      exact smul_ne_zero hε0 (MvPolynomial.mem_support_iff.1 hd)
    omega
  have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.1 irr1
  have hff' : f ∣ f' := (hprime.dvd_or_dvd (hprop ▸ dvd_mul_right f U')).resolve_right hfU
  obtain ⟨g, hg⟩ := hff'
  have hgu : IsUnit g := (irr2.isUnit_or_isUnit hg).resolve_left irr1.not_isUnit
  obtain ⟨r, hr, hgr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hgu
  obtain ⟨κ, hκ, hrκ⟩ := Polynomial.isUnit_iff.1 hr
  -- the values at `t = 1`
  have rangeZ : ∀ (g : Fin (T.rows + 1) → ℕ) (h : {j // j ∈ S} → ℕ) (z : {j // j ∈ S} → Bool),
      Set.range (Sum.elim g (fun s : {s // z s = true} => h s.1))
        = Set.range g ∪ h '' {s | z s = true} := by
    intro g h z
    rw [Set.Sum.elim_range]
    congr 1
    ext k
    simp
  have ht1 : ∀ (z : {j // j ∈ S} → Bool) (s : {j // j ∈ S}),
      (if z s then (1 : ℚ) else 0) = if z s then 1 else 0 := fun _ _ => rfl
  obtain ⟨ε1, hε1, hdet1⟩ := det_installMatrix_lamT (f := z1) hrB hcA hp hBA hBS hSA hD (by
      rw [rangeZ _ (fun s => (p s).val), hXE]
      ext k
      rw [Set.mem_union, mem_coe, mem_coe, hDX]
      simp [hz1, hpdef, and_comm, and_assoc, and_left_comm]) (by
      rw [rangeZ _ (fun s => (p s).val), hYE]
      ext k
      rw [Set.mem_union, mem_coe, mem_coe, hDY]
      simp [hz1, hpdef, and_comm, and_assoc, and_left_comm])
  have imrev : ∀ k, k ∈ (fun s : {j // j ∈ S} => (p' s).val) '' {s | z2 s = true}
      ↔ k ≤ N ∧ ∃ j ∈ S, Z j = -1 ∧ j.val = N - k := by
    intro k
    simp only [Set.mem_image, Set.mem_setOf_eq, hz2, decide_eq_true_eq, hp'def, hpdef, revval]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have := s.1.isLt
      exact ⟨by omega, s.1, s.2, hs, by omega⟩
    · rintro ⟨hk, j, hj, hZj, hjk⟩
      exact ⟨⟨j, hj⟩, hZj, by change N - j.val = k; omega⟩
  obtain ⟨ε2, hε2, hdet2⟩ := det_installMatrix_lamT (f := z2) hrB' hcA' hp' hBA' hBS' hSA'
    (isConnectedSkew_rotate hF) (by
      rw [rangeZ _ (fun s => (p' s).val), hXE']
      ext k
      rw [Set.mem_union, mem_coe, mem_coe, mem_boundaryX_rotate hE, mem_boundaryX_rotate hF,
        imrev, hspanF, hNE, hFY]
      exact and_or_left.symm) (by
      rw [rangeZ _ (fun s => (p' s).val), hYE']
      ext k
      rw [Set.mem_union, mem_coe, mem_coe, mem_boundaryY_rotate hE, mem_boundaryY_rotate hF,
        imrev, hspanF, hNE, hFX]
      exact and_or_left.symm)
  have ev1 := map_eval_pencil rB cA p z1 1 z1 (ht1 z1)
  have ev2 := map_eval_pencil rB' cA' p' z2 1 z2 (ht1 z2)
  rw [← hfdef, hdet1] at ev1
  rw [← hf'def, hdet2, cellSchur_rotate, hg, map_mul, ev1, hgr, MvPolynomial.map_C, ← hrκ] at ev2
  have hε20 : ε2 ≠ 0 := by
    rcases hε2 with h | h <;> rw [h] <;> norm_num
  have hFD : cellSchur F = (ε2⁻¹ * (ε1 * κ)) • cellSchur D := by
    have h1 : ε2 • cellSchur F = (ε1 * κ) • cellSchur D := by
      rw [← ev2, Polynomial.coe_evalRingHom, Polynomial.eval_C, mul_comm,
        ← MvPolynomial.smul_eq_C_mul, smul_smul, mul_comm]
    rw [mul_smul, ← h1, inv_smul_smul₀ hε20]
  have key := Components.eq_and_colCount_eq_of_smul hF.1 hD.1 hFD
  refine ⟨by rw [hFD, key.1, one_smul], fun n hn => ?_⟩
  -- the letters of the specialized heat
  set l' : ℕ+ → PowerSeries HField :=
    fun k => if (k : ℕ) < N then l k else PowerSeries.C (hK k) with hl'
  have hl'0 : ∀ k : ℕ+, PowerSeries.constantCoeff (l' k) = hK k := by
    intro k
    rw [hl']
    dsimp only
    split_ifs with h
    exacts [hl0 k h, PowerSeries.constantCoeff_C _]
  set L := FractionRing (PowerSeries HField) with hL
  set κ := algebraMap (PowerSeries HField) L with hκ
  set σ : Lambda →+* L := κ.comp (MvPolynomial.eval₂Hom (algebraMap ℚ (PowerSeries HField))
    fun k => PowerSeries.X * l' k) with hσ
  have σinj : Function.Injective σ :=
    (IsFractionRing.injective (PowerSeries HField) L).comp (injective_scaledLetters l' hl'0)
  set τ : HField →+* L := IsFractionRing.lift σinj with hτdef
  have hτ : ∀ m, m < N → τ (hK m) = κ (PowerSeries.coeff m
      (1 + PowerSeries.C PowerSeries.X * G)) := by
    intro m hm
    rw [hτdef, hK, IsFractionRing.lift_algebraMap, hσ, RingHom.comp_apply]
    congr 1
    rw [hPos, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
    split_ifs with h1 h2
    · omega
    · erw [MvPolynomial.eval₂Hom_X']
      rw [zero_add, hl']
      exact congrArg (PowerSeries.X * ·)
        (ite_eq_left (show ((⟨m, h1⟩ : ℕ+) : ℕ) < N from hm))
    · rw [map_one, ‹m = 0›, PowerSeries.coeff_zero_eq_constantCoeff_apply G, hG0, mul_zero,
        add_zero]
    · omega
  have hu00 : PowerSeries.coeff 0 u ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hun]
    exact un.ne_zero
  have hcu0 : PowerSeries.coeff 0 (ι c * u) = PowerSeries.coeff 0 u := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      show PowerSeries.constantCoeff (ι c) = 1 by
        rw [hι, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0, map_one], one_mul]
  have hG00 : PowerSeries.coeff 0 G = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]
  -- the input of `D`
  have eqD : ∀ k, k ≤ N → τ (uA hD k)
      = κ (PowerSeries.coeff k u) / κ (PowerSeries.coeff 0 u) := by
    intro k hk
    refine map_uA_eq hD hspanD τ G u hG00 hτ hu00 (fun j hj hjY => ?_) (fun j hj hjN => ?_) hk
    · set i : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩ with hi
      change PowerSeries.coeff i.val u = 0
      have hiA : i.val ∉ boundaryY E := fun h => hjY ((hDY j).2 (Or.inl h))
      rcases cases3 i with h | h | h
      · exact absurd h hiA
      · rw [coeff_u, (isInput_uA hE).support _ hiA, w'val,
          hw.1 i (fun h' => hiA ((hA i).1 h')) (fun h' => ((hSmem i).1 h').2 h), map_zero,
          mul_zero, sub_zero]
      · have hz : ¬Z i = 1 := fun hz => hjY ((hDY j).2 (Or.inr ⟨i, h, hz, rfl⟩))
        rw [coeff_u, (isInput_uA hE).support _ hiA, w'val, hw1 ⟨i, h⟩]
        simp [hz1, hz]
    · rw [hGu, coeff_Qs]
      rcases (hDX j).1 hj with h | ⟨s, hs, hZs, rfl⟩
      · obtain ⟨b, hb⟩ := mX.1 h
        have hjA : j ∉ boundaryY E := fun h' => notBA h' h
        have hb' : (rB b).val = j := hb
        have hw0 : w' j = 0 := by
          rw [← hb', w'val]
          exact hw.1 _ (fun h' => hjA (hb' ▸ (hA _).1 h'))
            (fun h' => ((hSmem _).1 h').2 (rBX b))
        rw [coeff_u, (isInput_uA hE).support _ hjA, hw0, hQX _ h]
        simp
      · rw [coeff_u, (isInput_uA hE).support _ ((hSmem s).1 hs).1, w'val, hw1 ⟨s, hs⟩,
          map_zero, zero_sub]
        simp [hz1, hZs]
  -- the input of `F^*`
  have eqF : ∀ k, k ≤ N → τ (uA (isConnectedSkew_rotate hF) k)
      = κ (PowerSeries.coeff k (ι c * u)) / κ (PowerSeries.coeff 0 u) := by
    intro k hk
    rw [← hcu0]
    refine map_uA_eq (isConnectedSkew_rotate hF) (span_rotate.trans hspanF) τ G (ι c * u) hG00 hτ
      (hcu0.symm ▸ hu00) (fun j hj hjY => ?_) (fun j hj hjN => ?_) hk
    · set i : Fin (N + 1) := ⟨N - j, by omega⟩ with hi
      have hij : i.rev.val = j := by
        rw [revval]
        change N - (N - j) = j
        omega
      rw [← hij, coeff_cu]
      have hiF : i.val ∉ boundaryX F := fun h => hjY <| by
        rw [mem_boundaryY_rotate hF, hspanF]
        exact ⟨hj, h⟩
      have hiX : i.val ∉ boundaryX E := fun h => hiF ((hFX _).2 (Or.inl h))
      rw [hu'S _ hiX, map_zero, zero_sub]
      rcases cases3 i with h | h | h
      · rw [hw.2 i ((hA i).2 h), map_zero, mul_zero, neg_zero]
      · exact absurd h hiX
      · have hz : ¬Z i = -1 := fun hz => hiF ((hFX _).2 (Or.inr ⟨i, h, hz, rfl⟩))
        rw [hw2 ⟨i, h⟩]
        simp [hz2, hz]
    · rw [mem_boundaryX_rotate hF, hspanF] at hj
      set i : Fin (N + 1) := ⟨N - j, by omega⟩ with hi
      have hij : i.rev.val = j := by
        rw [revval]
        change N - (N - j) = j
        omega
      rw [hGcu, ← hij]
      rcases (hFY i.val).1 hj.2 with h | ⟨s, hs, hZs, hsi⟩
      · have hiA : i ∈ A := (hA i).2 h
        have hiX : i.val ∉ boundaryX E := notBA h
        rw [coeff_cu, coeff_cQ, hu'S _ hiX, hw.2 i hiA, hQA i hiA]
        simp
      · obtain rfl : s = i := Fin.ext hsi
        rw [coeff_cu, coeff_cQ, hu'S _ ((hSmem _).1 hs).2, hw2 ⟨_, hs⟩]
        simp [hz2, hZs]
  -- the ratio of the two inputs is `c`
  set r := uS (isConnectedSkew_rotate hF) * (uS hD)⁻¹ with hr
  have hrD : r * uS hD = uS (isConnectedSkew_rotate hF) := by
    rw [hr, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hD), mul_one]
  set U0 := κ (PowerSeries.coeff 0 u) with hU0
  have hU00 : U0 ≠ 0 :=
    (map_ne_zero_iff κ (IsFractionRing.injective (PowerSeries HField) L)).2 hu00
  set κu := PowerSeries.map κ u with hκu
  set κc := PowerSeries.map κ (ι c) with hκc
  have hdvd : (PowerSeries.X : PowerSeries L) ^ (N + 1) ∣ (PowerSeries.map τ r - κc) * κu := by
    have hD' : (PowerSeries.X : PowerSeries L) ^ (N + 1) ∣
        PowerSeries.map τ (uS hD) - PowerSeries.C U0⁻¹ * κu := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_C_mul, hκu, PowerSeries.coeff_map,
        uS, PowerSeries.coeff_mk, eqD m (by omega), inv_mul_eq_div, sub_self]
    have hF' : (PowerSeries.X : PowerSeries L) ^ (N + 1) ∣
        PowerSeries.map τ (uS (isConnectedSkew_rotate hF)) - PowerSeries.C U0⁻¹ * (κc * κu) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_C_mul, hκc, hκu, ← map_mul,
        PowerSeries.coeff_map, uS, PowerSeries.coeff_mk, eqF m (by omega), inv_mul_eq_div,
        sub_self]
    have h := dvd_sub hF' (dvd_mul_of_dvd_right hD' (PowerSeries.map τ r))
    have e : PowerSeries.map τ (uS (isConnectedSkew_rotate hF)) - PowerSeries.C U0⁻¹ * (κc * κu)
        - PowerSeries.map τ r * (PowerSeries.map τ (uS hD) - PowerSeries.C U0⁻¹ * κu)
        = PowerSeries.C U0⁻¹ * ((PowerSeries.map τ r - κc) * κu) := by
      rw [← hrD, map_mul]
      ring
    rw [e] at h
    exact (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 (inv_ne_zero hU00)).map PowerSeries.C)).1 h
  have hκuunit : IsUnit κu := by
    refine PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hκu, PowerSeries.coeff_map]
    exact hU00
  have hfinal : τ (PowerSeries.coeff n r)
      = κ (PowerSeries.C (PowerSeries.coeff n c)) := by
    have h := (IsUnit.dvd_mul_right hκuunit).1 hdvd
    rw [PowerSeries.X_pow_dvd_iff] at h
    have h' := h n (by omega)
    rwa [map_sub, sub_eq_zero, PowerSeries.coeff_map, hκc, PowerSeries.coeff_map, hι,
      PowerSeries.coeff_map] at h'
  have inj1 : Function.Injective fun x : HField => κ (PowerSeries.C x) :=
    (IsFractionRing.injective (PowerSeries HField) L).comp PowerSeries.C_injective
  constructor
  · intro h
    rw [h, map_zero] at hfinal
    refine inj1 ?_
    change κ (PowerSeries.C (PowerSeries.coeff n c)) = κ (PowerSeries.C 0)
    rw [← hfinal, map_zero, map_zero]
  · intro h
    rw [h, map_zero, map_zero] at hfinal
    exact (map_eq_zero τ).1 hfinal

/-! ### The hypotheses are satisfiable -/

/-- The one cell with `Z = 0` and `D = F = E` satisfies every hypothesis of `sign_opposite`. -/
example : cellSchur ({(0, 0)} : Diagram) = cellSchur ({(0, 0)} : Diagram) := by
  have hE : IsConnectedSkew ({(0, 0)} : Diagram) := isConnectedSkew_singleton _
  obtain ⟨T⟩ := nonempty_seats hE
  have hsum := T.card_add
  simp only [card_singleton] at hsum
  have hlt : ∑ i, T.y i + (T.rows + 1) ≤ ∑ i, T.x i := by
    have h : ∑ i : Fin (T.rows + 1), (T.y i + 1) ≤ ∑ i, T.x i :=
      sum_le_sum fun i _ => T.y_lt_x i
    simpa [sum_add_distrib] using h
  have h0 : T.rows = 0 := by omega
  have only : ∀ i : Fin (T.rows + 1), i = 0 := fun i => Fin.ext (by
    have := i.isLt
    change i.val = 0
    omega)
  have hxy : Disjoint (boundaryY ({(0, 0)} : Diagram)) (boundaryX ({(0, 0)} : Diagram)) := by
    refine disjoint_left.2 fun k hY hX => ?_
    obtain ⟨i, hi⟩ := T.mem_boundaryY.1 hY
    obtain ⟨j, hj⟩ := T.mem_boundaryX.1 hX
    have := T.y_lt_x i
    rw [only i] at hi this
    rw [only j] at hj
    omega
  refine (sign_opposite hE hE hE rfl rfl rfl hxy
    (univ.filter fun j => j.val ∈ boundaryY ({(0, 0)} : Diagram))
    (univ.filter fun j => j.val ∉ boundaryY ({(0, 0)} : Diagram)
      ∧ j.val ∉ boundaryX ({(0, 0)} : Diagram))
    (fun j => by simp) (fun j => by simp) 0 (fun _ _ => Or.inl rfl)
    (fun k => by simp) (fun k => by simp) (fun k => by simp) (fun k => by simp)
    fun q _ => ?_).1
  have e1 : (fun s : (univ.filter fun j : Fin (span ({(0, 0)} : Diagram) + 1) =>
      j.val ∉ boundaryY ({(0, 0)} : Diagram) ∧ j.val ∉ boundaryX ({(0, 0)} : Diagram)) =>
        (((0 : Fin (span ({(0, 0)} : Diagram) + 1) → ℤ) s.1 : ℤ) : HField) * q.1 s) = 0 := by
    funext s
    simp
  have e2 : (fun s : (univ.filter fun j : Fin (span ({(0, 0)} : Diagram) + 1) =>
      j.val ∉ boundaryY ({(0, 0)} : Diagram) ∧ j.val ∉ boundaryX ({(0, 0)} : Diagram)) =>
        -(((0 : Fin (span ({(0, 0)} : Diagram) + 1) → ℤ) s.1 : ℤ) : HField) * q.2 s) = 0 := by
    funext s
    simp
  rw [e1, e2]
  exact zero_mem _

end SkewExistenceAyb
