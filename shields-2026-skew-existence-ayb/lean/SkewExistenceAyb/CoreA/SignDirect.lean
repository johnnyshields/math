/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.Motion

/-!
# The first insertion: the direct comparison

`eq:sign-direct`: for the installations `D = E + Z_+`, `F = E + Z_-` of a signed indicator `Z`
satisfying `eq:first-insertion`, and `β = U_F / U_D`,
`supp v_Z ⊆ supp (β - 1) ⊆ ⟨supp v_Z⟩_+`.

* `sign_direct_lower`: the first inclusion, from the first order in the scale of the heat.
* `sign_direct_upper`: the second inclusion.  The pair of installations is the value at `t = -1`
  of a family over `ℚ[t]` whose ratio, at independent letters built from the heat and `t`, is the
  lift series of `eq:lift-series`.
* `sign_direct`: `eq:sign-direct`.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing
open PowerSeries (coeff)

/-! ### A square system with a marked head column -/

section System

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommRing R]
  (F : α → Fin (n + 1) → R) (col : α → Fin (n + 1))

/-- The square matrix of the unknown columns. -/
def sysMatrix : Matrix α α R := Matrix.of fun r c => F r (col c)

/-- The solution with the head set to the determinant. -/
noncomputable def sysVec (j : Fin (n + 1)) : R :=
  if j = 0 then (sysMatrix F col).det else
    ∑ c, if col c = j then ((sysMatrix F col).adjugate *ᵥ fun r => -F r 0) c else 0

variable {F col} (hcol : Function.Injective col) (h0 : ∀ c, col c ≠ 0)

include h0 in
omit [DecidableEq α] in
private theorem sum_split (f x : Fin (n + 1) → R) (hcol : Function.Injective col)
    (hx : ∀ j, j ≠ 0 → j ∉ Set.range col → x j = 0) :
    ∑ j, f j * x j = f 0 * x 0 + ∑ c, f (col c) * x (col c) := by
  rw [← sum_erase_add univ (fun j => f j * x j) (mem_univ 0), add_comm]
  congr 1
  rw [← sum_image (f := fun j => f j * x j) (g := col) (s := univ) hcol.injOn]
  refine (sum_subset (fun j hj => ?_) fun j hj hj' => ?_).symm
  · obtain ⟨c, -, rfl⟩ := mem_image.1 hj
    exact mem_erase.2 ⟨h0 c, mem_univ _⟩
  · rw [hx j (mem_erase.1 hj).1 fun ⟨c, e⟩ => hj' (mem_image.2 ⟨c, mem_univ _, e⟩), mul_zero]

theorem sysVec_zero : sysVec F col 0 = (sysMatrix F col).det := ite_eq_left rfl

include hcol h0 in
theorem sysVec_col (c : α) :
    sysVec F col (col c) = ((sysMatrix F col).adjugate *ᵥ fun r => -F r 0) c := by
  rw [sysVec, ite_eq_right (h0 c), sum_eq_single c]
  · rw [ite_eq_left rfl]
  · exact fun i _ hi => ite_eq_right fun h => hi (hcol h)
  · exact fun h => absurd (mem_univ _) h

theorem sysVec_off (j : Fin (n + 1)) (hj : j ≠ 0) (h : j ∉ Set.range col) :
    sysVec F col j = 0 := by
  rw [sysVec, ite_eq_right hj]
  exact sum_eq_zero fun c _ => ite_eq_right fun e => h ⟨c, e⟩

include hcol h0 in
/-- The solution satisfies every equation. -/
theorem sysVec_row (r : α) : ∑ j, F r j * sysVec F col j = 0 := by
  rw [sum_split h0 (F r) _ hcol (sysVec_off), sysVec_zero,
    sum_congr rfl fun c _ => by rw [sysVec_col hcol h0]]
  have h := congrFun (mulVec_mulVec (fun r => -F r 0) (sysMatrix F col)
    (sysMatrix F col).adjugate) r
  rw [mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at h
  change F r 0 * (sysMatrix F col).det + (sysMatrix F col *ᵥ
    ((sysMatrix F col).adjugate *ᵥ fun r => -F r 0)) r = 0
  rw [h]
  ring

include hcol h0 in
/-- Any solution with head one, read through a ring map, is the image of the solution above. -/
theorem map_sysVec {R' : Type*} [CommRing R'] (σ : R →+* R') (x : Fin (n + 1) → R')
    (hx0 : x 0 = 1) (hx : ∀ j, j ≠ 0 → j ∉ Set.range col → x j = 0)
    (hrow : ∀ r, ∑ j, σ (F r j) * x j = 0) (j : Fin (n + 1)) :
    σ (sysVec F col j) = σ (sysMatrix F col).det * x j := by
  by_cases hj : j = 0
  · rw [hj, sysVec_zero, hx0, mul_one]
  by_cases hr : j ∈ Set.range col
  swap
  · rw [sysVec_off j hj hr, map_zero, hx j hj hr, mul_zero]
  obtain ⟨c, rfl⟩ := hr
  set M := (sysMatrix F col).map σ with hM
  have h1 : M *ᵥ (fun c => x (col c)) = fun r => σ (-F r 0) := by
    funext r
    have h := hrow r
    rw [sum_split h0 (fun j => σ (F r j)) x hcol hx, hx0, mul_one] at h
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right h
  have h2 : (fun c => σ (((sysMatrix F col).adjugate *ᵥ fun r => -F r 0) c))
      = M.adjugate *ᵥ fun r => σ (-F r 0) := by
    funext c
    rw [RingHom.map_mulVec, show (sysMatrix F col).adjugate.map σ = M.adjugate from
      RingHom.map_adjugate σ (sysMatrix F col)]
    rfl
  rw [sysVec_col hcol h0, congrFun h2 c, ← h1, mulVec_mulVec, adjugate_mul, smul_mulVec,
    one_mulVec, Pi.smul_apply, smul_eq_mul, hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

include hcol h0 in
/-- The determinant survives a ring map to a domain on which the homogeneous system has no
solution. -/
theorem map_sysDet_ne_zero {R' : Type*} [CommRing R'] [IsDomain R'] (σ : R →+* R')
    (hker : ∀ x : Fin (n + 1) → R', x 0 = 0 → (∀ j, j ≠ 0 → j ∉ Set.range col → x j = 0)
      → (∀ r, ∑ j, σ (F r j) * x j = 0) → x = 0) :
    σ (sysMatrix F col).det ≠ 0 := by
  intro h
  rw [RingHom.map_det] at h
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h
  set x : Fin (n + 1) → R' := fun j => ∑ c, if col c = j then v c else 0 with hx
  have xcol : ∀ c, x (col c) = v c := by
    intro c
    rw [hx]
    dsimp only
    rw [sum_eq_single c]
    · rw [ite_eq_left rfl]
    · exact fun i _ hi => ite_eq_right fun h => hi (hcol h)
    · exact fun h => absurd (mem_univ _) h
  have xoff : ∀ j, j ∉ Set.range col → x j = 0 := fun j hj =>
    sum_eq_zero fun c _ => ite_eq_right fun e => hj ⟨c, e⟩
  have x0 : x 0 = 0 := xoff 0 fun ⟨c, e⟩ => h0 c e
  refine hv (funext fun c => ?_)
  rw [← xcol, hker x x0 (fun j _ => xoff j) fun r => ?_]
  · rfl
  rw [sum_split h0 (fun j => σ (F r j)) x hcol fun j _ => xoff j, x0, mul_zero, zero_add]
  simp only [xcol]
  exact congrFun hMv r

end System

/-! ### The involution of the letters -/

/-- The generating series of the complete letters. -/
noncomputable def lambdaSeries : PowerSeries Lambda := PowerSeries.mk hPos

/-- The inverse series. -/
noncomputable def lambdaInverse : PowerSeries Lambda := PowerSeries.invOfUnit lambdaSeries 1

theorem constantCoeff_lambdaSeries :
    PowerSeries.constantCoeff lambdaSeries = ((1 : Lambdaˣ) : Lambda) := by
  rw [lambdaSeries, PowerSeries.constantCoeff_mk, hPos, dite_eq_right (lt_irrefl 0),
    Units.val_one]

theorem lambdaSeries_mul_inverse : lambdaSeries * lambdaInverse = 1 :=
  PowerSeries.mul_invOfUnit _ _ constantCoeff_lambdaSeries

/-- The involution `h_k ↦ [z^k] H^{-1}`. -/
noncomputable def letterInvolution : Lambda →+* Lambda :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun k => coeff k lambdaInverse

theorem map_letterInvolution_series :
    PowerSeries.map letterInvolution lambdaSeries = lambdaInverse := by
  ext1 k
  rw [PowerSeries.coeff_map, lambdaSeries, PowerSeries.coeff_mk, hPos]
  split_ifs with h
  · exact MvPolynomial.eval₂Hom_X' _ _ _
  · obtain rfl : k = 0 := by omega
    rw [map_one, lambdaInverse, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]

theorem letterInvolution_injective : Function.Injective letterInvolution := by
  have h2 : PowerSeries.map letterInvolution lambdaInverse = lambdaSeries := by
    have h := congrArg (PowerSeries.map letterInvolution) lambdaSeries_mul_inverse
    rw [map_mul, map_one, map_letterInvolution_series] at h
    have u : IsUnit lambdaInverse :=
      IsUnit.of_mul_eq_one_right _ lambdaSeries_mul_inverse
    refine u.mul_left_cancel ?_
    rw [h, mul_comm, lambdaSeries_mul_inverse]
  have inv : letterInvolution.comp letterInvolution = RingHom.id Lambda := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun k => ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        ((letterInvolution.comp letterInvolution).comp MvPolynomial.C)
        ((RingHom.id Lambda).comp MvPolynomial.C)) r
    · have h := congrArg (coeff (k : ℕ)) h2
      rw [PowerSeries.coeff_map, lambdaSeries, PowerSeries.coeff_mk, hPos, dite_eq_left k.pos] at h
      rw [RingHom.comp_apply, RingHom.id_apply,
        show letterInvolution (MvPolynomial.X k) = coeff k lambdaInverse from
          MvPolynomial.eval₂Hom_X' _ _ _]
      exact h
  exact Function.LeftInverse.injective (g := letterInvolution) (RingHom.congr_fun inv)

theorem map_lambdaSeries :
    PowerSeries.map (algebraMap Lambda HField) lambdaSeries = hS := by
  ext1 k
  rw [PowerSeries.coeff_map, lambdaSeries, hS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hK]

/-- Letters whose values at `t = 0` are injective images of the letters specialize the pencil
ring injectively. -/
theorem specialize_injective (l : ℕ+ → PowerSeries HField)
    (hl : ∀ k : ℕ+, PowerSeries.constantCoeff (l k)
      = algebraMap Lambda HField (letterInvolution (MvPolynomial.X k))) :
    Function.Injective (specialize l) := by
  rw [injective_iff_map_eq_zero]
  intro R hR
  refine eq_zero_of_specialize_of_injective (N := R.vars.sup (fun k => (k : ℕ)) + 1)
    letterInvolution letterInvolution_injective l (fun k _ => hl k) ?_ hR
  exact MvPolynomial.mem_supported.2 fun k hk =>
    Nat.lt_succ_of_le (le_sup (f := fun k : ℕ+ => (k : ℕ)) hk)

/-! ### Rows as coefficients -/

theorem sum_heat_row {N : ℕ} {R : Type*} [CommRing R] (σ : PencilRing →+* R) (i : Fin (N + 1))
    (X : PowerSeries R) :
    ∑ j : Fin (N + 1), σ (pencilT N i j) * coeff j.val X
      = coeff i.val
        (PowerSeries.mk (fun k => σ (MvPolynomial.map Polynomial.C (hPos k))) * X) := by
  have hi := i.isLt
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have term : ∀ j : Fin (N + 1), σ (pencilT N i j) * coeff j.val X
      = if j.val ≤ i.val then coeff j.val X
        * σ (MvPolynomial.map Polynomial.C (hPos (i.val - j.val))) else 0 := by
    intro j
    split_ifs with h
    · rw [pencilT_apply_of_le h, mul_comm]
    · rw [pencilT_apply_of_lt (by omega), map_zero, zero_mul]
  simp only [term, PowerSeries.coeff_mk]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then coeff j X
    * σ (MvPolynomial.map Polynomial.C (hPos (i.val - j))) else 0) (N + 1), ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  rw [mem_filter, mem_range, mem_range]
  omega

/-- The first Taylor coefficient of a product. -/
theorem part_one_mul {R : Type*} [CommRing R] (f g : PowerSeries (PowerSeries R)) :
    part 1 (f * g) = part 1 f * part 0 g + part 0 f * part 1 g := by
  ext k
  rw [map_add, coeff_part, PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_one_mul, coeff_part, coeff_part, coeff_part, coeff_part,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  ring

theorem part_zero_eq {R : Type*} [CommRing R] (f : PowerSeries (PowerSeries R)) :
    part 0 f = PowerSeries.map PowerSeries.constantCoeff f := by
  ext k
  rw [coeff_part, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-! ### The comparison -/

section

variable {E D F : Diagram} (hE : IsConnectedSkew E) (hD : IsConnectedSkew D)
  (hF : IsConnectedSkew F) {N : ℕ} (hNE : span E = N) (hspanD : span D = N)
  (hspanF : span F = N) (hAB : Disjoint (boundaryY E) (boundaryX E))
  {S : Finset (Fin (N + 1))}
  (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)
  (Z : Fin (N + 1) → ℤ) (hZ : ∀ j ∈ S, Z j = 0 ∨ Z j = 1 ∨ Z j = -1)
  (hDX : ∀ k, k ∈ boundaryX D ↔ k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = 1 ∧ j.val = k)
  (hDY : ∀ k, k ∈ boundaryY D ↔ k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = 1 ∧ j.val = k)
  (hFX : ∀ k, k ∈ boundaryX F ↔ k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = -1 ∧ j.val = k)
  (hFY : ∀ k, k ∈ boundaryY F ↔ k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = -1 ∧ j.val = k)

/-- The signed list by position. -/
def signAt (S : Finset (Fin (N + 1))) (Z : Fin (N + 1) → ℤ) (k : ℕ) : ℤ :=
  if h : k < N + 1 then (if (⟨k, h⟩ : Fin (N + 1)) ∈ S then Z ⟨k, h⟩ else 0) else 0

theorem signAt_mem {S : Finset (Fin (N + 1))} {Z : Fin (N + 1) → ℤ} {j : Fin (N + 1)}
    (h : j ∈ S) : signAt S Z j.val = Z j := by
  rw [signAt, dite_eq_left j.isLt, ite_eq_left h]

include hSm in
theorem signAt_eq_zero (k : ℕ) (hk : k ∈ boundaryY E ∨ k ∈ boundaryX E) :
    signAt S Z k = 0 := by
  rw [signAt]
  split_ifs with h1 h2
  · have := (hSm _).1 h2
    exact (hk.elim this.1 this.2).elim
  · rfl
  · rfl

/-- `v` is the motion `v_Z` of `eq:motion`. -/
structure IsMotion (hE : IsConnectedSkew E) (N : ℕ) (zn : ℕ → ℤ) (x : PowerSeries HField) :
    Prop where
  /-- Zero head. -/
  head : coeff 0 x = 0
  /-- `(P v)_{A^c} = diag(Z) Q`. -/
  first : ∀ k ≤ N, k ∉ boundaryY E →
    coeff k (x * uS hE) = coeff k (signDiag zn (strictHead hE N))
  /-- `(Q v)_B = 0`. -/
  second : ∀ b ∈ boundaryX E, coeff b (strictHead hE N * x) = 0

include hNE hspanD hspanF hAB hSm

set_option maxHeartbeats 1600000 in
-- one assembly of both systems; the elaboration cost is in the size of the context
/-- The first order in the scale of the heat for two installations `E + g₁`, `E + g₂` whose color
difference is `zn`: the first difference of the inputs is `v P`, and equality of the last
outputs gives the last equation of `eq:motion`. -/
theorem direct_first_order (hN : 0 < N) (g1 g2 : S → Prop) [DecidablePred g1] [DecidablePred g2]
    (hDX : ∀ k, k ∈ boundaryX D ↔ k ∈ boundaryX E ∨ ∃ s : S, g1 s ∧ s.1.val = k)
    (hDY : ∀ k, k ∈ boundaryY D ↔ k ∈ boundaryY E ∨ ∃ s : S, g1 s ∧ s.1.val = k)
    (hFX : ∀ k, k ∈ boundaryX F ↔ k ∈ boundaryX E ∨ ∃ s : S, g2 s ∧ s.1.val = k)
    (hFY : ∀ k, k ∈ boundaryY F ↔ k ∈ boundaryY E ∨ ∃ s : S, g2 s ∧ s.1.val = k)
    (zn : ℕ → ℤ) (hz0 : ∀ k, (k ∈ boundaryY E ∨ k ∈ boundaryX E) → zn k = 0)
    (hzn : ∀ s : S, zn s.1.val = (if g1 s then 1 else 0) - (if g2 s then 1 else 0))
    {x : PowerSeries HField} (head : coeff 0 x = 0)
    (first : ∀ k ≤ N, k ∉ boundaryY E →
      coeff k (x * uS hE) = coeff k (signDiag zn (strictHead hE N)))
    (second : ∀ b ∈ boundaryX E, b < N → coeff b (strictHead hE N * x) = 0) :
    (∀ m ≤ N, coeff m x ≠ 0 → coeff m (uS hF * (uS hD)⁻¹) ≠ 0)
      ∧ (chi hD = chi hF → coeff N (strictHead hE N * x) = 0) := by
  obtain ⟨T⟩ := nonempty_seats hE
  set Qh := strictHead hE N with hQh
  set P := uS hE with hP
  set ι := PowerSeries.map (PowerSeries.C (R := HField)) with hι
  have mX : ∀ {k}, k ∈ boundaryX E ↔ ∃ i, T.x i = k := T.mem_boundaryX
  have mY : ∀ {k}, k ∈ boundaryY E ↔ ∃ i, T.y i = k := T.mem_boundaryY
  set rB : Fin T.rows → Fin (N + 1) := fun i =>
    ⟨T.x i.castSucc, Nat.lt_succ_of_le (hNE ▸ T.x_le _)⟩ with hrB
  set cA : Fin T.rows → Fin (N + 1) := fun i =>
    ⟨T.y i.succ, (hNE ▸ T.y_lt _).trans (Nat.lt_succ_self _)⟩ with hcA
  set col : Fin T.rows ⊕ S → Fin (N + 1) := Sum.elim cA Subtype.val with hcoldef
  have rBX : ∀ i, (rB i).val ∈ boundaryX E := fun i => mX.2 ⟨_, rfl⟩
  have cAY : ∀ i, (cA i).val ∈ boundaryY E := fun i => mY.2 ⟨_, rfl⟩
  have rBN : ∀ i, (rB i).val < N := fun i => hNE ▸ T.properX_lt i
  have cA0 : ∀ i, (cA i).val ≠ 0 := fun i => (T.y_succ_pos i).ne'
  have sY : ∀ s : S, s.1.val ∉ boundaryY E := fun s => ((hSm s.1).1 s.2).1
  have sX : ∀ s : S, s.1.val ∉ boundaryX E := fun s => ((hSm s.1).1 s.2).2
  have h0Y : 0 ∈ boundaryY E := mY.2 ⟨0, T.y_zero⟩
  have hNX : N ∈ boundaryX E := mX.2 ⟨Fin.last _, T.x_last.trans hNE⟩
  have s0 : ∀ s : S, s.1.val ≠ 0 := fun s h => sY s (by rw [h]; exact h0Y)
  have sN : ∀ s : S, s.1.val < N := fun s => lt_of_le_of_ne (Nat.lt_succ_iff.1 s.1.isLt)
    fun h => sX s (by rw [h]; exact hNX)
  have hcol : Function.Injective col := by
    refine Function.Injective.sumElim (fun i j h => ?_) Subtype.val_injective fun i s h => ?_
    · exact Fin.succ_injective _ (T.y_mono.injective (congrArg Fin.val h))
    · exact sY s (by rw [← congrArg Fin.val h]; exact cAY i)
  have col0 : ∀ c, col c ≠ 0 := by
    rintro (i | s) h
    exacts [cA0 i (congrArg Fin.val h), s0 s (congrArg Fin.val h)]
  -- the rows at the fall and neutral positions
  have fall : ∀ b ∈ boundaryX E, b < N → ∃ i, (rB i).val = b := by
    intro b hb hbN
    obtain ⟨i, hi⟩ := mX.1 hb
    obtain ⟨i', rfl⟩ : ∃ i' : Fin T.rows, i'.castSucc = i := by
      refine Fin.exists_castSucc_eq.2 fun e => ?_
      rw [e, T.x_last, hNE] at hi
      omega
    exact ⟨i', hi⟩
  have incol : ∀ j : Fin (N + 1), j ≠ 0 → j.val ∈ boundaryY E ∨ j ∈ S → j ∈ Set.range col := by
    rintro j hj (h | h)
    · obtain ⟨a, ha⟩ := mY.1 h
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ 0 from fun e =>
        hj (Fin.ext (by rw [← ha, e, T.y_zero]; rfl)))
      exact ⟨Sum.inl i, Fin.ext ha⟩
    · exact ⟨Sum.inr ⟨j, h⟩, rfl⟩
  have offcol : ∀ b ∈ boundaryX E, ∀ h : b < N + 1,
      (⟨b, h⟩ : Fin (N + 1)) ∉ Set.range col := by
    rintro b hb h ⟨c | s, e⟩
    · have e' : (cA c).val = b := congrArg Fin.val e
      exact disjoint_left.1 hAB (by rw [← e']; exact cAY c) hb
    · have e' : s.1.val = b := congrArg Fin.val e
      exact sX s (by rw [e']; exact hb)
  set L := hS - 1 with hL
  have Lc : ∀ (f : PowerSeries HField) k, coeff k (hS * f) = coeff k f + coeff k (L * f) := by
    intro f k
    rw [hL, sub_mul, one_mul, map_sub]
    ring
  -- the solution of the installation `E + g` at the heat `1 + u L`
  have solve : ∀ (G : Diagram) (hG : IsConnectedSkew G), span G = N → ∀ (g : S → Prop)
      [DecidablePred g], (∀ k, k ∈ boundaryX G ↔ k ∈ boundaryX E ∨ ∃ s : S, g s ∧ s.1.val = k)
      → (∀ k, k ∈ boundaryY G ↔ k ∈ boundaryY E ∨ ∃ s : S, g s ∧ s.1.val = k) →
      ∃ V : PowerSeries (PowerSeries HField), coeff 0 V = 1
        ∧ (∀ k ≤ N, k ∉ boundaryY G → coeff k V = 0)
        ∧ (∀ k ∈ boundaryX G, k ≠ N →
          coeff k V + PowerSeries.X * coeff k (ι L * V) = 0)
        ∧ (∀ k ≤ N, coeff k (part 0 V) = coeff k P)
        ∧ (∀ b ∈ boundaryX E, b < N → coeff b (L * part 1 V) = 0)
        ∧ (∀ s : S, coeff s.1.val (part 1 V) = if g s then -coeff s.1.val (L * P) else 0)
        ∧ coeff 0 (part 1 V) = 0 ∧ coeff N (part 1 V) = 0 := by
    intro G hG hGN g _ gX gY
    set row : Fin T.rows ⊕ S → Fin (N + 1) → PowerSeries HField := fun r j =>
      Sum.elim (fun i => PowerSeries.C (if j.val ≤ (rB i).val
          then coeff ((rB i).val - j.val) L else 0))
        (fun s => (if j = s.1 then 1 else 0) + (if g s then PowerSeries.X * PowerSeries.C
          (if j.val ≤ s.1.val then coeff (s.1.val - j.val) L else 0) else 0)) r with hrow
    have conv : ∀ (i : Fin (N + 1)) (V : PowerSeries (PowerSeries HField)),
        ∑ j : Fin (N + 1), PowerSeries.C (if j.val ≤ i.val then coeff (i.val - j.val) L else 0)
          * coeff j.val V = coeff i.val (ι L * V) := by
      intro i V
      have hi := i.isLt
      rw [mul_comm (ι L), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have term : ∀ j : Fin (N + 1),
          PowerSeries.C (if j.val ≤ i.val then coeff (i.val - j.val) L else 0) * coeff j.val V
          = if j.val ≤ i.val then coeff j.val V * coeff (i.val - j.val) (ι L) else 0 := by
        intro j
        split_ifs
        · rw [hι, PowerSeries.coeff_map, mul_comm]
        · rw [map_zero, zero_mul]
      simp only [term]
      rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then
        coeff j V * coeff (i.val - j) (ι L) else 0) (N + 1), ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext j
      rw [mem_filter, mem_range, mem_range]
      omega
    have rows : ∀ (V : PowerSeries (PowerSeries HField)) r,
        ∑ j, row r j * coeff j.val V
          = Sum.elim (fun i => coeff (rB i).val (ι L * V))
            (fun s => coeff s.1.val V + if g s then PowerSeries.X * coeff s.1.val (ι L * V)
              else 0) r := by
      rintro V (i | s)
      · exact conv (rB i) V
      · simp only [hrow, Sum.elim_inr, add_mul, sum_add_distrib]
        congr 1
        · simp
        · split_ifs
          · rw [← conv s.1 V, mul_sum]
            exact sum_congr rfl fun j _ => mul_assoc _ _ _
          · simp
    -- the determinant is a unit
    have hdet : PowerSeries.constantCoeff (sysMatrix row col).det ≠ 0 := by
      refine map_sysDet_ne_zero hcol col0 (PowerSeries.constantCoeff (R := HField)) fun y y0 ysupp yrow => ?_
      set V : PowerSeries HField :=
        PowerSeries.mk fun k => if h : k < N + 1 then y ⟨k, h⟩ else 0 with hV
      have Vc : ∀ j : Fin (N + 1), coeff j.val V = y j := fun j => by
        rw [hV, PowerSeries.coeff_mk, dite_eq_left j.isLt]
      have key : ∀ r, Sum.elim (fun i => coeff (rB i).val (L * V))
          (fun s : S => coeff s.1.val V) r = 0 := by
        intro r
        have h := yrow r
        have e : ∑ j, PowerSeries.constantCoeff (row r j) * y j
            = PowerSeries.constantCoeff (∑ j, row r j * coeff j.val (ι V)) := by
          rw [map_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [map_mul, hι, PowerSeries.coeff_map, PowerSeries.constantCoeff_C, Vc]
        rw [e, rows] at h
        rcases r with i | s
        · rw [Sum.elim_inl, hι, ← map_mul, PowerSeries.coeff_map,
            PowerSeries.constantCoeff_C] at h
          exact h
        · simp only [Sum.elim_inr, map_add] at h ⊢
          have e2 : PowerSeries.constantCoeff (if g s then PowerSeries.X
              * coeff s.1.val (ι L * ι V) else 0) = 0 := by
            split_ifs
            · rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
            · rw [map_zero]
          rwa [e2, add_zero, hι, PowerSeries.coeff_map, PowerSeries.constantCoeff_C] at h
      have Vsupp : ∀ k ≤ N, k ∉ boundaryY E → coeff k V = 0 := by
        intro k hk hkY
        set j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩ with hj
        change coeff j.val V = 0
        by_cases hjS : j ∈ S
        · exact key (Sum.inr ⟨j, hjS⟩)
        have hj0 : j ≠ 0 := fun h => hkY (by
          rw [show k = 0 from congrArg Fin.val h]; exact h0Y)
        rw [Vc]
        refine ysupp j hj0 ?_
        rintro ⟨c | s, e⟩
        · exact hkY (by rw [← show (cA c).val = k from congrArg Fin.val e]; exact cAY c)
        · exact hjS (by rw [← show s.1 = j from e]; exact s.2)
      have V0 := proper_unique T hNE hS V (isUnit_properDet T hNE hS (RingHom.id HField)
        (fun a ha => isUnit_iff_ne_zero.2 ha) fun m _ => by
          rw [hS, PowerSeries.coeff_mk, RingHom.id_apply]) Vsupp
        ((Vc 0).trans y0) (fun b hb hbN => by
          have hbN' : b < N := by
            obtain ⟨i, rfl⟩ := mX.1 hb
            exact lt_of_le_of_ne (hNE ▸ T.x_le i) hbN
          obtain ⟨i, hi⟩ := fall b hb hbN'
          have h1 : coeff b V = 0 := Vsupp b hbN'.le fun h => disjoint_left.1 hAB h hb
          have h2 : coeff b (L * V) = 0 := hi ▸ key (Sum.inl i)
          rw [Lc, h1, h2, add_zero])
      funext j
      rw [← Vc j]
      exact V0 _ (Nat.lt_succ_iff.1 j.isLt)
    have hu : IsUnit (sysMatrix row col).det :=
      PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hdet)
    obtain ⟨u, hu⟩ := hu
    set V : PowerSeries (PowerSeries HField) := PowerSeries.mk fun k =>
      if h : k < N + 1 then ↑u⁻¹ * sysVec row col ⟨k, h⟩ else 0 with hV
    have Vc : ∀ j : Fin (N + 1), coeff j.val V = ↑u⁻¹ * sysVec row col j := fun j => by
      rw [hV, PowerSeries.coeff_mk, dite_eq_left j.isLt]
    have Vrow : ∀ r, ∑ j, row r j * coeff j.val V = 0 := by
      intro r
      simp only [Vc, mul_left_comm (row r _)]
      rw [← mul_sum, sysVec_row hcol col0, mul_zero]
    have V0 : coeff 0 V = 1 := by
      have := Vc 0
      rwa [sysVec_zero, ← hu, Units.inv_mul] at this
    have Voff : ∀ j : Fin (N + 1), j ≠ 0 → j ∉ Set.range col → coeff j.val V = 0 :=
      fun j h1 h2 => by rw [Vc, sysVec_off j h1 h2, mul_zero]
    have Vfall : ∀ b ∈ boundaryX E, b ≤ N → coeff b V = 0 := fun b hb hbN =>
      Voff ⟨b, Nat.lt_succ_of_le hbN⟩ (fun h => disjoint_left.1 hAB h0Y
        (by rw [← show b = 0 from congrArg Fin.val h]; exact hb)) (offcol b hb _)
    have Lfall : ∀ i, coeff (rB i).val (ι L * V) = 0 := fun i => by
      have := Vrow (Sum.inl i)
      rwa [rows] at this
    have neu : ∀ s : S, coeff s.1.val V
        + (if g s then PowerSeries.X * coeff s.1.val (ι L * V) else 0) = 0 := fun s => by
      have := Vrow (Sum.inr s)
      rwa [rows] at this
    have Vsupp : ∀ k ≤ N, k ∉ boundaryY G → coeff k V = 0 := by
      intro k hk hkY
      rw [gY, not_or] at hkY
      set j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩ with hj
      change coeff j.val V = 0
      by_cases hjS : j ∈ S
      · have hg : ¬g ⟨j, hjS⟩ := fun h => hkY.2 ⟨_, h, rfl⟩
        have := neu ⟨j, hjS⟩
        rwa [ite_eq_right hg, add_zero] at this
      refine Voff j (fun h => hkY.1 (by rw [show k = 0 from congrArg Fin.val h]; exact h0Y)) ?_
      rintro ⟨c | s, e⟩
      · exact hkY.1 (by rw [← show (cA c).val = k from congrArg Fin.val e]; exact cAY c)
      · exact hjS (by rw [← show s.1 = j from e]; exact s.2)
    have part0L : ∀ f : PowerSeries (PowerSeries HField), part 0 (ι L * f) = L * part 0 f := by
      intro f
      rw [mul_comm, hι, part_mul_map, mul_comm]
    have part1L : ∀ f : PowerSeries (PowerSeries HField), part 1 (ι L * f) = L * part 1 f := by
      intro f
      rw [mul_comm, hι, part_mul_map, mul_comm]
    have P0 : ∀ k ≤ N, coeff k (part 0 V) = coeff k P := by
      set W := part 0 V - P with hW
      have Wc : ∀ k, coeff k W = PowerSeries.constantCoeff (coeff k V) - coeff k P := fun k => by
        rw [hW, map_sub, coeff_part, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have Wsupp : ∀ k ≤ N, k ∉ boundaryY E → coeff k W = 0 := by
        intro k hk hkY
        rw [Wc, hP, coeff_uS, (isInput_uA hE).support _ hkY, sub_zero]
        set j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩ with hj
        change PowerSeries.constantCoeff (coeff j.val V) = 0
        by_cases hjS : j ∈ S
        · have h := congrArg PowerSeries.constantCoeff (neu ⟨j, hjS⟩)
          rw [map_add, map_zero] at h
          have e2 : PowerSeries.constantCoeff (if g ⟨j, hjS⟩ then PowerSeries.X
              * coeff j.val (ι L * V) else 0) = 0 := by
            split_ifs
            · rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
            · rw [map_zero]
          rwa [e2, add_zero] at h
        rw [Voff j (fun h => hkY (by rw [show k = 0 from congrArg Fin.val h]; exact h0Y)),
          map_zero]
        rintro ⟨c | s, e⟩
        · exact hkY (by rw [← show (cA c).val = k from congrArg Fin.val e]; exact cAY c)
        · exact hjS (by rw [← show s.1 = j from e]; exact s.2)
      have := proper_unique T hNE hS W (isUnit_properDet T hNE hS (RingHom.id HField)
        (fun a ha => isUnit_iff_ne_zero.2 ha) fun m _ => by
          rw [hS, PowerSeries.coeff_mk, RingHom.id_apply]) Wsupp
        (by rw [Wc, V0, map_one, hP, coeff_uS, uA_zero, sub_self]) (fun b hb hbN => by
          have hbN' : b < N := by
            obtain ⟨i, rfl⟩ := mX.1 hb
            exact lt_of_le_of_ne (hNE ▸ T.x_le i) hbN
          obtain ⟨i, hi⟩ := fall b hb hbN'
          have h1 : coeff b W = 0 := Wsupp b hbN'.le fun h => disjoint_left.1 hAB h hb
          have h2 : coeff b (L * part 0 V) = 0 := by
            rw [← part0L, coeff_part, ← hi, Lfall, map_zero]
          have h3 : coeff b (L * P) = 0 := by
            have e1 : coeff b (hS * P) = 0 := by
              rw [hP, coeff_hS_uS hE hbN', ← hQh, hQh, coeff_strictHead_fall hE hNE hb]
            have e2 : coeff b P = 0 := by
              rw [hP, coeff_uS, (isInput_uA hE).support _ fun h => disjoint_left.1 hAB h hb]
            rw [Lc, e2, zero_add] at e1
            exact e1
          rw [Lc, h1, zero_add, hW, mul_sub, map_sub, h2, h3, sub_zero])
      intro k hk
      have h := this k hk
      rwa [hW, map_sub, sub_eq_zero] at h
    refine ⟨V, V0, Vsupp, fun k hk hkN => ?_, P0, fun b hb hbN => ?_, fun s => ?_, ?_, ?_⟩
    · have hkN' : k ≤ N := by
        obtain ⟨W⟩ := nonempty_seats hG
        obtain ⟨i, rfl⟩ := W.mem_boundaryX.1 hk
        exact hGN ▸ W.x_le i
      rcases (gX k).1 hk with h | ⟨s, hs, rfl⟩
      · obtain ⟨i, hi⟩ := fall k h (lt_of_le_of_ne hkN' hkN)
        rw [Vfall k h hkN', ← hi, Lfall, mul_zero, add_zero]
      · have := neu s
        rwa [ite_eq_left hs] at this
    · obtain ⟨i, hi⟩ := fall b hb hbN
      rw [← part1L, coeff_part, ← hi, Lfall, map_zero]
    · have h := congrArg (coeff 1) (neu s)
      rw [map_add, map_zero] at h
      rw [coeff_part]
      split_ifs at h ⊢ with hs
      · rw [PowerSeries.coeff_succ_X_mul] at h
        have e : PowerSeries.constantCoeff (coeff s.1.val (ι L * V)) = coeff s.1.val (L * P) := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_part, part0L]
          exact coeff_mul_congr (fun _ _ => rfl) fun m hm => P0 m (hm.trans (sN s).le)
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, e] at h
        exact eq_neg_of_add_eq_zero_left h
      · rwa [map_zero, add_zero] at h
    · rw [coeff_part, V0, PowerSeries.coeff_one, ite_eq_right one_ne_zero]
    · rw [coeff_part, Vfall N hNX le_rfl, map_zero]
  obtain ⟨VD, D0, Dsupp, Dtest, DP, Dfall, Dneu, D10, D1N⟩ := solve D hD hspanD g1 hDX hDY
  obtain ⟨VF, F0, Fsupp, Ftest, FP, Ffall, Fneu, F10, F1N⟩ := solve F hF hspanF g2 hFX hFY
  have xPfall : ∀ b ∈ boundaryX E, b ≤ N → coeff b (x * P) = 0 := by
    intro b hb hbN
    rw [hP, first b hbN fun h => disjoint_left.1 hAB h hb, coeff_signDiag,
      hz0 b (Or.inr hb), Int.cast_zero, zero_mul]
  -- the first order of the difference is `v P`
  have diff : ∀ k ≤ N, coeff k (part 1 VF - part 1 VD) = coeff k (x * P) := by
    set W := part 1 VF - part 1 VD - x * P with hW
    have xP0 : coeff 0 (x * P) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, head, zero_mul]
    have Wsupp : ∀ k ≤ N, k ∉ boundaryY E → coeff k W = 0 := by
      intro k hk hkY
      set j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩ with hj
      change coeff j.val W = 0
      rw [hW, map_sub, map_sub]
      by_cases hjS : j ∈ S
      · set s : S := ⟨j, hjS⟩ with hs
        have hsj : s.1.val = j.val := rfl
        have hQ : coeff s.1.val (L * P) = coeff s.1.val Qh := by
          have h1 : coeff s.1.val (hS * P) = coeff s.1.val Qh := by
            rw [hP, coeff_hS_uS hE (sN s), ← hQh]
          have h2 : coeff s.1.val P = 0 := by
            rw [hP, coeff_uS, (isInput_uA hE).support _ (sY s)]
          rwa [Lc, h2, zero_add] at h1
        rw [← hsj, Dneu, Fneu, hP, first s.1.val (sN s).le (sY s), coeff_signDiag,
          hzn s, ← hP, hQ]
        split_ifs <;> simp
      have hkX : k ∈ boundaryX E := by
        by_contra h
        exact hjS ((hSm j).2 ⟨hkY, h⟩)
      have hk0 : j ≠ 0 := fun h => hkY (by rw [show k = 0 from congrArg Fin.val h]; exact h0Y)
      rcases lt_or_eq_of_le hk with h | h
      · have zD : coeff k VD = 0 := Dsupp k hk fun hY => by
          rcases (hDY k).1 hY with h' | ⟨i, -, e⟩
          · exact hkY h'
          · exact hjS (by rw [show j = i.1 from Fin.ext (Eq.symm e)]; exact i.2)
        have zF : coeff k VF = 0 := Fsupp k hk fun hY => by
          rcases (hFY k).1 hY with h' | ⟨i, -, e⟩
          · exact hkY h'
          · exact hjS (by rw [show j = i.1 from Fin.ext (Eq.symm e)]; exact i.2)
        change coeff k (part 1 VF) - coeff k (part 1 VD) - coeff k (x * P) = 0
        rw [coeff_part, coeff_part, zD, zF, map_zero, sub_zero, zero_sub, neg_eq_zero]
        exact xPfall k hkX hk
      · change coeff k (part 1 VF) - coeff k (part 1 VD) - coeff k (x * P) = 0
        rw [xPfall k hkX hk, h, D1N, F1N, sub_zero, sub_zero]
    have := proper_unique T hNE hS W (isUnit_properDet T hNE hS (RingHom.id HField)
      (fun a ha => isUnit_iff_ne_zero.2 ha) fun m _ => by
        rw [hS, PowerSeries.coeff_mk, RingHom.id_apply]) Wsupp
      (by rw [hW, map_sub, map_sub, F10, D10, xP0, sub_zero, sub_zero]) (fun b hb hbN => by
        have hbN' : b < N := by
          obtain ⟨i, rfl⟩ := mX.1 hb
          exact lt_of_le_of_ne (hNE ▸ T.x_le i) hbN
        have h1 : coeff b W = 0 := Wsupp b hbN'.le fun h => disjoint_left.1 hAB h hb
        have h2 : coeff b (L * (x * P)) = 0 := by
          have e1 : coeff b (hS * (x * P)) = 0 := by
            rw [show hS * (x * P) = (hS * P) * x by ring]
            rw [coeff_mul_congr (f' := Qh) (g' := x) (fun n hn => by
              rw [hP, coeff_hS_uS hE (N := N) (by omega), ← hQh]) fun _ _ => rfl]
            exact second b hb hbN'
          rwa [Lc, xPfall b hb hbN'.le, zero_add] at e1
        rw [Lc, h1, zero_add, hW, mul_sub, mul_sub, map_sub, map_sub, Ffall b hb hbN',
          Dfall b hb hbN', h2, sub_zero, sub_zero])
    intro k hk
    have h := this k hk
    rwa [hW, map_sub, sub_eq_zero] at h
  -- the two solutions are the specialized inputs
  set l : ℕ+ → PowerSeries HField := fun k => PowerSeries.C (hK k) with hl
  set K2 := FractionRing (PowerSeries HField) with hK2
  set κ := algebraMap (PowerSeries HField) K2 with hκ
  set σ : Lambda →+* K2 := κ.comp (MvPolynomial.eval₂Hom (algebraMap ℚ (PowerSeries HField))
    fun k => PowerSeries.X * l k) with hσ
  have σinj : Function.Injective σ :=
    (IsFractionRing.injective (PowerSeries HField) K2).comp
      (injective_scaledLetters l fun k => PowerSeries.constantCoeff_C _)
  set τ : HField →+* K2 := IsFractionRing.lift σinj with hτdef
  have hτ : ∀ n, n < N → τ (hK n) = κ (coeff n (1 + PowerSeries.C PowerSeries.X * ι L)) := by
    intro n _
    rw [hτdef, hK, IsFractionRing.lift_algebraMap, hσ, RingHom.comp_apply]
    congr 1
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, hι, PowerSeries.coeff_map, hL,
      map_sub, hS, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0, hK, hPos]
    · simp only [ite_eq_right h0.ne', sub_zero, zero_add]
      rw [hPos, dite_eq_left h0]
      erw [MvPolynomial.eval₂Hom_X']
      rfl
  have G0 : coeff 0 (ι L) = 0 := by
    rw [hι, PowerSeries.coeff_map, hL, map_sub, hS, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_left rfl, hK, hPos, dite_eq_right (lt_irrefl 0), map_one, sub_self, map_zero]
  have eqD := fun k (hk : k ≤ N) => map_uA_eq hD hspanD τ (ι L) VD G0 hτ
    (by rw [D0]; exact one_ne_zero) Dsupp Dtest hk
  have eqF := fun k (hk : k ≤ N) => map_uA_eq hF hspanF τ (ι L) VF G0 hτ
    (by rw [F0]; exact one_ne_zero) Fsupp Ftest hk
  simp only [D0, F0, map_one, div_one] at eqD eqF
  refine ⟨fun m hm hxm hβ => ?_, fun hchi => ?_⟩
  swap
  · have τ0 : ∀ n, n ≠ 0 → τ (hK n) = κ (PowerSeries.X * PowerSeries.C (hK n)) := by
      intro n hn
      rw [hτdef, hK, IsFractionRing.lift_algebraMap, hσ, RingHom.comp_apply, hPos,
        dite_eq_left (Nat.pos_of_ne_zero hn)]
      congr 1
      erw [MvPolynomial.eval₂Hom_X']
      refine congrArg (fun q => PowerSeries.X * PowerSeries.C (algebraMap Lambda HField q)) ?_
      exact dite_eq_left (Nat.pos_of_ne_zero hn)
    have top : ∀ (G : Diagram) (hG : IsConnectedSkew G), span G = N →
        ∀ V : PowerSeries (PowerSeries HField), (∀ k ≤ N, τ (uA hG k) = κ (coeff k V)) →
        τ (chi hG) = κ (PowerSeries.X * coeff N (ι L * V)) := by
      intro G hG hGN V h
      have hv : vA hG N = chi hG := hGN ▸ vA_span hG
      rw [← hv, vA, heat, map_sum, mul_comm (ι L), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, map_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjN := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rcases lt_or_eq_of_le hjN with hlt | heq
      · rw [map_mul, τ0 _ (by omega), h j hjN, ← map_mul]
        congr 1
        rw [hι, PowerSeries.coeff_map, hL, map_sub, hS, PowerSeries.coeff_mk,
          PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero]
        ring
      · have L0 : coeff 0 (ι L) = 0 := by
          rw [hι, PowerSeries.coeff_map, hL, map_sub, hS, PowerSeries.coeff_mk,
            PowerSeries.coeff_one, ite_eq_left rfl, hK, hPos, dite_eq_right (lt_irrefl 0),
            map_one, sub_self, map_zero]
        rw [heq, uA_of_le hG hGN.le, mul_zero, map_zero, Nat.sub_self, L0, mul_zero, mul_zero,
          map_zero]
    have e := (top D hD hspanD VD eqD).symm.trans ((congrArg τ hchi).trans
      (top F hF hspanF VF eqF))
    have e2 := mul_left_cancel₀ PowerSeries.X_ne_zero
      (IsFractionRing.injective (PowerSeries HField) K2 e)
    have e3 := congrArg (coeff 1) e2
    have part1L : ∀ f : PowerSeries (PowerSeries HField), part 1 (ι L * f) = L * part 1 f := by
      intro f
      rw [mul_comm, hι, part_mul_map, mul_comm]
    rw [← coeff_part, ← coeff_part, part1L, part1L, eq_comm, ← sub_eq_zero,
      ← map_sub (coeff N), ← mul_sub] at e3
    rw [coeff_mul_congr (f' := L) (g' := x * P) (fun _ _ => rfl) fun k hk => diff k hk] at e3
    have h1 : coeff N (hS * (x * P)) = 0 := by rw [Lc, xPfall N hNX le_rfl, e3, add_zero]
    rw [show hS * (x * P) = (hS * P) * x by ring] at h1
    rw [← h1, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have ep := HasAntidiagonal.mem_antidiagonal.1 hp
    rcases Nat.eq_zero_or_pos p.2 with h | h
    · rw [h, head, mul_zero, mul_zero]
    · rw [hP, coeff_hS_uS hE (N := N) (by omega), ← hQh]
  have D0u : IsUnit VD := PowerSeries.isUnit_iff_constantCoeff.2 (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, D0]; exact isUnit_one)
  obtain ⟨uD, huD⟩ := D0u
  set β := VF * ↑uD⁻¹ with hβdef
  have βD : β * VD = VF := by rw [hβdef, ← huD, mul_assoc, Units.inv_mul, mul_one]
  set r := uS hF * (uS hD)⁻¹ with hr
  have rD : r * uS hD = uS hF := by
    rw [hr, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hD), mul_one]
  have hdvd : (PowerSeries.X : PowerSeries K2) ^ (N + 1) ∣
      (PowerSeries.map τ r - PowerSeries.map κ β) * PowerSeries.map κ VD := by
    have h : ∀ (G : Diagram) (hG : IsConnectedSkew G) (V : PowerSeries (PowerSeries HField)),
        (∀ k ≤ N, τ (uA hG k) = κ (coeff k V)) →
        (PowerSeries.X : PowerSeries K2) ^ (N + 1) ∣
          PowerSeries.map τ (uS hG) - PowerSeries.map κ V := by
      intro G hG V h
      rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_uS, h n (by omega),
        sub_self]
    have d := dvd_sub (h F hF VF eqF) (dvd_mul_of_dvd_right (h D hD VD eqD)
      (PowerSeries.map τ r))
    have e : PowerSeries.map τ (uS hF) - PowerSeries.map κ VF
        - PowerSeries.map τ r * (PowerSeries.map τ (uS hD) - PowerSeries.map κ VD)
        = (PowerSeries.map τ r - PowerSeries.map κ β) * PowerSeries.map κ VD := by
      have e1 : PowerSeries.map τ (uS hF) = PowerSeries.map τ r * PowerSeries.map τ (uS hD) := by
        rw [← map_mul, rD]
      have e2 : PowerSeries.map κ VF = PowerSeries.map κ β * PowerSeries.map κ VD := by
        rw [← map_mul, βD]
      rw [e1, e2]
      ring
    rwa [e] at d
  have hu : IsUnit (PowerSeries.map κ VD) := IsUnit.map _ ⟨uD, huD⟩
  have h := (IsUnit.dvd_mul_right hu).1 hdvd
  rw [PowerSeries.X_pow_dvd_iff] at h
  have h' := h m (by omega)
  rw [map_sub, sub_eq_zero, PowerSeries.coeff_map, PowerSeries.coeff_map, hβ, map_zero, eq_comm,
    map_eq_zero_iff κ (IsFractionRing.injective (PowerSeries HField) K2)] at h'
  -- read the first order of the ratio
  have β0 : ∀ k ≤ N, coeff k (part 0 β) = coeff k (1 : PowerSeries HField) := by
    have e : part 0 β * part 0 VD = part 0 VF := by
      rw [part_zero_eq, part_zero_eq, part_zero_eq, ← map_mul, βD]
    have d : (PowerSeries.X : PowerSeries HField) ^ (N + 1) ∣ (part 0 β - 1) * P := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      have h1 : coeff n (part 0 β * P) = coeff n P := by
        rw [coeff_mul_congr (f' := part 0 β) (g' := part 0 VD) (fun _ _ => rfl)
          (fun i hi => (DP i (by omega)).symm), e, FP n (by omega)]
      rw [sub_mul, one_mul, map_sub, h1, sub_self]
    have d' := (IsUnit.dvd_mul_right (PowerSeries.isUnit_iff_constantCoeff.2
      (isUnit_iff_ne_zero.2 (constantCoeff_uS hE)))).1 d
    intro k hk
    have := PowerSeries.X_pow_dvd_iff.1 d' k (by omega)
    rwa [map_sub, sub_eq_zero] at this
  have β1 : ∀ k ≤ N, coeff k (part 1 β) = coeff k x := by
    have e : part 1 β * part 0 VD + part 0 β * part 1 VD = part 1 VF := by
      rw [← part_one_mul, βD]
    have d : (PowerSeries.X : PowerSeries HField) ^ (N + 1) ∣ (part 1 β - x) * P := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      have h1 : coeff n (part 1 β * P) = coeff n (part 1 β * part 0 VD) :=
        coeff_mul_congr (fun _ _ => rfl) fun i hi => (DP i (by omega)).symm
      have h2 : coeff n (part 0 β * part 1 VD) = coeff n (part 1 VD) := by
        rw [coeff_mul_congr (f' := 1) (g' := part 1 VD) (fun i hi => β0 i (by omega))
          (fun _ _ => rfl), one_mul]
      have h3 := congrArg (coeff n) e
      rw [map_add, h2] at h3
      have h4 := diff n (by omega)
      rw [map_sub] at h4
      rw [sub_mul, map_sub, h1, ← h4, ← h3]
      ring
    have d' := (IsUnit.dvd_mul_right (PowerSeries.isUnit_iff_constantCoeff.2
      (isUnit_iff_ne_zero.2 (constantCoeff_uS hE)))).1 d
    intro k hk
    have := PowerSeries.X_pow_dvd_iff.1 d' k (by omega)
    rwa [map_sub, sub_eq_zero] at this
  refine hxm ?_
  rw [← β1 m hm, coeff_part, h', map_zero]

omit hSm in
/-- The signed list of a color difference. -/
def colorDifference (C1 C2 : S → Prop) [DecidablePred C1] [DecidablePred C2] (j : Fin (N + 1)) :
    ℤ :=
  if h : j ∈ S then (if C1 ⟨j, h⟩ then 1 else 0) - (if C2 ⟨j, h⟩ then 1 else 0) else 0

/-- **The first inclusion of `eq:sign-direct` with common colors.**  For coequal installations
`E + C₁`, `E + C₂` the color difference `Z` satisfies `eq:first-insertion`, and
`supp v_Z ⊆ supp (U_F / U_D - 1)`. -/
theorem sign_direct_common_colors (hN : 0 < N) (C1 C2 : S → Prop) [DecidablePred C1]
    [DecidablePred C2]
    (hDX : ∀ k, k ∈ boundaryX D ↔ k ∈ boundaryX E ∨ ∃ s : S, C1 s ∧ s.1.val = k)
    (hDY : ∀ k, k ∈ boundaryY D ↔ k ∈ boundaryY E ∨ ∃ s : S, C1 s ∧ s.1.val = k)
    (hFX : ∀ k, k ∈ boundaryX F ↔ k ∈ boundaryX E ∨ ∃ s : S, C2 s ∧ s.1.val = k)
    (hFY : ∀ k, k ∈ boundaryY F ↔ k ∈ boundaryY E ∨ ∃ s : S, C2 s ∧ s.1.val = k)
    (hco : cellSchur D = cellSchur F) :
    FirstInsertion hE N S (fun s => (colorDifference C1 C2 s.1 : ℚ))
      ∧ ∃ x : PowerSeries HField, IsMotion hE N (signAt S (colorDifference C1 C2)) x
        ∧ ∀ m ≤ N, coeff m x ≠ 0 → coeff m (uS hF * (uS hD)⁻¹) ≠ 0 := by
  set zn := signAt S (colorDifference (S := S) C1 C2) with hzndef
  have hz0 := signAt_eq_zero hSm (colorDifference (S := S) C1 C2)
  have hzn : ∀ s : S, zn s.1.val = (if C1 s then 1 else 0) - (if C2 s then 1 else 0) := by
    intro s
    rw [hzndef, signAt_mem s.2, colorDifference, dite_eq_left s.2]
  have hA : ∀ j : Fin (N + 1), j ∈ (univ.filter fun j : Fin (N + 1) => j.val ∈ boundaryY E)
      ↔ j.val ∈ boundaryY E := fun j => by simp
  obtain ⟨x, head, first, second⟩ :=
    exists_proper_motion hE hNE hN hAB hA hSm zn hz0
  obtain ⟨lower, last⟩ := direct_first_order hE hD hF hNE hspanD hspanF hAB hSm hN C1 C2
    hDX hDY hFX hFY zn hz0 hzn head first second
  have hchi : chi hD = chi hF := by
    have e : lastLetter hD = lastLetter hF := Subtype.ext (hspanD.trans hspanF.symm)
    unfold chi
    rw [e, hco]
  have all : ∀ b ∈ boundaryX E, coeff b (strictHead hE N * x) = 0 := by
    intro b hb
    obtain ⟨T⟩ := nonempty_seats hE
    obtain ⟨i, hi⟩ := T.mem_boundaryX.1 hb
    have hbN : b ≤ N := hi ▸ hNE ▸ T.x_le i
    rcases lt_or_eq_of_le hbN with h | h
    · exact second b hb h
    · rw [h]
      exact last hchi
  have hx : IsMotion hE N zn x := ⟨head, first, all⟩
  have hI := firstInsertion_sum_eq hE hNE hN hAB hA hSm zn hz0 head first second
  rw [last hchi] at hI
  have e : (fun s : S => (zn s.1.val : ℚ))
      = fun s : S => (colorDifference C1 C2 s.1 : ℚ) := by
    funext s
    rw [hzndef, signAt_mem s.2]
  refine ⟨?_, x, hx, lower⟩
  rw [← e]
  exact hI

include hZ hDX hDY hFX hFY

/-- **The first inclusion of `eq:sign-direct`**: `supp v_Z ⊆ supp (β - 1)`. -/
theorem sign_direct_lower (hN : 0 < N) {x : PowerSeries HField}
    (hx : IsMotion hE N (signAt S Z) x) :
    ∀ m ≤ N, coeff m x ≠ 0 → coeff m (uS hF * (uS hD)⁻¹) ≠ 0 := by
  have conv : ∀ (G : Diagram) (c : ℤ), (∀ k, k ∈ boundaryX G ↔
      k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = c ∧ j.val = k) → ∀ k, k ∈ boundaryX G ↔
      k ∈ boundaryX E ∨ ∃ s : S, Z s.1 = c ∧ s.1.val = k := fun G c h k =>
    (h k).trans (or_congr_right ⟨fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, hj⟩, h1, h2⟩,
      fun ⟨s, h1, h2⟩ => ⟨s.1, s.2, h1, h2⟩⟩)
  have convY : ∀ (G : Diagram) (c : ℤ), (∀ k, k ∈ boundaryY G ↔
      k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = c ∧ j.val = k) → ∀ k, k ∈ boundaryY G ↔
      k ∈ boundaryY E ∨ ∃ s : S, Z s.1 = c ∧ s.1.val = k := fun G c h k =>
    (h k).trans (or_congr_right ⟨fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, hj⟩, h1, h2⟩,
      fun ⟨s, h1, h2⟩ => ⟨s.1, s.2, h1, h2⟩⟩)
  refine (direct_first_order hE hD hF hNE hspanD hspanF hAB hSm hN (fun s => Z s.1 = 1)
    (fun s => Z s.1 = -1) (conv D 1 hDX) (convY D 1 hDY) (conv F (-1) hFX) (convY F (-1) hFY)
    (signAt S Z) (signAt_eq_zero hSm Z) (fun s => ?_) hx.head hx.first
    fun b hb _ => hx.second b hb).1
  rw [signAt_mem s.2]
  rcases hZ _ s.2 with e | e | e <;> simp [e]

end

end SkewExistenceAyb
