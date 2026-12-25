/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Visible

/-!
# The flag counts of a weak square, and gains and losses

`eq:flag-count` and the first assertion of `lem:visible`.

A *weak square* is a pair `S` (allowed inputs), `P` (tests) for which the block of a lower
triangular matrix `T` on rows `P` and columns `S` is invertible; `IsPaddedInverse T S P L` says
that `L` is that inverse, padded by zero.  The entry `(i, j)` of the unreflected kernel is
*visible* if `i ≤ j`.
-/

namespace SkewExistenceAyb

open Finset Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- `L` is the inverse of the block of `T` on the tests `P` and the inputs `S`, padded by zero. -/
structure IsPaddedInverse (T : Matrix (Fin n) (Fin n) K) (S P : Finset (Fin n))
    (L : Matrix (Fin n) (Fin n) K) : Prop where
  support : ∀ x y, L x y ≠ 0 → x ∈ S ∧ y ∈ P
  left : ∀ x ∈ S, ∀ x' ∈ S, (L * T) x x' = if x = x' then 1 else 0
  right : ∀ y ∈ P, ∀ y' ∈ P, (T * L) y y' = if y = y' then 1 else 0

/-- **`eq:flag-count`.**  Let `D` and `Q` be initial segments, `Q ⊆ D`.  The rank of the inverse
of a weak square on the rows in `D` and the columns outside `Q` is `|S ∩ D| - |P ∩ Q|`. -/
theorem rectRank_weak_inverse {T L : Matrix (Fin n) (Fin n) K} {S P : Finset (Fin n)}
    (hT : ∀ p s, p < s → T p s = 0) (hL : IsPaddedInverse T S P L) (D Q : Finset (Fin n))
    (hD : ∀ x ∈ D, ∀ y ≤ x, y ∈ D) (hQ : ∀ x ∈ Q, ∀ y ≤ x, y ∈ Q) (hQD : Q ⊆ D) :
    rectRank L D Qᶜ + (P ∩ Q).card = (S ∩ D).card := by
  classical
  -- extension by zero of a vector on `S ∩ D`
  set ext : ((S ∩ D : Finset _) → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun y x => if h : x ∈ S ∩ D then y ⟨x, h⟩ else 0
      map_add' := fun y z => by
        funext x
        simp only [Pi.add_apply]
        split_ifs
        exacts [rfl, (add_zero 0).symm]
      map_smul' := fun c y => by
        funext x
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs
        exacts [rfl, (smul_zero c).symm] } with hext
  have ext_apply : ∀ y x, ext y x = if h : x ∈ S ∩ D then y ⟨x, h⟩ else 0 := fun _ _ => rfl
  set φ : ((S ∩ D : Finset _) → K) →ₗ[K] ((P ∩ Q : Finset _) → K) :=
    (LinearMap.funLeft K K (Subtype.val : (P ∩ Q : Finset _) → Fin n)) ∘ₗ T.mulVecLin ∘ₗ ext
    with hφ
  have φ_apply : ∀ y p, φ y p = (T *ᵥ ext y) p := fun _ _ => rfl
  -- only the entries at or below a test matter
  have low : ∀ u v : Fin n → K, ∀ p ∈ Q, (∀ s ≤ p, u s = v s) → (T *ᵥ u) p = (T *ᵥ v) p := by
    intro u v p _ h
    change ∑ s, T p s * u s = ∑ s, T p s * v s
    refine sum_congr rfl fun s _ => ?_
    rcases le_or_gt s p with hs | hs
    · rw [h s hs]
    · simp [hT p s hs]
  have hLT : ∀ u : Fin n → K, (∀ x, x ∉ S → u x = 0) → L *ᵥ (T *ᵥ u) = u := by
    intro u hu
    funext x
    rw [mulVec_mulVec]
    by_cases hx : x ∈ S
    · rw [show ((L * T) *ᵥ u) x = ∑ x', (L * T) x x' * u x' from rfl,
        sum_eq_single x]
      · rw [hL.left x hx x hx, ite_eq_left rfl, one_mul]
      · intro x' _ hne
        by_cases hx' : x' ∈ S
        · rw [hL.left x hx x' hx', ite_eq_right hne.symm, zero_mul]
        · rw [hu x' hx', mul_zero]
      · exact fun h => absurd (mem_univ _) h
    · rw [hu x hx]
      change ∑ x', (L * T) x x' * u x' = 0
      refine sum_eq_zero fun x' _ => ?_
      have : (L * T) x x' = 0 := by
        rw [mul_apply]
        exact sum_eq_zero fun p _ => by
          rw [show L x p = 0 from by_contra fun c => hx (hL.support x p c).1, zero_mul]
      rw [this, zero_mul]
  have hTL : ∀ f : Fin n → K, ∀ p ∈ P, (T *ᵥ (L *ᵥ f)) p = f p := by
    intro f p hp
    rw [mulVec_mulVec, show ((T * L) *ᵥ f) p = ∑ p', (T * L) p p' * f p' from rfl,
      sum_eq_single p]
    · rw [hL.right p hp p hp, ite_eq_left rfl, one_mul]
    · intro p' _ hne
      by_cases hp' : p' ∈ P
      · rw [hL.right p hp p' hp', ite_eq_right hne.symm, zero_mul]
      · have : (T * L) p p' = 0 := by
          rw [mul_apply]
          exact sum_eq_zero fun x _ => by
            rw [show L x p' = 0 from by_contra fun c => hp' (hL.support x p' c).2, mul_zero]
        rw [this, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  have hsurj : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun g => ?_
    set f : Fin n → K := fun p => if h : p ∈ P ∩ Q then g ⟨p, h⟩ else 0 with hf
    refine ⟨fun x => (L *ᵥ f) x, funext fun p => ?_⟩
    have hp := mem_inter.1 p.2
    rw [φ_apply]
    rw [low (ext fun x => (L *ᵥ f) x) (L *ᵥ f) p hp.2 fun s hs => ?_, hTL f p hp.1, hf]
    · exact dite_eq_left p.2
    have hsD : s ∈ D := hD _ (hQD hp.2) s hs
    by_cases hsS : s ∈ S
    · rw [ext_apply, dite_eq_left (mem_inter.2 ⟨hsS, hsD⟩)]
    · rw [ext_apply, dite_eq_right fun c => hsS (mem_inter.1 c).1]
      change 0 = ∑ p, L s p * f p
      exact (sum_eq_zero fun p _ => by
        rw [show L s p = 0 from by_contra fun c => hsS (hL.support s p c).1, zero_mul]).symm
  -- the block of `L` is the restriction of the kernel of `φ`
  set res : ((S ∩ D : Finset _) → K) →ₗ[K] (D → K) :=
    (LinearMap.funLeft K K (Subtype.val : D → Fin n)) ∘ₗ ext with hres
  have res_apply : ∀ y x, res y x = ext y x := fun _ _ => rfl
  have hinj : Function.Injective res := by
    intro y z h
    funext x
    have hx := mem_inter.1 x.2
    have := congrFun h ⟨x, hx.2⟩
    rwa [res_apply, res_apply, ext_apply, ext_apply, dite_eq_left x.2, dite_eq_left x.2] at this
  have hrange : LinearMap.range (L.submatrix (Subtype.val : D → Fin n)
      (Subtype.val : (Qᶜ : Finset _) → Fin n)).mulVecLin = (LinearMap.ker φ).map res := by
    set pad : ((Qᶜ : Finset _) → K) → (Fin n → K) :=
      fun f p => if h : p ∈ Qᶜ then f ⟨p, h⟩ else 0 with hpad
    have hsub : ∀ f x, (L.submatrix (Subtype.val : D → Fin n)
        (Subtype.val : (Qᶜ : Finset _) → Fin n) *ᵥ f) x = (L *ᵥ pad f) x := by
      intro f x
      change ∑ p : (Qᶜ : Finset _), L x p * f p = ∑ p, L x p * pad f p
      rw [← sum_subset (subset_univ Qᶜ) fun p _ hp => by
          rw [hpad]
          simp only [dite_eq_right hp, mul_zero],
        ← sum_coe_sort Qᶜ fun p => L x p * pad f p]
      exact sum_congr rfl fun p _ => by rw [hpad]; simp only [dite_eq_left p.2, Subtype.coe_eta]
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      set u := L *ᵥ pad f with hu
      have huS : ∀ x, x ∉ S → u x = 0 := fun x hx => by
        change ∑ p, L x p * pad f p = 0
        exact sum_eq_zero fun p _ => by
          rw [show L x p = 0 from by_contra fun c => hx (hL.support x p c).1, zero_mul]
      have hext_u : ∀ x ∈ D, ext (fun x => u x) x = u x := fun x hx => by
        by_cases hxS : x ∈ S
        · rw [ext_apply, dite_eq_left (mem_inter.2 ⟨hxS, hx⟩)]
        · rw [ext_apply, dite_eq_right fun c => hxS (mem_inter.1 c).1, huS x hxS]
      refine ⟨fun x => u x, LinearMap.mem_ker.2 (funext fun p => ?_), funext fun x => ?_⟩
      · have hp := mem_inter.1 p.2
        rw [φ_apply, Pi.zero_apply, low _ u p hp.2 fun s hs => hext_u s (hD _ (hQD hp.2) s hs),
          hu, hTL _ p hp.1, hpad]
        exact dite_eq_right fun c => (mem_compl.1 c) hp.2
      · rw [res_apply, hext_u x x.2, mulVecLin_apply, hsub]
    · rintro _ ⟨y, hy, rfl⟩
      set f := T *ᵥ ext y with hf
      have hfQ : ∀ p ∈ P, p ∈ Q → f p = 0 := fun p hp hpQ => by
        have := congrFun (LinearMap.mem_ker.1 hy) ⟨p, mem_inter.2 ⟨hp, hpQ⟩⟩
        rwa [φ_apply] at this
      have hLf : L *ᵥ f = ext y := hLT _ fun x hx => by
        rw [ext_apply, dite_eq_right fun c => hx (mem_inter.1 c).1]
      refine ⟨fun p => f p, funext fun x => ?_⟩
      rw [mulVecLin_apply, hsub, res_apply, ← hLf]
      change ∑ p, L x p * pad (fun p => f p) p = ∑ p, L x p * f p
      refine sum_congr rfl fun p _ => ?_
      by_cases hpQ : p ∈ Q
      swap
      · rw [hpad]
        simp only [dite_eq_left (mem_compl.2 hpQ)]
      by_cases hpP : p ∈ P
      · rw [hfQ p hpP hpQ, hpad]
        simp only [dite_eq_right fun c => (mem_compl.1 c) hpQ]
      · rw [show L x p = 0 from by_contra fun c => hpP (hL.support x p c).2, zero_mul, zero_mul]
  have hrank : rectRank L D Qᶜ = Module.finrank K (LinearMap.ker φ) := by
    unfold rectRank Matrix.rank
    rw [hrange]
    exact (Submodule.equivMapOfInjective res hinj _).finrank_eq.symm
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h
  rw [hrank]
  omega

/-- Lower triangular factors with nonzero diagonal preserve the rank of every block on initial
rows and final columns. -/
theorem rectRank_lower_mul (D L E : Matrix (Fin n) (Fin n) K)
    (hD : ∀ i j, i < j → D i j = 0) (hD' : ∀ i, D i i ≠ 0)
    (hE : ∀ i j, i < j → E i j = 0) (hE' : ∀ i, E i i ≠ 0) (R C : Finset (Fin n))
    (hR : ∀ x ∈ R, ∀ y ≤ x, y ∈ R) (hC : ∀ x ∈ C, ∀ y, x ≤ y → y ∈ C) :
    rectRank (D * L * E) R C = rectRank L R C := by
  classical
  have e : (D * L * E).submatrix (Subtype.val : R → Fin n) (Subtype.val : C → Fin n) =
      (D.submatrix (Subtype.val : R → Fin n) Subtype.val : Matrix R R K) *
        (L.submatrix (Subtype.val : R → Fin n) (Subtype.val : C → Fin n) : Matrix R C K) *
        (E.submatrix (Subtype.val : C → Fin n) Subtype.val : Matrix C C K) := by
    ext i j
    simp only [submatrix_apply, mul_apply]
    rw [sum_coe_sort C fun c => (∑ r : R, D i r * L r c) * E c j]
    rw [← sum_subset (subset_univ C) fun c _ hc => ?_]
    · refine sum_congr rfl fun c _ => ?_
      rw [sum_coe_sort R fun r => D i r * L r c,
        ← sum_subset (subset_univ R) fun r _ hr => ?_]
      rw [show D i r = 0 from hD _ _ (lt_of_not_ge fun h => hr (hR _ i.2 _ h)), zero_mul]
    · rw [show E c j = 0 from hE _ _ (lt_of_not_ge fun h => hc (hC _ j.2 _ h)), mul_zero]
  have det : ∀ (M : Matrix (Fin n) (Fin n) K) (R : Finset (Fin n)), (∀ i j, i < j → M i j = 0) →
      (∀ i, M i i ≠ 0) → IsUnit (M.submatrix (Subtype.val : R → Fin n) Subtype.val).det := by
    intro M R hM hM'
    rw [isUnit_iff_ne_zero, det_of_lowerTriangular]
    · exact prod_ne_zero_iff.2 fun i _ => hM' _
    · intro i j h
      exact hM _ _ h
  unfold rectRank
  rw [e, rank_mul_eq_left_of_isUnit_det _ _ (det E C hE hE'),
    rank_mul_eq_right_of_isUnit_det _ _ (det D R hD hD')]

/-- A matrix is a sum of as many dyads as its rank. -/
theorem exists_sum_vecMulVec {m p : Type*} [Fintype m] [Fintype p] (Z : Matrix m p K) :
    ∃ (u : Fin Z.rank → m → K) (v : Fin Z.rank → p → K), Z = ∑ k, vecMulVec (u k) (v k) := by
  classical
  set b := Module.finBasisOfFinrankEq K (LinearMap.range Z.mulVecLin) (rfl : _ = Z.rank) with hb
  have hcol : ∀ j, (fun i => Z i j) ∈ LinearMap.range Z.mulVecLin := fun j =>
    ⟨Pi.single j 1, by rw [mulVecLin_apply, mulVec_single_one]; rfl⟩
  refine ⟨fun k => (b k : m → K), fun k j => b.repr ⟨_, hcol j⟩ k, ?_⟩
  ext i j
  have h := congrArg (fun w : LinearMap.range Z.mulVecLin => (w : m → K) i)
    (b.sum_repr ⟨_, hcol j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [Matrix.sum_apply, ← h]
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- Adding a matrix of rank `r` changes the flags of a chain of blocks by a function with at most
`r` units of upward variation. -/
theorem posVar_add_le_rank {m p : Type*} [Fintype m] [Fintype p] (M Z : Matrix m p K)
    (R : ℕ → Finset m) (C : ℕ → Finset p) (hR : Monotone R) (hC : Antitone C) (T : ℕ) :
    posVar (fun t => (rectRank (M + Z) (R t) (C t) : ℤ) - rectRank M (R t) (C t)) T ≤ Z.rank := by
  obtain ⟨u, v, h⟩ := exists_sum_vecMulVec Z
  have key : ∀ (r : ℕ) (u : Fin r → m → K) (v : Fin r → p → K) (M : Matrix m p K),
      posVar (fun t => (rectRank (M + ∑ k, vecMulVec (u k) (v k)) (R t) (C t) : ℤ)
        - rectRank M (R t) (C t)) T ≤ r := by
    intro r
    induction r with
    | zero =>
      intro u v M
      simp [posVar]
    | succ r ih =>
      intro u v M
      have h1 := ih (fun k => u k.castSucc) (fun k => v k.castSucc) M
      set N := M + ∑ k : Fin r, vecMulVec (u k.castSucc) (v k.castSucc) with hN
      have h2 := posVar_dyad_le N (u (Fin.last r)) (v (Fin.last r)) R C hR hC T
      have e : M + ∑ k, vecMulVec (u k) (v k)
          = N + vecMulVec (u (Fin.last r)) (v (Fin.last r)) := by
        rw [Fin.sum_univ_castSucc, hN, add_assoc]
      rw [e]
      have h3 := posVar_add_le
        (fun t => (rectRank N (R t) (C t) : ℤ) - rectRank M (R t) (C t))
        (fun t => (rectRank (N + vecMulVec (u (Fin.last r)) (v (Fin.last r))) (R t) (C t) : ℤ)
          - rectRank N (R t) (C t)) T
      have e' : (fun t => (rectRank (N + vecMulVec (u (Fin.last r)) (v (Fin.last r)))
          (R t) (C t) : ℤ) - rectRank M (R t) (C t)) =
          (fun t => (rectRank N (R t) (C t) : ℤ) - rectRank M (R t) (C t)) +
          (fun t => (rectRank (N + vecMulVec (u (Fin.last r)) (v (Fin.last r))) (R t) (C t) : ℤ)
            - rectRank N (R t) (C t)) := by
        funext t
        simp only [Pi.add_apply]
        ring
      rw [e']
      push_cast
      omega
  have := key _ u v M
  rwa [← h] at this

/-- The initial segment of length `k` in `Fin n`. -/
def iic (n k : ℕ) : Finset (Fin n) := univ.filter fun x => (x : ℕ) < k

theorem card_inter_iic_succ (S : Finset (Fin n)) (i : Fin n) :
    ((S ∩ iic n (i + 1)).card : ℤ) - (S ∩ iic n i).card = if i ∈ S then 1 else 0 := by
  classical
  have h : S ∩ iic n (i + 1) = if i ∈ S then insert i (S ∩ iic n i) else S ∩ iic n i := by
    ext x
    split_ifs with hi <;> simp only [iic, mem_insert, mem_inter, mem_filter, mem_univ, true_and]
    · constructor
      · rintro ⟨hx, h⟩
        rcases eq_or_ne x i with e | e
        · exact Or.inl e
        · exact Or.inr ⟨hx, by have := Fin.val_ne_of_ne e; omega⟩
      · rintro (rfl | ⟨hx, h⟩)
        exacts [⟨hi, by omega⟩, ⟨hx, by omega⟩]
    · refine and_congr_right fun hx => ⟨fun h => ?_, fun h => by omega⟩
      have := Fin.val_ne_of_ne (ne_of_mem_of_not_mem hx hi)
      omega
  rw [h]
  split_ifs with hi
  · rw [card_insert_of_notMem (by simp [iic])]
    push_cast
    ring
  · ring

/-- The flags of the difference of two weak inverses count the gains. -/
private theorem gains_le_posVar {T₁ T₂ L₁ L₂ : Matrix (Fin n) (Fin n) K}
    {S₁ P₁ S₂ P₂ : Finset (Fin n)} (hT₁ : ∀ p s, p < s → T₁ p s = 0)
    (hT₂ : ∀ p s, p < s → T₂ p s = 0) (h₁ : IsPaddedInverse T₁ S₁ P₁ L₁)
    (h₂ : IsPaddedInverse T₂ S₂ P₂ L₂) :
    ((S₂ \ S₁).card + (P₁ \ P₂).card : ℤ) ≤
      posVar (fun t => (rectRank L₂ (iic n ((t + 1) / 2)) (iic n (t / 2))ᶜ : ℤ)
        - rectRank L₁ (iic n ((t + 1) / 2)) (iic n (t / 2))ᶜ) (2 * n) := by
  classical
  have down : ∀ k, ∀ x ∈ iic n k, ∀ y ≤ x, y ∈ iic n k := fun k x hx y hy => by
    simp only [iic, mem_filter, mem_univ, true_and] at hx ⊢
    exact lt_of_le_of_lt (Fin.le_def.1 hy) hx
  have flag : ∀ {T L : Matrix (Fin n) (Fin n) K} {S P : Finset (Fin n)},
      (∀ p s, p < s → T p s = 0) → IsPaddedInverse T S P L → ∀ t,
      (rectRank L (iic n ((t + 1) / 2)) (iic n (t / 2))ᶜ : ℤ)
        = (S ∩ iic n ((t + 1) / 2)).card - (P ∩ iic n (t / 2)).card := by
    intro T L S P hT h t
    have := rectRank_weak_inverse hT h (iic n ((t + 1) / 2)) (iic n (t / 2)) (down _) (down _)
      (fun x hx => by
        simp only [iic, mem_filter, mem_univ, true_and] at hx ⊢
        omega)
    omega
  have half : ∀ (f : ℕ → ℤ) (m : ℕ), ∑ t ∈ range (2 * m), f t =
      ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
    intro f m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
      ring
  have count : ∀ A B : Finset (Fin n), ((A \ B).card : ℤ) =
      ∑ i : Fin n, max ((if i ∈ A then (1 : ℤ) else 0) - if i ∈ B then 1 else 0) 0 := by
    intro A B
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      ← sum_subset (subset_univ (A \ B)) fun i _ hi => ?_]
    · refine sum_congr rfl fun i hi => ?_
      rw [mem_sdiff] at hi
      simp [hi.1, hi.2]
    · rw [mem_sdiff, not_and_not_right] at hi
      by_cases hA : i ∈ A
      · simp [hA, hi hA]
      · simp only [hA, ite_false]
        split_ifs <;> norm_num
  rw [posVar, half, count, count, ← sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range (fun i => _ + _)]
  refine sum_le_sum fun i _ => add_le_add (le_of_eq ?_) (le_of_eq ?_)
  · have e1 : (2 * (i : ℕ) + 1) / 2 = i := by omega
    have e2 : (2 * (i : ℕ) + 1 + 1) / 2 = i + 1 := by omega
    have e3 : (2 * (i : ℕ)) / 2 = i := by omega
    rw [flag hT₂ h₂ (2 * (i : ℕ) + 1), flag hT₁ h₁ (2 * (i : ℕ) + 1),
      flag hT₂ h₂ (2 * (i : ℕ)), flag hT₁ h₁ (2 * (i : ℕ)), e1, e2, e3,
      ← card_inter_iic_succ S₂, ← card_inter_iic_succ S₁]
    congr 1
    ring
  · have e1 : (2 * (i : ℕ) + 1) / 2 = i := by omega
    have e2 : (2 * (i : ℕ) + 1 + 1) / 2 = i + 1 := by omega
    have e3 : (2 * (i : ℕ) + 1 + 1 + 1) / 2 = i + 1 := by omega
    rw [flag hT₂ h₂ (2 * (i : ℕ) + 1 + 1), flag hT₁ h₁ (2 * (i : ℕ) + 1 + 1),
      flag hT₂ h₂ (2 * (i : ℕ) + 1), flag hT₁ h₁ (2 * (i : ℕ) + 1), e1, e2, e3,
      ← card_inter_iic_succ P₁, ← card_inter_iic_succ P₂]
    congr 1
    ring

/-- A visible completion of the difference of two normalized inverses. -/
def VisiblyEq (Z W : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j, i ≤ j → Z i j = W i j

/-- **`lem:visible`, the gains.**  `N_k = D_k L_k E_k` is a weak inverse with its lower
triangular multipliers.  The number of gains from the first square to the second is at most the
rank of any completion `Z` of the visible triangle of `N₂ - N₁`. -/
theorem gains_le_rank {T₁ T₂ L₁ L₂ D₁ D₂ E₁ E₂ Z : Matrix (Fin n) (Fin n) K}
    {S₁ P₁ S₂ P₂ : Finset (Fin n)} (hT₁ : ∀ p s, p < s → T₁ p s = 0)
    (hT₂ : ∀ p s, p < s → T₂ p s = 0) (h₁ : IsPaddedInverse T₁ S₁ P₁ L₁)
    (h₂ : IsPaddedInverse T₂ S₂ P₂ L₂)
    (hD₁ : ∀ i j, i < j → D₁ i j = 0) (hD₁' : ∀ i, D₁ i i ≠ 0)
    (hD₂ : ∀ i j, i < j → D₂ i j = 0) (hD₂' : ∀ i, D₂ i i ≠ 0)
    (hE₁ : ∀ i j, i < j → E₁ i j = 0) (hE₁' : ∀ i, E₁ i i ≠ 0)
    (hE₂ : ∀ i j, i < j → E₂ i j = 0) (hE₂' : ∀ i, E₂ i i ≠ 0)
    (hZ : VisiblyEq Z (D₂ * L₂ * E₂ - D₁ * L₁ * E₁)) :
    (S₂ \ S₁).card + (P₁ \ P₂).card ≤ Z.rank := by
  classical
  set R : ℕ → Finset (Fin n) := fun t => iic n ((t + 1) / 2) with hRdef
  set C : ℕ → Finset (Fin n) := fun t => (iic n (t / 2))ᶜ with hCdef
  have hR : Monotone R := fun a b hab x hx => by
    simp only [hRdef, iic, mem_filter, mem_univ, true_and] at hx ⊢
    omega
  have hC : Antitone C := fun a b hab x hx => by
    simp only [hCdef, iic, mem_compl, mem_filter, mem_univ, true_and] at hx ⊢
    omega
  have Rdown : ∀ t, ∀ x ∈ R t, ∀ y ≤ x, y ∈ R t := fun t x hx y hy => by
    simp only [hRdef, iic, mem_filter, mem_univ, true_and] at hx ⊢
    exact lt_of_le_of_lt (Fin.le_def.1 hy) hx
  have Cup : ∀ t, ∀ x ∈ C t, ∀ y, x ≤ y → y ∈ C t := fun t x hx y hy => by
    simp only [hCdef, iic, mem_compl, mem_filter, mem_univ, true_and] at hx ⊢
    have := Fin.le_def.1 hy
    omega
  have e1 : ∀ t, rectRank (D₁ * L₁ * E₁) (R t) (C t) = rectRank L₁ (R t) (C t) := fun t =>
    rectRank_lower_mul _ _ _ hD₁ hD₁' hE₁ hE₁' _ _ (Rdown t) (Cup t)
  have e2 : ∀ t, rectRank (D₁ * L₁ * E₁ + Z) (R t) (C t) = rectRank L₂ (R t) (C t) := by
    intro t
    rw [← rectRank_lower_mul D₂ L₂ E₂ hD₂ hD₂' hE₂ hE₂' _ _ (Rdown t) (Cup t)]
    refine rectRank_congr fun i hi j hj => ?_
    have hij : i ≤ j := by
      simp only [hRdef, hCdef, iic, mem_compl, mem_filter, mem_univ, true_and] at hi hj
      exact Fin.le_def.2 (by omega)
    rw [Matrix.add_apply, hZ i j hij, Matrix.sub_apply]
    ring
  have h := posVar_add_le_rank (D₁ * L₁ * E₁) Z R C hR hC (2 * n)
  simp only [e1, e2] at h
  exact_mod_cast (gains_le_posVar hT₁ hT₂ h₁ h₂).trans h

/-- **`lem:visible`, the losses.** -/
theorem losses_le_rank {T₁ T₂ L₁ L₂ D₁ D₂ E₁ E₂ Z : Matrix (Fin n) (Fin n) K}
    {S₁ P₁ S₂ P₂ : Finset (Fin n)} (hT₁ : ∀ p s, p < s → T₁ p s = 0)
    (hT₂ : ∀ p s, p < s → T₂ p s = 0) (h₁ : IsPaddedInverse T₁ S₁ P₁ L₁)
    (h₂ : IsPaddedInverse T₂ S₂ P₂ L₂)
    (hD₁ : ∀ i j, i < j → D₁ i j = 0) (hD₁' : ∀ i, D₁ i i ≠ 0)
    (hD₂ : ∀ i j, i < j → D₂ i j = 0) (hD₂' : ∀ i, D₂ i i ≠ 0)
    (hE₁ : ∀ i j, i < j → E₁ i j = 0) (hE₁' : ∀ i, E₁ i i ≠ 0)
    (hE₂ : ∀ i j, i < j → E₂ i j = 0) (hE₂' : ∀ i, E₂ i i ≠ 0)
    (hZ : VisiblyEq Z (D₂ * L₂ * E₂ - D₁ * L₁ * E₁)) :
    (S₁ \ S₂).card + (P₂ \ P₁).card ≤ Z.rank := by
  have h := gains_le_rank (Z := -Z) hT₂ hT₁ h₂ h₁ hD₂ hD₂' hD₁ hD₁' hE₂ hE₂' hE₁ hE₁'
    (fun i j hij => by
      rw [Matrix.neg_apply, hZ i j hij, Matrix.sub_apply, Matrix.sub_apply, neg_sub])
  have e : (-Z).rank = Z.rank := by
    rw [show -Z = (-1 : K) • Z by rw [neg_one_smul]]
    exact rank_smul_of_mem_nonZeroDivisors Z
      (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.2 one_ne_zero))
  rwa [e] at h

end SkewExistenceAyb
