/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Flags

/-!
# Balanced and deficient ends

`lem:head-rank`.  A comparison `A → B` of weak boards on `Fin n`.  `(S_A, P_A)` and `(S_B, P_B)`
are the two masks; `H` is `{0}` when `A` is an initial mask `U` (its square omits the head input
and row `0` is deleted), and `∅` otherwise; `Z` is `{c}` when `B` is a terminal mask `L` (its
square omits the test `c` and column `c` is deleted), and `∅` otherwise.  Since the positions
after `c` are unrestricted, this includes an appended balanced weak interval.

* `head_rank_le`: the rank of the difference on the retained rows and columns is at most `G`.
* `le_completion_rank`: every completion of the visible retained entries has rank at least `G`.
* `head_rank`: both ranks equal `G = |S_B \ S_A| + |P_A \ P_B|`.
-/

namespace SkewExistenceAyb

open Finset Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The hypotheses of `lem:head-rank`: the heat matrix `T`, the multipliers `D` and `E`, the two
masks with their invertible squares, the homogeneous input `u` of an initial mask and the
reversed unit `w` of a terminal mask. -/
structure HeadRankData (T D E LA LB : Matrix (Fin n) (Fin n) K)
    (SA PA SB PB H Z : Finset (Fin n)) (c : Fin n) : Prop where
  hT : ∀ p s, p < s → T p s = 0
  hD : ∀ i j, i < j → D i j = 0
  hD' : ∀ i, D i i ≠ 0
  hE : ∀ i j, i < j → E i j = 0
  hE' : ∀ i, E i i ≠ 0
  squareA : IsPaddedInverse T (SA \ H) PA LA
  squareB : IsPaddedInverse T SB (PB \ Z) LB
  head : ∀ z ∈ H, (z : ℕ) = 0 ∧ z ∈ SA
  balA : SA.card = PA.card + H.card
  term : ∀ z ∈ Z, z = c ∧ c ∈ PB
  balB : Z = {c} → (SB.filter (· ≤ c)).card = ((PB \ Z).filter (· ≤ c)).card
  input : H.Nonempty → ∃ u : Fin n → K, (∀ x, x ∉ SA → u x = 0) ∧ (∀ p ∈ PA, (T *ᵥ u) p = 0) ∧
    (∀ z ∈ H, u z ≠ 0) ∧ ∀ x, x ∉ H → (D *ᵥ u) x = 0
  unit : Z = {c} → ∃ w : Fin n → K, (∀ x, x ∉ PB → w x = 0) ∧ w c ≠ 0 ∧
    (∀ s ∈ SB, (w ᵥ* T) s = 0) ∧ ∀ y, y ≠ c → (w ᵥ* E) y = 0

namespace HeadRankData

variable {T D E LA LB : Matrix (Fin n) (Fin n) K} {SA PA SB PB H Z : Finset (Fin n)} {c : Fin n}

private theorem eq_empty_or (h : HeadRankData T D E LA LB SA PA SB PB H Z c) :
    Z = ∅ ∨ Z = {c} := by
  rcases Z.eq_empty_or_nonempty with e | ⟨z, hz⟩
  · exact Or.inl e
  refine Or.inr (Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy => (h.term y hy).1⟩)
  exact (h.term z hz).1 ▸ hz

/-- The solution of a weak square satisfies the equations at its tests. -/
private theorem apply_tests {S P : Finset (Fin n)} {L : Matrix (Fin n) (Fin n) K}
    (hL : IsPaddedInverse T S P L) (f : Fin n → K) (p : Fin n) (hp : p ∈ P) :
    (T *ᵥ (L *ᵥ f)) p = f p := by
  rw [mulVec_mulVec]
  change ∑ p', (T * L) p p' * f p' = f p
  rw [sum_eq_single p]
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

private theorem apply_support {S P : Finset (Fin n)} {L : Matrix (Fin n) (Fin n) K}
    (hL : IsPaddedInverse T S P L) (f : Fin n → K) (x : Fin n) (hx : x ∉ S) :
    (L *ᵥ f) x = 0 := by
  change ∑ p, L x p * f p = 0
  exact sum_eq_zero fun p _ => by
    rw [show L x p = 0 from by_contra fun c => hx (hL.support x p c).1, zero_mul]

/-- **`lem:head-rank`, the upper bound.** -/
theorem head_rank_le (h : HeadRankData T D E LA LB SA PA SB PB H Z c) :
    rectRank (D * LB * E - D * LA * E) Hᶜ Zᶜ ≤ (SB \ SA).card + (PA \ PB).card := by
  classical
  set S := SA ∪ SB with hS
  set P := PA ∩ PB with hP
  -- the homogeneous space
  set res : (Fin n → K) →ₗ[K] ((Sᶜ : Finset _) → K) := LinearMap.funLeft K K Subtype.val with hres
  set tst : (Fin n → K) →ₗ[K] (P → K) := LinearMap.funLeft K K Subtype.val ∘ₗ T.mulVecLin with htst
  set V : Submodule K (Fin n → K) := LinearMap.ker res ⊓ LinearMap.ker tst with hV
  have memV : ∀ x, x ∈ V ↔ (∀ s, s ∉ S → x s = 0) ∧ ∀ p ∈ P, (T *ᵥ x) p = 0 := by
    intro x
    rw [hV, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
    refine and_congr ⟨fun e s hs => congrFun e ⟨s, mem_compl.2 hs⟩, fun e => funext fun s => ?_⟩
      ⟨fun e p hp => congrFun e ⟨p, hp⟩, fun e => funext fun p => e p p.2⟩
    exact e s (mem_compl.1 s.2)
  have hdim : Module.finrank K V + P.card = S.card := by
    set ext : (S → K) →ₗ[K] (Fin n → K) :=
      { toFun := fun y x => if hx : x ∈ S then y ⟨x, hx⟩ else 0
        map_add' := fun y z => by
          funext x
          simp only [Pi.add_apply]
          split_ifs
          exacts [rfl, (add_zero 0).symm]
        map_smul' := fun a y => by
          funext x
          simp only [Pi.smul_apply, RingHom.id_apply]
          split_ifs
          exacts [rfl, (smul_zero a).symm] } with hext
    have ext_apply : ∀ y x, ext y x = if hx : x ∈ S then y ⟨x, hx⟩ else 0 := fun _ _ => rfl
    have hinj : Function.Injective ext := fun y z e => funext fun x => by
      have := congrFun e x
      rwa [ext_apply, ext_apply, dite_eq_left x.2, dite_eq_left x.2] at this
    have hVmap : V = (LinearMap.ker (tst ∘ₗ ext)).map ext := by
      ext x
      rw [memV, Submodule.mem_map]
      constructor
      · rintro ⟨h1, h2⟩
        have e : ext (fun s => x s) = x := funext fun s => by
          rw [ext_apply]
          split_ifs with hs
          exacts [rfl, (h1 s hs).symm]
        refine ⟨fun s => x s, LinearMap.mem_ker.2 (funext fun p => ?_), e⟩
        change (T *ᵥ ext fun s => x s) p = 0
        rw [e]
        exact h2 p p.2
      · rintro ⟨y, hy, rfl⟩
        refine ⟨fun s hs => by rw [ext_apply, dite_eq_right hs], fun p hp => ?_⟩
        exact congrFun (LinearMap.mem_ker.1 hy) ⟨p, hp⟩
    have hsurj : LinearMap.range (tst ∘ₗ ext) = ⊤ := by
      refine LinearMap.range_eq_top.2 fun g => ?_
      set f : Fin n → K := fun p => if hp : p ∈ P then g ⟨p, hp⟩ else 0 with hf
      have e : ext (fun s => (LA *ᵥ f) s) = LA *ᵥ f := funext fun s => by
        rw [ext_apply]
        split_ifs with hs
        · rfl
        refine (apply_support h.squareA f s fun c' => hs ?_).symm
        exact mem_union_left _ (mem_sdiff.1 c').1
      refine ⟨fun s => (LA *ᵥ f) s, funext fun p => ?_⟩
      change (T *ᵥ ext fun s => (LA *ᵥ f) s) p = g p
      rw [e, apply_tests h.squareA f p (mem_inter.1 p.2).1, hf]
      exact dite_eq_left p.2
    have h1 := LinearMap.finrank_range_add_finrank_ker (tst ∘ₗ ext)
    rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h1
    rw [hVmap, ← (Submodule.equivMapOfInjective ext hinj _).finrank_eq]
    omega
  have hcount : Module.finrank K V = (SB \ SA).card + (PA \ PB).card + H.card := by
    have h1 : S.card = SA.card + (SB \ SA).card := by
      rw [hS, add_comm, card_sdiff_add_card, union_comm]
    have h2 : P.card + (PA \ PB).card = PA.card := card_inter_add_card_sdiff PA PB
    have h3 := h.balA
    omega
  -- both solutions satisfy the common tests
  set out : (Fin n → K) →ₗ[K] ((Hᶜ : Finset _) → K) :=
    LinearMap.funLeft K K Subtype.val ∘ₗ D.mulVecLin with hout
  have hrange : LinearMap.range ((D * LB * E - D * LA * E).submatrix
      (Subtype.val : (Hᶜ : Finset _) → Fin n)
      (Subtype.val : (Zᶜ : Finset _) → Fin n)).mulVecLin ≤ V.map out := by
    rintro _ ⟨g, rfl⟩
    set f : Fin n → K := fun y => if hy : y ∈ Zᶜ then g ⟨y, hy⟩ else 0 with hf
    set q := E *ᵥ f with hq
    set x := LB *ᵥ q - LA *ᵥ q with hx
    have htests : ∀ p ∈ PB, (T *ᵥ (LB *ᵥ q)) p = q p := by
      intro p hp
      by_cases hpZ : p ∈ Z
      swap
      · exact apply_tests h.squareB q p (mem_sdiff.2 ⟨hp, hpZ⟩)
      obtain ⟨hpc, -⟩ := h.term p hpZ
      have hZc : Z = {c} := (h.eq_empty_or).resolve_left fun e => by simp [e] at hpZ
      obtain ⟨w, hw1, hwc, hw3, hw4⟩ := h.unit hZc
      have e1 : w ⬝ᵥ (T *ᵥ (LB *ᵥ q)) = 0 := by
        rw [dotProduct_mulVec]
        refine sum_eq_zero fun s _ => ?_
        by_cases hs : s ∈ SB
        · rw [hw3 s hs, zero_mul]
        · rw [apply_support h.squareB q s hs, mul_zero]
      have e2 : w ⬝ᵥ q = 0 := by
        rw [hq, dotProduct_mulVec]
        refine sum_eq_zero fun y _ => ?_
        rcases eq_or_ne y c with rfl | hy
        · rw [show f y = 0 from dite_eq_right fun c' => (mem_compl.1 c') (hZc ▸ mem_singleton_self y),
            mul_zero]
        · rw [hw4 y hy, zero_mul]
      have e3 : w ⬝ᵥ (T *ᵥ (LB *ᵥ q) - q) = w c * ((T *ᵥ (LB *ᵥ q)) c - q c) := by
        refine sum_eq_single c (fun y _ hy => ?_) fun hc => absurd (mem_univ _) hc
        by_cases hyP : y ∈ PB
        · rw [Pi.sub_apply, apply_tests h.squareB q y (mem_sdiff.2 ⟨hyP, fun c' =>
            hy (h.term y c').1⟩), sub_self, mul_zero]
        · rw [hw1 y hyP, zero_mul]
      rw [dotProduct_sub, e1, e2, sub_zero] at e3
      rw [hpc]
      exact sub_eq_zero.1 ((mul_eq_zero.1 e3.symm).resolve_left hwc)
    have hxV : x ∈ V := by
      rw [memV]
      refine ⟨fun s hs => ?_, fun p hp => ?_⟩
      · rw [hS, mem_union, not_or] at hs
        rw [hx, Pi.sub_apply, apply_support h.squareB q s hs.2,
          apply_support h.squareA q s fun c' => hs.1 (mem_sdiff.1 c').1, sub_zero]
      · have hp' := mem_inter.1 hp
        rw [hx, mulVec_sub, Pi.sub_apply, htests p hp'.2, apply_tests h.squareA q p hp'.1,
          sub_self]
    refine ⟨x, hxV, funext fun i => ?_⟩
    have e : D *ᵥ x = (D * LB * E - D * LA * E) *ᵥ f := by
      rw [hx, hq, mulVec_sub, sub_mulVec]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    change (D *ᵥ x) i = ∑ j : (Zᶜ : Finset _), (D * LB * E - D * LA * E) i j * g j
    rw [e]
    change ∑ y, (D * LB * E - D * LA * E) i y * f y = _
    rw [← sum_subset (subset_univ Zᶜ) fun y _ hy => by
        rw [show f y = 0 from dite_eq_right hy, mul_zero],
      ← sum_coe_sort Zᶜ fun y => (D * LB * E - D * LA * E) i y * f y]
    exact sum_congr rfl fun j _ => by rw [show f j = g j from dite_eq_left j.2]
  refine (Submodule.finrank_mono hrange).trans ?_
  rcases H.eq_empty_or_nonempty with hH | hH
  · refine (Submodule.finrank_map_le _ _).trans ?_
    rw [hcount, hH, card_empty, add_zero]
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := h.input hH
  obtain ⟨z, hz⟩ := hH
  have hH1 : H.card = 1 := card_eq_one.2 ⟨z, eq_singleton_iff_unique_mem.2 ⟨hz, fun y hy =>
    Fin.ext (by rw [(h.head y hy).1, (h.head z hz).1])⟩⟩
  have huV : u ∈ V := (memV u).2 ⟨fun s hs => hu1 s fun c' => hs (mem_union_left _ c'),
    fun p hp => hu2 p (mem_inter.1 hp).1⟩
  have hu0 : u ≠ 0 := fun e => hu3 z hz (by rw [e]; rfl)
  have hker : (⟨u, huV⟩ : V) ∈ LinearMap.ker (out ∘ₗ V.subtype) :=
    LinearMap.mem_ker.2 (funext fun i => hu4 i (mem_compl.1 i.2))
  have h1 := LinearMap.finrank_range_add_finrank_ker (out ∘ₗ V.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype] at h1
  have h2 : 0 < Module.finrank K (LinearMap.ker (out ∘ₗ V.subtype)) := by
    refine Nat.pos_of_ne_zero fun e => hu0 ?_
    rw [Submodule.finrank_eq_zero] at e
    rw [e, Submodule.mem_bot] at hker
    exact congrArg Subtype.val hker
  omega

end HeadRankData

/-! ### The lower bound -/

/-- The rank gained on adding the row `h`. -/
private theorem rectRank_insert {m p : Type*} [Fintype p] [DecidableEq m]
    (M : Matrix m p K) (R : Finset m) (C : Finset p) (h : m)
    [Decidable ((fun j : C => M h j) ∈
      Submodule.span K ((fun k (j : C) => M k j) '' (R : Set m)))] :
    rectRank M (insert h R) C = rectRank M R C +
      if (fun j : C => M h j) ∈ Submodule.span K ((fun k (j : C) => M k j) '' (R : Set m))
      then 0 else 1 := by
  have key : ∀ R : Finset m, rectRank M R C =
      Module.finrank K (Submodule.span K ((fun k (j : C) => M k j) '' (R : Set m))) := by
    intro R
    unfold rectRank
    rw [rank_eq_finrank_span_row]
    have : Set.range (M.submatrix (Subtype.val : R → m) (Subtype.val : C → p)).row =
        (fun k (j : C) => M k j) '' (R : Set m) := by
      ext v
      simp only [Set.mem_range, Set.mem_image, mem_coe]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, k.2, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, hk⟩, rfl⟩
    rw [this]
  rw [key, key, coe_insert, Set.image_insert_eq]
  set s := (fun k (j : C) => M k j) '' (R : Set m)
  split_ifs with hm
  · rw [Submodule.span_insert_eq_span hm, add_zero]
  have hlt : Submodule.span K s < Submodule.span K (insert (fun j : C => M h j) s) :=
    lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun e =>
      hm (e ▸ Submodule.subset_span (Set.mem_insert _ _))
  refine le_antisymm ?_ (Submodule.finrank_lt_finrank_of_lt hlt)
  rw [Submodule.span_insert, sup_comm]
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
  exact (finrank_span_le_card (R := K) {fun j : C => M h j}).trans (by simp)

/-- The rank lost on deleting a row cannot increase when rows are added and columns removed. -/
private theorem row_loss_anti {m p : Type*} [Fintype p] [DecidableEq m]
    (M : Matrix m p K) {R R' : Finset m} {C C' : Finset p} (hR : R ⊆ R') (hC : C' ⊆ C) (h : m) :
    (rectRank M (insert h R') C' : ℤ) - rectRank M R' C' ≤
      (rectRank M (insert h R) C : ℤ) - rectRank M R C := by
  classical
  have persist : (fun j : C => M h j) ∈
      Submodule.span K ((fun k (j : C) => M k j) '' (R : Set m)) →
      (fun j : C' => M h j) ∈
        Submodule.span K ((fun k (j : C') => M k j) '' (R' : Set m)) := by
    intro hm
    set res : (C → K) →ₗ[K] (C' → K) := LinearMap.funLeft K K fun j => ⟨j, hC j.2⟩ with hres
    have := Submodule.mem_map_of_mem (f := res) hm
    rw [Submodule.map_span, ← Set.image_comp] at this
    exact Submodule.span_mono (Set.image_mono (coe_subset.2 hR)) this
  rw [rectRank_insert, rectRank_insert]
  push_cast
  split_ifs with h1 h2 <;> first | omega | exact absurd (persist ‹_›) h1

private theorem col_loss_mono {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (M : Matrix m p K) {R R' : Finset m} {C C' : Finset p} (hR : R ⊆ R') (hC : C' ⊆ C) (c : p) :
    (rectRank M R (insert c C) : ℤ) - rectRank M R C ≤
      (rectRank M R' (insert c C') : ℤ) - rectRank M R' C' := by
  have t : ∀ (R : Finset m) (C : Finset p), rectRank M R C = rectRank Mᵀ C R := fun R C => by
    unfold rectRank
    rw [← rank_transpose, transpose_submatrix]
  simp only [t]
  exact row_loss_anti Mᵀ hC hR c

namespace HeadRankData

variable {T D E LA LB : Matrix (Fin n) (Fin n) K} {SA PA SB PB H Z : Finset (Fin n)} {c : Fin n}

/-- **`lem:head-rank`, the lower bound**: every completion `W` of the visible retained entries of
the difference has rank at least `G` on the retained rows and columns. -/
theorem le_completion_rank (h : HeadRankData T D E LA LB SA PA SB PB H Z c)
    (W : Matrix (Fin n) (Fin n) K)
    (hW : ∀ i j, i ≤ j → i ∉ H → j ∉ Z → W i j = (D * LB * E - D * LA * E) i j) :
    (SB \ SA).card + (PA \ PB).card ≤ rectRank W Hᶜ Zᶜ := by
  classical
  set KA := D * LA * E with hKA
  set KB := D * LB * E with hKB
  set I : ℕ → Finset (Fin n) := fun t => iic n ((t + 1) / 2) with hI
  set J : ℕ → Finset (Fin n) := fun t => (iic n (t / 2))ᶜ with hJ
  set R : ℕ → Finset (Fin n) := fun t => I t \ H with hRdef
  set C : ℕ → Finset (Fin n) := fun t => J t \ Z with hCdef
  have memI : ∀ t (x : Fin n), x ∈ I t ↔ (x : ℕ) < (t + 1) / 2 := fun t x => by simp [hI, iic]
  have memJ : ∀ t (x : Fin n), x ∈ J t ↔ t / 2 ≤ (x : ℕ) := fun t x => by simp [hJ, iic]
  have monoI : ∀ a b, a ≤ b → I a ⊆ I b := fun a b hab x hx => by
    rw [memI] at hx ⊢
    omega
  have antiJ : ∀ a b, a ≤ b → J b ⊆ J a := fun a b hab x hx => by
    rw [memJ] at hx ⊢
    omega
  have hR : Monotone R := fun a b hab => sdiff_subset_sdiff (monoI a b hab) Subset.rfl
  have hC : Antitone C := fun a b hab => sdiff_subset_sdiff (antiJ a b hab) Subset.rfl
  -- the completion restricted to the retained block
  set W' : Matrix (Fin n) (Fin n) K := fun i j => if i ∉ H ∧ j ∉ Z then W i j else 0 with hW'
  have hrank : W'.rank ≤ rectRank W Hᶜ Zᶜ := by
    set A : Matrix (Fin n) (Hᶜ : Finset _) K := (1 : Matrix (Fin n) (Fin n) K).submatrix id
      Subtype.val with hA
    set B : Matrix (Zᶜ : Finset _) (Fin n) K := (1 : Matrix (Fin n) (Fin n) K).submatrix
      Subtype.val id with hB
    have e : W' = A * W.submatrix (Subtype.val : (Hᶜ : Finset _) → Fin n)
        (Subtype.val : (Zᶜ : Finset _) → Fin n) * B := by
      ext i j
      have left : ∀ (f : Fin n → K), ∑ k : (Hᶜ : Finset _), (1 : Matrix (Fin n) (Fin n) K) i k * f k
          = if i ∉ H then f i else 0 := by
        intro f
        rw [sum_coe_sort Hᶜ fun k => (1 : Matrix (Fin n) (Fin n) K) i k * f k]
        simp [one_apply, ite_mul, sum_ite_eq, mem_compl]
      have right : ∀ (f : Fin n → K), ∑ k : (Zᶜ : Finset _), f k * (1 : Matrix (Fin n) (Fin n) K) k j
          = if j ∉ Z then f j else 0 := by
        intro f
        rw [sum_coe_sort Zᶜ fun k => f k * (1 : Matrix (Fin n) (Fin n) K) k j]
        simp [one_apply, mul_ite, sum_ite_eq', mem_compl]
      change W' i j = ∑ l : (Zᶜ : Finset _), (∑ k : (Hᶜ : Finset _),
        (1 : Matrix (Fin n) (Fin n) K) i k * W k l) * (1 : Matrix (Fin n) (Fin n) K) l j
      rw [right fun l => ∑ k : (Hᶜ : Finset _), (1 : Matrix (Fin n) (Fin n) K) i k * W k l,
        left fun k => W k j]
      simp only [hW', ite_and]
      split_ifs <;> rfl
    rw [e]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  -- flags
  set f : Matrix (Fin n) (Fin n) K → ℕ → ℤ := fun M t => rectRank M (I t) (J t) with hf
  set g : Matrix (Fin n) (Fin n) K → ℕ → ℤ := fun M t => rectRank M (R t) (C t) with hg
  have eB : ∀ t, (rectRank (KA + W') (R t) (C t) : ℤ) = g KB t := by
    intro t
    refine congrArg Nat.cast (rectRank_congr fun i hi j hj => ?_)
    obtain ⟨hiI, hiH⟩ := mem_sdiff.1 hi
    obtain ⟨hjJ, hjZ⟩ := mem_sdiff.1 hj
    have hij : i ≤ j := by
      rw [memI] at hiI
      rw [memJ] at hjJ
      exact Fin.le_def.2 (by omega)
    rw [Matrix.add_apply, show W' i j = W i j from ite_eq_left ⟨hiH, hjZ⟩, hW i j hij hiH hjZ,
      Matrix.sub_apply]
    ring
  have hpos : posVar (g KB - g KA) (2 * n) ≤ (rectRank W Hᶜ Zᶜ : ℤ) := by
    have h1 := posVar_add_le_rank KA W' R C hR hC (2 * n)
    simp only [eB] at h1
    exact h1.trans (by exact_mod_cast hrank)
  -- the full flags
  have down : ∀ t, ∀ x ∈ I t, ∀ y ≤ x, y ∈ I t := fun t x hx y hy => by
    rw [memI] at hx ⊢
    have := Fin.le_def.1 hy
    omega
  have up : ∀ t, ∀ x ∈ J t, ∀ y, x ≤ y → y ∈ J t := fun t x hx y hy => by
    rw [memJ] at hx ⊢
    have := Fin.le_def.1 hy
    omega
  have flag : ∀ {S P : Finset (Fin n)} {L : Matrix (Fin n) (Fin n) K},
      IsPaddedInverse T S P L → ∀ t, f (D * L * E) t
        = (S ∩ iic n ((t + 1) / 2)).card - (P ∩ iic n (t / 2)).card := by
    intro S P L hL t
    have h1 := rectRank_lower_mul D L E h.hD h.hD' h.hE h.hE' (I t) (J t) (down t) (up t)
    have h2 := rectRank_weak_inverse h.hT hL (I t) (iic n (t / 2)) (down t)
      (fun x hx y hy => by
        simp only [iic, mem_filter, mem_univ, true_and] at hx ⊢
        exact lt_of_le_of_lt (Fin.le_def.1 hy) hx)
      (fun x hx => by
        rw [memI]
        simp only [iic, mem_filter, mem_univ, true_and] at hx
        omega)
    change (rectRank (D * L * E) (I t) (J t) : ℤ) = _
    rw [h1]
    change rectRank L (I t) (J t) + (P ∩ iic n (t / 2)).card = (S ∩ iic n ((t + 1) / 2)).card at h2
    simp only [hI] at h2 ⊢
    omega
  -- column `c` of a terminal board vanishes on the rows up to `c`
  have colB : Z = {c} → ∀ x y : Fin n, x ≤ c → c ≤ y → LB x y = 0 := by
    intro hZc x y hx hy
    by_cases hyP : y ∈ PB \ Z
    swap
    · exact by_contra fun k => hyP (h.squareB.support x y k).2
    have hcy : c < y := lt_of_le_of_ne hy fun e =>
      (mem_sdiff.1 hyP).2 (by rw [hZc, mem_singleton, e])
    have hQ : ∀ x ∈ univ.filter (· ≤ c), ∀ y ≤ x, y ∈ univ.filter (fun a : Fin n => a ≤ c) :=
      fun x hx y hy => mem_filter.2 ⟨mem_univ _, le_trans hy (mem_filter.1 hx).2⟩
    have h1 := rectRank_weak_inverse h.hT h.squareB _ _ hQ hQ Subset.rfl
    have h2 := h.balB hZc
    have e1 : SB ∩ univ.filter (· ≤ c) = SB.filter (· ≤ c) := by
      rw [inter_filter, inter_univ]
    have e2 : (PB \ Z) ∩ univ.filter (· ≤ c) = (PB \ Z).filter (· ≤ c) := by
      rw [inter_filter, inter_univ]
    rw [e1, e2, h2] at h1
    have h3 : (LB.submatrix (Subtype.val : (univ.filter (· ≤ c) : Finset (Fin n)) → Fin n)
        (Subtype.val : ((univ.filter (· ≤ c))ᶜ : Finset (Fin n)) → Fin n)) = 0 := by
      have h4 : (LB.submatrix (Subtype.val : (univ.filter (· ≤ c) : Finset (Fin n)) → Fin n)
          (Subtype.val : ((univ.filter (· ≤ c))ᶜ : Finset (Fin n)) → Fin n)).rank = 0 := by
        change rectRank LB _ _ = 0
        omega
      rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h4
      exact Matrix.toLin'.injective (by rw [map_zero]; exact h4)
    exact congrFun (congrFun h3 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩)
      ⟨y, mem_compl.2 fun k => not_le.2 hcy (mem_filter.1 k).2⟩
  have KBcol : Z = {c} → ∀ x : Fin n, x ≤ c → KB x c = 0 := by
    intro hZc x hx
    rw [hKB, Matrix.mul_apply]
    refine sum_eq_zero fun y _ => ?_
    rcases lt_or_ge y c with hy | hy
    · rw [h.hE y c hy, mul_zero]
    rw [Matrix.mul_apply, sum_eq_zero fun k _ => ?_, zero_mul]
    rcases lt_or_ge x k with hk | hk
    · rw [h.hD x k hk, zero_mul]
    · rw [colB hZc k y (le_trans hk hx) hy, mul_zero]
  have KArow : ∀ z ∈ H, ∀ y, KA z y = 0 := by
    intro z hz y
    have hz0 := (h.head z hz).1
    rw [hKA, Matrix.mul_apply]
    refine sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_apply, sum_eq_zero fun a _ => ?_, zero_mul]
    rcases eq_or_ne a z with rfl | ha
    · rw [show LA a k = 0 from by_contra fun q =>
        (mem_sdiff.1 (h.squareA.support a k q).1).2 hz, mul_zero]
    · have : z < a := Fin.lt_def.2 (by have := Fin.val_ne_of_ne ha; omega)
      rw [h.hD z a this, zero_mul]
  -- the two losses
  set κ : Matrix (Fin n) (Fin n) K → ℕ → ℤ := fun M t => f M t - rectRank M (I t) (C t) with hκ
  set ρ : Matrix (Fin n) (Fin n) K → ℕ → ℤ :=
    fun M t => rectRank M (I t) (C t) - g M t with hρ
  have gsplit : ∀ M t, g M t = f M t - κ M t - ρ M t := fun M t => by
    simp only [hκ, hρ]
    ring
  have κ0 : ∀ M t, (Z = ∅ ∨ 2 * (c : ℕ) + 2 ≤ t) → κ M t = 0 := by
    intro M t ht
    have : C t = J t := by
      rcases ht with ht | ht
      · simp [hCdef, ht]
      refine sdiff_eq_self_of_disjoint (disjoint_left.2 fun x hx hxZ => ?_)
      rw [memJ, (h.term x hxZ).1] at hx
      omega
    simp only [hκ, this, hf, sub_self]
  have insC : ∀ t, Z = {c} → t ≤ 2 * (c : ℕ) + 1 → insert c (C t) = J t := by
    intro t hZc ht
    have hc : c ∈ J t := by
      rw [memJ]
      omega
    change insert c (J t \ Z) = J t
    rw [hZc, sdiff_singleton_eq_erase, insert_erase hc]
  have κB : ∀ t, t ≤ 2 * (c : ℕ) + 1 → κ KB t = 0 := by
    intro t ht
    rcases h.eq_empty_or with hZ0 | hZc
    · exact κ0 _ _ (Or.inl hZ0)
    have tr : ∀ (R C : Finset (Fin n)), rectRank KB R C = rectRank KBᵀ C R := fun R C => by
      unfold rectRank
      rw [← rank_transpose, transpose_submatrix]
    have hcol : (fun i : I t => KBᵀ c i) = 0 := funext fun i =>
      KBcol hZc i (Fin.le_def.2 (by
        have := (memI t i).1 i.2
        omega))
    have h1 := rectRank_insert KBᵀ (C t) (I t) c
    rw [ite_eq_left (by rw [hcol]; exact Submodule.zero_mem _), add_zero, ← tr, ← tr,
      insC t hZc ht] at h1
    simp only [hκ, hf, h1, sub_self]
  have κA : ∀ a b, a ≤ b → b ≤ 2 * (c : ℕ) + 1 → κ KA a ≤ κ KA b := by
    intro a b hab hb
    rcases h.eq_empty_or with hZ0 | hZc
    · rw [κ0 _ _ (Or.inl hZ0), κ0 _ _ (Or.inl hZ0)]
    have hCC : C b ⊆ C a := hC hab
    have h1 := col_loss_mono KA (monoI a b hab) hCC c
    rw [insC a hZc (le_trans hab hb), insC b hZc hb] at h1
    exact h1
  have ρA : ∀ t, ρ KA t = 0 := by
    intro t
    have : rectRank KA (I t) (C t) = rectRank KA (R t) (C t) := by
      unfold rectRank
      rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
      refine le_antisymm (Submodule.finrank_mono (Submodule.span_le.2 ?_))
        (Submodule.finrank_mono (Submodule.span_mono ?_))
      · rintro _ ⟨i, rfl⟩
        by_cases hi : (i : Fin n) ∈ H
        · have : (KA.submatrix (Subtype.val : I t → Fin n) (Subtype.val : C t → Fin n)).row i
              = 0 := funext fun j => KArow _ hi _
          rw [this]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨⟨i, mem_sdiff.2 ⟨i.2, hi⟩⟩, rfl⟩
      · rintro _ ⟨i, rfl⟩
        exact ⟨⟨i, (mem_sdiff.1 i.2).1⟩, rfl⟩
    simp only [hρ, hg, this, sub_self]
  have ρB : ∀ a b, 1 ≤ a → a ≤ b → ρ KB b ≤ ρ KB a := by
    intro a b ha hab
    rcases H.eq_empty_or_nonempty with hH | ⟨z, hz⟩
    · simp [hρ, hg, hRdef, hH]
    have hHz : H = {z} := eq_singleton_iff_unique_mem.2 ⟨hz, fun y hy =>
      Fin.ext (by rw [(h.head y hy).1, (h.head z hz).1])⟩
    have ins : ∀ t, 1 ≤ t → insert z (R t) = I t := fun t ht => by
      have hzI : z ∈ I t := by
        rw [memI, (h.head z hz).1]
        omega
      change insert z (I t \ H) = I t
      rw [hHz, sdiff_singleton_eq_erase, insert_erase hzI]
    have h1 := row_loss_anti KB (hR hab) (hC hab) z
    rw [ins a ha, ins b (le_trans ha hab)] at h1
    exact h1
  have ρB0 : H = ∅ → ∀ t, ρ KB t = 0 := fun hH t => by simp [hρ, hg, hRdef, hH]
  -- the upward steps
  set d : ℕ → ℤ := g KB - g KA with hd
  have dform : ∀ t, d t = f KB t - f KA t - ρ KB t + (κ KA t - κ KB t) := fun t => by
    simp only [hd, Pi.sub_apply, gsplit, ρA]
    ring
  have κstep : ∀ t, t ≠ 2 * (c : ℕ) + 1 → κ KA t - κ KB t ≤ κ KA (t + 1) - κ KB (t + 1) := by
    intro t ht
    rcases lt_or_gt_of_ne ht with h1 | h1
    · have h2 := κA t (t + 1) (by omega) (by omega)
      rw [κB t (by omega), κB (t + 1) (by omega)]
      omega
    · rw [κ0 _ t (Or.inr (by omega)), κ0 _ t (Or.inr (by omega)),
        κ0 _ (t + 1) (Or.inr (by omega)), κ0 _ (t + 1) (Or.inr (by omega))]
  have half : ∀ (F : ℕ → ℤ) (m : ℕ), ∑ t ∈ range (2 * m), F t =
      ∑ i ∈ range m, (F (2 * i) + F (2 * i + 1)) := by
    intro F m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
      ring
  have rowstep : ∀ i : Fin n, i ∈ SB \ SA →
      1 ≤ max (d (2 * (i : ℕ) + 1) - d (2 * (i : ℕ))) 0 := by
    intro i hi
    obtain ⟨hiB, hiA⟩ := mem_sdiff.1 hi
    have hiH : i ∉ H := fun k => hiA (h.head i k).2
    have e1 : (2 * (i : ℕ) + 1) / 2 = i := by omega
    have e2 : (2 * (i : ℕ) + 1 + 1) / 2 = i + 1 := by omega
    have e3 : (2 * (i : ℕ)) / 2 = i := by omega
    have c1 := card_inter_iic_succ SB i
    have c2 := card_inter_iic_succ (SA \ H) i
    rw [ite_eq_left hiB] at c1
    rw [ite_eq_right fun k => hiA (mem_sdiff.1 k).1] at c2
    have f1 : (f KB (2 * i + 1) - f KA (2 * i + 1)) - (f KB (2 * i) - f KA (2 * i)) = 1 := by
      rw [hKB, hKA, flag h.squareB, flag h.squareA, flag h.squareB, flag h.squareA, e2, e3, e1]
      omega
    have r1 : ρ KB (2 * i + 1) ≤ ρ KB (2 * i) := by
      rcases H.eq_empty_or_nonempty with hH | ⟨z, hz⟩
      · rw [ρB0 hH, ρB0 hH]
      have hi0 : (i : ℕ) ≠ 0 := fun k => hiH (by
        have : i = z := Fin.ext (by rw [k, (h.head z hz).1])
        rwa [this])
      exact ρB _ _ (by omega) (by omega)
    have k1 := κstep (2 * i) (by omega)
    rw [dform, dform]
    omega
  have colstep : ∀ i : Fin n, i ∈ PA \ PB →
      1 ≤ max (d (2 * (i : ℕ) + 1 + 1) - d (2 * (i : ℕ) + 1)) 0 := by
    intro i hi
    obtain ⟨hiA, hiB⟩ := mem_sdiff.1 hi
    have hic : Z = {c} → (i : ℕ) ≠ c := fun hZc k =>
      hiB (Fin.ext k ▸ (h.term c (hZc ▸ mem_singleton_self c)).2)
    have e1 : (2 * (i : ℕ) + 1) / 2 = i := by omega
    have e2 : (2 * (i : ℕ) + 1 + 1) / 2 = i + 1 := by omega
    have e3 : (2 * (i : ℕ) + 1 + 1 + 1) / 2 = i + 1 := by omega
    have c1 := card_inter_iic_succ PA i
    have c2 := card_inter_iic_succ (PB \ Z) i
    rw [ite_eq_left hiA] at c1
    rw [ite_eq_right fun k => hiB (mem_sdiff.1 k).1] at c2
    have f1 : (f KB (2 * i + 1 + 1) - f KA (2 * i + 1 + 1))
        - (f KB (2 * i + 1) - f KA (2 * i + 1)) = 1 := by
      rw [hKB, hKA, flag h.squareB, flag h.squareA, flag h.squareB, flag h.squareA, e1, e2, e3]
      omega
    have r1 := ρB (2 * i + 1) (2 * i + 1 + 1) (by omega) (by omega)
    have k1 : κ KA (2 * i + 1) - κ KB (2 * i + 1) ≤
        κ KA (2 * i + 1 + 1) - κ KB (2 * i + 1 + 1) := by
      rcases h.eq_empty_or with hZ0 | hZc
      · simp only [κ0 _ _ (Or.inl hZ0), le_refl]
      exact κstep _ (by have := hic hZc; omega)
    rw [dform, dform]
    omega
  have count : ∀ (A : Finset (Fin n)) (F : Fin n → ℤ), (∀ i, 0 ≤ F i) → (∀ i ∈ A, 1 ≤ F i) →
      (A.card : ℤ) ≤ ∑ i, F i := by
    intro A F h0 h1
    calc (A.card : ℤ) = ∑ i ∈ A, 1 := by simp
      _ ≤ ∑ i ∈ A, F i := sum_le_sum h1
      _ ≤ ∑ i, F i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h0 i
  have htotal : (((SB \ SA).card + (PA \ PB).card : ℕ) : ℤ) ≤ posVar d (2 * n) := by
    rw [posVar, half, sum_add_distrib,
      ← Fin.sum_univ_eq_sum_range (fun i => max (d (2 * i + 1) - d (2 * i)) 0),
      ← Fin.sum_univ_eq_sum_range (fun i => max (d (2 * i + 1 + 1) - d (2 * i + 1)) 0)]
    push_cast
    exact add_le_add (count _ _ (fun _ => le_max_right _ _) rowstep)
      (count _ _ (fun _ => le_max_right _ _) colstep)
  exact_mod_cast htotal.trans hpos

/-- **`lem:head-rank`.**  The rank of the difference on the retained rows and columns equals
`G = |S_B \ S_A| + |P_A \ P_B|`, and so does the minimum rank of a completion of its visible
entries. -/
theorem head_rank (h : HeadRankData T D E LA LB SA PA SB PB H Z c) :
    rectRank (D * LB * E - D * LA * E) Hᶜ Zᶜ = (SB \ SA).card + (PA \ PB).card ∧
      ∀ W : Matrix (Fin n) (Fin n) K,
        (∀ i j, i ≤ j → i ∉ H → j ∉ Z → W i j = (D * LB * E - D * LA * E) i j) →
        (SB \ SA).card + (PA \ PB).card ≤ rectRank W Hᶜ Zᶜ :=
  ⟨le_antisymm h.head_rank_le (h.le_completion_rank _ fun _ _ _ _ _ => rfl),
    h.le_completion_rank⟩

end HeadRankData

/-- The data of `lem:head-rank` are satisfiable with both deletions present and `G = 1`:
an initial mask against a terminal mask on three positions. -/
theorem headRankData_nonvacuous :
    HeadRankData (K := ℚ) (n := 3) 1 1 1 0 (Matrix.single 1 1 1) {0} ∅ {1} {1, 2} {0} {2} 2 := by
  have tri : ∀ i j : Fin 3, i < j → (1 : Matrix (Fin 3) (Fin 3) ℚ) i j = 0 := fun i j h =>
    one_apply_ne h.ne
  have diag : ∀ i : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℚ) i i ≠ 0 := fun i => by
    rw [one_apply_eq]
    exact one_ne_zero
  have sq : ({1, 2} : Finset (Fin 3)) \ {2} = {1} := by decide
  have sqA : ({0} : Finset (Fin 3)) \ {0} = ∅ := by decide
  refine ⟨tri, tri, diag, tri, diag, ?_, ?_, ?_, by simp, ?_, fun _ => ?_, fun _ => ?_,
    fun _ => ?_⟩
  · rw [sqA]
    exact ⟨fun x y h => absurd rfl h, by simp, by simp⟩
  · rw [sq]
    refine ⟨fun x y h => ?_, ?_, ?_⟩
    · rw [single_apply] at h
      split_ifs at h with c
      · simp [← c.1, ← c.2]
      · exact absurd rfl h
    all_goals simp
  · simp
  · simp
  · rw [sq]
  · refine ⟨Pi.single 0 1, fun x hx => ?_, by simp, by simp, fun x hx => ?_⟩
    · exact Pi.single_eq_of_ne (by simpa using hx) _
    · rw [one_mulVec]
      exact Pi.single_eq_of_ne (by simpa using hx) _
  · refine ⟨Pi.single 2 1, fun x hx => ?_, by simp, fun s hs => ?_, fun y hy => ?_⟩
    · refine Pi.single_eq_of_ne (fun c => hx ?_) _
      simp [c]
    · rw [vecMul_one]
      refine Pi.single_eq_of_ne (fun c => ?_) _
      rw [mem_singleton] at hs
      rw [hs] at c
      exact absurd c (by decide)
    · rw [vecMul_one]
      exact Pi.single_eq_of_ne hy _

end SkewExistenceAyb
