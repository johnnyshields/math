/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.Transfer

/-!
# `VacancyTransfer` and `eq:complementary-test`

* `vacancyTransfer : VacancyTransfer`.
* `complementaryTest : ComplementaryTest`: **`eq:complementary-test`** of
  `lem:complementary-sites`.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)
open TrivSqZeroExt (inl inr fst snd)

variable {N : ℕ}

/-! ### Homogeneity -/

/-- A square minor of the heat matrix with rows and columns listed is homogeneous. -/
theorem jt_weight {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ι → Fin (N + 1)) (d : ℕ)
    (hd : ∑ i, (f i).val = ∑ i, (g i).val + d) :
    MvPolynomial.IsWeightedHomogeneous lambdaWeight
      (Matrix.of fun i k => lamT N (f i) (g k)).det d := by
  set e := (Fintype.equivFin ι).symm
  rw [← det_submatrix_equiv_self e]
  have m : (Matrix.of fun i k => lamT N (f i) (g k)).submatrix e e
      = jtMatrix (fun i => ((f (e i)).val : ℤ)) (fun i => ((g (e i)).val : ℤ)) := by
    ext i k : 1
    rfl
  rw [m]
  refine det_jtMatrix_isWeightedHomogeneous _ _ d ?_
  rw [← Nat.cast_sum, ← Nat.cast_sum, Equiv.sum_comp e fun i => (f i).val,
    Equiv.sum_comp e fun i => (g i).val]
  omega

section Weights

variable {P Q : Finset (Fin (N + 1))} {d : ℕ}

theorem sum_listing {n : ℕ} {f : Fin n → Fin (N + 1)} (hf : StrictMono f)
    {P : Finset (Fin (N + 1))} (iP : univ.image f = P) : ∑ i, (f i).val = ∑ p ∈ P, p.val :=
  (sum_image (f := fun p : Fin (N + 1) => p.val) hf.injective.injOn).symm.trans
    (congrArg (fun s => ∑ p ∈ s, p.val) iP)

theorem exists_listings (c : P.card = Q.card) :
    ∃ f g : Fin Q.card → Fin (N + 1), StrictMono f ∧ StrictMono g ∧ univ.image f = P
      ∧ univ.image g = Q :=
  ⟨P.orderEmbOfFin c, Q.orderEmbOfFin rfl, (P.orderEmbOfFin c).strictMono,
    (Q.orderEmbOfFin rfl).strictMono, image_orderEmbOfFin_univ P c,
    image_orderEmbOfFin_univ Q rfl⟩

theorem minor_weight (c : P.card = Q.card)
    (hd : ∑ p ∈ P, p.val = ∑ q ∈ Q, q.val + d) :
    MvPolynomial.IsWeightedHomogeneous lambdaWeight (minor (lamT N) P Q) d := by
  obtain ⟨f, g, hf, hg, iP, iQ⟩ := exists_listings c
  rw [minor_eq (lamT N) f g hf hg iP iQ]
  refine jt_weight f g d ?_
  rw [sum_listing hf iP, sum_listing hg iQ]
  exact hd

theorem dminor_weight (Y : Fin (N + 1) → ℤ) (c : P.card = Q.card)
    (hd : ∑ p ∈ P, p.val = ∑ q ∈ Q, q.val + d) (ne : minor (lamT N) P Q ≠ 0) :
    MvPolynomial.IsWeightedHomogeneous lambdaWeight (dminor Y P Q) d := by
  obtain ⟨f, g, hf, hg, iP, iQ⟩ := exists_listings c
  have hd' : ∑ i, (f i).val = ∑ i, (g i).val + d := by
    rw [sum_listing hf iP, sum_listing hg iQ]
    exact hd
  rw [dminor_eq Y f g hf hg iP iQ]
  set A : Matrix (Fin Q.card) (Fin Q.card) Lambda := Matrix.of fun i k => lamT N (f i) (g k)
    with hA
  have hA0 : A.det ≠ 0 := by
    rwa [minor_eq (lamT N) f g hf hg iP iQ, ← hA] at ne
  have hw : ∀ q : Fin (N + 1), MvPolynomial.IsWeightedHomogeneous lambdaWeight
      ((fun k => lamT N q (g k)) ⬝ᵥ (A.adjugate *ᵥ fun i => lamT N (f i) q)) d := by
    intro q
    -- the bordered determinant
    have border : (fromBlocks A (replicateCol Unit fun i => lamT N (f i) q)
          (replicateRow Unit fun k => lamT N q (g k)) 1).det
        = A.det - (fun k => lamT N q (g k)) ⬝ᵥ (A.adjugate *ᵥ fun i => lamT N (f i) q) := by
      rcases eq_or_ne A.det 0 with z | z
      · exact absurd z hA0
      set κf : Lambda →+* HField := algebraMap Lambda HField
      have κi : Function.Injective κf := IsFractionRing.injective Lambda HField
      have nz : (A.map κf).det ≠ 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact (map_ne_zero_iff κf κi).2 z
      have adj : (A.map κf).adjugate = (A.map κf).det • (A.map κf)⁻¹ := by
        rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ nz, one_smul]
      have := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 nz)
      apply κi
      have lhs : κf (fromBlocks A (replicateCol Unit fun i => lamT N (f i) q)
            (replicateRow Unit fun k => lamT N q (g k)) 1).det
          = (fromBlocks (A.map κf) (replicateCol Unit (κf ∘ fun i => lamT N (f i) q))
              (replicateRow Unit (κf ∘ fun k => lamT N q (g k))) 1).det := by
        rw [RingHom.map_det]
        congr 1
        ext s t : 1
        rcases s with s | s <;> rcases t with t | t
        · rfl
        · rfl
        · rfl
        · simp
      have adjm : (A.adjugate).map κf = (A.map κf).adjugate := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
      have mv : κf ∘ (A.adjugate *ᵥ fun i => lamT N (f i) q)
          = (A.map κf).adjugate *ᵥ (κf ∘ fun i => lamT N (f i) q) := by
        funext i
        rw [Function.comp_apply, RingHom.map_mulVec, adjm]
      rw [lhs, det_fromBlocks₁₁, map_sub, RingHom.map_det, RingHom.mapMatrix_apply,
        RingHom.map_dotProduct, mv, adj, smul_mulVec, dotProduct_smul, smul_eq_mul,
        det_unique (n := Unit), invOf_eq_nonsing_inv, Matrix.mul_assoc, ← replicateCol_mulVec,
        Matrix.sub_apply, one_apply_eq]
      change _ * (1 - (κf ∘ fun k => lamT N q (g k)) ⬝ᵥ ((A.map κf)⁻¹ *ᵥ _)) = _
      ring
    have w1 : MvPolynomial.IsWeightedHomogeneous lambdaWeight A.det d := jt_weight f g d hd'
    have w2 : MvPolynomial.IsWeightedHomogeneous lambdaWeight
        (fromBlocks A (replicateCol Unit fun i => lamT N (f i) q)
          (replicateRow Unit fun k => lamT N q (g k)) 1).det d := by
      have m : fromBlocks A (replicateCol Unit fun i => lamT N (f i) q)
            (replicateRow Unit fun k => lamT N q (g k)) 1
          = Matrix.of fun s t => lamT N (Sum.elim f (fun _ : Unit => q) s)
              (Sum.elim g (fun _ : Unit => q) t) := by
        ext s t : 1
        rcases s with s | s <;> rcases t with t | t
        · rfl
        · rfl
        · rfl
        · exact (lamT_diag q).symm
      rw [m]
      refine jt_weight _ _ d ?_
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, univ_unique, sum_singleton]
      omega
    have := (MvPolynomial.weightedHomogeneousSubmodule ℚ lambdaWeight d).sub_mem w1 w2
    rw [border, sub_sub_cancel] at this
    exact this
  refine (MvPolynomial.weightedHomogeneousSubmodule ℚ lambdaWeight d).neg_mem
    ((MvPolynomial.weightedHomogeneousSubmodule ℚ lambdaWeight d).sum_mem fun q _ => ?_)
  have := (MvPolynomial.isWeightedHomogeneous_C lambdaWeight ((Y q : ℤ) : ℚ)).mul (hw q)
  rwa [zero_add, map_intCast] at this

end Weights

/-- Irreducibles of different weights do not divide each other. -/
theorem not_dvd_of_irreducible_weight {p q : Lambda} {dp dq : ℕ} (ip : Irreducible p)
    (iq : Irreducible q) (hp : MvPolynomial.IsWeightedHomogeneous lambdaWeight p dp)
    (hq : MvPolynomial.IsWeightedHomogeneous lambdaWeight q dq) (ne : dp ≠ dq) : ¬p ∣ q := by
  rintro ⟨r, e⟩
  have ur : IsUnit r := (iq.isUnit_or_isUnit e).resolve_left ip.not_isUnit
  obtain ⟨a, -, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 ur
  refine ne ?_
  have h := (MvPolynomial.isWeightedHomogeneous_C lambdaWeight a).mul hp
  rw [zero_add, mul_comm, ← e] at h
  exact h.inj_right iq.ne_zero hq

/-! ### A block of the word -/

/-- A block of positions on which the two supports form a closed word is a connected pure
diagram. -/
theorem exists_block (lo M : ℕ) (hl : lo + M ≤ N) (M0 : 0 < M) (P Q : Finset (Fin (N + 1)))
    (inside : ∀ p, p ∈ P ∨ p ∈ Q → lo ≤ p.val ∧ p.val ≤ lo + M)
    (loQ : shiftPos lo M hl 0 ∈ Q) (loP : shiftPos lo M hl 0 ∉ P)
    (hiP : shiftPos lo M hl (Fin.last M) ∈ P) (hiQ : shiftPos lo M hl (Fin.last M) ∉ Q)
    (disj : ∀ p, p ∈ P → p ∉ Q) (card : P.card = Q.card)
    (pos : ∀ k < M, (P.filter fun p => p.val ≤ lo + k).card
      < (Q.filter fun p => p.val ≤ lo + k).card) :
    ∃ Z : Diagram, IsConnectedSkew Z ∧ span Z = M ∧ (bX Z M).image (shiftPos lo M hl) = P
      ∧ (bY Z M).image (shiftPos lo M hl) = Q ∧ Disjoint (boundaryY Z) (boundaryX Z) := by
  classical
  set sh := shiftPos (N := N) lo M hl with hsh
  have shm := shiftPos_strictMono (N := N) lo M hl
  have shv : ∀ k : Fin (M + 1), (sh k).val = lo + k.val := fun _ => rfl
  set X : ℕ → ℤ := fun k => if ∃ p ∈ P, p.val = lo + k then 1 else 0 with hX
  set W : ℕ → ℤ := fun k => if ∃ p ∈ Q, p.val = lo + k then 1 else 0 with hW
  have inX : ∀ (k : ℕ) (hk : k ≤ M), X k = if sh ⟨k, Nat.lt_succ_of_le hk⟩ ∈ P then 1 else 0 := by
    intro k hk
    refine if_congr ⟨fun ⟨p, hp, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩ rfl rfl
    rwa [show sh ⟨k, Nat.lt_succ_of_le hk⟩ = p from Fin.ext e.symm]
  have inW : ∀ (k : ℕ) (hk : k ≤ M), W k = if sh ⟨k, Nat.lt_succ_of_le hk⟩ ∈ Q then 1 else 0 := by
    intro k hk
    refine if_congr ⟨fun ⟨p, hp, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩ rfl rfl
    rwa [show sh ⟨k, Nat.lt_succ_of_le hk⟩ = p from Fin.ext e.symm]
  have count : ∀ (s : Finset (Fin (N + 1))), (∀ p ∈ s, lo ≤ p.val) → ∀ k,
      ∑ i ∈ range (k + 1), (if ∃ p ∈ s, p.val = lo + i then (1 : ℤ) else 0)
        = (s.filter fun p => p.val ≤ lo + k).card := by
    intro s low k
    rw [sum_boole]
    congr 1
    refine card_bij (fun i hi => (⟨lo + i, by
        obtain ⟨-, p, -, e⟩ := mem_filter.1 hi
        have := p.isLt
        omega⟩ : Fin (N + 1))) (fun i hi => ?_) (fun a _ b _ e => ?_) fun p hp => ?_
    · obtain ⟨hi, p, hp, e⟩ := mem_filter.1 hi
      rw [mem_filter]
      refine ⟨?_, by
        have := mem_range.1 hi
        change lo + i ≤ lo + k
        omega⟩
      have : p = ⟨lo + i, by have := p.isLt; omega⟩ := Fin.ext e
      rwa [this] at hp
    · have := Fin.mk.inj e
      omega
    · obtain ⟨hp, hk⟩ := mem_filter.1 hp
      have := low p hp
      refine ⟨p.val - lo, mem_filter.2 ⟨mem_range.2 (by omega), p, hp, by omega⟩, Fin.ext ?_⟩
      change lo + (p.val - lo) = p.val
      omega
  have height : ∀ k, wordHeight X W k = ((Q.filter fun p => p.val ≤ lo + k).card : ℤ)
      - (P.filter fun p => p.val ≤ lo + k).card := by
    intro k
    rw [wordHeight, sum_sub_distrib]
    exact congrArg₂ _ (count Q (fun p hp => (inside p (Or.inr hp)).1) k)
      (count P (fun p hp => (inside p (Or.inl hp)).1) k)
  have z0 : (⟨0, Nat.succ_pos M⟩ : Fin (M + 1)) = 0 := rfl
  have zM : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) = Fin.last M := rfl
  have closed : ClosedWord M X W := by
    refine ⟨M0, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun k _ _ => ⟨?_, ?_⟩, fun k hk => ?_, ?_⟩
    · rw [inW 0 (Nat.zero_le _), z0, ite_eq_left loQ]
    · rw [inX 0 (Nat.zero_le _), z0, ite_eq_right loP]
    · rw [inW M le_rfl, zM, ite_eq_right hiQ]
    · rw [inX M le_rfl, zM, ite_eq_left hiP]
    · simp only [hX]
      split_ifs <;> simp
    · simp only [hW]
      split_ifs <;> simp
    · rw [height]
      have := pos k hk
      omega
    · rw [height]
      have all : ∀ s : Finset (Fin (N + 1)), (∀ p ∈ s, p.val ≤ lo + M) →
          s.filter (fun p => p.val ≤ lo + M) = s := fun s h => filter_true_of_mem h
      rw [all Q fun p hp => (inside p (Or.inr hp)).2, all P fun p hp => (inside p (Or.inl hp)).2,
        card, sub_self]
  obtain ⟨Z, hZ, sZ, wZ, -⟩ := exists_connectedSkew_of_closedWord closed
  have mX : ∀ k : Fin (M + 1), k ∈ bX Z M ↔ sh k ∈ P := by
    intro k
    have hk : k.val ≤ M := Nat.lt_succ_iff.1 k.isLt
    rw [mem_bX, mem_boundaryX_iff, sZ, (wZ k.val hk).1, inX k.val hk]
    change k.val ≤ M ∧ (if sh k ∈ P then (1 : ℤ) else 0) = 1 ↔ _
    split_ifs with h <;> simp [hk, h]
  have mW : ∀ k : Fin (M + 1), k ∈ bY Z M ↔ sh k ∈ Q := by
    intro k
    have hk : k.val ≤ M := Nat.lt_succ_iff.1 k.isLt
    rw [mem_bY, mem_boundaryY_iff, sZ, (wZ k.val hk).2, inW k.val hk]
    change k.val ≤ M ∧ (if sh k ∈ Q then (1 : ℤ) else 0) = 1 ↔ _
    split_ifs with h <;> simp [hk, h]
  have img : ∀ (s : Finset (Fin (M + 1))) (t : Finset (Fin (N + 1))),
      (∀ k, k ∈ s ↔ sh k ∈ t) → (∀ p ∈ t, lo ≤ p.val ∧ p.val ≤ lo + M) → s.image sh = t := by
    intro s t h r
    ext p
    rw [mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (h k).1 hk
    · intro hp
      obtain ⟨a, b⟩ := r p hp
      have e : sh ⟨p.val - lo, by omega⟩ = p := Fin.ext
        (by rw [shv]; change lo + (p.val - lo) = _; omega)
      exact ⟨_, (h _).2 (e.symm ▸ hp), e⟩
  refine ⟨Z, hZ, sZ, img _ _ mX fun p hp => inside p (Or.inl hp),
    img _ _ mW fun p hp => inside p (Or.inr hp), ?_⟩
  refine disjoint_left.2 fun k hY hXk => ?_
  have hk : k ≤ M := sZ ▸ (mem_boundaryY_iff.1 hY).1
  have a : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (M + 1)) ∈ bY Z M := mem_bY.2 hY
  have b : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (M + 1)) ∈ bX Z M := mem_bX.2 hXk
  exact disj _ ((mX _).1 b) ((mW _).1 a)

/-- The positions of a block at which `Y` takes the value `c`. -/
def inBlock (Y : Fin (N + 1) → ℤ) (c : ℤ) (lo M : ℕ) : Finset (Fin (N + 1)) :=
  univ.filter fun q => Y q = c ∧ lo ≤ q.val ∧ q.val ≤ lo + M

/-- **A block whose first order part is a multiple of its determinant** has the same determinant
with either sign set installed. -/
theorem block_transfer (lo M : ℕ) (hl : lo + M ≤ N) (M0 : 0 < M) (P Q : Finset (Fin (N + 1)))
    (Z : Diagram) (hZ : IsConnectedSkew Z) (sZ : span Z = M)
    (iX : (bX Z M).image (shiftPos lo M hl) = P) (iY : (bY Z M).image (shiftPos lo M hl) = Q)
    (pure : Disjoint (boundaryY Z) (boundaryX Z)) (Y : Fin (N + 1) → ℤ)
    (signed : ∀ q, Y q = 0 ∨ Y q = 1 ∨ Y q = -1) (off : ∀ p, p ∈ P ∨ p ∈ Q → Y p = 0) {r : ℚ}
    (der : dminor Y P Q = MvPolynomial.C r * minor (lamT N) P Q) :
    minor (lamT N) (P ∪ inBlock Y 1 lo M) (Q ∪ inBlock Y 1 lo M)
      = minor (lamT N) (P ∪ inBlock Y (-1) lo M) (Q ∪ inBlock Y (-1) lo M)
      ∧ minor (lamT N) (P ∪ inBlock Y 1 lo M) (Q ∪ inBlock Y 1 lo M) ≠ 0 := by
  classical
  set sh := shiftPos (N := N) lo M hl with hsh
  have shm := shiftPos_strictMono (N := N) lo M hl
  set YZ : Fin (M + 1) → ℤ := Y ∘ sh with hYZ
  set SZ : Finset (Fin (M + 1)) := univ.filter fun k => k.val ∉ boundaryY Z ∧ k.val ∉ boundaryX Z
    with hSZ
  have hSm : ∀ k, k ∈ SZ ↔ k.val ∉ boundaryY Z ∧ k.val ∉ boundaryX Z := fun k => by
    rw [hSZ, mem_filter]
    simp
  have supp : ∀ k, YZ k ≠ 0 → k ∈ SZ := by
    intro k hk
    refine (hSm k).2 ⟨fun c => hk (off _ (Or.inr ?_)), fun c => hk (off _ (Or.inl ?_))⟩
    · rw [← iY]
      exact mem_image_of_mem _ (mem_bY.2 c)
    · rw [← iX]
      exact mem_image_of_mem _ (mem_bX.2 c)
  have cZ : (bX Z M).card = (bY Z M).card := by
    obtain ⟨n, f, g, hf, hg, a, b, -⟩ := exists_seat_listing hZ sZ
    rw [← a, ← b, card_image_of_injective _ hf.injective, card_image_of_injective _ hg.injective]
  have m0 : minor (lamT N) P Q = minor (lamT M) (bX Z M) (bY Z M) := by
    rw [← iX, ← iY]
    exact minor_shift lo M hl (lamT N) (lamT M) (lamT_shiftPos lo M hl) _ _ cZ
  have d0 : dminor Y P Q = dminor YZ (bX Z M) (bY Z M) := by
    rw [dminor, dminor, ← iX, ← iY,
      minor_shift lo M hl (heatDual N Y) (heatDual M YZ) (heatDual_shiftPos lo M hl Y) _ _ cZ]
  have first := firstInsertion_of_dminor hZ sZ M0 hSm YZ supp (r := r)
    (by rw [← d0, ← m0]; exact der)
  obtain ⟨-, -, eq, -⟩ := sign_opposite_installed hZ sZ M0 pure hSm YZ (fun k _ => signed _) first
  have side : ∀ c : ℤ, c ≠ 0 → cellSchur (installed Z (level SZ YZ c))
      = minor (lamT N) (P ∪ inBlock Y c lo M) (Q ∪ inBlock Y c lo M) := by
    intro c c0
    have nl := neutral_level sZ hSm YZ c
    have hI := isConnectedSkew_installed hZ nl
    have sI : span (installed Z (level SZ YZ c)) = M := (span_installed hZ nl).trans sZ
    have lev : ∀ k : Fin (M + 1), k.val ∈ level SZ YZ c ↔ YZ k = c := by
      intro k
      rw [mem_level]
      constructor
      · rintro ⟨a, -, e1, e2⟩
        rwa [← Fin.ext e2]
      · intro e
        exact ⟨k, supp k (e ▸ c0), e, rfl⟩
    have img : (univ.filter fun k : Fin (M + 1) => YZ k = c).image sh = inBlock Y c lo M := by
      ext q
      rw [inBlock, mem_filter, mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have := k.isLt
        refine ⟨mem_univ _, (mem_filter.1 hk).2, ?_, ?_⟩ <;>
          simp only [hsh, shiftPos] <;> omega
      · rintro ⟨-, e, a, b⟩
        have eq : sh ⟨q.val - lo, by omega⟩ = q := Fin.ext (by
          change lo + (q.val - lo) = q.val
          omega)
        refine ⟨_, mem_filter.2 ⟨mem_univ _, ?_⟩, eq⟩
        rw [hYZ, Function.comp_apply, eq, e]
    have bXI : bX (installed Z (level SZ YZ c)) M
        = bX Z M ∪ univ.filter fun k => YZ k = c := by
      ext k
      rw [mem_union, mem_bX, mem_bX, mem_boundaryX_installed hZ nl, lev, mem_filter]
      simp
    have bYI : bY (installed Z (level SZ YZ c)) M
        = bY Z M ∪ univ.filter fun k => YZ k = c := by
      ext k
      rw [mem_union, mem_bY, mem_bY, mem_boundaryY_installed hZ nl, lev, mem_filter]
      simp
    have cI : (bX (installed Z (level SZ YZ c)) M).card
        = (bY (installed Z (level SZ YZ c)) M).card := by
      obtain ⟨n, f, g, hf, hg, a, b, -⟩ := exists_seat_listing hI sI
      rw [← a, ← b, card_image_of_injective _ hf.injective, card_image_of_injective _ hg.injective]
    rw [← minor_eq_cellSchur hI sI, ← minor_shift lo M hl (lamT N) (lamT M)
      (lamT_shiftPos lo M hl) _ _ cI, bXI, bYI, image_union, image_union, iX, iY, img]
  rw [← side 1 one_ne_zero, ← side (-1) (by norm_num)]
  refine ⟨eq, ?_⟩
  obtain ⟨T⟩ := nonempty_seats (isConnectedSkew_installed hZ (neutral_level sZ hSm YZ 1))
  exact T.cellSchur_ne_zero

/-! ### The product identity at a vacancy -/

theorem product_identity {R : Type*} [CommRing R] (M : Fin (N + 1) → Fin (N + 1) → R)
    (low : ∀ i k, i < k → M i k = 0) {X Y : Finset (Fin (N + 1))} {n : ℕ}
    (f g : Fin (n + 1) → Fin (N + 1)) (hf : StrictMono f) (hg : StrictMono g)
    (iX : univ.image f = X) (iY : univ.image g = Y) (top : f (Fin.last n) = Fin.last N)
    (bot : g 0 = 0) (j : Fin (N + 1)) (jX : j ∉ X) (jY : j ∉ Y) (d c : ℕ) (dj : d < j.val)
    (jc : j.val ≤ c) (cN : c < N)
    (hc : (Y.filter fun p => p.val ≤ c).card = (X.filter fun p => p.val ≤ c).card + 1)
    (hd : (Y.filter fun p => p.val ≤ d).card = (X.filter fun p => p.val ≤ d).card + 1) :
    rowSub M f g (Fin.last N) j * colSub M f g 0 j
        * minor M (X.filter fun p => d < p.val ∧ p.val ≤ c)
          (Y.filter fun p => d < p.val ∧ p.val ≤ c)
      = (-1) ^ (((X.erase (Fin.last N)).filter fun p => j < p).card
            + ((Y.erase 0).filter fun p => p < j).card)
        * minor M (insert j (X.filter fun p => p.val ≤ c)) (Y.filter fun p => p.val ≤ c)
        * minor M (X.filter fun p => d < p.val) (insert j (Y.filter fun p => d < p.val))
        * minor M (X.erase (Fin.last N)) (Y.erase 0) := by
  set X' := X.erase (Fin.last N) with hX'
  set Y' := Y.erase 0 with hY'
  have NX : Fin.last N ∈ X := by
    rw [← iX, ← top]
    exact mem_image_of_mem _ (mem_univ _)
  have zY : (0 : Fin (N + 1)) ∈ Y := by
    rw [← iY, ← bot]
    exact mem_image_of_mem _ (mem_univ _)
  have cXY : X.card = Y.card := by
    rw [← iX, ← iY, card_image_of_injective _ hf.injective, card_image_of_injective _ hg.injective]
  have c' : X'.card = Y'.card := by
    rw [hX', hY', card_erase_of_mem NX, card_erase_of_mem zY, cXY]
  have le' : ∀ m < N, X'.filter (fun p => p.val ≤ m) = X.filter fun p => p.val ≤ m := by
    intro m hm
    rw [hX', filter_erase, erase_eq_of_notMem]
    rw [mem_filter, Fin.val_last]
    omega
  have gt' : ∀ m, Y'.filter (fun p => m < p.val) = Y.filter fun p => m < p.val := by
    intro m
    rw [hY', filter_erase, erase_eq_of_notMem]
    rw [mem_filter, Fin.val_zero]
    omega
  have Yle : ∀ m, (Y'.filter fun p => p.val ≤ m).card + 1
      = (Y.filter fun p => p.val ≤ m).card := by
    intro m
    rw [hY', filter_erase, card_erase_add_one]
    exact mem_filter.2 ⟨zY, by simp⟩
  have split : ∀ (s : Finset (Fin (N + 1))) (m : ℕ),
      (s.filter fun p => p.val ≤ m) ∪ (s.filter fun p => m < p.val) = s := by
    intro s m
    ext p
    simp only [mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (le_or_gt p.val m).imp (fun a => ⟨h, a⟩) fun a => ⟨h, a⟩⟩
  have scard : ∀ (s : Finset (Fin (N + 1))) (m : ℕ),
      (s.filter fun p => p.val ≤ m).card + (s.filter fun p => m < p.val).card = s.card := by
    intro s m
    rw [← card_filter_add_card_filter_not (s := s) fun p => p.val ≤ m]
    simp only [not_le]
  have dc : d < c := by omega
  have dN : d < N := by omega
  -- cardinalities
  have a1 : (X'.filter fun p => p.val ≤ c).card = (Y'.filter fun p => p.val ≤ c).card := by
    have := Yle c
    rw [le' c cN]
    omega
  have a2 : (X'.filter fun p => p.val ≤ d).card = (Y'.filter fun p => p.val ≤ d).card := by
    have := Yle d
    rw [le' d dN]
    omega
  have b1 : (X'.filter fun p => c < p.val).card = (Y.filter fun p => c < p.val).card := by
    have h1 := scard X' c
    have h2 := scard Y' c
    rw [gt'] at h2
    omega
  have b2 : (X'.filter fun p => d < p.val).card = (Y.filter fun p => d < p.val).card := by
    have h1 := scard X' d
    have h2 := scard Y' d
    rw [gt'] at h2
    omega
  have jX' : j ∉ X.filter fun p => p.val ≤ c := fun h => jX (mem_filter.1 h).1
  have jY' : j ∉ Y.filter fun p => d < p.val := fun h => jY (mem_filter.1 h).1
  -- the row determinant
  have row : minor M (insert j X') Y
      = minor M (insert j (X.filter fun p => p.val ≤ c)) (Y.filter fun p => p.val ≤ c)
        * minor M (X'.filter fun p => c < p.val) (Y.filter fun p => c < p.val) := by
    have e1 : insert j X' = insert j (X.filter fun p => p.val ≤ c)
        ∪ X'.filter fun p => c < p.val := by
      rw [insert_union, ← le' c cN, split]
    conv_lhs => rw [e1, ← split Y c]
    refine minor_cut M low c _ _ _ _ (fun p hp => ?_) (fun p hp => (mem_filter.1 hp).2)
      (fun p hp => (mem_filter.1 hp).2) (fun p hp => (mem_filter.1 hp).2) ?_ b1
    · rcases mem_insert.1 hp with rfl | hp
      exacts [jc, (mem_filter.1 hp).2]
    · rw [card_insert_of_notMem jX']
      omega
  -- the column determinant
  have col : minor M X (insert j Y')
      = minor M (X'.filter fun p => p.val ≤ d) (Y'.filter fun p => p.val ≤ d)
        * minor M (X.filter fun p => d < p.val) (insert j (Y.filter fun p => d < p.val)) := by
    have e1 : insert j Y' = (Y'.filter fun p => p.val ≤ d)
        ∪ insert j (Y.filter fun p => d < p.val) := by
      rw [union_insert, ← gt' d, split]
    conv_lhs => rw [e1, ← split X d, ← le' d dN]
    refine minor_cut M low d _ _ _ _ (fun p hp => (mem_filter.1 hp).2)
      (fun p hp => (mem_filter.1 hp).2) (fun p hp => (mem_filter.1 hp).2) (fun p hp => ?_) a2 ?_
    · rcases mem_insert.1 hp with rfl | hp
      exacts [dj, (mem_filter.1 hp).2]
    · rw [card_insert_of_notMem jY']
      have h1 := scard X d
      have h2 := scard Y d
      omega
  -- the proper determinant
  have prop : minor M X' Y'
      = minor M (X'.filter fun p => p.val ≤ d) (Y'.filter fun p => p.val ≤ d)
        * (minor M (X.filter fun p => d < p.val ∧ p.val ≤ c)
            (Y.filter fun p => d < p.val ∧ p.val ≤ c)
          * minor M (X'.filter fun p => c < p.val) (Y.filter fun p => c < p.val)) := by
    have hi : minor M (X'.filter fun p => d < p.val) (Y.filter fun p => d < p.val)
        = minor M (X.filter fun p => d < p.val ∧ p.val ≤ c)
            (Y.filter fun p => d < p.val ∧ p.val ≤ c)
          * minor M (X'.filter fun p => c < p.val) (Y.filter fun p => c < p.val) := by
      have eX : X'.filter (fun p => d < p.val)
          = (X.filter fun p => d < p.val ∧ p.val ≤ c) ∪ X'.filter fun p => c < p.val := by
        ext p
        simp only [hX', mem_union, mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases le_or_gt p.val c with h | h
          exacts [Or.inl ⟨h2, h3, h⟩, Or.inr ⟨⟨h1, h2⟩, h⟩]
        · rintro (⟨h2, h3, h⟩ | ⟨h1, h⟩)
          · refine ⟨⟨fun e => ?_, h2⟩, h3⟩
            rw [e, Fin.val_last] at h
            omega
          · exact ⟨h1, by omega⟩
      have eY : Y.filter (fun p => d < p.val)
          = (Y.filter fun p => d < p.val ∧ p.val ≤ c) ∪ Y.filter fun p => c < p.val := by
        ext p
        simp only [mem_union, mem_filter]
        constructor
        · rintro ⟨h2, h3⟩
          rcases le_or_gt p.val c with h | h
          exacts [Or.inl ⟨h2, h3, h⟩, Or.inr ⟨h2, h⟩]
        · rintro (⟨h2, h3, -⟩ | ⟨h2, h⟩)
          exacts [⟨h2, h3⟩, ⟨h2, by omega⟩]
      have mid : (X.filter fun p => d < p.val ∧ p.val ≤ c).card
          = (Y.filter fun p => d < p.val ∧ p.val ≤ c).card := by
        have h1 := congrArg Finset.card eX
        have h2 := congrArg Finset.card eY
        rw [card_union_of_disjoint (disjoint_left.2 fun p a b => by
          have := (mem_filter.1 a).2.2
          have := (mem_filter.1 b).2
          omega)] at h1 h2
        omega
      conv_lhs => rw [eX, eY]
      exact minor_cut M low c _ _ _ _ (fun p hp => (mem_filter.1 hp).2.2)
        (fun p hp => (mem_filter.1 hp).2) (fun p hp => (mem_filter.1 hp).2.2)
        (fun p hp => (mem_filter.1 hp).2) mid b1
    have whole : minor M X' Y'
        = minor M (X'.filter fun p => p.val ≤ d) (Y'.filter fun p => p.val ≤ d)
          * minor M (X'.filter fun p => d < p.val) (Y.filter fun p => d < p.val) := by
      conv_lhs => rw [← split X' d, ← split Y' d, gt']
      exact minor_cut M low d _ _ _ _ (fun p hp => (mem_filter.1 hp).2)
        (fun p hp => (mem_filter.1 hp).2) (fun p hp => (mem_filter.1 hp).2)
        (fun p hp => (mem_filter.1 hp).2) a2 b2
    rw [whole, hi]
  rw [rowSub_eq M f g hf hg iX iY (Fin.last N) j top jX,
    colSub_eq M f g hf hg iX iY 0 j bot jY, ← hX', ← hY', row, col, prop, pow_add]
  ring

/-! ### The first order part of the outputs -/

/-- The first order part of the row-replaced determinant. -/
theorem snd_rowSub {n : ℕ} (Y : Fin (N + 1) → ℤ) (f g : Fin (n + 1) → Fin (N + 1))
    (hf : StrictMono f) (hg : StrictMono g) {X W : Finset (Fin (N + 1))} (iX : univ.image f = X)
    (iW : univ.image g = W) (top : f (Fin.last n) = Fin.last N) (der : dminor Y X W = 0)
    (s : Fin (N + 1)) :
    (Matrix.of fun i k => lamT N (f i) (g k)).det
        * (rowSub (heatDual N Y) f g (Fin.last N) s).snd
      = -∑ q, (Y q : Lambda)
          * ((Matrix.of fun i k => lamT N (f i) (g k)).det * lamT N s q
              - (fun k => lamT N s (g k)) ⬝ᵥ
                ((Matrix.of fun i k => lamT N (f i) (g k)).adjugate *ᵥ fun i => lamT N (f i) q))
          * ((fun k => lamT N q (g k)) ⬝ᵥ
              ((Matrix.of fun i k => lamT N (f i) (g k)).adjugate
                *ᵥ Pi.single (Fin.last n) 1)) := by
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i k => lamT N (f i) (g k) with hA
  set Ae : Matrix (Fin (n + 1)) (Fin (n + 1)) (TrivSqZeroExt Lambda Lambda) :=
    Matrix.of fun i k => heatDual N Y (f i) (g k) with hAe
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i k => heatShift N Y (f i) (g k) with hB
  set e : Fin (n + 1) → TrivSqZeroExt Lambda Lambda := Pi.single (Fin.last n) 1 with he
  set Pe := Ae.adjugate *ᵥ e with hPe
  set P := A.adjugate *ᵥ (Pi.single (Fin.last n) 1 : Fin (n + 1) → Lambda) with hP
  set P' : Fin (n + 1) → Lambda := fun k => (Pe k).snd with hP'
  set re : Fin (n + 1) → TrivSqZeroExt Lambda Lambda := fun k => heatDual N Y s (g k) with hre
  set fh := (TrivSqZeroExt.fstHom Lambda Lambda Lambda).toRingHom with hfh
  have fsth : ∀ a : TrivSqZeroExt Lambda Lambda, fh a = a.fst := fun _ => rfl
  have fstlam : ∀ i k, fh (heatDual N Y i k) = lamT N i k := fun i k => by
    rw [fsth, heatDual, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      add_zero]
  have Am : Ae.map fh = A := by
    ext i k : 1
    exact fstlam _ _
  have fP : ∀ k, (Pe k).fst = P k := by
    intro k
    have m : fh ∘ e = Pi.single (Fin.last n) 1 := by
      funext i
      simp only [Function.comp_apply, he, Pi.single_apply]
      split_ifs <;> simp
    have adjm : Ae.adjugate.map fh = A.adjugate := by
      rw [← Am, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
    rw [← fsth, hPe, RingHom.map_mulVec, adjm, m]
  have mulsnd : ∀ a b : TrivSqZeroExt Lambda Lambda,
      (a * b).snd = a.fst * b.snd + a.snd * b.fst := by
    intro a b
    rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, mul_comm a.snd]
  have dsnd : ∀ u v : Fin (n + 1) → TrivSqZeroExt Lambda Lambda,
      (u ⬝ᵥ v).snd = (fun k => (u k).fst) ⬝ᵥ (fun k => (v k).snd)
        + (fun k => (u k).snd) ⬝ᵥ fun k => (v k).fst := by
    intro u v
    simp only [dotProduct, TrivSqZeroExt.snd_sum, mulsnd, sum_add_distrib]
  have dete : Ae.det.snd = 0 := by
    have : Ae.det = minor (heatDual N Y) X W := (minor_eq (heatDual N Y) f g hf hg iX iW).symm
    rw [this]
    exact der
  have sys : A *ᵥ P' + B *ᵥ P = 0 := by
    have h : Ae *ᵥ Pe = Ae.det • e := by
      rw [hPe, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    funext i
    have hi := congrArg TrivSqZeroExt.snd (congrFun h i)
    have l : (Ae *ᵥ Pe) i = (fun k => Ae i k) ⬝ᵥ Pe := rfl
    have r : (Ae.det • e) i = Ae.det * e i := rfl
    have es : (e i).snd = 0 ∧ (e i).snd = 0 := by
      simp only [he, Pi.single_apply]
      split_ifs <;> simp
    rw [l, r, dsnd, mulsnd, es.1, dete, mul_zero, zero_mul, add_zero] at hi
    have a1 : (fun k => (Ae i k).fst) = fun k => A i k := funext fun k => fstlam _ _
    have a2 : (fun k => (Ae i k).snd) = fun k => B i k := by
      funext k
      simp only [hAe, hB, of_apply, heatDual, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add]
    rw [a1, a2, show (fun k => (Pe k).fst) = P from funext fP] at hi
    exact hi
  have val : rowSub (heatDual N Y) f g (Fin.last N) s = re ⬝ᵥ Pe := by
    have e1 : rowSub (heatDual N Y) f g (Fin.last N) s
        = (Ae.updateRow (Fin.last n) re).det := by
      unfold rowSub
      congr 1
      ext i k : 1
      rw [of_apply, updateRow_apply]
      split_ifs with h
      · rw [h, top, Function.update_self]
      · rw [Function.update_of_ne fun c => h (hf.injective (c.trans top.symm))]
        rfl
    rw [e1, hPe, he, dotProduct_mulVec, dotProduct_single, mul_one, ← cramer_transpose_apply,
      cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
  have P'val : A.det • P' = -(A.adjugate *ᵥ (B *ᵥ P)) := by
    have := congrArg (A.adjugate *ᵥ ·) (eq_neg_of_add_eq_zero_left sys)
    simpa only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_neg] using this
  have BP : B *ᵥ P = -∑ q, ((Y q : Lambda) * ((fun k => lamT N q (g k)) ⬝ᵥ P))
      • fun i => lamT N (f i) q := by
    have Be : B = -∑ q, (Y q : Lambda)
        • vecMulVec (fun i => lamT N (f i) q) (fun k => lamT N q (g k)) := by
      ext i k : 1
      simp only [hB, of_apply, heatShift, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
        vecMulVec_apply, smul_eq_mul]
    rw [Be, neg_mulVec, sum_mulVec]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  have rsnd : (fun k => (re k).snd)
      = -∑ q, ((Y q : Lambda) * lamT N s q) • fun k => lamT N q (g k) := by
    funext k
    simp only [hre, heatDual, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, heatShift, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  have rfst : (fun k => (re k).fst) = fun k => lamT N s (g k) := funext fun k => fstlam _ _
  rw [val, dsnd, rfst, rsnd, show (fun k => (Pe k).fst) = P from funext fP, ← hP', mul_add]
  have t1 : A.det * ((fun k => lamT N s (g k)) ⬝ᵥ P')
      = (fun k => lamT N s (g k)) ⬝ᵥ (A.det • P') := by
    rw [dotProduct_smul, smul_eq_mul]
  rw [t1, P'val, BP, mulVec_neg, neg_neg, mulVec_sum, dotProduct_sum, neg_dotProduct,
    sum_dotProduct, mul_neg, mul_sum, ← sub_eq_add_neg, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

end SkewExistenceAyb
