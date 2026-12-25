/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Sorted minors of a lower triangular square

Minors of a matrix on `[0, N]` with vanishing entries above the diagonal, listed increasingly:
factorization at a cut, the determinants with one row or column replaced, and the reflection of a
persymmetric matrix.  Also the first order part of a determinant over the dual numbers.  These are
used in the proof of `lem:complementary-sites`.
-/

namespace SkewExistenceAyb

open Finset Matrix

variable {N : ℕ} {R R' : Type*} [CommRing R] [CommRing R']

/-- The minor on the rows `P` and columns `Q`, both listed increasingly (zero when the two sets
have different sizes). -/
def minor (M : Fin (N + 1) → Fin (N + 1) → R) (P Q : Finset (Fin (N + 1))) : R :=
  if h : P.card = Q.card then
    (Matrix.of fun i k : Fin Q.card => M (P.orderEmbOfFin h i) (Q.orderEmbOfFin rfl k)).det
  else 0

/-- Any increasing listing computes the minor. -/
theorem minor_eq (M : Fin (N + 1) → Fin (N + 1) → R) {P Q : Finset (Fin (N + 1))} {n : ℕ}
    (f g : Fin n → Fin (N + 1)) (hf : StrictMono f) (hg : StrictMono g)
    (iP : univ.image f = P) (iQ : univ.image g = Q) :
    minor M P Q = (Matrix.of fun i k => M (f i) (g k)).det := by
  have cP : P.card = n := by
    rw [← iP, card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
  have cQ : Q.card = n := by
    rw [← iQ, card_image_of_injective _ hg.injective, card_univ, Fintype.card_fin]
  subst cQ
  rw [minor, dite_eq_left cP]
  have ef : f = P.orderEmbOfFin cP :=
    orderEmbOfFin_unique cP (fun x => iP ▸ mem_image_of_mem _ (mem_univ _)) hf
  have eg : g = Q.orderEmbOfFin rfl :=
    orderEmbOfFin_unique rfl (fun x => iQ ▸ mem_image_of_mem _ (mem_univ _)) hg
  rw [← ef, ← eg]

theorem minor_map (φ : R →+* R') (M : Fin (N + 1) → Fin (N + 1) → R)
    (P Q : Finset (Fin (N + 1))) : φ (minor M P Q) = minor (fun i k => φ (M i k)) P Q := by
  unfold minor
  split_ifs
  · rw [RingHom.map_det]
    rfl
  · exact map_zero _

/-- **Factorization at a cut.** -/
theorem minor_cut (M : Fin (N + 1) → Fin (N + 1) → R) (low : ∀ i k, i < k → M i k = 0) (c : ℕ)
    (P1 P2 Q1 Q2 : Finset (Fin (N + 1))) (p1 : ∀ p ∈ P1, p.val ≤ c) (p2 : ∀ p ∈ P2, c < p.val)
    (q1 : ∀ q ∈ Q1, q.val ≤ c) (q2 : ∀ q ∈ Q2, c < q.val) (h1 : P1.card = Q1.card)
    (h2 : P2.card = Q2.card) :
    minor M (P1 ∪ P2) (Q1 ∪ Q2) = minor M P1 Q1 * minor M P2 Q2 := by
  set a := Q1.card with ha
  set b := Q2.card with hb
  set f1 := P1.orderEmbOfFin h1
  set f2 := P2.orderEmbOfFin h2
  set g1 := Q1.orderEmbOfFin ha.symm
  set g2 := Q2.orderEmbOfFin hb.symm
  have join : ∀ (s1 s2 : Finset (Fin (N + 1))) (m1 m2 : ℕ) (u : Fin m1 ↪o Fin (N + 1))
      (v : Fin m2 ↪o Fin (N + 1)), univ.image u = s1 → univ.image v = s2 →
      (∀ p ∈ s1, p.val ≤ c) → (∀ p ∈ s2, c < p.val) →
      StrictMono (Sum.elim u v ∘ finSumFinEquiv.symm)
        ∧ univ.image (Sum.elim u v ∘ finSumFinEquiv.symm) = s1 ∪ s2 := by
    intro s1 s2 m1 m2 u v iu iv l1 l2
    refine ⟨fun x y hxy => ?_, ?_⟩
    · have lu : ∀ i, (u i).val ≤ c := fun i => l1 _ (iu ▸ mem_image_of_mem _ (mem_univ _))
      have lv : ∀ i, c < (v i).val := fun i => l2 _ (iv ▸ mem_image_of_mem _ (mem_univ _))
      obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
      obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases x with x | x <;> rcases y with y | y <;>
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Sum.elim_inl,
          Sum.elim_inr, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hxy ⊢
      · exact u.strictMono hxy
      · have := lu x
        have := lv y
        omega
      · have := y.isLt
        omega
      · exact v.strictMono (show x.val < y.val by omega)
    · rw [← iu, ← iv]
      ext z
      simp only [mem_image, mem_univ, true_and, mem_union, Function.comp_apply]
      constructor
      · rintro ⟨x, rfl⟩
        rcases finSumFinEquiv.symm x with i | i
        exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩]
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        exacts [⟨finSumFinEquiv (Sum.inl i), by rw [Equiv.symm_apply_apply]; rfl⟩,
          ⟨finSumFinEquiv (Sum.inr i), by rw [Equiv.symm_apply_apply]; rfl⟩]
  have im : ∀ (s : Finset (Fin (N + 1))) (m : ℕ) (h : s.card = m),
      univ.image (s.orderEmbOfFin h) = s := fun s m h => image_orderEmbOfFin_univ s h
  obtain ⟨mf, jf⟩ := join P1 P2 a b f1 f2 (im _ _ _) (im _ _ _) p1 p2
  obtain ⟨mg, jg⟩ := join Q1 Q2 a b g1 g2 (im _ _ _) (im _ _ _) q1 q2
  rw [minor_eq M _ _ mf mg jf jg, minor_eq M f1 g1 f1.strictMono g1.strictMono (im _ _ _)
    (im _ _ _), minor_eq M f2 g2 f2.strictMono g2.strictMono (im _ _ _) (im _ _ _),
    ← det_submatrix_equiv_self finSumFinEquiv,
    show (Matrix.of fun i k => M ((Sum.elim f1 f2 ∘ finSumFinEquiv.symm) i)
        ((Sum.elim g1 g2 ∘ finSumFinEquiv.symm) k)).submatrix finSumFinEquiv finSumFinEquiv
      = fromBlocks (Matrix.of fun i k => M (f1 i) (g1 k)) 0
        (Matrix.of fun i k => M (f2 i) (g1 k)) (Matrix.of fun i k => M (f2 i) (g2 k)) by
      ext x y : 1
      simp only [submatrix_apply, of_apply, Function.comp_apply, Equiv.symm_apply_apply]
      rcases x with x | x <;> rcases y with y | y
      · rfl
      · refine low _ _ (Fin.lt_def.2 ?_)
        have := p1 _ (orderEmbOfFin_mem P1 h1 x)
        have := q2 _ (orderEmbOfFin_mem Q2 hb.symm y)
        change (P1.orderEmbOfFin h1 x).val < (Q2.orderEmbOfFin hb.symm y).val
        omega
      · rfl
      · rfl,
    det_fromBlocks_zero₁₂]

/-! ### One replaced row or column -/

/-- The minor with the row `top` replaced by the row `j`. -/
def rowSub (M : Fin (N + 1) → Fin (N + 1) → R) {n : ℕ} (f g : Fin n → Fin (N + 1))
    (top j : Fin (N + 1)) : R :=
  (Matrix.of fun i k => M (Function.update id top j (f i)) (g k)).det

/-- The minor with the column `bot` replaced by the column `j`. -/
def colSub (M : Fin (N + 1) → Fin (N + 1) → R) {n : ℕ} (f g : Fin n → Fin (N + 1))
    (bot j : Fin (N + 1)) : R :=
  (Matrix.of fun i k => M (f i) (Function.update id bot j (g k))).det

/-- The position of an inserted element in the increasing listing. -/
theorem exists_insertNth_listing {n : ℕ} (h : Fin n → Fin (N + 1)) (hh : StrictMono h)
    (j : Fin (N + 1)) (hj : j ∉ univ.image h) :
    ∃ p : Fin (n + 1), p.val = ((univ.image h).filter (· < j)).card
      ∧ StrictMono (Fin.insertNth (α := fun _ => Fin (N + 1)) p j h)
      ∧ univ.image (Fin.insertNth (α := fun _ => Fin (N + 1)) p j h)
        = insert j (univ.image h) := by
  have card : (insert j (univ.image h)).card = n + 1 := by
    rw [card_insert_of_notMem hj, card_image_of_injective _ hh.injective, card_univ,
      Fintype.card_fin]
  set g := (insert j (univ.image h)).orderEmbOfFin card with hg
  obtain ⟨p, hp⟩ : ∃ p, g p = j := by
    have : j ∈ Set.range g := by
      rw [hg, range_orderEmbOfFin]
      exact mem_insert_self _ _
    exact this
  have rest : g ∘ p.succAbove = h := by
    have m : ∀ x, g (p.succAbove x) ∈ univ.image h := fun x => by
      have := orderEmbOfFin_mem _ card (p.succAbove x)
      rw [← hg] at this
      refine (mem_insert.1 this).resolve_left fun e => ?_
      exact Fin.succAbove_ne p x (g.injective (e.trans hp.symm))
    have mono : StrictMono (g ∘ p.succAbove) := g.strictMono.comp (Fin.strictMono_succAbove p)
    have c : (univ.image h).card = n := by
      rw [card_image_of_injective _ hh.injective, card_univ, Fintype.card_fin]
    have e1 := orderEmbOfFin_unique c m mono
    have e2 := orderEmbOfFin_unique c (fun x => mem_image_of_mem _ (mem_univ x)) hh
    exact e1.trans e2.symm
  have eq : Fin.insertNth (α := fun _ => Fin (N + 1)) p j h = g := by
    rw [eq_comm, Fin.eq_insertNth_iff]
    exact ⟨hp, rest⟩
  refine ⟨p, ?_, eq ▸ g.strictMono, by rw [eq, hg, image_orderEmbOfFin_univ]⟩
  have : (univ.image h).filter (· < j) = (Iio p).image g := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, lt⟩
      refine ⟨p.succAbove i, mem_Iio.2 (g.lt_iff_lt.1 ?_), congrFun rest i⟩
      rw [hp, show g (p.succAbove i) = h i from congrFun rest i]
      exact lt
    · rintro ⟨i, hi, rfl⟩
      rw [mem_Iio] at hi
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi.ne
      exact ⟨⟨k, (congrFun rest k).symm⟩, hp ▸ g.lt_iff_lt.2 hi⟩
  rw [this, card_image_of_injective _ g.injective, Fin.card_Iio]

/-- Replacing the last row: the minor on the rows with `j` inserted, up to the parity of the
number of other rows above `j`. -/
theorem rowSub_eq (M : Fin (N + 1) → Fin (N + 1) → R) {P Q : Finset (Fin (N + 1))} {n : ℕ}
    (f g : Fin (n + 1) → Fin (N + 1)) (hf : StrictMono f) (hg : StrictMono g)
    (iP : univ.image f = P) (iQ : univ.image g = Q) (top j : Fin (N + 1))
    (htop : f (Fin.last n) = top) (hj : j ∉ P) :
    rowSub M f g top j
      = (-1) ^ ((P.erase top).filter fun p => j < p).card
        * minor M (insert j (P.erase top)) Q := by
  set h := f ∘ Fin.castSucc with hh
  have hm : StrictMono h := hf.comp Fin.strictMono_castSucc
  have ne : ∀ i, h i ≠ top := fun i e =>
    (Fin.castSucc_lt_last i).ne (hf.injective (e.trans htop.symm))
  have ih : univ.image h = P.erase top := by
    ext x
    rw [mem_erase, ← iP]
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨ne i, _, rfl⟩
    · rintro ⟨x0, i, rfl⟩
      have : i ≠ Fin.last n := fun e => x0 (e ▸ htop)
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 this
      exact ⟨k, rfl⟩
  obtain ⟨p, pv, mono, img⟩ := exists_insertNth_listing h hm j (by
    rw [ih]
    exact fun c => hj (mem_of_mem_erase c))
  rw [ih] at pv img
  set π : Equiv.Perm (Fin (n + 1)) := p.cycleRange.trans (Fin.last n).cycleRange.symm with hπ
  have πp : π p = Fin.last n := by
    rw [hπ, Equiv.trans_apply, Fin.cycleRange_self, Equiv.symm_apply_eq, Fin.cycleRange_self]
  have πs : ∀ i, π (p.succAbove i) = i.castSucc := by
    intro i
    rw [hπ, Equiv.trans_apply, Fin.cycleRange_succAbove, Equiv.symm_apply_eq,
      ← Fin.succAbove_last_apply, Fin.cycleRange_succAbove]
  have rows : ∀ k, Function.update id top j (f (π k))
      = Fin.insertNth (α := fun _ => Fin (N + 1)) p j h k := by
    intro k
    by_cases hk : k = p
    · rw [hk, πp, htop, Function.update_self, Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [πs, Fin.insertNth_apply_succAbove,
        show f i.castSucc = h i from rfl, Function.update_of_ne (ne i)]
      rfl
  have sign : ((Equiv.Perm.sign π : ℤ) : R) = (-1) ^ (n + p.val) := by
    have s : Equiv.Perm.sign π = (-1) ^ (n + p.val) := by
      have e : π = (Fin.last n).cycleRange⁻¹ * p.cycleRange := rfl
      rw [e, map_mul, map_inv, Fin.sign_cycleRange, Fin.sign_cycleRange, Fin.val_last,
        Int.units_inv_eq_self, ← pow_add]
    rw [s]
    simp
  have count : n + p.val = ((P.erase top).filter fun q => j < q).card + 2 * p.val := by
    have tot : (P.erase top).card = n := by
      rw [← ih, card_image_of_injective _ hm.injective, card_univ, Fintype.card_fin]
    have split := card_filter_add_card_filter_not (s := P.erase top) (· < j)
    have e : (P.erase top).filter (fun q => ¬q < j) = (P.erase top).filter fun q => j < q := by
      refine filter_congr fun q hq => ?_
      have : q ≠ j := fun c => hj (c ▸ mem_of_mem_erase hq)
      exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h) this.symm, fun h => not_lt.2 h.le⟩
    rw [e, ← pv, tot] at split
    omega
  have det : minor M (insert j (P.erase top)) Q
      = ((Equiv.Perm.sign π : ℤ) : R) * rowSub M f g top j := by
    rw [minor_eq M _ g mono hg img iQ, rowSub, ← det_permute π]
    congr 1
    ext i k : 1
    rw [of_apply, submatrix_apply, of_apply, rows, id]
  rw [det, sign, ← mul_assoc, ← pow_add, count,
    show ∀ a b : ℕ, a + (a + 2 * b) = 2 * (a + b) from fun a b => by omega, pow_mul,
    neg_one_sq, one_pow, one_mul]

/-- Replacing the first column: the minor on the columns with `j` inserted, up to the parity of
the number of other columns below `j`. -/
theorem colSub_eq (M : Fin (N + 1) → Fin (N + 1) → R) {P Q : Finset (Fin (N + 1))} {n : ℕ}
    (f g : Fin (n + 1) → Fin (N + 1)) (hf : StrictMono f) (hg : StrictMono g)
    (iP : univ.image f = P) (iQ : univ.image g = Q) (bot j : Fin (N + 1))
    (hbot : g 0 = bot) (hj : j ∉ Q) :
    colSub M f g bot j
      = (-1) ^ ((Q.erase bot).filter fun q => q < j).card
        * minor M P (insert j (Q.erase bot)) := by
  set h := g ∘ Fin.succ with hh
  have hm : StrictMono h := hg.comp (Fin.strictMono_succ)
  have ne : ∀ i, h i ≠ bot := fun i e =>
    Fin.succ_ne_zero i (hg.injective (e.trans hbot.symm))
  have ih : univ.image h = Q.erase bot := by
    ext x
    rw [mem_erase, ← iQ]
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨ne i, _, rfl⟩
    · rintro ⟨x0, i, rfl⟩
      have : i ≠ 0 := fun e => x0 (e ▸ hbot)
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 this
      exact ⟨k, rfl⟩
  obtain ⟨p, pv, mono, img⟩ := exists_insertNth_listing h hm j (by
    rw [ih]
    exact fun c => hj (mem_of_mem_erase c))
  rw [ih] at pv img
  set π : Equiv.Perm (Fin (n + 1)) := p.cycleRange with hπ
  have cols : ∀ k, Function.update id bot j (g (π k))
      = Fin.insertNth (α := fun _ => Fin (N + 1)) p j h k := by
    intro k
    by_cases hk : k = p
    · rw [hk, hπ, Fin.cycleRange_self, hbot, Function.update_self, Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [hπ, Fin.cycleRange_succAbove, Fin.insertNth_apply_succAbove,
        show g i.succ = h i from rfl, Function.update_of_ne (ne i)]
      rfl
  have sign : ((Equiv.Perm.sign π : ℤ) : R) = (-1) ^ p.val := by
    rw [hπ, Fin.sign_cycleRange]
    simp
  have det : minor M P (insert j (Q.erase bot))
      = ((Equiv.Perm.sign π : ℤ) : R) * colSub M f g bot j := by
    rw [minor_eq M f _ hf mono iP img, colSub, ← det_permute' π]
    congr 1
    ext i k : 1
    rw [of_apply, submatrix_apply, of_apply, id, cols]
  rw [det, sign, pv, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ### Reflection -/

theorem image_rev_listing {n : ℕ} (f : Fin n → Fin (N + 1)) :
    univ.image (Fin.rev ∘ f ∘ Fin.rev) = (univ.image f).image Fin.rev := by
  rw [← image_image, ← image_image,
    image_univ_of_surjective (f := Fin.rev) Fin.rev_surjective]

theorem strictMono_rev_listing {n : ℕ} {f : Fin n → Fin (N + 1)} (hf : StrictMono f) :
    StrictMono (Fin.rev ∘ f ∘ Fin.rev) := fun _ _ h =>
  Fin.rev_lt_rev.2 (hf (Fin.rev_lt_rev.2 h))

/-- A minor of the reflected transpose.  `M'` is the reflected transpose of `M`. -/
theorem minor_anti (M M' : Fin (N + 1) → Fin (N + 1) → R) (h : ∀ i k, M' i k = M k.rev i.rev)
    (P Q : Finset (Fin (N + 1))) (hPQ : P.card = Q.card) :
    minor M' P Q = minor M (Q.image Fin.rev) (P.image Fin.rev) := by
  set f := P.orderEmbOfFin hPQ
  set g := Q.orderEmbOfFin rfl
  have iP : univ.image f = P := image_orderEmbOfFin_univ P hPQ
  have iQ : univ.image g = Q := image_orderEmbOfFin_univ Q rfl
  rw [minor_eq M' f g f.strictMono g.strictMono iP iQ,
    minor_eq M _ _ (strictMono_rev_listing g.strictMono) (strictMono_rev_listing f.strictMono)
      (by rw [image_rev_listing, iQ]) (by rw [image_rev_listing, iP]),
    ← det_transpose, ← det_submatrix_equiv_self Fin.revPerm]
  congr 1
  ext i k : 1
  simp only [submatrix_apply, transpose_apply, of_apply, Fin.revPerm_apply, h,
    Function.comp_apply]

/-- The column determinant of `M` is the row determinant of its reflected transpose. -/
theorem rowSub_anti (M M' : Fin (N + 1) → Fin (N + 1) → R) (h : ∀ i k, M' i k = M k.rev i.rev)
    {n : ℕ} (f g : Fin n → Fin (N + 1)) (j : Fin (N + 1)) :
    rowSub M' (Fin.rev ∘ g ∘ Fin.rev) (Fin.rev ∘ f ∘ Fin.rev) (Fin.last N) j
      = colSub M f g 0 j.rev := by
  unfold rowSub colSub
  rw [← det_transpose (Matrix.of fun i k => M (f i) (Function.update id 0 j.rev (g k))),
    ← det_submatrix_equiv_self Fin.revPerm (Matrix.of fun i k =>
      M (f i) (Function.update id 0 j.rev (g k)))ᵀ]
  congr 1
  ext i k : 1
  simp only [submatrix_apply, transpose_apply, of_apply, Fin.revPerm_apply, h,
    Function.comp_apply, Fin.rev_rev]
  congr 1
  by_cases c : g i.rev = 0
  · rw [c, Fin.rev_zero, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne c, Function.update_of_ne]
    · simp only [id, Fin.rev_rev]
    · exact fun e => c (by rw [← Fin.rev_rev (g i.rev), e, Fin.rev_last])

/-! ### The first order part of a determinant -/

open TrivSqZeroExt in
theorem snd_prod_dual {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → R) :
    (∏ i ∈ s, (inl (a i) + inr (b i) : TrivSqZeroExt R R)).snd
        = ∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i
      ∧ (∏ i ∈ s, (inl (a i) + inr (b i) : TrivSqZeroExt R R)).fst = ∏ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have f : (∏ i ∈ insert x s, (inl (a i) + inr (b i) : TrivSqZeroExt R R)).fst
        = ∏ i ∈ insert x s, a i := by
      rw [prod_insert hx, prod_insert hx, fst_mul, ih.2, fst_add, fst_inl, fst_inr, add_zero]
    refine ⟨?_, f⟩
    have rest : ∀ k ∈ s, b k * ∏ i ∈ (insert x s).erase k, a i
        = a x * (b k * ∏ i ∈ s.erase k, a i) := by
      intro k hk
      have ne : x ≠ k := fun e => hx (e ▸ hk)
      rw [erase_insert_of_ne ne, prod_insert fun c => hx (mem_of_mem_erase c)]
      ring
    rw [sum_insert hx, erase_insert hx, sum_congr rfl rest, ← mul_sum, prod_insert hx, snd_mul,
      ih.1, ih.2]
    simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add,
      smul_eq_mul]
    rw [op_smul_eq_mul]
    ring

open TrivSqZeroExt in
/-- **Jacobi's formula** over the dual numbers: the first order part of `det (A + ε B)` is
`tr (adj A · B)`. -/
theorem snd_det {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n R) :
    (Matrix.of fun i k => (inl (A i k) + inr (B i k) : TrivSqZeroExt R R)).det.snd
      = (A.adjugate * B).trace := by
  have col : ∀ k, (A.updateCol k fun i => B i k).det = (A.adjugate * B) k k := by
    intro k
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  unfold Matrix.trace
  simp only [diag_apply, ← col]
  simp only [det_apply, snd_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have e : ∀ i, (Matrix.of fun i k => (inl (A i k) + inr (B i k) : TrivSqZeroExt R R)) (σ i) i
      = inl (A (σ i) i) + inr (B (σ i) i) := fun i => rfl
  rw [Units.smul_def, snd_smul]
  simp only [e, Units.smul_def]
  rw [(snd_prod_dual univ _ _).1, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ k), updateCol_self]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [updateCol_ne (mem_erase.1 hi).1]

open TrivSqZeroExt in
theorem fst_det {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n R) :
    (Matrix.of fun i k => (inl (A i k) + inr (B i k) : TrivSqZeroExt R R)).det.fst = A.det := by
  have h := RingHom.map_det (TrivSqZeroExt.fstHom R R R).toRingHom
    (Matrix.of fun i k => (inl (A i k) + inr (B i k) : TrivSqZeroExt R R))
  have e : (TrivSqZeroExt.fstHom R R R).toRingHom.mapMatrix
      (Matrix.of fun i k => (inl (A i k) + inr (B i k) : TrivSqZeroExt R R)) = A := by
    ext i k : 1
    change TrivSqZeroExt.fst (inl (A i k) + inr (B i k) : TrivSqZeroExt R R) = A i k
    rw [fst_add, fst_inl, fst_inr, add_zero]
  rw [e] at h
  exact h

end SkewExistenceAyb
