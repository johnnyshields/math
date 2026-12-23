/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import SkewRibbonThickening.BoundaryBoard

/-!
# Recovery from the independent terminal coefficients

Formalizes `lem:cut-support`. Specializing positive interior coefficients to zero reduces the
mixed selector to a triangular principal minor; this treats both choices for `Z₀` at once.
-/

open MvPolynomial
open scoped BigOperators Matrix

namespace SkewRibbonThickening.CutSupport

open BoundaryBoard (Grid)

variable {R S : Type*} {m l r : ℕ}
variable {K L : Type*}

/-- Four scalar coefficient streams of the outer determinant. -/
structure Streams (R : Type*) where
  T : ℕ → R
  P : ℕ → R
  Q : ℕ → R
  Z : ℤ → R

@[ext] theorem Streams.ext {a b : Streams R} (hT : a.T = b.T) (hP : a.P = b.P)
    (hQ : a.Q = b.Q) (hZ : a.Z = b.Z) : a = b := by
  cases a
  cases b
  simp_all

/-- The outer matrix, with the terminal row moved to index zero. Both the terminal row and
initial column now have label zero; all other labels are the paired proper cuts. -/
def outer (s : Streams R) (t : Grid m l) : Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (s.T m) (fun v => s.Q (m - t.cut v)) j)
      (fun u => Fin.cases (s.P (t.cut u)) (fun v => s.Z ((t.cut u : ℤ) - t.cut v)) j) i

/-- The proper cut set encoded by an increasing grid. -/
def cutSet (t : Grid m l) : Finset ℕ := Finset.univ.image t.cut

@[simp] theorem mem_cutSet (t : Grid m l) (k : ℕ) : k ∈ cutSet t ↔ ∃ i, t.cut i = k := by
  simp [cutSet]

@[simp] theorem card_cutSet (t : Grid m l) : (cutSet t).card = l := by
  rw [cutSet, Finset.card_image_of_injective _ t.mono.injective]
  simp

private theorem cut_eq_of_cutSet_eq (t v : Grid m l) (h : cutSet t = cutSet v) : t.cut = v.cut := by
  have ht := Finset.orderEmbOfFin_unique (card_cutSet t)
    (fun i => (mem_cutSet t _).mpr ⟨i, rfl⟩) t.mono
  have hv := Finset.orderEmbOfFin_unique (card_cutSet t)
    (fun i => h ▸ (mem_cutSet v _).mpr ⟨i, rfl⟩) v.mono
  exact ht.trans hv.symm

private theorem C_mem_supported [CommRing K] {α : Type*} (s : Set α) (c : K) :
    C c ∈ supported K s := (supported K s).algebraMap_mem c

private theorem X_mem_supported [CommRing K] {α : Type*} (s : Set α) {i : α} (h : i ∈ s) :
    X i ∈ supported K s := Algebra.subset_adjoin ⟨i, h, rfl⟩

private theorem det_mem_supported [CommRing K] {α : Type*} (s : Set α) {q : ℕ}
    (M : Matrix (Fin q) (Fin q) (MvPolynomial α K))
    (h : ∀ i j, M i j ∈ supported K s) : M.det ∈ supported K s := by
  classical
  let A := supported K s
  let N : Matrix (Fin q) (Fin q) A := Matrix.of fun i j => ⟨M i j, h i j⟩
  have he : A.val.mapMatrix N = M := rfl
  rw [← he, ← A.val.map_det]
  exact N.det.property

private theorem eq_of_supported_aeval [Field K] [Field L] [Algebra K L] {α : Type*}
    (s : Set α) (x : α → L) (hx : AlgebraicIndependent K (x ∘ Subtype.val : s → L))
    {p q : MvPolynomial α K} (hp : p ∈ supported K s) (hq : q ∈ supported K s)
    (he : aeval x p = aeval x q) : p = q := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hp hq
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨q', rfl⟩ := hq
  rw [aeval_rename, aeval_rename] at he
  rw [(algebraicIndependent_iff_injective_aeval.mp hx) he]

private theorem finite_bounded {α β : Type*} [Finite β] (tag : α → β) (degree : α → ℕ)
    (h : ∀ {x y}, tag x = tag y → degree x = degree y → x = y) :
    Finite {x : α // degree x ≤ m} :=
  Finite.of_injective
    (fun x : {x : α // degree x ≤ m} => (tag x.val, (⟨degree x.val, Nat.lt_succ_of_le x.property⟩ :
      Fin (m + 1))))
    (fun _ _ e => Subtype.ext (h (congrArg Prod.fst e) (congrArg (fun a => a.2.val) e)))

/-- Alphabet of the independent coefficients. In the related case there is no variable for
`Q₁`. A variable for `Z₀` is present exactly in the free case. -/
inductive Variable (related freeZero : Bool) where
  | t (n : ℕ+)
  | p (n : ℕ+)
  | z (n : ℕ+)
  | q (n : ℕ+) (hn : related = true → (n : ℕ) ≠ 1)
  | zeroZ (h : freeZero = true)

/-- Degree of a stream coefficient, including the optional degree-zero variable. -/
def Variable.degree {related freeZero : Bool} : Variable related freeZero → ℕ
  | .t n => n
  | .p n => n
  | .z n => n
  | .q n _ => n
  | .zeroZ _ => 0

/-- The independent coefficient indices needed for outer weight at most `m`. -/
abbrev BoundedVariable (related freeZero : Bool) (m : ℕ) :=
  {v : Variable related freeZero // v.degree ≤ m}

private def Variable.tag {related freeZero : Bool} : Variable related freeZero → Fin 5
  | .t _ => 0
  | .p _ => 1
  | .z _ => 2
  | .q _ _ => 3
  | .zeroZ _ => 4

instance (related freeZero : Bool) (m : ℕ) : Finite (BoundedVariable related freeZero m) := by
  apply finite_bounded Variable.tag Variable.degree
  intro x y ht hd
  have ht' := congrArg Fin.val ht
  cases x <;> cases y <;> simp_all [Variable.tag, Variable.degree, PNat.coe_inj]

variable {related freeZero : Bool}

/-- Universal positive coefficient extended by zero outside its positive index set. -/
private noncomputable def positive [CommRing K] (f : ℕ+ → Variable related freeZero)
    (n : ℕ) : MvPolynomial (Variable related freeZero) K :=
  if hp : 0 < n then X (f ⟨n, hp⟩) else 0

/-- The polynomial model for the two cases of `lem:cut-support`.
`zConst` supplies the prescribed coefficients at negative indices and the fixed `Z₀`, if present. -/
noncomputable def polynomialStreams [CommRing K] (related freeZero : Bool) (c : K)
    (zConst : ℤ → K) : Streams (MvPolynomial (Variable related freeZero) K) where
  T := positive Variable.t
  P := positive Variable.p
  Q n := if hp : 0 < n then
    if hq : related = true → n ≠ 1 then X (.q ⟨n, hp⟩ hq)
    else positive Variable.p 1 - C c
    else 0
  Z n := if 0 < n then positive Variable.z n.toNat
    else if hf : freeZero = true ∧ n = 0 then X (.zeroZ hf.1) else C (zConst n)

/-- Evaluation of all entries in a coefficient algebra. -/
def Streams.map [CommRing R] [CommRing S] (f : R →+* S) (s : Streams R) : Streams S where
  T n := f (s.T n)
  P n := f (s.P n)
  Q n := f (s.Q n)
  Z n := f (s.Z n)

theorem map_outer [CommRing R] [CommRing S] (f : R →+* S) (s : Streams R) (t : Grid m l) :
    (outer s t).map f = outer (s.map f) t := by
  ext i j
  refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j <;> rfl

/-- Read the independent entries of actual streams in the alphabet of the selector. -/
def Streams.alphabet (s : Streams L) (related freeZero : Bool) : Variable related freeZero → L
  | .t n => s.T n
  | .p n => s.P n
  | .q n _ => s.Q n
  | .z n => s.Z ((n : ℕ) : ℤ)
  | .zeroZ _ => s.Z 0

/-- The polynomial model realizes the actual streams whenever the stipulated linear relation and
constant coefficients hold. The degree-zero values of `T`, `P`, and `Q` are unused and set to zero. -/
theorem Streams.realize [Field K] [Field L] [Algebra K L]
    (s : Streams L) (c : K) (zConst : ℤ → K)
    (hT : s.T 0 = 0) (hP : s.P 0 = 0) (hQ : s.Q 0 = 0)
    (hrel : related = true → s.Q 1 = s.P 1 - algebraMap K L c)
    (hz : ∀ j ≤ 0, (freeZero = true → j ≠ 0) → s.Z j = algebraMap K L (zConst j)) :
    (polynomialStreams related freeZero c zConst).map
      (aeval (s.alphabet related freeZero)).toRingHom = s := by
  apply Streams.ext
  · funext j
    by_cases h : 0 < j
    · simp [Streams.map, polynomialStreams, positive, h, Streams.alphabet]
    · obtain rfl : j = 0 := by omega
      simp [Streams.map, polynomialStreams, positive, hT]
  · funext j
    by_cases h : 0 < j
    · simp [Streams.map, polynomialStreams, positive, h, Streams.alphabet]
    · obtain rfl : j = 0 := by omega
      simp [Streams.map, polynomialStreams, positive, hP]
  · funext j
    by_cases hp : 0 < j
    · by_cases hq : related = true → j ≠ 1
      · simp only [Streams.map, polynomialStreams, dite_eq_left hp, dite_eq_left hq]
        simp [Streams.alphabet]
      · have h₁ : j = 1 := by by_contra hn; exact hq (fun _ => hn)
        have hr : related = true := by by_contra hn; exact hq (fun h => (hn h).elim)
        subst j
        simp only [Streams.map, polynomialStreams, dite_eq_left hp, dite_eq_right hq]
        simpa [positive, Streams.alphabet] using (hrel hr).symm
    · obtain rfl : j = 0 := by omega
      simp [Streams.map, polynomialStreams, hQ]
  · funext j
    by_cases hj : 0 < j
    · simp [Streams.map, polynomialStreams, positive, hj, Streams.alphabet,
        Int.toNat_of_nonneg hj.le]
    · by_cases hf : freeZero = true ∧ j = 0
      · simp [Streams.map, polynomialStreams, hf, Streams.alphabet]
      · have hh : freeZero = true → j ≠ 0 := fun h h' => hf ⟨h,h'⟩
        simpa [Streams.map, polynomialStreams, hj, hf] using (hz j (by omega) hh).symm

private def assignment [CommRing K] (k n : ℕ) (b : K) : Variable related freeZero → K
  | .p i => if (i : ℕ) = k then 1 else 0
  | .q i _ => if (i : ℕ) = n then b else 0
  | .zeroZ _ => 1
  | _ => 0

private noncomputable def specialized [CommRing K] (c : K) (zConst : ℤ → K) (k n : ℕ) (b : K) :
    Streams K :=
  (polynomialStreams related freeZero c zConst).map
    (eval (assignment (related := related) (freeZero := freeZero) k n b))

@[simp] private theorem specialized_P [CommRing K] (c : K) (zConst : ℤ → K)
    {k n i : ℕ} (b : K) (hi : 0 < i) :
    (specialized (related := related) (freeZero := freeZero) c zConst k n b).P i =
      if i = k then 1 else 0 := by
  simp only [specialized, Streams.map, polynomialStreams, positive, dite_eq_left hi, eval_X,
    assignment, PNat.mk_coe]
  rfl

@[simp] private theorem specialized_Z_pos [CommRing K] (c : K) (zConst : ℤ → K)
    {k n : ℕ} (b : K) {i : ℤ} (hi : 0 < i) :
    (specialized (related := related) (freeZero := freeZero) c zConst k n b).Z i = 0 := by
  simp [specialized, Streams.map, polynomialStreams, positive, hi, assignment]

@[simp] private theorem specialized_Z_zero [CommRing K] (c : K) (zConst : ℤ → K)
    (k n : ℕ) (b : K) :
    (specialized (related := related) (freeZero := freeZero) c zConst k n b).Z 0 =
      if freeZero then 1 else zConst 0 := by
  cases freeZero <;> simp [specialized, Streams.map, polynomialStreams, assignment]

private theorem specialized_Z_same [CommRing K] (c : K) (zConst : ℤ → K)
    (k n : ℕ) (i : ℤ) :
    (specialized (related := related) (freeZero := freeZero) c zConst k n 1).Z i =
      (specialized (related := related) (freeZero := freeZero) c zConst k n 0).Z i := by
  by_cases hi : 0 < i
  · simp [specialized_Z_pos, hi]
  · by_cases hj : freeZero = true ∧ i = 0 <;>
      simp [specialized, Streams.map, polynomialStreams, hi, hj, assignment]

private theorem specialized_Q_delta [CommRing K] (c : K) (zConst : ℤ → K) {k n i : ℕ}
    (hi : 0 < i) (hn : related = true → n ≠ 1) :
    (specialized (related := related) (freeZero := freeZero) c zConst k n 1).Q i =
      (specialized (related := related) (freeZero := freeZero) c zConst k n 0).Q i +
        if i = n then 1 else 0 := by
  by_cases hq : related = true → i ≠ 1
  · simp only [specialized, Streams.map, polynomialStreams, dite_eq_left hi, dite_eq_left hq]
    by_cases e : i = n <;> simp [assignment, e]
  · have hne : i ≠ n := by
      intro e
      subst i
      exact hq hn
    simp [specialized, Streams.map, polynomialStreams, positive, hi, hq, hne, assignment]

private noncomputable def delta [CommRing K] (t : Grid m l) (k : ℕ) (j : Fin (l + 1)) : K :=
  Fin.cases 0 (fun v => if t.cut v = k then 1 else 0) j

private theorem specialized_outer [CommRing K] (c : K) (zConst : ℤ → K)
    (t : Grid m l) {k : ℕ} (hk : k < m) (hn : related = true → m - k ≠ 1) :
    outer (specialized (related := related) (freeZero := freeZero) c zConst k (m-k) 1) t =
      (outer (specialized (related := related) (freeZero := freeZero) c zConst k (m-k) 0) t).updateRow 0
        (outer (specialized (related := related) (freeZero := freeZero) c zConst k (m-k) 0) t 0 +
          delta t k) := by
  ext i j
  refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
  · simp [outer, specialized, Streams.map, polynomialStreams, positive, assignment, delta, t.weight_pos]
  · have hpos : 0 < m - t.cut v := by have := t.lt v; omega
    have he : m - t.cut v = m - k ↔ t.cut v = k := by have := t.lt v; omega
    simp only [outer, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.updateRow_self,
      Pi.add_apply, delta]
    rw [specialized_Q_delta c zConst hpos hn, if_congr he rfl rfl]
  · simp [outer, Matrix.updateRow_ne, Fin.succ_ne_zero, specialized_P, t.pos]
  · simp [outer, Matrix.updateRow_ne, Fin.succ_ne_zero, specialized_Z_same]

private theorem det_selector_ne_zero [Field K] (c : K) (zConst : ℤ → K)
    (t : Grid m (l + 1)) (u : Fin (l + 1))
    (hz : (if freeZero then 1 else zConst 0) ≠ 0) :
    ((outer (specialized (related := related) (freeZero := freeZero) c zConst
      (t.cut u) (m - t.cut u) 0) t).updateRow 0 (delta t (t.cut u))).det ≠ 0 := by
  classical
  let s := specialized (related := related) (freeZero := freeZero) c zConst
    (t.cut u) (m - t.cut u) 0
  let M := (outer s t).updateRow 0 (delta t (t.cut u))
  have hM (j : Fin (l + 2)) : M 0 j = if j = u.succ then 1 else 0 := by
    refine Fin.cases ?_ (fun v => ?_) j
    · simp [M, delta, Ne.symm (Fin.succ_ne_zero u)]
    · simp [M, delta, t.mono.injective.eq_iff]
  let N := M.submatrix Fin.succ u.succ.succAbove
  have hN (i : Fin (l + 1)) : N i 0 = if i = u then 1 else 0 := by
    simp [N, M, outer, Matrix.updateRow_ne, Fin.succ_ne_zero, s, specialized_P, t.pos,
      t.mono.injective.eq_iff]
  let V := N.submatrix u.succAbove Fin.succ
  have hV (i j : Fin l) : V i j = s.Z ((t.cut (u.succAbove i) : ℤ) - t.cut (u.succAbove j)) := by
    simp [V, N, M, Matrix.updateRow_ne, Fin.succ_ne_zero, outer, Fin.succ_succAbove_succ]
  have hdiag (i : Fin l) : V i i = if freeZero then 1 else zConst 0 := by
    simp [hV, s]
  have htri : V.IsUpperTriangular := by
    intro i j hij
    rw [hV]
    exact specialized_Z_pos c zConst 0 (by
      have hlt := t.mono (Fin.strictMono_succAbove u (show j < i from hij))
      omega)
  have hdV : V.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by rw [hdiag]; exact hz)
  have hdN : N.det ≠ 0 := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single u]
    · rw [hN, ite_eq_left rfl, mul_one]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdV
    · intro i _ hi
      simp [hN, hi]
    · simp
  change M.det ≠ 0
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single u.succ]
  · rw [hM, ite_eq_left rfl, mul_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdN
  · intro i _ hi
    simp [hM, hi]
  · simp

private theorem mem_of_polynomial_outer_eq [Field K] (related freeZero : Bool) (c : K)
    (zConst : ℤ → K) (t v : Grid m l) (k : ℕ) (hk : k ∈ cutSet t)
    (hfree : related = true → m - k ≠ 1)
    (hz : (if freeZero then 1 else zConst 0) ≠ 0)
    (he : (outer (polynomialStreams related freeZero c zConst) t).det =
      (outer (polynomialStreams related freeZero c zConst) v).det) : k ∈ cutSet v := by
  classical
  obtain ⟨u, rfl⟩ := (mem_cutSet _ _).mp hk
  cases l with
  | zero => exact u.elim0
  | succ l =>
    by_contra hv
    let s := specialized (related := related) (freeZero := freeZero) c zConst
      (t.cut u) (m - t.cut u) 0
    have heval (b : K) :
        (outer (specialized (related := related) (freeZero := freeZero) c zConst
          (t.cut u) (m - t.cut u) b) t).det =
        (outer (specialized (related := related) (freeZero := freeZero) c zConst
          (t.cut u) (m - t.cut u) b) v).det := by
      let f := eval (assignment (related := related) (freeZero := freeZero)
        (t.cut u) (m - t.cut u) b)
      have hh := congrArg f he
      simp_rw [f.map_det, RingHom.mapMatrix_apply, map_outer] at hh
      exact hh
    have hzv : delta (K := K) v (t.cut u) = 0 := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · have hn : v.cut i ≠ t.cut u := fun h => hv ((mem_cutSet _ _).mpr ⟨i, h⟩)
        simp [delta, hn]
    have hvt := specialized_outer (freeZero := freeZero) c zConst v (t.lt u) hfree
    rw [hzv, add_zero, Matrix.updateRow_eq_self] at hvt
    have htt := specialized_outer (freeZero := freeZero) c zConst t (t.lt u) hfree
    have h1 := heval 1
    rw [hvt, htt, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, heval 0] at h1
    have hh : ((outer s t).updateRow 0 (delta t (t.cut u))).det = 0 := by
      exact add_left_cancel (h1.trans (add_zero _).symm)
    exact det_selector_ne_zero (related := related) c zConst t u hz hh

/-- Polynomial equality detects all proper cuts. The only untested cut in the related case is
`m - 1`; the common number of proper cuts fixes its membership. -/
theorem cutSet_eq_of_polynomial_outer_eq [Field K] (related freeZero : Bool) (c : K)
    (zConst : ℤ → K) (t v : Grid m l)
    (hz : freeZero = false → zConst 0 ≠ 0)
    (he : (outer (polynomialStreams related freeZero c zConst) t).det =
      (outer (polynomialStreams related freeZero c zConst) v).det) : cutSet t = cutSet v := by
  have hz' : (if freeZero then 1 else zConst 0) ≠ 0 := by cases freeZero <;> simp [hz]
  have only_missing (x y : Grid m l) (hxy :
      (outer (polynomialStreams related freeZero c zConst) x).det =
      (outer (polynomialStreams related freeZero c zConst) y).det) {k : ℕ}
      (hx : k ∈ cutSet x) (hy : k ∉ cutSet y) : k = m - 1 := by
    have htail : m - k = 1 := by
      by_contra hn
      exact hy (mem_of_polynomial_outer_eq related freeZero c zConst x y k hx
        (fun _ => hn) hz' hxy)
    omega
  have sub (x y : Grid m l) (hxy :
      (outer (polynomialStreams related freeZero c zConst) x).det =
      (outer (polynomialStreams related freeZero c zConst) y).det) : cutSet x ⊆ cutSet y := by
    intro k hx
    by_contra hy
    have hrev : cutSet y ⊆ cutSet x := by
      intro j hj
      by_contra hj'
      have hjk : j = k := (only_missing y x hxy.symm hj hj').trans
        (only_missing x y hxy hx hy).symm
      exact hy (hjk ▸ hj)
    have heq := Finset.eq_of_subset_of_card_le hrev (by simp)
    exact hy (heq ▸ hx)
  exact Finset.Subset.antisymm (sub t v he) (sub v t he.symm)

/-- **Cut support** (`lem:cut-support`). Algebraic independence transfers equality of actual
outer determinants to the polynomial model. The argument allows arbitrary fixed negative
coefficients even when `Z₀` is fixed and nonzero. -/
theorem cut_eq_of_outer_eq [Field K] [Field L] [Algebra K L]
    (x : Variable related freeZero → L) (hx : AlgebraicIndependent K x)
    (c : K) (zConst : ℤ → K) (t v : Grid m l)
    (hz : freeZero = false → zConst 0 ≠ 0)
    (he : (outer ((polynomialStreams related freeZero c zConst).map (aeval x).toRingHom) t).det =
      (outer ((polynomialStreams related freeZero c zConst).map (aeval x).toRingHom) v).det) :
    t.cut = v.cut := by
  simp_rw [← map_outer, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at he
  have hi : Function.Injective (aeval x : MvPolynomial (Variable related freeZero) K →ₐ[K] L) :=
    algebraicIndependent_iff_injective_aeval.mp hx
  exact cut_eq_of_cutSet_eq t v
    (cutSet_eq_of_polynomial_outer_eq related freeZero c zConst t v hz (hi he))

private theorem outer_polynomial_supported [Field K] (related freeZero : Bool) (c : K)
    (zConst : ℤ → K) (t : Grid m l) :
    (outer (polynomialStreams related freeZero c zConst) t).det ∈
      supported K {x | Variable.degree (related := related) (freeZero := freeZero) x ≤ m} := by
  let s : Set (Variable related freeZero) := {x | x.degree ≤ m}
  have pos (f : ℕ+ → Variable related freeZero) (hf : ∀ n, (f n).degree = n)
      {n : ℕ} (hn : n ≤ m) : (positive f n : MvPolynomial _ K) ∈ supported K s := by
    unfold positive
    split
    · rename_i hpos
      exact X_mem_supported s ((hf (⟨n, hpos⟩ : ℕ+)).le.trans hn)
    · exact (supported K s).zero_mem
  apply det_mem_supported
  intro i j
  refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
  · exact pos Variable.t (fun _ => rfl) le_rfl
  · change (polynomialStreams related freeZero c zConst).Q (m - t.cut v) ∈ supported K s
    simp only [polynomialStreams]
    split
    · split
      · exact X_mem_supported s (Nat.sub_le _ _)
      · exact (supported K s).sub_mem
          (pos Variable.p (fun _ => rfl) t.weight_pos) (C_mem_supported s c)
    · exact (supported K s).zero_mem
  · exact pos Variable.p (fun _ => rfl) (t.lt u).le
  · let n : ℤ := (t.cut u : ℤ) - t.cut v
    change (polynomialStreams related freeZero c zConst).Z n ∈ supported K s
    simp only [polynomialStreams]
    split
    · have hu := t.lt u
      apply pos Variable.z (fun _ => rfl)
      dsimp [n]
      omega
    · split
      · exact X_mem_supported s (Nat.zero_le m)
      · exact C_mem_supported s (zConst n)

/-- Four-stream cut support requires only independence through the outer weight. -/
theorem cut_eq_of_outer_eq_bounded [Field K] [Field L] [Algebra K L]
    (x : Variable related freeZero → L)
    (hx : AlgebraicIndependent K (fun v : BoundedVariable related freeZero m => x v.val))
    (c : K) (zConst : ℤ → K) (t v : Grid m l)
    (hz : freeZero = false → zConst 0 ≠ 0)
    (he : (outer ((polynomialStreams related freeZero c zConst).map (aeval x).toRingHom) t).det =
      (outer ((polynomialStreams related freeZero c zConst).map (aeval x).toRingHom) v).det) :
    t.cut = v.cut := by
  simp_rw [← map_outer, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at he
  have h := eq_of_supported_aeval {a : Variable related freeZero | a.degree ≤ m} x hx
    (outer_polynomial_supported related freeZero c zConst t)
    (outer_polynomial_supported related freeZero c zConst v) he
  exact cut_eq_of_cutSet_eq t v
    (cutSet_eq_of_polynomial_outer_eq related freeZero c zConst t v hz h)

/-- Coefficients of the actual full-board Schur complement. -/
noncomputable def Streams.ofBoundary [Field L] (B : BoundaryBoard.Period r) (h : ℤ → L) :
    Streams L where
  T n := if n = 0 then 0 else BoundaryBoard.stream B h false false n
  P n := if n = 0 then 0 else BoundaryBoard.stream B h true false n
  Q n := if n = 0 then 0 else BoundaryBoard.stream B h false true n
  Z n := BoundaryBoard.stream B h true true n

/-- The selector uses the full outer board, with the terminal row brought to the front. -/
theorem outer_eq_boundaryBoard [Field L] (B : BoundaryBoard.Period r) (h : ℤ → L)
    (t : Grid m l) :
    outer (Streams.ofBoundary B h) t =
      (BoundaryBoard.outerBoard B t h).submatrix (finRotate (l + 1)).symm id := by
  ext i j
  refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
  all_goals simp only [Matrix.submatrix_apply, id_eq, BoundaryBoard.finRotate_symm_zero,
    BoundaryBoard.finRotate_symm_succ]
  · simp [outer, Streams.ofBoundary, BoundaryBoard.outerBoard, Grid.row, Grid.col, t.weight_pos.ne']
  · simp [outer, Streams.ofBoundary, BoundaryBoard.outerBoard, Grid.row, Grid.col, t.pos,
      Nat.cast_sub (t.lt v).le, (Nat.sub_pos_of_lt (t.lt v)).ne']
  · simp [outer, Streams.ofBoundary, BoundaryBoard.outerBoard, Grid.row, Grid.col, t.lt, (t.pos u).ne']
  · simp [outer, Streams.ofBoundary, BoundaryBoard.outerBoard, Grid.row, Grid.col, t.lt, t.pos]

/-- Cut support applied to the full native outer matrix. -/
theorem cut_eq_of_boundary_outer_eq [Field K] [Field L] [Algebra K L]
    (B : BoundaryBoard.Period r) (h : ℤ → L) (x : Variable related freeZero → L)
    (hx : AlgebraicIndependent K x) (c : K) (zConst : ℤ → K) (t v : Grid m l)
    (hz : freeZero = false → zConst 0 ≠ 0)
    (hs : Streams.ofBoundary B h =
      (polynomialStreams related freeZero c zConst).map (aeval x).toRingHom)
    (he : (BoundaryBoard.outerBoard B t h).det = (BoundaryBoard.outerBoard B v h).det) :
    t.cut = v.cut := by
  apply cut_eq_of_outer_eq x hx c zConst t v hz
  rw [← hs, outer_eq_boundaryBoard, Matrix.det_permute,
    outer_eq_boundaryBoard, Matrix.det_permute, he]

/-- Four-stream cut support on the full native outer determinant, using just its finite
coefficient alphabet. -/
theorem cut_eq_of_boundary_outer_eq_bounded [Field K] [Field L] [Algebra K L]
    (B : BoundaryBoard.Period r) (h : ℤ → L) (c : K) (zConst : ℤ → K) (t v : Grid m l)
    (hx : AlgebraicIndependent K (fun x : BoundedVariable related freeZero m =>
      (Streams.ofBoundary B h).alphabet related freeZero x.val))
    (hrel : related = true →
      (Streams.ofBoundary B h).Q 1 = (Streams.ofBoundary B h).P 1 - algebraMap K L c)
    (hz : ∀ j ≤ 0, (freeZero = true → j ≠ 0) →
      (Streams.ofBoundary B h).Z j = algebraMap K L (zConst j))
    (h0 : freeZero = false → zConst 0 ≠ 0)
    (he : (BoundaryBoard.outerBoard B t h).det = (BoundaryBoard.outerBoard B v h).det) :
    t.cut = v.cut := by
  apply cut_eq_of_outer_eq_bounded ((Streams.ofBoundary B h).alphabet related freeZero)
    hx c zConst t v h0
  rw [(Streams.ofBoundary B h).realize c zConst (by rfl) (by rfl) (by rfl) hrel hz,
    outer_eq_boundaryBoard, outer_eq_boundaryBoard, Matrix.det_permute, Matrix.det_permute, he]

/-- Recovery from an equality of actual parent cell Schur functions once the stream
independence and the allowed coefficient relations have been established. -/
theorem cut_eq_of_parent_cellSchur_eq [Field K] [Field L] [Algebra K L]
    (f : SkewGluing.Lambda →+* L) (hf : Function.Injective f)
    (B : BoundaryBoard.Period (r + 1)) (hb : B.Valid) (t v : Grid m l) (c : K) (zConst : ℤ → K)
    (hx : AlgebraicIndependent K ((Streams.ofBoundary B (f ∘ SkewGluing.hh)).alphabet
      related freeZero))
    (hrel : related = true →
      (Streams.ofBoundary B (f ∘ SkewGluing.hh)).Q 1 =
        (Streams.ofBoundary B (f ∘ SkewGluing.hh)).P 1 - algebraMap K L c)
    (hz : ∀ j ≤ 0, (freeZero = true → j ≠ 0) →
      (Streams.ofBoundary B (f ∘ SkewGluing.hh)).Z j = algebraMap K L (zConst j))
    (h0 : freeZero = false → zConst 0 ≠ 0)
    (he : SkewGluing.cellSchur
        (thickening B.a (BoundaryBoard.parentProfile B hb t)).cells =
      SkewGluing.cellSchur (thickening B.a (BoundaryBoard.parentProfile B hb v)).cells) :
    t.cut = v.cut := by
  refine cut_eq_of_boundary_outer_eq B (f ∘ SkewGluing.hh) _ hx c zConst t v h0 ?_
    (BoundaryBoard.det_outerBoard_eq_of_cellSchur_eq f hf B hb t v he)
  exact ((Streams.ofBoundary B (f ∘ SkewGluing.hh)).realize c zConst (by rfl) (by rfl)
    (by rfl) hrel hz).symm

section TwoStreams

/-- The unequal-end board. All proper-cut rows use `Z`, including the initial column;
the terminal row uses `T`, including its entry in the initial column. -/
def twoOuter (T : ℕ → R) (Z : ℤ → R) (t : Grid m l) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  Matrix.of fun i j => Fin.cases (T (m - t.col j))
    (fun u => Z ((t.cut u : ℤ) - t.col j)) i

/-- The positive terminal and interior coefficients in the unequal-end case. -/
def twoAlphabet (T : ℕ → R) (Z : ℤ → R) : ℕ+ ⊕ ℕ+ → R :=
  Sum.elim (fun j => T j) (fun j => Z ((j : ℕ) : ℤ))

/-- Degree of a terminal or interior variable in the two-stream alphabet. -/
def twoVariableDegree : ℕ+ ⊕ ℕ+ → ℕ := Sum.elim (fun n => n) (fun n => n)

/-- The two-stream coefficient indices needed for outer weight at most `m`. -/
abbrev BoundedTwoVariable (m : ℕ) := {x : ℕ+ ⊕ ℕ+ // twoVariableDegree x ≤ m}

instance (m : ℕ) : Finite (BoundedTwoVariable m) := by
  apply finite_bounded Sum.isLeft twoVariableDegree
  intro x y ht hd
  cases x <;> cases y <;> simp_all [twoVariableDegree, PNat.coe_inj]

private theorem Grid.col_mono (t : Grid m l) : StrictMono t.col := by
  intro i j
  refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
  · simp
  · intro _
    exact t.pos _
  · simp
  · exact fun h => t.mono (Fin.succ_lt_succ_iff.mp h)

private theorem Grid.col_lt (t : Grid m l) (j : Fin (l + 1)) : t.col j < m := by
  exact Fin.cases t.weight_pos t.lt j

private theorem col_succAbove_le (t : Grid m l) (j : Fin (l + 1)) (i : Fin l) :
    t.col (j.succAbove i) ≤ t.cut i := by
  change t.col (j.succAbove i) ≤ t.col i.succ
  apply (Grid.col_mono t).monotone
  unfold Fin.succAbove
  split
  · exact (Fin.castSucc_lt_succ (i := i)).le
  · exact le_rfl

private theorem two_cofactor_nonzero [Field K] [CharZero K] (f : K) (hf : f ≠ 0)
    (t : Grid m l) (j : Fin (l + 1)) :
    (Matrix.of fun i k : Fin l =>
      C f * (MvPolynomial.map (Rat.castHom K))
        (SkewGluing.hh ((t.cut i : ℤ) - t.col (j.succAbove k)))).det ≠ 0 := by
  let x (i : Fin l) : ℤ := t.cut i.rev
  let y (i : Fin l) : ℤ := t.col (j.succAbove i.rev)
  have hx : StrictAnti x := by
    intro i k h
    change (t.cut k.rev : ℤ) < t.cut i.rev
    exact_mod_cast t.mono (Fin.rev_strictAnti h)
  have hy : StrictAnti y := by
    intro i k h
    change (t.col (j.succAbove k.rev) : ℤ) < t.col (j.succAbove i.rev)
    exact_mod_cast Grid.col_mono t (Fin.strictMono_succAbove j (Fin.rev_strictAnti h))
  have hxy (i : Fin l) : y i ≤ x i := by
    change (t.col (j.succAbove i.rev) : ℤ) ≤ t.cut i.rev
    exact_mod_cast col_succAbove_le t j i.rev
  have hn : SkewGluing.betaDet x y ≠ 0 := by
    have hc := (SkewGluing.betaDet_extremal hx hy hxy).1
    intro h
    rw [h] at hc
    simp at hc
  have he : (Matrix.of fun i k : Fin l =>
      C f * (MvPolynomial.map (Rat.castHom K))
        (SkewGluing.hh ((t.cut i : ℤ) - t.col (j.succAbove k)))).det =
      (C f) ^ l * MvPolynomial.map (Rat.castHom K) (SkewGluing.betaDet x y) := by
    let F := MvPolynomial.map (σ := ℕ+) (Rat.castHom K)
    change _ = (C f) ^ l * F (SkewGluing.betaDet x y)
    unfold SkewGluing.betaDet
    rw [F.map_det]
    let M : Matrix (Fin l) (Fin l) (MvPolynomial ℕ+ K) :=
      (F.mapMatrix (Matrix.of fun i k : Fin l => SkewGluing.hh (x i - y k)))
    change _ = (C f) ^ l * M.det
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm M]
    rw [show (C f : MvPolynomial ℕ+ K) ^ l =
      (C f) ^ Fintype.card (Fin l) by simp, ← Matrix.det_smul]
    congr 1
    apply Matrix.ext
    intro i k
    simp [M, F, x, y, smul_eq_mul]
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (C_eq_zero.not.mpr hf))
    (fun h => hn (MvPolynomial.map_injective (Rat.castHom K) (Rat.castHom K).injective
      (h.trans (map_zero _).symm)))

private noncomputable def twoT [Field K] (n : ℕ) : MvPolynomial (ℕ+ ⊕ ℕ+) K :=
  if h : 0 < n then X (.inl ⟨n,h⟩) else 0

private noncomputable def twoZ [Field K] (f : K) (n : ℤ) : MvPolynomial (ℕ+ ⊕ ℕ+) K :=
  if n < 0 then 0 else if h : 0 < n.toNat then X (.inr ⟨n.toNat,h⟩) else C f

private noncomputable def twoEval [Field K] (f : K) (n : ℕ) :
    MvPolynomial (ℕ+ ⊕ ℕ+) K →+* MvPolynomial ℕ+ K :=
  eval₂Hom C (Sum.elim (fun j => if (j : ℕ) = n then 1 else 0) (fun j => C f * X j))

private theorem twoEval_T [Field K] (f : K) (n k : ℕ) (hk : 0 < k) :
    twoEval f n (twoT k) = if k = n then 1 else 0 := by
  simp only [twoEval, twoT, dite_eq_left hk, eval₂Hom_X']
  rfl

private theorem twoEval_Z [Field K] [CharZero K] (f : K) (n : ℕ) (j : ℤ) :
    twoEval f n (twoZ f j) = C f * MvPolynomial.map (Rat.castHom K) (SkewGluing.hh j) := by
  by_cases hj : j < 0
  · simp [twoEval, twoZ, hj]
  · by_cases hp : 0 < j.toNat
    · let k : ℕ+ := ⟨j.toNat,hp⟩
      have hk : ((k : ℕ) : ℤ) = j := by dsimp [k]; omega
      have hh : SkewGluing.hh j = X k := by rw [← hk]; exact SkewGluing.hh_pnat k
      simp only [twoEval, twoZ, ite_eq_right hj, dite_eq_left hp, eval₂Hom_X', hh, map_X]
      rfl
    · obtain rfl : j = 0 := by omega
      simp [twoEval, twoZ]

private noncomputable def twoSelector [Field K] [CharZero K] (f : K) (n : ℕ) (t : Grid m l) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) (MvPolynomial ℕ+ K) :=
  Matrix.of fun i j => Fin.cases
    (if m - t.col j = n then 1 else 0)
    (fun u => C f * MvPolynomial.map (Rat.castHom K)
      (SkewGluing.hh ((t.cut u : ℤ) - t.col j))) i

private theorem twoSelector_row [Field K] [CharZero K] (f : K) (n : ℕ) (t : Grid m l)
    (j : Fin (l + 1)) : twoSelector f n t 0 j = if m - t.col j = n then 1 else 0 :=
  rfl

private theorem twoSelector_minor [Field K] [CharZero K] (f : K) (n : ℕ) (t : Grid m l)
    (j : Fin (l + 1)) : (twoSelector f n t).submatrix Fin.succ j.succAbove =
      Matrix.of (fun i k : Fin l => C f * MvPolynomial.map (Rat.castHom K)
        (SkewGluing.hh ((t.cut i : ℤ) - t.col (j.succAbove k)))) := rfl

private theorem two_eval_outer_eq [Field K] [CharZero K] (f : K) (n : ℕ) (t : Grid m l) :
    (twoOuter twoT (twoZ f) t).map (twoEval f n) = twoSelector f n t := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun u => ?_) i
  · exact twoEval_T f n _ (Nat.sub_pos_of_lt (Grid.col_lt t j))
  · exact twoEval_Z f n _
private theorem two_mem_of_polynomial_eq [Field K] [CharZero K] (f : K) (hf : f ≠ 0)
    (t v : Grid m l) (k : ℕ) (hk : k ∈ cutSet t)
    (he : (twoOuter twoT (twoZ f) t).det = (twoOuter twoT (twoZ f) v).det) :
    k ∈ cutSet v := by
  classical
  by_contra hv
  obtain ⟨u, rfl⟩ := (mem_cutSet t k).mp hk
  let n := m - t.cut u
  have hx := congrArg (twoEval f n) he
  simp_rw [RingHom.map_det, RingHom.mapMatrix_apply, two_eval_outer_eq] at hx
  have hsel (j : Fin (l + 1)) : m - t.col j = n ↔ j = u.succ := by
    have hlt := Grid.col_lt t j
    have hu := t.lt u
    have he : m - t.col j = n ↔ t.col j = t.col u.succ := by
      change m - t.col j = m - t.cut u ↔ t.col j = t.cut u
      omega
    exact he.trans (Grid.col_mono t).injective.eq_iff
  have hmiss (j : Fin (l + 1)) : m - v.col j ≠ n := by
    have hlt := Grid.col_lt v j
    have htu := t.lt u
    intro e
    have hcu : v.col j = t.cut u := by dsimp [n] at e; omega
    revert hcu
    refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => (t.pos u).ne' h.symm
    · exact fun h => hv ((mem_cutSet v _).mpr ⟨j,h⟩)
  have hz : (twoSelector f n v).det = 0 := by
    rw [Matrix.det_succ_row_zero]
    simp [twoSelector_row, hmiss]
  have hnz : (twoSelector f n t).det ≠ 0 := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single u.succ]
    · rw [twoSelector_row, ite_eq_left ((hsel _).mpr rfl), mul_one, twoSelector_minor]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (two_cofactor_nonzero f hf t u.succ)
    · intro j _ hj
      simp [twoSelector_row, (hsel _).not.mpr hj]
    · simp
  exact hnz (hx.trans hz)

private theorem aeval_twoOuter [Field K] [Field L] [Algebra K L] (f : K)
    (T : ℕ → L) (Z : ℤ → L) (t : Grid m l)
    (h0 : Z 0 = algebraMap K L f) (hneg : ∀ j < 0, Z j = 0) :
    (twoOuter twoT (twoZ f) t).map (aeval (twoAlphabet T Z)) = twoOuter T Z t := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun u => ?_) i
  · change aeval (twoAlphabet T Z) (twoT (m - t.col j)) = T (m - t.col j)
    simp only [twoT, dite_eq_left (Nat.sub_pos_of_lt (Grid.col_lt t j)), aeval_X]
    rfl
  · let k : ℤ := (t.cut u : ℤ) - t.col j
    change aeval (twoAlphabet T Z) (twoZ f k) = Z k
    by_cases hk : k < 0
    · simp [twoZ, hk, hneg k hk]
    · by_cases hp : 0 < k.toNat
      · have ho : (k.toNat : ℤ) = k := by omega
        simp only [twoZ, ite_eq_right hk, dite_eq_left hp, aeval_X]
        change Z (k.toNat : ℤ) = Z k
        rw [ho]
      · have ho : k = 0 := by omega
        simp [ho, twoZ, h0]

private theorem two_outer_polynomial_supported [Field K] (f : K) (t : Grid m l) :
    (twoOuter twoT (twoZ f) t).det ∈ supported K {x | twoVariableDegree x ≤ m} := by
  let s : Set (ℕ+ ⊕ ℕ+) := {x | twoVariableDegree x ≤ m}
  apply det_mem_supported
  intro i j
  refine Fin.cases ?_ (fun u => ?_) i
  · change (twoT (m - t.col j) : MvPolynomial _ K) ∈ supported K s
    unfold twoT
    split
    · exact X_mem_supported s (Nat.sub_le _ _)
    · exact (supported K s).zero_mem
  · let n : ℤ := (t.cut u : ℤ) - t.col j
    change twoZ f n ∈ supported K s
    unfold twoZ
    split
    · exact (supported K s).zero_mem
    · split
      · have hnm : n.toNat ≤ m := by have := t.lt u; dsimp [n]; omega
        exact X_mem_supported s hnm
      · exact C_mem_supported s f

private theorem two_cut_eq_of_polynomial_eq [Field K] [CharZero K] (f : K) (hf : f ≠ 0)
    (t v : Grid m l) (he : (twoOuter twoT (twoZ f) t).det = (twoOuter twoT (twoZ f) v).det) :
    t.cut = v.cut :=
  cut_eq_of_cutSet_eq t v (Finset.Subset.antisymm
    (fun k hk => two_mem_of_polynomial_eq f hf t v k hk he)
    (fun k hk => two_mem_of_polynomial_eq f hf v t k hk he.symm))

/-- Two-stream recovery needs only independence through the outer weight. -/
theorem cut_eq_of_two_outer_eq_bounded [Field K] [CharZero K] [Field L] [Algebra K L]
    (f : K) (hf : f ≠ 0) (T : ℕ → L) (Z : ℤ → L)
    (hi : AlgebraicIndependent K (fun x : BoundedTwoVariable m => twoAlphabet T Z x.val))
    (h0 : Z 0 = algebraMap K L f) (hneg : ∀ j < 0, Z j = 0) (t v : Grid m l)
    (he : (twoOuter T Z t).det = (twoOuter T Z v).det) : t.cut = v.cut := by
  let g := (aeval (twoAlphabet T Z) : MvPolynomial (ℕ+ ⊕ ℕ+) K →ₐ[K] L).toRingHom
  have hm (w : Grid m l) : g ((twoOuter twoT (twoZ f) w).det) = (twoOuter T Z w).det := by
    rw [g.map_det, RingHom.mapMatrix_apply]
    exact congrArg Matrix.det (aeval_twoOuter f T Z w h0 hneg)
  exact two_cut_eq_of_polynomial_eq f hf t v
    (eq_of_supported_aeval {a | twoVariableDegree a ≤ m} (twoAlphabet T Z) hi
      (two_outer_polynomial_supported f t) (two_outer_polynomial_supported f v)
      ((hm t).trans (he.trans (hm v).symm)))

/-- Unequal-end cut support, for arbitrary numbers of cuts. The determinant is computed
with one interior stream and one terminal stream. -/
theorem cut_eq_of_two_outer_eq [Field K] [CharZero K] [Field L] [Algebra K L]
    (f : K) (hf : f ≠ 0) (T : ℕ → L) (Z : ℤ → L)
    (hi : AlgebraicIndependent K (twoAlphabet T Z)) (h0 : Z 0 = algebraMap K L f)
    (hneg : ∀ j < 0, Z j = 0) (t v : Grid m l)
    (he : (twoOuter T Z t).det = (twoOuter T Z v).det) : t.cut = v.cut := by
  let g := (aeval (twoAlphabet T Z) : MvPolynomial (ℕ+ ⊕ ℕ+) K →ₐ[K] L).toRingHom
  have hm (w : Grid m l) : g ((twoOuter twoT (twoZ f) w).det) = (twoOuter T Z w).det := by
    rw [g.map_det, RingHom.mapMatrix_apply]
    exact congrArg Matrix.det (aeval_twoOuter f T Z w h0 hneg)
  have hg : Function.Injective g := algebraicIndependent_iff_injective_aeval.mp hi
  exact two_cut_eq_of_polynomial_eq f hf t v (hg ((hm t).trans (he.trans (hm v).symm)))

/-- If the negative forcing vanishes, retaining it cannot change a coefficient. -/
theorem stream_eq_of_forcing_zero [Field L] {B : BoundaryBoard.Period r} {h : ℤ → L}
    (hv : BoundaryBoard.A B h (-1) = 0) (corner : Bool) (j : ℤ) :
    BoundaryBoard.stream B h corner true j = BoundaryBoard.stream B h corner false j := by
  unfold BoundaryBoard.stream
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (∑ k ∈ Finset.Icc (-1 : ℤ) j, BoundaryBoard.C B h i ⬝ᵥ
    (BoundaryBoard.inverseCoeffInt (BoundaryBoard.G B h) (j - i - k) *ᵥ BoundaryBoard.A B h k)) =
    ∑ k ∈ Finset.Icc (0 : ℤ) j, BoundaryBoard.C B h i ⬝ᵥ
      (BoundaryBoard.inverseCoeffInt (BoundaryBoard.G B h) (j - i - k) *ᵥ BoundaryBoard.A B h k)
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk hmiss
    have he : k = -1 := by
      simp only [Finset.mem_Icc] at hk hmiss
      omega
    simp [he, hv]

private theorem twoOuter_eq_outer [Field L] (B : BoundaryBoard.Period r) (h : ℤ → L)
    (hv : BoundaryBoard.A B h (-1) = 0) (t : Grid m l) :
    twoOuter (fun n => BoundaryBoard.stream B h false false n)
      (BoundaryBoard.stream B h true true) t = outer (Streams.ofBoundary B h) t := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
  · simp [twoOuter, outer, Streams.ofBoundary, Grid.col, t.weight_pos.ne']
  · simp [twoOuter, outer, Streams.ofBoundary, Grid.col, (Nat.sub_pos_of_lt (t.lt v)).ne',
      stream_eq_of_forcing_zero hv]
  · simp [twoOuter, outer, Streams.ofBoundary, Grid.col, (t.pos u).ne',
      stream_eq_of_forcing_zero hv]
  · rfl

/-- Unequal-end recovery on actual thickened parent diagrams, once the nonzero diagonal and
positive-coefficient independence of the two streams have been established. -/
theorem cut_eq_of_unequal_parent_cellSchur_eq [Field K] [CharZero K] [Field L] [Algebra K L]
    (f : SkewGluing.Lambda →+* L) (hf : Function.Injective f)
    (B : BoundaryBoard.Period (r + 1)) (hb : B.Valid) (t v : Grid m l) (c : K) (hc : c ≠ 0)
    (hends : B.cut (Fin.last r) + B.a < B.d)
    (hi : AlgebraicIndependent K (twoAlphabet
      (fun n => BoundaryBoard.stream B (f ∘ SkewGluing.hh) false false n)
      (BoundaryBoard.stream B (f ∘ SkewGluing.hh) true true)))
    (h0 : BoundaryBoard.stream B (f ∘ SkewGluing.hh) true true 0 = algebraMap K L c)
    (he : SkewGluing.cellSchur
        (thickening B.a (BoundaryBoard.parentProfile B hb t)).cells =
      SkewGluing.cellSchur (thickening B.a (BoundaryBoard.parentProfile B hb v)).cells) :
    t.cut = v.cut := by
  have hh : ∀ j < 0, (f ∘ SkewGluing.hh) j = 0 :=
    fun j hj => by simp [SkewGluing.hh_of_neg hj]
  have hv : BoundaryBoard.A B (f ∘ SkewGluing.hh) (-1) = 0 := by
    rw [BoundaryBoard.A_neg_one hb hh (by simp), ite_eq_right hends.ne]
  have hn : ∀ j < 0, BoundaryBoard.stream B (f ∘ SkewGluing.hh) true true j = 0 := by
    intro j hj
    rw [stream_eq_of_forcing_zero hv, BoundaryBoard.stream, BoundaryBoard.U_of_neg hb hh hj]
    simp [Finset.Icc_eq_empty_of_lt hj]
  refine cut_eq_of_two_outer_eq c hc _ _ hi h0 hn t v ?_
  have hdet := BoundaryBoard.det_outerBoard_eq_of_cellSchur_eq f hf B hb t v he
  rw [twoOuter_eq_outer B _ hv, twoOuter_eq_outer B _ hv,
    outer_eq_boundaryBoard, outer_eq_boundaryBoard, Matrix.det_permute, Matrix.det_permute, hdet]

/-- Unequal-end cut support on the full native outer determinant using only the bounded
positive coefficients of the two streams. -/
theorem cut_eq_of_unequal_boundary_outer_eq_bounded [Field K] [CharZero K] [Field L] [Algebra K L]
    (B : BoundaryBoard.Period (r + 1)) (hb : B.Valid) (h : ℤ → L)
    (hh : ∀ j < 0, h j = 0) (hh0 : h 0 = 1) (t v : Grid m l) (c : K) (hc : c ≠ 0)
    (hends : B.cut (Fin.last r) + B.a < B.d)
    (hi : AlgebraicIndependent K (fun x : BoundedTwoVariable m => twoAlphabet
      (fun n => BoundaryBoard.stream B h false false n)
      (BoundaryBoard.stream B h true true) x.val))
    (h0 : BoundaryBoard.stream B h true true 0 = algebraMap K L c)
    (he : (BoundaryBoard.outerBoard B t h).det = (BoundaryBoard.outerBoard B v h).det) :
    t.cut = v.cut := by
  have hv : BoundaryBoard.A B h (-1) = 0 := by
    rw [BoundaryBoard.A_neg_one hb hh hh0, ite_eq_right hends.ne]
  have hn : ∀ j < 0, BoundaryBoard.stream B h true true j = 0 := by
    intro j hj
    rw [stream_eq_of_forcing_zero hv, BoundaryBoard.stream, BoundaryBoard.U_of_neg hb hh hj]
    simp [Finset.Icc_eq_empty_of_lt hj]
  refine cut_eq_of_two_outer_eq_bounded c hc _ _ hi h0 hn t v ?_
  rw [twoOuter_eq_outer B _ hv, twoOuter_eq_outer B _ hv,
    outer_eq_boundaryBoard, outer_eq_boundaryBoard, Matrix.det_permute, Matrix.det_permute, he]

end TwoStreams

end SkewRibbonThickening.CutSupport
