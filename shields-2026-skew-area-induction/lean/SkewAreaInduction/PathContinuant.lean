/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination

/-!
# Inverse for an oriented endpoint continuant

The complete matching polynomial and the minor deleting the first vertex recover
all vertex and edge entries. The edge entries are inherited unchanged when passing
to a suffix. This algebra does not assert that an original diagram admits a path.
-/

namespace SkewAreaInduction

/-- A nonempty oriented path with a diagonal label at every vertex and an edge
label at every join. The last vertex has no outgoing edge. -/
inductive ContinuantPath (K : Type*) where
  | last (c : K)
  | cons (c d : K) (tail : ContinuantPath K)

namespace ContinuantPath

open Polynomial

variable {K : Type*} [Field K]

/-- The number of vertices of the nonempty path. -/
def length : ContinuantPath K → ℕ
  | .last _ => 1
  | .cons _ _ tail => tail.length + 1

/-- The complete polynomial and its first-deleted minor, using the physical edge
sign convention in which the remainder in the continuant recurrence is positive. -/
noncomputable def minors : ContinuantPath K → K[X] × K[X]
  | .last c => (X - C c, 1)
  | .cons c d tail =>
      let u := tail.minors
      ((X - C c) * u.1 + C d * u.2, u.1)

/-- Exactly the condition that every inherited remainder has nonzero leading coefficient. -/
def EdgesNonzero : ContinuantPath K → Prop
  | .last _ => True
  | .cons _ d tail => d ≠ 0 ∧ tail.EdgesNonzero

private theorem minors_monic_degree (p : ContinuantPath K) :
    p.minors.1.Monic ∧ p.minors.2.Monic ∧
    p.minors.1.natDegree = p.length ∧ p.minors.2.natDegree + 1 = p.length := by
  induction p with
  | last c =>
    exact ⟨monic_X_sub_C c, monic_one, natDegree_X_sub_C c, by simp [minors, length]⟩
  | cons c d tail ih =>
    obtain ⟨hP, hQ, hdegP, hdegQ⟩ := ih
    have hT : ((X - C c) * tail.minors.1).Monic := (monic_X_sub_C c).mul hP
    have ht : ((X - C c) * tail.minors.1).natDegree = tail.length + 1 := by
      rw [natDegree_mul (monic_X_sub_C c).ne_zero hP.ne_zero, natDegree_X_sub_C, hdegP,
        Nat.add_comm]
    have hrem := natDegree_C_mul_le d tail.minors.2
    have hlt : (C d * tail.minors.2).natDegree < ((X - C c) * tail.minors.1).natDegree := by omega
    exact ⟨hT.add_of_left (degree_lt_degree hlt), hP,
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans ht, by rw [minors, hdegP, length]⟩

/-- The full matching polynomial has degree equal to the number of vertices. -/
theorem length_eq_of_full_eq {p q : ContinuantPath K} (h : p.minors.1 = q.minors.1) :
    p.length = q.length :=
  (minors_monic_degree p).2.2.1.symm.trans
    ((congrArg natDegree h).trans (minors_monic_degree q).2.2.1)

/-- One Euclidean step reads the diagonal from the quotient and the inherited edge
from the leading coefficient of the remainder. The next minor is the monic
normalization of that remainder. -/
theorem euclidean_step (c d : K) (tail : ContinuantPath K) (hd : d ≠ 0) :
    let u := (cons c d tail).minors
    let R := u.1 %ₘ u.2
    u.1 /ₘ u.2 = X - C c ∧ R.leadingCoeff = d ∧
      C R.leadingCoeff⁻¹ * R = tail.minors.2 := by
  obtain ⟨hP, hQ, hdegP, hdegQ⟩ := minors_monic_degree tail
  have hbound := natDegree_C_mul_le d tail.minors.2
  have hlt : (C d * tail.minors.2).natDegree < tail.minors.1.natDegree := by omega
  have hdiv := div_modByMonic_unique (f := (cons c d tail).minors.1) (X - C c)
    (C d * tail.minors.2) hP
    ⟨by simp only [minors]; ring, degree_lt_degree hlt⟩
  change (cons c d tail).minors.1 /ₘ tail.minors.1 = X - C c ∧
    ((cons c d tail).minors.1 %ₘ tail.minors.1).leadingCoeff = d ∧
    C ((cons c d tail).minors.1 %ₘ tail.minors.1).leadingCoeff⁻¹ *
      ((cons c d tail).minors.1 %ₘ tail.minors.1) = tail.minors.2
  have hlead : (C d * tail.minors.2).leadingCoeff = d := by
    rw [leadingCoeff_mul_monic hQ, leadingCoeff_C]
  rw [hdiv.1, hdiv.2, hlead, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
  exact ⟨rfl, rfl, rfl⟩

/-- The endpoint minor is oriented: equality of the two supplied polynomials
returns the entire ordered path, without distinctness of its labels. -/
theorem eq_of_minors_eq {p q : ContinuantPath K} (hp : p.EdgesNonzero) (hq : q.EdgesNonzero)
    (h : p.minors = q.minors) : p = q := by
  induction p generalizing q with
  | last c =>
    cases q with
    | last e =>
      have h₀ := congrArg (fun u : K[X] × K[X] => u.1.coeff 0) h
      simpa [minors] using h₀
    | cons e f tail =>
      have hdeg := congrArg (fun u : K[X] × K[X] => u.2.natDegree) h
      have htail := (minors_monic_degree tail).2.2.2
      change (1 : K[X]).natDegree = tail.minors.1.natDegree at hdeg
      rw [(minors_monic_degree tail).2.2.1, natDegree_one] at hdeg
      omega
  | cons c d tail ih =>
    cases q with
    | last e =>
      have hdeg := congrArg (fun u : K[X] × K[X] => u.2.natDegree) h
      have htail := (minors_monic_degree tail).2.2.2
      change tail.minors.1.natDegree = (1 : K[X]).natDegree at hdeg
      rw [(minors_monic_degree tail).2.2.1, natDegree_one] at hdeg
      omega
    | cons e f next =>
      obtain ⟨hd, ht⟩ := hp
      obtain ⟨hf, hn⟩ := hq
      have step₁ := euclidean_step c d tail hd
      have step₂ := euclidean_step e f next hf
      dsimp only at step₁ step₂
      rw [h] at step₁
      have hc := congrArg (fun u : K[X] => u.coeff 0) (step₁.1.symm.trans step₂.1)
      have hce : c = e := by simpa using hc
      have hdf := step₁.2.1.symm.trans step₂.2.1
      have hnext : tail.minors = next.minors :=
        Prod.ext (congrArg Prod.snd h) (step₁.2.2.symm.trans step₂.2.2)
      rw [hce, hdf, ih ht hn hnext]

variable {V : Type*}

/-- Read the physical diagonal at each occurrence and keep the edge between
consecutive runs. An endpoint and an interior occurrence may differ in diagonal. -/
def ofRuns (edge : V → V → K) (first : V) (c : K) :
    List (V × K) → ContinuantPath K
  | [] => .last c
  | (v, a) :: rest => .cons c (edge first v) (ofRuns edge v a rest)

omit [Field K] in
/-- A fixed-predecessor edge decoder recovers the literal run word from the
ordered path and the paid first run. It need not separate different predecessors. -/
theorem runs_eq_of_path_eq (edge : V → V → K)
    (hinj : ∀ v, Function.Injective (edge v)) (v : V) {c c' : K}
    {xs ys : List (V × K)} (h : ofRuns edge v c xs = ofRuns edge v c' ys) :
    c = c' ∧ xs = ys := by
  induction xs generalizing v c c' ys with
  | nil =>
    cases ys with
    | nil => exact ⟨ContinuantPath.last.inj h, rfl⟩
    | cons u us => simp [ofRuns] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [ofRuns] at h
    | cons y ys =>
      obtain ⟨hc, he, ht⟩ := ContinuantPath.cons.inj h
      have hxy := hinj v he
      rw [← hxy] at ht
      obtain ⟨ha, htail⟩ := ih x.1 ht
      exact ⟨hc, by rw [show x = y from Prod.ext hxy ha, htail]⟩

/-- At a paid directed first run, the full polynomial and oriented endpoint
minor recover the entire run word through fixed-predecessor faithfulness. -/
theorem runs_eq_of_minors_eq (edge : V → V → K) (hinj : ∀ v, Function.Injective (edge v))
    (v : V) {c c' : K} {xs ys : List (V × K)}
    (hx : (ofRuns edge v c xs).EdgesNonzero) (hy : (ofRuns edge v c' ys).EdgesNonzero)
    (h : (ofRuns edge v c xs).minors = (ofRuns edge v c' ys).minors) :
    c = c' ∧ xs = ys :=
  runs_eq_of_path_eq edge hinj v (eq_of_minors_eq hx hy h)

/-- The two right-end deletions retain the same physical diagonals and joins.
On a singleton the right-deleted interval is empty and the two-end deletion
is zero, the boundary convention for the continuant recurrence. -/
noncomputable def rightMinors : ContinuantPath K → K[X] × K[X]
  | .last _ => (1, 0)
  | .cons c d tail =>
      let u := tail.rightMinors
      ((X - C c) * u.1 + C d * u.2, u.1)

private theorem rightMinors_degree (p : ContinuantPath K) :
    p.rightMinors.1.Monic ∧ p.rightMinors.1.natDegree + 1 = p.length ∧
      p.rightMinors.2.natDegree ≤ p.length - 2 := by
  induction p with
  | last c => simp [rightMinors, length]
  | cons c d p ih =>
    obtain ⟨hm, hd, hb⟩ := ih
    have hT := (monic_X_sub_C c).mul hm
    have ht : ((X - C c) * p.rightMinors.1).natDegree = p.length := by
      rw [natDegree_mul (monic_X_sub_C c).ne_zero hm.ne_zero, natDegree_X_sub_C, Nat.add_comm, hd]
    have hrem := natDegree_C_mul_le d p.rightMinors.2
    have hlt : (C d * p.rightMinors.2).natDegree < ((X - C c) * p.rightMinors.1).natDegree := by
      have hp : 0 < p.length := by cases p <;> simp [length]
      omega
    change ((X - C c) * p.rightMinors.1 + C d * p.rightMinors.2).Monic ∧
      ((X - C c) * p.rightMinors.1 + C d * p.rightMinors.2).natDegree + 1 = p.length + 1 ∧
      p.rightMinors.1.natDegree ≤ p.length + 1 - 2
    exact ⟨hT.add_of_left (degree_lt_degree hlt), by
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, ht], by omega⟩

/-- The interior continuant is monic and all three weighted proper minors
are strictly below its degree, even at the one-vertex interior boundary. -/
theorem endpoint_expansion_degrees (p : ContinuantPath K) (l r : K) :
    p.minors.1.Monic ∧ 0 < p.minors.1.natDegree ∧
      (C l * p.minors.2).natDegree < p.minors.1.natDegree ∧
      (C r * p.rightMinors.1).natDegree < p.minors.1.natDegree ∧
      (C l * C r * p.rightMinors.2).natDegree < p.minors.1.natDegree := by
  obtain ⟨hm, _, hq, hq'⟩ := minors_monic_degree p
  obtain ⟨_, hR, hRR⟩ := rightMinors_degree p
  have hA := natDegree_C_mul_le l p.minors.2
  have hB := natDegree_C_mul_le r p.rightMinors.1
  have hE := natDegree_C_mul_le (l * r) p.rightMinors.2
  rw [map_mul] at hE
  exact ⟨hm, by omega, by omega, by omega, by omega⟩

/-- The signed product of all inherited edges in the interval. -/
def signedEdges : ContinuantPath K → K
  | .last _ => 1
  | .cons _ d tail => -d * tail.signedEdges

/-- The four complete endpoint minors have a constant determinant, with the
sign fixed by the positive remainder in the path recurrence. -/
theorem endpoint_minor_identity (p : ContinuantPath K) :
    p.minors.2 * p.rightMinors.1 - p.minors.1 * p.rightMinors.2 = C p.signedEdges := by
  induction p with
  | last c => simp [minors, rightMinors, signedEdges]
  | cons c d p ih =>
    change p.minors.1 * ((X - C c) * p.rightMinors.1 + C d * p.rightMinors.2) -
      ((X - C c) * p.minors.1 + C d * p.minors.2) * p.rightMinors.1 =
      C (-d * p.signedEdges)
    rw [map_mul, map_neg, ← ih]
    ring

/-- Append a vertex with the original edge and terminal diagonal. -/
def snoc (p : ContinuantPath K) (d c : K) : ContinuantPath K :=
  match p with
  | .last x => .cons x d (.last c)
  | .cons x e tail => .cons x e (tail.snoc d c)

/-- Expanding both suffix minors at the appended endpoint keeps all the
inherited diagonal and edge weights on the original interval. -/
theorem minors_snoc (p : ContinuantPath K) (d c : K) :
    (p.snoc d c).minors.1 = (X - C c) * p.minors.1 + C d * p.rightMinors.1 ∧
    (p.snoc d c).minors.2 = (X - C c) * p.minors.2 + C d * p.rightMinors.2 := by
  induction p with
  | last x => simp [snoc, minors, rightMinors, mul_comm]
  | cons x e p ih =>
    obtain ⟨h₁, h₂⟩ := ih
    constructor
    · simp only [snoc, minors, rightMinors, h₁, h₂]
      ring
    · exact h₁

/-- Deleting the appended last vertex restores the original interval and
its original first-deleted minor, with all edge weights inherited. -/
theorem rightMinors_snoc (p : ContinuantPath K) (d c : K) :
    (p.snoc d c).rightMinors = p.minors := by
  induction p with
  | last x => simp [snoc, rightMinors, minors]
  | cons x e p ih => simp only [snoc, rightMinors, minors, ih]

/-- A constant difference of two weighted one-end minors of an interval
with at least two vertices forces their boundary edge weights to agree. -/
theorem boundary_edges_eq_of_constant (p : ContinuantPath K) (l r : K)
    (hlen : 2 ≤ p.length)
    (h : (C r * p.rightMinors.1 - C l * p.minors.2).natDegree = 0) : l = r := by
  obtain ⟨_, hl, _, hld⟩ := minors_monic_degree p
  obtain ⟨hr, hrd, _⟩ := rightMinors_degree p
  have hd : p.rightMinors.1.natDegree = p.minors.2.natDegree := by omega
  have hzero : (C r * p.rightMinors.1 - C l * p.minors.2).coeff p.minors.2.natDegree = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, ← hd, hr.coeff_natDegree, hd, hl.coeff_natDegree,
    mul_one, mul_one, sub_eq_zero] at hzero
  exact hzero.symm

/-- In constant resonance, the observed full interior and weighted boundary
sum determine both edge weights. This is the common edge used at the next shell. -/
theorem common_resonant_boundary_edges [CharZero K] {p q : ContinuantPath K} {l r l' r' : K}
    (hp : 2 ≤ p.length) (hQ : p.minors.1 = q.minors.1)
    (hs : C l * p.minors.2 + C r * p.rightMinors.1 =
      C l' * q.minors.2 + C r' * q.rightMinors.1)
    (hc : (C r * p.rightMinors.1 - C l * p.minors.2).natDegree = 0)
    (hc' : (C r' * q.rightMinors.1 - C l' * q.minors.2).natDegree = 0) :
    l = r ∧ l' = r' ∧ l = l' := by
  obtain ⟨_, hp₂, hp₁, hpD⟩ := minors_monic_degree p
  obtain ⟨_, hq₂, hq₁, hqD⟩ := minors_monic_degree q
  obtain ⟨hpR, hpRD, _⟩ := rightMinors_degree p
  obtain ⟨hqR, hqRD, _⟩ := rightMinors_degree q
  have hlen : p.length = q.length := hp₁.symm.trans ((congrArg natDegree hQ).trans hq₁)
  have hr := boundary_edges_eq_of_constant p l r hp hc
  have hr' := boundary_edges_eq_of_constant q l' r' (hlen ▸ hp) hc'
  have hd₁ : p.minors.2.natDegree = p.rightMinors.1.natDegree := by omega
  have hd₂ : p.minors.2.natDegree = q.minors.2.natDegree := by omega
  have hd₃ : p.minors.2.natDegree = q.rightMinors.1.natDegree := by omega
  have hh := congrArg (fun P : K[X] => P.coeff p.minors.2.natDegree) hs
  simp only [coeff_add, coeff_C_mul] at hh
  rw [show p.minors.2.coeff p.minors.2.natDegree = 1 from hp₂.coeff_natDegree,
    show p.rightMinors.1.coeff p.minors.2.natDegree = 1 from hd₁.symm ▸ hpR.coeff_natDegree,
    show q.minors.2.coeff p.minors.2.natDegree = 1 from hd₂.symm ▸ hq₂.coeff_natDegree,
    show q.rightMinors.1.coeff p.minors.2.natDegree = 1 from hd₃.symm ▸ hqR.coeff_natDegree,
    mul_one, mul_one, mul_one, mul_one, ← hr, ← hr'] at hh
  rw [← two_mul, ← two_mul] at hh
  exact ⟨hr, hr', mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) hh⟩

/-- The full two-end expansion and the inherited first-deleted minor. This
is the coefficient supplier once the two actual endpoint diagonals are
expressed in one common cap coordinate. -/
theorem endpoint_expansion (p : ContinuantPath K) (l r u v : K) :
    let Q := p.minors.1
    let A := C l * p.minors.2
    let B := C r * p.rightMinors.1
    let E := C l * C r * p.rightMinors.2
    let N := (cons u l (p.snoc r v)).minors
    N.1 = (X - C u) * (X - C v) * Q + (X - C v) * A + (X - C u) * B + E ∧
    N.2 = (X - C v) * Q + B ∧
    A * B - Q * E = C (l * r * p.signedEdges) := by
  have h := minors_snoc p r v
  change (X - C u) * (p.snoc r v).minors.1 + C l * (p.snoc r v).minors.2 = _ ∧
      (p.snoc r v).minors.1 = _ ∧ _ at *
  constructor
  · rw [h.1, h.2]
    ring
  · refine ⟨h.1, ?_⟩
    rw [map_mul, map_mul, ← endpoint_minor_identity p]
    ring

/-- Shrink one reflected shell with its common boundary edge `w`.
The old full interior, weighted sum and double-end observation determine
the corresponding three observations at the next interval. Constancy of
the weighted difference survives even though that difference is not read. -/
theorem resonant_shell_step {p q : ContinuantPath K} {l r l' r' b w : K}
    (hw : w ≠ 0)
    (h : let P := cons b l (p.snoc r b)
         let Q := cons b l' (q.snoc r' b)
         P.minors.1 = Q.minors.1 ∧
         C w * P.minors.2 + C w * P.rightMinors.1 =
           C w * Q.minors.2 + C w * Q.rightMinors.1 ∧
         C w * C w * P.rightMinors.2 = C w * C w * Q.rightMinors.2 ∧
         (C w * P.rightMinors.1 - C w * P.minors.2).natDegree = 0 ∧
         (C w * Q.rightMinors.1 - C w * Q.minors.2).natDegree = 0) :
    p.minors.1 = q.minors.1 ∧
    C l * p.minors.2 + C r * p.rightMinors.1 =
      C l' * q.minors.2 + C r' * q.rightMinors.1 ∧
    C l * C r * p.rightMinors.2 = C l' * C r' * q.rightMinors.2 ∧
    (C r * p.rightMinors.1 - C l * p.minors.2).natDegree = 0 ∧
    (C r' * q.rightMinors.1 - C l' * q.minors.2).natDegree = 0 := by
  obtain ⟨hwhole, hsum, hprod, hconst, hconst'⟩ := h
  let P := cons b l (p.snoc r b)
  let Q := cons b l' (q.snoc r' b)
  have p₂ : P.minors.2 = (X - C b) * p.minors.1 + C r * p.rightMinors.1 :=
    (minors_snoc p r b).1
  have q₂ : Q.minors.2 = (X - C b) * q.minors.1 + C r' * q.rightMinors.1 :=
    (minors_snoc q r' b).1
  have pR : P.rightMinors.1 = (X - C b) * p.minors.1 + C l * p.minors.2 := by
    change (X - C b) * (p.snoc r b).rightMinors.1 + C l * (p.snoc r b).rightMinors.2 = _
    rw [rightMinors_snoc]
  have qR : Q.rightMinors.1 = (X - C b) * q.minors.1 + C l' * q.minors.2 := by
    change (X - C b) * (q.snoc r' b).rightMinors.1 + C l' * (q.snoc r' b).rightMinors.2 = _
    rw [rightMinors_snoc]
  have pRR : P.rightMinors.2 = p.minors.1 := congrArg Prod.fst (rightMinors_snoc p r b)
  have qRR : Q.rightMinors.2 = q.minors.1 := congrArg Prod.fst (rightMinors_snoc q r' b)
  have hw₀ : (C w : K[X]) ≠ 0 := (map_ne_zero_iff C C_injective).2 hw
  have he : p.minors.1 = q.minors.1 := by
    change C w * C w * P.rightMinors.2 = C w * C w * Q.rightMinors.2 at hprod
    rw [pRR, qRR] at hprod
    exact mul_left_cancel₀ (mul_ne_zero hw₀ hw₀) hprod
  have hS : C l * p.minors.2 + C r * p.rightMinors.1 =
      C l' * q.minors.2 + C r' * q.rightMinors.1 := by
    change C w * P.minors.2 + C w * P.rightMinors.1 =
      C w * Q.minors.2 + C w * Q.rightMinors.1 at hsum
    rw [p₂, pR, q₂, qR, he] at hsum
    apply mul_left_cancel₀ hw₀
    linear_combination hsum
  have hE : C l * C r * p.rightMinors.2 = C l' * C r' * q.rightMinors.2 := by
    have e₁ := (endpoint_expansion p l r b b).1
    have e₂ := (endpoint_expansion q l' r' b b).1
    change P.minors.1 = Q.minors.1 at hwhole
    rw [show P.minors.1 = _ from e₁, show Q.minors.1 = _ from e₂, he] at hwhole
    linear_combination hwhole - (X - C b) * hS
  refine ⟨he, hS, hE, ?_, ?_⟩
  · change (C w * P.rightMinors.1 - C w * P.minors.2).natDegree = 0 at hconst
    rw [pR, p₂] at hconst
    have hh : C w * ((X - C b) * p.minors.1 + C l * p.minors.2) -
        C w * ((X - C b) * p.minors.1 + C r * p.rightMinors.1) =
        -(C w * (C r * p.rightMinors.1 - C l * p.minors.2)) := by ring
    rw [hh, natDegree_neg, natDegree_C_mul hw] at hconst
    exact hconst
  · change (C w * Q.rightMinors.1 - C w * Q.minors.2).natDegree = 0 at hconst'
    rw [qR, q₂] at hconst'
    have hh : C w * ((X - C b) * q.minors.1 + C l' * q.minors.2) -
        C w * ((X - C b) * q.minors.1 + C r' * q.rightMinors.1) =
        -(C w * (C r' * q.rightMinors.1 - C l' * q.minors.2)) := by ring
    rw [hh, natDegree_neg, natDegree_C_mul hw] at hconst'
    exact hconst'

end ContinuantPath
end SkewAreaInduction
