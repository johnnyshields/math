/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Bridge
import SkewRibbonCuts.UnitMark

/-!
# The unit discrepancy at a birth

Formalizes `shields-2026-skew-ribbon-cuts.tex`, subsection `subsec:exceptions` (`eq:birth`,
`lem:unit`).

`birthData P Q t = (M_t, ε_t)` is the exterior and the sign of a birth `t`, by the recursion of
`eq:birth`: `(M_t, ε_t) = ({t}, [t ∈ P] - [t ∈ Q])` in case (a), and
`(M_s ⊔ {t - s}, (2 [t ∈ P] - 1) ε_s)`
with `s` the least earlier birth with `P_{t-s} ≠ P_t` in case (b).  At the exterior `M_t` the
pairs `J_P(K)` and `J_Q(K)` differ by `-ε_t` on the component `K_0` of `0` in `H_t^-` and by `ε_t`
on the component `K_t` of `t`, and agree on every other component.

The proof is by strong induction on the birth `t`.  In case (a) the exterior `{t}` forces one arm to
be empty.  In case (b) the part `u = t - s` of `M_t = M_s ⊔ {u}` occurs once, so the coefficient at
`M_t` is the coefficient at `M_s` of the derivative `dU u` of the product; this splits the pairs by
the arm that carries `u`, and the arm with `u` second is the arm with `u` first after the
interchange `a ↦ t - a` (`sum_comp_reflect`).  The pairs with `u` marked in the first arm are
indexed by the weight `k` of the tail after `u` (`tailSum`): for `k ≥ 1` the weighted exchange on
the smaller graph `H_{s-k}` equates the counts for `[P, Q]` and `[Q, P]` (`tailSum_cancel`), and the
tail of weight `0` is the unit discrepancy at the earlier birth `s` (`tailSum_zero`).

Sorry-free.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

open Classical in
/-- The data `(M_t, ε_t)` of `eq:birth`, by recursion with fuel (the least witness `s` of case (b)
is smaller than `t`). -/
noncomputable def birthDataAux (P Q : Finset ℕ) : ℕ → ℕ → Multiset ℕ × ℤ
  | 0, t => ({t}, 0)
  | f + 1, t =>
    if (t ∈ P ↔ t ∉ Q) then ({t}, (if t ∈ P then 1 else 0) - (if t ∈ Q then 1 else 0))
    else
      let s := sInf {s | s ∈ births P Q (t - 1) ∧ (t - s ∈ P ↔ t ∉ P)}
      ((birthDataAux P Q f s).1 + {t - s},
        (2 * (if t ∈ P then 1 else 0) - 1) * (birthDataAux P Q f s).2)

/-- The data `(M_t, ε_t)` of a birth `t`. -/
noncomputable def birthData (P Q : Finset ℕ) (t : ℕ) : Multiset ℕ × ℤ := birthDataAux P Q t t

/-! ### The recursion of `birthData` -/

lemma not_mem_births_pred {P Q : Finset ℕ} {t : ℕ} :
    t ∈ births P Q t → t ∉ births P Q (t - 1) := fun _ h => by
  have := births_subset h
  omega

lemma births_birth_pos {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) : 1 ≤ t :=
  (births_subset ht).1

/-- A birth at `t` is a birth at its own stage: the births up to `t'` that are at most `s`
are births at `s`. -/
lemma mem_births_self {P Q : Finset ℕ} {s t : ℕ} (h : s ∈ births P Q t) : s ∈ births P Q s :=
  (mem_births_iff_le (births_subset h).2).2 ⟨h, le_rfl⟩

/-- The test of `births` at a birth: either the words differ at `t` (case (a)) or there is an
earlier birth `s` with `P_{t-s} ≠ P_t` (case (b)). -/
lemma birth_cases {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) :
    ((t ∈ P ↔ t ∉ Q) ∨ ∃ s ∈ births P Q (t - 1), (t - s ∈ P ↔ t ∉ P)) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by have := births_birth_pos ht; omega⟩
  simpa using (mem_births_succ_iff.1 ht).2

lemma birth_not_reach' {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) :
    ¬ Reach (births P Q (t - 1)) t 0 t := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by have := births_birth_pos ht; omega⟩
  simpa using (mem_births_succ_iff.1 ht).1

/-- A birth `t` is a position of `births P Q t` not already in `births P Q (t - 1)`: then `0` and
`t` lie in different components of `H_t^-`. -/
lemma birth_not_reach {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t)
    (_ht' : t ∉ births P Q (t - 1)) : ¬ Reach (births P Q (t - 1)) t 0 t :=
  birth_not_reach' ht

open Classical in
/-- The least witness of case (b). -/
lemma exists_least_witness {P Q : Finset ℕ} {t : ℕ}
    (h : ∃ s ∈ births P Q (t - 1), (t - s ∈ P ↔ t ∉ P)) :
    ∃ s, s ∈ births P Q (t - 1) ∧ (t - s ∈ P ↔ t ∉ P) ∧
      (∀ s' ∈ births P Q (t - 1), (t - s' ∈ P ↔ t ∉ P) → s ≤ s') ∧
      s = sInf {s | s ∈ births P Q (t - 1) ∧ (t - s ∈ P ↔ t ∉ P)} := by
  have hne : {s | s ∈ births P Q (t - 1) ∧ (t - s ∈ P ↔ t ∉ P)}.Nonempty := by
    obtain ⟨s, hs, hw⟩ := h
    exact ⟨s, hs, hw⟩
  refine ⟨_, (Nat.sInf_mem hne).1, (Nat.sInf_mem hne).2, fun s' hs' hw' => Nat.sInf_le ⟨hs', hw'⟩,
    rfl⟩

open Classical in
lemma birthDataAux_fuel {P Q : Finset ℕ} :
    ∀ t, t ∈ births P Q t → ∀ f f', t ≤ f → t ≤ f' →
      birthDataAux P Q f t = birthDataAux P Q f' t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht f f' hf hf'
    have ht1 := births_birth_pos ht
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
    simp only [birthDataAux]
    by_cases ha : (t ∈ P ↔ t ∉ Q)
    · simp [ha]
    · simp only [ha, ite_false]
      have hw := (birth_cases ht).resolve_left ha
      obtain ⟨s, hs, _, _, hseq⟩ := exists_least_witness hw
      rw [← hseq]
      have hst := births_subset hs
      have := ih s (by omega) (mem_births_self hs) g g' (by omega) (by omega)
      rw [this]

open Classical in
/-- Case (a) of `eq:birth`. -/
lemma birthData_a {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) (ha : t ∈ P ↔ t ∉ Q) :
    birthData P Q t = ({t}, (if t ∈ P then 1 else 0) - (if t ∈ Q then 1 else 0)) := by
  have ht1 := births_birth_pos ht
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  unfold birthData
  simp only [birthDataAux]
  simp [ha]

open Classical in
/-- Case (b) of `eq:birth`. -/
lemma birthData_b {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) (ha : ¬ (t ∈ P ↔ t ∉ Q)) :
    ∃ s, s ∈ births P Q (t - 1) ∧ (t - s ∈ P ↔ t ∉ P) ∧
      (∀ s' ∈ births P Q (t - 1), (t - s' ∈ P ↔ t ∉ P) → s ≤ s') ∧
      birthData P Q t = ((birthData P Q s).1 + {t - s},
        (2 * (if t ∈ P then 1 else 0) - 1) * (birthData P Q s).2) := by
  have ht1 := births_birth_pos ht
  have hw := (birth_cases ht).resolve_left ha
  obtain ⟨s, hs, hws, hleast, hseq⟩ := exists_least_witness hw
  refine ⟨s, hs, hws, hleast, ?_⟩
  have hst := births_subset hs
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hfuel : birthDataAux P Q n s = birthData P Q s := by
    unfold birthData
    exact birthDataAux_fuel s (mem_births_self hs) _ _ (by omega) le_rfl
  unfold birthData
  simp only [birthDataAux]
  simp only [ha, ite_false]
  rw [← hseq, hfuel]
  rfl

/-- `ε_t = ±1` at a birth. -/
lemma birthData_eps {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) :
    (birthData P Q t).2 = 1 ∨ (birthData P Q t).2 = -1 := by
  classical
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ha : (t ∈ P ↔ t ∉ Q)
    · rw [birthData_a ht ha]
      by_cases hP : t ∈ P
      · have hQ : t ∉ Q := ha.1 hP
        simp [hP, hQ]
      · have hQ : t ∈ Q := by by_contra h; exact hP (ha.2 h)
        simp [hP, hQ]
    · obtain ⟨s, hs, _, _, hd⟩ := birthData_b ht ha
      have hst := births_subset hs
      have hih := ih s (by omega) (mem_births_self hs)
      rw [hd]
      by_cases hP : t ∈ P
      · simp only [hP, ite_true]
        rcases hih with h | h <;> simp [h]
      · simp only [hP, ite_false]
        rcases hih with h | h <;> simp [h]


/-- The total of the exterior `M_t` is `t`. -/
lemma birthData_sum {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) :
    (birthData P Q t).1.sum = t := by
  classical
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ha : (t ∈ P ↔ t ∉ Q)
    · rw [birthData_a ht ha]; simp
    · obtain ⟨s, hs, _, _, hd⟩ := birthData_b ht ha
      have hst := births_subset hs
      rw [hd]
      simp only [Multiset.sum_add, Multiset.sum_singleton]
      rw [ih s (by omega) (mem_births_self hs)]
      omega

/-! ### Subset sums of the exterior -/

lemma multiset_le_add_single {M N : Multiset ℕ} {u : ℕ} (h : N ≤ M + {u}) :
    N ≤ M ∨ ∃ N', N = N' + {u} ∧ N' ≤ M := by
  by_cases hu : u ∈ N
  · right
    refine ⟨N.erase u, (erase_add_single hu).symm, ?_⟩
    have : N.erase u + {u} ≤ M + {u} := by rwa [erase_add_single hu]
    exact (Multiset.add_le_add_iff_right).1 this
  · left
    rw [Multiset.le_iff_count] at h ⊢
    intro a
    have := h a
    rw [Multiset.count_add, Multiset.count_singleton] at this
    by_cases ha : a = u
    · subst ha
      rw [Multiset.count_eq_zero_of_notMem hu]
      exact Nat.zero_le _
    · rw [ite_eq_right ha, add_zero] at this
      exact this

lemma sum_le_of_le {M N : Multiset ℕ} (h : N ≤ M) : N.sum ≤ M.sum := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.1 h
  simp

/-- Every subset sum of `M_t` is joined to `0` in `H_t`. -/
lemma birthData_reach {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) :
    ∀ N ≤ (birthData P Q t).1, Reach (births P Q t) t 0 N.sum := by
  classical
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have h0t : Reach (births P Q t) t 0 t :=
      Relation.ReflTransGen.single ⟨by omega, le_refl _, t, ht, Or.inl (by omega)⟩
    by_cases ha : (t ∈ P ↔ t ∉ Q)
    · rw [birthData_a ht ha]
      intro N hN
      rcases Multiset.le_singleton.1 hN with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · simpa using h0t
    · obtain ⟨s, hs, _, _, hd⟩ := birthData_b ht ha
      have hst := births_subset hs
      have hsb := mem_births_self hs
      have ihs := ih s (by omega) hsb
      have hmono : ∀ a b, Reach (births P Q s) s a b → Reach (births P Q t) t a b :=
        fun a b h => reach_mono (births_mono (by omega)) (by omega) h
      rw [hd]
      intro N hN
      rcases multiset_le_add_single hN with hN | ⟨N', rfl, hN'⟩
      · exact hmono _ _ (ihs N hN)
      · obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.1 hN'
        have hsum : (birthData P Q s).1.sum = s := birthData_sum hsb
        have hCs : C.sum = s - N'.sum := by
          have : (birthData P Q s).1.sum = N'.sum + C.sum := by rw [hC]; simp
          omega
        have hle : N'.sum ≤ s := by rw [← hsum]; exact sum_le_of_le hN'
        have hC0 : Reach (births P Q s) s 0 C.sum :=
          ihs C (by rw [hC]; exact le_add_self)
        have hrefl := reach_reflect (by omega) (by omega) (hmono _ _ hC0)
        rw [hCs, show t - 0 = t by omega,
          show t - (s - N'.sum) = N'.sum + (t - s) by omega] at hrefl
        simp only [Multiset.sum_add, Multiset.sum_singleton]
        exact reach_trans h0t hrefl

/-! ### Case (b): the graph `H_t^-` around a birth -/

/-- The data of a birth `t` of case (b): the words agree at `t` and `s` is the least earlier birth
with `P_{t-s} ≠ P_t`. -/
structure BirthB (P Q : Finset ℕ) (t s : ℕ) : Prop where
  birth : t ∈ births P Q t
  eq : (t ∈ P ↔ t ∈ Q)
  mem : s ∈ births P Q (t - 1)
  wit : (t - s ∈ P ↔ t ∉ P)
  least : ∀ s' ∈ births P Q (t - 1), (t - s' ∈ P ↔ t ∉ P) → s ≤ s'

namespace BirthB

variable {P Q : Finset ℕ} {t s : ℕ}

lemma s_pos (B : BirthB P Q t s) : 1 ≤ s := (births_subset B.mem).1

lemma s_le (B : BirthB P Q t s) : s ≤ t - 1 := (births_subset B.mem).2

/-- `s` is a birth at its own stage. -/
lemma s_birth (B : BirthB P Q t s) : s ∈ births P Q s := mem_births_self B.mem

/-- `0` and `t` lie in different components of `H_t^-`. -/
lemma not_reach (B : BirthB P Q t s) : ¬ Reach (births P Q (t - 1)) t 0 t :=
  birth_not_reach' B.birth

lemma reach_t0 (B : BirthB P Q t s) {z : ℕ} (hz : Reach (births P Q (t - 1)) t t z) :
    ¬ Reach (births P Q (t - 1)) t 0 z :=
  fun h => B.not_reach (reach_trans h (reach_symm hz))

/-- The words agree on the component of `t` in `H_t^-`. -/
lemma bits_eq (B : BirthB P Q t s) {z : ℕ} (hz : Reach (births P Q (t - 1)) t t z) :
    (z ∈ P ↔ z ∈ Q) := by
  by_cases hzt : z = t
  · subst hzt; exact B.eq
  have hzle : z ≤ t - 1 := by
    have := (reach_le hz (Ne.symm hzt)).2
    omega
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact B.reach_t0 hz Relation.ReflTransGen.refl
  have hn : ¬ Reach (births P Q (t - 1)) (t - 1) 0 z := fun h =>
    B.reach_t0 hz (reach_mono (Finset.Subset.refl _) (by omega) h)
  exact (hcp_births P Q (t - 1) (t - 1) le_rfl z z (by omega) hzle hzle hn
    Relation.ReflTransGen.refl).2

/-- The bit of `P` is constant along an edge shorter than `s` inside the component of `t`. -/
lemma bit_edge (B : BirthB P Q t s) {x y d : ℕ} (hd : d ∈ births P Q (t - 1)) (hds : d < s)
    (hx : Reach (births P Q (t - 1)) t t x) (hy : y ≤ t) (hxy : x + d = y ∨ y + d = x) :
    (x ∈ P ↔ y ∈ P) := by
  have hdpos := (births_subset hd).1
  have hyK : Reach (births P Q (t - 1)) t t y :=
    hx.tail ⟨(reach_le' hx le_rfl), hy, d, hd, hxy⟩
  have hxt : x ≤ t := reach_le' hx le_rfl
  by_cases hyt : y = t
  · subst hyt
    have hx' : x = y - d := by omega
    subst hx'
    have := B.least d hd
    by_contra hne
    exact absurd (this (by tauto)) (by omega)
  by_cases hxt' : x = t
  · subst hxt'
    have hy' : y = x - d := by omega
    subst hy'
    have := B.least d hd
    by_contra hne
    exact absurd (this (by tauto)) (by omega)
  have hxle : x ≤ t - 1 := by omega
  have hyle : y ≤ t - 1 := by omega
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact B.reach_t0 hx Relation.ReflTransGen.refl
  have hn : ¬ Reach (births P Q (t - 1)) (t - 1) 0 x := fun h =>
    B.reach_t0 hx (reach_mono (Finset.Subset.refl _) (by omega) h)
  exact (hcp_key P Q (t - 1) x (by omega) hxle hn).2 y ⟨hxle, hyle, d, hd, hxy⟩

/-- Bits of `P` are constant along a path translated into the component of `t`. -/
lemma bit_path (B : BirthB P Q t s) {A' : Finset ℕ} (hA' : ∀ d ∈ A', d ∈ births P Q (t - 1) ∧ d < s)
    {t' c x y : ℕ} (hle : t' + c ≤ t) (h : Reach A' t' x y)
    (hx : Reach (births P Q (t - 1)) t t (x + c)) :
    (x + c ∈ P ↔ y + c ∈ P) ∧ Reach (births P Q (t - 1)) t t (y + c) := by
  induction h with
  | refl => exact ⟨Iff.rfl, hx⟩
  | @tail b e _ hcb ih =>
    obtain ⟨hb, he, d, hd, hbe⟩ := hcb
    have hxy : (b + c) + d = e + c ∨ (e + c) + d = b + c := by omega
    have hedge := B.bit_edge (hA' d hd).1 (hA' d hd).2 ih.2 (by omega) hxy
    exact ⟨ih.1.trans hedge, ih.2.tail ⟨by omega, by omega, d, (hA' d hd).1, hxy⟩⟩

lemma sum_Ms (B : BirthB P Q t s) : (birthData P Q s).1.sum = s := birthData_sum B.s_birth

/-- The subset sums of `M_s` are joined to `0` in `H_t^-`. -/
lemma reach_sub0 (B : BirthB P Q t s) {N : Multiset ℕ} (hN : N ≤ (birthData P Q s).1) :
    Reach (births P Q (t - 1)) t 0 N.sum := by
  have := birthData_reach B.s_birth N hN
  have hs := B.s_le
  exact reach_mono (births_mono hs) (by omega) this

/-- Adding the new part `t - s` to a subset sum of `M_s` gives a point joined to `t` in `H_t^-`. -/
lemma reach_subt (B : BirthB P Q t s) {N : Multiset ℕ} (hN : N ≤ (birthData P Q s).1) :
    Reach (births P Q (t - 1)) t t (N.sum + (t - s)) := by
  obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.1 hN
  have hsum := B.sum_Ms
  have hCs : C.sum = s - N.sum := by
    have : (birthData P Q s).1.sum = N.sum + C.sum := by rw [hC]; simp
    omega
  have hle : N.sum ≤ s := by rw [← hsum]; exact sum_le_of_le hN
  have hC0 : Reach (births P Q (t - 1)) t 0 C.sum :=
    B.reach_sub0 (by rw [hC]; exact le_add_self)
  have hs := B.s_le
  have hrefl := reach_reflect (by omega) (by omega) hC0
  rw [hCs, show t - 0 = t by omega, show t - (s - N.sum) = N.sum + (t - s) by omega] at hrefl
  exact hrefl

/-- The new part `t - s` does not occur in `M_s`. -/
lemma new_part_not_mem (B : BirthB P Q t s) : (t - s) ∉ (birthData P Q s).1 := by
  intro h
  have h1 := B.reach_sub0 (N := {t - s}) (Multiset.singleton_le.2 h)
  have h2 := B.reach_subt (N := 0) (Multiset.zero_le _)
  simp only [Multiset.sum_singleton, Multiset.sum_zero, zero_add] at h1 h2
  exact B.not_reach (reach_trans h1 (reach_symm h2))

end BirthB

/-! ### Marking the new part -/

/-- The coefficient at `M` of the pairs `[X, Y]` of total `t` with first weight `a`, the part
`u` marked and removed in the first arm. -/
noncomputable def mark1 (u : ℕ) (M : Multiset ℕ) (X Y : Finset ℕ) (t a : ℕ) : ℕ :=
  (dU u (prefPoly X a) * prefPoly Y (t - a)).coeff M

/-- The coefficient of a pair `[X, Y]` of total `t` with first weight `a` at `M + {u}`, where `M`
has no part `u`, is the sum of the markings in the two arms. -/
lemma coeff_join_mark {u : ℕ} {M : Multiset ℕ} (hu : u ∉ M) (X Y : Finset ℕ) {t a : ℕ}
    (ha : a ≤ t) :
    (prefPoly X a * prefPoly Y (t - a)).coeff (M + {u}) =
      mark1 u M X Y t a + mark1 u M Y X t (t - a) := by
  rw [← coeff_dU u _ hu, dU_mul, AddMonoidAlgebra.coeff_add]
  unfold mark1
  rw [Nat.sub_sub_self ha, mul_comm (dU u (prefPoly Y (t - a))) (prefPoly X a)]
  rfl

lemma mark1_ne_zero {u : ℕ} {M : Multiset ℕ} (hu : u ∉ M) {X Y : Finset ℕ} {t a : ℕ}
    (h : mark1 u M X Y t a ≠ 0) : ∃ N ≤ M, a = N.sum + u := by
  obtain ⟨m1, m2, hs, h1, _⟩ := exists_split_of_coeff_mul h
  have hm1 : m1 ≤ M := hs ▸ le_add_right le_rfl
  have hum1 : u ∉ m1 := fun hh => hu (Multiset.mem_of_le hm1 hh)
  rw [coeff_dU u _ hum1] at h1
  have := sum_of_coeff_prefPoly X a _ h1
  simp only [Multiset.sum_add, Multiset.sum_singleton] at this
  exact ⟨m1, hm1, by omega⟩

/-! ### Summing over a component and its reflection -/

open Classical in
/-- The sum of `δ`, supported on the component of `t`, over the component of `a0`. -/
lemma sum_comp_eq {A : Finset ℕ} {t : ℕ} (δ : ℕ → ℤ) (hδ : ∀ a, δ a ≠ 0 → Reach A t t a) (a0 : ℕ) :
    ∑ a ∈ (range (t + 1)).filter (fun b => Reach A t a0 b), δ a =
      if Reach A t a0 t then ∑ a ∈ range (t + 1), δ a else 0 := by
  by_cases h : Reach A t a0 t
  · rw [ite_eq_left h]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => ?_
    by_contra hne
    apply hna
    rw [Finset.mem_filter]
    exact ⟨ha, reach_trans h (hδ a hne)⟩
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_filter] at ha
    by_contra hne
    exact h (reach_trans ha.2 (reach_symm (hδ a hne)))

open Classical in
/-- The difference of the sums of `δ` over a component and of `δ` composed with the reflection over
the same component. -/
lemma sum_comp_reflect {A : Finset ℕ} {t : ℕ} (δ : ℕ → ℤ) (hδ : ∀ a, δ a ≠ 0 → Reach A t t a)
    (hnot : ¬ Reach A t 0 t) {a0 : ℕ} (h0 : a0 ≤ t) :
    (∑ a ∈ (range (t + 1)).filter (fun b => Reach A t a0 b), δ a) -
        ∑ a ∈ (range (t + 1)).filter (fun b => Reach A t a0 b), δ (t - a) =
      if Reach A t a0 0 then -(∑ a ∈ range (t + 1), δ a)
      else if Reach A t a0 t then ∑ a ∈ range (t + 1), δ a else 0 := by
  have hS2 : ∑ a ∈ (range (t + 1)).filter (fun b => Reach A t a0 b), δ (t - a) =
      ∑ b ∈ (range (t + 1)).filter (fun b => Reach A t (t - a0) b), δ b := by
    refine Finset.sum_nbij' (fun a => t - a) (fun b => t - b) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
      exact ⟨by omega, reach_reflect h0 (by omega) ha.2⟩
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
      have := reach_reflect (by omega : t - a0 ≤ t) (by omega : b ≤ t) hb.2
      rw [Nat.sub_sub_self h0] at this
      exact ⟨by omega, this⟩
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      omega
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_range] at hb
      omega
    · intro a _; rfl
  rw [hS2, sum_comp_eq δ hδ a0, sum_comp_eq δ hδ (t - a0)]
  have hiff : Reach A t (t - a0) t ↔ Reach A t a0 0 := by
    constructor
    · intro h
      have := reach_reflect (by omega : t - a0 ≤ t) le_rfl h
      rwa [Nat.sub_sub_self h0, Nat.sub_self] at this
    · intro h
      have := reach_reflect h0 (Nat.zero_le _) h
      rwa [Nat.sub_zero] at this
  rw [if_congr hiff rfl rfl]
  by_cases h1 : Reach A t a0 0
  · have h2 : ¬ Reach A t a0 t := fun h => hnot (reach_trans (reach_symm h1) h)
    simp [h1, h2]
  · by_cases h2 : Reach A t a0 t <;> simp [h1, h2]

/-! ### The marked sum, by the weight `k` of the tail -/

/-- The pairs `(A, B)` of total `r` on `(X, Y)` followed by the stop at `y + u` and a tail of weight
`k` on `X` read from `y + u`, with `y` the weight of `A`. -/
noncomputable def tailSum (X Y : Finset ℕ) (u r k : ℕ) : Poly :=
  ∑ y ∈ range (r + 1), prefPoly X y * tailPoly (· ∈ X) (y + u) k * prefPoly Y (r - y)

lemma coeff_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Poly) (M : Multiset ℕ) :
    (∑ i ∈ s, f i).coeff M = ∑ i ∈ s, (f i).coeff M := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

lemma sum_mark1 (X Y : Finset ℕ) {s u t : ℕ} (hu : 1 ≤ u) (ht : t = s + u) (M : Multiset ℕ) :
    ∑ a ∈ range (t + 1), mark1 u M X Y t a =
      ∑ k ∈ range (s + 1), (tailSum X Y u (s - k) k).coeff M := by
  classical
  unfold mark1
  rw [← coeff_sum_poly]
  have h1 : ∀ a ∈ range (t + 1), dU u (prefPoly X a) * prefPoly Y (t - a) =
      ∑ x ∈ range (a + 1 - u), prefPoly X x * tailPoly (· ∈ X) (x + u) (a - u - x) *
        prefPoly Y (t - a) := by
    intro a _
    rw [prefPoly_eq_pfx X a, dU_pfx hu, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [prefPoly_eq_pfx X x]
  rw [Finset.sum_congr rfl h1,
    sum_tri_reindex t u (fun y a => prefPoly X y * tailPoly (· ∈ X) (y + u) (a - u - y) *
      prefPoly Y (t - a))]
  have h2 : t + 1 - u = s + 1 := by omega
  rw [h2]
  have h3 : ∀ y ∈ range (s + 1), ∑ k ∈ range (s + 1 - y),
      prefPoly X y * tailPoly (· ∈ X) (y + u) (y + u + k - u - y) * prefPoly Y (t - (y + u + k)) =
      ∑ k ∈ range (s + 1 - y), prefPoly X y * tailPoly (· ∈ X) (y + u) k *
        prefPoly Y (s - y - k) := by
    intro y hy
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    have := Finset.mem_range.1 hy
    rw [show y + u + k - u - y = k by omega, show t - (y + u + k) = s - y - k by omega]
  rw [Finset.sum_congr rfl h3]
  rw [Finset.sum_comm' (t' := range (s + 1)) (s' := fun k => range (s + 1 - k))]
  · rw [coeff_sum_poly]
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold tailSum
    rw [show s + 1 - k = s - k + 1 by have := Finset.mem_range.1 hk; omega]
    refine congrArg (fun z : Poly => z.coeff M) (Finset.sum_congr rfl fun y _ => ?_)
    rw [Nat.sub_right_comm s y k]
  · intro y k
    simp only [Finset.mem_range]
    omega

namespace BirthB

variable {P Q : Finset ℕ} {t s : ℕ}

/-- A subset sum of the first part of a split of `M_s`, a subset sum of the second part, and the
new part `t - s` give a point of the component of `t` in `H_t^-`. -/
lemma reach_Kt (B : BirthB P Q t s) {N' NC : Multiset ℕ} (hsum : N' + NC = (birthData P Q s).1)
    {y v : ℕ} (hy : SubSum N' y) (hv : SubSum NC v) :
    Reach (births P Q (t - 1)) t t (y + (t - s) + v) := by
  obtain ⟨N1, hN1, rfl⟩ := hy
  obtain ⟨N2, hN2, rfl⟩ := hv
  have hle : N1 + N2 ≤ (birthData P Q s).1 := by
    rw [← hsum]; exact add_le_add hN1 hN2
  have := B.reach_subt hle
  rw [Multiset.sum_add] at this
  rwa [show N1.sum + N2.sum + (t - s) = N1.sum + (t - s) + N2.sum by omega] at this

lemma tail_agree (B : BirthB P Q t s) {N' NC : Multiset ℕ} (hsum : N' + NC = (birthData P Q s).1)
    {y k : ℕ} (hy : SubSum N' y) :
    (tailPoly (· ∈ P) (y + (t - s)) k).coeff NC = (tailPoly (· ∈ Q) (y + (t - s)) k).coeff NC := by
  refine tail_coeff_congr ?_ fun v _ _ hv => ?_
  · have := B.bits_eq (B.reach_Kt hsum hy (⟨0, Multiset.zero_le _, by simp⟩ : SubSum NC 0))
    simpa using this
  · exact B.bits_eq (B.reach_Kt hsum hy hv)

lemma tail_const (B : BirthB P Q t s) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ s) {N' NC : Multiset ℕ}
    (hsum : N' + NC = (birthData P Q s).1) {y y' : ℕ} (hy : SubSum N' y)
    (h : Reach (births P Q (s - k)) (s - k) y y') :
    (tailPoly (· ∈ P) (y + (t - s)) k).coeff NC = (tailPoly (· ∈ P) (y' + (t - s)) k).coeff NC := by
  have hs1 := B.s_pos
  have hsle := B.s_le
  have hA' : ∀ d ∈ births P Q (s - k), d ∈ births P Q (t - 1) ∧ d < s := by
    intro d hd
    exact ⟨births_mono (by omega) hd, by have := (births_subset hd).2; omega⟩
  have hpath : ∀ v, SubSum NC v → v ≤ k →
      (y + (t - s) + v ∈ P ↔ y' + (t - s) + v ∈ P) := by
    intro v hv hvk
    have hx := B.reach_Kt hsum hy hv
    have := (B.bit_path hA' (t' := s - k) (c := t - s + v) (x := y) (y := y') (by omega) h
      (by rwa [show y + (t - s + v) = y + (t - s) + v by omega])).1
    rwa [show y + (t - s + v) = y + (t - s) + v by omega,
      show y' + (t - s + v) = y' + (t - s) + v by omega] at this
  refine tail_coeff_congr ?_ fun v _ hv hsv => hpath v hsv hv
  simpa using hpath 0 ⟨0, Multiset.zero_le _, by simp⟩ (Nat.zero_le _)

/-- For a tail of positive weight `k`, the pairs of `[P, Q]` and `[Q, P]` followed by the tail
agree on the exterior `M_s`: the weighted exchange at the smaller graph `H_{s-k}`. -/
lemma tailSum_cancel (B : BirthB P Q t s) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ s) :
    (tailSum P Q (t - s) (s - k) k).coeff (birthData P Q s).1 =
      (tailSum Q P (t - s) (s - k) k).coeff (birthData P Q s).1 := by
  classical
  unfold tailSum
  rw [coeff_sum_poly, coeff_sum_poly]
  have e1 : ∀ (X Y : Finset ℕ) (y : ℕ), prefPoly X y * tailPoly (· ∈ X) (y + (t - s)) k *
      prefPoly Y (s - k - y) =
      tailPoly (· ∈ X) (y + (t - s)) k * (prefPoly X y * prefPoly Y (s - k - y)) := by
    intros; ring
  have key : ∀ f g : Poly, (f * g).coeff (birthData P Q s).1 =
      ∑ pr ∈ (Multiset.antidiagonal (birthData P Q s).1).toFinset,
        f.coeff pr.1 * g.coeff pr.2 := fun f g => coeff_mul_adiag f g _
  simp only [e1, key]
  rw [Finset.sum_comm, Finset.sum_comm (s := range (s - k + 1))]
  refine Finset.sum_congr rfl fun pr hpr => ?_
  have hsum : pr.1 + pr.2 = (birthData P Q s).1 := by
    simpa [Multiset.mem_antidiagonal] using hpr
  have hsum' : pr.2 + pr.1 = (birthData P Q s).1 := by rw [add_comm]; exact hsum
  exact weighted_exchange P Q (s - k) pr.2
    (fun y => (tailPoly (· ∈ P) (y + (t - s)) k).coeff pr.1)
    (fun y => (tailPoly (· ∈ Q) (y + (t - s)) k).coeff pr.1)
    (fun x y hx _ _ _ h => B.tail_const hk1 hk hsum' hx h)
    (fun x hx _ => B.tail_agree hsum' hx)

end BirthB

/-- A point joined to `0` in `H_s` is joined to `0` or to `s` in `H_s^-`. -/
lemma reach_births_cases {P Q : Finset ℕ} {s y : ℕ} (hs : s ∈ births P Q s)
    (h : Reach (births P Q s) s 0 y) :
    Reach (births P Q (s - 1)) s 0 y ∨ Reach (births P Q (s - 1)) s s y := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by have := births_birth_pos hs; omega⟩
  simp only [Nat.add_sub_cancel]
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b e _ hcb ih =>
    obtain ⟨hb, he, d, hd, hbe⟩ := hcb
    rcases mem_births_succ hd with rfl | hd'
    · rcases hbe with hbe | hbe
      · have hb0 : b = 0 := by omega
        have he1 : e = n + 1 := by omega
        subst hb0; subst he1
        exact Or.inr Relation.ReflTransGen.refl
      · have he0 : e = 0 := by omega
        subst he0
        exact Or.inl Relation.ReflTransGen.refl
    · have hadj : Adj (births P Q n) (n + 1) b e := ⟨hb, he, d, hd', hbe⟩
      rcases ih with h' | h'
      · exact Or.inl (h'.tail hadj)
      · exact Or.inr (h'.tail hadj)

namespace BirthB

variable {P Q : Finset ℕ} {t s : ℕ}

open Classical in
/-- The tail of weight `0` is the stop at `y + u`: the pairs of `[P, Q]` and `[Q, P]` of total `s`
differ on the exterior `M_s` by `ε_t`, by the unit discrepancy at `s`. -/
lemma tailSum_zero (B : BirthB P Q t s)
    (hIH : ∀ a ≤ s, ((joinPoly P Q s ((range (s + 1)).filter
            fun b => Reach (births P Q (s - 1)) s a b)).coeff (birthData P Q s).1 : ℤ) -
        ((joinPoly Q P s ((range (s + 1)).filter
            fun b => Reach (births P Q (s - 1)) s a b)).coeff (birthData P Q s).1 : ℤ) =
      if Reach (births P Q (s - 1)) s a 0 then -(birthData P Q s).2
      else if Reach (births P Q (s - 1)) s a s then (birthData P Q s).2 else 0) :
    ((tailSum P Q (t - s) s 0).coeff (birthData P Q s).1 : ℤ) -
      ((tailSum Q P (t - s) s 0).coeff (birthData P Q s).1 : ℤ) =
      (2 * (if t ∈ P then 1 else 0) - 1) * (birthData P Q s).2 := by
  set Ms := (birthData P Q s).1 with hMs
  set u := t - s with hu
  have hs1 := B.s_pos
  have hsle := B.s_le
  set fP : ℕ → ℕ := fun y => (prefPoly P y * prefPoly Q (s - y)).coeff Ms with hfP
  set fQ : ℕ → ℕ := fun y => (prefPoly Q y * prefPoly P (s - y)).coeff Ms with hfQ
  have hT : ∀ (X Y : Finset ℕ), (tailSum X Y u s 0).coeff Ms =
      ∑ y ∈ range (s + 1),
        if y + u ∈ X then (prefPoly X y * prefPoly Y (s - y)).coeff Ms else 0 := by
    intro X Y
    unfold tailSum
    rw [coeff_sum_poly]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [tailPoly_zero]
    by_cases h : y + u ∈ X
    · simp [h]
    · simp [h]
  rw [hT P Q, hT Q P]
  -- the sums over components
  have hK : ∀ a ≤ s, ∑ y ∈ (range (s + 1)).filter (fun b => Reach (births P Q (s - 1)) s a b),
      (((fP y : ℕ) : ℤ) - (fQ y : ℕ)) =
      if Reach (births P Q (s - 1)) s a 0 then -(birthData P Q s).2
      else if Reach (births P Q (s - 1)) s a s then (birthData P Q s).2 else 0 := by
    intro a ha
    rw [← hIH a ha]
    simp only [joinPoly, coeff_sum_poly, Nat.cast_sum, Finset.sum_sub_distrib]
    rfl
  have h0 := hK 0 (Nat.zero_le _)
  have hs' := hK s le_rfl
  have hnot : ¬ Reach (births P Q (s - 1)) s 0 s := birth_not_reach' B.s_birth
  have r00 : Reach (births P Q (s - 1)) s 0 0 := Relation.ReflTransGen.refl
  have rss : Reach (births P Q (s - 1)) s s s := Relation.ReflTransGen.refl
  rw [ite_eq_left r00] at h0
  rw [ite_eq_right (fun h => hnot (reach_symm h)), ite_eq_left rss] at hs'
  set β0 : ℤ := if u ∈ P then 1 else 0 with hβ0
  set βs : ℤ := if t ∈ P then 1 else 0 with hβs
  have hA' : ∀ d ∈ births P Q (s - 1), d ∈ births P Q (t - 1) ∧ d < s := by
    intro d hd
    exact ⟨births_mono (by omega) hd, by have := (births_subset hd).2; omega⟩
  have hpt : ∀ y ∈ range (s + 1),
      (((if y + u ∈ P then fP y else 0 : ℕ) : ℤ) - ((if y + u ∈ Q then fQ y else 0 : ℕ) : ℤ)) =
        (if Reach (births P Q (s - 1)) s 0 y then β0 * (((fP y : ℕ) : ℤ) - (fQ y : ℕ)) else 0) +
        (if Reach (births P Q (s - 1)) s s y then βs * (((fP y : ℕ) : ℤ) - (fQ y : ℕ)) else 0) := by
    intro y hy
    have hyle := Finset.mem_range.1 hy
    by_cases hrel : fP y ≠ 0 ∨ fQ y ≠ 0
    · obtain ⟨N', hN', hNy⟩ : SubSum Ms y := by
        rcases hrel with h | h
        · exact subSum_of_coeff_join P Q y (s - y) Ms h
        · exact subSum_of_coeff_join Q P y (s - y) Ms h
      have hKt : Reach (births P Q (t - 1)) t t (y + u) := by
        have := B.reach_subt hN'
        rwa [hNy] at this
      have hPQ : (y + u ∈ P ↔ y + u ∈ Q) := B.bits_eq hKt
      have hr := reach_births_cases B.s_birth (hNy ▸ birthData_reach B.s_birth N' hN')
      have hx0 : Reach (births P Q (t - 1)) t t (0 + u) := by
        have := B.reach_subt (N := 0) (Multiset.zero_le _)
        simpa using this
      have hQ' : ((if y + u ∈ Q then fQ y else 0 : ℕ) : ℤ) =
          (if y + u ∈ P then ((fQ y : ℕ) : ℤ) else 0) := by
        by_cases h : y + u ∈ P
        · simp [h, hPQ.1 h]
        · have : y + u ∉ Q := fun h' => h (hPQ.2 h')
          simp [h, this]
      rw [hQ']
      rcases hr with hr | hr
      · have hbit := (B.bit_path hA' (t' := s) (c := u) (x := 0) (y := y) (by omega) hr hx0).1
        have hns : ¬ Reach (births P Q (s - 1)) s s y :=
          fun h => hnot (reach_trans hr (reach_symm h))
        rw [ite_eq_left hr, ite_eq_right hns, add_zero]
        by_cases h : y + u ∈ P
        · have : u ∈ P := by simpa using hbit.2 h
          simp [h, hβ0, this]
        · have : u ∉ P := fun h' => h (hbit.1 (by simpa using h'))
          simp [h, hβ0, this]
      · have hbit := (B.bit_path hA' (t' := s) (c := u) (x := s) (y := y) (by omega) hr
          (by rw [show s + u = t by omega]; exact Relation.ReflTransGen.refl)).1
        have hn0 : ¬ Reach (births P Q (s - 1)) s 0 y :=
          fun h => hnot (reach_trans h (reach_symm hr))
        rw [ite_eq_right hn0, ite_eq_left hr, zero_add]
        rw [show s + u = t by omega] at hbit
        by_cases h : y + u ∈ P
        · have : t ∈ P := hbit.2 h
          simp [h, hβs, this]
        · have : t ∉ P := fun h' => h (hbit.1 h')
          simp [h, hβs, this]
    · rw [not_or, not_not, not_not] at hrel
      rw [hrel.1, hrel.2]
      simp
  calc ((∑ y ∈ range (s + 1), if y + u ∈ P then (prefPoly P y * prefPoly Q (s - y)).coeff Ms
          else 0 : ℕ) : ℤ) -
        ((∑ y ∈ range (s + 1), if y + u ∈ Q then (prefPoly Q y * prefPoly P (s - y)).coeff Ms
          else 0 : ℕ) : ℤ)
      = ∑ y ∈ range (s + 1), ((((if y + u ∈ P then fP y else 0 : ℕ)) : ℤ) -
          ((if y + u ∈ Q then fQ y else 0 : ℕ) : ℤ)) := by
        rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    _ = ∑ y ∈ range (s + 1),
          ((if Reach (births P Q (s - 1)) s 0 y then β0 * (((fP y : ℕ) : ℤ) - (fQ y : ℕ)) else 0) +
          (if Reach (births P Q (s - 1)) s s y then βs * (((fP y : ℕ) : ℤ) - (fQ y : ℕ)) else 0)) :=
        Finset.sum_congr rfl hpt
    _ = β0 * ∑ y ∈ (range (s + 1)).filter (fun b => Reach (births P Q (s - 1)) s 0 b),
          (((fP y : ℕ) : ℤ) - (fQ y : ℕ)) +
        βs * ∑ y ∈ (range (s + 1)).filter (fun b => Reach (births P Q (s - 1)) s s b),
          (((fP y : ℕ) : ℤ) - (fQ y : ℕ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
          Finset.mul_sum]
        simp only [mul_ite, mul_zero]
    _ = (2 * (if t ∈ P then 1 else 0) - 1) * (birthData P Q s).2 := by
        rw [h0, hs']
        by_cases ht : t ∈ P
        · have hu' : u ∉ P := fun h => by have := B.wit.1 h; exact this ht
          simp [hβ0, hβs, ht, hu']
        · have hu' : u ∈ P := B.wit.2 ht
          simp [hβ0, hβs, ht, hu']

open Classical in
/-- The sum over all first weights of the difference of the markings is `ε_t`. -/
lemma sum_delta (B : BirthB P Q t s)
    (hIH : ∀ a ≤ s, ((joinPoly P Q s ((range (s + 1)).filter
            fun b => Reach (births P Q (s - 1)) s a b)).coeff (birthData P Q s).1 : ℤ) -
        ((joinPoly Q P s ((range (s + 1)).filter
            fun b => Reach (births P Q (s - 1)) s a b)).coeff (birthData P Q s).1 : ℤ) =
      if Reach (births P Q (s - 1)) s a 0 then -(birthData P Q s).2
      else if Reach (births P Q (s - 1)) s a s then (birthData P Q s).2 else 0) :
    ∑ a ∈ range (t + 1), (((mark1 (t - s) (birthData P Q s).1 P Q t a : ℕ) : ℤ) -
        (mark1 (t - s) (birthData P Q s).1 Q P t a : ℕ)) =
      (2 * (if t ∈ P then 1 else 0) - 1) * (birthData P Q s).2 := by
  have hs1 := B.s_pos
  have hsle := B.s_le
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_mark1 P Q (s := s) (by omega) (by omega), sum_mark1 Q P (s := s) (by omega) (by omega),
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  have hrest : ∑ k ∈ range s, (((tailSum P Q (t - s) (s - (k + 1)) (k + 1)).coeff
      (birthData P Q s).1 : ℕ) - ((tailSum Q P (t - s) (s - (k + 1)) (k + 1)).coeff
      (birthData P Q s).1 : ℕ) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [B.tailSum_cancel (k := k + 1) (by omega) (by omega), sub_self]
  rw [hrest, zero_add, Nat.sub_zero]
  exact B.tailSum_zero hIH

open Classical in
/-- `lem:unit`, case (b), from the unit discrepancy at the earlier birth `s`. -/
lemma unit_b (B : BirthB P Q t s)
    (hIH : ∀ a ≤ s, ((joinPoly P Q s ((range (s + 1)).filter
            fun b => Reach (births P Q (s - 1)) s a b)).coeff (birthData P Q s).1 : ℤ) -
        ((joinPoly Q P s ((range (s + 1)).filter
            fun b => Reach (births P Q (s - 1)) s a b)).coeff (birthData P Q s).1 : ℤ) =
      if Reach (births P Q (s - 1)) s a 0 then -(birthData P Q s).2
      else if Reach (births P Q (s - 1)) s a s then (birthData P Q s).2 else 0)
    (hd : birthData P Q t = ((birthData P Q s).1 + {t - s},
      (2 * (if t ∈ P then 1 else 0) - 1) * (birthData P Q s).2)) {a : ℕ} (ha : a ≤ t) :
    ((joinPoly P Q t ((range (t + 1)).filter fun b => Reach (births P Q (t - 1)) t a b)).coeff
        (birthData P Q t).1 : ℤ) -
      ((joinPoly Q P t ((range (t + 1)).filter fun b => Reach (births P Q (t - 1)) t a b)).coeff
        (birthData P Q t).1 : ℤ) =
      if Reach (births P Q (t - 1)) t a 0 then -(birthData P Q t).2
      else if Reach (births P Q (t - 1)) t a t then (birthData P Q t).2 else 0 := by
  have hnu := B.new_part_not_mem
  set δ : ℕ → ℤ := fun b => (((mark1 (t - s) (birthData P Q s).1 P Q t b : ℕ) : ℤ) -
    (mark1 (t - s) (birthData P Q s).1 Q P t b : ℕ)) with hδ
  have hsupp : ∀ b, δ b ≠ 0 → Reach (births P Q (t - 1)) t t b := by
    intro b hb
    have : mark1 (t - s) (birthData P Q s).1 P Q t b ≠ 0 ∨
        mark1 (t - s) (birthData P Q s).1 Q P t b ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      apply hb
      simp only [hδ, h.1, h.2]; simp
    obtain ⟨N, hN, hb'⟩ : ∃ N ≤ (birthData P Q s).1, b = N.sum + (t - s) := by
      rcases this with h | h
      · exact mark1_ne_zero hnu h
      · exact mark1_ne_zero hnu h
    rw [hb']
    exact B.reach_subt hN
  have hE := B.sum_delta hIH
  have hred := sum_comp_reflect (A := births P Q (t - 1)) (t := t) δ hsupp B.not_reach ha
  rw [hE] at hred
  have hmain : ∀ (X Y : Finset ℕ), ∀ K : Finset ℕ, K ⊆ range (t + 1) →
      ((joinPoly X Y t K).coeff ((birthData P Q s).1 + {t - s}) : ℤ) =
        ∑ b ∈ K, (((mark1 (t - s) (birthData P Q s).1 X Y t b : ℕ) : ℤ) +
          (mark1 (t - s) (birthData P Q s).1 Y X t (t - b) : ℕ)) := by
    intro X Y K hK
    unfold joinPoly
    rw [coeff_sum_poly, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbt : b ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hK hb))
    rw [coeff_join_mark hnu X Y hbt]
    push_cast; ring
  have hKsub : (range (t + 1)).filter (fun b => Reach (births P Q (t - 1)) t a b) ⊆ range (t + 1) :=
    Finset.filter_subset _ _
  rw [hd]
  simp only []
  rw [hmain P Q _ hKsub, hmain Q P _ hKsub, ← Finset.sum_sub_distrib]
  have : ∀ b ∈ (range (t + 1)).filter (fun b => Reach (births P Q (t - 1)) t a b),
      ((((mark1 (t - s) (birthData P Q s).1 P Q t b : ℕ) : ℤ) +
          (mark1 (t - s) (birthData P Q s).1 Q P t (t - b) : ℕ)) -
        (((mark1 (t - s) (birthData P Q s).1 Q P t b : ℕ) : ℤ) +
          (mark1 (t - s) (birthData P Q s).1 P Q t (t - b) : ℕ))) = δ b - δ (t - b) := by
    intro b _
    simp only [hδ]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
  rw [hred]


end BirthB

/-! ### Case (a) -/

open Classical in
lemma coeff_pref_single (P : Finset ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (prefPoly P t).coeff {t} = if t ∈ P then 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [prefPoly_eq_pfx, pfx_succ]
  by_cases hμ : n + 1 ∈ P
  · rw [ite_eq_left (show (n + 1 ∈ P) from hμ)]
    rw [ite_eq_left hμ, coeff_sum_poly]
    rw [Finset.sum_eq_single 0]
    · rw [coeff_mul_part, pfx_zero]
      simp [AddMonoidAlgebra.one_def]
    · intro x hx hx0
      rw [coeff_mul_part, ite_eq_right]
      have := Finset.mem_range.1 hx
      simp only [Multiset.mem_singleton]
      omega
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [ite_eq_right hμ, ite_eq_right hμ]
    simp

lemma coeff_pair_single (X Y : Finset ℕ) {t b : ℕ} (ht : 1 ≤ t) (hb : b ≤ t) :
    (prefPoly X b * prefPoly Y (t - b)).coeff {t} =
      if b = 0 then (if t ∈ Y then 1 else 0)
        else if b = t then (if t ∈ X then 1 else 0) else 0 := by
  classical
  by_cases h0 : b = 0
  · subst h0
    have : prefPoly X 0 = 1 := by simp [prefPoly]
    rw [this, one_mul, Nat.sub_zero, coeff_pref_single Y ht, ite_eq_left rfl]
  by_cases hbt : b = t
  · subst hbt
    have : prefPoly Y (b - b) = 1 := by simp [prefPoly]
    rw [this, mul_one, coeff_pref_single X ht, ite_eq_right h0, ite_eq_left rfl]
  · rw [ite_eq_right h0, ite_eq_right hbt]
    by_contra hne
    obtain ⟨N', hN', hsum⟩ := subSum_of_coeff_join X Y b (t - b) {t} hne
    rcases Multiset.le_singleton.1 hN' with rfl | rfl
    · exact h0 (by simpa using hsum.symm)
    · exact hbt (by simpa using hsum.symm)

open Classical in
/-- `lem:unit`, case (a). -/
lemma unit_a {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) (ha : t ∈ P ↔ t ∉ Q) {a : ℕ}
    (_hat : a ≤ t) :
    ((joinPoly P Q t ((range (t + 1)).filter fun b => Reach (births P Q (t - 1)) t a b)).coeff
        (birthData P Q t).1 : ℤ) -
      ((joinPoly Q P t ((range (t + 1)).filter fun b => Reach (births P Q (t - 1)) t a b)).coeff
        (birthData P Q t).1 : ℤ) =
      if Reach (births P Q (t - 1)) t a 0 then -(birthData P Q t).2
      else if Reach (births P Q (t - 1)) t a t then (birthData P Q t).2 else 0 := by
  have ht1 := births_birth_pos ht
  have hnot := birth_not_reach' ht
  rw [birthData_a ht ha]
  simp only []
  have hmain : ∀ (X Y : Finset ℕ), ∀ K : Finset ℕ, K ⊆ range (t + 1) →
      ((joinPoly X Y t K).coeff {t} : ℤ) = ∑ b ∈ K, (((if b = 0 then (if t ∈ Y then 1 else 0)
        else if b = t then (if t ∈ X then 1 else 0) else 0 : ℕ)) : ℤ) := by
    intro X Y K hK
    unfold joinPoly
    rw [coeff_sum_poly, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbt : b ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hK hb))
    rw [coeff_pair_single X Y ht1 hbt]
  have hKsub : (range (t + 1)).filter (fun b => Reach (births P Q (t - 1)) t a b) ⊆ range (t + 1) :=
    Finset.filter_subset _ _
  rw [hmain P Q _ hKsub, hmain Q P _ hKsub, ← Finset.sum_sub_distrib]
  have hsplit : ∀ b ∈ (range (t + 1)).filter (fun b => Reach (births P Q (t - 1)) t a b),
      ((((if b = 0 then (if t ∈ Q then 1 else 0) else if b = t then (if t ∈ P then 1 else 0)
          else 0 : ℕ)) : ℤ) -
        (((if b = 0 then (if t ∈ P then 1 else 0) else if b = t then (if t ∈ Q then 1 else 0)
          else 0 : ℕ)) : ℤ)) =
      (if b = 0 then (-(((if t ∈ P then 1 else 0 : ℤ)) - (if t ∈ Q then 1 else 0))) else 0) +
      (if b = t then (((if t ∈ P then 1 else 0 : ℤ)) - (if t ∈ Q then 1 else 0)) else 0) := by
    intro b _
    have ht0 : t ≠ 0 := by omega
    by_cases h0 : b = 0
    · have : b ≠ t := by omega
      simp [h0, Ne.symm ht0]
    · by_cases hbt : b = t
      · simp [hbt, ht0]
      · simp [h0, hbt]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_range]
  have h0K : (0 < t + 1 ∧ Reach (births P Q (t - 1)) t a 0) ↔ Reach (births P Q (t - 1)) t a 0 :=
    ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have htK : (t < t + 1 ∧ Reach (births P Q (t - 1)) t a t) ↔ Reach (births P Q (t - 1)) t a t :=
    ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [if_congr h0K rfl rfl, if_congr htK rfl rfl]
  by_cases h1 : Reach (births P Q (t - 1)) t a 0
  · have h2 : ¬ Reach (births P Q (t - 1)) t a t := fun h => hnot (reach_trans (reach_symm h1) h)
    simp [h1, h2]
  · by_cases h2 : Reach (births P Q (t - 1)) t a t <;> simp [h1, h2]

open Classical in
/-- `lem:unit`: at the exterior `M_t`, the pairs `J_P(K)` and `J_Q(K)` of a component `K` of
`H_t^-` differ by `-ε_t` on the component of `0`, by `ε_t` on the component of `t`, and agree on
every other component.

  **Differs from the paper's route.** The paper matches the pairs by exchange and a case analysis
  on the position of `u`; here the coefficient at `M_t` is taken as a derivative in the part `u`,
  with the sum over the tail weight, and distinctness of the subset sums of `M_t` is not used. -/
theorem unit_discrepancy {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) {a : ℕ} (ha : a ≤ t) :
    ((joinPoly P Q t ((range (t + 1)).filter fun b => Reach (births P Q (t - 1)) t a b)).coeff
        (birthData P Q t).1 : ℤ) -
      ((joinPoly Q P t ((range (t + 1)).filter fun b => Reach (births P Q (t - 1)) t a b)).coeff
        (birthData P Q t).1 : ℤ) =
      if Reach (births P Q (t - 1)) t a 0 then -(birthData P Q t).2
      else if Reach (births P Q (t - 1)) t a t then (birthData P Q t).2 else 0 := by
  induction t using Nat.strong_induction_on generalizing a with
  | _ t ih =>
    by_cases hab : (t ∈ P ↔ t ∉ Q)
    · exact unit_a ht hab ha
    · obtain ⟨s, hs, hws, hleast, hd⟩ := birthData_b ht hab
      have hst := births_subset hs
      have B : BirthB P Q t s :=
        ⟨ht, by by_cases h : t ∈ P <;> by_cases h' : t ∈ Q <;> simp_all, hs, hws, hleast⟩
      exact B.unit_b (fun a' ha' => ih s (by omega) B.s_birth ha') hd ha

end SkewRibbonCuts
