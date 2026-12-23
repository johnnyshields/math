/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Finest
import SkewRibbonCoarsenings.LiteralFactor
import SkewRibbonCoarsenings.TriangleIdentity
import SkewRibbonCoarsenings.Seam

/-!
# Terminal residues: auxiliary facts

Formalizes `shields-2026-skew-ribbon-cuts.tex`, section `sec:residues` (the proof of
`thm:positions`(ii)): the reflected sums `eq:reflected-sums`, the reflection `eq:reflection` of the
births, the divisibility of the births by a common inner weight, and the criterion that a weight
`e` is a common inner weight.

Depends on `SkewRibbonCuts.Unit` (the unit discrepancy) through the criterion for a birth.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-! ### Residues along a path -/

/-- A path whose edge distances are multiples of `e` preserves the residue modulo `e`. -/
lemma reach_modEq {A : Finset ℕ} {e t x y : ℕ} (hA : ∀ d ∈ A, e ∣ d) (h : Reach A t x y) :
    x ≡ y [MOD e] := by
  induction h with
  | refl => exact Nat.ModEq.refl _
  | @tail b c _ hstep ih =>
    obtain ⟨_, _, d, hd, hd'⟩ := hstep
    obtain ⟨k, hk⟩ := hA d hd
    refine ih.trans ?_
    subst hk
    rcases hd' with h | h
    · rw [← h]
      exact (Nat.add_mul_mod_self_left b e k).symm
    · rw [← h]
      exact Nat.add_mul_mod_self_left c e k

/-! ### The reflected sums -/

/-- `eq:reflected-sums`, at the midpoint: the individual bits agree. -/
lemma mid_eq {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {i : ℕ} (h0 : 0 < i) (h2 : 2 * i = n) : (i ∈ P ↔ i ∈ Q) := by
  have hn : 0 < n := by omega
  have h := mult_eq_of_G_eq hn hP hQ hG {i, i}
  rw [mult_two hP h0 h0 (by omega), mult_two hQ h0 h0 (by omega)] at h
  simp only [ite_true] at h
  by_cases hp : i ∈ P <;> by_cases hq : i ∈ Q <;> simp [hp, hq] at h ⊢

/-- `eq:reflected-sums`: `P_i + P_{n-i} = Q_i + Q_{n-i}`, in the form that a switch has a
complementary switch. -/
lemma switch_compl {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {i : ℕ} (h0 : 0 < i) (hi : i < n) (hs : ¬ (i ∈ P ↔ i ∈ Q)) :
    ¬ (n - i ∈ P ↔ n - i ∈ Q) := by
  have hn : 0 < n := by omega
  have h2 : 2 * i ≠ n := fun h => hs (mid_eq hP hQ hG h0 h)
  have h := mult_eq_of_G_eq hn hP hQ hG {i, n - i}
  rw [mult_two hP h0 (by omega) (by omega), mult_two hQ h0 (by omega) (by omega)] at h
  have hne : i ≠ n - i := by omega
  simp only [hne, ite_false] at h
  by_cases hp : i ∈ P <;> by_cases hq : i ∈ Q <;> by_cases hp' : n - i ∈ P <;>
    by_cases hq' : n - i ∈ Q <;> simp_all

/-! ### Births and inner weights -/

/-- Equal ribbons have no births. -/
lemma births_self (P : Finset ℕ) (t : ℕ) : births P P t = ∅ := by
  induction t with
  | zero => exact births_zero _ _
  | succ t ih =>
    rw [births]
    split_ifs with hc
    · exfalso
      obtain ⟨-, h | ⟨s, hs, -⟩⟩ := hc
      · tauto
      · rw [ih] at hs
        simp at hs
    · exact ih

/-- The bits of both words off the `e`-grid agree, and the bits of `P` repeat modulo `e` off the
grid. -/
structure InnerBits (n : ℕ) (P Q : Finset ℕ) (e : ℕ) : Prop where
  agree : ∀ x, 0 < x → x < n → ¬ e ∣ x → (x ∈ P ↔ x ∈ Q)
  const : ∀ x y, 0 < x → x < n → 0 < y → y < n → x ≡ y [MOD e] → ¬ e ∣ x → (x ∈ P ↔ y ∈ P)

/-- Every birth is divisible by a weight `e` whose bits repeat (`thm:positions`(ii), converse
part): off the `e`-grid the words agree and repeat, so neither test of a birth applies. -/
lemma births_dvd {n : ℕ} {P Q : Finset ℕ} {e : ℕ} (hb : InnerBits n P Q e) :
    ∀ t, t < n → ∀ s ∈ births P Q t, e ∣ s := by
  intro t
  induction t with
  | zero => intro _ s hs; rw [births_zero] at hs; simp at hs
  | succ t ih =>
    intro htn s hs
    rcases mem_births_succ hs with rfl | hs'
    · by_contra hnd
      obtain ⟨-, h⟩ := mem_births_succ_iff.1 hs
      rcases h with h | ⟨s', hs', h⟩
      · exact hnd (by
          by_contra hh
          have := hb.agree (t + 1) (by omega) htn hh
          tauto)
      · have hs'd := ih (by omega) s' hs'
        have hs1 := (births_subset hs').1
        have hs2 := (births_subset hs').2
        have hmod : t + 1 - s' ≡ t + 1 [MOD e] := by
          obtain ⟨k, hk⟩ := hs'd
          have : t + 1 = (t + 1 - s') + e * k := by omega
          conv_rhs => rw [this]
          exact (Nat.add_mul_mod_self_left _ _ _).symm
        have := hb.const (t + 1 - s') (t + 1) (by omega) (by omega) (by omega) htn hmod
          (fun hd => hnd (by
            obtain ⟨k, hk⟩ := hs'd
            obtain ⟨l, hl⟩ := hd
            exact ⟨k + l, by rw [Nat.mul_add]; omega⟩))
        tauto
    · exact ih (by omega) s hs'

/-! ### Common inner weights as bit conditions -/

/-- A common inner weight is a divisor `e` of `n` with `InnerBits`. -/
lemma commonInner_iff {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q) {e : ℕ}
    (he : 0 < e) (hen : e ∣ n) : CommonInner n P Q e ↔ InnerBits n P Q e := by
  obtain ⟨m, hm⟩ := hen
  have hmn : n / e = m := by rw [hm]; exact Nat.mul_div_cancel_left _ he
  constructor
  · rintro ⟨-, -, A, A', E, hA, hA', hE, hPE, hQE⟩
    rw [hmn] at hPE hQE
    have hmem : ∀ x, 0 < x → x < n → ¬ e ∣ x → ∀ S A₀, S = compCuts m A₀ e E →
        (x ∈ S ↔ x % e ∈ E) := by
      intro x hx hxn hnd S A₀ hS
      rw [hS]
      exact mem_compCuts_of_not_dvd he hE hnd (by rw [hm] at hxn; linarith)
    refine ⟨fun x hx hxn hnd => ?_, fun x y hx hxn hy hyn hxy hnd => ?_⟩
    · rw [hmem x hx hxn hnd P A hPE, hmem x hx hxn hnd Q A' hQE]
    · have hnd' : ¬ e ∣ y := fun h => hnd (by
        have : y % e = 0 := Nat.mod_eq_zero_of_dvd h
        exact Nat.dvd_of_mod_eq_zero (by rw [hxy]; exact this))
      rw [hmem x hx hxn hnd P A hPE, hmem y hy hyn hnd' P A hPE, hxy]
  · intro hb
    refine ⟨he, ⟨m, hm⟩, ?_⟩
    rw [hmn]
    classical
    have hPn : ∀ x ∈ P, 0 < x ∧ x < n := fun x hx => Finset.mem_Ioo.mp (hP hx)
    have hQn : ∀ x ∈ Q, 0 < x ∧ x < n := fun x hx => Finset.mem_Ioo.mp (hQ hx)
    have hQc : ∀ x y, 0 < x → x < n → 0 < y → y < n → x ≡ y [MOD e] → ¬ e ∣ x →
        (x ∈ Q ↔ y ∈ Q) := by
      intro x y hx hxn hy hyn hxy hnd
      have hnd' : ¬ e ∣ y := fun h => hnd (by
        have : y % e = 0 := Nat.mod_eq_zero_of_dvd h
        exact Nat.dvd_of_mod_eq_zero (by rw [hxy]; exact this))
      rw [← hb.agree x hx hxn hnd, ← hb.agree y hy hyn hnd']
      exact hb.const x y hx hxn hy hyn hxy hnd
    refine ⟨(Finset.Ioo 0 m).filter (fun y => e * y ∈ P), (Finset.Ioo 0 m).filter
      (fun y => e * y ∈ Q), (Finset.Ioo 0 e).filter (· ∈ P), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact (Finset.mem_filter.mp hx).1
    · intro x hx; exact (Finset.mem_filter.mp hx).1
    · intro x hx; exact (Finset.mem_filter.mp hx).1
    · ext x
      rw [mem_compCuts]
      constructor
      · intro hx
        obtain ⟨hx0, hxn⟩ := hPn x hx
        by_cases hd : e ∣ x
        · obtain ⟨y, rfl⟩ := hd
          refine Or.inl ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hx⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos y with rfl | h
            · simp at hx0
            · exact h
          · rw [hm] at hxn; exact lt_of_mul_lt_mul_left hxn (Nat.zero_le _)
        · refine Or.inr ⟨x / e, ?_, x % e, ?_, Nat.div_add_mod' x e⟩
          · exact (Nat.div_lt_iff_lt_mul he).mpr (by rw [hm] at hxn; linarith)
          · have hr0 : 0 < x % e := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
            have hre : x % e < e := Nat.mod_lt _ he
            have hrn : x % e < n := by
              have := Nat.mod_le x e
              omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hr0, hre⟩, ?_⟩
            have hrd : ¬ e ∣ x % e := fun h => by
              have : x % e % e = 0 := Nat.mod_eq_zero_of_dvd h
              rw [Nat.mod_mod] at this
              exact hd (Nat.dvd_of_mod_eq_zero this)
            exact (hb.const x (x % e) hx0 hxn hr0 hrn (Nat.mod_modEq x e).symm hd).mp hx
      · rintro (⟨y, hy, rfl⟩ | ⟨j, hj, r, hr, rfl⟩)
        · exact (Finset.mem_filter.mp hy).2
        · obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
          obtain ⟨hr3, hr4⟩ := Finset.mem_Ioo.mp hr1
          have hnd : ¬ e ∣ r := fun h => by
            have := Nat.le_of_dvd hr3 h
            omega
          have hjn : j * e + r < n := by
            rw [hm]
            calc j * e + r < j * e + e := by omega
              _ = (j + 1) * e := by ring
              _ ≤ m * e := Nat.mul_le_mul_right _ hj
              _ = e * m := Nat.mul_comm _ _
          have hmod : r ≡ j * e + r [MOD e] := by
            change r % e = (j * e + r) % e
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left]
          exact (hb.const r (j * e + r) hr3 (by omega) (by omega) hjn hmod hnd).mp hr2
    · ext x
      rw [mem_compCuts]
      constructor
      · intro hx
        obtain ⟨hx0, hxn⟩ := hQn x hx
        by_cases hd : e ∣ x
        · obtain ⟨y, rfl⟩ := hd
          refine Or.inl ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hx⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos y with rfl | h
            · simp at hx0
            · exact h
          · rw [hm] at hxn; exact lt_of_mul_lt_mul_left hxn (Nat.zero_le _)
        · refine Or.inr ⟨x / e, ?_, x % e, ?_, Nat.div_add_mod' x e⟩
          · exact (Nat.div_lt_iff_lt_mul he).mpr (by rw [hm] at hxn; linarith)
          · have hr0 : 0 < x % e := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
            have hre : x % e < e := Nat.mod_lt _ he
            have hrn : x % e < n := by
              have := Nat.mod_le x e
              omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hr0, hre⟩, ?_⟩
            have hrd : ¬ e ∣ x % e := fun h => by
              have : x % e % e = 0 := Nat.mod_eq_zero_of_dvd h
              rw [Nat.mod_mod] at this
              exact hd (Nat.dvd_of_mod_eq_zero this)
            exact (hb.const x (x % e) hx0 hxn hr0 hrn (Nat.mod_modEq x e).symm hd).mp
              ((hb.agree x hx0 hxn hd).mpr hx)
      · rintro (⟨y, hy, rfl⟩ | ⟨j, hj, r, hr, rfl⟩)
        · exact (Finset.mem_filter.mp hy).2
        · obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
          obtain ⟨hr3, hr4⟩ := Finset.mem_Ioo.mp hr1
          have hnd : ¬ e ∣ r := fun h => by
            have := Nat.le_of_dvd hr3 h
            omega
          have hjn : j * e + r < n := by
            rw [hm]
            calc j * e + r < j * e + e := by omega
              _ = (j + 1) * e := by ring
              _ ≤ m * e := Nat.mul_le_mul_right _ hj
              _ = e * m := Nat.mul_comm _ _
          have hmod : r ≡ j * e + r [MOD e] := by
            change r % e = (j * e + r) % e
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left]
          have hrn : r < n := by omega
          have hrP : r ∈ Q := (hb.agree r hr3 hrn hnd).mp hr2
          exact (hQc r (j * e + r) hr3 hrn (by omega) hjn hmod hnd).mp hrP

/-! ### The criterion for a birth and the reflection of the births -/

lemma births_succ_of_mem {P Q : Finset ℕ} {t : ℕ} (h : t + 1 ∈ births P Q (t + 1)) :
    births P Q (t + 1) = insert (t + 1) (births P Q t) := by
  rw [births, ite_eq_left (mem_births_succ_iff.1 h)]

lemma births_succ_of_not_mem {P Q : Finset ℕ} {t : ℕ} (h : t + 1 ∉ births P Q (t + 1)) :
    births P Q (t + 1) = births P Q t := by
  rw [births, ite_eq_right]
  exact fun h' => h (mem_births_succ_iff.2 h')

open Classical in
/-- At a stage `t < n`, `t` is a birth exactly when some union of components of `H_t^-` has
unequal context polynomials (`lem:unit` with `eq:bridge`, and balance of the contexts). -/
lemma birth_iff_ctx {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {t : ℕ} (ht1 : 1 ≤ t) (htn : t < n) :
    t ∈ births P Q t ↔
      ∃ K, IsClosed (births P Q (t - 1)) t K ∧ ctxPoly n P t K ≠ ctxPoly n Q t K := by
  constructor
  · intro hb
    have ht' : t ∉ births P Q (t - 1) := fun h => by
      have := (births_subset h).2
      omega
    have hclosed := isClosed_component (births P Q (t - 1)) t 0
    refine ⟨_, hclosed, fun heq => ?_⟩
    have hbr := bridge hP hQ hG htn hclosed
    rw [heq] at hbr
    have hjoin := add_left_cancel hbr
    have hu := unit_discrepancy hb (a := 0) (Nat.zero_le _)
    have hr : Reach (births P Q (t - 1)) t 0 0 := Relation.ReflTransGen.refl
    rw [ite_eq_left hr, hjoin, sub_self] at hu
    rcases birthData_eps hb with h | h <;> omega
  · rintro ⟨K, hK, hne⟩
    by_contra hnb
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hb := births_succ_of_not_mem hnb
    apply hne
    refine ctx_balanced hP hQ hG htn ?_
    rw [hb]
    simpa using hK

/-- Reflecting a union of components. -/
lemma isClosed_reflect {A : Finset ℕ} {t : ℕ} {K : Finset ℕ} (hK : IsClosed A t K) :
    IsClosed A t (K.image (t - ·)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have := hK.1 ha
    simp only [Finset.mem_range] at this ⊢
    omega
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hat : a ≤ t := by
      have := hK.1 ha
      simp only [Finset.mem_range] at this
      omega
    have h := reach_reflect (by omega) hy hxy
    rw [show t - (t - a) = a by omega] at h
    exact Finset.mem_image.mpr ⟨t - y, hK.2 a ha (t - y) (by omega) h, by omega⟩

/-- The contexts of the turned ribbon over `K` are the contexts over the reflected set. -/
lemma ctx_reflect {n : ℕ} {P : Finset ℕ} (hP : IsCutSet n P) {t : ℕ} {K : Finset ℕ}
    (hK : K ⊆ range (t + 1)) :
    ctxPoly n (revCuts n P) t K = ctxPoly n P t (K.image (t - ·)) := by
  unfold ctxPoly
  have hKt : ∀ a ∈ K, a ≤ t := fun a ha => by
    have := hK ha
    simp only [Finset.mem_range] at this
    omega
  rw [revCuts_revCuts hP, Finset.sum_image]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [show t - (t - a) = a by have := hKt a ha; omega, mul_comm]
  · intro x hx y hy hxy
    have := hKt x hx
    have := hKt y hy
    simp only at hxy
    omega

/-- Unequal contexts of the turned ribbons give unequal contexts of the ribbons, on a reflected
union of components. -/
lemma ctx_ne_reflect {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    {A : Finset ℕ} {t : ℕ} {K : Finset ℕ} (hK : IsClosed A t K)
    (hne : ctxPoly n (revCuts n P) t K ≠ ctxPoly n (revCuts n Q) t K) :
    ∃ K', IsClosed A t K' ∧ ctxPoly n P t K' ≠ ctxPoly n Q t K' := by
  refine ⟨K.image (t - ·), isClosed_reflect hK, ?_⟩
  rwa [ctx_reflect hP hK.1, ctx_reflect hQ hK.1] at hne

/-- `eq:reflection`: the births of the turned pair are those of the pair. -/
theorem births_reflect {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) :
    ∀ t, t < n → births (revCuts n P) (revCuts n Q) t = births P Q t := by
  intro t
  induction t with
  | zero => intro _; rw [births_zero, births_zero]
  | succ t ih =>
    intro htn
    have ih' := ih (by omega)
    have hP' := revCuts_isCutSet hP
    have hQ' := revCuts_isCutSet hQ
    have hG' : G n (revCuts n P) = G n (revCuts n Q) := by
      rw [G_revCuts n P hP, G_revCuts n Q hQ]; exact hG
    have key : t + 1 ∈ births (revCuts n P) (revCuts n Q) (t + 1) ↔ t + 1 ∈ births P Q (t + 1) := by
      rw [birth_iff_ctx hP' hQ' hG' (by omega) htn, birth_iff_ctx hP hQ hG (by omega) htn]
      simp only [Nat.add_sub_cancel, ih']
      constructor
      · rintro ⟨K, hK, hne⟩
        exact ctx_ne_reflect hP hQ hK hne
      · rintro ⟨K, hK, hne⟩
        refine ctx_ne_reflect hP' hQ' hK ?_
        rwa [revCuts_revCuts hP, revCuts_revCuts hQ]
    by_cases hb : t + 1 ∈ births P Q (t + 1)
    · rw [births_succ_of_mem hb, births_succ_of_mem (key.mpr hb), ih']
    · rw [births_succ_of_not_mem hb, births_succ_of_not_mem (fun h => hb (key.mp h)), ih']

/-- The common inner weights of `F, H` are closed under the least common multiple. -/
lemma commonInner_lcm {N : ℕ} {F H : Finset ℕ} (hF : IsCutSet N F) (hH : IsCutSet N H) {u v : ℕ}
    (hu : CommonInner N F H u) (hv : CommonInner N F H v) : CommonInner N F H (Nat.lcm u v) := by
  have hl0 : 0 < Nat.lcm u v := Nat.lcm_pos hu.1 hv.1
  have hlN : Nat.lcm u v ∣ N := Nat.lcm_dvd hu.2.1 hv.2.1
  rw [commonInner_iff hF hH hl0 hlN]
  have hu' := (commonInner_iff hF hH hu.1 hu.2.1).1 hu
  have hv' := (commonInner_iff hF hH hv.1 hv.2.1).1 hv
  refine ⟨fun x hx hxn hnd => ?_, fun x y hx hxn hy hyn hxy hnd => ?_⟩
  · by_cases h1 : u ∣ x
    · have h2 : ¬ v ∣ x := fun h2 => hnd (Nat.lcm_dvd h1 h2)
      exact hv'.agree x hx hxn h2
    · exact hu'.agree x hx hxn h1
  · have hxu : x ≡ y [MOD u] := Nat.ModEq.of_dvd (Nat.dvd_lcm_left u v) hxy
    have hxv : x ≡ y [MOD v] := Nat.ModEq.of_dvd (Nat.dvd_lcm_right u v) hxy
    by_cases h1 : u ∣ x
    · have h2 : ¬ v ∣ x := fun h2 => hnd (Nat.lcm_dvd h1 h2)
      exact hv'.const x y hx hxn hy hyn hxv h2
    · exact hu'.const x y hx hxn hy hyn hxu h1

end SkewRibbonCuts
