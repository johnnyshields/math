/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Signal.Reduction
import SkewExistenceAyb.Algebra.LowestStatement

/-!
# The odd offsets of the common change of variable

`subsec:alternating` of `shields-2026-skew-existence-ayb.tex`.  The common changes of variable
compose to one substitution `z ↦ φ(z) = z + O(z^2)`.  `NoOddOffsetStatement` says that
`φ(z) / z` has no odd term of degree at most `N - m`.  It is equivalent to `OddRowsStatement`,
hence to `AlternatingSignalStatement`.  It is not proved here.
-/

namespace SkewExistenceAyb.Signal

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers Function
open PowerSeries (coeff X)

/-! ## Composing the changes of variable -/

/-- `φ = z + O(z^2)`. -/
def Tangent (φ : PowerSeries HField) : Prop :=
  PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1

private theorem powC_subst (φ : PowerSeries HField) {ψ : PowerSeries HField}
    (hψ : PowerSeries.constantCoeff ψ = 0) (i q : ℕ) :
    powC (φ.subst ψ) i q = ∑ p ∈ range (i + 1), powC ψ i p * powC φ p q := by
  have sub : PowerSeries.HasSubst ψ := PowerSeries.HasSubst.of_constantCoeff_zero' hψ
  rw [powC, ← PowerSeries.subst_pow sub, PowerSeries.coeff_subst' sub,
    finsum_eq_sum_of_support_subset (s := range (i + 1))]
  · exact sum_congr rfl fun p _ => by rw [smul_eq_mul, mul_comm]; rfl
  · intro p hp
    rw [coe_range, Set.mem_Iio]
    by_contra c
    refine hp ?_
    have z : coeff i (ψ ^ p) = 0 := powC_of_lt hψ (show i < p by omega)
    change coeff p (φ ^ q) • coeff i (ψ ^ p) = 0
    rw [z, smul_zero]

private theorem tangent_subst {φ ψ : PowerSeries HField} (hφ : Tangent φ) (hψ : Tangent ψ) :
    Tangent (φ.subst ψ) := by
  have e : ∀ i, coeff i (φ.subst ψ) = ∑ p ∈ range (i + 1), powC ψ i p * coeff p φ := fun i => by
    have := powC_subst φ hψ.1 i 1
    simpa only [powC, pow_one] using this
  constructor
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, e, sum_range_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ.1, mul_zero]
  · rw [e, sum_range_succ, sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ.1,
      mul_zero, zero_add, powC_self hψ.1 hψ.2, one_mul, hφ.2]

private theorem substXY_subst {φ ψ : PowerSeries HField} (hφ : PowerSeries.constantCoeff φ = 0)
    (hψ : PowerSeries.constantCoeff ψ = 0) (M : ℕ → ℕ → HField) (i j : ℕ) :
    substXY ψ (substXY φ M) i j = substXY (φ.subst ψ) M i j := by
  have ext : ∀ (a p : ℕ), p ≤ a → ∀ f : ℕ → HField,
      ∑ k ∈ range (p + 1), powC φ p k * f k = ∑ k ∈ range (a + 1), powC φ p k * f k := by
    intro a p pa f
    refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
    rw [mem_range] at hk
    rw [powC_of_lt hφ (by omega), zero_mul]
  have inner : ∀ p ≤ i, ∀ q ≤ j, substXY φ M p q
      = ∑ k ∈ range (i + 1), ∑ l ∈ range (j + 1), powC φ p k * powC φ q l * M k l := by
    intro p pi q qj
    unfold substXY
    simp only [mul_assoc, ← mul_sum]
    rw [ext i p pi]
    exact sum_congr rfl fun k _ => by rw [ext j q qj]
  have swap4 : ∀ f : ℕ → ℕ → ℕ → ℕ → HField,
      ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1), ∑ k ∈ range (i + 1), ∑ l ∈ range (j + 1),
        f p q k l
      = ∑ k ∈ range (i + 1), ∑ l ∈ range (j + 1), ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
        f p q k l := fun f =>
    (sum_congr rfl fun _ _ => sum_comm).trans <| sum_comm.trans <|
      sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  have lhs : substXY ψ (substXY φ M) i j = ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
      ∑ k ∈ range (i + 1), ∑ l ∈ range (j + 1),
        (powC ψ i p * powC φ p k) * (powC ψ j q * powC φ q l) * M k l := by
    change ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
      powC ψ i p * powC ψ j q * substXY φ M p q = _
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    have := mem_range.mp hp
    have := mem_range.mp hq
    rw [inner p (by omega) q (by omega), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [lhs, swap4]
  change _ = ∑ k ∈ range (i + 1), ∑ l ∈ range (j + 1),
    powC (φ.subst ψ) i k * powC (φ.subst ψ) j l * M k l
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [powC_subst φ hψ, powC_subst φ hψ, sum_mul_sum, sum_mul]
  exact sum_congr rfl fun p _ => by rw [sum_mul]

/-- The common changes of variable are one substitution. -/
theorem changed_eq_subst {X Y X' Y' : ℕ → ℕ → HField} (c : Changed X Y X' Y') :
    ∃ φ : PowerSeries HField, Tangent φ ∧ ∀ i j, X' i j = substXY φ X i j := by
  induction c with
  | refl =>
    have t : Tangent (PowerSeries.X : PowerSeries HField) :=
      ⟨PowerSeries.constantCoeff_X, PowerSeries.coeff_one_X⟩
    refine ⟨PowerSeries.X, t, fun i j => ?_⟩
    have pc : ∀ a p, powC (PowerSeries.X : PowerSeries HField) a p = if a = p then 1 else 0 :=
      fun a p => by rw [powC, PowerSeries.coeff_X_pow]
    unfold substXY
    rw [sum_eq_single i, sum_eq_single j, pc, pc, ite_eq_left rfl, ite_eq_left rfl, one_mul,
      one_mul]
    · intro q _ qj
      rw [pc j q, ite_eq_right qj.symm, mul_zero, zero_mul]
    · exact fun h => absurd (mem_range.mpr (Nat.lt_succ_self j)) h
    · intro p _ pi
      refine sum_eq_zero fun q _ => ?_
      rw [pc i p, ite_eq_right pi.symm, zero_mul, zero_mul]
    · exact fun h => absurd (mem_range.mpr (Nat.lt_succ_self i)) h
  | step θ r hr _ ih =>
    obtain ⟨φ, hφ, e⟩ := ih
    have hψ : Tangent (shift θ r) := ⟨constantCoeff_shift θ r, coeff_one_shift θ hr⟩
    refine ⟨φ.subst (shift θ r), tangent_subst hφ hψ, fun i j => ?_⟩
    rw [← substXY_subst hφ.1 hψ.1]
    unfold substXY
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [e]; rfl

/-! ## The odd terms of `φ(z) / z` -/

/-- `w = φ(z) / z`. -/
noncomputable def overZ (φ : PowerSeries HField) : PowerSeries HField :=
  PowerSeries.mk fun n => coeff (n + 1) φ

private theorem powC_overZ {φ : PowerSeries HField} (hφ : Tangent φ) {i p : ℕ} (pi : p ≤ i) :
    powC φ i p = coeff (i - p) (overZ φ ^ p) := by
  have e : φ = X * overZ φ := by
    refine PowerSeries.ext fun n => ?_
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ.1]
    | succ n => rw [PowerSeries.coeff_succ_X_mul, overZ, PowerSeries.coeff_mk]
  conv_lhs => rw [powC, e, mul_pow]
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left pi]

private theorem constantCoeff_overZ {φ : PowerSeries HField} (hφ : Tangent φ) :
    coeff 0 (overZ φ) = 1 := by
  rw [overZ, PowerSeries.coeff_mk, zero_add, hφ.2]

/-- While the odd terms below `s` vanish, the coefficient `s` of `w^p` is `p w[s]`. -/
private theorem coeff_pow_odd {w : PowerSeries HField} (w0 : coeff 0 w = 1) {s : ℕ} (os : Odd s)
    (low : ∀ r < s, Odd r → coeff r w = 0) (p : ℕ) :
    coeff s (w ^ p) = p * coeff s w ∧ ∀ r < s, Odd r → coeff r (w ^ p) = 0 := by
  have s0 : 0 < s := os.pos
  have c0 : ∀ p : ℕ, coeff 0 (w ^ p) = 1 := fun p => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, w0, one_pow]
  induction p with
  | zero =>
    have z : ∀ r, 0 < r → coeff r (w ^ 0) = 0 := fun r r0 => by
      rw [pow_zero, PowerSeries.coeff_one, ite_eq_right r0.ne']
    exact ⟨by rw [z s s0, Nat.cast_zero, zero_mul], fun r _ or => z r or.pos⟩
  | succ p ih =>
    have split : ∀ a b, Odd (a + b) → a + b ≤ s → ¬(a = 0 ∧ a + b = s) →
        ¬(b = 0 ∧ a + b = s) → coeff a (w ^ p) * coeff b w = 0 := by
      intro a b o le n1 n2
      rcases Nat.even_or_odd a with ea | oa
      · have ob : Odd b := (Nat.odd_add'.mp o).mpr ea
        rw [low b (by omega) ob, mul_zero]
      · rw [ih.2 a (by omega) oa, zero_mul]
    constructor
    · rw [pow_succ, PowerSeries.coeff_mul, sum_eq_add (s, 0) (0, s)]
      · rw [ih.1, w0, c0]
        push_cast
        ring
      · exact fun h => s0.ne' (congrArg Prod.fst h)
      · rintro ⟨a, b⟩ hab ⟨n1, n2⟩
        rw [HasAntidiagonal.mem_antidiagonal] at hab
        refine split a b (hab ▸ os) hab.le (fun c => n2 ?_) (fun c => n1 ?_)
        · exact Prod.ext c.1 (by dsimp only; omega)
        · exact Prod.ext (by dsimp only; omega) c.1
      · exact fun h => absurd (HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only; omega)) h
      · exact fun h => absurd (HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only; omega)) h
    · intro r rs or
      rw [pow_succ, PowerSeries.coeff_mul]
      refine sum_eq_zero fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      exact split x.1 x.2 (hx ▸ or) (by omega) (by omega) (by omega)

private theorem coeff_pow_parity {w : PowerSeries HField} (w0 : coeff 0 w = 1) {c : ℕ}
    (odd : ∀ r ≤ c, Odd r → coeff r w = 0) (p : ℕ) {r : ℕ} (rc : r ≤ c) (or : Odd r) :
    coeff r (w ^ p) = 0 := by
  rw [(coeff_pow_odd w0 or (fun r' h o => odd r' (by omega) o) p).1, odd r rc or, mul_zero]

/-! ## The source exponents -/

private theorem intList_cast (f : ℕ → HField) (i : ℕ) : intList f i = f i := by
  rw [intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]

private theorem intList_support {f : ℕ → HField} {x : ℤ} (hx : intList f x ≠ 0) :
    ∃ k : ℕ, (k : ℤ) = x ∧ f k ≠ 0 := by
  unfold intList at hx
  split_ifs at hx with h
  · exact ⟨x.toNat, by omega, hx⟩
  · exact absurd rfl hx

/-- `lem:lowest`: with `2 ∣ q₀`, the entries of the first total have even first index. -/
theorem source_even {F B : Diagram} {N : ℕ} {h : Coequal F B N} {m n Q t D q₀ : ℕ}
    (data : Entry h m n Q t D q₀) (q2 : 2 ∣ q₀) :
    ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → Even i := by
  intro i im ne
  set a := intList (diagList (ent h.xM) m) with ha
  set b := intList (diagList (ent h.turn.xM) n) with hb
  have mN : m ≤ N := data.mN
  have nN : n ≤ N := data.nN
  obtain ⟨skA, skB, hE⟩ := h.lowest_data mN nN data.vX data.vY
  rw [← ha] at skA hE
  rw [← hb] at skB hE
  have Qm : Q ≤ m := by have := data.double; omega
  have tn : t ≤ n := by
    by_contra c
    refine data.activeY ?_
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_col _, rfl]
  have aQ : a (Q : ℤ) ≠ 0 := by
    rw [ha, intList_cast, diagList, ite_eq_left Qm]
    exact data.activeX
  have bt : b (t : ℤ) ≠ 0 := by
    rw [hb, intList_cast, diagList, ite_eq_left tn]
    exact data.activeY
  have amin : ∀ x, a x ≠ 0 → (Q : ℤ) ≤ x := by
    intro x hx
    obtain ⟨k, rfl, hk⟩ := intList_support hx
    refine Int.ofNat_le.mpr (not_lt.1 fun c => hk ?_)
    unfold diagList
    split_ifs
    exacts [data.minX k c, rfl]
  have bmin : ∀ x, b x ≠ 0 → (t : ℤ) ≤ x := by
    intro x hx
    obtain ⟨k, rfl, hk⟩ := intList_support hx
    refine Int.ofNat_le.mpr (not_lt.1 fun c => hk ?_)
    unfold diagList
    split_ifs
    exacts [data.minY k c, rfl]
  obtain ⟨p₀, hp₀⟩ := Int.subgroup_cyclic (AddSubgroup.closure (support a))
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hp₀
  have memQ : (Q : ℤ) ∈ AddSubgroup.zmultiples (p₀.natAbs : ℤ) :=
    hp₀ ▸ AddSubgroup.subset_closure aQ
  have p0 : (0 : ℤ) < p₀.natAbs := by
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_)
    obtain ⟨z, hz⟩ := Int.mem_zmultiples_iff.1 memQ
    have := skA.pos _ aQ
    rw [c, Nat.cast_zero, zero_mul] at hz
    omega
  have q0 : (0 : ℤ) < q₀ := by
    have mem : (t : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) :=
      data.gcdY ▸ AddSubgroup.subset_closure bt
    obtain ⟨z, hz⟩ := Int.mem_zmultiples_iff.1 mem
    have := skB.pos _ bt
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_)
    rw [c, Nat.cast_zero, zero_mul] at hz
    omega
  obtain ⟨-, l, -, -, -, -, -, ql, lp, -⟩ := lowest_profile skA skB (by exact_mod_cast hE)
    (by exact_mod_cast mN) (by exact_mod_cast nN) p0 q0 hp₀ data.gcdY aQ amin bt bmin
    (by exact_mod_cast data.order)
  have ai : a (i : ℤ) ≠ 0 := by
    rw [ha, intList_cast, diagList, ite_eq_left im]
    exact ne
  have mem : (i : ℤ) ∈ AddSubgroup.zmultiples (p₀.natAbs : ℤ) :=
    hp₀ ▸ AddSubgroup.subset_closure ai
  have two : (2 : ℤ) ∣ i :=
    ((Int.natCast_dvd_natCast.mpr q2).trans (ql.trans lp)).trans
      (Int.mem_zmultiples_iff.mp mem)
  exact even_iff_two_dvd.mpr (by exact_mod_cast two)

/-! ## The statement on the substitution -/

/-- `subsec:alternating`: the common change of variable has no odd offset through `N - m`.  Not
proved here. -/
def NoOddOffsetStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t q₀ : ℕ),
      m < N → n ≤ m → TwoReadingsLose F B → Entry h m n Q t 1 q₀ →
      ∀ (X' Y' : ℕ → ℕ → HField), Changed (ent h.xM) (ent h.turn.xM) X' Y' →
      ∀ ε : HField, ε ≠ 0 → Even m → Odd (N - m) → Even Q → 2 ∣ q₀ →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < N → X' i j = 0) →
        (∀ u v : ℕ, 0 < u → u < N → u + v = N → X' u v = (-1) ^ (u + 1) * ε) →
        ∀ φ : PowerSeries HField, Tangent φ →
          (∀ i ≤ N, ∀ j ≤ N, X' i j = substXY φ (ent h.xM) i j) →
          ∀ s ≤ N - m, Odd s → coeff (s + 1) φ = 0

private theorem subst_split (φ : PowerSeries HField) (M : ℕ → ℕ → HField) {i j : ℕ}
    (hi : powC φ i i = 1) :
    substXY φ M i j = ∑ q ∈ range (j + 1), powC φ j q * M i q
      + ∑ p ∈ range i, ∑ q ∈ range (j + 1), powC φ i p * powC φ j q * M p q := by
  rw [substXY, sum_range_succ, add_comm]
  congr 1
  exact sum_congr rfl fun q _ => by rw [hi, one_mul]

/-- **The odd rows from the parity of the substitution**: triangular inversion. -/
theorem oddRows_of_noOddOffset (hn : NoOddOffsetStatement) : OddRowsStatement := by
  intro N FM EB F B pair h m n Q t q₀ mN nm lose data X' Y' ch ε ε0 me co Qe q2 low slice
  obtain ⟨φ, hφ, rep⟩ := changed_eq_subst ch
  have odd := hn N FM EB F B pair h m n Q t q₀ mN nm lose data X' Y' ch ε ε0 me co Qe q2 low
    slice φ hφ fun i _ j _ => rep i j
  have w0 := constantCoeff_overZ hφ
  have par : ∀ i p, p ≤ i → Odd (i - p) → i - p ≤ N - m → powC φ i p = 0 := by
    intro i p pi o le
    rw [powC_overZ hφ pi]
    refine coeff_pow_parity w0 (fun r rc or => ?_) p le o
    rw [overZ, PowerSeries.coeff_mk]
    exact odd r rc or
  have vX : ∀ i j, i ≤ N → j ≤ N → i + j < m → ent h.xM i j = 0 :=
    fun i j hi hj c => data.vX i j hi hj c
  have keep := changed_low ch vX
  -- every odd row
  have rows : ∀ s, Odd s → s < N → ∀ j ≤ N - s,
      ent h.xM s j = if j = N - s then ε else 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro os sN j
      induction j using Nat.strong_induction_on with
      | _ j ihj =>
        intro jN
        -- the earlier rows do not enter
        have rest : ∑ p ∈ range s, ∑ q ∈ range (j + 1),
            powC φ s p * powC φ j q * ent h.xM p q = 0 := by
          refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
          have ps := mem_range.mp hp
          have qj := mem_range.mp hq
          rcases Nat.even_or_odd p with ep | op
          · by_cases le : s - p ≤ N - m
            · rw [par s p ps.le (Nat.Odd.sub_even ps.le os ep) le, zero_mul, zero_mul]
            · rw [vX p q (by omega) (by omega) (by omega), mul_zero]
          · rw [ih p ps op (by omega) q (by omega), ite_eq_right (by omega), mul_zero]
        have split := subst_split φ (ent h.xM) (i := s) (j := j) (powC_self hφ.1 hφ.2 s)
        rw [← rep, rest, add_zero, sum_range_succ, powC_self hφ.1 hφ.2, one_mul] at split
        have before : ∑ q ∈ range j, powC φ j q * ent h.xM s q = 0 := by
          refine sum_eq_zero fun q hq => ?_
          have := mem_range.mp hq
          rw [ihj q this (by omega), ite_eq_right (by omega), mul_zero]
        rw [before, zero_add] at split
        rw [← split]
        split_ifs with c
        · have := slice s j os.pos sN (by omega)
          rwa [(os.add_odd odd_one).neg_one_pow, one_mul] at this
        · have lt : s + j < N := by omega
          rcases lt_trichotomy (s + j) m with c' | c' | c'
          · rw [keep s j (by omega) (by omega) c'.le]
            exact vX s j (by omega) (by omega) c'
          · rw [keep s j (by omega) (by omega) c'.le, show j = m - s by omega]
            by_contra ne
            exact Nat.not_even_iff_odd.mpr os (source_even data q2 s (by omega) ne)
          · exact low s (by omega) j (by omega) c' lt
  exact fun s os _ sN b hb => rows s os sN b hb

/-- **The parity of the substitution from the odd rows**: the first odd offset is read at the row
`Q + s`. -/
theorem noOddOffset_of_oddRows (hR : OddRowsStatement) : NoOddOffsetStatement := by
  intro N FM EB F B pair h m n Q t q₀ mN nm lose data X' Y' ch ε ε0 me co Qe q2 low slice φ hφ
    rep s₀ s₀c os₀
  by_contra ne₀
  classical
  have ex : ∃ s, Odd s ∧ s ≤ N - m ∧ coeff (s + 1) φ ≠ 0 := ⟨s₀, os₀, s₀c, ne₀⟩
  set s := Nat.find ex with hs
  obtain ⟨os, sc, ne⟩ := Nat.find_spec ex
  rw [← hs] at os sc ne
  have before : ∀ r < s, Odd r → coeff r (overZ φ) = 0 := by
    intro r rs or
    rw [overZ, PowerSeries.coeff_mk]
    by_contra c
    exact Nat.find_min ex (hs ▸ rs) ⟨or, by omega, c⟩
  have w0 := constantCoeff_overZ hφ
  have Qm : 2 * Q + 1 ≤ m := data.double
  have Q0 : Q ≠ 0 := by
    intro c
    apply data.activeX
    rw [c]
    unfold ent
    split_ifs
    exacts [h.xM_zero_row _, rfl]
  have s0 : 0 < s := os.pos
  have vX : ∀ i j, i ≤ N → j ≤ N → i + j < m → ent h.xM i j = 0 :=
    fun i j hi hj c => data.vX i j hi hj c
  -- the odd rows of `[X]`, below and above `Q`
  have rows : ∀ p, Odd p → p < N → ∀ q ≤ N - p,
      ent h.xM p q = if q = N - p then ε else 0 := by
    intro p op pN q qN
    rcases lt_trichotomy p Q with c | c | c
    · have := low_rows mN data ch low slice op.pos c q qN
      rwa [(op.add_odd odd_one).neg_one_pow, one_mul] at this
    · exact absurd (c ▸ Qe) (Nat.not_even_iff_odd.mpr op)
    · exact hR N FM EB F B pair h m n Q t q₀ mN nm lose data X' Y' ch ε ε0 me co Qe q2 low
        slice p op c pN q qN
  set i := Q + s with hi
  set j := m - Q with hj
  have oi : Odd i := Qe.add_odd os
  have iN : i < N := by omega
  have jN : j ≤ N - i := by omega
  have row : ∑ q ∈ range (j + 1), powC φ j q * ent h.xM i q = if j = N - i then ε else 0 := by
    rw [sum_range_succ, powC_self hφ.1 hφ.2, one_mul, sum_eq_zero, zero_add, rows i oi iN j jN]
    intro q hq
    have := mem_range.mp hq
    rw [rows i oi iN q (by omega), ite_eq_right (by omega), mul_zero]
  -- of the earlier rows only the source `Q` enters
  have rest : ∑ p ∈ range i, ∑ q ∈ range (j + 1), powC φ i p * powC φ j q * ent h.xM p q
      = powC φ i Q * ent h.xM Q j := by
    rw [sum_eq_single Q, sum_eq_single j, powC_self hφ.1 hφ.2, mul_one]
    · intro q hq qj
      have := mem_range.mp hq
      rw [vX Q q (by omega) (by omega) (by omega), mul_zero]
    · exact fun c => absurd (mem_range.mpr (Nat.lt_succ_self j)) c
    · intro p hp pQ
      have pi := mem_range.mp hp
      refine sum_eq_zero fun q hq => ?_
      have qj := mem_range.mp hq
      rcases Nat.even_or_odd p with ep | op
      · have od : Odd (i - p) := Nat.Odd.sub_even pi.le oi ep
        rcases lt_trichotomy (i - p) s with c | c | c
        · have z : powC φ i p = 0 := by
            rw [powC_overZ hφ pi.le]
            exact (coeff_pow_odd w0 os before p).2 _ c od
          rw [z, zero_mul, zero_mul]
        · exact absurd (show p = Q by omega) pQ
        · rw [vX p q (by omega) (by omega) (by omega), mul_zero]
      · rw [rows p op (by omega) q (by omega), ite_eq_right (by omega), mul_zero]
    · exact fun c => absurd (mem_range.mpr (by omega)) c
  have split := subst_split φ (ent h.xM) (i := i) (j := j) (powC_self hφ.1 hφ.2 i)
  rw [← rep i iN.le j (by omega), row, rest] at split
  have value : X' i j = if j = N - i then ε else 0 := by
    split_ifs with c
    · have := slice i j oi.pos iN (by omega)
      rwa [(oi.add_odd odd_one).neg_one_pow, one_mul] at this
    · exact low i iN.le j (by omega) (by omega) (by omega)
  rw [value, eq_comm, add_eq_left] at split
  have coef : powC φ i Q = Q * coeff s (overZ φ) := by
    rw [powC_overZ hφ (by omega), show i - Q = s by omega]
    exact (coeff_pow_odd w0 os before Q).1
  rw [coef, overZ, PowerSeries.coeff_mk] at split
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Q0) ne) data.activeX split

/-- **`AlternatingSignalStatement` is the statement on the substitution.** -/
theorem alternatingSignal_iff_noOddOffset :
    AlternatingSignalStatement ↔ NoOddOffsetStatement :=
  ⟨fun hs => noOddOffset_of_oddRows (oddRows_of_alternatingSignal hs),
    fun hn => alternatingSignal_of_oddRows (oddRows_of_noOddOffset hn)⟩

end SkewExistenceAyb.Signal
