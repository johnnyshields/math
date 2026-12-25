/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.UpperChain
import SkewExistenceAyb.Placements.Words

/-!
# The descent to the first grid at reach `0`

The first comparison of `prop:upper-chain`: every difference of reach above `θ` is compared at
`d`.  The level argument is `Columns.PrivateData`; the profile of grade `0` may be nonzero at `0`,
since the exceptional progression is killed by the differences being `b`-differences.

* `two_private0`: two private endpoints (`eq:cut-difference`).
* `mixed0`: a private start whose end is on the grid.
* `compared0`: the descent.
* `upper_chain_confined`: the descent followed by the growth along the successor steps.
* `nested_upper_law_of_words`: `eq:nested-upper-law` at a test placed in one domain of two words.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb.Columns Finset

variable {d b M c U θ : ℕ} {K : Type*} [Field K] [CharZero K] {hdb : d ∣ b} {hbM : b ∣ M}
  {B : ZMod d → K} {F : ℕ → ZMod b → K} {Δ : ℕ → ZMod M → K}

/-- The leading list: `F 0` is `B`, odd about `c`, of least period `d`. -/
structure ListsZero (hdb : d ∣ b) (B : ZMod d → K) (F : ℕ → ZMod b → K) (c : ℕ) : Prop where
  leading : ∀ r, F 0 r = B (ZMod.castHom hdb (ZMod d) r)
  refl : ∀ i, B (c - i) = -B i
  least : ∀ p, (∀ i, B (p + i) = B i) → p = 0

/-- The compensated-idempotence line of `eq:cut-difference`: at two private endpoints, once the
higher reaches are compared. -/
def ZeroLine (θ : ℕ) (hdb : d ∣ b) (hbM : b ∣ M) (B : ZMod d → K) (c : ℕ)
    (Δ : ℕ → ZMod M → K) : Prop :=
  ∀ (T : ℕ) (x : ZMod M), θ < T → (∀ T', T < T' → Compared hdb hbM c Δ T') →
    res hdb hbM x ≠ 0 → res hdb hbM x + T ≠ c →
    (B (res hdb hbM x) - B (c - T - res hdb hbM x)) * Δ T x = 0

lemma upShift_natCast [NeZero b] {s : ℕ} (hs : 0 < s) (hsb : s ≤ b) :
    upShift (s : ZMod b) = s := by
  unfold upShift
  rw [show ((s : ZMod b) - 1) = ((s - 1 : ℕ) : ZMod b) by rw [Nat.cast_sub hs, Nat.cast_one],
    ZMod.val_natCast_of_lt (by omega)]
  omega

/-- The identity at a private start once the higher reaches are compared: only grade `0`
survives. -/
private lemma reduce0 [NeZero b] (L : ListsZero hdb B F c) (hU : 0 < U)
    (hO : OrderedZero θ hdb hbM F U Δ) {T : ℕ} (hT : θ < T)
    (ih : ∀ T', T < T' → Compared hdb hbM c Δ T') (y : ZMod M) (r : ZMod b)
    (hy : res hdb hbM y ≠ 0) (hr : res hdb hbM y + ZMod.castHom hdb (ZMod d) r ≠ 0)
    (first : ∀ T', T < T' → ∀ u : ℕ, T' = T + u → Δ T' (y - u) = 0) :
    (B (res hdb hbM y + ZMod.castHom hdb (ZMod d) r) - B (ZMod.castHom hdb (ZMod d) r)) * Δ T y
      + (B (res hdb hbM y + T) + B (ZMod.castHom hdb (ZMod d) r))
        * Δ T (y + (upShift r : ZMod M)) = 0 := by
  have h := hO T y r hT hy hr
  rw [sum_eq_single 0] at h
  · simpa only [L.leading, Nat.cast_zero, add_zero, sub_zero, map_add, map_natCast, res] using h
  · intro u _ hu
    have hTu : T < T + u := by omega
    have z : Δ (T + u) (y + (upShift r : ZMod M)) = 0 :=
      eq_zero_of_compared (ih _ hTu) _ (Or.inl (by rwa [res_add, res_upShift hdb r]))
    rw [first _ hTu u rfl, z, mul_zero, mul_zero, add_zero]
  · exact fun h => absurd (mem_range.2 hU) h

/-- **Two private endpoints** at one reach, the higher reaches being compared. -/
theorem two_private0 [NeZero d] [NeZero b] [NeZero M] (L : ListsZero hdb B F c) (hU : 0 < U)
    (hd1 : 1 < d) (hO : OrderedZero θ hdb hbM F U Δ) (hZ : ZeroLine θ hdb hbM B c Δ)
    (hexc : B 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → K, ∀ T x, Δ T x = E T (x + b) - E T x)
    {T : ℕ} (hT : θ < T) (ih : ∀ T', T < T' → Compared hdb hbM c Δ T') (x : ZMod M)
    (hx : res hdb hbM x ≠ 0) (hx' : res hdb hbM x + T ≠ c) : Δ T x = 0 := by
  have hbpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have reduce : ∀ (y : ZMod M) (r : ZMod b), res hdb hbM y ≠ 0 → res hdb hbM y + T ≠ c →
      res hdb hbM y + ZMod.castHom hdb (ZMod d) r ≠ 0 →
      (B (res hdb hbM y + ZMod.castHom hdb (ZMod d) r) - B (ZMod.castHom hdb (ZMod d) r)) * Δ T y
        + (B (res hdb hbM y + T) + B (ZMod.castHom hdb (ZMod d) r))
          * Δ T (y + (upShift r : ZMod M)) = 0 := by
    intro y r hy hy' hr
    refine reduce0 L hU hO hT ih y r hy hr fun T' h' u e => ?_
    refine eq_zero_of_compared (ih _ h') _ (Or.inr ?_)
    rw [res_sub, res_natCast, e, Nat.cast_add]
    intro h
    exact hy' (by linear_combination h)
  set τ : ZMod d → ZMod M := fun q => (upShift (q.val : ZMod b) : ZMod M) with hτ
  have hlift : ∀ q : ZMod d, ZMod.castHom hdb (ZMod d) (q.val : ZMod b) = q := fun q => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  set π : ZMod M →+ ZMod d :=
    ((ZMod.castHom hdb (ZMod d)).comp (ZMod.castHom hbM (ZMod b))).toAddMonoidHom with hπ
  have hπr : ∀ y, π y = res hdb hbM y := fun _ => rfl
  have mirror : ∀ y : ZMod M,
      B (res hdb hbM y + T) = -B ((c : ZMod d) - T - res hdb hbM y) := by
    intro y
    rw [← L.refl]
    congr 1
    ring
  haveI : Fact (1 < d) := ⟨hd1⟩
  have hP : PrivateData B (c : ZMod d) 1 ((c : ZMod d) - T) π τ (Δ T) := by
    refine ⟨fun q => ?_, L.refl, fun y hy hy' => ?_, fun y q hy hy' hq _ => ?_⟩
    · rw [hπr, hτ, res_upShift hdb, hlift]
    · rw [hπr] at hy hy' ⊢
      exact hZ T y hT ih hy fun e => hy' (by linear_combination -e)
    · rw [hπr] at hy hy' hq ⊢
      have hyc : res hdb hbM y + T ≠ c := fun e => hy' (by linear_combination -e)
      have h0 := reduce y (q.val : ZMod b) hy hyc (by rwa [hlift])
      rw [hlift, mirror] at h0
      linear_combination h0
  by_contra hne
  have hdisc : Discrepancy ((c : ZMod d) - (T : ZMod d)) π (Δ T) x :=
    ⟨hne, hx, fun e => hx' (by rw [hπr] at e; linear_combination -e)⟩
  obtain ⟨hxa, -, -, hBa, hBa0⟩ := hP.exceptional one_ne_zero L.least hdisc
  rcases hexc with hB0 | ⟨hdlt, E, hE⟩
  · exact hBa0 (by rw [hBa, hB0, neg_zero])
  -- the exceptional progression: the difference is constant along `x + dℤ`
  have hd2 : 2 * d ≤ b := by
    obtain ⟨m, hm⟩ := id hdb
    have : 1 < m := by
      by_contra hm1
      have : d * m ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
      omega
    calc 2 * d = d * 2 := mul_comm _ _
      _ ≤ d * m := Nat.mul_le_mul_left d this
      _ = b := hm.symm
  have sd : upShift (d : ZMod b) = d := upShift_natCast (by omega) (by omega)
  have εd : ZMod.castHom hdb (ZMod d) (d : ZMod b) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  have step : ∀ y, res hdb hbM y = res hdb hbM x → Δ T (y + d) = Δ T y := by
    intro y hy
    have hy0 : res hdb hbM y ≠ 0 := by rwa [hy]
    have hyc : res hdb hbM y + T ≠ c := by rwa [hy]
    have h0 := reduce y (d : ZMod b) hy0 hyc (by rwa [εd, add_zero])
    have hsec : B ((c : ZMod d) - T - res hdb hbM x) = B (res hdb hbM x) := by
      simpa only [hπr] using hP.second_level hdisc
    rw [εd, add_zero, mirror, sd, hy, hsec] at h0
    have hxa' : res hdb hbM x = (c : ZMod d) := by rw [← hπr]; exact hxa
    have h1 : (B (res hdb hbM x) - B 0) * (Δ T y - Δ T (y + d)) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [hxa', hBa, sub_eq_zero, neg_eq_self] at h2
      exact absurd (by rw [hBa, h2, neg_zero]) hBa0
    · exact (sub_eq_zero.1 h2).symm
  have hdM : d ∣ M := hdb.trans hbM
  have const : ∀ n : ℕ, Δ T (x + (n * d : ℕ)) = Δ T x := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have e : x + (((n + 1) * d : ℕ) : ZMod M) = x + (n * d : ℕ) + d := by push_cast; ring
      rw [e, step _ (by rw [res_add, res_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero,
        add_zero]), ihn]
  set N := M / d with hN
  have hNd : N * d = M := Nat.div_mul_cancel hdM
  have hN0 : N ≠ 0 := fun e => NeZero.ne M (by rw [← hNd, e, zero_mul])
  set f : ℕ → K := fun n => E T (x + (n * d : ℕ)) with hf
  have per : ∀ n, f (n + N) = f n := by
    intro n
    simp only [hf, add_mul, hNd, Nat.cast_add, ZMod.natCast_self, add_zero]
  have rot : ∀ m, ∑ n ∈ range N, f (n + m) = ∑ n ∈ range N, f n := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [← ihm]
      have h1 := sum_range_succ' (fun n => f (n + m)) N
      have h2 := sum_range_succ (fun n => f (n + m)) N
      rw [h1, zero_add, add_comm N m, per] at h2
      have := add_right_cancel h2
      simpa only [add_right_comm, add_assoc] using this
  have total : ∑ n ∈ range N, Δ T (x + (n * d : ℕ)) = 0 := by
    have e : ∀ n, Δ T (x + (n * d : ℕ)) = f (n + b / d) - f n := by
      intro n
      rw [hE]
      simp only [hf, add_mul, Nat.div_mul_cancel hdb, Nat.cast_add, add_assoc]
    simp only [e, sum_sub_distrib, rot, sub_self]
  simp only [const, sum_const, card_range, nsmul_eq_mul] at total
  exact hne ((mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 hN0))

/-- **The mixed test**: a private start whose end is on the grid. -/
theorem mixed0 [NeZero d] [NeZero b] (L : ListsZero hdb B F c) (hU : 0 < U)
    (hO : OrderedZero θ hdb hbM F U Δ) {T : ℕ} (hT : θ < T)
    (ih : ∀ T', T < T' → Compared hdb hbM c Δ T')
    (two : ∀ y, res hdb hbM y ≠ 0 → res hdb hbM y + T ≠ c → Δ T y = 0)
    (x : ZMod M) (hx : res hdb hbM x ≠ 0) (hx' : res hdb hbM x + T = c) : Δ T x = 0 := by
  classical
  -- some shift moves the leading list, away from `-x`
  obtain ⟨q, hxq, hmove⟩ : ∃ q : ZMod d, res hdb hbM x + q ≠ 0 ∧
      B (res hdb hbM x + q) ≠ B q := by
    by_contra h
    push Not at h
    refine hx (L.least _ fun q => ?_)
    have total : ∑ q : ZMod d, (B (res hdb hbM x + q) - B q) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addLeft (res hdb hbM x)) B
    rw [sum_eq_single (-res hdb hbM x)] at total
    · by_cases hq : res hdb hbM x + q = 0
      · rw [eq_neg_of_add_eq_zero_right hq]
        exact sub_eq_zero.1 total
      · exact h q hq
    · intro p _ hp
      exact sub_eq_zero.2 (h p fun e => hp (eq_neg_of_add_eq_zero_right e))
    · exact fun c' => absurd (mem_univ _) c'
  set ε := ZMod.castHom hdb (ZMod d) with hε
  set S : Finset (ZMod b) := univ.filter (fun r => ε r = q) with hS
  have hmem : ∀ r, r ∈ S ↔ ε r = q := fun r => by simp [hS]
  have hSne : S.Nonempty := by
    obtain ⟨r, hr⟩ := ZMod.castHom_surjective hdb q
    exact ⟨r, (hmem r).2 hr⟩
  have id : ∀ r ∈ S, ∑ u ∈ range U,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T + u) + F u (r + u))
          * Δ (T + u) (x + (upShift r : ZMod M))) = 0 := by
    intro r hr
    exact hO T x r hT hx (by rw [← hε, (hmem r).1 hr]; exact hxq)
  have total := sum_eq_zero id
  rw [sum_comm, sum_eq_single 0] at total
  rotate_left
  · intro u _ hu
    have hTu : T < T + u := by omega
    have second : ∀ r ∈ S, Δ (T + u) (x + (upShift r : ZMod M)) = 0 := fun r hr =>
      eq_zero_of_compared (ih _ hTu) _ (Or.inl (by
        rw [res_add, res_upShift hdb r, ← hε, (hmem r).1 hr]; exact hxq))
    rw [sum_congr rfl (g := fun r =>
      (F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * Δ (T + u) (x - u))
      (fun r hr => by rw [second r hr, mul_zero, add_zero]), ← sum_mul]
    by_cases hxu : res hdb hbM (x - u) = 0
    swap
    · rw [eq_zero_of_compared (ih _ hTu) _ (Or.inl hxu), mul_zero]
    set e : ZMod b := ZMod.castHom hbM (ZMod b) x - u with he
    have he0 : ε e = 0 := by
      rw [res_sub, res_natCast] at hxu
      rw [he, map_sub, map_natCast]
      exact hxu
    have hperm : ∑ r ∈ S, F u (ZMod.castHom hbM (ZMod b) x + r) = ∑ r ∈ S, F u (r + u) := by
      refine sum_equiv (Equiv.addRight e) (fun r => ?_) (fun r _ => ?_)
      · rw [hmem, hmem, Equiv.coe_addRight, map_add, he0, add_zero]
      · rw [Equiv.coe_addRight, he]
        congr 1
        ring
    rw [sum_sub_distrib, hperm, sub_self, zero_mul]
  · exact fun h => absurd (mem_range.2 hU) h
  have lead : ∀ r ∈ S,
      (F 0 (ZMod.castHom hbM (ZMod b) x + r) - F 0 (r + (0 : ℕ))) * Δ (T + 0) (x - (0 : ℕ))
        + (F 0 (ZMod.castHom hbM (ZMod b) x + T + (0 : ℕ)) + F 0 (r + (0 : ℕ)))
          * Δ (T + 0) (x + (upShift r : ZMod M))
      = (B (res hdb hbM x + q) - B q) * Δ T x := by
    intro r hr
    have hr' := (hmem r).1 hr
    simp only [Nat.cast_zero, add_zero, sub_zero, L.leading, map_add, map_natCast, ← hε, hr']
    have hres : ε (ZMod.castHom hbM (ZMod b) x) = res hdb hbM x := rfl
    rw [hres]
    refine add_eq_left.2 ?_
    by_cases hq : q = 0
    · have e : res hdb hbM x + T = (c : ZMod d) - 0 := by rw [hx', sub_zero]
      rw [e, L.refl, hq, neg_add_cancel, zero_mul]
    · have hz : res hdb hbM (x + (upShift r : ZMod M)) = res hdb hbM x + q := by
        rw [res_add, res_upShift hdb r, ← hε, hr']
      rw [two _ (by rwa [hz]) (by
        rw [hz]
        exact fun e => hq (by linear_combination e - hx')), mul_zero]
  rw [sum_congr rfl lead, sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hmove)

/-- **The descent at reach `0`**: every difference of reach above `θ` is compared at `d`.  `κ` is
the center of the turn, `κ ≡ c (mod d)`. -/
theorem compared0 [NeZero d] [NeZero b] [NeZero M] (L : ListsZero hdb B F c) (hU : 0 < U)
    {κ : ZMod M} (hκ : res hdb hbM κ = c)
    (hO : OrderedZero θ hdb hbM F U Δ) (hO' : OrderedZero θ hdb hbM F U (turned κ Δ))
    (hZ : ZeroLine θ hdb hbM B c Δ) (hZ' : ZeroLine θ hdb hbM B c (turned κ Δ))
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0)
    (hexc : B 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → K, ∀ T x, Δ T x = E T (x + b) - E T x)
    (T : ℕ) (hT : θ < T) : Compared hdb hbM c Δ T := by
  rcases lt_or_ge 1 d with hd1 | hd1
  swap
  · have : d = 1 := le_antisymm hd1 (Nat.pos_of_ne_zero (NeZero.ne d))
    subst this
    exact fun x _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨Tm, hTm⟩ := hbig
  induction hn : Tm + 1 - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    by_cases hlarge : Tm < T
    · exact fun x hx => absurd (hTm T hlarge x) hx
    have ih : ∀ T', T < T' → Compared hdb hbM c Δ T' := fun T' h' =>
      IH (Tm + 1 - T') (by omega) T' (by omega) rfl
    have two := two_private0 L hU hd1 hO hZ hexc hT ih
    have res_turn : ∀ (t : ℕ) (y : ZMod M), res hdb hbM (κ - y - t) = c - res hdb hbM y - t := by
      intro t y
      rw [res_sub, res_sub, hκ, res_natCast]
    have ih' : ∀ T', T < T' → Compared hdb hbM c (turned κ Δ) T' := by
      intro T' h' y hy
      obtain ⟨h1, h2⟩ := ih T' h' _ hy
      rw [res_turn] at h1 h2
      exact ⟨by linear_combination -h2, by linear_combination -h1⟩
    have two' : ∀ y, res hdb hbM y ≠ 0 → res hdb hbM y + T ≠ c → turned κ Δ T y = 0 := by
      intro y hy hy'
      refine two _ ?_ ?_ <;> rw [res_turn]
      · exact fun e => hy' (by linear_combination -e)
      · exact fun e => hy (by linear_combination -e)
    intro x hx
    by_cases h1 : res hdb hbM x = 0
    · by_cases h2 : res hdb hbM x + T = c
      · exact ⟨h1, h2⟩
      exfalso
      have hy : turned κ Δ T (κ - x - T) = Δ T x := by
        unfold turned
        congr 1
        ring
      refine hx (hy ▸ mixed0 L hU hO' hT ih' two' _ ?_ ?_) <;> rw [res_turn]
      · exact fun e => h2 (by linear_combination -e)
      · rw [h1]; ring
    · exfalso
      by_cases h2 : res hdb hbM x + T = c
      · exact hx (mixed0 L hU hO hT ih two x h1 h2)
      · exact hx (two x h1 h2)

/-! ## The successor steps and the whole chain -/

/-- `E` is the successor of `D` as in the statement of `prop:upper-chain`: a multiple of `D`
dividing `b` preserving the profiles of grades `0 < i < D`, the input class `c` being omitted
when `D ∣ c + i`, and least such. -/
structure IsUpperSucc (c : ℕ) (F : ℕ → ZMod b → K) (D E : ℕ) : Prop where
  dvd : D ∣ E
  dvd_left : D ∣ b
  dvd_right : E ∣ b
  preserves : ∀ i, 0 < i → i < D → ∀ w r : ZMod b, ZMod.castHom dvd_right (ZMod E) w = 0 →
    (ZMod.castHom dvd_left (ZMod D) r ≠ 0 ∨ (i : ZMod D) + c ≠ 0) → F i (r + w) = F i r
  least : ∀ y : ZMod b, ZMod.castHom dvd_left (ZMod D) y = 0 →
    (∀ i, 0 < i → i < D → ∀ z : ZMod b,
      (ZMod.castHom dvd_left (ZMod D) z ≠ 0 ∨ (i : ZMod D) + c ≠ 0) → F i (z + y) = F i z) →
    ZMod.castHom dvd_right (ZMod E) y = 0

omit [CharZero K] in
lemma IsUpperSucc.toStep {D E : ℕ} (s : IsUpperSucc c F D E) : UpperStep c F D E :=
  ⟨s.dvd, s.dvd_left, s.dvd_right,
    fun i h0 h1 w r hw hr => s.preserves i h0 h1 w r hw (Or.inl hr), s.least⟩

/-- **`prop:upper-chain`, the confinement.**  For the differences `Δ` of the placements `b`
apart: the ordered identity on both headings at starts private at `b`, the idempotence line at
`d`, the leading list, the reflection of the profiles, and the successor steps give
`eq:nested-intervals`. -/
theorem upper_chain_confined [NeZero d] [NeZero b] [NeZero M] (L : ListsZero hdb B F c)
    (hU : b ≤ U) (hdb' : d < b) {κ : ZMod M} (hκ : ZMod.castHom hbM (ZMod b) κ = c)
    (hO : OrderedZero (c % d) (dvd_refl b) hbM F U Δ)
    (hO' : OrderedZero (c % d) (dvd_refl b) hbM F U (turned κ Δ))
    (hZ : ZeroLine (c % d) hdb hbM B c Δ) (hZ' : ZeroLine (c % d) hdb hbM B c (turned κ Δ))
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0)
    (diff : ∃ E : ℕ → ZMod M → K, ∀ T x, Δ T x = E T (x + b) - E T x)
    {D : ℕ} (hD : Grid c d F D) :
    ∀ T x, c % d < T → Δ T x ≠ 0 →
      (∃ (D' : ℕ) (h : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ res h hbM x = 0) ∨
        (c % D < T ∧ ∃ h : D ∣ b, res h hbM x = 0 ∧ (T : ZMod D) = c) := by
  have hU0 : 0 < U := lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne b)) hU
  have hκd : res hdb hbM κ = c := by
    unfold res
    rw [hκ, map_natCast]
  refine upper_confined (hdb := hdb) hU hκ hO hO' refl (fun T x hT hne => ?_) hbig hD
  obtain ⟨h1, h2⟩ := compared0 L hU0 hκd (hO.of_dvd hdb) (hO'.of_dvd hdb) hZ hZ' hbig
    (Or.inr ⟨hdb', diff⟩) T hT x hne
  exact ⟨h1, by rwa [h1, zero_add] at h2⟩

/-! ## One test from two words -/

open SkewExistenceAyb.Placements in
/-- **`eq:nested-upper-law` from two words**, at a test placed in one domain of reach `0`: two
placements `x₁`, `x₂` whose lists agree at the two starts and the two ends. -/
theorem nested_upper_law_of_words {F₀ G : SkewGluing.Diagram} {l : ℕ}
    (h : Coequal F₀ G l) (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    {x₁ x₂ T s U : ℕ} (hT : 0 < T) (hs : 0 < s) (hsl : s ≤ l)
    (hI₁ : x₁ + s ≤ l) (hI₂ : x₂ + s ≤ l) (hJ₁ : x₁ + T ≤ l) (hJ₂ : x₂ + T ≤ l) (hU : l < U)
    (hstart : ∀ u < U, (h.board 0 hreach).arm u (x₁ + s) = (h.board 0 hreach).arm u (x₂ + s))
    (hend : ∀ u < U, (h.board 0 hreach).arm u (l - (x₁ + T))
      = (h.board 0 hreach).arm u (l - (x₂ + T))) :
    let B' := h.board 0 hreach
    ∑ u ∈ range U,
      ((B'.arm u (x₁ + s) + B'.arm u (l - s))
          * (B'.ent ((x₁ : ℤ) - u) (x₁ + T : ℕ) - B'.ent ((x₂ : ℤ) - u) (x₂ + T : ℕ))
        - (B'.arm u (l - (x₁ + T)) + B'.arm u (l - s))
          * (B'.ent (x₁ + s : ℕ) (((x₁ + T : ℕ) : ℤ) + s - (0 : ℕ) + u)
            - B'.ent (x₂ + s : ℕ) (((x₂ + T : ℕ) : ℤ) + s - (0 : ℕ) + u))) = 0 :=
  h.translated_identity (e := 0) hreach (x₁ := x₁) (x₂ := x₂) (T := T) (t := s) (I₁ := x₁ + s)
    (I₂ := x₂ + s) (J₁ := x₁ + T) (J₂ := x₂ + T) (U := U) hT (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) hI₁ hI₂ hJ₁ hJ₂ hs hsl
    (by omega) hstart hend

/-! ## A nonzero instance -/

/-- Leading list `(1, 0, -1, 0)`, no positive profile. -/
private def exList : ZMod 4 → ℚ := ![1, 0, -1, 0]

private def exProf (u : ℕ) (r : ZMod 8) : ℚ :=
  if u = 0 then exList (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) r) else 0

private def exDiff (T : ℕ) (x : ZMod 16) : ℚ :=
  if T = 6 then (if x = 0 then 1 else if x = 8 then -1 else 0) else 0

/-- The hypotheses of `upper_chain_confined` hold with a nonzero difference, the leading list
being nonzero at `0` (`d = 4`, `b = 8`, `c = 2`). -/
theorem upper_chain_confined_nonvacuous :
    ∃ (hdb : 4 ∣ 8) (hbM : 8 ∣ 16) (B : ZMod 4 → ℚ) (F : ℕ → ZMod 8 → ℚ)
      (Δ : ℕ → ZMod 16 → ℚ), ListsZero hdb B F 2 ∧ B 0 ≠ 0 ∧
      OrderedZero (2 % 4) (dvd_refl 8) hbM F 8 Δ ∧
      OrderedZero (2 % 4) (dvd_refl 8) hbM F 8 (turned 2 Δ) ∧
      ZeroLine (2 % 4) hdb hbM B 2 Δ ∧ ZeroLine (2 % 4) hdb hbM B 2 (turned 2 Δ) ∧
      (∀ i < 8, ∀ w : ZMod 8, F i ((2 : ℕ) + i - w) = -F i w) ∧
      (∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0) ∧
      (∃ E : ℕ → ZMod 16 → ℚ, ∀ T x, Δ T x = E T (x + (8 : ℕ)) - E T x) ∧
      Grid 2 4 F 4 ∧ Δ 6 0 ≠ 0 := by
  have hdb : 4 ∣ 8 := by norm_num
  have hbM : 8 ∣ 16 := by norm_num
  have refl4 : ∀ i : ZMod 4, exList (2 - i) = -exList i := by
    intro i
    fin_cases i <;> (change exList _ = -exList _; unfold exList) <;> norm_num <;> rfl
  have least : ∀ p : ZMod 4, (∀ i, exList (p + i) = exList i) → p = 0 := by
    intro p hp
    have h := hp 0
    rw [add_zero] at h
    have key : ∀ p : ZMod 4, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by decide
    rcases key p with rfl | rfl | rfl | rfl
    · rfl
    all_goals
      exfalso
      revert h
      change ¬exList _ = exList 0
      unfold exList
      norm_num [show (2 : ZMod 4) = (2 : Fin 4) from rfl, show (3 : ZMod 4) = (3 : Fin 4) from rfl]
  have zeroF : ∀ u, u ≠ 0 → ∀ r, exProf u r = 0 := fun u hu r => ite_eq_right hu
  have lead : ∀ r, exProf 0 r = exList (ZMod.castHom hdb (ZMod 4) r) := fun _ => ite_eq_left rfl
  have refl : ∀ i < 8, ∀ w : ZMod 8, exProf i ((2 : ℕ) + i - w) = -exProf i w := by
    intro i _ w
    by_cases hi : i = 0
    · subst hi
      rw [lead, lead, Nat.cast_zero, add_zero, map_sub, map_natCast]
      exact refl4 _
    · rw [zeroF i hi, zeroF i hi, neg_zero]
  -- the differences are supported on reach `6` at starts divisible by `4`
  have key : ∀ Δ : ℕ → ZMod 16 → ℚ, (∀ T x, Δ T x ≠ 0 → T = 6 ∧ res hdb hbM x = 0 ∧
        ZMod.castHom hbM (ZMod 8) x = 0 ∨ T = 6 ∧ res hdb hbM x = 0 ∧
        ZMod.castHom hbM (ZMod 8) x = 4) →
      OrderedZero (2 % 4) (dvd_refl 8) hbM exProf 8 Δ ∧ ZeroLine (2 % 4) hdb hbM exList 2 Δ := by
    intro Δ supp
    have off : ∀ T x, res hdb hbM x ≠ 0 → Δ T x = 0 := fun T x hx => by
      by_contra h
      rcases supp T x h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> exact hx h1
    constructor
    swap
    · intro T x _ _ hx _
      rw [off T x hx, mul_zero]
    intro T x r _ _ _
    refine sum_eq_zero fun u _ => ?_
    by_cases hu : u = 0
    swap
    · rw [zeroF u hu, zeroF u hu, zeroF u hu, sub_self, zero_mul, add_zero, zero_mul, add_zero]
    subst hu
    simp only [Nat.cast_zero, add_zero, sub_zero]
    have h1 : (exProf 0 (ZMod.castHom hbM (ZMod 8) x + r) - exProf 0 r) * Δ T x = 0 := by
      by_cases h : Δ T x = 0
      · rw [h, mul_zero]
      have hx : res hdb hbM x = 0 := by
        rcases supp T x h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> exact h1
      have : ZMod.castHom hdb (ZMod 4) (ZMod.castHom hbM (ZMod 8) x) = 0 := hx
      rw [lead, lead, map_add, this, zero_add, sub_self, zero_mul]
    have h2 : (exProf 0 (ZMod.castHom hbM (ZMod 8) x + T) + exProf 0 r)
        * Δ T (x + (upShift r : ZMod 16)) = 0 := by
      by_cases h : Δ T (x + (upShift r : ZMod 16)) = 0
      · rw [h, mul_zero]
      have hT : T = 6 ∧ res hdb hbM (x + (upShift r : ZMod 16)) = 0 := by
        rcases supp _ _ h with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> exact ⟨a, b⟩
      have hr : res hdb hbM x = -ZMod.castHom hdb (ZMod 4) r := by
        have := hT.2
        rw [res_add, res_upShift hdb r] at this
        exact eq_neg_of_add_eq_zero_left this
      have e : ZMod.castHom hdb (ZMod 4) (ZMod.castHom hbM (ZMod 8) x + T)
          = 2 - ZMod.castHom hdb (ZMod 4) r := by
        rw [map_add, map_natCast, show ZMod.castHom hdb (ZMod 4) (ZMod.castHom hbM (ZMod 8) x)
          = res hdb hbM x from rfl, hr, hT.1]
        have : ((6 : ℕ) : ZMod 4) = 2 := by decide
        rw [this]
        ring
      rw [lead, lead, e, refl4, neg_add_cancel, zero_mul]
    rw [h1, h2, add_zero]
  have val : ∀ (T : ℕ) (x : ZMod 16), exDiff T x ≠ 0 → T = 6 ∧ (x = 0 ∨ x = 8) := by
    intro T x h
    unfold exDiff at h
    split_ifs at h with h1 h2 h3
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr h3⟩
    all_goals exact absurd rfl h
  have z0 : res hdb hbM 0 = 0 ∧ ZMod.castHom hbM (ZMod 8) 0 = 0 := by
    simp [res]
  have z8 : res hdb hbM 8 = 0 ∧ ZMod.castHom hbM (ZMod 8) 8 = 0 := by
    have : ZMod.castHom hbM (ZMod 8) 8 = 0 := by
      rw [show (8 : ZMod 16) = ((8 : ℕ) : ZMod 16) by norm_num, map_natCast]
      decide
    exact ⟨by unfold res; rw [this, map_zero], this⟩
  have z4 : ∀ x : ZMod 16, x = 4 ∨ x = 12 →
      res hdb hbM x = 0 ∧ ZMod.castHom hbM (ZMod 8) x = 4 := by
    intro x hx
    have : ZMod.castHom hbM (ZMod 8) x = 4 := by
      rcases hx with rfl | rfl
      · rw [show (4 : ZMod 16) = ((4 : ℕ) : ZMod 16) by norm_num, map_natCast]
        rfl
      · rw [show (12 : ZMod 16) = ((12 : ℕ) : ZMod 16) by norm_num, map_natCast]
        decide
    refine ⟨?_, this⟩
    unfold res
    rw [this, show (4 : ZMod 8) = ((4 : ℕ) : ZMod 8) by norm_num, map_natCast]
    decide
  have A := key exDiff fun T x h => by
    obtain ⟨hT, rfl | rfl⟩ := val T x h
    · exact Or.inl ⟨hT, z0⟩
    · exact Or.inl ⟨hT, z8⟩
  have B' := key (turned 2 exDiff) fun T x h => by
    obtain ⟨hT, hx⟩ := val T _ h
    subst hT
    have h4 : ∀ x : ZMod 16, (2 - x - ((6 : ℕ) : ZMod 16) = 0 ∨
        2 - x - ((6 : ℕ) : ZMod 16) = 8) → x = 4 ∨ x = 12 := by decide
    exact Or.inr ⟨rfl, z4 x (h4 x hx).symm.symm⟩
  refine ⟨hdb, hbM, exList, exProf, exDiff, ⟨lead, refl4, least⟩, ?_, A.1, B'.1, A.2, B'.2,
    refl, ⟨6, fun T hT x => ?_⟩, ⟨fun T x => if T = 6 ∧ x = 8 then 1 else 0, fun T x => ?_⟩,
    Grid.base, ?_⟩
  · unfold exList
    norm_num
  · exact ite_eq_right (by omega)
  · unfold exDiff
    by_cases hT : T = 6
    swap
    · simp [hT]
    have h1 : ∀ x : ZMod 16, (x + ((8 : ℕ) : ZMod 16) = 8 ↔ x = 0) := by decide
    have h2 : (0 : ZMod 16) ≠ 8 := by decide
    simp only [hT, true_and, if_true, h1]
    by_cases hx : x = 0
    · subst hx
      simp [h2]
    · simp only [hx, ite_false, zero_sub]
      split_ifs <;> simp
  · simp [exDiff]

end SkewExistenceAyb.Slab
