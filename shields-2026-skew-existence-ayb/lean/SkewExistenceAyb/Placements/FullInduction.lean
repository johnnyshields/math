/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.FullRead
import SkewExistenceAyb.Placements.Shifted

/-!
# Reading the private positions at a full first diagonal

`subsec:full-read`: the descending induction on reaches, from `eq:transfer-difference` and
`eq:transfer-contact`.  `D T x` is the difference of the individual entries of reach `T` at the two
translates of the start `x`, and `E T x` the individual entry of an interval closing on a `g`-site.
`base_private` and `base_contact` are `𝒫(d)`; `grow_private` and `grow_contact` are the step
`𝒫(δ) → 𝒫(δ')`.

The lists have period `g`, the leading list `B` has least period `d`, is odd about `-H` and blank
at `0`.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns

variable {d g M H : ℕ} {K : Type*} [Field K] [CharZero K] {hdg : d ∣ g} {hgM : g ∣ M}
  {B : ZMod d → K} {F : ℕ → ZMod g → K} {D E : ℕ → ZMod M → K}

/-- The shift `h = t - H` with `t ∈ [0, g)` of residue `r`. -/
def step (H : ℕ) (r : ZMod g) : ℤ := ((r + (H : ZMod g)).val : ℤ) - H

/-- **`eq:transfer-difference`**, at the reaches `1 ≤ T ≤ g`, the starts with `x + h` and `x + T`
off `g`, and the direction dates `t = h + H ∈ [1, g)`. -/
def Transfer (hgM : g ∣ M) (F : ℕ → ZMod g → K) (H : ℕ) (D : ℕ → ZMod M → K) : Prop :=
  ∀ (T : ℕ) (x : ZMod M) (r : ZMod g), 1 ≤ T → T ≤ g →
    ZMod.castHom hgM (ZMod g) x + T ≠ 0 → ZMod.castHom hgM (ZMod g) x + r ≠ 0 →
    r + (H : ZMod g) ≠ 0 →
    ∑ u ∈ Finset.range (g - T + 1),
      ((F u (ZMod.castHom hgM (ZMod g) x + r) - F u (r + u)) * D (T + u) (x - u)
        + (F u (ZMod.castHom hgM (ZMod g) x + T - H + u) + F u (r + u))
          * D (T + u) (x + (step H r : ZMod M))) = 0

/-- **`eq:transfer-contact`**, for a closing on a `g`-site. -/
def Contact (hgM : g ∣ M) (F : ℕ → ZMod g → K) (H : ℕ) (E : ℕ → ZMod M → K) : Prop :=
  ∀ (T : ℕ) (x : ZMod M) (r : ZMod g), 1 ≤ T → T ≤ g →
    ZMod.castHom hgM (ZMod g) x + T = 0 → ZMod.castHom hgM (ZMod g) x + r ≠ 0 →
    r + (H : ZMod g) ≠ 0 →
    ∑ u ∈ Finset.range (g - T + 1),
      (F u (ZMod.castHom hgM (ZMod g) x + r) - F u (r + u)) * E (T + u) (x - u) = 0

/-- The leading list. -/
structure Leading (hdg : d ∣ g) (B : ZMod d → K) (F : ℕ → ZMod g → K) (H : ℕ) : Prop where
  H_lt : H < d
  lead : ∀ r, F 0 r = B (ZMod.castHom hdg (ZMod d) r)
  refl : ∀ i, B (-(H : ZMod d) - i) = -B i
  blank : B 0 = 0
  least : ∀ p, (∀ i, B (p + i) = B i) → p = 0

theorem res_step [NeZero g] (r : ZMod g) :
    res hdg hgM ((step H r : ℤ) : ZMod M) = ZMod.castHom hdg (ZMod d) r := by
  have e : ((step H r : ℤ) : ZMod g) = r := by
    unfold step
    push_cast [ZMod.natCast_zmod_val]
    ring
  simp only [res, map_intCast]
  rw [← map_intCast (ZMod.castHom hdg (ZMod d)), e]

omit [CharZero K] in
theorem res_eq (x : ZMod M) :
    res hdg hgM x = ZMod.castHom hdg (ZMod d) (ZMod.castHom hgM (ZMod g) x) := rfl

/-- A shift changed by the start, away from the two omitted ones. -/
theorem exists_moving [NeZero d] (L : Leading hdg B F H) {p : ZMod d} (hp : p ≠ 0) :
    ∃ q, q ≠ -(H : ZMod d) ∧ p + q ≠ 0 ∧ B (p + q) ≠ B q := by
  by_contra hcon
  push Not at hcon
  set a : ZMod d := -(H : ZMod d) with ha
  set Δ : ZMod d → K := fun q => B (p + q) - B q with hΔ
  have van : ∀ q, q ≠ a → q ≠ -p → Δ q = 0 := fun q h1 h2 =>
    sub_eq_zero.2 (hcon q h1 fun c => h2 (eq_neg_of_add_eq_zero_right c))
  have partner : Δ (-p) = Δ a := by
    have Ba : B a = 0 := by
      have := L.refl 0
      rwa [sub_zero, L.blank, neg_zero] at this
    have e : B (-p) = -B (a + p) := by
      rw [show -p = a - (a + p) by ring, L.refl]
    simp only [hΔ]
    rw [show p + -p = 0 by ring, L.blank, e, Ba, add_comm p a]
    ring
  have total : ∑ q, Δ q = 0 := by
    simp only [hΔ, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addLeft p) B
  have supp : ∑ q ∈ ({a, -p} : Finset (ZMod d)), Δ q = 0 := by
    rw [← total]
    refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    exact van q hq.1 hq.2
  have Da : Δ a = 0 := by
    by_cases e : a = -p
    · rwa [← e, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
        at supp
    rw [Finset.sum_pair e, partner, ← two_mul] at supp
    exact (mul_eq_zero.1 supp).resolve_left two_ne_zero
  refine hp (L.least p fun i => sub_eq_zero.1 ?_)
  change Δ i = 0
  by_cases h1 : i = a
  · rw [h1, Da]
  by_cases h2 : i = -p
  · rw [h2, partner, Da]
  exact van i h1 h2

/-- The mixed column: the first family alone determines the value at a private start, once the
second family is absent. -/
theorem mixed_core [NeZero d] [NeZero g] (L : Leading hdg B F H) {A : ℕ → ZMod M → K} {T : ℕ}
    (hT : T ≤ g) {x : ZMod M} (hx : res hdg hgM x ≠ 0)
    (higher : ∀ u, 0 < u → T + u ≤ g → A (T + u) (x - u) ≠ 0 → res hdg hgM (x - u) = 0)
    (id : ∀ r : ZMod g, ZMod.castHom hdg (ZMod d) r ≠ -(H : ZMod d) →
      res hdg hgM x + ZMod.castHom hdg (ZMod d) r ≠ 0 →
      ∑ u ∈ Finset.range (g - T + 1),
        (F u (ZMod.castHom hgM (ZMod g) x + r) - F u (r + u)) * A (T + u) (x - u) = 0) :
    A T x = 0 := by
  classical
  obtain ⟨q, hqa, hxq, hmove⟩ := exists_moving L hx
  set ε := ZMod.castHom hdg (ZMod d) with hε
  set χ := ZMod.castHom hgM (ZMod g) x with hχ
  set S : Finset (ZMod g) := Finset.univ.filter (fun r => ε r = q) with hS
  have hmem : ∀ r, r ∈ S ↔ ε r = q := fun r => by simp [hS]
  have hSne : S.Nonempty := by
    obtain ⟨r, hr⟩ := ZMod.castHom_surjective hdg q
    exact ⟨r, (hmem r).2 hr⟩
  have total := Finset.sum_eq_zero fun r (hr : r ∈ S) =>
    id r (by rw [(hmem r).1 hr]; exact hqa) (by rw [(hmem r).1 hr]; exact hxq)
  rw [Finset.sum_comm, Finset.sum_eq_single 0] at total
  rotate_left
  · intro u hu hu0
    have hu' := Finset.mem_range.1 hu
    by_cases h0 : A (T + u) (x - u) = 0
    · simp only [h0, mul_zero, Finset.sum_const_zero]
    have hxu := higher u (Nat.pos_of_ne_zero hu0) (by omega) h0
    have hy : ε (χ - u) = 0 := by
      rw [res_sub, res_natCast] at hxu
      rw [map_sub, map_natCast]
      exact hxu
    have perm : ∑ r ∈ S, F u (χ + r) = ∑ r ∈ S, F u (r + u) := by
      refine Finset.sum_equiv (Equiv.addRight (χ - u)) (fun r => ?_) (fun r _ => ?_)
      · rw [hmem, hmem, Equiv.coe_addRight, map_add, hy, add_zero]
      · rw [Equiv.coe_addRight]
        congr 1
        ring
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, perm, sub_self, zero_mul]
  · simp
  have lead : ∀ r ∈ S, (F 0 (χ + r) - F 0 (r + (0 : ℕ))) * A (T + 0) (x - (0 : ℕ))
      = (B (res hdg hgM x + q) - B q) * A T x := by
    intro r hr
    have e : ε χ = res hdg hgM x := rfl
    simp only [Nat.cast_zero, add_zero, sub_zero, L.lead, ← hε, map_add, (hmem r).1 hr, e]
  rw [Finset.sum_congr rfl lead, Finset.sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hmove)

omit [CharZero K] in
/-- A residue mod `d` other than zero is a residue mod `g` other than zero. -/
private theorem ne_of_res {w : ZMod g} (hw : ZMod.castHom hdg (ZMod d) w ≠ 0) : w ≠ 0 :=
  fun c => hw (by rw [c, map_zero])

/-- **`𝒫(d)` for the contacts**: a nonzero entry closing on a `g`-site starts on the `d`-grid. -/
theorem base_contact [NeZero d] [NeZero g] (L : Leading hdg B F H)
    (hE : Contact hgM F H E) :
    ∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 → E T x ≠ 0 →
      res hdg hgM x = 0 := by
  intro T
  induction hn : g - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro x h1 hT hend hne
    by_contra hx
    refine hne (mixed_core L hT hx (fun u hu hTu h0 => ?_) fun r hr hxr => ?_)
    · refine IH (g - (T + u)) (by omega) (T + u) rfl _ (by omega) hTu ?_ h0
      rw [map_sub, map_natCast, Nat.cast_add]
      linear_combination hend
    refine hE T x r h1 hT hend (ne_of_res (hdg := hdg) ?_) (ne_of_res (hdg := hdg) ?_)
    · rwa [map_add]
    · rw [map_add, map_natCast]
      exact fun c => hr (eq_neg_of_add_eq_zero_left c)

/-- A difference of reach `T` lies on the `d`-grid at both ends. -/
def OnGrid (hdg : d ∣ g) (hgM : g ∣ M) (D : ℕ → ZMod M → K) (T : ℕ) : Prop :=
  ∀ x, D T x ≠ 0 → res hdg hgM x = 0 ∧ res hdg hgM x + T = 0

/-- The zero shift at `H = 0`, supplied in the paper by compensated idempotence. -/
def ZeroShift (hdg : d ∣ g) (hgM : g ∣ M) (B : ZMod d → K) (H : ℕ)
    (D : ℕ → ZMod M → K) : Prop :=
  H = 0 → ∀ T x, 1 ≤ T → T ≤ g → res hdg hgM x ≠ 0 → res hdg hgM x + T ≠ 0 →
    (B (res hdg hgM x) + B (res hdg hgM x + T)) * D T x = 0

/-- Differences closing on a `g`-site from a private start vanish: both individual entries there
do, by `base_contact`. -/
def Closed (hdg : d ∣ g) (hgM : g ∣ M) (D : ℕ → ZMod M → K) : Prop :=
  ∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 → res hdg hgM x ≠ 0 → D T x = 0

/-- `Closed` for the difference of two translates of contacts. -/
theorem closed_of_contact [NeZero d] [NeZero g] (L : Leading hdg B F H) (hE : Contact hgM F H E)
    {s : ZMod M} (hs : ZMod.castHom hgM (ZMod g) s = 0)
    (hD : ∀ (T : ℕ) (x : ZMod M), ZMod.castHom hgM (ZMod g) x + T = 0 →
      D T x = E T x - E T (x + s)) :
    Closed hdg hgM D := by
  intro T x h1 hT hend hx
  have z : ∀ y, ZMod.castHom hgM (ZMod g) y + T = 0 → res hdg hgM y ≠ 0 → E T y = 0 :=
    fun y hy hy' => by
      by_contra c
      exact hy' (base_contact L hE T y h1 hT hy c)
  have e : res hdg hgM (x + s) = res hdg hgM x := by
    rw [res_add, res_eq s, hs, map_zero, add_zero]
  rw [hD T x hend, z x hend hx, z (x + s) (by rwa [map_add, hs, add_zero]) (by rwa [e]),
    sub_zero]

omit [CharZero K] in
private theorem shiftedLevel [NeZero d] [NeZero g] (L : Leading hdg B F H)
    (hD : Transfer hgM F H D) (hz : ZeroShift hdg hgM B H D) {T : ℕ} (h1 : 1 ≤ T) (hT : T ≤ g)
    (ih : ∀ T', T < T' → T' ≤ g → OnGrid hdg hgM D T') :
    ShiftedLevel B (-(H : ZMod d)) (-(T : ZMod d))
      ((ZMod.castHom hdg (ZMod d)).comp (ZMod.castHom hgM (ZMod g))).toAddMonoidHom
      (fun q => ((step H (q.val : ZMod g) : ℤ) : ZMod M)) (D T) := by
  have hlift : ∀ q : ZMod d, ZMod.castHom hdg (ZMod d) (q.val : ZMod g) = q := fun q => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have ne : ∀ {y : ZMod M}, -(T : ZMod d) - res hdg hgM y ≠ 0 → res hdg hgM y + T ≠ 0 :=
    fun h c => h (by linear_combination (-1 : ZMod d) * c)
  have refl' : ∀ y : ZMod M, B (-(T : ZMod d) - res hdg hgM y)
      = -B (res hdg hgM y + T - H) := by
    intro y
    rw [← L.refl]
    congr 1
    ring
  -- only the leading terms survive
  have reduce : ∀ (y : ZMod M) (r : ZMod g), res hdg hgM y + T ≠ 0 →
      res hdg hgM y + ZMod.castHom hdg (ZMod d) r ≠ 0 →
      ZMod.castHom hdg (ZMod d) r + (H : ZMod d) ≠ 0 →
      (B (res hdg hgM y + ZMod.castHom hdg (ZMod d) r) - B (ZMod.castHom hdg (ZMod d) r))
          * D T y
        + (B (res hdg hgM y + T - H) + B (ZMod.castHom hdg (ZMod d) r))
          * D T (y + (step H r : ZMod M)) = 0 := by
    intro y r hy hyr hr
    have key := hD T y r h1 hT (ne_of_res (hdg := hdg)
      (by rwa [map_add, map_natCast, ← res_eq]))
      (ne_of_res (hdg := hdg) (by rwa [map_add, ← res_eq]))
      (ne_of_res (hdg := hdg) (by rwa [map_add, map_natCast]))
    rw [Finset.sum_eq_single 0] at key
    · simpa only [L.lead, Nat.cast_zero, add_zero, sub_zero, map_add, map_sub, map_natCast,
        ← res_eq] using key
    · intro u hu hu0
      have hu' := Finset.mem_range.1 hu
      have later := ih (T + u) (by omega) (by omega)
      have a : D (T + u) (y - u) = 0 := by
        by_contra c
        refine hy ?_
        have := (later _ c).2
        rw [res_sub, res_natCast, Nat.cast_add] at this
        linear_combination this
      have b : D (T + u) (y + (step H r : ZMod M)) = 0 := by
        by_contra c
        have := (later _ c).1
        rw [res_add, res_step] at this
        exact hyr this
      rw [a, b, mul_zero, mul_zero, add_zero]
    · simp
  refine ⟨fun q => ?_, L.refl, L.blank, fun y hy hy' => ?_, fun y q hy hy' hyq hqa => ?_⟩
  · change res hdg hgM _ = q
    rw [res_step, hlift]
  · change res hdg hgM y ≠ 0 at hy
    change -(T : ZMod d) - res hdg hgM y ≠ 0 at hy'
    change (B (res hdg hgM y) - B (-(T : ZMod d) - res hdg hgM y)) * D T y = 0
    rw [refl', sub_neg_eq_add]
    rcases Nat.eq_zero_or_pos H with h0 | hpos
    · have := hz h0 T y h1 hT hy (ne hy')
      rwa [h0, Nat.cast_zero, sub_zero]
    have hHg : H < g := lt_of_lt_of_le L.H_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne g))
      hdg)
    have hHd : (H : ZMod d) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => absurd (Nat.le_of_dvd hpos h) (not_le.2 L.H_lt)
    have s0 : step H (0 : ZMod g) = 0 := by
      unfold step
      rw [zero_add, ZMod.val_natCast_of_lt hHg, sub_self]
    have := reduce y 0 (ne hy') (by rwa [map_zero, add_zero]) (by rwa [map_zero, zero_add])
    rw [map_zero, add_zero, s0, Int.cast_zero, add_zero, L.blank, sub_zero, add_zero] at this
    linear_combination this
  · change res hdg hgM y ≠ 0 at hy
    change -(T : ZMod d) - res hdg hgM y ≠ 0 at hy'
    change res hdg hgM y + q ≠ 0 at hyq
    change (B (res hdg hgM y + q) - B q) * D T y
      + (B q - B (-(T : ZMod d) - res hdg hgM y))
        * D T (y + ((step H (q.val : ZMod g) : ℤ) : ZMod M)) = 0
    have := reduce y (q.val : ZMod g) (ne hy') (by rwa [hlift]) (by
      rw [hlift]
      exact fun c => hqa (eq_neg_of_add_eq_zero_left c))
    rw [hlift] at this
    rw [refl', sub_neg_eq_add, add_comm (B q)]
    exact this

/-- **`𝒫(d)` for the differences**: every difference of reach `1 ≤ T ≤ g` has both ends on the
`d`-grid.  `κ` is the center of the turn. -/
theorem base_private [NeZero d] [NeZero g] (L : Leading hdg B F H) {κ : ZMod M}
    (hκ : res hdg hgM κ = 0) (hD : Transfer hgM F H D) (hD' : Transfer hgM F H (turned κ D))
    (hz : ZeroShift hdg hgM B H D) (hz' : ZeroShift hdg hgM B H (turned κ D))
    (cl : Closed hdg hgM D) (cl' : Closed hdg hgM (turned κ D)) :
    ∀ T, 1 ≤ T → T ≤ g → OnGrid hdg hgM D T := by
  have res_turn : ∀ (t : ℕ) (y : ZMod M), res hdg hgM (κ - y - t) = -res hdg hgM y - t := by
    intro t y
    rw [res_sub, res_sub, hκ, res_natCast, zero_sub]
  have turn : ∀ (t : ℕ) (y : ZMod M), turned κ D t (κ - y - t) = D t y := fun t y => by
    unfold turned
    congr 1
    ring
  intro T
  induction hn : g - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro h1 hT
    have ih : ∀ T', T < T' → T' ≤ g → OnGrid hdg hgM D T' := fun T' h h' =>
      IH (g - T') (by omega) T' rfl (by omega) h'
    have ih' : ∀ T', T < T' → T' ≤ g → OnGrid hdg hgM (turned κ D) T' := by
      intro T' h h' y hy
      obtain ⟨a, b⟩ := ih T' h h' _ hy
      rw [res_turn] at a b
      exact ⟨by linear_combination -b, by linear_combination -a⟩
    have S := shiftedLevel L hD hz h1 hT ih
    have S' := shiftedLevel L hD' hz' h1 hT ih'
    -- two private endpoints
    have two : ∀ y, res hdg hgM y ≠ 0 → res hdg hgM y + T ≠ 0 → D T y = 0 := by
      intro y hy hy'
      refine two_private_full (κ := κ - T) ?_ S ?_ L.least y hy
        (fun c => hy' (by
          change -(T : ZMod d) - res hdg hgM y = 0 at c
          linear_combination (-1 : ZMod d) * c))
      · change res hdg hgM (κ - T) = _
        rw [res_sub, hκ, res_natCast, zero_sub]
      · have e : (fun z => D T (κ - T - z)) = turned κ D T := by
          funext z
          unfold turned
          congr 1
          ring
        rw [e]
        exact S'
    have two' : ∀ y, res hdg hgM y ≠ 0 → res hdg hgM y + T ≠ 0 → turned κ D T y = 0 := by
      intro y hy hy'
      refine two _ ?_ ?_ <;> rw [res_turn]
      · exact fun c => hy' (by linear_combination (-1 : ZMod d) * c)
      · exact fun c => hy (by linear_combination (-1 : ZMod d) * c)
    -- the mixed column, for the differences and the turned ones
    have mixed : ∀ A : ℕ → ZMod M → K, Transfer hgM F H A →
        (∀ T', T < T' → T' ≤ g → OnGrid hdg hgM A T') →
        (∀ y, res hdg hgM y ≠ 0 → res hdg hgM y + T ≠ 0 → A T y = 0) →
        (∀ y, ZMod.castHom hgM (ZMod g) y + T = 0 → res hdg hgM y ≠ 0 → A T y = 0) →
        ∀ y, res hdg hgM y ≠ 0 → res hdg hgM y + T = 0 → A T y = 0 := by
      intro A hA ihA twoA clA y hy hend
      by_cases hg : ZMod.castHom hgM (ZMod g) y + T = 0
      · exact clA y hg hy
      refine mixed_core L hT hy (fun u hu hTu h0 => (ihA (T + u) (by omega) hTu _ h0).1)
        fun r hr hyr => ?_
      set q := ZMod.castHom hdg (ZMod d) r with hq
      have res_shifted : res hdg hgM (y + (step H r : ZMod M)) = res hdg hgM y + q := by
        rw [res_add, res_step]
      have key := hA T y r h1 hT hg (ne_of_res (hdg := hdg) (by rwa [map_add, ← res_eq]))
        (ne_of_res (hdg := hdg) (by
          rw [map_add, map_natCast]
          exact fun c => hr (eq_neg_of_add_eq_zero_left c)))
      refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_) key
      have hu' := Finset.mem_range.1 hu
      have second : (F u (ZMod.castHom hgM (ZMod g) y + T - H + u) + F u (r + u))
          * A (T + u) (y + (step H r : ZMod M)) = 0 := by
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        swap
        · have : A (T + u) (y + (step H r : ZMod M)) = 0 := by
            by_contra c
            have := (ihA (T + u) (by omega) (by omega) _ c).1
            rw [res_shifted] at this
            exact hyr this
          rw [this, mul_zero]
        rw [Nat.cast_zero, add_zero, add_zero, add_zero]
        by_cases q0 : q = 0
        · have Ba : B (-(H : ZMod d)) = 0 := by
            have := L.refl 0
            rwa [sub_zero, L.blank, neg_zero] at this
          rw [L.lead, L.lead, map_sub, map_add, map_natCast, map_natCast, ← res_eq, ← hq, q0,
            hend, zero_sub, Ba, L.blank, add_zero, zero_mul]
        · rw [twoA _ (by rwa [res_shifted]) (by
            rw [res_shifted]
            exact fun c => q0 (by linear_combination c - hend)), mul_zero]
      rw [second, add_zero]
    intro x hx
    by_cases a : res hdg hgM x = 0
    · by_cases b : res hdg hgM x + T = 0
      · exact ⟨a, b⟩
      exfalso
      have hy : turned κ D T (κ - x - T) = D T x := turn T x
      refine hx (hy ▸ mixed _ hD' ih' two' (fun z hz hz' => cl' T z h1 hT hz hz') _ ?_ ?_) <;>
        rw [res_turn]
      · exact fun c => b (by linear_combination (-1 : ZMod d) * c)
      · rw [a]; ring
    · exfalso
      by_cases b : res hdg hgM x + T = 0
      · exact hx (mixed D hD ih two (fun z hz hz' => cl T z h1 hT hz hz') x a b)
      · exact hx (two x a b)

end SkewExistenceAyb.Placements
