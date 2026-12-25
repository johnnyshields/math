/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Shifted

/-!
# Upper comparisons at a positive remainder

The growth of `prop:upper-chain`, with reach `0`.  Starts live in `ℤ/M`, the profiles `F u` on
`ℤ/b` (here `F u i = [Y]_{i, i - u}`, so the paper's `F_u(t)` is `F u (t + u)`), and `Δ T x` is the
individual difference at reach `T` and start `x`.

* `Placement0`, `Placement0.identity`: `eq:nested-upper-law` obtained by subtracting `eq:ordered`
  on two boards, with the shift `1 ≤ h ≤ b`.
* `growth_step`: the step `D → E` above a reach threshold.
* `upper_confined`: from the comparison at `d` above `c mod d`, along the grid chain, every
  nonzero difference above `c mod d` is an interval `[x, x + c mod D']` with `D' ∣ x`, or has
  start on `D` and end on `c mod D`: `eq:nested-intervals`.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb.Columns SkewExistenceAyb.Placements Finset

variable {d D E b M c U θ : ℕ} {K : Type*} [Field K] [CharZero K] {hbM : b ∣ M}
  {F : ℕ → ZMod b → K} {Δ : ℕ → ZMod M → K}

/-- The representative in `[1, b]` of a residue. -/
def upShift (r : ZMod b) : ℕ := (r - 1).val + 1

lemma cast_upShift [NeZero b] (r : ZMod b) : (upShift r : ZMod b) = r := by
  rw [upShift, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, sub_add_cancel]

lemma res_upShift [NeZero b] (hDb : D ∣ b) (r : ZMod b) :
    res hDb hbM (upShift r : ZMod M) = ZMod.castHom hDb (ZMod D) r := by
  unfold res
  rw [map_natCast (ZMod.castHom hbM (ZMod b)), cast_upShift]

/-- Two placements of one test with reach `0`: the two boards, the common derivative and
quadratic part, the lists as multipliers, common fixed terms, and the individual differences as
the two moving families. -/
structure Placement0 (hbM : b ∣ M) (F : ℕ → ZMod b → K) (U : ℕ) (Δ : ℕ → ZMod M → K) (T : ℕ)
    (x : ZMod M) (r : ZMod b) where
  B₁ : Board K
  B₂ : Board K
  x₁ : ℕ
  x₂ : ℕ
  reach₁ : B₁.e = 0
  reach₂ : B₂.e = 0
  bound₁ : B₁.l < U
  bound₂ : B₂.l < U
  le_t₁ : upShift r ≤ B₁.l
  le_t₂ : upShift r ≤ B₂.l
  le_I₁ : x₁ + upShift r ≤ B₁.l
  le_I₂ : x₂ + upShift r ≤ B₂.l
  le_J₁ : x₁ + T ≤ B₁.l
  le_J₂ : x₂ + T ≤ B₂.l
  deriv_eq : B₁.deriv (x₁ + upShift r) (B₁.l - (x₁ + T)) (B₁.l - upShift r)
    = B₂.deriv (x₂ + upShift r) (B₂.l - (x₂ + T)) (B₂.l - upShift r)
  quad_eq : quadPart B₁.X (x₁ + upShift r) (B₁.l - (x₁ + T)) (B₁.l - upShift r)
    = quadPart B₂.X (x₂ + upShift r) (B₂.l - (x₂ + T)) (B₂.l - upShift r)
  arm_start₁ : ∀ u < U, B₁.arm u (x₁ + upShift r) = F u (ZMod.castHom hbM (ZMod b) x + r)
  arm_start₂ : ∀ u < U, B₂.arm u (x₂ + upShift r) = F u (ZMod.castHom hbM (ZMod b) x + r)
  arm_col₁ : ∀ u < U, B₁.arm u (B₁.l - upShift r) = -F u (r + u)
  arm_col₂ : ∀ u < U, B₂.arm u (B₂.l - upShift r) = -F u (r + u)
  arm_end₁ : ∀ u < U, B₁.arm u (B₁.l - (x₁ + T)) = -F u (ZMod.castHom hbM (ZMod b) x + T + u)
  arm_end₂ : ∀ u < U, B₂.arm u (B₂.l - (x₂ + T)) = -F u (ZMod.castHom hbM (ZMod b) x + T + u)
  fixed_open : ∀ u < U, F u (ZMod.castHom hbM (ZMod b) x + T + u)
    * (B₁.ent ((upShift r : ℤ) - T - u) (upShift r)
      - B₂.ent ((upShift r : ℤ) - T - u) (upShift r)) = 0
  fixed_close : ∀ u < U, F u (ZMod.castHom hbM (ZMod b) x + r)
    * (B₁.ent ((B₁.l : ℤ) - upShift r) ((B₁.l : ℤ) - upShift r + T + u)
      - B₂.ent ((B₂.l : ℤ) - upShift r) ((B₂.l : ℤ) - upShift r + T + u)) = 0
  first : ∀ u < U, (F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u))
    * (B₁.ent ((x₁ : ℤ) - u) (x₁ + T) - B₂.ent ((x₂ : ℤ) - u) (x₂ + T)
      - Δ (T + u) (x - u)) = 0
  second : ∀ u < U, (F u (ZMod.castHom hbM (ZMod b) x + T + u) + F u (r + u))
    * (B₁.ent (x₁ + upShift r) (x₁ + T + upShift r + u)
      - B₂.ent (x₂ + upShift r) (x₂ + T + upShift r + u)
      - Δ (T + u) (x + (upShift r : ZMod M))) = 0

omit [CharZero K] in
/-- **`eq:nested-upper-law`** from two placements. -/
theorem Placement0.identity {T : ℕ} {x : ZMod M} {r : ZMod b}
    (P : Placement0 hbM F U Δ T x r) :
    ∑ u ∈ range U,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T + u) + F u (r + u))
          * Δ (T + u) (x + (upShift r : ZMod M))) = 0 := by
  have ht : 0 < upShift r := Nat.succ_pos _
  have h1 := P.B₁.ordered_arms (x := P.x₁) (T := T) (t := upShift r)
    (I := P.x₁ + upShift r) (J := P.x₁ + T) (U := U) (by rw [P.reach₁]; push_cast; ring)
    (by push_cast; ring) P.le_I₁ P.le_J₁ ht P.le_t₁ (by rw [P.reach₁, zero_add]; exact P.bound₁)
  have h2 := P.B₂.ordered_arms (x := P.x₂) (T := T) (t := upShift r)
    (I := P.x₂ + upShift r) (J := P.x₂ + T) (U := U) (by rw [P.reach₂]; push_cast; ring)
    (by push_cast; ring) P.le_I₂ P.le_J₂ ht P.le_t₂ (by rw [P.reach₂, zero_add]; exact P.bound₂)
  rw [P.deriv_eq, P.quad_eq, h2] at h1
  have key := sub_eq_zero.2 (add_right_cancel h1).symm
  rw [← sum_sub_distrib] at key
  refine Eq.trans (sum_congr rfl fun u hu => ?_) key
  have hu' := mem_range.1 hu
  have s₁ : (((P.x₁ + T : ℕ)) : ℤ) + upShift r - P.B₁.e + u = P.x₁ + T + upShift r + u := by
    rw [P.reach₁]; push_cast; ring
  have s₂ : (((P.x₂ + T : ℕ)) : ℤ) + upShift r - P.B₂.e + u = P.x₂ + T + upShift r + u := by
    rw [P.reach₂]; push_cast; ring
  have f := P.first u hu'
  have g := P.second u hu'
  simp only [Board.arms, s₁, s₂, P.arm_start₁ u hu', P.arm_start₂ u hu', P.arm_col₁ u hu',
    P.arm_col₂ u hu', P.arm_end₁ u hu', P.arm_end₂ u hu']
  push_cast at f g ⊢
  linear_combination -f - g + P.fixed_open u hu' + P.fixed_close u hu'

/-- `eq:nested-upper-law` at every reach above `θ` and every start and shift private at `D`. -/
def OrderedZero (θ : ℕ) (hDb : D ∣ b) (hbM : b ∣ M) (F : ℕ → ZMod b → K) (U : ℕ)
    (Δ : ℕ → ZMod M → K) : Prop :=
  ∀ (T : ℕ) (x : ZMod M) (r : ZMod b), θ < T → res hDb hbM x ≠ 0 →
    res hDb hbM x + ZMod.castHom hDb (ZMod D) r ≠ 0 →
    ∑ u ∈ range U,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T + u) + F u (r + u))
          * Δ (T + u) (x + (upShift r : ZMod M))) = 0

/-- Every admissible test either vanishes or is placed twice. -/
theorem orderedZero_of_placed {hDb : D ∣ b}
    (H : ∀ (T : ℕ) (x : ZMod M) (r : ZMod b), θ < T → res hDb hbM x ≠ 0 →
      res hDb hbM x + ZMod.castHom hDb (ZMod D) r ≠ 0 →
      (∑ u ∈ range U,
        ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * Δ (T + u) (x - u)
          + (F u (ZMod.castHom hbM (ZMod b) x + T + u) + F u (r + u))
            * Δ (T + u) (x + (upShift r : ZMod M))) = 0)
        ∨ Nonempty (Placement0 hbM F U Δ T x r)) : OrderedZero θ hDb hbM F U Δ :=
  fun T x r hT hx hr => (H T x r hT hx hr).elim id fun ⟨P⟩ => P.identity

omit [CharZero K] in
/-- The identity at the starts private at `D` gives it at those private at a divisor `d`. -/
lemma OrderedZero.of_dvd {hdb : d ∣ b} {hDb : D ∣ b} (hdD : d ∣ D)
    (h : OrderedZero θ hDb hbM F U Δ) : OrderedZero θ hdb hbM F U Δ := by
  have e : ∀ w : ZMod b, ZMod.castHom hdD (ZMod d) (ZMod.castHom hDb (ZMod D) w)
      = ZMod.castHom hdb (ZMod d) w := fun w => by
    have : (ZMod.castHom hdD (ZMod d)).comp (ZMod.castHom hDb (ZMod D))
        = ZMod.castHom hdb (ZMod d) := RingHom.ext_zmod _ _
    rw [← this, RingHom.comp_apply]
  intro T x r hT hx hr
  refine h T x r hT (fun c => hx ?_) (fun c => hr ?_)
  · unfold res at c ⊢
    rw [← e, c, map_zero]
  · unfold res at c ⊢
    rw [← e, ← e, ← map_add, c, map_zero]

/-- `eq:reach-increment` at reach `0`. -/
theorem reach_increment0 [NeZero b] {hDb : D ∣ b} {hEb : E ∣ b} (hDE : D ∣ E)
    (hO : OrderedZero θ hDb hbM F U Δ) {T i : ℕ} {x : ZMod M} (hi0 : 0 < i) (hiD : i < D)
    (hiT : θ + i < T) (hiU : i < U) (hx : res hDb hbM x = 0)
    (level : ∀ T' y, T - i ≤ T' → Δ T' y ≠ 0 → res hDb hbM y = 0)
    (higher : ∀ T' y, T < T' → Δ T' y ≠ 0 → res hEb hbM y = 0)
    (per : ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 → ZMod.castHom hDb (ZMod D) r ≠ 0 →
      F i (r + w) = F i r)
    (hne : Δ T x ≠ 0) (z : ZMod b) (hz : ZMod.castHom hDb (ZMod D) z ≠ 0) :
    F i (z + ZMod.castHom hbM (ZMod b) x) = F i z := by
  classical
  set εD := ZMod.castHom hDb (ZMod D) with hεD
  set εE := ZMod.castHom hEb (ZMod E) with hεE
  set χ := ZMod.castHom hbM (ZMod b) x with hχ
  have comp : ∀ w, εE w = εE z → εD w = εD z := by
    intro w hw
    have e : (ZMod.castHom hDE (ZMod D)).comp εE = εD := RingHom.ext_zmod _ _
    rw [← e, RingHom.comp_apply, RingHom.comp_apply, hw]
  have hχD : εD χ = 0 := hx
  have iD : (i : ZMod D) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' => absurd (Nat.le_of_dvd hi0 h') (not_le.2 hiD)
  have rx : res hDb hbM (x + (i : ZMod M)) = (i : ZMod D) := by
    rw [res_add, res_natCast, hx, zero_add]
  set S : Finset (ZMod b) := univ.filter (fun r => εE (r + i) = εE z) with hS
  have hmem : ∀ r, r ∈ S ↔ εE (r + i) = εE z := fun r => by simp [hS]
  have hSne : S.Nonempty := ⟨z - i, (hmem _).2 (by rw [sub_add_cancel])⟩
  have off : ∀ r ∈ S, εD r + (i : ZMod D) ≠ 0 := by
    intro r hr
    have := comp _ ((hmem r).1 hr)
    rw [map_add, map_natCast] at this
    rwa [this]
  have id : ∀ r ∈ S, ∑ u ∈ range U,
      (F u (χ + i + r) - F u (r + u)) * Δ (T - i + u) (x + i - u) = 0 := by
    intro r hr
    have h0 := hO (T - i) (x + i) r (by omega) (by rw [rx]; exact iD)
      (by rw [rx, add_comm, ← hεD]; exact off r hr)
    rw [map_add, map_natCast, ← hχ] at h0
    refine Eq.trans (sum_congr rfl fun u _ => ?_) h0
    have z2 : Δ (T - i + u) (x + i + (upShift r : ZMod M)) = 0 := by
      by_contra hc
      have e := level _ _ (by omega) hc
      rw [res_add, rx, res_upShift hDb r, ← hεD, add_comm] at e
      exact off r hr e
    rw [z2, mul_zero, add_zero]
  have total := sum_eq_zero id
  rw [sum_comm, sum_eq_single i] at total
  rotate_left
  · intro u _ hu
    by_cases h0 : Δ (T - i + u) (x + i - u) = 0
    · simp only [h0, mul_zero, sum_const_zero]
    have hD := level _ _ (by omega) h0
    rw [res_sub, rx, res_natCast, sub_eq_zero] at hD
    have hiu : i < u := by
      by_contra hc
      have : ((i - u : ℕ) : ZMod D) = 0 := by rw [Nat.cast_sub (by omega), hD, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have hE := higher _ _ (by omega) h0
    have hy : εE (χ + i - u) = 0 := by
      have : ZMod.castHom hbM (ZMod b) (x + i - u) = χ + i - u := by
        rw [map_sub, map_add, map_natCast, map_natCast]
      rw [← this]
      exact hE
    have perm : ∑ r ∈ S, F u (χ + i + r) = ∑ r ∈ S, F u (r + u) := by
      refine sum_equiv (Equiv.addRight (χ + i - u)) (fun r => ?_) (fun r _ => ?_)
      · rw [hmem, hmem, Equiv.coe_addRight,
          show r + (χ + i - u) + i = r + i + (χ + i - u) by ring, map_add εE (r + i), hy,
          add_zero]
      · rw [Equiv.coe_addRight]
        congr 1
        ring
    rw [← sum_mul, sum_sub_distrib, perm, sub_self, zero_mul]
  · intro hc
    exact absurd (mem_range.2 hiU) hc
  have lead : ∀ r ∈ S, (F i (χ + i + r) - F i (r + i)) * Δ (T - i + i) (x + i - i)
      = (F i (z + χ) - F i z) * Δ T x := by
    intro r hr
    have hr' := (hmem r).1 hr
    have hw : εE (r + i - z) = 0 := by rw [map_sub, hr', sub_self]
    have p1 := per _ z hw hz
    have p2 := per _ (z + χ) hw (by
      rw [map_add, hχD, add_zero]; exact hz)
    rw [show z + (r + i - z) = r + i by ring] at p1
    rw [show z + χ + (r + i - z) = χ + i + r by ring] at p2
    rw [p1, p2, Nat.sub_add_cancel (show i ≤ T by omega), add_sub_cancel_right]
  rw [sum_congr rfl lead, sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hne)

/-- One step `D → E` of the growth: the profiles below `D` have the shifts in `E ℤ` off the
`D`-grid, and a `D`-multiple preserving them away from the omitted class `c` is in `E ℤ`. -/
structure UpperStep (c : ℕ) (F : ℕ → ZMod b → K) (D E : ℕ) : Prop where
  dvd : D ∣ E
  dvd_left : D ∣ b
  dvd_right : E ∣ b
  per : ∀ i, 0 < i → i < D → ∀ w r : ZMod b, ZMod.castHom dvd_right (ZMod E) w = 0 →
    ZMod.castHom dvd_left (ZMod D) r ≠ 0 → F i (r + w) = F i r
  grow : ∀ y : ZMod b, ZMod.castHom dvd_left (ZMod D) y = 0 →
    (∀ i, 0 < i → i < D → ∀ z : ZMod b,
      (ZMod.castHom dvd_left (ZMod D) z ≠ 0 ∨ (i : ZMod D) + c ≠ 0) → F i (z + y) = F i z) →
    ZMod.castHom dvd_right (ZMod E) y = 0

/-- **The growth step above a threshold** `τ`. -/
theorem growth_step0 [NeZero b] {τ : ℕ} (s : UpperStep c F D E)
    (hO : OrderedZero θ s.dvd_left hbM F U Δ) (hθ : θ ≤ τ) (hDU : D ≤ U)
    (refl : ∀ i < D, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    (level : ∀ T y, τ < T → Δ T y ≠ 0 → res s.dvd_left hbM y = 0)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0) :
    ∀ T x, D + τ ≤ T → Δ T x ≠ 0 → res s.dvd_right hbM x = 0 := by
  obtain ⟨Tm, hTm⟩ := hbig
  intro T
  induction hn : Tm + 1 - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro x hT hne
    by_cases hlarge : Tm < T
    · exact absurd (hTm T hlarge x) hne
    have higher : ∀ T' y, T < T' → Δ T' y ≠ 0 → res s.dvd_right hbM y = 0 := fun T' y h' hy =>
      IH (Tm + 1 - T') (by omega) T' rfl y (by omega) hy
    have hD0 : 0 < D := Nat.pos_of_ne_zero fun e => by
      have := s.dvd_left
      rw [e, zero_dvd_iff] at this
      exact NeZero.ne b this
    have hx : res s.dvd_left hbM x = 0 := level T x (by omega) hne
    refine s.grow _ hx fun i hi0 hiD z hz => ?_
    have inc : ∀ z : ZMod b, ZMod.castHom s.dvd_left (ZMod D) z ≠ 0 →
        F i (z + ZMod.castHom hbM (ZMod b) x) = F i z := fun z hz =>
      reach_increment0 (hEb := s.dvd_right) s.dvd hO hi0 hiD (by omega) (by omega) hx
        (fun T' y h' hy => level T' y (by omega) hy) higher (s.per i hi0 hiD) hne z hz
    by_cases hz0 : ZMod.castHom s.dvd_left (ZMod D) z = 0
    swap
    · exact inc z hz0
    have hH := hz.resolve_left (fun c' => c' hz0)
    set χ := ZMod.castHom hbM (ZMod b) x with hχ
    set w : ZMod b := (c : ZMod b) + i - z - χ with hw
    have hwD : ZMod.castHom s.dvd_left (ZMod D) w ≠ 0 := by
      have hχD : ZMod.castHom s.dvd_left (ZMod D) χ = 0 := hx
      rw [hw, map_sub, map_sub, hz0, hχD, sub_zero, sub_zero, map_add, map_natCast, map_natCast]
      intro e
      exact hH (by linear_combination e)
    have e1 := refl i hiD (z + χ)
    have e2 := refl i hiD z
    rw [show (c : ZMod b) + i - (z + χ) = w by rw [hw]; ring] at e1
    rw [show (c : ZMod b) + i - z = w + χ by rw [hw]; ring, inc w hwD, e1] at e2
    exact neg_injective e2

/-- The grids reached from `d`. -/
inductive Grid (c d : ℕ) (F : ℕ → ZMod b → K) : ℕ → Prop
  | base : Grid c d F d
  | succ {D E : ℕ} : Grid c d F D → UpperStep c F D E → Grid c d F E

omit [Field K] [CharZero K] in
lemma Grid.dvd {hdb : d ∣ b} (h : Grid c d F D) : d ∣ D ∧ D ∣ b := by
  induction h with
  | base => exact ⟨dvd_rfl, hdb⟩
  | succ _ s ih => exact ⟨ih.1.trans s.dvd, s.dvd_right⟩

/-- **`eq:nested-intervals`.**  From the comparison at `d` above `c mod d`, at every grid `D` a
nonzero difference of reach above `c mod d` is either one of the intervals
`[x, x + c mod D']`, `D' ∣ x`, of an earlier grid, or starts on `D` and ends on `c mod D`.  `κ` is
the center of the turn. -/
theorem upper_confined [NeZero b] {hdb : d ∣ b} (hU : b ≤ U) {κ : ZMod M}
    (hκ : ZMod.castHom hbM (ZMod b) κ = c) (hO : OrderedZero (c % d) (dvd_refl b) hbM F U Δ)
    (hO' : OrderedZero (c % d) (dvd_refl b) hbM F U (turned κ Δ))
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    (base : ∀ T x, c % d < T → Δ T x ≠ 0 → res hdb hbM x = 0 ∧ (T : ZMod d) = c)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0) (hD : Grid c d F D) :
    ∀ T x, c % d < T → Δ T x ≠ 0 →
      (∃ (D' : ℕ) (h : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ res h hbM x = 0) ∨
        (c % D < T ∧ ∃ h : D ∣ b, res h hbM x = 0 ∧ (T : ZMod D) = c) := by
  have resκ : ∀ {m : ℕ} (h : m ∣ b), res h hbM κ = (c : ZMod m) := fun h => by
    unfold res
    rw [hκ, map_natCast]
  induction hD with
  | base => exact fun T x hT hne => Or.inr ⟨hT, hdb, base T x hT hne⟩
  | @succ D E hD s ih =>
    obtain ⟨hdD, hDb⟩ := hD.dvd (hdb := hdb)
    have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
    have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDb hb0
    have hE0 : 0 < E := Nat.pos_of_dvd_of_pos s.dvd_right hb0
    have hDleb : D ≤ b := Nat.le_of_dvd hb0 hDb
    set τ := c % D with hτ
    have hτc : ((τ : ℕ) : ZMod D) = c := by rw [hτ, ZMod.natCast_mod]
    have hdτ : c % d ≤ τ := by
      rw [hτ, ← Nat.mod_mod_of_dvd c hdD]
      exact Nat.mod_le _ _
    -- everything above `c mod D` is compared at `D`
    have above : ∀ T x, τ < T → Δ T x ≠ 0 → res hDb hbM x = 0 ∧ (T : ZMod D) = c := by
      intro T x hT hne
      rcases ih T x (by omega) hne with ⟨D', -, -, hD'D, hTD', -⟩ | ⟨-, _, h⟩
      · have : c % D' ≤ τ := by
          rw [hτ, ← Nat.mod_mod_of_dvd c hD'D]
          exact Nat.mod_le _ _
        omega
      · exact h
    have far : ∀ T x, τ < T → Δ T x ≠ 0 → D + τ ≤ T := by
      intro T x hT hne
      have e := (above T x hT hne).2
      rw [← hτc, CharP.natCast_eq_natCast (ZMod D) D] at e
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hT.le).1 e.symm)
      omega
    have turn : ∀ (t : ℕ) (y : ZMod M), turned κ Δ t (κ - y - t) = Δ t y := fun t y => by
      unfold turned
      congr 1
      ring
    have h1 := growth_step0 (τ := τ) s (hO.of_dvd hDb) hdτ (by omega)
      (fun i hi w => refl i (by omega) w) (fun T y hT hy => (above T y hT hy).1) hbig
    have h2 := growth_step0 (τ := τ) (Δ := turned κ Δ) s (hO'.of_dvd hDb) hdτ (by omega)
      (fun i hi w => refl i (by omega) w) (fun T y hT hy => by
        have e := (above T _ hT hy).2
        have e' := (above T _ hT hy).1
        rw [res_sub, res_sub, resκ hDb, res_natCast] at e'
        linear_combination -e' - e)
      (hbig.imp fun _ H t ht y => H t ht _)
    intro T x hT hne
    by_cases hτT : τ < T
    swap
    · rcases ih T x hT hne with ⟨D', h, hg, hD'D, hrest⟩ | ⟨h, -⟩
      · exact Or.inl ⟨D', h, hg, hD'D.trans s.dvd, hrest⟩
      · exact absurd h hτT
    have x0 := h1 T x (far T x hτT hne) hne
    have xe := h2 T (κ - x - T) (far T x hτT hne) (by rwa [turn])
    rw [res_sub, res_sub, resκ s.dvd_right, res_natCast, x0, sub_zero, sub_eq_zero] at xe
    by_cases hE : c % E < T
    · exact Or.inr ⟨hE, s.dvd_right, x0, xe.symm⟩
    · have hTE : T = c % E := by
        have e : (T : ZMod E) = ((c % E : ℕ) : ZMod E) := by rw [ZMod.natCast_mod, xe]
        rw [CharP.natCast_eq_natCast (ZMod E) E] at e
        have h1 := Nat.mod_lt c hE0
        have := e
        unfold Nat.ModEq at this
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_mod] at this
      exact Or.inl ⟨E, s.dvd_right, hD.succ s, dvd_rfl, hTE, x0⟩

/-! ### A smallest instance -/

/-- The profiles of the instance: only grade `1` is nonzero. -/
private def exF (u : ℕ) (w : ZMod 4) : ℚ :=
  if u = 1 then (if w = 0 then 1 else if w = 3 then -1 else 0) else 0

/-- One difference of reach `6` at the start `0`. -/
private def exΔ (T : ℕ) (x : ZMod 4) : ℚ := if T = 6 ∧ x = 0 then 1 else 0

/-- The hypotheses of `upper_confined` hold with a nonzero difference and a step `2 → 4`. -/
theorem upper_confined_nonvacuous :
    ∃ (F : ℕ → ZMod 4 → ℚ) (Δ : ℕ → ZMod 4 → ℚ) (hdb : 2 ∣ 4),
      OrderedZero (2 % 2) (dvd_refl 4) (dvd_refl 4) F 4 Δ ∧
      OrderedZero (2 % 2) (dvd_refl 4) (dvd_refl 4) F 4 (turned 2 Δ) ∧
      (∀ i < 4, ∀ w : ZMod 4, F i ((2 : ℕ) + i - w) = -F i w) ∧
      (∀ T x, 2 % 2 < T → Δ T x ≠ 0 → res hdb (dvd_refl 4) x = 0 ∧ (T : ZMod 2) = (2 : ℕ)) ∧
      (∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0) ∧ Grid 2 2 F 4 ∧ Δ 6 0 ≠ 0 := by
  have hdb : 2 ∣ 4 := by norm_num
  have refl : ∀ i < 4, ∀ w : ZMod 4, exF i ((2 : ℕ) + i - w) = -exF i w := by
    intro i _ w
    by_cases hi : i = 1
    · subst hi
      have key : ∀ w : ZMod 4, (if (2 : ℕ) + (1 : ℕ) - w = (0 : ZMod 4) then (1 : ℤ)
          else if (2 : ℕ) + (1 : ℕ) - w = (3 : ZMod 4) then -1 else 0)
          = -(if w = 0 then 1 else if w = 3 then -1 else 0) := by decide
      have := congrArg (Int.cast : ℤ → ℚ) (key w)
      simpa [exF, apply_ite (Int.cast : ℤ → ℚ)] using this
    · simp [exF, hi]
  have supp : ∀ T x, exΔ T x ≠ 0 → T = 6 ∧ x = 0 := by
    intro T x h
    by_contra c
    exact h (ite_eq_right c)
  have turnedΔ : turned (2 : ZMod 4) exΔ = exΔ := by
    funext T x
    unfold turned exΔ
    refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩ rfl rfl
    · subst h1
      have key : ∀ x : ZMod 4, 2 - x - ((6 : ℕ) : ZMod 4) = 0 → x = 0 := by decide
      exact key x h2
    · subst h1 h2
      decide
  have ordered : OrderedZero (2 % 2) (dvd_refl 4) (dvd_refl 4) exF 4 exΔ := by
    intro T x r _ _ _
    have hc : ∀ y : ZMod 4, ZMod.castHom (dvd_refl 4) (ZMod 4) y = y := fun y => by simp
    refine sum_eq_zero fun u _ => ?_
    have h1 : (exF u (ZMod.castHom (dvd_refl 4) (ZMod 4) x + r) - exF u (r + u))
        * exΔ (T + u) (x - u) = 0 := by
      by_cases h : exΔ (T + u) (x - u) = 0
      · rw [h, mul_zero]
      have hx := sub_eq_zero.1 (supp _ _ h).2
      rw [hc, hx, add_comm r, sub_self, zero_mul]
    have h2 : (exF u (ZMod.castHom (dvd_refl 4) (ZMod 4) x + T + u) + exF u (r + u))
        * exΔ (T + u) (x + (upShift r : ZMod 4)) = 0 := by
      by_cases h : exΔ (T + u) (x + (upShift r : ZMod 4)) = 0
      · rw [h, mul_zero]
      obtain ⟨hT, hx⟩ := supp _ _ h
      rw [cast_upShift] at hx
      have e : ZMod.castHom (dvd_refl 4) (ZMod 4) x + T + u
          = ((2 : ℕ) : ZMod 4) + u - (r + u) := by
        rw [hc, eq_neg_of_add_eq_zero_left hx, add_assoc, ← Nat.cast_add T u, hT]
        have h6 : ((6 : ℕ) : ZMod 4) = ((2 : ℕ) : ZMod 4) := by decide
        rw [h6]
        ring
      have hu : u < 4 := by
        rename_i hu
        exact mem_range.1 hu
      rw [e, refl u hu, neg_add_cancel, zero_mul]
    rw [h1, h2, add_zero]
  refine ⟨exF, exΔ, hdb, ordered, turnedΔ.symm ▸ ordered, refl, fun T x _ h => ?_,
    ⟨6, fun T hT x => ?_⟩,
    Grid.succ Grid.base ⟨hdb, hdb, dvd_rfl, fun i _ _ w r hw _ => ?_, fun y hy h => ?_⟩, ?_⟩
  · obtain ⟨rfl, rfl⟩ := supp T x h
    exact ⟨by simp [res], by decide⟩
  · exact ite_eq_right fun c => by omega
  · have : w = 0 := by simpa using hw
    rw [this, add_zero]
  · have h' := h 1 one_pos (by omega)
    have key : ∀ y : ZMod 4, ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) y = 0 →
        y = 0 ∨ y = 2 := by decide
    rcases key y hy with rfl | rfl
    · simp
    · have e := h' 0 (Or.inr (by decide))
      have v : exF 1 (0 + 2) = 0 ∧ exF 1 0 = 1 := by
        have a : (2 : ZMod 4) ≠ 0 := by decide
        have b : (2 : ZMod 4) ≠ 3 := by decide
        simp [exF, a, b]
      rw [v.1, v.2] at e
      exact absurd e zero_ne_one
  · simp [exΔ]

end SkewExistenceAyb.Slab
