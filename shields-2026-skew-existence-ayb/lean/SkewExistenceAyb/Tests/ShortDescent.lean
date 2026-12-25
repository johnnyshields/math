/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.ShortLevels
import SkewExistenceAyb.Slab.UpperDescent

/-!
# `eq:nested-intervals` with reach-dependent margins

The differences `Δ T y` are zero outside the starts `0 < y`, `y + b + T < l`.  The identity of
`eq:nested-upper-law` is used at the starts `b + (c - T) ≤ y`, `y + T + 2b ≤ l`, and no profile
height enters.  Representatives are taken at distance `b + (c - T)` from both ends: above `c`
that is distance `b`.

* `compared_short`: every difference of reach above `c mod d` is compared at `d`.
* `confined_short`: `eq:nested-intervals`.
-/

namespace SkewExistenceAyb.Tests.Short

open SkewExistenceAyb.Columns SkewExistenceAyb.Slab Finset

variable {d b c l U Tm : ℕ} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
  {B : ZMod d → 𝕜} {F : ℕ → ZMod b → 𝕜} {Δ : ℕ → ℕ → 𝕜}

/-- A start of the difference of reach `T`: both intervals are proper. -/
def Valid (l b T y : ℕ) : Prop := 0 < y ∧ y + b + T < l

/-- A start at which the identity is used. -/
def Id (l b c T y : ℕ) : Prop := b + (c - T) ≤ y ∧ y + T + 2 * b ≤ l

/-- A start at distance `b + (c - T)` from both ends. -/
def Inner (l b c T y : ℕ) : Prop := b + (c - T) ≤ y ∧ y + T + b + (b + (c - T)) ≤ l

lemma Inner.id {T y : ℕ} (h : Inner l b c T y) : Id l b c T y := by
  unfold Inner at h
  unfold Id
  omega

lemma Inner.valid {T y : ℕ} (hb : 0 < b) (h : Inner l b c T y) : Valid l b T y := by
  unfold Inner at h
  unfold Valid
  omega

/-- The turned family. -/
def flip (l b : ℕ) (Δ : ℕ → ℕ → 𝕜) (T y : ℕ) : 𝕜 :=
  if 0 < y ∧ y + b + T < l then Δ T (l - b - T - y) else 0

omit [CharZero 𝕜] in
lemma flip_valid {T y : ℕ} (h : Valid l b T y) : flip l b Δ T y = Δ T (l - b - T - y) :=
  ite_eq_left h

omit [CharZero 𝕜] in
lemma flip_supp {T y : ℕ} (h : flip l b Δ T y ≠ 0) : Valid l b T y := by
  unfold flip at h
  split_ifs at h with c
  · exact c
  · exact absurd rfl h

lemma valid_flip {T y : ℕ} (h : Valid l b T y) : Valid l b T (l - b - T - y) := by
  unfold Valid at *
  omega

lemma inner_flip {T y : ℕ} (h : Inner l b c T y) : Inner l b c T (l - b - T - y) := by
  unfold Inner at *
  omega

lemma flip_turn {T y : ℕ} (h : Valid l b T y) : l - b - T - (l - b - T - y) = y := by
  unfold Valid at h
  omega

omit [CharZero 𝕜] in
lemma flip_flip {T y : ℕ} (h : Valid l b T y) : flip l b Δ T (l - b - T - y) = Δ T y := by
  rw [flip_valid (valid_flip h), flip_turn h]

lemma cast_flip {n T y : ℕ} (hn : n ∣ b) (hl : (l : ZMod b) = c) (h : Valid l b T y) :
    ((l - b - T - y : ℕ) : ZMod n) = (c : ZMod n) - T - y := by
  unfold Valid at h
  have e : ((l : ℕ) : ZMod n) = c := by
    have := congrArg (ZMod.castHom hn (ZMod n)) hl
    rwa [map_natCast, map_natCast] at this
  have eb : ((b : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hn
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), e, eb]
  ring

lemma cast_of_cast {n y z : ℕ} (hn : n ∣ b) (h : (y : ZMod b) = z) : (y : ZMod n) = z := by
  have := congrArg (ZMod.castHom hn (ZMod n)) h
  rwa [map_natCast, map_natCast] at this

/-- `eq:nested-upper-law` at the starts of `Id`, at reaches above `θ` and at starts and shifts
private at `D`. -/
def Ordered (θ : ℕ) {D : ℕ} (hDb : D ∣ b) (l c U : ℕ) (F : ℕ → ZMod b → 𝕜)
    (Δ : ℕ → ℕ → 𝕜) : Prop :=
  ∀ (T x : ℕ) (r : ZMod b), θ < T → Id l b c T x → (x : ZMod D) ≠ 0 →
    (x : ZMod D) + ZMod.castHom hDb (ZMod D) r ≠ 0 →
    ∑ u ∈ range U,
      ((F u ((x : ZMod b) + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * Δ (T + u) (x + upShift r)) = 0

/-- A nonzero difference is seen at an inner start of the same residue. -/
def Represented (θ l b c Tm : ℕ) (Δ : ℕ → ℕ → 𝕜) : Prop :=
  ∀ T y, θ < T → T ≤ Tm → Valid l b T y → Δ T y ≠ 0 →
    ∃ z, Inner l b c T z ∧ (z : ZMod b) = y ∧ Δ T z ≠ 0

omit [CharZero 𝕜] in
lemma Represented.flip {θ m : ℕ} (hb : 0 < b) (hl : (l : ZMod b) = c)
    (h : Represented θ l b m Tm Δ) : Represented θ l b m Tm (Short.flip l b Δ) := by
  intro T y hθ hT hy hne
  rw [flip_valid hy] at hne
  obtain ⟨z, hz, hzb, hzΔ⟩ := h T _ hθ hT (valid_flip hy) hne
  refine ⟨l - b - T - z, inner_flip hz, ?_, ?_⟩
  · rw [cast_flip dvd_rfl hl (hz.valid hb), hzb, cast_flip dvd_rfl hl hy]
    ring
  · rwa [flip_flip (hz.valid hb)]

/-- A difference of reach `T` is compared at `n`. -/
def CompAt (n c : ℕ) (Δ : ℕ → ℕ → 𝕜) (T : ℕ) : Prop :=
  ∀ y, Δ T y ≠ 0 → (y : ZMod n) = 0 ∧ (T : ZMod n) = c

omit [CharZero 𝕜] in
lemma CompAt.zero {n T : ℕ} (h : CompAt n c Δ T) (y : ℕ)
    (hp : (y : ZMod n) ≠ 0 ∨ (y : ZMod n) + T ≠ c) : Δ T y = 0 := by
  by_contra h0
  obtain ⟨h1, h2⟩ := h y h0
  exact hp.elim (· h1) (· (by rw [h1, zero_add, h2]))

omit [CharZero 𝕜] in
lemma CompAt.flip {n T : ℕ} (hn : n ∣ b) (hl : (l : ZMod b) = c) (h : CompAt n c Δ T) :
    CompAt n c (Short.flip l b Δ) T := by
  intro y hne
  have hy := flip_supp hne
  rw [flip_valid hy] at hne
  obtain ⟨h1, h2⟩ := h _ hne
  rw [cast_flip hn hl hy] at h1
  exact ⟨by linear_combination -h1 - h2, h2⟩

lemma upShift_le [NeZero b] (r : ZMod b) : upShift r ≤ b := by
  have := ZMod.val_lt (r - 1)
  unfold upShift
  omega

lemma cast_shift {n : ℕ} [NeZero b] (hn : n ∣ b) (r : ZMod b) :
    ((upShift r : ℕ) : ZMod n) = ZMod.castHom hn (ZMod n) r := by
  conv_rhs => rw [← cast_upShift r]
  rw [map_natCast]

omit [CharZero 𝕜] in
/-- The identity at a private start once the higher reaches are compared: only grade `0`
survives. -/
lemma reduce [NeZero b] {hdb : d ∣ b} (L : ListsZero hdb B F c) (hU : 0 < U)
    {T : ℕ} (ih : ∀ T', T < T' → CompAt d c Δ T') (x : ℕ) (r : ZMod b)
    (hr : (x : ZMod d) + ZMod.castHom hdb (ZMod d) r ≠ 0)
    (hid : ∑ u ∈ range U,
      ((F u ((x : ZMod b) + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * Δ (T + u) (x + upShift r)) = 0)
    (first : ∀ u, 0 < u → Δ (T + u) (x - u) = 0) :
    (B ((x : ZMod d) + ZMod.castHom hdb (ZMod d) r) - B (ZMod.castHom hdb (ZMod d) r)) * Δ T x
      + (B ((x : ZMod d) + T) + B (ZMod.castHom hdb (ZMod d) r)) * Δ T (x + upShift r) = 0 := by
  have h := hid
  rw [sum_eq_single 0] at h
  · simpa only [L.leading, Nat.cast_zero, add_zero, sub_zero, map_add, map_natCast,
      Nat.sub_zero] using h
  · intro u _ hu
    have hu0 : 0 < u := Nat.pos_of_ne_zero hu
    have z : Δ (T + u) (x + upShift r) = 0 := by
      refine (ih _ (by omega)).zero _ (Or.inl ?_)
      rw [Nat.cast_add, cast_shift hdb]
      exact hr
    rw [first u hu0, z, mul_zero, mul_zero, add_zero]
  · exact fun h => absurd (mem_range.2 hU) h

/-- **The mixed test**: a private start whose end is on the grid. -/
lemma mixed_short [NeZero d] [NeZero b] {hdb : d ∣ b} (L : ListsZero hdb B F c)
    (hU : 0 < U) (supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y) {T : ℕ}
    (ih : ∀ T', T < T' → CompAt d c Δ T')
    (two : ∀ y : ℕ, (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → Δ T y = 0)
    (x : ℕ) (hx : (x : ZMod d) ≠ 0) (hx' : (x : ZMod d) + T = c)
    (hid : ∀ r : ZMod b, (x : ZMod d) + ZMod.castHom hdb (ZMod d) r ≠ 0 → ∑ u ∈ range U,
      ((F u ((x : ZMod b) + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * Δ (T + u) (x + upShift r)) = 0) :
    Δ T x = 0 := by
  classical
  obtain ⟨q, hxq, hmove⟩ : ∃ q : ZMod d, (x : ZMod d) + q ≠ 0 ∧ B ((x : ZMod d) + q) ≠ B q := by
    by_contra h
    push Not at h
    refine hx (L.least _ fun q => ?_)
    have total : ∑ q : ZMod d, (B ((x : ZMod d) + q) - B q) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addLeft (x : ZMod d)) B
    rw [sum_eq_single (-(x : ZMod d))] at total
    · by_cases hq : (x : ZMod d) + q = 0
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
  have εx : ε (x : ZMod b) = (x : ZMod d) := map_natCast _ _
  have shiftv : ∀ r ∈ S, ((x + upShift r : ℕ) : ZMod d) = (x : ZMod d) + q := by
    intro r hr
    rw [Nat.cast_add, cast_shift hdb, ← hε, (hmem r).1 hr]
  have id : ∀ r ∈ S, ∑ u ∈ range U,
      ((F u ((x : ZMod b) + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * Δ (T + u) (x + upShift r)) = 0 := by
    intro r hr
    exact hid r (by rw [(hmem r).1 hr]; exact hxq)
  have total := sum_eq_zero id
  rw [sum_comm, sum_eq_single 0] at total
  rotate_left
  · intro u _ hu
    have hu0 : 0 < u := Nat.pos_of_ne_zero hu
    have hTu : T < T + u := by omega
    have second : ∀ r ∈ S, Δ (T + u) (x + upShift r) = 0 := fun r hr =>
      (ih _ hTu).zero _ (Or.inl (by rw [shiftv r hr]; exact hxq))
    rw [sum_congr rfl (g := fun r => (F u ((x : ZMod b) + r) - F u (r + u)) * Δ (T + u) (x - u))
      (fun r hr => by rw [second r hr, mul_zero, add_zero]), ← sum_mul]
    by_cases h0 : Δ (T + u) (x - u) = 0
    · rw [h0, mul_zero]
    have hux : u ≤ x := by
      have := (supp _ _ h0).1
      omega
    by_cases hxu : ((x - u : ℕ) : ZMod d) = 0
    swap
    · exact absurd ((ih _ hTu).zero _ (Or.inl hxu)) h0
    set e : ZMod b := (x : ZMod b) - u with he
    have he0 : ε e = 0 := by
      rw [Nat.cast_sub hux] at hxu
      rw [he, map_sub, map_natCast, map_natCast]
      exact hxu
    have hperm : ∑ r ∈ S, F u ((x : ZMod b) + r) = ∑ r ∈ S, F u (r + u) := by
      refine sum_equiv (Equiv.addRight e) (fun r => ?_) (fun r _ => ?_)
      · rw [hmem, hmem, Equiv.coe_addRight, map_add, he0, add_zero]
      · rw [Equiv.coe_addRight, he]
        congr 1
        ring
    rw [sum_sub_distrib, hperm, sub_self, zero_mul]
  · exact fun h => absurd (mem_range.2 hU) h
  have lead : ∀ r ∈ S,
      (F 0 ((x : ZMod b) + r) - F 0 (r + (0 : ℕ))) * Δ (T + 0) (x - 0)
        + (F 0 ((x : ZMod b) + T + (0 : ℕ)) + F 0 (r + (0 : ℕ))) * Δ (T + 0) (x + upShift r)
      = (B ((x : ZMod d) + q) - B q) * Δ T x := by
    intro r hr
    have hr' := (hmem r).1 hr
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero, L.leading, map_add, map_natCast, ← hε,
      hr', εx]
    refine add_eq_left.2 ?_
    by_cases hq : q = 0
    · have e : (x : ZMod d) + T = (c : ZMod d) - 0 := by rw [hx', sub_zero]
      rw [e, L.refl, hq, neg_add_cancel, zero_mul]
    · have hz := shiftv r hr
      rw [two _ (by rwa [hz]) (by
        rw [hz]
        exact fun e => hq (by linear_combination e - hx')), mul_zero]
  rw [sum_congr rfl lead, sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hmove)

/-- The idempotence line at two private endpoints at distance `b` from both ends, once the higher
reaches are compared. -/
def Line {n : ℕ} (θ c l b : ℕ) (B : ZMod n → 𝕜) (Δ : ℕ → ℕ → 𝕜) : Prop :=
  ∀ T x, θ < T → T < b → (∀ T', T < T' → CompAt n c Δ T') → b ≤ x → x + T + 2 * b ≤ l →
    (x : ZMod n) ≠ 0 → (x : ZMod n) + T ≠ c → (B x - B (c - T - x)) * Δ T x = 0

omit [CharZero 𝕜] in
lemma Line.flip {hdb : d ∣ b} (hl : (l : ZMod b) = c) {θ : ℕ} (hb : 0 < b)
    (supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y) (h : Line θ c l b B Δ) :
    Line θ c l b B (Short.flip l b Δ) := by
  intro T x hT hTb ih hx hx' hp hq
  have hv : Valid l b T x := by
    unfold Valid
    omega
  have ih' : ∀ T', T < T' → CompAt d c Δ T' := by
    intro T' h' y hne
    have hy := supp _ _ hne
    exact (ih T' h').flip hdb hl y (by
      rw [flip_valid hy, flip_flip hy]
      exact hne)
  have e := cast_flip hdb hl hv
  have key := h T (l - b - T - x) hT hTb ih' (by omega) (by omega)
    (by
      rw [e]
      exact fun h' => hq (by linear_combination -h'))
    (by
      rw [e]
      exact fun h' => hp (by linear_combination -h'))
  rw [e, show (c : ZMod d) - T - (c - T - x) = x by ring] at key
  rw [flip_valid hv]
  linear_combination -key

/-- **The descent**: every difference of reach above `c mod d` is compared at `d`. -/
theorem compared_short [NeZero d] [NeZero b] {hdb : d ∣ b} (L : ListsZero hdb B F c)
    (hdb' : d < b) (hU : 0 < U) (hlc : (l : ZMod b) = c) (hl : 6 * b + 2 * c ≤ l)
    (supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y)
    (hO : Ordered (c % d) hdb l c U F Δ) (hO' : Ordered (c % d) hdb l c U F (flip l b Δ))
    (hZ : Line (c % d) c l b B Δ) (rep : Represented (c % d) l b c b Δ)
    (long : ∀ T, b ≤ T → CompAt d c Δ T)
    (E : ℕ → ℕ → 𝕜) (hE : ∀ T y, Valid l b T y → Δ T y = E T y - E T (y + b))
    (twin : ∀ T, c % d < T → T < b → 2 * (c % d) = d → (T : ZMod d) = c →
      ∃ y k, 0 < k ∧ b + (c - T) ≤ y ∧ y + k * b + T + (b + (c - T)) ≤ l ∧ (y : ZMod d) = c ∧
        E T y = E T (y + k * b))
    (T : ℕ) (hT : c % d < T) : CompAt d c Δ T := by
  rcases lt_or_ge 1 d with hd1 | hd1
  swap
  · have : d = 1 := le_antisymm hd1 (Nat.pos_of_ne_zero (NeZero.ne d))
    subst this
    exact fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  induction hn : b - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    by_cases hlarge : b ≤ T
    · exact long T hlarge
    have hTb : T < b := by omega
    have ih : ∀ T', T < T' → CompAt d c Δ T' := fun T' h' =>
      IH (b - T') (by omega) T' (by omega) rfl
    have ih' : ∀ T', T < T' → CompAt d c (flip l b Δ) T' := fun T' h' =>
      (ih T' h').flip hdb hlc
    have τlift : ∀ q : ZMod d, ((upShift (q.val : ZMod b) : ℕ) : ZMod d) = q := by
      intro q
      have e : ((upShift (q.val : ZMod b) : ℕ) : ZMod b) = ((q.val : ℕ) : ZMod b) :=
        cast_upShift _
      rw [cast_of_cast hdb e, ZMod.natCast_zmod_val]
    have rep' := rep.flip hb0 hlc
    set low : ℕ → Prop := fun y => Inner l b c T y ∧ 2 * y + T + b ≤ l with hlow
    -- two private endpoints at a movable start
    have data : ∀ Γ : ℕ → ℕ → 𝕜, Ordered (c % d) hdb l c U F Γ → Line (c % d) c l b B Γ →
        (∀ T y, Γ T y ≠ 0 → Valid l b T y) → (∀ T', T < T' → CompAt d c Γ T') →
        ∀ x, low x → Γ T x ≠ 0 → (x : ZMod d) ≠ 0 → (c : ZMod d) - T - x ≠ 0 →
        (x : ZMod d) = c ∧ (c : ZMod d) + c = 0 ∧ (c : ZMod d) ≠ 0 ∧
          B c = -B 0 ∧ B c ≠ 0 ∧ B ((c : ZMod d) - T - x) = B x ∧
          ∀ y, Inner l b c T y → (y : ZMod d) = c → Γ T (y + d) = Γ T y := by
      intro Γ hOΓ hZΓ suppΓ ihΓ x lx hne hp hq
      have mirror : ∀ y : ℕ, B ((y : ZMod d) + T) = -B ((c : ZMod d) - T - y) := by
        intro y
        rw [← L.refl]
        congr 1
        ring
      have first : ∀ (y u : ℕ), (y : ZMod d) + T ≠ c → 0 < u → Γ (T + u) (y - u) = 0 := by
        intro y u hy hu0
        by_contra h0
        have hv := (suppΓ _ _ h0).1
        refine h0 ((ihΓ _ (by omega)).zero _ (Or.inr ?_))
        rw [Nat.cast_sub (by omega), Nat.cast_add]
        exact fun h => hy (by linear_combination h)
      have hP : LowData B (c : ZMod d) ((c : ZMod d) - T) (fun y : ℕ => (y : ZMod d))
          (fun y q => y + upShift (q.val : ZMod b)) (Id l b c T) low (fun y => Γ T y) := by
        refine ⟨fun y h => h.1.id, fun y q h => ⟨?_, ?_⟩, L.refl, fun y hy hp hq => ?_,
          fun y q hy hp hq hpq => ?_⟩
        · rw [Nat.cast_add, τlift]
        · have := upShift_le (q.val : ZMod b)
          have h1 := h.1
          have h2 := h.2
          unfold Inner at h1
          unfold Id
          omega
        · have h1 := hy
          unfold Id at h1
          exact hZΓ T y hT hTb ihΓ (by omega) h1.2 hp fun e => hq (by linear_combination -e)
        · have hyq : (y : ZMod d) + T ≠ c := fun e => hq (by linear_combination -e)
          have hε : ZMod.castHom hdb (ZMod d) (q.val : ZMod b) = q := by
            rw [map_natCast, ZMod.natCast_zmod_val]
          have h0 := reduce L hU ihΓ y (q.val : ZMod b) (by rwa [hε])
            (hOΓ T y _ hT hy hp (by rwa [hε])) (fun u h1 => first y u hyq h1)
          rw [hε, mirror] at h0
          linear_combination h0
      have hact : Active ((c : ZMod d) - (T : ZMod d)) (fun y : ℕ => (y : ZMod d)) (Id l b c T)
          (fun y => Γ T y) x := ⟨lx.1.id, hne, hp, hq⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP.exceptional L.least lx hact
      have hsec := hP.second_level hact
      refine ⟨h1, h2, h3, h4, h5, hsec, fun y hyI hy => ?_⟩
      have εd : ZMod.castHom hdb (ZMod d) (d : ZMod b) = 0 := by
        rw [map_natCast, ZMod.natCast_self]
      have sd : upShift (d : ZMod b) = d := upShift_natCast (by omega) hdb'.le
      have hy0 : (y : ZMod d) ≠ 0 := by rwa [hy]
      have hyc : (y : ZMod d) + T ≠ c := by
        intro h
        exact hq (by linear_combination (-1 : ZMod d) * h + hy - h1)
      have h0 := reduce L hU ihΓ y (d : ZMod b) (by rwa [εd, add_zero])
        (hOΓ T y _ hT hyI.id hy0 (by rwa [εd, add_zero])) (fun u a1 => first y u hyc a1)
      have hsec' : B ((c : ZMod d) - T - y) = B y := by
        have e : (y : ZMod d) = (x : ZMod d) := by rw [hy, h1]
        rw [e]
        exact hsec
      rw [εd, add_zero, mirror, hsec', sd, hy] at h0
      have h6 : (B c - B 0) * (Γ T y - Γ T (y + d)) = 0 := by linear_combination h0
      rcases mul_eq_zero.1 h6 with h7 | h7
      · rw [h4, sub_eq_zero, neg_eq_self] at h7
        exact absurd (by rw [h4, h7, neg_zero]) h5
      · exact (sub_eq_zero.1 h7).symm
    -- an active movable start forces a nonzero constant difference on the progression
    have kill : ∀ Γ Γ' : ℕ → ℕ → 𝕜, Ordered (c % d) hdb l c U F Γ → Line (c % d) c l b B Γ →
        (∀ T y, Γ T y ≠ 0 → Valid l b T y) → (∀ T', T < T' → CompAt d c Γ T') →
        Ordered (c % d) hdb l c U F Γ' → Line (c % d) c l b B Γ' →
        (∀ T y, Γ' T y ≠ 0 → Valid l b T y) → (∀ T', T < T' → CompAt d c Γ' T') →
        (∀ y, Valid l b T y → Γ' T (l - b - T - y) = Γ T y) →
        ∀ x, low x → Γ T x ≠ 0 → (x : ZMod d) ≠ 0 → (c : ZMod d) - T - x ≠ 0 →
        2 * (c % d) = d ∧ (T : ZMod d) = c ∧ (c : ZMod d) + c = 0 ∧
          ∀ y, Inner l b c T y → (y : ZMod d) = c → Γ T y = Γ T x := by
      intro Γ Γ' hO1 hZ1 supp1 ih1 hO2 hZ2 supp2 ih2 turn x lx hne hp hq
      obtain ⟨h1, h2, h3, h4, h5, -, step⟩ := data Γ hO1 hZ1 supp1 ih1 x lx hne hp hq
      have const : ∀ n z, Inner l b c T z → Inner l b c T (z + n * d) → (z : ZMod d) = c →
          Γ T (z + n * d) = Γ T z := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          intro z hz1 hz2 hzc
          have hz3 : Inner l b c T (z + n * d) := by
            rw [Nat.succ_mul] at hz2
            unfold Inner at hz1 hz2 ⊢
            omega
          have hzc' : ((z + n * d : ℕ) : ZMod d) = c := by
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hzc]
          rw [Nat.succ_mul, ← Nat.add_assoc, step _ hz3 hzc', ihn z hz1 hz3 hzc]
      have conn : ∀ p q, Inner l b c T p → Inner l b c T q → (p : ZMod d) = c →
          (q : ZMod d) = c → p ≤ q → Γ T q = Γ T p := by
        intro p q hp hq hpc hqc hpq
        have e : (p : ZMod d) = q := by rw [hpc, hqc]
        obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hpq).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 e)
        have hq' : q = p + n * d := by rw [mul_comm]; omega
        rw [hq'] at hq ⊢
        exact const n p hp hq hpc
      have all : ∀ y, Inner l b c T y → (y : ZMod d) = c → Γ T y = Γ T x := by
        intro y hy hyc
        rcases le_total x y with h | h
        · exact conn x y lx.1 hy h1 hyc h
        · exact (conn y x hy lx.1 hyc h1 h).symm
      have hρ : 2 * (c % d) = d := by
        have hc : ((c % d : ℕ) : ZMod d) = c := ZMod.natCast_mod c d
        have h2' : ((2 * (c % d) : ℕ) : ZMod d) = 0 := by
          rw [Nat.cast_mul, hc, Nat.cast_two, two_mul]
          exact h2
        have h3' : c % d ≠ 0 := fun e => h3 (by rw [← hc, e, Nat.cast_zero])
        obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h2'
        have hlt := Nat.mod_lt c (show 0 < d by omega)
        have : m < 2 := by
          by_contra h
          have : d * 2 ≤ d * m := Nat.mul_le_mul_left d (by omega)
          omega
        interval_cases m <;> omega
      refine ⟨hρ, ?_, h2, all⟩
      -- the turned family at a start near the middle
      have xI := lx.1
      have xlow := lx.2
      set k := (l - b - T - 2 * x + 2 * d - 1) / (2 * d) with hk
      have dk := Nat.div_add_mod (l - b - T - 2 * x + 2 * d - 1) (2 * d)
      have mk := Nat.mod_lt (l - b - T - 2 * x + 2 * d - 1) (show 0 < 2 * d by omega)
      rw [← hk, Nat.mul_assoc] at dk
      set w := x + d * k with hw
      have wI : Inner l b c T w := by
        unfold Inner at xI ⊢
        omega
      have wc : (w : ZMod d) = c := by
        rw [hw, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, h1]
      have wv := wI.valid hb0
      have fw : low (l - b - T - w) := by
        refine ⟨inner_flip wI, ?_⟩
        unfold Inner at wI
        omega
      have e := cast_flip hdb hlc wv
      rw [wc] at e
      have g := (data Γ' hO2 hZ2 supp2 ih2 _ fw
        (by rw [turn w wv, all w wI wc]; exact hne)
        (by
          rw [e]
          intro h
          exact hq (by rw [h1]; linear_combination h))
        (by
          rw [e]
          intro h
          exact h3 (by linear_combination h))).1
      rw [e] at g
      linear_combination -g - h2
    have low_or : ∀ z, Inner l b c T z → low z ∨ low (l - b - T - z) := by
      intro z hz
      by_cases h : 2 * z + T + b ≤ l
      · exact Or.inl ⟨hz, h⟩
      refine Or.inr ⟨inner_flip hz, ?_⟩
      unfold Inner at hz
      omega
    have suppf : ∀ T y, flip l b Δ T y ≠ 0 → Valid l b T y := fun _ _ => flip_supp
    have turn1 : ∀ y, Valid l b T y → flip l b Δ T (l - b - T - y) = Δ T y := fun y hy =>
      flip_flip hy
    have turn2 : ∀ y, Valid l b T y → Δ T (l - b - T - y) = flip l b Δ T y := fun y hy =>
      (flip_valid hy).symm
    have hZ' := hZ.flip (hdb := hdb) hlc hb0 supp
    -- the two private endpoints vanish
    have two : ∀ y : ℕ, (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → Δ T y = 0 := by
      intro y hy0 hyc
      by_contra hne0
      obtain ⟨z, hz, hzb, hzne⟩ := rep T y hT hTb.le (supp _ _ hne0) hne0
      have hzd : (z : ZMod d) = y := cast_of_cast hdb hzb
      have zv := hz.valid hb0
      have hp : (z : ZMod d) ≠ 0 := by rwa [hzd]
      have hq : (c : ZMod d) - T - z ≠ 0 := by
        rw [hzd]
        exact fun e => hyc (by linear_combination -e)
      have prog : 2 * (c % d) = d ∧ (T : ZMod d) = c ∧ ∃ δ : 𝕜, δ ≠ 0 ∧
          ∀ y, Inner l b c T y → (y : ZMod d) = c → Δ T y = δ := by
        rcases low_or z hz with lz | lz
        · obtain ⟨a1, a2, -, a4⟩ := kill Δ (flip l b Δ) hO hZ supp ih hO' hZ' suppf ih' turn1
            z lz hzne hp hq
          exact ⟨a1, a2, _, hzne, a4⟩
        · have e := cast_flip hdb hlc zv
          have hne' : flip l b Δ T (l - b - T - z) ≠ 0 := by rwa [turn1 z zv]
          obtain ⟨a1, a2, a3, a4⟩ := kill (flip l b Δ) Δ hO' hZ' suppf ih' hO hZ supp ih turn2
            _ lz hne' (by rw [e]; exact hq)
            (by rw [e]; intro h; exact hp (by linear_combination h))
          refine ⟨a1, a2, _, hne', fun y hy hyc => ?_⟩
          have yv := hy.valid hb0
          rw [← turn1 y yv]
          refine a4 _ (inner_flip hy) ?_
          rw [cast_flip hdb hlc yv, hyc, a2]
          linear_combination -a3
      obtain ⟨hρ, hTc, δ, hδ, all⟩ := prog
      obtain ⟨y0, k, hk0, hy0m, hyl, hyc0, hEq⟩ := twin T hT hTb hρ hTc
      have tele : ∀ j, j ≤ k → E T (y0 + j * b) = E T y0 - j * δ := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          intro hj
          have hjk : j * b + b ≤ k * b := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right b hj
          have hI : Inner l b c T (y0 + j * b) := by
            unfold Inner
            omega
          have hc' : ((y0 + j * b : ℕ) : ZMod d) = c := by
            have eb : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdb
            rw [Nat.cast_add, Nat.cast_mul, eb, mul_zero, add_zero, hyc0]
          have h := hE T _ (hI.valid hb0)
          rw [all _ hI hc', ihj (by omega)] at h
          rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ]
          linear_combination h
      have h := tele k le_rfl
      rw [← hEq] at h
      have : (k : 𝕜) * δ = 0 := by linear_combination h
      exact hδ ((mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hk0.ne'))
    have two' : ∀ y : ℕ, (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → flip l b Δ T y = 0 := by
      intro y hy0 hyc
      by_contra hne
      have hv := flip_supp hne
      rw [flip_valid hv] at hne
      have e := cast_flip hdb hlc hv
      refine hne (two _ ?_ ?_) <;> rw [e]
      · exact fun h => hyc (by linear_combination -h)
      · exact fun h => hy0 (by linear_combination -h)
    intro y hne
    obtain ⟨x, hx, hxb, hxne⟩ := rep T y hT hTb.le (supp _ _ hne) hne
    have hxd : (x : ZMod d) = y := cast_of_cast hdb hxb
    have xv := hx.valid hb0
    rw [← hxd]
    by_cases h1 : (x : ZMod d) = 0
    · refine ⟨h1, ?_⟩
      by_contra h2
      have e := cast_flip hdb hlc xv
      refine hxne ?_
      rw [← flip_flip (Δ := Δ) xv]
      refine mixed_short L hU suppf ih' two' _ ?_ ?_
        (fun r hr => hO' T _ r hT (inner_flip hx).id (by
          rw [e, h1]
          exact fun h => h2 (by linear_combination -h)) hr) <;> rw [e]
      · exact fun h => h2 (by linear_combination -h - h1)
      · rw [h1]; ring
    · exfalso
      by_cases h2 : (x : ZMod d) + T = c
      · exact hxne (mixed_short L hU supp ih two x h1 h2 (fun r hr => hO T x r hT hx.id h1 hr))
      · exact hxne (two x h1 h2)

/-! ## The successor steps -/

variable {D E θ : ℕ}

/-- `eq:reach-increment` at a start of `Id`. -/
theorem reach_increment_short [NeZero b] {hDb : D ∣ b} {hEb : E ∣ b} (hDE : D ∣ E)
    {m : ℕ} (hO : Ordered θ hDb l m U F Δ) (supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y) {T i x : ℕ}
    (hi0 : 0 < i) (hiD : i < D) (hiT : θ + i < T) (hiU : i < U)
    (hcore : Id l b m T x) (hx : (x : ZMod D) = 0)
    (level : ∀ T' y, T - i ≤ T' → Δ T' y ≠ 0 → (y : ZMod D) = 0)
    (higher : ∀ T' y, T < T' → Δ T' y ≠ 0 → (y : ZMod E) = 0)
    (per : ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 → ZMod.castHom hDb (ZMod D) r ≠ 0 →
      F i (r + w) = F i r)
    (hne : Δ T x ≠ 0) (z : ZMod b) (hz : ZMod.castHom hDb (ZMod D) z ≠ 0) :
    F i (z + (x : ZMod b)) = F i z := by
  classical
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  set εD := ZMod.castHom hDb (ZMod D) with hεD
  set εE := ZMod.castHom hEb (ZMod E) with hεE
  set χ : ZMod b := (x : ZMod b) with hχ
  have comp : ∀ w, εE w = εE z → εD w = εD z := by
    intro w hw
    have e : (ZMod.castHom hDE (ZMod D)).comp εE = εD := RingHom.ext_zmod _ _
    rw [← e, RingHom.comp_apply, RingHom.comp_apply, hw]
  have hχD : εD χ = 0 := by rw [hχ, map_natCast, hx]
  have iD : (i : ZMod D) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' => absurd (Nat.le_of_dvd hi0 h') (not_le.2 hiD)
  have rx : ((x + i : ℕ) : ZMod D) = (i : ZMod D) := by
    rw [Nat.cast_add, hx, zero_add]
  have core' : Id l b m (T - i) (x + i) := by
    unfold Id at hcore ⊢
    omega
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
    have h0 := hO (T - i) (x + i) r (by omega) core' (by rw [rx]; exact iD)
      (by rw [rx, add_comm, ← hεD]; exact off r hr)
    rw [Nat.cast_add x i, ← hχ] at h0
    refine Eq.trans (sum_congr rfl fun u _ => ?_) h0
    have z2 : Δ (T - i + u) (x + i + upShift r) = 0 := by
      by_contra hc
      have e := level _ _ (by omega) hc
      rw [Nat.cast_add, rx, cast_shift hDb, add_comm] at e
      exact off r hr e
    rw [z2, mul_zero, add_zero]
  have total := sum_eq_zero id
  rw [sum_comm, sum_eq_single i] at total
  rotate_left
  · intro u _ hu
    by_cases h0 : Δ (T - i + u) (x + i - u) = 0
    · simp only [h0, mul_zero, sum_const_zero]
    have hux : u ≤ x + i := by
      have := (supp _ _ h0).1
      omega
    have hD := level _ _ (by omega) h0
    rw [Nat.cast_sub hux, rx, sub_eq_zero] at hD
    have hiu : i < u := by
      by_contra hc
      have : ((i - u : ℕ) : ZMod D) = 0 := by rw [Nat.cast_sub (by omega), hD, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have hE := higher _ _ (by omega) h0
    have hy : εE (χ + i - u) = 0 := by
      have e : εE (χ + i - u) = ((x + i - u : ℕ) : ZMod E) := by
        rw [Nat.cast_sub hux, Nat.cast_add, hχ, map_sub, map_add, map_natCast, map_natCast,
          map_natCast]
      rw [e]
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
    rw [p1, p2, Nat.sub_add_cancel (show i ≤ T by omega), Nat.add_sub_cancel]
  rw [sum_congr rfl lead, sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hne)

/-- **The growth step above a threshold** `τ`, on every start. -/
theorem growth_short [NeZero b] {τ κ : ℕ} (s : UpperStep c F D E)
    {m : ℕ} (hO : Ordered θ s.dvd_left l m U F Δ) (supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y)
    (hθ : θ ≤ τ) (hκ : κ ≤ τ) (hDU : D ≤ U)
    (refl : ∀ i < D, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    (level : ∀ T y, τ < T → Δ T y ≠ 0 → (y : ZMod D) = 0)
    (big : ∀ T y, Δ T y ≠ 0 → T ≤ Tm) (rep : Represented κ l b m Tm Δ) :
    ∀ T y, D + τ ≤ T → Δ T y ≠ 0 → (y : ZMod E) = 0 := by
  intro T
  induction hn : Tm + 1 - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro y hT hne
    have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
    have hTm := big T y hne
    have D0 : D ≠ 0 := fun e => by
      have h0 := s.dvd_left
      rw [e, zero_dvd_iff] at h0
      exact NeZero.ne b h0
    obtain ⟨x, hcore, hxb, hxne⟩ := rep T y (by omega) hTm (supp _ _ hne) hne
    rw [← cast_of_cast s.dvd_right hxb]
    have higher : ∀ T' z, T < T' → Δ T' z ≠ 0 → (z : ZMod E) = 0 :=
      fun T' z h' h0 => by
        have := big T' z h0
        exact IH (Tm + 1 - T') (by omega) T' rfl z (by omega) h0
    have hx : (x : ZMod D) = 0 := level T x (by omega) hxne
    have hxD : ZMod.castHom s.dvd_left (ZMod D) (x : ZMod b) = 0 := by rw [map_natCast, hx]
    have key := s.grow (x : ZMod b) hxD fun i hi0 hiD z hz => ?_
    · rwa [map_natCast] at key
    have inc : ∀ z : ZMod b, ZMod.castHom s.dvd_left (ZMod D) z ≠ 0 →
        F i (z + (x : ZMod b)) = F i z := fun z hz =>
      reach_increment_short (hEb := s.dvd_right) s.dvd hO supp hi0 hiD (by omega) (by omega)
        hcore.id hx (fun T' y h' hy => level T' y (by omega) hy) higher
        (s.per i hi0 hiD) hxne z hz
    by_cases hz0 : ZMod.castHom s.dvd_left (ZMod D) z = 0
    swap
    · exact inc z hz0
    have hH := hz.resolve_left (fun c' => c' hz0)
    set χ : ZMod b := (x : ZMod b) with hχ
    set w : ZMod b := (c : ZMod b) + i - z - χ with hw
    have hwD : ZMod.castHom s.dvd_left (ZMod D) w ≠ 0 := by
      rw [hw, map_sub, map_sub, hz0, hxD, sub_zero, sub_zero, map_add, map_natCast, map_natCast]
      intro e
      exact hH (by linear_combination e)
    have e1 := refl i hiD (z + χ)
    have e2 := refl i hiD z
    rw [show (c : ZMod b) + i - (z + χ) = w by rw [hw]; ring] at e1
    rw [show (c : ZMod b) + i - z = w + χ by rw [hw]; ring, inc w hwD, e1] at e2
    exact neg_injective e2

/-- **`eq:nested-intervals`** from the comparison at `d` above `c mod d` and the identity. -/
theorem confined_short [NeZero b] {hdb : d ∣ b} (hbU : b ≤ U) (hlc : (l : ZMod b) = c)
    (supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y)
    (hO : Ordered (c % d) (dvd_refl b) l c U F Δ)
    (hO' : Ordered (c % d) (dvd_refl b) l c U F (flip l b Δ))
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    (base : ∀ T, c % d < T → CompAt d c Δ T)
    (big : ∀ T y, Δ T y ≠ 0 → T ≤ Tm) (rep : Represented (c % d) l b c Tm Δ)
    {D : ℕ} (hD : Grid c d F D) :
    ∀ T y, c % d < T → Δ T y ≠ 0 →
      (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
        (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have weaken : ∀ {n : ℕ} (hn : n ∣ b) {Γ : ℕ → ℕ → 𝕜},
      Ordered (c % d) (dvd_refl b) l c U F Γ → Ordered (c % d) hn l c U F Γ := by
    intro n hn Γ h T x r hT hx h1 h2
    have e : ZMod.castHom hn (ZMod n) (x : ZMod b) = x := map_natCast _ _
    refine h T x r hT hx (fun h0 => h1 ?_) (fun h0 => h2 ?_)
    · rw [← e, h0, map_zero]
    · rw [ZMod.castHom_self, RingHom.id_apply] at h0
      rw [← e, ← map_add, h0, map_zero]
  induction hD with
  | base => exact fun T y hT hne => Or.inr ⟨hT, hdb, base T hT y hne⟩
  | @succ D E hD s ih =>
    obtain ⟨hdD, hDb⟩ := hD.dvd (hdb := hdb)
    have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDb hb0
    have hE0 : 0 < E := Nat.pos_of_dvd_of_pos s.dvd_right hb0
    have hDleb : D ≤ b := Nat.le_of_dvd hb0 hDb
    set τ := c % D with hτ
    have hτc : ((τ : ℕ) : ZMod D) = c := by rw [hτ, ZMod.natCast_mod]
    have hdτ : c % d ≤ τ := by
      rw [hτ, ← Nat.mod_mod_of_dvd c hdD]
      exact Nat.mod_le _ _
    have above : ∀ T y, τ < T → Δ T y ≠ 0 → (y : ZMod D) = 0 ∧ (T : ZMod D) = c := by
      intro T y hT hne
      rcases ih T y (by omega) hne with ⟨D', -, -, hD'D, hTD', -⟩ | ⟨-, _, h⟩
      · have : c % D' ≤ τ := by
          rw [hτ, ← Nat.mod_mod_of_dvd c hD'D]
          exact Nat.mod_le _ _
        omega
      · exact h
    have far : ∀ T y, τ < T → Δ T y ≠ 0 → D + τ ≤ T := by
      intro T y hT hne
      have e := (above T y hT hne).2
      rw [← hτc, CharP.natCast_eq_natCast (ZMod D) D] at e
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hT.le).1 e.symm)
      omega
    have h1 := growth_short (τ := τ) (Tm := Tm) (κ := c % d) s (weaken hDb hO) supp hdτ hdτ
      (by omega) (fun i hi w => refl i (by omega) w) (fun T y hT h0 => (above T y hT h0).1) big
      rep
    have h2 := growth_short (τ := τ) (Tm := Tm) (κ := c % d) (Δ := flip l b Δ) s
      (weaken hDb hO') (fun _ _ => flip_supp) hdτ hdτ (by omega)
      (fun i hi w => refl i (by omega) w)
      (fun T y hT h0 => by
        have hy := flip_supp h0
        rw [flip_valid hy] at h0
        obtain ⟨a1, a2⟩ := above T _ hT h0
        rw [cast_flip hDb hlc hy] at a1
        linear_combination -a1 - a2)
      (fun T y h0 => by
        have hy := flip_supp h0
        rw [flip_valid hy] at h0
        exact big T _ h0) (rep.flip hb0 hlc)
    intro T y hT hne
    by_cases hτT : τ < T
    swap
    · rcases ih T y hT hne with ⟨D', h, hg, hD'D, hrest⟩ | ⟨h, -⟩
      · exact Or.inl ⟨D', h, hg, hD'D.trans s.dvd, hrest⟩
      · exact absurd h hτT
    have hy := supp _ _ hne
    have x0 := h1 T y (far T y hτT hne) hne
    have xe := h2 T (l - b - T - y) (far T y hτT hne) (by rwa [flip_flip hy])
    rw [cast_flip s.dvd_right hlc hy, x0, sub_zero, sub_eq_zero] at xe
    by_cases hE : c % E < T
    · exact Or.inr ⟨hE, s.dvd_right, x0, xe.symm⟩
    · have hTE : T = c % E := by
        have e : (T : ZMod E) = ((c % E : ℕ) : ZMod E) := by rw [ZMod.natCast_mod, xe]
        rw [CharP.natCast_eq_natCast (ZMod E) E] at e
        have h1 := Nat.mod_lt c hE0
        unfold Nat.ModEq at e
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_mod] at e
      exact Or.inl ⟨E, s.dvd_right, hD.succ s, dvd_rfl, hTE, x0⟩

end SkewExistenceAyb.Tests.Short
