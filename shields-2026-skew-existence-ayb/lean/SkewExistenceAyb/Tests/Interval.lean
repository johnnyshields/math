/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Levels
import SkewExistenceAyb.Slab.UpperDescent

/-!
# The descent and the growth of `prop:upper-chain` on an interval of starts

The differences `Δ T y` live at the starts `0 < y`, `y + b + T < l` (`Valid`); there is no cyclic
family.  An identity of `eq:nested-upper-law` is used only at a start of the core
`μ ≤ y`, `y + T + b + μ ≤ l` (`Core`), and every start has a representative in the core
(`repr`).  The turned family is read at the reflected start `l - b - T - y`.

* `compared_interval`: every difference of reach above `c mod d` is compared at `d`.
* `confined_interval`: `eq:nested-intervals`.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb.Columns SkewExistenceAyb.Slab Finset

variable {d b c l K U Tm : ℕ} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
  {B : ZMod d → 𝕜} {F : ℕ → ZMod b → 𝕜} {Δ : ℕ → ℕ → 𝕜}

/-- A start of the difference of reach `T`: both intervals are proper. -/
def Valid (l b T y : ℕ) : Prop := 0 < y ∧ y + b + T < l

/-- A start at distance `b + K + 1` from both ends. -/
def Core (l b K T y : ℕ) : Prop := b + K + 1 ≤ y ∧ y + T + b + (b + K + 1) ≤ l

lemma Core.valid {T y : ℕ} (h : Core l b K T y) : Valid l b T y := by
  unfold Core at h
  unfold Valid
  omega

/-- The turned family. -/
def flip (l b : ℕ) (Δ : ℕ → ℕ → 𝕜) (T y : ℕ) : 𝕜 := Δ T (l - b - T - y)

lemma valid_flip {T y : ℕ} (h : Valid l b T y) : Valid l b T (l - b - T - y) := by
  unfold Valid at *
  omega

lemma core_flip {T y : ℕ} (h : Core l b K T y) : Core l b K T (l - b - T - y) := by
  unfold Core at *
  omega

omit [Field 𝕜] [CharZero 𝕜] in
lemma flip_flip (Δ : ℕ → ℕ → 𝕜) {T y : ℕ} (h : Valid l b T y) :
    flip l b Δ T (l - b - T - y) = Δ T y := by
  unfold flip
  unfold Valid at h
  rw [show l - b - T - (l - b - T - y) = y by omega]

/-- The residue of the reflected start. -/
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

/-- `eq:nested-upper-law` at every start of the core, at reaches above `θ` and at starts and
shifts private at `D`. -/
def Ordered (θ : ℕ) {D : ℕ} (hDb : D ∣ b) (l K U : ℕ) (F : ℕ → ZMod b → 𝕜)
    (Δ : ℕ → ℕ → 𝕜) : Prop :=
  ∀ (T x : ℕ) (r : ZMod b), θ < T → Core l b K T x → (x : ZMod D) ≠ 0 →
    (x : ZMod D) + ZMod.castHom hDb (ZMod D) r ≠ 0 →
    ∑ u ∈ range U,
      ((F u ((x : ZMod b) + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * Δ (T + u) (x + upShift r)) = 0

/-- Every start has a representative in the core with the same residue and difference. -/
def Represented (l b K Tm : ℕ) (Δ : ℕ → ℕ → 𝕜) : Prop :=
  ∀ T y, 0 < T → T ≤ Tm → Valid l b T y →
    ∃ z, Core l b K T z ∧ (z : ZMod b) = y ∧ Δ T z = Δ T y

omit [Field 𝕜] [CharZero 𝕜] in
lemma Represented.flip (hl : (l : ZMod b) = c) (h : Represented l b K Tm Δ) :
    Represented l b K Tm (Tests.flip l b Δ) := by
  intro T y T0 hT hy
  obtain ⟨z, hz, hzb, hzΔ⟩ := h T _ T0 hT (valid_flip hy)
  refine ⟨l - b - T - z, core_flip hz, ?_, ?_⟩
  · rw [cast_flip dvd_rfl hl hz.valid, hzb, cast_flip dvd_rfl hl hy]
    ring
  · rw [flip_flip Δ hz.valid, hzΔ]
    rfl

/-- A difference of reach `T` is compared at `n`. -/
def CompAt (n c l b : ℕ) (Δ : ℕ → ℕ → 𝕜) (T : ℕ) : Prop :=
  ∀ y, Valid l b T y → Δ T y ≠ 0 → (y : ZMod n) = 0 ∧ (T : ZMod n) = c

omit [CharZero 𝕜] in
lemma CompAt.zero {n T : ℕ} (h : CompAt n c l b Δ T) {y : ℕ} (hy : Valid l b T y)
    (hp : (y : ZMod n) ≠ 0 ∨ (y : ZMod n) + T ≠ c) : Δ T y = 0 := by
  by_contra h0
  obtain ⟨h1, h2⟩ := h y hy h0
  exact hp.elim (· h1) (· (by rw [h1, zero_add, h2]))

omit [CharZero 𝕜] in
lemma CompAt.flip {n T : ℕ} (hn : n ∣ b) (hl : (l : ZMod b) = c)
    (h : CompAt n c l b Δ T) : CompAt n c l b (Tests.flip l b Δ) T := by
  intro y hy hne
  obtain ⟨h1, h2⟩ := h _ (valid_flip hy) hne
  rw [cast_flip hn hl hy] at h1
  refine ⟨?_, h2⟩
  linear_combination -h1 - h2

omit [CharZero 𝕜] in
/-- The identity at a private start once the higher reaches are compared: only grade `0`
survives. -/
private lemma reduce [NeZero b] {hdb : d ∣ b} (L : ListsZero hdb B F c) (hU : 0 < U)
    (hFK : ∀ u, K ≤ u → ∀ r, F u r = 0) {θ : ℕ} (hO : Ordered θ hdb l K U F Δ) {T : ℕ}
    (hT : θ < T) (ih : ∀ T', T < T' → CompAt d c l b Δ T') (x : ℕ) (r : ZMod b)
    (hx : Core l b K T x) (hy : (x : ZMod d) ≠ 0)
    (hr : (x : ZMod d) + ZMod.castHom hdb (ZMod d) r ≠ 0)
    (first : ∀ u, 0 < u → u < K → Δ (T + u) (x - u) = 0) :
    (B ((x : ZMod d) + ZMod.castHom hdb (ZMod d) r) - B (ZMod.castHom hdb (ZMod d) r)) * Δ T x
      + (B ((x : ZMod d) + T) + B (ZMod.castHom hdb (ZMod d) r)) * Δ T (x + upShift r) = 0 := by
  have h := hO T x r hT hx hy hr
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have tb : upShift r ≤ b := by
    have := ZMod.val_lt (r - 1)
    unfold upShift
    omega
  rw [sum_eq_single 0] at h
  · simpa only [L.leading, Nat.cast_zero, add_zero, sub_zero, map_add, map_natCast,
      Nat.sub_zero] using h
  · intro u _ hu
    have hu0 : 0 < u := Nat.pos_of_ne_zero hu
    by_cases hK : K ≤ u
    · simp only [hFK u hK, sub_self, add_zero, zero_mul]
    have z : Δ (T + u) (x + upShift r) = 0 := by
      by_cases hv : Valid l b (T + u) (x + upShift r)
      · refine (ih _ (by omega)).zero hv (Or.inl ?_)
        rw [Nat.cast_add]
        have e : ((upShift r : ℕ) : ZMod d) = ZMod.castHom hdb (ZMod d) r := by
          conv_rhs => rw [← cast_upShift r]
          rw [map_natCast]
        rwa [e]
      · unfold Valid at hv
        unfold Core at hx
        omega
    rw [first u hu0 (by omega), z, mul_zero, mul_zero, add_zero]
  · exact fun h => absurd (mem_range.2 hU) h

/-- **The mixed test** on the core: a private start whose end is on the grid. -/
private lemma mixed_core [NeZero d] [NeZero b] {hdb : d ∣ b} (L : ListsZero hdb B F c)
    (hU : 0 < U) (hFK : ∀ u, K ≤ u → ∀ r, F u r = 0) {θ : ℕ}
    (hO : Ordered θ hdb l K U F Δ) {T : ℕ} (hT : θ < T)
    (ih : ∀ T', T < T' → CompAt d c l b Δ T')
    (two : ∀ y, Valid l b T y → (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → Δ T y = 0)
    (x : ℕ) (hx0 : Core l b K T x) (hx : (x : ZMod d) ≠ 0) (hx' : (x : ZMod d) + T = c) :
    Δ T x = 0 := by
  classical
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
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
  have shiftv : ∀ (u : ℕ) (r : ZMod b), u < K → Valid l b (T + u) (x + upShift r)
      ∧ ((x + upShift r : ℕ) : ZMod d) = (x : ZMod d) + ε r := by
    intro u r hu
    have tb : upShift r ≤ b := by
      have := ZMod.val_lt (r - 1)
      unfold upShift
      omega
    constructor
    · unfold Core at hx0
      unfold Valid
      omega
    · rw [Nat.cast_add]
      congr 1
      conv_rhs => rw [← cast_upShift r]
      rw [hε, map_natCast]
  have id : ∀ r ∈ S, ∑ u ∈ range U,
      ((F u ((x : ZMod b) + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * Δ (T + u) (x + upShift r)) = 0 := by
    intro r hr
    exact hO T x r hT hx0 hx (by rw [← hε, (hmem r).1 hr]; exact hxq)
  have total := sum_eq_zero id
  rw [sum_comm, sum_eq_single 0] at total
  rotate_left
  · intro u _ hu
    have hu0 : 0 < u := Nat.pos_of_ne_zero hu
    by_cases hK : K ≤ u
    · exact sum_eq_zero fun r _ => by simp only [hFK u hK, sub_self, add_zero, zero_mul]
    have hTu : T < T + u := by omega
    have second : ∀ r ∈ S, Δ (T + u) (x + upShift r) = 0 := fun r hr => by
      obtain ⟨hv, hres⟩ := shiftv u r (by omega)
      exact (ih _ hTu).zero hv (Or.inl (by rw [hres, (hmem r).1 hr]; exact hxq))
    rw [sum_congr rfl (g := fun r => (F u ((x : ZMod b) + r) - F u (r + u)) * Δ (T + u) (x - u))
      (fun r hr => by rw [second r hr, mul_zero, add_zero]), ← sum_mul]
    have hux : u ≤ x := by
      unfold Core at hx0
      omega
    by_cases hxu : ((x - u : ℕ) : ZMod d) = 0
    swap
    · have hv : Valid l b (T + u) (x - u) := by
        unfold Core at hx0
        unfold Valid
        omega
      rw [(ih _ hTu).zero hv (Or.inl hxu), mul_zero]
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
    · have tb : upShift r ≤ b := by
        have := ZMod.val_lt (r - 1)
        unfold upShift
        omega
      have hv : Valid l b T (x + upShift r) := by
        unfold Core at hx0
        unfold Valid
        omega
      have hz : ((x + upShift r : ℕ) : ZMod d) = (x : ZMod d) + q := by
        rw [Nat.cast_add, ← hr']
        congr 1
        conv_rhs => rw [← cast_upShift r]
        rw [hε, map_natCast]
      rw [two _ hv (by rwa [hz]) (by
        rw [hz]
        exact fun e => hq (by linear_combination e - hx')), mul_zero]
  rw [sum_congr rfl lead, sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hmove)

/-- The idempotence line at two private endpoints of the core, once the higher reaches are
compared. -/
def Line {n : ℕ} (θ c l b K : ℕ) (B : ZMod n → 𝕜) (Δ : ℕ → ℕ → 𝕜) : Prop :=
  ∀ T x, θ < T → T < b → (∀ T', T < T' → CompAt n c l b Δ T') → Core l b K T x →
    (x : ZMod n) ≠ 0 → (x : ZMod n) + T ≠ c → (B x - B (c - T - x)) * Δ T x = 0

omit [CharZero 𝕜] in
lemma Line.flip {hdb : d ∣ b} (hl : (l : ZMod b) = c) {θ : ℕ} (h : Line θ c l b K B Δ) :
    Line θ c l b K B (Tests.flip l b Δ) := by
  intro T x hT hTb ih hx hp hq
  have ih' : ∀ T', T < T' → CompAt d c l b Δ T' := by
    intro T' h' y hy hne
    obtain ⟨h1, h2⟩ := (ih T' h').flip hdb hl y hy (by
      rw [show Tests.flip l b (Tests.flip l b Δ) T' y = Δ T' y from flip_flip Δ hy]
      exact hne)
    exact ⟨h1, h2⟩
  have e := cast_flip hdb hl hx.valid
  have key := h T _ hT hTb ih' (core_flip hx)
    (by
      rw [e]
      exact fun h' => hq (by linear_combination -h'))
    (by
      rw [e]
      exact fun h' => hp (by linear_combination -h'))
  rw [e, show (c : ZMod d) - T - (c - T - x) = x by ring] at key
  unfold Tests.flip
  linear_combination -key

/-- **The descent at reach `0` on an interval**: every difference of reach above `c mod d` is
compared at `d`.  `long` is the confinement at widths at least `b`; `E` are the individual
entries, and `twin` supplies two equal ones a positive multiple of `b` apart in the exceptional
progression. -/
theorem compared_interval [NeZero d] [NeZero b] {hdb : d ∣ b} (L : ListsZero hdb B F c)
    (hdb' : d < b) (hU : 0 < U) (hFK : ∀ u, K ≤ u → ∀ r, F u r = 0)
    (hlc : (l : ZMod b) = c) (hl : 2 * b + 2 * (b + K + 1) ≤ l)
    (hO : Ordered (c % d) hdb l K U F Δ) (hO' : Ordered (c % d) hdb l K U F (flip l b Δ))
    (hZ : Line (c % d) c l b K B Δ) (rep : Represented l b K b Δ)
    (long : ∀ T, b ≤ T → CompAt d c l b Δ T)
    (E : ℕ → ℕ → 𝕜) (hE : ∀ T y, Valid l b T y → Δ T y = E T y - E T (y + b))
    (twin : ∀ T, c % d < T → T < b → 2 * (c % d) = d → (T : ZMod d) = c →
      ∃ y k, 0 < k ∧ 0 < y ∧ y + k * b + T < l ∧ (y : ZMod d) = c ∧ E T y = E T (y + k * b))
    (T : ℕ) (hT : c % d < T) : CompAt d c l b Δ T := by
  rcases lt_or_ge 1 d with hd1 | hd1
  swap
  · have : d = 1 := le_antisymm hd1 (Nat.pos_of_ne_zero (NeZero.ne d))
    subst this
    exact fun _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  induction hn : b - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    by_cases hlarge : b ≤ T
    · exact long T hlarge
    have hTb : T < b := by omega
    have ih : ∀ T', T < T' → CompAt d c l b Δ T' := fun T' h' =>
      IH (b - T') (by omega) T' (by omega) rfl
    have ih' : ∀ T', T < T' → CompAt d c l b (flip l b Δ) T' := fun T' h' =>
      (ih T' h').flip hdb hlc
    -- representatives in the core
    have τlift : ∀ q : ZMod d, ((upShift (q.val : ZMod b) : ℕ) : ZMod d) = q := by
      intro q
      have e : ((upShift (q.val : ZMod b) : ℕ) : ZMod b) = ((q.val : ℕ) : ZMod b) :=
        cast_upShift _
      rw [cast_of_cast hdb e, ZMod.natCast_zmod_val]
    have rep' := rep.flip hlc
    -- two private endpoints, for a family with its identities and its line
    have data : ∀ Γ : ℕ → ℕ → 𝕜, Ordered (c % d) hdb l K U F Γ →
        Line (c % d) c l b K B Γ → Represented l b K b Γ →
        (∀ T', T < T' → CompAt d c l b Γ T') →
        ∀ x : {x // Core l b K T x}, Active ((c : ZMod d) - (T : ZMod d))
          (fun y : {x // Core l b K T x} => ((y.1 : ℕ) : ZMod d)) (fun y => Γ T y.1) x →
        ((x.1 : ℕ) : ZMod d) = c ∧ (c : ZMod d) + c = 0 ∧ (c : ZMod d) ≠ 0 ∧
          B c = -B 0 ∧ B c ≠ 0 ∧ B ((c : ZMod d) - T - x.1) = B x.1 ∧
          ∀ y : {x // Core l b K T x}, ((y.1 : ℕ) : ZMod d) = c →
            Γ T (y.1 + upShift (d : ZMod b)) = Γ T y.1 := by
      intro Γ hOΓ hZΓ repΓ ihΓ x hx
      have mv : ∀ (y : {x // Core l b K T x}) (q : ZMod d),
          ∃ z, Core l b K T z ∧ (z : ZMod b) = ((y.1 + upShift (q.val : ZMod b) : ℕ) : ZMod b) ∧
            Γ T z = Γ T (y.1 + upShift (q.val : ZMod b)) := by
        intro y q
        refine repΓ T _ (by omega) hTb.le ?_
        have hy := y.2
        have := ZMod.val_lt ((q.val : ZMod b) - 1)
        unfold Core at hy
        unfold Valid upShift
        omega
      choose z hz hzb hzΓ using mv
      set move : {x // Core l b K T x} → ZMod d → {x // Core l b K T x} :=
        fun y q => ⟨z y q, hz y q⟩ with hmove
      have mirror : ∀ y : ℕ, B ((y : ZMod d) + T) = -B ((c : ZMod d) - T - y) := by
        intro y
        rw [← L.refl]
        congr 1
        ring
      have first : ∀ (y : {x // Core l b K T x}) (u : ℕ), ((y.1 : ℕ) : ZMod d) + T ≠ c →
          0 < u → u < K → Γ (T + u) (y.1 - u) = 0 := by
        intro y u hy hu0 huK
        have hy2 := y.2
        unfold Core at hy2
        have hv : Valid l b (T + u) (y.1 - u) := by
          unfold Valid
          omega
        refine (ihΓ _ (by omega)).zero hv (Or.inr ?_)
        rw [Nat.cast_sub (by omega), Nat.cast_add]
        exact fun h => hy (by linear_combination h)
      have hP : MoveData B (c : ZMod d) ((c : ZMod d) - T)
          (fun y : {x // Core l b K T x} => ((y.1 : ℕ) : ZMod d)) move (fun y => Γ T y.1) := by
        refine ⟨fun y q => ?_, L.refl, fun y hy hy' => ?_, fun y q hy hy' hq => ?_⟩
        · change ((z y q : ℕ) : ZMod d) = (y.1 : ZMod d) + q
          rw [cast_of_cast hdb (hzb y q), Nat.cast_add, τlift]
        · exact hZΓ T y.1 hT hTb ihΓ y.2 hy fun e => hy' (by linear_combination -e)
        · have hyc : ((y.1 : ℕ) : ZMod d) + T ≠ c := fun e => hy' (by linear_combination -e)
          have hε : ZMod.castHom hdb (ZMod d) (q.val : ZMod b) = q := by
            rw [map_natCast, ZMod.natCast_zmod_val]
          have h0 := reduce L hU hFK hOΓ hT ihΓ y.1 (q.val : ZMod b) y.2 hy (by rwa [hε])
            (fun u h1 h2 => first y u hyc h1 h2)
          rw [hε, mirror] at h0
          change (B ((y.1 : ZMod d) + q) - B q) * Γ T y.1
            + (B q - B ((c : ZMod d) - T - y.1)) * Γ T (z y q) = 0
          rw [hzΓ y q]
          linear_combination h0
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP.exceptional L.least hx
      have hsec := hP.second_level hx
      refine ⟨h1, h2, h3, h4, h5, hsec, fun y hy => ?_⟩
      have εd : ZMod.castHom hdb (ZMod d) (d : ZMod b) = 0 := by
        rw [map_natCast, ZMod.natCast_self]
      have hy0 : ((y.1 : ℕ) : ZMod d) ≠ 0 := by rwa [hy]
      have hyc : ((y.1 : ℕ) : ZMod d) + T ≠ c := by
        have e : ((x.1 : ℕ) : ZMod d) = y.1 := by rw [h1, hy]
        intro h
        exact hx.2.2 (by linear_combination (-1 : ZMod d) * h + e.symm)
      have h0 := reduce L hU hFK hOΓ hT ihΓ y.1 (d : ZMod b) y.2 hy0 (by rwa [εd, add_zero])
        (fun u a1 a2 => first y u hyc a1 a2)
      have hsec' : B ((c : ZMod d) - T - y.1) = B y.1 := by
        have e : ((y.1 : ℕ) : ZMod d) = ((x.1 : ℕ) : ZMod d) := by rw [hy, h1]
        rw [e]
        exact hsec
      rw [εd, add_zero, mirror, hsec', hy] at h0
      have h6 : (B c - B 0) * (Γ T y.1 - Γ T (y.1 + upShift (d : ZMod b))) = 0 := by
        linear_combination h0
      rcases mul_eq_zero.1 h6 with h7 | h7
      · rw [h4, sub_eq_zero, neg_eq_self] at h7
        exact absurd (by rw [h4, h7, neg_zero]) h5
      · exact (sub_eq_zero.1 h7).symm
    -- the two private endpoints vanish
    have two : ∀ y, Valid l b T y → (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → Δ T y = 0 := by
      intro y hy hy0 hyc
      obtain ⟨x, hx, hxb, hxΔ⟩ := rep T y (by omega) hTb.le hy
      rw [← hxΔ]
      by_contra hne
      have hxd : (x : ZMod d) = y := cast_of_cast hdb hxb
      have hk : (c : ZMod d) - T - x ≠ 0 := by
        rw [hxd]
        exact fun e => hyc (by linear_combination -e)
      obtain ⟨h1, h2, h3, h4, h5, -, step⟩ := data Δ hO hZ rep ih ⟨x, hx⟩
        ⟨hne, by change (x : ZMod d) ≠ 0; rwa [hxd], hk⟩
      -- the reach is on the phase of `c`
      have hx' : Core l b K T (l - b - T - x) := core_flip hx
      have e' := cast_flip hdb hlc hx.valid
      have hTc : (T : ZMod d) = c := by
        obtain ⟨g1, -⟩ := data _ hO' (hZ.flip (hdb := hdb) hlc) rep' ih'
          ⟨_, hx'⟩ ⟨by
            change flip l b Δ T (l - b - T - x) ≠ 0
            rwa [flip_flip Δ hx.valid],
            by
              change ((l - b - T - x : ℕ) : ZMod d) ≠ 0
              rw [e', h1]
              intro e
              exact hk (by rw [h1]; linear_combination e),
            by
              change (c : ZMod d) - T - ((l - b - T - x : ℕ) : ZMod d) ≠ 0
              rw [e', h1]
              intro e
              exact h3 (by linear_combination e)⟩
        change ((l - b - T - x : ℕ) : ZMod d) = c at g1
        rw [e', h1] at g1
        linear_combination -g1 - h2
      -- the difference is constant on the progression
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
      have sd : upShift (d : ZMod b) = d := upShift_natCast (by omega) hdb'.le
      have const : ∀ n z, Core l b K T z → Core l b K T (z + n * d) → (z : ZMod d) = c →
          Δ T (z + n * d) = Δ T z := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          intro z hz1 hz2 hzc
          have hz3 : Core l b K T (z + n * d) := by
            rw [Nat.succ_mul] at hz2
            unfold Core at hz1 hz2 ⊢
            omega
          have hzc' : ((z + n * d : ℕ) : ZMod d) = c := by
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hzc]
          have s := step ⟨_, hz3⟩ hzc'
          change Δ T (z + n * d + upShift (d : ZMod b)) = Δ T (z + n * d) at s
          rw [sd] at s
          rw [Nat.succ_mul, ← Nat.add_assoc, s, ihn z hz1 hz3 hzc]
      have all : ∀ z, Valid l b T z → (z : ZMod d) = c → Δ T z = Δ T x := by
        intro z hz hzc
        obtain ⟨w, hw, hwb, hwΔ⟩ := rep T z (by omega) hTb.le hz
        have hwc : (w : ZMod d) = c := by rw [cast_of_cast hdb hwb, hzc]
        rw [← hwΔ]
        have conn : ∀ p q, Core l b K T p → Core l b K T q → (p : ZMod d) = c →
            (q : ZMod d) = c → p ≤ q → Δ T q = Δ T p := by
          intro p q hp hq hpc hqc hpq
          have e : (p : ZMod d) = q := by rw [hpc, hqc]
          obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hpq).1
            ((ZMod.natCast_eq_natCast_iff _ _ _).1 e)
          have hq' : q = p + n * d := by rw [mul_comm]; omega
          rw [hq'] at hq ⊢
          exact const n p hp hq hpc
        rcases le_total x w with h | h
        · exact conn x w hx hw h1 hwc h
        · exact (conn w x hw hx hwc h1 h).symm
      -- two equal individual entries
      obtain ⟨y0, k, hk0, hy00, hyl, hyc0, hEq⟩ := twin T hT hTb hρ hTc
      have tele : ∀ j, j ≤ k → E T (y0 + j * b) = E T y0 - j * Δ T x := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          intro hj
          have hjk : j * b + b ≤ k * b := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right b hj
          have hv : Valid l b T (y0 + j * b) := by
            unfold Valid
            omega
          have hc' : ((y0 + j * b : ℕ) : ZMod d) = c := by
            have eb : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdb
            rw [Nat.cast_add, Nat.cast_mul, eb, mul_zero, add_zero, hyc0]
          have h := hE T _ hv
          rw [all _ hv hc', ihj (by omega)] at h
          rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ]
          linear_combination h
      have h := tele k le_rfl
      rw [← hEq] at h
      have : (k : 𝕜) * Δ T x = 0 := by linear_combination h
      exact hne (by
        rw [hxΔ, ← hxΔ]
        exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hk0.ne'))
    have two' : ∀ y, Valid l b T y → (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c →
        flip l b Δ T y = 0 := by
      intro y hy hy0 hyc
      have e := cast_flip hdb hlc hy
      refine two _ (valid_flip hy) ?_ ?_ <;> rw [e]
      · exact fun h => hyc (by linear_combination -h)
      · exact fun h => hy0 (by linear_combination -h)
    intro y hy hne
    obtain ⟨x, hx, hxb, hxΔ⟩ := rep T y (by omega) hTb.le hy
    have hxd : (x : ZMod d) = y := cast_of_cast hdb hxb
    rw [← hxΔ] at hne
    rw [← hxd]
    by_cases h1 : (x : ZMod d) = 0
    · refine ⟨h1, ?_⟩
      by_contra h2
      have e := cast_flip hdb hlc hx.valid
      refine hne ?_
      rw [← flip_flip Δ hx.valid]
      refine mixed_core L hU hFK hO' hT ih' two' _ (core_flip hx) ?_ ?_ <;> rw [e]
      · exact fun h => h2 (by linear_combination -h - h1)
      · rw [h1]; ring
    · exfalso
      by_cases h2 : (x : ZMod d) + T = c
      · exact hne (mixed_core L hU hFK hO hT ih two x hx h1 h2)
      · exact hne (two x hx.valid h1 h2)

/-! ## The successor steps -/

variable {D E θ : ℕ}

/-- `eq:reach-increment` at a start of the core. -/
theorem reach_increment_interval [NeZero b] {hDb : D ∣ b} {hEb : E ∣ b} (hDE : D ∣ E)
    (hFK : ∀ u, K ≤ u → ∀ r, F u r = 0) (hO : Ordered θ hDb l K U F Δ) {T i x : ℕ}
    (hi0 : 0 < i) (hiD : i < D) (hiT : θ + i < T) (hiU : i < U) (hiK : i < K)
    (hcore : Core l b K T x) (hx : (x : ZMod D) = 0)
    (level : ∀ T' y, T - i ≤ T' → Valid l b T' y → Δ T' y ≠ 0 → (y : ZMod D) = 0)
    (higher : ∀ T' y, T < T' → Valid l b T' y → Δ T' y ≠ 0 → (y : ZMod E) = 0)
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
  have core' : Core l b K (T - i) (x + i) := by
    unfold Core at hcore ⊢
    omega
  have shiftD : ∀ r : ZMod b, ((upShift r : ℕ) : ZMod D) = εD r := by
    intro r
    conv_rhs => rw [← cast_upShift r]
    rw [hεD, map_natCast]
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
    by_cases hK : K ≤ u
    · simp only [hFK u hK, sub_self, add_zero, zero_mul]
    have z2 : Δ (T - i + u) (x + i + upShift r) = 0 := by
      by_contra hc
      have tb : upShift r ≤ b := by
        have := ZMod.val_lt (r - 1)
        unfold upShift
        omega
      have hv : Valid l b (T - i + u) (x + i + upShift r) := by
        unfold Core at hcore
        unfold Valid
        omega
      have e := level _ _ (by omega) hv hc
      rw [Nat.cast_add, rx, shiftD, add_comm] at e
      exact off r hr e
    rw [z2, mul_zero, add_zero]
  have total := sum_eq_zero id
  rw [sum_comm, sum_eq_single i] at total
  rotate_left
  · intro u _ hu
    by_cases hK : K ≤ u
    · exact sum_eq_zero fun r _ => by simp only [hFK u hK, sub_self, zero_mul]
    have hux : u ≤ x + i := by
      unfold Core at hcore
      omega
    have hv : Valid l b (T - i + u) (x + i - u) := by
      unfold Core at hcore
      unfold Valid
      omega
    by_cases h0 : Δ (T - i + u) (x + i - u) = 0
    · simp only [h0, mul_zero, sum_const_zero]
    have hD := level _ _ (by omega) hv h0
    rw [Nat.cast_sub hux, rx, sub_eq_zero] at hD
    have hiu : i < u := by
      by_contra hc
      have : ((i - u : ℕ) : ZMod D) = 0 := by rw [Nat.cast_sub (by omega), hD, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have hE := higher _ _ (by omega) hv h0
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
theorem growth_interval [NeZero b] {τ : ℕ} (s : UpperStep c F D E)
    (hFK : ∀ u, K ≤ u → ∀ r, F u r = 0)
    (hO : Ordered θ s.dvd_left l K U F Δ) (hθ : θ ≤ τ) (hDU : D ≤ U) (hDK : D ≤ K)
    (refl : ∀ i < D, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    (level : ∀ T y, τ < T → Valid l b T y → Δ T y ≠ 0 → (y : ZMod D) = 0)
    (big : ∀ T y, Tm < T → Valid l b T y → Δ T y = 0) (rep : Represented l b K Tm Δ) :
    ∀ T y, D + τ ≤ T → Valid l b T y → Δ T y ≠ 0 → (y : ZMod E) = 0 := by
  intro T
  induction hn : Tm + 1 - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro y hT hy hne
    by_cases hlarge : Tm < T
    · exact absurd (big T y hlarge hy) hne
    have T0 : 0 < T := by
      have : D ≠ 0 := fun e => by
        have h0 := s.dvd_left
        rw [e, zero_dvd_iff] at h0
        exact NeZero.ne b h0
      omega
    obtain ⟨x, hcore, hxb, hxΔ⟩ := rep T y T0 (by omega) hy
    rw [← cast_of_cast s.dvd_right hxb]
    rw [← hxΔ] at hne
    have higher : ∀ T' z, T < T' → Valid l b T' z → Δ T' z ≠ 0 → (z : ZMod E) = 0 :=
      fun T' z h' hz h0 => IH (Tm + 1 - T') (by omega) T' rfl z (by omega) hz h0
    have hD0 : 0 < D := Nat.pos_of_ne_zero fun e => by
      have := s.dvd_left
      rw [e, zero_dvd_iff] at this
      exact NeZero.ne b this
    have hx : (x : ZMod D) = 0 := level T x (by omega) hcore.valid hne
    have hxD : ZMod.castHom s.dvd_left (ZMod D) (x : ZMod b) = 0 := by rw [map_natCast, hx]
    have key := s.grow (x : ZMod b) hxD fun i hi0 hiD z hz => ?_
    · rwa [map_natCast] at key
    have inc : ∀ z : ZMod b, ZMod.castHom s.dvd_left (ZMod D) z ≠ 0 →
        F i (z + (x : ZMod b)) = F i z := fun z hz =>
      reach_increment_interval (hEb := s.dvd_right) s.dvd hFK hO hi0 hiD (by omega) (by omega)
        (by omega) hcore hx (fun T' y h' hy => level T' y (by omega) hy) higher
        (s.per i hi0 hiD) hne z hz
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

/-- **`eq:nested-intervals` on an interval of starts.**  From the comparison at `d` above
`c mod d`, at every grid `D ≤ K` a nonzero difference of reach above `c mod d` is either one of
the intervals of an earlier grid, or starts on `D` and ends on `c mod D`. -/
theorem confined_interval [NeZero b] {hdb : d ∣ b} (hbU : b ≤ U) (hbK : b ≤ K)
    (hFK : ∀ u, K ≤ u → ∀ r, F u r = 0) (hlc : (l : ZMod b) = c)
    (hO : Ordered (c % d) (dvd_refl b) l K U F Δ)
    (hO' : Ordered (c % d) (dvd_refl b) l K U F (flip l b Δ))
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    (base : ∀ T, c % d < T → CompAt d c l b Δ T)
    (big : ∀ T y, Tm < T → Valid l b T y → Δ T y = 0) (rep : Represented l b K Tm Δ)
    {D : ℕ} (hD : Grid c d F D) :
    ∀ T y, c % d < T → Valid l b T y → Δ T y ≠ 0 →
      (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
        (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have weaken : ∀ {n : ℕ} (hn : n ∣ b) {Γ : ℕ → ℕ → 𝕜},
      Ordered (c % d) (dvd_refl b) l K U F Γ → Ordered (c % d) hn l K U F Γ := by
    intro n hn Γ h T x r hT hx h1 h2
    have e : ZMod.castHom hn (ZMod n) (x : ZMod b) = x := map_natCast _ _
    refine h T x r hT hx (fun h0 => h1 ?_) (fun h0 => h2 ?_)
    · rw [← e, h0, map_zero]
    · rw [ZMod.castHom_self, RingHom.id_apply] at h0
      rw [← e, ← map_add, h0, map_zero]
  induction hD with
  | base => exact fun T y hT hy hne => Or.inr ⟨hT, hdb, base T hT y hy hne⟩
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
    have above : ∀ T y, τ < T → Valid l b T y → Δ T y ≠ 0 →
        (y : ZMod D) = 0 ∧ (T : ZMod D) = c := by
      intro T y hT hy hne
      rcases ih T y (by omega) hy hne with ⟨D', -, -, hD'D, hTD', -⟩ | ⟨-, _, h⟩
      · have : c % D' ≤ τ := by
          rw [hτ, ← Nat.mod_mod_of_dvd c hD'D]
          exact Nat.mod_le _ _
        omega
      · exact h
    have far : ∀ T y, τ < T → Valid l b T y → Δ T y ≠ 0 → D + τ ≤ T := by
      intro T y hT hy hne
      have e := (above T y hT hy hne).2
      rw [← hτc, CharP.natCast_eq_natCast (ZMod D) D] at e
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hT.le).1 e.symm)
      omega
    have h1 := growth_interval (τ := τ) (Tm := Tm) s hFK (weaken hDb hO) hdτ (by omega) (by omega)
      (fun i hi w => refl i (by omega) w)
      (fun T y hT hy h0 => (above T y hT hy h0).1) big rep
    have h2 := growth_interval (τ := τ) (Tm := Tm) (Δ := flip l b Δ) s hFK
      (weaken hDb hO') hdτ (by omega) (by omega)
      (fun i hi w => refl i (by omega) w)
      (fun T y hT hy h0 => by
        obtain ⟨a1, a2⟩ := above T _ hT (valid_flip hy) h0
        rw [cast_flip hDb hlc hy] at a1
        linear_combination -a1 - a2)
      (fun T y hT hy => big T _ hT (valid_flip hy)) (rep.flip hlc)
    intro T y hT hy hne
    by_cases hτT : τ < T
    swap
    · rcases ih T y hT hy hne with ⟨D', h, hg, hD'D, hrest⟩ | ⟨h, -⟩
      · exact Or.inl ⟨D', h, hg, hD'D.trans s.dvd, hrest⟩
      · exact absurd h hτT
    have x0 := h1 T y (far T y hτT hy hne) hy hne
    have xe := h2 T (l - b - T - y) (far T y hτT hy hne) (valid_flip hy)
      (by rwa [flip_flip Δ hy])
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

end SkewExistenceAyb.Tests
