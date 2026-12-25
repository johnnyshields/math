/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wide.Contact
import SkewExistenceAyb.Wide.Reading
import SkewExistenceAyb.FullDiagonal.DomainMoves
import SkewExistenceAyb.Boundary.Active

/-!
# `P(g)` with proper items of any width

`shields-2026-skew-existence-ayb.tex`, `subsec:full-read`, for the entries `domC` read in the
smallest domain containing the interval.

* `exists_reflected`: `eq:stable-reflection` for the profiles, after the one value which no
  statement reads is set to zero.
* `wide_same`: `P(g)`, from the lists of the pair, the growth chain and the repetition of the word
  near both ends.  At `H = 0` the relation from compensated idempotence is a hypothesis.
-/

namespace SkewExistenceAyb.Wide

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock
  SkewRestorationClock.Words SkewExistenceAyb.FullDiagonal

variable {d g H N q L₀ L₁ : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField}
  {B₀ : ZMod d → HField}

/-- **`eq:stable-reflection`** holds for the profiles once the value at the exceptional class of
grade `H`, which neither the lists nor the growth chain read, is set to zero. -/
theorem exists_reflected [NeZero g] {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ) (two : 2 * g ≤ N) (hN : g ∣ N) :
    ∃ Φ' : ℕ → ZMod g → HField, (∀ u z, (u ≠ H ∨ z ≠ 0) → Φ' u z = Φ u z) ∧
      Lists h H g Φ' ∧ Chain H d g B₀ Φ' ∧
      ∀ u < g, ∀ z : ZMod g, Φ' u ((u : ZMod g) - H - z) = -Φ' u z := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg : H < g := lt_of_lt_of_le C.lt (Nat.le_of_dvd g0 C.dvd)
  have d0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) C.lt
  have lzN : (N : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hN
  classical
  set Φ' : ℕ → ZMod g → HField := fun u z => if u = H ∧ z = 0 then 0 else Φ u z with hΦ'
  have off : ∀ u z, (u ≠ H ∨ z ≠ 0) → Φ' u z = Φ u z := fun u z c => by
    rw [hΦ']
    exact ite_eq_right fun q => c.elim (fun c => c q.1) fun c => c q.2
  have B00 : B₀ 0 = 0 := by simpa using C.blank 0 (Nat.zero_le _)
  have lead : ∀ z, Φ' 0 z = B₀ (ZMod.castHom C.dvd (ZMod d) z) := by
    intro z
    by_cases c : 0 = H ∧ z = 0
    · rw [c.2, map_zero, B00, hΦ']
      exact ite_eq_left ⟨c.1, rfl⟩
    rw [hΦ']
    exact (ite_eq_right c).trans (C.lead z)
  have L' : Lists h H g Φ' := by
    refine ⟨L.reach, fun u hu i h1 h2 h3 c => ?_, fun u hu z z1 z2 => ?_⟩
    · rw [off u _ (c.symm), L.arms u hu i h1 h2 h3 c]
    · rw [off u _ (Or.inl hu.ne), L.blank u hu z z1 z2]
  refine ⟨Φ', off, L', ⟨C.lt, C.dvd, lead, C.odd, C.blank, C.least, ?_⟩, fun u hu z => ?_⟩
  · -- the growth steps do not read the value changed
    obtain ⟨n, D, G⟩ := C.growth
    have keeps : ∀ i < n, ∀ t, D i ∣ t →
        (Preserves Φ' H 0 (D i) t ↔ Preserves Φ H 0 (D i) t) := by
      intro i hi t ht
      have Dg : D i ∣ g := by
        have := G.dvd_of_le (i := i) (j := n) hi.le le_rfl
        rwa [G.top] at this
      have dD : d ∣ D i := by
        have := G.dvd_of_le (i := 0) (j := i) (Nat.zero_le _) hi.le
        rwa [G.base] at this
      have D0 : 0 < D i := Nat.pos_of_dvd_of_pos Dg g0
      have : NeZero (D i) := ⟨D0.ne'⟩
      have HD : H < D i := lt_of_lt_of_le C.lt (Nat.le_of_dvd D0 dD)
      -- the exceptional class is not tested
      have val : ∀ x : ZMod g, ((x.val : ℕ) : ZMod (D i)) = ZMod.castHom Dg (ZMod (D i)) x :=
        fun x => by
          conv_rhs => rw [← ZMod.natCast_zmod_val x]
          rw [map_natCast]
      have same : ∀ v < D i, ∀ x : ZMod g,
          ¬(((0 : ℕ) : ZMod (D i)) - H + v = 0 ∧ ((x.val : ℕ) : ZMod (D i)) = 0) →
          Φ' v x = Φ v x ∧ Φ' v (x + t) = Φ v (x + t) := by
        intro v _ x c
        have key : ∀ y : ZMod g,
            ZMod.castHom Dg (ZMod (D i)) y = ZMod.castHom Dg (ZMod (D i)) x → v ≠ H ∨ y ≠ 0 := by
          intro y e
          by_cases vH : v = H
          swap
          · exact Or.inl vH
          refine Or.inr fun y0 => c ⟨by rw [vH, Nat.cast_zero, zero_sub, neg_add_cancel], ?_⟩
          rw [val, ← e, y0, map_zero]
        refine ⟨off _ _ (key x rfl), off _ _ (key _ ?_)⟩
        rw [map_add, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 ht, add_zero]
      constructor
      · intro P v v0 vD x c
        obtain ⟨e1, e2⟩ := same v vD x c
        rw [← e1, ← e2]
        exact P v v0 vD x c
      · intro P v v0 vD x c
        obtain ⟨e1, e2⟩ := same v vD x c
        rw [e1, e2]
        exact P v v0 vD x c
    exact ⟨n, D, ⟨G.base, G.top, G.dvd_next,
      fun i hi => (keeps i hi _ (G.dvd_next i hi)).2 (G.keeps i hi),
      fun i hi t ht P => G.least i hi t ht ((keeps i hi t ht).1 P)⟩⟩
  -- the reflection
  by_cases ex : u = H ∧ z = 0
  · have e : (u : ZMod g) - H - z = 0 := by rw [ex.1, ex.2, sub_self, sub_zero]
    rw [e, ex.2]
    have : Φ' u 0 = 0 := ite_eq_left ⟨ex.1, rfl⟩
    rw [this, neg_zero]
  have c1 : u ≠ H ∨ z ≠ 0 := not_and_or.1 ex
  have c2 : u ≠ H ∨ (u : ZMod g) - H - z ≠ 0 := by
    by_cases uH : u = H
    · refine Or.inr fun q => ?_
      rw [uH, sub_self, zero_sub, neg_eq_zero] at q
      exact ex ⟨uH, q⟩
    · exact Or.inl uH
  -- a representative whose mate also fits
  obtain ⟨i, ci, i1, i2, i3⟩ : ∃ i : ℕ, (i : ZMod g) = z ∧ u ≤ i + H ∧ i + H ≤ N + u ∧
      i ≤ N := by
    have zv := ZMod.val_lt z
    by_cases c : u ≤ z.val + H
    · exact ⟨z.val, ZMod.natCast_zmod_val z, c, by omega, by omega⟩
    · exact ⟨z.val + g, by rw [Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_zmod_val], by omega, by omega, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j + H = N + u := ⟨N + u - H - i, by omega⟩
  have cj : (j : ZMod g) = (u : ZMod g) - H - z := by
    have := congrArg (fun n : ℕ => (n : ZMod g)) hj
    simp only [Nat.cast_add, ci, lzN, zero_add] at this
    linear_combination this
  have a1 := L'.arms u hu i i1 i3 i2 (by rw [ci]; exact c1.symm)
  have a2 := L'.arms u hu j (by omega) (by omega) (by omega) (by rw [cj]; exact c2.symm)
  rw [show N + u - H - i = j by omega, ci] at a1
  rw [show N + u - H - j = i by omega, cj] at a2
  rw [← a1, ← a2]
  exact (h.board H L'.reach).skew j i

/-- The lists of the turned pair are the negated profiles. -/
theorem lists_rot {h : Coequal A B N} (L : Lists h H g Φ) :
    Lists h.rot H g (fun u z => -Φ u z) where
  reach := reach_rot L.reach
  arms u hu i h1 h2 h3 h4 := by rw [h.ent_rot, L.arms u hu i h1 h2 h3 h4]
  blank u hu z z1 z2 := by rw [L.blank u hu z z1 z2, neg_zero]

theorem chain_neg [NeZero g] (C : Chain H d g B₀ Φ) :
    Chain H d g (fun i => -B₀ i) (fun u z => -Φ u z) where
  lt := C.lt
  dvd := C.dvd
  lead z := by rw [C.lead]
  odd i := by rw [C.odd]
  blank k hk := by rw [C.blank k hk, neg_zero]
  least s hs := C.least s fun j => neg_inj.1 (hs j)
  growth := by
    obtain ⟨n, D, G⟩ := C.growth
    exact ⟨n, D, G.neg⟩

private theorem window_domC_at [NeZero d] [NeZero g] {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ)
    (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) (hN : g ∣ N)
    {extended : Bool} (fit : ∀ (T : ℕ) (y s : ℤ), 1 ≤ T → 1 ≤ s + H → s + H < g →
      Placement extended g N T y → (0 < y + s ∧ y + s < N ∧ 0 < y + T ∧ y + T < N) ∧ 2 * g ≤ N) :
    Window C.dvd H N Φ (domC g N A h.left) extended where
  difference T y y' s hT1 hTg s1 s2 iy iy' e _ start stop :=
    transfer_domains_at L C refl hN hT1 hTg s1 s2 (fit T y s hT1 s1 s2 iy).1
      (fit T y' s hT1 s1 s2 iy').1 (fit T y s hT1 s1 s2 iy).2 e start stop
  contact T y y' s hT1 hTg s1 s2 iy iy' e _ start stop e1 e2 trans := by
    obtain ⟨h1, two⟩ := fit T y s hT1 s1 s2 iy
    have L1 := contact_domC_at L C refl hN hT1 hTg s1 s2 h1 two
      start stop (e2.trans e1.symm) fun u hu su c => (trans u hu su c).1
    have L2 := contact_domC_at L C refl hN hT1 hTg s1 s2 (fit T y' s hT1 s1 s2 iy').1 two
      (by rwa [← e]) (by rwa [← e]) e1.symm fun u hu su c => (trans u hu su c).2
    rw [← e] at L2
    unfold Cut.wsum1
    simp only [mul_sub]
    rw [sum_sub_distrib, L1, L2, sub_zero]

/-- **The two transfer equations for `domC`** with full margins. -/
theorem window_domC [NeZero d] [NeZero g] {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ)
    (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) (hN : g ∣ N) :
    Window C.dvd H N Φ (domC g N A h.left) := by
  have Hg := lt_of_lt_of_le C.lt (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne g)) C.dvd)
  refine window_domC_at L C refl hN fun T y s t1 s1 s2 fit => ?_
  change (g : ℤ) ≤ y ∧ y + T + g ≤ N at fit
  omega

/-- At zero reach the two physical derivative positions fit even in the extended window. -/
theorem window_domC_empty [NeZero d] [NeZero g] {h : Coequal A B N} (L : Lists h 0 g Φ)
    (C : Chain 0 d g B₀ Φ) (two : 2 * g ≤ N)
    (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - (0 : ℕ) - z) = -Φ u z) (hN : g ∣ N) :
    Window C.dvd 0 N Φ (domC g N A h.left) true := by
  refine window_domC_at L C refl hN fun T y s t1 s1 s2 fit => ?_
  change 0 < y ∧ y + g < N ∧ (g : ℤ) < y + T ∧ y + T < N at fit
  omega

/-- The transfer equations are linear in the profiles, so the sign is immaterial. -/
theorem window_neg [NeZero g] {hdg : d ∣ g} {F : ℕ → ZMod g → HField} {c : ℕ → ℤ → HField}
    {extended : Bool} (E : Window hdg H N (fun u z => -F u z) c extended) :
    Window hdg H N F c extended := by
  have e1 : ∀ T y y' s, Cut.wsum1 (fun u z => -F u z) c T y y' s = -Cut.wsum1 F c T y y' s := by
    intro T y y' s
    unfold Cut.wsum1
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by ring
  have e2 : ∀ T y y' s,
      Cut.wsum2 H (fun u z => -F u z) c T y y' s = -Cut.wsum2 H F c T y y' s := by
    intro T y y' s
    unfold Cut.wsum2
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by ring
  constructor
  · intro T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT
    have := E.difference T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT
    rwa [e1, e2, ← neg_add, neg_eq_zero] at this
  · intro T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT a b trans
    have := E.contact T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT a b fun u hu su c =>
      trans u hu su fun q => c (by rw [← neg_add, q, neg_zero])
    rwa [e1, neg_eq_zero] at this

/-- **`P(g)`, items of any width** (`subsec:full-read`): two placements of an interval of reach at
most `g` with an endpoint off `g` have the same entry in the smallest domain.  The hypothesis
`idem` is the relation given by compensated idempotence, needed at `H = 0` only. -/
theorem wide_same [NeZero d] [NeZero g] {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ) (hN : g ∣ N) (g2 : 2 ≤ g) (q0 : 0 < q) (gq : g ∣ q)
    (room : q + 4 * g ≤ N) (R : Repeats A N q g L₀) (R' : Repeats (rotate A) N q g L₁)
    (idem : H = 0 → ∀ T, 1 ≤ T → T ≤ g →
      (∀ T', T < T' → T' ≤ g → Cut.Same C.dvd N (domC g N A h.left) T') →
      ∀ y y' : ℤ, Cut.Inner g N T y → Cut.Inner g N T y' → (y : ZMod g) = (y' : ZMod g) →
        ZMod.castHom C.dvd (ZMod d) (y : ZMod g) ≠ 0 →
        ZMod.castHom C.dvd (ZMod d) (y : ZMod g) + T ≠ 0 →
        (B₀ (ZMod.castHom C.dvd (ZMod d) (y : ZMod g))
          + B₀ (ZMod.castHom C.dvd (ZMod d) (y : ZMod g) + T))
            * (domC g N A h.left T y - domC g N A h.left T y') = 0) :
    ∀ T, 1 ≤ T → T ≤ g → Cut.Same (dvd_refl g) N (domC g N A h.left) T := by
  have two : 2 * g ≤ N := by omega
  have lzN : (N : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hN
  obtain ⟨Ψ, -, LΨ, CΨ, refl⟩ := exists_reflected L C two hN
  have Hg : H < g := lt_of_lt_of_le C.lt
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne g)) C.dvd)
  have E : Window C.dvd H N Ψ (domC g N A h.left) := window_domC LΨ CΨ refl hN
  have E' : Window C.dvd H N Ψ (Cut.turn N (domC g N A h.left)) := by
    have Et : Window C.dvd H N Ψ (domC g N (rotate A) h.rot.left) :=
      window_neg (window_domC (lists_rot LΨ) (chain_neg CΨ)
        (fun u hu z => by rw [refl u hu z]) hN)
    have turned : ∀ T, 0 < T → ∀ y, Cut.turn N (domC g N A h.left) T y
        = domC g N (rotate A) h.rot.left T y := fun T hT y =>
      turn_domC h.left h.span_left hT y
    constructor
    · intro T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT
      have := Et.difference T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT
      have e1 : Cut.wsum1 Ψ (Cut.turn N (domC g N A h.left)) T y y' s
          = Cut.wsum1 Ψ (domC g N (rotate A) h.rot.left) T y y' s :=
        sum_congr rfl fun u _ => by
          rw [turned (T + u) (by omega), turned (T + u) (by omega)]
      have e2 : Cut.wsum2 H Ψ (Cut.turn N (domC g N A h.left)) T y y' s
          = Cut.wsum2 H Ψ (domC g N (rotate A) h.rot.left) T y y' s :=
        sum_congr rfl fun u _ => by
          rw [turned (T + u) (by omega), turned (T + u) (by omega)]
      rwa [e1, e2]
    · intro T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT a b trans
      have e1 : Cut.wsum1 Ψ (Cut.turn N (domC g N A h.left)) T y y' s
          = Cut.wsum1 Ψ (domC g N (rotate A) h.rot.left) T y y' s :=
        sum_congr rfl fun u _ => by
          rw [turned (T + u) (by omega), turned (T + u) (by omega)]
      rw [e1]
      refine Et.contact T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT
        (by rwa [turned _ (by omega), turned _ (by omega)] at a)
        (by rwa [turned _ (by omega), turned _ (by omega)] at b) fun u hu su c => ?_
      have := trans u hu su c
      rwa [turned _ (by omega), turned _ (by omega), turned _ (by omega)] at this
  have move : ∀ T y, 1 ≤ T → T ≤ g → Cut.Valid N T y → ∃ z, Cut.Inner g N T z ∧
      (z : ZMod g) = (y : ZMod g) ∧ domC g N A h.left T z = domC g N A h.left T y :=
    domC_placement h.left h.span_left (LΨ.alignedItems CΨ hN) hN g2 q0 gq room R R'
  have big : ∀ (T : ℕ) (y : ℤ), g < T → domC g N A h.left T y = 0 := by
    intro T y hT
    unfold domC
    split_ifs with c
    · exact domEntry_large h.left (by have := h.span_left; omega) (by omega)
    · rfl
  obtain ⟨n, δ, G⟩ := CΨ.growth
  have δg : ∀ i ≤ n, δ i ∣ g := fun i hi => by
    have := G.dvd_of_le (i := i) (j := n) hi le_rfl
    rwa [G.top] at this
  have dδ : ∀ i ≤ n, d ∣ δ i := fun i hi => by
    have := G.dvd_of_le (i := 0) (j := i) (Nat.zero_le _) hi
    rwa [G.base] at this
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have val : ∀ i (hi : i ≤ n) (x : ZMod g),
      ((x.val : ℕ) : ZMod (δ i)) = ZMod.castHom (δg i hi) (ZMod (δ i)) x := fun i hi x => by
    conv_rhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  -- the exceptional class of a grade below a step
  have omitted : ∀ i ≤ n, ∀ s < δ i,
      (((0 : ℕ) : ZMod (δ i)) - H + s = 0 ↔ s = H) := by
    intro i hi s hs
    have Hδ : H < δ i := lt_of_lt_of_le C.lt
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (δg i hi) g0) (dδ i hi))
    rw [Nat.cast_zero, zero_sub, neg_add_eq_zero, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt Hδ, Nat.mod_eq_of_lt hs, eq_comm]
  -- a multiple of the next step, as a translation
  have mult : ∀ i (hi : i < n), ∀ w : ZMod g,
      ZMod.castHom (δg (i + 1) hi) (ZMod (δ (i + 1))) w = 0 → δ (i + 1) ∣ w.val := by
    intro i hi w hw
    rw [← val (i + 1) hi] at hw
    exact (ZMod.natCast_eq_zero_iff _ _).1 hw
  refine wzero_off_g C.dvd B₀ C.lt CΨ.lead C.odd C.blank C.least refl lzN E big E' move idem
    n δ G.base G.top δg G.dvd_next (fun i hi s hs z w hw c => ?_) (fun i hi w hw keep => ?_)
  · rcases Nat.eq_zero_or_pos s with rfl | s0
    · have wd : ZMod.castHom C.dvd (ZMod d) w = 0 := by
        have h1 := (dδ (i + 1) hi).trans (mult i hi w hw)
        rw [← ZMod.natCast_zmod_val w, map_natCast]
        exact (ZMod.natCast_eq_zero_iff _ _).2 h1
      rw [CΨ.lead, CΨ.lead, map_add, wd, add_zero]
    -- one step of the period at a time
    obtain ⟨k, hk⟩ := mult i hi w hw
    have wk : w = k • (δ (i + 1) : ZMod g) := by
      rw [← ZMod.natCast_zmod_val w, hk, nsmul_eq_mul, Nat.cast_mul, mul_comm]
    have st : (δ i : ℕ) ∣ δ (i + 1) := G.dvd_next i hi
    have shift : ∀ m : ℕ, ZMod.castHom (δg i hi.le) (ZMod (δ i)) (z + m • (δ (i + 1) : ZMod g))
        = ZMod.castHom (δg i hi.le) (ZMod (δ i)) z := fun m => by
      rw [map_add, map_nsmul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 st, smul_zero,
        add_zero]
    have all : ∀ m : ℕ, Ψ s (z + m • (δ (i + 1) : ZMod g)) = Ψ s z := by
      intro m
      induction m with
      | zero => rw [zero_smul, add_zero]
      | succ m ih =>
        rw [succ_nsmul, ← add_assoc, G.keeps i hi s s0 hs _ fun q => ?_, ih]
        have sH := (omitted i hi.le s hs).1 q.1
        exact c.elim (fun c => c sH) fun c => c (by
          rw [← shift m, ← val i hi.le]
          exact q.2)
    rw [wk]
    exact all k
  · have dw : δ i ∣ w.val := by
      rw [← val i hi.le] at hw
      exact (ZMod.natCast_eq_zero_iff _ _).1 hw
    have := G.least i hi w.val dw fun v v0 vδ x c => by
      rw [ZMod.natCast_zmod_val]
      refine keep v v0 vδ x ?_
      by_cases vH : v = H
      · exact Or.inl fun q => c ⟨(omitted i hi.le v vδ).2 vH, (val i hi.le x).trans q⟩
      · exact Or.inr vH
    rw [← val (i + 1) hi]
    exact (ZMod.natCast_eq_zero_iff _ _).2 this

end SkewExistenceAyb.Wide
