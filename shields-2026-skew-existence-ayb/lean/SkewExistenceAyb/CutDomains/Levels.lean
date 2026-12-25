/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Identities
import SkewExistenceAyb.Boxes.CutInstance
import SkewExistenceAyb.FullDiagonal.DomainEntry

/-!
# The level arguments on the smallest-domain entries, and the descent on reach

For `lem:two-cuts` with items of any width.  `canonDiff h b c T x` is the difference of the
smallest-domain entries of the word at `(x, x + T)` and at its translate by `b`, on private
endpoints.

* `levels_vanish`: the level arguments on two families of differences related by the turn.
* `canon_turn`: the differences of the turned comparison are those of the reflected position.
* `canon_initial`: the first step of the recurrence, at the start zero.
* `translates_step`: translation at the reaches in `(T, b)` gives it at the reach `T`.
* `translates_zero`: **the entries of the smallest domain translate by `b` at every reach below
  `b`**.
* `reach_translate`: the same in any domain, with the long reaches.

**Differs from the paper's route.**  The induction is on the smallest-domain entries of the word,
every domain being read through them.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes

variable {F G D₀ D₀' : Diagram} {N b c T A C x l a : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- **The level arguments**: two families of differences related by the turn, with both identities
of `eq:cut-difference` and the rows of phase `c`, vanish. -/
theorem levels_vanish {D D' : ℕ → HField} [NeZero b] (cb : c < b) (Tb : T < b)
    (long : if c = 0 then 4 * b ≤ N else 5 * b + c ≤ N) (NZ : (N : ZMod b) = c)
    (least : ∀ p, Periodic B p → p = 0) (odd : ∀ i, B (c - i) = -B i)
    (Dsupp : ∀ x, D x ≠ 0 → 0 < x ∧ x < N - b - T ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c)
    (D'supp : ∀ x, D' x ≠ 0 → 0 < x ∧ x < N - b - T ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c)
    (D'D : ∀ x, D' x = -D (N - b - T - x))
    (diag : ∀ x : ℕ, (B x + B ((x : ZMod b) + T)) * D x = 0)
    (diag' : ∀ x : ℕ, (-B x + -B ((x : ZMod b) + T)) * D' x = 0)
    (step : ∀ x h : ℕ, 0 < x → (x : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ c → 0 < h →
      h < b ∨ h = b ∧ 0 < T ∧ 0 < c → x + h < N - b - T → (x : ZMod b) + h ≠ 0 →
      (B ((x : ZMod b) + h) - B h) * D x + (B ((x : ZMod b) + T) + B h) * D (x + h) = 0)
    (step' : ∀ x h : ℕ, 0 < x → (x : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ c → 0 < h →
      h < b ∨ h = b ∧ 0 < T ∧ 0 < c → x + h < N - b - T → (x : ZMod b) + h ≠ 0 →
      (-B ((x : ZMod b) + h) - -B h) * D' x
        + (-B ((x : ZMod b) + T) + -B h) * D' (x + h) = 0)
    (crow0 : 0 < c → B 0 ≠ 0 → B (-(T : ZMod b)) ≠ 3 * B 0 → ∀ k, c + k * b < N - b - T →
      D (c + k * b) = 0)
    (crow0' : 0 < c → -B 0 ≠ 0 → -B (-(T : ZMod b)) ≠ 3 * -B 0 → ∀ k, c + k * b < N - b - T →
      D' (c + k * b) = 0)
    (crow1 : 0 < c → B 0 ≠ 0 → B (-(T : ZMod b)) = 3 * B 0 → ∀ k, c + (k + 1) * b < N - b - T →
      D (c + (k + 1) * b) = -D (c + k * b))
    (crow1' : 0 < c → -B 0 ≠ 0 → -B (-(T : ZMod b)) = 3 * -B 0 → ∀ k,
      c + (k + 1) * b < N - b - T → D' (c + (k + 1) * b) = -D' (c + k * b)) :
    ∀ x, D x = 0 := by
  have b0 : 0 < b := by omega
  set R := N - b - T with hR
  have invol : ∀ x, D x ≠ 0 → D' (R - x) = -D x := by
    intro x hx
    have := (Dsupp x hx).2.1
    rw [D'D, show R - (R - x) = x by omega]
  -- a generic combination of the two differences
  obtain ⟨lam, lam1, lam2, lam3⟩ : ∃ lam : HField, lam ≠ 1 ∧ lam ≠ -1 ∧
      ∀ x < R, D x ≠ 0 → lam ≠ -D' x / D x := by
    classical
    obtain ⟨lam, hl⟩ := Infinite.exists_notMem_finset
      (insert 1 (insert (-1) ((range R).image fun x => -D' x / D x)))
    rw [mem_insert, mem_insert, not_or, not_or] at hl
    exact ⟨lam, hl.1, hl.2.1, fun x xR _ e =>
      hl.2.2 (mem_image.2 ⟨x, mem_range.2 xR, e.symm⟩)⟩
  set E : ℕ → HField := fun x => D x + lam * D' x with hE
  have Esupp : ∀ x, E x ≠ 0 → 0 < x ∧ x < R ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c := by
    intro x hx
    by_cases d1 : D x = 0
    · refine D'supp x fun d2 => hx ?_
      simp only [hE, d1, d2, mul_zero, add_zero]
    · exact Dsupp x d1
  have ER : ∀ x, x < R → E (R - x) = -(D' x + lam * D x) := by
    intro x xR
    have e1 : D (R - x) = -D' x := by rw [D'D, neg_neg]
    have e2 : D' (R - x) = -D x := by rw [D'D, show R - (R - x) = x by omega]
    simp only [hE, e1, e2]
    ring
  have Eturn : ∀ x, E x ≠ 0 → E (R - x) ≠ 0 := by
    intro x hx
    have xR := (Esupp x hx).2.1
    rw [ER x xR, neg_ne_zero]
    intro e
    by_cases d1 : D x = 0
    · rw [d1, mul_zero, add_zero] at e
      exact hx (by simp only [hE, d1, e, mul_zero, add_zero])
    · refine lam3 x xR d1 ?_
      rw [eq_div_iff d1]
      linear_combination e
  have Ediag : ∀ x : ℕ, (B x + B ((x : ZMod b) + T)) * E x = 0 := by
    intro x
    have a := diag x
    have a' := diag' x
    simp only [hE]
    linear_combination a - lam * a'
  have Estep : ∀ x h' : ℕ, 0 < x → (x : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ c → 0 < h' →
      h' < b ∨ h' = b ∧ 0 < T ∧ 0 < c → x + h' < R → (x : ZMod b) + h' ≠ 0 →
      (B ((x : ZMod b) + h') - B h') * E x + (B ((x : ZMod b) + T) + B h') * E (x + h')
        = 0 := by
    intro x h' x0 x1 x2 h0 hb fit land
    have a := step x h' x0 x1 x2 h0 hb fit land
    have a' := step' x h' x0 x1 x2 h0 hb fit land
    simp only [hE]
    linear_combination a - lam * a'
  have Ezero : ∀ x, E x = 0 := by
    have Rc : (R : ZMod b) = c - T := by
      have : b + T ≤ N := by
        split_ifs at long <;> omega
      rw [hR, show N - b - T = N - (b + T) by omega, Nat.cast_sub this, NZ, Nat.cast_add,
        ZMod.natCast_self, zero_add]
    by_cases c0 : c = 0
    · rw [ite_eq_left c0] at long
      refine cut_differences_vanish (b := b) (T := T) (R := R) (B := B) (D := E)
        { least := least
          odd := fun i => ?_
          long := by omega
          turnR := by rw [Rc, c0, Nat.cast_zero, zero_sub]
          support := fun x hx => ?_
          turn := Eturn
          diagonal := Ediag
          step := fun x h' x0 x1 x2 h0 hb fit land => ?_ }
      · have := odd i
        rwa [c0, Nat.cast_zero, zero_sub] at this
      · obtain ⟨a1, a2, a3, a4⟩ := Esupp x hx
        rw [c0, Nat.cast_zero] at a4
        exact ⟨a1, a2, a3, a4⟩
      · exact Estep x h' x0 x1 (by rwa [c0, Nat.cast_zero]) h0 (Or.inl hb) fit land
    rw [ite_eq_right c0] at long
    have cpos : 0 < c := Nat.pos_of_ne_zero c0
    have cz : (c : ZMod b) ≠ 0 := fun e =>
      c0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff c b).1 e) cb)
    by_cases B0 : B 0 = 0
    · have W : Wide.RemainderCutData b c T R B E :=
        { least := least
          refl := odd
          blank := B0
          phase := cz
          long := by omega
          turnR := Rc
          support := Esupp
          turn := Eturn
          diagonal := Ediag
          step := fun x h' x0 x1 x2 h0 hle hT fit land => by
            refine Estep x h' x0 x1 x2 h0 ?_ fit land
            rcases hle.lt_or_eq with d | d
            exacts [Or.inl d, Or.inr ⟨d, hT d, cpos⟩] }
      exact fun x => W.vanish x
    have P : PosCutData b c T R B E :=
      { c_pos := cpos
        c_lt := cb
        T_lt := Tb
        least := least
        odd := odd
        long := by omega
        turnR := Rc
        support := Esupp
        turn := Eturn
        diagonal := Ediag
        step := fun x h' x0 x1 x2 h0 hb fit land => by
          refine Estep x h' x0 x1 x2 h0 ?_ fit land
          rcases hb with d | d
          exacts [Or.inl d, Or.inr ⟨d.1, d.2, cpos⟩] }
    have B0' : -B (0 : ZMod b) ≠ 0 := neg_ne_zero.2 B0
    have iff3 : -B (-(T : ZMod b)) = 3 * -B 0 ↔ B (-(T : ZMod b)) = 3 * B 0 := by
      rw [mul_neg, neg_inj]
    refine cut_differences_vanish_ne P B0 (fun alt k hk => ?_) (fun alt k hk => ?_)
    · have a : D (c + k * b) = 0 := crow0 cpos B0 alt k hk
      have a' : D' (c + k * b) = 0 := crow0' cpos B0' (fun e => alt (iff3.1 e)) k hk
      simp only [hE, a, a', mul_zero, add_zero]
    · have a : D (c + (k + 1) * b) = -D (c + k * b) := crow1 cpos B0 alt k hk
      have a' : D' (c + (k + 1) * b) = -D' (c + k * b) :=
        crow1' cpos B0' (iff3.2 alt) k hk
      simp only [hE, a, a']
      ring
  -- recover the two differences
  have Dzero : ∀ x, D x = 0 := by
    intro x
    by_contra d1
    have xR := (Dsupp x d1).2.1
    have a := Ezero x
    have a' := Ezero (R - x)
    rw [ER x xR, neg_eq_zero] at a'
    simp only [hE] at a
    have : (1 - lam * lam) * D x = 0 := by linear_combination a - lam * a'
    rcases mul_eq_zero.1 this with z | z
    · have : (lam - 1) * (lam + 1) = 0 := by linear_combination -z
      rcases mul_eq_zero.1 this with w | w
      · exact lam1 (sub_eq_zero.1 w)
      · exact lam2 (eq_neg_of_add_eq_zero_left w)
    · exact d1 z
  exact Dzero

/-! ## The smallest-domain differences -/

/-- The difference of the smallest-domain entry at `(x, x + T)` and its translate by `b`, on private
endpoints; zero elsewhere. -/
noncomputable def canonDiff (h : Coequal F G N) (b c T x : ℕ) : HField :=
  if 0 < x ∧ x + b + T < N ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c then
    domEntry (b + c) F h.left x (x + T) - domEntry (b + c) F h.left (x + b) (x + b + T)
  else 0

/-- The hypotheses of `lem:two-cuts` on one heading. -/
structure CutHeading (h : Coequal F G N)
    (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0) (b c A C : ℕ)
    (B : ZMod b → HField) : Prop where
  facts : LowerFacts (h.board 0 hreach) b c B
  cb : c < b
  long : if c = 0 then 4 * b ≤ N else 5 * b + c ≤ N
  least : ∀ p, Periodic B p → p = 0
  bA : b ≤ A
  AN : A ≤ N - b
  bdA : b ∣ A
  cutA : heightB F (A - 1) = 1
  bC : b ≤ C
  CN : C ≤ N - b
  bdC : b ∣ N - C
  cutC : heightB F C = 1

theorem CutHeading.two (H : CutHeading h hreach b c A C B) : 2 * b ≤ N := by
  have := H.long
  split_ifs at this <;> omega

/-- The turned comparison has the same hypotheses, with the cycle `-B`. -/
theorem CutHeading.turned (H : CutHeading h hreach b c A C B) :
    CutHeading h.rot (reach_rot hreach) b c (N - C) (N - A) (fun z => -B z) := by
  have spF : span F = N := h.span_left
  have rcut : ∀ k < N, heightB (SkewGluing.rotate F) k = heightB F (N - 1 - k) := by
    intro k kN
    rw [Induction.heightB_rotate h.left (by rw [spF]; exact kN), spF]
  have AN := H.AN
  have CN := H.CN
  have bA := H.bA
  have bC := H.bC
  have N2 := H.two
  have b0 : 0 < b := by have := H.cb; omega
  exact
    { facts := H.facts.turned
      cb := H.cb
      long := H.long
      least := fun p hp => H.least p fun z => neg_injective (hp z)
      bA := by omega
      AN := by omega
      bdA := H.bdC
      cutA := by
        rw [rcut _ (by omega), show N - 1 - (N - C - 1) = C by omega]
        exact H.cutC
      bC := by omega
      CN := by omega
      bdC := by rw [show N - (N - A) = A by omega]; exact H.bdA
      cutC := by
        rw [rcut _ (by omega), show N - 1 - (N - A) = A - 1 by omega]
        exact H.cutA }

/-- An entry of the turned comparison is the reflected one. -/
theorem dom_turn {x j : ℕ} (xj : x < j) (jN : j ≤ N) :
    domEntry (b + c) (SkewGluing.rotate F) h.rot.left x j
      = domEntry (b + c) F h.left (N - j) (N - x) := by
  have := domEntry_rotate (g := b + c) h.left (x := N - j) (j := N - x) h.span_left (by omega)
    (by omega)
  rw [show N - (N - x) = x by omega, show N - (N - j) = j by omega] at this
  exact this

theorem Translates.turned {T : ℕ} (H : Translates h b c T) (NZ : (N : ZMod b) = c) :
    Translates h.rot b c T := by
  intro r y Tr rb y1 j1 fit
  have r0 : 0 < r := by omega
  have y0 : 0 < y := Nat.pos_of_ne_zero fun z => y1 (by rw [z, Nat.cast_zero])
  obtain ⟨z, hz⟩ : ∃ z, z + y + r + b = N := ⟨N - y - r - b, by omega⟩
  have zc : (z : ZMod b) = c - y - r := by
    have := congrArg (fun n : ℕ => (n : ZMod b)) hz
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero, NZ] at this
    linear_combination this
  have key := H r z Tr rb (by
      rw [zc]
      intro q
      exact j1 (by linear_combination -q))
    (by
      rw [zc]
      intro q
      exact y1 (by linear_combination -q)) (by omega)
  rw [dom_turn (h := h) (x := y) (j := y + r) (by omega) (by omega),
    dom_turn (h := h) (x := y + b) (j := y + b + r) (by omega) (by omega),
    show N - (y + r) = z + b by omega, show N - y = z + b + r by omega,
    show N - (y + b + r) = z by omega, show N - (y + b) = z + r by omega]
  exact key.symm

/-- **The differences of the turned comparison are those of the reflected position.** -/
theorem canon_turn (cb : c < b) (NZ : (N : ZMod b) = c) (T0 : 0 < T) (x : ℕ) :
    canonDiff h.rot b c T x = -canonDiff h b c T (N - b - T - x) := by
  have b0 : 0 < b := by omega
  have cast : x + b + T < N → ((N - b - T - x : ℕ) : ZMod b) = c - T - x := by
    intro fit
    rw [show N - b - T - x = N - (b + T + x) by omega, Nat.cast_sub (by omega), NZ, Nat.cast_add,
      Nat.cast_add, ZMod.natCast_self]
    ring
  unfold canonDiff
  by_cases p : 0 < x ∧ x + b + T < N ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c
  · obtain ⟨x0, fit, x1, x2⟩ := p
    have e := cast fit
    have r1 : ((N - b - T - x : ℕ) : ZMod b) ≠ 0 := by
      rw [e]
      intro q
      exact x2 (by linear_combination -q)
    have r2 : ((N - b - T - x : ℕ) : ZMod b) + T ≠ c := by
      rw [e]
      intro q
      exact x1 (by linear_combination -q)
    have r0 : 0 < N - b - T - x :=
      Nat.pos_of_ne_zero fun z => r1 (by rw [z, Nat.cast_zero])
    rw [ite_eq_left ⟨x0, fit, x1, x2⟩, ite_eq_left ⟨r0, by omega, r1, r2⟩,
      dom_turn (h := h) (x := x) (j := x + T) (by omega) (by omega),
      dom_turn (h := h) (x := x + b) (j := x + b + T) (by omega) (by omega),
      show N - (x + T) = N - b - T - x + b by omega,
      show N - x = N - b - T - x + b + T by omega,
      show N - (x + b + T) = N - b - T - x by omega,
      show N - (x + b) = N - b - T - x + T by omega]
    ring
  rw [ite_eq_right p, ite_eq_right, neg_zero]
  rintro ⟨r0, fit, r1, r2⟩
  have q : x + b + T < N := by omega
  have e := cast q
  have x1 : (x : ZMod b) ≠ 0 := fun z => r2 (by rw [e, z]; ring)
  refine p ⟨Nat.pos_of_ne_zero fun z => x1 (by rw [z, Nat.cast_zero]), q, x1, fun z => r1 ?_⟩
  rw [e, ← z]
  ring

/-- The second identity for the differences. -/
theorem canon_diag (H : CutHeading h hreach b c A C B) (Tr : Translates h b c T) (T0 : 0 < T)
    (Tb : T < b) (x : ℕ) : (B x + B ((x : ZMod b) + T)) * canonDiff h b c T x = 0 := by
  unfold canonDiff
  split_ifs with p
  swap
  · rw [mul_zero]
  obtain ⟨x0, fit, x1, x2⟩ := p
  have e : (x : ZMod b) = ((x + b : ℕ) : ZMod b) := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  exact cut_second H.facts H.cb H.two H.least Tr H.bA H.AN H.bdA H.cutA H.bC H.CN H.bdC H.cutC e
    T0 Tb x1 x2 (by omega) fit

/-- The first identity for the differences. -/
theorem canon_step (H : CutHeading h hreach b c A C B) (Tr : Translates h b c T) (T0 : 0 < T)
    (Tb : T < b) (x h₀ : ℕ) (x0 : 0 < x) (x1 : (x : ZMod b) ≠ 0) (x2 : (x : ZMod b) + T ≠ c)
    (h0 : 0 < h₀) (hb : h₀ < b ∨ h₀ = b ∧ 0 < T ∧ 0 < c) (fit : x + h₀ < N - b - T)
    (land : (x : ZMod b) + h₀ ≠ 0) :
    (B ((x : ZMod b) + h₀) - B h₀) * canonDiff h b c T x
      + (B ((x : ZMod b) + T) + B h₀) * canonDiff h b c T (x + h₀) = 0 := by
  have e : (x : ZMod b) = ((x + b : ℕ) : ZMod b) := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have main := cut_first (h₀ := h₀) H.facts H.cb H.two H.least Tr H.bA H.AN H.bdA H.cutA H.bC
    H.CN H.bdC H.cutC e T0 Tb x1 x2 h0 (by
      rcases hb with d | d
      · exact Or.inl d
      · exact Or.inr ⟨d.1, d.2.2⟩) (by omega) (by omega) land
  have D1 : canonDiff h b c T x = domEntry (b + c) F h.left x (x + T)
      - domEntry (b + c) F h.left (x + b) (x + b + T) := by
    rw [canonDiff, ite_eq_left ⟨x0, by omega, x1, x2⟩]
  by_cases mix : (x : ZMod b) + h₀ + T = c
  · have z : B ((x : ZMod b) + T) + B h₀ = 0 := by
      have q : (x : ZMod b) + T = c - h₀ := by linear_combination mix
      rw [q, H.facts.odd, neg_add_cancel]
    rw [z, zero_mul, add_zero] at main ⊢
    rwa [D1]
  have D2 : canonDiff h b c T (x + h₀) = domEntry (b + c) F h.left (x + h₀) (x + h₀ + T)
      - domEntry (b + c) F h.left (x + b + h₀) (x + b + h₀ + T) := by
    rw [canonDiff, ite_eq_left ⟨by omega, by omega, by rwa [Nat.cast_add],
      by rwa [Nat.cast_add]⟩, show x + h₀ + b = x + b + h₀ by omega]
  rw [D1, D2]
  exact main

/-! ## The rows of phase `c` -/

/-- The first step of the recurrence, from the agreement of the terms of positive grade at the
start `-T`. -/
private theorem initial_recurrence {Bd : Board HField} (L : LowerFacts Bd b c B)
    (init : HigherAgreeZ Bd b T (-T)) (cb : c < b) (Tb : T < b) (T0 : 0 < T) (c0 : 0 < c)
    {j : ℕ} (j0 : j = 0) (fit : (j + 2) * b + c ≤ Bd.l) :
    let s : ℕ → HField := fun j => Bd.ent ((j * b : ℕ) - T) (j * b : ℕ)
    (B (-(T : ZMod b)) - B 0) * (s j - s (j + 1)) + 2 * B 0 * (s (j + 1) - s (j + 2)) = 0 := by
  intro s
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have fit' : j * b + 2 * b + c ≤ Bd.l := by rwa [Nat.add_mul] at fit
  have Tz : (T : ZMod b) ≠ 0 := fun e =>
    T0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff T b).1 e) Tb)
  -- the arm values
  have Bc : B (c : ZMod b) = -B 0 := by
    have := L.odd 0
    rwa [sub_zero] at this
  have ndvd : ∀ i : ℕ, (i : ZMod b) = -(T : ZMod b) → ¬b ∣ i := fun i e d =>
    Tz (neg_eq_zero.1 (e.symm.trans ((ZMod.natCast_eq_zero_iff i b).2 d)))
  have dT : ∀ i : ℕ, i < Bd.l → (i : ZMod b) = -(T : ZMod b) → Bd.arm 0 i = B (-(T : ZMod b)) :=
    fun i il e => by
      have i0 : 0 < i := Nat.pos_of_ne_zero fun z => by
        rw [z, Nat.cast_zero] at e
        exact Tz (neg_eq_zero.1 e.symm)
      rw [L.diag i i0 il (fun _ => ndvd i e), e]
  have dC : ∀ i : ℕ, 0 < i → i < Bd.l → (i : ZMod b) = c → Bd.arm 0 i = -B 0 := by
    intro i i0 il e
    rw [L.diag i i0 il (fun h => absurd h c0.ne'), e, Bc]
  have lb : ((Bd.l - b : ℕ) : ZMod b) = c := by
    rw [Nat.cast_sub (by omega), self, sub_zero, L.span]
  have armb : Bd.arm 0 (Bd.l - b) = -B 0 := dC _ (by omega) (by omega) lb
  -- `eq:padded-arms` at one start
  have expand : ∀ y J I' : ℕ, J = y * b → I' = J + b - T → J + b ≤ Bd.l →
      Bd.deriv I' (Bd.l - J) (Bd.l - b)
        = ∑ u ∈ range (Bd.l + 1), Bd.armsZ ((J : ℤ) - T) T b I' J u
          + quadPart Bd.X I' (Bd.l - J) (Bd.l - b) := by
    intro y J I' _ eI Jl
    exact Bd.ordered_armsZ (by rw [L.zero]; omega) (by omega) (by omega) (by omega) b0 (by omega)
      (by rw [L.zero]; omega)
  have jb1 : (j + 1) * b = j * b + b := by rw [Nat.add_mul, one_mul]
  have e1 := expand j (j * b) (j * b + b - T) rfl rfl (by omega)
  have e2 := expand (j + 1) (j * b + b) (j * b + b + b - T) jb1.symm rfl (by omega)
  -- the differentiated values agree
  have value : Bd.X (j * b + b - T) (Bd.l - j * b)
      = Bd.X (j * b + b + b - T) (Bd.l - (j * b + b)) := by
    have e : ∀ i J : ℕ, i + T = J + b → J + b ≤ Bd.l →
        Bd.X i (Bd.l - J) = Bd.arm (b - T) i := by
      intro i J h1 h2
      unfold Board.arm armF
      rw [L.zero, ite_eq_left (by omega : i + 0 ≤ Bd.l + (b - T)),
        show Bd.l + (b - T) - 0 - i = Bd.l - J by omega]
    rw [e (j * b + b - T) (j * b) (by omega) (by omega),
      e (j * b + b + b - T) (j * b + b) (by omega) (by omega),
      show j * b + b + b - T = j * b + b - T + b by omega]
    refine (L.arms (b - T) (by omega) (by omega) _ (by omega) (by omega) (fun _ eq d => ?_)).symm
    have Tc : T = c := by omega
    have z := (ZMod.natCast_eq_zero_iff _ b).2 d
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add, zero_sub,
      neg_eq_zero] at z
    exact Tz z
  have deriv := L.deriv _ _ _ _ (Bd.l - b) value
  have q1 : quadPart Bd.X (j * b + b - T) (Bd.l - j * b) (Bd.l - b) = 0 :=
    Bd.quadPart_eq_zero (by rw [L.zero]; omega)
  have q2 : quadPart Bd.X (j * b + b + b - T) (Bd.l - (j * b + b)) (Bd.l - b) = 0 :=
    Bd.quadPart_eq_zero (by rw [L.zero]; omega)
  rw [q1, add_zero] at e1
  rw [q2, add_zero] at e2
  have sums := e1.symm.trans (deriv.trans e2)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
    sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), Nat.zero_add] at sums
  -- the terms of positive grade
  have higher : ∑ u ∈ Ico 1 (Bd.l + 1),
        Bd.armsZ (((j * b : ℕ) : ℤ) - T) T b (j * b + b - T) (j * b) u
      = ∑ u ∈ Ico 1 (Bd.l + 1),
        Bd.armsZ (((j * b + b : ℕ) : ℤ) - T) T b (j * b + b + b - T) (j * b + b) u := by
    have z : j * b = 0 := by rw [j0, zero_mul]
    have h := init
    unfold HigherAgreeZ at h
    rw [z, show (0 : ℕ) + b - T = (-(T : ℤ) + b).toNat by omega,
      show (0 : ℕ) + b + b - T = (-(T : ℤ) + b + b).toNat by omega,
      show (0 : ℕ) = (-(T : ℤ) + T).toNat by omega,
      show ((((-(T : ℤ) + T).toNat : ℕ)) : ℤ) - T = -(T : ℤ) by omega,
      show ((((-(T : ℤ) + T).toNat + b : ℕ)) : ℤ) - T = -(T : ℤ) + b by omega,
      show (-(T : ℤ) + T).toNat + b = (-(T : ℤ) + b + T).toNat by omega]
    exact h
  rw [higher] at sums
  have zero := add_right_cancel sums
  -- the term of grade `0`
  have arm0 : ∀ J I' : ℕ, I' + T = J + b → (J : ZMod b) = 0 → J + b ≤ Bd.l →
      Bd.armsZ ((J : ℤ) - T) T b I' J 0
        = (B (-(T : ZMod b)) - B 0) * Bd.ent ((J : ℤ) - T) J
          + 2 * B 0 * Bd.ent ((J + b : ℕ) - T) (J + b : ℕ)
          - B 0 * Bd.ent ((b : ℤ) - T) b
          - B (-(T : ZMod b)) * Bd.ent ((Bd.l : ℤ) - b) ((Bd.l : ℤ) - b + T) := by
    intro J I' h1 h2 h3
    have I0 : (I' : ZMod b) = -(T : ZMod b) := by
      have := congrArg (fun n : ℕ => (n : ZMod b)) h1
      simp only [Nat.cast_add, h2, self, add_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    have lJ : ((Bd.l - J : ℕ) : ZMod b) = c := by
      rw [Nat.cast_sub (by omega), h2, sub_zero, L.span]
    unfold Board.armsZ
    rw [dT I' (by omega) I0, armb, L.zero]
    rw [show (J : ℤ) - T - (0 : ℕ) = (J : ℤ) - T by omega,
      show ((J : ℤ) + b - (0 : ℕ) + (0 : ℕ)) = ((J + b : ℕ) : ℤ) by omega,
      show (I' : ℤ) = ((J + b : ℕ) : ℤ) - T by omega,
      show (b : ℤ) - T - (0 : ℕ) = (b : ℤ) - T by omega,
      show (Bd.l : ℤ) - b + T + (0 : ℕ) = (Bd.l : ℤ) - b + T by omega]
    rcases Nat.eq_zero_or_pos J with J0 | J0
    · -- at the terminal closing the two occurrences of the first fixed arm cancel
      subst J0
      rw [Nat.zero_add]
      ring
    · rw [dC (Bd.l - J) (by omega) (by omega) lJ]
      ring
  rw [arm0 (j * b) (j * b + b - T) (by omega) (by rw [Nat.cast_mul, self, mul_zero]) (by omega),
    arm0 (j * b + b) (j * b + b + b - T) (by omega)
      (by rw [Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add]) (by omega)] at zero
  have s1 : s (j + 1) = Bd.ent ((j * b + b : ℕ) - T) (j * b + b : ℕ) := by
    simp only [s, jb1]
  have s2 : s (j + 2) = Bd.ent ((j * b + b + b : ℕ) - T) (j * b + b + b : ℕ) := by
    simp only [s, show (j + 2) * b = j * b + b + b by ring]
  rw [s1, s2]
  change (B (-(T : ZMod b)) - B 0) * (Bd.ent ((j * b : ℕ) - T) (j * b : ℕ) - _) + _ = 0
  linear_combination zero

/-- The terms of positive grade agree at the start `-T`. -/
theorem canon_higher_initial (H : CutHeading h hreach b c A C B) (Tr : Translates h b c T)
    (T0 : 0 < T) (Tb : T < b) (c0 : 0 < c) : HigherAgreeZ (h.board 0 hreach) b T (-T) := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have L := H.facts
  have N2 := H.two
  have N5 : 5 * b + c ≤ N := by
    have := H.long
    rwa [ite_eq_right c0.ne'] at this
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (N : ZMod b) = c := L.span
  have ll : (h.board 0 hreach).l = N := rfl
  have e0 : (h.board 0 hreach).e = 0 := rfl
  have small : ∀ n : ℕ, 0 < n → n < b → (n : ZMod b) ≠ 0 := fun n n0 nb e =>
    n0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n b).1 e) nb)
  have cz : (c : ZMod b) ≠ 0 := small c c0 cb
  have bT : ((b - T : ℕ) : ZMod b) ≠ 0 := small _ (by omega) (by omega)
  have bbT : ((b + b - T : ℕ) : ZMod b) ≠ 0 := by
    rwa [show b + b - T = b - T + b by omega, Nat.cast_add, self, add_zero]
  have nd : ∀ i : ℕ, (i : ZMod b) ≠ 0 → ¬b ∣ i := fun i ne d =>
    ne ((ZMod.natCast_eq_zero_iff i b).2 d)
  -- a wide item starts at or after `b`
  have start : ∀ y j a l : ℕ, Wide F (b + c) y j a l → b ≤ a := by
    intro y j a l w
    obtain ⟨E, hE⟩ := exists_itemWord h.left w.1 w.2.1
    obtain ⟨d, -⟩ := wide_alignment L cb H.least hE w.1 (by have := w.2.2.1; omega)
    exact Nat.le_of_dvd w.1.one_le d
  unfold HigherAgreeZ
  refine sum_congr rfl fun u hu => ?_
  rw [mem_Ico, ll] at hu
  have u0 : 0 < u := hu.1
  rw [show (-(T : ℤ) + b).toNat = b - T by omega, show (-(T : ℤ) + T).toNat = 0 by omega,
    show (-(T : ℤ) + b + b).toNat = b + b - T by omega,
    show (-(T : ℤ) + b + T).toNat = b by omega]
  -- the interval ending on the grid crosses the cut before `A`
  have gone : (h.board 0 hreach).ent ((b : ℤ) - T - u) b = 0 := by
    rcases lt_or_ge ((b : ℤ) - T - u) 0 with q | q
    · exact ent_neg q
    rw [show (b : ℤ) - T - u = ((b - T - u : ℕ) : ℤ) by omega, board_nat (by omega)]
    rcases Nat.eq_zero_or_pos (b - T - u) with z | z
    · rw [z]
      exact ent_cM_row_zero h.left h.span_left _
    rw [← domEntry_near_end L cb H.least (x := b - T - u) (j := b) (Or.inl (by omega))]
    have := dom_zero_opening (h := h) (b := b) (c := c) (T := T) (r := T + u)
      (y := b - T - u) Tr (by omega) (by omega) (small _ z (by omega)) (by
        rw [← Nat.cast_add, show b - T - u + (T + u) = b by omega, self]
        exact cz.symm) (by omega) H.bA H.AN H.bdA H.cutA (z := b) (by omega) (by omega)
      dvd_rfl
    rwa [show b - T - u + (T + u) = b by omega] at this
  have past : ∀ p q : ℤ, (N : ℤ) < q → (h.board 0 hreach).ent p q = 0 := fun p q q' =>
    ent_past (by rw [ll]; exact q')
  unfold Board.armsZ
  rw [e0, ll, ent_neg (by omega : -(T : ℤ) - u < 0),
    show -(T : ℤ) + b - u = (b : ℤ) - T - u by omega, gone,
    show ((0 : ℕ) : ℤ) + b - (0 : ℕ) + u = ((b + u : ℕ) : ℤ) by omega,
    show (b : ℤ) + b - (0 : ℕ) + u = ((b + b + u : ℕ) : ℤ) by omega,
    Nat.sub_zero]
  rcases le_or_gt b (u + T) with big | uT
  · -- the large grades vanish
    have closing : (h.board 0 hreach).ent ((N : ℤ) - b) ((N : ℤ) - b + T + u) = 0 := by
      rcases lt_or_ge (N : ℤ) ((N : ℤ) - b + T + u) with q | q
      · exact past _ _ q
      rw [show (N : ℤ) - b = ((N - b : ℕ) : ℤ) by omega,
        show ((N - b : ℕ) : ℤ) + T + u = (N : ℤ) by omega, board_nat le_rfl, Nat.sub_self]
      exact ent_cM_col_zero h.left h.span_left _
    have long : ∀ y : ℕ, (y : ZMod b) ≠ 0 → y < b + b → ∀ j : ℕ, y + b ≤ j →
        (∀ a l, Wide F (b + c) y j a l → y < a + b) →
        (h.board 0 hreach).ent (y : ℤ) (j : ℤ) = 0 := by
      intro y y1 _ j yj near
      rcases lt_or_ge N j with q | q
      · exact past _ _ (by exact_mod_cast q)
      rw [board_nat q]
      exact long_zero_opening L cb N2 H.least yj q y1 near
    have E1 := long (b - T) bT (by omega) (b + u) (by omega) fun a l w => by
      have := start _ _ a l w
      omega
    have E2 := long (b + b - T) bbT (by omega) (b + b + u) (by omega) fun a l w => by
      have := start _ _ a l w
      omega
    rw [E1, E2, closing]
    ring
  have ub : u < b := by omega
  have armL : (h.board 0 hreach).arm u N = (h.board 0 hreach).arm u (N - b) := by
    have lb : ((N - b : ℕ) : ZMod b) = c := by
      rw [Nat.cast_sub (by omega), lc, self, sub_zero]
    have := arm_period L u0 ub (i := N - b) (by omega) (fun _ _ => nd _ (lb ▸ cz)) 1
      (by rw [ll]; omega)
    rwa [one_mul, show N - b + b = N by omega] at this
  have armI : (h.board 0 hreach).arm u (b + b - T) = (h.board 0 hreach).arm u (b - T) := by
    have := arm_period L u0 ub (i := b - T) (by omega) (fun _ _ => nd _ bT) 1 (by rw [ll]; omega)
    rwa [one_mul, show b - T + b = b + b - T by omega] at this
  -- the second moving family
  have two' : ((h.board 0 hreach).arm u (N - b) + (h.board 0 hreach).arm u (N - b))
        * (h.board 0 hreach).ent (b - T : ℕ) (b + u : ℕ)
      = ((h.board 0 hreach).arm u (N - b) + (h.board 0 hreach).arm u (N - b))
        * (h.board 0 hreach).ent (b + b - T : ℕ) (b + b + u : ℕ) := by
    by_cases uc : u = c
    · have lb : ((N - b : ℕ) : ZMod b) = c := by
        rw [Nat.cast_sub (by omega), lc, self, sub_zero]
      have z := mixed_zero L u0 ub (h := b) (y := N - b) (by omega) (by rw [ll]; omega)
        (by rw [lb, uc, self, add_zero]) (lb ▸ cz)
      rw [ll] at z
      rw [z, zero_mul, zero_mul]
    have uz : ((u : ℕ) : ZMod b) ≠ c := by
      intro e
      have := (ZMod.natCast_eq_natCast_iff u c b).1 e
      exact uc (Nat.ModEq.eq_of_lt_of_lt this ub cb)
    have j1 : ((b - T : ℕ) : ZMod b) + (T + u : ℕ) ≠ c := by
      rw [← Nat.cast_add, show b - T + (T + u) = b + u by omega, Nat.cast_add, self, zero_add]
      exact uz
    have v1 : (h.board 0 hreach).ent (b - T : ℕ) (b + u : ℕ)
        = domEntry (b + c) F h.left (b - T) (b - T + (T + u)) := by
      rw [board_nat (by omega), domEntry_near_end L cb H.least (Or.inl (by omega)),
        show b - T + (T + u) = b + u by omega]
    have v2 : (h.board 0 hreach).ent (b + b - T : ℕ) (b + b + u : ℕ)
        = domEntry (b + c) F h.left (b - T + b) (b - T + b + (T + u)) := by
      rw [board_nat (by omega), show b - T + b = b + b - T by omega,
        show b + b - T + (T + u) = b + b + u by omega]
      refine kernel_eq_dom_of_near L cb N2 H.least bbT ?_ (by omega) fun a l pos alN long ay _ =>
        Or.inl ?_
      · rw [Nat.cast_add, Nat.cast_add, self, add_zero, zero_add]
        exact uz
      have alF : a + l < span F := h.span_left.symm ▸ alN
      have := start (b + b - T) (a + l) a l ⟨pos, alF, long, by omega, le_rfl⟩
      omega
    rw [v1, v2, Tr (T + u) (b - T) (by omega) (by omega) bT j1 (by omega)]
  rw [armL, armI]
  linear_combination -two'

/-- **The first step of the recurrence**, on the smallest-domain entries. -/
theorem canon_initial (H : CutHeading h hreach b c A C B) (Tr : Translates h b c T)
    (T0 : 0 < T) (Tb : T < b) (c0 : 0 < c) :
    (B (-(T : ZMod b)) - B 0) * (0 - domEntry (b + c) F h.left (b - T) b)
      + 2 * B 0 * canonDiff h b c T (b - T) = 0 := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have L := H.facts
  have N2 := H.two
  have N5 : 5 * b + c ≤ N := by
    have := H.long
    rwa [ite_eq_right c0.ne'] at this
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have small : ∀ n : ℕ, 0 < n → n < b → (n : ZMod b) ≠ 0 := fun n n0 nb e =>
    n0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n b).1 e) nb)
  have bT : ((b - T : ℕ) : ZMod b) ≠ 0 := small _ (by omega) (by omega)
  have bbT : ((b + b - T : ℕ) : ZMod b) ≠ 0 := by
    rwa [show b + b - T = b - T + b by omega, Nat.cast_add, self, add_zero]
  have cz : (c : ZMod b) ≠ 0 := small c c0 cb
  have rec_ := initial_recurrence (T := T) L (canon_higher_initial H Tr T0 Tb c0) cb Tb T0 c0
    (j := 0) rfl (by change (0 + 2) * b + c ≤ N; omega)
  have s0 : (h.board 0 hreach).ent (((0 * b : ℕ) : ℤ) - T) (0 * b : ℕ) = 0 :=
    ent_neg (by omega)
  have s1 : (h.board 0 hreach).ent ((((0 + 1) * b : ℕ) : ℤ) - T) ((0 + 1) * b : ℕ)
      = domEntry (b + c) F h.left (b - T) b := by
    rw [show (0 + 1) * b = b by ring, show (b : ℤ) - T = ((b - T : ℕ) : ℤ) by omega,
      board_nat (by omega), domEntry_near_end L cb H.least (Or.inl (by omega))]
  have s2 : (h.board 0 hreach).ent ((((0 + 2) * b : ℕ) : ℤ) - T) ((0 + 2) * b : ℕ)
      = domEntry (b + c) F h.left (b + b - T) (b + b) := by
    rw [show (0 + 2) * b = b + b by ring,
      show ((b + b : ℕ) : ℤ) - T = ((b + b - T : ℕ) : ℤ) by omega, board_nat (by omega)]
    refine kernel_eq_dom_of_near L cb N2 H.least bbT ?_ (by omega) fun a l pos alN long ay _ =>
      Or.inl ?_
    · rw [Nat.cast_add, self, add_zero]
      exact cz.symm
    obtain ⟨E, hE⟩ := exists_itemWord h.left pos (by rw [h.span_left]; exact alN)
    obtain ⟨d, -⟩ := wide_alignment L cb H.least hE pos (by omega)
    have := Nat.le_of_dvd pos.one_le d
    omega
  dsimp only at rec_
  rw [s0, s1, s2] at rec_
  have D : canonDiff h b c T (b - T) = domEntry (b + c) F h.left (b - T) b
      - domEntry (b + c) F h.left (b + b - T) (b + b) := by
    rw [canonDiff, ite_eq_left ⟨by omega, by omega, bT, by
        rw [← Nat.cast_add, show b - T + T = b by omega, self]
        exact cz.symm⟩, show b - T + T = b by omega, show b - T + b = b + b - T by omega,
      show b + b - T + T = b + b by omega]
  rw [D]
  exact rec_

/-- **The rows of phase `c`**: the differences at the starts `j b - T`. -/
theorem canon_rows (H : CutHeading h hreach b c A C B) (Tr : Translates h b c T)
    (T0 : 0 < T) (Tb : T < b) (c0 : 0 < c) (B0 : B 0 ≠ 0) {Λ : ℕ} (NΛ : N = Λ * b + c) :
    (B (-(T : ZMod b)) ≠ 3 * B 0 → ∀ j, 1 ≤ j → j + 1 ≤ Λ → canonDiff h b c T (j * b - T) = 0) ∧
      (B (-(T : ZMod b)) = 3 * B 0 → ∀ j, 1 ≤ j → j + 2 ≤ Λ →
        canonDiff h b c T ((j + 1) * b - T) = -canonDiff h b c T (j * b - T)) := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have L := H.facts
  have N2 := H.two
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have small : ∀ n : ℕ, 0 < n → n < b → (n : ZMod b) ≠ 0 := fun n n0 nb e =>
    n0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n b).1 e) nb)
  have cz : (c : ZMod b) ≠ 0 := small c c0 cb
  have Tz : (T : ZMod b) ≠ 0 := small T T0 Tb
  have Bc : B (c : ZMod b) = -B 0 := by
    have := L.odd 0
    rwa [sub_zero] at this
  have xz : ∀ j, 1 ≤ j → ((j * b - T : ℕ) : ZMod b) = -(T : ZMod b) := by
    intro j j1
    have := Nat.le_mul_of_pos_left b j1
    rw [Nat.cast_sub (by omega), Nat.cast_mul, self, mul_zero, zero_sub]
  -- the recurrence after its first step
  have rec_ : ∀ j, 1 ≤ j → j + 2 ≤ Λ →
      (B (-(T : ZMod b)) - B 0) * canonDiff h b c T (j * b - T)
        + 2 * B 0 * canonDiff h b c T ((j + 1) * b - T) = 0 := by
    intro j j1 jΛ
    have le : (j + 2) * b ≤ Λ * b := Nat.mul_le_mul_right b jΛ
    have e2 : (j + 2) * b = j * b + 2 * b := by ring
    have e1 : (j + 1) * b = j * b + b := by ring
    have bj := Nat.le_mul_of_pos_left b j1
    have e := xz j j1
    have step := canon_step H Tr T0 Tb (j * b - T) b (by omega)
      (by rw [e]; exact neg_ne_zero.2 Tz) (by rw [e, neg_add_cancel]; exact cz.symm) b0
      (Or.inr ⟨rfl, T0, c0⟩) (by omega) (by rw [e, self, add_zero]; exact neg_ne_zero.2 Tz)
    rw [e, neg_add_cancel, self, add_zero, show j * b - T + b = (j + 1) * b - T by omega] at step
    linear_combination step
  refine ⟨fun alt j j1 jΛ => ?_, fun alt j j1 jΛ => ?_⟩
  swap
  · have r := rec_ j j1 jΛ
    rw [alt] at r
    have : 2 * B 0 * (canonDiff h b c T (j * b - T) + canonDiff h b c T ((j + 1) * b - T))
        = 0 := by linear_combination r
    have z := (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero B0)
    linear_combination z
  -- the individual entries of the rows
  set s : ℕ → HField := fun j =>
    if j = 0 then 0 else domEntry (b + c) F h.left (j * b - T) (j * b) with hs
  have diff : ∀ j, 1 ≤ j → j + 1 ≤ Λ → s j - s (j + 1) = canonDiff h b c T (j * b - T) := by
    intro j j1 jΛ
    have le : (j + 1) * b ≤ Λ * b := Nat.mul_le_mul_right b jΛ
    have e1 : (j + 1) * b = j * b + b := by ring
    have bj := Nat.le_mul_of_pos_left b j1
    have e := xz j j1
    simp only [hs]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), canonDiff,
      ite_eq_left ⟨by omega, by omega, by rw [e]; exact neg_ne_zero.2 Tz, by
        rw [e, neg_add_cancel]; exact cz.symm⟩,
      show j * b - T + T = j * b by omega, show j * b - T + b = (j + 1) * b - T by omega,
      show (j + 1) * b - T + T = (j + 1) * b by omega]
  obtain ⟨J, hJ⟩ := H.bdA
  have bA := H.bA
  have AN := H.AN
  have J1 : 1 ≤ J := Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at hJ; omega
  have JΛ : J + 1 ≤ Λ := by
    refine Nat.lt_of_mul_lt_mul_right (a := b) ?_
    rw [mul_comm]
    omega
  have sJ : s J = 0 := by
    simp only [hs]
    rw [ite_eq_right (by omega), show J * b = A by rw [hJ, mul_comm]]
    have spF : span F = N := h.span_left
    exact domEntry_cut h.left (c := A - 1) ⟨by omega, H.cutA⟩ (by omega) (by omega) (by omega)
  have key := progression_vanishes hfield_units B0 alt (M := Λ - 1) (J := J) J1 (by omega) s
    (by simp only [hs, ite_true]) sJ (fun k kΛ => by
      rcases Nat.eq_zero_or_pos k with k0 | k0
      · subst k0
        have d1 : s 1 - s 2 = canonDiff h b c T (b - T) := by
          have := diff 1 le_rfl (by omega)
          rwa [one_mul] at this
        have s1 : s 1 = domEntry (b + c) F h.left (b - T) b := by
          simp only [hs]
          rw [ite_eq_right one_ne_zero, one_mul]
        have s0 : s 0 = 0 := by simp only [hs, ite_true]
        rw [show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 2 = 2 from rfl, d1, s0, s1]
        exact canon_initial H Tr T0 Tb c0
      have d1 := diff k k0 (by omega)
      have d2 := diff (k + 1) (by omega) (by omega)
      rw [show k + 1 + 1 = k + 2 by ring] at d2
      rw [d1, d2]
      exact rec_ k k0 (by omega))
  rw [← diff j j1 jΛ]
  exact key j (by omega)

/-! ## The descent -/

/-- **Translation at the reaches in `(T, b)` gives it at the reach `T`.** -/
theorem translates_step (H : CutHeading h hreach b c A C B) (Tr : Translates h b c T)
    (T0 : 0 < T) (Tb : T < b) : Translates h b c (T - 1) := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have : NeZero b := ⟨b0.ne'⟩
  have N2 := H.two
  have NZ : (N : ZMod b) = c := H.facts.span
  have H' := H.turned
  have Tr' := Tr.turned (h := h) NZ
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  obtain ⟨Λ, hΛ⟩ : b ∣ N - c := by
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    have cN : c ≤ N := by omega
    rw [Nat.cast_sub cN, NZ, sub_self]
  have NΛ : N = Λ * b + c := by rw [mul_comm]; omega
  have supp : ∀ {F' G' : Diagram} (g : Coequal F' G' N) x, canonDiff g b c T x ≠ 0 →
      0 < x ∧ x < N - b - T ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c := by
    intro F' G' g x nz
    unfold canonDiff at nz
    split_ifs at nz with p
    swap
    · exact absurd rfl nz
    exact ⟨p.1, by omega, p.2.2.1, p.2.2.2⟩
  have D'D : ∀ x, canonDiff h.rot b c T x = -canonDiff h b c T (N - b - T - x) := fun x =>
    canon_turn cb NZ T0 x
  -- the reflected position of a row
  have refl : ∀ j k, j + k + 1 = Λ → 1 ≤ j → N - b - T - (c + k * b) = j * b - T := by
    intro j k e j1
    have : Λ * b = j * b + k * b + b := by rw [← e]; ring
    have := Nat.le_mul_of_pos_left b j1
    omega
  have phase : ∀ k, c + k * b < N - b - T → k + 2 ≤ Λ := by
    intro k q
    have : (k + 1) * b < Λ * b := by
      have e : (k + 1) * b = k * b + b := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have turnBack : ∀ x, x < N - b - T → canonDiff h b c T x
      = -canonDiff h.rot b c T (N - b - T - x) := by
    intro x q
    rw [D'D, neg_neg, show N - b - T - (N - b - T - x) = x by omega]
  have rows := fun c0 B0 => canon_rows H Tr T0 Tb c0 B0 NΛ
  have rows' := fun c0 (B0 : -B (0 : ZMod b) ≠ 0) => canon_rows H' Tr' T0 Tb c0 B0 NΛ
  have zero : ∀ x, canonDiff h b c T x = 0 := by
    refine levels_vanish (N := N) (D' := canonDiff h.rot b c T) cb Tb H.long NZ H.least H.facts.odd
      (supp h) (supp h.rot) D'D (canon_diag H Tr T0 Tb) (canon_diag H' Tr' T0 Tb)
      (canon_step H Tr T0 Tb) (canon_step H' Tr' T0 Tb) ?_ ?_ ?_ ?_
    · intro c0 B0 alt k q
      have kΛ := phase k q
      obtain ⟨j, hj⟩ : ∃ j, j + k + 1 = Λ := ⟨Λ - k - 1, by omega⟩
      rw [turnBack _ q, refl j k hj (by omega), (rows' c0 (neg_ne_zero.2 B0)).1
        (fun e => alt (by rwa [mul_neg, neg_inj] at e)) j (by omega) (by omega), neg_zero]
    · intro c0 B0 alt k q
      have kΛ := phase k q
      obtain ⟨j, hj⟩ : ∃ j, j + k + 1 = Λ := ⟨Λ - k - 1, by omega⟩
      rw [D'D, refl j k hj (by omega), (rows c0 (neg_ne_zero.1 B0)).1
        (fun e => alt (by rw [e, mul_neg])) j (by omega) (by omega), neg_zero]
    · intro c0 B0 alt k q
      have kΛ := phase (k + 1) q
      obtain ⟨j, hj⟩ : ∃ j, j + (k + 1) + 1 = Λ := ⟨Λ - k - 2, by omega⟩
      have r := (rows' c0 (neg_ne_zero.2 B0)).2 (by rw [alt, mul_neg]) j (by omega) (by omega)
      have q0 : c + k * b < N - b - T := by
        have : (k + 1) * b = k * b + b := by ring
        omega
      rw [turnBack _ q, turnBack _ q0, refl j (k + 1) hj (by omega),
        refl (j + 1) k (by omega) (by omega), r]
      simp only [neg_neg]
    · intro c0 B0 alt k q
      have kΛ := phase (k + 1) q
      obtain ⟨j, hj⟩ : ∃ j, j + (k + 1) + 1 = Λ := ⟨Λ - k - 2, by omega⟩
      have r := (rows c0 (neg_ne_zero.1 B0)).2 (by
        rw [mul_neg, neg_inj] at alt
        exact alt) j (by omega) (by omega)
      rw [D'D, D'D, refl j (k + 1) hj (by omega), refl (j + 1) k (by omega) (by omega), r]
      simp only [neg_neg]
  intro r y Tr1 rb y1 j1 fit
  rcases lt_or_ge T r with q | q
  · exact Tr r y q rb y1 j1 fit
  obtain rfl : r = T := by omega
  have y0 : 0 < y := Nat.pos_of_ne_zero fun z => y1 (by rw [z, Nat.cast_zero])
  have := zero y
  rw [canonDiff, ite_eq_left ⟨y0, fit, y1, j1⟩, sub_eq_zero] at this
  exact this

/-- **The entries of the smallest domain translate by `b` at every reach below `b`.** -/
theorem translates_zero (H : CutHeading h hreach b c A C B) : Translates h b c 0 := by
  have cb := H.cb
  have steps : ∀ n, n < b → Translates h b c (b - 1 - n) := by
    intro n
    induction n with
    | zero => intro _ r y Tr rb; omega
    | succ n ih =>
      intro nb
      have := translates_step H (ih (by omega)) (by omega) (by omega)
      rwa [show b - 1 - n - 1 = b - 1 - (n + 1) by omega] at this
  have := steps (b - 1) (by omega)
  rwa [Nat.sub_self] at this

/-- **Translation by `b` in any domain**: below `b` with two private endpoints, and from `b` on with
one, where both entries vanish. -/
theorem reach_translate (H : CutHeading h hreach b c A C B) {k : Coequal D₀ D₀' l}
    {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}
    (S : Sub h hreach b c B k kr a) {y r : ℕ} (r0 : 0 < r) (fit : y + b + r ≤ l)
    (short : r < b → (y : ZMod b) ≠ 0 ∧ (y : ZMod b) + r ≠ c)
    (long : b ≤ r → (y : ZMod b) ≠ 0 ∨ (y : ZMod b) + r ≠ c) :
    domEntry (b + c) D₀ k.left y (y + r) = domEntry (b + c) D₀ k.left (y + b) (y + b + r) := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have NZ : (N : ZMod b) = c := H.facts.span
  have N' := S.two
  rcases lt_or_ge r b with q | q
  · obtain ⟨y1, j1⟩ := short q
    have az := (ZMod.natCast_eq_zero_iff _ _).2 S.offset
    have Fk := S.fit
    have cast : ((a + y : ℕ) : ZMod b) = y := by rw [Nat.cast_add, az, zero_add]
    have lt : a + y + b + r < N := by
      refine lt_of_le_of_ne (by omega) fun e => j1 ?_
      have : ((a + y + b + r : ℕ) : ZMod b) = c := by rw [e, NZ]
      rwa [Nat.cast_add, Nat.cast_add, cast, self, add_zero] at this
    rw [S.entries _ _ (by omega) (by omega), S.entries _ _ (by omega) fit,
      show a + (y + r) = a + y + r by omega, show a + (y + b) = a + y + b by omega,
      show a + (y + b + r) = a + y + b + r by omega]
    exact translates_zero H r (a + y) r0 q (by rwa [cast]) (by rwa [cast]) lt
  have zero : ∀ p : ℕ, p + r ≤ l → (p : ZMod b) = y →
      domEntry (b + c) D₀ k.left p (p + r) = 0 := by
    intro p pl pe
    refine canon_large_zero (h := k) (hreach := kr) S.facts cb N' H.least (by omega) pl ?_
    rcases long q with z | z
    · exact Or.inl (by rwa [pe])
    · exact Or.inr (by rwa [Nat.cast_add, pe])
  rw [zero y (by omega) rfl, zero (y + b) fit (by rw [Nat.cast_add, self, add_zero])]

end SkewExistenceAyb.CutDomains
