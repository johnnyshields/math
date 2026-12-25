/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Higher
import SkewExistenceAyb.FullDiagonal.Smallest

/-!
# The moving products from the larger reaches and the root cuts

The step of the descent on reach of `lem:two-cuts` which supplies the moving products of
`eq:padded-arms`.  Write `κ` for the entry of the smallest domain.  From the translation of `κ` by
`b` at the reaches in `(T, b)` and the two cuts of the word:

* `dom_translate`: `κ` at such a reach depends only on the class of the start.
* `dom_zero_opening`, `dom_zero_closing`: it vanishes on an interval containing a grid point or a
  closing-phase point.
* `first_moving`, `second_moving`: the two moving products of two placed domains agree, off the
  grade `b - c` at `h = c`.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b c A C r x y h₀ T u x₁ x₂ : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- **The entries of the smallest domain translate by `b` at the reaches in `(T, b)`**, private
endpoints. -/
def Translates (h : Coequal F G N) (b c T : ℕ) : Prop :=
  ∀ r y : ℕ, T < r → r < b → (y : ZMod b) ≠ 0 → (y : ZMod b) + r ≠ c → y + b + r < N →
    domEntry (b + c) F h.left y (y + r) = domEntry (b + c) F h.left (y + b) (y + b + r)

theorem dom_translate (H : Translates h b c T) (Tr : T < r) (rb : r < b) {y y' : ℕ}
    (e : (y : ZMod b) = y') (y1 : (y : ZMod b) ≠ 0) (j1 : (y : ZMod b) + r ≠ c)
    (fit : y + r < N) (fit' : y' + r < N) :
    domEntry (b + c) F h.left y (y + r) = domEntry (b + c) F h.left y' (y' + r) := by
  have b0 : 0 < b := by omega
  have steps : ∀ k z : ℕ, (z : ZMod b) ≠ 0 → (z : ZMod b) + r ≠ c → z + k * b + r < N →
      domEntry (b + c) F h.left z (z + r)
        = domEntry (b + c) F h.left (z + k * b) (z + k * b + r) := by
    intro k
    induction k with
    | zero => intro z _ _ _; simp
    | succ k ih =>
      intro z z1 z2 zf
      have ek : (k + 1) * b = k * b + b := by rw [Nat.add_mul, one_mul]
      have cast : ((z + k * b : ℕ) : ZMod b) = z := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      rw [ih z z1 z2 (by omega),
        H r (z + k * b) Tr rb (by rwa [cast]) (by rwa [cast]) (by omega),
        show z + (k + 1) * b = z + k * b + b by omega]
  have key : ∀ z z' : ℕ, z ≤ z' → (z : ZMod b) = z' → (z : ZMod b) ≠ 0 →
      (z : ZMod b) + r ≠ c → z' + r < N →
      domEntry (b + c) F h.left z (z + r) = domEntry (b + c) F h.left z' (z' + r) := by
    intro z z' le e z1 z2 zf
    obtain ⟨k, hk⟩ : b ∣ z' - z := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [Nat.cast_sub le, e, sub_self]
    have ez : z' = z + k * b := by rw [mul_comm]; omega
    rw [ez]
    exact steps k z z1 z2 (by omega)
  rcases le_total y y' with le | le
  · exact key y y' le e y1 j1 fit'
  · exact (key y' y le e.symm (e ▸ y1) (e ▸ j1) fit).symm

/-- An interval containing a grid point translates onto the cut before `A`. -/
theorem dom_zero_opening (H : Translates h b c T) (Tr : T < r) (rb : r < b)
    (y1 : (y : ZMod b) ≠ 0) (j1 : (y : ZMod b) + r ≠ c) (fit : y + r < N)
    (bA : b ≤ A) (AN : A ≤ N - b) (bdA : b ∣ A) (cutA : heightB F (A - 1) = 1)
    {z : ℕ} (yz : y < z) (zr : z ≤ y + r) (bz : b ∣ z) :
    domEntry (b + c) F h.left y (y + r) = 0 := by
  have spF : span F = N := h.span_left
  have zA : (A : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bdA
  have zz : (z : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bz
  have e : (y : ZMod b) = ((A - (z - y) : ℕ) : ZMod b) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub yz.le, zA, zz]
    ring
  rw [dom_translate H Tr rb e y1 j1 fit (by omega)]
  exact domEntry_cut h.left (c := A - 1) ⟨by omega, cutA⟩ (by omega) (by omega) (by omega)

/-- An interval containing a closing-phase point translates onto the cut after `C`. -/
theorem dom_zero_closing (L : LowerFacts (h.board 0 hreach) b c B) (H : Translates h b c T)
    (Tr : T < r) (rb : r < b) (y1 : (y : ZMod b) ≠ 0) (j1 : (y : ZMod b) + r ≠ c)
    (fit : y + r < N) (bC : b ≤ C) (CN : C ≤ N - b) (bdC : b ∣ N - C)
    (cutC : heightB F C = 1) {z : ℕ} (yz : y ≤ z) (zr : z < y + r) (zc : (z : ZMod b) = c) :
    domEntry (b + c) F h.left y (y + r) = 0 := by
  have spF : span F = N := h.span_left
  have Cc : (C : ZMod b) = c := by
    have : ((N - C : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bdC
    rw [Nat.cast_sub (by omega), show (N : ZMod b) = c from (show (N : ZMod b) = c from L.span),
      sub_eq_zero] at this
    exact this.symm
  have e : (y : ZMod b) = ((C - (z - y) : ℕ) : ZMod b) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub yz, Cc, zc]
    ring
  rw [dom_translate H Tr rb e y1 j1 fit (by omega)]
  exact domEntry_cut h.left (c := C) ⟨by omega, cutC⟩ (by omega) (by omega) (by omega)

/-- The two moving entries of a domain in which no wide item strictly contains the placement are
entries of its smallest domain. -/
theorem moving_entries (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (hb : h₀ ≤ b)
    (outer : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      ¬(a < x ∧ x + h₀ + T < a + l)) :
    (∀ y, y ≤ x → y < x + T → (y : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ c →
      SkewExistenceAyb.ent (cM h.left h.span_left) y (N - (x + T))
        = domEntry (b + c) F h.left y (x + T)) ∧
    ∀ j, x + h₀ < j → x + h₀ + T ≤ j → (x : ZMod b) + h₀ ≠ 0 → (j : ZMod b) ≠ c →
      SkewExistenceAyb.ent (cM h.left h.span_left) (x + h₀) (N - j)
        = domEntry (b + c) F h.left (x + h₀) j := by
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have aligned : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      (a : ZMod b) = 0 ∧ (l : ZMod b) = c := by
    intro a l pos alN long
    obtain ⟨E, hE⟩ := exists_itemWord h.left pos (by rw [h.span_left]; exact alN)
    obtain ⟨d, e⟩ := wide_alignment L cb least hE pos (by omega)
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).2 d, e⟩
  constructor
  · intro y yx yj y1 j1
    have j1' : ((x + T : ℕ) : ZMod b) ≠ c := by rwa [Nat.cast_add]
    refine kernel_eq_dom_of_near L cb N2 least y1 j1' yj fun a l pos alN long ay ja => ?_
    obtain ⟨az, lc⟩ := aligned a l pos alN long
    have out : a + l ≤ x + h₀ + T := by
      by_contra n
      exact outer a l pos alN long ⟨by omega, by omega⟩
    refine Or.inr (lt_of_le_of_ne (by omega) fun q => j1' ?_)
    have : ((a + l : ℕ) : ZMod b) = ((x + T + b : ℕ) : ZMod b) := by rw [q]
    rwa [Nat.cast_add, Nat.cast_add (x + T), az, lc, self, zero_add, add_zero, eq_comm] at this
  · intro j xj xTj x1 j1
    have x1' : ((x + h₀ : ℕ) : ZMod b) ≠ 0 := by rwa [Nat.cast_add]
    refine kernel_eq_dom_of_near L cb N2 least x1' j1 xj fun a l pos alN long ay ja => ?_
    obtain ⟨az, -⟩ := aligned a l pos alN long
    have xa : x ≤ a := by
      by_contra n
      exact outer a l pos alN long ⟨by omega, by omega⟩
    refine Or.inl (lt_of_le_of_ne (by omega) fun q => x1' ?_)
    have : ((x + h₀ : ℕ) : ZMod b) = ((a + b : ℕ) : ZMod b) := by rw [q]
    rwa [Nat.cast_add a, az, self, add_zero] at this

/-- A domain `Bd` of span `l` placed at the offset `a`, seen at the grades below `b`. -/
structure Placed (h : Coequal F G N)
    (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0) (b c : ℕ)
    (B : ZMod b → HField) (Bd : Board HField) (a : ℕ) : Prop where
  facts : LowerFacts Bd b c B
  offset : b ∣ a
  fit : a + Bd.l ≤ N
  arms : ∀ v i i', v < b → Valid Bd.l b c v i → Valid N b c v i' → (i : ZMod b) = i' →
    Bd.arm v i = (h.board 0 hreach).arm v i'

/-- The differentiated values of two placed domains agree. -/
theorem placed_arm {B₁ B₂ : Board HField} {a₁ a₂ v x y : ℕ} (P : Placed h hreach b c B B₁ a₁)
    (Q : Placed h hreach b c B B₂ a₂) (vb : v < b) (V : Valid B₁.l b c v x)
    (W : Valid B₂.l b c v y) (e : (x : ZMod b) = y) : B₁.arm v x = B₂.arm v y := by
  have az : (a₂ : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Q.offset
  have cast : ((a₂ + y : ℕ) : ZMod b) = y := by rw [Nat.cast_add, az, zero_add]
  have nd : ¬b ∣ a₂ + y ↔ ¬b ∣ y := by rw [Nat.dvd_add_right Q.offset]
  have fit := Q.fit
  have le := W.le
  have yl := W.fit
  have U : Valid N b c v (a₂ + y) :=
    { le := by omega
      fit := by omega
      diag := fun v0 => by
        obtain ⟨d1, d2, d3⟩ := W.diag v0
        exact ⟨by omega, by omega, fun c0 => nd.2 (d3 c0)⟩
      joint := fun c0 vc => nd.2 (W.joint c0 vc) }
  rw [P.arms v x (a₂ + y) vb V U (by rw [cast, e]), Q.arms v y (a₂ + y) vb W U cast.symm]

/-- **The first moving products of two placed domains agree.** -/
theorem first_moving {Bd Bd' : Board HField} {a' : ℕ}
    (P : Placed h hreach b c B Bd a) (Q : Placed h hreach b c B Bd' a') (H : Translates h b c T)
    (bA : b ≤ A) (AN : A ≤ N - b) (bdA : b ∣ A) (cutA : heightB F (A - 1) = 1)
    (e : (x₁ : ZMod b) = x₂) (x1 : (x₁ : ZMod b) ≠ 0) (x2 : (x₁ : ZMod b) + T ≠ c)
    (land : (x₁ : ZMod b) + h₀ ≠ 0) (fit₁ : x₁ + h₀ + T < Bd.l)
    (fit₂ : x₂ + h₀ + T < Bd'.l) (u0 : 0 < u) (uT : u + T < b)
    (canon₁ : u ≤ x₁ → ((x₁ - u : ℕ) : ZMod b) ≠ 0 →
      Bd.ent (x₁ - u : ℕ) (x₁ + T : ℕ)
        = domEntry (b + c) F h.left (a + (x₁ - u)) (a + (x₁ + T)))
    (canon₂ : u ≤ x₂ → ((x₂ - u : ℕ) : ZMod b) ≠ 0 →
      Bd'.ent (x₂ - u : ℕ) (x₂ + T : ℕ)
        = domEntry (b + c) F h.left (a' + (x₂ - u)) (a' + (x₂ + T)))
    (generic : ¬(0 < c ∧ u = b - c ∧ (h₀ : ZMod b) = c)) :
    (Bd.arm u (x₁ + h₀) + Bd.arm u (Bd.l - h₀)) * Bd.ent ((x₁ : ℤ) - u) (x₁ + T : ℕ)
      = (Bd'.arm u (x₂ + h₀) + Bd'.arm u (Bd'.l - h₀))
        * Bd'.ent ((x₂ : ℤ) - u) (x₂ + T : ℕ) := by
  have b0 : 0 < b := by omega
  have ub : u < b := by omega
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 P.offset
  have lc : (Bd.l : ZMod b) = c := P.facts.span
  have lc' : (Bd'.l : ZMod b) = c := Q.facts.span
  have az' : (a' : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Q.offset
  have fitQ := Q.fit
  have nd : ∀ p : ℕ, (p : ZMod b) ≠ 0 → ¬b ∣ p := fun p ne d =>
    ne ((ZMod.natCast_eq_zero_iff p b).2 d)
  have same : x₁ % b = x₂ % b := (ZMod.natCast_eq_natCast_iff _ _ _).1 e
  have s0 : 0 < x₁ % b := Nat.pos_of_ne_zero fun z =>
    x1 ((ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero z))
  have d1 := Nat.mod_add_div x₁ b
  have d2 := Nat.mod_add_div x₂ b
  have le1 := Nat.mod_le x₁ b
  have le2 := Nat.mod_le x₂ b
  have cast1 : ((x₁ % b : ℕ) : ZMod b) = x₁ := ZMod.natCast_mod _ _
  rcases lt_trichotomy (x₁ % b) u with s | s | s
  · -- the moving interval contains a grid point
    have zero : ∀ (Bd' : Board HField) (o x : ℕ), b ∣ o → o + x + T < N → x % b = x₁ % b →
        (x : ZMod b) = x₁ →
        (u ≤ x → ((x - u : ℕ) : ZMod b) ≠ 0 →
          Bd'.ent (x - u : ℕ) (x + T : ℕ)
            = domEntry (b + c) F h.left (o + (x - u)) (o + (x + T))) →
        Bd'.ent ((x : ℤ) - u) (x + T : ℕ) = 0 := by
      intro Bd' o x bo fit ex ex' canon
      rcases lt_or_ge x u with q | q
      · exact ent_neg (by omega)
      have dm := Nat.mod_add_div x b
      have oz : (o : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bo
      have start : ((x - u : ℕ) : ZMod b) ≠ 0 := by
        intro z
        have := (ZMod.natCast_eq_zero_iff _ _).1 z
        rw [Nat.cast_sub q, sub_eq_zero] at z
        have m := (ZMod.natCast_eq_natCast_iff _ _ _).1 z
        unfold Nat.ModEq at m
        rw [Nat.mod_eq_of_lt ub] at m
        omega
      rw [show (x : ℤ) - u = ((x - u : ℕ) : ℤ) by omega, canon q start,
        show o + (x + T) = o + (x - u) + (T + u) by omega]
      have cast : ((o + (x - u) : ℕ) : ZMod b) = ((x - u : ℕ) : ZMod b) := by
        rw [Nat.cast_add, oz, zero_add]
      refine dom_zero_opening H (by omega) (by omega) (by rwa [cast]) ?_ (by omega) bA AN bdA
        cutA (z := o + b * (x / b)) (by omega) (by omega)
        (Nat.dvd_add bo (Nat.dvd_mul_right _ _))
      rw [cast, Nat.cast_sub q, Nat.cast_add, ex',
        show (x₁ : ZMod b) - u + (T + u) = x₁ + T by ring]
      exact x2
    have z1 := zero Bd a x₁ P.offset (by have := P.fit; omega) rfl rfl canon₁
    have z2 := zero Bd' a' x₂ Q.offset (by omega) same.symm e.symm canon₂
    rw [z1, z2, mul_zero, mul_zero]
  · -- a mixed moving interval: the multiplier vanishes
    have mixed : ∀ (Bd' : Board HField), LowerFacts Bd' b c B → ∀ x, x % b = u →
        (x : ZMod b) = x₁ → x + h₀ ≤ Bd'.l →
        Bd'.arm u (x + h₀) + Bd'.arm u (Bd'.l - h₀) = 0 := by
      intro Bd' L' x ex ex' fit
      have := Nat.mod_le x b
      refine mixed_zero L' u0 ub (by omega) fit ?_ (by rw [Nat.cast_add, ex']; exact land)
      rw [Nat.cast_add, ← ex, ZMod.natCast_mod]
    rw [mixed Bd P.facts x₁ s rfl (by omega),
      mixed Bd' Q.facts x₂ (by omega) e.symm (by omega), zero_mul, zero_mul]
  · -- both endpoints private and no grid point between them
    have q1 : u ≤ x₁ := by omega
    have q2 : u ≤ x₂ := by omega
    have start : ∀ x, x % b = x₁ % b → (x : ZMod b) = x₁ → u ≤ x →
        ((x - u : ℕ) : ZMod b) ≠ 0 := by
      intro x ex ex' q z
      rw [Nat.cast_sub q, sub_eq_zero] at z
      have m := (ZMod.natCast_eq_natCast_iff _ _ _).1 z
      unfold Nat.ModEq at m
      rw [Nat.mod_eq_of_lt ub] at m
      omega
    have s1 := start x₁ rfl rfl q1
    have s2 := start x₂ same.symm e.symm q2
    have entry : Bd.ent ((x₁ : ℤ) - u) (x₁ + T : ℕ)
        = Bd'.ent ((x₂ : ℤ) - u) (x₂ + T : ℕ) := by
      rw [show (x₁ : ℤ) - u = ((x₁ - u : ℕ) : ℤ) by omega,
        show (x₂ : ℤ) - u = ((x₂ - u : ℕ) : ℤ) by omega, canon₁ q1 s1, canon₂ q2 s2,
        show a + (x₁ + T) = a + (x₁ - u) + (T + u) by omega,
        show a' + (x₂ + T) = a' + (x₂ - u) + (T + u) by omega]
      have cast : ((a + (x₁ - u) : ℕ) : ZMod b) = ((x₁ - u : ℕ) : ZMod b) := by
        rw [Nat.cast_add, az, zero_add]
      have := P.fit
      refine dom_translate H (by omega) (by omega) ?_ (by rwa [cast]) ?_ (by omega) (by omega)
      · rw [cast, Nat.cast_add a', az', zero_add, Nat.cast_sub q1, Nat.cast_sub q2, e]
      · rw [cast, Nat.cast_sub q1, Nat.cast_add,
          show (x₁ : ZMod b) - u + (T + u) = x₁ + T by ring]
        exact x2
    have m1 : Bd.arm u (x₁ + h₀) = Bd'.arm u (x₂ + h₀) :=
      placed_arm P Q ub
        { le := by omega
          fit := by omega
          diag := fun z => by omega
          joint := fun _ _ => nd _ (by rwa [Nat.cast_add]) }
        { le := by omega
          fit := by omega
          diag := fun z => by omega
          joint := fun _ _ => nd _ (by rw [Nat.cast_add, ← e]; exact land) }
        (by rw [Nat.cast_add, Nat.cast_add, e])
    have m2 : Bd.arm u (Bd.l - h₀) = Bd'.arm u (Bd'.l - h₀) := by
      by_cases ex : 0 < c ∧ u = b - c ∧ (h₀ : ZMod b) = c
      · exact absurd ex generic
      have cls : ∀ n : ℕ, (n : ZMod b) = c → h₀ ≤ n → 0 < c → u = b - c → ¬b ∣ n - h₀ := by
        intro n nc le c0 uc d
        refine ex ⟨c0, uc, ?_⟩
        have := (ZMod.natCast_eq_zero_iff _ _).2 d
        rw [Nat.cast_sub le, nc, sub_eq_zero] at this
        exact this.symm
      refine placed_arm P Q ub
        { le := by omega
          fit := by omega
          diag := fun z => by omega
          joint := cls _ lc (by omega) }
        { le := by omega
          fit := by omega
          diag := fun z => by omega
          joint := cls _ lc' (by omega) } ?_
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), lc, lc']
    rw [m1, m2, entry]

/-- **The second moving products of two placed domains agree.** -/
theorem second_moving {Bd Bd' : Board HField} {a' : ℕ} (L : LowerFacts (h.board 0 hreach) b c B)
    (P : Placed h hreach b c B Bd a) (Q : Placed h hreach b c B Bd' a') (H : Translates h b c T)
    (bC : b ≤ C) (CN : C ≤ N - b) (bdC : b ∣ N - C) (cutC : heightB F C = 1)
    (e : (x₁ : ZMod b) = x₂) (x2 : (x₁ : ZMod b) + T ≠ c)
    (land : (x₁ : ZMod b) + h₀ ≠ 0) (fit₁ : x₁ + h₀ + T < Bd.l)
    (fit₂ : x₂ + h₀ + T < Bd'.l) (u0 : 0 < u) (uT : u + T < b)
    (canon₁ : x₁ + T + h₀ + u ≤ Bd.l → ((x₁ + T + h₀ + u : ℕ) : ZMod b) ≠ c →
      Bd.ent (x₁ + h₀ : ℕ) (x₁ + T + h₀ + u : ℕ)
        = domEntry (b + c) F h.left (a + (x₁ + h₀)) (a + (x₁ + T + h₀ + u)))
    (canon₂ : x₂ + T + h₀ + u ≤ Bd'.l → ((x₂ + T + h₀ + u : ℕ) : ZMod b) ≠ c →
      Bd'.ent (x₂ + h₀ : ℕ) (x₂ + T + h₀ + u : ℕ)
        = domEntry (b + c) F h.left (a' + (x₂ + h₀)) (a' + (x₂ + T + h₀ + u)))
    (generic : ¬(0 < c ∧ u = b - c ∧ (h₀ : ZMod b) = c)) :
    (Bd.arm u (Bd.l - (x₁ + T)) + Bd.arm u (Bd.l - h₀))
        * Bd.ent (x₁ + h₀ : ℕ) (x₁ + T + h₀ + u : ℕ)
      = (Bd'.arm u (Bd'.l - (x₂ + T)) + Bd'.arm u (Bd'.l - h₀))
        * Bd'.ent (x₂ + h₀ : ℕ) (x₂ + T + h₀ + u : ℕ) := by
  have b0 : 0 < b := by omega
  have ub : u < b := by omega
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 P.offset
  have lc : (Bd.l : ZMod b) = c := P.facts.span
  have lc' : (Bd'.l : ZMod b) = c := Q.facts.span
  have az' : (a' : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Q.offset
  have fitQ := Q.fit
  have nd : ∀ p : ℕ, (p : ZMod b) ≠ 0 → ¬b ∣ p := fun p ne d =>
    ne ((ZMod.natCast_eq_zero_iff p b).2 d)
  have closeClass : ∀ n q : ℕ, (n : ZMod b) = c → q ≤ n → (q : ZMod b) ≠ c →
      ((n - q : ℕ) : ZMod b) ≠ 0 := by
    intro n q nc qn qc z
    rw [Nat.cast_sub qn, nc, sub_eq_zero] at z
    exact qc z.symm
  have J1 : ((x₁ + T : ℕ) : ZMod b) ≠ c := by rwa [Nat.cast_add]
  have J2 : ((x₂ + T : ℕ) : ZMod b) ≠ c := by rwa [Nat.cast_add, ← e]
  have endc : ((x₂ + T + h₀ + u : ℕ) : ZMod b) = ((x₁ + T + h₀ + u : ℕ) : ZMod b) := by
    simp only [Nat.cast_add, e]
  by_cases mix : ((x₁ + T + h₀ + u : ℕ) : ZMod b) = c
  · -- a mixed moving interval: the multiplier vanishes, or the entry is clipped
    have zero : ∀ (Bd' : Board HField), LowerFacts Bd' b c B → ∀ x,
        ((x + T + h₀ + u : ℕ) : ZMod b) = c → ((x + T : ℕ) : ZMod b) ≠ c → x + T ≤ Bd'.l →
        (Bd'.arm u (Bd'.l - (x + T)) + Bd'.arm u (Bd'.l - h₀))
          * Bd'.ent (x + h₀ : ℕ) (x + T + h₀ + u : ℕ) = 0 := by
      intro Bd' L' x m J fit
      rcases lt_or_ge Bd'.l (x + T + h₀ + u) with q | q
      · rw [ent_past (by exact_mod_cast q), mul_zero]
      have lc' : (Bd'.l : ZMod b) = c := L'.span
      rw [mixed_zero L' u0 ub (y := Bd'.l - (x + T)) (h := h₀) (by omega) (by omega) ?_
        (closeClass _ _ lc' fit J), zero_mul]
      rw [Nat.cast_sub fit, lc', ← m]
      push_cast
      ring
    rw [zero Bd P.facts x₁ mix J1 (by omega),
      zero Bd' Q.facts x₂ (endc.trans mix) J2 (by omega)]
  by_cases pt : ∃ d, d < T + u ∧ ((x₁ + h₀ + d : ℕ) : ZMod b) = c
  · -- a closing-phase point inside: both entries vanish
    obtain ⟨d, dr, dc⟩ := pt
    have zero : ∀ (Bd' : Board HField) (o x : ℕ), b ∣ o → o + Bd'.l ≤ N → x + T < Bd'.l →
        (x : ZMod b) = x₁ → x + h₀ < Bd'.l →
        (x + T + h₀ + u ≤ Bd'.l → ((x + T + h₀ + u : ℕ) : ZMod b) ≠ c →
          Bd'.ent (x + h₀ : ℕ) (x + T + h₀ + u : ℕ)
            = domEntry (b + c) F h.left (o + (x + h₀)) (o + (x + T + h₀ + u))) →
        o + Bd'.l ≤ N → Bd'.ent (x + h₀ : ℕ) (x + T + h₀ + u : ℕ) = 0 := by
      intro Bd' o x bo ofit _ ex _ canon _
      rcases lt_or_ge Bd'.l (x + T + h₀ + u) with q | q
      · exact ent_past (by exact_mod_cast q)
      have oz : (o : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bo
      have m : ((x + T + h₀ + u : ℕ) : ZMod b) ≠ c := by
        have : ((x + T + h₀ + u : ℕ) : ZMod b) = ((x₁ + T + h₀ + u : ℕ) : ZMod b) := by
          simp only [Nat.cast_add, ex]
        rwa [this]
      rw [canon q m, show o + (x + T + h₀ + u) = o + (x + h₀) + (T + u) by omega]
      have cast : ((o + (x + h₀) : ℕ) : ZMod b) = (x₁ : ZMod b) + h₀ := by
        rw [Nat.cast_add, oz, zero_add, Nat.cast_add, ex]
      have fitr : o + (x + h₀) + (T + u) < N := by
        refine lt_of_le_of_ne (by omega) fun q' => m ?_
        have : ((o + (x + h₀) + (T + u) : ℕ) : ZMod b) = c := by rw [q', (show (N : ZMod b) = c
          from L.span)]
        rw [show o + (x + h₀) + (T + u) = o + (x + T + h₀ + u) by omega, Nat.cast_add, oz,
          zero_add] at this
        exact this
      refine dom_zero_closing L H (by omega) (by omega) (by rwa [cast]) ?_ fitr bC CN bdC cutC
        (z := o + (x + h₀) + d) (by omega) (by omega) ?_
      · rw [cast]
        intro q'
        refine m ?_
        rw [← q']
        simp only [Nat.cast_add, ex]
        ring
      · rw [Nat.cast_add, cast, ← dc]
        simp only [Nat.cast_add]
    have z1 := zero Bd a x₁ P.offset P.fit (by omega) rfl (by omega) canon₁ P.fit
    have z2 := zero Bd' a' x₂ Q.offset Q.fit (by omega) e.symm (by omega) canon₂ Q.fit
    rw [z1, z2, mul_zero, mul_zero]
  -- no closing-phase point: both entries fit and translate
  have inside : ∀ n x : ℕ, (n : ZMod b) = c → (x : ZMod b) = x₁ → x + h₀ ≤ n →
      x + T + h₀ + u ≤ n := by
    intro n x nc ex le
    by_contra q
    refine pt ⟨n - (x + h₀), by omega, ?_⟩
    have : ((x + h₀ + (n - (x + h₀)) : ℕ) : ZMod b) = c := by
      rw [show x + h₀ + (n - (x + h₀)) = n by omega, nc]
    rw [← this]
    simp only [Nat.cast_add, ex]
  have q1 := inside Bd.l x₁ lc rfl (by omega)
  have q2 := inside Bd'.l x₂ lc' e.symm (by omega)
  have mix2 : ((x₂ + T + h₀ + u : ℕ) : ZMod b) ≠ c := by rwa [endc]
  have entry : Bd.ent (x₁ + h₀ : ℕ) (x₁ + T + h₀ + u : ℕ)
      = Bd'.ent (x₂ + h₀ : ℕ) (x₂ + T + h₀ + u : ℕ) := by
    rw [canon₁ q1 mix, canon₂ q2 mix2,
      show a + (x₁ + T + h₀ + u) = a + (x₁ + h₀) + (T + u) by omega,
      show a' + (x₂ + T + h₀ + u) = a' + (x₂ + h₀) + (T + u) by omega]
    have cast : ((a + (x₁ + h₀) : ℕ) : ZMod b) = (x₁ : ZMod b) + h₀ := by
      rw [Nat.cast_add, az, zero_add, Nat.cast_add]
    have cast' : ((a' + (x₂ + h₀) : ℕ) : ZMod b) = (x₂ : ZMod b) + h₀ := by
      rw [Nat.cast_add, az', zero_add, Nat.cast_add]
    have fit1 : a + (x₁ + h₀) + (T + u) < N := by
      have := P.fit
      refine lt_of_le_of_ne (by omega) fun q' => mix ?_
      have : ((a + (x₁ + h₀) + (T + u) : ℕ) : ZMod b) = c := by rw [q', (show (N : ZMod b) = c
        from L.span)]
      rw [show a + (x₁ + h₀) + (T + u) = a + (x₁ + T + h₀ + u) by omega, Nat.cast_add, az,
        zero_add] at this
      exact this
    have fit2 : a' + (x₂ + h₀) + (T + u) < N := by
      refine lt_of_le_of_ne (by omega) fun q' => mix2 ?_
      have : ((a' + (x₂ + h₀) + (T + u) : ℕ) : ZMod b) = c := by rw [q', (show (N : ZMod b) = c
        from L.span)]
      rw [show a' + (x₂ + h₀) + (T + u) = a' + (x₂ + T + h₀ + u) by omega, Nat.cast_add, az',
        zero_add] at this
      exact this
    refine dom_translate H (by omega) (by omega) ?_ (by rwa [cast]) ?_ fit1 fit2
    · rw [cast, cast', e]
    · rw [cast]
      intro q'
      refine mix ?_
      rw [← q']
      push_cast
      ring
  have m1 : Bd.arm u (Bd.l - (x₁ + T)) = Bd'.arm u (Bd'.l - (x₂ + T)) :=
    placed_arm P Q ub
      { le := by omega
        fit := by omega
        diag := fun z => by omega
        joint := fun _ _ => nd _ (closeClass _ _ lc (by omega) J1) }
      { le := by omega
        fit := by omega
        diag := fun z => by omega
        joint := fun _ _ => nd _ (closeClass _ _ lc' (by omega) J2) }
      (by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), lc, lc', Nat.cast_add,
          Nat.cast_add, e])
  have m2 : Bd.arm u (Bd.l - h₀) = Bd'.arm u (Bd'.l - h₀) := by
    by_cases ex : 0 < c ∧ u = b - c ∧ (h₀ : ZMod b) = c
    · exact absurd ex generic
    have cls : ∀ n : ℕ, (n : ZMod b) = c → h₀ ≤ n → 0 < c → u = b - c → ¬b ∣ n - h₀ := by
      intro n nc le c0 uc d
      refine ex ⟨c0, uc, ?_⟩
      have := (ZMod.natCast_eq_zero_iff _ _).2 d
      rw [Nat.cast_sub le, nc, sub_eq_zero] at this
      exact this.symm
    refine placed_arm P Q ub
      { le := by omega
        fit := by omega
        diag := fun z => by omega
        joint := cls _ lc (by omega) }
      { le := by omega
        fit := by omega
        diag := fun z => by omega
        joint := cls _ lc' (by omega) } ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), lc, lc']
  rw [m1, m2, entry]

end SkewExistenceAyb.CutDomains
