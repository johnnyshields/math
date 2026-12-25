/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CycleDescent
import SkewExistenceAyb.Placements.TwoOffsetsStatement

/-!
# The descending comparison at the two end pieces (`subsec:cap-read`)

The measurements of `subsec:cap-read` at a positive center `η = c - a > 0` are lists in the sense
of the descending comparison, and the restricted growth of `lem:two-caps` is a restricted growth
there.  Hence, granted `eq:shifted-upper` for both headings on the cycle of starts, every
difference of reach above `c` is compared at every step reached.
-/

namespace SkewExistenceAyb.Induction.CapRead

open SkewExistenceAyb SkewGluing SkewRestorationClock SkewRestorationClock.Words
  SkewExistenceAyb.Columns SkewExistenceAyb.Offsets SkewExistenceAyb.Placements

variable {a b c d D M : ℕ} {f : ℕ → ZMod b → HField}

/-- The list measurements at a positive center: `a < c < d ∣ b`, the profiles `f v` with centers
`a + v`, the leading profile of least period `d`, blank on `(a, c]`. -/
structure CapProfiles (a b c d : ℕ) (f : ℕ → ZMod b → HField) : Prop where
  pos : 0 < a
  lt : a < c
  step : c < d
  dvd : d ∣ b
  b_pos : 0 < b
  reflect : ∀ v < b, ∀ z : ZMod b, f v (a + v - z) = -f v z
  period : Function.Periodic (f 0) (d : ZMod b)
  least : ∀ p : ZMod b, Function.Periodic (f 0) p → d ∣ p.val
  blank : f 0 c = 0

/-- The profiles of `lem:two-caps` at `a < c`. -/
theorem capProfiles_of_lists {F G : Diagram} {N t : ℕ} {h : Coequal F G N}
    (L : CapLists h t b c d a f) (ac : a < c) (b0 : 0 < b) : CapProfiles a b c d f :=
  ⟨L.pos, ac, L.lt, L.dvd, b0, L.reflect, L.lead_period, L.lead_least, by
    exact_mod_cast L.lead_blank c (Or.inr ⟨by omega, le_rfl⟩)⟩

/-- The leading profile on `ℤ / d`. -/
def lead (d : ℕ) (f : ℕ → ZMod b → HField) (x : ZMod d) : HField := f 0 (x.val : ZMod b)

theorem CapProfiles.leading (P : CapProfiles a b c d f) (r : ZMod b) :
    f 0 r = lead d f (ZMod.castHom P.dvd (ZMod d) r) := by
  have : NeZero b := ⟨P.b_pos.ne'⟩
  have d0 : 0 < d := by have := P.step; omega
  have : NeZero d := ⟨d0.ne'⟩
  have v : (ZMod.castHom P.dvd (ZMod d) r).val = r.val % d := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have e : r = ((r.val % d : ℕ) : ZMod b) + ((r.val / d : ℕ) : ZMod b) * (d : ZMod b) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, mul_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]
  unfold lead
  rw [v]
  conv_lhs => rw [e]
  exact P.period.nat_mul _ _

/-- **The measurements are lists of the descending comparison**, with reach `η = c - a`. -/
theorem CapProfiles.lists (P : CapProfiles a b c d f) :
    Columns.Lists P.dvd (lead d f) f c (c - a) := by
  have : NeZero b := ⟨P.b_pos.ne'⟩
  have d0 : 0 < d := by have := P.step; omega
  have : NeZero d := ⟨d0.ne'⟩
  have ac := P.lt
  have cd := P.step
  have a0 := P.pos
  have db := Nat.le_of_dvd P.b_pos P.dvd
  have lift : ∀ x : ZMod d, ZMod.castHom P.dvd (ZMod d) (x.val : ZMod b) = x := fun x => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have eca : ((c : ZMod d) - ((c - a : ℕ) : ZMod d)) = a := by
    rw [Nat.cast_sub ac.le]
    ring
  refine ⟨by omega, cd, by omega, by omega, P.leading, fun i => ?_, ?_, fun p hp => ?_⟩
  · rw [eca]
    have h := P.reflect 0 P.b_pos (i.val : ZMod b)
    rw [Nat.cast_zero, add_zero, P.leading, P.leading (i.val : ZMod b), map_sub, map_natCast,
      lift] at h
    exact h
  · have h := P.leading (c : ZMod b)
    rw [map_natCast, P.blank] at h
    exact h.symm
  · have per : Function.Periodic (f 0) (p.val : ZMod b) := fun r => by
      rw [P.leading, P.leading r, map_add, lift, add_comm]
      exact hp _
    have h := P.least _ per
    have pd := ZMod.val_lt p
    rw [ZMod.val_natCast_of_lt (by omega)] at h
    exact (ZMod.val_eq_zero p).1 (Nat.eq_zero_of_dvd_of_lt h pd)

/-- **The restricted growth of `lem:two-caps` is a restricted growth of the comparison**: the
omitted `D`-grid outputs sit at `v = D - a`. -/
theorem CapProfiles.growth (P : CapProfiles a b c d f) (G : CapGrowth f a d D) :
    RestrictedGrowth f c (c - a) d D ∧ D ∣ b := by
  have : NeZero b := ⟨P.b_pos.ne'⟩
  have d0 : 0 < d := by have := P.step; omega
  induction G with
  | base => exact ⟨.base, P.dvd⟩
  | @step D E prev DE Eb keeps least ih =>
    obtain ⟨R, Db⟩ := ih
    refine ⟨.step R DE Eb (fun i _ iD w r hw hr => ?_) (fun y hy pre => ?_), Eb⟩
    · -- periods off the grid
      have dw : E ∣ w.val := by
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom Eb (ZMod E)),
          ZMod.natCast_zmod_val]
        exact hw
      obtain ⟨k, hk⟩ := dw
      have ew : w = (k : ZMod b) * (E : ZMod b) := by
        rw [← Nat.cast_mul, mul_comm, ← hk, ZMod.natCast_zmod_val]
      have it : ∀ n : ℕ, f i (r + (n : ZMod b) * (E : ZMod b)) = f i r := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.cast_succ, add_one_mul, ← add_assoc]
          rw [keeps i iD (r + (n : ZMod b) * (E : ZMod b)) (fun _ => ?_), ih]
          have z : ZMod.castHom (DE.trans Eb) (ZMod D) ((n : ZMod b) * (E : ZMod b)) = 0 := by
            rw [map_mul, map_natCast (ZMod.castHom (DE.trans Eb) (ZMod D)) E,
              (ZMod.natCast_eq_zero_iff _ _).2 DE, mul_zero]
          rwa [map_add, z, add_zero]
      rw [ew]
      exact it k
    · -- the step is the least one
      have dD : d ∣ D := R.dvd
      have Dy : D ∣ y.val := by
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom Db (ZMod D)),
          ZMod.natCast_zmod_val]
        exact hy
      have aD : a < D := by
        have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos Db P.b_pos) dD
        have := P.lt
        have := P.step
        omega
      set E' := Nat.gcd y.val b with hE'
      have DE' : D ∣ E' := Nat.dvd_gcd Dy Db
      -- `E'` is a multiple of `y` in `ℤ / b`
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (E' : ZMod b) = (k : ZMod b) * y := by
        refine ⟨((Nat.gcdA y.val b : ℤ) : ZMod b).val, ?_⟩
        have bez := congrArg (fun z : ℤ => (z : ZMod b)) (Nat.gcd_eq_gcd_ab y.val b)
        simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val] at bez
        rw [ZMod.natCast_zmod_val, hE', bez, mul_comm]
      have shift : ∀ v < D, ∀ r : ZMod b,
          (v = D - a → ZMod.castHom (DE.trans Eb) (ZMod D) r ≠ 0) → f v (r + y) = f v r := by
        intro v vD r om
        rcases Nat.eq_zero_or_pos v with rfl | v0
        · have dy : d ∣ y.val := dD.trans Dy
          obtain ⟨m, hm⟩ := dy
          have ey : y = (m : ZMod b) * (d : ZMod b) := by
            rw [← Nat.cast_mul, mul_comm, ← hm, ZMod.natCast_zmod_val]
          rw [ey]
          exact P.period.nat_mul _ _
        · refine pre v v0 vD r ?_
          by_cases e : v = D - a
          · exact Or.inl (om e)
          · right
            rw [Nat.cast_sub P.lt.le, show (v : ZMod D) + c - ((c : ZMod D) - a)
              = ((v + a : ℕ) : ZMod D) by push_cast; ring, Ne, ZMod.natCast_eq_zero_iff]
            intro dv
            obtain ⟨q, hq⟩ := dv
            have : q = 1 := by
              have h1 : 0 < q := Nat.pos_of_ne_zero fun z => by rw [z] at hq; omega
              have h2 : q < 2 := by
                by_contra h
                have := Nat.mul_le_mul_left D (show 2 ≤ q by omega)
                omega
              omega
            rw [this] at hq
            omega
      have keep' : ∀ v < D, ∀ r : ZMod b,
          (v = D - a → ZMod.castHom (DE.trans Eb) (ZMod D) r ≠ 0) → f v (r + E') = f v r := by
        intro v vD r om
        have it : ∀ n : ℕ, f v (r + (n : ZMod b) * y) = f v r := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Nat.cast_succ, add_one_mul, ← add_assoc,
              shift v vD (r + (n : ZMod b) * y) (fun e => ?_), ih]
            have hy' : ZMod.castHom (DE.trans Eb) (ZMod D) y = 0 := hy
            rw [map_add, map_mul, hy', mul_zero, add_zero]
            exact om e
        rw [hk]
        exact it k
      have EE := least E' DE' (Nat.gcd_dvd_right _ _) keep'
      have : E ∣ y.val := EE.trans (Nat.gcd_dvd_left _ _)
      have z : ((y.val : ℕ) : ZMod E) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 this
      rwa [← map_natCast (ZMod.castHom Eb (ZMod E)), ZMod.natCast_zmod_val] at z

/-- **The private comparison of `lem:two-caps`** above the width: with `eq:shifted-upper` at
reaches above `c` for the differences `Δ` on the cycle `ℤ / M` and for their turn about `κ`, every
difference of reach above `c` is compared at every step `D` reached by the restricted growth.
`exc` is the exceptional progression: `B 0 = 0`, or `d < b` and the `Δ` are differences at
distance `b`. -/
theorem cap_compared [NeZero M] (P : CapProfiles a b c d f) (bM : b ∣ M) {U : ℕ} (bU : b ≤ U)
    {κ : ZMod M} (center : ZMod.castHom bM (ZMod b) κ = c) {Δ : ℕ → ZMod M → HField}
    (hO : OrderedAbove (dvd_refl b) bM f (c - a) U Δ c)
    (hO' : OrderedAbove (dvd_refl b) bM f (c - a) U (turned κ Δ) c)
    (big : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0)
    (exc : f 0 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → HField, ∀ T x, Δ T x = E T (x + b) - E T x)
    (G : CapGrowth f a d D) :
    ∃ Db : D ∣ b, ∀ T, c < T → Compared Db bM c Δ T := by
  have : NeZero b := ⟨P.b_pos.ne'⟩
  have d0 : 0 < d := by have := P.step; omega
  have : NeZero d := ⟨d0.ne'⟩
  obtain ⟨R, Db⟩ := P.growth G
  have refl : ∀ i < b, ∀ w : ZMod b,
      f i ((c : ZMod b) - ((c - a : ℕ) : ZMod b) + i - w) = -f i w := fun i ib w => by
    rw [show (c : ZMod b) - ((c - a : ℕ) : ZMod b) = a by rw [Nat.cast_sub P.lt.le]; ring]
    exact P.reflect i ib w
  refine ⟨Db, compared_of_growth_above P.lists bU center hO hO' refl big ?_ R Db⟩
  refine exc.imp (fun h => ?_) id
  unfold lead
  rwa [ZMod.val_zero, Nat.cast_zero]

/-- **The hypotheses of `cap_compared` hold together**, with a nonzero leading profile and the
zero differences: `a = 1`, `c = 2`, `d = b = M = 8`, `κ = 2`. -/
theorem cap_compared_hyps : ∃ f : ℕ → ZMod 8 → HField, CapProfiles 1 8 2 8 f ∧ f 0 3 ≠ 0 ∧
    f 0 0 = 0 ∧
    OrderedAbove (dvd_refl 8) (dvd_refl 8) f (2 - 1) 8 (fun _ (_ : ZMod 8) => 0) 2 ∧
    OrderedAbove (dvd_refl 8) (dvd_refl 8) f (2 - 1) 8 (turned (2 : ZMod 8) fun _ _ => 0) 2 ∧
    CapGrowth f 1 8 8 := by
  let e : ZMod 8 → HField := fun z => if z = 3 then 1 else if z = 6 then -1 else 0
  have odd : ∀ z : ZMod 8, e ((1 : ZMod 8) - z) = -e z := by
    intro z
    have h3 : (1 : ZMod 8) - z = 3 ↔ z = 6 := by revert z; decide
    have h6 : (1 : ZMod 8) - z = 6 ↔ z = 3 := by revert z; decide
    have ne : (6 : ZMod 8) ≠ 3 := by decide
    have ne' : (3 : ZMod 8) ≠ 6 := by decide
    simp only [e, h3, h6]
    by_cases a3 : z = 3
    · simp [a3, ne']
    by_cases a6 : z = 6
    · simp [a6, ne]
    simp [a3, a6]
  refine ⟨fun v => if v = 0 then e else 0, ⟨by omega, by omega, by omega, dvd_rfl, by omega,
    fun v _ z => ?_, fun z => ?_, fun p hp => ?_, ?_⟩, ?_, ?_, ?_, ?_, .base⟩
  · by_cases v0 : v = 0
    · subst v0
      simpa using odd z
    · simp [v0]
  · rw [show ((8 : ℕ) : ZMod 8) = 0 from by decide, add_zero]
  · have h := hp 3
    simp only [ite_true] at h
    have only : ∀ q : ZMod 8, e q = 1 → q = 3 := by
      intro q hq
      simp only [e] at hq
      split_ifs at hq with h3 h6
      · exact h3
      · exact absurd (self_eq_neg.1 hq.symm) one_ne_zero
      · exact absurd hq zero_ne_one
    have q3 : (3 : ZMod 8) + p = 3 := only _ (h.trans (by simp [e]))
    have p0 : p = 0 := by rwa [add_eq_left] at q3
    rw [p0]
    exact dvd_zero _
  · simp only [ite_true, e]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  · simp [e]
  · have n3 : (0 : ZMod 8) ≠ 3 := by decide
    have n6 : (0 : ZMod 8) ≠ 6 := by decide
    simp [e, n3, n6]
  · intro T _ x r _ _ _
    simp
  · intro T _ x r _ _ _
    simp [turned]

end SkewExistenceAyb.Induction.CapRead
