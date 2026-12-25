/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.RootPlacement
import SkewExistenceAyb.Offsets.Growth

/-!
# The differences on a cycle of starts

`lem:two-offsets`, `lem:two-caps`.  The end placements enter as one statement: the individual
entries of the domain repeat at a distance `M`, a multiple of `b`.  Then the differences
`D_T(x) = c_T(x + b) - c_T(x)` are a function on the cycle `ℤ/M`, and `eq:shifted-upper` holds at
every start, on both headings, from the lists of grades below `b`.

* `shifted_upper_cycle`: `eq:shifted-upper` at each reach above the head width, with entries up
  to reach `b + c`; `orderedAt_of_cycle`: all reaches, without entries of reach `b` or more.
* `cycleDiff_turned`: the differences of the turned domain are those of the domain, turned.
* `compared_of_cycle`: with restricted growth, every difference of reach above `c` is compared at
  every grid reached.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Offsets Finset

variable {d b M : ℕ} {K : Type*} [Field K]

/-- What the two ends and the lists supply for one domain. -/
structure CycleData (hbM : b ∣ M) (B : Board K) (F : ℕ → ZMod b → K) (h c : ℕ) : Prop where
  reach : B.e = h
  h_pos : 0 < h
  h_le : h < b
  c_lt : c < b
  /-- The word holds the cycle with a margin. -/
  room : 5 * b + M ≤ B.l
  /-- No entry of reach above `b + c`, the width of the widest leaf. -/
  large : ∀ (x : ℤ) (T : ℕ), b + c < T → B.ent x (x + T) = 0
  /-- The end placements: the entries repeat at distance `M`. -/
  period : ∀ (z T : ℕ), z + M + T ≤ B.l →
    B.ent (z : ℤ) ((z + T : ℕ) : ℤ) = B.ent ((z + M : ℕ) : ℤ) ((z + M + T : ℕ) : ℤ)
  /-- The lists, read at the opening. -/
  arm_open : ∀ u < b, ∀ i : ℕ, b ≤ i + h → i ≤ 3 * b + M → B.arm u i = F u i
  /-- The lists, read at the closing. -/
  arm_close : ∀ u < b, ∀ k : ℕ, 0 < k → k ≤ 4 * b + M →
    B.arm u (B.l - k) = -F u ((k : ZMod b) - h + u)
  /-- Equal differentiated values give equal derivatives. -/
  deriv : ∀ a c a' c' k, B.X a c = B.X a' c' → B.deriv a c k = B.deriv a' c' k

/-- The differences `c_T(x + b) - c_T(x)`, the start read at `b + x`. -/
def cycleDiff (B : Board K) (b : ℕ) (T : ℕ) (x : ZMod M) : K :=
  B.ent ((2 * b + x.val : ℕ) : ℤ) ((2 * b + x.val + T : ℕ) : ℤ)
    - B.ent ((b + x.val : ℕ) : ℤ) ((b + x.val + T : ℕ) : ℤ)

variable {hbM : b ∣ M} {B : Board K} {F : ℕ → ZMod b → K} {h c : ℕ}

/-- The difference at any representative of a start. -/
theorem cycleDiff_eq [NeZero M] (C : CycleData hbM B F h c) (z T : ℕ) (w : ZMod M)
    (e : (z : ZMod M) = b + w) (fit : T ≤ b + c → z + b + T ≤ B.l) :
    B.ent ((z + b : ℕ) : ℤ) ((z + b + T : ℕ) : ℤ) - B.ent (z : ℤ) ((z + T : ℕ) : ℤ)
      = cycleDiff (M := M) B b T w := by
  rcases lt_or_ge (b + c) T with big | small
  · have zero : ∀ y : ℕ, B.ent (y : ℤ) ((y + T : ℕ) : ℤ) = 0 := fun y => by
      rw [Nat.cast_add]
      exact C.large _ _ big
    unfold cycleDiff
    rw [zero, zero, zero, zero]
  replace fit := fit small
  have chain : ∀ k y : ℕ, y + k * M + T ≤ B.l →
      B.ent (y : ℤ) ((y + T : ℕ) : ℤ)
        = B.ent ((y + k * M : ℕ) : ℤ) ((y + k * M + T : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => intro y _; rw [Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
      intro y fit'
      have s : (k + 1) * M = k * M + M := by ring
      rw [ih y (by omega), C.period (y + k * M) T (by omega),
        show y + k * M + M = y + (k + 1) * M by omega]
  have wv := ZMod.val_lt w
  have room := C.room
  set a := b + w.val with ha
  have same : (z : ZMod M) = (a : ZMod M) := by
    rw [e, ha, Nat.cast_add, ZMod.natCast_zmod_val]
  have move : ∀ s : ℕ, z + s + T ≤ B.l → a + s + T ≤ B.l →
      B.ent ((z + s : ℕ) : ℤ) ((z + s + T : ℕ) : ℤ)
        = B.ent ((a + s : ℕ) : ℤ) ((a + s + T : ℕ) : ℤ) := by
    intro s h1 h2
    rcases le_total z a with le | le
    · obtain ⟨k, hk⟩ : M ∣ a - z := (Nat.modEq_iff_dvd' le).1
        ((ZMod.natCast_eq_natCast_iff _ _ _).1 same)
      have e1 : a = z + k * M := by rw [Nat.mul_comm]; omega
      rw [chain k (z + s) (by omega), show z + s + k * M = a + s by omega]
    · obtain ⟨k, hk⟩ : M ∣ z - a := (Nat.modEq_iff_dvd' le).1
        ((ZMod.natCast_eq_natCast_iff _ _ _).1 same.symm)
      have e1 : z = a + k * M := by rw [Nat.mul_comm]; omega
      rw [chain k (a + s) (by omega), show a + s + k * M = z + s by omega]
  have cb := C.c_lt
  have h1 := move b fit (by omega)
  have h2 := move 0 (by omega) (by omega)
  simp only [Nat.add_zero] at h2
  unfold cycleDiff
  rw [h1, h2, show 2 * b + w.val = a + b by omega, ← ha]

/-- **`eq:shifted-upper` at one reach, at every start of the cycle.**  Above the width `c` of the
head nothing is asked beyond `CycleData`; at reaches up to `c` no entry of reach `T + b` or more
may survive. -/
theorem shifted_upper_cycle [NeZero b] [NeZero M] {U : ℕ} (bU : b ≤ U)
    (C : CycleData hbM B F h c) (T : ℕ)
    (low : T ≤ c → ∀ (z : ℤ) (T' : ℕ), T + b ≤ T' → B.ent z (z + T') = 0)
    (x : ZMod M) (r : ZMod b) (hex : ¬(T = 0 ∧ r = -(h : ZMod b))) :
    ∑ u ∈ range U,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u))
          * cycleDiff (M := M) B b (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
          * cycleDiff (M := M) B b (T + u) (x + (shift h r : ZMod M))) = 0 := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hp := C.h_pos
  have hl := C.h_le
  have room := C.room
  have xv := ZMod.val_lt x
  set s := shift h r with hs
  have sr : ((s : ℤ) : ZMod b) = r := cast_shift hp r
  have s1 : -(h : ℤ) < s := by
    rw [hs]; unfold shift; omega
  have s2 : (h : ℤ) + s ≤ b := by
    have := ZMod.val_lt (r + ((h - 1 : ℕ) : ZMod b))
    rw [hs]; unfold shift; omega
  have cb := C.c_lt
  -- no entry of reach `T + b` or more
  have high : ∀ (z : ℤ) (T' : ℕ), T + b ≤ T' → B.ent z (z + T') = 0 := by
    intro z T' big
    rcases le_or_gt T c with le | lt
    · exact low le z T' big
    · exact C.large z T' (by omega)
  have zeroD : ∀ T' (w : ZMod M), T + b ≤ T' → cycleDiff (M := M) B b T' w = 0 := by
    intro T' w big
    have zero : ∀ y : ℕ, B.ent (y : ℤ) ((y + T' : ℕ) : ℤ) = 0 := fun y => by
      rw [Nat.cast_add]
      exact high _ _ big
    unfold cycleDiff
    rw [zero, zero, sub_self]
  have cut : ∑ u ∈ range U,
        ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * cycleDiff (M := M) B b (T + u) (x - u)
          + (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
            * cycleDiff (M := M) B b (T + u) (x + (s : ZMod M)))
      = ∑ u ∈ range b,
        ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * cycleDiff (M := M) B b (T + u) (x - u)
          + (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
            * cycleDiff (M := M) B b (T + u) (x + (s : ZMod M))) := by
    refine (sum_subset (range_mono bU) fun u _ hu => ?_).symm
    have : b ≤ u := by rw [mem_range] at hu; omega
    rw [zeroD _ _ (by omega), zeroD _ _ (by omega), mul_zero, mul_zero, add_zero]
  rw [cut]
  by_cases Tb : b + c < T
  · have zero : ∀ T' (w : ZMod M), T ≤ T' → cycleDiff (M := M) B b T' w = 0 := by
      intro T' w le
      have z : ∀ y : ℕ, B.ent (y : ℤ) ((y + T' : ℕ) : ℤ) = 0 := fun y => by
        rw [Nat.cast_add]
        exact C.large _ _ (by omega)
      unfold cycleDiff
      rw [z, z, sub_self]
    refine sum_eq_zero fun u _ => ?_
    rw [zero _ _ (by omega), zero _ _ (by omega), mul_zero, mul_zero, add_zero]
  set t := ((h : ℤ) + s).toNat with ht
  have tc : (t : ℤ) = h + s := by omega
  have t0 : 0 < t := by omega
  have tb : t ≤ b := by omega
  have tT : T = 0 → t < b := by
    intro T0
    refine lt_of_le_of_ne tb fun e => hex ⟨T0, ?_⟩
    have c := congrArg (Int.cast : ℤ → ZMod b) tc
    push_cast at c
    rw [sr, e, ZMod.natCast_self] at c
    linear_combination -c
  set y := b + x.val with hy
  have yx : (y : ZMod b) = ZMod.castHom hbM (ZMod b) x := by
    rw [hy, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.castHom_apply, ← ZMod.natCast_val]
  set I := ((y : ℤ) + s).toNat with hI
  have Ic : (I : ℤ) = y + s := by omega
  have Ir : (I : ZMod b) = ZMod.castHom hbM (ZMod b) x + r := by
    have c := congrArg (Int.cast : ℤ → ZMod b) Ic
    push_cast at c
    rw [c, sr, yx]
  have Ib : ((I + b : ℕ) : ZMod b) = ZMod.castHom hbM (ZMod b) x + r := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, Ir]
  have close : ∀ u < b, ∀ k : ℕ, 0 < k → k ≤ 4 * b + M →
      B.arm u (B.l - k) = -F u ((k : ZMod b) - h + u) := C.arm_close
  have tcl : ∀ u < b, B.arm u (B.l - t) = -F u (r + u) := fun u ub => by
    rw [close u ub t t0 (by omega)]
    have c := congrArg (Int.cast : ℤ → ZMod b) tc
    push_cast at c
    rw [c, sr]
    congr 2
    ring
  have arms : ∀ y' : ℕ, (y' = y ∨ y' = y + b) → ∀ I' : ℕ, (I' : ℤ) = y' + s →
      (I' : ZMod b) = ZMod.castHom hbM (ZMod b) x + r →
      PlacedArms B (b - 1) y' T t I' (y' + T)
        (fun u => F u (ZMod.castHom hbM (ZMod b) x + r)) (fun u => F u (r + u))
        (fun u => F u (ZMod.castHom hbM (ZMod b) x + T - h + u)) := by
    intro y' hy' I' hI' cI
    have y'b : (y' : ZMod b) = ZMod.castHom hbM (ZMod b) x := by
      rcases hy' with rfl | rfl
      · exact yx
      · rw [Nat.cast_add, ZMod.natCast_self, add_zero, yx]
    refine ⟨by rw [C.reach]; omega, rfl, by omega, by omega, fun u ug => ?_, fun u ug => ?_,
      fun u ug => ?_⟩
    · rw [C.arm_open u (by omega) I' (by omega) (by omega), cI]
    · exact tcl u (by omega)
    · rw [close u (by omega) (y' + T) (by omega) (by omega), Nat.cast_add, y'b]
  have A₁ := arms (y + b) (Or.inr rfl) (I + b) (by push_cast; omega) Ib
  have A₂ := arms y (Or.inl rfl) I Ic Ir
  -- the differentiated entry and the quadratic part
  have entry : B.X (I + b) (B.l - (y + b + T)) = B.X I (B.l - (y + T)) := by
    by_cases tl : T ≤ t
    · have at_ : ∀ y' I' : ℕ, y' + T ≤ B.l → (I' : ℤ) = y' + s →
          B.arm (t - T) I' = B.X I' (B.l - (y' + T)) := fun y' I' f e => by
        unfold Board.arm armF
        rw [C.reach, ite_eq_left (by omega),
          show B.l + (t - T) - h - I' = B.l - (y' + T) by omega]
      have tTb : t - T < b := by
        rcases Nat.eq_zero_or_pos T with T0 | T0
        · have := tT T0
          omega
        · omega
      rw [← at_ (y + b) (I + b) (by omega) (by push_cast; omega), ← at_ y I (by omega) Ic,
        C.arm_open _ tTb (I + b) (by omega) (by omega),
        C.arm_open _ tTb I (by omega) (by omega), Ib, Ir]
    · rw [B.reach _ _ (by rw [C.reach]; omega), B.reach _ _ (by rw [C.reach]; omega)]
  have quad : quadPart B.X (I + b) (B.l - (y + b + T)) (B.l - t)
      = quadPart B.X I (B.l - (y + T)) (B.l - t) := by
    by_cases Th : T ≤ h
    · rw [B.quadPart_eq_arms (m := h - T) (by rw [C.reach]; omega),
        B.quadPart_eq_arms (m := h - T) (by rw [C.reach]; omega)]
      refine congrArg Neg.neg (sum_congr rfl fun u hu => ?_)
      have um := mem_range.1 hu
      have e1 : ∀ v < b, B.arm v (I + b) = B.arm v I := fun v vb => by
        rw [A₁.start v (by omega), A₂.start v (by omega)]
      have e2 : ∀ v < b, B.arm v (B.l - (y + b + T)) = B.arm v (B.l - (y + T)) := fun v vb => by
        rw [A₁.ending v (by omega), A₂.ending v (by omega)]
      rw [e1 u (by omega), e2 u (by omega), e2 (h - T - u) (by omega)]
    · rw [B.quadPart_eq_zero (by rw [C.reach]; omega),
        B.quadPart_eq_zero (by rw [C.reach]; omega)]
  have key := root_identity B (g := b - 1) (T := T)
    (fun z T' big => high z T' (by omega)) t0 (by omega) A₁ A₂
    (C.deriv _ _ _ _ _ entry) quad
  rw [show b - 1 + 1 = b by omega] at key
  refine Eq.trans (sum_congr rfl fun u hu => ?_) key
  have ub := mem_range.1 hu
  have first : B.ent (((y + b : ℕ) : ℤ) - u) ((y + b + T : ℕ) : ℤ)
      - B.ent ((y : ℤ) - u) ((y + T : ℕ) : ℤ) = cycleDiff (M := M) B b (T + u) (x - u) := by
    have := cycleDiff_eq C (y - u) (T + u) (x - u) (by
      rw [Nat.cast_sub (by omega), hy, Nat.cast_add, ZMod.natCast_zmod_val]
      ring) (fun _ => by omega)
    rwa [show y - u + b + (T + u) = y + b + T by omega, show y - u + (T + u) = y + T by omega,
      show ((y - u + b : ℕ) : ℤ) = ((y + b : ℕ) : ℤ) - u by omega,
      show ((y - u : ℕ) : ℤ) = (y : ℤ) - u by omega] at this
  have second : B.ent ((I + b : ℕ) : ℤ) (((y + b + T : ℕ) : ℤ) + t - B.e + u)
      - B.ent (I : ℤ) (((y + T : ℕ) : ℤ) + t - B.e + u)
        = cycleDiff (M := M) B b (T + u) (x + (s : ZMod M)) := by
    have := cycleDiff_eq C I (T + u) (x + (s : ZMod M)) (by
      have c := congrArg (Int.cast : ℤ → ZMod M) Ic
      push_cast at c
      rw [c, hy, Nat.cast_add, ZMod.natCast_zmod_val]
      ring) (fun _ => by omega)
    rwa [show ((I + b + (T + u) : ℕ) : ℤ) = ((y + b + T : ℕ) : ℤ) + t - B.e + u by
        rw [C.reach]; push_cast; omega,
      show ((I + (T + u) : ℕ) : ℤ) = ((y + T : ℕ) : ℤ) + t - B.e + u by
        rw [C.reach]; push_cast; omega] at this
  rw [first, second]

/-- **`eq:shifted-upper`** as an ordered identity, when no entry of reach `b` or more survives. -/
theorem orderedAt_of_cycle [NeZero b] [NeZero M] [NeZero d] (hdb : d ∣ b) {U : ℕ} (bU : b ≤ U)
    (C : CycleData hbM B F h c)
    (short : ∀ (z : ℤ) (T : ℕ), b ≤ T → B.ent z (z + T) = 0) :
    OrderedAt hdb hbM F h U (cycleDiff (M := M) B b) := fun T x r _ _ hex =>
  shifted_upper_cycle bU C T (fun _ z T' le => short z T' (by omega)) x r hex

/-- **The differences of the turned domain** are those of the domain, turned and negated. -/
theorem cycleDiff_turned [NeZero M] {B' : Board K} (C : CycleData hbM B F h c)
    (ent' : ∀ x j : ℤ, B'.ent x j = B.ent (B.l - j) (B.l - x)) (T : ℕ) (x : ZMod M)
    (Tb : T ≤ b + c) :
    cycleDiff (M := M) B' b T x
      = -turned ((B.l : ZMod M) - 3 * (b : ZMod M)) (cycleDiff (M := M) B b) T x := by
  have xv := ZMod.val_lt x
  have room := C.room
  have hb := C.h_le
  have cb := C.c_lt
  set z := B.l - 2 * b - x.val - T with hz
  have e : (z : ZMod M) = b + ((B.l : ZMod M) - 3 * (b : ZMod M) - x - (T : ZMod M)) := by
    rw [hz, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    ring
  have key := cycleDiff_eq C z T _ e (fun _ => by omega)
  unfold turned
  rw [← key]
  unfold cycleDiff
  rw [ent', ent', neg_sub]
  congr 1
  · congr 1 <;> omega
  · congr 1 <;> omega

/-- **Descending reaches on the cycle** (`lem:two-offsets`): with the lists and their growth,
every difference of reach above `c` is compared at every grid reached. -/
theorem compared_of_cycle [CharZero K] [NeZero d] [NeZero b] [NeZero M] {hdb : d ∣ b}
    {Bl : ZMod d → K} (L : Lists hdb Bl F c h) (C : CycleData hbM B F h c)
    {B' : Board K} (C' : CycleData hbM B' (fun u z => -F u z) h c)
    (ent' : ∀ x j : ℤ, B'.ent x j = B.ent (B.l - j) (B.l - x))
    (short : ∀ (z : ℤ) (T : ℕ), b ≤ T → B.ent z (z + T) = 0)
    (short' : ∀ (z : ℤ) (T : ℕ), b ≤ T → B'.ent z (z + T) = 0)
    (kappa : ZMod.castHom hbM (ZMod b) ((B.l : ZMod M) - 3 * (b : ZMod M)) = c)
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) - h + i - w) = -F i w)
    (blank : Bl 0 = 0) {D : ℕ} (G : RestrictedGrowth F c h d D) (hDb : D ∣ b) :
    ∀ T, c < T → Compared hDb hbM c (cycleDiff (M := M) B b) T := by
  have turn : OrderedAt (dvd_refl b) hbM F h b
      (turned ((B.l : ZMod M) - 3 * (b : ZMod M)) (cycleDiff (M := M) B b)) := by
    intro T x r hx hr hex
    have o := orderedAt_of_cycle (dvd_refl b) le_rfl C' short' T x r hx hr hex
    have zeroB : ∀ (B₀ : Board K) (_ : ∀ (z : ℤ) (T : ℕ), b ≤ T → B₀.ent z (z + T) = 0)
        (T' : ℕ) (w : ZMod M), b ≤ T' → cycleDiff (M := M) B₀ b T' w = 0 := by
      intro B₀ sh T' w big
      have zero : ∀ y : ℕ, B₀.ent (y : ℤ) ((y + T' : ℕ) : ℤ) = 0 := fun y => by
        rw [Nat.cast_add]
        exact sh _ _ big
      unfold cycleDiff
      rw [zero, zero, sub_self]
    have conv : ∀ (T' : ℕ) (w : ZMod M), cycleDiff (M := M) B' b T' w
        = -turned ((B.l : ZMod M) - 3 * (b : ZMod M)) (cycleDiff (M := M) B b) T' w := by
      intro T' w
      rcases lt_or_ge T' b with lt | big
      · exact cycleDiff_turned C ent' T' w (by omega)
      rw [zeroB B' short' T' w big]
      unfold turned
      rw [zeroB B short T' _ big, neg_zero]
    refine Eq.trans (sum_congr rfl fun u _ => ?_) o
    rw [conv, conv]
    ring
  have big : ∃ Tm, ∀ T, Tm < T → ∀ x : ZMod M, cycleDiff (M := M) B b T x = 0 := by
    refine ⟨b, fun T bT x => ?_⟩
    have zero : ∀ y : ℕ, B.ent (y : ℤ) ((y + T : ℕ) : ℤ) = 0 := fun y => by
      rw [Nat.cast_add]
      exact short _ _ bT.le
    unfold cycleDiff
    rw [zero, zero, sub_self]
  exact compared_of_growth L le_rfl kappa (orderedAt_of_cycle (dvd_refl b) le_rfl C short) turn
    refl big (Or.inl blank) G hDb

end SkewExistenceAyb.Placements
