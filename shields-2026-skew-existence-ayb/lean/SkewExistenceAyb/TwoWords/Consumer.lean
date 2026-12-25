/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TwoWords.Translated

/-!
# Two placements with the profiles of grades below a bound

`TPlacement` asks of the two placements of a test what `eq:shorter-lists` measures: the arms of
grades `u < U` only, with the column `N - t` up to a vanishing multiplier, and a single vanishing
sum for the grades `u ≥ U`.  It gives `Columns.OrderedAt` at `U`, hence the first step of the
descending comparison.
-/

namespace SkewExistenceAyb.TwoWords

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements SkewGluing

variable {d b M : ℕ} {K : Type*} [Field K]

/-- Two placements of one test of reach `T`, start `x` and shift of residue `r`, whose arms are the
profiles `F u` for `u < U`. -/
structure TPlacement (hbM : b ∣ M) (F : ℕ → ZMod b → K) (h U : ℕ) (D : ℕ → ZMod M → K) (T : ℕ)
    (x : ZMod M) (r : ZMod b) where
  B₁ : Board K
  B₂ : Board K
  x₁ : ℤ
  x₂ : ℤ
  t : ℕ
  I₁ : ℕ
  I₂ : ℕ
  J₁ : ℕ
  J₂ : ℕ
  /-- A bound on the grades of both domains. -/
  V : ℕ
  le_V : U ≤ V
  reach₁ : B₁.e = h
  reach₂ : B₂.e = h
  bound₁ : h + B₁.l < V
  bound₂ : h + B₂.l < V
  t_eq : (t : ℤ) = h + shift h r
  t_pos : 0 < t
  t_le₁ : t ≤ B₁.l
  t_le₂ : t ≤ B₂.l
  I_eq₁ : (I₁ : ℤ) = x₁ + shift h r
  I_eq₂ : (I₂ : ℤ) = x₂ + shift h r
  J_eq₁ : (J₁ : ℤ) = x₁ + T
  J_eq₂ : (J₂ : ℤ) = x₂ + T
  I_le₁ : I₁ ≤ B₁.l
  I_le₂ : I₂ ≤ B₂.l
  J_le₁ : J₁ ≤ B₁.l
  J_le₂ : J₂ ≤ B₂.l
  deriv_eq : B₁.deriv I₁ (B₁.l - J₁) (B₁.l - t) = B₂.deriv I₂ (B₂.l - J₂) (B₂.l - t)
  quad_eq : quadPart B₁.X I₁ (B₁.l - J₁) (B₁.l - t) = quadPart B₂.X I₂ (B₂.l - J₂) (B₂.l - t)
  arm_start₁ : ∀ u < U, B₁.arm u I₁ = F u (ZMod.castHom hbM (ZMod b) x + r)
  arm_start₂ : ∀ u < U, B₂.arm u I₂ = F u (ZMod.castHom hbM (ZMod b) x + r)
  arm_col₁ : ∀ u < U, (B₁.arm u (B₁.l - t) + F u (r + u))
    * (B₁.ent (x₁ - u) J₁ - B₁.ent I₁ ((J₁ : ℤ) + shift h r + u)) = 0
  arm_col₂ : ∀ u < U, (B₂.arm u (B₂.l - t) + F u (r + u))
    * (B₂.ent (x₂ - u) J₂ - B₂.ent I₂ ((J₂ : ℤ) + shift h r + u)) = 0
  arm_end₁ : ∀ u < U, B₁.arm u (B₁.l - J₁) = -F u (ZMod.castHom hbM (ZMod b) x + T - h + u)
  arm_end₂ : ∀ u < U, B₂.arm u (B₂.l - J₂) = -F u (ZMod.castHom hbM (ZMod b) x + T - h + u)
  fixed_open : ∀ u < U, F u (ZMod.castHom hbM (ZMod b) x + T - h + u)
    * (B₁.ent ((t : ℤ) - T - u) t - B₂.ent ((t : ℤ) - T - u) t) = 0
  fixed_close : ∀ u < U, F u (ZMod.castHom hbM (ZMod b) x + r)
    * (B₁.ent ((B₁.l : ℤ) - t) ((B₁.l : ℤ) - t + T + u)
      - B₂.ent ((B₂.l : ℤ) - t) ((B₂.l : ℤ) - t + T + u)) = 0
  first : ∀ u < U, (F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u))
    * (B₁.ent (x₁ - u) J₁ - B₂.ent (x₂ - u) J₂ - D (T + u) (x - u)) = 0
  second : ∀ u < U, (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
    * (B₁.ent I₁ ((J₁ : ℤ) + shift h r + u) - B₂.ent I₂ ((J₂ : ℤ) + shift h r + u)
      - D (T + u) (x + (shift h r : ZMod M))) = 0
  /-- The terms of grades `u ≥ U` agree in the sum. -/
  tail : ∑ u ∈ Finset.Ico U V,
    (B₁.arms x₁ T t I₁ J₁ u - B₂.arms x₂ T t I₂ J₂ u) = 0

variable {hbM : b ∣ M} {F : ℕ → ZMod b → K} {h U : ℕ} {D : ℕ → ZMod M → K}

/-- **`eq:shifted-upper`** from two placements, the sum running over `u < U`. -/
theorem TPlacement.identity {T : ℕ} {x : ZMod M} {r : ZMod b}
    (P : TPlacement hbM F h U D T x r) :
    ∑ u ∈ Finset.range U,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * D (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
          * D (T + u) (x + (shift h r : ZMod M))) = 0 := by
  have h1 := P.B₁.ordered_arms (x := P.x₁) (T := T) (t := P.t) (I := P.I₁) (J := P.J₁) (U := P.V)
    (by rw [P.I_eq₁, P.reach₁, P.t_eq]; ring) P.J_eq₁ P.I_le₁ P.J_le₁ P.t_pos P.t_le₁
    (by rw [P.reach₁]; exact P.bound₁)
  have h2 := P.B₂.ordered_arms (x := P.x₂) (T := T) (t := P.t) (I := P.I₂) (J := P.J₂) (U := P.V)
    (by rw [P.I_eq₂, P.reach₂, P.t_eq]; ring) P.J_eq₂ P.I_le₂ P.J_le₂ P.t_pos P.t_le₂
    (by rw [P.reach₂]; exact P.bound₂)
  rw [P.deriv_eq, P.quad_eq, h2] at h1
  have key := sub_eq_zero.2 (add_right_cancel h1).symm
  rw [← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico _ P.le_V, P.tail, add_zero] at key
  refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_) key
  have hu' := Finset.mem_range.1 hu
  have s₁ : (P.J₁ : ℤ) + P.t - P.B₁.e + u = P.J₁ + shift h r + u := by
    rw [P.reach₁, P.t_eq]; ring
  have s₂ : (P.J₂ : ℤ) + P.t - P.B₂.e + u = P.J₂ + shift h r + u := by
    rw [P.reach₂, P.t_eq]; ring
  simp only [Board.arms, s₁, s₂, P.arm_start₁ u hu', P.arm_start₂ u hu', P.arm_end₁ u hu',
    P.arm_end₂ u hu']
  linear_combination -(P.first u hu') - P.second u hu' + P.fixed_open u hu'
    + P.fixed_close u hu' - P.arm_col₁ u hu' + P.arm_col₂ u hu'

/-- Every admissible test either vanishes term by term in the sum, or has two truncated
placements. -/
def TPlaced (hdb : d ∣ b) (hbM : b ∣ M) (F : ℕ → ZMod b → K) (h U : ℕ)
    (D : ℕ → ZMod M → K) : Prop :=
  ∀ (T : ℕ) (x : ZMod M) (r : ZMod b), res hdb hbM x ≠ 0 →
    res hdb hbM x + ZMod.castHom hdb (ZMod d) r ≠ 0 → ¬(T = 0 ∧ r = -(h : ZMod b)) →
    (∑ u ∈ Finset.range U,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * D (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
          * D (T + u) (x + (shift h r : ZMod M))) = 0)
      ∨ Nonempty (TPlacement hbM F h U D T x r)

theorem TPlaced.orderedAt {hdb : d ∣ b} (H : TPlaced hdb hbM F h U D) :
    OrderedAt hdb hbM F h U D := fun T x r hx hr hex =>
  (H T x r hx hr hex).elim id fun ⟨P⟩ => P.identity

/-- **The first step of `lem:two-offsets` and `lem:two-caps` from truncated placements.** -/
theorem compared_of_tplaced [CharZero K] [NeZero d] [NeZero b] [NeZero M] {hdb : d ∣ b}
    {B : ZMod d → K} {c : ℕ} (L : Lists hdb B F c h) (hU : 0 < U) {κ : ZMod M}
    (hκ : res hdb hbM κ = c) (H : TPlaced hdb hbM F h U D)
    (H' : TPlaced hdb hbM F h U (turned κ D)) (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, D T x = 0)
    (hexc : B 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → K, ∀ T x, D T x = E T (x + b) - E T x)
    (T : ℕ) : Compared hdb hbM c D T :=
  compared L hU hκ H.orderedAt H'.orderedAt hbig hexc T

/-! ## Measured words -/

variable {F' G : Diagram} {N H c : ℕ} {w : Coequal F' G N} {Fu : ℕ → ZMod b → HField}

/-- **The truncated placement of two measured words**: placements `i` and `i + a`, `b ∣ a`, both
at distance at least `b` from the ends.  What remains is that `D` is the difference of the
individual entries at the two placements, for grades below `b`, and the tail. -/
noncomputable def ofMeasured (m : Measured w H b c Fu) (hbM : b ∣ M) {D : ℕ → ZMod M → HField}
    {x : ZMod M} {a i I T t : ℕ} (hab : b ∣ a) (ht : 0 < t) (htb : t ≤ b)
    (hI : I + (H + c) = i + t) (hbI : b ≤ I) (hh : 0 < H + c) (hT : H + c < T)
    (hend : i + T + a + b ≤ N) (hN : 2 * b ≤ N)
    (exI : ¬b ∣ I) (exJ : ¬b ∣ (N - (i + T))) (exK : ¬b ∣ (N - t))
    (hx : ZMod.castHom hbM (ZMod b) x = i)
    (first : ∀ u < b, (root m).ent ((i : ℤ) - u) (i + T : ℕ)
      - (root m).ent (((i + a : ℕ) : ℤ) - u) (i + T + a : ℕ) = D (T + u) (x - u))
    (second : ∀ u < b, (root m).ent I (((i + T : ℕ) : ℤ) + t - (H + c : ℕ) + u)
      - (root m).ent (I + a : ℕ) (((i + T + a : ℕ) : ℤ) + t - (H + c : ℕ) + u)
        = D (T + u) (x + (((t : ℤ) - (H + c : ℕ) : ℤ) : ZMod M)))
    (tail : ∑ u ∈ Finset.Ico b (N + (H + c) + 1),
      ((root m).arms i T t I (i + T) u - (root m).arms (i + a : ℕ) T t (I + a) (i + T + a) u)
        = 0) :
    TPlacement hbM Fu (H + c) b D T x ((t : ZMod b) - (H + c : ℕ)) := by
  have hs := m.step
  have : NeZero b := ⟨by omega⟩
  have sh : shift (b := b) (H + c) ((t : ZMod b) - (H + c : ℕ)) = (t : ℤ) - (H + c : ℕ) := by
    unfold shift
    have e : (t : ZMod b) - (H + c : ℕ) + ((H + c - 1 : ℕ) : ZMod b) = ((t - 1 : ℕ) : ZMod b) := by
      rw [Nat.cast_sub (show 1 ≤ H + c by omega), Nat.cast_sub (show 1 ≤ t by omega)]
      ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega
  have castN : (N : ZMod b) = c := by
    obtain ⟨k, hk⟩ := m.span.2
    rw [show N = c + b * k by have := m.span.1; omega]
    simp
  have refl : ∀ u < b, ∀ q : ℕ, q ≤ N →
      Fu u ((N - q : ℕ) : ZMod b) = -Fu u ((q : ZMod b) - (H + c : ℕ) + u) := fun u hu q hq => by
    have := m.reflect u hu ((N - q : ℕ) : ZMod b)
    rw [show (u : ZMod b) - H - ((N - q : ℕ) : ZMod b) = (q : ZMod b) - (H + c : ℕ) + u by
      rw [Nat.cast_sub hq, castN]; push_cast; ring] at this
    rw [this, neg_neg]
  have e1 : (I : ZMod b) = (i : ZMod b) + ((t : ZMod b) - (H + c : ℕ)) := by
    have e : ((I + (H + c) : ℕ) : ZMod b) = ((i + t : ℕ) : ZMod b) := by rw [hI]
    push_cast at e ⊢
    linear_combination e
  have castI : ((I + a : ℕ) : ZMod b) = I := by
    obtain ⟨k, hk⟩ := hab
    simp [hk]
  have castJ : ((N - (i + T + a) : ℕ) : ZMod b) = ((N - (i + T) : ℕ) : ZMod b) := by
    obtain ⟨k, hk⟩ := hab
    rw [show N - (i + T) = N - (i + T + a) + a by omega, Nat.cast_add _ a]
    simp [hk]
  have dvI : ¬b ∣ I + a := fun h => exI ((Nat.dvd_add_left hab).1 h)
  have dvJ : ¬b ∣ N - (i + T + a) := fun h => exJ (by
    rw [show N - (i + T) = N - (i + T + a) + a by omega]
    exact dvd_add h hab)
  have armI : ∀ u < b, (root m).arm u I = Fu u I ∧ (root m).arm u (I + a) = Fu u I := fun u hu => by
    refine ⟨arm_eq m hu hbI (by omega) (by omega) fun _ => exI, ?_⟩
    rw [← castI]
    exact arm_eq m hu (by omega) (by omega) (by omega) fun _ => dvI
  have armJ : ∀ u < b, (root m).arm u (N - (i + T)) = Fu u ((N - (i + T) : ℕ) : ZMod b)
      ∧ (root m).arm u (N - (i + T + a)) = Fu u ((N - (i + T) : ℕ) : ZMod b) := fun u hu => by
    refine ⟨arm_eq m hu (by omega) (by omega) (by omega) fun _ => exJ, ?_⟩
    rw [← castJ]
    exact arm_eq m hu (by omega) (by omega) (by omega) fun _ => dvJ
  have col : ∀ (u i' I' J' : ℕ), u < b → I' + (H + c) = i' + t →
      ((root m).arm u (N - t) + Fu u ((t : ZMod b) - (H + c : ℕ) + u))
        * ((root m).ent ((i' : ℤ) - u) J'
          - (root m).ent I' ((J' : ℤ) + ((t : ℤ) - (H + c : ℕ)) + u)) = 0 := by
    intro u i' I' J' hu h'
    have := col_term m (u := u) (t := t) (i := i') (I := I') (J := J') hu ht htb hN h'
      fun _ => exK
    rw [refl u hu t (by omega), sub_neg_eq_add] at this
    rwa [show (J' : ℤ) + ((t : ℤ) - (H + c : ℕ)) + u = (J' : ℤ) + t - (H + c : ℕ) + u by ring]
  have quad : ∀ I' J' : ℕ, I' + 2 * (H + c) < J' + t → J' ≤ N → I' ≤ N →
      quadPart (root m).X I' (N - J') (N - t) = 0 := fun I' J' h1 h2 h3 =>
    (root m).quadPart_eq_zero (by
      change I' + (N - J') + (N - t) + 2 * (H + c) < 2 * N
      omega)
  exact
    { B₁ := root m
      B₂ := root m
      x₁ := i
      x₂ := (i + a : ℕ)
      t := t
      I₁ := I
      I₂ := I + a
      J₁ := i + T
      J₂ := i + T + a
      V := N + (H + c) + 1
      le_V := by omega
      reach₁ := rfl
      reach₂ := rfl
      bound₁ := by change H + c + N < N + (H + c) + 1; omega
      bound₂ := by change H + c + N < N + (H + c) + 1; omega
      t_eq := by rw [sh]; ring
      t_pos := ht
      t_le₁ := by change t ≤ N; omega
      t_le₂ := by change t ≤ N; omega
      I_eq₁ := by rw [sh]; omega
      I_eq₂ := by rw [sh]; omega
      J_eq₁ := by push_cast; ring
      J_eq₂ := by push_cast; ring
      I_le₁ := by change I ≤ N; omega
      I_le₂ := by change I + a ≤ N; omega
      J_le₁ := by change i + T ≤ N; omega
      J_le₂ := by change i + T + a ≤ N; omega
      deriv_eq := by
        refine w.turn.board_deriv_congr m.reach (w.turn.xM_translate m.reach (t := t) (T := T)
          (x₁ := i) (x₂ := (i + a : ℕ)) (by omega) (by omega) (by push_cast; ring)
          (by push_cast; ring) (by omega) (by omega) fun hTt => ?_)
        have hu : t - T < b := by omega
        exact (armI _ hu).1.trans (armI _ hu).2.symm
      quad_eq := (quad I (i + T) (by omega) (by omega) (by omega)).trans
        (quad (I + a) (i + T + a) (by omega) (by omega) (by omega)).symm
      arm_start₁ := fun u hu => by rw [(armI u hu).1, hx, e1]
      arm_start₂ := fun u hu => by rw [(armI u hu).2, hx, e1]
      arm_col₁ := fun u hu => by rw [sh]; exact col u i I (i + T) hu hI
      arm_col₂ := fun u hu => by rw [sh]; exact col u (i + a) (I + a) (i + T + a) hu (by omega)
      arm_end₁ := fun u hu => by
        change (root m).arm u (N - (i + T)) = _
        rw [(armJ u hu).1, refl u hu (i + T) (by omega), hx, Nat.cast_add]
      arm_end₂ := fun u hu => by
        change (root m).arm u (N - (i + T + a)) = _
        rw [(armJ u hu).2, refl u hu (i + T) (by omega), hx, Nat.cast_add]
      fixed_open := fun _ _ => by rw [sub_self, mul_zero]
      fixed_close := fun _ _ => by rw [sub_self, mul_zero]
      first := fun u hu => by rw [first u hu, sub_self, mul_zero]
      second := fun u hu => by
        have e : ∀ q : ℤ, q + ((t : ℤ) - (H + c : ℕ)) = q + t - (H + c : ℕ) := fun q => by ring
        rw [sh, e, e, second u hu, sub_self, mul_zero]
      tail := tail }

/-! ## Words with short items -/

/-- An individual entry longer than every positive item vanishes, including the two axes and the
positions off the domain. -/
theorem root_ent_long (m : Measured w H b c Fu) {L x j : ℕ}
    (short : ∀ a e, IsPositiveItem (SkewRestorationClock.Words.wordX F')
      (SkewRestorationClock.Words.wordY F') a e → e < span F' → e - a ≤ L)
    (hL : x + L < j) : (root m).ent x j = 0 := by
  change SkewExistenceAyb.cint (SkewExistenceAyb.ent (cM w.left w.span_left)) x ((N : ℤ) - j) = 0
  unfold SkewExistenceAyb.cint
  split_ifs with hc
  swap
  · rfl
  have hj : j ≤ N := by omega
  rw [Int.toNat_natCast, show ((N : ℤ) - j).toNat = N - j by omega]
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · rw [h0, ent_cM_row_zero]
  rcases eq_or_lt_of_le hj with h1 | h1
  · rw [h1, Nat.sub_self, ent_cM_col_zero]
  by_contra hne
  obtain ⟨a, e, ha, he, item, hlt⟩ :=
    exists_item_of_cM_ne_zero w.left w.span_left h0 (by omega) h1 hne
  have := short a e item hlt
  omega

/-- **The moving entries of grades `u ≥ b` vanish on words with short items**: if every positive
item of the word inside its span has width at most `b + H + c`. -/
theorem ent_long (m : Measured w H b c Fu) {u i I T t : ℕ} (hu : b ≤ u)
    (hI : I + (H + c) = i + t) (hT : H + c < T)
    (short : ∀ a e, IsPositiveItem (SkewRestorationClock.Words.wordX F')
      (SkewRestorationClock.Words.wordY F') a e → e < span F' → e - a ≤ b + (H + c)) :
    (root m).ent ((i : ℤ) - u) (i + T : ℕ) = 0
      ∧ (root m).ent I (((i + T : ℕ) : ℤ) + t - (H + c : ℕ) + u) = 0 := by
  constructor
  · by_cases h : u ≤ i
    · rw [show (i : ℤ) - u = (i - u : ℕ) by omega]
      exact root_ent_long m short (by omega)
    · unfold Board.ent SkewExistenceAyb.cint
      rw [ite_eq_right (by omega)]
  · rw [show ((i + T : ℕ) : ℤ) + t - (H + c : ℕ) + u = (I + T + u : ℕ) by omega]
    exact root_ent_long m short (by omega)

/-- The terms of grades `u ≥ b` of `eq:ordered` vanish at a placement on words with short items. -/
theorem arms_long (m : Measured w H b c Fu) {u i I T t : ℕ} (hu : b ≤ u) (htb : t ≤ b)
    (hI : I + (H + c) = i + t) (hT : H + c < T)
    (short : ∀ a e, IsPositiveItem (SkewRestorationClock.Words.wordX F')
      (SkewRestorationClock.Words.wordY F') a e → e < span F' → e - a ≤ b + (H + c)) :
    (root m).arms i T t I (i + T) u = 0 := by
  have z1 : (root m).ent ((t : ℤ) - T - u) t = 0 := by
    unfold Board.ent SkewExistenceAyb.cint
    rw [ite_eq_right (by omega)]
  have z2 : (root m).ent (((root m).l : ℤ) - t) (((root m).l : ℤ) - t + T + u) = 0 := by
    change (root m).ent ((N : ℤ) - t) ((N : ℤ) - t + T + u) = 0
    unfold Board.ent SkewExistenceAyb.cint
    rw [ite_eq_right (by change ¬(_ ∧ 0 ≤ (N : ℤ) - _); omega)]
  obtain ⟨z3, z4⟩ := ent_long m hu hI hT short
  change (root m).ent I (((i + T : ℕ) : ℤ) + t - (root m).e + u) = 0 at z4
  simp only [Board.arms, z1, z2, z3, z4, mul_zero, sub_zero, add_zero]

/-- **`eq:shifted-upper` for two words with short items**: `shifted_upper` with no hypothesis on
the grades `u ≥ b`. -/
theorem shifted_upper_short (m : Measured w H b c Fu) {a i I T t : ℕ} (hab : b ∣ a) (ht : 0 < t)
    (htb : t ≤ b) (hI : I + (H + c) = i + t) (hbI : b ≤ I) (hT : H + c < T)
    (hend : i + T + a + b ≤ N) (hN : 2 * b ≤ N)
    (exI : ¬b ∣ I) (exJ : ¬b ∣ (N - (i + T))) (exK : ¬b ∣ (N - t))
    (short : ∀ a e, IsPositiveItem (SkewRestorationClock.Words.wordX F')
      (SkewRestorationClock.Words.wordY F') a e → e < span F' → e - a ≤ b + (H + c)) :
    ∑ u ∈ Finset.range b,
      ((Fu u I + Fu u ((N - t : ℕ) : ZMod b))
          * ((root m).ent ((i : ℤ) - u) (i + T : ℕ)
            - (root m).ent (((i + a : ℕ) : ℤ) - u) (i + T + a : ℕ))
        - (Fu u ((N - (i + T) : ℕ) : ZMod b) + Fu u ((N - t : ℕ) : ZMod b))
          * ((root m).ent I (((i + T : ℕ) : ℤ) + t - (H + c : ℕ) + u)
            - (root m).ent (I + a : ℕ) (((i + T + a : ℕ) : ℤ) + t - (H + c : ℕ) + u))) = 0 := by
  refine shifted_upper m hab ht htb hI hbI hT hend hN exI exJ exK fun u hu _ => ?_
  have h1 := ent_long m (i := i) (I := I) (T := T) (t := t) hu hI hT short
  have h2 := ent_long m (i := i + a) (I := I + a) (T := T) (t := t) hu (by omega) hT short
  rw [show i + a + T = i + T + a by omega] at h2
  simp only [moving, h1.1, h1.2, h2.1, h2.2, mul_zero]

/-- The `tail` of `ofMeasured` on words with short items. -/
theorem tail_of_short (m : Measured w H b c Fu) {a i I T t : ℕ} (htb : t ≤ b)
    (hI : I + (H + c) = i + t) (hT : H + c < T)
    (short : ∀ a e, IsPositiveItem (SkewRestorationClock.Words.wordX F')
      (SkewRestorationClock.Words.wordY F') a e → e < span F' → e - a ≤ b + (H + c)) :
    ∑ u ∈ Finset.Ico b (N + (H + c) + 1),
      ((root m).arms i T t I (i + T) u - (root m).arms (i + a : ℕ) T t (I + a) (i + T + a) u)
        = 0 := by
  refine Finset.sum_eq_zero fun u hu => ?_
  have hu' := (Finset.mem_Ico.1 hu).1
  rw [arms_long m hu' htb hI hT short, show i + T + a = i + a + T by omega,
    arms_long m (i := i + a) hu' htb (by omega) hT short, sub_self]

end SkewExistenceAyb.TwoWords
