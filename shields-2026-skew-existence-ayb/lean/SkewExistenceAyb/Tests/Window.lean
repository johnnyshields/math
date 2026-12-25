/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Assembly

/-!
# The tests of `prop:upper-chain` on a periodic pair of words

One coequal pair `F₀, G` of span `l` with `l = c` mod `b`, whose profiles are `b`-periodic at
proper positions and vanish from height `K`, and whose individual entries are `M`-periodic at
proper positions and vanish at reach above `Tm`.  Every test of `eq:nested-upper-law` and every
zero-shift test is then placed at two starts `b` apart, the turned tests in the rotated pair, and
`eq:nested-intervals` holds for the differences of the individual entries `b` apart.

* `ordered_of_window`: every test of `eq:nested-upper-law` from two placements.
* `upper_chain_of_periodic`: `eq:nested-intervals` for the two words.

**Differs from the paper's route.**  The words are assumed periodic on the whole proper range; the
paper reads each placement in the smallest item containing the derivative sites.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing Finset

variable {l b M d c K Tm : ℕ} {F₀ G : Diagram} {hbM : b ∣ M} {F : ℕ → ZMod b → HField}

/-- The individual entry of the first word on a natural interval, read in its domain. -/
lemma board_ent_eq (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0) {y z : ℕ} {s t : ℤ}
    (hs : s = y) (ht : t = z) (hz : z ≤ l) : (h.board 0 hreach).ent s t = cI h y z := by
  subst hs ht
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) y ((l : ℤ) - z) = _
  rw [cint, ite_eq_left (by omega)]
  unfold cI
  rw [show ((y : ℤ)).toNat = y from Int.toNat_natCast y,
    show ((l : ℤ) - z).toNat = l - z by omega]

/-- The representative of a residue in `[L, L + M)`. -/
def rep (L : ℕ) (x : ZMod M) : ℕ := L + (x - (L : ZMod M)).val

lemma cast_rep [NeZero M] (L : ℕ) (x : ZMod M) : ((rep L x : ℕ) : ZMod M) = x := by
  unfold rep
  rw [Nat.cast_add, ZMod.natCast_zmod_val]
  ring

lemma rep_lt [NeZero M] (L : ℕ) (x : ZMod M) : rep L x < L + M :=
  Nat.add_lt_add_left (ZMod.val_lt _) L

/-- **Every test of `eq:nested-upper-law` from two placements `b` apart**: profiles equal to the
lists `F` at proper positions, `D` the differences of the individual entries `b` apart. -/
theorem ordered_of_window [NeZero b] [NeZero M] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (D : ℕ → ZMod M → HField)
    (arms : ∀ u i, (u < K → u < i ∧ i < l) →
      (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (FK : ∀ u, K ≤ u → ∀ r, F u r = 0)
    (rd : ∀ T y : ℕ, 0 < T → 1 ≤ y → y + b + T < l →
      D T (y : ZMod M) = cI h y (y + T) - cI h (y + b) (y + b + T))
    (Dbig : ∀ T, Tm < T → ∀ x, D T x = 0)
    (hl : 2 * K + 2 * Tm + M + 2 * b + 2 ≤ l)
    (T : ℕ) (x : ZMod M) (r : ZMod b) (hT : 0 < T) :
    ∑ u ∈ range (l + 1),
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * D (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T + u) + F u (r + u))
          * D (T + u) (x + (upShift r : ZMod M))) = 0 := by
  by_cases hbig : Tm < T
  · exact sum_eq_zero fun u _ => by
      rw [Dbig _ (by omega), Dbig _ (by omega), mul_zero, mul_zero, add_zero]
  set a := rep (K + Tm + 1) x with ha
  have a1 : K + Tm + 1 ≤ a := Nat.le_add_right _ _
  have a2 : a < K + Tm + 1 + M := rep_lt _ _
  have aM : ((a : ℕ) : ZMod M) = x := cast_rep _ _
  have ab : ((a : ℕ) : ZMod b) = ZMod.castHom hbM (ZMod b) x := by
    rw [← aM, map_natCast]
  set t := upShift r with ht
  have t0 : 0 < t := Nat.succ_pos _
  have tb : t ≤ b := by
    have := ZMod.val_lt (r - 1)
    rw [ht, upShift]
    omega
  have tr : ((t : ℕ) : ZMod b) = r := cast_upShift r
  have W : WordTest h hreach hbM F (l + 1) D T x r a (a + b) := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · intro u _
      rw [← ht, arms _ _ (fun _ => by omega), Nat.cast_add, ab, tr]
    · intro u _
      rw [← ht, arms _ _ (fun _ => by omega), Nat.cast_add, Nat.cast_add, ab, tr,
        ZMod.natCast_self, add_zero]
    · intro u _
      rw [← ht, (h.board 0 hreach).arm_skew (i := l - t) (j := t + u)
          (by change l - t + (t + u) + 0 = l + u; omega),
        arms _ _ (fun _ => by omega), Nat.cast_add, tr]
    · intro u _
      rw [(h.board 0 hreach).arm_skew (i := l - (a + T)) (j := a + T + u)
          (by change l - (a + T) + (a + T + u) + 0 = l + u; omega),
        arms _ _ (fun _ => by omega), Nat.cast_add, Nat.cast_add, ab]
    · intro u _
      rw [(h.board 0 hreach).arm_skew (i := l - (a + b + T)) (j := a + b + T + u)
          (by change l - (a + b + T) + (a + b + T + u) + 0 = l + u; omega),
        arms _ _ (fun _ => by omega), Nat.cast_add, Nat.cast_add, Nat.cast_add, ab,
        ZMod.natCast_self, add_zero]
    · intro u _
      by_cases hu : K ≤ u
      · rw [FK u hu, FK u hu, sub_zero, zero_mul]
      have e1 : (h.board 0 hreach).ent ((a : ℤ) - u) (a + T : ℕ)
          = cI h (a - u) (a - u + (T + u)) := by
        rw [show a - u + (T + u) = a + T by omega]
        exact board_ent_eq h hreach (by omega) rfl (by omega)
      have e2 : (h.board 0 hreach).ent (((a + b : ℕ) : ℤ) - u) (a + b + T : ℕ)
          = cI h (a - u + b) (a - u + b + (T + u)) := by
        rw [show a - u + b + (T + u) = a + b + T by omega]
        exact board_ent_eq h hreach (by omega) rfl (by omega)
      have e3 : x - (u : ZMod M) = ((a - u : ℕ) : ZMod M) := by
        rw [Nat.cast_sub (by omega), aM]
      rw [e1, e2, e3, rd _ _ (by omega) (by omega) (by omega), sub_self, mul_zero]
    · intro u _
      by_cases hu : K ≤ u
      · rw [FK u hu, FK u hu, add_zero, zero_mul]
      rw [← ht]
      have e1 : (h.board 0 hreach).ent (a + t : ℕ) (a + T + t + u)
          = cI h (a + t) (a + t + (T + u)) := by
        rw [show a + t + (T + u) = a + T + t + u by omega]
        exact board_ent_eq h hreach rfl (by push_cast; ring) (by omega)
      have e2 : (h.board 0 hreach).ent (a + b + t : ℕ) ((a + b : ℕ) + T + t + u)
          = cI h (a + t + b) (a + t + b + (T + u)) := by
        rw [show a + t + b + (T + u) = a + b + T + t + u by omega]
        exact board_ent_eq h hreach (by push_cast; ring) (by push_cast; ring) (by omega)
      have e3 : x + (t : ZMod M) = ((a + t : ℕ) : ZMod M) := by
        rw [Nat.cast_add, aM]
      rw [e1, e2, e3, rd _ _ (by omega) (by omega) (by omega), sub_self, mul_zero]
  exact (placement0_of_wordTest hT W).identity

/-- Individual entries `M`-periodic at proper positions agree at congruent starts. -/
lemma entry_congr (h : Coequal F₀ G l)
    (per : ∀ y T : ℕ, 0 < y → 0 < T → y + M + T < l →
      cI h (y + M) (y + M + T) = cI h y (y + T))
    {y z T : ℕ} (hT : 0 < T) (hy : 0 < y) (hz : 0 < z) (hyl : y + T < l) (hzl : z + T < l)
    (e : (y : ZMod M) = z) : cI h y (y + T) = cI h z (z + T) := by
  wlog hyz : y ≤ z generalizing y z
  · exact (this hz hy hzl hyl e.symm (by omega)).symm
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hyz).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 e)
  obtain rfl : z = y + M * k := by omega
  clear hk e hyz hz
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hzl ⊢
    rw [per _ _ (by omega) hT hzl]
    exact ih (by omega)

/-- **`eq:nested-intervals` for a periodic pair of words.**  The two cyclic identities of
`upper_chain_confined` are derived from placements of the tests in the pair and in its rotation:
if the individual entries at two starts `b` apart differ at a reach above `c mod d`, the start
lies on a step `D` and the reach ends on `c mod D`.  `F` is the list of profiles (`periodic`,
`height`), `per` and `wide` concern the individual entries of the first word. -/
theorem upper_chain_of_periodic [NeZero d] [NeZero b] [NeZero M] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hbM : b ∣ M)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (height : ∀ u i, K ≤ u → (h.board 0 hreach).arm u i = 0)
    (FK : ∀ u, K ≤ u → ∀ r, F u r = 0)
    (per : ∀ y T : ℕ, 0 < y → 0 < T → y + M + T < l →
      cI h (y + M) (y + M + T) = cI h y (y + T))
    (wide : ∀ y T : ℕ, Tm < T → cI h y (y + T) = 0)
    (hl : 2 * K + 2 * Tm + M + 2 * b + 2 ≤ l)
    {D : ℕ} (hD : Grid c d F D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l)
    (hT : c % d < T) (hne : cI h y (y + T) ≠ cI h (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧
        (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have arms : ∀ u i, (u < K → u < i ∧ i < l) →
      (h.board 0 hreach).arm u i = F u (i : ZMod b) := by
    intro u i hui
    by_cases hu : u < K
    · exact periodic u i (hui hu).1 (hui hu).2
    · rw [height u i (by omega), FK u (by omega)]
  -- the individual entries as a cyclic family
  set E : ℕ → ZMod M → HField := fun T x =>
    cI h (rep (K + Tm + 1) x) (rep (K + Tm + 1) x + T) with hE
  set Δ : ℕ → ZMod M → HField := fun T x => E T x - E T (x + b) with hΔ
  have Eat : ∀ T z : ℕ, 0 < T → 0 < z → z + T < l → E T (z : ZMod M) = cI h z (z + T) := by
    intro T z hT0 hz hzl
    by_cases hb : Tm < T
    · rw [wide z T hb]
      exact wide _ T hb
    have a2 : rep (K + Tm + 1) (z : ZMod M) < K + Tm + 1 + M := rep_lt _ _
    have a1 : K + Tm + 1 ≤ rep (K + Tm + 1) (z : ZMod M) := Nat.le_add_right _ _
    exact entry_congr h per hT0 (by omega) hz (by omega) hzl (cast_rep _ _)
  have rd : ∀ T z : ℕ, 0 < T → 1 ≤ z → z + b + T < l →
      Δ T (z : ZMod M) = cI h z (z + T) - cI h (z + b) (z + b + T) := by
    intro T z hT0 hz hzl
    simp only [hΔ]
    rw [← Nat.cast_add, Eat T z hT0 hz (by omega), Eat T (z + b) hT0 (by omega) hzl]
  have Δbig : ∀ T, Tm < T → ∀ x, Δ T x = 0 := by
    intro T hb x
    simp only [hΔ, hE]
    rw [wide _ T hb, wide _ T hb, sub_self]
  set κ : ZMod M := ((l - b : ℕ) : ZMod M) with hκ
  have hκc : ZMod.castHom hbM (ZMod b) κ = c := by
    rw [hκ, map_natCast, Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero, hlc]
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  -- the tests of the pair
  have hO : OrderedZero (c % d) (dvd_refl b) hbM F (l + 1) Δ := fun T x r hT _ _ =>
    ordered_of_window h hreach Δ arms FK rd Δbig hl T x r (by omega)
  -- the turned tests, placed in the rotated pair
  have hO' : OrderedZero (c % d) (dvd_refl b) hbM F (l + 1) (turned κ Δ) := by
    intro T x r hT _ _
    have rarm : ∀ u i, (h.rot.board 0 (reach_rot hreach)).arm u i
        = -(h.board 0 hreach).arm u i := by
      intro u i
      change armF (SkewExistenceAyb.ent h.rot.xM) l 0 u i
        = -armF (SkewExistenceAyb.ent h.xM) l 0 u i
      unfold armF
      split_ifs
      · rw [h.ent_rot]
      · rw [neg_zero]
    have rent : ∀ z T : ℕ, z + T ≤ l → cI h.rot z (z + T) = cI h (l - z - T) (l - z) := by
      intro z T hz
      rw [← board_ent_eq h.rot (reach_rot hreach) (s := z) (t := (z + T : ℕ)) rfl rfl hz,
        ent_board_rot]
      exact board_ent_eq h hreach (by omega) (by omega) (by omega)
    have key := ordered_of_window (F := fun u r => -F u r) (K := K) (Tm := Tm) (hbM := hbM)
      h.rot (reach_rot hreach) (fun T x => -turned κ Δ T x)
      (fun u i hui => by rw [rarm, arms u i hui])
      (fun u hu r => by rw [FK u hu, neg_zero])
      (fun T z hT0 hz hzl => by
        have e : κ - (z : ZMod M) - (T : ZMod M) = ((l - b - z - T : ℕ) : ZMod M) := by
          rw [hκ, Nat.cast_sub (show T ≤ l - b - z by omega),
            Nat.cast_sub (show z ≤ l - b by omega)]
        unfold turned
        rw [e, rd _ _ hT0 (by omega) (by omega), rent z T (by omega), rent (z + b) T (by omega),
          show l - b - z - T + T = l - (z + b) by omega,
          show l - b - z - T + b = l - z - T by omega,
          show l - z - T + T = l - z by omega,
          show l - b - z - T = l - (z + b) - T by omega]
        ring)
      (fun T hb x => by
        unfold turned
        rw [Δbig T hb, neg_zero]) hl T x r (by omega)
    refine Eq.trans (sum_congr rfl fun u _ => ?_) key
    ring
  -- the zero-shift line
  have hZ : ZeroLine (c % d) hdb hbM B c Δ := by
    intro T x hT ih hx hx'
    by_cases hb : Tm < T
    · rw [Δbig T hb, mul_zero]
    set a := rep (K + Tm + 1) x with ha
    have a1 : K + Tm + 1 ≤ a := Nat.le_add_right _ _
    have a2 : a < K + Tm + 1 + M := rep_lt _ _
    have aM : ((a : ℕ) : ZMod M) = x := cast_rep _ _
    have ab : ((a : ℕ) : ZMod b) = ZMod.castHom hbM (ZMod b) x := by
      rw [← aM, map_natCast]
    have yarm : ∀ p u : ℕ, p ≤ l → yI h (p + u) p = (h.board 0 hreach).arm u (p + u) := by
      intro p u hp
      change _ = armF (SkewExistenceAyb.ent h.xM) l 0 u (p + u)
      rw [armF, ite_eq_left (by omega), show l + u - 0 - (p + u) = l - p by omega]
      rfl
    have T0 : 0 < T := by omega
    have shiftb : ∀ z : ℕ, ((z + b : ℕ) : ZMod b) = z := fun z => by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    have ends : ∀ u, yI h (a + T + u) (a + T) = yI h (a + b + T + u) (a + b + T) := by
      intro u
      rw [yarm _ _ (by omega), yarm _ _ (by omega), arms _ _ (fun _ => by omega),
        arms _ _ (fun _ => by omega),
        show a + b + T + u = a + T + u + b by omega, shiftb]
    have starts : ∀ s, s ≤ a → s ≤ a + b → yI h a (a - s) = yI h (a + b) (a + b - s) := by
      intro s hs hs'
      have e1 := yarm (a - s) s (by omega)
      have e2 := yarm (a + b - s) s (by omega)
      rw [Nat.sub_add_cancel hs] at e1
      rw [Nat.sub_add_cancel hs'] at e2
      rw [e1, e2, arms _ _ (fun _ => by omega), arms _ _ (fun _ => by omega), shiftb]
    have longC : ∀ s, 0 < s → cI h a (a + T + s) = cI h (a + b) (a + b + T + s) := by
      intro s hs
      rw [Nat.add_assoc a T s, Nat.add_assoc (a + b) T s]
      by_cases hs' : Tm < T + s
      · rw [wide _ _ hs', wide _ _ hs']
      have z : Δ (T + s) x = 0 := eq_zero_of_compared (ih _ (by omega)) x (Or.inl hx)
      rw [← aM, rd _ _ (by omega) (by omega) (by omega)] at z
      exact sub_eq_zero.1 z
    have longO : ∀ s, 0 < s → cI h (a - s) (a + T) = cI h (a + b - s) (a + b + T) := by
      intro s hs
      have row0 : ∀ p, cI h 0 p = 0 := fun p => ent_cM_row_zero _ _ _
      by_cases h1 : s < a
      · have e1 : a + T = a - s + (T + s) := by omega
        have e2 : a + b - s = a - s + b := by omega
        have e3 : a + b + T = a - s + b + (T + s) := by omega
        rw [e1, e2, e3]
        have z : Δ (T + s) ((a - s : ℕ) : ZMod M) = 0 := by
          refine eq_zero_of_compared (ih _ (by omega)) _ (Or.inr ?_)
          have er : res hdb hbM ((a - s : ℕ) : ZMod M) + ((T + s : ℕ) : ZMod d)
              = res hdb hbM x + (T : ZMod d) := by
            unfold res
            rw [Nat.cast_sub h1.le, map_sub, map_sub, aM, map_natCast, map_natCast,
              Nat.cast_add]
            ring
          rwa [er]
        rw [rd _ _ (by omega) (by omega) (by omega)] at z
        exact sub_eq_zero.1 z
      rw [show a - s = 0 by omega, row0]
      by_cases h2 : s < a + b
      · rw [show a + b + T = a + b - s + (T + s) by omega, wide _ _ (by omega)]
      · rw [show a + b - s = 0 by omega, row0]
    have key := zero_line_of_words h hreach (x := a) (x' := a + b) T0 (by omega) (by omega)
      ends starts longC longO
    have d0 : yI h a a = B (res hdb hbM x) := by
      have e := yarm a 0 (by omega)
      rw [Nat.add_zero] at e
      rw [e, arms _ _ (fun _ => by omega), L.leading, ab]
      rfl
    have dT : yI h (a + T) (a + T) = -B ((c : ZMod d) - T - res hdb hbM x) := by
      have e := yarm (a + T) 0 (by omega)
      rw [Nat.add_zero] at e
      have er : ZMod.castHom hdb (ZMod d) (ZMod.castHom hbM (ZMod b) x + (T : ZMod b))
          = res hdb hbM x + (T : ZMod d) := by
        unfold res
        rw [map_add, map_natCast (ZMod.castHom hdb (ZMod d)) T]
      rw [e, arms _ _ (fun _ => by omega), L.leading, Nat.cast_add, ab, er, sub_sub,
        add_comm (T : ZMod d), L.refl, neg_neg]
    have dΔ : Δ T x = cI h a (a + T) - cI h (a + b) (a + b + T) := by
      rw [← aM]
      exact rd _ _ T0 (by omega) (by omega)
    rw [d0, dT, ← dΔ] at key
    linear_combination key
  -- its turned form is the line itself at the reflected start
  have hZ' : ZeroLine (c % d) hdb hbM B c (turned κ Δ) := by
    intro T x hT ih hx hx'
    have hκd : res hdb hbM κ = c := by
      unfold res
      rw [hκc, map_natCast]
    have rw' : res hdb hbM (κ - x - T) = c - res hdb hbM x - T := by
      rw [← hκd]
      unfold res
      rw [map_sub, map_sub, map_sub, map_sub, map_natCast (ZMod.castHom hbM (ZMod b)) T,
        map_natCast (ZMod.castHom hdb (ZMod d)) T]
    have ih' : ∀ T', T < T' → Compared hdb hbM c Δ T' := by
      intro T' hT' z hz
      have e : turned κ Δ T' (κ - z - T') = Δ T' z := by
        unfold turned
        congr 1
        ring
      obtain ⟨h1, h2⟩ := ih T' hT' (κ - z - T') (by rwa [e])
      have er : res hdb hbM (κ - z - T') = c - res hdb hbM z - T' := by
        rw [← hκd]
        unfold res
        rw [map_sub, map_sub, map_sub, map_sub, map_natCast (ZMod.castHom hbM (ZMod b)) T',
          map_natCast (ZMod.castHom hdb (ZMod d)) T']
      rw [er] at h1 h2
      exact ⟨by linear_combination -h2, by linear_combination -h1⟩
    have key := hZ T (κ - x - T) hT ih'
      (by
        rw [rw']
        exact fun e => hx' (by linear_combination -e))
      (by
        rw [rw']
        exact fun e => hx (by linear_combination -e))
    rw [rw', show (c : ZMod d) - T - (c - res hdb hbM x - T) = res hdb hbM x by ring,
      show (c : ZMod d) - res hdb hbM x - T = c - T - res hdb hbM x by ring] at key
    unfold turned
    linear_combination -key
  have refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w := by
    intro i _ w
    by_cases hi : K ≤ i
    · rw [FK i hi, FK i hi, neg_zero]
    set j := rep (M := b) (K + 1) w with hj
    have j1 : K + 1 ≤ j := Nat.le_add_right _ _
    have j2 : j < K + 1 + b := rep_lt _ _
    have jw : (j : ZMod b) = w := cast_rep _ _
    have e := (h.board 0 hreach).arm_skew (u := i) (i := l + i - j) (j := j)
      (by change l + i - j + j + 0 = l + i; omega)
    rw [arms _ _ (fun _ => by omega), arms _ _ (fun _ => by omega),
      Nat.cast_sub (by omega), Nat.cast_add, hlc, jw] at e
    exact e
  have diff : ∃ E' : ℕ → ZMod M → HField, ∀ T x, Δ T x = E' T (x + b) - E' T x :=
    ⟨fun T x => -E T x, fun T x => by simp only [hΔ]; ring⟩
  have res0 : ∀ (n : ℕ) (hn : n ∣ b), res hn hbM (y : ZMod M) = (y : ZMod n) := by
    intro n hn
    unfold res
    rw [map_natCast, map_natCast]
  have hΔne : Δ T (y : ZMod M) ≠ 0 := by
    rw [rd T y (by omega) hy hyl]
    exact sub_ne_zero.2 hne
  rcases upper_chain_confined (hbM := hbM) L (U := l + 1) (by omega) hdb' hκc hO hO' hZ hZ' refl
      ⟨Tm, Δbig⟩ diff hD T y hT hΔne with ⟨D', hD', g, dvd, eT, ey⟩ | ⟨lt, hDb, ey, eT⟩
  · exact Or.inl ⟨D', hD', g, dvd, eT, by rwa [res0] at ey⟩
  · exact Or.inr ⟨lt, hDb, by rwa [res0] at ey, eT⟩

end SkewExistenceAyb.Tests
