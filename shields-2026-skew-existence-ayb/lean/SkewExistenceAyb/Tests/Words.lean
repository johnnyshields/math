/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Interval
import SkewExistenceAyb.Tests.Window
import SkewExistenceAyb.Slab.ZeroLine

/-!
# `eq:nested-intervals` for a pair of words

`Δ T y` is the difference of the individual entries of the first word on `[y, y+T]` and
`[y+b, y+b+T]`.  The tests of `eq:nested-upper-law` are placed at the two starts in one coequal
pair, the turned tests in its rotation, and the zero-shift line comes from
`zero_line_of_words`.

* `ordered_of_pair`: `eq:nested-upper-law` at every start of the core.
* `upper_chain_of_words`: `eq:nested-intervals` for the two words.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing Finset

variable {l b d c K Tm q : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

/-- The difference of the individual entries at starts `b` apart. -/
noncomputable def diffE (h : Coequal F₀ G l) (b T y : ℕ) : HField :=
  cI h y (y + T) - cI h (y + b) (y + b + T)

/-- **`eq:nested-upper-law` from two placements `b` apart**, at every start of the core and every
positive reach. -/
theorem ordered_of_pair [NeZero b] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (arms : ∀ u i, (u < K → u < i ∧ i < l) →
      (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (FK : ∀ u, K ≤ u → ∀ r, F u r = 0) (hbK : b ≤ K) (θ : ℕ) {D : ℕ} (hD : D ∣ b) :
    Ordered θ hD l K (l + 1) F (diffE h b) := by
  intro T x r hT hx _ _
  have hx' := hx
  unfold Core at hx'
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  set s := upShift r with hs
  have s0 : 0 < s := Nat.succ_pos _
  have sb : s ≤ b := by
    have := ZMod.val_lt (r - 1)
    rw [hs, upShift]
    omega
  have sr : ((s : ℕ) : ZMod b) = r := cast_upShift r
  have shiftb : ∀ z : ℕ, ((z + b : ℕ) : ZMod b) = z := fun z => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have T0 : 0 < T := by omega
  have start : ∀ u, (h.board 0 hreach).arm u (x + s) = F u ((x : ZMod b) + r) := by
    intro u
    rw [arms _ _ (fun _ => by omega), Nat.cast_add, sr]
  have start₂ : ∀ u, (h.board 0 hreach).arm u (x + b + s) = F u ((x : ZMod b) + r) := by
    intro u
    rw [arms _ _ (fun _ => by omega), show x + b + s = x + s + b by omega, shiftb,
      Nat.cast_add, sr]
  have col : ∀ u, (h.board 0 hreach).arm u (l - s) = -F u (r + u) := by
    intro u
    rw [(h.board 0 hreach).arm_skew (i := l - s) (j := s + u)
        (by change l - s + (s + u) + 0 = l + u; omega),
      arms _ _ (fun _ => by omega), Nat.cast_add, sr]
  have end₁ : ∀ u, (h.board 0 hreach).arm u (l - (x + T)) = -F u ((x : ZMod b) + T + u) := by
    intro u
    rw [(h.board 0 hreach).arm_skew (i := l - (x + T)) (j := x + T + u)
        (by change l - (x + T) + (x + T + u) + 0 = l + u; omega),
      arms _ _ (fun _ => by omega), Nat.cast_add, Nat.cast_add]
  have end₂ : ∀ u, (h.board 0 hreach).arm u (l - (x + b + T))
      = -F u ((x : ZMod b) + T + u) := by
    intro u
    rw [(h.board 0 hreach).arm_skew (i := l - (x + b + T)) (j := x + b + T + u)
        (by change l - (x + b + T) + (x + b + T + u) + 0 = l + u; omega),
      arms _ _ (fun _ => by omega), show x + b + T + u = x + T + u + b by omega, shiftb,
      Nat.cast_add, Nat.cast_add]
  have key := nested_upper_law_of_words h hreach (x₁ := x) (x₂ := x + b) (T := T) (s := s)
    (U := l + 1) T0 s0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun u _ => by rw [start, start₂]) (fun u _ => by rw [end₁, end₂])
  refine Eq.trans (sum_congr rfl fun u _ => ?_) key
  by_cases hu : K ≤ u
  · rw [start, col, end₁, FK u hu, FK u hu, FK u hu]
    ring
  have e1 : (h.board 0 hreach).ent ((x : ℤ) - u) (x + T : ℕ)
      = cI h (x - u) (x - u + (T + u)) := by
    rw [show x - u + (T + u) = x + T by omega]
    exact board_ent_eq h hreach (by omega) rfl (by omega)
  have e2 : (h.board 0 hreach).ent (((x + b : ℕ) : ℤ) - u) (x + b + T : ℕ)
      = cI h (x - u + b) (x - u + b + (T + u)) := by
    rw [show x - u + b + (T + u) = x + b + T by omega]
    exact board_ent_eq h hreach (by omega) rfl (by omega)
  have e3 : (h.board 0 hreach).ent (x + s : ℕ) (((x + T : ℕ) : ℤ) + s - (0 : ℕ) + u)
      = cI h (x + s) (x + s + (T + u)) := by
    rw [show x + s + (T + u) = x + T + s + u by omega]
    exact board_ent_eq h hreach rfl (by push_cast; ring) (by omega)
  have e4 : (h.board 0 hreach).ent (x + b + s : ℕ) (((x + b + T : ℕ) : ℤ) + s - (0 : ℕ) + u)
      = cI h (x + s + b) (x + s + b + (T + u)) := by
    rw [show x + s + b + (T + u) = x + b + T + s + u by omega]
    exact board_ent_eq h hreach (by push_cast; ring) (by push_cast; ring) (by omega)
  rw [e1, e2, e3, e4, start, col, end₁]
  unfold diffE
  ring

/-- **`eq:nested-intervals` for a pair of words.**  If the individual entries of the first word on
`[y, y+T]` and `[y+b, y+b+T]` differ and `c mod d < T`, then the start lies on a step `D` and the
reach ends on `c mod D`.

The hypotheses on the words: the profiles are the lists `F` at proper positions (`periodic`,
`height`); at reach at least `b` an individual entry is aligned on `d` (`long`); the differences
vanish above the reach `Tm` (`big`); near each end an entry copies to its translate by `q`
(`left`, `right`); two actual cuts `A`, `C` (`cutA`, `cutC`); and two equal entries in the
exceptional progression at reaches `T ≤ c` (`twin`). -/
theorem upper_chain_of_words [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (height : ∀ u i, K ≤ u → (h.board 0 hreach).arm u i = 0)
    (FK : ∀ u, K ≤ u → ∀ r, F u r = 0) (hbK : b ≤ K)
    (long : ∀ y T : ℕ, b ≤ T → 0 < y → y + T < l → cI h y (y + T) ≠ 0 →
      (y : ZMod d) = 0 ∧ (T : ZMod d) = c)
    (hbTm : b ≤ Tm)
    (big : ∀ y T : ℕ, Tm < T → 0 < y → y + b + T < l → diffE h b T y = 0)
    (hq : b ∣ q) (hμq : b + K + 1 ≤ q) (hl : 2 * (b + K + 1) + q + Tm + b ≤ l)
    (left : ∀ y T : ℕ, 0 < T → T ≤ Tm → 0 < y → y < b + K + 1 + b → y + T < l →
      cI h y (y + T) = cI h (y + q) (y + q + T))
    (right : ∀ y T : ℕ, 0 < T → T ≤ Tm → y + T < l → l < y + T + (b + K + 1) + b → q ≤ y →
      cI h y (y + T) = cI h (y - q) (y - q + T))
    {A C : ℕ} (cutA : IsCut F₀ A) (cutC : IsCut F₀ C) (hA : (A : ZMod b) = 0)
    (hC : (C : ZMod b) = c) (hbA : b ≤ A) (hAC : A + c < C) (hCl : C + b ≤ l)
    (twin : ∀ T : ℕ, c % d < T → T ≤ c → T < b → 2 * (c % d) = d → (T : ZMod d) = c →
      ∃ y k, 0 < k ∧ 0 < y ∧ y + k * b + T < l ∧ (y : ZMod d) = c ∧
        cI h y (y + T) = cI h (y + k * b) (y + k * b + T))
    {D : ℕ} (hD : Grid c d F D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l)
    (hT : c % d < T) (hne : cI h y (y + T) ≠ cI h (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have arms : ∀ u i, (u < K → u < i ∧ i < l) →
      (h.board 0 hreach).arm u i = F u (i : ZMod b) := by
    intro u i hui
    by_cases hu : u < K
    · exact periodic u i (hui hu).1 (hui hu).2
    · rw [height u i (by omega), FK u (by omega)]
  have shiftb : ∀ z : ℕ, ((z + b : ℕ) : ZMod b) = z := fun z => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have bd : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdb
  -- the tests of the pair and of its rotation
  have hO : ∀ θ, Ordered θ (dvd_refl b) l K (l + 1) F (diffE h b) := fun θ =>
    ordered_of_pair h hreach arms FK hbK θ _
  have hO' : ∀ θ, Ordered θ (dvd_refl b) l K (l + 1) F (flip l b (diffE h b)) := by
    intro θ T x r hT hx h1 h2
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
    have rdiff : ∀ T z : ℕ, Valid l b T z → diffE h.rot b T z = -flip l b (diffE h b) T z := by
      intro T z hz
      unfold Valid at hz
      unfold flip diffE
      rw [rent z T (by omega), rent (z + b) T (by omega),
        show l - b - T - z + T = l - (z + b) by omega,
        show l - b - T - z + b = l - z - T by omega,
        show l - z - T + T = l - z by omega,
        show l - b - T - z = l - (z + b) - T by omega]
      ring
    have key := ordered_of_pair (F := fun u r => -F u r) (K := K) h.rot (reach_rot hreach)
      (fun u i hui => by rw [rarm, arms u i hui])
      (fun u hu r => by rw [FK u hu, neg_zero]) hbK θ (dvd_refl b) T x r hT hx h1 h2
    refine Eq.trans (sum_congr rfl fun u _ => ?_) key
    by_cases hu : K ≤ u
    · simp only [FK u hu, neg_zero, sub_self, add_zero, zero_mul]
    have hx2 := hx
    unfold Core at hx2
    have sb : upShift r ≤ b := by
      have := ZMod.val_lt (r - 1)
      unfold upShift
      omega
    have v1 : Valid l b (T + u) (x - u) := by
      unfold Valid
      omega
    have v2 : Valid l b (T + u) (x + upShift r) := by
      unfold Valid
      omega
    rw [rdiff _ _ v1, rdiff _ _ v2]
    ring
  -- every start has a representative in the core
  have rep : Represented l b K Tm (diffE h b) := by
    intro T z T0 hT hz
    unfold Valid at hz
    have qb : (q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq
    by_cases h1 : z < b + K + 1
    · refine ⟨z + q, by unfold Core; omega, by rw [Nat.cast_add, qb, add_zero], ?_⟩
      unfold diffE
      rw [left z T T0 hT hz.1 (by omega) (by omega),
        left (z + b) T T0 hT (by omega) (by omega) (by omega),
        show z + q + b = z + b + q by omega]
    by_cases h2 : z + T + b + (b + K + 1) ≤ l
    · exact ⟨z, ⟨by omega, h2⟩, rfl, rfl⟩
    refine ⟨z - q, by unfold Core; omega, by rw [Nat.cast_sub (by omega), qb, sub_zero], ?_⟩
    unfold diffE
    rw [right z T T0 hT (by omega) (by omega) (by omega),
      right (z + b) T T0 hT (by omega) (by omega) (by omega),
      show z + b - q = z - q + b by omega]
  -- aligned entries at long reach
  have row0 : ∀ p, cI h 0 p = 0 := fun p => ent_cM_row_zero _ _ _
  have col0 : ∀ x p, l ≤ p → cI h x p = 0 := fun x p hp => by
    unfold cI
    rw [show l - p = 0 by omega]
    exact ent_cM_col_zero _ _ _
  have priv : ∀ x T : ℕ, b ≤ T → (x : ZMod d) ≠ 0 → cI h x (x + T) = 0 := by
    intro x T hT hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · exact row0 _
    by_cases h1 : l ≤ x + T
    · exact col0 _ _ h1
    by_contra hc
    exact hx (long x T hT hx0 (by omega) hc).1
  have longd : ∀ T, b ≤ T → CompAt d c l b (diffE h b) T := by
    intro T hT z hz hne'
    unfold Valid at hz
    have e : ((z + b : ℕ) : ZMod d) = z := by rw [Nat.cast_add, bd, add_zero]
    by_cases h1 : cI h z (z + T) = 0
    · have h2 : cI h (z + b) (z + b + T) ≠ 0 := by
        intro h2
        exact hne' (by unfold diffE; rw [h1, h2, sub_zero])
      obtain ⟨a1, a2⟩ := long (z + b) T hT (by omega) (by omega) h2
      exact ⟨e ▸ a1, a2⟩
    · exact long z T hT hz.1 (by omega) h1
  -- the zero-shift line
  have hZ : Line (c % d) c l b K B (diffE h b) := by
    intro T x hT hTb ih hx hp hend
    have hx2 := hx
    unfold Core at hx2
    have yarm : ∀ p u : ℕ, p ≤ l → yI h (p + u) p = (h.board 0 hreach).arm u (p + u) := by
      intro p u hp
      change _ = armF (SkewExistenceAyb.ent h.xM) l 0 u (p + u)
      rw [armF, ite_eq_left (by omega), show l + u - 0 - (p + u) = l - p by omega]
      rfl
    have T0 : 0 < T := by omega
    have ends : ∀ u, yI h (x + T + u) (x + T) = yI h (x + b + T + u) (x + b + T) := by
      intro u
      rw [yarm _ _ (by omega), yarm _ _ (by omega), arms _ _ (fun _ => by omega),
        arms _ _ (fun _ => by omega), show x + b + T + u = x + T + u + b by omega, shiftb]
    have starts : ∀ s, s ≤ x → s ≤ x + b → yI h x (x - s) = yI h (x + b) (x + b - s) := by
      intro s hs hs'
      have e1 := yarm (x - s) s (by omega)
      have e2 := yarm (x + b - s) s (by omega)
      rw [Nat.sub_add_cancel hs] at e1
      rw [Nat.sub_add_cancel hs'] at e2
      rw [e1, e2, arms _ _ (fun _ => by omega), arms _ _ (fun _ => by omega), shiftb]
    have xb : ((x + b : ℕ) : ZMod d) = x := by rw [Nat.cast_add, bd, add_zero]
    have longC : ∀ s, 0 < s → cI h x (x + T + s) = cI h (x + b) (x + b + T + s) := by
      intro s hs
      rw [Nat.add_assoc x T s, Nat.add_assoc (x + b) T s]
      by_cases hs' : b ≤ T + s
      · rw [priv _ _ hs' hp, priv _ _ hs' (by rwa [xb])]
      have hv : Valid l b (T + s) x := by
        unfold Valid
        omega
      exact sub_eq_zero.1 ((ih _ (by omega)).zero hv (Or.inl hp))
    have longO : ∀ s, 0 < s → cI h (x - s) (x + T) = cI h (x + b - s) (x + b + T) := by
      intro s hs
      by_cases hs' : b ≤ T + s
      · have zero : ∀ z : ℕ, ((z + T : ℕ) : ZMod d) = (x : ZMod d) + T → z + T < l →
            s ≤ z → cI h (z - s) (z + T) = 0 := by
          intro z ez hz hsz
          rcases Nat.eq_zero_or_pos (z - s) with e0 | e0
          · rw [e0, row0]
          by_contra hc
          rw [show z + T = z - s + (T + s) by omega] at hc
          have a := long (z - s) (T + s) hs' e0 (by omega) hc
          apply hend
          rw [← ez, show z + T = z - s + (T + s) by omega, Nat.cast_add, a.1, a.2, zero_add]
        have e1 : cI h (x - s) (x + T) = 0 := by
          by_cases h1 : s ≤ x
          · exact zero x (by rw [Nat.cast_add]) (by omega) h1
          · rw [show x - s = 0 by omega, row0]
        have e2 : cI h (x + b - s) (x + b + T) = 0 := by
          by_cases h1 : s ≤ x + b
          · exact zero (x + b) (by rw [Nat.cast_add, xb]) (by omega) h1
          · rw [show x + b - s = 0 by omega, row0]
        rw [e1, e2]
      have a1 : x + T = x - s + (T + s) := by omega
      have a2 : x + b - s = x - s + b := by omega
      have a3 : x + b + T = x - s + b + (T + s) := by omega
      rw [a1, a2, a3]
      have hv : Valid l b (T + s) (x - s) := by
        unfold Valid
        omega
      refine sub_eq_zero.1 ((ih _ (by omega)).zero hv (Or.inr ?_))
      have er : ((x - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
        ring
      rwa [er]
    have key := zero_line_of_words h hreach (x := x) (x' := x + b) T0 (by omega) (by omega)
      ends starts longC longO
    have d0 : yI h x x = B x := by
      have e := yarm x 0 (by omega)
      rw [Nat.add_zero] at e
      rw [e, arms _ _ (fun _ => by omega), L.leading, map_natCast]
    have dT : yI h (x + T) (x + T) = -B ((c : ZMod d) - T - x) := by
      have e := yarm (x + T) 0 (by omega)
      rw [Nat.add_zero] at e
      rw [e, arms _ _ (fun _ => by omega), L.leading, map_natCast, Nat.cast_add, sub_sub,
        add_comm (T : ZMod d), L.refl, neg_neg]
    rw [d0, dT] at key
    unfold diffE
    linear_combination key
  -- the descent at `d`
  have base : ∀ T, c % d < T → CompAt d c l b (diffE h b) T := by
    intro T hT
    refine compared_interval (U := l + 1) L hdb' (by omega) FK hlc (by omega)
      (fun T x r a1 a2 a3 a4 => ?_) (fun T x r a1 a2 a3 a4 => ?_) hZ
      (fun T z h0 hT' hz => rep T z h0 (by omega) hz) longd (fun T y => cI h y (y + T))
      (fun _ _ _ => rfl) (fun T h1 h2 h3 h4 => ?_) T hT
    · refine hO (c % d) T x r a1 a2 (fun e => a3 ?_) (fun e => a4 ?_)
      · have := congrArg (ZMod.castHom hdb (ZMod d)) e
        rwa [map_natCast, map_zero] at this
      · have := congrArg (ZMod.castHom hdb (ZMod d)) e
        rwa [ZMod.castHom_self, RingHom.id_apply, map_add, map_natCast, map_zero] at this
    · refine hO' (c % d) T x r a1 a2 (fun e => a3 ?_) (fun e => a4 ?_)
      · have := congrArg (ZMod.castHom hdb (ZMod d)) e
        rwa [map_natCast, map_zero] at this
      · have := congrArg (ZMod.castHom hdb (ZMod d)) e
        rwa [ZMod.castHom_self, RingHom.id_apply, map_add, map_natCast, map_zero] at this
    by_cases hcT : T ≤ c
    · exact twin T h1 hcT h2 h3 h4
    -- above `c` the two entries vanish across the actual cuts
    have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hρ := Nat.mod_lt c hd0
    have ρc : ((c % d : ℕ) : ZMod d) = c := ZMod.natCast_mod c d
    have twoρ : (c : ZMod d) + c = 0 := by
      rw [← ρc, ← Nat.cast_add, ← two_mul, h3, ZMod.natCast_self]
    have hTc : c + d ≤ T := by
      have m : c ≡ T [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h4.symm
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 m)
      omega
    have hρc : c % d ≤ c := Nat.mod_le _ _
    have hdvd : b ∣ C - c - A := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hA, hC, sub_self, sub_zero]
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by
      rw [e, mul_zero] at hk
      omega
    have e1 : A - c % d + k * b = C - c - c % d := by
      rw [mul_comm]
      omega
    refine ⟨A - c % d, k, hk0, by omega, by omega, ?_, ?_⟩
    · have dA : (A : ZMod d) = 0 := by
        have := congrArg (ZMod.castHom hdb (ZMod d)) hA
        rwa [map_natCast, map_zero] at this
      rw [Nat.cast_sub (by omega), dA, ρc]
      linear_combination -twoρ
    · have z : ∀ (c' y : ℕ), IsCut F₀ c' → y ≤ c' → c' < y + T → y + T ≤ l →
          cI h y (y + T) = 0 := fun c' y hc' a1 a2 a3 =>
        cM_eq_zero_of_cut h.left h.span_left hc' a1 a2 a3
      rw [e1, z A _ cutA (by omega) (by omega) (by omega),
        z C _ cutC (by omega) (by omega) (by omega)]
  -- the growth
  have refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w := by
    intro i hi w
    set j := b + K + 1 + (w - ((b + K + 1 : ℕ) : ZMod b)).val with hj
    have j1 : b + K + 1 ≤ j := Nat.le_add_right _ _
    have j2 : j < b + K + 1 + b := Nat.add_lt_add_left (ZMod.val_lt _) _
    have jw : (j : ZMod b) = w := by
      rw [hj, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have e := (h.board 0 hreach).arm_skew (u := i) (i := l + i - j) (j := j)
      (by change l + i - j + j + 0 = l + i; omega)
    rw [arms _ _ (fun _ => by omega), arms _ _ (fun _ => by omega),
      Nat.cast_sub (by omega), Nat.cast_add, hlc, jw] at e
    exact e
  refine confined_interval (U := l + 1) (Tm := Tm) (hdb := hdb) (by omega) hbK FK hlc
    (hO _) (hO' _) refl base (fun T z hT' hz => big z T hT' hz.1 hz.2) rep hD T y hT
    ⟨hy, hyl⟩ (sub_ne_zero.2 hne)

end SkewExistenceAyb.Tests
