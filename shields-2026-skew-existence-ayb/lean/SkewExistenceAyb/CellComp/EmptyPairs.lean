/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellComp.EmptyLong
import SkewExistenceAyb.Departures.EmptyColors

/-!
# Adjacent physical cells at empty width

In the smallest domain containing two adjacent cells, a wider item meeting either one must
end or start at the intervening grid. Thus its terminal or initial private square is the
individually transported square, even below the diagonal. The walls and both squares are
read on the same physical board for `eq:delayed-row` and the zero-delay test.
-/

namespace SkewExistenceAyb.CellComp

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.FullDiagonal

variable {A B D D' : Diagram} {N b d a l : ℕ} [NeZero b] [NeZero d]
  {h : Coequal A B N} {Φ : ℕ → ZMod b → HField} {B₀ : ZMod d → HField}

omit [NeZero b] in
private theorem domain_domC (S : Domain h 0 b Φ a l D D') {T : ℕ} {y : ℤ}
    (T0 : 0 < T) (fit : FullDiagonal.Valid l T y) :
    domC b l D S.pair.left T y = domC b N A h.left T ((a : ℤ) + y) := by
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le fit.1
  have sf := S.fit
  have pq : p + T ≤ l := by have := fit.2; omega
  unfold domC
  rw [ite_eq_left (by omega), ite_eq_left (by omega), Int.toNat_natCast,
    show ((a : ℤ) + p).toNat = a + p by omega,
    show a + p + T = a + (p + T) by omega]
  exact (S.inside p (p + T) (by omega) pq).symm

omit [NeZero b] in
/-- Strict stationarity, including the padded contacts, restricts to a domain. For an
exterior test, strict stationarity on the root compares it with the congruent root pad. -/
theorem empty_domain_strict (S : Domain h 0 b Φ a l D D') (bN : b ∣ N)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T) :
    ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) l (domC b l D S.pair.left) T := by
  intro T t0 tb y y' v v' e off
  have sf := S.fit
  have Az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_offset
  have Lz : (l : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have cast (z : ℤ) : (((a : ℤ) + z : ℤ) : ZMod b) = z := by
    rw [Int.cast_add, Int.cast_natCast, Az, zero_add]
  have lifted (z : ℤ) (v : Cut.Valid l T z)
      (off : (ZMod.castHom (dvd_refl b) (ZMod b) (z : ZMod b)) ≠ 0 ∨
        (ZMod.castHom (dvd_refl b) (ZMod b) (z : ZMod b)) + T ≠ 0) :
      domC b l D S.pair.left T z = domC b N A h.left T ((a : ℤ) + z) := by
    by_cases fit : FullDiagonal.Valid l T z
    · exact domain_domC S (by omega) fit
    have localZero : domC b l D S.pair.left T z = 0 := ite_eq_right fit
    rcases v with ⟨vlo, vhi⟩
    have vabs : Cut.Valid N T ((a : ℤ) + z) := ⟨by omega, by omega⟩
    have off' : (ZMod.castHom (dvd_refl b) (ZMod b) (((a : ℤ) + z : ℤ) : ZMod b)) ≠ 0 ∨
        (ZMod.castHom (dvd_refl b) (ZMod b) (((a : ℤ) + z : ℤ) : ZMod b)) + T ≠ 0 := by
      rwa [cast]
    rw [localZero]
    by_cases neg : z < 0
    · rw [P T t0 tb _ z vabs ⟨vlo, by omega⟩ (cast z) off']
      exact (ite_eq_right (by omega)).symm
    · have past : (l : ℤ) < z + T := by unfold FullDiagonal.Valid at fit; omega
      let w := (N : ℤ) + (z - l)
      have ew : (w : ZMod b) = z := by
        unfold w
        rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Lz, sub_zero,
          (ZMod.natCast_eq_zero_iff _ _).2 bN, zero_add]
      have vw : Cut.Valid N T w := ⟨by dsimp [w]; omega, by dsimp [w]; omega⟩
      rw [P T t0 tb _ w vabs vw ((cast z).trans ew.symm) off']
      exact (ite_eq_right (by dsimp [w]; omega)).symm
  rw [lifted y v off, lifted y' v' (by rwa [← e])]
  refine P T t0 tb _ _ ?_ ?_ ?_ ?_
  · obtain ⟨_, _⟩ := v; exact ⟨by omega, by omega⟩
  · obtain ⟨_, _⟩ := v'; exact ⟨by omega, by omega⟩
  · rwa [cast, cast]
  · rwa [cast]

/-- An actual adjacent pair in one domain, with its individual squares taken in the
smallest cell domains and their letters identified in the root. -/
structure EmptyPair (S : Domain h 0 b Φ a l D D') (k : ℕ) where
  first : Wide.CellDomain h 0 Φ
  second : Wide.CellDomain h 0 Φ
  firstOffset : first.k * b = a + k * b
  secondOffset : second.k * b = a + (k + 1) * b
  firstWords : ∀ t ≤ first.l, wordX first.D t = wordX A (first.a + t) ∧
    wordY first.D t = wordY A (first.a + t)
  secondWords : ∀ t ≤ second.l, wordX second.D t = wordX A (second.a + t) ∧
    wordY second.D t = wordY A (second.a + t)
  facts : Wide.PairFacts b (Wide.cellList Φ) (Wide.domBoard S) k
    (emptyCellSq first) (emptyCellSq second)

omit [NeZero d] in
private theorem root_reflect (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (two : 2 * b ≤ N) (v : ℕ) (vb : v < b) (t : ZMod b) :
    Wide.cellList Φ v (-v - t) = -Wide.cellList Φ v t := by
  obtain ⟨Ψ, off, _, CΨ, refl⟩ := Wide.exists_reflected L C two bN
  have same : Ψ = Φ := by
    funext u z
    by_cases c : u = 0 ∧ z = 0
    · rw [c.1, c.2, CΨ.lead, C.lead]
    · exact off u z (not_and_or.1 c)
  simpa only [same, Wide.cellList, Nat.cast_zero, sub_zero,
    show (-(v : ZMod b)) - t + v = v - (t + v) by ring] using refl v vb (t + v)

omit [NeZero d] in
private theorem first_cell_right (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    {E : Diagram} (I : ItemOf A a l E) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l))
    (long : 2 * b ≤ l)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {p q : ℕ} (ap : a < p) (pb : p < a + b) (bq : a + b ≤ q) (qN : q ≤ N) :
    ent (cM h.left h.span_left) p (N - q) = 0 := by
  have fit : a + l < N := h.span_left ▸ I.lt_span
  have Pr : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N (rotate A) h.rot.left) T := by
    intro T t1 tb y y' iy iy' e off
    rw [← turn_domC h.left h.span_left (by omega : 0 < T),
      ← turn_domC h.left h.span_left (by omega : 0 < T)]
    exact Cut.same_turn (dvd_refl b) ((ZMod.natCast_eq_zero_iff _ _).2 bN) (P T t1 tb)
      y y' iy iy' e off
  have W : Wide A b a (a + l) a l := ⟨pos, I.lt_span, by omega, le_rfl, le_rfl⟩
  have e := empty_long_before_last (Wide.lists_rot L) (Wide.chain_neg C) bN
    (I.turn h.left h.span_left) (W.turn h.left h.span_left).1 long Pr (p := N - q) (j := a + l - p)
    (by omega) (by omega) (by omega)
  rwa [show N - (N - (a + l) + (a + l - p)) = p by omega,
    Placements.cM_rotate_ent h.left h.span_left] at e

omit [NeZero d] in
/-- The two consecutive cells in a smallest domain containing both. The first is either
free in the domain or terminal in a wide child. The second is free or initial in a wide child. -/
theorem empty_pair_of_domain (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (bN : b ∣ N) (S : Domain h 0 b Φ a l D D')
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (words : ∀ t ≤ l, wordX D t = wordX A (a + t) ∧ wordY D t = wordY A (a + t))
    {k : ℕ} (fit : k * b + 2 * b ≤ l)
    (small : ∀ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) → s + w < l → b < w →
      ¬(s ≤ k * b ∧ k * b + 2 * b ≤ s + w)) : Nonempty (EmptyPair S k) := by
  have sf := S.fit
  have Z : (l : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have P' := empty_domain_strict S bN P
  obtain ⟨α, ha⟩ := S.dvd_offset
  have eα : α * b = a := by rw [ha, mul_comm]
  have eq (m : ℕ) : (α + m) * b = a + m * b := by rw [Nat.add_mul, eα]
  have align (s w : ℕ) (J : IsPositiveItem (wordX D) (wordY D) s (s + w)) (top : s + w < l)
      (wide : b < w) : b ∣ s ∧ b ∣ s + w := by
    obtain ⟨ds, dw, _⟩ := S.lists.wide C Z
      (itemWord_spec S.pair.left J (S.pair.span_left.symm ▸ top)) J wide
    exact ⟨ds, dvd_add ds dw⟩
  have free (m : ℕ) (mb : m * b + b ≤ l)
      (avoid : ∀ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) → s + w < l → b < w →
        ¬(s ≤ m * b ∧ m * b + b ≤ s + w)) :
      ∃ i : Wide.CellDomain h 0 Φ, i.k * b = a + m * b ∧
        (∀ t ≤ i.l, wordX i.D t = wordX A (i.a + t) ∧ wordY i.D t = wordY A (i.a + t)) ∧
        Wide.LeftWall (Wide.domBoard S) b m ∧ Wide.RightWall (Wide.domBoard S) b m ∧
        ∀ x y, 0 < x → x < b → 0 < y → y < b →
          (Wide.domBoard S).ent (m * b + x : ℕ) (m * b + y : ℕ) = emptyCellSq i x y := by
    let i : Wide.CellDomain h 0 Φ :=
      { k := α + m
        inside := by rw [eq]; omega
        a := a
        l := l
        D := D
        D' := D'
        dom := S
        low := by rw [eq]; omega
        high := by rw [eq]; omega
        small := fun s w J top wide => by
          rw [eq]
          exact fun c => avoid s w J top wide ⟨by omega, by omega⟩ }
    obtain ⟨κ, ek, _, left, right⟩ := empty_cell_walls C b2 P i
    have hm : κ * b = m * b := by
      change κ * b = (α + m) * b - a at ek
      rw [eq] at ek
      omega
    have ie : κ = m := Nat.eq_of_mul_eq_mul_right (by omega) hm
    rw [ie] at left right
    refine ⟨i, eq m, words, left, right, fun x y _ _ _ yb => ?_⟩
    rw [Wide.domBoard_nat S (by omega)]
    change _ = ent (cM S.pair.left S.pair.span_left)
      ((α + m) * b - a + x) (l - ((α + m) * b - a + y))
    rw [eq, Nat.add_sub_cancel_left]
  have child (m s w δ : ℕ)
      (J : IsPositiveItem (wordX D) (wordY D) s (s + w)) (top : s + w < l)
      (wide : b < w) (ms : m * b = s + δ) (δw : δ + b ≤ w)
      (no : ∀ p q, IsPositiveItem (wordX (itemWord S.pair.left J (S.pair.span_left.symm ▸ top)))
          (wordY (itemWord S.pair.left J (S.pair.span_left.symm ▸ top))) p (p + q) →
          p + q < w → b < q → ¬(p ≤ δ ∧ δ + b ≤ p + q)) :
      ∃ i : Wide.CellDomain h 0 Φ, i.k * b = a + m * b ∧
        (∀ t ≤ i.l, wordX i.D t = wordX A (i.a + t) ∧ wordY i.D t = wordY A (i.a + t)) ∧
        ∀ x y, emptyCellSq i x y =
          ent (cM (itemWord_spec S.pair.left J (S.pair.span_left.symm ▸ top)).connected
            (itemWord_spec S.pair.left J (S.pair.span_left.symm ▸ top)).span_eq)
            (δ + x) (w - (δ + y)) := by
    let I := itemWord_spec S.pair.left J (S.pair.span_left.symm ▸ top)
    obtain ⟨F', ⟨T⟩⟩ := Wide.child_words S C J (S.pair.span_left.symm ▸ top) wide
    let i : Wide.CellDomain h 0 Φ :=
      { k := α + m
        inside := by rw [eq]; omega
        a := a + s
        l := w
        D := _
        D' := F'
        dom := T
        low := by rw [eq]; omega
        high := by rw [eq]; omega
        small := fun p q It qt bq inside => by
          apply no p q It qt bq
          rw [eq] at inside
          exact ⟨by omega, by omega⟩ }
    refine ⟨i, eq m, fun t tw => ?_, fun x y => ?_⟩
    · change t ≤ w at tw
      have wr := words (s + t) (by omega)
      rw [Nat.add_assoc]
      exact ⟨(I.wordX_eq t tw).trans wr.1, (I.wordY_eq t tw).trans wr.2⟩
    · change ent (cM I.connected I.span_eq) ((α + m) * b - (a + s) + x)
        (w - ((α + m) * b - (a + s) + y)) = _
      rw [eq, show a + m * b - (a + s) = δ by omega]
  have first : ∃ i : Wide.CellDomain h 0 Φ, i.k * b = a + k * b ∧
      (∀ t ≤ i.l, wordX i.D t = wordX A (i.a + t) ∧ wordY i.D t = wordY A (i.a + t)) ∧
      Wide.LeftWall (Wide.domBoard S) b k ∧ Wide.StrictRight (Wide.domBoard S) b k ∧
      ∀ x y, 0 < x → x < b → 0 < y → y < b →
        (Wide.domBoard S).ent (k * b + x : ℕ) (k * b + y : ℕ) = emptyCellSq i x y := by
    by_cases ex : ∃ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) ∧ s + w < l ∧ b < w ∧
        s ≤ k * b ∧ k * b + b ≤ s + w
    swap
    · obtain ⟨i, ei, wi, lw, rw, sq⟩ := free k (by omega)
        fun s w J top wide c => ex ⟨s, w, J, top, wide, c⟩
      exact ⟨i, ei, wi, lw, rw.strict, sq⟩
    obtain ⟨s, w, J, top, wide, left, right⟩ := ex
    obtain ⟨_, de⟩ := align s w J top wide
    have ending : k * b + b = s + w := by
      by_contra! ne
      have c := Nat.le_of_dvd (show 0 < s + w - (k * b + b) by omega)
        (Nat.dvd_sub de (dvd_add (dvd_mul_left b k) (dvd_refl b)))
      exact small s w J top wide ⟨left, by omega⟩
    let I := itemWord_spec S.pair.left J (S.pair.span_left.symm ▸ top)
    have w2 := (S.lists.wide C Z I J wide).2.2.1
    obtain ⟨i, ei, wi, sq⟩ := child k s w (w - b) J top wide (by omega) (by omega)
      fun p q J' top' big inner => by
        have d := S.lists.aligned_inside C Z I J wide J' (I.span_eq.symm ▸ top') big
        have dw := (S.lists.wide C Z I J wide).2.1
        have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dw (dvd_add d.1 d.2))
        omega
    refine ⟨i, ei, wi, ?_, ?_, fun x y x0 xb y0 yb => ?_⟩
    · intro p q pb pq qb
      by_cases v : 0 ≤ p ∧ q ≤ l
      swap
      · exact Wide.domBoard_out S v
      obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le v.1
      obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
      rw [Wide.domBoard_nat S (by omega), show q' = s + (q' - s) by omega]
      exact empty_long_before_last S.lists C S.dvd_span I J w2 P' (by omega) (by omega) (by omega)
    · intro p q p1 p2 q2
      exact Wide.domBoard_cut S I.cut_right (by omega) (by omega)
    · rw [Wide.domBoard_nat S (by omega), sq,
        show k * b + x = s + (w - b + x) by omega,
        show k * b + y = s + (w - b + y) by omega]
      exact empty_long_last_square S.lists C S.dvd_span I J w2 P'
        (by omega) (by omega) (by omega) (by omega)
  have second : ∃ i : Wide.CellDomain h 0 Φ, i.k * b = a + (k + 1) * b ∧
      (∀ t ≤ i.l, wordX i.D t = wordX A (i.a + t) ∧ wordY i.D t = wordY A (i.a + t)) ∧
      Wide.StrictLeft (Wide.domBoard S) b (k + 1) ∧ Wide.RightWall (Wide.domBoard S) b (k + 1) ∧
      ∀ x y, 0 < x → x < b → 0 < y → y < b →
        (Wide.domBoard S).ent ((k + 1) * b + x : ℕ) ((k + 1) * b + y : ℕ) = emptyCellSq i x y := by
    have em : (k + 1) * b = k * b + b := Nat.succ_mul _ _
    by_cases ex : ∃ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) ∧ s + w < l ∧ b < w ∧
        s ≤ (k + 1) * b ∧ (k + 1) * b + b ≤ s + w
    swap
    · obtain ⟨i, ei, wi, lw, rw, sq⟩ := free (k + 1) (by omega)
        fun s w J top wide c => ex ⟨s, w, J, top, wide, c⟩
      exact ⟨i, ei, wi, lw.strict, rw, sq⟩
    obtain ⟨s, w, J, top, wide, left, right⟩ := ex
    obtain ⟨ds, _⟩ := align s w J top wide
    have start : s = (k + 1) * b := by
      by_contra! ne
      have c := Nat.le_of_dvd (show 0 < (k + 1) * b - s by omega)
        (Nat.dvd_sub (dvd_mul_left b (k + 1)) ds)
      exact small s w J top wide ⟨by omega, by omega⟩
    let I := itemWord_spec S.pair.left J (S.pair.span_left.symm ▸ top)
    have w2 := (S.lists.wide C Z I J wide).2.2.1
    obtain ⟨i, ei, wi, sq⟩ := child (k + 1) s w 0 J top wide (by omega) (by omega)
      fun p q J' _ _ inner => by have := J'.one_le; omega
    refine ⟨i, ei, wi, ?_, ?_, fun x y x0 xb y0 yb => ?_⟩
    · intro p q pb bq _
      exact Wide.domBoard_cut S I.cut_left (by omega) (by omega)
    · intro p q b1 b2 b3
      by_cases v : 0 ≤ p ∧ q ≤ l
      swap
      · exact Wide.domBoard_out S v
      obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le v.1
      obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
      rw [Wide.domBoard_nat S (by omega)]
      exact first_cell_right S.lists C S.dvd_span I J w2 P'
        (by omega) (by omega) (by omega) (by omega)
    · rw [Wide.domBoard_nat S (by omega), sq, Nat.zero_add, Nat.zero_add, ← start]
      exact empty_long_first_square S.lists C S.dvd_span I J w2 P' x0 xb y0 yb
  obtain ⟨i, ei, wi, li, ri, sqi⟩ := first
  obtain ⟨j, ej, wj, lj, rj, sqj⟩ := second
  refine ⟨⟨i, j, ei, ej, wi, wj, ?_⟩⟩
  exact { zero := rfl
          deriv := fun _ _ _ _ _ same => S.pair.board_deriv_congr S.lists.reach same
          fit := fit
          span := S.dvd_span
          arms := fun u hu x xl ux off => by
            have priv : (x : ZMod b) ≠ 0 ∨ u ≠ 0 :=
              if u0 : u = 0 then Or.inl fun e => off u0 ((ZMod.natCast_eq_zero_iff _ _).1 e)
              else Or.inr u0
            rw [S.lists.board_arms Z u hu x (by omega) xl priv, Wide.cellList, sub_add_cancel]
          skew := fun v vb t => root_reflect L C bN (by omega) v vb t
          sq := sqi
          sq' := sqj
          left := li
          right := ri
          left' := lj
          right' := rj }

omit [NeZero d] in
/-- Position any two consecutive cells in their smallest common domain. Its first two cells
give a genuine reference pair on that same board. -/
theorem empty_pair_place (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (two : 2 * b ≤ N) (bN : b ∣ N)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {k : ℕ} (fit : k * b + 2 * b ≤ N) :
    ∃ a l D D', ∃ S : Domain h 0 b Φ a l D D', ∃ κ,
      κ * b + a = k * b ∧
      (∀ t ≤ l, wordX D t = wordX A (a + t) ∧ wordY D t = wordY A (a + t)) ∧
      Nonempty (EmptyPair S κ) ∧ Nonempty (EmptyPair S 0) := by
  obtain ⟨a, l, D, D', S, lo, hi, words, small⟩ :=
    Wide.exists_cell_domain L C bN two (I := k * b) (J := k * b + 2 * b) fit (by omega)
  obtain ⟨κ, e⟩ := Nat.dvd_sub (dvd_mul_left b k) S.dvd_offset
  have eq : κ * b = k * b - a := by rw [e, mul_comm]
  have two' := S.two
  refine ⟨a, l, D, D', S, κ, by omega, words, ?_, ?_⟩
  · refine empty_pair_of_domain L C b2 bN S P words (by omega) fun s w J top wide fit' => ?_
    exact small s w J top wide ⟨by omega, by omega⟩
  · refine empty_pair_of_domain L C b2 bN S P words (by omega) fun s w J top wide fit' => ?_
    have := J.one_le
    have := fit'.1
    simp only [Nat.zero_mul] at this
    omega

omit [NeZero b] in
private theorem pair_words (_S : Domain h 0 b Φ a l D D')
    (words : ∀ t ≤ l, wordX D t = wordX A (a + t) ∧ wordY D t = wordY A (a + t))
    (i : Wide.CellDomain h 0 Φ) (wi : ∀ t ≤ i.l,
      wordX i.D t = wordX A (i.a + t) ∧ wordY i.D t = wordY A (i.a + t))
    {p x : ℕ} (eq : i.k * b = a + p) (px : p + x ≤ l) (xb : x < b) :
    wordX i.D (i.k * b - i.a + x) = wordX D (p + x) ∧
      wordY i.D (i.k * b - i.a + x) = wordY D (p + x) := by
  have low := i.low
  have high := i.high
  obtain ⟨wx, wy⟩ := wi (i.k * b - i.a + x) (by omega)
  rw [show i.a + (i.k * b - i.a + x) = a + (p + x) by omega] at wx wy
  exact ⟨wx.trans (words _ px).1.symm, wy.trans (words _ px).2.symm⟩

/-- The minimum ranges over the actual smallest-domain squares carrying the root letters. -/
def NamedMinimum (h : Coequal A B N) (Φ : ℕ → ZMod b → HField) (n : ℕ) : Prop :=
  ∀ (i : Wide.CellDomain h 0 Φ), (∀ t ≤ i.l, wordX i.D t = wordX A (i.a + t) ∧
      wordY i.D t = wordY A (i.a + t)) → ∀ r j,
    0 < j → j ≤ r → r < b → Wide.cellChange i r j ≠ 0 →
    n ≤ r - j + min (Placements.delayAt (Wide.cellList Φ) r)
      (Placements.delayAt (Wide.cellList Φ) j)

/-- The positive-delay crossing equality on the actual common domain. The labels for
the initial inputs and the two successors are restrictions of the same root word. -/
theorem empty_pair_cross (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (bN : b ∣ N) (two : 2 * b ≤ N) (S : Domain h 0 b Φ a l D D')
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (words : ∀ t ≤ l, wordX D t = wordX A (a + t) ∧ wordY D t = wordY A (a + t))
    {k : ℕ} (U : EmptyPair S k) (V : EmptyPair S 0) {n : ℕ} (n0 : 0 < n) (nb : n < b)
    (minimal : NamedMinimum h Φ n) :
    ∀ I J, 0 < J → J < b → b < I → I < 2 * b → I - J ≤ n →
      (Wide.domBoard S).ent ((k * b + I : ℕ) : ℤ) (k * b + J : ℕ) =
        (Wide.domBoard S).ent (I : ℕ) (J : ℕ) := by
  intro I J J0 Jb bI Ib len
  have scalarProd : ∀ (i : Wide.CellDomain h 0 Φ),
      (∀ t ≤ i.l, wordX i.D t = wordX A (i.a + t) ∧ wordY i.D t = wordY A (i.a + t)) →
      ∀ z, 0 < z → z < b → Wide.cellChange i z z ≠ 0 →
      ∀ v < n, Function.Periodic (Wide.cellList Φ v) (z : ZMod b) := by
    intro i wi z z0 zb change v vn
    have hz := minimal i wi z z z0 le_rfl zb change
    rw [Nat.sub_self, zero_add, min_self] at hz
    exact (Placements.le_delayAt nb.le).1 hz v vn
  have phase : ∀ (i j : Wide.CellDomain h 0 Φ),
      (∀ t ≤ i.l, wordX i.D t = wordX A (i.a + t) ∧ wordY i.D t = wordY A (i.a + t)) →
      (∀ t ≤ j.l, wordX j.D t = wordX A (j.a + t) ∧ wordY j.D t = wordY A (j.a + t)) →
      ∀ z, 0 < z → z < b → emptyCellSq i z z ≠ emptyCellSq j z z →
      ∀ v < n, Function.Periodic (Wide.cellList Φ v) (z : ZMod b) := by
    intro i j wi wj z z0 zb ch
    by_cases ne : Wide.cellChange i z z ≠ 0
    · exact scalarProd i wi z z0 zb ne
    · refine scalarProd j wj z z0 zb fun c => ?_
      apply ch
      have e := sub_eq_zero.1 (not_not.1 ne)
      have e' := sub_eq_zero.1 c
      exact e.trans e'.symm
  have pm : k * b + 2 * b ≤ l := U.facts.fit
  have qm : 0 + 2 * b ≤ l := by
    have fit' := V.facts.fit
    change 0 * b + 2 * b ≤ l at fit'
    simpa only [Nat.zero_mul] using fit'
  have boardNat {p : ℕ} (pj : p + J ≤ l) (q : ℕ) :
      WideCross.gridCol S.pair.left S.pair.span_left p J ((q : ℕ) : ℤ) =
        (Wide.domBoard S).ent ((p + q : ℕ) : ℤ) (p + J : ℕ) := by
    rw [WideCross.gridCol, ite_eq_left (by omega), Wide.domBoard_nat S pj,
      show ((p : ℤ) + q).toNat = p + q by omega]
  have agreement : ∀ x : ℤ, 0 < x → x < b →
      WideCross.gridCol S.pair.left S.pair.span_left (k * b) J x =
        WideCross.gridCol S.pair.left S.pair.span_left 0 J x := by
    intro x x0 xb
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le x0.le
    rw [boardNat (p := k * b) (by omega), boardNat (p := 0) (by omega), Nat.zero_add, Nat.zero_add,
      U.facts.sq y J (by omega) (by omega) J0 Jb]
    have s := V.facts.sq y J (by omega) (by omega) J0 Jb
    simp only [Nat.zero_mul, Nat.zero_add] at s
    rw [s]
    have c₁ := sub_eq_zero.1 (empty_cell_tail_agrees L C b2 bN two P U.first
      n0 nb J0 Jb (by omega) (scalarProd U.first U.firstWords) y (by omega) (by omega))
    have c₂ := sub_eq_zero.1 (empty_cell_tail_agrees L C b2 bN two P V.first
      n0 nb J0 Jb (by omega) (scalarProd V.first V.firstWords) y (by omega) (by omega))
    exact c₁.trans c₂.symm
  have wall (p : ℕ) (pj : p + J ≤ l)
      (zero : ∀ x : ℤ, x ≤ p → (Wide.domBoard S).ent x (p + J : ℕ) = 0) (x : ℤ) (hx : x ≤ 0) :
      WideCross.gridCol S.pair.left S.pair.span_left p J x = 0 := by
    unfold WideCross.gridCol
    split_ifs with c
    · obtain ⟨q, eq⟩ := Int.eq_ofNat_of_zero_le c
      rw [eq, Int.toNat_natCast, ← Wide.domBoard_nat S pj]
      exact zero q (by omega)
    · rfl
  have i0 : V.first.k * b = a + 0 := by simpa only [Nat.zero_mul] using V.firstOffset
  have p1 : U.second.k * b = a + (k * b + b) := by rw [U.secondOffset, Nat.succ_mul]
  have p2 : V.second.k * b = a + (0 + b) := by simp only [V.secondOffset, zero_add, one_mul]
  have e := empty_cross_of_successors C b2 P V.first U.second V.second S.pair.left S.pair.span_left
    (p := k * b) (q := 0) (J := J) (n := n) (r := I - b) n0 nb J0 Jb (by omega) (by omega)
    pm qm
    (fun z z0 zb diff =>
      diff.elim (fun ne => phase U.second V.first U.secondWords V.firstWords z z0 zb ne)
        (fun ne => phase V.second V.first V.secondWords V.firstWords z z0 zb ne))
    (fun x _ xb => by
      have lab := pair_words S words V.first V.firstWords (x := x) i0 (by omega) xb
      simpa only [Nat.zero_add] using lab)
    (fun x _ xb => pair_words S words U.second U.secondWords p1 (by omega) xb)
    (fun x _ xb => pair_words S words V.second V.secondWords p2 (by omega) xb)
    agreement
    (wall _ (by omega) (fun x hx => U.facts.left _ _ hx (by omega) (by omega)))
    (wall 0 (by omega) (fun x hx => by
      simpa only [Nat.zero_mul, Nat.cast_zero, Nat.zero_add] using
        V.facts.left x (J : ℕ) (by simpa only [Nat.zero_mul, Nat.cast_zero] using hx)
          (by omega) (by omega)))
  rw [show b + (I - b) = I by omega, boardNat (p := k * b) (by omega), boardNat (p := 0) (by omega),
    Nat.zero_add, Nat.zero_add] at e
  exact e

/-- The zero-delay conclusion, with adjacent physical boards constructed rather than assumed. -/
theorem empty_pair_zero (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b) {S : Domain h 0 b Φ a l D D'}
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {k r : ℕ} (U : EmptyPair S k) (V : EmptyPair S 0) (r0 : 0 < r) (rb : r < b)
    (ne : emptyCellSq U.first r r ≠ emptyCellSq V.first r r) :
    Function.Periodic (Φ 0) (r : ZMod b) :=
  empty_zero_of_adjacent C b2 P U.first U.second V.first V.second U.facts V.facts r0 rb ne

/-- The physical positive delayed row for the actual adjacent pairs, with the successor
prefix and lower-column equality supplied by `empty_pair_cross`. -/
theorem empty_pair_positive (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (bN : b ∣ N) (two : 2 * b ≤ N) (S : Domain h 0 b Φ a l D D')
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (words : ∀ t ≤ l, wordX D t = wordX A (a + t) ∧ wordY D t = wordY A (a + t))
    {k : ℕ} (U : EmptyPair S k) (V : EmptyPair S 0) {n x t : ℕ} (n0 : 0 < n) (nb : n < b)
    (minimal : NamedMinimum h Φ n)
    (x0 : 0 < x) (xb : x + n < b) (t0 : 0 < t) (tb : t + n < b)
    (ne : emptyCellSq U.first x x ≠ emptyCellSq V.first x x)
    (xP : ∀ v < n, Function.Periodic (Wide.cellList Φ v) (x : ZMod b))
    (toff : ¬∀ v < n, Function.Periodic (Wide.cellList Φ v) ((t : ZMod b) + n)) :
    (emptyCellSq U.first x x - emptyCellSq V.first x x) *
      (Wide.cellList Φ n (t + x) - Wide.cellList Φ n t)
      + ∑ v ∈ range n, (emptyCellSq U.first (x + n - v) x - emptyCellSq V.first (x + n - v) x) *
        (Wide.cellList Φ v (t + (n - v : ℕ)) - Wide.cellList Φ v t) = 0 := by
  let ι := {i : Wide.CellDomain h 0 Φ // ∀ t ≤ i.l,
    wordX i.D t = wordX A (i.a + t) ∧ wordY i.D t = wordY A (i.a + t)}
  let diff : ι × ι → ℕ → ℕ → HField := fun p r s => emptyCellSq p.1.1 r s - emptyCellSq p.2.1 r s
  let i : ι := ⟨U.first, U.firstWords⟩
  let j : ι := ⟨V.first, V.firstWords⟩
  let i' : ι := ⟨U.second, U.secondWords⟩
  let j' : ι := ⟨V.second, V.secondWords⟩
  have changes (p : ι × ι) : Placements.Changes (Wide.cellList Φ) n (diff p) := by
    have base := empty_cell_changes (n := 0) C b2 P (fun _ _ _ _ _ _ _ => Nat.zero_le _) p.1.1 p.2.1
    refine ⟨base.block, base.one, fun r s s0 sr rb off => ?_⟩
    by_contra! no
    have c₁ := sub_eq_zero.1 (show Wide.cellChange p.1.1 r s = 0 by
      by_contra c
      exact (not_le_of_gt no) (minimal p.1.1 p.1.2 r s s0 sr rb c))
    have c₂ := sub_eq_zero.1 (show Wide.cellChange p.2.1 r s = 0 by
      by_contra c
      exact (not_le_of_gt no) (minimal p.2.1 p.2.2 r s s0 sr rb c))
    exact (sub_ne_zero.1 off) (c₁.trans c₂.symm)
  have strict (i j : Wide.CellDomain h 0 Φ) (p q : ℕ) (p0 : 0 < p) (pq : p < q) (qb : q < b) :
      emptyCellSq i p q = emptyCellSq j p q := by
    -- The strict triangle is independent of the delay.
    obtain ⟨_, _, _, _, _, _, _, ker, _, vis⟩ := empty_cell_window C b2 P i
    obtain ⟨_, _, _, _, _, _, _, ker', _, vis'⟩ := empty_cell_window C b2 P j
    unfold emptyCellSq
    rw [← ker p q p0 (by omega) (by omega) qb, ← ker' p q p0 (by omega) (by omega) qb,
      vis p q p0 pq qb, vis' p q p0 pq qb]
    have ie := i.inside
    have je := j.inside
    have cast (k : ℕ) : (((k * b + p : ℕ) : ℤ) : ZMod b) = p := by
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    have a := P (q - p) (by omega) (by omega) ((i.k * b + p : ℕ) : ℤ) ((j.k * b + p : ℕ) : ℤ)
      (by unfold Cut.Valid; omega) (by unfold Cut.Valid; omega) ((cast i.k).trans (cast j.k).symm)
    have off : (p : ZMod b) ≠ 0 := fun h => by
      have := Nat.le_of_dvd p0 ((ZMod.natCast_eq_zero_iff _ _).1 h)
      omega
    rw [ZMod.castHom_self, RingHom.id_apply, cast] at a
    have eq := a (Or.inl off)
    unfold domC at eq
    rwa [ite_eq_left (by omega), ite_eq_left (by omega), Int.toNat_natCast, Int.toNat_natCast,
      show i.k * b + p + (q - p) = i.k * b + q by omega,
      show j.k * b + p + (q - p) = j.k * b + q by omega] at eq
  refine Wide.pair_delayed U.facts V.facts diff nb ((Wide.lists_grow C).1 n n0 nb) changes
    (i, j) (i', j') (j', j') (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => by dsimp [diff]; rw [sub_self, sub_zero]) ?_ x0 xb t0 tb xP
    (fun p q p0 pq qb => ⟨strict U.first V.first p q p0 pq qb,
      strict U.second V.second p q p0 pq qb⟩)
    (fun p q p0 px xq qb => ⟨empty_cell_split C b2 P U.first V.first U.second p0 px xq qb ne,
      empty_cell_split C b2 P U.first V.first V.second p0 px xq qb ne⟩) toff
  intro I J J0 Jb bI Ib len
  simpa only [Nat.zero_mul, Nat.zero_add] using
    empty_pair_cross L C b2 bN two S P words U V n0 nb minimal I J J0 Jb bI Ib len

/-- A smallest-domain square together with its actual letters on the root. -/
structure NamedEmptyCell (h : Coequal A B N) (Φ : ℕ → ZMod b → HField) (k : ℕ) where
  cell : Wide.CellDomain h 0 Φ
  index : cell.k = k
  words : ∀ t ≤ cell.l, wordX cell.D t = wordX A (cell.a + t) ∧
    wordY cell.D t = wordY A (cell.a + t)

omit [NeZero d] in
/-- Every complete cell has a named smallest-domain square. -/
theorem named_empty_cell (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (two : 2 * b ≤ N) {k : ℕ} (fit : k * b + b ≤ N) : Nonempty (NamedEmptyCell h Φ k) := by
  obtain ⟨a, l, D, D', S, lo, hi, words, small⟩ :=
    Wide.exists_cell_domain L C bN two (I := k * b) (J := k * b + b) fit (by omega)
  exact ⟨⟨⟨k, fit, a, l, D, D', S, lo, hi, small⟩, rfl, words⟩⟩

omit [NeZero d] in
private theorem named_sq_eq (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {k j : ℕ} (U : NamedEmptyCell h Φ k) (V : NamedEmptyCell h Φ j)
    (label : ∀ t, 0 < t → t < b →
      (wordX A (k * b + t) = 1 ↔ wordX A (j * b + t) = 1) ∧
      (wordY A (k * b + t) = 1 ↔ wordY A (j * b + t) = 1))
    {x y : ℕ} (x0 : 0 < x) (xb : x < b) (y0 : 0 < y) (yb : y < b) :
    emptyCellSq U.cell x y = emptyCellSq V.cell x y := by
  obtain ⟨E, hE, m, hm, s, w, Ewords, C₁, un₁, _⟩ := empty_cell_window C b2 P U.cell
  obtain ⟨F, hF, l, hl, t, w', Fwords, C₂, un₂, _⟩ := empty_cell_window C b2 P V.cell
  have unit : Slab.CommonUnits hE hF (b - 1) :=
    ⟨fun p hp => (un₁.left p hp).trans (un₂.left p hp).symm,
      fun p hp => (un₁.right p hp).trans (un₂.right p hp).symm⟩
  have lab {k : ℕ} (i : NamedEmptyCell h Φ k) (r : ℕ) (rb : r < b) :
      wordX i.cell.D (i.cell.k * b - i.cell.a + r) = wordX A (k * b + r) ∧
      wordY i.cell.D (i.cell.k * b - i.cell.a + r) = wordY A (k * b + r) := by
    have low := i.cell.low
    have high := i.cell.high
    have e := i.words (i.cell.k * b - i.cell.a + r) (by omega)
    have e' := congrArg (fun z : ℕ => z * b) i.index
    rwa [show i.cell.a + (i.cell.k * b - i.cell.a + r) = k * b + r by omega] at e
  have agree (r : ℕ) (r0 : 0 < r) (rb : r < b) :
      (wordX E (s + r) = 1 ↔ wordX F (t + r) = 1) ∧
      (wordY E (s + r) = 1 ↔ wordY F (t + r) = 1) := by
    obtain ⟨_, x₁, y₁⟩ := Ewords r r0 rb
    obtain ⟨_, x₂, y₂⟩ := Fwords r r0 rb
    rw [x₁, y₁, x₂, y₂, (lab U r rb).1, (lab U r rb).2, (lab V r rb).1, (lab V r rb).2]
    exact label r r0 rb
  have words {E H : Diagram} {hE : IsConnectedSkew E} {hH : IsConnectedSkew H}
      {l m s t : ℕ} {he : span E = l} {hf : span H = m}
      (u : Slab.Window hE he s (b - 1)) (v : Slab.Window hH hf t (b - 1))
      (fit₁ : ∀ p, 0 < p → p < b → s + p < l) (fit₂ : ∀ p, 0 < p → p < b → t + p < m)
      (lab : ∀ r, 0 < r → r < b →
        (wordX E (s + r) = 1 ↔ wordX H (t + r) = 1) ∧ (wordY E (s + r) = 1 ↔ wordY H (t + r) = 1)) :
      Slab.wS u = Slab.wS v ∧ Slab.wP u = Slab.wP v := by
    have mem {F : Diagram} {hF : IsConnectedSkew F} {m p : ℕ} {hm : span F = m}
        (w : Slab.Window hF hm p (b - 1)) (i : Fin (b - 1)) (fit : p + (i.val + 1) < m) :
        (i ∈ Slab.wS w ↔ wordY F (p + (i.val + 1)) = 1) ∧
          (i ∈ Slab.wP w ↔ wordX F (p + (i.val + 1)) = 1) := by
      have idx : (Slab.pos w i).val = p + (i.val + 1) := by rw [Slab.pos_val]; omega
      constructor
      · unfold Slab.wS boundaryY
        rw [mem_filter, mem_filter, mem_range, idx, hm]
        exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
      · unfold Slab.wP boundaryX
        rw [mem_filter, mem_filter, mem_range, idx, hm]
        exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
    constructor <;> ext i <;> have ib := i.isLt
    · rw [(mem u i (fit₁ _ (by omega) (by omega))).1,
        (mem v i (fit₂ _ (by omega) (by omega))).1, (lab _ (by omega) (by omega)).2]
    · rw [(mem u i (fit₁ _ (by omega) (by omega))).2,
        (mem v i (fit₂ _ (by omega) (by omega))).2, (lab _ (by omega) (by omega)).1]
  obtain ⟨ys, xs⟩ := words w w' (fun r r0 rb => (Ewords r r0 rb).1)
    (fun r r0 rb => (Fwords r r0 rb).1) agree
  have eq := congrFun (congrFun (Placements.wK_congr w w' ys xs unit) ⟨x - 1, by omega⟩)
    ⟨y - 1, by omega⟩
  change ent (cM hE hm) (s + 1 + (x - 1)) (m - (s + 1 + (y - 1))) =
    ent (cM hF hl) (t + 1 + (x - 1)) (l - (t + 1 + (y - 1))) at eq
  rwa [show s + 1 + (x - 1) = s + x by omega, show s + 1 + (y - 1) = s + y by omega,
    show t + 1 + (x - 1) = t + x by omega, show t + 1 + (y - 1) = t + y by omega,
    C₁ x y x0 xb y0 yb, C₂ x y x0 xb y0 yb] at eq

private def pair_named {S : Domain h 0 b Φ a l D D'} {k : ℕ} (U : EmptyPair S k)
    {p : ℕ} (e : p * b = a + k * b) : NamedEmptyCell h Φ p :=
  ⟨U.first, Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne b))
    (U.firstOffset.trans e.symm), U.firstWords⟩

omit [NeZero d] in
private theorem initial_sq (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {S : Domain h 0 b Φ a l D D'} (U : EmptyPair S 0)
    (words : ∀ t ≤ l, wordX D t = wordX A (a + t) ∧ wordY D t = wordY A (a + t))
    (ref : NamedEmptyCell h Φ 0) {x y : ℕ} (x0 : 0 < x) (xb : x < b) (y0 : 0 < y) (yb : y < b) :
    emptyCellSq U.first x y = emptyCellSq ref.cell x y := by
  obtain ⟨p, hp⟩ := S.dvd_offset
  have ep : p * b = a := by rw [hp, mul_comm]
  have two := S.two
  have fit := S.fit
  refine named_sq_eq C b2 P (pair_named U (by rw [ep, Nat.zero_mul, Nat.add_zero])) ref
    (fun t t0 tb => ?_) x0 xb y0 yb
  rw [ep, Nat.zero_mul, Nat.zero_add]
  obtain ⟨wx, wy⟩ := words t (by omega)
  rw [← wx, ← wy]
  exact WideCross.labels_of_units S.pair.left h.left S.units tb
    (by rw [S.pair.span_left]; omega) (by rw [h.span_left]; omega)

omit [NeZero d] in
/-- The globally terminal cell has the labels of the terminal cell of the aligned wide
item. This is the true-turn end gauge, not a scalar post comparison. -/
private theorem terminal_labels (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    {E : Diagram} (I : ItemOf A a l E) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l))
    (long : 2 * b ≤ l) {t : ℕ} (t0 : 0 < t) (tb : t < b) :
    (wordX A (a + l - b + t) = 1 ↔ wordX A (N - b + t) = 1) ∧
      (wordY A (a + l - b + t) = 1 ↔ wordY A (N - b + t) = 1) := by
  have fit : a + l < N := h.span_left ▸ I.lt_span
  obtain ⟨_, _, _, ν, μ, _, _⟩ := L.wide C ((ZMod.natCast_eq_zero_iff _ _).2 bN) I pos
    (by omega : b < l)
  have U := Offsets.commonUnits_item (g := b) (n := b) I h.left ν μ le_rfl
  have units (v : ℕ) (vb : v < b) :
      (PowerSeries.coeff v) (uS (isConnectedSkew_rotate I.connected)) =
        (PowerSeries.coeff v) (uS (isConnectedSkew_rotate h.left)) := by
    simpa only [uS, PowerSeries.coeff_mk] using (U.right v vb).symm
  have e1 : b - t ≤ span E := by rw [I.span_eq]; omega
  have e2 : b - t ≤ span A := by rw [h.span_left]; omega
  have eq := WideCross.labels_of_units (σ := b - t) (isConnectedSkew_rotate I.connected)
    (isConnectedSkew_rotate h.left) units (by omega)
    (by rw [span_rotate, I.span_eq]; omega) (by rw [span_rotate, h.span_left]; omega)
  rw [wordX_rotate I.connected e1, wordX_rotate h.left e2, wordY_rotate I.connected e1,
    wordY_rotate h.left e2, I.span_eq, h.span_left,
    I.wordX_eq _ (by omega), I.wordY_eq _ (by omega),
    show a + (l - (b - t)) = a + l - b + t by omega,
    show N - (b - t) = N - b + t by omega] at eq
  exact ⟨eq.2, eq.1⟩

/-- Place any named cell alongside a genuine successor, comparing with the initial cell in
that board. A globally terminal cell uses the corresponding terminal square of the long item. -/
theorem empty_long_named_pair (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) (bN : b ∣ N) {E : Diagram} (I : ItemOf A a l E)
    (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    {k : ℕ} (U : NamedEmptyCell h Φ k) (ref : NamedEmptyCell h Φ 0) :
    ∃ a' l' G G', ∃ S : Domain h 0 b Φ a' l' G G', ∃ κ,
      ∃ V : EmptyPair S κ, ∃ V₀ : EmptyPair S 0,
        (∀ t ≤ l', wordX G t = wordX A (a' + t) ∧ wordY G t = wordY A (a' + t)) ∧
        ∀ x y, 0 < x → x < b → 0 < y → y < b →
          emptyCellSq V.first x y = emptyCellSq U.cell x y ∧
            emptyCellSq V₀.first x y = emptyCellSq ref.cell x y := by
  have fit : a + l < N := h.span_left ▸ I.lt_span
  have two : 2 * b ≤ N := by omega
  have P := empty_long_strict L C bN I pos long
  have kb : k * b + b ≤ N := by simpa only [U.index] using U.cell.inside
  have room : ∃ p, p * b + 2 * b ≤ N ∧ ∃ V : NamedEmptyCell h Φ p,
      ∀ x y, 0 < x → x < b → 0 < y → y < b → emptyCellSq V.cell x y = emptyCellSq U.cell x y := by
    by_cases follows : k * b + 2 * b ≤ N
    · exact ⟨k, follows, U, fun _ _ _ _ _ _ => rfl⟩
    obtain ⟨ba, bl, _, _, _, _⟩ := L.wide C ((ZMod.natCast_eq_zero_iff _ _).2 bN) I pos
      (by omega : b < l)
    have last : k * b + b = N := by
      have e := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub bN (dvd_add (dvd_mul_left b k) (dvd_refl b)))
        (by omega)
      omega
    have margin := Nat.le_of_dvd (show 0 < N - (a + l) by omega) (Nat.dvd_sub bN (dvd_add ba bl))
    obtain ⟨p, hp⟩ := Nat.dvd_sub (dvd_add ba bl) (dvd_refl b)
    have ep : p * b = a + l - b := by rw [hp, mul_comm]
    obtain ⟨V⟩ := named_empty_cell L C bN two (k := p) (by omega)
    refine ⟨p, by omega, V, fun x y x0 xb y0 yb =>
      named_sq_eq C b2 P V U (fun t t0 tb => ?_) x0 xb y0 yb⟩
    rw [ep, show k * b = N - b by omega]
    exact terminal_labels L C bN I pos long t0 tb
  obtain ⟨p, pf, V, copy⟩ := room
  obtain ⟨a', l', G, G', S, κ, site, words, ⟨U'⟩, ⟨V'⟩⟩ :=
    empty_pair_place L C b2 two bN P pf
  refine ⟨a', l', G, G', S, κ, U', V', words, fun x y x0 xb y0 yb => ?_⟩
  have same : emptyCellSq U'.first x y = emptyCellSq V.cell x y :=
    named_sq_eq C b2 P (pair_named U' (by omega : p * b = a' + κ * b))
      V (fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩) x0 xb y0 yb
  exact ⟨same.trans (copy x y x0 xb y0 yb), initial_sq C b2 P V' words ref x0 xb y0 yb⟩

/-- The zero-delay branch for every actual cell of a board with a proper long item. -/
theorem empty_long_named_zero (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) (bN : b ∣ N) {E : Diagram} (I : ItemOf A a l E)
    (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    {k r : ℕ} (U : NamedEmptyCell h Φ k) (ref : NamedEmptyCell h Φ 0) (r0 : 0 < r) (rb : r < b)
    (ne : emptyCellSq U.cell r r ≠ emptyCellSq ref.cell r r) :
    Function.Periodic (Φ 0) (r : ZMod b) := by
  have P := empty_long_strict L C bN I pos long
  obtain ⟨_, _, _, _, _, _, V, V₀, _, values⟩ := empty_long_named_pair L C b2 bN I pos long U ref
  obtain ⟨e, e₀⟩ := values r r r0 rb r0 rb
  exact empty_pair_zero C b2 P V V₀ r0 rb (by rwa [e, e₀])

/-- The forward delayed-row equation for any named cell, including the global terminal
cell. The two same-board placements and the crossed-column equality are produced internally. -/
theorem empty_long_named_positive (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) (bN : b ∣ N) {E : Diagram} (I : ItemOf A a l E)
    (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    {k n x t : ℕ} (U : NamedEmptyCell h Φ k) (ref : NamedEmptyCell h Φ 0) (n0 : 0 < n) (nb : n < b)
    (minimal : NamedMinimum h Φ n)
    (x0 : 0 < x) (xb : x + n < b) (t0 : 0 < t) (tb : t + n < b)
    (ne : emptyCellSq U.cell x x ≠ emptyCellSq ref.cell x x)
    (xP : ∀ v < n, Function.Periodic (Wide.cellList Φ v) (x : ZMod b))
    (toff : ¬∀ v < n, Function.Periodic (Wide.cellList Φ v) ((t : ZMod b) + n)) :
    (emptyCellSq U.cell x x - emptyCellSq ref.cell x x) *
      (Wide.cellList Φ n (t + x) - Wide.cellList Φ n t)
      + ∑ v ∈ range n, (emptyCellSq U.cell (x + n - v) x - emptyCellSq ref.cell (x + n - v) x) *
        (Wide.cellList Φ v (t + (n - v : ℕ)) - Wide.cellList Φ v t) = 0 := by
  have fit : a + l < N := h.span_left ▸ I.lt_span
  have two : 2 * b ≤ N := by omega
  have P := empty_long_strict L C bN I pos long
  obtain ⟨_, _, _, _, S, _, V, V₀, words, values⟩ :=
    empty_long_named_pair L C b2 bN I pos long U ref
  obtain ⟨e, e₀⟩ := values x x x0 (by omega) x0 (by omega)
  have eq := empty_pair_positive L C b2 bN two S P words V V₀ n0 nb minimal x0 xb t0 tb
    (by rwa [e, e₀]) xP toff
  rw [e, e₀] at eq
  refine Eq.trans ?_ eq
  congr 1
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨h₁, h₂⟩ := values (x + n - v) x (by have := mem_range.1 hv; omega)
    (by omega) x0 (by omega)
  rw [h₁, h₂]

omit [NeZero b] [NeZero d] in
/-- A physical domain turns with its lists negated and its opening and closing exchanged. -/
theorem emptyDomainTurn (S : Domain h 0 b Φ a l D D') (bN : b ∣ N) :
    Domain h.rot 0 b (fun u z => -Φ u z) (N - (a + l)) l (rotate D) (rotate D') where
  pair := S.pair.rot
  lists := Wide.lists_rot S.lists
  dvd_span := S.dvd_span
  two := S.two
  dvd_offset := Nat.dvd_sub bN (dvd_add S.dvd_offset S.dvd_span)
  fit := by have := S.fit; omega
  weights t ht := by
    change PowerSeries.coeff t (wS (isConnectedSkew_rotate S.pair.left))⁻¹ =
      PowerSeries.coeff t (wS (isConnectedSkew_rotate h.left))⁻¹
    rw [wS_rotate, wS_rotate]
    exact S.weights t ht
  units := S.turned
  turned t ht := by
    change PowerSeries.coeff t (uS (isConnectedSkew_rotate (isConnectedSkew_rotate S.pair.left))) =
      PowerSeries.coeff t (uS (isConnectedSkew_rotate (isConnectedSkew_rotate h.left)))
    rw [rotate_rotate_uS, rotate_rotate_uS]
    exact S.units t ht
  inside p q pq ql := by
    have fit := S.fit
    have e₁ := domEntry_rotate (g := b) h.left h.span_left
      (x := a + (l - q)) (j := a + (l - p)) (by omega) (by omega)
    have e₂ := domEntry_rotate (g := b) S.pair.left S.pair.span_left
      (x := l - q) (j := l - p) (by omega) (by omega)
    rw [show N - (a + (l - p)) = N - (a + l) + p by omega,
      show N - (a + (l - q)) = N - (a + l) + q by omega] at e₁
    rw [show l - (l - p) = p by omega, show l - (l - q) = q by omega] at e₂
    rw [e₁, e₂]
    exact S.inside _ _ (by omega) (by omega)
  cross p q pq qN cross := by
    have fit := S.fit
    have e := domEntry_rotate (g := b) h.left h.span_left
      (x := N - q) (j := N - p) (by omega) (by omega)
    rw [show N - (N - p) = p by omega, show N - (N - q) = q by omega] at e
    rw [e]
    exact S.cross _ _ (by omega) (by omega) (by rcases cross with hl | hr <;> omega)

omit [NeZero d] in
/-- The named reflected cell has the transposed individual square, with coordinates reversed
inside the cell. -/
theorem empty_named_turn {M k : ℕ} (NM : N = M * b) (U : NamedEmptyCell h Φ k) :
    ∃ V : NamedEmptyCell h.rot (fun u z => -Φ u z) (M - 1 - k),
      ∀ x y, 0 < x → x < b → 0 < y → y < b →
        emptyCellSq V.cell x y = emptyCellSq U.cell (b - y) (b - x) := by
  let i := U.cell
  have ik : i.k * b = k * b := congrArg (fun z : ℕ => z * b) U.index
  have fit := i.dom.fit
  have hlow : i.a ≤ i.k * b := i.low
  have hhigh : i.k * b + b ≤ i.a + i.l := i.high
  have kb : k * b + b ≤ N := by have := i.inside; omega
  have kM : k < M := by
    have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
    have e : k * b < M * b := by omega
    exact Nat.lt_of_mul_lt_mul_right e
  have dN : b ∣ N := by rw [NM]; exact dvd_mul_left b M
  let k' := M - 1 - k
  have ek : k' * b = N - (k * b + b) := by
    have kn : k' + (k + 1) = M := by dsimp [k']; omega
    have := congrArg (fun m : ℕ => m * b) kn
    rw [Nat.add_mul, Nat.succ_mul, ← NM] at this
    omega
  let o := N - (i.a + i.l)
  have eo : o = N - (i.a + i.l) := rfl
  have ko : o ≤ k' * b := by omega
  have km : k' * b + b ≤ o + i.l := by omega
  have edge₁ : i.l - (k' * b + b - o) = i.k * b - i.a := by omega
  have edge₂ : i.l - (k' * b - o) = i.k * b + b - i.a := by omega
  let S := emptyDomainTurn i.dom dN
  let j : Wide.CellDomain h.rot 0 (fun u z => -Φ u z) :=
    { k := k'
      inside := by omega
      a := o
      l := i.l
      D := rotate i.D
      D' := rotate i.D'
      dom := S
      low := ko
      high := km
      small := fun p q J pq long inside => by
        have span : span (rotate i.D) = i.l := span_rotate.trans i.dom.pair.span_left
        have W : Wide (rotate i.D) b (k' * b - o) (k' * b + b - o) p q :=
          ⟨J, span.symm ▸ pq, long, inside.1, inside.2⟩
        have vt := W.turn (isConnectedSkew_rotate i.dom.pair.left) span
        rw [SkewGluing.rotate_rotate, edge₁, edge₂] at vt
        exact i.small _ _ vt.1 (i.dom.pair.span_left ▸ vt.2.1) long vt.2.2.2 }
  have labels : ∀ t ≤ i.l, wordX (rotate i.D) t = wordX (rotate A) (o + t) ∧
      wordY (rotate i.D) t = wordY (rotate A) (o + t) := by
    intro t tl
    have tD : t ≤ span i.D := i.dom.pair.span_left.symm ▸ tl
    have tA : o + t ≤ span A := by rw [h.span_left]; omega
    obtain ⟨wx, wy⟩ := U.words (i.l - t) (Nat.sub_le _ _)
    rw [wordX_rotate i.dom.pair.left tD, wordY_rotate i.dom.pair.left tD,
      wordX_rotate h.left tA, wordY_rotate h.left tA, i.dom.pair.span_left, h.span_left,
      show N - (o + t) = i.a + (i.l - t) by omega]
    exact ⟨wy, wx⟩
  refine ⟨⟨j, rfl, labels⟩, fun x y x0 xb y0 yb => ?_⟩
  change ent (cM S.pair.left S.pair.span_left) (k' * b - o + x)
      (i.l - (k' * b - o + y)) = emptyCellSq i (b - y) (b - x)
  rw [Placements.cM_rotate_ent i.dom.pair.left i.dom.pair.span_left,
    show i.l - (k' * b - o + y) = i.k * b - i.a + (b - y) by omega,
    show k' * b - o + x = i.l - (i.k * b - i.a + (b - x)) by omega]
  rfl

/-- The reference cell is read in the root, not in a longer closing. -/
def named_root (L : Lists h 0 b Φ) (bN : b ∣ N) (two : 2 * b ≤ N) :
    NamedEmptyCell h Φ 0 := by
  let cell : Wide.CellDomain h 0 Φ :=
    { k := 0
      inside := by omega
      a := 0
      l := N
      D := A
      D' := B
      dom := Domain.root L bN two
      low := Nat.zero_le _
      high := by omega
      small := fun p q J _ _ c => by
        have p1 := J.one_le
        have p0 := c.1
        simp only [Nat.zero_mul, Nat.sub_zero] at p0
        omega }
  exact ⟨cell, rfl, fun _ _ => by simp [cell]⟩

omit [NeZero d] in
/-- An actual named cell in the turn comes from its mirrored named cell in the given
word. The square identity compares individual kernels, not differences of the two boards. -/
theorem empty_named_unturn (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    {M k : ℕ} (NM : N = M * b) (two : 2 * b ≤ N)
    (Pr : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N (rotate A) h.rot.left) T)
    (V : NamedEmptyCell h.rot (fun u z => -Φ u z) k) :
    ∃ U : NamedEmptyCell h Φ (M - 1 - k),
      ∀ x y, 0 < x → x < b → 0 < y → y < b →
        emptyCellSq V.cell x y = emptyCellSq U.cell (b - y) (b - x) := by
  have kb : k * b + b ≤ N := by simpa only [V.index] using V.cell.inside
  have kM : k < M := Nat.lt_of_mul_lt_mul_right (by omega : k * b < M * b)
  have bN : b ∣ N := by rw [NM]; exact dvd_mul_left b M
  let j := M - 1 - k
  have jb : (j + 1) * b ≤ N := by
    have hj : j + 1 ≤ M := by dsimp [j]; omega
    rw [NM]
    exact Nat.mul_le_mul_right b hj
  obtain ⟨U⟩ := named_empty_cell L C bN two (k := j) (by rw [← Nat.succ_mul]; exact jb)
  obtain ⟨W, trace⟩ := empty_named_turn NM U
  have e : M - 1 - j = k := by dsimp [j]; omega
  have align : ∃ W : NamedEmptyCell h.rot (fun u z => -Φ u z) k,
      ∀ x y, 0 < x → x < b → 0 < y → y < b →
        emptyCellSq W.cell x y = emptyCellSq U.cell (b - y) (b - x) := by
    rw [← e]
    exact ⟨W, trace⟩
  obtain ⟨W', trace'⟩ := align
  exact ⟨U, fun x y x0 xb y0 yb => (named_sq_eq (Wide.chain_neg C) b2 Pr V W'
    (fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩) x0 xb y0 yb).trans (trace' x y x0 xb y0 yb)⟩

omit [NeZero b] in
/-- Negating the profiles, as under the true turn, does not change the delay. -/
theorem empty_delay_neg (x : ZMod b) :
    Placements.delayAt (Wide.cellList (fun u z => -Φ u z)) x =
      Placements.delayAt (Wide.cellList Φ) x := by
  have per (v : ℕ) : Function.Periodic (Wide.cellList (fun u z => -Φ u z) v) x ↔
      Function.Periodic (Wide.cellList Φ v) x :=
    ⟨fun e s => neg_injective (e s), fun e s => congrArg Neg.neg (e s)⟩
  have le (F : ℕ → ZMod b → HField) : Placements.delayAt F x ≤ b := by
    classical
    unfold Placements.delayAt
    split_ifs with hit
    · exact (Nat.find_spec hit).1.le
    · exact le_rfl
  apply le_antisymm
  · exact (Placements.le_delayAt (le _)).2 fun v hv =>
      (per v).1 ((Placements.le_delayAt (le _)).1 le_rfl v hv)
  · exact (Placements.le_delayAt (le _)).2 fun v hv =>
      (per v).2 ((Placements.le_delayAt (le _)).1 le_rfl v hv)

omit [NeZero b] in
private theorem named_root_sq (L : Lists h 0 b Φ) (bN : b ∣ N) (two : 2 * b ≤ N) (x y : ℕ) :
    emptyCellSq (named_root L bN two).cell x y = ent (cM h.left h.span_left) x (N - y) := by
  simp only [named_root, emptyCellSq, Nat.zero_mul, Nat.sub_zero, Nat.zero_add]

omit [NeZero d] in
/-- A minimum taken over differences of any two named cells controls the minimum after
turning, although the initial cell becomes the terminal reference. -/
theorem empty_named_minimum_turn (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    {M : ℕ} (NM : N = M * b) (two : 2 * b ≤ N)
    (Pr : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N (rotate A) h.rot.left) T)
    {n : ℕ}
    (minPair : ∀ {k j} (i : NamedEmptyCell h Φ k) (i' : NamedEmptyCell h Φ j) r s,
      0 < s → s ≤ r → r < b → emptyCellSq i.cell r s ≠ emptyCellSq i'.cell r s →
      n ≤ r - s + min (Placements.delayAt (Wide.cellList Φ) r)
        (Placements.delayAt (Wide.cellList Φ) s)) :
    NamedMinimum h.rot (fun u z => -Φ u z) n := by
  intro i words r s s0 sr rb ne
  have bN : b ∣ N := by rw [NM]; exact dvd_mul_left b M
  let V : NamedEmptyCell h.rot (fun u z => -Φ u z) i.k := ⟨i, rfl, words⟩
  let ref := named_root (Wide.lists_rot L) bN two
  obtain ⟨U, trace⟩ := empty_named_unturn L C b2 NM two Pr V
  obtain ⟨U₀, trace₀⟩ := empty_named_unturn L C b2 NM two Pr ref
  have off := sub_ne_zero.1 ne
  change emptyCellSq V.cell r s ≠ ent (cM h.rot.left h.rot.span_left) r (N - s) at off
  rw [← named_root_sq (Wide.lists_rot L) bN two, trace r s (by omega) rb s0 (by omega),
    trace₀ r s (by omega) rb s0 (by omega)] at off
  have bound := minPair U U₀ (b - s) (b - r) (by omega) (by omega) (by omega) off
  have cast (x : ℕ) (xb : x ≤ b) : ((b - x : ℕ) : ZMod b) = -(x : ZMod b) := by
    rw [Nat.cast_sub xb, ZMod.natCast_self, zero_sub]
  rw [cast s (by omega), cast r (by omega), Placements.delayAt_neg, Placements.delayAt_neg,
    min_comm, show b - s - (b - r) = r - s by omega] at bound
  rwa [empty_delay_neg, empty_delay_neg]

private theorem empty_named_row_line (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) (bN : b ∣ N) (two : 2 * b ≤ N) {E : Diagram} (I : ItemOf A a l E)
    (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    {k n x t : ℕ} (U : NamedEmptyCell h Φ k) (n0 : 0 < n) (nb : n < b)
    (minimal : NamedMinimum h Φ n)
    (x0 : 0 < x) (xb : x + n < b) (t0 : 0 < t) (tb : t + n < b)
    (xP : ∀ v < n, Function.Periodic (Wide.cellList Φ v) (x : ZMod b))
    (toff : ¬∀ v < n, Function.Periodic (Wide.cellList Φ v) ((t : ZMod b) + n)) :
    Wide.cellChange U.cell x x * (Wide.cellList Φ n (t + x) - Wide.cellList Φ n t)
      + ∑ v ∈ range n, Wide.cellChange U.cell (x + n - v) x *
        (Wide.cellList Φ v (t + (n - v : ℕ)) - Wide.cellList Φ v t) = 0 := by
  let ref := named_root L bN two
  have eq (p q : ℕ) :
      emptyCellSq U.cell p q - emptyCellSq ref.cell p q = Wide.cellChange U.cell p q := by
    rw [named_root_sq L bN two]
    rfl
  by_cases z : Wide.cellChange U.cell x x = 0
  · have P := empty_long_strict L C bN I pos long
    have block := (empty_cell_blocks L C b2 bN two P U.cell).1
    rw [z, zero_mul, zero_add]
    refine sum_eq_zero fun v hv => ?_
    have vn := mem_range.1 hv
    have r0 : x ≤ x + n - v := by omega
    have rb : x + n - v < b := by omega
    suffices e : Wide.cellChange U.cell (x + n - v) x = 0 by rw [e, zero_mul]
    by_contra ne
    obtain ⟨y, xy, yr, yne⟩ := block (x + n - v) x x0 r0 rb ne
    have yl := minimal U.cell U.words y y (by omega) le_rfl (by omega) yne
    rw [Nat.sub_self, zero_add, min_self] at yl
    have yy : x < y := lt_of_le_of_ne xy fun e => yne (e ▸ z)
    have yx : 0 < y - x := by omega
    have small : y - x < b := by omega
    have val := ZMod.val_natCast_of_lt (a := y - x) small
    have off' : ((y - x : ℕ) : ZMod b) ≠ 0 := fun c => by rw [c, ZMod.val_zero] at val; omega
    have grow := (Wide.lists_grow C).1 n n0 nb _ off' fun v hv => by
      rw [Nat.cast_sub xy]
      exact ((Placements.le_delayAt nb.le).1 yl v hv).sub_period (xP v hv)
    rw [val] at grow
    omega
  · have row := empty_long_named_positive L C b2 bN I pos long U ref n0 nb minimal x0 xb
      t0 tb (sub_ne_zero.1 (by rwa [eq])) xP toff
    simpa only [eq] using row

/-- The forward delayed row between any two named cells, in the ordered difference of
their whole private squares. The two initial references cancel, even when one placement
has no diagonal change at this phase. -/
theorem empty_named_pair_row (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) (bN : b ∣ N) (two : 2 * b ≤ N) {E : Diagram} (I : ItemOf A a l E)
    (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    {k j n x t : ℕ} (U : NamedEmptyCell h Φ k) (V : NamedEmptyCell h Φ j)
    (n0 : 0 < n) (nb : n < b) (minimal : NamedMinimum h Φ n)
    (x0 : 0 < x) (xb : x + n < b) (t0 : 0 < t) (tb : t + n < b)
    (xP : ∀ v < n, Function.Periodic (Wide.cellList Φ v) (x : ZMod b))
    (toff : ¬∀ v < n, Function.Periodic (Wide.cellList Φ v) ((t : ZMod b) + n)) :
    (emptyCellSq U.cell x x - emptyCellSq V.cell x x) *
      (Wide.cellList Φ n (t + x) - Wide.cellList Φ n t)
      + ∑ v ∈ range n, (emptyCellSq U.cell (x + n - v) x - emptyCellSq V.cell (x + n - v) x) *
        (Wide.cellList Φ v (t + (n - v : ℕ)) - Wide.cellList Φ v t) = 0 := by
  have e₁ := empty_named_row_line L C b2 bN two I pos long U n0 nb minimal x0 xb t0 tb xP toff
  have e₂ := empty_named_row_line L C b2 bN two I pos long V n0 nb minimal x0 xb t0 tb xP toff
  have diff (p q : ℕ) : emptyCellSq U.cell p q - emptyCellSq V.cell p q =
      Wide.cellChange U.cell p q - Wide.cellChange V.cell p q := by
    unfold emptyCellSq Wide.cellChange
    ring
  simp only [diff, sub_mul, sum_sub_distrib]
  linear_combination e₁ - e₂

/-- The minimum over ordered pairs of actual cells closes in both headings. Turning
transposes the two individual squares; subtraction of the two forward rows cancels
the turned initial reference. -/
theorem empty_long_named_diagonals (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) {M : ℕ} (NM : N = M * b) {E : Diagram} (I : ItemOf A a l E)
    (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l) :
    ∀ {k j} (U : NamedEmptyCell h Φ k) (V : NamedEmptyCell h Φ j) x, 0 < x → x < b →
      emptyCellSq U.cell x x = emptyCellSq V.cell x x := by
  have bN : b ∣ N := by rw [NM]; exact dvd_mul_left b M
  have fit : a + l < N := h.span_left ▸ I.lt_span
  have two : 2 * b ≤ N := by omega
  have P := empty_long_strict L C bN I pos long
  let R := named_root L bN two
  let W : Wide A b a (a + l) a l := ⟨pos, I.lt_span, by omega, le_rfl, le_rfl⟩
  have Iᵣ := I.turn h.left h.span_left
  have posᵣ := (W.turn h.left h.span_left).1
  have Pr := empty_long_strict (Wide.lists_rot L) (Wide.chain_neg C) bN Iᵣ posᵣ long
  let ι := (Σ k, NamedEmptyCell h Φ k) × (Σ k, NamedEmptyCell h Φ k)
  let Δ : ι → ℕ → ℕ → HField := fun pair r s =>
    emptyCellSq pair.1.2.cell r s - emptyCellSq pair.2.2.cell r s
  have block (pair : ι) : Placements.Changes (Wide.cellList Φ) 0 (Δ pair) :=
    empty_cell_changes C b2 P (fun _ _ _ _ _ _ _ => Nat.zero_le _) pair.1.2.cell pair.2.2.cell
  have zeros (pair : ι) (x : ℕ) (x0 : 0 < x) (xb : x < b) (ne : Δ pair x x ≠ 0) :
      Function.Periodic (Wide.cellList Φ 0) (x : ZMod b) := by
    have any {k} (U : NamedEmptyCell h Φ k) (ch : emptyCellSq U.cell x x ≠ emptyCellSq R.cell x x) :
        Function.Periodic (Wide.cellList Φ 0) (x : ZMod b) := by
      intro t
      simpa only [Wide.cellList, Nat.cast_zero, add_zero] using
        empty_long_named_zero L C b2 bN I pos long U R x0 xb ch t
    by_cases ch : emptyCellSq pair.1.2.cell x x = emptyCellSq R.cell x x
    · exact any pair.2.2 (fun e => ne (sub_eq_zero.2 (ch.trans e.symm)))
    · exact any pair.1.2 ch
  have result := Placements.delay_stationary (Wide.cellList Φ) Δ (root_reflect L C bN two)
    (Wide.lists_grow C).1 (Wide.lists_grow C).2 (fun pair => (block pair).block)
    (fun pair => (block pair).one) ?_ zeros
  · intro k j U V x x0 xb
    exact sub_eq_zero.1 (result ⟨⟨k, U⟩, ⟨j, V⟩⟩ x x0 xb)
  · intro o pair n n0 nb minAll z z0 zb change t t0 tb toff
    have minPair {k j} (U : NamedEmptyCell h Φ k) (V : NamedEmptyCell h Φ j) r s
        (s0 : 0 < s) (sr : s ≤ r) (rb : r < b)
        (ne : emptyCellSq U.cell r s ≠ emptyCellSq V.cell r s) :
        n ≤ r - s + min (Placements.delayAt (Wide.cellList Φ) r)
          (Placements.delayAt (Wide.cellList Φ) s) :=
      minAll ⟨⟨k, U⟩, ⟨j, V⟩⟩ r s s0 sr rb (sub_ne_zero.2 ne)
    cases o
    · have min : NamedMinimum h Φ n := by
        intro i wi r s s0 sr rb ne
        refine minPair (⟨i, rfl, wi⟩ : NamedEmptyCell h Φ i.k) R r s s0 sr rb ?_
        rw [named_root_sq L bN two]
        exact sub_ne_zero.1 ne
      have dz := minAll pair z z z0 le_rfl (by omega) change
      rw [Nat.sub_self, zero_add, min_self] at dz
      exact empty_named_pair_row L C b2 bN two I pos long pair.1.2 pair.2.2 n0 nb min z0 zb
        t0 tb ((Placements.le_delayAt nb.le).1 dz) toff
    · have min := empty_named_minimum_turn L C b2 NM two Pr minPair
      obtain ⟨U, turn₁⟩ := empty_named_turn NM pair.1.2
      obtain ⟨V, turn₂⟩ := empty_named_turn NM pair.2.2
      have tr (r s : ℕ) (r0 : 0 < r) (rb : r < b) (s0 : 0 < s) (sb : s < b) :
          emptyCellSq U.cell r s - emptyCellSq V.cell r s =
            Placements.oriented b Δ true pair r s := by
        rw [turn₁ r s r0 rb s0 sb, turn₂ r s r0 rb s0 sb]
        rfl
      have dz := minAll pair (b - z) (b - z) (by omega) le_rfl (by omega) change
      rw [Nat.sub_self, zero_add, min_self, Nat.cast_sub (by omega), ZMod.natCast_self,
        zero_sub, Placements.delayAt_neg] at dz
      have zP : ∀ v < n, Function.Periodic (Wide.cellList (fun u s => -Φ u s) v) (z : ZMod b) :=
        fun v vn s => congrArg Neg.neg ((Placements.le_delayAt nb.le).1 dz v vn s)
      have off' : ¬∀ v < n,
          Function.Periodic (Wide.cellList (fun u s => -Φ u s) v) ((t : ZMod b) + n) :=
        fun per => toff fun v vn s => neg_injective (per v vn s)
      have e := empty_named_pair_row (Wide.lists_rot L) (Wide.chain_neg C) b2 bN two
        Iᵣ posᵣ long U V n0 nb min z0 zb t0 tb zP off'
      rw [tr z z z0 (by omega) z0 (by omega)] at e
      rw [sum_congr rfl (g := fun v => Placements.oriented b Δ true pair (z + n - v) z *
          (Wide.cellList (fun u s => -Φ u s) v (t + (n - v : ℕ)) -
            Wide.cellList (fun u s => -Φ u s) v t)) (fun v hv => by
          have vn := mem_range.1 hv
          rw [tr (z + n - v) z (by omega) (by omega) z0 (by omega)])] at e
      simp only [Wide.cellList, neg_sub_neg, mul_sub, sum_sub_distrib] at e ⊢
      linear_combination -e

/-- The two private labels are stationary on the physical empty-width board. -/
theorem empty_long_stationary (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) {M : ℕ} (NM : N = M * b) {E : Diagram} (I : ItemOf A a l E)
    (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l) :
    Induction.StationaryPrivate A b := by
  have b0 : 0 < b := by omega
  have bN : b ∣ N := by rw [NM]; exact dvd_mul_left b M
  have fit : a + l < N := h.span_left ▸ I.lt_span
  have two : 2 * b ≤ N := by omega
  have P := empty_long_strict L C bN I pos long
  let ref := named_root L bN two
  intro label t k t0 tb tN
  have kt : k * b + t ≤ N := h.span_left ▸ tN
  have kb : k * b + b ≤ N := by
    have := Nat.le_of_dvd (show 0 < N - k * b by omega) (Nat.dvd_sub bN (dvd_mul_left b k))
    omega
  obtain ⟨U⟩ := named_empty_cell L C bN two kb
  obtain ⟨E₁, h₁, n₁, hn₁, s, w, labs, ker, _, vis⟩ := empty_cell_window C b2 P U.cell
  obtain ⟨E₂, h₂, n₂, hn₂, u, w', labs', ker', _, vis'⟩ := empty_cell_window C b2 P ref.cell
  have masks := Placements.masks_of_visible w w' fun i j ij => by
    have le := Fin.le_def.1 ij
    have hi := i.isLt
    have hj := j.isLt
    change ent (cM h₁ hn₁) (s + 1 + i.val) (n₁ - (s + 1 + j.val)) =
      ent (cM h₂ hn₂) (u + 1 + i.val) (n₂ - (u + 1 + j.val))
    simp only [add_right_comm _ 1, add_assoc]
    rcases le.lt_or_eq with lt | eq
    · rw [vis _ _ (by omega) (by omega) (by omega), vis' _ _ (by omega) (by omega) (by omega)]
      have ki := U.cell.inside
      have kr := ref.cell.inside
      have cast (m : ℕ) : (((m * b + (i.val + 1) : ℕ) : ℤ) : ZMod b) = (i.val + 1 : ℕ) := by
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      have e := P (j.val - i.val) (by omega) (by omega)
        ((U.cell.k * b + (i.val + 1) : ℕ) : ℤ) ((ref.cell.k * b + (i.val + 1) : ℕ) : ℤ)
        (by unfold Cut.Valid; omega) (by unfold Cut.Valid; omega)
        ((cast U.cell.k).trans (cast ref.cell.k).symm)
      rw [ZMod.castHom_self, RingHom.id_apply, cast] at e
      have pp : ((i.val + 1 : ℕ) : ZMod b) ≠ 0 := fun h =>
        (not_le_of_gt (by omega : i.val + 1 < b))
          (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h))
      have eq := e (Or.inl pp)
      unfold domC at eq
      rwa [ite_eq_left (by omega), ite_eq_left (by omega), Int.toNat_natCast, Int.toNat_natCast,
        show U.cell.k * b + (i.val + 1) + (j.val - i.val) = U.cell.k * b + (j.val + 1) by omega,
        show ref.cell.k * b + (i.val + 1) + (j.val - i.val) =
          ref.cell.k * b + (j.val + 1) by omega] at eq
    · rw [← eq, ker _ _ (by omega) (by omega) (by omega) (by omega),
        ker' _ _ (by omega) (by omega) (by omega) (by omega)]
      exact empty_long_named_diagonals L C b2 NM I pos long U ref _ (by omega) (by omega)
  let i : Fin (b - 1) := ⟨t - 1, by omega⟩
  have mem {F : Diagram} {hF : IsConnectedSkew F} {q v : ℕ} {hq : span F = q}
      (win : Slab.Window hF hq v (b - 1)) (fit : v + t < q) :
      (i ∈ Slab.wS win ↔ wordY F (v + t) = 1) ∧ (i ∈ Slab.wP win ↔ wordX F (v + t) = 1) := by
    have p : (Slab.pos win i).val = v + t := by
      rw [Slab.pos_val]
      change v + 1 + (t - 1) = v + t
      omega
    constructor
    · unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, p, hq]
      exact ⟨fun e => e.2.2, fun e => ⟨mem_univ _, by omega, e⟩⟩
    · unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, p, hq]
      exact ⟨fun e => e.2.1.2, fun e => ⟨mem_univ _, ⟨by omega, e⟩, by omega⟩⟩
  obtain ⟨lp, wx, wy⟩ := labs t t0 tb
  obtain ⟨lp', wx', wy'⟩ := labs' t t0 tb
  have lo := U.cell.low
  have hi := U.cell.high
  have eg := congrArg (fun z : ℕ => z * b) U.index
  obtain ⟨x₁, y₁⟩ := U.words (U.cell.k * b - U.cell.a + t) (by omega)
  have index : U.cell.a + (U.cell.k * b - U.cell.a + t) = k * b + t := by omega
  rw [index] at x₁ y₁
  change wordX E₂ (u + t) = wordX A (0 * b - 0 + t) at wx'
  change wordY E₂ (u + t) = wordY A (0 * b - 0 + t) at wy'
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_add] at wx' wy'
  have mx : wordX A (k * b + t) = 1 ↔ wordX A t = 1 := by
    rw [← x₁, ← wx, ← wx', ← (mem w lp).2, ← (mem w' lp').2, masks.2]
  have my : wordY A (k * b + t) = 1 ↔ wordY A t = 1 := by
    rw [← y₁, ← wy, ← wy', ← (mem w lp).1, ← (mem w' lp').1, masks.1]
  have bin := (closedWord_wordX_wordY h.left).binary (k * b + t) (by omega)
    (by rw [h.span_left]; omega)
  have bin' := (closedWord_wordX_wordY h.left).binary t t0 (by rw [h.span_left]; omega)
  cases label
  · change wordX A (k * b + t) = wordX A t
    rcases bin.1 with e | e <;> rcases bin'.1 with f | f <;> omega
  · change wordY A (k * b + t) = wordY A t
    rcases bin.2 with e | e <;> rcases bin'.2 with f | f <;> omega

/-- Every proper item wider than `b` is at least `2b` by alignment, so the long-item
label argument applies to the wide branch of `subsec:full-read`. -/
theorem empty_long_stationary_of_not_short (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) {M : ℕ} (NM : N = M * b) (wide : ¬ShortItems A b) :
    Induction.StationaryPrivate A b := by
  classical
  have bN : b ∣ N := by rw [NM]; exact dvd_mul_left b M
  unfold ShortItems at wide
  push Not at wide
  obtain ⟨p, q, J, proper, long⟩ := wide
  have epq : p + (q - p) = q := by have := J.lt; omega
  have J' : IsPositiveItem (wordX A) (wordY A) p (p + (q - p)) := by rwa [epq]
  let I := itemWord_spec h.left J' (by rwa [epq])
  have two := (L.wide C ((ZMod.natCast_eq_zero_iff _ _).2 bN) I J' long).2.2.1
  exact empty_long_stationary L C b2 NM I J' two

/-- The long-item alternative of `subsec:empty-colors`: one lower physical comparison,
with no scalar or post input and no hypothesis on the other comparison. -/
theorem hasEmptyChart_of_long_item (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) (bN : b ∣ N) {E : Diagram} (I : ItemOf A a l E)
    (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l) :
    HasEmptyChart A b := by
  obtain ⟨M, e⟩ := bN
  have NM : N = M * b := by rw [e, mul_comm]
  have fit : a + l < N := h.span_left ▸ I.lt_span
  have M2 : 2 ≤ M := by
    by_contra! small
    have e : M * b ≤ 1 * b := Nat.mul_le_mul_right _ (by omega)
    omega
  exact hasEmptyChart_of_stationary h.left b2 M2 (h.span_left.trans NM)
    (empty_long_stationary L C b2 NM I pos long)

end SkewExistenceAyb.CellComp
