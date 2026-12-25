/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongFiberDomains

/-!
# Zero targets at long-child terminals

A vanishing canonical target still has a genuinely strict derivative domain. If its tested
column is the terminal of a longer child, the parent column is its actual gauge border,
not the intrinsic zero of the child. This module isolates that physical correction.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G D E : Diagram} {N b c d a l p w : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- The actual parent kernel on a wide child's terminal is its true opening gauge border.
The corresponding canonical entry is the child's zero closing axis. -/
theorem zero_target_terminal_border {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w) {x : ℕ}
    (px : p ≤ x) (xJ : x < p + w) :
    let I := itemWord_spec H.pair.left pos proper
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.ent x (p + w : ℕ) = -(coeff (x - p) (I.nu H.pair.left) * (chi I.connected)⁻¹) ∧
      domEntry (b + c) D H.pair.left x (p + w) = 0 ∧
      (∀ s, 0 < s → s < b → coeff s (I.nu H.pair.left) = 0) := by
  let I := itemWord_spec H.pair.left pos proper
  let B := H.pair.turn.board (0 + c) H.lists.reach
  have fit : p + w < l := H.pair.span_left ▸ proper
  have lists := (natural_domains H.pair H.lists).1
  have al := long_item_alignment H.pair H.lists growth I pos wide
  have val : B.ent (x : ℤ) ((p + w : ℕ) : ℤ) =
      ent (cM H.pair.left H.pair.span_left) x (l - (p + w)) := by
    have e := lists.ent (p + w - x) x
    have stop : x + (p + w - x) = p + w := by omega
    rw [stop, entryAt_eq H.pair.left H.pair.span_left (by omega), stop] at e
    exact e
  refine ⟨?_, ?_, al.2.2.2.1⟩
  · rw [val]
    have border := I.closing_col H.pair.left H.pair.span_left (x := x - p) (by omega)
    rw [show p + (x - p) = x by omega] at border
    exact border
  · exact long_grid_long_terminal_target H.pair.left I pos wide xJ

/-- At a wide-child terminal, a clipped first arm with positive border offset below `b`
is genuinely zero by the child's calibrated gauge. The extreme at offset zero is kept. -/
theorem zero_target_terminal_low_border {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w x : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    (px : p < x) (xJ : x < p + w) (near : x - p < b) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.ent x (p + w : ℕ) = 0 := by
  have border := zero_target_terminal_border H growth pos proper wide (x := x) (by omega) xJ
  have ν := border.2.2 (x - p) (by omega) near
  dsimp only at border ⊢
  rw [border.1, ν, zero_mul, neg_zero]

/-- At a real long-child terminal the parent entry in a clipped first arm is exactly its
border coefficient. It is zero below the calibrated width, but the extreme at offset
zero is retained as an actual nonzero value. -/
theorem zero_target_terminal_entry {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w x : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w) (px : p ≤ x) (xJ : x < p + w) :
    let K := itemWord_spec H.pair.left pos proper
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.ent x (p + w : ℕ) =
        -(coeff (x - p) (K.nu H.pair.left) * (chi K.connected)⁻¹) ∧
      (0 < x - p → x - p < b → B.ent x (p + w : ℕ) = 0) ∧
      (x = p → B.ent x (p + w : ℕ) ≠ 0) := by
  have e := zero_target_terminal_border H growth pos proper wide px xJ
  refine ⟨e.1, fun x0 xb => ?_, ?_⟩
  · exact zero_target_terminal_low_border H growth pos proper wide (by omega) xJ xb
  · intro xp
    subst x
    dsimp only at e ⊢
    rw [e.1, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      (constantCoeff_nu _ H.pair.left).1, one_mul, neg_ne_zero]
    exact inv_ne_zero (chi_ne_zero _)

/-- A canonical zero has a strict physical derivative domain whenever the two tested
sites are genuinely interior. Its local start is either before the selected domain, in
which case the target is a true crossing zero, or is nonnegative and the target is the
actual intrinsic canonical zero. Boundary contacts are not collapsed into either case. -/
theorem zero_target_selected_alternative {h : Coequal F G N}
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (place : LongInterval F N b c d) {X T t : ℕ} (Tc : c < T) (tb : t ≤ b)
    (window : InWindow N b T X) (startpriv : (X : ZMod d) ≠ 0)
    (zero : domEntry (b + c) F h.left X (X + T) = 0) :
    ∃ a l D D', ∃ H : LongTestDomain h b c d Fu a l D D', ∃ z : ℤ,
      z = (X : ℤ) - a ∧
      0 < X + t - c - a ∧ X + t - c - a < l ∧
      0 < X + T - a ∧ X + T - a < l ∧
      Smallest D (b + c) l (X + t - c - a) (X + T - a) ∧
      ((z < 0 ∧ shifted (b + c) h a z (X + T - a : ℕ) = 0) ∨
       (∃ x : ℕ, (x : ℤ) = z ∧ 0 < x ∧ x + T < l ∧
         domEntry (b + c) D H.pair.left x (x + T) = 0)) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have c0 := S.width
  have w1 := window.1
  have w2 := window.2
  have fit : c ≤ X + t := by omega
  obtain ⟨a, l, D, D', H, z, zdef, i0, il, j0, jl, ei, ej, _, small⟩ :=
    exists_long_test_coordinates h S growth place (x := X) (T := T) (t := t) fit
      (by omega) (by omega) (by omega) (by omega)
  refine ⟨a, l, D, D', H, z, zdef, i0, il, j0, jl, small, ?_⟩
  by_cases neg : z < 0
  · exact Or.inl ⟨neg, H.shifted_left neg (by exact_mod_cast j0) (by omega)⟩
  have zn : 0 ≤ z := by omega
  let x := z.toNat
  have xz : (x : ℤ) = z := Int.toNat_of_nonneg zn
  have ax : a + x = X := by omega
  have stop : X + T - a = x + T := by omega
  have xl : x + T < l := by omega
  have xzero : x ≠ 0 := by
    intro eq
    apply startpriv
    have eq' : X = a := by omega
    rw [eq']
    exact (ZMod.natCast_eq_zero_iff _ _).2 (S.dvd.trans H.offset)
  have localEq := H.inside x (x + T) (by omega) xl.le
  rw [ax, show a + (x + T) = X + T by omega] at localEq
  exact Or.inr ⟨x, xz, Nat.pos_of_ne_zero xzero, xl, localEq.symm.trans zero⟩

/-- If a high first moving arm sees the terminal of a real wide child, the retained
column is inside the current domain and its exact coefficient is the parent's gauge border.
This is the residual case not covered by the nonterminal transfer. -/
theorem zero_target_high_first_terminal {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (I0 : 0 < I) (_Il : I < l) (_J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (_rowpriv : (I : ZMod b) ≠ 0) (small : Smallest D (b + c) l I J) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.ent (z - u) J = 0 ∨
      ∃ p w, ∃ pos : IsPositiveItem (wordX D) (wordY D) p (p + w),
        ∃ proper : p + w < span D, b + c < w ∧ J = p + w ∧
          ∃ x : ℕ, (x : ℤ) = z - u ∧ p ≤ x ∧ x < J ∧
            let K := itemWord_spec H.pair.left pos proper
            B.ent (z - u) J = -(coeff (x - p) (K.nu H.pair.left) * (chi K.connected)⁻¹) ∧
              (0 < x - p → x - p < b → B.ent (z - u) J = 0) ∧
              (x = p → B.ent (z - u) J ≠ 0) := by
  classical
  let B := H.pair.turn.board (0 + c) H.lists.reach
  have lists := (natural_domains H.pair H.lists).1
  change B.ent (z - u) J = 0 ∨ _
  by_cases neg : z - u < 0
  · left
    have e := lists.neg (z - u) (T + u) neg
    have stop : z - u + (T + u : ℕ) = J := by push_cast; omega
    rwa [stop] at e
  have zn : 0 ≤ z := by omega
  let x := z.toNat
  have xz : (x : ℤ) = z := Int.toNat_of_nonneg zn
  have ux : u ≤ x := by omega
  have fit : c ≤ x + t := by omega
  have Ieq : I = x + t - c := by omega
  have Jeq : J = x + T := by omega
  have deep : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w) := by
    simpa only [← Ieq, ← Jeq] using H.deepest small
  by_cases nt : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → x + T ≠ p + w
  · left
    have zero := short_high_first_tail_zero H.pair H.lists growth Tc t0 tb ub fit (by omega) nt deep
    change B.ent (z - u) J = 0
    rw [Jeq, ← xz]
    exact zero
  · push Not at nt
    obtain ⟨p, w, pos, proper, wide, terminal⟩ := nt
    let K := itemWord_spec H.pair.left pos proper
    let v := x - u
    have vJ : v < p + w := by dsimp [v]; omega
    by_cases pv : p ≤ v
    · right
      refine ⟨p, w, pos, proper, wide, by omega, v, by dsimp [v]; omega, pv, by omega, ?_⟩
      have exactBorder := zero_target_terminal_entry H growth pos proper wide pv vJ
      dsimp only at exactBorder ⊢
      have ve : (((v : ℕ) : ℤ)) = z - u := by dsimp [v]; omega
      rw [← ve, show J = p + w by omega]
      exact exactBorder
    · left
      have cut : IsCut D (p - 1) := K.cut_left
      have zero := cM_eq_zero_of_cut H.pair.left H.pair.span_left cut
        (i := v) (j := p + w) (by omega) (by have := pos.lt; omega) (by
          have := H.pair.span_left ▸ proper
          omega)
      have e := lists.ent (T + u) v
      have ve : (((v : ℕ) : ℤ)) = z - u := by dsimp [v]; omega
      have stop : v + (T + u) = J := by dsimp [v]; omega
      rw [ve, stop, entryAt_eq H.pair.left H.pair.span_left (by omega), stop,
        show J = p + w by omega, zero] at e
      rw [show J = p + w by omega]
      exact e

/-- If the first high arm is nonzero at a long-child terminal, its border offset is
either the genuine extreme or at least `b`; every positive offset below `b` vanishes. -/
theorem zero_target_high_first_residual {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0) (small : Smallest D (b + c) l I J)
    (nonzero : (H.pair.turn.board (0 + c) H.lists.reach).ent (z - u) J ≠ 0) :
    ∃ p w, ∃ pos : IsPositiveItem (wordX D) (wordY D) p (p + w),
      ∃ proper : p + w < span D, b + c < w ∧ J = p + w ∧
        ∃ x : ℕ, (x : ℤ) = z - u ∧ p ≤ x ∧ x < J ∧
          (x = p ∨ b ≤ x - p) ∧
          let K := itemWord_spec H.pair.left pos proper
          (H.pair.turn.board (0 + c) H.lists.reach).ent (z - u) J =
            -(coeff (x - p) (K.nu H.pair.left) * (chi K.connected)⁻¹) := by
  have alt := zero_target_high_first_terminal H growth Tc t0 tb ub I0 Il J0 Jl ei ej rowpriv small
  rcases alt with zero | ⟨p, w, pos, proper, wide, terminal, x, xz, px, xJ, border, low, _⟩
  · exact (nonzero zero).elim
  refine ⟨p, w, pos, proper, wide, terminal, x, xz, px, xJ, ?_, border⟩
  by_cases same : x = p
  · exact Or.inl same
  · exact Or.inr (by
      by_contra! lt
      exact nonzero (low (by omega) lt))


/-- The mixed comparison is already unconditional in the equal-zero and both-nonzero
cases. The only outstanding alternative is genuinely zero versus nonzero. -/
theorem zero_target_comparison_cases (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (place : LongInterval F N b c d)
    {X Y T : ℕ} (Tc : c < T) (Tb : b ≤ T)
    (wyX : InWindow N b T X) (wyY : InWindow N b T Y)
    (same : (X : ZMod b) = Y) (grid : ((X + T : ℕ) : ZMod b) = c)
    (startpriv : (X : ZMod d) ≠ 0)
    (two : ∀ v v', InWindow N b T v → InWindow N b T v' → (v : ZMod b) = v' →
      (v : ZMod d) ≠ 0 → (v : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left v (v + T) =
        domEntry (b + c) F h.left v' (v' + T))
    (higher : ∀ u, 0 < u → u < b →
      PrivCompared S.dvd N c (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    domEntry (b + c) F h.left X (X + T) = domEntry (b + c) F h.left Y (Y + T) ∨
      ((domEntry (b + c) F h.left X (X + T) = 0 ∧
          domEntry (b + c) F h.left Y (Y + T) ≠ 0) ∨
        (domEntry (b + c) F h.left X (X + T) ≠ 0 ∧
          domEntry (b + c) F h.left Y (Y + T) = 0)) := by
  by_cases xzero : domEntry (b + c) F h.left X (X + T) = 0
  · by_cases yzero : domEntry (b + c) F h.left Y (Y + T) = 0
    · exact Or.inl (xzero.trans yzero.symm)
    · exact Or.inr (Or.inl ⟨xzero, yzero⟩)
  · by_cases yzero : domEntry (b + c) F h.left Y (Y + T) = 0
    · exact Or.inr (Or.inr ⟨xzero, yzero⟩)
    · exact Or.inl (long_fiber_high_compared_nonzero S growth place Tc Tb wyX wyY same
        grid startpriv xzero yzero two higher)

omit [NeZero b] [NeZero d] in
/-- At a strict wide terminal, a nonzero canonical target at the same ending column
forces the two starts to lie in different actual derivative domains. This rules out
the tempting but invalid repair of comparing them in one root or relabeled child. -/
theorem zero_target_same_domain_impossible {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E)
    {p w x y : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    (_xJ : x < p + w) (yJ : y < p + w)
    (nonzero : domEntry (b + c) F h.left (a + y) (a + (p + w)) ≠ 0) : False := by
  let K := itemWord_spec H.pair.left pos proper
  have zero := long_grid_long_terminal_target H.pair.left K pos wide (x := y) yJ
  have fit : p + w ≤ l := by have := H.pair.span_left ▸ proper; omega
  have inside := H.inside y (p + w) yJ fit
  exact nonzero (inside.trans zero)

/-- At a physical wide-child terminal, a nonzero weighted high first arm has an explicit
remaining gauge-border form. The child extreme and the offsets at least `b` are retained;
the fixed and second high families are genuine zeros. -/
theorem zero_target_high_ordered_residual {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0) (small : Smallest D (b + c) l I J)
    (nonzero : (H.pair.turn.board (0 + c) H.lists.reach).arms z T t I J u ≠ 0) :
    ∃ p w, ∃ pos : IsPositiveItem (wordX D) (wordY D) p (p + w),
      ∃ proper : p + w < span D, b + c < w ∧ J = p + w ∧
        ∃ x : ℕ, (x : ℤ) = z - u ∧ p ≤ x ∧ x < J ∧
          (x = p ∨ b ≤ x - p) ∧
          let K := itemWord_spec H.pair.left pos proper
          let B := H.pair.turn.board (0 + c) H.lists.reach
          B.arms z T t I J u =
            (B.arm u I + B.arm u (l - t)) *
              (-(coeff (x - p) (K.nu H.pair.left) * (chi K.connected)⁻¹)) := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) H.lists.dvd
  have step := H.lists.step
  have second : B.ent I ((J : ℤ) + t - c + u) = 0 := by
    by_cases zn : z < 0
    · have ib : I < b := by omega
      let q := I + T + u
      have big : b + c < T + u := by omega
      have lists := (natural_domains H.pair H.lists).1
      have entry := lists.ent (T + u) I
      have qe : I + (T + u) = q := by dsimp [q]; omega
      rw [qe] at entry
      have padded : B.ent I (q : ℤ) = 0 := by
        by_cases fit : I + (T + u) ≤ l
        · have large := long_canonical_large H.pair.left H.pair.span_left
            (x := I) (T := T + u) big
          rw [qe, long_near_domEntry H.pair H.lists growth (x := I) (j := q) (Or.inl ib)] at large
          rw [entryAt_eq H.pair.left H.pair.span_left fit, qe, large] at entry
          exact entry
        · rw [entryAt, ite_eq_right fit] at entry
          exact entry
      have stop : ((J : ℤ) + t - c + u) = (q : ℤ) := by dsimp [q]; omega
      rwa [stop]
    · have zn : 0 ≤ z := by omega
      let x := z.toNat
      have xz : (x : ℤ) = z := Int.toNat_of_nonneg zn
      have fit : c ≤ x + t := by omega
      have Ieq : I = x + t - c := by omega
      have Jeq : J = x + T := by omega
      have rp : ((x + t - c : ℕ) : ZMod b) ≠ 0 := by rwa [← Ieq]
      have deep : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
          p + w < span D → b + c < w →
          ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w) := by
        simpa only [← Ieq, ← Jeq] using H.deepest small
      have zero := short_high_second_tail_zero H.pair H.lists growth Tc t0 tb ub fit rp deep
      change B.ent I ((J : ℤ) + t - c + u) = 0
      rw [Ieq, Jeq]
      exact zero
  have openzero : B.ent ((t : ℤ) - T - u) t = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have closezero : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u) = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have arms : B.arms z T t I J u =
      (B.arm u I + B.arm u (l - t)) * B.ent (z - u) J := by
    unfold Board.arms
    have be : B.e = c := by change 0 + c = c; omega
    have bl : B.l = l := rfl
    rw [be, bl]
    rw [bl] at closezero
    rw [second, openzero, closezero]
    ring
  have firstne : B.ent (z - u) J ≠ 0 := by
    intro zero
    apply nonzero
    change B.arms z T t I J u = 0
    rw [arms, zero, mul_zero]
  obtain ⟨p, w, pos, proper, wide, terminal, x, xz, px, xJ, offset, border⟩ :=
    zero_target_high_first_residual H growth Tc t0 tb ub I0 Il J0 Jl ei ej rowpriv small firstne
  refine ⟨p, w, pos, proper, wide, terminal, x, xz, px, xJ, offset, ?_⟩
  dsimp only
  change B.arms z T t I J u = _
  rw [arms, border]

end SkewExistenceAyb.Offsets
