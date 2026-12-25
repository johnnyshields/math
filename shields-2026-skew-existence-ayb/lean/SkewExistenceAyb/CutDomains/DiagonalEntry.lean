/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.DiagonalStrip

/-!
# The diagonal entries of the smallest domain

`diagEntry g A y` is the diagonal entry at `y` of the word of the smallest item of width larger
than `g` containing `y` in its interior, recursively.

* `diagEntry_rotate`: it commutes with the turn.
* `raw_diag`: in a domain, the diagonal entry at a private position, within `b` of an end of every
  wide item around it, is that of the smallest domain (`subsec:full-domains`).
* `Sub.child_diag`, `Sub.exists_inner_diag`: the domains of a start keep these entries.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

/-- **The diagonal entry of the smallest domain.** -/
noncomputable def diagEntry (g : ℕ) (A : Diagram) (hA : IsConnectedSkew A) (y : ℕ) : HField := by
  classical
  exact if h : ∃ al : ℕ × ℕ, Wide A g y (y + 1) al.1 al.2 ∧ al.1 < y then
    let w := Classical.choose_spec h
    diagEntry g (itemWord hA w.1.1 w.1.2.1) (itemWord_spec hA w.1.1 w.1.2.1).connected
      (y - (Classical.choose h).1)
  else SkewExistenceAyb.ent (cM hA rfl) y (span A - y)
termination_by span A
decreasing_by
  have w := Classical.choose_spec h
  rw [(itemWord_spec hA w.1.1 w.1.2.1).span_eq]
  have := w.1.1.one_le
  have := w.1.2.1
  omega

variable {F G D D' A : Diagram} {N a l b c x y m g : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

theorem diagEntry_item (hA : IsConnectedSkew A) {a l : ℕ} (ay : a < y)
    (w : Wide A g y (y + 1) a l) :
    diagEntry g A hA y
      = diagEntry g (itemWord hA w.1 w.2.1) (itemWord_spec hA w.1 w.2.1).connected (y - a) := by
  classical
  have h : ∃ al : ℕ × ℕ, Wide A g y (y + 1) al.1 al.2 ∧ al.1 < y := ⟨(a, l), w, ay⟩
  rw [diagEntry, dite_eq_left h]
  have w' := (Classical.choose_spec h).1
  have e := item_unique w'.1 w.1 (Nat.lt_succ_self y) w'.2.2.2.1 w'.2.2.2.2 w.2.2.2.1 w.2.2.2.2
  have pair : Classical.choose h = (a, l) := Prod.ext e.1 e.2
  have key : ∀ (al : ℕ × ℕ) (w1 : IsPositiveItem (wordX A) (wordY A) al.1 (al.1 + al.2))
      (w2 : al.1 + al.2 < span A), al = (a, l) →
      diagEntry g (itemWord hA w1 w2) (itemWord_spec hA w1 w2).connected (y - al.1)
        = diagEntry g (itemWord hA w.1 w.2.1) (itemWord_spec hA w.1 w.2.1).connected (y - a) := by
    rintro al w1 w2 rfl
    rfl
  exact key _ w'.1 w'.2.1 pair

theorem diagEntry_root (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N)
    (h : ∀ a l, Wide A g y (y + 1) a l → ¬a < y) :
    diagEntry g A hA y = SkewExistenceAyb.ent (cM hA hN) y (N - y) := by
  classical
  subst hN
  rw [diagEntry, dite_eq_right fun ⟨al, c, d⟩ => h al.1 al.2 c d]

/-- The diagonal entry depends on the word only. -/
theorem diagEntry_congr {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    {l : ℕ} (hl : span D = l) (hl' : span D' = l)
    (hw : ∀ k ≤ l, wordX D k = wordX D' k ∧ wordY D k = wordY D' k) (y : ℕ) :
    diagEntry g D hD y = diagEntry g D' hD' y := by
  induction l using Nat.strong_induction_on generalizing D D' y with
  | _ l ih =>
    have height : ∀ k ≤ l, wordHeight (wordX D) (wordY D) k = wordHeight (wordX D') (wordY D') k :=
      fun k hk => sum_congr rfl fun i hi => by
        rw [mem_range] at hi
        rw [(hw i (by omega)).1, (hw i (by omega)).2]
    have item : ∀ a b, b < l → (IsPositiveItem (wordX D) (wordY D) a b ↔
        IsPositiveItem (wordX D') (wordY D') a b) := by
      intro a b hb
      constructor
      · intro c
        have := c.lt
        exact ⟨c.one_le, c.lt, (height _ (by omega)).symm.trans c.cut,
          (height _ (by omega)).symm.trans c.ret,
          fun k h1 h2 => (height k (by omega)) ▸ c.above k h1 h2⟩
      · intro c
        have := c.lt
        exact ⟨c.one_le, c.lt, (height _ (by omega)).trans c.cut,
          (height _ (by omega)).trans c.ret,
          fun k h1 h2 => (height k (by omega)).symm ▸ c.above k h1 h2⟩
    by_cases h : ∃ al : ℕ × ℕ, Wide D g y (y + 1) al.1 al.2 ∧ al.1 < y
    · obtain ⟨⟨a, m⟩, w, ay⟩ := h
      have am : a + m < l := hl ▸ w.2.1
      have w' : Wide D' g y (y + 1) a m :=
        ⟨(item _ _ am).1 w.1, by omega, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩
      have spec := itemWord_spec hD w.1 w.2.1
      have spec' := itemWord_spec hD' w'.1 w'.2.1
      have := w.1.one_le
      rw [diagEntry_item hD ay w, diagEntry_item hD' ay w']
      refine ih m (by omega) spec.connected spec'.connected spec.span_eq spec'.span_eq
        (fun k hk => ?_) _
      rw [spec.wordX_eq k hk, spec'.wordX_eq k hk, spec.wordY_eq k hk, spec'.wordY_eq k hk]
      exact hw (a + k) (by omega)
    have h' : ∀ a m, Wide D' g y (y + 1) a m → ¬a < y := fun a m w ay => h ⟨(a, m), by
      have am : a + m < l := hl' ▸ w.2.1
      exact ⟨(item _ _ am).2 w.1, by omega, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩, ay⟩
    rw [diagEntry_root hD hl fun a m w ay => h ⟨(a, m), w, ay⟩, diagEntry_root hD' hl' h',
      cM_congr hD hD' hl hl' hw]

/-- A wide item around a diagonal position in its interior, turned. -/
private theorem diag_wide_turn (hA : IsConnectedSkew A) {a l N : ℕ} (hN : span A = N)
    (w : Wide A g y (y + 1) a l) (ay : a < y) :
    Wide (rotate A) g (N - y) (N - y + 1) (N - (a + l)) l ∧ N - (a + l) < N - y := by
  have w' := w.turn hA hN
  have h2 : a + l < N := hN ▸ w.2.1
  have h5 : y + 1 ≤ a + l := w.2.2.2.2
  exact ⟨⟨w'.1, w'.2.1, w'.2.2.1, by omega, by omega⟩, by omega⟩

/-- **The turn.** -/
theorem diagEntry_rotate (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N) (yN : y ≤ N) :
    diagEntry g (rotate A) (isConnectedSkew_rotate hA) (N - y) = diagEntry g A hA y := by
  have hsp : span (rotate A) = N := span_rotate.trans hN
  induction N using Nat.strong_induction_on generalizing A y with
  | _ N ih =>
    by_cases h : ∃ al : ℕ × ℕ, Wide A g y (y + 1) al.1 al.2 ∧ al.1 < y
    · obtain ⟨⟨a, l⟩, w, ay⟩ := h
      dsimp only at ay
      obtain ⟨w', ay'⟩ := diag_wide_turn hA hN w ay
      have spec := itemWord_spec hA w.1 w.2.1
      have spec' := itemWord_spec (isConnectedSkew_rotate hA) w'.1 w'.2.1
      have turned := spec.turn hA hN
      have h1 := w.1.one_le
      have h2 : a + l < N := hN ▸ w.2.1
      have h5 : y + 1 ≤ a + l := w.2.2.2.2
      rw [diagEntry_item hA ay w, diagEntry_item (isConnectedSkew_rotate hA) ay' w']
      have srot : span (rotate (itemWord hA w.1 w.2.1)) = l := span_rotate.trans spec.span_eq
      rw [diagEntry_congr (g := g) spec'.connected (isConnectedSkew_rotate spec.connected)
        spec'.span_eq srot (fun k hk => by
          rw [spec'.wordX_eq k hk, spec'.wordY_eq k hk, turned.wordX_eq k hk, turned.wordY_eq k hk]
          exact ⟨rfl, rfl⟩),
        show N - y - (N - (a + l)) = l - (y - a) by omega]
      exact ih l (by omega) spec.connected spec.span_eq (by omega) srot
    have h' : ∀ a l, Wide (rotate A) g (N - y) (N - y + 1) a l → ¬a < N - y := by
      intro a l w ay
      obtain ⟨w2, ay2⟩ := diag_wide_turn (isConnectedSkew_rotate hA) hsp w ay
      have e : rotate (rotate A) = A := SkewGluing.rotate_rotate
      have al : a + l < N := hsp ▸ w.2.1
      have h5 : N - y + 1 ≤ a + l := w.2.2.2.2
      rw [e] at w2
      rw [show N - (N - y) = y by omega] at w2 ay2
      exact h ⟨(_, _), w2, ay2⟩
    rw [diagEntry_root (isConnectedSkew_rotate hA) hsp h',
      diagEntry_root hA hN fun a l w ay => h ⟨(a, l), w, ay⟩, cM_rotate hA hN hsp,
      show N - (N - y) = y by omega]
    exact SkewExistenceAyb.Placements.ent_transpose _ _ _

/-- The diagonal entries of the smallest domain of `E`, at private positions, are those of the word
at the offset `a`. -/
def DiagChain (h : Coequal F G N) (b c : ℕ) (E : Diagram) (hE : IsConnectedSkew E) (l a : ℕ) :
    Prop :=
  ∀ y, 0 < y → y < l → (y : ZMod b) ≠ 0 → (y : ZMod b) ≠ c →
    diagEntry (b + c) E hE y = diagEntry (b + c) F h.left (a + y)

theorem DiagChain.root : DiagChain h b c F h.left N 0 := fun y _ _ _ _ => by rw [Nat.zero_add]

variable {k : Coequal D D' l}

/-- A wide item of a domain is a domain, whose diagonal entries of the smallest domain are those
of the given domain. -/
theorem Sub.child_diag {k : Coequal D D' l}
    {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}
    (S : Sub h hreach b c B k kr a) (cb : c < b) (least : ∀ p, Periodic B p → p = 0)
    {a' l' : ℕ} (hpos : IsPositiveItem (wordX D) (wordY D) a' (a' + l')) (al : a' + l' < l)
    (wide : b + c < l') :
    ∃ (E E' : Diagram) (k' : Coequal E E' l')
      (kr' : ∀ i j, i + j + 0 < l' → SkewExistenceAyb.ent k'.xM i j = 0),
      b ∣ a' ∧ (l' : ZMod b) = c ∧ Sub h hreach b c B k' kr' (a + a') ∧
        ∀ y, 0 < y → y < l' →
          diagEntry (b + c) E k'.left y = diagEntry (b + c) D k.left (a' + y) := by
  have b0 : 0 < b := by omega
  have N2 := S.two
  have alF : a' + l' < span D := k.span_left.symm ▸ al
  have hD := itemWord_spec k.left hpos alF
  obtain ⟨ha, hl, long, ν1, μ1⟩ := lower_alignment S.facts cb N2 least hD hpos wide
  have rr : k.ReachLE 0 := fun i j _ _ ij => kr i j (by omega)
  obtain ⟨E', M, -⟩ := k.reach_match_item rr hD hpos (by omega)
  have reach := item_reach kr M
  have facts : LowerFacts (M.coequal.board 0 reach) b c B := by
    obtain ⟨-, W⟩ := child_lists kr (listsAt_of_facts S.facts cb N2) cb M ha (by omega) ν1 μ1
    exact facts_of_listsAt W cb (funext fun z => ite_eq_left rfl) S.facts.odd hl
  have U := Offsets.commonUnits_item (g := b) (n := b) M.left k.left ν1 μ1 le_rfl
  have az : (a' : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  -- a position of the item as a position of the domain
  have valid : ∀ v x, Valid l' b c v x → Valid l b c v (a' + x) := by
    intro v x V
    have nd : ¬b ∣ a' + x ↔ ¬b ∣ x := by rw [Nat.dvd_add_right ha]
    have := V.le
    have := V.fit
    exact
      { le := by omega
        fit := by omega
        diag := fun v0 => by
          obtain ⟨d1, d2, d3⟩ := V.diag v0
          exact ⟨by omega, by omega, fun c0 => nd.2 (d3 c0)⟩
        joint := fun c0 vc => nd.2 (V.joint c0 vc) }
  have cast : ∀ x : ℕ, ((a' + x : ℕ) : ZMod b) = x := fun x => by rw [Nat.cast_add, az, zero_add]
  have diag : ∀ y, 0 < y → y < l' →
      diagEntry (b + c) (itemWord k.left hpos alF) M.coequal.left y
        = diagEntry (b + c) D k.left (a' + y) := fun y y0 yl => by
    have W : Wide D (b + c) (a' + y) (a' + y + 1) a' l' :=
      ⟨hpos, alF, wide, by omega, by omega⟩
    rw [diagEntry_item k.left (by omega) W, show a' + y - a' = y by omega]
  refine ⟨_, _, M.coequal, reach, ha, hl, ?_, diag⟩
  have fit := S.fit
  refine
    { facts := facts
      two := by omega
      offset := Nat.dvd_add S.offset ha
      fit := by omega
      units := ⟨fun t ht => (S.units.left t ht).trans (U.left t ht),
        fun t ht => (S.units.right t ht).trans (U.right t ht)⟩
      arms := fun v x i vb V V' e => by
        rw [item_arm S.facts cb N2 M ha hl long ν1 μ1 vb V (valid v x V) (cast x).symm,
          S.arms v (a' + x) i vb (valid v x V) V' (by rw [cast, e])]
      deriv := fun v x i t vb V V' e vt t0 tl strict => by
        have st : v < t ∨ ¬b ∣ a' + x - v := by
          rcases strict with s | s
          · exact Or.inl s
          · have := V.le
            rw [show a' + x - v = a' + (x - v) by omega, Nat.dvd_add_right ha]
            exact Or.inr s
        rw [deriv_reference S.facts cb N2 least M ha hl long ν1 μ1 vb V (valid v x V)
          (cast x).symm vt t0 tl strict]
        exact S.deriv v (a' + x) i t vb (valid v x V) V' (by rw [cast, e]) vt t0 (by omega) st
      opening := fun p j pj jb => by
        rw [strip_entry S.facts cb least M (by omega) ν1 μ1 (x := p) (j := j) pj.le (by omega) jb
          (Or.inl pj)]
        exact S.opening p j pj jb
      closing := fun p j pj jb => by
        have e : M.turn.left.mu k.rot.left = M.left.nu k.left := by
          change uS (isConnectedSkew_rotate M.turn.left.connected)
              * (uS (isConnectedSkew_rotate k.rot.left))⁻¹ = uS M.left.connected * (uS k.left)⁻¹
          rw [uS_congr_diagram (isConnectedSkew_rotate M.turn.left.connected) M.left.connected
              (SkewGluing.rotate_rotate (D := itemWord k.left hpos alF)),
            uS_congr_diagram (isConnectedSkew_rotate k.rot.left) k.left
              (SkewGluing.rotate_rotate (D := D))]
        have s := strip_entry (h := k.rot) (hreach := reach_rot kr) S.facts.turned cb
          (fun p hp => least p fun z => neg_injective (hp z)) M.turn (by omega) μ1
          (fun s s0 sb => e ▸ ν1 s s0 sb) (x := p) (j := j) pj.le (by omega) jb (Or.inl pj)
        exact s.trans (S.closing p j pj jb)
      entries := fun p q pq ql => by
        have W : Wide D (b + c) (a' + p) (a' + q) a' l' :=
          ⟨hpos, alF, wide, by omega, by omega⟩
        have down : domEntry (b + c) (itemWord k.left hpos alF) M.coequal.left p q
            = domEntry (b + c) D k.left (a' + p) (a' + q) := by
          rw [domEntry_item k.left (by omega) W, show a' + p - a' = p by omega,
            show a' + q - a' = q by omega]
        rw [down, S.entries (a' + p) (a' + q) (by omega) (by omega),
          show a + (a' + p) = a + a' + p by omega, show a + (a' + q) = a + a' + q by omega] }

/-- A domain for every start, in which no wide item contains `[x, x + m]` strictly, keeping the
diagonal entries of the smallest domain. -/
theorem Sub.exists_inner_diag (cb : c < b) (least : ∀ p, Periodic B p → p = 0)
    {k : Coequal D D' l} {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}
    (S : Sub h hreach b c B k kr a) (fit : x + m < l)
    (G0 : DiagChain h b c D k.left l a) :
    ∃ (E E' : Diagram) (l' : ℕ) (k' : Coequal E E' l')
      (kr' : ∀ i j, i + j + 0 < l' → SkewExistenceAyb.ent k'.xM i j = 0) (a' x' : ℕ),
      Sub h hreach b c B k' kr' a' ∧ DiagChain h b c E k'.left l' a' ∧ a' + x' = a + x ∧
        (x' : ZMod b) = x ∧ x' + m < l' ∧
        ∀ a₀ l₀, IsPositiveItem (wordX E) (wordY E) a₀ (a₀ + l₀) → a₀ + l₀ < l' →
          b + c < l₀ → ¬(a₀ < x' ∧ x' + m < a₀ + l₀) := by
  induction l using Nat.strong_induction_on generalizing D D' a x with
  | _ l ih =>
    by_cases inner : ∃ a₀ l₀, IsPositiveItem (wordX D) (wordY D) a₀ (a₀ + l₀) ∧ a₀ + l₀ < l ∧
        b + c < l₀ ∧ a₀ < x ∧ x + m < a₀ + l₀
    swap
    · exact ⟨D, D', l, k, kr, a, x, S, G0, rfl, rfl, fit, fun a₀ l₀ p q w c' =>
        inner ⟨a₀, l₀, p, q, w, c'⟩⟩
    obtain ⟨a₀, l₀, pos, al, wide, ax, xm⟩ := inner
    have a1 := pos.one_le
    obtain ⟨E, E', k', kr', ha, -, S', dg⟩ := S.child_diag cb least pos al wide
    have G1 : DiagChain h b c E k'.left l₀ (a + a₀) := fun y y0 yl y1 y2 => by
      have az : (a₀ : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
      have c1 : ((a₀ + y : ℕ) : ZMod b) = y := by rw [Nat.cast_add, az, zero_add]
      rw [dg y y0 yl, G0 (a₀ + y) (by omega) (by omega) (by rwa [c1]) (by rwa [c1]),
        show a + (a₀ + y) = a + a₀ + y by omega]
    obtain ⟨E₂, E₂', l₂, k₂, kr₂, a₂, x₂, T, G2, e1, e2, e3, e4⟩ :=
      ih l₀ (by omega) (D := E) (D' := E') (a := a + a₀) (x := x - a₀) (k := k') (kr := kr') S'
        (by omega) G1
    refine ⟨E₂, E₂', l₂, k₂, kr₂, a₂, x₂, T, G2, by omega, ?_, e3, e4⟩
    rw [e2, Nat.cast_sub ax.le, (ZMod.natCast_eq_zero_iff _ _).2 ha, sub_zero]

/-- **In a domain, the diagonal entry at a private position within `b` of an end of every wide item
around it is that of the smallest domain** (`subsec:full-domains`). -/
theorem raw_diag {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}
    (L : LowerFacts (k.board 0 kr) b c B) (cb : c < b) (N2 : 2 * b ≤ l)
    (least : ∀ p, Periodic B p → p = 0) (_ : 0 < y) (yl : y < l) (y1 : (y : ZMod b) ≠ 0)
    (y2 : (y : ZMod b) ≠ c)
    (near : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l →
      b + c < l' → a' < y → y < a' + l' → y - a' < b ∨ a' + l' - y < b) :
    (k.board 0 kr).ent y y = diagEntry (b + c) D k.left y := by
  have b0 : 0 < b := by omega
  rw [board_nat (by omega)]
  by_cases ex : ∃ al : ℕ × ℕ, Wide D (b + c) y (y + 1) al.1 al.2 ∧ al.1 < y
  swap
  · exact (diagEntry_root k.left k.span_left fun a' l' w ay => ex ⟨(a', l'), w, ay⟩).symm
  obtain ⟨⟨a', l'⟩, w, ay⟩ := ex
  dsimp only at ay
  have al : a' + l' < l := k.span_left ▸ w.2.1
  have wide : b + c < l' := w.2.2.1
  have ya : y + 1 ≤ a' + l' := w.2.2.2.2
  have hD := itemWord_spec k.left w.1 w.2.1
  obtain ⟨ha, hl, long, ν1, μ1⟩ := lower_alignment L cb N2 least hD w.1 wide
  have rr : k.ReachLE 0 := fun i j _ _ ij => kr i j (by omega)
  obtain ⟨E', M, -⟩ := k.reach_match_item rr hD w.1 (by omega)
  have reach := item_reach kr M
  have facts : LowerFacts (M.coequal.board 0 reach) b c B := by
    obtain ⟨-, W⟩ := child_lists kr (listsAt_of_facts L cb N2) cb M ha (by omega) ν1 μ1
    exact facts_of_listsAt W cb (funext fun z => ite_eq_left rfl) L.odd hl
  have az : (a' : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  have c1 : ((y - a' : ℕ) : ZMod b) = y := by rw [Nat.cast_sub ay.le, az, sub_zero]
  have close : y - a' < b ∨ l' - (y - a') < b := by
    rcases near a' l' w.1 al wide ay (by omega) with q | q
    · exact Or.inl q
    · exact Or.inr (by omega)
  have down := item_diag_near (h := k) (hreach := kr) L cb N2 least M ha hl long ν1 μ1
    (x := y - a') (by omega) (by omega) (by rwa [c1]) (by rwa [c1]) close
  rw [show a' + (y - a') = y by omega] at down
  rw [down, diagEntry_item k.left ay w]
  refine (diagEntry_root M.coequal.left M.coequal.span_left fun a2 l2 w2 ay2 => ?_).symm
  have j2 : y - a' + 1 ≤ a2 + l2 := w2.2.2.2.2
  rcases close with q | q
  · exact not_wide_near_opening (h := M.coequal) (hreach := reach) (j := y - a' + 1) facts cb
      least q (a := a2) (l := l2) w2
  · exact not_wide_near_closing (h := M.coequal) (hreach := reach) (x := y - a')
      (j := y - a' + 1) facts cb least (by omega) (a := a2) (l := l2) w2

end SkewExistenceAyb.CutDomains
