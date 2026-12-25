/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Initial.Family
import SkewExistenceAyb.Slab.Initial.Rest
import SkewExistenceAyb.Slab.Three.Blank
import SkewExistenceAyb.Slab.Three.Chart
import SkewExistenceAyb.Slab.Three.Paper

/-!
# The short slab from the two end placements

`lem:short-slab` for `0 < c < d`, `e < d`, for two words of at least two slabs, each placed on the
straight heading before its last slab and on the turned heading after its initial one.

* `short_slab_of_placed`: the descent with separate domains on the two headings.
* `short_slab_of_assumptions`, `short_slab_of_end_placements`: the lemma.
-/

namespace SkewExistenceAyb.Slab.Initial

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix
open SkewExistenceAyb.Slab.Three (blank_of_reads SameSquare chart_of_equal_slabs headBounds_congr
  Letters HasChart)
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' m m' n e b c d D : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- The pairs of slabs before the last ones. -/
abbrev Pairs (m m' : ℕ) : Type := {a : ℕ × ℕ // a.1 + 2 ≤ m ∧ a.2 + 2 ≤ m'}

section

variable {α : Type*} {A A' B B' C C' E E' : α → Diagram} {L L' M M' p p' q q' : α → ℕ}
  {h : ∀ a, Coequal (A a) (A' a) (L a)} {h' : ∀ a, Coequal (B a) (B' a) (L' a)}
  {hreach : ∀ a i j, i + j + e < L a → SkewExistenceAyb.ent (h a).xM i j = 0}
  {hreach' : ∀ a i j, i + j + e < L' a → SkewExistenceAyb.ent (h' a).xM i j = 0}
  {g : ∀ a, Coequal (C a) (C' a) (M a)} {g' : ∀ a, Coequal (E a) (E' a) (M' a)}
  {greach : ∀ a i j, i + j + e < M a → SkewExistenceAyb.ent (g a).xM i j = 0}
  {greach' : ∀ a i j, i + j + e < M' a → SkewExistenceAyb.ent (g' a).xM i j = 0}

/-- **The descent with separate domains on the two headings.** -/
theorem short_slab_of_placed [NeZero b] {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (w : ∀ a, Window (h a).left (h a).span_left (p a) n)
    (w' : ∀ a, Window (h' a).left (h' a).span_left (p' a) n)
    (hU : ∀ a, CommonUnits (h a).left (h' a).left n)
    (c0 : 0 < c) (hcd : c < d) (hcb : c < b)
    (vis : ∀ a, CornersOnly (w a) (w' a) c d (c + 1))
    (hgrowth : SlabStep b d c e Q b)
    (domains : ∀ D < b, SlabStep b d c e Q D →
      (∀ a, ∀ x y : Fin n, y.val = x.val + c → (wK (w a) - wK (w' a)) x y ≠ 0 →
        D ∣ c + 1 + x.val) →
      ∀ a, SlabDomains (h a) (h' a) (hreach a) (hreach' a) b c D n (p a) (p' a) Q ∧
        SlabDomains (g a) (g' a) (greach a) (greach' a) b c D n (q a) (q' a) fun u s => -Q u s)
    (blank : ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0)
    (phase : ∀ a, ((p a + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (phase' : ∀ a, ((p' a + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (tphase : ∀ a, ((q a + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (tphase' : ∀ a, ((q' a + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (turn : ∀ a (v : Window (g a).left (g a).span_left (q a) n) (x y : Fin n),
      wK v x y = wK (w a) ⟨n - 1 - y.val, by omega⟩ ⟨n - 1 - x.val, by omega⟩)
    (turn' : ∀ a (v : Window (g' a).left (g' a).span_left (q' a) n) (x y : Fin n),
      wK v x y = wK (w' a) ⟨n - 1 - y.val, by omega⟩ ⟨n - 1 - x.val, by omega⟩)
    (tw : ∀ a, Window (g a).left (g a).span_left (q a) n)
    (tw' : ∀ a, Window (g' a).left (g' a).span_left (q' a) n)
    (hn : n + c + 1 = b)
    (outside : ∀ D < b, SlabStep b d c e Q D →
      (∀ a, ∀ x y : Fin n, y.val = x.val + c → (wK (w a) - wK (w' a)) x y ≠ 0 →
        D ∣ c + 1 + x.val) →
      ∀ a₀, ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → i < n + b → (c : ℤ) - D < j - i → j - i ≤ c →
      ¬(i < n ∧ j < n) → (((p a₀ : ℤ) + 1 + i : ℤ) : ZMod b) ≠ 0 →
      diffB ((h a₀).board e (hreach a₀)) ((h' a₀).board e (hreach' a₀)) (p a₀) (p' a₀) i j ≠ 0 →
      ∃ (a : α) (I J : Fin n) (s : ℤ), (I : ℤ) = i - s * b ∧ (J : ℤ) = j - s * b ∧
        diffB ((h a₀).board e (hreach a₀)) ((h' a₀).board e (hreach' a₀)) (p a₀) (p' a₀) i j
          = (wK (w a) - wK (w' a)) I J)
    (toutside : ∀ D < b, SlabStep b d c e Q D →
      (∀ a, ∀ x y : Fin n, y.val = x.val + c → (wK (w a) - wK (w' a)) x y ≠ 0 →
        D ∣ c + 1 + x.val) →
      ∀ a₀, ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → i < n + b → (c : ℤ) - D < j - i → j - i ≤ c →
      ¬(i < n ∧ j < n) → (((q a₀ : ℤ) + 1 + i : ℤ) : ZMod b) ≠ 0 →
      diffB ((g a₀).board e (greach a₀)) ((g' a₀).board e (greach' a₀)) (q a₀) (q' a₀) i j ≠ 0 →
      ∃ (a : α) (I J : Fin n) (s : ℤ), (I : ℤ) = n - 1 - (j - s * b) ∧
        (J : ℤ) = n - 1 - (i - s * b) ∧
        diffB ((g a₀).board e (greach a₀)) ((g' a₀).board e (greach' a₀)) (q a₀) (q' a₀) i j
          = (wK (w a) - wK (w' a)) I J)
    (a : α) : wK (w a) = wK (w' a) ∧ wS (w a) = wS (w' a) ∧ wP (w a) = wP (w' a) := by
  have hrange : ∀ x : Corner n c d (c + 1), 0 < c + 1 + x.1.val ∧ c + 1 + x.1.val < b := by
    intro x
    have := x.2.2
    omega
  refine short_slab_family hQ w w' hU hcd vis hrange hgrowth (fun D D' hD _ conf a₀ => ?_) a
  obtain ⟨hdD, hDb⟩ := hD.dvd hQ.d_dvd
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hcD : c < D := lt_of_lt_of_le hcd
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hDb hb) hdD)
  rcases lt_or_eq_of_le (Nat.le_of_dvd hb hDb) with lt | rfl
  · obtain ⟨S, T⟩ := domains D lt hD conf a₀
    have heD : e < D := lt_of_lt_of_le hQ.e_lt
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hDb hb) hdD)
    exact subtracted_of_placements hQ w w' a₀ S T c0 hcb heD hcD hDb lt hn blank (phase a₀)
      (phase' a₀) (tphase a₀) (tphase' a₀) (turn a₀) (turn' a₀) (tw a₀) (tw' a₀)
      (outside D lt hD conf a₀) (toutside D lt hD conf a₀)
  intro i hi
  refine absurd hi fun dv => ?_
  have inside : 0 < famCol D i ∧ famCol D i < D := by
    rcases i with x | x
    · exact hrange x
    · have := hrange x
      change 0 < D - (c + 1 + x.1.val) ∧ D - (c + 1 + x.1.val) < D
      omega
  have := Nat.le_of_dvd inside.1 dv
  omega

end

/-- **The turned domains** satisfy what the straight ones do, with the lists `-Q`, at any
positions with a head before and a slab after the window. -/
theorem _root_.SkewExistenceAyb.Slab.Initial.SlabDomains.turn {Q : ℕ → ZMod b → HField}
    {p p' q q' : ℕ} (S : SlabDomains h h' hreach hreach' b c D n p p' Q) (hc : c < b)
    (low : c ≤ q) (low' : c ≤ q') (room : q + n + b + c ≤ l) (room' : q' + n + b + c ≤ l') :
    SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c D n q q'
      fun u s => -Q u s := by
  have two := S.two
  have two' := S.two'
  have reads : ∀ {m : ℕ} {E E₀ : Diagram} {g : Coequal E E₀ m}
      {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0},
      ReadsOff (g.board e gr) b (((c : ℤ) - e : ℤ) : ZMod b) Q →
      ReadsOff (g.rot.board e (reach_rot gr)) b (((c : ℤ) - e : ℤ) : ZMod b)
        fun u s => -Q u s := by
    intro m E E₀ g gr R u hu i il f1 f2 ex
    have arm : (g.rot.board e (reach_rot gr)).arm u i = -(g.board e gr).arm u i := by
      change armF (SkewExistenceAyb.ent g.rot.xM) m e u i
        = -armF (SkewExistenceAyb.ent g.xM) m e u i
      unfold armF
      split_ifs
      · exact g.ent_rot _ _
      · rw [neg_zero]
    rw [arm, R u hu i il f1 f2 ex]
  have slabs : SlabsAgree (h.rot.board e (reach_rot hreach))
      (h'.rot.board e (reach_rot hreach')) b c := by
    intro j j' x y hj hj' hx hy hxy
    change (j + 1) * b + c ≤ l at hj
    change (j' + 1) * b + c ≤ l' at hj'
    have turn : ∀ {m : ℕ} {E : Diagram}, HeadCuts E m b c → ∀ j, (j + 1) * b + c ≤ m →
        ∃ k, (k + 1) * b + c ≤ m ∧
          (m : ℤ) - (j * b + y : ℕ) = (k * b + (b + c - y) : ℕ) ∧
          (m : ℤ) - (j * b + x : ℕ) = (k * b + (b + c - x) : ℕ) := by
      intro m E H j hj
      obtain ⟨q, hq⟩ := H.form
      have jq : j + 1 ≤ q := by
        by_contra c'
        have := Nat.mul_le_mul_right b (show q + 1 ≤ j + 1 by omega)
        rw [Nat.succ_mul] at this
        omega
      refine ⟨q - (j + 1), ?_, ?_, ?_⟩
      · have := Nat.mul_le_mul_right b (show q - (j + 1) + 1 ≤ q by omega)
        omega
      all_goals
        have e1 : (q - (j + 1)) * b + j * b + b = m - c := by
          have e2 : q - (j + 1) + (j + 1) = q := by omega
          have e3 := congrArg (· * b) e2
          simp only [Nat.add_mul, one_mul] at e3
          omega
        have : c ≤ m := by omega
        omega
    obtain ⟨k, hk, a1, a2⟩ := turn S.cuts j hj
    obtain ⟨k', hk', a1', a2'⟩ := turn S.cuts' j' hj'
    rw [ent_board_rot, ent_board_rot]
    change (h.board e hreach).ent ((l : ℤ) - (j * b + y : ℕ)) ((l : ℤ) - (j * b + x : ℕ))
      = (h'.board e hreach').ent ((l' : ℤ) - (j' * b + y : ℕ)) ((l' : ℤ) - (j' * b + x : ℕ))
    rw [a1, a2, a1', a2']
    exact S.slabs k k' (b + c - y) (b + c - x) hk hk' (by omega) (by omega) (by omega)
  have long : ∀ x r : ℤ, (b : ℤ) + c + 1 - D ≤ r →
      (h.rot.board e (reach_rot hreach)).ent x (x + r) = 0 ∧
      (h'.rot.board e (reach_rot hreach')).ent x (x + r) = 0 := by
    intro x r hr
    constructor
    all_goals
      rw [ent_board_rot]
    · have := (S.long ((l : ℤ) - (x + r)) r hr).1
      rwa [show (l : ℤ) - (x + r) + r = l - x by ring] at this
    · have := (S.long ((l' : ℤ) - (x + r)) r hr).2
      rwa [show (l' : ℤ) - (x + r) + r = l' - x by ring] at this
  refine
    { cuts := S.cuts.rotate h.left h.span_left hc
      cuts' := S.cuts'.rotate h'.left h'.span_left hc
      units := CommonUnits.rotate S.units
      reads := reads S.reads
      reads' := reads S.reads'
      slabs := slabs
      long := long
      strips := fun t t0 tb x xb => ?_
      low := low
      low' := low'
      two := two
      two' := two'
      room := room
      room' := room' }
  have H := S.strips t t0 tb x xb
  constructor
  · rw [ent_board_rot, ent_board_rot]
    exact H.2
  · have a : (h.rot.board e (reach_rot hreach)).ent ((l : ℤ) - t) ((l : ℤ) - x)
        = (h.board e hreach).ent x t := by
      rw [ent_board_rot, sub_sub_cancel, sub_sub_cancel]
    have a' : (h'.rot.board e (reach_rot hreach')).ent ((l' : ℤ) - t) ((l' : ℤ) - x)
        = (h'.board e hreach').ent x t := by
      rw [ent_board_rot, sub_sub_cancel, sub_sub_cancel]
    rw [a, a']
    exact H.1

set_option maxHeartbeats 800000 in
-- one long case analysis, with many arithmetic side goals
/-- **`lem:short-slab`** (`0 < c < d`, `e < d`, either sign of `c - e`) from at least two slabs.
The two words have separated heads, ordered end bounds against the first head on both headings,
common low units, the lists `eq:slab-period`, and slab comparisons with equal upper triangles off
the corners `(x, x + c)`; the end strips agree, and every slab has the same complete square as one
before the last and as one after the initial one.  Then all slabs of the two words have equal
kernels and masks. -/
theorem short_slab_of_assumptions [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) (c0 : 0 < c) (hcd : c < d) (hcb : c < b)
    (hlm : l = m * b + c) (hlm' : l' = m' * b + c) (m2 : 2 ≤ m) (m2' : 2 ≤ m')
    (cuts : HeadCuts F l b c) (cuts' : HeadCuts F' l' b c)
    (units : CommonUnits h.left h'.left b)
    (reads : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (reads' : ReadsOff (h'.board e hreach') b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (upper : ∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)),
        CornersOnly w w' c d (c + 1))
    (hgrowth : SlabStep b d c e Q b)
    (blank : ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0)
    (masks : ∀ (v : Window h.left h.span_left 0 (b - 1))
      (v' : Window h'.left h'.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (rmasks : ∀ (v : Window h.rot.left h.rot.span_left 0 (b - 1))
      (v' : Window h'.rot.left h'.rot.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (bounds : HeadBounds F F l b c) (bounds' : HeadBounds F F' l' b c)
    (rbounds : HeadBounds (rotate F) (rotate F) l b c)
    (rbounds' : HeadBounds (rotate F) (rotate F') l' b c)
    (placed : ∀ j < m, ∀ w : Window h.left h.span_left (j * b + c) (b - c - 1),
      ∃ j₁, j₁ + 2 ≤ m ∧
        ∀ w₁ : Window h.left h.span_left (j₁ * b + c) (b - c - 1), wK w = wK w₁)
    (placed' : ∀ j < m', ∀ w : Window h'.left h'.span_left (j * b + c) (b - c - 1),
      ∃ j₁, j₁ + 2 ≤ m' ∧
        ∀ w₁ : Window h'.left h'.span_left (j₁ * b + c) (b - c - 1), wK w = wK w₁)
    (turned : ∀ j < m, ∀ w : Window h.left h.span_left (j * b + c) (b - c - 1),
      ∃ j₁, 1 ≤ j₁ ∧ j₁ < m ∧
        ∀ w₁ : Window h.left h.span_left (j₁ * b + c) (b - c - 1), wK w = wK w₁)
    (turned' : ∀ j < m', ∀ w : Window h'.left h'.span_left (j * b + c) (b - c - 1),
      ∃ j₁, 1 ≤ j₁ ∧ j₁ < m' ∧
        ∀ w₁ : Window h'.left h'.span_left (j₁ * b + c) (b - c - 1), wK w = wK w₁)
    {j j' : ℕ} (hj : j < m) (hj' : j' < m')
    (w₀ : Window h.left h.span_left (j * b + c) (b - c - 1))
    (w₀' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)) :
    wK w₀ = wK w₀' ∧ wS w₀ = wS w₀' ∧ wP w₀ = wP w₀' := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have complete : ∀ {k : ℕ}, (k + 1) * b + c ≤ l → k < m := fun {k} hk => by
    by_contra c'
    have := Nat.mul_le_mul_right b (show m + 1 ≤ k + 1 by omega)
    rw [Nat.add_mul m, one_mul] at this
    omega
  have complete' : ∀ {k : ℕ}, (k + 1) * b + c ≤ l' → k < m' := fun {k} hk => by
    by_contra c'
    have := Nat.mul_le_mul_right b (show m' + 1 ≤ k + 1 by omega)
    rw [Nat.add_mul m', one_mul] at this
    omega
  have full : ∀ {k M : ℕ}, k < M → (k + 1) * b + c ≤ M * b + c := fun hk =>
    Nat.add_le_add_right (Nat.mul_le_mul_right b hk) c
  have S₀ : ∀ k, k < m → Window h.left h.span_left (k * b + c) (b - c - 1) := fun k hk =>
    slabWindow cuts h.left h.span_left hcb k (hlm ▸ full hk)
  have S₀' : ∀ k, k < m' → Window h'.left h'.span_left (k * b + c) (b - c - 1) := fun k hk =>
    slabWindow cuts' h'.left h'.span_left hcb k (hlm' ▸ full hk)
  have U : CommonUnits h.left h'.left (b - c - 1) :=
    ⟨fun k hk => units.left k (by omega), fun k hk => units.right k (by omega)⟩
  have finish : wK w₀ = wK w₀' → wK w₀ = wK w₀' ∧ wS w₀ = wS w₀' ∧ wP w₀ = wP w₀' :=
    fun eq => ⟨eq, masks_eq_of_wK_eq w₀ w₀' U eq⟩
  apply finish
  by_cases differ : ∃ (k k' : ℕ) (hk : k < m) (hk' : k' < m') (x y : Fin (b - c - 1)),
      y.val = x.val + c ∧ wK (S₀ k hk) x y ≠ wK (S₀' k' hk') x y
  swap
  · refine wK_eq_of_corners w₀ w₀' U (upper j j' hj hj' w₀ w₀') fun x y hy _ => ?_
    by_contra c'
    exact differ ⟨j, j', hj, hj', x, y, hy, c'⟩
  -- the residues of the varying corners
  classical
  set V : Finset ℕ := (range b).filter fun v => ∃ (k k' : ℕ) (hk : k < m) (hk' : k' < m')
    (x y : Fin (b - c - 1)), y.val = x.val + c ∧ c + 1 + x.val = v ∧
      wK (S₀ k hk) x y ≠ wK (S₀' k' hk') x y with hV
  have inV : ∀ (k k' : ℕ) (hk : k < m) (hk' : k' < m') (x y : Fin (b - c - 1)),
      y.val = x.val + c → wK (S₀ k hk) x y ≠ wK (S₀' k' hk') x y → c + 1 + x.val ∈ V := by
    intro k k' hk hk' x y hy ne
    have := x.isLt
    exact mem_filter.2 ⟨mem_range.2 (by omega), k, k', hk, hk', x, y, hy, rfl, ne⟩
  have neV : V.Nonempty := by
    obtain ⟨k, k', hk, hk', x, y, hy, ne⟩ := differ
    exact ⟨_, inV k k' hk hk' x y hy ne⟩
  obtain ⟨v₁, hv₁⟩ : ∃ v, v = V.min' neV := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v, v = V.max' neV := ⟨_, rfl⟩
  have v1V : v₁ ∈ V := hv₁ ▸ V.min'_mem neV
  have v2V : v₂ ∈ V := hv₂ ▸ V.max'_mem neV
  have v12 : v₁ ≤ v₂ := hv₁ ▸ V.min'_le _ v2V
  -- corners and their cuts
  have corner : ∀ (k k' : ℕ) (hk : k < m) (hk' : k' < m') (x y : Fin (b - c - 1)), x ≤ y →
      wK (S₀ k hk) x y ≠ wK (S₀' k' hk') x y → y.val = x.val + c ∧ d ∣ c + 1 + x.val :=
    fun k k' hk hk' x y xy ne =>
      upper k k' hk hk' _ _ x y xy (by rwa [Matrix.sub_apply, sub_ne_zero])
  have agree : ∀ {P M s t : ℕ} {A B : Diagram} {hA : IsConnectedSkew A} {hN : span A = P}
      {hB : IsConnectedSkew B} {hM : span B = M} {q : ℕ} (u : Window hA hN s q)
      (v : Window hB hM t q),
      (∀ x y : Fin q, x ≤ y → ¬(y.val = x.val + c ∧ d ∣ c + 1 + x.val) →
        wK u x y = wK v x y) → CornersOnly u v c d (c + 1) := by
    intro P M s t A B hA hN hB hM q u v H x y xy ne
    by_contra c'
    exact ne (by rw [Matrix.sub_apply, H x y xy c', sub_self])
  have flat : ∀ (k k' : ℕ) (hk : k < m) (hk' : k' < m') (x y : Fin (b - c - 1)), x ≤ y →
      ¬(y.val = x.val + c ∧ d ∣ c + 1 + x.val) → wK (S₀ k hk) x y = wK (S₀' k' hk') x y :=
    fun k k' hk hk' x y xy nc => by
      by_contra c'
      exact nc (corner k k' hk hk' x y xy c')
  have cutsV : ∀ v ∈ V, (∀ k, k < m → IsCut F (k * b + v + c) ∧ IsCut F (k * b + v - 1)) ∧
      ∀ k, k < m' → IsCut F' (k * b + v + c) ∧ IsCut F' (k * b + v - 1) := by
    intro v hv
    obtain ⟨-, k₀, k₀', hk, hk', x, y, hy, rfl, ne⟩ := mem_filter.1 hv
    have dx : d ∣ c + 1 + x.val := (corner k₀ k₀' hk hk' x y (by rw [Fin.le_def]; omega) ne).2
    have edge : ∀ {E : Diagram} {L M : ℕ}, HeadCuts E L b c → L = M * b + c → ∀ k, k < M →
        IsCut E (k * b + c) ∧ IsCut E (k * b + c + (b - c - 1)) := by
      intro E L M H hL k hk
      have le := Nat.mul_le_mul_right b (show k + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul] at le
      refine ⟨H.after k (by omega), ?_⟩
      have e1 : (k + 1) * b = k * b + b := by rw [Nat.add_mul, one_mul]
      have e2 : k * b + c + (b - c - 1) = (k + 1) * b - 1 := by omega
      rw [e2]
      exact H.before (k + 1) (by omega) (by omega)
    have e0 := edge cuts hlm k₀ hk
    have e0' := edge cuts' hlm' k₀' hk'
    have out : ∀ {E : Diagram} (k : ℕ), IsCut E (k * b + c + x.val) →
        IsCut E (k * b + c + 1 + y.val) →
        IsCut E (k * b + (c + 1 + x.val) + c) ∧ IsCut E (k * b + (c + 1 + x.val) - 1) := by
      intro E k a1 a2
      constructor
      · have e1 : k * b + (c + 1 + x.val) + c = k * b + c + 1 + y.val := by omega
        rw [e1]
        exact a2
      · have e1 : k * b + (c + 1 + x.val) - 1 = k * b + c + x.val := by omega
        rw [e1]
        exact a1
    constructor
    · intro k km
      have ed := edge cuts hlm k km
      have H := corner_cuts (S₀ k₀ hk) (S₀' k₀' hk') U hcd
        (upper k₀ k₀' hk hk' _ _) e0.1 e0.2 e0'.1 e0'.2 hy dx ne (S₀ k km)
        (agree _ _ fun x y xy nc =>
          (flat k₀ k₀' hk hk' x y xy nc).trans (flat k k₀' km hk' x y xy nc).symm)
        (agree _ _ fun x y xy nc => (flat k k₀' km hk' x y xy nc).symm) ed.1 ed.2
      exact out k H.1 H.2
    · intro k km
      have ed := edge cuts' hlm' k km
      have H := corner_cuts (S₀ k₀ hk) (S₀' k₀' hk') U hcd
        (upper k₀ k₀' hk hk' _ _) e0.1 e0.2 e0'.1 e0'.2 hy dx ne (S₀' k km)
        (agree _ _ fun x y xy nc => flat k₀ k hk km x y xy nc)
        (agree _ _ fun x y xy nc =>
          (flat k₀ k₀' hk hk' x y xy nc).symm.trans (flat k₀ k hk km x y xy nc)) ed.1 ed.2
      exact out k H.1 H.2
  have slabs : SlabsAgree (h.board e hreach) (h'.board e hreach') b c := by
    intro j j' x y hj hj' hx hy hxy
    change (j + 1) * b + c ≤ l at hj
    change (j' + 1) * b + c ≤ l' at hj'
    have v := slabWindow cuts h.left h.span_left hcb j hj
    have v' := slabWindow cuts' h'.left h'.span_left hcb j' hj'
    set i : Fin (b - c - 1) := ⟨x - c - 1, by omega⟩ with hi
    set k : Fin (b - c - 1) := ⟨y - c - 1, by omega⟩ with hk
    have H1 := board_ent_window (e := e) (hreach := hreach) v i k
    have H2 := board_ent_window (e := e) (hreach := hreach') v' i k
    have ei : i.val = x - c - 1 := rfl
    have ek : k.val = y - c - 1 := rfl
    rw [show ((j * b + x : ℕ) : ℤ) = ((j * b + c : ℕ) : ℤ) + 1 + i.val by omega,
      show ((j * b + y : ℕ) : ℤ) = ((j * b + c : ℕ) : ℤ) + 1 + k.val by omega,
      show ((j' * b + x : ℕ) : ℤ) = ((j' * b + c : ℕ) : ℤ) + 1 + i.val by omega,
      show ((j' * b + y : ℕ) : ℤ) = ((j' * b + c : ℕ) : ℤ) + 1 + k.val by omega, H1, H2]
    by_contra c'
    have := (upper j j' (complete hj) (complete' hj') v v' i k (by rw [Fin.le_def]; omega)
      (by rwa [Matrix.sub_apply, sub_ne_zero])).1
    omega
  have strips : ∀ t : ℕ, 0 < t → t < b → ∀ x : ℤ, x < b →
      (h.board e hreach).ent x t = (h'.board e hreach').ent x t ∧
      (h.board e hreach).ent ((l : ℤ) - t) ((l : ℤ) - x)
        = (h'.board e hreach').ent ((l' : ℤ) - t) ((l' : ℤ) - x) := by
    intro t t0 tb x xb
    have bl : b + c ≤ l := by
      have := Nat.le_mul_of_pos_left b (show 0 < m by omega)
      omega
    have bl' : b + c ≤ l' := by
      have := Nat.le_mul_of_pos_left b (show 0 < m' by omega)
      omega
    have u : CommonUnits h.left h'.left (b - 1) :=
      ⟨fun k hk => units.left k (by omega), fun k hk => units.right k (by omega)⟩
    have win : ∀ {m : ℕ} {E : Diagram} (hE : IsConnectedSkew E) (hm : span E = m),
        HeadCuts E m b c → b + c ≤ m → Window hE hm 0 (b - 1) := fun hE hm H le =>
      ⟨by omega, sep_zero _ _, by
        rw [Nat.zero_add]
        exact sep_of_isCut _ _ (H.fixed hb le).1⟩
    have v := win h.left h.span_left cuts bl
    have v' := win h'.left h'.span_left cuts' bl'
    have r := win h.rot.left h.rot.span_left (cuts.rotate h.left h.span_left hcb) bl
    have r' := win h'.rot.left h'.rot.span_left (cuts'.rotate h'.left h'.span_left hcb) bl'
    refine ⟨strips_of_masks u v v' (masks v v').1 (masks v v').2 t0 tb xb, ?_⟩
    have H := strips_of_masks (e := e) (hreach := reach_rot hreach) (hreach' := reach_rot hreach')
      (CommonUnits.rotate u) r r' (rmasks r r').1 (rmasks r r').2 t0 tb xb
    rwa [ent_board_rot, ent_board_rot] at H
  -- the step divides every varying residue
  have onD : ∀ D, D ∣ b → (∀ (k k' : ℕ) (hk : k < m) (hk' : k' < m') (x y : Fin (b - c - 1)),
      y.val = x.val + c → wK (S₀ k hk) x y ≠ wK (S₀' k' hk') x y → D ∣ c + 1 + x.val) →
      ∀ v ∈ V, D ∣ v ∧ D ≤ v ∧ v + D ≤ b := by
    intro D Db conf v hv
    obtain ⟨vb, k₀, k₀', hk, hk', x, y, hy, rfl, ne⟩ := mem_filter.1 hv
    rw [mem_range] at vb
    have dv := conf k₀ k₀' hk hk' x y hy ne
    have h1 := Nat.le_of_dvd (by omega) dv
    have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_sub Db dv)
    exact ⟨dv, h1, by omega⟩
  have domains : ∀ D < b, c < D → (∀ v ∈ V, D ∣ v ∧ D ≤ v ∧ v + D ≤ b) →
      ∀ k k', k + 2 ≤ m → k' + 2 ≤ m' →
      SlabDomains h h' hreach hreach' b c D (b - c - 1) (k * b + c) (k' * b + c) Q := by
    intro D lt cD on k k' hk hk'
    have cutF : ∀ k, (k + 1) * b + c ≤ l → ∃ v, D ≤ v ∧ v + D ≤ b ∧
        IsCut F (k * b + v + c) := fun k hk =>
      ⟨v₁, (on v₁ v1V).2.1, (on v₁ v1V).2.2, ((cutsV v₁ v1V).1 k (complete hk)).1⟩
    have cutF' : ∀ k, (k + 1) * b + c ≤ l' → ∃ v, D ≤ v ∧ v + D ≤ b ∧
        IsCut F' (k * b + v + c) := fun k hk =>
      ⟨v₁, (on v₁ v1V).2.1, (on v₁ v1V).2.2, ((cutsV v₁ v1V).2 k (complete' hk)).1⟩
    have m1 := Nat.mul_le_mul_right b hk
    have m1' := Nat.mul_le_mul_right b hk'
    have t1 := Nat.mul_le_mul_right b m2
    have t1' := Nat.mul_le_mul_right b m2'
    rw [Nat.add_mul] at m1 m1'
    exact
      { cuts := cuts
        cuts' := cuts'
        units := units
        reads := reads
        reads' := reads'
        slabs := slabs
        long := fun x r hr => ⟨long_of_slab_cuts cuts hcb lt cutF x r hr,
          long_of_slab_cuts cuts' hcb lt cutF' x r hr⟩
        strips := strips
        low := by omega
        low' := by omega
        two := by omega
        two' := by omega
        room := by omega
        room' := by omega }
  -- the family of the pairs of slabs before the last ones
  have le1 : ∀ a : Pairs m m', a.1.1 < m := fun a => by have := a.2.1; omega
  have le2 : ∀ a : Pairs m m', a.1.2 < m' := fun a => by have := a.2.2; omega
  set W : ∀ a : Pairs m m', Window h.left h.span_left (a.1.1 * b + c) (b - c - 1) :=
    fun a => S₀ _ (le1 a) with hW
  set W' : ∀ a : Pairs m m', Window h'.left h'.span_left (a.1.2 * b + c) (b - c - 1) :=
    fun a => S₀' _ (le2 a) with hW'
  -- every difference of two slabs is a difference of a member
  have member : ∀ (k k' : ℕ) (hk : k < m) (hk' : k' < m'), ∃ a : Pairs m m',
      wK (S₀ k hk) = wK (W a) ∧ wK (S₀' k' hk') = wK (W' a) := by
    intro k k' hk hk'
    obtain ⟨k₁, a1, e1⟩ := placed k hk (S₀ k hk)
    obtain ⟨k₁', a1', e2⟩ := placed' k' hk' (S₀' k' hk')
    exact ⟨⟨(k₁, k₁'), a1, a1'⟩, e1 _, e2 _⟩
  -- the turned placements of the members
  have T1 := fun a : Pairs m m' => turned a.1.1 (le1 a) (W a)
  have T2 := fun a : Pairs m m' => turned' a.1.2 (le2 a) (W' a)
  choose τ τ1 τm τK using T1
  choose τ' τ1' τm' τK' using T2
  have flip : ∀ (M t : ℕ), 1 ≤ t → t < M → M - 1 - t + 2 ≤ M := fun M t _ _ => by omega
  have roomy : ∀ {L M j : ℕ}, L = M * b + c → j + 2 ≤ M →
      j * b + c + (b - c - 1) + b + c ≤ L := by
    intro L M j hL hj
    have := Nat.mul_le_mul_right b hj
    rw [Nat.add_mul] at this
    omega
  have twice : ∀ {L M : ℕ}, L = M * b + c → 2 ≤ M → 2 * b + c ≤ L := by
    intro L M hL hM
    have := Nat.mul_le_mul_right b hM
    omega
  have conf' : ∀ D, (∀ a : Pairs m m', ∀ x y : Fin (b - c - 1), y.val = x.val + c →
        (wK (W a) - wK (W' a)) x y ≠ 0 → D ∣ c + 1 + x.val) →
      ∀ (k k' : ℕ) (hk : k < m) (hk' : k' < m') (x y : Fin (b - c - 1)),
        y.val = x.val + c → wK (S₀ k hk) x y ≠ wK (S₀' k' hk') x y → D ∣ c + 1 + x.val := by
    intro D H k k' hk hk' x y hy ne
    obtain ⟨a, e1, e2⟩ := member k k' hk hk'
    rw [e1, e2] at ne
    exact H a x y hy (by rwa [Matrix.sub_apply, sub_ne_zero])
  have all : ∀ a : Pairs m m', wK (W a) = wK (W' a) ∧ wS (W a) = wS (W' a)
      ∧ wP (W a) = wP (W' a) := by
    intro a
    refine short_slab_of_placed (α := Pairs m m') (n := b - c - 1)
      (h := fun _ => h) (h' := fun _ => h') (hreach := fun _ => hreach)
      (hreach' := fun _ => hreach') (p := fun a => a.1.1 * b + c)
      (p' := fun a => a.1.2 * b + c) (g := fun _ => h.rot) (g' := fun _ => h'.rot)
      (greach := fun _ => reach_rot hreach) (greach' := fun _ => reach_rot hreach')
      (q := fun a => (m - 1 - τ a) * b + c) (q' := fun a => (m' - 1 - τ' a) * b + c)
      hQ W W' (fun _ => U) c0 hcd hcb (fun a => upper _ _ (le1 a) (le2 a) _ _) hgrowth
      (fun D lt hD conf a₀ => ?_) blank (fun a => ?_) (fun a => ?_) (fun a => ?_)
      (fun a => ?_) (fun a v x y => ?_) (fun a v x y => ?_) (fun a => ?_) (fun a => ?_) (by omega)
      (fun D lt hD conf a₀ i k i0 k0 i1 ik kc out row ne => ?_)
      (fun D lt hD conf a₀ i k i0 k0 i1 ik kc out row ne => ?_) a
    · -- the domains
      obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
      have cD : c < D := lt_of_lt_of_le hcd
        (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos Db hb) dD)
      have S := domains D lt cD (onD D Db (conf' D conf))
      exact ⟨S _ _ a₀.2.1 a₀.2.2, (S _ _ a₀.2.1 a₀.2.2).turn hcb
        (by omega) (by omega) (roomy hlm (flip _ _ (τ1 a₀) (τm a₀)))
        (roomy hlm' (flip _ _ (τ1' a₀) (τm' a₀)))⟩
    · push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    · push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    · push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    · push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    · have := τm a
      have := τ1 a
      have jk : (m - 1 - τ a) + τ a + 1 = m := by omega
      rw [wK_rot_slab (e := e) hlm hcb jk v (S₀ _ (τm a)) hreach x y,
        τK a (S₀ _ (τm a))]
    · have := τm' a
      have := τ1' a
      have jk : (m' - 1 - τ' a) + τ' a + 1 = m' := by omega
      rw [wK_rot_slab (e := e) hlm' hcb jk v (S₀' _ (τm' a)) hreach' x y,
        τK' a (S₀' _ (τm' a))]
    · exact slabWindow (cuts.rotate h.left h.span_left hcb) h.rot.left h.rot.span_left hcb _
        (hlm ▸ full (show m - 1 - τ a < m by have := τm a; omega))
    · exact slabWindow (cuts'.rotate h'.left h'.span_left hcb) h'.rot.left h'.rot.span_left hcb _
        (hlm' ▸ full (show m' - 1 - τ' a < m' by have := τm' a; omega))
    · -- off the compared windows, on the straight heading
      have bz : (0 : ℤ) < b := by exact_mod_cast hb
      have h1 := a₀.2.1
      have h2 := a₀.2.2
      by_cases common : ∃ q : ℤ, 0 ≤ i - q * b ∧ i - q * b < (b - c - 1 : ℕ) ∧
          0 ≤ k - q * b ∧ k - q * b < (b - c - 1 : ℕ)
      · obtain ⟨q, i2, i3, k2, k3⟩ := common
        have q0 : 0 ≤ q := by
          by_contra c'
          have : q * (b : ℤ) ≤ -1 * b := mul_le_mul_of_nonneg_right (by omega) bz.le
          omega
        have q1 : q ≤ 1 := by
          by_contra c'
          have : 2 * (b : ℤ) ≤ q * b := mul_le_mul_of_nonneg_right (by omega) bz.le
          omega
        obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, (k₁ : ℤ) = a₀.1.1 + q :=
          ⟨((a₀.1.1 : ℤ) + q).toNat, by omega⟩
        obtain ⟨k₁', hk₁'⟩ : ∃ k₁ : ℕ, (k₁ : ℤ) = a₀.1.2 + q :=
          ⟨((a₀.1.2 : ℤ) + q).toNat, by omega⟩
        have m1 : k₁ < m := by omega
        have m1' : k₁' < m' := by omega
        obtain ⟨a, e1, e2⟩ := member k₁ k₁' m1 m1'
        obtain ⟨I, hI⟩ : ∃ I : Fin (b - c - 1), (I.val : ℤ) = i - q * b :=
          ⟨⟨(i - q * b).toNat, by omega⟩, by change (((i - q * b).toNat : ℕ) : ℤ) = _; omega⟩
        obtain ⟨J, hJ⟩ : ∃ J : Fin (b - c - 1), (J.val : ℤ) = k - q * b :=
          ⟨⟨(k - q * b).toNat, by omega⟩, by change (((k - q * b).toNat : ℕ) : ℤ) = _; omega⟩
        refine ⟨a, I, J, q, hI, hJ, ?_⟩
        have shift : ∀ (j j₁ : ℕ) (z : ℤ) (t : Fin (b - c - 1)), (j₁ : ℤ) = j + q →
            (t.val : ℤ) = z - q * b →
            ((j * b + c : ℕ) : ℤ) + 1 + z = ((j₁ * b + c : ℕ) : ℤ) + 1 + t.val := by
          intro j j₁ z t ej et
          push_cast
          rw [ej, et]
          ring
        unfold diffB
        rw [shift _ _ i I hk₁ hI, shift _ _ k J hk₁ hJ, shift _ _ i I hk₁' hI,
          shift _ _ k J hk₁' hJ, board_ent_window (S₀ k₁ m1), board_ent_window (S₀' k₁' m1'),
          e1, e2]
        rfl
      refine absurd (sub_eq_zero.2 ?_) ne
      obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
      have Dpos : 0 < D := Nat.pos_of_dvd_of_pos Db hb
      have cD : c < D := lt_of_lt_of_le hcd (Nat.le_of_dvd Dpos dD)
      have on := onD D Db (conf' D conf)
      obtain ⟨on1, D1, D1'⟩ := on v₁ v1V
      obtain ⟨on2, D2, D2'⟩ := on v₂ v2V
      have inrange : ∀ v ∈ V, v₁ ≤ v ∧ v ≤ v₂ := fun v hv =>
        ⟨hv₁ ▸ V.min'_le _ hv, hv₂ ▸ V.le_max' _ hv⟩
      have D2 : 2 * D ≤ b := by
        obtain ⟨z, hz⟩ := Db
        have : 2 ≤ z := by
          by_contra c'
          have : z = 0 ∨ z = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have := Nat.mul_le_mul_left D this
        omega
      refine straight_rest (v₁ := v₁) (v₂ := v₂) hcb hlm hlm' m2 m2' cuts cuts' units cD
        D1 v12 D2' (fun j hj => ⟨((cutsV v₂ v2V).1 j hj).1, ((cutsV v₁ v1V).1 j hj).2⟩)
        (fun j hj => ⟨((cutsV v₂ v2V).2 j hj).1, ((cutsV v₁ v1V).2 j hj).2⟩)
        (fun k k' hk hk' u u' x y xy nexy => ?_) bounds bounds' D2 h1 h2 i0 k0 i1 ik kc
        (fun z => row ?_) common
      · have cy := (corner k k' hk hk' x y xy nexy).1
        have mem := inrange _ (inV k k' hk hk' x y cy nexy)
        exact ⟨cy, mem⟩
      · push_cast at z ⊢
        rw [ZMod.natCast_self]
        linear_combination z
    · -- off the compared windows, on the turned heading
      have bz : (0 : ℤ) < b := by exact_mod_cast hb
      have t1 := τ1 a₀
      have t2 := τm a₀
      have t1' := τ1' a₀
      have t2' := τm' a₀
      by_cases common : ∃ q : ℤ, 0 ≤ i - q * b ∧ i - q * b < (b - c - 1 : ℕ) ∧
          0 ≤ k - q * b ∧ k - q * b < (b - c - 1 : ℕ)
      · obtain ⟨q, i2, i3, k2, k3⟩ := common
        have q0 : 0 ≤ q := by
          by_contra c'
          have : q * (b : ℤ) ≤ -1 * b := mul_le_mul_of_nonneg_right (by omega) bz.le
          omega
        have q1 : q ≤ 1 := by
          by_contra c'
          have : 2 * (b : ℤ) ≤ q * b := mul_le_mul_of_nonneg_right (by omega) bz.le
          omega
        obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, (n₁ : ℤ) = q := ⟨q.toNat, by omega⟩
        have n1 : n₁ ≤ 1 := by omega
        have m1 : τ a₀ - n₁ < m := by omega
        have m1' : τ' a₀ - n₁ < m' := by omega
        obtain ⟨a, e1, e2⟩ := member (τ a₀ - n₁) (τ' a₀ - n₁) m1 m1'
        obtain ⟨I, hI⟩ : ∃ I : Fin (b - c - 1), (I.val : ℤ) = i - q * b :=
          ⟨⟨(i - q * b).toNat, by omega⟩, by change (((i - q * b).toNat : ℕ) : ℤ) = _; omega⟩
        obtain ⟨J, hJ⟩ : ∃ J : Fin (b - c - 1), (J.val : ℤ) = k - q * b :=
          ⟨⟨(k - q * b).toNat, by omega⟩, by change (((k - q * b).toNat : ℕ) : ℤ) = _; omega⟩
        have hI' := I.isLt
        have hJ' := J.isLt
        refine ⟨a, ⟨b - c - 1 - 1 - J.val, by omega⟩, ⟨b - c - 1 - 1 - I.val, by omega⟩, q,
          ?_, ?_, ?_⟩
        · change (((b - c - 1 - 1 - J.val : ℕ)) : ℤ) = _
          omega
        · change (((b - c - 1 - 1 - I.val : ℕ)) : ℤ) = _
          omega
        have jk : (m - 1 - τ a₀ + n₁) + (τ a₀ - n₁) + 1 = m := by omega
        have jk' : (m' - 1 - τ' a₀ + n₁) + (τ' a₀ - n₁) + 1 = m' := by omega
        have u := slabWindow (cuts.rotate h.left h.span_left hcb) h.rot.left h.rot.span_left hcb
          (m - 1 - τ a₀ + n₁) (hlm ▸ full (by omega))
        have u' := slabWindow (cuts'.rotate h'.left h'.span_left hcb) h'.rot.left
          h'.rot.span_left hcb (m' - 1 - τ' a₀ + n₁) (hlm' ▸ full (by omega))
        have shift : ∀ (j : ℕ) (z : ℤ) (t : Fin (b - c - 1)), (t.val : ℤ) = z - q * b →
            ((j * b + c : ℕ) : ℤ) + 1 + z = (((j + n₁) * b + c : ℕ) : ℤ) + 1 + t.val := by
          intro j z t et
          push_cast
          rw [hn₁, et]
          ring
        unfold diffB
        rw [shift _ i I hI, shift _ k J hJ, shift _ i I hI, shift _ k J hJ,
          board_ent_window u, board_ent_window u',
          wK_rot_slab (e := e) hlm hcb jk u (S₀ _ m1) hreach I J,
          wK_rot_slab (e := e) hlm' hcb jk' u' (S₀' _ m1') hreach' I J, e1, e2]
        rfl
      refine absurd (sub_eq_zero.2 ?_) ne
      obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
      have Dpos : 0 < D := Nat.pos_of_dvd_of_pos Db hb
      have cD : c < D := lt_of_lt_of_le hcd (Nat.le_of_dvd Dpos dD)
      have on := onD D Db (conf' D conf)
      obtain ⟨on1, D1, D1'⟩ := on v₁ v1V
      obtain ⟨on2, D2, D2'⟩ := on v₂ v2V
      have inrange : ∀ v ∈ V, v₁ ≤ v ∧ v ≤ v₂ := fun v hv =>
        ⟨hv₁ ▸ V.min'_le _ hv, hv₂ ▸ V.le_max' _ hv⟩
      have D2 : 2 * D ≤ b := by
        obtain ⟨z, hz⟩ := Db
        have : 2 ≤ z := by
          by_contra c'
          have : z = 0 ∨ z = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have := Nat.mul_le_mul_left D this
        omega
      have low : ∀ {E : Diagram} (hE : IsConnectedSkew E) {L M : ℕ} (hL : span E = L),
          L = M * b + c →
          (∀ j, j < M → IsCut E (j * b + v₂ + c) ∧ IsCut E (j * b + v₁ - 1)) →
          (∀ j, j < M → IsCut E (j * b + v₁ + c) ∧ IsCut E (j * b + v₂ - 1)) →
          ∀ j, j < M → IsCut (SkewGluing.rotate E) (j * b + (b - v₁) + c) ∧
            IsCut (SkewGluing.rotate E) (j * b + (b - v₂) - 1) := by
        intro E hE L M hL hLM lo hi j hj
        have e1 : M * b = j * b + (M - 1 - j) * b + b := by
          have : M = j + (M - 1 - j) + 1 := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mul, Nat.add_mul, one_mul]
        have j2 : M - 1 - j < M := by omega
        have := (on v₁ v1V).2
        have := (on v₂ v2V).2
        exact ⟨isCut_rotate hE hL (by omega) (lo _ j2).2,
          isCut_rotate hE hL (by omega) (lo _ j2).1⟩
      have both : ∀ {E : Diagram} {M : ℕ},
          (∀ v ∈ V, ∀ j, j < M → IsCut E (j * b + v + c) ∧ IsCut E (j * b + v - 1)) →
          (∀ j, j < M → IsCut E (j * b + v₂ + c) ∧ IsCut E (j * b + v₁ - 1)) ∧
          (∀ j, j < M → IsCut E (j * b + v₁ + c) ∧ IsCut E (j * b + v₂ - 1)) := fun H =>
        ⟨fun j hj => ⟨(H v₂ v2V j hj).1, (H v₁ v1V j hj).2⟩,
          fun j hj => ⟨(H v₁ v1V j hj).1, (H v₂ v2V j hj).2⟩⟩
      have B := both fun v hv => (cutsV v hv).1
      have B' := both fun v hv => (cutsV v hv).2
      refine straight_rest (e := e) (h := h.rot) (h' := h'.rot) (hreach := reach_rot hreach)
        (hreach' := reach_rot hreach') (D := D) (v₁ := b - v₂) (v₂ := b - v₁)
        (j := m - 1 - τ a₀) (j' := m' - 1 - τ' a₀) (i := i) (k := k)
        hcb hlm hlm' m2 m2' (cuts.rotate h.left h.span_left hcb)
        (cuts'.rotate h'.left h'.span_left hcb) (CommonUnits.rotate units) cD (by omega)
        (by omega) (by omega) (low h.left h.span_left hlm B.1 B.2)
        (low h'.left h'.span_left hlm' B'.1 B'.2)
        (fun k k' hk hk' u u' x y xy nexy => by
          have jk : k + (m - 1 - k) + 1 = m := by omega
          have jk' : k' + (m' - 1 - k') + 1 = m' := by omega
          have r1 := wK_rot_slab (e := e) hlm hcb jk u (S₀ _ (show m - 1 - k < m by omega))
            hreach x y
          have r2 := wK_rot_slab (e := e) hlm' hcb jk' u' (S₀' _ (show m' - 1 - k' < m' by omega))
            hreach' x y
          rw [r1, r2] at nexy
          have := x.isLt
          have := y.isLt
          have xy' := Fin.le_def.1 xy
          have cy := corner (m - 1 - k) (m' - 1 - k') (by omega) (by omega)
            ⟨b - c - 1 - 1 - y.val, by omega⟩ ⟨b - c - 1 - 1 - x.val, by omega⟩ (by
              rw [Fin.le_def]
              change b - c - 1 - 1 - y.val ≤ b - c - 1 - 1 - x.val
              omega) nexy
          have mem := inrange _ (inV (m - 1 - k) (m' - 1 - k') (by omega) (by omega)
            ⟨b - c - 1 - 1 - y.val, by omega⟩ ⟨b - c - 1 - 1 - x.val, by omega⟩ cy.1 nexy)
          have c1 := cy.1
          change b - c - 1 - 1 - x.val = b - c - 1 - 1 - y.val + c at c1
          change v₁ ≤ c + 1 + (b - c - 1 - 1 - y.val) ∧ c + 1 + (b - c - 1 - 1 - y.val) ≤ v₂
            at mem
          exact ⟨by omega, by omega, by omega⟩)
        rbounds rbounds' D2 (by omega) (by omega) i0 k0 i1 ik kc
        (fun z => row (by
          push_cast at z ⊢
          rw [ZMod.natCast_self]
          linear_combination z))
        common
  obtain ⟨a, e1, e2⟩ := member j j' hj hj'
  exact e1.trans ((all a).1.trans e2.symm)

/-- **`lem:short-slab` from the two end placements.**  The initial slab of each word has the square
of a later one and the last slab that of an earlier one.  Then all slabs of the two words have
equal individual entries and ordered masks, and both words have a proper chart at `b`. -/
theorem short_slab_of_end_placements [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) (c0 : 0 < c) (hcd : c < d) (hcb : c < b)
    (hlm : l = m * b + c) (hlm' : l' = m' * b + c) (m2 : 2 ≤ m) (m2' : 2 ≤ m')
    (cuts : HeadCuts F l b c) (cuts' : HeadCuts F' l' b c)
    (cutG : IsCut G (b - 1))
    (units : CommonUnits h.left h'.left b)
    (reads : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (reads' : ReadsOff (h'.board e hreach') b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (upper : ∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)),
        CornersOnly w w' c d (c + 1))
    (hgrowth : SlabStep b d c e Q b)
    (masks : ∀ (v : Window h.left h.span_left 0 (b - 1))
      (v' : Window h'.left h'.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (rmasks : ∀ (v : Window h.rot.left h.rot.span_left 0 (b - 1))
      (v' : Window h'.rot.left h'.rot.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (bounds : HeadBounds F F l b c) (bounds' : HeadBounds F F' l' b c)
    (rbounds : HeadBounds (rotate F) (rotate F) l b c)
    (rbounds' : HeadBounds (rotate F) (rotate F') l' b c)
    (first : ∃ i, 1 ≤ i ∧ i < m ∧ SameSquare h.left h.span_left b c 0 i)
    (last : ∃ k, k + 2 ≤ m ∧ SameSquare h.left h.span_left b c (m - 1) k)
    (first' : ∃ i, 1 ≤ i ∧ i < m' ∧ SameSquare h'.left h'.span_left b c 0 i)
    (last' : ∃ k, k + 2 ≤ m' ∧ SameSquare h'.left h'.span_left b c (m' - 1) k) :
    (∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)),
        wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w') ∧
      HasChart F b ∧ HasChart F' b := by
  have straight : ∀ {E : Diagram} (hE : IsConnectedSkew E) {L M : ℕ} (hL : span E = L), 2 ≤ M →
      (∃ k, k + 2 ≤ M ∧ SameSquare hE hL b c (M - 1) k) →
      ∀ j < M, ∀ w : Window hE hL (j * b + c) (b - c - 1),
        ∃ j₁, j₁ + 2 ≤ M ∧ ∀ w₁ : Window hE hL (j₁ * b + c) (b - c - 1), wK w = wK w₁ := by
    intro E hE L M hL M2 H j hj w
    by_cases inner : j + 2 ≤ M
    · exact ⟨j, inner, fun w₁ => rfl⟩
    obtain rfl : j = M - 1 := by omega
    obtain ⟨k, km, same⟩ := H
    exact ⟨k, km, fun w₁ => same w w₁⟩
  have turned : ∀ {E : Diagram} (hE : IsConnectedSkew E) {L M : ℕ} (hL : span E = L), 2 ≤ M →
      (∃ i, 1 ≤ i ∧ i < M ∧ SameSquare hE hL b c 0 i) →
      ∀ j < M, ∀ w : Window hE hL (j * b + c) (b - c - 1),
        ∃ j₁, 1 ≤ j₁ ∧ j₁ < M ∧
          ∀ w₁ : Window hE hL (j₁ * b + c) (b - c - 1), wK w = wK w₁ := by
    intro E hE L M hL M2 H j hj w
    by_cases inner : 1 ≤ j
    · exact ⟨j, inner, hj, fun w₁ => rfl⟩
    obtain rfl : j = 0 := by omega
    obtain ⟨i, i1, iM, same⟩ := H
    exact ⟨i, i1, iM, fun w₁ => same w w₁⟩
  have eb : e < b := lt_of_lt_of_le hQ.e_lt (Nat.le_of_dvd hQ.b_pos hQ.d_dvd)
  have all : ∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)),
        wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' := fun j j' hj hj' w w' =>
    short_slab_of_assumptions hQ c0 hcd hcb hlm hlm' m2 m2' cuts cuts' units reads reads'
      upper hgrowth (blank_of_reads hlm (by omega) hcb eb cuts cutG reads) masks rmasks bounds
      bounds' rbounds rbounds' (straight h.left h.span_left m2 last)
      (straight h'.left h'.span_left m2' last') (turned h.left h.span_left m2 first)
      (turned h'.left h'.span_left m2' first') hj hj' w w'
  refine ⟨all, ?_⟩
  have hb : 0 < b := by omega
  have hd : d ≤ b := Nat.le_of_dvd hb hQ.d_dvd
  have hFl : span F = l := h.span_left
  have hF'l : span F' = l' := h'.span_left
  have mb := Nat.le_mul_of_pos_left b (show 0 < m by omega)
  have mb' := Nat.le_mul_of_pos_left b (show 0 < m' by omega)
  have room : ∀ {k M : ℕ}, k < M → (k + 1) * b + c ≤ M * b + c := fun hk =>
    Nat.add_le_add_right (Nat.mul_le_mul_right b hk) c
  have slab : ∀ j < m, Window h.left h.span_left (j * b + c) (b - c - 1) := fun j hj =>
    slabWindow cuts h.left h.span_left hcb j (hlm ▸ room hj)
  have slab' : ∀ j < m', Window h'.left h'.span_left (j * b + c) (b - c - 1) := fun j hj =>
    slabWindow cuts' h'.left h'.span_left hcb j (hlm' ▸ room hj)
  -- the first heads agree on both headings
  have head0 : ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {L L' : ℕ}
      (hL : span A = L) (hL' : span B = L') (v : Window hA hL 0 (b - 1))
      (v' : Window hB hL' 0 (b - 1)), wS v = wS v' → wP v = wP v' → b - 1 < L → b - 1 < L' →
      ∀ k ≤ c, Letters A k B k := by
    intro A B hA hB L L' hL hL' v v' hS hP bl bl' k kc
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · have a := (closedWord_wordX_wordY hA).cap_zero
      have z := (closedWord_wordX_wordY hB).cap_zero
      exact ⟨a.2.trans z.2.symm, a.1.trans z.1.symm⟩
    have kb1 : k - 1 < b - 1 := by omega
    have e1 : 0 + 1 + (k - 1) = k := by omega
    have S := Finset.ext_iff.1 hS ⟨k - 1, kb1⟩
    have P := Finset.ext_iff.1 hP ⟨k - 1, kb1⟩
    unfold wS at S
    unfold wP at P
    rw [mem_filter, mem_filter] at S P
    simp only [mem_univ, true_and] at S P
    change (0 + 1 + (k - 1) ∈ boundaryY A ↔ 0 + 1 + (k - 1) ∈ boundaryY B) at S
    change (0 + 1 + (k - 1) ∈ boundaryX A ∧ 0 + 1 + (k - 1) ≠ L ↔
      0 + 1 + (k - 1) ∈ boundaryX B ∧ 0 + 1 + (k - 1) ≠ L') at P
    rw [e1] at S P
    have pA : k < span A + 1 := by omega
    have pB : k < span B + 1 := by omega
    unfold boundaryY at S
    unfold boundaryX at P
    rw [mem_filter, mem_filter, mem_range, mem_range] at S P
    have X : wordX A k = 1 ↔ wordX B k = 1 :=
      ⟨fun x => (P.1 ⟨⟨pA, x⟩, by omega⟩).1.2, fun x => (P.2 ⟨⟨pB, x⟩, by omega⟩).1.2⟩
    have Y : wordY A k = 1 ↔ wordY B k = 1 :=
      ⟨fun x => (S.1 ⟨pA, x⟩).2, fun x => (S.2 ⟨pB, x⟩).2⟩
    have bA := (closedWord_wordX_wordY hA).binary k k0 (by omega)
    have bB := (closedWord_wordX_wordY hB).binary k k0 (by omega)
    unfold Letters
    omega
  have win : ∀ {E : Diagram} (hE : IsConnectedSkew E) {L M : ℕ} (hL : span E = L),
      HeadCuts E L b c → L = M * b + c → 0 < M → Window hE hL 0 (b - 1) := by
    intro E hE L M hL H hLM M0
    have := Nat.le_mul_of_pos_left b M0
    refine ⟨by omega, sep_zero _ _, ?_⟩
    rw [Nat.zero_add]
    exact sep_of_isCut _ _ (H.fixed hb (by omega)).1
  have v := win h.left h.span_left cuts hlm (by omega)
  have v' := win h'.left h'.span_left cuts' hlm' (by omega)
  have rv := win h.rot.left h.rot.span_left (cuts.rotate h.left h.span_left hcb) hlm (by omega)
  have rv' := win h'.rot.left h'.rot.span_left (cuts'.rotate h'.left h'.span_left hcb) hlm'
    (by omega)
  have first : ∀ k ≤ c, Letters F k F' k :=
    head0 h.left h'.left h.span_left h'.span_left v v' (masks v v').1 (masks v v').2 (by omega)
      (by omega)
  have rfirst : ∀ k ≤ c, Letters (rotate F) k (rotate F') k :=
    head0 h.rot.left h'.rot.left h.rot.span_left h'.rot.span_left rv rv' (rmasks rv rv').1
      (rmasks rv rv').2 (by omega) (by omega)
  -- the bounds of the second word against its own first head
  have own : HeadBounds F' F' l' b c :=
    headBounds_congr bounds' first (by omega) (by omega)
  have rown : HeadBounds (rotate F') (rotate F') l' b c :=
    headBounds_congr rbounds' rfirst (by rw [span_rotate]; omega) (by rw [span_rotate]; omega)
  have eqF : ∀ j j', j < m → j' < m → ∀ (v : Window h.left h.span_left (j * b + c) (b - c - 1))
      (w : Window h.left h.span_left (j' * b + c) (b - c - 1)), wK v = wK w :=
    fun j j' hj hj' v w => (all j 0 hj (by omega) v (slab' 0 (by omega))).1.trans
      (all j' 0 hj' (by omega) w (slab' 0 (by omega))).1.symm
  have eqF' : ∀ j j', j < m' → j' < m' →
      ∀ (v : Window h'.left h'.span_left (j * b + c) (b - c - 1))
        (w : Window h'.left h'.span_left (j' * b + c) (b - c - 1)), wK v = wK w :=
    fun j j' hj hj' v w => (all 0 j (by omega) hj (slab 0 (by omega)) v).1.symm.trans
      (all 0 j' (by omega) hj' (slab 0 (by omega)) w).1
  exact ⟨(chart_of_equal_slabs h.left hFl hlm m2 hcb (by omega) cuts bounds rbounds eqF).1,
    (chart_of_equal_slabs h'.left hF'l hlm' m2' hcb (by omega) cuts' own rown eqF').1⟩

end SkewExistenceAyb.Slab.Initial
