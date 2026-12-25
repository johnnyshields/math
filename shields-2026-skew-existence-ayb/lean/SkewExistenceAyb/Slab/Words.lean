/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Family
import SkewExistenceAyb.Slab.Outside
import SkewExistenceAyb.Slab.EndStrips
import SkewExistenceAyb.Induction.Heights

/-!
# `lem:short-slab` from the words

The domain facts which `short_slab_of_family` asks for, derived for two coequal pairs.

* `HeadCuts.rotate`, `SlabDomains.rot`: the turned heading needs no hypotheses of its own.
* `long_of_slab_cuts`: one cut inside every slab (from a varying piece) bounds the reach.
* `strips_of_masks`: equal masks on the first `b - 1` positions give equal end strips.
* `short_slab_of_words`: all complete slabs of the two words have equal kernels and masks.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Offsets SkewGluing
  SkewRestorationClock.Words Finset Matrix

variable {F G F' G' : Diagram} {l l' n e b c d D p p' : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-! ## The turned heading -/

/-- The turned word has its heads separated in the same way. -/
theorem HeadCuts.rotate (H : HeadCuts F l b c) (hF : IsConnectedSkew F) (hl : span F = l)
    (hc : c < b) : HeadCuts (rotate F) l b c := by
  obtain ⟨m, hm⟩ := H.form
  have turn : ∀ k < l, IsCut F (l - 1 - k) → IsCut (SkewGluing.rotate F) k := by
    intro k hk cut
    refine ⟨by rw [span_rotate, hl]; exact hk, ?_⟩
    rw [Induction.heightB_rotate hF (by omega), hl]
    exact cut.2
  refine ⟨⟨m, hm⟩, fun i h1 h2 => ?_, fun i hi => ?_⟩
  · have im : i ≤ m := by
      by_contra c'
      have := Nat.mul_le_mul_right b (show m + 1 ≤ i by omega)
      rw [Nat.succ_mul] at this
      omega
    have le : i * b ≤ m * b := Nat.mul_le_mul_right b im
    have i0 := Nat.le_mul_of_pos_left b (show 0 < i by omega)
    refine turn _ (by omega) ?_
    have e1 : l - 1 - (i * b - 1) = (m - i) * b + c := by
      rw [Nat.sub_mul]
      omega
    have i1 := Nat.mul_le_mul_right b (show m - i + 1 ≤ m by omega)
    rw [Nat.succ_mul] at i1
    rw [e1]
    exact H.after (m - i) (by omega)
  · have im : i < m := by
      by_contra c'
      have := Nat.mul_le_mul_right b (show m ≤ i by omega)
      omega
    have le := Nat.mul_le_mul_right b (show i + 1 ≤ m by omega)
    rw [Nat.succ_mul] at le
    refine turn _ hi ?_
    have e1 : l - 1 - (i * b + c) = (m - i) * b - 1 := by
      rw [Nat.sub_mul]
      omega
    rw [e1]
    have e2 : (m - i) * b = m * b - i * b := Nat.sub_mul _ _ _
    exact H.before (m - i) (by omega) (by omega)

/-- Common units pass to the turned words. -/
theorem CommonUnits.rotate {A B : Diagram} {hA : IsConnectedSkew A} {hB : IsConnectedSkew B}
    {m : ℕ} (U : CommonUnits hA hB m) :
    CommonUnits (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) m := by
  refine ⟨U.right, fun k hk => ?_⟩
  have e : ∀ {E : Diagram} (hE : IsConnectedSkew E),
      uA (isConnectedSkew_rotate (isConnectedSkew_rotate hE)) k = uA hE k := fun hE => by
    have := congrArg (PowerSeries.coeff k) (rotate_rotate_uS hE)
    simpa only [uS, PowerSeries.coeff_mk] using this
  rw [e hA, e hB]
  exact U.left k hk

/-- **The turned domains** satisfy what the straight ones do, with the lists `-Q`. -/
theorem SlabDomains.rot {Q : ℕ → ZMod b → HField}
    (S : SlabDomains h h' hreach hreach' b c D n p p' Q) (hc : c < b) :
    SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c D n
      (l - (p + n + 1)) (l' - (p' + n + 1)) fun u s => -Q u s := by
  have room := S.room
  have room' := S.room'
  have low := S.low
  have low' := S.low'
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
      low := by omega
      low' := by omega
      room := by omega
      room' := by omega }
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

/-! ## The reach and the end strips -/

/-- **One cut inside every slab bounds the reach**: a cut at `j b + v + c`, `D ≤ v ≤ b - D`,
leaves no entry of reach at least `b + c + 1 - D`. -/
theorem long_of_slab_cuts (H : HeadCuts F l b c) (hc : c < b) (D0 : D < b)
    (cuts : ∀ j, (j + 1) * b + c ≤ l → ∃ v, D ≤ v ∧ v + D ≤ b ∧ IsCut F (j * b + v + c))
    (x r : ℤ) (hr : (b : ℤ) + c + 1 - D ≤ r) : (h.board e hreach).ent x (x + r) = 0 := by
  by_cases neg : x < 0
  · exact board_ent_outside (Or.inl neg)
  by_cases out : (l : ℤ) < x + r
  · exact board_ent_outside (Or.inr out)
  have rc : (c : ℤ) < r := by omega
  by_cases cross : x % b ≤ c ∨ (b : ℤ) ≤ x % b + r
  · exact ent_cross H hc rc (by omega) cross
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y := ⟨x.toNat, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s := ⟨r.toNat, by omega⟩
  have hdm := Nat.div_add_mod' y b
  set j := y / b
  set ρ := y % b with hρ
  have ρc : c < ρ := by
    have : ¬((y : ℤ) % b ≤ c) := fun h => cross (Or.inl h)
    rw [← Int.natCast_emod, ← hρ] at this
    omega
  have ρs : ρ + s < b := by
    have : ¬((b : ℤ) ≤ (y : ℤ) % b + s) := fun h => cross (Or.inr h)
    rw [← Int.natCast_emod, ← hρ] at this
    omega
  have complete : (j + 1) * b + c ≤ l := by
    obtain ⟨m, hm⟩ := H.form
    have jm : j < m := by
      by_contra c'
      have := Nat.mul_le_mul_right b (show m ≤ j by omega)
      omega
    have := Nat.mul_le_mul_right b (show j + 1 ≤ m by omega)
    omega
  obtain ⟨v, v1, v2, cut⟩ := cuts j complete
  have c1 : ρ ≤ v + c := by omega
  have c2 : v + c < ρ + s := by omega
  rw [show (y : ℤ) + s = ((y + s : ℕ) : ℤ) by push_cast; ring]
  exact board_ent_cut cut (by omega) (by omega) (by omega)

/-- **Equal end strips from equal masks** on the positions `1, …, b - 1`, on one heading. -/
theorem strips_of_masks (units : CommonUnits h.left h'.left (b - 1))
    (v : Window h.left h.span_left 0 (b - 1)) (v' : Window h'.left h'.span_left 0 (b - 1))
    (mS : wS v = wS v') (mP : wP v = wP v') {t : ℕ} (t0 : 0 < t) (tb : t < b) {x : ℤ}
    (xb : x < b) : (h.board e hreach).ent x t = (h'.board e hreach').ent x t := by
  by_cases neg : x < 0
  · rw [board_ent_outside (Or.inl neg), board_ent_outside (Or.inl neg)]
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y := ⟨x.toNat, by omega⟩
  have le := v.le
  have le' := v'.le
  have hs := h.span_left
  have hs' := h'.span_left
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - t)
    = cint (SkewExistenceAyb.ent (cM h'.left h'.span_left)) _ ((l' : ℤ) - t)
  unfold cint
  rw [ite_eq_left (by omega), ite_eq_left (by omega), Int.toNat_natCast,
    show ((l : ℤ) - t).toNat = l - t by omega, show ((l' : ℤ) - t).toNat = l' - t by omega]
  rcases Nat.eq_zero_or_pos y with rfl | y0
  · rw [ent_cM_zero_row, ent_cM_zero_row]
  have H := ent_eq_of_windows v v' mS mP units (i := y - 1) (j := t - 1) (by omega) (by omega)
  rwa [show 0 + 1 + (y - 1) = y by omega, show 0 + 1 + (t - 1) = t by omega] at H

/-! ## The lemma -/

/-- The slab `j`, the positions `(j b + c, (j + 1) b - 1]`, is a window. -/
theorem slabWindow (H : HeadCuts F l b c) (hF : IsConnectedSkew F) (hl : span F = l)
    (hc : c < b) (j : ℕ) (hj : (j + 1) * b + c ≤ l) :
    Window hF hl (j * b + c) (b - c - 1) := by
  rw [Nat.succ_mul] at hj
  have e : j * b + c + (b - c - 1) = (j + 1) * b - 1 := by
    rw [Nat.succ_mul]
    omega
  refine ⟨by omega, sep_of_isCut _ _ (H.after j (by omega)), sep_of_isCut _ _ ?_⟩
  rw [e]
  exact H.before (j + 1) (by omega) (by rw [Nat.succ_mul]; omega)

private lemma slab_le {m j : ℕ} (hj : j + 3 ≤ m) : (j + 1) * b + c ≤ m * b + c :=
  Nat.add_le_add_right (Nat.mul_le_mul_right b (by omega)) c

/-- The pairs of slabs at least two slabs away from both ends. -/
abbrev Pairs (m m' : ℕ) : Type := {a : ℕ × ℕ // 2 ≤ a.1 ∧ a.1 + 3 ≤ m ∧ 2 ≤ a.2 ∧ a.2 + 3 ≤ m'}

/-- **`lem:short-slab` from the words** (`0 < c < d`, `e ≤ c`).  Separated heads; common low
units; the lists `eq:slab-period`; complete slabs with equal upper triangles off the corners; a cut
inside every slab (from the varying piece) as long as a corner differs; equal end strips; and the
two words agreeing at every passage not inside a slab and its partner.  Then every slab of one word
and every slab of the other, two slabs away from the ends, have equal kernels and masks. -/
theorem short_slab_of_words [NeZero b] {Q : ℕ → ZMod b → HField} {m m' : ℕ}
    (hQ : SlabLists b d c e Q) (c0 : 0 < c) (hcd : c < d) (hcb : c < b) (hec : e ≤ c)
    (hlm : l = m * b + c) (hlm' : l' = m' * b + c)
    (cuts : HeadCuts F l b c) (cuts' : HeadCuts F' l' b c)
    (units : CommonUnits h.left h'.left (2 * b))
    (reads : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (reads' : ReadsOff (h'.board e hreach') b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (upper : ∀ j j' (hj : (j + 1) * b + c ≤ l) (hj' : (j' + 1) * b + c ≤ l'),
      CornersOnly (slabWindow cuts h.left h.span_left hcb j hj)
        (slabWindow cuts' h'.left h'.span_left hcb j' hj') c d (c + 1))
    (hgrowth : SlabStep b d c e Q b)
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ k : ℕ, b + v < k → dh k.toPNat' (Q v z) = 0)
    (masks : ∀ (v : Window h.left h.span_left 0 (b - 1))
      (v' : Window h'.left h'.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (rmasks : ∀ (v : Window h.rot.left h.rot.span_left 0 (b - 1))
      (v' : Window h'.rot.left h'.rot.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (pieces : ∀ D < b, SlabStep b d c e Q D →
      (∃ (j j' : ℕ) (hj : (j + 1) * b + c ≤ l) (hj' : (j' + 1) * b + c ≤ l')
        (x y : Fin (b - c - 1)), y.val = x.val + c ∧
          (wK (slabWindow cuts h.left h.span_left hcb j hj)
            - wK (slabWindow cuts' h'.left h'.span_left hcb j' hj')) x y ≠ 0) →
      (∀ j, (j + 1) * b + c ≤ l → ∃ v, D ≤ v ∧ v + D ≤ b ∧ IsCut F (j * b + v + c)) ∧
      ∀ j, (j + 1) * b + c ≤ l' → ∃ v, D ≤ v ∧ v + D ≤ b ∧ IsCut F' (j * b + v + c))
    (rest : ∀ D < b, ∀ a₀ : Pairs m m', ∀ i k : ℤ, -(2 * b : ℤ) ≤ i →
      i < (b - c - 1 : ℕ) + 2 * b → (c : ℤ) - D < k - i → k - i ≤ c →
      (¬∃ (q : ℤ) (a : Pairs m m'), (a.1.1 : ℤ) = a₀.1.1 + q ∧ (a.1.2 : ℤ) = a₀.1.2 + q ∧
        0 ≤ i - q * b ∧ i - q * b < (b - c - 1 : ℕ) ∧ 0 ≤ k - q * b ∧
        k - q * b < (b - c - 1 : ℕ)) →
      (h.board e hreach).ent (((a₀.1.1 * b + c : ℕ) : ℤ) + 1 + i)
          (((a₀.1.1 * b + c : ℕ) : ℤ) + 1 + k)
        = (h'.board e hreach').ent (((a₀.1.2 * b + c : ℕ) : ℤ) + 1 + i)
          (((a₀.1.2 * b + c : ℕ) : ℤ) + 1 + k))
    (a : Pairs m m') :
    ∀ (w : Window h.left h.span_left (a.1.1 * b + c) (b - c - 1))
      (w' : Window h'.left h'.span_left (a.1.2 * b + c) (b - c - 1)),
      wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' := by
  intro _ _
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have le1 : ∀ a : Pairs m m', (a.1.1 + 1) * b + c ≤ l := fun a => hlm ▸ slab_le a.2.2.1
  have le2 : ∀ a : Pairs m m', (a.1.2 + 1) * b + c ≤ l' := fun a => hlm' ▸ slab_le a.2.2.2.2
  set w : ∀ a : Pairs m m', Window h.left h.span_left (a.1.1 * b + c) (b - c - 1) :=
    fun a => slabWindow cuts h.left h.span_left hcb _ (le1 a) with hw
  set w' : ∀ a : Pairs m m', Window h'.left h'.span_left (a.1.2 * b + c) (b - c - 1) :=
    fun a => slabWindow cuts' h'.left h'.span_left hcb _ (le2 a) with hw'
  have hU : ∀ _ : Pairs m m', CommonUnits h.left h'.left (b - c - 1) := fun _ =>
    ⟨fun k hk => units.left k (by omega), fun k hk => units.right k (by omega)⟩
  have vis : ∀ a, CornersOnly (w a) (w' a) c d (c + 1) := fun a => upper _ _ (le1 a) (le2 a)
  change wK (w a) = wK (w' a) ∧ wS (w a) = wS (w' a) ∧ wP (w a) = wP (w' a)
  by_cases differ : ∃ (a : Pairs m m') (x y : Fin (b - c - 1)), y.val = x.val + c ∧
      (wK (w a) - wK (w' a)) x y ≠ 0
  swap
  · have eq : wK (w a) = wK (w' a) := wK_eq_of_corners (w a) (w' a) (hU a) (vis a)
      fun x y hy _ => by
        by_contra c'
        exact differ ⟨a, x, y, hy, by rwa [Matrix.sub_apply, sub_ne_zero]⟩
    exact ⟨eq, masks_eq_of_wK_eq (w a) (w' a) (hU a) eq⟩
  have slabs : SlabsAgree (h.board e hreach) (h'.board e hreach') b c := by
    intro j j' x y hj hj' hx hy hxy
    change (j + 1) * b + c ≤ l at hj
    change (j' + 1) * b + c ≤ l' at hj'
    set v := slabWindow cuts h.left h.span_left hcb j hj with hv
    set v' := slabWindow cuts' h'.left h'.span_left hcb j' hj' with hv'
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
    have := (upper j j' hj hj' i k (by rw [Fin.le_def]; omega)
      (by rwa [Matrix.sub_apply, sub_ne_zero])).1
    omega
  have strips : ∀ t : ℕ, 0 < t → t < b → ∀ x : ℤ, x < b →
      (h.board e hreach).ent x t = (h'.board e hreach').ent x t ∧
      (h.board e hreach).ent ((l : ℤ) - t) ((l : ℤ) - x)
        = (h'.board e hreach').ent ((l' : ℤ) - t) ((l' : ℤ) - x) := by
    intro t t0 tb x xb
    have bl : b + c ≤ l := by
      have := le1 a
      rw [Nat.succ_mul] at this
      omega
    have bl' : b + c ≤ l' := by
      have := le2 a
      rw [Nat.succ_mul] at this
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
  refine short_slab_of_family (α := Pairs m m') (n := b - c - 1) (φ := c + 1)
    (h := fun _ => h) (h' := fun _ => h') (hreach := fun _ => hreach)
    (hreach' := fun _ => hreach') (p := fun a => a.1.1 * b + c)
    (p' := fun a => a.1.2 * b + c) hQ w w' hU c0 hcd hcb hec vis (fun x => ?_) hgrowth
    (fun D lt hD _ => ?_) letters (fun a => ?_) (fun a => ?_) (by omega) le_rfl
    (fun D lt _ _ a₀ i k ik kc _ side ne => ?_) a
  · have := x.2.2
    omega
  · obtain ⟨a₁, x, y, hy, ne⟩ := differ
    obtain ⟨cut, cut'⟩ := pieces D lt hD
      ⟨_, _, le1 a₁, le2 a₁, x, y, hy, ne⟩
    have S : ∀ a : Pairs m m', SlabDomains h h' hreach hreach' b c D (b - c - 1)
        (a.1.1 * b + c) (a.1.2 * b + c) Q := by
      intro a
      have h1 := a.2.1
      have h2 := a.2.2.1
      have h3 := a.2.2.2.1
      have h4 := a.2.2.2.2
      have m1 := Nat.mul_le_mul_right b h1
      have m2 := Nat.mul_le_mul_right b h2
      have m3 := Nat.mul_le_mul_right b h3
      have m4 := Nat.mul_le_mul_right b h4
      rw [Nat.add_mul] at m2 m4
      exact
        { cuts := cuts
          cuts' := cuts'
          units := units
          reads := reads
          reads' := reads'
          slabs := slabs
          long := fun x r hr => ⟨long_of_slab_cuts cuts hcb lt cut x r hr,
            long_of_slab_cuts cuts' hcb lt cut' x r hr⟩
          strips := strips
          low := by omega
          low' := by omega
          room := by omega
          room' := by omega }
    exact ⟨S, fun a => (S a).rot hcb⟩
  · push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
  · push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
  · by_cases tr : ∃ (q : ℤ) (a : Pairs m m'), (a.1.1 : ℤ) = a₀.1.1 + q ∧
        (a.1.2 : ℤ) = a₀.1.2 + q ∧ 0 ≤ i - q * b ∧ i - q * b < (b - c - 1 : ℕ) ∧
        0 ≤ k - q * b ∧ k - q * b < (b - c - 1 : ℕ)
    swap
    · have i0 : -(2 * b : ℤ) ≤ i := by
        rcases side with s1 | s2
        · omega
        · omega
      have i1 : i < (b - c - 1 : ℕ) + 2 * b := by
        rcases side with s1 | s2
        · omega
        · omega
      exact absurd (sub_eq_zero.2 (rest D lt a₀ i k i0 i1 ik kc tr)) ne
    obtain ⟨q, a₁, e1, e2, i2, i3, k2, k3⟩ := tr
    refine ⟨a₁, ⟨(i - q * b).toNat, by omega⟩, ⟨(k - q * b).toNat, by omega⟩, q,
      by change (((i - q * b).toNat : ℕ) : ℤ) = _; omega,
      by change (((k - q * b).toNat : ℕ) : ℤ) = _; omega, ?_⟩
    have shift : ∀ (j j₁ : ℕ) (z : ℤ) (t : Fin (b - c - 1)), (j₁ : ℤ) = j + q →
        (t.val : ℤ) = z - q * b →
        ((j * b + c : ℕ) : ℤ) + 1 + z = ((j₁ * b + c : ℕ) : ℤ) + 1 + t.val := by
      intro j j₁ z t ej et
      push_cast
      rw [ej, et]
      ring
    have ti : ((⟨(i - q * b).toNat, by omega⟩ : Fin (b - c - 1)).val : ℤ) = i - q * b := by
      change (((i - q * b).toNat : ℕ) : ℤ) = _
      omega
    have tk : ((⟨(k - q * b).toNat, by omega⟩ : Fin (b - c - 1)).val : ℤ) = k - q * b := by
      change (((k - q * b).toNat : ℕ) : ℤ) = _
      omega
    rw [shift _ _ i _ e1 ti, shift _ _ k _ e1 tk, shift _ _ i _ e2 ti, shift _ _ k _ e2 tk,
      board_ent_window (w a₁), board_ent_window (w' a₁)]
    rfl

end SkewExistenceAyb.Slab
