/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.SeparatedHeads

/-!
# The positioned row from the lists of two slab domains

`eq:positioned-row` of `lem:short-slab` for two words with separated heads, from the lists
`eq:slab-period` of each domain.  The list agreement, the letter bound of the differentiated
entry, the fixed terms and both tails from the grade `b` on are discharged; what remains of the
tails is the range `k < u < b` of the second family.

* `ReadsOff`: the arms of a domain are the list `Q_u` at the fitting positions, the exceptional
  class of `eq:slab-period` left free.
* `reads_at`, `reads_reflected`: the values at a position, and through the skew reflection.
* `row_of_lists`: the row equation.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

/-! ## The lists of a domain -/

/-- The arms of the domain are the list: `f_u(i) = Q_u(i - u)` at the fitting positions. -/
def ReadsPeriod (B : Board HField) (b : ℕ) (Q : ℕ → ZMod b → HField) : Prop :=
  ∀ u < b, ∀ i ≤ B.l, u ≤ i + B.e → i + B.e ≤ B.l + u → B.arm u i = Q u ((i : ZMod b) - u)

/-- The list is blank where the position `i` does not fit. -/
def BlankAt (B : Board HField) (b : ℕ) (Q : ℕ → ZMod b → HField) (i : ℕ) : Prop :=
  ∀ u < b, ¬(u ≤ i + B.e ∧ i + B.e ≤ B.l + u) → Q u ((i : ZMod b) - u) = 0

/-- `eq:slab-period` with its exception: the arms are the list at the fitting positions, except
at the positions `i ≡ 0` for the grade `u > 0` with `r + u ≡ 0`. -/
def ReadsOff (B : Board HField) (b : ℕ) (r : ZMod b) (Q : ℕ → ZMod b → HField) : Prop :=
  ∀ u < b, ∀ i ≤ B.l, u ≤ i + B.e → i + B.e ≤ B.l + u →
    ¬(0 < u ∧ r + u = 0 ∧ (i : ZMod b) = 0) → B.arm u i = Q u ((i : ZMod b) - u)

/-- The list read without the exception implies the reading with it.  `ReadsPeriod` asks more
than `eq:slab-period`, which leaves the exceptional class free. -/
lemma ReadsPeriod.readsOff {B : Board HField} {b : ℕ} {Q : ℕ → ZMod b → HField}
    (R : ReadsPeriod B b Q) (r : ZMod b) : ReadsOff B b r Q :=
  fun u hu i il f1 f2 _ => R u hu i il f1 f2

lemma reads_at {B : Board HField} {b : ℕ} {r : ZMod b} {Q : ℕ → ZMod b → HField}
    (R : ReadsOff B b r Q)
    {i : ℕ} (il : i ≤ B.l) (blank : BlankAt B b Q i) {v : ZMod b} (hv : (i : ZMod b) = v) {u : ℕ}
    (hu : u < b) (ex : ¬(0 < u ∧ r + u = 0 ∧ v = 0)) :
    B.arm u i = Q u (v - u) := by
  rw [← hv]
  by_cases fit : u ≤ i + B.e ∧ i + B.e ≤ B.l + u
  · exact R u hu i il fit.1 fit.2 (by rwa [hv])
  rw [blank u hu fit]
  unfold Board.arm armF
  split_ifs with h
  · exact B.X_supp _ _ (by omega)
  · rfl

/-- At a position `i ≡ r - v` the arm is `-Q_u(v)`, off the exceptional point. -/
lemma reads_reflected {B : Board HField} {b d c e : ℕ} {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) (R : ReadsOff B b (((c : ℤ) - e : ℤ) : ZMod b) Q) {i : ℕ}
    (il : i ≤ B.l)
    (blank : BlankAt B b Q i)
    {v : ZMod b} (hv : (i : ZMod b) = (((c : ℤ) - e : ℤ) : ZMod b) - v)
    (off : ∀ u < b, 0 < u →
      ¬((((c : ℤ) - e + u : ℤ) : ZMod b) = 0 ∧ v = (((c : ℤ) - e : ℤ) : ZMod b)))
    {u : ℕ} (hu : u < b) : B.arm u i = -Q u v := by
  rw [reads_at R il blank hv hu fun x => off u hu x.1
    ⟨by rw [Int.cast_add, Int.cast_natCast]; exact x.2.1, (sub_eq_zero.1 x.2.2).symm⟩]
  rcases Nat.eq_zero_or_pos u with rfl | u0
  · rw [Nat.cast_zero, sub_zero]
    exact hQ.lead_skew v
  · rw [show (((c : ℤ) - e : ℤ) : ZMod b) - v - u = (((c : ℤ) - e : ℤ) : ZMod b) - u - v by
      ring]
    exact hQ.skew u v u0 hu (off u hu u0)

/-! ## Vanishing across the cuts -/

variable {F G F' G' : Diagram} {l l' n e b c d : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- An entry of a domain across a cut vanishes. -/
theorem board_ent_cut {p x y : ℕ} (cut : IsCut F p) (hx : x ≤ p) (hy : p < y) (hyl : y ≤ l) :
    (h.board e hreach).ent x y = 0 := by
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - y) = 0
  unfold cint
  rw [ite_eq_left (by omega), Int.toNat_natCast, show ((l : ℤ) - y).toNat = l - y by omega]
  exact cM_eq_zero_of_cut h.left h.span_left cut hx hy hyl

/-- An entry outside the domain vanishes. -/
theorem board_ent_outside {x y : ℤ} (hxy : x < 0 ∨ (l : ℤ) < y) :
    (h.board e hreach).ent x y = 0 := by
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - y) = 0
  unfold cint
  exact ite_eq_right (by omega)

/-- The first moving family vanishes from the grade `b` on. -/
theorem HeadCuts.tail_first (H : HeadCuts F l b c) (hc : c < b) {x : ℤ} {J u : ℕ}
    (hxJ : x ≤ J) (hJ : J ≤ l) (hu : b ≤ u) : (h.board e hreach).ent (x - u) J = 0 := by
  by_cases neg : x - u < 0
  · exact board_ent_outside (Or.inl neg)
  obtain ⟨y, hy⟩ : ∃ y : ℕ, x - u = y := ⟨(x - u).toNat, by omega⟩
  -- the last cut after a head before `x`
  set q := (y + b - c - 1) / b with hq
  have hdm := Nat.div_add_mod' (y + b - c - 1) b
  have hmod := Nat.mod_lt (y + b - c - 1) (show 0 < b by omega)
  rw [← hq] at hdm
  rw [hy]
  exact board_ent_cut (H.after q (by omega)) (by omega) (by omega) hJ

/-- The second moving family vanishes from the grade `b` on. -/
theorem HeadCuts.tail_second (H : HeadCuts F l b c) (hc : c < b) {I T u : ℕ} (hu : b ≤ u) :
    (h.board e hreach).ent I ((I + T + u : ℕ) : ℤ) = 0 := by
  by_cases out : l < I + T + u
  · exact board_ent_outside (Or.inr (by omega))
  set q := (I + b - c - 1) / b with hq
  have hdm := Nat.div_add_mod' (I + b - c - 1) b
  have hmod := Nat.mod_lt (I + b - c - 1) (show 0 < b by omega)
  rw [← hq] at hdm
  exact board_ent_cut (H.after q (by omega)) (by omega) (by omega) (by omega)

/-! ## The row equation -/

/-- **`eq:positioned-row` from the lists of two slab domains** (`b ≤ t < T + b`, `T > e`).
The row residue is `s`, the column residue `X`, the adjusted length `k`, and `y = X + ρ - e`. -/
theorem row_of_lists [NeZero b] {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (H : HeadCuts F l b c) (H' : HeadCuts F' l' b c) (units : CommonUnits h.left h'.left n)
    (R : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (R' : ReadsOff (h'.board e hreach') b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    {x₁ x₂ : ℤ} {T t I₁ I₂ J₁ J₂ L k : ℕ} {X s y : ZMod b}
    (hcb : c < b) (heT : e < T) (hbt : b ≤ t) (htT : t < T + b) (hk : k < b)
    (hlc : b + c ≤ l) (hlc' : b + c ≤ l')
    (hI₁ : (I₁ : ℤ) = x₁ + t - e) (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T)
    (hJ₂ : (J₂ : ℤ) = x₂ + T) (hIl₁ : I₁ ≤ l) (hIl₂ : I₂ ≤ l') (hJl₁ : J₁ ≤ l)
    (hJl₂ : J₂ ≤ l') (htl : t ≤ l) (htl' : t ≤ l') (hL : L ≤ l) (hL' : L ≤ l')
    (hLn : L ≤ t + n)
    -- residues of the three positions
    (rI₁ : (I₁ : ZMod b) = s + X + k) (rI₂ : (I₂ : ZMod b) = s + X + k)
    (rT₁ : ((l - t : ℕ) : ZMod b) = (((c : ℤ) - e : ℤ) : ZMod b) - s)
    (rT₂ : ((l' - t : ℕ) : ZMod b) = (((c : ℤ) - e : ℤ) : ZMod b) - s)
    (rJ₁ : ((l - J₁ : ℕ) : ZMod b) = (((c : ℤ) - e : ℤ) : ZMod b) - y)
    (rJ₂ : ((l' - J₂ : ℕ) : ZMod b) = (((c : ℤ) - e : ℤ) : ZMod b) - y)
    -- true zeros at missing positions
    (zI₁ : BlankAt (h.board e hreach) b Q I₁) (zI₂ : BlankAt (h'.board e hreach') b Q I₂)
    (zT₁ : BlankAt (h.board e hreach) b Q (l - t))
    (zT₂ : BlankAt (h'.board e hreach') b Q (l' - t))
    (zJ₁ : BlankAt (h.board e hreach) b Q (l - J₁))
    (zJ₂ : BlankAt (h'.board e hreach') b Q (l' - J₂))
    -- the exceptional point of the reflection is avoided
    (offs : ∀ u < b, 0 < u →
      ¬((((c : ℤ) - e + u : ℤ) : ZMod b) = 0 ∧ s = (((c : ℤ) - e : ℤ) : ZMod b)))
    (offy : ∀ u < b, 0 < u →
      ¬((((c : ℤ) - e + u : ℤ) : ZMod b) = 0 ∧ y = (((c : ℤ) - e : ℤ) : ZMod b)))
    (offI : ∀ u < b, 0 < u →
      ¬((((c : ℤ) - e + u : ℤ) : ZMod b) = 0 ∧ s + X + k = 0))
    -- the letters of the profile of the differentiated entry
    (hV : T ≤ t → ∀ m : ℕ, L ≤ m →
      dh m.toPNat' (Q (t - T) (s + X + k - ((t - T : ℕ) : ZMod b))) = 0)
    -- the second family between `k` and `b`
    (mid : ∀ u < b, k < u →
      ((h.board e hreach).ent I₁ ((I₁ + T + u : ℕ) : ℤ)
        - (h'.board e hreach').ent I₂ ((I₂ + T + u : ℕ) : ℤ)) * (Q u y + Q u s) = 0) :
    0 = firstSum Q
        (fun u => (h.board e hreach).ent (x₁ - u) J₁ - (h'.board e hreach').ent (x₂ - u) J₂)
        (fun u => X + k - u) s
      + ∑ u ∈ range (k + 1),
        ((h.board e hreach).ent I₁ ((I₁ + T + u : ℕ) : ℤ)
          - (h'.board e hreach').ent I₂ ((I₂ + T + u : ℕ) : ℤ)) * (Q u y + Q u s) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  set B := h.board e hreach with hB
  set B' := h'.board e hreach' with hB'
  set U := b + e + l + l' + 1 with hU
  have exI : ∀ u < b, ¬(0 < u ∧ (((c : ℤ) - e : ℤ) : ZMod b) + u = 0 ∧ s + X + k = 0) :=
    fun u hu x => offI u hu x.1 ⟨by rw [Int.cast_add, Int.cast_natCast]; exact x.2.1, x.2.2⟩
  -- the differentiated entry
  have value : T ≤ t → SkewExistenceAyb.ent h.xM I₁ (l - J₁) = Q (t - T)
        (s + X + k - ((t - T : ℕ) : ZMod b)) ∧
      SkewExistenceAyb.ent h'.xM I₂ (l' - J₂) = Q (t - T)
        (s + X + k - ((t - T : ℕ) : ZMod b)) := by
    intro hTt
    have e1 : B.arm (t - T) I₁ = SkewExistenceAyb.ent h.xM I₁ (l - J₁) := by
      change armF (SkewExistenceAyb.ent h.xM) l e (t - T) I₁ = _
      rw [armF, ite_eq_left (by omega), show l + (t - T) - e - I₁ = l - J₁ by omega]
    have e2 : B'.arm (t - T) I₂ = SkewExistenceAyb.ent h'.xM I₂ (l' - J₂) := by
      change armF (SkewExistenceAyb.ent h'.xM) l' e (t - T) I₂ = _
      rw [armF, ite_eq_left (by omega), show l' + (t - T) - e - I₂ = l' - J₂ by omega]
    exact ⟨e1.symm.trans (reads_at R hIl₁ zI₁ rI₁ (by omega) (exI _ (by omega))),
      e2.symm.trans (reads_at R' hIl₂ zI₂ rI₂ (by omega) (exI _ (by omega)))⟩
  have val : SkewExistenceAyb.ent h.xM I₁ (l - J₁)
      = SkewExistenceAyb.ent h'.xM I₂ (l' - J₂) := by
    by_cases c' : t < T
    · rw [hreach _ _ (by omega), hreach' _ _ (by omega)]
    · rw [(value (by omega)).1, (value (by omega)).2]
  have letters : ∀ m : ℕ, L ≤ m → dh m.toPNat' (SkewExistenceAyb.ent h.xM I₁ (l - J₁)) = 0 := by
    intro m hm
    by_cases c' : t < T
    · rw [hreach _ _ (by omega)]
      exact map_zero (dhHom _)
    · rw [(value (by omega)).1]
      exact hV (by omega) m hm
  have deriv : B.deriv I₁ (l - J₁) (l - t) = B'.deriv I₂ (l' - J₂) (l' - t) :=
    deriv_eq_deriv h h' hreach hreach' htl htl' hL hL' val letters fun m hm =>
      weights_of_units (h := h) (h' := h') units (by omega)
  have q₁ : quadPart B.X I₁ (l - J₁) (l - t) = 0 := by
    refine B.quadPart_eq_zero ?_
    change I₁ + (l - J₁) + (l - t) + 2 * e < 2 * l
    omega
  have q₂ : quadPart B'.X I₂ (l' - J₂) (l' - t) = 0 := by
    refine B'.quadPart_eq_zero ?_
    change I₂ + (l' - J₂) + (l' - t) + 2 * e < 2 * l'
    omega
  have h1 := B.ordered_arms (x := x₁) (T := T) (t := t) (I := I₁) (J := J₁) (U := U) hI₁ hJ₁
    hIl₁ hJl₁ (by omega) htl (by change e + l < U; omega)
  have h2 := B'.ordered_arms (x := x₂) (T := T) (t := t) (I := I₂) (J := J₂) (U := U) hI₂ hJ₂
    hIl₂ hJl₂ (by omega) htl' (by change e + l' < U; omega)
  change B.deriv I₁ (l - J₁) (l - t) = _ + quadPart B.X I₁ (l - J₁) (l - t) at h1
  change B'.deriv I₂ (l' - J₂) (l' - t) = _ + quadPart B'.X I₂ (l' - J₂) (l' - t) at h2
  rw [q₁, add_zero] at h1
  rw [q₂, add_zero, ← deriv, h1] at h2
  -- the fixed terms vanish
  have cuts := H.fixed hb hlc
  have cuts' := H'.fixed hb hlc'
  set z : ℕ → HField := fun u => B.ent (x₁ - u) J₁ - B'.ent (x₂ - u) J₂ with hz
  set m : ℕ → HField := fun u =>
    B.ent I₁ ((I₁ + T + u : ℕ) : ℤ) - B'.ent I₂ ((I₂ + T + u : ℕ) : ℤ) with hm
  have reduce : ∀ (D : Board HField) (xx : ℤ) (II JJ u : ℕ), (II : ℤ) = xx + t - D.e →
      (JJ : ℤ) = xx + T → D.ent ((t : ℤ) - T - u) t = 0 →
      D.ent ((D.l : ℤ) - t) ((D.l : ℤ) - t + T + u) = 0 →
      D.arms xx T t II JJ u
        = (D.arm u II + D.arm u (D.l - t)) * D.ent (xx - u) JJ
          - (D.arm u (D.l - JJ) + D.arm u (D.l - t))
            * D.ent II ((II + T + u : ℕ) : ℤ) := by
    intro D xx II JJ u hII hJJ z1 z2
    have e1 : (JJ : ℤ) + t - D.e + u = ((II + T + u : ℕ) : ℤ) := by push_cast; omega
    unfold Board.arms
    rw [z1, z2, e1]
    ring
  have fix₁ : ∀ u, B.arms x₁ T t I₁ J₁ u
      = (B.arm u I₁ + B.arm u (l - t)) * B.ent (x₁ - u) J₁
        - (B.arm u (l - J₁) + B.arm u (l - t)) * B.ent I₁ ((I₁ + T + u : ℕ) : ℤ) := fun u =>
    reduce B x₁ I₁ J₁ u hI₁ hJ₁
      (ent_opening_of_cut (p := b - 1) cuts.1 (by omega) (by omega) htl)
      (ent_closing_of_cut (q := b) cuts.2 htT hbt htl)
  have fix₂ : ∀ u, B'.arms x₂ T t I₂ J₂ u
      = (B'.arm u I₂ + B'.arm u (l' - t)) * B'.ent (x₂ - u) J₂
        - (B'.arm u (l' - J₂) + B'.arm u (l' - t)) * B'.ent I₂ ((I₂ + T + u : ℕ) : ℤ) := fun u =>
    reduce B' x₂ I₂ J₂ u hI₂ hJ₂
      (ent_opening_of_cut (p := b - 1) cuts'.1 (by omega) (by omega) htl')
      (ent_closing_of_cut (q := b) cuts'.2 htT hbt htl')
  -- and so do the terms from the grade `b` on
  have short : ∀ f : ℕ → HField, (∀ u, b ≤ u → f u = 0) →
      ∑ u ∈ range U, f u = ∑ u ∈ range b, f u := fun f hf =>
    (sum_subset (range_mono (by omega)) fun u _ hu =>
      hf u (not_lt.1 fun c' => hu (mem_range.2 c'))).symm
  rw [short _ fun u hu => by
      rw [fix₁, H.tail_first hcb (by omega) hJl₁ hu, H.tail_second hcb hu, mul_zero, mul_zero,
        sub_zero],
    short _ fun u hu => by
      rw [fix₂, H'.tail_first hcb (by omega) hJl₂ hu, H'.tail_second hcb hu, mul_zero,
        mul_zero, sub_zero]] at h2
  have key : ∑ u ∈ range b,
      (z u * (Q u (s + (X + k - u)) - Q u s) + m u * (Q u y + Q u s)) = 0 := by
    rw [← sub_eq_zero.2 h2, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    have a1 : B.arm u I₁ = Q u (s + (X + k - u)) := by
      exact (reads_at R hIl₁ zI₁ rI₁ hu' (exI u hu')).trans (congrArg (Q u) (by ring))
    have a2 : B'.arm u I₂ = Q u (s + (X + k - u)) := by
      exact (reads_at R' hIl₂ zI₂ rI₂ hu' (exI u hu')).trans (congrArg (Q u) (by ring))
    have t1 : B.arm u (l - t) = -Q u s := reads_reflected hQ R
      (show l - t ≤ l from Nat.sub_le _ _) zT₁ rT₁ offs hu'
    have t2 : B'.arm u (l' - t) = -Q u s := reads_reflected hQ R'
      (show l' - t ≤ l' from Nat.sub_le _ _) zT₂ rT₂ offs hu'
    have j1 : B.arm u (l - J₁) = -Q u y := reads_reflected hQ R
      (show l - J₁ ≤ l from Nat.sub_le _ _) zJ₁ rJ₁ offy hu'
    have j2 : B'.arm u (l' - J₂) = -Q u y := reads_reflected hQ R'
      (show l' - J₂ ≤ l' from Nat.sub_le _ _) zJ₂ rJ₂ offy hu'
    rw [fix₁, fix₂, a1, a2, t1, t2, j1, j2]
    simp only [hz, hm]
    ring
  rw [sum_add_distrib] at key
  have second : ∑ u ∈ range b, m u * (Q u y + Q u s)
      = ∑ u ∈ range (k + 1), m u * (Q u y + Q u s) := by
    refine (sum_subset (range_mono hk) fun u hu hu' => ?_).symm
    exact mid u (mem_range.1 hu) (by simp only [mem_range] at hu'; omega)
  rw [second] at key
  exact key.symm

/-- The hypotheses of `row_of_lists` hold on the domain of the row of five cells with itself
(`b = 2`, `c = 1`, `d = 1`, `e = 0`, `t = 2`, `T = 1`), with zero lists.  Every term vanishes, so
this shows consistency only. -/
theorem row_of_lists_nonvacuous :
    ∃ (F : Diagram) (h : Coequal F F 5)
      (hreach : ∀ i j, i + j + 0 < 5 → SkewExistenceAyb.ent h.xM i j = 0),
      SlabLists 2 1 1 0 (fun _ _ => (0 : HField)) ∧ HeadCuts F 5 2 1 ∧
      CommonUnits h.left h.left 2 ∧
      ReadsOff (h.board 0 hreach) 2 (((1 : ℕ) - (0 : ℕ) : ℤ) : ZMod 2) (fun _ _ => 0) ∧
      (∀ i, BlankAt (h.board 0 hreach) 2 (fun _ _ => 0) i) ∧
      ((3 : ℕ) : ZMod 2) = 0 + 1 + ((0 : ℕ) : ZMod 2) ∧
      (0 : ZMod 2) + 1 + ((0 : ℕ) : ZMod 2) ≠ 0 ∧
      ((5 - 2 : ℕ) : ZMod 2) = (((1 : ℕ) - (0 : ℕ) : ℤ) : ZMod 2) - 0 ∧
      ((5 - 2 : ℕ) : ZMod 2) = (((1 : ℕ) - (0 : ℕ) : ℤ) : ZMod 2) - 0 ∧
      (∀ u < (2 : ℕ), 0 < u → ¬((((1 : ℕ) - (0 : ℕ) + u : ℤ) : ZMod 2) = 0 ∧
        (0 : ZMod 2) = (((1 : ℕ) - (0 : ℕ) : ℤ) : ZMod 2))) := by
  obtain ⟨F, hA, hs, hc, -⟩ := separatedHeads_nonvacuous
  let h : Coequal F F 5 := ⟨hA, hA, rfl, hs⟩
  have hX : h.xM = 0 := sub_self (cM h.left h.span_left)
  have z : ∀ i j, SkewExistenceAyb.ent h.xM i j = 0 := fun i j => by
    unfold SkewExistenceAyb.ent
    rw [hX]
    split_ifs <;> rfl
  refine ⟨F, h, fun i j _ => z i j, ?_, hc, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_,
    fun _ _ _ _ => rfl, by decide, by decide, by decide, by decide, fun u _ _ c => ?_⟩
  · exact ⟨by omega, one_dvd _, by omega, fun _ => neg_zero.symm, fun _ _ _ _ _ => neg_zero.symm,
      fun _ => rfl, fun _ _ => one_dvd _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro u _ i _ _ _ _
    change armF (SkewExistenceAyb.ent h.xM) 5 0 u i = 0
    unfold armF
    split_ifs
    exacts [z _ _, rfl]
  · exact absurd c.2 (by decide)

end SkewExistenceAyb.Slab
