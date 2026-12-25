/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.TopPure
import SkewExistenceAyb.Columns.DescendingReach

/-!
# Reading the private positions

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:full-read`, over abstract lists.
`D T x` is the difference of the individual entries of the interval `[x, x + T]` at two
placements, `F u` the lists `f_u` on the cycle of length `g`.  The inputs of the paper are the
hypotheses of `Transfers`: `eq:transfer-difference`, the closing-column form
`eq:transfer-contact`, and the compensated idempotence identity at `H = 0`; they are not derived
from words here.

* `zero_off_d`: every difference with an endpoint off `d` vanishes.
* `growth`: the same from `δ` to the next step `δ'`.
* `zero_off_g`: hence with an endpoint off `g`, along a chain of steps from `d` to `g`.
* `transfers_of_orderedAt`: for `H > 0`, `eq:transfer-difference` from `eq:shifted-upper`.
-/

namespace SkewExistenceAyb.FullDiagonal

open Function Finset

variable {K : Type*} [Field K] [CharZero K] {d g M H : ℕ} [NeZero d] [NeZero g]

/-- The difference of the turned interval. -/
def refl (D : ℕ → ZMod M → K) (T : ℕ) (x : ZMod M) : K := D T (-x - T)

omit [Field K] [CharZero K] [NeZero d] [NeZero g] in
theorem refl_refl (D : ℕ → ZMod M → K) : refl (refl D) = D := by
  funext T x
  unfold refl
  congr 1
  ring

variable (hdg : d ∣ g) (hgM : g ∣ M)

/-- A start modulo `g`. -/
def pg (x : ZMod M) : ZMod g := ZMod.castHom hgM (ZMod g) x

/-- The first family of `eq:transfer-difference`. -/
def sum1 (F : ℕ → ZMod g → K) (D : ℕ → ZMod M → K) (T : ℕ) (x : ZMod M) (s : ℤ) : K :=
  ∑ u ∈ range (g - T + 1), (F u (pg hgM x + s) - F u (s + u)) * D (T + u) (x - u)

/-- The second family of `eq:transfer-difference`. -/
def sum2 (H : ℕ) (F : ℕ → ZMod g → K) (D : ℕ → ZMod M → K) (T : ℕ) (x : ZMod M) (s : ℤ) : K :=
  ∑ u ∈ range (g - T + 1),
    (F u (pg hgM x + T - H + u) + F u (s + u)) * D (T + u) (x + (s : ZMod M))

/-- **The two transfer equations** for the differences `D`, at the shifts `s = t - H` with
`1 ≤ t < g`. -/
structure Transfers (hdg : d ∣ g) (hgM : g ∣ M) (H : ℕ) (F : ℕ → ZMod g → K)
    (D : ℕ → ZMod M → K) : Prop where
  /-- `eq:transfer-difference`: a closing position off `g`. -/
  difference : ∀ (T : ℕ) (x : ZMod M) (s : ℤ), 1 ≤ T → T ≤ g → 1 ≤ s + H → s + H < g →
    pg hgM x ≠ 0 → pg hgM x + s ≠ 0 → pg hgM x + T ≠ 0 →
    sum1 hgM F D T x s + sum2 hgM H F D T x s = 0
  /-- `eq:transfer-contact`: a closing position on `g`, once the larger reaches are read. -/
  contact : ∀ (T : ℕ) (x : ZMod M) (s : ℤ), 1 ≤ T → T ≤ g → 1 ≤ s + H → s + H < g →
    pg hgM x ≠ 0 → pg hgM x + s ≠ 0 → pg hgM x + T = 0 →
    (∀ T', T < T' → T' ≤ g → ∀ y : ZMod M,
      (ZMod.castHom hdg (ZMod d) (pg hgM y) ≠ 0 ∨
        ZMod.castHom hdg (ZMod d) (pg hgM y) + T' ≠ 0) → D T' y = 0) →
    sum1 hgM F D T x s = 0

/-- The differences of reach at most `g` with an endpoint off `δ` vanish (`P(δ)`). -/
def ZeroOff {δ : ℕ} (hδ : δ ∣ g) (D : ℕ → ZMod M → K) : Prop :=
  ∀ T, 1 ≤ T → T ≤ g → ∀ x : ZMod M,
    (ZMod.castHom hδ (ZMod δ) (pg hgM x) ≠ 0 ∨
      ZMod.castHom hδ (ZMod δ) (pg hgM x) + T ≠ 0) → D T x = 0

omit [Field K] [CharZero K] [NeZero d] [NeZero g] in
theorem pg_add (x y : ZMod M) : pg hgM (x + y) = pg hgM x + pg hgM y := map_add _ _ _

omit [Field K] [CharZero K] [NeZero d] [NeZero g] in
theorem pg_sub (x y : ZMod M) : pg hgM (x - y) = pg hgM x - pg hgM y := map_sub _ _ _

omit [Field K] [CharZero K] [NeZero d] [NeZero g] in
theorem pg_natCast (n : ℕ) : pg hgM (n : ZMod M) = n := map_natCast _ _

omit [Field K] [CharZero K] [NeZero d] [NeZero g] in
theorem pg_intCast (n : ℤ) : pg hgM (n : ZMod M) = n := map_intCast _ _

/-- The representative of a residue mod `g` among the shifts `s` with `1 ≤ s + H ≤ g`. -/
def lift (H : ℕ) (r : ZMod g) : ℤ := ((r + (H : ZMod g) - 1).val : ℤ) + 1 - H

theorem lift_spec (r : ZMod g) :
    1 ≤ lift H r + H ∧ lift H r + H ≤ g ∧ ((lift H r : ℤ) : ZMod g) = r := by
  have := (r + (H : ZMod g) - 1).val_lt
  refine ⟨by unfold lift; omega, by unfold lift; omega, ?_⟩
  unfold lift
  push_cast [ZMod.natCast_zmod_val]
  ring

theorem lift_lt (r : ZMod g) (hr : r ≠ -(H : ZMod g)) : lift H r + H < g := by
  obtain ⟨-, h2, h3⟩ := lift_spec (H := H) r
  refine lt_of_le_of_ne h2 fun c => hr ?_
  rw [← h3, show lift H r = (g : ℤ) - H by omega]
  simp

/-- Sums over a residue class are unchanged by a translation in the kernel. -/
theorem sum_class {δ : ℕ} (hδ : δ ∣ g) (c : ZMod δ) (f : ZMod g → K) {w : ZMod g}
    (hw : ZMod.castHom hδ (ZMod δ) w = 0) :
    ∑ r ∈ univ.filter (fun r : ZMod g => ZMod.castHom hδ (ZMod δ) r = c), f (r + w)
      = ∑ r ∈ univ.filter (fun r : ZMod g => ZMod.castHom hδ (ZMod δ) r = c), f r := by
  refine sum_equiv (Equiv.addRight w) (fun r => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, map_add, hw, add_zero]

variable {F : ℕ → ZMod g → K} {D : ℕ → ZMod M → K}

private theorem eq_zero_of_eq_neg {x : K} (h : x = -x) : x = 0 := by
  have : (2 : K) * x = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- **Two private positions** (`subsec:full-read`), with the shift `-H` omitted: the hypothesis on
the shifts is asked only for `h ≠ -H`, as the equation is available for `1 ≤ h + H < g`; the two
omitted increments are equal and are restored by summation. -/
theorem level_empty {d H : ℕ} [NeZero d] (B : ZMod d → K)
    (hodd : ∀ i, B (-H - i) = -B i) (hzero : ∀ h ≤ H, B (-(h : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B (j + s) = B j) → s = 0) (T : ZMod d) (Live : ZMod d → Prop)
    (hlive : ∀ x, Live x → x ≠ 0 ∧ x + T ≠ 0 ∧ B x + B (x + T - H) = 0 ∧
      ∀ h, h ≠ -(H : ZMod d) → x + h ≠ 0 → B (x + h) ≠ B h →
        B (x + T - H) + B h ≠ 0 ∧ (x + h + T ≠ 0 → Live (x + h))) :
    ∀ x, ¬ Live x := by
  have B0 : B 0 = 0 := by simpa using hzero 0 (Nat.zero_le _)
  have BH : B (-(H : ZMod d)) = 0 := hzero H le_rfl
  -- a finite set closed under a translation is closed under all its multiples
  have closed : ∀ (S : ZMod d → Prop) (s : ZMod d), (∀ h, S h → S (h + s)) →
      (∀ h, S h → ∀ n : ℕ, S (h + n * s)) := by
    intro S s hs h hh n
    induction n with
    | zero => simpa using hh
    | succ n ih =>
      have := hs _ ih
      rwa [show h + (n : ZMod d) * s + s = h + ((n + 1 : ℕ) : ZMod d) * s by push_cast; ring]
        at this
  have back : ∀ (S : ZMod d → Prop) (s : ZMod d), (∀ h, S h → S (h + s)) →
      (∀ h, S h → S (h - s)) := by
    intro S s hs h hh
    have := closed S s hs h hh (d - 1)
    have e : h + ((d - 1 : ℕ) : ZMod d) * s = h - s := by
      rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one]; ring
    rwa [e] at this
  -- the level of a live position with a nonzero value
  have level : ∀ x, Live x → B x ≠ 0 →
      (∀ h, (B h = B x ∨ h = 0) → (B (h + x) = B x ∨ h + x = 0)) ∧
      (∀ h, (B h = -B x ∨ h = -(H : ZMod d)) → (B (h - x) = -B x ∨ h - x = -(H : ZMod d))) ∧
      B (-x - T) = B x ∧ B (x + T - H) = -B x := by
    intro x hx hc
    obtain ⟨hx0, hxT, h1, h2⟩ := hlive x hx
    have e1 : B (x + T - H) = -B x := by linear_combination h1
    refine ⟨fun h hh => ?_, fun h hh => ?_, ?_, e1⟩
    · rcases hh with hh | rfl
      swap
      · rw [zero_add]; exact Or.inl rfl
      by_cases c : h + x = 0
      · exact Or.inr c
      refine Or.inl ?_
      by_contra d'
      rw [add_comm] at c d'
      have nH : h ≠ -(H : ZMod d) := fun e => hc (by rw [← hh, e, BH])
      exact (h2 h nH c (by rw [hh]; exact d')).1 (by rw [e1, hh, neg_add_cancel])
    · rcases hh with hh | rfl
      swap
      · left
        have := hodd x
        rwa [show -(H : ZMod d) - x = -H - x from rfl]
      by_cases c : h - x = -(H : ZMod d)
      · exact Or.inr c
      refine Or.inl ?_
      by_contra d'
      -- reflect: the change at `h - x` is a change at `-H - h`
      set h' := -(H : ZMod d) - h with hh'
      have r1 : B (x + h') = -B (h - x) := by
        rw [← hodd]; congr 1; rw [hh']; ring
      have r2 : B h' = -B h := by rw [hh', hodd]
      have c' : x + h' ≠ 0 := fun d'' => c (by rw [hh'] at d''; linear_combination -d'')
      have ne : B (x + h') ≠ B h' := by
        rw [r1, r2, hh, neg_neg]
        exact fun d'' => d' (by rw [← d'', neg_neg])
      have nH : h' ≠ -(H : ZMod d) := fun e => by
        have h0 : h = 0 := by rw [hh'] at e; linear_combination -e
        rw [h0, B0] at hh
        exact hc (neg_eq_zero.mp hh.symm)
      exact (h2 h' nH c' ne).1 (by rw [e1, r2, hh, neg_neg, neg_add_cancel])
    · rw [show -x - T = -(H : ZMod d) - (x + T - H) by ring, hodd, e1, neg_neg]
  -- live positions have value zero
  have zeroval : ∀ x, Live x → B x = 0 := by
    intro x hx
    by_contra hc
    obtain ⟨hx0, hxT, h1, h2⟩ := hlive x hx
    obtain ⟨cl, cl', -, e1⟩ := level x hx hc
    set c := B x with hcdef
    have Sx : ∀ h, (B h = c ∨ h = 0) → (B (h - x) = c ∨ h - x = 0) :=
      back (fun h => B h = c ∨ h = 0) x cl
    have negx : B (-x) = c := by
      rcases Sx 0 (Or.inr rfl) with h | h
      · rwa [zero_sub] at h
      · exact absurd (neg_eq_zero.mp (by rwa [zero_sub] at h)) hx0
    have hH0 : (H : ZMod d) ≠ 0 := by
      intro h0
      have o := hodd x
      rw [h0, neg_zero, zero_sub, negx] at o
      exact hc (eq_zero_of_eq_neg o)
    -- `-H` is live, then `x - H`
    have TH : -(H : ZMod d) + T ≠ 0 := by
      intro h0
      have : x + T - H = x := by linear_combination h0
      rw [this] at e1
      exact hc (eq_zero_of_eq_neg e1)
    have live1 : Live (-(H : ZMod d)) := by
      set h := -(H : ZMod d) - x with hh
      have e : x + h = -(H : ZMod d) := by rw [hh]; ring
      have ne : B (x + h) ≠ B h := by
        rw [e, BH, hh, hodd]
        exact fun d' => hc (neg_eq_zero.mp d'.symm)
      have nH : h ≠ -(H : ZMod d) := fun c' => hx0 (by rw [hh] at c'; linear_combination -c')
      have := (h2 h nH (by rw [e]; exact neg_ne_zero.mpr hH0) ne).2 (by rw [e]; exact TH)
      rwa [e] at this
    have val : B (x - H) = -c := by
      have o := hodd (-x)
      rw [negx] at o
      rw [show x - (H : ZMod d) = -H - -x by ring]
      exact o
    have live2 : Live (x - H) := by
      have e : -(H : ZMod d) + x = x - H := by ring
      have ne : B (-(H : ZMod d) + x) ≠ B x := by
        rw [e, val]
        exact fun d' => hc (eq_zero_of_eq_neg (by linear_combination -d'))
      have nz : -(H : ZMod d) + x ≠ 0 := by
        rw [e]
        intro h0
        rw [h0, B0] at val
        exact hc (neg_eq_zero.mp val.symm)
      have hT : -(H : ZMod d) + x + T ≠ 0 := by
        intro h0
        have : -x - T = -(H : ZMod d) := by linear_combination -h0
        have o := (level x hx hc).2.2.1
        rw [this, BH] at o
        exact hc o.symm
      have nH : x ≠ -(H : ZMod d) := fun c' => hc (by rw [hcdef, c', BH])
      have := ((hlive _ live1).2.2.2 x nH nz ne).2 hT
      rwa [e] at this
    set z := x - (H : ZMod d) with hz
    have hzc : B z ≠ 0 := by rw [val]; exact neg_ne_zero.mpr hc
    obtain ⟨zl, zl', -, -⟩ := level z live2 hzc
    rw [val] at zl zl'
    rw [neg_neg] at zl'
    -- the two translations force `x + z = -H`
    have ne_c : c ≠ -c := fun d' => hc (eq_zero_of_eq_neg d')
    have Jx : ∀ h, (B h = -c ∨ h = -(H : ZMod d)) → (B (h + x) = -c ∨ h + x = -(H : ZMod d)) := by
      intro h hh
      have := back (fun h => B h = -c ∨ h = -(H : ZMod d)) (-x)
        (fun h hh => by rw [← sub_eq_add_neg]; exact cl' h hh) h hh
      rwa [sub_neg_eq_add] at this
    have Jz : ∀ h, (B h = c ∨ h = -(H : ZMod d)) → (B (h + z) = c ∨ h + z = -(H : ZMod d)) := by
      intro h hh
      have := back (fun h => B h = c ∨ h = -(H : ZMod d)) (-z)
        (fun h hh => by rw [← sub_eq_add_neg]; exact zl' h hh) h hh
      rwa [sub_neg_eq_add] at this
    have key : ∀ u v : ZMod d, B u = c → B v = -c → (∀ h, (B h = -c ∨ h = -(H : ZMod d)) →
        (B (h + u) = -c ∨ h + u = -(H : ZMod d))) → (∀ h, (B h = c ∨ h = -(H : ZMod d)) →
        (B (h + v) = c ∨ h + v = -(H : ZMod d))) → u + v = -(H : ZMod d) := by
      intro u v hu hv Ju Jv
      have a := Ju v (Or.inl hv)
      have b := Jv u (Or.inl hu)
      rw [add_comm v u] at a
      rcases a with a | a
      · rcases b with b | b
        · exact absurd (b.symm.trans a) ne_c
        · exact b
      · exact a
    have mult : ∀ (S : ZMod d → Prop) (s : ZMod d), (∀ h, S h → S (h + s)) →
        ∀ h, S h → S (h + 2 * s) := by
      intro S s hs h hh
      have := closed S s hs h hh 2
      simpa using this
    have k1 := key x z rfl val Jx Jz
    have two : ∀ (s : ZMod d) (L : ℚ), True := fun _ _ => trivial
    have x2 : 2 * x = 0 := by
      by_contra h0
      have hu : B (2 * x) = c := by
        have := closed (fun h => B h = c ∨ h = 0) x cl 0 (Or.inr rfl) 2
        rw [zero_add] at this
        rcases this with h | h
        · simpa using h
        · exact absurd (by simpa using h) h0
      have k2 := key (2 * x) z hu val (mult _ x Jx) Jz
      exact hx0 (by linear_combination k2 - k1)
    have z2 : 2 * z = 0 := by
      by_contra h0
      have hv : B (2 * z) = -c := by
        have := closed (fun h => B h = -c ∨ h = 0) z zl 0 (Or.inr rfl) 2
        rw [zero_add] at this
        rcases this with h | h
        · simpa using h
        · exact absurd (by simpa using h) h0
      have k2 := key x (2 * z) rfl hv Jx (mult _ z Jz)
      have : z = 0 := by linear_combination k2 - k1
      exact hzc (by rw [this, B0])
    -- a cyclic group has one element of order two
    have xz : x = z := by
      have half : ∀ a : ZMod d, a ≠ 0 → 2 * a = 0 → 2 * a.val = d := by
        intro a ha h2a
        have h : ((2 * a.val : ℕ) : ZMod d) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val, h2a]
        obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h
        have h1 := ZMod.val_lt a
        have h3 : a.val ≠ 0 := fun c => ha ((ZMod.val_eq_zero a).mp c)
        have : k = 1 := by
          rcases k with _ | _ | k
          · omega
          · rfl
          · have := Nat.mul_le_mul_left d (show 2 ≤ k + 1 + 1 by omega)
            omega
        subst this
        omega
      have z0 : z ≠ 0 := fun c => hzc (by rw [c, B0])
      have e : x.val = z.val := by
        have := half x hx0 x2
        have := half z z0 z2
        omega
      exact ZMod.val_injective d e
    rw [← xz] at val
    exact ne_c val
  intro x hx
  obtain ⟨hx0, hxT, h1, h2⟩ := hlive x hx
  have bx := zeroval x hx
  have e1 : B (x + T - H) = 0 := by rw [bx, zero_add] at h1; exact h1
  -- every change under `x` away from the two omitted shifts lands at zero
  have lands : ∀ h, h ≠ -(H : ZMod d) → B (x + h) ≠ B h → B (x + h) = 0 := by
    intro h nH hne
    by_cases c : x + h = 0
    · rw [c, B0]
    have := h2 h nH c hne
    by_cases hT : x + h + T = 0
    · refine absurd ?_ this.1
      have : h = -(H : ZMod d) - (x + T - H) := by linear_combination hT
      rw [e1, this, hodd, e1, neg_zero, add_zero]
    exact zeroval _ (this.2 hT)
  have away : ∀ h, h ≠ -(H : ZMod d) → h ≠ -x → B (h + x) = B h := by
    intro h nH nx
    rw [add_comm]
    by_contra hne
    have z := lands h nH hne
    set h' := -(H : ZMod d) - x - h with hh'
    have r1 : B (x + h') = -B h := by
      rw [← hodd]; congr 1; rw [hh']; ring
    have r2 : B h' = -B (x + h) := by
      rw [← hodd]; congr 1; rw [hh']; ring
    have hb : B h ≠ 0 := fun c => hne (z.trans c.symm)
    have nH' : h' ≠ -(H : ZMod d) := fun c => nx (by rw [hh'] at c; linear_combination -c)
    have := lands h' nH' (by rw [r1, r2, z, neg_zero]; exact neg_ne_zero.mpr hb)
    rw [r1] at this
    exact hb (neg_eq_zero.mp this)
  -- the two omitted increments are equal, and all increments sum to zero
  have period : ∀ h, B (h + x) = B h := by
    set Δ : ZMod d → K := fun h => B (h + x) - B h with hΔ
    have off : ∀ h, h ≠ -(H : ZMod d) → h ≠ -x → Δ h = 0 := fun h a b =>
      sub_eq_zero.2 (away h a b)
    have total : ∑ h, Δ h = 0 := by
      simp only [hΔ, Finset.sum_sub_distrib, sub_eq_zero]
      exact Fintype.sum_equiv (Equiv.addRight x) (fun h => B (h + x)) B fun _ => rfl
    have v1 : Δ (-(H : ZMod d)) = -B (-x) := by
      simp only [hΔ]
      rw [BH, sub_zero, ← hodd]
      congr 1
      ring
    have v2 : Δ (-x) = -B (-x) := by
      simp only [hΔ]
      rw [neg_add_cancel, B0, zero_sub]
    have z2 : Δ (-x) = 0 := by
      by_cases e : -(H : ZMod d) = -x
      · rw [Fintype.sum_eq_single (-x) fun h hh => off h (e ▸ hh) hh] at total
        exact total
      rw [Fintype.sum_eq_add (-(H : ZMod d)) (-x) e fun h hh => off h hh.1 hh.2, v1, ← v2,
        ← two_mul] at total
      exact (mul_eq_zero.1 total).resolve_left two_ne_zero
    intro h
    refine sub_eq_zero.1 (?_ : Δ h = 0)
    by_cases a : h = -x
    · rw [a, z2]
    by_cases b : h = -(H : ZMod d)
    · rw [b, v1, ← v2, z2]
    exact off h b a
  exact hx0 (hper x period)

/-- **Two private endpoints**, through the level lemma. -/
theorem two_private (B : ZMod d → K) (hHd : H < d)
    (hF0 : ∀ z, F 0 z = B (ZMod.castHom hdg (ZMod d) z))
    (hodd : ∀ i, B (-H - i) = -B i) (hblank : ∀ k ≤ H, B (-(k : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B (j + s) = B j) → s = 0) (E : Transfers hdg hgM H F D) {T : ℕ}
    (hT1 : 1 ≤ T) (hTg : T ≤ g)
    (ih : ∀ T', T < T' → T' ≤ g → ∀ y : ZMod M,
      (ZMod.castHom hdg (ZMod d) (pg hgM y) ≠ 0 ∨
        ZMod.castHom hdg (ZMod d) (pg hgM y) + T' ≠ 0) → D T' y = 0)
    (idem : H = 0 → ∀ x : ZMod M, ZMod.castHom hdg (ZMod d) (pg hgM x) ≠ 0 →
      ZMod.castHom hdg (ZMod d) (pg hgM x) + T ≠ 0 →
      (B (ZMod.castHom hdg (ZMod d) (pg hgM x))
        + B (ZMod.castHom hdg (ZMod d) (pg hgM x) + T)) * D T x = 0)
    (x : ZMod M) (hx : ZMod.castHom hdg (ZMod d) (pg hgM x) ≠ 0)
    (hxT : ZMod.castHom hdg (ZMod d) (pg hgM x) + T ≠ 0) : D T x = 0 := by
  set ρ : ZMod M → ZMod d := fun y => ZMod.castHom hdg (ZMod d) (pg hgM y) with hρ
  have hdg' : d ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne g)) hdg
  have B0 : B 0 = 0 := by simpa using hblank 0 (Nat.zero_le _)
  have off : ∀ y, ρ y ≠ 0 → pg hgM y ≠ 0 := fun y hy c => hy (by simp only [hρ, c, map_zero])
  -- the equation for two private endpoints, at every class of shifts
  have eq : ∀ (y : ZMod M) (s : ℤ), ρ y ≠ 0 → ρ y + T ≠ 0 → ρ y + s ≠ 0 → 1 ≤ s + H →
      s + H < g → (B (ρ y + s) - B s) * D T y
        + (B (ρ y + T - H) + B s) * D T (y + (s : ZMod M)) = 0 := by
    intro y s hy hyT hys s1 s2
    have cs : ZMod.castHom hdg (ZMod d) ((s : ℤ) : ZMod g) = (s : ZMod d) := map_intCast _ _
    have h := E.difference T y s hT1 hTg s1 s2 (off y hy)
      (fun c => hys (by
        have := congrArg (ZMod.castHom hdg (ZMod d)) c
        rwa [map_add, cs, map_zero] at this))
      (fun c => hyT (by
        have := congrArg (ZMod.castHom hdg (ZMod d)) c
        rwa [map_add, map_natCast, map_zero] at this))
    have z1 : ∀ u, 0 < u → u < g - T + 1 → D (T + u) (y - u) = 0 := fun u hu hu' => by
      refine ih (T + u) (by omega) (by omega) _ (Or.inr ?_)
      rw [pg_sub, map_sub, pg_natCast, map_natCast, Nat.cast_add]
      intro c
      exact hyT (by linear_combination c)
    have z2 : ∀ u, 0 < u → u < g - T + 1 → D (T + u) (y + (s : ZMod M)) = 0 := fun u hu hu' => by
      refine ih (T + u) (by omega) (by omega) _ (Or.inl ?_)
      rwa [pg_add, map_add, pg_intCast, cs]
    unfold sum1 sum2 at h
    rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)) (fun u hu h0 => by
        rw [z1 u (Nat.pos_of_ne_zero h0) (mem_range.1 hu), mul_zero]),
      sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)) (fun u hu h0 => by
        rw [z2 u (Nat.pos_of_ne_zero h0) (mem_range.1 hu), mul_zero])] at h
    simp only [Nat.cast_zero, add_zero, sub_zero, hF0, map_add, map_sub, map_natCast, cs] at h
    exact h
  have rel : ∀ y, ρ y ≠ 0 → ρ y + T ≠ 0 → D T y ≠ 0 → B (ρ y) + B (ρ y + T - H) = 0 := by
    intro y hy hyT hD
    refine (mul_eq_zero.1 ?_).resolve_right hD
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · have := idem h0 y hy hyT
      rwa [show ρ y + T - (H : ZMod d) = ρ y + T by rw [h0, Nat.cast_zero, sub_zero]]
    have h := eq y 0 hy hyT (by rwa [Int.cast_zero, add_zero]) (by omega) (by omega)
    rw [Int.cast_zero, Int.cast_zero, add_zero, add_zero, B0, sub_zero, add_zero, ← add_mul] at h
    exact h
  by_contra hD
  refine level_empty (H := H) B hodd hblank hper (T : ZMod d)
    (fun z => z ≠ 0 ∧ z + T ≠ 0 ∧ ∃ y, ρ y = z ∧ D T y ≠ 0) (fun z hz => ?_) (ρ x)
    ⟨hx, hxT, x, rfl, hD⟩
  obtain ⟨z0, zT, y, rfl, hy⟩ := hz
  refine ⟨z0, zT, rel y z0 zT hy, fun h hH hzh hne => ?_⟩
  -- a representative of the shift
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (ZMod.castHom hdg (ZMod d)) h
  obtain ⟨s1, s2, s3⟩ := lift_spec (H := H) r
  have sh : ((lift H r : ℤ) : ZMod d) = h := by
    rw [← hr, ← map_intCast (ZMod.castHom hdg (ZMod d)), s3]
  have nH : r ≠ -(H : ZMod g) := fun c => hH (by rw [← hr, c, map_neg, map_natCast])
  have key := eq y (lift H r) z0 zT (by rwa [sh]) s1 (lift_lt r nH)
  rw [sh] at key
  have h1 : (B (ρ y + h) - B h) * D T y ≠ 0 := mul_ne_zero (sub_ne_zero.2 hne) hy
  have h2 : (B (ρ y + T - H) + B h) * D T (y + (lift H r : ZMod M)) ≠ 0 := fun c => by
    rw [c, add_zero] at key
    exact h1 key
  refine ⟨left_ne_zero_of_mul h2, fun hT' => ⟨hzh, hT', y + (lift H r : ZMod M), ?_,
    right_ne_zero_of_mul h2⟩⟩
  simp only [hρ, pg_add, map_add, pg_intCast]
  rw [map_intCast, sh]

/-- **A private start and a closing position on `d`** (the mixed pair). -/
theorem mixed (B : ZMod d → K) (hF0 : ∀ z, F 0 z = B (ZMod.castHom hdg (ZMod d) z))
    (hodd : ∀ i, B (-H - i) = -B i) (hblank : ∀ k ≤ H, B (-(k : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B (j + s) = B j) → s = 0) (E : Transfers hdg hgM H F D) {T : ℕ}
    (hT1 : 1 ≤ T) (hTg : T ≤ g)
    (ih : ∀ T', T < T' → T' ≤ g → ∀ y : ZMod M,
      (ZMod.castHom hdg (ZMod d) (pg hgM y) ≠ 0 ∨
        ZMod.castHom hdg (ZMod d) (pg hgM y) + T' ≠ 0) → D T' y = 0)
    (two : ∀ y : ZMod M, ZMod.castHom hdg (ZMod d) (pg hgM y) ≠ 0 →
      ZMod.castHom hdg (ZMod d) (pg hgM y) + T ≠ 0 → D T y = 0)
    (x : ZMod M) (hx : ZMod.castHom hdg (ZMod d) (pg hgM x) ≠ 0)
    (hxT : ZMod.castHom hdg (ZMod d) (pg hgM x) + T = 0) : D T x = 0 := by
  set π := ZMod.castHom hdg (ZMod d) with hπ
  set χ := π (pg hgM x) with hχ
  have B0 : B 0 = 0 := by simpa using hblank 0 (Nat.zero_le _)
  have BH : B (-(H : ZMod d)) = 0 := hblank H le_rfl
  have hχT : χ = -(T : ZMod d) := eq_neg_of_add_eq_zero_left hxT
  -- a class of shifts, away from `-H` and `T`, at which the leading list changes
  obtain ⟨h, hh1, hh2, hh3⟩ : ∃ h : ZMod d, h ≠ -(H : ZMod d) ∧ h ≠ T ∧ B (h - T) ≠ B h := by
    by_contra hcon
    set Δ : ZMod d → K := fun z => B (z - T) - B z with hΔ
    have off : ∀ z, z ≠ -(H : ZMod d) → z ≠ T → Δ z = 0 := fun z a b =>
      sub_eq_zero.2 (by_contra fun c => hcon ⟨z, a, b, c⟩)
    have total : ∑ z, Δ z = 0 := by
      simp only [hΔ, sum_sub_distrib, sub_eq_zero]
      exact Fintype.sum_equiv (Equiv.subRight (T : ZMod d)) (fun z => B (z - T)) B fun _ => rfl
    have vH : Δ (-(H : ZMod d)) = -B T := by
      simp only [hΔ]
      rw [BH, sub_zero, show -(H : ZMod d) - T = -H - (T : ZMod d) by ring, hodd]
    have vT : Δ T = -B T := by
      simp only [hΔ, sub_self, B0, zero_sub]
    have zT : Δ T = 0 := by
      by_cases e : -(H : ZMod d) = T
      · rw [Fintype.sum_eq_single (T : ZMod d) fun z hz => off z (e ▸ hz) hz] at total
        exact total
      rw [Fintype.sum_eq_add (-(H : ZMod d)) T e fun z hz => off z hz.1 hz.2, vH, vT,
        ← two_mul] at total
      rw [vT]
      exact (mul_eq_zero.1 total).resolve_left two_ne_zero
    have all : ∀ z, Δ z = 0 := fun z => by
      by_cases a : z = T
      · rw [a, zT]
      by_cases b : z = -(H : ZMod d)
      · rw [b, vH, ← vT, zT]
      exact off z b a
    have : -(T : ZMod d) = 0 := hper _ fun j => by
      have := all j
      simp only [hΔ, sub_eq_zero] at this
      rwa [← sub_eq_add_neg]
    exact hx (hχT.trans this)
  set R := univ.filter (fun r : ZMod g => π r = h) with hR
  have hRne : R.Nonempty := by
    obtain ⟨r, hr⟩ := ZMod.ringHom_surjective π h
    exact ⟨r, mem_filter.2 ⟨mem_univ _, hr⟩⟩
  have first : ∀ r ∈ R, ∑ u ∈ range (g - T + 1),
      (F u (pg hgM x + r) - F u (r + u)) * D (T + u) (x - u) = 0 := by
    intro r hr
    have hr' : π r = h := (mem_filter.1 hr).2
    obtain ⟨s1, s2, s3⟩ := lift_spec (H := H) r
    set s := lift H r with hs
    have sh : (s : ZMod d) = h := by
      rw [← hr', ← map_intCast π, s3]
    have start : pg hgM x ≠ 0 := fun c => hx (by rw [hχ, c, map_zero])
    have second : pg hgM x + s ≠ 0 := fun c => by
      have := congrArg π c
      rw [map_add, map_zero, map_intCast, sh, ← hχ, hχT, neg_add_eq_zero] at this
      exact hh2 this.symm
    have s3' : s + H < g := lift_lt r fun c => hh1 (by rw [← hr', c, map_neg, map_natCast])
    have goal : sum1 hgM F D T x s = 0 := by
      by_cases hc : pg hgM x + T = 0
      · exact E.contact T x s hT1 hTg s1 s3' start second hc ih
      have h0 := E.difference T x s hT1 hTg s1 s3' start second hc
      have z : sum2 hgM H F D T x s = 0 := by
        refine sum_eq_zero fun u hu => ?_
        rw [mem_range] at hu
        have priv : π (pg hgM (x + (s : ZMod M))) = h - T := by
          rw [pg_add, map_add, pg_intCast, map_intCast, sh, ← hχ, hχT]
          ring
        have priv0 : h - (T : ZMod d) ≠ 0 := sub_ne_zero.2 hh2
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        swap
        · rw [ih (T + u) (by omega) (by omega) _ (Or.inl (by rwa [priv])), mul_zero]
        rw [Nat.cast_zero, add_zero, add_zero, add_zero, s3, hF0, hF0, map_sub, map_add,
          map_natCast, map_natCast, hr', ← hχ, show χ + (T : ZMod d) - H = -(H : ZMod d) by
            rw [hxT, zero_sub], BH, zero_add]
        by_cases h0' : h = 0
        · rw [h0', B0, zero_mul]
        rw [two _ (by rwa [priv]) (by rwa [priv, sub_add_cancel]), mul_zero]
      rwa [z, add_zero] at h0
    unfold sum1 at goal
    rwa [s3] at goal
  have total := sum_eq_zero first
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)) fun u hu h0 => ?_] at total
  swap
  · rw [mem_range] at hu
    by_cases hD : D (T + u) (x - u) = 0
    · exact sum_eq_zero fun _ _ => by rw [hD, mul_zero]
    have onδ : π (pg hgM (x - u)) = 0 := by_contra fun c =>
      hD (ih (T + u) (by omega) (by omega) _ (Or.inl c))
    have w : π (pg hgM x - u) = 0 := by rwa [pg_sub, pg_natCast] at onδ
    rw [← sum_mul]
    refine mul_eq_zero_of_left ?_ _
    rw [sum_sub_distrib, sub_eq_zero]
    have := sum_class (K := K) hdg h (fun r => F u (r + u)) (w := pg hgM x - u) w
    refine Eq.trans (sum_congr rfl fun r _ => ?_) this
    congr 1
    ring
  have lead : ∀ r ∈ R, (F 0 (pg hgM x + r) - F 0 (r + (0 : ℕ))) * D (T + 0) (x - (0 : ℕ))
      = (B (h - T) - B h) * D T x := by
    intro r hr
    rw [Nat.cast_zero, Nat.cast_zero, add_zero, sub_zero, add_zero, hF0, hF0, map_add,
      (mem_filter.1 hr).2, ← hχ, hχT, neg_add_eq_sub]
  rw [sum_congr rfl lead, sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with c | c
  · exact absurd c (Nat.cast_ne_zero.2 hRne.card_pos.ne')
  · exact (mul_eq_zero.1 c).resolve_left (sub_ne_zero.2 hh3)

omit [NeZero d] [NeZero g] [CharZero K] in
theorem zeroOff_refl {δ : ℕ} (hδ : δ ∣ g) (h : ZeroOff hgM hδ D) : ZeroOff hgM hδ (refl D) := by
  intro T h1 h2 x hx
  have e : ZMod.castHom hδ (ZMod δ) (pg hgM (-x - T))
      = -(ZMod.castHom hδ (ZMod δ) (pg hgM x) + T) := by
    rw [pg_sub, show pg hgM (-x) = -pg hgM x from map_neg _ _, pg_natCast, map_sub, map_neg,
      map_natCast]
    ring
  refine h T h1 h2 _ ?_
  rw [e]
  rcases hx with c | c
  · refine Or.inr fun c' => c ?_
    linear_combination -c'
  · exact Or.inl (neg_ne_zero.2 c)

/-- **`P(d)`**: every difference with an endpoint off `d` vanishes. -/
theorem zero_off_d (B : ZMod d → K) (hHd : H < d)
    (hF0 : ∀ z, F 0 z = B (ZMod.castHom hdg (ZMod d) z))
    (hodd : ∀ i, B (-H - i) = -B i) (hblank : ∀ k ≤ H, B (-(k : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B (j + s) = B j) → s = 0) (E : Transfers hdg hgM H F D)
    (E' : Transfers hdg hgM H F (refl D))
    (idem : H = 0 → ∀ T, 1 ≤ T → T ≤ g →
      (∀ T', T < T' → T' ≤ g → ∀ y : ZMod M,
        (ZMod.castHom hdg (ZMod d) (pg hgM y) ≠ 0 ∨
          ZMod.castHom hdg (ZMod d) (pg hgM y) + T' ≠ 0) → D T' y = 0) →
      ∀ x : ZMod M, ZMod.castHom hdg (ZMod d) (pg hgM x) ≠ 0 →
        ZMod.castHom hdg (ZMod d) (pg hgM x) + T ≠ 0 →
        (B (ZMod.castHom hdg (ZMod d) (pg hgM x))
          + B (ZMod.castHom hdg (ZMod d) (pg hgM x) + T)) * D T x = 0) :
    ZeroOff hgM hdg D := by
  intro T
  induction hn : g - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro hT1 hTg x hx
    have ih : ∀ T', T < T' → T' ≤ g → ∀ y : ZMod M,
        (ZMod.castHom hdg (ZMod d) (pg hgM y) ≠ 0 ∨
          ZMod.castHom hdg (ZMod d) (pg hgM y) + T' ≠ 0) → D T' y = 0 :=
      fun T' h1 h2 => IH (g - T') (by omega) T' rfl (by omega) h2
    have two := two_private hdg hgM B hHd hF0 hodd hblank hper E hT1 hTg ih
      (fun h => idem h T hT1 hTg ih)
    have e : ∀ y : ZMod M, ZMod.castHom hdg (ZMod d) (pg hgM (-y - T))
        = -(ZMod.castHom hdg (ZMod d) (pg hgM y) + T) := fun y => by
      rw [pg_sub, show pg hgM (-y) = -pg hgM y from map_neg _ _, pg_natCast, map_sub, map_neg,
        map_natCast]
      ring
    by_cases h1 : ZMod.castHom hdg (ZMod d) (pg hgM x) = 0
    swap
    · by_cases h2 : ZMod.castHom hdg (ZMod d) (pg hgM x) + T = 0
      · exact mixed hdg hgM B hF0 hodd hblank hper E hT1 hTg ih two x h1 h2
      · exact two x h1 h2
    have h2 : ZMod.castHom hdg (ZMod d) (pg hgM x) + T ≠ 0 := hx.resolve_left fun c => c h1
    -- turn: the closing position becomes the start
    have ih' : ∀ T', T < T' → T' ≤ g → ∀ y : ZMod M,
        (ZMod.castHom hdg (ZMod d) (pg hgM y) ≠ 0 ∨
          ZMod.castHom hdg (ZMod d) (pg hgM y) + T' ≠ 0) → refl D T' y = 0 := by
      intro T' h3 h4 y hy
      unfold refl
      have e' : ZMod.castHom hdg (ZMod d) (pg hgM (-y - T'))
          = -(ZMod.castHom hdg (ZMod d) (pg hgM y) + T') := by
        rw [pg_sub, show pg hgM (-y) = -pg hgM y from map_neg _ _, pg_natCast, map_sub, map_neg,
          map_natCast]
        ring
      refine ih T' h3 h4 _ ?_
      rw [e']
      rcases hy with c | c
      · refine Or.inr fun c' => c ?_
        linear_combination -c'
      · exact Or.inl (neg_ne_zero.2 c)
    have two' : ∀ y : ZMod M, ZMod.castHom hdg (ZMod d) (pg hgM y) ≠ 0 →
        ZMod.castHom hdg (ZMod d) (pg hgM y) + T ≠ 0 → refl D T y = 0 := fun y a b => by
      refine two _ (by rw [e]; exact neg_ne_zero.2 b) (by
        rw [e]
        intro c
        exact a (by linear_combination -c))
    have key := mixed hdg hgM B hF0 hodd hblank hper E' hT1 hTg ih' two' (-x - T)
      (by rw [e]; exact neg_ne_zero.2 h2) (by rw [e, h1]; ring)
    unfold refl at key
    rwa [show -(-x - (T : ZMod M)) - T = x by ring] at key

/-- **The step `δ → δ'` at the start**: a nonzero difference with both endpoints on `δ`, the larger
reaches being on `δ'`, starts on `δ'`. -/
theorem start_on_next {δ δ' : ℕ} (hdδ : d ∣ δ) (hδg : δ ∣ g) (hδδ' : δ ∣ δ') (hδ'g : δ' ∣ g)
    (hHd : H < d) (hF : ∀ s < g, ∀ z : ZMod g, F s ((s : ZMod g) - H - z) = -F s z)
    (per : ∀ s < δ, ∀ z w : ZMod g, ZMod.castHom hδ'g (ZMod δ') w = 0 →
      (s ≠ H ∨ ZMod.castHom hδg (ZMod δ) z ≠ 0) → F s (z + w) = F s z)
    (grow : ∀ w : ZMod g, ZMod.castHom hδg (ZMod δ) w = 0 →
      (∀ s, 0 < s → s < δ → ∀ z : ZMod g, (ZMod.castHom hδg (ZMod δ) z ≠ 0 ∨ s ≠ H) →
        F s (z + w) = F s z) → ZMod.castHom hδ'g (ZMod δ') w = 0)
    (E : Transfers hdg hgM H F D) (Pd : ZeroOff hgM hdg D) (Pδ : ZeroOff hgM hδg D) {T : ℕ}
    (hTg : T ≤ g)
    (higher : ∀ T', T < T' → T' ≤ g → ∀ y : ZMod M,
      ZMod.castHom hδg (ZMod δ) (pg hgM y) = 0 →
      ZMod.castHom hδg (ZMod δ) (pg hgM y) + T' = 0 → D T' y ≠ 0 →
      ZMod.castHom hδ'g (ZMod δ') (pg hgM y) = 0)
    {x : ZMod M} (hx : ZMod.castHom hδg (ZMod δ) (pg hgM x) = 0)
    (hxT : ZMod.castHom hδg (ZMod δ) (pg hgM x) + T = 0) (hD : D T x ≠ 0) (hT1 : 1 ≤ T) :
    ZMod.castHom hδ'g (ZMod δ') (pg hgM x) = 0 := by
  set εδ := ZMod.castHom hδg (ZMod δ) with hεδ
  set ε := ZMod.castHom hδ'g (ZMod δ') with hε
  set w := pg hgM x with hw
  have hg0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hδ0 : 0 < δ := Nat.pos_of_ne_zero fun c => by
    rw [c] at hδg
    exact hg0.ne' (Nat.eq_zero_of_zero_dvd hδg)
  have hHδ : H < δ := lt_of_lt_of_le hHd (Nat.le_of_dvd hδ0 hdδ)
  have comp : ∀ r : ZMod g, ZMod.castHom hδδ' (ZMod δ) (ε r) = εδ r := fun r => by
    have : (ZMod.castHom hδδ' (ZMod δ)).comp ε = εδ := RingHom.ext_zmod _ _
    rw [← this, RingHom.comp_apply]
  have δT : δ ≤ T := by
    have : (T : ZMod δ) = 0 := by rwa [hx, zero_add] at hxT
    exact Nat.le_of_dvd hT1 ((ZMod.natCast_eq_zero_iff _ _).1 this)
  refine grow w hx fun s hs0 hsδ => ?_
  have small : ∀ n : ℕ, n < δ → 0 < n → (n : ZMod δ) ≠ 0 := fun n h1 h2 c => by
    have := Nat.le_of_dvd h2 ((ZMod.natCast_eq_zero_iff _ _).1 c)
    omega
  -- the classes other than the exceptional one
  have key : ∀ z : ZMod g, εδ z ≠ 0 → ε z ≠ (s : ZMod δ') - H → F s (z + w) = F s z := by
    intro z hz hz'
    set R := univ.filter (fun r : ZMod g => ε r = ε z - s) with hR
    have hRne : R.Nonempty := ⟨z - s, mem_filter.2 ⟨mem_univ _, by rw [map_sub, map_natCast]⟩⟩
    have rδ : ∀ r ∈ R, εδ r = εδ z - s := fun r hr => by
      rw [← comp r, (mem_filter.1 hr).2, map_sub, map_natCast, comp]
    have first : ∀ r ∈ R, ∑ u ∈ range (g - (T - s) + 1),
        (F u (w + s + r) - F u (r + u)) * D (T - s + u) (x + s - u) = 0 := by
      intro r hr
      obtain ⟨s1, s2, s3⟩ := lift_spec (H := H) r
      set σ := lift H r with hσ
      have start : pg hgM (x + s) = w + s := by rw [pg_add, pg_natCast]
      have startδ : εδ (w + s) = s := by rw [map_add, hx, zero_add, map_natCast]
      have h1 : pg hgM (x + s) ≠ 0 := fun c => by
        rw [start] at c
        rw [c, map_zero] at startδ
        exact small s hsδ hs0 startδ.symm
      have next : εδ (w + s + r) = εδ z := by
        rw [map_add, startδ, rδ r hr]
        ring
      have h2 : pg hgM (x + s) + σ ≠ 0 := fun c => by
        rw [start, s3] at c
        rw [c, map_zero] at next
        exact hz next.symm
      have s3' : σ + H < g := lift_lt r fun c => hz' (by
        have h3 := (mem_filter.1 hr).2
        rw [c, map_neg, map_natCast] at h3
        linear_combination -h3)
      have goal : sum1 hgM F D (T - s) (x + s) σ = 0 := by
        by_cases hc : pg hgM (x + s) + (T - s : ℕ) = 0
        · refine E.contact (T - s) (x + s) σ (by omega) (by omega) s1 s3' h1 h2 hc
            fun T' h3 h4 y hy => Pd T' (by omega) h4 y hy
        have h0 := E.difference (T - s) (x + s) σ (by omega) (by omega) s1 s3' h1 h2 hc
        have z2 : sum2 hgM H F D (T - s) (x + s) σ = 0 := by
          refine sum_eq_zero fun u hu => ?_
          rw [mem_range] at hu
          rw [Pδ (T - s + u) (by omega) (by omega) _ (Or.inl ?_), mul_zero]
          rw [pg_add, start, pg_intCast, s3, ← hεδ, next]
          exact hz
        rwa [z2, add_zero] at h0
      unfold sum1 at goal
      rwa [start, s3] at goal
    have total := sum_eq_zero first
    rw [sum_comm, sum_eq_single_of_mem s (mem_range.2 (by omega)) fun u hu hus => ?_] at total
    swap
    · rw [mem_range] at hu
      by_cases hDu : D (T - s + u) (x + s - u) = 0
      · exact sum_eq_zero fun _ _ => by rw [hDu, mul_zero]
      have onδ : εδ (pg hgM (x + s - u)) = 0 := by_contra fun c =>
        hDu (Pδ (T - s + u) (by omega) (by omega) _ (Or.inl c))
      have eu : εδ (pg hgM (x + s - u)) = (s : ZMod δ) - u := by
        rw [pg_sub, pg_add, pg_natCast, pg_natCast, map_sub, map_add, ← hw, hx, zero_add,
          map_natCast, map_natCast]
      have su : (s : ZMod δ) = u := sub_eq_zero.1 (eu ▸ onδ)
      have hus' : s < u := by
        by_contra c
        have : ((s - u : ℕ) : ZMod δ) = 0 := by rw [Nat.cast_sub (by omega), su, sub_self]
        exact small (s - u) (by omega) (by omega) this
      have onT : εδ (pg hgM (x + s - u)) + (T - s + u : ℕ) = 0 := by
        rw [onδ, zero_add, Nat.cast_add, Nat.cast_sub (show s ≤ T by omega), su, sub_add_cancel]
        rwa [hx, zero_add] at hxT
      have next := higher (T - s + u) (by omega) (by omega) _ onδ onT hDu
      have wk : ε (w + s - u) = 0 := by
        rw [pg_sub, pg_add, pg_natCast, pg_natCast, ← hw] at next
        exact next
      rw [← sum_mul]
      refine mul_eq_zero_of_left ?_ _
      rw [sum_sub_distrib, sub_eq_zero]
      refine Eq.trans (sum_congr rfl fun r _ => ?_)
        (sum_class (K := K) hδ'g (ε z - s) (fun r => F u (r + u)) (w := w + s - u) wk)
      congr 1
      ring
    have lead : ∀ r ∈ R, (F s (w + s + r) - F s (r + s)) * D (T - s + s) (x + s - s)
        = (F s (z + w) - F s z) * D T x := by
      intro r hr
      have v : ε (r + s - z) = 0 := by
        rw [map_sub, map_add, map_natCast, (mem_filter.1 hr).2]
        ring
      have p1 := per s hsδ z _ v (Or.inr hz)
      have p2 := per s hsδ (z + w) _ v (Or.inr (by rwa [map_add, hx, add_zero]))
      rw [show z + (r + s - z) = r + s by ring] at p1
      rw [show z + w + (r + s - z) = w + s + r by ring] at p2
      rw [p1, p2, Nat.sub_add_cancel (by omega : s ≤ T), add_sub_cancel_right]
    rw [sum_congr rfl lead, sum_const, nsmul_eq_mul] at total
    rcases mul_eq_zero.1 total with c | c
    · exact absurd c (Nat.cast_ne_zero.2 hRne.card_pos.ne')
    · exact sub_eq_zero.1 ((mul_eq_zero.1 c).resolve_right hD)
  -- the exceptional class, restored by summation
  have nonzero : ∀ z : ZMod g, εδ z ≠ 0 → F s (z + w) = F s z := by
    intro z hz
    by_cases hsH : s = H
    · refine key z hz fun c => hz ?_
      rw [← comp z, c, hsH, sub_self, map_zero]
    by_cases hz' : ε z ≠ (s : ZMod δ') - H
    · exact key z hz hz'
    rw [not_not] at hz'
    set C := univ.filter (fun r : ZMod g => εδ r = εδ z) with hC
    have total : ∑ r ∈ C, (F s (r + w) - F s r) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact sum_class (K := K) hδg (εδ z) (F s) hx
    set C' := C.filter (fun r => ε r = (s : ZMod δ') - H) with hC'
    have zC : z ∈ C' := mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, hz'⟩
    rw [← sum_subset (filter_subset (fun r => ε r = (s : ZMod δ') - H) C) fun r hr hr' => by
      have h1 : εδ r = εδ z := (mem_filter.1 hr).2
      rw [key r (by rwa [h1]) fun c => hr' (mem_filter.2 ⟨hr, c⟩), sub_self]] at total
    have const : ∀ r ∈ C', F s (r + w) - F s r = F s (z + w) - F s z := by
      intro r hr
      have v : ε (r - z) = 0 := by rw [map_sub, (mem_filter.1 hr).2, hz', sub_self]
      have p1 := per s hsδ z _ v (Or.inl hsH)
      have p2 := per s hsδ (z + w) _ v (Or.inl hsH)
      rw [show z + (r - z) = r by ring] at p1
      rw [show z + w + (r - z) = r + w by ring] at p2
      rw [p1, p2]
    rw [sum_congr rfl const, sum_const, nsmul_eq_mul] at total
    rcases mul_eq_zero.1 total with c | c
    · exact absurd c (Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨z, zC⟩))
    · exact sub_eq_zero.1 c
  intro z hz
  by_cases hz0 : εδ z ≠ 0
  · exact nonzero z hz0
  rw [not_not] at hz0
  have hsH : s ≠ H := hz.resolve_left fun c => c hz0
  -- the zero class, by reflection
  have sg : s < g := lt_of_lt_of_le hsδ (Nat.le_of_dvd hg0 hδg)
  have other : εδ ((s : ZMod g) - H - z - w) ≠ 0 := by
    rw [map_sub, map_sub, map_sub, map_natCast, map_natCast, hz0, hx, sub_zero, sub_zero]
    intro c
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (sub_eq_zero.1 c)
    rw [Nat.mod_eq_of_lt hsδ, Nat.mod_eq_of_lt hHδ] at h1
    exact hsH h1
  have h := nonzero _ other
  rw [show (s : ZMod g) - H - z - w + w = s - H - z by ring,
    show (s : ZMod g) - H - z - w = s - H - (z + w) by ring, hF s sg, hF s sg, neg_inj] at h
  exact h.symm

/-- **The growth step `P(δ) → P(δ')`**. -/
theorem growth {δ δ' : ℕ} (hdδ : d ∣ δ) (hδg : δ ∣ g) (hδδ' : δ ∣ δ') (hδ'g : δ' ∣ g)
    (hHd : H < d) (hF : ∀ s < g, ∀ z : ZMod g, F s ((s : ZMod g) - H - z) = -F s z)
    (per : ∀ s < δ, ∀ z w : ZMod g, ZMod.castHom hδ'g (ZMod δ') w = 0 →
      (s ≠ H ∨ ZMod.castHom hδg (ZMod δ) z ≠ 0) → F s (z + w) = F s z)
    (grow : ∀ w : ZMod g, ZMod.castHom hδg (ZMod δ) w = 0 →
      (∀ s, 0 < s → s < δ → ∀ z : ZMod g, (ZMod.castHom hδg (ZMod δ) z ≠ 0 ∨ s ≠ H) →
        F s (z + w) = F s z) → ZMod.castHom hδ'g (ZMod δ') w = 0)
    (E : Transfers hdg hgM H F D) (E' : Transfers hdg hgM H F (refl D))
    (Pd : ZeroOff hgM hdg D) (Pδ : ZeroOff hgM hδg D) : ZeroOff hgM hδ'g D := by
  -- both endpoints of a nonzero difference on `δ` are on `δ'`
  have main : ∀ T, 1 ≤ T → T ≤ g → ∀ x : ZMod M,
      ZMod.castHom hδg (ZMod δ) (pg hgM x) = 0 →
      ZMod.castHom hδg (ZMod δ) (pg hgM x) + T = 0 →
      (D T x ≠ 0 → ZMod.castHom hδ'g (ZMod δ') (pg hgM x) = 0) ∧
        (refl D T x ≠ 0 → ZMod.castHom hδ'g (ZMod δ') (pg hgM x) = 0) := by
    intro T
    induction hn : g - T using Nat.strong_induction_on generalizing T with
    | _ n IH =>
      intro hT1 hTg x hx hxT
      refine ⟨fun hD => ?_, fun hD => ?_⟩
      · exact start_on_next hdg hgM hdδ hδg hδδ' hδ'g hHd hF per grow E Pd Pδ hTg
          (fun T' h1 h2 y a b c => (IH (g - T') (by omega) T' rfl (by omega) h2 y a b).1 c)
          hx hxT hD hT1
      · exact start_on_next hdg hgM hdδ hδg hδδ' hδ'g hHd hF per grow E'
          (zeroOff_refl hgM hdg Pd) (zeroOff_refl hgM hδg Pδ) hTg
          (fun T' h1 h2 y a b c => (IH (g - T') (by omega) T' rfl (by omega) h2 y a b).2 c)
          hx hxT hD hT1
  intro T hT1 hTg x hx
  by_cases h1 : ZMod.castHom hδg (ZMod δ) (pg hgM x) ≠ 0
  · exact Pδ T hT1 hTg x (Or.inl h1)
  by_cases h2 : ZMod.castHom hδg (ZMod δ) (pg hgM x) + T ≠ 0
  · exact Pδ T hT1 hTg x (Or.inr h2)
  rw [not_not] at h1 h2
  by_contra hD
  have start := (main T hT1 hTg x h1 h2).1 hD
  have e : pg hgM (-x - T) = -(pg hgM x + T) := by
    rw [pg_sub, show pg hgM (-x) = -pg hgM x from map_neg _ _, pg_natCast]
    ring
  have turned : ZMod.castHom hδg (ZMod δ) (pg hgM (-x - T)) = 0 := by
    rw [e, map_neg, map_add, map_natCast, h2, neg_zero]
  have rD : refl D T (-x - T) = D T x := by
    unfold refl
    congr 1
    ring
  have stop := (main T hT1 hTg (-x - T) turned (by
    have : (T : ZMod δ) = 0 := by rwa [h1, zero_add] at h2
    rw [turned, this, add_zero])).2 (rD ▸ hD)
  rw [e, map_neg, neg_eq_zero, map_add, map_natCast] at stop
  rcases hx with c | c
  · exact c start
  · exact c stop

/-- **`P(g)`**: along a chain of steps from `d` to `g`, every difference with an endpoint off `g`
vanishes. -/
theorem zero_off_g (B : ZMod d → K) (hHd : H < d)
    (hF0 : ∀ z, F 0 z = B (ZMod.castHom hdg (ZMod d) z))
    (hodd : ∀ i, B (-H - i) = -B i) (hblank : ∀ k ≤ H, B (-(k : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B (j + s) = B j) → s = 0)
    (hF : ∀ s < g, ∀ z : ZMod g, F s ((s : ZMod g) - H - z) = -F s z)
    (E : Transfers hdg hgM H F D) (E' : Transfers hdg hgM H F (refl D))
    (idem : H = 0 → ∀ T, 1 ≤ T → T ≤ g →
      (∀ T', T < T' → T' ≤ g → ∀ y : ZMod M,
        (ZMod.castHom hdg (ZMod d) (pg hgM y) ≠ 0 ∨
          ZMod.castHom hdg (ZMod d) (pg hgM y) + T' ≠ 0) → D T' y = 0) →
      ∀ x : ZMod M, ZMod.castHom hdg (ZMod d) (pg hgM x) ≠ 0 →
        ZMod.castHom hdg (ZMod d) (pg hgM x) + T ≠ 0 →
        (B (ZMod.castHom hdg (ZMod d) (pg hgM x))
          + B (ZMod.castHom hdg (ZMod d) (pg hgM x) + T)) * D T x = 0)
    (n : ℕ) (δ : ℕ → ℕ) (δ0 : δ 0 = d) (δn : δ n = g) (hδ : ∀ i ≤ n, δ i ∣ g)
    (step : ∀ i < n, δ i ∣ δ (i + 1))
    (per : ∀ i (hi : i < n), ∀ s < δ i, ∀ z w : ZMod g,
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0 →
      (s ≠ H ∨ ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0) → F s (z + w) = F s z)
    (grow : ∀ i (hi : i < n), ∀ w : ZMod g, ZMod.castHom (hδ i hi.le) (ZMod (δ i)) w = 0 →
      (∀ s, 0 < s → s < δ i → ∀ z : ZMod g,
        (ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0 ∨ s ≠ H) → F s (z + w) = F s z) →
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0) :
    ZeroOff hgM (dvd_refl g) D := by
  have Pd := zero_off_d hdg hgM B hHd hF0 hodd hblank hper E E' idem
  have chain : ∀ i (hi : i ≤ n), d ∣ δ i ∧ ZeroOff hgM (hδ i hi) D := by
    intro i
    induction i with
    | zero =>
      intro hi
      have key : ∀ (m : ℕ) (hm : m ∣ g), m = d → ZeroOff hgM hm D := by
        rintro m hm rfl
        exact Pd
      exact ⟨δ0 ▸ dvd_refl d, key _ _ δ0⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨h1.trans (step i hi), growth hdg hgM h1 (hδ i (by omega)) (step i hi)
        (hδ (i + 1) hi) hHd hF (per i hi) (grow i hi) E E' Pd h2⟩
  have key : ∀ (m : ℕ) (hm : m ∣ g), m = g → ZeroOff hgM hm D →
      ZeroOff hgM (dvd_refl g) D := by
    rintro m hm rfl h
    exact h
  exact key _ _ δn (chain n le_rfl).2

omit [NeZero d] [CharZero K] in
/-- **`eq:transfer-difference` from `eq:shifted-upper`**: for `H > 0` the identity of
`Columns.OrderedAt` on the grid `g` gives the first field of `Transfers`, when the differences of
reach larger than `g` are taken to be zero. -/
theorem difference_of_orderedAt {U : ℕ} (hH : 0 < H) (hU : g ≤ U)
    (O : Columns.OrderedAt (dvd_refl g) hgM F H U D) (big : ∀ T, g < T → ∀ x, D T x = 0)
    (T : ℕ) (x : ZMod M) (s : ℤ) (hT1 : 1 ≤ T) (s1 : 1 ≤ s + H) (s2 : s + H ≤ g)
    (hx : pg hgM x ≠ 0) (hxs : pg hgM x + s ≠ 0) :
    sum1 hgM F D T x s + sum2 hgM H F D T x s = 0 := by
  have res_g : ∀ y : ZMod M, Columns.res (dvd_refl g) hgM y = pg hgM y := fun y => by
    unfold Columns.res pg
    rw [ZMod.castHom_self, RingHom.id_apply]
  have sh : Columns.shift H ((s : ℤ) : ZMod g) = s := by
    unfold Columns.shift
    have e : ((s : ZMod g) + ((H - 1 : ℕ) : ZMod g)) = (((s + H - 1).toNat : ℕ) : ZMod g) := by
      rw [← Int.cast_natCast (R := ZMod g) (H - 1),
        ← Int.cast_natCast (R := ZMod g) (s + H - 1).toNat,
        ← Int.cast_add]
      congr 1
      omega
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega
  have h := O T x s (by rwa [res_g]) (by
    rw [res_g, ZMod.castHom_self, RingHom.id_apply]
    exact hxs) (fun c => by omega)
  have short : ∀ f : ℕ → K, (∀ u, g - T < u → f u = 0) →
      ∑ u ∈ range U, f u = ∑ u ∈ range (g - T + 1), f u := by
    intro f hf
    rcases Nat.lt_or_ge U (g - T + 1) with c | c
    · omega
    refine (sum_subset (range_mono c) fun u _ hu => hf u ?_).symm
    rw [mem_range] at hu
    omega
  rw [short _ fun u hu => by
    rw [big (T + u) (by omega), big (T + u) (by omega), mul_zero, mul_zero, add_zero],
    sum_add_distrib] at h
  unfold sum1 sum2
  rw [sh] at h
  exact h

/-- The hypotheses of `zero_off_d` are consistent: a profile of least period `3` and no
differences. -/
example : ∃ B : ZMod 3 → ℚ, (∀ i, B (-((0 : ℕ) : ZMod 3) - i) = -B i) ∧
    (∀ k : ℕ, k ≤ 0 → B (-(k : ZMod 3)) = 0) ∧ (∀ s, (∀ j, B (j + s) = B j) → s = 0) ∧
    Transfers (dvd_refl 3) (dvd_refl 3) 0 (fun u z => if u = 0 then B z else 0)
      (0 : ℕ → ZMod 3 → ℚ) := by
  refine ⟨fun z => if z = 1 then 1 else if z = 2 then -1 else 0, by decide +kernel,
    fun k hk => ?_, by decide +kernel, ?_⟩
  · obtain rfl : k = 0 := by omega
    rw [Nat.cast_zero, neg_zero]
    decide +kernel
  constructor <;> intros <;> simp [sum1, sum2]

end SkewExistenceAyb.FullDiagonal
