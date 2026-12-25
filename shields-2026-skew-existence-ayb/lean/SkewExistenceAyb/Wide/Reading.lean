/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.CutWindow

/-!
# The reading argument with the second-row translations at a grid closing

`shields-2026-skew-existence-ayb.tex`, `subsec:full-read`, as `FullDiagonal/CutWindow.lean`, with
`eq:transfer-contact` in the form the paper states it: at a closing position on the grid, once the
second-row entries agree with those of the reference, the first family vanishes.

* `Window`: the two transfer equations.
* `wzero_off_d`, `wgrowth`, `wzero_off_g`: `P(d)`, `P(δ) → P(δ')`, `P(g)`.
-/

namespace SkewExistenceAyb.Wide

open Function Finset
open SkewExistenceAyb.FullDiagonal.Cut hiding Inner

/-- A strict reading window. The extended window admits a strict crossing of the first
or last interior grid, without putting a positive-shift derivative outside the word. -/
def Placement (extended : Bool) (g N T : ℕ) (y : ℤ) : Prop :=
  if extended then 0 < y ∧ y + g < N ∧ (g : ℤ) < y + T ∧ y + T < N
  else FullDiagonal.Cut.Inner g N T y

private theorem Placement.bounds {extended : Bool} {g N T : ℕ} {y : ℤ}
    (h : Placement extended g N T y) :
    0 ≤ y ∧ y + g ≤ N ∧ (g : ℤ) ≤ y + T ∧ y + T ≤ N := by
  cases extended <;> simp only [Placement, Bool.false_eq_true, ite_false, ite_true,
    FullDiagonal.Cut.Inner] at h <;> omega

private theorem Placement.turn {extended : Bool} {g N T : ℕ} {y : ℤ}
    (h : Placement extended g N T y) : Placement extended g N T (N - y - T) := by
  cases extended <;> simp only [Placement, Bool.false_eq_true, ite_false, ite_true,
    FullDiagonal.Cut.Inner] at h ⊢ <;> omega

private theorem Placement.shorten {extended : Bool} {g N T s δ : ℕ} {y : ℤ}
    (h : Placement extended g N T y) (st : s ≤ T) (sd : s < δ)
    (dy : (δ : ℤ) ∣ y) (dNg : (δ : ℤ) ∣ (N : ℤ) - g) :
    Placement extended g N (T - s) (y + s) := by
  cases extended
  · simp only [Placement, Bool.false_eq_true, ite_false, FullDiagonal.Cut.Inner] at h ⊢
    omega
  · simp only [Placement, ite_true] at h ⊢
    have gap := Int.le_of_dvd (show 0 < (N : ℤ) - g - y by omega) (Int.dvd_sub dNg dy)
    omega

variable {K : Type*} [Field K] [CharZero K] {d g H N : ℕ} [NeZero d] [NeZero g]
  {ext : Bool}

local notation "CInner" => Placement ext

/-- **The two transfer equations** at placements away from the ends. -/
structure Window (hdg : d ∣ g) (H N : ℕ) (F : ℕ → ZMod g → K) (c : ℕ → ℤ → K)
    (extended : Bool := false) : Prop where
  /-- `eq:transfer-difference`: a closing position off `g`. -/
  difference : ∀ (T : ℕ) (y y' s : ℤ), 1 ≤ T → T ≤ g → 1 ≤ s + H → s + H < g →
    Placement extended g N T y → Placement extended g N T y' →
    (y : ZMod g) = (y' : ZMod g) → (y : ZMod g) ≠ 0 →
    (y : ZMod g) + s ≠ 0 → (y : ZMod g) + T ≠ 0 →
    wsum1 F c T y y' s + wsum2 H F c T y y' s = 0
  /-- `eq:transfer-contact`: a closing position on `g`, once the second-row entries agree with
  those of the interval starting at `s - T`. -/
  contact : ∀ (T : ℕ) (y y' s : ℤ), 1 ≤ T → T ≤ g → 1 ≤ s + H → s + H < g →
    Placement extended g N T y → Placement extended g N T y' →
    (y : ZMod g) = (y' : ZMod g) → (y : ZMod g) ≠ 0 →
    (y : ZMod g) + s ≠ 0 → (y : ZMod g) + T = 0 →
    c (T + H) (s - T) = c (T + H) (y' + s) → c (T + H) (y + s) = c (T + H) (y' + s) →
    (∀ u ≤ g - T, 0 < s + u → F u ((u : ZMod g) - H) + F u (s + u) ≠ 0 →
      c (T + u) (y + s) = c (T + u) (s - T) ∧ c (T + u) (y' + s) = c (T + u) (s - T)) →
    wsum1 F c T y y' s = 0

private theorem eq_zero_of_eq_neg {x : K} (h : x = -x) : x = 0 := by
  have : (2 : K) * x = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- The level lemma with the shift `-H` omitted: the hypothesis on
the shifts is asked only for `h ≠ -H`, as the equation is available for `1 ≤ h + H < g`; the two
omitted increments are equal and are restored by summation. -/
private theorem levelW {d H : ℕ} [NeZero d] (B : ZMod d → K)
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

variable (hdg : d ∣ g) {F : ℕ → ZMod g → K} {c : ℕ → ℤ → K}

/-- **Two private endpoints**, through the level lemma. -/
theorem wtwo_private (B : ZMod d → K) (hHd : H < d)
    (hF0 : ∀ z, F 0 z = B (ZMod.castHom hdg (ZMod d) z))
    (hodd : ∀ i, B (-H - i) = -B i) (hblank : ∀ k ≤ H, B (-(k : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B (j + s) = B j) → s = 0) (E : Window hdg H N F c ext)
    (hmove : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y →
      ∃ z, CInner g N T z ∧ (z : ZMod g) = (y : ZMod g) ∧ c T z = c T y)
    {T : ℕ} (hT1 : 1 ≤ T) (hTg : T ≤ g)
    (ih : ∀ T', T < T' → T' ≤ g → Same hdg N c T')
    (idem : H = 0 → ∀ y y' : ℤ, CInner g N T y → CInner g N T y' → (y : ZMod g) = (y' : ZMod g) →
      ZMod.castHom hdg (ZMod d) (y : ZMod g) ≠ 0 →
      ZMod.castHom hdg (ZMod d) (y : ZMod g) + T ≠ 0 →
      (B (ZMod.castHom hdg (ZMod d) (y : ZMod g))
        + B (ZMod.castHom hdg (ZMod d) (y : ZMod g) + T)) * (c T y - c T y') = 0)
    (y y' : ℤ) (hy : Valid N T y) (hy' : Valid N T y') (e : (y : ZMod g) = (y' : ZMod g))
    (hx : ZMod.castHom hdg (ZMod d) (y : ZMod g) ≠ 0)
    (hxT : ZMod.castHom hdg (ZMod d) (y : ZMod g) + T ≠ 0) : c T y = c T y' := by
  set ρ : ℤ → ZMod d := fun z => ZMod.castHom hdg (ZMod d) (z : ZMod g) with hρ
  have hdg' : d ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne g)) hdg
  have B0 : B 0 = 0 := by simpa using hblank 0 (Nat.zero_le _)
  have off : ∀ z, ρ z ≠ 0 → (z : ZMod g) ≠ 0 := fun z hz h => hz (by simp only [hρ, h, map_zero])
  -- a discrepancy can be taken away from the ends
  have inner : ∀ a b : ℤ, Valid N T a → Valid N T b → (a : ZMod g) = (b : ZMod g) →
      c T a ≠ c T b → ∃ a' b', CInner g N T a' ∧ CInner g N T b' ∧ (a' : ZMod g) = (b' : ZMod g) ∧
        (a' : ZMod g) = (a : ZMod g) ∧ c T a' ≠ c T b' := by
    intro a b ha hb h ne
    obtain ⟨a', ia, ea, va⟩ := hmove T a hT1 hTg ha
    obtain ⟨b', ib, eb, vb⟩ := hmove T b hT1 hTg hb
    exact ⟨a', b', ia, ib, by rw [ea, eb, h], ea, by rwa [va, vb]⟩
  have valid : ∀ z (w : ℤ), CInner g N T z → -(g : ℤ) ≤ w → w ≤ g → Valid N T (z + w) := by
    intro z w hz h1 h2
    have := Placement.bounds hz
    unfold Valid
    omega
  -- the equation for two private endpoints
  have eq : ∀ (a b s : ℤ), CInner g N T a → CInner g N T b → (a : ZMod g) = (b : ZMod g) →
      ρ a ≠ 0 → ρ a + T ≠ 0 → ρ a + s ≠ 0 → 1 ≤ s + H → s + H < g →
      (B (ρ a + s) - B s) * (c T a - c T b)
        + (B (ρ a + T - H) + B s) * (c T (a + s) - c T (b + s)) = 0 := by
    intro a b s ia ib hab ha haT has s1 s2
    have cs : ZMod.castHom hdg (ZMod d) ((s : ℤ) : ZMod g) = (s : ZMod d) := map_intCast _ _
    have h := E.difference T a b s hT1 hTg s1 s2 ia ib hab (off a ha)
      (fun q => has (by
        have := congrArg (ZMod.castHom hdg (ZMod d)) q
        rwa [map_add, cs, map_zero] at this))
      (fun q => haT (by
        have := congrArg (ZMod.castHom hdg (ZMod d)) q
        rwa [map_add, map_natCast, map_zero] at this))
    have va : ∀ u : ℕ, u ≤ g - T → Valid N (T + u) (a - u) := fun u hu => by
      have := Placement.bounds ia
      unfold Valid
      omega
    have vb : ∀ u : ℕ, u ≤ g - T → Valid N (T + u) (b - u) := fun u hu => by
      have := Placement.bounds ib
      unfold Valid
      omega
    have z1 : ∀ u, 0 < u → u < g - T + 1 → c (T + u) (a - u) - c (T + u) (b - u) = 0 := by
      intro u hu hu'
      refine sub_eq_zero.2 (ih (T + u) (by omega) (by omega) _ _ (va u (by omega))
        (vb u (by omega)) (by push_cast; rw [hab]) (Or.inr ?_))
      rw [Int.cast_sub, Int.cast_natCast, map_sub, map_natCast, Nat.cast_add]
      intro q
      exact haT (by
        change ZMod.castHom hdg (ZMod d) (a : ZMod g) + T = 0
        linear_combination q)
    have z2 : ∀ u, 0 < u → u < g - T + 1 → c (T + u) (a + s) - c (T + u) (b + s) = 0 := by
      intro u hu hu'
      have w : ∀ z, CInner g N T z → Valid N (T + u) (z + s) := fun z hz => by
        have := Placement.bounds hz
        unfold Valid
        omega
      refine sub_eq_zero.2 (ih (T + u) (by omega) (by omega) _ _ (w a ia) (w b ib)
        (by push_cast; rw [hab]) (Or.inl ?_))
      rwa [Int.cast_add, map_add, cs]
    unfold wsum1 wsum2 at h
    rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)) (fun u hu h0 => by
        rw [z1 u (Nat.pos_of_ne_zero h0) (mem_range.1 hu), mul_zero]),
      sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)) (fun u hu h0 => by
        rw [z2 u (Nat.pos_of_ne_zero h0) (mem_range.1 hu), mul_zero])] at h
    simp only [Nat.cast_zero, add_zero, sub_zero, hF0, map_add, map_sub, map_natCast, cs] at h
    exact h
  have rel : ∀ a b, CInner g N T a → CInner g N T b → (a : ZMod g) = (b : ZMod g) → ρ a ≠ 0 →
      ρ a + T ≠ 0 → c T a ≠ c T b → B (ρ a) + B (ρ a + T - H) = 0 := by
    intro a b ia ib hab ha haT ne
    refine (mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 ne)
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · have := idem h0 a b ia ib hab ha haT
      rwa [show ρ a + T - (H : ZMod d) = ρ a + T by rw [h0, Nat.cast_zero, sub_zero]]
    have h := eq a b 0 ia ib hab ha haT (by rwa [Int.cast_zero, add_zero]) (by omega) (by omega)
    rw [Int.cast_zero, add_zero (ρ a), add_zero a, add_zero b, B0, sub_zero, add_zero, ← add_mul]
      at h
    exact h
  by_contra hD
  refine levelW (H := H) B hodd hblank hper (T : ZMod d)
    (fun z => z ≠ 0 ∧ z + T ≠ 0 ∧ ∃ a b, Valid N T a ∧ Valid N T b ∧
      (a : ZMod g) = (b : ZMod g) ∧ ρ a = z ∧ c T a ≠ c T b)
    (fun z hz => ?_) (ρ y) ⟨hx, hxT, y, y', hy, hy', e, rfl, hD⟩
  obtain ⟨z0, zT, a0, b0, ha0, hb0, hab0, rfl, ne0⟩ := hz
  obtain ⟨a, b, ia, ib, hab, ha, ne⟩ := inner a0 b0 ha0 hb0 hab0 ne0
  have ρa : ρ a = ρ a0 := by simp only [hρ, ha]
  rw [← ρa] at z0 zT ⊢
  refine ⟨z0, zT, rel a b ia ib hab z0 zT ne, fun h hH hzh hne => ?_⟩
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (ZMod.castHom hdg (ZMod d)) h
  obtain ⟨s1, s2, s3⟩ := wlift_spec (H := H) r
  have sh : ((wlift H r : ℤ) : ZMod d) = h := by
    rw [← hr, ← map_intCast (ZMod.castHom hdg (ZMod d)), s3]
  have nH : r ≠ -(H : ZMod g) := fun q => hH (by rw [← hr, q, map_neg, map_natCast])
  have s2' := wlift_lt r nH
  have key := eq a b (wlift H r) ia ib hab z0 zT (by rwa [sh]) s1 s2'
  rw [sh] at key
  have h1 : (B (ρ a + h) - B h) * (c T a - c T b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 ne)
  have h2 : (B (ρ a + T - H) + B h) * (c T (a + wlift H r) - c T (b + wlift H r)) ≠ 0 := fun q => by
    rw [q, add_zero] at key
    exact h1 key
  refine ⟨left_ne_zero_of_mul h2, fun hT' => ⟨hzh, hT', a + wlift H r, b + wlift H r,
    valid a _ ia (by omega) (by omega), valid b _ ib (by omega) (by omega),
    by push_cast; rw [hab], ?_, sub_ne_zero.1 (right_ne_zero_of_mul h2)⟩⟩
  simp only [hρ, Int.cast_add, map_intCast]
  rw [sh]

/-- **A private start and a closing position on `d`**, at placements away from the ends. -/
theorem wmixed (B : ZMod d → K) (hF0 : ∀ z, F 0 z = B (ZMod.castHom hdg (ZMod d) z))
    (hodd : ∀ i, B (-H - i) = -B i) (hblank : ∀ k ≤ H, B (-(k : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B (j + s) = B j) → s = 0) (E : Window hdg H N F c ext)
    (big : ∀ (T : ℕ) (y : ℤ), g < T → c T y = 0) {T : ℕ} (hT1 : 1 ≤ T)
    (hTg : T ≤ g) (ih : ∀ T', T < T' → T' ≤ g → Same hdg N c T')
    (two : ∀ a b : ℤ, Valid N T a → Valid N T b → (a : ZMod g) = (b : ZMod g) →
      ZMod.castHom hdg (ZMod d) (a : ZMod g) ≠ 0 →
      ZMod.castHom hdg (ZMod d) (a : ZMod g) + T ≠ 0 → c T a = c T b)
    (hHg : H < g) (y y' : ℤ) (iy : CInner g N T y) (iy' : CInner g N T y')
    (e : (y : ZMod g) = (y' : ZMod g)) (hx : ZMod.castHom hdg (ZMod d) (y : ZMod g) ≠ 0)
    (hxT : ZMod.castHom hdg (ZMod d) (y : ZMod g) + T = 0) : c T y = c T y' := by
  set π := ZMod.castHom hdg (ZMod d) with hπ
  set χ := π (y : ZMod g) with hχ
  have B0 : B 0 = 0 := by simpa using hblank 0 (Nat.zero_le _)
  have BH : B (-(H : ZMod d)) = 0 := hblank H le_rfl
  have hχT : χ = -(T : ZMod d) := eq_neg_of_add_eq_zero_left hxT
  obtain ⟨h, hh1, hh2, hh3⟩ : ∃ h : ZMod d, h ≠ -(H : ZMod d) ∧ h ≠ T ∧ B (h - T) ≠ B h := by
    by_contra hcon
    set Δ : ZMod d → K := fun z => B (z - T) - B z with hΔ
    have off : ∀ z, z ≠ -(H : ZMod d) → z ≠ T → Δ z = 0 := fun z a b =>
      sub_eq_zero.2 (by_contra fun q => hcon ⟨z, a, b, q⟩)
    have total : ∑ z, Δ z = 0 := by
      simp only [hΔ, sum_sub_distrib, sub_eq_zero]
      exact Fintype.sum_equiv (Equiv.subRight (T : ZMod d)) (fun z => B (z - T)) B fun _ => rfl
    have vH : Δ (-(H : ZMod d)) = -B T := by
      simp only [hΔ]
      rw [BH, sub_zero, show -(H : ZMod d) - T = -H - (T : ZMod d) by ring, hodd]
    have vT : Δ T = -B T := by
      simp only [hΔ, sub_self, B0, zero_sub]
    have zT : Δ T = 0 := by
      by_cases q : -(H : ZMod d) = T
      · rw [Fintype.sum_eq_single (T : ZMod d) fun z hz => off z (q ▸ hz) hz] at total
        exact total
      rw [Fintype.sum_eq_add (-(H : ZMod d)) T q fun z hz => off z hz.1 hz.2, vH, vT,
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
  have valid : ∀ (u : ℕ), u ≤ g - T → ∀ z, CInner g N T z → Valid N (T + u) (z - u) := by
    intro u hu z hz
    have := Placement.bounds hz
    unfold Valid
    omega
  have first : ∀ r ∈ R, ∑ u ∈ range (g - T + 1),
      (F u ((y : ZMod g) + r) - F u (r + u)) * (c (T + u) (y - u) - c (T + u) (y' - u)) = 0 := by
    intro r hr
    have hr' : π r = h := (mem_filter.1 hr).2
    obtain ⟨s1, s2, s3⟩ := wlift_spec (H := H) r
    have s3' : wlift H r + H < g := wlift_lt r fun q =>
      hh1 (by rw [← hr', q, map_neg, map_natCast])
    set s := wlift H r with hs
    have sh : (s : ZMod d) = h := by
      rw [← hr', ← map_intCast π, s3]
    have start : (y : ZMod g) ≠ 0 := fun q => hx (by rw [hχ, q, map_zero])
    have second : (y : ZMod g) + s ≠ 0 := fun q => by
      have := congrArg π q
      rw [map_add, map_zero, map_intCast π s, sh, ← hχ, hχT, neg_add_eq_zero] at this
      exact hh2 this.symm
    have z : wsum2 H F c T y y' s = 0 := by
      refine sum_eq_zero fun u hu => ?_
      rw [mem_range] at hu
      have w : ∀ z, CInner g N T z → Valid N (T + u) (z + s) := fun z hz => by
        have := Placement.bounds hz
        unfold Valid
        omega
      have priv : π ((y + s : ℤ) : ZMod g) = h - T := by
        rw [Int.cast_add, map_add, map_intCast π s, sh, ← hχ, hχT]
        ring
      have priv0 : h - (T : ZMod d) ≠ 0 := sub_ne_zero.2 hh2
      have cl : ((y + s : ℤ) : ZMod g) = ((y' + s : ℤ) : ZMod g) := by
        push_cast
        rw [e]
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      swap
      · rw [sub_eq_zero.2 (ih (T + u) (by omega) (by omega) _ _ (w y iy) (w y' iy') cl
          (Or.inl (by rwa [priv]))), mul_zero]
      rw [Nat.cast_zero, add_zero, add_zero, add_zero, s3, hF0, hF0, map_sub, map_add,
        map_natCast, map_natCast, hr', ← hχ, show χ + (T : ZMod d) - H = -(H : ZMod d) by
          rw [hxT, zero_sub], BH, zero_add]
      by_cases h0' : h = 0
      · rw [h0', B0, zero_mul]
      rw [sub_eq_zero.2 (two _ _ (w y iy) (w y' iy') cl (by rwa [priv])
        (by rwa [priv, sub_add_cancel])), mul_zero]
    have priv' : π ((y + s : ℤ) : ZMod g) = h - T := by
      rw [Int.cast_add, map_add, map_intCast π s, sh, ← hχ, hχT]
      ring
    have full : wsum1 F c T y y' s + wsum2 H F c T y y' s = 0 := by
      by_cases hc : (y : ZMod g) + T = 0
      swap
      · exact E.difference T y y' s hT1 hTg s1 s3' iy iy' e start second hc
      have cl : (((s - T : ℤ)) : ZMod g) = (((y' + s : ℤ)) : ZMod g) := by
        rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, ← e]
        linear_combination -hc
      have cl2 : (((y + s : ℤ)) : ZMod g) = (((y' + s : ℤ)) : ZMod g) := by
        rw [Int.cast_add, Int.cast_add, e]
      have vals : Valid N (T + H) (s - T) ∧ Valid N (T + H) (y + s)
          ∧ Valid N (T + H) (y' + s) := by
        have := Placement.bounds iy
        have := Placement.bounds iy'
        unfold Valid
        omega
      have private1 : π (((s - T : ℤ)) : ZMod g) = h - T := by
        rw [cl, ← cl2, priv']
      have priv0 : h - (T : ZMod d) ≠ 0 := sub_ne_zero.2 hh2
      have both : c (T + H) (s - T) = c (T + H) (y' + s) ∧
          c (T + H) (y + s) = c (T + H) (y' + s) := by
        by_cases large : g < T + H
        · rw [big _ _ large, big _ _ large, big _ _ large]
          exact ⟨rfl, rfl⟩
        rcases Nat.eq_zero_or_pos H with H0 | H0
        · have hh0 : h ≠ 0 := fun q => hh1 (by rw [q, H0, Nat.cast_zero, neg_zero])
          have e0 : T + H = T := by omega
          rw [e0] at vals ⊢
          refine ⟨two _ _ vals.1 vals.2.2 cl (by rwa [private1]) (by rwa [private1,
            sub_add_cancel]),
            two _ _ vals.2.1 vals.2.2 cl2 (by rwa [priv']) (by rwa [priv', sub_add_cancel])⟩
        exact ⟨ih (T + H) (by omega) (by omega) _ _ vals.1 vals.2.2 cl
            (Or.inl (by rwa [private1])),
          ih (T + H) (by omega) (by omega) _ _ vals.2.1 vals.2.2 cl2 (Or.inl (by rwa [priv']))⟩
      have trans : ∀ u ≤ g - T, 0 < s + u → F u ((u : ZMod g) - H) + F u (s + u) ≠ 0 →
          c (T + u) (y + s) = c (T + u) (s - T) ∧
            c (T + u) (y' + s) = c (T + u) (s - T) := by
        intro u hu su coef
        have v1 : Valid N (T + u) (s - T) ∧ Valid N (T + u) (y + s)
            ∧ Valid N (T + u) (y' + s) := by
          have := Placement.bounds iy
          have := Placement.bounds iy'
          unfold Valid
          omega
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        swap
        · exact ⟨ih (T + u) (by omega) (by omega) _ _ v1.2.1 v1.1 (cl2.trans cl.symm)
              (Or.inl (by rwa [priv'])),
            ih (T + u) (by omega) (by omega) _ _ v1.2.2 v1.1 cl.symm
              (Or.inl (by rwa [← cl2, priv']))⟩
        have h0' : h ≠ 0 := fun q => coef (by
          have z1 : F 0 (((0 : ℕ) : ZMod g) - H) = 0 := by
            rw [hF0, map_sub, map_natCast, map_natCast, Nat.cast_zero, zero_sub, BH]
          have z2 : F 0 ((s : ZMod g) + ((0 : ℕ) : ZMod g)) = 0 := by
            rw [hF0, Nat.cast_zero, add_zero, map_intCast, sh, q, B0]
          rw [z1, z2, add_zero])
        rw [add_zero] at v1 ⊢
        exact ⟨two _ _ v1.2.1 v1.1 (cl2.trans cl.symm) (by rwa [priv'])
            (by rwa [priv', sub_add_cancel]),
          two _ _ v1.2.2 v1.1 cl.symm (by rwa [← cl2, priv'])
            (by rwa [← cl2, priv', sub_add_cancel])⟩
      rw [E.contact T y y' s hT1 hTg s1 s3' iy iy' e start second hc both.1 both.2 trans, z,
        add_zero]
    have goal : wsum1 F c T y y' s = 0 := by rwa [z, add_zero] at full
    unfold wsum1 at goal
    rwa [s3] at goal
  have total := sum_eq_zero first
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)) fun u hu h0 => ?_] at total
  swap
  · rw [mem_range] at hu
    by_cases hD : c (T + u) (y - u) - c (T + u) (y' - u) = 0
    · exact sum_eq_zero fun _ _ => by rw [hD, mul_zero]
    have onδ : π ((y - u : ℤ) : ZMod g) = 0 := by_contra fun q =>
      hD (sub_eq_zero.2 (ih (T + u) (by omega) (by omega) _ _ (valid u (by omega) y iy)
        (valid u (by omega) y' iy') (by push_cast; rw [e]) (Or.inl q)))
    have w : π ((y : ZMod g) - u) = 0 := by
      rwa [Int.cast_sub, Int.cast_natCast] at onδ
    rw [← sum_mul]
    refine mul_eq_zero_of_left ?_ _
    rw [sum_sub_distrib, sub_eq_zero]
    have := wsum_class (K := K) hdg h (fun r => F u (r + u)) (w := (y : ZMod g) - u) w
    refine Eq.trans (sum_congr rfl fun r _ => ?_) this
    congr 1
    ring
  have lead : ∀ r ∈ R, (F 0 ((y : ZMod g) + r) - F 0 (r + (0 : ℕ)))
      * (c (T + 0) (y - (0 : ℕ)) - c (T + 0) (y' - (0 : ℕ)))
      = (B (h - T) - B h) * (c T y - c T y') := by
    intro r hr
    rw [Nat.cast_zero, Nat.cast_zero, add_zero, sub_zero, sub_zero, add_zero, hF0, hF0, map_add,
      (mem_filter.1 hr).2, ← hχ, hχT, neg_add_eq_sub]
  rw [sum_congr rfl lead, sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with q | q
  · exact absurd q (Nat.cast_ne_zero.2 hRne.card_pos.ne')
  · exact sub_eq_zero.1 ((mul_eq_zero.1 q).resolve_left (sub_ne_zero.2 hh3))

/-- **`P(d)`** at actual positions. -/
theorem wzero_off_d (B : ZMod d → K) (hHd : H < d)
    (hF0 : ∀ z, F 0 z = B (ZMod.castHom hdg (ZMod d) z))
    (hodd : ∀ i, B (-H - i) = -B i) (hblank : ∀ k ≤ H, B (-(k : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B (j + s) = B j) → s = 0) (hN : (N : ZMod g) = 0)
    (E : Window hdg H N F c ext)
    (big : ∀ (T : ℕ) (y : ℤ), g < T → c T y = 0) (E' : Window hdg H N F (turn N c) ext)
    (hmove : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y →
      ∃ z, CInner g N T z ∧ (z : ZMod g) = (y : ZMod g) ∧ c T z = c T y)
    (idem : H = 0 → ∀ T, 1 ≤ T → T ≤ g → (∀ T', T < T' → T' ≤ g → Same hdg N c T') →
      ∀ y y' : ℤ, CInner g N T y → CInner g N T y' → (y : ZMod g) = (y' : ZMod g) →
        ZMod.castHom hdg (ZMod d) (y : ZMod g) ≠ 0 →
        ZMod.castHom hdg (ZMod d) (y : ZMod g) + T ≠ 0 →
        (B (ZMod.castHom hdg (ZMod d) (y : ZMod g))
          + B (ZMod.castHom hdg (ZMod d) (y : ZMod g) + T)) * (c T y - c T y') = 0) :
    ∀ T, 1 ≤ T → T ≤ g → Same hdg N c T := by
  have bigt : ∀ (T : ℕ) (y : ℤ), g < T → turn N c T y = 0 := fun T y h => big T _ h
  have hHg : H < g := lt_of_lt_of_le hHd (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne g)) hdg)
  intro T
  induction hn : g - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro hT1 hTg
    have ih : ∀ T', T < T' → T' ≤ g → Same hdg N c T' :=
      fun T' h1 h2 => IH (g - T') (by omega) T' rfl (by omega) h2
    have two := fun y y' => wtwo_private hdg B hHd hF0 hodd hblank hper E hmove hT1 hTg ih
      (fun h => idem h T hT1 hTg ih) y y'
    -- the turned word
    have hmove' : ∀ y, Valid N T y →
        ∃ z, CInner g N T z ∧ (z : ZMod g) = (y : ZMod g) ∧ turn N c T z = turn N c T y := by
      intro y hy
      obtain ⟨z, iz, ez, vz⟩ := hmove T _ hT1 hTg (valid_turn hy)
      refine ⟨N - z - T, ?_, ?_, ?_⟩
      · exact iz.turn
      · rw [cast_turn hN, ez, cast_turn hN]
        ring
      · unfold turn
        rwa [show (N : ℤ) - (N - z - T) - T = z by ring]
    have ih' : ∀ T', T < T' → T' ≤ g → Same hdg N (turn N c) T' :=
      fun T' h1 h2 => same_turn hdg hN (ih T' h1 h2)
    have two' : ∀ a b : ℤ, Valid N T a → Valid N T b → (a : ZMod g) = (b : ZMod g) →
        ZMod.castHom hdg (ZMod d) (a : ZMod g) ≠ 0 →
        ZMod.castHom hdg (ZMod d) (a : ZMod g) + T ≠ 0 → turn N c T a = turn N c T b := by
      intro a b ha hb h p q
      refine two _ _ (valid_turn ha) (valid_turn hb) (by rw [cast_turn hN, cast_turn hN, h]) ?_ ?_
      · rw [cast_turn hN, map_neg, map_add, map_natCast]
        exact neg_ne_zero.2 q
      · rw [cast_turn hN, map_neg, map_add, map_natCast]
        intro r
        exact p (by linear_combination -r)
    intro y y' hy hy' e hp
    by_cases h1 : ZMod.castHom hdg (ZMod d) (y : ZMod g) = 0
    swap
    · by_cases h2 : ZMod.castHom hdg (ZMod d) (y : ZMod g) + T = 0
      · obtain ⟨a, ia, ea, va⟩ := hmove T y hT1 hTg hy
        obtain ⟨b, ib, eb, vb⟩ := hmove T y' hT1 hTg hy'
        rw [← va, ← vb]
        exact wmixed hdg B hF0 hodd hblank hper E big hT1 hTg ih two hHg a b ia ib
          (by rw [ea, eb, e]) (by rwa [ea]) (by rwa [ea])
      · exact two y y' hy hy' e h1 h2
    have h2 : ZMod.castHom hdg (ZMod d) (y : ZMod g) + T ≠ 0 := hp.resolve_left fun q => q h1
    obtain ⟨a, ia, ea, va⟩ := hmove' _ (valid_turn hy)
    obtain ⟨b, ib, eb, vb⟩ := hmove' _ (valid_turn hy')
    have cl : ∀ z : ℤ, ZMod.castHom hdg (ZMod d) (((N : ℤ) - z - T : ℤ) : ZMod g)
        = -(ZMod.castHom hdg (ZMod d) (z : ZMod g) + T) := fun z => by
      rw [cast_turn hN, map_neg, map_add, map_natCast]
    have key := wmixed hdg B hF0 hodd hblank hper E' bigt hT1 hTg ih' two' hHg a b ia ib
      (by rw [ea, eb, cast_turn hN, cast_turn hN, e]) (by
        rw [ea, cl]
        exact neg_ne_zero.2 h2) (by
        rw [ea, cl, h1]
        ring)
    rw [va, vb] at key
    unfold turn at key
    rwa [show (N : ℤ) - (N - y - T) - T = y by ring,
      show (N : ℤ) - (N - y' - T) - T = y' by ring] at key

/-- **The step `δ → δ'` at the start**, at actual positions. -/
theorem wstart_on_next {δ δ' : ℕ} (hdδ : d ∣ δ) (hδg : δ ∣ g) (hδδ' : δ ∣ δ') (hδ'g : δ' ∣ g)
    (hHd : H < d) (hF : ∀ s < g, ∀ z : ZMod g, F s ((s : ZMod g) - H - z) = -F s z)
    (per : ∀ s < δ, ∀ z w : ZMod g, ZMod.castHom hδ'g (ZMod δ') w = 0 →
      (s ≠ H ∨ ZMod.castHom hδg (ZMod δ) z ≠ 0) → F s (z + w) = F s z)
    (grow : ∀ w : ZMod g, ZMod.castHom hδg (ZMod δ) w = 0 →
      (∀ s, 0 < s → s < δ → ∀ z : ZMod g, (ZMod.castHom hδg (ZMod δ) z ≠ 0 ∨ s ≠ H) →
        F s (z + w) = F s z) → ZMod.castHom hδ'g (ZMod δ') w = 0)
    (hN : (N : ZMod g) = 0) (E : Window hdg H N F c ext)
    (big : ∀ (T : ℕ) (y : ℤ), g < T → c T y = 0)
    (hmove : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y →
      ∃ z, CInner g N T z ∧ (z : ZMod g) = (y : ZMod g) ∧ c T z = c T y)
    (Pd : ∀ T, 1 ≤ T → T ≤ g → Same hdg N c T) (Pδ : ∀ T, 1 ≤ T → T ≤ g → Same hδg N c T)
    {T : ℕ} (hT1 : 1 ≤ T) (hTg : T ≤ g)
    (higher : ∀ T', T < T' → T' ≤ g → ∀ a b : ℤ, Valid N T' a → Valid N T' b →
      (a : ZMod g) = (b : ZMod g) → ZMod.castHom hδg (ZMod δ) (a : ZMod g) = 0 →
      ZMod.castHom hδg (ZMod δ) (a : ZMod g) + T' = 0 → c T' a ≠ c T' b →
      ZMod.castHom hδ'g (ZMod δ') (a : ZMod g) = 0)
    {y y' : ℤ} (hy : Valid N T y) (hy' : Valid N T y') (e : (y : ZMod g) = (y' : ZMod g))
    (hx : ZMod.castHom hδg (ZMod δ) (y : ZMod g) = 0)
    (hxT : ZMod.castHom hδg (ZMod δ) (y : ZMod g) + T = 0) (hD : c T y ≠ c T y') :
    ZMod.castHom hδ'g (ZMod δ') (y : ZMod g) = 0 := by
  obtain ⟨a, ia, ea, va⟩ := hmove T y hT1 hTg hy
  obtain ⟨b, ib, eb, vb⟩ := hmove T y' hT1 hTg hy'
  have hab : (a : ZMod g) = (b : ZMod g) := by rw [ea, eb, e]
  have ne : c T a ≠ c T b := by rwa [va, vb]
  rw [← ea] at hx hxT ⊢
  clear hD hy hy' e va vb ea eb
  set εδ := ZMod.castHom hδg (ZMod δ) with hεδ
  set ε := ZMod.castHom hδ'g (ZMod δ') with hε
  set w := (a : ZMod g) with hw
  have hg0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hδ0 : 0 < δ := Nat.pos_of_ne_zero fun q => by
    rw [q] at hδg
    exact hg0.ne' (Nat.eq_zero_of_zero_dvd hδg)
  have hHδ : H < δ := lt_of_lt_of_le hHd (Nat.le_of_dvd hδ0 hdδ)
  have comp : ∀ r : ZMod g, ZMod.castHom hδδ' (ZMod δ) (ε r) = εδ r := fun r => by
    have : (ZMod.castHom hδδ' (ZMod δ)).comp ε = εδ := RingHom.ext_zmod _ _
    rw [← this, RingHom.comp_apply]
  have δT : δ ≤ T := by
    have : (T : ZMod δ) = 0 := by rwa [hx, zero_add] at hxT
    exact Nat.le_of_dvd hT1 ((ZMod.natCast_eq_zero_iff _ _).1 this)
  refine grow w hx fun s hs0 hsδ => ?_
  have small : ∀ n : ℕ, n < δ → 0 < n → (n : ZMod δ) ≠ 0 := fun n h1 h2 q => by
    have := Nat.le_of_dvd h2 ((ZMod.natCast_eq_zero_iff _ _).1 q)
    omega
  have key : ∀ z : ZMod g, εδ z ≠ 0 → ε z ≠ (s : ZMod δ') - H → F s (z + w) = F s z := by
    intro z hz hz'
    set R := univ.filter (fun r : ZMod g => ε r = ε z - s) with hR
    have hRne : R.Nonempty := ⟨z - s, mem_filter.2 ⟨mem_univ _, by rw [map_sub, map_natCast]⟩⟩
    have rδ : ∀ r ∈ R, εδ r = εδ z - s := fun r hr => by
      rw [← comp r, (mem_filter.1 hr).2, map_sub, map_natCast, comp]
    have first : ∀ r ∈ R, ∑ u ∈ range (g - (T - s) + 1),
        (F u (w + s + r) - F u (r + u))
          * (c (T - s + u) (a + s - u) - c (T - s + u) (b + s - u)) = 0 := by
      intro r hr
      obtain ⟨s1, s2, s3⟩ := wlift_spec (H := H) r
      have s3' : wlift H r + H < g := wlift_lt r fun q => hz' (by
        have h3 := (mem_filter.1 hr).2
        rw [q, map_neg, map_natCast] at h3
        linear_combination -h3)
      set σ := wlift H r with hσ
      have start : (((a + s : ℤ)) : ZMod g) = w + s := by
        push_cast
        rfl
      have cl : (((a + s : ℤ)) : ZMod g) = (((b + s : ℤ)) : ZMod g) := by
        push_cast
        rw [← hab]
      have startδ : εδ (w + s) = s := by rw [map_add, hx, zero_add, map_natCast]
      have h1 : (((a + s : ℤ)) : ZMod g) ≠ 0 := fun q => by
        rw [start] at q
        rw [q, map_zero] at startδ
        exact small s hsδ hs0 startδ.symm
      have next : εδ (w + s + r) = εδ z := by
        rw [map_add, startδ, rδ r hr]
        ring
      have h2 : (((a + s : ℤ)) : ZMod g) + σ ≠ 0 := fun q => by
        rw [start, s3] at q
        rw [q, map_zero] at next
        exact hz next.symm
      have da : (δ : ℤ) ∣ a := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
        rw [← map_intCast (ZMod.castHom hδg (ZMod δ))]
        exact hx
      have db : (δ : ℤ) ∣ b := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
        rw [← map_intCast (ZMod.castHom hδg (ZMod δ)), ← hab]
        exact hx
      have dNg : (δ : ℤ) ∣ (N : ℤ) - g := Int.dvd_sub
        (Int.natCast_dvd_natCast.2 (hδg.trans ((ZMod.natCast_eq_zero_iff _ _).1 hN)))
        (Int.natCast_dvd_natCast.2 hδg)
      have ia' : CInner g N (T - s) (a + s) := ia.shorten (by omega) hsδ da dNg
      have ib' : CInner g N (T - s) (b + s) := ib.shorten (by omega) hsδ db dNg
      have z2 : wsum2 H F c (T - s) (a + s) (b + s) σ = 0 := by
        refine sum_eq_zero fun u hu => ?_
        rw [mem_range] at hu
        have v : ∀ z, CInner g N (T - s) z → Valid N (T - s + u) (z + σ) := fun z hz => by
          have := Placement.bounds hz
          unfold Valid
          omega
        rw [sub_eq_zero.2 (Pδ (T - s + u) (by omega) (by omega) _ _ (v _ ia') (v _ ib')
          (by rw [Int.cast_add, Int.cast_add (R := ZMod g) (b + s), cl]) (Or.inl ?_)),
          mul_zero]
        rw [Int.cast_add, start, s3, ← hεδ, next]
        exact hz
      have full : wsum1 F c (T - s) (a + s) (b + s) σ
          + wsum2 H F c (T - s) (a + s) (b + s) σ = 0 := by
        by_cases hc : (((a + s : ℤ)) : ZMod g) + (T - s : ℕ) = 0
        swap
        · exact E.difference (T - s) (a + s) (b + s) σ (by omega) (by omega) s1 s3' ia' ib' cl h1
            h2 hc
        have eT : ((T - s : ℕ) : ZMod g) = (T : ZMod g) - s := Nat.cast_sub (by omega)
        have cl1 : (((σ - (T - s : ℕ) : ℤ)) : ZMod g) = (((b + s + σ : ℤ)) : ZMod g) := by
          have q : (((b + s + σ : ℤ)) : ZMod g) = (b : ZMod g) + s + (σ : ZMod g) := by
            push_cast
            rfl
          rw [q, ← hab, Int.cast_sub, Int.cast_natCast]
          have r : (((a + s : ℤ)) : ZMod g) = (a : ZMod g) + s := start
          rw [r] at hc
          linear_combination -hc
        have cl2 : (((a + s + σ : ℤ)) : ZMod g) = (((b + s + σ : ℤ)) : ZMod g) := by
          rw [Int.cast_add, Int.cast_add (R := ZMod g) (b + s), cl]
        have private2 : εδ (((a + s + σ : ℤ)) : ZMod g) ≠ 0 := by
          rw [Int.cast_add, start, s3, next]
          exact hz
        have both : c (T - s + H) (σ - (T - s : ℕ)) = c (T - s + H) (b + s + σ) ∧
            c (T - s + H) (a + s + σ) = c (T - s + H) (b + s + σ) := by
          by_cases large : g < T - s + H
          · rw [big _ _ large, big _ _ large, big _ _ large]
            exact ⟨rfl, rfl⟩
          have vals : Valid N (T - s + H) (σ - (T - s : ℕ)) ∧ Valid N (T - s + H) (a + s + σ)
              ∧ Valid N (T - s + H) (b + s + σ) := by
            have := Placement.bounds ia'
            have := Placement.bounds ib'
            unfold Valid
            omega
          exact ⟨Pδ (T - s + H) (by omega) (by omega) _ _ vals.1 vals.2.2 cl1
              (Or.inl (by rwa [cl1, ← cl2])),
            Pδ (T - s + H) (by omega) (by omega) _ _ vals.2.1 vals.2.2 cl2 (Or.inl private2)⟩
        have trans : ∀ u ≤ g - (T - s), 0 < σ + u →
            F u ((u : ZMod g) - H) + F u (σ + u) ≠ 0 →
            c (T - s + u) (a + s + σ) = c (T - s + u) (σ - (T - s : ℕ)) ∧
              c (T - s + u) (b + s + σ) = c (T - s + u) (σ - (T - s : ℕ)) := by
          intro u hu su _
          have v1 : Valid N (T - s + u) (σ - (T - s : ℕ)) ∧ Valid N (T - s + u) (a + s + σ)
              ∧ Valid N (T - s + u) (b + s + σ) := by
            have := Placement.bounds ia'
            have := Placement.bounds ib'
            unfold Valid
            omega
          exact ⟨Pδ (T - s + u) (by omega) (by omega) _ _ v1.2.1 v1.1 (cl2.trans cl1.symm)
              (Or.inl private2),
            Pδ (T - s + u) (by omega) (by omega) _ _ v1.2.2 v1.1 cl1.symm
              (Or.inl (by rwa [← cl2]))⟩
        rw [E.contact (T - s) (a + s) (b + s) σ (by omega) (by omega) s1 s3' ia' ib' cl h1 h2 hc
          both.1 both.2 trans, z2, add_zero]
      have goal : wsum1 F c (T - s) (a + s) (b + s) σ = 0 := by rwa [z2, add_zero] at full
      unfold wsum1 at goal
      rwa [start, s3] at goal
    have total := sum_eq_zero first
    rw [sum_comm, sum_eq_single_of_mem s (mem_range.2 (by omega)) fun u hu hus => ?_] at total
    swap
    · rw [mem_range] at hu
      have va : Valid N (T - s + u) (a + s - u) := by
        have := Placement.bounds ia
        unfold Valid
        omega
      have vb : Valid N (T - s + u) (b + s - u) := by
        have := Placement.bounds ib
        unfold Valid
        omega
      have cl : (((a + s - u : ℤ)) : ZMod g) = (((b + s - u : ℤ)) : ZMod g) := by
        push_cast
        rw [← hab]
      by_cases hDu : c (T - s + u) (a + s - u) - c (T - s + u) (b + s - u) = 0
      · exact sum_eq_zero fun _ _ => by rw [hDu, mul_zero]
      have onδ : εδ (((a + s - u : ℤ)) : ZMod g) = 0 := by_contra fun q =>
        hDu (sub_eq_zero.2 (Pδ (T - s + u) (by omega) (by omega) _ _ va vb cl (Or.inl q)))
      have eu : εδ (((a + s - u : ℤ)) : ZMod g) = (s : ZMod δ) - u := by
        rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast, map_sub, map_add, ← hw,
          hx, zero_add, map_natCast, map_natCast]
      have su : (s : ZMod δ) = u := sub_eq_zero.1 (eu ▸ onδ)
      have hus' : s < u := by
        by_contra q
        have : ((s - u : ℕ) : ZMod δ) = 0 := by rw [Nat.cast_sub (by omega), su, sub_self]
        exact small (s - u) (by omega) (by omega) this
      have onT : εδ (((a + s - u : ℤ)) : ZMod g) + (T - s + u : ℕ) = 0 := by
        rw [onδ, zero_add, Nat.cast_add, Nat.cast_sub (show s ≤ T by omega), su, sub_add_cancel]
        rwa [hx, zero_add] at hxT
      have next := higher (T - s + u) (by omega) (by omega) _ _ va vb cl onδ onT
        (sub_ne_zero.1 hDu)
      have wk : ε (w + s - u) = 0 := by
        rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast, ← hw] at next
        exact next
      rw [← sum_mul]
      refine mul_eq_zero_of_left ?_ _
      rw [sum_sub_distrib, sub_eq_zero]
      refine Eq.trans (sum_congr rfl fun r _ => ?_)
        (wsum_class (K := K) hδ'g (ε z - s) (fun r => F u (r + u)) (w := w + s - u) wk)
      congr 1
      ring
    have lead : ∀ r ∈ R, (F s (w + s + r) - F s (r + s))
        * (c (T - s + s) (a + s - s) - c (T - s + s) (b + s - s))
          = (F s (z + w) - F s z) * (c T a - c T b) := by
      intro r hr
      have v : ε (r + s - z) = 0 := by
        rw [map_sub, map_add, map_natCast, (mem_filter.1 hr).2]
        ring
      have p1 := per s hsδ z _ v (Or.inr hz)
      have p2 := per s hsδ (z + w) _ v (Or.inr (by rwa [map_add, hx, add_zero]))
      rw [show z + (r + s - z) = r + s by ring] at p1
      rw [show z + w + (r + s - z) = w + s + r by ring] at p2
      rw [p1, p2, Nat.sub_add_cancel (by omega : s ≤ T), add_sub_cancel_right,
        add_sub_cancel_right]
    rw [sum_congr rfl lead, sum_const, nsmul_eq_mul] at total
    rcases mul_eq_zero.1 total with q | q
    · exact absurd q (Nat.cast_ne_zero.2 hRne.card_pos.ne')
    · exact sub_eq_zero.1 ((mul_eq_zero.1 q).resolve_right (sub_ne_zero.2 ne))
  have nonzero : ∀ z : ZMod g, εδ z ≠ 0 → F s (z + w) = F s z := by
    intro z hz
    by_cases hsH : s = H
    · refine key z hz fun q => hz ?_
      rw [← comp z, q, hsH, sub_self, map_zero]
    by_cases hz' : ε z ≠ (s : ZMod δ') - H
    · exact key z hz hz'
    rw [not_not] at hz'
    set C := univ.filter (fun r : ZMod g => εδ r = εδ z) with hC
    have total : ∑ r ∈ C, (F s (r + w) - F s r) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact wsum_class (K := K) hδg (εδ z) (F s) hx
    set C' := C.filter (fun r => ε r = (s : ZMod δ') - H) with hC'
    have zC : z ∈ C' := mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, hz'⟩
    rw [← sum_subset (filter_subset (fun r => ε r = (s : ZMod δ') - H) C) fun r hr hr' => by
      have h1 : εδ r = εδ z := (mem_filter.1 hr).2
      rw [key r (by rwa [h1]) fun q => hr' (mem_filter.2 ⟨hr, q⟩), sub_self]] at total
    have const : ∀ r ∈ C', F s (r + w) - F s r = F s (z + w) - F s z := by
      intro r hr
      have v : ε (r - z) = 0 := by rw [map_sub, (mem_filter.1 hr).2, hz', sub_self]
      have p1 := per s hsδ z _ v (Or.inl hsH)
      have p2 := per s hsδ (z + w) _ v (Or.inl hsH)
      rw [show z + (r - z) = r by ring] at p1
      rw [show z + w + (r - z) = r + w by ring] at p2
      rw [p1, p2]
    rw [sum_congr rfl const, sum_const, nsmul_eq_mul] at total
    rcases mul_eq_zero.1 total with q | q
    · exact absurd q (Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨z, zC⟩))
    · exact sub_eq_zero.1 q
  intro z hz
  by_cases hz0 : εδ z ≠ 0
  · exact nonzero z hz0
  rw [not_not] at hz0
  have hsH : s ≠ H := hz.resolve_left fun q => q hz0
  have sg : s < g := lt_of_lt_of_le hsδ (Nat.le_of_dvd hg0 hδg)
  have other : εδ ((s : ZMod g) - H - z - w) ≠ 0 := by
    rw [map_sub, map_sub, map_sub, map_natCast, map_natCast, hz0, hx, sub_zero, sub_zero]
    intro q
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (sub_eq_zero.1 q)
    rw [Nat.mod_eq_of_lt hsδ, Nat.mod_eq_of_lt hHδ] at h1
    exact hsH h1
  have h := nonzero _ other
  rw [show (s : ZMod g) - H - z - w + w = s - H - z by ring,
    show (s : ZMod g) - H - z - w = s - H - (z + w) by ring, hF s sg, hF s sg, neg_inj] at h
  exact h.symm

/-- **The growth step `P(δ) → P(δ')`** at actual positions. -/
theorem wgrowth {δ δ' : ℕ} (hdδ : d ∣ δ) (hδg : δ ∣ g) (hδδ' : δ ∣ δ') (hδ'g : δ' ∣ g)
    (hHd : H < d) (hF : ∀ s < g, ∀ z : ZMod g, F s ((s : ZMod g) - H - z) = -F s z)
    (per : ∀ s < δ, ∀ z w : ZMod g, ZMod.castHom hδ'g (ZMod δ') w = 0 →
      (s ≠ H ∨ ZMod.castHom hδg (ZMod δ) z ≠ 0) → F s (z + w) = F s z)
    (grow : ∀ w : ZMod g, ZMod.castHom hδg (ZMod δ) w = 0 →
      (∀ s, 0 < s → s < δ → ∀ z : ZMod g, (ZMod.castHom hδg (ZMod δ) z ≠ 0 ∨ s ≠ H) →
        F s (z + w) = F s z) → ZMod.castHom hδ'g (ZMod δ') w = 0)
    (hN : (N : ZMod g) = 0) (E : Window hdg H N F c ext)
    (big : ∀ (T : ℕ) (y : ℤ), g < T → c T y = 0) (E' : Window hdg H N F (turn N c) ext)
    (hmove : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y →
      ∃ z, CInner g N T z ∧ (z : ZMod g) = (y : ZMod g) ∧ c T z = c T y)
    (Pd : ∀ T, 1 ≤ T → T ≤ g → Same hdg N c T) (Pδ : ∀ T, 1 ≤ T → T ≤ g → Same hδg N c T) :
    ∀ T, 1 ≤ T → T ≤ g → Same hδ'g N c T := by
  have bigt : ∀ (T : ℕ) (y : ℤ), g < T → turn N c T y = 0 := fun T y h => big T _ h
  have hmove' : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y →
      ∃ z, CInner g N T z ∧ (z : ZMod g) = (y : ZMod g) ∧ turn N c T z = turn N c T y := by
    intro T y hT1 hTg hy
    obtain ⟨z, iz, ez, vz⟩ := hmove T _ hT1 hTg (valid_turn hy)
    refine ⟨N - z - T, ?_, ?_, ?_⟩
    · exact iz.turn
    · rw [cast_turn hN, ez, cast_turn hN]
      ring
    · unfold turn
      rwa [show (N : ℤ) - (N - z - T) - T = z by ring]
  have main : ∀ T, 1 ≤ T → T ≤ g → ∀ y y' : ℤ, Valid N T y → Valid N T y' →
      (y : ZMod g) = (y' : ZMod g) → ZMod.castHom hδg (ZMod δ) (y : ZMod g) = 0 →
      ZMod.castHom hδg (ZMod δ) (y : ZMod g) + T = 0 →
      (c T y ≠ c T y' → ZMod.castHom hδ'g (ZMod δ') (y : ZMod g) = 0) ∧
        (turn N c T y ≠ turn N c T y' → ZMod.castHom hδ'g (ZMod δ') (y : ZMod g) = 0) := by
    intro T
    induction hn : g - T using Nat.strong_induction_on generalizing T with
    | _ n IH =>
      intro hT1 hTg y y' hy hy' e hx hxT
      refine ⟨fun hD => ?_, fun hD => ?_⟩
      · exact wstart_on_next hdg hdδ hδg hδδ' hδ'g hHd hF per grow hN E big hmove Pd Pδ hT1 hTg
          (fun T' h1 h2 a b va vb q r s t =>
            (IH (g - T') (by omega) T' rfl (by omega) h2 a b va vb q r s).1 t)
          hy hy' e hx hxT hD
      · exact wstart_on_next hdg hdδ hδg hδδ' hδ'g hHd hF per grow hN E' bigt hmove'
          (fun T h1 h2 => same_turn hdg hN (Pd T h1 h2))
          (fun T h1 h2 => same_turn hδg hN (Pδ T h1 h2)) hT1 hTg
          (fun T' h1 h2 a b va vb q r s t =>
            (IH (g - T') (by omega) T' rfl (by omega) h2 a b va vb q r s).2 t)
          hy hy' e hx hxT hD
  intro T hT1 hTg y y' hy hy' e hp
  by_cases h1 : ZMod.castHom hδg (ZMod δ) (y : ZMod g) ≠ 0
  · exact Pδ T hT1 hTg y y' hy hy' e (Or.inl h1)
  by_cases h2 : ZMod.castHom hδg (ZMod δ) (y : ZMod g) + T ≠ 0
  · exact Pδ T hT1 hTg y y' hy hy' e (Or.inr h2)
  rw [not_not] at h1 h2
  by_contra hD
  have start := (main T hT1 hTg y y' hy hy' e h1 h2).1 hD
  have cl : ∀ z : ℤ, ZMod.castHom hδg (ZMod δ) (((N : ℤ) - z - T : ℤ) : ZMod g)
      = -(ZMod.castHom hδg (ZMod δ) (z : ZMod g) + T) := fun z => by
    rw [cast_turn hN, map_neg, map_add, map_natCast]
  have back : ∀ z : ℤ, turn N c T ((N : ℤ) - z - T) = c T z := fun z => by
    unfold turn
    congr 1
    ring
  have stop := (main T hT1 hTg _ _ (valid_turn hy) (valid_turn hy')
    (by rw [cast_turn hN, cast_turn hN, e]) (by rw [cl, h2, neg_zero]) (by
      have : (T : ZMod δ) = 0 := by rwa [h1, zero_add] at h2
      rw [cl, h2, neg_zero, zero_add, this])).2 (by rwa [back, back])
  rw [cast_turn hN, map_neg, neg_eq_zero, map_add, map_natCast] at stop
  rcases hp with q | q
  · exact q start
  · exact q stop

/-- **`P(g)`** at actual positions. -/
theorem wzero_off_g (B : ZMod d → K) (hHd : H < d)
    (hF0 : ∀ z, F 0 z = B (ZMod.castHom hdg (ZMod d) z))
    (hodd : ∀ i, B (-H - i) = -B i) (hblank : ∀ k ≤ H, B (-(k : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B (j + s) = B j) → s = 0)
    (hF : ∀ s < g, ∀ z : ZMod g, F s ((s : ZMod g) - H - z) = -F s z) (hN : (N : ZMod g) = 0)
    (E : Window hdg H N F c ext)
    (big : ∀ (T : ℕ) (y : ℤ), g < T → c T y = 0) (E' : Window hdg H N F (turn N c) ext)
    (hmove : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y →
      ∃ z, CInner g N T z ∧ (z : ZMod g) = (y : ZMod g) ∧ c T z = c T y)
    (idem : H = 0 → ∀ T, 1 ≤ T → T ≤ g → (∀ T', T < T' → T' ≤ g → Same hdg N c T') →
      ∀ y y' : ℤ, CInner g N T y → CInner g N T y' → (y : ZMod g) = (y' : ZMod g) →
        ZMod.castHom hdg (ZMod d) (y : ZMod g) ≠ 0 →
        ZMod.castHom hdg (ZMod d) (y : ZMod g) + T ≠ 0 →
        (B (ZMod.castHom hdg (ZMod d) (y : ZMod g))
          + B (ZMod.castHom hdg (ZMod d) (y : ZMod g) + T)) * (c T y - c T y') = 0)
    (n : ℕ) (δ : ℕ → ℕ) (δ0 : δ 0 = d) (δn : δ n = g) (hδ : ∀ i ≤ n, δ i ∣ g)
    (step : ∀ i < n, δ i ∣ δ (i + 1))
    (per : ∀ i (hi : i < n), ∀ s < δ i, ∀ z w : ZMod g,
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0 →
      (s ≠ H ∨ ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0) → F s (z + w) = F s z)
    (grow : ∀ i (hi : i < n), ∀ w : ZMod g, ZMod.castHom (hδ i hi.le) (ZMod (δ i)) w = 0 →
      (∀ s, 0 < s → s < δ i → ∀ z : ZMod g,
        (ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0 ∨ s ≠ H) → F s (z + w) = F s z) →
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0) :
    ∀ T, 1 ≤ T → T ≤ g → Same (dvd_refl g) N c T := by
  have Pd := wzero_off_d hdg B hHd hF0 hodd hblank hper hN E big E' hmove idem
  have chain : ∀ i (hi : i ≤ n), d ∣ δ i ∧ ∀ T, 1 ≤ T → T ≤ g → Same (hδ i hi) N c T := by
    intro i
    induction i with
    | zero =>
      intro hi
      have key : ∀ (m : ℕ) (hm : m ∣ g), m = d → ∀ T, 1 ≤ T → T ≤ g → Same hm N c T := by
        rintro m hm rfl
        exact Pd
      exact ⟨δ0 ▸ dvd_refl d, key _ _ δ0⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨h1.trans (step i hi), wgrowth hdg h1 (hδ i (by omega)) (step i hi) (hδ (i + 1) hi)
        hHd hF (per i hi) (grow i hi) hN E big E' hmove Pd h2⟩
  have key : ∀ (m : ℕ) (hm : m ∣ g), m = g → (∀ T, 1 ≤ T → T ≤ g → Same hm N c T) →
      ∀ T, 1 ≤ T → T ≤ g → Same (dvd_refl g) N c T := by
    rintro m hm rfl h
    exact h
  exact key _ _ δn (chain n le_rfl).2

end SkewExistenceAyb.Wide
