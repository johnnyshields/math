/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Three statements on lists used when the first diagonal is full

Formalizes, from `shields-2026-skew-existence-ayb.tex`, `sec:top`: the witness of
`subsec:least-regular`, the walk of `eq:singular-walk`, and the comparison of two private
positions of `subsec:full-read`.

**Differs from the paper's route.**  The walk does not use the equal-degree case of
`lem:lowest`, and the two-private comparison does not use the turned comparison.
-/

namespace SkewExistenceAyb

variable {K : Type*} [Field K] [CharZero K]

private theorem two_eq_zero_of {x : K} (h : x = -x) : x = 0 := by
  have : (2 : K) * x = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- **The witness** (`subsec:least-regular`).  `G` odd about `H`, zero on `{0, …, H}`, of least
period `d`: for every `i ≠ 0` there is `j` with `H < j < d`, `G j ≠ 0`, `G j ≠ G (j - i)` and
`j - i ≠ H`. -/
theorem exists_witness {d H : ℕ} [NeZero d] (G : ZMod d → K)
    (hodd : ∀ i, G (H - i) = -G i) (hzero : ∀ h ≤ H, G h = 0)
    (hper : ∀ s, (∀ j, G (j + s) = G j) → s = 0) {i : ZMod d} (hi : i ≠ 0) :
    ∃ j : ZMod d, H < j.val ∧ G j ≠ 0 ∧ G j ≠ G (j - i) ∧ j - i ≠ H := by
  by_contra hc
  push Not at hc
  have G0 : G 0 = 0 := by simpa using hzero 0 (Nat.zero_le _)
  have GH : G H = 0 := hzero H le_rfl
  have val : ∀ j, G j ≠ 0 → H < j.val := by
    intro j hj
    by_contra c
    refine hj ?_
    have := hzero j.val (not_lt.mp c)
    rwa [ZMod.natCast_zmod_val] at this
  have step : ∀ j, G j ≠ 0 → j ≠ i + H → G j = G (j - i) := by
    intro j hj hne
    by_contra h
    exact hne (by linear_combination hc j (val j hj) hj h)
  -- the difference vanishes away from `0` and `i + H`
  have inv : ∀ j, j ≠ 0 → j ≠ i + H → G j = G (j - i) := by
    intro j h0 h1
    by_cases hj : G j ≠ 0
    · exact step j hj h1
    push Not at hj
    by_cases hji : G (j - i) = 0
    · rw [hj, hji]
    have r1 : G (H - j + i) = -G (j - i) := by
      rw [← hodd]; congr 1; ring
    have r2 := step (H - j + i) (by rw [r1]; exact neg_ne_zero.mpr hji)
      (fun c => h0 (by linear_combination -c))
    rw [show (H : ZMod d) - j + i - i = H - j by ring, hodd] at r2
    rw [hj]
    rw [r1, hj, neg_zero] at r2
    exact (neg_eq_zero.mp r2).symm
  -- `G (-i) = 0`
  have hneg : G (-i) = 0 := by
    have hex : ∃ n : ℕ, 1 ≤ n ∧ (-(n : ZMod d) * i = 0 ∨ -(n : ZMod d) * i = i + H) :=
      ⟨d, NeZero.one_le, Or.inl (by simp)⟩
    classical
    set n := Nat.find hex with hn
    obtain ⟨hn1, hend⟩ := Nat.find_spec hex
    have walk : ∀ k, 1 ≤ k → k ≤ n → G (-(k : ZMod d) * i) = G (-i) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; simp
      | succ k hk ih =>
        intro hkn
        have hnot := Nat.find_min hex (show k < Nat.find hex by omega)
        have h0 : -(k : ZMod d) * i ≠ 0 := fun c => hnot ⟨hk, Or.inl c⟩
        have h1 : -(k : ZMod d) * i ≠ i + H := fun c => hnot ⟨hk, Or.inr c⟩
        have e := inv _ h0 h1
        rw [show -(k : ZMod d) * i - i = -((k + 1 : ℕ) : ZMod d) * i by push_cast; ring] at e
        rw [← e]
        exact ih (by omega)
    have e := walk n hn1 le_rfl
    rcases hend with h0 | h1
    · rw [h0, G0] at e; exact e.symm
    · rw [h1] at e
      have o : G (i + H) = -G (-i) := by
        rw [← hodd]; congr 1; ring
      rw [o] at e
      exact two_eq_zero_of (by linear_combination -e)
  have everywhere : ∀ j, G j = G (j - i) := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, G0, zero_sub, hneg]
    by_cases h1 : j = i + H
    · have o : G (i + H) = -G (-i) := by
        rw [← hodd]; congr 1; ring
      rw [h1, o, hneg, neg_zero, add_sub_cancel_left, GH]
    exact inv j h0 h1
  refine hi (hper i fun j => ?_)
  have := everywhere (j + i)
  rwa [add_sub_cancel_right] at this

/-- **The walk** (`eq:singular-walk`).  `A`, `V` odd under `i ↦ M - i` and zero at the ends,
`A₁ ≠ 0`, satisfying the equal-degree equation; `W₀ = W₁ = 0` and `eq:singular-walk` for
`i, j > 0`, `i + j ≤ M - 1`.  Then `W = 0` on `{0, …, M - 1}`. -/
theorem singular_walk {M : ℕ} (hM : 3 ≤ M) (A V W : ℕ → K) (α : K)
    (hA : ∀ i ≤ M, A (M - i) = -A i) (hV : ∀ i ≤ M, V (M - i) = -V i)
    (hA0 : A 0 = 0) (hV0 : V 0 = 0) (hA1 : A 1 ≠ 0)
    (heq : ∀ i j k, i + j + k = M →
      A i * (V j + V k) + A j * (V k + V i) + A k * (V i + V j) = 0)
    (hW0 : W 0 = 0) (hW1 : W 1 = 0)
    (hw : ∀ i j, 0 < i → 0 < j → i + j ≤ M - 1 →
      (A i + A j) * (W i + W j - W (i + j))
        + (if i + j = M - 1 then α * (V i + V j) else 0) = 0) :
    ∀ i ≤ M - 1, W i = 0 := by
  have AM : A M = 0 := by
    have := hA 0 (Nat.zero_le _)
    rwa [Nat.sub_zero, hA0, neg_zero] at this
  have VM : V M = 0 := by
    have := hV 0 (Nat.zero_le _)
    rwa [Nat.sub_zero, hV0, neg_zero] at this
  -- the supports are disjoint
  have disj : ∀ i ≤ M, A i ≠ 0 → V i = 0 := by
    intro i hi ha
    have e := heq i (M - i) 0 (by omega)
    rw [hA0, hA i hi, hV i hi, hV0] at e
    have : (2 : K) * (A i * V i) = 0 := by linear_combination -e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)).resolve_left ha
  -- the first age with a different value
  have hex : ∃ h, 2 ≤ h ∧ A h ≠ A 1 := by
    exact ⟨M - 1, by omega, fun c => hA1 (two_eq_zero_of (c.symm.trans (hA 1 (by omega))))⟩
  classical
  set h := Nat.find hex with hh
  obtain ⟨h2, hAh⟩ := Nat.find_spec hex
  have hhM : h ≤ M - 1 := Nat.find_min' hex ⟨by omega, fun c => hA1 (two_eq_zero_of (by
    have e := hA 1 (by omega)
    rw [c] at e
    exact e))⟩
  have small : ∀ j, 1 ≤ j → j < h → A j = A 1 := by
    intro j h1 hj
    rcases h1.lt_or_eq with c | c
    · by_contra d
      exact Nat.find_min hex hj ⟨by omega, d⟩
    · rw [← c]
  have Vsmall : ∀ j, 1 ≤ j → j < h → V j = 0 := fun j h1 hj =>
    disj j (by omega) (by rw [small j h1 hj]; exact hA1)
  have Vh : V h = 0 := by
    have e := heq 1 (h - 1) (M - h) (by omega)
    rw [Vsmall 1 le_rfl (by omega), Vsmall (h - 1) (by omega) (by omega),
      small (h - 1) (by omega) (by omega), hV h (by omega)] at e
    have : (2 : K) * (A 1 * V h) = 0 := by linear_combination -e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)).resolve_left hA1
  -- `W` vanishes up to `h`
  have low : ∀ j, j ≤ h → W j = 0 := by
    intro j
    induction j with
    | zero => exact fun _ => hW0
    | succ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · exact hW1
      have e := hw 1 j one_pos j0 (by omega)
      have c : (if 1 + j = M - 1 then α * (V 1 + V j) else 0) = 0 := by
        rw [Vsmall 1 le_rfl (by omega), Vsmall j j0 (by omega), add_zero, mul_zero, ite_self]
      rw [c, add_zero, hW1, small j j0 (by omega), ih (by omega), add_zero, zero_sub] at e
      have two : A 1 + A 1 ≠ 0 := fun c => hA1 (two_eq_zero_of (by linear_combination c))
      rw [add_comm j 1]
      exact neg_eq_zero.mp ((mul_eq_zero.mp e).resolve_left two)
  -- the terminal interval is constant
  have top : ∀ b, b < h → 1 ≤ b → W (M - b) = W (M - h) := by
    intro b hb b1
    have e := hw (M - h) (h - b) (by omega) (by omega) (by omega)
    have c : (if M - h + (h - b) = M - 1 then α * (V (M - h) + V (h - b)) else 0) = 0 := by
      rw [hV h (by omega), Vh, neg_zero, Vsmall (h - b) (by omega) (by omega), add_zero,
        mul_zero, ite_self]
    have ne : A (M - h) + A (h - b) ≠ 0 := by
      rw [hA h (by omega), small (h - b) (by omega) (by omega)]
      exact fun c => hAh (by linear_combination -c)
    rw [c, add_zero, show M - h + (h - b) = M - b by omega, low (h - b) (by omega),
      add_zero] at e
    have := (mul_eq_zero.mp e).resolve_left ne
    exact (sub_eq_zero.mp this).symm
  have const : ∀ j, M - h ≤ j → j ≤ M - 1 → W j = W (M - h) := by
    intro j h1 h3
    rcases h1.lt_or_eq with c | c
    · have := top (M - j) (by omega) (by omega)
      rwa [show M - (M - j) = j by omega] at this
    · rw [← c]
  -- every earlier age steps forward with the same value
  have all : ∀ n j, M - 1 - j = n → 1 ≤ j → j ≤ M - 1 → W j = W (M - h) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro j hn j1 j2
    by_cases c : M - h ≤ j
    · exact const j c j2
    push Not at c
    by_cases hAj : A j = -A 1
    · have e := hw h j (by omega) j1 (by omega)
      have Vj : V j = 0 := disj j (by omega) (by rw [hAj]; exact neg_ne_zero.mpr hA1)
      have ex : (if h + j = M - 1 then α * (V h + V j) else 0) = 0 := by
        rw [Vh, Vj, add_zero, mul_zero, ite_self]
      have ne : A h + A j ≠ 0 := by
        rw [hAj]
        exact fun d => hAh (by linear_combination d)
      rw [ex, add_zero, low h le_rfl, zero_add] at e
      rw [sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ne), Nat.add_comm h j]
      exact ih (M - 1 - (j + h)) (by omega) (j + h) rfl (by omega) (by omega)
    · have e := hw 1 j one_pos j1 (by omega)
      have ex : (if 1 + j = M - 1 then α * (V 1 + V j) else 0) = 0 :=
        ite_eq_right (by omega)
      have ne : A 1 + A j ≠ 0 := fun d => hAj (by linear_combination d)
      rw [ex, add_zero, hW1, zero_add] at e
      rw [sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ne), Nat.add_comm 1 j]
      exact ih (M - 1 - (j + 1)) (by omega) (j + 1) rfl (by omega) (by omega)
  have zero : W (M - h) = 0 := by
    have := all (M - 1 - 1) 1 rfl le_rfl (by omega)
    rw [hW1] at this
    exact this.symm
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact hW0
  rw [all _ i rfl i0 hi, zero]

/-- **Two private positions** (`subsec:full-read`).  `B` odd about `-H`, zero on `{-H, …, 0}`, of
least period `d`.  A set of positions `x` with `x ≠ 0`, `x + T ≠ 0`, `B x + B (x + T - H) = 0`,
and such that every `h` with `x + h ≠ 0` and `B (x + h) ≠ B h` has
`B (x + T - H) + B h ≠ 0` and, when `x + h + T ≠ 0`, `x + h` again in the set, is empty. -/
theorem live_eq_empty {d H : ℕ} [NeZero d] (B : ZMod d → K)
    (hodd : ∀ i, B (-H - i) = -B i) (hzero : ∀ h ≤ H, B (-(h : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B (j + s) = B j) → s = 0) (T : ZMod d) (Live : ZMod d → Prop)
    (hlive : ∀ x, Live x → x ≠ 0 ∧ x + T ≠ 0 ∧ B x + B (x + T - H) = 0 ∧
      ∀ h, x + h ≠ 0 → B (x + h) ≠ B h →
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
      exact (h2 h c (by rw [hh]; exact d')).1 (by rw [e1, hh, neg_add_cancel])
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
      exact (h2 h' c' ne).1 (by rw [e1, r2, hh, neg_neg, neg_add_cancel])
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
      exact hc (two_eq_zero_of o)
    -- `-H` is live, then `x - H`
    have TH : -(H : ZMod d) + T ≠ 0 := by
      intro h0
      have : x + T - H = x := by linear_combination h0
      rw [this] at e1
      exact hc (two_eq_zero_of e1)
    have live1 : Live (-(H : ZMod d)) := by
      set h := -(H : ZMod d) - x with hh
      have e : x + h = -(H : ZMod d) := by rw [hh]; ring
      have ne : B (x + h) ≠ B h := by
        rw [e, BH, hh, hodd]
        exact fun d' => hc (neg_eq_zero.mp d'.symm)
      have := (h2 h (by rw [e]; exact neg_ne_zero.mpr hH0) ne).2 (by rw [e]; exact TH)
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
        exact fun d' => hc (two_eq_zero_of (by linear_combination -d'))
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
      have := ((hlive _ live1).2.2.2 x nz ne).2 hT
      rwa [e] at this
    set z := x - (H : ZMod d) with hz
    have hzc : B z ≠ 0 := by rw [val]; exact neg_ne_zero.mpr hc
    obtain ⟨zl, zl', -, -⟩ := level z live2 hzc
    rw [val] at zl zl'
    rw [neg_neg] at zl'
    -- the two translations force `x + z = -H`
    have ne_c : c ≠ -c := fun d' => hc (two_eq_zero_of d')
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
  -- every change under `x` lands at zero
  have lands : ∀ h, B (x + h) ≠ B h → B (x + h) = 0 := by
    intro h hne
    by_cases c : x + h = 0
    · rw [c, B0]
    have := h2 h c hne
    by_cases hT : x + h + T = 0
    · refine absurd ?_ this.1
      have : h = -(H : ZMod d) - (x + T - H) := by linear_combination hT
      rw [e1, this, hodd, e1, neg_zero, add_zero]
    exact zeroval _ (this.2 hT)
  have period : ∀ h, B (h + x) = B h := by
    intro h
    rw [add_comm]
    by_contra hne
    have z := lands h hne
    set h' := -(H : ZMod d) - x - h with hh'
    have r1 : B (x + h') = -B h := by
      rw [← hodd]; congr 1; rw [hh']; ring
    have r2 : B h' = -B (x + h) := by
      rw [← hodd]; congr 1; rw [hh']; ring
    have hb : B h ≠ 0 := fun c => hne (z.trans c.symm)
    have := lands h' (by rw [r1, r2, z, neg_zero]; exact neg_ne_zero.mpr hb)
    rw [r1] at this
    exact hb (neg_eq_zero.mp this)
  exact hx0 (hper x period)

end SkewExistenceAyb
