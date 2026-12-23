/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/PrivatePeriodNat.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.PrivatePeriodGraph

/-!
# Private period: transport and edge differences

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`
(`prop:private-period`: `eq:transport`, `eq:edge-difference`, and the constancy of `v` along
the residue progressions).

The contrasts `a, b` and the function `v` are viewed as functions `ℕ → ℤ` through the
representatives `0, …, N` (`PPFacts`).  `PPFacts.transport` is `eq:transport`;
`PPFacts.edge` is `eq:edge-difference`, covering the three cases of the paper (the value
`B(r + t)` nonzero, zero with `r + t < p`, zero with `r + t > p`, the last two by reflection);
`PPFacts.prog_const` is the Cayley-graph argument that `v` is constant along every progression
`r + p ℤ` with `B(r) = 0` and `r` not a period of `B`.  Sorry-free.
-/

namespace SkewRibbonAYB

/-- The slice `L_f(t, i)` of `eq:linear-slice` for functions on natural indices. -/
def sliceN (N : ℕ) (w f : ℕ → ℤ) (t i : ℕ) : ℤ :=
  if t < i ∧ i < N then
    (w i - w t) * f (i - t) + (w (i - t) - w t) * f i + f t * (w i - w (i - t))
  else 0

/-- The data of `prop:private-period` read on the representatives `0, …, N`: `a, b` the two
contrasts, `w` the function `v`, and `p` the support gcd of `a`. -/
structure PPFacts (N p : ℕ) (a b w : ℕ → ℤ) : Prop where
  N_pos : 0 < N
  p_pos : 0 < p
  p_dvd : p ∣ N
  a_0 : a 0 = 0
  a_zero : ∀ x, ¬ p ∣ x → a x = 0
  b_per_field : ∀ x, ¬ p ∣ x → b (x + p) = b x
  a_refl : ∀ x, x ≤ N → a (N - x) = - a x
  b_refl : ∀ x, x ≤ N → b (N - x) = - b x
  w_refl : ∀ x, x ≤ N → w (N - x) = w x
  w_b : ∀ x, b x ≠ 0 → w x = 0
  w_pm : ∀ x, a x = 0 → b x = 0 → w x = 1 ∨ w x = -1
  lin : ∀ t i j k : ℕ, 1 ≤ t → t < N → 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → 1 ≤ k → k ≤ N →
    i + j + k = 2 * N + t →
    (sliceN N w a t i * (b j + b k) + sliceN N w b t i * (a j + a k))
      + (sliceN N w a t j * (b k + b i) + sliceN N w b t j * (a k + a i))
      + (sliceN N w a t k * (b i + b j) + sliceN N w b t k * (a i + a j)) = 0

section Arith

theorem not_dvd_add_dvd {p x e : ℕ} (hx : ¬ p ∣ x) (he : p ∣ e) : ¬ p ∣ x + e :=
  fun h => hx ((Nat.dvd_add_left he).mp h)

theorem dvd_N_sub_iff {N p x : ℕ} (hN : p ∣ N) (hx : x ≤ N) : p ∣ N - x ↔ p ∣ x :=
  ⟨fun h => by
    have := Nat.dvd_sub hN h
    rwa [Nat.sub_sub_self hx] at this, fun h => Nat.dvd_sub hN h⟩

end Arith

namespace PPFacts

variable {N p : ℕ} {a b w : ℕ → ℤ}

theorem b_per (F : PPFacts N p a b w) {x : ℕ} (hx : ¬ p ∣ x) : b (x + p) = b x :=
  F.b_per_field x hx

theorem b_per_dvd (F : PPFacts N p a b w) {x e : ℕ} (hx : ¬ p ∣ x) (he : p ∣ e) :
    b (x + e) = b x := by
  obtain ⟨q, rfl⟩ := he
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : x + p * (q + 1) = (x + p * q) + p := by ring
    rw [h1, F.b_per (not_dvd_add_dvd hx (dvd_mul_right p q)), ih]

theorem b_p_refl (F : PPFacts N p a b w) {x : ℕ} (hx0 : 0 < x) (hxp : x < p) :
    b (p - x) = - b x := by
  have hpN : p ≤ N := Nat.le_of_dvd F.N_pos F.p_dvd
  have hnd : ¬ p ∣ p - x := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h1 := F.b_per_dvd hnd (Nat.dvd_sub F.p_dvd (dvd_refl p))
  have h2 : p - x + (N - p) = N - x := by omega
  rw [h2] at h1
  rw [← h1]
  exact F.b_refl x (by omega)

/-- A shift `d` with `a d ≠ 0` lies on the grid `pℤ`. -/
theorem dvd_of_a_ne (F : PPFacts N p a b w) {d : ℕ} (hda : a d ≠ 0) : p ∣ d := by
  by_contra hd
  exact hda (F.a_zero d hd)

/-- `eq:transport`. -/
theorem transport (F : PPFacts N p a b w) {s t d : ℕ}
    (hda : a d ≠ 0) (ht0 : 0 < t) (htp : ¬ p ∣ t) (htb : b t ≠ 0) (hs0 : 0 < s)
    (hsp : ¬ p ∣ s) (hsb : b s = 0) (hstp : ¬ p ∣ s + t) (hlt : s + t + d < N) :
    b t * (w (s + t + d) - w (s + t)) = (b t - b (s + t)) * (w (s + d) - w s) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hda F.a_0)
  have hdp : p ∣ d := F.dvd_of_a_ne hda
  have hat : a t = 0 := F.a_zero t htp
  have has : a s = 0 := F.a_zero s hsp
  have hast : a (s + t) = 0 := F.a_zero _ hstp
  have hsd : ¬ p ∣ s + d := not_dvd_add_dvd hsp hdp
  have hstd : ¬ p ∣ s + t + d := not_dvd_add_dvd hstp hdp
  have htd : ¬ p ∣ t + d := not_dvd_add_dvd htp hdp
  have had : a (s + d) = 0 := F.a_zero _ hsd
  have hastd : a (s + t + d) = 0 := F.a_zero _ hstd
  have hatd : a (t + d) = 0 := F.a_zero _ htd
  have hbstd : b (s + t + d) = b (s + t) := F.b_per_dvd hstp hdp
  have hbsd : b (s + d) = 0 := by rw [F.b_per_dvd hsp hdp, hsb]
  have hbtd : b (t + d) = b t := F.b_per_dvd htp hdp
  have hwt : w t = 0 := F.w_b t htb
  have hwtd : w (t + d) = 0 := F.w_b _ (by rw [hbtd]; exact htb)
  have hbs_N : b (N - s) = 0 := by rw [F.b_refl s (by omega), hsb, neg_zero]
  have hbst_N : b (N - (s + t)) = - b (s + t) := F.b_refl _ (by omega)
  have has_N : a (N - s) = 0 := by rw [F.a_refl s (by omega), has, neg_zero]
  have hast_N : a (N - (s + t)) = 0 := by rw [F.a_refl _ (by omega), hast, neg_zero]
  have hatd_N : a (N - (t + d)) = 0 := by rw [F.a_refl _ (by omega), hatd, neg_zero]
  have hai : a (N - d) = - a d := F.a_refl d (by omega)
  have hai_ne : a (N - d) ≠ 0 := by rw [hai]; exact neg_ne_zero.mpr hda
  have hlin := F.lin t (N - d) (s + t + d) (N - s) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have e1 : sliceN N w a t (N - d) = 0 := by
    unfold sliceN
    rw [ite_eq_left ⟨by omega, by omega⟩]
    have h1 : N - d - t = N - (t + d) := by omega
    have hw : w (N - (t + d)) = w (t + d) := F.w_refl _ (by omega)
    rw [h1, hatd_N, hat, hw, hwtd, hwt]
    simp
  have e2 : sliceN N w a t (s + t + d) = 0 := by
    unfold sliceN
    rw [ite_eq_left ⟨by omega, by omega⟩]
    have h1 : s + t + d - t = s + d := by omega
    rw [h1, had, hastd, hat]
    simp
  have e3 : sliceN N w a t (N - s) = 0 := by
    unfold sliceN
    rw [ite_eq_left ⟨by omega, by omega⟩]
    have h1 : N - s - t = N - (s + t) := by omega
    rw [h1, hast_N, has_N, hat]
    simp
  rw [e1, e2, e3, has_N, hastd] at hlin
  have h2 : (sliceN N w b t (s + t + d) + sliceN N w b t (N - s)) * a (N - d) = 0 := by
    linear_combination hlin
  have hsum : sliceN N w b t (s + t + d) + sliceN N w b t (N - s) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h hai_ne
  have hSj : sliceN N w b t (s + t + d) =
      w (s + d) * b (s + t) + b t * (w (s + t + d) - w (s + d)) := by
    unfold sliceN
    rw [ite_eq_left ⟨by omega, by omega⟩]
    have h1 : s + t + d - t = s + d := by omega
    rw [h1, hbsd, hbstd, hwt]
    ring
  have hSk : sliceN N w b t (N - s) =
      - w s * b (s + t) + b t * (w s - w (s + t)) := by
    unfold sliceN
    rw [ite_eq_left ⟨by omega, by omega⟩]
    have h1 : N - s - t = N - (s + t) := by omega
    have hw1 : w (N - s) = w s := F.w_refl _ (by omega)
    have hw2 : w (N - (s + t)) = w (s + t) := F.w_refl _ (by omega)
    rw [h1, hbst_N, hbs_N, hw1, hw2, hwt]
    ring
  rw [hSj, hSk] at hsum
  linear_combination hsum

/-- The case of `eq:edge-difference` in which `b` vanishes at the translated position and the
two residues sum to less than `p`. -/
theorem pair_case (F : PPFacts N p a b w) {s t d : ℕ}
    (hda : a d ≠ 0) (ht0 : 0 < t) (htp : ¬ p ∣ t) (htb : b t ≠ 0) (hs0 : 0 < s)
    (hsp : ¬ p ∣ s) (hsb : b s = 0) (hstp : ¬ p ∣ s + t) (hst : b (s + t) = 0)
    (hlt : s + p + t + d < N) :
    w (s + p + d) - w (s + p) = w (s + d) - w s := by
  have hpp : p ∣ p := dvd_refl p
  have hsp' : ¬ p ∣ s + p := not_dvd_add_dvd hsp hpp
  have hbsp : b (s + p) = 0 := by rw [F.b_per hsp, hsb]
  have e1 : s + p + t = (s + t) + p := by ring
  have hstp' : ¬ p ∣ s + p + t := by rw [e1]; exact not_dvd_add_dvd hstp hpp
  have hbstp : b (s + p + t) = 0 := by rw [e1, F.b_per hstp, hst]
  have T1 := F.transport hda ht0 htp htb (by omega) hsp' hbsp hstp' (by omega)
  rw [hbstp, sub_zero] at T1
  have htp2 : ¬ p ∣ t + p := not_dvd_add_dvd htp hpp
  have hbtp : b (t + p) = b t := F.b_per htp
  have e2 : s + (t + p) = s + p + t := by ring
  have hstp2 : ¬ p ∣ s + (t + p) := by rw [e2]; exact hstp'
  have T2 := F.transport hda (by omega : 0 < t + p) htp2 (by rw [hbtp]; exact htb) hs0 hsp
    hsb hstp2 (by omega)
  rw [e2, hbstp, hbtp, sub_zero] at T2
  have h1 : w (s + p + t + d) - w (s + p + t) = w (s + p + d) - w (s + p) := by
    apply mul_left_cancel₀ htb
    exact T1
  have h2 : w (s + p + t + d) - w (s + p + t) = w (s + d) - w s := by
    apply mul_left_cancel₀ htb
    exact T2
  rw [← h1, h2]


/-- The case of `eq:edge-difference` in which `b(s + t)` is nonzero and differs from `b t`:
`eq:transport` then forces `v` to be unchanged by the shift `d` at `s`. -/
theorem zero_diff (F : PPFacts N p a b w) {s t d : ℕ}
    (hda : a d ≠ 0) (ht0 : 0 < t) (htp : ¬ p ∣ t) (htb : b t ≠ 0) (hs0 : 0 < s)
    (hsp : ¬ p ∣ s) (hsb : b s = 0) (hstp : ¬ p ∣ s + t) (hlt : s + t + d < N)
    (hst : b (s + t) ≠ 0) (hne : b t ≠ b (s + t)) : w (s + d) = w s := by
  have hdp : p ∣ d := F.dvd_of_a_ne hda
  have T := F.transport hda ht0 htp htb hs0 hsp hsb hstp hlt
  have h1 : w (s + t + d) = 0 := F.w_b _ (by rw [F.b_per_dvd hstp hdp]; exact hst)
  have h2 : w (s + t) = 0 := F.w_b _ hst
  rw [h1, h2] at T
  have h3 : (b t - b (s + t)) * (w (s + d) - w s) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · linarith

/-- `eq:edge-difference`: the shift `d = kp` of a switch changes `v` by the same amount at `s`
and at `s + p`, where `b(s) = 0` and a witness `t` separates the residue of `s` from a period
of `b`.  The hypothesis `hcase` is a derived fact rather than an input of the paper, built by
`prog_const` from the position of `s + t` relative to `p`: whenever `b(s + t) = 0`, either the
direct pair `(s, t)` fits below `N` (`s + p + t + d < N`), or `p < s + t`, which is exactly the
condition for the reflected pair `(N - d - p - s, p - t)` to fit below `N`. -/
theorem edge (F : PPFacts N p a b w) {s t d : ℕ}
    (hda : a d ≠ 0) (ht0 : 0 < t) (htp' : t < p) (htb : b t ≠ 0) (hs0 : 0 < s)
    (hsp : ¬ p ∣ s) (hsb : b s = 0) (hstp : ¬ p ∣ s + t) (hne : b (s + t) ≠ b t)
    (hlt : s + p + d < N) (hcase : b (s + t) = 0 → s + p + t + d < N ∨ p < s + t) :
    w (s + p + d) - w (s + p) = w (s + d) - w s := by
  have hdp : p ∣ d := F.dvd_of_a_ne hda
  have htp : ¬ p ∣ t := Nat.not_dvd_of_pos_of_lt ht0 htp'
  have hpp : p ∣ p := dvd_refl p
  have hpN : p ≤ N := Nat.le_of_dvd F.N_pos F.p_dvd
  -- the reflected pair
  have hbtt : b (p - t) = - b t := F.b_p_refl ht0 htp'
  have hbtt0 : b (p - t) ≠ 0 := by rw [hbtt]; exact neg_ne_zero.mpr htb
  have hs'0 : 0 < N - d - p - s := by omega
  have hsd : ¬ p ∣ s + (p + d) := not_dvd_add_dvd hsp (dvd_add hpp hdp)
  have hs'p : ¬ p ∣ N - d - p - s := by
    have e : N - d - p - s = N - (s + (p + d)) := by omega
    rw [e, dvd_N_sub_iff F.p_dvd (by omega)]
    exact hsd
  have hbs' : b (N - d - p - s) = 0 := by
    have e : N - d - p - s = N - (s + (p + d)) := by omega
    rw [e, F.b_refl _ (by omega), F.b_per_dvd hsp (dvd_add hpp hdp), hsb, neg_zero]
  have hnd : ¬ p ∣ s + t + d := not_dvd_add_dvd hstp hdp
  have e2 : N - d - p - s + (p - t) = N - (s + t + d) := by omega
  have hs't'p : ¬ p ∣ N - d - p - s + (p - t) := by
    rw [e2, dvd_N_sub_iff F.p_dvd (by omega)]
    exact hnd
  have hbs't' : b (N - d - p - s + (p - t)) = - b (s + t) := by
    rw [e2, F.b_refl _ (by omega), F.b_per_dvd hstp hdp]
  have hw1 : w (N - s) = w s := F.w_refl _ (by omega)
  have hw2 : w (N - d - s) = w (s + d) := by
    have := F.w_refl (s + d) (by omega)
    rw [← this]; congr 1; omega
  have hw3 : w (N - p - s) = w (s + p) := by
    have := F.w_refl (s + p) (by omega)
    rw [← this]; congr 1; omega
  have hw4 : w (N - (s + p + d)) = w (s + p + d) := F.w_refl _ (by omega)
  by_cases hz : b (s + t) = 0
  · rcases hcase hz with hc | hc
    · exact F.pair_case hda ht0 htp htb hs0 hsp hsb hstp hz hc
    · have hz' : b (N - d - p - s + (p - t)) = 0 := by rw [hbs't', hz, neg_zero]
      have := F.pair_case (s := N - d - p - s) (t := p - t) hda (by omega)
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hbtt0 hs'0 hs'p hbs' hs't'p hz'
        (by omega)
      have e3 : N - d - p - s + p + d = N - s := by omega
      have e4 : N - d - p - s + p = N - d - s := by omega
      have e5 : N - d - p - s + d = N - p - s := by omega
      have e6 : N - d - p - s = N - (s + p + d) := by omega
      rw [e3, e4, e5, hw1, hw2, hw3] at this
      rw [e6, hw4] at this
      linarith
  · have hd1 : w (s + d) = w s :=
      F.zero_diff hda ht0 htp htb hs0 hsp hsb hstp (by omega) hz (Ne.symm hne)
    have hz' : b (N - d - p - s + (p - t)) ≠ 0 := by
      rw [hbs't']; exact neg_ne_zero.mpr hz
    have hne' : b (p - t) ≠ b (N - d - p - s + (p - t)) := by
      rw [hbs't', hbtt]; intro h; exact hne (by linarith)
    have := F.zero_diff (s := N - d - p - s) (t := p - t) hda (by omega)
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hbtt0 hs'0 hs'p hbs' hs't'p
      (by omega) hz' hne'
    have e5 : N - d - p - s + d = N - p - s := by omega
    have e6 : N - d - p - s = N - (s + p + d) := by omega
    rw [e5, hw3] at this
    rw [e6, hw4] at this
    linarith

/-- Constancy of `v` along a progression `r + pℤ` on which `b` vanishes and which a witness `t`
separates from the periods of `b` (`eq:edge-difference` and the Cayley-graph argument).  The
generators are the switches `k` with `a(pk) ≠ 0`, taken in `ℤ/m`, `N = p m`. -/
theorem prog_const (F : PPFacts N p a b w) {m : ℕ} (hm : N = p * m) (hm3 : 3 ≤ m) {r t : ℕ}
    (hr0 : 0 < r) (hrp : r < p) (hbr : b r = 0) (ht0 : 0 < t) (htp : t < p) (htb : b t ≠ 0)
    (hrt : ¬ p ∣ r + t) (hne : b (r + t) ≠ b t)
    (hgen : AddSubgroup.closure {g : ZMod m | a (p * g.val) ≠ 0} = ⊤) :
    (w r = 1 ∨ w r = -1) ∧ ∀ j < m, w (r + p * j) = w r := by
  have hp0 := F.p_pos
  have : NeZero m := ⟨by omega⟩
  have hrnd : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt hr0 hrp
  have hnd : ∀ j, ¬ p ∣ r + p * j := fun j => not_dvd_add_dvd hrnd (dvd_mul_right p j)
  have hbj : ∀ j, b (r + p * j) = 0 := fun j => by
    rw [F.b_per_dvd hrnd (dvd_mul_right p j), hbr]
  have hbtj : ∀ j, b (r + p * j + t) = b (r + t) := fun j => by
    rw [show r + p * j + t = r + t + p * j by ring, F.b_per_dvd hrt (dvd_mul_right p j)]
  have hpm : ∀ j, j + 1 ≤ m - 1 → r + p * j + p < N := fun j hj => by
    rw [hm]
    have : p * (j + 2) ≤ p * m := Nat.mul_le_mul_left p (by omega)
    nlinarith
  have hwpm : ∀ j, w (r + p * j) = 1 ∨ w (r + p * j) = -1 := fun j =>
    F.w_pm _ (F.a_zero _ (hnd j)) (hbj j)
  -- the generating steps
  let E : Set (ZMod m) := {g | a (p * g.val) ≠ 0}
  have hE0 : (0 : ZMod m) ∉ E := fun h => h (by simpa using F.a_0)
  have hEsymm : ∀ g ∈ E, -g ∈ E := by
    intro g hg
    have hg0 : g ≠ 0 := fun h => hE0 (h ▸ hg)
    have hval : (-g).val = m - g.val := by
      have := ZMod.neg_val g
      rw [ite_eq_right hg0] at this
      exact this
    have hgm : g.val < m := ZMod.val_lt g
    change a (p * (-g).val) ≠ 0
    rw [hval]
    have e : p * (m - g.val) = N - p * g.val := by
      rw [Nat.mul_sub, hm]
    rw [e, F.a_refl _ (by rw [hm]; exact Nat.mul_le_mul_left p hgm.le)]
    exact neg_ne_zero.mpr hg
  have hu : ∀ j k : ℕ, 0 < k → (k : ZMod m) ∈ E → j + k ≤ m - 2 →
      (w (r + p * (j + k + 1)) - w (r + p * (j + k))) = w (r + p * (j + 1)) - w (r + p * j) := by
    intro j k hk0 hkE hjk
    have hkm : k < m := by omega
    have hval : (k : ZMod m).val = k := ZMod.val_natCast_of_lt hkm
    have hda : a (p * k) ≠ 0 := by
      have : a (p * (k : ZMod m).val) ≠ 0 := hkE
      rwa [hval] at this
    have hlt : r + p * j + p + p * k < N := by
      have := hpm (j + k) (by omega)
      rw [show r + p * (j + k) + p = r + p * j + p + p * k by ring] at this
      exact this
    have hrt' : ¬ p ∣ r + p * j + t := by
      rw [show r + p * j + t = r + t + p * j by ring]
      exact not_dvd_add_dvd hrt (dvd_mul_right p j)
    have hcase : b (r + p * j + t) = 0 → r + p * j + p + t + p * k < N ∨ p < r + p * j + t := by
      intro hz
      rw [hbtj] at hz
      have hrtp : r + t < p ∨ p < r + t := by
        rcases lt_trichotomy (r + t) p with h | h | h
        · exact Or.inl h
        · exact absurd (h ▸ dvd_refl p) hrt
        · exact Or.inr h
      rcases hrtp with h | h
      · left
        have : p * (j + k + 2) ≤ p * m := Nat.mul_le_mul_left p (by omega)
        rw [hm]
        nlinarith
      · right; omega
    have E1 := F.edge (s := r + p * j) (t := t) (d := p * k) hda ht0 htp htb (by omega) (hnd j)
      (hbj j) hrt' (by rw [hbtj]; exact hne) hlt hcase
    have e1 : r + p * (j + k + 1) = r + p * j + p + p * k := by ring
    have e2 : r + p * (j + k) = r + p * j + p * k := by ring
    have e3 : r + p * (j + 1) = r + p * j + p := by ring
    rw [e1, e2, e3]
    linarith
  have hconst := cayley_const (m := m) (by omega) E hEsymm hE0 hgen
    (fun j => w (r + p * (j + 1)) - w (r + p * j))
    (fun j k hk hkE hjk => by
      have := hu j k hk hkE hjk
      simpa [show j + k + 1 = j + k + 1 from rfl] using this)
  -- arithmetic progression
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = w (r + p) - w r := ⟨_, rfl⟩
  have hstep : ∀ j ≤ m - 2, w (r + p * (j + 1)) = w (r + p * j) + δ := by
    intro j hj
    have h : w (r + p * (j + 1)) - w (r + p * j) = w (r + p * (0 + 1)) - w (r + p * 0) :=
      hconst j hj
    simp only [zero_add, mul_one, mul_zero, add_zero] at h
    linarith
  have hlin : ∀ j ≤ m - 1, w (r + p * j) = w r + j * δ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [hstep j (by omega), ih (by omega)]
      push_cast; ring
  have h1 := hlin 1 (by omega)
  have h2 := hlin 2 (by omega)
  have w0 := hwpm 0
  have w1 := hwpm 1
  have w2 := hwpm 2
  simp only [mul_zero, add_zero] at w0
  have hδ0 : δ = 0 := by
    rcases w0 with h | h <;> rcases w1 with h' | h' <;> rcases w2 with h'' | h'' <;>
      simp only [Nat.cast_ofNat, Nat.cast_one] at h1 h2 <;> omega
  refine ⟨by simpa using hwpm 0, fun j hj => ?_⟩
  rw [hlin j (by omega), hδ0]; simp

end PPFacts

end SkewRibbonAYB
