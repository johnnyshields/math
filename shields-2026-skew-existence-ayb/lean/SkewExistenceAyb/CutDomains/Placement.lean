/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Letters
import SkewExistenceAyb.Boxes.CutHigher

/-!
# The derivative of a placement does not depend on its domain

On the lower comparison of `lem:two-cuts` (`subsec:full-ordered`):

* `arm_congr`: the differentiated value of cost `v < b` depends only on the position modulo `b`.
* `deriv_reference`: at every position of a wide item (interior, closing end or opening end), the
  derivative in the item is the derivative in the word at any position of the same class.

**Differs from the paper's route.**  The values are moved to a representative near the opening by
their period; the closing end needs no turn.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b c i i' v x t : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- A position at which the value of cost `v` is read from the list of its class. -/
structure Valid (N b c v i : ℕ) : Prop where
  le : v ≤ i
  fit : i ≤ N
  diag : v = 0 → 0 < i ∧ i < N ∧ (c = 0 → ¬b ∣ i)
  joint : 0 < c → v = b - c → ¬b ∣ i

/-- **The differentiated value of cost `v < b` depends only on the position modulo `b`.** -/
theorem arm_congr {Bd : Board HField} (L : LowerFacts Bd b c B) (vb : v < b)
    (V : Valid Bd.l b c v i) (V' : Valid Bd.l b c v i') (e : (i : ZMod b) = i') :
    Bd.arm v i = Bd.arm v i' := by
  rcases Nat.eq_zero_or_pos v with v0 | v0
  · subst v0
    obtain ⟨p, q, r⟩ := V.diag rfl
    obtain ⟨p', q', r'⟩ := V'.diag rfl
    rw [L.diag i p q r, L.diag i' p' q' r', e]
  have key : ∀ j, Valid Bd.l b c v j → Bd.arm v j = Bd.arm v (v + (j - v) % b) := by
    intro j W
    have le := W.le
    have fit := W.fit
    have split := Nat.mod_add_div (j - v) b
    have ej : v + (j - v) % b + (j - v) / b * b = j := by
      rw [Nat.mul_comm] at split
      omega
    have ex : 0 < c → v = b - c → ¬b ∣ v + (j - v) % b := fun c0 vc d => by
      refine W.joint c0 vc ?_
      rw [← ej]
      exact Nat.dvd_add d (Nat.dvd_mul_left _ _)
    conv_lhs => rw [← ej]
    exact arm_period L v0 vb (by omega) ex _ (by omega)
  have same : (i - v) % b = (i' - v) % b := by
    refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
    rw [Nat.cast_sub V.le, Nat.cast_sub V'.le, e]
  rw [key i V, key i' V', same]

/-- The representative of a position near the opening. -/
theorem exists_rep (vb : v < b) (vx : v ≤ x) :
    ∃ r, v < r ∧ r ≤ v + b ∧ (r : ZMod b) = x ∧ (¬b ∣ x - v → r < v + b) := by
  have b0 : 0 < b := by omega
  have split := Nat.mod_add_div (x - v) b
  have cast : (((x - v) % b : ℕ) : ZMod b) = (x : ZMod b) - v := by
    rw [ZMod.natCast_mod, Nat.cast_sub vx]
  rcases Nat.eq_zero_or_pos ((x - v) % b) with z | z
  · refine ⟨v + b, by omega, le_rfl, ?_, fun n => absurd (Nat.dvd_of_mod_eq_zero z) n⟩
    rw [z, Nat.cast_zero] at cast
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    exact (sub_eq_zero.1 cast.symm).symm
  have lt := Nat.mod_lt (x - v) b0
  refine ⟨v + (x - v) % b, by omega, by omega, ?_, fun _ => by omega⟩
  rw [Nat.cast_add, cast, add_sub_cancel]

/-- **The derivative of a placement does not depend on the domain**: at a position `x` of a wide
item, on a value of cost `v = x - j < b` and weight index `t ≥ max v 1`, it is the derivative in the
word at any position `i` of the class of `x`.  The case `t = v` excludes `b ∣ x - v`. -/
theorem deriv_reference (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l)
    (ha : b ∣ a) (hl : (l : ZMod b) = c) (long : 2 * b + c ≤ l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) (vb : v < b)
    (V : Valid l b c v x) (V' : Valid N b c v i) (e : (x : ZMod b) = i)
    (vt : v ≤ t) (t0 : 0 < t) (tl : t ≤ l) (strict : v < t ∨ ¬b ∣ x - v) :
    (M.coequal.board 0 (item_reach hreach M)).deriv x (l - (x - v)) (l - t)
      = (h.board 0 hreach).deriv i (N - (i - v)) (N - t) := by
  have b0 : 0 < b := by omega
  have hN := M.lt_top
  have reach := item_reach hreach M
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  have L' : LowerFacts (M.coequal.board 0 reach) b c B := by
    obtain ⟨-, W⟩ := child_lists hreach (listsAt_of_facts L cb N2) cb M ha (by omega) ν1 μ1
    exact facts_of_listsAt W cb (funext fun z => ite_eq_left rfl) L.odd hl
  obtain ⟨r, vr, rv, re, rs⟩ := exists_rep vb V.le
  have rdiag : ¬b ∣ x → ¬b ∣ r := fun n d => n ((ZMod.natCast_eq_zero_iff x b).1
    (re ▸ (ZMod.natCast_eq_zero_iff r b).2 d))
  have dv : ∀ j : ℕ, (j : ZMod b) = r → b ∣ j → b ∣ x := fun j ej d =>
    (ZMod.natCast_eq_zero_iff x b).1
      (re ▸ ej ▸ (ZMod.natCast_eq_zero_iff j b).2 d)
  have Vr : Valid l b c v r :=
    { le := vr.le
      fit := by omega
      diag := fun v0 => ⟨by omega, by omega, fun c0 d => (V.diag v0).2.2 c0 (dv r rfl d)⟩
      joint := fun c0 vc d => V.joint c0 vc (dv r rfl d) }
  have ar : ((a + r : ℕ) : ZMod b) = r := by rw [Nat.cast_add, az, zero_add]
  have Va : Valid N b c v (a + r) :=
    { le := by omega
      fit := by omega
      diag := fun v0 => ⟨by omega, by omega, fun c0 d => (V.diag v0).2.2 c0 (dv _ ar d)⟩
      joint := fun c0 vc d => V.joint c0 vc (dv _ ar d) }
  -- the value in the item is the value in the word
  have entry : ∀ (Bd : Board HField), Bd.e = 0 → ∀ j, v ≤ j → j ≤ Bd.l →
      Bd.X j (Bd.l - (j - v)) = Bd.arm v j := by
    intro Bd e0 j vj jl
    unfold Board.arm armF
    rw [e0, ite_eq_left (by omega), show Bd.l + v - 0 - j = Bd.l - (j - v) by omega]
  have child : SkewExistenceAyb.ent M.coequal.xM x (l - (x - v))
      = SkewExistenceAyb.ent M.coequal.xM r (l - (r - v)) := by
    have h1 := entry (M.coequal.board 0 reach) rfl x V.le V.fit
    have h2 := entry (M.coequal.board 0 reach) rfl r Vr.le Vr.fit
    change SkewExistenceAyb.ent M.coequal.xM x (l - (x - v)) = _ at h1
    change SkewExistenceAyb.ent M.coequal.xM r (l - (r - v)) = _ at h2
    rw [h1, h2]
    exact arm_congr L' vb V Vr re.symm
  have value : SkewExistenceAyb.ent M.coequal.xM x (l - (x - v))
      = SkewExistenceAyb.ent h.xM i (N - (i - v)) := by
    rw [child, ← xM_item_agree hreach M ν1 μ1 (by omega) (x := r) (j := r - v) (by omega)
      (by omega) (by omega) (by omega), show a + (r - v) = a + r - v by omega]
    have h1 := entry (h.board 0 hreach) rfl (a + r) Va.le Va.fit
    have h2 := entry (h.board 0 hreach) rfl i V'.le V'.fit
    change SkewExistenceAyb.ent h.xM (a + r) (N - (a + r - v)) = _ at h1
    change SkewExistenceAyb.ent h.xM i (N - (i - v)) = _ at h2
    rw [h1, h2]
    exact arm_congr L vb Va V' (by rw [ar, re, e])
  -- the letters of the value
  obtain ⟨K, Kv, Kt, Kl, Kr⟩ : ∃ K, v + b ≤ K ∧ K ≤ t + b ∧ K ≤ l ∧ r < K := by
    by_cases d : b ∣ x - v
    · have := strict.resolve_right (not_not_intro d)
      exact ⟨v + b + 1, by omega, by omega, by omega, by omega⟩
    · have := rs d
      exact ⟨v + b, le_rfl, by omega, by omega, this⟩
  refine deriv_eq_deriv M.coequal h reach hreach (L := K) tl (by omega) Kl (by omega) value
    (fun n hn => ?_) fun m hm => (child_weights M ν1 μ1 m (by omega)).symm
  have n0 : 0 < n := by omega
  have en : (n.toPNat' : ℕ) = n := by rw [Nat.toPNat'_coe, ite_eq_left n0]
  rw [child, show l - (r - v) = l + v - r by omega]
  exact letters_lower L' cb (by omega) least vb vr (by omega) _ (by omega) (by omega)

end SkewExistenceAyb.CutDomains
