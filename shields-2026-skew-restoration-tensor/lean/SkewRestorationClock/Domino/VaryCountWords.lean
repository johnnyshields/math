/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryCountWords.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryHeadWords
import SkewRestorationClock.Domino.VaryCount
import SkewRestorationClock.Domino.WordCut

/-!
# The cut after `a` at the initial head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`): "The
initial proper head has a cut after `a`: no positive row crosses and row zero is absent, so no
component can have a crossing extreme. ... The two populations are therefore `a + 2`, `a`."

For a profile `P` of span at least `2p` with the cut `H_B(p - 1) = 1`, a strip `S` of `P` with head
data `w` and regular individual levels of `indOp S S₁ S₂`, `q < p`, `a = w % q`:

* `height_cut_of_strip`: `H_B(a) = 1`;
* `head_support_count`: `∑_{r ≤ a} (Y(r) + (1 - X(r))) = a + 2`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

theorem rowInPrev_zero_of {n : ℕ} {K : Type*} [Field K] {X : Matrix (Fin n) (Fin n) K}
    (hn : 0 < n) (h0 : ∀ y, X ⟨0, hn⟩ y = 0) : RowInPrev X ⟨0, hn⟩ := by
  refine ⟨fun _ => 0, fun x _ => rfl, fun y _ => ?_⟩
  simp only [zero_mul, Finset.sum_const_zero]
  exact (h0 y).symm

/-- **The initial head has a cut after `a = w % q`.** -/
theorem height_cut_of_strip {n : ℕ} (P : Profile n) {p q w : ℕ} (hq : 0 < q) (hqp : q ∣ p)
    (hqlt : q < p) (hw : w < p) (hm : 2 * p ≤ Prof.span P)
    (hcut : heightB P.cells (p - 1) = 1) {S S₁ S₂ : AnyStrip LambdaField p jtSeries}
    (hSU : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (hL : IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC P p) (neutralI P p))
    (hhead : HeadData w S)
    (hreg : ∀ a, a < p → RegularLevel q w (indOp S S₁ S₂) (-(a : ℤ))) :
    heightB P.cells (w % q) = 1 := by
  classical
  have hp : 0 < p := by omega
  obtain ⟨D1, D2⟩ := strip_dict P hp hm hcut hSU hL (S₁ := S₁) (S₂ := S₂)
  have hcutN := indOp_cutN (S₁ := S₁) (S₂ := S₂) hhead
  have hwq : w % q < q := Nat.mod_lt _ hq
  have hap1 : w % q + 1 < p := by omega
  have hzero := (head_struct hq hqp hw hreg hcutN 0 (by omega)).2
  set Z := zeroRow0 (constM (indOp S S₁ S₂)) with hZdef
  have hcutZ : ∀ x y : Fin p, (x : ℕ) ≤ w % q → w % q < (y : ℕ) → Z x y = 0 := by
    intro x y hx hy
    by_cases hx0 : (x : ℕ) = 0
    · simp [hZdef, zeroRow0, hx0]
    · have h1 := hzero x y (by omega) hx (by simpa using hy) y.2
      have e : q * 0 + (x : ℕ) = x := by simp
      rw [e, ent_fin] at h1
      simp only [hZdef, zeroRow0, Matrix.of_apply, if_neg hx0]
      exact h1
  have hc := count_flags_eq Z hap1 hcutZ
  have hZ0 : ∀ y, Z ⟨0, hp⟩ y = 0 := fun y => by simp [hZdef, zeroRow0]
  have eA : ((range (w % q + 1)).filter fun k => ∃ hk : k < p, ¬ RowInPrev Z ⟨k, hk⟩) =
      (range (w % q + 1)).filter (fun k => wordY P.cells k = 1 ∧ k ≠ 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hkp, hr⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hr (rowInPrev_zero_of hp hZ0)
      exact ⟨hk, ((D2 ⟨k, hkp⟩).1 hk0).mpr hr, hk0⟩
    · rintro ⟨hk, hy, hk0⟩
      have hkp : k < p := by omega
      exact ⟨hk, hkp, ((D2 ⟨k, hkp⟩).1 hk0).mp hy⟩
  have eB : ((range (w % q + 1)).filter fun k => ∃ hk : k < p, ¬ ColInNext Z ⟨k, hk⟩) =
      (range (w % q + 1)).filter (fun k => wordX P.cells k = 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hkp, hr⟩
      exact ⟨hk, (D2 ⟨k, hkp⟩).2.mpr hr⟩
    · rintro ⟨hk, hx⟩
      have hkp : k < p := by omega
      exact ⟨hk, hkp, (D2 ⟨k, hkp⟩).2.mp hx⟩
  rw [eA, eB] at hc
  have hspan : w % q < Prof.span P := by omega
  exact (cut_iff_heightB P hspan).mp (by
    rw [card_rows_le P hspan, card_cols_le P hspan]
    exact hc.symm)

/-- **The head supports at the initial head total `a + 2`.** -/
theorem head_support_count {B : Diagram} {a : ℕ} (h : heightB B a = 1) :
    ∑ r ∈ range (a + 1), (wordY B r + (1 - wordX B r)) = (a : ℤ) + 2 := by
  have e : ∑ r ∈ range (a + 1), (wordY B r + (1 - wordX B r)) =
      (∑ r ∈ range (a + 1), (wordY B r - wordX B r)) + ∑ r ∈ range (a + 1), (1 : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hh : ∑ r ∈ range (a + 1), (wordY B r - wordX B r) = 1 := h
  rw [e, hh]
  simp
  ring

end SkewRestorationClock.Domino
