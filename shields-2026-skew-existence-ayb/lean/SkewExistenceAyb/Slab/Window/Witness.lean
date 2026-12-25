/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Batteries.Tactic.OpenPrivate
import SkewExistenceAyb.Slab.Window.Domains
import SkewExistenceAyb.Slab.Three.WitnessTwo

/-!
# A family satisfying the hypotheses of the short slab read on windows

The compared slabs are the five slabs of one word, and both placements are in the word of seven
slabs, respectively its half turn, read on a window of three slabs.
-/

namespace SkewExistenceAyb.Slab.Window

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix
open SkewExistenceAyb.Slab.Three (HasChart)
open private F F_conn F_span pair reach lists head_cuts low_units reads lists_eq slab_eq
  head_masks turned_masks bounds rot_bounds rot_height from
  SkewExistenceAyb.Slab.Three.WitnessTwo

/-- The words of at least three slabs. -/
private abbrev Words : Type := {k : ℕ // 3 ≤ k}

/-- The window: the whole of the word of five slabs, three slabs of every other word. -/
private def win (k : Words) : ℕ := if k.1 = 5 then 5 else 3

private lemma win_le (k : Words) : 2 ≤ win k ∧ win k ≤ k.1 ∧ 1 ≤ win k := by
  have := k.2
  unfold win
  split <;> omega

private lemma turned_heads (k k' : Words) [Fact (3 ≤ k.1)] [Fact (3 ≤ k'.1)]
    (E E' : Diagram) (e₁ : E = F k.1) (e₂ : E' = F k'.1) (hE : IsConnectedSkew E)
    (hE' : IsConnectedSkew E') (L L' : ℕ) (hL : span E = L) (hL' : span E' = L')
    (eL : L = 8 * k.1 + 1) (eL' : L' = 8 * k'.1 + 1) (v : Window hE hL 0 (8 - 1))
    (v' : Window hE' hL' 0 (8 - 1)) : wS v = wS v' ∧ wP v = wP v' := by
  subst e₁ e₂ eL eL'
  exact head_masks k.1 k'.1 v v'

/-- **The hypotheses of `short_slab_of_windows` are satisfiable**, with placements in a word
longer than the window on which it is read. -/
theorem windows_witness : ∃ G : Diagram, span G = 41 ∧ HasChart G 8 := by
  have fact : ∀ k : Words, Fact (3 ≤ k.1) := fun k => ⟨k.2⟩
  have : Fact (3 ≤ 3) := ⟨le_rfl⟩
  have : Fact (3 ≤ 5) := ⟨by omega⟩
  let k₃ : Words := ⟨3, le_rfl⟩
  let k₅ : Words := ⟨5, by omega⟩
  let k₇ : Words := ⟨7, by omega⟩
  have w5 : win k₅ = 5 := rfl
  have w7 : win k₇ = 3 := rfl
  have len : ∀ k : Words, 8 * k.1 + 1 = k.1 * 8 + 1 := fun k => by omega
  have same : ∀ (k k' : Words) (j j' : ℕ) (hj : j < k.1) (hj' : j' < k'.1)
      (v : Window (pair k.1).left (pair k.1).span_left (j * 8 + 1) (8 - 1 - 1))
      (v' : Window (pair k'.1).left (pair k'.1).span_left (j' * 8 + 1) (8 - 1 - 1)),
      wK v = wK v' := fun k k' j j' hj hj' v v' => slab_eq k.1 k'.1 hj hj' v v'
  have S : ∀ (k : Words) (j : ℕ), j < k.1 →
      Window (pair k.1).left (pair k.1).span_left (j * 8 + 1) (8 - 1 - 1) := fun k j hj =>
    slabWindow (head_cuts k.1) (pair k.1).left (pair k.1).span_left (by omega) j (by omega)
  have turn : ∀ (k k' : Words) (j j' : ℕ) (hj : j < k.1) (hj' : j' < k'.1)
      (v : Window (pair k.1).rot.left (pair k.1).rot.span_left (j * 8 + 1) (8 - 1 - 1))
      (w : Window (pair k'.1).left (pair k'.1).span_left (j' * 8 + 1) (8 - 1 - 1)),
      wK v = anti (wK w) := by
    intro k k' j j' hj hj' v w
    have jj : j + (k.1 - 1 - j) + 1 = k.1 := by omega
    have lt : k.1 - 1 - j < k.1 := by omega
    refine Matrix.ext fun x y => ?_
    rw [wK_rot_slab (e := 3) (len k) (by omega) jj v (S k _ lt) (reach k.1) x y,
      same k k' _ _ lt hj' (S k _ lt) w]
    rfl
  have tcut : ∀ k : Words, WCuts (rotate (F k.1)) (8 * k.1 + 1) 8 1 (win k) := fun k =>
    wcuts_of_headCuts ((head_cuts k.1).rotate (F_conn k.1) (F_span k.1) (by omega)) (by omega)
      (len k) (win_le k).2.2 (win_le k).2.1
  have flat : ∀ {n : ℕ} {A B : Matrix (Fin n) (Fin n) HField}, A = B →
      ∀ x y, (A - B) x y = 0 := fun e x y => by rw [e, sub_self]; rfl
  have H := short_slab_of_windows (e := 3) (b := 8) (c := 1) (d := 8) (ι := Words) (κ := Words)
    (τ := Fin 5) (M := win) (M' := win) (h := fun k => pair k.1) (hreach := fun k => reach k.1)
    (h' := fun k => (pair k.1).rot) (hreach' := fun k => reach_rot (reach k.1)) (lists 3) k₃ k₃
    (by omega) (by omega) (by omega) (fun k => (win_le k).1)
    (fun k => wcuts_of_headCuts (head_cuts k.1) (by omega) (len k) (win_le k).2.2 (win_le k).2.1)
    (rot_height 3 7 (by omega) rfl) (fun k => low_units 3 k.1)
    (fun k => by
      rw [lists_eq 3 k.1]
      exact readsNear_of_readsOff (reads k.1) _)
    (fun i i' j j' hj hj' w w' x y _ ne => absurd
      (flat (same i i' j j' (by have := (win_le i).2.1; omega)
        (by have := (win_le i').2.1; omega) w w') x y) ne)
    (fun k => head_masks 3 k.1)
    (fun k => turned_masks 3 k.1)
    (fun k g g1 gl => bounds 3 k.1 g g1 (by
      have := Nat.mul_le_mul_right 8 (win_le k).2.1
      omega))
    (fun k => (win_le k).1) tcut (fun k => CommonUnits.rotate (low_units 3 k.1))
    (fun k u hu i il _ f1 f2 ex => by
      have R := reads (m := k.1)
      have arm : ((pair k.1).rot.board 3 (reach_rot (reach k.1))).arm u i
          = -((pair k.1).board 3 (reach k.1)).arm u i := by
        change armF (SkewExistenceAyb.ent (pair k.1).rot.xM) (8 * k.1 + 1) 3 u i
          = -armF (SkewExistenceAyb.ent (pair k.1).xM) (8 * k.1 + 1) 3 u i
        unfold armF
        split_ifs
        · exact (pair k.1).ent_rot _ _
        · rw [neg_zero]
      rw [arm, lists_eq 3 k.1, R u hu i il f1 f2 ex])
    (fun i i' j j' hj hj' w w' x y _ ne => absurd
      (flat ((turn i k₃ j 0 (by have := (win_le i).2.1; omega) (by have := k₃.2; omega) w
          (S k₃ 0 (by have := k₃.2; omega))).trans
        (turn i' k₃ j' 0 (by have := (win_le i').2.1; omega) (by have := k₃.2; omega) w'
          (S k₃ 0 (by have := k₃.2; omega))).symm) x y) ne)
    (fun k => turned_masks 3 k.1)
    (fun k v v' => turned_heads k₃ k _ _ (rotate_rotate) (rotate_rotate) _ _ _ _ _ _ rfl rfl
      v v')
    (fun k g g1 gl => rot_bounds 3 k.1 g g1 (by
      have := Nat.mul_le_mul_right 8 (win_le k).2.1
      omega))
    SlabStep.base (fun _ => k₅) (fun t => t.val) (fun t => by rw [w5]; exact t.isLt)
    ⟨0, fun w w₀ => same k₃ k₅ 0 0 (by decide) (by decide) w w₀⟩
    ⟨0, fun v w₀ => turn k₃ k₅ 0 0 (by decide) (by decide) v w₀⟩
    (fun t => ⟨k₇, 1, by rw [w7],
      fun w w₀ => same k₇ k₅ 1 t.val (by decide) t.isLt w w₀,
      0, fun w w₀ => same k₇ k₅ 2 0 (by decide) (by decide) w w₀⟩)
    (fun t => ⟨k₇, 1, by rw [w7],
      fun v w₀ => turn k₇ k₅ 1 t.val (by decide) t.isLt v w₀,
      0, fun v w₀ => turn k₇ k₅ 2 0 (by decide) (by decide) v w₀⟩)
  refine ⟨F 5, F_span 5, H.2 k₅ (by rw [w5]; rfl) (fun j hj => ⟨⟨j, by rwa [w5] at hj⟩, rfl, rfl⟩)
    (rot_bounds 5 5)⟩

end SkewExistenceAyb.Slab.Window
