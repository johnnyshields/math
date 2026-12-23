/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalSpectrumFlags

/-!
# Flag analysis of the initial spectrum (`a18prefix:initial-spectrum`)

The initial-end analogue of `terminal_spectrum_flags`.  Let `P_T`, `P_B` be square matrices on
the coordinates `0, …, w` whose nonzero columns are the input flags and nonzero rows the output
flags of their boards, with `P_B = P_T + g v`, where the column `g` is supported on the outputs of
`P_T` and the initial coordinate `0` and `g_0 = 1`, and `0` is not an output of `P_T`.  If the
boards are square, then `B` is `T`, has one output replaced by `0` (the paper's `L_q`), or has the
output `0` and one further input added (the paper's `H_q`).

The statement is the transpose-and-reflection of `terminal_spectrum_flags`: transposition exchanges
the roles of rows and columns, reflection `i ↦ w - i` exchanges the terminal and the initial
coordinate.  The paper's column list is the set of output flags here and its row list the set of
input flags, as in `terminal_spectrum_flags`.
-/

namespace SkewRestorationBash

open Finset
open scoped Classical

variable {K : Type*} [Field K] {w : ℕ}

/-- The reflected transpose `P ↦ J P^t J` of a matrix on the coordinates `0, …, w`. -/
def reflTranspose (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  Matrix.of fun x y => P y.rev x.rev

/-- The input flags of the reflected transpose are the reflected output flags. -/
theorem inFlags_reflTranspose (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    inFlags (reflTranspose P) = (outFlags P).image Fin.rev := by
  ext y
  simp only [mem_inFlags, mem_outFlags, Finset.mem_image, reflTranspose, Matrix.of_apply]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨y.rev, ⟨x.rev, hx⟩, Fin.rev_rev y⟩
  · rintro ⟨x, ⟨z, hz⟩, rfl⟩
    exact ⟨z.rev, by simpa using hz⟩

/-- The output flags of the reflected transpose are the reflected input flags. -/
theorem outFlags_reflTranspose (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    outFlags (reflTranspose P) = (inFlags P).image Fin.rev := by
  ext x
  simp only [mem_inFlags, mem_outFlags, Finset.mem_image, reflTranspose, Matrix.of_apply]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨x.rev, ⟨y.rev, hy⟩, Fin.rev_rev x⟩
  · rintro ⟨y, ⟨z, hz⟩, rfl⟩
    exact ⟨z.rev, by simpa using hz⟩

/-- **Flag analysis, initial end.**  A square board whose inverse differs from that of `T` by a
rank-one term whose column is supported on `O_T ∪ {0}` with entry `1` at `0`, where `0 ∉ O_T`, is
`T`, `L_q(T)` (an output `q` replaced by `0`) or `H_q(T)` (the output `0` and the input `q`
added). -/
theorem initial_spectrum_flags (T B : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (g v : Fin (w + 1) → K) (hB : ∀ x y, B x y = T x y + g x * v y)
    (hg : g 0 = 1) (hgs : ∀ x, g x ≠ 0 → x = 0 ∨ x ∈ outFlags T)
    (hT0 : (0 : Fin (w + 1)) ∉ outFlags T)
    (hTsq : (inFlags T).card = (outFlags T).card)
    (hBsq : (inFlags B).card = (outFlags B).card) :
    (inFlags B = inFlags T ∧ outFlags B = outFlags T) ∨
    (∃ q ∈ outFlags T, outFlags B = insert 0 ((outFlags T).erase q) ∧
      inFlags B = inFlags T) ∨
    (∃ q ∉ inFlags T, outFlags B = insert 0 (outFlags T) ∧
      inFlags B = insert q (inFlags T)) := by
  classical
  have hrr : ∀ s : Finset (Fin (w + 1)), (s.image Fin.rev).image Fin.rev = s := by
    intro s
    have h : (Fin.rev ∘ Fin.rev : Fin (w + 1) → Fin (w + 1)) = id := funext Fin.rev_rev
    rw [Finset.image_image, h, Finset.image_id]
  have hlast' : (Fin.last w).rev = (0 : Fin (w + 1)) := Fin.rev_last w
  have hcard : ∀ s : Finset (Fin (w + 1)), (s.image Fin.rev).card = s.card :=
    fun s => Finset.card_image_of_injective _ Fin.rev_injective
  have key := terminal_spectrum_flags (reflTranspose T) (reflTranspose B)
    (fun x => v x.rev) (fun y => g y.rev)
    (by intro x y; simp only [reflTranspose, Matrix.of_apply, hB]; ring)
    (by show g (Fin.last w).rev = 1; rw [hlast']; exact hg)
    (by
      intro y hy
      rcases hgs y.rev hy with h | h
      · left; simpa using congrArg Fin.rev h
      · right; rw [inFlags_reflTranspose]
        exact Finset.mem_image.mpr ⟨y.rev, h, Fin.rev_rev y⟩)
    (by
      rw [inFlags_reflTranspose]
      intro h
      obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp h
      have : x = 0 := by simpa using congrArg Fin.rev hxr
      exact hT0 (this ▸ hx))
    (by rw [inFlags_reflTranspose, outFlags_reflTranspose, hcard, hcard, hTsq])
    (by rw [inFlags_reflTranspose, outFlags_reflTranspose, hcard, hcard, hBsq])
  have eOB : outFlags B = (inFlags (reflTranspose B)).image Fin.rev := by
    rw [inFlags_reflTranspose, hrr]
  have eIB : inFlags B = (outFlags (reflTranspose B)).image Fin.rev := by
    rw [outFlags_reflTranspose, hrr]
  have eOT : outFlags T = (inFlags (reflTranspose T)).image Fin.rev := by
    rw [inFlags_reflTranspose, hrr]
  have eIT : inFlags T = (outFlags (reflTranspose T)).image Fin.rev := by
    rw [outFlags_reflTranspose, hrr]
  rcases key with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨c, hc, h1, h2⟩
  · left
    exact ⟨by rw [eIB, h2, ← eIT], by rw [eOB, h1, ← eOT]⟩
  · right; left
    refine ⟨i.rev, ?_, ?_, ?_⟩
    · rw [inFlags_reflTranspose] at hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      simpa using hx
    · rw [eOB, h1, Finset.image_insert, Finset.image_erase Fin.rev_injective, hlast', ← eOT]
    · rw [eIB, h2, ← eIT]
  · right; right
    refine ⟨c.rev, ?_, ?_, ?_⟩
    · intro hq
      apply hc
      rw [outFlags_reflTranspose]
      exact Finset.mem_image.mpr ⟨c.rev, hq, Fin.rev_rev c⟩
    · rw [eOB, h1, Finset.image_insert, hlast', ← eOT]
    · rw [eIB, h2, Finset.image_insert, ← eIT]

end SkewRestorationBash
