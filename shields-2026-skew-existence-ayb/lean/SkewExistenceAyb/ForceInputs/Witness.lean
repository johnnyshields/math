/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ForceInputs.Translate

/-!
# The hypotheses of `incoming_functional` hold together

A connected diagram of span `10` whose diagonals carry one or two cells, with two equal blocks and
windows at the positions `3` and `7`.
-/

namespace SkewExistenceAyb.ForceInputs

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words SkewExistenceAyb.LastColumn
  SkewExistenceAyb.Forces Finset

/-- Rows meeting in two diagonals, twice. -/
def twoBumps : Diagram :=
  {(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
    (0, 7), (0, 8), (0, 9)}

private lemma twoBumps_connected : IsConnectedSkew twoBumps := by
  set f : Fin 16 → ℤ × ℤ := ![(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 5), (1, 5), (1, 4),
    (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (0, 9), (0, 8), (0, 7)] with hf
  have hE : twoBumps = univ.image f := by rw [hf]; unfold twoBumps; decide
  have adj : ∀ i : Fin 15,
      CellAdj (f i.castSucc) (f i.succ) ∧ CellAdj (f i.succ) (f i.castSucc) := by
    rw [hf]
    unfold CellAdj
    decide
  refine ⟨by unfold twoBumps; decide,
    ⟨⟨f 0, hE ▸ mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ twoBumps ∧ b ∈ twoBumps ∧ CellAdj a b with hR
  have mem : ∀ i, f i ∈ twoBumps := fun i => hE ▸ mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin 16,
      Relation.ReflTransGen R (f 0) (f i) ∧ Relation.ReflTransGen R (f i) (f 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      exact ⟨ih.1.tail ⟨mem _, mem _, (adj i).1⟩, .head ⟨mem _, mem _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  rw [hE] at hx hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact (both i).2.trans (both j).1

private lemma span_twoBumps : span twoBumps = 10 := by unfold twoBumps; decide

/-- `incoming_functional` on `twoBumps`: `[C]_{4,2} = [C]_{8,6}`. -/
example : kernelEntry twoBumps_connected span_twoBumps 4 2
    = kernelEntry twoBumps_connected span_twoBumps 8 6 := by
  have cut : ∀ c, c = 1 ∨ c = 2 ∨ c = 5 ∨ c = 6 → IsCut twoBumps c := by
    intro c hc
    refine ⟨by rw [span_twoBumps]; omega, ?_⟩
    rcases hc with rfl | rfl | rfl | rfl <;>
    · unfold twoBumps heightB wordHeight
      decide
  have Y : ∀ k, k ≤ 10 → (k ∈ boundaryY twoBumps ↔ k = 0 ∨ k = 3 ∨ k = 7) := by
    intro k hk
    unfold boundaryY
    rw [mem_filter, mem_range, span_twoBumps]
    interval_cases k <;> (unfold twoBumps; decide)
  have X : ∀ k, k ≤ 10 → (k ∈ boundaryX twoBumps ↔ k = 5 ∨ k = 9 ∨ k = 10) := by
    intro k hk
    unfold boundaryX
    rw [mem_filter, mem_range, span_twoBumps]
    interval_cases k <;> (unfold twoBumps; decide)
  have S : ∀ t, t = 0 ∨ t = 3 ∨ t = 7 → gapS twoBumps t 1 = {0} := by
    intro t ht
    ext k
    fin_cases k <;> rcases ht with rfl | rfl | rfl <;> simp [gapS, Y]
  have P : ∀ t, t = 0 ∨ t = 3 ∨ t = 7 → gapP twoBumps t 1 = ∅ := by
    intro t ht
    ext k
    fin_cases k <;> rcases ht with rfl | rfl | rfl <;> simp [gapP, X]
  have block : gapS twoBumps 2 0 = gapS twoBumps 6 0 ∧ gapP twoBumps 2 0 = gapP twoBumps 6 0 := by
    constructor <;> ext k <;> fin_cases k <;> simp [gapS, gapP, X, Y]
  have s3 := S 3 (by omega)
  have p3 := P 3 (by omega)
  exact incoming_functional twoBumps_connected span_twoBumps (t₁ := 2) (t₂ := 6) (n := 0) (m := 1)
    (p := 1) (by omega) (by omega) (cut 1 (by omega)) (cut 2 (by omega)) (cut 5 (by omega))
    (cut 6 (by omega)) block.1 block.2 (by rw [s3, S 7 (by omega)]) (by rw [p3, P 7 (by omega)])
    (by rw [s3, p3]; rfl) (fun k => by rw [p3]; simp)
    (initial_mem_homog _ (by rw [span_twoBumps]; omega) (by rw [s3, S 0 (by omega)])
      (by rw [p3, P 0 (by omega)]))
    (by omega) (by omega) (by omega) le_rfl 1 one_ne_zero

/-- `kernelEntry_translate` on `twoBumps`: `[C]_{4,4} = [C]_{1,1}`. -/
example : kernelEntry twoBumps_connected span_twoBumps 4 4
    = kernelEntry twoBumps_connected span_twoBumps 1 1 := by
  have cut : IsCut twoBumps 2 := by
    refine ⟨by rw [span_twoBumps]; omega, ?_⟩
    unfold twoBumps heightB wordHeight
    decide
  have Y : ∀ k, k ≤ 10 → (k ∈ boundaryY twoBumps ↔ k = 0 ∨ k = 3 ∨ k = 7) := by
    intro k hk
    unfold boundaryY
    rw [mem_filter, mem_range, span_twoBumps]
    interval_cases k <;> (unfold twoBumps; decide)
  have X : ∀ k, k ≤ 10 → (k ∈ boundaryX twoBumps ↔ k = 5 ∨ k = 9 ∨ k = 10) := by
    intro k hk
    unfold boundaryX
    rw [mem_filter, mem_range, span_twoBumps]
    interval_cases k <;> (unfold twoBumps; decide)
  have S : ∀ t, t = 0 ∨ t = 3 → gapS twoBumps t 1 = {0} := by
    intro t ht
    ext k
    fin_cases k <;> rcases ht with rfl | rfl <;> simp [gapS, Y]
  have P : ∀ t, t = 0 ∨ t = 3 → gapP twoBumps t 1 = ∅ := by
    intro t ht
    ext k
    fin_cases k <;> rcases ht with rfl | rfl <;> simp [gapP, X]
  have s3 := S 3 (by omega)
  have p3 := P 3 (by omega)
  exact kernelEntry_translate twoBumps_connected span_twoBumps (s₁ := 3) (s₂ := 0) (m := 1)
    (q := 1) (Or.inr cut) (Or.inl rfl) (by rw [s3, S 0 (by omega)]) (by rw [p3, P 0 (by omega)])
    (by rw [s3, p3]; rfl) (fun k => by rw [p3]; simp)
    (initial_mem_homog _ (by rw [span_twoBumps]; omega) (by rw [s3, S 0 (by omega)])
      (by rw [p3, P 0 (by omega)]))
    (by omega) (by omega) (by omega) (by omega) 1 one_ne_zero

end SkewExistenceAyb.ForceInputs
