-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/WindowLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/WindowLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/WindowLists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.TailCompare
import SkewRibbonPeriod.Aligned.Lift.TailCaps
import SkewRibbonPeriod.Aligned.Conormal.ProbeCut

/-!
# Window cells determine the window coframe

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "the first
and last `q` windows of the original `E` are the complete windows of one permitted transport of
the original marked `U`", read on profiles: two profiles with label height one at `q - 1` whose
cell diagrams agree, up to translation, on the diagonals `0, …, q - 1` have lower endpoint coframes
that agree modulo `z^q` (`lowC_truncEq_of_window`).

The rows of the window of the first diagram are matched to rows of the second by the translation
(`window_zeta`, `window_xi`); the tails of the proper lists from the first column below `q` are
then equal up to a shift of the row index (`winR_congr`), and the lower coframe is its tail's
modulo `z^q`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Polynomial Response SkewGluing

/-- The tails of two list pairs from the cut indices `k`, `k'` agree when the indices below the
period are matched by a shift. -/
theorem srcR_tail_congr {n n' : ℕ} {I C : Fin n → ℤ} {I' C' : Fin n' → ℤ} {q k k' : ℕ}
    (hkn : k ≤ n) (hkn' : k' ≤ n') (d : ℤ)
    (hcut : ∀ j : Fin n, C j < q ↔ k ≤ (j : ℕ)) (hcut' : ∀ j : Fin n', C' j < q ↔ k' ≤ (j : ℕ))
    (h1 : ∀ i : Fin n, C i < q →
      ∃ i' : Fin n', (i' : ℤ) = i + d ∧ I' i' = I i ∧ C' i' = C i)
    (h2 : ∀ i' : Fin n', C' i' < q →
      ∃ i : Fin n, (i' : ℤ) = i + d ∧ I' i' = I i ∧ C' i' = C i) :
    srcR (I ∘ tailIdx n k hkn) (C ∘ tailIdx n k hkn) =
      srcR (I' ∘ tailIdx n' k' hkn') (C' ∘ tailIdx n' k' hkn') := by
  -- forward and backward matching of the tails
  have st1 : ∀ i : Fin n, k ≤ (i : ℕ) →
      ∃ i' : Fin n', (i' : ℤ) = i + d ∧ k' ≤ (i' : ℕ) ∧ I' i' = I i ∧ C' i' = C i := by
    intro i hi
    obtain ⟨i', e1, e2, e3⟩ := h1 i ((hcut i).2 hi)
    exact ⟨i', e1, (hcut' i').1 (by rw [e3]; exact (hcut i).2 hi), e2, e3⟩
  have st2 : ∀ i' : Fin n', k' ≤ (i' : ℕ) →
      ∃ i : Fin n, (i' : ℤ) = i + d ∧ k ≤ (i : ℕ) ∧ I' i' = I i ∧ C' i' = C i := by
    intro i' hi'
    obtain ⟨i, e1, e2, e3⟩ := h2 i' ((hcut' i').2 hi')
    exact ⟨i, e1, (hcut i).1 (by rw [← e3]; exact (hcut' i').2 hi'), e2, e3⟩
  have hkd : k < n → (k' : ℤ) = k + d ∧ (n' : ℤ) = n + d := by
    intro hm
    obtain ⟨i0, e1, e2, -⟩ := st1 ⟨k, hm⟩ le_rfl
    have hk'n : k' < n' := lt_of_le_of_lt e2 i0.2
    obtain ⟨j, f1, f2, -⟩ := st2 ⟨k', hk'n⟩ le_rfl
    obtain ⟨il, g1, -⟩ := st1 ⟨n - 1, by omega⟩ (by show k ≤ n - 1; omega)
    obtain ⟨jl, l1, -⟩ := st2 ⟨n' - 1, by omega⟩ (by show k' ≤ n' - 1; omega)
    have a1 : (il : ℕ) < n' := il.2
    have a2 : (jl : ℕ) < n := jl.2
    have e1' : (i0 : ℤ) = k + d := e1
    have f1' : (k' : ℤ) = j + d := f1
    have g1' : (il : ℤ) = ((n - 1 : ℕ) : ℤ) + d := g1
    have l1' : ((n' - 1 : ℕ) : ℤ) = jl + d := l1
    have e2' : k' ≤ (i0 : ℕ) := e2
    have f2' : k ≤ (j : ℕ) := f2
    have hn1 : 1 ≤ n := by omega
    have hn1' : 1 ≤ n' := by omega
    push_cast [Nat.cast_sub hn1] at g1'
    push_cast [Nat.cast_sub hn1'] at l1'
    refine ⟨by omega, by omega⟩
  have hsize : n - k = n' - k' := by
    by_cases hm : k < n
    · obtain ⟨h3, h4⟩ := hkd hm
      omega
    · have hkn0 : k = n := by omega
      have : ¬ k' < n' := by
        intro hl
        obtain ⟨j, -, f2, -⟩ := st2 ⟨k', hl⟩ le_rfl
        have := j.2
        omega
      omega
  have ha : ∀ a : Fin (n - k), ∃ i' : Fin n', (i' : ℕ) = k' + (a : ℕ) ∧
      I' i' = I (tailIdx n k hkn a) ∧ C' i' = C (tailIdx n k hkn a) := by
    intro a
    have hm : k < n := by have := a.2; omega
    obtain ⟨h3, -⟩ := hkd hm
    obtain ⟨i', e1, -, e3, e4⟩ := st1 (tailIdx n k hkn a) (by simp [tailIdx])
    have e1' : (i' : ℤ) = ((a : ℕ) + k : ℕ) + d := e1
    exact ⟨i', by omega, e3, e4⟩
  have hI : ∀ a : Fin (n - k), I (tailIdx n k hkn a) =
      I' (tailIdx n' k' hkn' (Fin.cast hsize a)) := by
    intro a
    obtain ⟨i', e1, e3, -⟩ := ha a
    have : i' = tailIdx n' k' hkn' (Fin.cast hsize a) := Fin.ext (by simp [tailIdx]; omega)
    rw [← this, e3]
  have hC2 : ∀ a : Fin (n - k), C (tailIdx n k hkn a) =
      C' (tailIdx n' k' hkn' (Fin.cast hsize a)) := by
    intro a
    obtain ⟨i', e1, -, e4⟩ := ha a
    have : i' = tailIdx n' k' hkn' (Fin.cast hsize a) := Fin.ext (by simp [tailIdx]; omega)
    rw [← this, e4]
  exact srcR_congr_fin hsize hI hC2

/-- **The tails of two list pairs related by a shift of the index have equal window coframes.** -/
theorem winR_congr {n n' : ℕ} {I C : Fin n → ℤ} {I' C' : Fin n' → ℤ} {q : ℕ}
    (hC : StrictAnti C) (hC' : StrictAnti C') (d : ℤ)
    (h1 : ∀ i : Fin n, C i < q →
      ∃ i' : Fin n', (i' : ℤ) = i + d ∧ I' i' = I i ∧ C' i' = C i)
    (h2 : ∀ i' : Fin n', C' i' < q →
      ∃ i : Fin n, (i' : ℤ) = i + d ∧ I' i' = I i ∧ C' i' = C i) :
    winR I C q = winR I' C' q :=
  srcR_tail_congr (cutIdx_le C q) (cutIdx_le C' q) d (cutIdx_iff hC q) (cutIdx_iff hC' q) h1 h2

/-- **A row of the window matches a row of the translated window.**  If two profiles have the
same cells on the diagonals `≤ q - 1` up to a translation `w` of content zero, a row of the first
with first content below `q` is a row of the second, with the same first content, and with the
same last content when that is below `q`. -/
theorem row_match {a b : ℕ} (A : Profile a) (B : Profile b) {q : ℕ} (w : ℤ × ℤ) (hw : w.2 = w.1)
    (hwin : ∀ x : ℤ × ℤ, content x ≤ (q : ℤ) - 1 → (x ∈ A.cells ↔ x - w ∈ B.cells))
    (r : Fin (a + 1)) (hr : A.zeta r < q) :
    ∃ r' : Fin (b + 1), (r' : ℤ) = r - w.1 ∧ B.zeta r' = A.zeta r ∧
      (A.xi r < q → B.xi r' = A.xi r) := by
  have hzx : A.zeta r < A.xi r := by
    have := A.xi_sub_zeta r
    have := A.r_pos r
    omega
  -- the row exists
  have hmemA : ((r : ℤ), A.zeta r + r) ∈ A.cells :=
    (Profile.mem_cells_fin A r _).2 ⟨le_rfl, by omega⟩
  have h1 := (hwin _ (by simp only [SkewGluing.content]; omega)).1 hmemA
  have h1' : ((r : ℤ) - w.1, (A.zeta r + r) - w.2) ∈ B.cells := h1
  obtain ⟨r', hr', -, -⟩ := Profile.mem_cells.mp h1'
  refine ⟨r', by omega, ?_⟩
  have key : ∀ c : ℤ, c ≤ (q : ℤ) - 1 →
      ((A.zeta r ≤ c ∧ c < A.xi r) ↔ (B.zeta r' ≤ c ∧ c < B.xi r')) := by
    intro c hc
    have e := hwin ((r : ℤ), c + r) (by simp only [SkewGluing.content]; omega)
    have e' : ((r : ℤ) - w.1, (c + r) - w.2) = ((r' : ℤ), c + r') := by
      ext <;> simp only <;> omega
    have e2 : (((r : ℤ), c + r) : ℤ × ℤ) - w = ((r : ℤ) - w.1, (c + r) - w.2) := rfl
    rw [e2, e', Profile.mem_cells_fin, Profile.mem_cells_fin] at e
    constructor
    · intro h; have := e.1 ⟨by omega, by omega⟩; omega
    · intro h; have := e.2 ⟨by omega, by omega⟩; omega
  have hzx' : B.zeta r' < B.xi r' := by
    have := B.xi_sub_zeta r'
    have := B.r_pos r'
    omega
  have hz : B.zeta r' = A.zeta r := by
    have k1 := (key (A.zeta r) (by omega)).1 ⟨le_rfl, hzx⟩
    have k2 := (key (B.zeta r') (by omega)).2 ⟨le_rfl, hzx'⟩
    omega
  refine ⟨hz, fun hxq => ?_⟩
  have k1 : ¬ (B.zeta r' ≤ A.xi r ∧ A.xi r < B.xi r') := fun h =>
    absurd ((key (A.xi r) (by omega)).2 h).2 (lt_irrefl _)
  have k2 := (key (A.xi r - 1) (by omega)).1 ⟨by omega, by omega⟩
  omega

/-- **Coframes with the same window cells agree modulo `z^q`.**  Two profiles with the same cells
on the diagonals `≤ q - 1` up to a translation of content zero, both with the rows and columns
below `q` matched (label height one at `q - 1`), have lower endpoint coframes agreeing modulo
`z^q`. -/
theorem lowC_truncEq_of_window {a b q : ℕ} (A : Profile a) (B : Profile b) (hq : 0 < q)
    (w : ℤ × ℤ) (hw : w.2 = w.1)
    (cutA : ∀ i : Fin a, A.xi i.succ ≤ (q : ℤ) - 1 ↔ A.zeta i.castSucc ≤ (q : ℤ) - 1)
    (cutB : ∀ i : Fin b, B.xi i.succ ≤ (q : ℤ) - 1 ↔ B.zeta i.castSucc ≤ (q : ℤ) - 1)
    (hwin : ∀ x : ℤ × ℤ, content x ≤ (q : ℤ) - 1 → (x ∈ A.cells ↔ x - w ∈ B.cells)) :
    TruncEq q (lowC A) (lowC B) := by
  have mk : ∀ {m : ℕ} (G : Profile m)
      (cut : ∀ i : Fin m, G.xi i.succ ≤ (q : ℤ) - 1 ↔ G.zeta i.castSucc ≤ (q : ℤ) - 1),
      TruncEq q (lowC G) (winR (G.xi ∘ Fin.succ) (G.zeta ∘ Fin.castSucc) q) := by
    intro m G cut
    have hI : StrictAnti (G.xi ∘ Fin.succ) := fun a b h =>
      G.xi_strictAnti (Fin.succ_lt_succ_iff.2 h)
    have hC : StrictAnti (G.zeta ∘ Fin.castSucc) := fun a b h =>
      G.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h)
    exact (winR_facts hI hC (fun i => G.zeta_le_xi_succ i) (proper_zeta_pos G) hq
      (fun i => by have := cut i; simp only [Function.comp_apply]; omega)).1
  -- one direction of the matching of the lists
  have lm : ∀ {a b : ℕ} (A : Profile a) (B : Profile b) (w : ℤ × ℤ) (hw : w.2 = w.1)
      (cutA : ∀ i : Fin a, A.xi i.succ ≤ (q : ℤ) - 1 ↔ A.zeta i.castSucc ≤ (q : ℤ) - 1)
      (hwin : ∀ x : ℤ × ℤ, content x ≤ (q : ℤ) - 1 → (x ∈ A.cells ↔ x - w ∈ B.cells))
      (i : Fin a), (A.zeta ∘ Fin.castSucc) i < q →
      ∃ i' : Fin b, (i' : ℤ) = i - w.1 ∧ (B.xi ∘ Fin.succ) i' = (A.xi ∘ Fin.succ) i ∧
        (B.zeta ∘ Fin.castSucc) i' = (A.zeta ∘ Fin.castSucc) i := by
    intro a b A B w hw cutA hwin i hi
    simp only [Function.comp_apply] at hi ⊢
    obtain ⟨r0, e0, z0, -⟩ := row_match A B w hw hwin i.castSucc hi
    have hlt : A.zeta i.succ < A.zeta i.castSucc := A.zeta_strictAnti (Fin.castSucc_lt_succ)
    have hxq : A.xi i.succ < q := by have := (cutA i).2 (by omega); omega
    obtain ⟨r1, e1, -, x1⟩ := row_match A B w hw hwin i.succ (by omega)
    have x1' := x1 hxq
    have hr0 : (r0 : ℕ) < b := by
      have := r1.2
      simp only [Fin.val_succ, Fin.val_castSucc] at e0 e1
      omega
    refine ⟨⟨r0, hr0⟩, ?_, ?_, ?_⟩
    · simpa using (by simpa using e0 : ((r0 : ℕ) : ℤ) = i - w.1)
    · have : (⟨r0, hr0⟩ : Fin b).succ = r1 := by
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_castSucc] at e0 e1
        simp only [Fin.val_succ]
        omega
      rw [this, x1']
    · have : (⟨r0, hr0⟩ : Fin b).castSucc = r0 := Fin.ext rfl
      rw [this, z0]
  have hI : StrictAnti (A.xi ∘ Fin.succ) := fun a b h =>
    A.xi_strictAnti (Fin.succ_lt_succ_iff.2 h)
  have hC : StrictAnti (A.zeta ∘ Fin.castSucc) := fun a b h =>
    A.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h)
  have hI' : StrictAnti (B.xi ∘ Fin.succ) := fun a b h =>
    B.xi_strictAnti (Fin.succ_lt_succ_iff.2 h)
  have hC' : StrictAnti (B.zeta ∘ Fin.castSucc) := fun a b h =>
    B.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h)
  have hwin' : ∀ x : ℤ × ℤ, content x ≤ (q : ℤ) - 1 → (x ∈ B.cells ↔ x - (-w) ∈ A.cells) := by
    intro x hx
    have hcw : content w = 0 := by simp only [SkewGluing.content]; omega
    have := hwin (x - (-w)) (by rw [sub_neg_eq_add, content_add, hcw]; omega)
    rw [sub_neg_eq_add, add_sub_cancel_right] at this
    rw [sub_neg_eq_add]
    exact this.symm
  have hw2 : (-w).2 = (-w).1 := by simp [hw]
  have hcongr : winR (A.xi ∘ Fin.succ) (A.zeta ∘ Fin.castSucc) q =
      winR (B.xi ∘ Fin.succ) (B.zeta ∘ Fin.castSucc) q := by
    refine winR_congr hC hC' (-w.1) (fun i hi => ?_) (fun i' hi' => ?_)
    · obtain ⟨i', e1, e2, e3⟩ := lm A B w hw cutA hwin i hi
      exact ⟨i', by omega, e2, e3⟩
    · obtain ⟨i, e1, e2, e3⟩ := lm B A (-w) hw2 cutB hwin' i' hi'
      refine ⟨i, ?_, e2.symm, e3.symm⟩
      simp only [Prod.fst_neg] at e1
      omega
  exact (mk A cutA).trans (by rw [hcongr]; exact (mk B cutB).symm)

/-- The upper coframe of a profile is the lower coframe of its rotation. -/
theorem upC_eq_lowC_rotate {n : ℕ} (P : Profile n) : upC P = lowC P.rotate := by
  unfold upC lowC
  rw [srcL_eq_srcR_rev]
  congr 1
  · funext i
    simp only [Function.comp_apply, Profile.xi_rotate, Fin.rev_succ]
  · funext j
    simp only [Function.comp_apply, Profile.zeta_rotate, Fin.rev_castSucc]

/-- **Coframes with the same last window cells agree modulo `z^q`.**  Two profiles with the
same cells on the last `q` diagonals up to a translation `w` whose content is the difference of
the top labels, both with the rows and columns above `ξ_0 - q` matched (label height one at
`ξ_0 - q`), have upper endpoint coframes agreeing modulo `z^q`. -/
theorem upC_truncEq_of_window {a b q : ℕ} (A : Profile a) (B : Profile b) (hq : 0 < q)
    (w : ℤ × ℤ) (hw : w.2 - w.1 = A.xi 0 - B.xi 0)
    (cutA : ∀ i : Fin a, A.xi i.succ ≤ A.xi 0 - q ↔ A.zeta i.castSucc ≤ A.xi 0 - q)
    (cutB : ∀ i : Fin b, B.xi i.succ ≤ B.xi 0 - q ↔ B.zeta i.castSucc ≤ B.xi 0 - q)
    (hwin : ∀ x : ℤ × ℤ, A.xi 0 - q ≤ content x → (x ∈ A.cells ↔ x - w ∈ B.cells)) :
    TruncEq q (upC A) (upC B) := by
  rw [upC_eq_lowC_rotate, upC_eq_lowC_rotate]
  set tA : ℤ × ℤ := ((a : ℤ), A.xi 0 + a - 1) with htA
  set tB : ℤ × ℤ := ((b : ℤ), B.xi 0 + b - 1) with htB
  refine lowC_truncEq_of_window A.rotate B.rotate hq (tA - tB - w) ?_ ?_ ?_ ?_
  · simp only [htA, htB, Prod.fst_sub, Prod.snd_sub]
    omega
  · intro i
    rw [Profile.xi_rotate, Profile.zeta_rotate, Fin.rev_succ, Fin.rev_castSucc]
    have := cutA i.rev
    omega
  · intro i
    rw [Profile.xi_rotate, Profile.zeta_rotate, Fin.rev_succ, Fin.rev_castSucc]
    have := cutB i.rev
    omega
  · intro x hx
    rw [Profile.cells_rotate, Profile.cells_rotate, mem_translate, mem_translate, mem_rotate,
      mem_rotate]
    have e : -(x - (tA - tB - w) - tB) = -(x - tA) - w := by abel
    rw [e]
    refine hwin _ ?_
    simp only [SkewGluing.content, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub] at hx ⊢
    omega

end SkewRibbonPeriod
