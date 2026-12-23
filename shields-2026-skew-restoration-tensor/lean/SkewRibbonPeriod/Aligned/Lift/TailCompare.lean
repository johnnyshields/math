-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/TailCompare.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/TailCompare.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/TailCompare.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.CapSplit
import SkewRibbonPeriod.Aligned.Conormal.LinkTrunc

/-!
# Endpoint coframes agree modulo `z^q` when they share a window

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "The left
endpoint numerator retains the upper source window and the lower window of `G_1`", and likewise
for the consecutive and right endpoint numerators.

Two lists sharing a final stretch, with every column before it above the period and the rows of the
stretch below every column before it, have lower coframes agreeing below `z^q`
(`srcR_truncEq_common_suffix`).  The upper coframe is the lower coframe of the reflected lists, so
two lists whose reflections share a final stretch, equivalently whose first rows share a stretch
read from the top, have upper coframes agreeing below `z^q`
(`srcL_truncEq_common_prefix`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Polynomial Response

theorem srcR_congr_fin {a b : ℕ} (h : a = b) {I C : Fin a → ℤ} {I' C' : Fin b → ℤ}
    (hI : ∀ i : Fin a, I i = I' (Fin.cast h i)) (hC : ∀ i : Fin a, C i = C' (Fin.cast h i)) :
    srcR I C = srcR I' C' := by
  subst h
  have h1 : I = I' := funext fun i => by simpa using hI i
  have h2 : C = C' := funext fun i => by simpa using hC i
  rw [h1, h2]

/-- **Lower coframes with a common final stretch agree modulo `z^q`.** -/
theorem srcR_truncEq_common_suffix {q r r' m : ℕ} {I C : Fin r → ℤ} {I' C' : Fin r' → ℤ}
    (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
    (hI' : StrictAnti I') (hC' : StrictAnti C') (hle' : ∀ i, C' i ≤ I' i)
    (hpos' : ∀ j, 0 < C' j) (hm : m ≤ r) (hm' : m ≤ r')
    (hsuf : ∀ i (hi : i < m), I ⟨r - m + i, by omega⟩ = I' ⟨r' - m + i, by omega⟩ ∧
      C ⟨r - m + i, by omega⟩ = C' ⟨r' - m + i, by omega⟩)
    (hsep : SeparatedAt I C (r - m)) (hsep' : SeparatedAt I' C' (r' - m))
    (hhigh : ∀ j : Fin r, (j : ℕ) < r - m → (q : ℤ) ≤ C j)
    (hhigh' : ∀ j : Fin r', (j : ℕ) < r' - m → (q : ℤ) ≤ C' j) :
    TruncEq q (srcR I C) (srcR I' C') := by
  intro t ht
  have e1 := srcR_coeff_tail hI hC hle hpos (k := r - m) (by omega) hsep (c := (q : ℤ) - 1)
    (fun j hj => by
      by_contra hlt
      have := hhigh j (by omega)
      omega) (t := t) (by omega)
  have e2 := srcR_coeff_tail hI' hC' hle' hpos' (k := r' - m) (by omega) hsep' (c := (q : ℤ) - 1)
    (fun j hj => by
      by_contra hlt
      have := hhigh' j (by omega)
      omega) (t := t) (by omega)
  have hlen : r - (r - m) = r' - (r' - m) := by omega
  have e3 : srcR (I ∘ tailIdx r (r - m) (by omega)) (C ∘ tailIdx r (r - m) (by omega)) =
      srcR (I' ∘ tailIdx r' (r' - m) (by omega)) (C' ∘ tailIdx r' (r' - m) (by omega)) := by
    refine srcR_congr_fin hlen (fun i => ?_) (fun i => ?_)
    · have := (hsuf i (by omega)).1
      simp only [Function.comp_apply, tailIdx, Fin.val_cast]
      exact (congrArg I (Fin.ext (by simp only; omega))).trans
        (this.trans (congrArg I' (Fin.ext (by simp only; omega))))
    · have := (hsuf i (by omega)).2
      simp only [Function.comp_apply, tailIdx, Fin.val_cast]
      exact (congrArg C (Fin.ext (by simp only; omega))).trans
        (this.trans (congrArg C' (Fin.ext (by simp only; omega))))
  rw [e1, e2, e3]

/-- **Upper coframes with a common initial stretch agree modulo `z^q`.**  The lists share their
first `m` entries as seen from the top: `N - C_i = N' - C'_i` and `N - I_i = N' - I'_i`. -/
theorem srcL_truncEq_common_prefix {q r r' m : ℕ} {I C : Fin r → ℤ} {N : ℤ}
    {I' C' : Fin r' → ℤ} {N' : ℤ} (hI : StrictAnti I) (hC : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hIN : ∀ i, I i < N)
    (hI' : StrictAnti I') (hC' : StrictAnti C') (hle' : ∀ i, C' i ≤ I' i) (hIN' : ∀ i, I' i < N')
    (hm : m ≤ r) (hm' : m ≤ r')
    (hpre : ∀ i (hi : i < m), N - C ⟨i, by omega⟩ = N' - C' ⟨i, by omega⟩ ∧
      N - I ⟨i, by omega⟩ = N' - I' ⟨i, by omega⟩)
    (hsep : SeparatedAt I C m) (hsep' : SeparatedAt I' C' m)
    (hhigh : ∀ i : Fin r, m ≤ (i : ℕ) → (q : ℤ) ≤ N - I i)
    (hhigh' : ∀ i : Fin r', m ≤ (i : ℕ) → (q : ℤ) ≤ N' - I' i) :
    TruncEq q (srcL I C N) (srcL I' C' N') := by
  rw [srcL_eq_srcR_rev, srcL_eq_srcR_rev]
  refine srcR_truncEq_common_suffix (m := m) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm hm' ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    have : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.2 hij
    have := hC this
    beta_reduce
    omega
  · intro i j hij
    have : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.2 hij
    have := hI this
    beta_reduce
    omega
  · intro i
    have := hle (Fin.rev i)
    beta_reduce
    omega
  · intro j
    have := hIN (Fin.rev j)
    beta_reduce
    omega
  · intro i j hij
    have : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.2 hij
    have := hC' this
    beta_reduce
    omega
  · intro i j hij
    have : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.2 hij
    have := hI' this
    beta_reduce
    omega
  · intro i
    have := hle' (Fin.rev i)
    beta_reduce
    omega
  · intro j
    have := hIN' (Fin.rev j)
    beta_reduce
    omega
  · intro i hi
    have h := hpre (m - 1 - i) (by omega)
    have e1 : (Fin.rev (⟨r - m + i, by omega⟩ : Fin r) : ℕ) = m - 1 - i := by
      simp only [Fin.val_rev]; omega
    have e2 : (Fin.rev (⟨r' - m + i, by omega⟩ : Fin r') : ℕ) = m - 1 - i := by
      simp only [Fin.val_rev]; omega
    constructor
    · show N - C (Fin.rev _) = N' - C' (Fin.rev _)
      have a1 : Fin.rev (⟨r - m + i, by omega⟩ : Fin r) = ⟨m - 1 - i, by omega⟩ := Fin.ext e1
      have a2 : Fin.rev (⟨r' - m + i, by omega⟩ : Fin r') = ⟨m - 1 - i, by omega⟩ := Fin.ext e2
      rw [a1, a2]; exact h.1
    · show N - I (Fin.rev _) = N' - I' (Fin.rev _)
      have a1 : Fin.rev (⟨r - m + i, by omega⟩ : Fin r) = ⟨m - 1 - i, by omega⟩ := Fin.ext e1
      have a2 : Fin.rev (⟨r' - m + i, by omega⟩ : Fin r') = ⟨m - 1 - i, by omega⟩ := Fin.ext e2
      rw [a1, a2]; exact h.2
  · intro i j hj hi
    have h1 := hsep (Fin.rev j) (Fin.rev i) (by simp only [Fin.val_rev]; omega)
      (by simp only [Fin.val_rev]; omega)
    beta_reduce
    omega
  · intro i j hj hi
    have h1 := hsep' (Fin.rev j) (Fin.rev i) (by simp only [Fin.val_rev]; omega)
      (by simp only [Fin.val_rev]; omega)
    beta_reduce
    omega
  · intro j hj
    have := hhigh (Fin.rev j) (by simp only [Fin.val_rev]; omega)
    simpa using this
  · intro j hj
    have := hhigh' (Fin.rev j) (by simp only [Fin.val_rev]; omega)
    simpa using this

end SkewRibbonPeriod

namespace SkewRibbonPeriod

open Polynomial Response SkewGluing

/-- The lower endpoint coframe of a profile. -/
noncomputable abbrev lowC {n : ℕ} (P : Profile n) : LamK[X] :=
  srcR (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)

/-- The upper endpoint coframe of a profile. -/
noncomputable abbrev upC {n : ℕ} (P : Profile n) : LamK[X] :=
  srcL (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)

theorem proper_zeta_pos {n : ℕ} (P : Profile n) (j : Fin n) : 0 < P.zeta j.castSucc := by
  have h1 := P.zeta_strictAnti (Fin.castSucc_lt_last j)
  rw [P.zeta_last] at h1
  exact h1

/-- **Lower coframes of profiles sharing a final stretch agree modulo `z^q`.** -/
theorem lowC_truncEq_of_suffix {q a b m : ℕ} (A : Profile a) (B : Profile b) (hm : m ≤ a)
    (hm' : m ≤ b)
    (hsuf : ∀ i (hi : i < m), A.xi ⟨a - m + i + 1, by omega⟩ = B.xi ⟨b - m + i + 1, by omega⟩ ∧
      A.zeta ⟨a - m + i, by omega⟩ = B.zeta ⟨b - m + i, by omega⟩)
    (hsepA : SeparatedAt (A.xi ∘ Fin.succ) (A.zeta ∘ Fin.castSucc) (a - m))
    (hsepB : SeparatedAt (B.xi ∘ Fin.succ) (B.zeta ∘ Fin.castSucc) (b - m))
    (hhA : ∀ j : Fin a, (j : ℕ) < a - m → (q : ℤ) ≤ A.zeta j.castSucc)
    (hhB : ∀ j : Fin b, (j : ℕ) < b - m → (q : ℤ) ≤ B.zeta j.castSucc) :
    TruncEq q (lowC A) (lowC B) :=
  srcR_truncEq_common_suffix (m := m)
    (fun i j h => A.xi_strictAnti (Fin.succ_lt_succ_iff.2 h))
    (fun i j h => A.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h))
    (fun i => A.zeta_le_xi_succ i) (proper_zeta_pos A)
    (fun i j h => B.xi_strictAnti (Fin.succ_lt_succ_iff.2 h))
    (fun i j h => B.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h))
    (fun i => B.zeta_le_xi_succ i) (proper_zeta_pos B) hm hm' hsuf hsepA hsepB hhA hhB

/-- **Upper coframes of profiles sharing an initial stretch agree modulo `z^q`.** -/
theorem upC_truncEq_of_prefix {q a b m : ℕ} (A : Profile a) (B : Profile b) (hm : m ≤ a)
    (hm' : m ≤ b)
    (hpre : ∀ i (hi : i < m),
      A.xi 0 - A.zeta ⟨i, by omega⟩ = B.xi 0 - B.zeta ⟨i, by omega⟩ ∧
      A.xi 0 - A.xi ⟨i + 1, by omega⟩ = B.xi 0 - B.xi ⟨i + 1, by omega⟩)
    (hsepA : SeparatedAt (A.xi ∘ Fin.succ) (A.zeta ∘ Fin.castSucc) m)
    (hsepB : SeparatedAt (B.xi ∘ Fin.succ) (B.zeta ∘ Fin.castSucc) m)
    (hhA : ∀ i : Fin a, m ≤ (i : ℕ) → (q : ℤ) ≤ A.xi 0 - A.xi i.succ)
    (hhB : ∀ i : Fin b, m ≤ (i : ℕ) → (q : ℤ) ≤ B.xi 0 - B.xi i.succ) :
    TruncEq q (upC A) (upC B) :=
  srcL_truncEq_common_prefix (m := m)
    (fun i j h => A.xi_strictAnti (Fin.succ_lt_succ_iff.2 h))
    (fun i j h => A.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h))
    (fun i => A.zeta_le_xi_succ i) (fun i => A.xi_strictAnti (Fin.succ_pos i))
    (fun i j h => B.xi_strictAnti (Fin.succ_lt_succ_iff.2 h))
    (fun i j h => B.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h))
    (fun i => B.zeta_le_xi_succ i) (fun i => B.xi_strictAnti (Fin.succ_pos i)) hm hm' hpre hsepA
    hsepB hhA hhB

end SkewRibbonPeriod
