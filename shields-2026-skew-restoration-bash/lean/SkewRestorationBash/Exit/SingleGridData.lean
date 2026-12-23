/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleHeadCoeff
import SkewRestorationBash.Exit.SingleHprodRaws

/-!
# One end of the current grid

At one end the proper lists of the parent, in decreasing order, are a leading part, then the head's
full block shifted by the seam `N`, then the context's proper part.  The head block precedes the
context in decreasing order, so the pair (head, context) is the trailing block of the parent.
-/

namespace SkewRestorationBash

namespace HeadCoeff

open Matrix SkewGluing SkewRibbonPeriod.Response Hprod

/-- Reversing an appended list is appending the reversed lists in the other order. -/
theorem rev_append_apply {m n : ℕ} (f : Fin m → ℤ) (g : Fin n → ℤ) (i : Fin (n + m)) :
    Fin.append (g ∘ Fin.rev) (f ∘ Fin.rev) i =
      Fin.append f g (Fin.rev (Fin.cast (Nat.add_comm n m) i)) := by
  refine Fin.addCases (fun c => ?_) (fun d => ?_) i
  · have : Fin.rev (Fin.cast (Nat.add_comm n m) (Fin.castAdd m c)) = Fin.natAdd m (Fin.rev c) := by
      apply Fin.ext; simp [Fin.val_rev]; omega
    rw [this, Fin.append_left, Fin.append_right]; rfl
  · have : Fin.rev (Fin.cast (Nat.add_comm n m) (Fin.natAdd n d)) = Fin.castAdd n (Fin.rev d) := by
      apply Fin.ext; simp [Fin.val_rev]; omega
    rw [this, Fin.append_right, Fin.append_left]; rfl

/-- The lower coefficients of the forward coframe of a parent are those of its context, hence
involve only raws below the seam. -/
theorem mid_coeff {p k b : ℕ} (I C : Fin (p + (k + (b + 1))) → ℤ) (rK cK : Fin k → ℤ)
    (rB cB : Fin (b + 1) → ℤ) (N : ℤ)
    (hκ : (jtMatrix I C).det ≠ 0)
    (hκ₂ : (jtMatrix (fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i))
      fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)).det ≠ 0)
    (hz : ∀ (i : Fin (k + (b + 1))) (j : Fin p), I (Fin.natAdd p i) - C (Fin.castAdd _ j) < 0)
    (hI : (fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i)) = fun i =>
      (Fin.append rK fun i : Fin (b + 1) => N + rB i) (Fin.rev i))
    (hC' : (fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)) = fun i =>
      (Fin.append cK fun j : Fin (b + 1) => N + cB j) (Fin.rev i))
    (hrK : ∀ i, rK i < N) (hcK : ∀ i, 0 ≤ cK i) (hcB : ∀ j, 0 ≤ cB j)
    (hκK : (jtMatrix (fun i : Fin k => rK (Fin.rev i)) fun i : Fin k => cK (Fin.rev i)).det ≠ 0)
    (a : ℕ) (ha : (a : ℤ) < N) (hout : ∀ j : Fin p, a < (C (Fin.castAdd _ j)).toNat) :
    InVars (rawsBelow N.toNat) ((srcR I C).coeff a) := by
  rw [srcR_trailing_coeff I C hκ hκ₂ hz a hout]
  -- the trailing block, reindexed with the head's block leading
  let e : Fin (k + (b + 1)) ≃ Fin ((b + 1) + k) := finCongr (Nat.add_comm k (b + 1))
  let Ld : Fin ((b + 1) + k) → ℤ :=
    Fin.append ((fun i : Fin (b + 1) => N + rB i) ∘ Fin.rev) (rK ∘ Fin.rev)
  let Lc : Fin ((b + 1) + k) → ℤ :=
    Fin.append ((fun j : Fin (b + 1) => N + cB j) ∘ Fin.rev) (cK ∘ Fin.rev)
  have hLd : (fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i)) = fun i => Ld (e i) := by
    rw [hI]; funext i
    have := rev_append_apply rK (fun i : Fin (b + 1) => N + rB i) (e i)
    simpa [Ld, e] using this.symm
  have hLc : (fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)) = fun i => Lc (e i) := by
    rw [hC']; funext i
    have := rev_append_apply cK (fun j : Fin (b + 1) => N + cB j) (e i)
    simpa [Lc, e] using this.symm
  have hjt : (jtMatrix (fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i))
      fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)) = (jtMatrix Ld Lc).submatrix e e := by
    rw [hLd, hLc]; ext i j; simp [jtMatrix]
  have hκ' : (jtMatrix Ld Lc).det ≠ 0 := by
    rw [hjt, Matrix.det_submatrix_equiv_self] at hκ₂; exact hκ₂
  have hLdr : ∀ i : Fin k, Ld (Fin.natAdd (b + 1) i) = rK (Fin.rev i) := fun i => by
    simp [Ld, Fin.append_right]
  have hLcr : ∀ i : Fin k, Lc (Fin.natAdd (b + 1) i) = cK (Fin.rev i) := fun i => by
    simp [Lc, Fin.append_right]
  have hLdl : ∀ j : Fin (b + 1), Ld (Fin.castAdd k j) = N + rB (Fin.rev j) := fun j => by
    simp [Ld, Fin.append_left]
  have hLcl : ∀ j : Fin (b + 1), Lc (Fin.castAdd k j) = N + cB (Fin.rev j) := fun j => by
    simp [Lc, Fin.append_left]
  rw [hLd, hLc, srcR_equiv e Ld Lc]
  rw [srcR_trailing_coeff Ld Lc hκ'
    (by
      have : (fun i : Fin k => Ld (Fin.natAdd (b + 1) i)) = fun i : Fin k => rK (Fin.rev i) :=
        funext hLdr
      have h2 : (fun i : Fin k => Lc (Fin.natAdd (b + 1) i)) = fun i : Fin k => cK (Fin.rev i) :=
        funext hLcr
      rw [this, h2]; exact hκK)
    (fun i j => by
      rw [hLdr i, hLcl j]
      have := hrK (Fin.rev i); have := hcB (Fin.rev j); omega) a
    (fun j => by
      rw [hLcl j]
      have := hcB (Fin.rev j); omega)]
  have h1 : (fun i : Fin k => Ld (Fin.natAdd (b + 1) i)) = fun i : Fin k => rK (Fin.rev i) :=
    funext hLdr
  have h2 : (fun i : Fin k => Lc (Fin.natAdd (b + 1) i)) = fun i : Fin k => cK (Fin.rev i) :=
    funext hLcr
  rw [h1, h2]
  exact srcR_coeff_below _ _ N.toNat hκK (fun i => by have := hrK (Fin.rev i); omega)
    (fun i => hcK (Fin.rev i)) a

/-- One end of the current grid: the parent's decreasing proper lists `I`, `C` have, after `p`
leading entries, the head's full block shifted by the seam `N` and then the context's proper part
as their trailing block, with every trailing row below every leading column. -/
structure GridEnd {p k b : ℕ} (I C : Fin (p + (k + (b + 1))) → ℤ) (rK cK : Fin k → ℤ)
    (rB cB : Fin (b + 1) → ℤ) (N : ℤ) : Prop where
  C_inj : Function.Injective C
  C_pos : ∀ j, 0 < C j
  det_whole : (jtMatrix I C).det ≠ 0
  det_trailing : (jtMatrix (fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i))
    fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)).det ≠ 0
  sep : ∀ (i : Fin (k + (b + 1))) (j : Fin p), I (Fin.natAdd p i) - C (Fin.castAdd _ j) < 0
  rows : (fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i)) = fun i =>
    (Fin.append rK fun i : Fin (b + 1) => N + rB i) (Fin.rev i)
  cols : (fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)) = fun i =>
    (Fin.append cK fun j : Fin (b + 1) => N + cB j) (Fin.rev i)
  rK_lt : ∀ i, rK i < N
  cK_nonneg : ∀ i, 0 ≤ cK i
  cB_nonneg : ∀ j, 0 ≤ cB j
  det_context : (jtMatrix (fun i : Fin k => rK (Fin.rev i)) fun i : Fin k => cK (Fin.rev i)).det ≠ 0

/-- The lower coefficients of the forward coframe of an end are quotients of polynomials in the
raws below the seam. -/
theorem GridEnd.mid_inVars {p k b : ℕ} {I C : Fin (p + (k + (b + 1))) → ℤ} {rK cK : Fin k → ℤ}
    {rB cB : Fin (b + 1) → ℤ} {N : ℤ} (g : GridEnd I C rK cK rB cB N) (a : ℕ) (ha : (a : ℤ) < N)
    (hout : ∀ j : Fin p, a < (C (Fin.castAdd _ j)).toNat) :
    InVars (rawsBelow N.toNat) ((srcR I C).coeff a) :=
  mid_coeff I C rK cK rB cB N g.det_whole g.det_trailing g.sep g.rows g.cols g.rK_lt g.cK_nonneg
    g.cB_nonneg g.det_context a ha hout

open SkewCofactorIndependence SkewCoframeRigidity Bridge PeriodBand in
/-- The top coefficient of an end whose lists come from boards \(K\) and \(B\) is the response
\(\Psi_K(B)\) with the sign of the solve. -/
theorem GridEnd.top_coeff {p k b : ℕ} (B : BetaDiagram (b + 1)) (K : BetaDiagram (k + 1))
    (hB : IsNorm B) (hK : IsNorm K)
    {I C : Fin (p + (k + (b + 1))) → ℤ}
    (g : GridEnd I C (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1))
      (fun i : Fin (b + 1) => rowSeq B i) (fun j : Fin (b + 1) => colSeq B j) (K.row 0)) :
    (srcR I C).coeff (C (Fin.natAdd p (Fin.rev (Fin.natAdd k (0 : Fin (b + 1)))))).toNat =
      -((-1) ^ k * iota (splice B K hB hK).schur /
        (iota (rawMatrix hh (fun i : Fin k => rowSeq K i)
          (fun i : Fin k => colSeq K (i + 1))).det * iota B.schur)) :=
  forward_coeff_head B K hB hK
    (by
      have h := g.det_context
      have e : jtMatrix (fun i : Fin k => (fun i : Fin k => rowSeq K i) (Fin.rev i))
          (fun i : Fin k => (fun i : Fin k => colSeq K (i + 1)) (Fin.rev i)) =
          (rawMatrix hh (fun i : Fin k => rowSeq K i)
            (fun i : Fin k => colSeq K (i + 1))).submatrix Fin.rev Fin.rev := by
        ext i j; simp [jtMatrix, rawMatrix]
      rw [e] at h
      have h2 := Matrix.det_submatrix_equiv_self (Fin.revPerm (n := k)) (rawMatrix hh (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1)))
      exact fun h0 => h (h2.trans h0))
    I C g.C_inj g.C_pos g.det_whole g.det_trailing g.sep g.rows g.cols

/-- The leading columns lie above the seam. -/
theorem GridEnd.lead_gt {p k b : ℕ} {I C : Fin (p + (k + (b + 1))) → ℤ} {rK cK : Fin k → ℤ}
    {rB cB : Fin (b + 1) → ℤ} {N : ℤ} (g : GridEnd I C rK cK rB cB N)
    (hrB : ∀ j, 0 ≤ rB j) (j : Fin p) : N < C (Fin.castAdd _ j) := by
  have h1 := g.sep (Fin.rev (Fin.natAdd k (0 : Fin (b + 1)))) j
  have h2 := congrFun g.rows (Fin.rev (Fin.natAdd k (0 : Fin (b + 1))))
  rw [Fin.rev_rev, Fin.append_right] at h2
  have h3 := hrB 0
  omega

theorem GridEnd.mid_inVars' {p k b : ℕ} {I C : Fin (p + (k + (b + 1))) → ℤ} {rK cK : Fin k → ℤ}
    {rB cB : Fin (b + 1) → ℤ} {N : ℤ} (g : GridEnd I C rK cK rB cB N)
    (hrB : ∀ j, 0 ≤ rB j) (a : ℕ) (ha : (a : ℤ) < N) :
    InVars (rawsBelow N.toNat) ((srcR I C).coeff a) :=
  g.mid_inVars a ha (fun j => by have := g.lead_gt hrB j; omega)

end HeadCoeff

end SkewRestorationBash
