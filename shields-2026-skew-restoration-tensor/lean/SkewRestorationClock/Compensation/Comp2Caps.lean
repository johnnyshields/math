/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2Caps.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Compensation.Comp2TwoFrames
import SkewRestorationClock.Compensation.Comp2InitialSums
import SkewRestorationClock.Operators.HeadBlocks
import SkewRestorationClock.Compensation.Comp2Between

/-!
# The cap identification and `eq:two-frames`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`): "each neutral agrees with its initial off the first row and with its terminal on
`R_0`", and «The end inclusions for ribbon outers» (`lem:include`): "Its projection thus agrees with
the initial one modulo the first row and, by reflection, with the terminal one on `R_0`."

* `InitialCap I N`: the neutral head `N` agrees with the initial head `I` off the first row.
* `initialCap_of_include`: for padded inverses `LA` (the initial head board, `0 ∉ CA`) and `LB` (the
  neutral head board) of `M_H` on `Fin (w + 1)` with the inclusions of `lem:include`
  (`IA ⊆ IB`, `CB ⊆ insert 0 CA`) and a common gauge `U`, the heads `projOpOf LA H U` and
  `projOpOf LB H U` satisfy `InitialCap`: `lem_include` gives the difference `e f`.
* `adj_first_row_kills`: an operator supported on the first row has adjoint killing `R_0`.
* `two_frames_of_caps`: with the neutral turned choices `B = A^*`, `B' = A'^*`, the common initial
  sums and the four `InitialCap`s, `A + B - A' - B' = α E_0`.  The terminal agreements of
  `two_frames` follow by reflection.

The statement that the neutral heads through `K` and `E` carry the inclusions of `lem:include` against
the initial heads of the mate and the source is the cap identification: the board-level input.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

/-- The neutral head agrees with the initial head off the first row. -/
def InitialCap {K : Type*} [Field K] {w : ℕ} (I N : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : Prop :=
  ∀ i j, i ≠ 0 → N i j = I i j

/-- **`InitialCap` from `lem:include`.** -/
theorem initialCap_of_include {K : Type*} [Field K] {w : ℕ} {H : K⟦X⟧}
    {LA LB : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {CA IA CB IB : Finset (Fin (w + 1))}
    (hA : IsPaddedInverse (mulMat w H) LA CA IA) (hB : IsPaddedInverse (mulMat w H) LB CB IB)
    (hI : IA ⊆ IB) (hC : CB ⊆ insert 0 CA) (h0 : 0 ∉ CA) :
    InitialCap (projOpOf LA H (unitU w LA H)) (projOpOf LB H (unitU w LA H)) := by
  intro i j hi
  have h := congrFun (congrFun (lem_include hA hB hI hC h0) i) j
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at h
  have : (coeffVec w (1 : K⟦X⟧)) i = 0 := by
    simp only [coeffVec_apply, coeff_one]
    rw [if_neg]
    intro h'
    exact hi (Fin.ext (by simpa using h'))
  rw [this, zero_mul] at h
  exact sub_eq_zero.mp h

/-- **An operator supported on the first row has adjoint killing `R_0`.** -/
theorem adj_first_row_kills {K : Type*} [Field K] {w : ℕ} (W : K⟦X⟧)
    (Δ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hΔ : ∀ i j, i ≠ 0 → Δ i j = 0)
    (x : Fin (w + 1) → K) (hx : rhoRow w W ⬝ᵥ x = 0) : adj (gram w W) Δ *ᵥ x = 0 := by
  unfold adj
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h : (Δ.transpose *ᵥ (gram w W *ᵥ x)) = 0 := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = 0
    · subst hi
      have : (∑ j, gram w W 0 j * x j) = rhoRow w W ⬝ᵥ x := by
        simp only [dotProduct, rhoRow_eq_gram]
      rw [this, hx, mul_zero]
    · rw [hΔ i k hi, zero_mul]
  rw [h, Matrix.mulVec_zero]

/-- **`eq:two-frames` from the caps.**  `B = A^*`, `B' = A'^*` (the turned neutral choices), the
common initial sums `I + J = I' + J'` and the four initial caps give `A + B - A' - B' = α E_0`. -/
theorem two_frames_of_caps {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (A B A' B' I J I' J' : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hBA : B = adj (gram w W) A) (hBA' : B' = adj (gram w W) A')
    (hsum : I + J = I' + J')
    (cA : InitialCap I A) (cB : InitialCap J B) (cA' : InitialCap I' A') (cB' : InitialCap J' B') :
    ∃ α : K, A + B - A' - B' = α • E0 w W := by
  have hG := isUnit_det_gram (w := w) hW
  have hs := gram_symm (w := w) W
  have term : ∀ (N M : Matrix (Fin (w + 1)) (Fin (w + 1)) K), M = adj (gram w W) N →
      ∀ P, InitialCap P M → ∀ x, rhoRow w W ⬝ᵥ x = 0 → N *ᵥ x = adj (gram w W) P *ᵥ x := by
    intro N M hM P hP x hx
    have h1 : N = adj (gram w W) M := by rw [hM, adj_adj hG hs]
    have h2 : adj (gram w W) (M - P) *ᵥ x = 0 :=
      adj_first_row_kills W (M - P) (fun i j hi => by
        simp only [Matrix.sub_apply, hP i j hi, sub_self]) x hx
    rw [adj_sub, Matrix.sub_mulVec, sub_eq_zero] at h2
    rw [h1]; exact h2
  exact two_frames hW A B A' B' I J I' J' hsum cA cB cA' cB'
    (term A B hBA J cB) (term B A (by rw [hBA, adj_adj hG hs]) I cA)
    (term A' B' hBA' J' cB') (term B' A' (by rw [hBA', adj_adj hG hs]) I' cA')

/-- **The inclusions of `lem:include` from the sandwich of the lists.**  If the raw lists of the head
`(IB, CB)` lie between the initial cap `(IA, insert 0 CA)` (column `0` restored) and any terminal
cap, then `IA ⊆ IB` and `CB ⊆ insert 0 CA`. -/
theorem incl_of_betweenCaps {w : ℕ} {IA CA IB CB : Finset (Fin (w + 1))} {T : Finset ℕ × Finset ℕ}
    (h : BetweenCaps (IA.image Fin.val, insert 0 (CA.image Fin.val)) T
      (IB.image Fin.val, CB.image Fin.val)) : IA ⊆ IB ∧ CB ⊆ insert 0 CA := by
  obtain ⟨h1, -, -, h4⟩ := h
  constructor
  · exact (Finset.image_subset_image_iff Fin.val_injective).mp h1
  · intro c hc
    have := h4 (Finset.mem_image_of_mem Fin.val hc)
    simp only [Finset.mem_insert, Finset.mem_image] at this ⊢
    rcases this with h0 | ⟨c', hc', hcc⟩
    · left; exact Fin.ext (by simpa using h0)
    · right; rwa [← Fin.val_injective hcc]

/-- **Translation of the neutral head** (statement only): the neutral heads of a strip at the windows
`a p` and `a' p`, `1 ≤ a, a' < N`, coincide.  Its proof needs the cuts of the strip's padded inverse at
`a p`, `a p + w + 1` (`Strip.isCut_row_priv`, `isCut_row_head`), equal window selections (the words of
the composite at `a p + r` and `a' p + r` agree: nonslot residues repeat, the slot residues read the
port bits `x_a = y_a = 0` of the row outer), and the uniqueness of the padded inverse of the local
square.  It is not an input of `free_action_final`. -/
def NeutralTranslate {w : ℕ} (N N' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) : Prop :=
  ∀ i j, N i j = N' i j

/-- **The cap identification** (statement only): the initial head `I` of an original (through the
inner `K`, resp. `E`) agrees with the neutral head `N` off the first row, and its terminal head `T`
agrees with `N` on `R_0`.  `initialCap_of_include` proves the first from the inclusions of
`lem:include`; the second follows from the first for the turned reading
(`two_frames_of_caps`). -/
def CapIdentification {K : Type*} [Field K] {w : ℕ} (W : K⟦X⟧)
    (I T N : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : Prop :=
  InitialCap I N ∧ ∀ x, rhoRow w W ⬝ᵥ x = 0 → T *ᵥ x = N *ᵥ x

end SkewRestorationClock.Compensation
