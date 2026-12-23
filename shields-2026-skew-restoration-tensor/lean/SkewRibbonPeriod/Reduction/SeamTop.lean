-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/SeamTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/SeamTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/SeamTop.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.SeamSource

/-!
# The top-degree matrix splits into blocks and the seam block

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant", `eq:marked-floor`,
`eq:weighted-seam-ribbon`): "Group marked residues `≤ u` and private residues `> u`.  The
marked-to-private block is zero, and the private block is band triangular with its actual diagonal
blocks ... Keep only `x_j = h_{jg+u}` among the high variables, while keeping every low variable
physical.  Across different bands the only remaining port has row residue `u` and column residue
`0` ... Expansion of the ordered block inverse gives the entire polynomial" `W_L(x; q)`.

Natural beta lists `ρ` (rows), `κ` (columns) with the heights of `𝒫(g, u)` (`SeamHeights`) and a
port row `a g + u` and port column `a g` in each internal band `1 ≤ a < L`:

* `window_quot`: the betas of one window share their quotient, so a diagonal block is the image
  of a Jacobi–Trudi block under `portPsi`, free of the high variables (`topE_block_map`);
* `seam_internal`: the rows of fine label `L + 3 + a` and their paired columns are the betas of
  `[a g, a g + u]`;
* `top_seam_split`: the determinant of the top-degree matrix `(topE (ρ i) (κ j))` is a nonzero
  `x`-free factor times `W_L(x; q)`, the port of band `a` being the inverse entry of a
  Jacobi–Trudi block whose rows and columns are the betas of `[a g, a g + u]`, and satisfying
  `s q = ∂_{h_u} s` for that block's determinant `s`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Finset MvPolynomial SkewJacobiNegative Matrix

/-- The quotient of the betas of a window. -/
def winQ (L c : ℕ) : ℕ :=
  if c < L then L - 1 - c else if c = L then 0 else if c = L + 2 then L else c - (L + 3)

/-- **The betas of one window share their quotient.** -/
theorem window_quot {g u L c : ℕ} (hu : u < g) (hL : 0 < L) (hc : HasWin L c) {v : ℕ}
    (hv : winLo g u L c < v ∧ v ≤ winHi g u L c) : v / g = winQ L c := by
  have hg : 0 < g := by omega
  obtain ⟨hc1, hc3, hc5⟩ := hc
  refine Nat.div_eq_of_lt_le ?_ ?_
  all_goals
    unfold winLo winHi at hv
    unfold winQ
    split_ifs at hv ⊢ with h1 h2 h3
  · have e : (L - 1 - c + 1) * g = (L - 1 - c) * g + g := by ring
    omega
  · omega
  · omega
  · omega
  · have e : (L - 1 - c + 1) * g = (L - 1 - c) * g + g := by ring
    rw [e] at hv; omega
  · simp; omega
  · rw [Nat.succ_mul]; omega
  · rw [Nat.succ_mul]; omega

theorem nat_sub_lt_of_quot {g β γ : ℕ} (hg : 0 < g) (h : β / g = γ / g) :
    ((β : ℤ) - γ) < g := by
  have h1 := Nat.div_add_mod β g
  have h2 := Nat.div_add_mod γ g
  have h3 := Nat.mod_lt β hg
  rw [h] at h1
  have : (β : ℤ) = g * (γ / g : ℕ) + (β % g : ℕ) := by exact_mod_cast h1.symm
  have : (γ : ℤ) = g * (γ / g : ℕ) + (γ % g : ℕ) := by exact_mod_cast h2.symm
  omega

/-- **A block of betas sharing their quotient is a Jacobi–Trudi block under `portPsi`.** -/
theorem topE_block_map {g u : ℕ} (hg : 0 < g) {T : Type*} [Fintype T] [DecidableEq T]
    (rr cc : T → ℕ) (hq : ∀ t s, rr t / g = cc s / g) :
    (Matrix.of fun t s => topE g u portLo portX (rr t) (cc s)) =
      (jtMat (fun t => (rr t : ℤ)) (fun s => (cc s : ℤ))).map portPsi := by
  ext t s
  rw [of_apply, topE_same_quot u portLo portX (hq t s),
    evalHn_complete_low (nat_sub_lt_of_quot hg (hq t s))]
  rfl

/-- `portPsi` factors through the ports' field. -/
theorem portPsi_eq (f : Lambda) :
    portPsi f = (portEmb.comp (MvPolynomial.C : PortField →+* PortPoly))
      (algebraMap Lambda PortField f) := rfl

theorem algebraMap_portField_injective : Function.Injective (algebraMap Lambda PortField) :=
  IsFractionRing.injective Lambda PortField

section Abstract

variable {m : ℕ} {ρ κ : Fin m → ℕ} {g u L : ℕ}

/-- The fine label of a seam row bounds its band. -/
theorem fineR_lt {g u L : ℕ} (v : ℕ) (hL : 0 < L) : fineR g u L v < 2 * L + 3 := by
  have := labR_lt g u L v
  unfold fineR
  by_cases h1 : labR g u L v = L + 1
  · rw [if_pos h1]
    by_cases h2 : v / g < L
    · rw [if_pos h2]; omega
    · rw [if_neg h2]; omega
  · rw [if_neg h1]; omega

/-- **A row of fine label at least `L + 4` is an internal marked beta, and so is its column.** -/
theorem seam_internal (h : SeamHeights ρ κ g u L) {e : Fin m ≃ Fin m}
    (he : ∀ i, fineC g u L (κ (e i)) = fineR g u L (ρ i)) {i : Fin m}
    (hi : L + 4 ≤ fineR g u L (ρ i)) :
    1 ≤ fineR g u L (ρ i) - (L + 3) ∧ fineR g u L (ρ i) - (L + 3) < L ∧
      (fineR g u L (ρ i) - (L + 3)) * g ≤ ρ i ∧ ρ i ≤ (fineR g u L (ρ i) - (L + 3)) * g + u ∧
      (fineR g u L (ρ i) - (L + 3)) * g ≤ κ (e i) ∧
        κ (e i) ≤ (fineR g u L (ρ i) - (L + 3)) * g + u := by
  have hlt := fineR_lt (g := g) (u := u) (ρ i) h.hL
  set c := fineR g u L (ρ i) with hc
  have hw : HasWin L c := ⟨by omega, by omega, hlt⟩
  obtain ⟨hR, hC⟩ := fine_window h.hu h.hu2 h.hL hw
  have r1 := (hR _ (h.ρpos i) (h.ρle i)).mp rfl
  have r2 := (hC _ (h.κlt (e i))).mp (he i)
  have hlo : winLo g u L c = (c - (L + 3)) * g - 1 := by
    unfold winLo; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hhi : winHi g u L c = (c - (L + 3)) * g + u := by
    unfold winHi; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [hlo, hhi] at r1 r2
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **An internal marked beta has the fine label of its band.** -/
theorem fine_of_internal (h : SeamHeights ρ κ g u L) {a v : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : a * g ≤ v) (h2 : v ≤ a * g + u) :
    fineR g u L v = L + 3 + a ∧ (v < L * g + u → fineC g u L v = L + 3 + a) := by
  have hw : HasWin L (L + 3 + a) := ⟨by omega, by omega, by omega⟩
  obtain ⟨hR, hC⟩ := fine_window h.hu h.hu2 h.hL hw
  have hg : 0 < g := by have := h.hu; omega
  have hag : g ≤ a * g := Nat.le_mul_of_pos_left g (by omega)
  have haLg : a * g + g ≤ L * g := by
    have := Nat.mul_le_mul_right g haL; rwa [Nat.succ_mul] at this
  have hlo : winLo g u L (L + 3 + a) = a * g - 1 := by
    unfold winLo; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 2; omega
  have hhi : winHi g u L (L + 3 + a) = a * g + u := by
    unfold winHi; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 2; omega
  refine ⟨(hR v (by omega) (by have := h.hu; omega)).mpr ?_, fun hv => (hC v hv).mpr ?_⟩ <;>
    rw [hlo, hhi] <;> omega

end Abstract

end SkewRibbonPeriod
