-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskSubst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskSubst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskSubst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTagOrd
import SkewRibbonRecognition.Completion.SourceReductionMaskOrd

/-!
# The kernel budget in the pivot coordinates

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): substituting the pivot coordinates `z_k(f)` of weight at most `k` into a polynomial of `Λ`
of pivot weight at most `c` gives a polynomial of `f`-weight at most `c` (`subst_zdeg`).  Applied to
the cleared restoration kernel of the actual source this is the statement in `f`-weights: the image
of `ℓ̃_x K_Q ũ_y` has weight at most `2 M + 2 X_x - 2 Y_y` (`e_kernelNum_subst_zdeg`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing SkewRibbonRecognition.Comparison

section subst

/-- The substitution of the pivot coordinates `q` into the coordinate image of `p ∈ Λ`. -/
noncomputable def substΨ {M : ℕ} (π : Fin M → ℕ+)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda)) (p : Lambda) :
    MvPolynomial (Fin M) (FractionRing Lambda) :=
  MvPolynomial.aeval q (coord π p)

theorem subst_zdeg {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k)) {c : ℤ} {p : Lambda}
    (hp : ZDeg (pivW r v) c p) :
    ZDeg (wPiv (M := M)) c (substΨ (fun j : Fin M => pivIdx r v j) q p) := by
  have h3 : ZDeg (wsig (fun j : Fin M => pivIdx r v j) wPiv) c p := by
    intro d hd
    have := hp d hd
    have hle := weight_mono (fun m => wsig_le_pivW hr hv0 hv (M := M) m) d
    have : (Finsupp.weight (wsig (fun j : Fin M => pivIdx r v j) wPiv) d : ℤ) ≤
        Finsupp.weight (pivW r v) d := by exact_mod_cast hle
    omega
  exact ZDeg.aeval_gen (coord_zdeg _ wPiv h3) q hqw

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hV in
/-- **The kernel budget in the pivot coordinates.** -/
theorem e_kernelNum_subst_zdeg {w : ℤ} (hw0 : 0 ≤ w) (hwv : w ≤ μ.width)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ k : Fin (span V), WDeg (wPiv (M := span V)) (wPiv k) (q k))
    (x y : Fin (betaX V).card) :
    ZDeg (wPiv (M := span V))
      (2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ))
      (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
        (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y)) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  exact subst_zdeg hr hv0 hv q hqw (e_kernelNum_zdeg hl hc hph hW hV hw0 hwv x y)

end subst

end SkewRibbonRecognition
