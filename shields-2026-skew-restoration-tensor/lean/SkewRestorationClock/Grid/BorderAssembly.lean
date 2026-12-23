/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderAssembly.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Grid.BorderEndsG
import SkewRestorationClock.Grid.NormalBorder

/-!
# The border comparison of a mate with its source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "For the border of top `a + S` the prefix comparison following
`eq:borders` applies through `m`, since `m < S` and `m < a`.  If `Y` is the selected whole, this
gives `U_H U_{Y^*} = U_left U_right (mod (f, z^{m+1}))` in the chosen reading.  The two source
ends may belong to an internal link."

`border_small` assembles the pieces for a mate `P₂` and a source `P₁` (profiles with occurrences of
a prime `f` of span `s`, equal Schur functions and proper determinants):

* the first border of the mate (`U_H = U_{P₂}`, `U_{Y*}` the turned input of the child `0`) has
  the product `U_H U_{Y*}` equal to its border product below `min (a_1, s + 1)`
  (`forward_parent_agree_profile`, `turned_next_agree`);
* the matched border `i` of the source has its border product equal to `U_L U_R`, the forward and
  turned ends of the border (`border_ends_G`), below `min (a_1, s + 1)`;
* the two border products agree modulo `f` (`matched_G_small_sel`).

Hence `U_H U_{Y*} - U_L U_R` is small at `f` through degree `m` whenever `m < s` and `m < a_1`
(`smallSeries_border_of_G`).  No other border of the mate is used; the source border `i` is
arbitrary (`i = 0` and `i = r` use the parent ends).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries MvPolynomial

/-- **The first border of the mate against the matched border of the source.** -/
theorem border_small {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hε₁ : ∀ k, k < O₁.r → ∃ ε : ℤˣ, occMinor O₁.mate.Qr O₁.mate.Qc O₁.mate.a O₁.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hε₂ : ∀ k, k < O₂.r → ∃ ε : ℤˣ, occMinor O₂.mate.Qr O₂.mate.Qc O₂.mate.a O₂.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    {m : ℕ} (hms : m < s) (hma : m < O₂.a 1) :
    ∃ (UL UR UY : LambdaField⟦X⟧), EndForward O₁ UL ∧ EndTurned O₁ UR ∧
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ UY = unitU s (antiT LY) jtSeries) ∧
      SmallSeries f m (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * UY - UL * UR) := by
  classical
  have hr₂ : 1 ≤ O₂.r := O₂.r_pos
  obtain ⟨-, hrel⟩ := profiles_match hf hfs hs hd O₁ O₂ hM hMne hP
  obtain ⟨i, hi₁, mb, hm1, hm2, L₁, L₂, C₁, I₁, C₂, I₂, hZ₁, hZ₂, hC₁, hI₁, hC₂, hI₂, hG⟩ :=
    mates_G_small_sel hf hfs O₁.mate O₂.mate hrel (j := 0) (by omega)
  have ha0 : O₂.a 0 = 0 := O₂.flags.a_zero
  have hea0 := O₂.e_eq 0 hr₂
  rw [zero_add] at hea0
  have hmb : mb = O₂.mate.e 0 := by
    change O₂.e 0 - O₂.a 0 = mb at hm2
    change mb = O₂.e 0
    omega
  subst hmb
  -- the mate side: `U_H U_{Y*}` is the border product of the first border
  have hfwd := forward_parent_agree_profile O₂ hs hZ₂ hC₂ hI₂
  obtain ⟨LY, CY, IY, hY, htur⟩ := turned_next_agree O₂.mate hs hr₂ hd (hε₂ 0 hr₂) hm2 hZ₂ hC₂ hI₂
  have hmate : AgreeBelow (min (O₂.a 1) (s + 1))
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * unitU s (antiT LY) jtSeries)
      (gOf (O₂.mate.e 0) jtSeries L₂) :=
    agreeBelow_G_of_factors (hfwd.mono (min_le_left _ _)) (htur.mono (min_le_right _ _))
  -- the source side: the border product is `U_L U_R`
  obtain ⟨UL, UR, hUL, hUR, hsrc⟩ := border_ends_G O₁ hs hd hε₁ hi₁ hm1 hZ₁ hC₁ hI₁
  have hmbs : O₂.mate.e 0 - s = O₂.a 1 := by
    change O₂.e 0 - s = O₂.a 1
    omega
  rw [hmbs] at hsrc
  refine ⟨UL, UR, unitU s (antiT LY) jtSeries, hUL, hUR, ⟨LY, CY, IY, hY, rfl⟩, ?_⟩
  have hmb : m + s < O₂.mate.e 0 := by
    change m + s < O₂.e 0
    omega
  refine smallSeries_border_of_G hf hmb (L₁ := L₂) (L₂ := L₁) ?_ ?_ ?_
  · intro d hd' hds
    have := FSmall.sub hf (FSmall.zero hf) (hG d hd' hds)
    rwa [zero_sub, neg_sub] at this
  · exact hmate.mono (by omega)
  · exact hsrc.mono (by omega)

end SkewRestorationClock.Grid
