-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FlagsDetermine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FlagsDetermine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FlagsDetermine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.Defs
import SkewRibbonRecognition.Cofaces.MatrixPowersSwap
import SkewRibbonRecognition.Comparison.LandingStageC5Half

/-!
# The flags determine a connected diagram up to translation; the flags of the half-turn

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`, the branch `p = 0`: the
crossed assignment `G' = C`, `C' = G` and "the actual full supports recover `V' = V^*`".  A
connected skew diagram is determined up to translation by its two flags `X_D`, `Y_D`
(`eq_translate_of_flags`), and the flags of the half-turn are `X_{D^*} = S - Y_D`,
`Y_{D^*} = S - X_D` for the span `S` (`betaX_rotate`, `betaY_rotate`).  Hence `V' = V^*` as soon as
`X_{V'} = S - Y_V` and `Y_{V'} = S - X_V`.

* `eq_translate_of_flags`, `betaX_rotate`, `betaY_rotate`, `halfTurnPair_of_flags`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem profile_eq_of_images {k k' : ℕ} (P : Profile k) (Q : Profile k')
    (hx : Finset.univ.image P.xi = Finset.univ.image Q.xi)
    (hz : Finset.univ.image P.zeta = Finset.univ.image Q.zeta) :
    (⟨k, P⟩ : AnyProfile) = ⟨k', Q⟩ := by
  classical
  have hk : k = k' := by
    have h1 := congrArg Finset.card hx
    rw [Finset.card_image_of_injective _ P.xi_strictAnti.injective,
      Finset.card_image_of_injective _ Q.xi_strictAnti.injective] at h1
    simpa using h1
  subst hk
  have uniq : ∀ f g : Fin (k + 1) → ℤ, StrictAnti f → StrictAnti g →
      Finset.univ.image f = Finset.univ.image g → f = g := by
    intro f g hf hg himg
    have hcard : (Finset.univ.image f).card = k + 1 := by
      rw [Finset.card_image_of_injective _ hf.injective]; simp
    have e1 := Finset.orderEmbOfFin_unique hcard (f := fun i => f (Fin.rev i))
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun a b hab => hf (Fin.rev_lt_rev.mpr hab))
    have e2 := Finset.orderEmbOfFin_unique hcard (f := fun i => g (Fin.rev i))
      (fun i => by rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun a b hab => hg (Fin.rev_lt_rev.mpr hab))
    funext i
    have := congrFun (e1.trans e2.symm) (Fin.rev i)
    simpa using this
  have := Profile.eq_of_beta_eq (uniq _ _ P.xi_strictAnti Q.xi_strictAnti hx)
    (uniq _ _ P.zeta_strictAnti Q.zeta_strictAnti hz)
  rw [this]

theorem eq_translate_of_flags {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hx : betaX D = betaX D') (hy : betaY D = betaY D') : ∃ v, D' = translate v D := by
  have h : cellProfile D = cellProfile D' := by
    have := profile_eq_of_images (cellProfile D).2 (cellProfile D').2 hx hy
    simpa using this
  exact exists_translate_of_cellProfile_eq hD hD' h

theorem betaX_rotate {D : Diagram} (hD : IsConnectedSkew D) :
    betaX (SkewGluing.rotate D) = (betaY D).image (fun y => (span D : ℤ) - y) := by
  classical
  have h := cellProfile_rotate hD
  have hN := span_eq_xi_zero hD
  unfold betaX betaY
  rw [h]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(cellProfile D).2.zeta i.rev, ⟨i.rev, rfl⟩, by rw [Profile.xi_rotate, hN]⟩
  · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
    exact ⟨j.rev, by rw [Profile.xi_rotate, hN, Fin.rev_rev]⟩

theorem betaY_rotate {D : Diagram} (hD : IsConnectedSkew D) :
    betaY (SkewGluing.rotate D) = (betaX D).image (fun y => (span D : ℤ) - y) := by
  classical
  have h := cellProfile_rotate hD
  have hN := span_eq_xi_zero hD
  unfold betaX betaY
  rw [h]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(cellProfile D).2.xi i.rev, ⟨i.rev, rfl⟩, by rw [Profile.zeta_rotate, hN]⟩
  · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
    exact ⟨j.rev, by rw [Profile.zeta_rotate, hN, Fin.rev_rev]⟩

/-- **`V' = V^*` from the flags** (the branch `p = 0` of `ph:matrix-powers`): connected `V`, `V'`
with `X_{V'} = S - Y_V` and `Y_{V'} = S - X_V`, `S = span V`, form a half-turn pair. -/
theorem halfTurnPair_of_flags {V V' : Diagram} (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V')
    (hx : betaX V' = (betaY V).image (fun y => (span V : ℤ) - y))
    (hy : betaY V' = (betaX V).image (fun y => (span V : ℤ) - y)) :
    ∃ t, V' = translate t (SkewGluing.rotate V) := by
  have := eq_translate_of_flags (isConnectedSkew_rotate hV) hV'
    (by rw [betaX_rotate hV, hx]) (by rw [betaY_rotate hV, hy])
  exact this

end SkewRibbonRecognition
