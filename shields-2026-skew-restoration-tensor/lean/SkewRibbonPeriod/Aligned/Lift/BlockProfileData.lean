-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/BlockProfileData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/BlockProfileData.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/BlockProfileData.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.BlockUnit
import SkewRibbonPeriod.Aligned.Lift.BlockCuts
import SkewRibbonPeriod.Aligned.Lift.NumeratorLevels

/-!
# An occurrence as a profile with its lists read in the parent

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): the block
`G_i` of the proper matrix, an occurrence of `s_{Z ∘_η U}`.

`block_data`: a block of the proper matrix divisible by `s_X` (`X` connected) is the profile
function `Pr` with `s_Pr = s_X`, whose row list is `ξ_{s+1+i} - ζ_e` and column list is
`ζ_{s+i} - ζ_e` (the parent's lists on the block).  `block_cuts_count` translates the two singleton
cuts of `s_{Z ∘_η U}` (`profile_cuts_of_schur_eq`) into label counts of the parent over the block's
index sets, at the absolute levels `q - 1 + ζ_e` and `ξ_{s+1} - q`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- **The block profile, with its lists.** -/
theorem block_data {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {X : Diagram}
    (hX : IsConnectedSkew X)
    (hdiv : cellSchur X ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1)) :
    ∃ Pr : Profile (e - s), Pr.schur = cellSchur X ∧
      (∀ i : Fin (e - s + 1), Pr.xi i = xN P ((s : ℕ) + 1 + i) - zN P e) ∧
      (∀ i : Fin (e - s + 1), Pr.zeta i = zN P ((s : ℕ) + i) - zN P e) := by
  have hle := hb.le
  have he := e.2
  have hQ : Prime (cellSchur X) := (irreducible_cellSchur_connected hX).prime
  have hz := block_last_lt P hb hQ hdiv
  obtain ⟨Pr, h1, h2, h3⟩ := jt_window_profile P (e + 2) (s + 1) (e + 1) s ((e : ℕ) - s)
    (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
    (fun j hj => by
      right
      refine ⟨by unfold Chain.skip; split_ifs <;> omega, ?_⟩
      have := hb.linkedN (c := (s : ℕ) + j) (by omega) (by omega)
      unfold Chain.skip; split_ifs <;> omega)
    (by
      have e1 : Chain.skip ((e : ℕ) + 1) s ((e : ℕ) - s) = e := by
        unfold Chain.skip; split_ifs <;> omega
      have e2 : Chain.skip ((e : ℕ) + 2) (s + 1) ((e : ℕ) - s) = e + 1 := by
        unfold Chain.skip; split_ifs <;> omega
      rw [e1, e2]; exact hz)
  have e1 : Chain.skip ((e : ℕ) + 1) s ((e : ℕ) - s) = e := by
    unfold Chain.skip; split_ifs <;> omega
  have hsch : Pr.schur = Chain.win (jtFun P) (s + 1) s (e - s + 1) := by
    rw [h3]
    unfold Chain.win
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [Matrix.of_apply]
    congr 1 <;> unfold Chain.skip <;> split_ifs <;> omega
  rw [← hsch] at hdiv
  obtain ⟨μ, hμ⟩ := leadC_profile_schur Pr
  obtain ⟨ν, hν⟩ := leadC_cellSchur hX
  have hass : Associated (cellSchur X) Pr.schur :=
    hQ.irreducible.associated_of_dvd (irreducible_schur _ Pr) hdiv
  refine ⟨Pr, eq_of_associated_of_leadC hμ hν hass.symm, fun i => ?_, fun i => ?_⟩
  · rw [h1, e1]; congr 2; unfold Chain.skip; split_ifs <;> omega
  · rw [h2, e1]; congr 2; unfold Chain.skip; split_ifs <;> omega

/-- **The singleton cuts of an occurrence, as label counts of the parent.**  For a block `(s, e)`
whose determinant `s_{Z ∘_η U}` divides, with `span Z ≥ 2`, the label counts of its index sets
`[s + 1, e + 1]`, `[s, e]` equal one at the absolute levels `q - 1 + ζ_e` and `ξ_{s+1} - q`. -/
theorem block_cuts_count {η : MarkedInner} (hη : η.IsLegal) {Z : Diagram}
    (hZ : IsConnectedSkew Z) (hcut : CutsOf η Z) {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1)) :
    labelCount P (Finset.Icc ((s : ℕ) + 1) (e + 1)) (Finset.Icc (s : ℕ) e)
        (η.period - 1 + zN P e) = 1 ∧
      labelCount P (Finset.Icc ((s : ℕ) + 1) (e + 1)) (Finset.Icc (s : ℕ) e)
        (xN P ((s : ℕ) + 1) - η.period) = 1 := by
  have hle := hb.le
  have he := e.2
  have hZc := hη.isConnectedSkew_compose hZ
  obtain ⟨Pr, hPs, h1, h2⟩ := block_data P hb hZc hdiv
  obtain ⟨c1, c2⟩ := hcut _ Pr hPs
  have sk1 : ∀ i : Fin (e - s + 1), Pr.xi i =
      xN P (Chain.skip ((e : ℕ) + 2) ((s : ℕ) + 1) i) - zN P e := fun i => by
    rw [h1]; congr 2; unfold Chain.skip; split_ifs <;> omega
  have sk2 : ∀ i : Fin (e - s + 1), Pr.zeta i =
      zN P (Chain.skip ((e : ℕ) + 1) (s : ℕ) i) - zN P e := fun i => by
    rw [h2]; congr 2; unfold Chain.skip; split_ifs <;> omega
  have hA : (Finset.range (e - s + 1)).image (Chain.skip ((e : ℕ) + 2) ((s : ℕ) + 1)) =
      Finset.Icc ((s : ℕ) + 1) (e + 1) := by
    ext a
    rw [mem_image_skip (by omega) (by omega), Finset.mem_Icc]
    omega
  have hB : (Finset.range (e - s + 1)).image (Chain.skip ((e : ℕ) + 1) (s : ℕ)) =
      Finset.Icc (s : ℕ) e := by
    ext a
    rw [mem_image_skip (by omega) (by omega), Finset.mem_Icc]
    omega
  have hx0 : Pr.xi 0 = xN P ((s : ℕ) + 1) - zN P e := by rw [h1]; simp
  have ht := height_skip_count P Pr ((e : ℕ) + 2) ((s : ℕ) + 1) ((e : ℕ) + 1) (s : ℕ) (zN P e)
    sk1 sk2
  rw [hA, hB] at ht
  constructor
  · have := ht (η.period - 1)
    rw [c1] at this
    exact this.symm
  · have := ht (Pr.xi 0 - η.period)
    rw [c2, hx0] at this
    rw [show xN P ((s : ℕ) + 1) - η.period = xN P ((s : ℕ) + 1) - zN P e - η.period + zN P e by
      ring]
    exact this.symm

end SkewRibbonPeriod
