/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/BorderPair.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyGlue
import SkewRestorationClock.Grid.NormalBorder

/-!
# The first borders of a mate and of its source as `BorderHeads`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "In a read with free first head select the first cell at fine
distance `a ≥ 2p > S`.  The prefix comparison following `eq:borders` applies with `k = a + S` and
`d = S < a`."

`first_borders_pair`: for a mate `P₂` and a source `P₁` with the occurrences of a prime `f` of span
`s` (equal Schur functions and proper determinants), if the border of the source matched with the
first border of the mate is the first border of the source, then both first borders are
`BorderHeads` of the same top `m = e_0`, with mate boards the proper padded inverses of the
profiles, `G` of both border boards regular at `f`, and `G(Z₁) - G(Z₂)` small at `f` through degree
`s` when `s < a_1`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries MvPolynomial

/-- The first border of a profile as a `BorderHeads` of a prescribed top `m = e_0`. -/
theorem borderHeads_first_profile_at {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}
    (O : ProfileOcc P f s) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) {m : ℕ}
    (hm : O.mate.e 0 = m) :
    ∃ (B : BorderHeads jtSeries m (Prof.span P + 1) (O.a 1 - 1) s),
      B.L = Prof.properPaddedInverse P ∧
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ B.CZ ↔
        x ∈ window O.mate.Qc 0 (m + 1)) ∧
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ B.IZ ↔
        x ∈ window O.mate.Qr 0 (m + 1)) ∧
      ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard O.mate 0 LY CY IY ∧ B.Y = antiT LY := by
  subst hm
  obtain ⟨B, LY, CY, IY, hL, hC, hI, hch, hY⟩ := borderHeads_first_profile O hs hd
  exact ⟨B, hL, hC, hI, LY, CY, IY, hch, hY⟩

/-- `border_minor_first_ne` at a prescribed top `m = e_0`. -/
theorem border_minor_first_ne_at {f : Lambda} {s : ℕ} (D : MateData f s) (ha0 : D.a 0 = 0)
    {m : ℕ} (hm : D.e 0 = m) {CZ IZ : Finset (Fin (m + 1))}
    (hCZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ CZ ↔ x ∈ window D.Qc 0 (m + 1))
    (hIZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ IZ ↔ x ∈ window D.Qr 0 (m + 1)) :
    bd toep (valSet IZ) (valSet CZ) ∉ Ideal.span {f} := by
  subst hm
  exact border_minor_first_ne D ha0 hCZ hIZ

/-- **The first borders of a mate and of its source.**  If the source border matched with the first
border of the mate is the first border of the source (`hmatch`) and `s < a_1`, there are
`BorderHeads` of the common top `m = e_0` for the source and for the mate, whose mate boards are
the proper padded inverses, with `G` of both border boards regular at `f` in every degree `≤ m`
`G(Z₁) - G(Z₂)` small at `f` through degree `s`, and the child boards: `Y` is the turn of a child
board of the first occurrence. -/
theorem first_borders_pair {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hmatch : ∀ i, i ≤ O₁.mate.r → O₁.mate.e i - O₁.mate.a i = O₂.mate.e 0 - O₂.mate.a 0 → i = 0)
    (hsa : s < O₂.a 1) :
    ∃ (B₁ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span P₁ + 1) (O₁.a 1 - 1) s)
      (B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span P₂ + 1) (O₂.a 1 - 1) s),
      B₁.L = Prof.properPaddedInverse P₁ ∧ B₂.L = Prof.properPaddedInverse P₂ ∧
      (∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries B₁.Z)) ∧
      (∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries B₂.Z)) ∧
      SmallTo f s (gOf (O₂.mate.e 0) jtSeries B₁.Z - gOf (O₂.mate.e 0) jtSeries B₂.Z) ∧
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard O₁.mate 0 LY CY IY ∧ B₁.Y = antiT LY) ∧
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) := by
  classical
  have hr₂ : 1 ≤ O₂.r := O₂.r_pos
  obtain ⟨-, hrel⟩ := profiles_match hf hfs hs hd O₁ O₂ hM hMne hP
  obtain ⟨i, hi₁, mb, hm1, hm2, L₁, L₂, C₁, I₁, C₂, I₂, hZ₁, hZ₂, hC₁, hI₁, hC₂, hI₂, hG⟩ :=
    Grid.mates_G_small_sel hf hfs O₁.mate O₂.mate hrel (j := 0) (by omega)
  have hi0 : i = 0 := hmatch i hi₁ (by rw [hm1, hm2])
  subst hi0
  have ha1 : O₁.mate.a 0 = 0 := O₁.flags.a_zero
  have ha2 : O₂.mate.a 0 = 0 := O₂.flags.a_zero
  have hmb : mb = O₂.mate.e 0 := by omega
  have hm₁ : O₁.mate.e 0 = O₂.mate.e 0 := by omega
  subst hmb
  obtain ⟨B₁, hB₁L, hB₁C, hB₁I, hch₁⟩ := borderHeads_first_profile_at O₁ hs hd hm₁
  obtain ⟨B₂, hB₂L, hB₂C, hB₂I, hch₂⟩ := borderHeads_first_profile_at O₂ hs hd rfl
  -- the border boards are the boards with the window selections
  have hu : ∀ {n t : ℕ} [NeZero n] (B : BorderHeads jtSeries (O₂.mate.e 0) n t s)
      (L : Matrix (Fin (O₂.mate.e 0 + 1)) (Fin (O₂.mate.e 0 + 1)) LambdaField)
      (C I : Finset (Fin (O₂.mate.e 0 + 1)))
      (D : MateData f s), D.a 0 = 0 →
      IsPaddedInverse (mulMat (O₂.mate.e 0) jtSeries) L C I →
      (∀ x (hx : x < O₂.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O₂.mate.e 0 + 1)) ∈ C ↔
        D.a 0 + x ∈ window D.Qc (D.a 0) (D.e 0 + 1)) →
      (∀ x (hx : x < O₂.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O₂.mate.e 0 + 1)) ∈ I ↔
        D.a 0 + x ∈ window D.Qr (D.a 0) (D.e 0 + 1)) →
      D.e 0 = O₂.mate.e 0 →
      (∀ x (hx : x < O₂.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O₂.mate.e 0 + 1)) ∈ B.CZ ↔
        x ∈ window D.Qc 0 (O₂.mate.e 0 + 1)) →
      (∀ x (hx : x < O₂.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O₂.mate.e 0 + 1)) ∈ B.IZ ↔
        x ∈ window D.Qr 0 (O₂.mate.e 0 + 1)) → B.Z = L ∧ C = B.CZ ∧ I = B.IZ := by
    intro n t _ B L C I D hD0 hL hC hI he hBC hBI
    have hBZ : IsPaddedInverse (mulMat (O₂.mate.e 0) jtSeries) B.Z B.CZ B.IZ := by
      have := B.hZ; rwa [toep_eq_mulMat_gen] at this
    have hCe : C = B.CZ := by
      ext x
      rw [hC x.1 x.2, hBC x.1 x.2, hD0, he, zero_add]
    have hIe : I = B.IZ := by
      ext x
      rw [hI x.1 x.2, hBI x.1 x.2, hD0, he, zero_add]
    refine ⟨?_, hCe, hIe⟩
    rw [hCe, hIe] at hL
    exact hBZ.unique hL
  obtain ⟨hZ₁', -, -⟩ := hu B₁ L₁ C₁ I₁ O₁.mate ha1 hZ₁ hC₁ hI₁ hm₁ hB₁C hB₁I
  obtain ⟨hZ₂', -, -⟩ := hu B₂ L₂ C₂ I₂ O₂.mate ha2 hZ₂ hC₂ hI₂ rfl hB₂C hB₂I
  have hBZ : ∀ {n t : ℕ} [NeZero n] (B : BorderHeads jtSeries (O₂.mate.e 0) n t s),
      IsPaddedInverse (mulMat (O₂.mate.e 0) jtSeries) B.Z B.CZ B.IZ := fun B => by
    have := B.hZ; rwa [toep_eq_mulMat_gen] at this
  have hreg₁ : ∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries B₁.Z) := fun d hd' =>
    regSer_gOf_of_minor hf (hBZ B₁) (border_minor_first_ne_at O₁.mate ha1 hm₁ hB₁C hB₁I) hd'
  have hreg₂ : ∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries B₂.Z) := fun d hd' =>
    regSer_gOf_of_minor hf (hBZ B₂) (border_minor_first_ne_at O₂.mate ha2 rfl hB₂C hB₂I) hd'
  refine ⟨B₁, B₂, hB₁L, hB₂L, hreg₁, hreg₂, ?_, hch₁, hch₂⟩
  have he : O₂.mate.e 0 = O₂.a 1 + s := by
    have := O₂.e_eq 0 hr₂; rwa [zero_add] at this
  intro k hk
  rw [hZ₁', hZ₂', map_sub]
  have := hG k (by omega) (by omega)
  exact this

end SkewRestorationClock.Cell
