/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/BorderSource.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.BorderMid
import SkewRestorationClock.Cell.BorderPair

/-!
# The matched source border of the first border of a mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "In a read with free first head select the first cell at fine
distance `a ≥ 2p > S`.  The prefix comparison following `eq:borders` applies with `k = a + S` and
`d = S < a`. ... A parent end, if present in that source border, has first cell at distance `a > S`,
so its first head is free."

`source_border_cases`: the border of the source matched with the first border of the mate
(`Grid.mates_G_small_sel`; its index is arbitrary) is, as a `BorderHeads` of the common top, one of
three shapes: the first border (`borderHeads_first_profile_at`), an interior border
(`borderHeads_mid`, two child ends) or the last border, read from its parent end
(`borderHeads_last_profile`, the turned read).  In each case `G` of the source border is regular at
`f` through degree `m` and `G(Z_source) - G(Z_mate)` is small at `f` through degree `s` when
`s < a_1`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino SkewRestorationClock.Grid Matrix
  PowerSeries MvPolynomial

/-- **The minor of the border board `Z_i` is the inner minor of the mate**, for every border. -/
theorem border_minor_ne {f : Lambda} {s : ℕ} (D : MateData f s) {i : ℕ} (hi : i ≤ D.r) {m : ℕ}
    (hm : D.e i - D.a i = m) {CZ IZ : Finset (Fin (m + 1))} (hcard : CZ.card = IZ.card)
    (hCZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ CZ ↔
      D.a i + x ∈ window D.Qc (D.a i) (D.e i + 1))
    (hIZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ IZ ↔
      D.a i + x ∈ window D.Qr (D.a i) (D.e i + 1)) :
    bd toep (valSet IZ) (valSet CZ) ∉ Ideal.span {f} := by
  have hv : ∀ (A : Finset (Fin (m + 1))) (Q : Finset ℕ),
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ A ↔
        D.a i + x ∈ window Q (D.a i) (D.e i + 1)) →
      (valSet A).image (fun x => x + D.a i) = window Q (D.a i) (D.e i + 1) := by
    intro A Q h
    ext c
    simp only [Finset.mem_image, mem_valSet, posSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨hx, hmem⟩, rfl⟩
      have := (h x hx).1 hmem
      rw [show x + D.a i = D.a i + x from add_comm _ _]
      exact this
    · intro hc
      have hc' := hc
      simp only [window, above, Finset.mem_filter] at hc'
      have hlt : c - D.a i < m + 1 := by omega
      refine ⟨c - D.a i, ⟨hlt, (h _ hlt).2 ?_⟩, by omega⟩
      have : D.a i + (c - D.a i) = c := by omega
      rw [this]; exact hc
  have hcv : (valSet IZ).card = (valSet CZ).card := by
    rw [card_valSet, card_valSet]; exact hcard.symm
  rw [← bd_toep_shift (valSet IZ) (valSet CZ) hcv (D.a i), hv IZ D.Qr hIZ, hv CZ D.Qc hCZ]
  exact D.inner_ne i hi

/-- `G` of the turned board is `G` of the board. -/
theorem gOf_antiT_eq {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    gOf m jtSeries (antiT L) = gOf m jtSeries L := by
  unfold gOf
  rw [antiT_antiT, mul_comm]

/-- Two padded inverses with the same selections coincide. -/
theorem padded_eq_of_sel {m : ℕ} {Z Z' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I C' I' : Finset (Fin (m + 1))} (h : IsPaddedInverse (mulMat m jtSeries) Z C I)
    (h' : IsPaddedInverse (mulMat m jtSeries) Z' C' I') (hC : ∀ x, x ∈ C ↔ x ∈ C')
    (hI : ∀ x, x ∈ I ↔ x ∈ I') : Z = Z' := by
  have e1 : C = C' := Finset.ext hC
  have e2 : I = I' := Finset.ext hI
  subst e1 e2
  exact h.unique h'

/-- **The matched source border of the first border of a mate.**  See the module docstring. -/
theorem source_border_cases {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hsa : s < O₂.a 1) :
    ∃ B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span P₂ + 1) (O₂.a 1 - 1) s,
      B₂.L = Prof.properPaddedInverse P₂ ∧
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) ∧
      (∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries B₂.Z)) ∧
      ((∃ B₁ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span P₁ + 1) (O₁.a 1 - 1) s,
          O₁.a 1 = O₂.a 1 ∧ B₁.L = Prof.properPaddedInverse P₁ ∧
          (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
            IsChildBoard O₁.mate 0 LY CY IY ∧ B₁.Y = antiT LY) ∧
          (∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries B₁.Z)) ∧
          SmallTo f s (gOf (O₂.mate.e 0) jtSeries B₁.Z - gOf (O₂.mate.e 0) jtSeries B₂.Z)) ∨
       (∃ B₁ : BorderHeads jtSeries (O₂.mate.e 0) (s + 1) s s,
          (∃ (k : ℕ) (LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
              (CYl IYl CYr IYr : Finset (Fin (s + 1))),
            k + 1 < O₁.r ∧ IsChildBoard O₁.mate k LYl CYl IYl ∧
              IsChildBoard O₁.mate (k + 1) LYr CYr IYr ∧ B₁.L = LYl ∧ B₁.Y = antiT LYr) ∧
          (∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries B₁.Z)) ∧
          SmallTo f s (gOf (O₂.mate.e 0) jtSeries B₁.Z - gOf (O₂.mate.e 0) jtSeries B₂.Z)) ∨
       (∃ B₁ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span P₁ + 1) (O₂.mate.e 0 - s - 1) s,
          B₁.L = antiT (Prof.properPaddedInverse P₁) ∧
          (∃ (k : ℕ) (LYk : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
              (CYk IYk : Finset (Fin (s + 1))),
            O₁.r = k + 1 ∧ IsChildBoard O₁.mate k LYk CYk IYk ∧ B₁.Y = LYk) ∧
          (∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries B₁.Z)) ∧
          SmallTo f s (gOf (O₂.mate.e 0) jtSeries B₁.Z - gOf (O₂.mate.e 0) jtSeries B₂.Z))) := by
  classical
  have hr₂ : 1 ≤ O₂.r := O₂.r_pos
  obtain ⟨-, hrel⟩ := profiles_match hf hfs hs hd O₁ O₂ hM hMne hP
  obtain ⟨i, hi₁, mb, hm1, hm2, L₁, L₂, C₁, I₁, C₂, I₂, hZ₁, hZ₂, hC₁, hI₁, hC₂, hI₂, hG⟩ :=
    Grid.mates_G_small_sel hf hfs O₁.mate O₂.mate hrel (j := 0) (by omega)
  have ha1 : O₁.mate.a 0 = 0 := O₁.flags.a_zero
  have ha2 : O₂.mate.a 0 = 0 := O₂.flags.a_zero
  have hmb : mb = O₂.mate.e 0 := by omega
  subst hmb
  have he : O₂.mate.e 0 = O₂.a 1 + s := by
    have := O₂.e_eq 0 hr₂; rwa [zero_add] at this
  have hε₁ : ∀ j, j < O₁.mate.r → ∃ ε : ℤˣ, occMinor O₁.mate.Qr O₁.mate.Qc O₁.mate.a O₁.mate.e j =
      ((ε : ℤ) : Lambda) * f := fun j hj => ⟨_, (O₁.mate_occ_eq hj).choose_spec⟩
  -- regularity and smallness of `G` of the matched boards
  have hreg₁ : ∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries L₁) := fun d hd' =>
    regSer_gOf_of_minor hf hZ₁
      (border_minor_ne O₁.mate hi₁ hm1 (padded_card_eq hZ₁) hC₁ hI₁) hd'
  have hreg₂ : ∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries L₂) := fun d hd' =>
    regSer_gOf_of_minor hf hZ₂
      (border_minor_ne O₂.mate (i := 0) (by omega) hm2 (padded_card_eq hZ₂) hC₂ hI₂) hd'
  have hsmall : SmallTo f s (gOf (O₂.mate.e 0) jtSeries L₁ - gOf (O₂.mate.e 0) jtSeries L₂) := by
    intro k hk
    rw [map_sub]
    exact hG k (by omega) (by omega)
  -- the mate side
  obtain ⟨B₂, hB₂L, hB₂C, hB₂I, hch₂⟩ := borderHeads_first_profile_at O₂ hs hd rfl
  have hBZ₂ : IsPaddedInverse (mulMat (O₂.mate.e 0) jtSeries) B₂.Z B₂.CZ B₂.IZ := by
    have := B₂.hZ; rwa [toep_eq_mulMat_gen] at this
  have hZ₂' : B₂.Z = L₂ := padded_eq_of_sel hBZ₂ hZ₂
    (fun x => ((hC₂ x.1 x.2).trans (by rw [ha2, zero_add]; exact (hB₂C x.1 x.2).symm)).symm)
    (fun x => ((hI₂ x.1 x.2).trans (by rw [ha2, zero_add]; exact (hB₂I x.1 x.2).symm)).symm)
  refine ⟨B₂, hB₂L, hch₂, fun d hd' => by rw [hZ₂']; exact hreg₂ d hd', ?_⟩
  have hsmall' : ∀ Z : Matrix (Fin (O₂.mate.e 0 + 1)) (Fin (O₂.mate.e 0 + 1)) LambdaField,
      (Z = L₁ ∨ Z = antiT L₁) →
      SmallTo f s (gOf (O₂.mate.e 0) jtSeries Z - gOf (O₂.mate.e 0) jtSeries B₂.Z) := by
    intro Z hZ
    rw [hZ₂']
    rcases hZ with rfl | rfl
    · exact hsmall
    · rw [gOf_antiT_eq]; exact hsmall
  have hreg' : ∀ Z : Matrix (Fin (O₂.mate.e 0 + 1)) (Fin (O₂.mate.e 0 + 1)) LambdaField,
      (Z = L₁ ∨ Z = antiT L₁) → ∀ d, d ≤ O₂.mate.e 0 →
        RegSer f d (gOf (O₂.mate.e 0) jtSeries Z) := by
    intro Z hZ d hd'
    rcases hZ with rfl | rfl
    · exact hreg₁ d hd'
    · rw [gOf_antiT_eq]; exact hreg₁ d hd'
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · -- the first border
    have hm₁ : O₁.mate.e 0 = O₂.mate.e 0 := by omega
    obtain ⟨B₁, hB₁L, hB₁C, hB₁I, hch₁⟩ := borderHeads_first_profile_at O₁ hs hd hm₁
    have hBZ₁ : IsPaddedInverse (mulMat (O₂.mate.e 0) jtSeries) B₁.Z B₁.CZ B₁.IZ := by
      have := B₁.hZ; rwa [toep_eq_mulMat_gen] at this
    have hZ₁' : B₁.Z = L₁ := padded_eq_of_sel hBZ₁ hZ₁
      (fun x => ((hC₁ x.1 x.2).trans (by rw [ha1, zero_add, hm₁]; exact (hB₁C x.1 x.2).symm)).symm)
      (fun x => ((hI₁ x.1 x.2).trans (by rw [ha1, zero_add, hm₁]; exact (hB₁I x.1 x.2).symm)).symm)
    have he₁ : O₁.mate.e 0 = O₁.a 1 + s := by
      have := O₁.e_eq 0 O₁.r_pos; rwa [zero_add] at this
    exact Or.inl ⟨B₁, by omega, hB₁L, hch₁, hreg' _ (Or.inl hZ₁'), hsmall' _ (Or.inl hZ₁')⟩
  · by_cases hlt : i < O₁.r
    · -- an interior border
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      obtain ⟨B₁, LYl, LYr, CYl, IYl, CYr, IYr, hBZ, hBL, hchl, hBY, hchr⟩ :=
        borderHeads_mid O₁.mate hs hd hε₁ (k := k) hlt hm1 hZ₁ hC₁ hI₁
      exact Or.inr (Or.inl ⟨B₁, ⟨k, LYl, LYr, CYl, IYl, CYr, IYr, hlt, hchl, hchr, hBL, hBY⟩,
        hreg' _ (Or.inl hBZ), hsmall' _ (Or.inl hBZ)⟩)
    · -- the last border, from its parent end
      have hir : i = O₁.r := by
        change i ≤ O₁.r at hi₁
        omega
      obtain ⟨k, hrk⟩ : ∃ k, O₁.r = k + 1 := ⟨O₁.r - 1, by have := O₁.r_pos; omega⟩
      have hik : i = k + 1 := by omega
      subst hik
      have hgap : s + 1 ≤ O₂.mate.e 0 - s := by omega
      obtain ⟨B₁, LYk, CYk, IYk, hBZ, hBL, hch, hBY⟩ :=
        borderHeads_last_profile O₁ hs hd hrk hm1 hZ₁ hC₁ hI₁ hgap
      exact Or.inr (Or.inr ⟨B₁, hBL, ⟨k, LYk, CYk, IYk, hrk, hch, hBY⟩,
        hreg' _ (Or.inr hBZ), hsmall' _ (Or.inr hBZ)⟩)

end SkewRestorationClock.Cell
