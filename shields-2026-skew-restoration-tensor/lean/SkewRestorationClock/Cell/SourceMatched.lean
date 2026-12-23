/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceMatched.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeFirstSetting

/-!
# `eq:free-first` at a `Setting` with the matched source border

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): the source border matched with the first border of the mate
has the span `O₂.a 1 + s` of that border.  `source_border_cases_ext` is `source_border_cases` with
that span recorded for the last border of the source (`span P₁ - O₁.a r = O₂.e 0`);
`SourceHeadSumsM` is `SourceHeadSums` with the last conjunct assumed only under that equation, and
`freeFirst_of_setting_M` is `freeFirst_of_setting` with `SourceHeadSumsM`.  The last conjunct of
`SourceHeadSums` is false when the last cell of the source ends at `span - p` and the first
mate cell opens at least at `2 p`, and then the equation fails.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries MvPolynomial
  SkewRestorationClock.Domino

/-- **The matched source border of the first border of a mate.**  See the module docstring. -/
theorem source_border_cases_ext {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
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
          Prof.span P₁ - O₁.a O₁.r = O₂.mate.e 0 ∧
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
      have hel : O₁.e (k + 1) = Prof.span P₁ := by
        have := O₁.flags.e_last
        rw [hrk] at this
        exact this
      have hext : Prof.span P₁ - O₁.a O₁.r = O₂.mate.e 0 := by
        rw [hrk]
        have h2 : O₁.mate.e (k + 1) - O₁.mate.a (k + 1) = O₂.mate.e 0 := hm1
        have h3 : O₁.mate.e (k + 1) = O₁.e (k + 1) := rfl
        have h4 : O₁.mate.a (k + 1) = O₁.a (k + 1) := rfl
        rw [h3, h4, hel] at h2
        exact h2
      exact Or.inr (Or.inr ⟨B₁, hBL, ⟨k, LYk, CYk, IYk, hrk, hch, hBY⟩, hext,
        hreg' _ (Or.inr hBZ), hsmall' _ (Or.inr hBZ)⟩)

/-- **`SourceHeadSums` for the matched border**: the last conjunct under `hext`. -/
def SourceHeadSumsM {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (St : Setting p w s f P₁ P₂) (W : LambdaField⟦X⟧)
    (Tsum : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) : Prop :=
  (St.O₁.a 1 = St.O₂.a 1 →
    ∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₁ + 1) (St.O₁.a 1 - 1) s)
      (hpt : p + w ≤ St.O₁.a 1 - 1) (hps : p + w ≤ s), B₁.L = Prof.properPaddedInverse P₁ →
    (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard St.O₁.mate 0 LY CY IY ∧ B₁.Y = antiT LY) →
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = Tsum *ᵥ x) ∧
  (∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (s + 1) s s)
      (hpt : p + w ≤ s) (hps : p + w ≤ s),
    (∃ (k : ℕ) (LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CYl IYl CYr IYr : Finset (Fin (s + 1))),
      k + 1 < St.O₁.r ∧ IsChildBoard St.O₁.mate k LYl CYl IYl ∧
        IsChildBoard St.O₁.mate (k + 1) LYr CYr IYr ∧ B₁.L = LYl ∧ B₁.Y = antiT LYr) →
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = Tsum *ᵥ x) ∧
  (∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₁ + 1)
        (St.O₂.mate.e 0 - s - 1) s) (hpt : p + w ≤ St.O₂.mate.e 0 - s - 1) (hps : p + w ≤ s),
      B₁.L = antiT (Prof.properPaddedInverse P₁) →
    (∃ (k : ℕ) (LYk : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CYk IYk : Finset (Fin (s + 1))),
      St.O₁.r = k + 1 ∧ IsChildBoard St.O₁.mate k LYk CYk IYk ∧ B₁.Y = LYk) →
    Prof.span P₁ - St.O₁.a St.O₁.r = St.O₂.mate.e 0 →
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = Tsum *ᵥ x)

/-- **The border data of the positive read from the head sums of the source borders**, the first
shape guarded by the equality of the openings of the first source and mate occurrences
(`freeFirstBorderDataAt_of_setting` with `Hfirst` required only in that case). -/
theorem freeFirstBorderDataAt_of_setting_guard_M {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda} {s p w : ℕ} {S : ℕ+} {W : LambdaField⟦X⟧} (St : Setting p w s f P₁ P₂)
    (hsa : s < St.O₂.a 1) (hsw : p + w = s) (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ)
    {n' : ℕ} (P : Profile n') (hw0 : 0 < Prof.span P) {cP r : Lambda} (hfP : Prime P.schur)
    (hfe : P.schur = cP * X (⟨Prof.span P, hw0⟩ : ℕ+) + r) (hc : cP ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars) (hr : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars)
    (hS : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspan : Prof.span P = p + w)
    (hB : ∀ i k, LetterFree S (B1 σ i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (hWag : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = coeff i W)
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₂ + 1) (St.O₂.a 1 - 1) s)
        (hpt : p + w ≤ St.O₂.a 1 - 1) (hps : p + w ≤ s), B₂.L = Prof.properPaddedInverse P₂ →
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard St.O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 →
        B₂.headSum p w hpt hps *ᵥ x = B1 σ *ᵥ x + E.T (-σ) *ᵥ x)
    (Hsrc : SourceHeadSumsM St W (E.T 1 + E.T (-1))) :
    FreeFirstBorderDataAt f S (St.O₂.mate.e 0) p E B1 σ := by
  obtain ⟨Hfirst, Hinterior, Hlast⟩ := Hsrc
  obtain ⟨B₂, hB₂L, hch₂, hreg₂, hcases⟩ :=
    source_border_cases_ext St.hf St.hfs St.hs St.hd St.O₁ St.O₂ St.hM St.hMne St.hP hsa
  have he : St.O₂.mate.e 0 = St.O₂.a 1 + s := by
    have := St.O₂.e_eq 0 St.O₂.r_pos; rwa [zero_add] at this
  have hpt₂ : p + w ≤ St.O₂.a 1 - 1 := by omega
  have hps : p + w ≤ s := by omega
  have hm1 : Prof.span P + 1 ≤ St.O₂.mate.e 0 := by omega
  have hd₂ : s ≤ St.O₂.mate.e 0 := by omega
  rcases hcases with ⟨B₁, ha1, hB₁L, hch₁, hreg₁, hsm⟩ | ⟨B₁, hch₁, hreg₁, hsm⟩ |
    ⟨B₁, hB₁L, hch₁, hext₁, hreg₁, hsm⟩
  · have hpt₁ : p + w ≤ St.O₁.a 1 - 1 := by omega
    exact freeFirstBorderDataAt_of_inputs (d := s) St.hp hW0 E B1 σ B₁ B₂ hpt₁ hps hpt₂ hps
      (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
      ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx,
        fun x hx => Hfirst ha1 B₁ hpt₁ hps hB₁L hch₁ x hx, hB, hT, hρ, hWag⟩
  · exact freeFirstBorderDataAt_of_inputs (d := s) St.hp hW0 E B1 σ B₁ B₂ hps hps hpt₂ hps
      (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
      ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx,
        fun x hx => Hinterior B₁ hps hps hch₁ x hx, hB, hT, hρ, hWag⟩
  · have hpt₁ : p + w ≤ St.O₂.mate.e 0 - s - 1 := by omega
    exact freeFirstBorderDataAt_of_inputs (d := s) St.hp hW0 E B1 σ B₁ B₂ hpt₁ hps hpt₂ hps
      (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
      ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx,
        fun x hx => Hlast B₁ hpt₁ hps hB₁L hch₁ hext₁ x hx, hB, hT, hρ, hWag⟩


/-- **`eq:free-first` at a `Setting`, the plus read.**  The first head at `p` of the proper board of
the mate acts as the terminal head at `span - w` on `R_0`, for the multiplier `W` of the mate board.

Hypotheses: the first and last `p`-diagonal windows of the first component of the mate occurrence
are those of the mate (`hWA`, the second clause of `lem:windows`); the first internal head is free
(`s < O₂.a 1`) and the mate board has the cuts of that head (`cF1`, `cF2`) and, in the reflected
position, the cut `cFR` of the turn at `p`; the mate board has the cuts at `w + 1` (`cM`, `cMT`);
the paired end equality of the mate's end heads (`hpaired`); and `SourceHeadSums` for the source
borders. -/
theorem freeFirst_of_setting_M {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (St : Setting p w s f P₁ P₂) (hsw : p + w = s) (hwp : w < p) (hsa : s < St.O₂.a 1)
    (hWA : WindowsAgree p (compProfile (St.O₂.flags.comp 0 St.O₂.r_pos)).cells P₂.cells)
    (cM : IsCut (Prof.properPaddedInverse P₂) (w + 1))
    (cMT : IsCut (antiT (Prof.properPaddedInverse P₂)) (w + 1))
    (cF1 : IsCut (Prof.properPaddedInverse P₂) p)
    (cFR : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ + 1 - p))
    (cF2 : IsCut (Prof.properPaddedInverse P₂) (p + (w + 1)))
    (hpaired : ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1)) -
        adj (gram w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries))
          (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) *ᵥ x))
    (hsrcSums : SourceHeadSumsM St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) :
    ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p (w + 1) *ᵥ
        x =
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  classical
  have hr : 0 < St.O₂.r := St.O₂.r_pos
  have hps : p ≤ s := by omega
  have hwP : w ≤ Prof.span P₂ := by
    have := (posComp_b (St.O₂.flags.comp 0 hr)).1
    have h1 := (rows_lt_span P₂ (by simpa [profRows] using this)).le
    have := St.O₂.e_eq 0 hr
    omega
  have hcomp : IsPosComp (profRows P₂, profCols P₂) (St.O₂.a 1) (St.O₂.e 0) :=
    St.O₂.flags.comp 0 hr
  have he : St.O₂.e 0 = St.O₂.a 1 + s := St.O₂.e_eq 0 hr
  have hbP : St.O₂.e 0 ≤ Prof.span P₂ := by
    have := (posComp_b hcomp).1
    exact (rows_lt_span P₂ (by simpa [profRows] using this)).le
  have hpP : p ≤ Prof.span P₂ := by omega
  have hbal : Bal (profRows P₂) (profCols P₂) p := bal_of_isCut_profile P₂ cF1
  have hH : heightB P₂.cells w = 1 := heightB_of_isCut P₂ (by omega) cM
  obtain ⟨hF, hL⟩ := mate_words_of_windowsAgree P₂ hcomp St.hp (by omega) hpP hWA
  obtain ⟨LY, CY, IY, hY, hCs, hIs⟩ :=
    child_board_sel St.O₂.mate St.hs hr St.hd (St.O₂.mate_occ_eq hr)
  have hch : IsChildBoard St.O₂.mate 0 LY CY IY := ⟨hY, hCs, hIs⟩
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last St.O₂.mate hr hch
  have hE : EndSelAgree (compProfile (St.O₂.flags.comp 0 hr)) P₂ (p - 1) :=
    endSelAgree_comp_of_words P₂ hcomp (p := p) (w := p - 1) (by omega) (by omega) (by omega)
      (fun k h1 h2 => hF k h1 (by omega)) (fun k h1 h2 => hL k h1 (by omega))
  have cY1 : IsCut LY (w + 1) :=
    childBoard_isCut_wp1_of_endSel St.O₂ hr hwp hps hpP hH hE hch
  have cY2 : IsCut LY p := childBoard_isCut_p_of_endSel St.O₂ hr (by omega) hps hpP hbal hE hch
  obtain ⟨hini, hgram, -, hterm, -⟩ :=
    terminal_blocks_of_mate_words St.O₂ hr hsw hwp hpP hH hbal hF hL cM cMT hch
  have hWag := hWag_of_endSel St.O₂ hr hsw hwp hpP hH hbal hE cM cMT hch
  have hL₂ := Prof.isPaddedInverse_properPaddedInverse P₂
  have h0₂ := Prof.properPadded_zero_notMem P₂
  have hl₂ := Prof.properPadded_last_notMem P₂
  have hW0 := constantCoeff_boardW_ne_zero hL₂ h0₂ hl₂
  have dL : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ - w) :=
    isCut_of_antiT _ (by omega) (by rwa [show Prof.span P₂ + 1 - (Prof.span P₂ - w) = w + 1 by
      omega])
  have dT : IsCut (antiT (Prof.properPaddedInverse P₂)) (Prof.span P₂ - w) :=
    isCut_antiT_of _ (by rwa [show Prof.span P₂ + 1 - (Prof.span P₂ - w) = w + 1 by omega])
  obtain ⟨d2, d1⟩ := board_turn_blocks (a := Prof.span P₂ - w) (by omega) hL₂ h0₂ hl₂ cM cMT dL dT
  have hG := isUnit_det_gram (w := w) hW0
  have hGs := gram_symm (w := w) (K := LambdaField)
    (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
  have hpair : ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
        (Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) *ᵥ x) := by
    intro x hx
    have h := hpaired x hx
    rw [adj_sub, d2, adj_adj hG hGs] at h
    rw [d2, d1]
    convert h using 2
    abel
  obtain ⟨E, hEA1, hET1, hEA2, hET2⟩ :=
    exists_endHeads_of_board (a := Prof.span P₂ - w) (by omega) hL₂ h0₂ hl₂ cM cMT dL dT hpair
  obtain ⟨hbalF, hbalR⟩ := bal_mate_of_isCut P₂ hpP cF1 cFR
  have hS3 : p ≤ ((s.toPNat' : ℕ+) : ℕ) := by rw [Nat.toPNat'_coe]; simpa [St.hs] using hps
  have hmw : Prof.span P₂ - w + (w + 1) = Prof.span P₂ + 1 := by omega
  have hB : ∀ i k, LetterFree s.toPNat'
      ((fun _ : ℤˣ => Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        p p (w + 1)) 1 i k) := fun i k =>
    blk_projOp_letterFree hwp hS3 hL₂ h0₂ (by omega) (by omega) hbalF (by omega) cF1 cF2 i k
  have hT : ∀ τ i k, LetterFree s.toPNat' (E.T τ i k) := fun τ i k =>
    endHeads_T_letterFree hwp hS3 hL₂ h0₂ hl₂ (by omega) (by omega) hbalF hbalR (by omega) dL
      (by rw [hmw]; exact isCut_top _) dT (by rw [hmw]; exact isCut_top _) E hET1 hET2 τ i k
  have hρ : ∀ j, LetterFree s.toPNat'
      (rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) j /
        rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) (Fin.last w)) :=
    fun j => rho_ratio_letterFree_of_bal hwp hS3 hL₂ h0₂ hl₂ (by omega) (by omega) hbalF hbalR j
  obtain ⟨ε, hPf⟩ := compProfile_schur_occ St.O₂ hr
  have hspanPc : Prof.span (compProfile (St.O₂.flags.comp 0 hr)) = p + w := by
    rw [span_compProfile]
    show St.O₂.e 0 - St.O₂.a 1 = p + w
    omega
  have hw0 : 0 < Prof.span (compProfile (St.O₂.flags.comp 0 hr)) := by omega
  obtain ⟨hfP, cP, r, hfe, hc, hcL, hr', hS⟩ := prime_data_of_cell St.hf St.hs St.hd St.O₁
    (compProfile (St.O₂.flags.comp 0 hr)) ε hPf (hspanPc.trans hsw) hw0
  have hdata := freeFirstBorderDataAt_of_setting_guard_M (S := s.toPNat') St hsa hsw hW0 E
    (fun _ => Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      p p (w + 1)) 1 (compProfile (St.O₂.flags.comp 0 hr)) hw0 hfP hfe hc hcL hr' hS ε hPf hspanPc
    hB hT hρ hWag
    (by
      intro B₂ hpt hps' hBL ⟨LY', CY', IY', h', hBY⟩ x _
      obtain ⟨e1, e2, e3⟩ := isChildBoard_unique St.O₂.mate h' hch
      subst e1 e2 e3
      have key := hmate_first E B₂ hpt hps' hsw hY h0Y hlY cY1 cY2 hBY (fun i hi => hgram i hi)
        (by rw [hBL]; exact hEA1) (by rw [hBL]; exact hini)
        (fun _ => Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          p p (w + 1)) (by rw [hBL])
      rw [key, Matrix.add_mulVec])
    (by rw [hET1, hET2]; exact hsrcSums)
  have hlift := hlift_of_profileOcc St.hf St.O₂ St.hs St.hd
  have hff := freeFirst_at_of_border_data St.hf hW0 hlift E
    (fun _ => Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      p p (w + 1)) 1 hdata
  intro x hx
  have := hff x hx
  rw [hET1] at this
  exact this

end SkewRestorationClock.Cell
