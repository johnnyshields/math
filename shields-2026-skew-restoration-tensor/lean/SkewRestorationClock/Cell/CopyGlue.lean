/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyGlue.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyBorderFirst
import SkewRestorationClock.Cell.CopyWire
import SkewRestorationClock.Grid.BorderMate
import SkewRestorationClock.Grid.FieldCondition
import SkewRestorationClock.Grid.LocalInverse

/-!
# `eq:free-first`: assembly from the border data

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`, `eq:free-first`).

* `board_eq_of_sel`: two padded inverses of `M_𝓗` of the same span with equal selections are equal;
* `G_small_of_matched`: the matched boards of `Grid.matched_G_small_sel` (with their window
  selections) are the border boards `Z` of two `BorderHeads` with the same window selections, so the
  `G` of the two `Z` are congruent modulo `f` in the degrees `d < m`, `s < m - d`;
* `freeFirst_vec_of_border_data`: for a read `σ`, the vector identity
  `B_1^σ b = T_σ b` for a letter-free `b ∈ R` follows from
  1. two `BorderHeads` `B₂` (mate) and `B₁` (source) of equal span `m`, with the congruence `hG` of
     the `G` of their border boards (supplied by `G_small_of_matched` and `Grid.matched_G_small_sel`,
     `Grid.border_G_congruence`; the boards of `borderHeads_first` come from
     `Grid.forward_border_agree`/`turned_next_agree`, lane-grid1),
  2. `RegSer f d` (`LocSeries`) of both `G`: `regSer_gOf_of_low` reduces it to `LowCoeffs S d` of the
     forward and the turned input of each border board (lane-grid1's `LowCoeffs`; the forward one
     from `Grid.lowCoeffs_parent`/`mate_lowCoeffs` through `forward_border_agree` and
     `lowCoeffs_of_agree`, the turned one from the child inputs, `ChildLoc`); those two
     `LowCoeffs` statements are the remaining inputs,
  3. a tangent driver `D₀` (`FSmall f (D₀ f)`, from `D χ = 0`, lane-strip1's `deriv_chi_lift` /
     lane-comp2's `Compensation.fsmall_deriv_of_chi_fixed`) with `IsVariation` for `φ = z^p b` (the
     driver itself, lane-comp2's `Direction.fcirc`, is not yet matched to `z^p b`),
  4. the head identifications `hmate : (B_L + B_Y) b = B_1^σ b + T_{-σ} b` (the mate's child head is
     the opposite terminal head, `last_head_block`/`CellBlocksEq` of the cell) and
     `hsrc : (B_L + B_Y) b = (T_+ + T_-) b` on the source (the paired sum, `lem:paired`),
  5. the lift `hlift` (lane-comp2's `eq_zero_of_letterFree_of_fSmall_gen`) and letter-freeness of the
     head matrices and of `b`,
  6. the side conditions `p + w ≤ min (a_1 - 1) s` (`w < s < a_1`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid SkewRestorationClock.Domino SkewRestorationClock.Compensation Matrix PowerSeries

theorem board_eq_of_sel {m : ℕ} {L L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I C' I' : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) L' C' I') (hC : C = C') (hI : I = I') : L = L' := by
  subst hC; subst hI; exact hL.unique hL'

theorem finset_eq_of_sel {m : ℕ} {C C' : Finset (Fin (m + 1))} {P : ℕ → Prop}
    (h : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C ↔ P x)
    (h' : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C' ↔ P x) : C = C' := by
  ext c
  have := c.2
  rw [show c = ⟨c, this⟩ from rfl, h _ this, h' _ this]

/-- The `G` of the border boards of two `BorderHeads` whose windows are the windows of the borders
matched by `matched_G_small_sel` are congruent modulo `f`. -/
theorem G_small_of_matched {f : Lambda} (hf : Prime f) {m n₁ n₂ t₁ t₂ s₁ s₂ : ℕ}
    [NeZero n₁] [NeZero n₂] (B₁ : BorderHeads jtSeries m n₁ t₁ s₁)
    (B₂ : BorderHeads jtSeries m n₂ t₂ s₂)
    {L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))}
    (hL₁ : IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁)
    (hL₂ : IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂)
    {P₁ Q₁ P₂ Q₂ : ℕ → Prop}
    (hC₁ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C₁ ↔ P₁ x)
    (hI₁ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I₁ ↔ Q₁ x)
    (hC₂ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C₂ ↔ P₂ x)
    (hI₂ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I₂ ↔ Q₂ x)
    (hB₁C : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ B₁.CZ ↔ P₁ x)
    (hB₁I : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ B₁.IZ ↔ Q₁ x)
    (hB₂C : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ B₂.CZ ↔ P₂ x)
    (hB₂I : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ B₂.IZ ↔ Q₂ x)
    {s : ℕ} (hG : ∀ d, d < m → s < m - d →
      FSmall f (coeff d (gOf m jtSeries L₁) - coeff d (gOf m jtSeries L₂))) :
    ∀ d, d < m → s < m - d →
      FSmall f (coeff d (gOf m jtSeries B₁.Z) - coeff d (gOf m jtSeries B₂.Z)) := by
  have hZ₁ : IsPaddedInverse (mulMat m jtSeries) B₁.Z B₁.CZ B₁.IZ := by
    have := B₁.hZ; rwa [toep_eq_mulMat_gen] at this
  have hZ₂ : IsPaddedInverse (mulMat m jtSeries) B₂.Z B₂.CZ B₂.IZ := by
    have := B₂.hZ; rwa [toep_eq_mulMat_gen] at this
  have e₁ : L₁ = B₁.Z := board_eq_of_sel hL₁ hZ₁ (finset_eq_of_sel hC₁ hB₁C) (finset_eq_of_sel hI₁ hB₁I)
  have e₂ : L₂ = B₂.Z := board_eq_of_sel hL₂ hZ₂ (finset_eq_of_sel hC₂ hB₂C) (finset_eq_of_sel hI₂ hB₂I)
  subst e₁; subst e₂
  exact hG

/-- **`B_1^σ b = T_σ b`**, from the border data (see the module docstring for the inputs and who
supplies them). -/
theorem freeFirst_vec_of_border_data {f : Lambda} (hf : Prime f) {S : ℕ+} {w : ℕ}
    {W : LambdaField⟦X⟧} {m n₁ n₂ t₁ t₂ s₁ s₂ p d : ℕ} [NeZero n₁] [NeZero n₂]
    (B₁ : BorderHeads jtSeries m n₁ t₁ s₁) (B₂ : BorderHeads jtSeries m n₂ t₂ s₂)
    (hpt₁ : p + w ≤ t₁) (hps₁ : p + w ≤ s₁) (hpt₂ : p + w ≤ t₂) (hps₂ : p + w ≤ s₂)
    (hd : p + w ≤ d) (hdm : d ≤ m)
    (hreg₁ : RegSer f d (gOf m jtSeries B₁.Z)) (hreg₂ : RegSer f d (gOf m jtSeries B₂.Z))
    (hG : SmallTo f d (gOf m jtSeries B₁.Z - gOf m jtSeries B₂.Z))
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ) (b : Fin (w + 1) → LambdaField)
    (D₀ : DerOn LambdaField) (hloc : LocDer f D₀)
    (hD : FSmall f (D₀ (algebraMap Lambda LambdaField f)))
    (hvar : IsVariation D₀ m jtSeries (PowerSeries.X ^ p * ofVec w b))
    (hmate : B₂.headSum p w hpt₂ hps₂ *ᵥ b = B1 σ *ᵥ b + E.T (-σ) *ᵥ b)
    (hsrc : B₁.headSum p w hpt₁ hps₁ *ᵥ b = (E.T 1 + E.T (-1)) *ᵥ b)
    (hlift : ∀ x : LambdaField, LetterFree S x → FSmall f x → x = 0)
    (hB : ∀ i j, LetterFree S (B1 σ i j)) (hT : ∀ τ i j, LetterFree S (E.T τ i j))
    (hb : ∀ i, LetterFree S (b i)) :
    B1 σ *ᵥ b = E.T σ *ᵥ b := by
  refine freeFirst_of_small_letterFree hlift E (fun τ => B1 σ) (fun τ => hB) hT σ hb ?_
  intro i
  have h := border_vec_congr hf B₁ B₂ hpt₁ hps₁ hpt₂ hps₂ hd hdm hreg₁ hreg₂ hG D₀ hloc hD b hvar i
  rw [Matrix.sub_mulVec, hsrc, hmate, Pi.sub_apply] at h
  have h2 := FSmall.neg hf h
  convert h2 using 1
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Low coefficients transfer across an agreement of series. -/
theorem lowCoeffs_of_agree {S : ℕ+} {n : ℕ} {U V : PowerSeries LambdaField}
    (hU : LowCoeffs S n U) (hag : ∀ j ≤ n, coeff j U = coeff j V) : LowCoeffs S n V :=
  fun j hj => by rw [← hag j hj]; exact hU j hj

/-- **`RegSer` of `G` of a border board from low coefficients of its two inputs.**  If the forward
and the turned input of `Z` have coefficients through `d` free of `h_S` (the forward one by
`Grid.lowCoeffs_parent` and `forward_border_agree`, the turned one by the child board's inputs,
`Grid.ChildLoc`), then `G(Z) = U^* U` is regular at `f = c h_S + r` through degree `d`. -/
theorem regSer_gOf_of_low {f c r : Lambda} (hf : Prime f) {S : ℕ+}
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hrS : S ∉ r.vars)
    {m d : ℕ} (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hF : LowCoeffs S d (unitU m Z jtSeries)) (hT : LowCoeffs S d (unitU m (antiT Z) jtSeries)) :
    RegSer f d (gOf m jtSeries Z) :=
  LowCoeffs.locSeries hf hfe hc hcS hrS (LowCoeffs.mul hT hF)

/-- **`RegSer` of `G` of a border board from its minor.**  If the sorted minor of the selection of
`Z` is prime to `f` (`MateData.valid_border`: the border minor is `cof · X_top + rest` with `cof`
prime to `f`), every entry of `Z` and of its turn is regular at `f` (`entries_floc_of_padded`), so
`U`, `U^*` and `G = U^* U` are regular through every degree `≤ m`.  This replaces the
`LowCoeffs` route of `regSer_gOf_of_low` (which only reaches degrees `< p ≤ S`). -/
theorem regSer_gOf_of_minor {f : Lambda} (hf : Prime f) {m : ℕ}
    {Z : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hZ : IsPaddedInverse (mulMat m jtSeries) Z C I)
    (hne : bd toep (valSet I) (valSet C) ∉ Ideal.span {f}) {d : ℕ} (hd : d ≤ m) :
    RegSer f d (gOf m jtSeries Z) := by
  have hent := entries_floc_of_padded hf hZ hne
  have hU : LocSeries f m (unitU m Z jtSeries) := locSeries_unitU_of_entries hf hent
  have hU' : LocSeries f m (unitU m (antiT Z) jtSeries) :=
    locSeries_unitU_of_entries hf (fun x y => by rw [antiT_apply]; exact hent _ _)
  intro k hk
  unfold gOf
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_induction _ (FLoc f) (fun a b ha hb => FLoc.add hf ha hb) (FLoc.zero hf)
    (fun x hx => ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact FLoc.mul hf (hU' _ (by omega)) (hU _ (by omega))

/-- **The minor of a border board is the inner minor** of the mate: for the border board `Z_i`
with the window selections of `border_board_sel` and `a_i = 0`, `bd toep (valSet I) (valSet C)` is
`innerMinor i`, prime to `f` by `MateData.inner_ne`.  Hence `regSer_gOf_of_minor` applies to
`Z_1` (first border, `a_0 = 0`) with no further hypothesis on the minor. -/
theorem border_minor_first_ne {f : Lambda} {s : ℕ} (D : MateData f s) (ha0 : D.a 0 = 0)
    {CZ IZ : Finset (Fin (D.e 0 + 1))}
    (hCZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ CZ ↔
      x ∈ window D.Qc 0 (D.e 0 + 1))
    (hIZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ IZ ↔
      x ∈ window D.Qr 0 (D.e 0 + 1)) :
    bd toep (valSet IZ) (valSet CZ) ∉ Ideal.span {f} := by
  have hv : ∀ (A : Finset (Fin (D.e 0 + 1))) (Q : Finset ℕ),
      (∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ A ↔ x ∈ window Q 0 (D.e 0 + 1)) →
      valSet A = window Q 0 (D.e 0 + 1) := by
    intro A Q h
    ext c
    rw [mem_valSet]
    constructor
    · rintro ⟨hc, hm⟩; exact (h c hc).1 hm
    · intro hc
      have : c < D.e 0 + 1 := by
        simp only [window, above, Finset.mem_filter] at hc; exact hc.2
      exact ⟨this, (h c this).2 hc⟩
  rw [hv IZ D.Qr hIZ, hv CZ D.Qc hCZ]
  have := D.inner_ne 0 (Nat.zero_le _)
  rw [innerMinor, ha0] at this
  exact this

/-- **`RegSer` of `G` of the first border board of a mate**, for every degree `≤ e_0`. -/
theorem regSer_gOf_first {f : Lambda} (hf : Prime f) {s : ℕ} (D : MateData f s) (ha0 : D.a 0 = 0)
    {LZ : Matrix (Fin (D.e 0 + 1)) (Fin (D.e 0 + 1)) LambdaField}
    {CZ IZ : Finset (Fin (D.e 0 + 1))}
    (hZ : IsPaddedInverse (mulMat (D.e 0) jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ CZ ↔
      x ∈ window D.Qc 0 (D.e 0 + 1))
    (hIZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ IZ ↔
      x ∈ window D.Qr 0 (D.e 0 + 1)) {d : ℕ} (hd : d ≤ D.e 0) :
    RegSer f d (gOf (D.e 0) jtSeries LZ) :=
  regSer_gOf_of_minor hf hZ (border_minor_first_ne D ha0 hCZ hIZ) hd

/-- The empty selection is padded-inverted by `0` (used for the degenerate instance). -/
theorem isPaddedInverse_empty (m : ℕ) :
    IsPaddedInverse (toep (m + 1) jtSeries) (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
      ∅ ∅ := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- **Non-vacuity of `BorderHeads`** (degenerate): the empty selections, with all boards `0`.  The
nondegenerate instances are `borderHeads_first`, `borderHeads_first_profile`. -/
noncomputable def borderHeads_empty (m n t s : ℕ) [NeZero n] (ht : t < m + 1) (htn : t < n) (hs : s < m + 1) :
    BorderHeads jtSeries m n t s where
  Z := 0
  CZ := ∅
  IZ := ∅
  hZ := isPaddedInverse_empty m
  h0Z := by simp
  hlZ := by simp
  L := 0
  C := ∅
  I := ∅
  hL := by
    refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  h0 := by simp
  ht := ht
  htn := htn
  hcutZ := fun _ _ _ _ => rfl
  hcutL := fun _ _ _ _ => rfl
  hC := fun x => by simp
  hI := fun x => by simp
  Y := 0
  CY := ∅
  IY := ∅
  hY := isPaddedInverse_empty s
  h0Y := by simp
  hs := hs
  hcutT := fun _ _ _ _ => rfl
  hCY := fun x => by simp
  hIY := fun x => by simp

end SkewRestorationClock.Cell
