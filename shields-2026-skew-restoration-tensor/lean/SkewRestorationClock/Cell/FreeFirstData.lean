/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstData.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeFirstDriver
import SkewRestorationClock.Cell.FreeFirstAssembly
import SkewRestorationClock.Windows.BordersWinUAgree

/-!
# `FreeFirstBorderDataAt` from the two borders, the driver and the head sums

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

`freeFirstBorderDataAt_of_borders` assembles the border data of one read: the two `BorderHeads`
of a common top with regular `G` and a small difference, the exact derivation of the driver of the
cell (`driver_of_cell`, scaled to `Λ` by `exists_letterFree_multiple`), and the named head-sum
identities `hmate`, `hsrc` and the letter-freeness of the head matrices and of the basis of `R_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Grid SkewRestorationClock.Ribbon Matrix
  PowerSeries MvPolynomial

/-- `ρ` vanishes on the basis `b_j` of `R_0`. -/
theorem rho_r0Basis {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (j : Fin (w + 1)) :
    rhoRow w W ⬝ᵥ r0Basis w W j = 0 := by
  have hρ : rhoRow w W (Fin.last w) ≠ 0 := by simpa [rhoRow] using hW
  simp only [r0Basis, dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp
  ring

/-- The basis `b_j` has entries free of `h_S` when the ratios `ρ_j / ρ_w` are. -/
theorem letterFree_r0Basis {w : ℕ} {S : ℕ+} {W : LambdaField⟦X⟧}
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w))) (j : Fin (w + 1))
    (i : Fin (w + 1)) : LetterFree S (r0Basis w W j i) := by
  simp only [r0Basis, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  refine LetterFree.sub ?_ (LetterFree.mul (hρ j) ?_) <;> split_ifs
  · exact LetterFree.one
  · exact LetterFree.zero
  · exact LetterFree.one
  · exact LetterFree.zero

/-- A derivation of a field kills integers. -/
theorem derOn_intCast {K : Type*} [Field K] (D : DerOn K) (n : ℤ) : D (n : K) = 0 :=
  D.map_intCast n

/-- A derivation of `Frac Λ` sees an integer unit as a constant. -/
theorem derOn_unit_mul (f : Lambda) (ε : ℤˣ) (D : DerOn LambdaField) :
    D (algebraMap Lambda LambdaField (((ε : ℤ) : Lambda) * f)) =
      algebraMap Lambda LambdaField ((ε : ℤ) : Lambda) * D (algebraMap Lambda LambdaField f) := by
  have h0 : D (algebraMap Lambda LambdaField ((ε : ℤ) : Lambda)) = 0 := by
    rw [map_intCast]
    exact derOn_intCast D _
  rw [map_mul, derOn_mul, h0]; simp

/-- Regularity at an associate prime. -/
theorem floc_of_unit_mul {f : Lambda} (ε : ℤˣ) {x : LambdaField}
    (h : FLoc (((ε : ℤ) : Lambda) * f) x) : FLoc f x := by
  obtain ⟨a, b, hb, hab⟩ := h
  have hsp : Ideal.span {((ε : ℤ) : Lambda) * f} = Ideal.span {f} :=
    Ideal.span_singleton_mul_left_unit ((Units.isUnit ε).map (Int.castRingHom Lambda)) f
  rw [hsp] at hb
  exact ⟨a, b, hb, hab⟩

/-- **Smallness transports along a unit.** -/
theorem fsmall_of_unit_mul {f : Lambda} (ε : ℤˣ) {y : LambdaField}
    (h : FSmall (((ε : ℤ) : Lambda) * f)
      (algebraMap Lambda LambdaField ((ε : ℤ) : Lambda) * y)) : FSmall f y := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have hsp : Ideal.span {((ε : ℤ) : Lambda) * f} = Ideal.span {f} :=
    Ideal.span_singleton_mul_left_unit ((Units.isUnit ε).map (Int.castRingHom Lambda)) f
  rw [hsp] at ha hb
  refine ⟨((ε : ℤ) : Lambda) * a, b, Ideal.mul_mem_left _ _ ha, hb, ?_⟩
  have hεε : algebraMap Lambda LambdaField ((ε : ℤ) : Lambda) *
      algebraMap Lambda LambdaField ((ε : ℤ) : Lambda) = 1 := by
    rw [← map_mul]; norm_cast; simp [Int.units_mul_self]
  rw [map_mul, ← hab]
  calc y * algebraMap Lambda LambdaField b
      = (algebraMap Lambda LambdaField ((ε : ℤ) : Lambda) *
        algebraMap Lambda LambdaField ((ε : ℤ) : Lambda)) *
        (y * algebraMap Lambda LambdaField b) := by
        rw [hεε, one_mul]
    _ = _ := by ring

/-- **`hWag` from `UAgreeBelow`**: if the forward and turned inputs of the mate profile `Q` and of
the cell profile `P` agree below `p`, the series `W` of their boards agree through degree `w < p`. -/
theorem hWag_of_uagree {n n' p w : ℕ} (hw : w < p) {Q : Profile n} {P : Profile n'}
    (h : UAgreeBelow p Q P) :
    ∀ i, i ≤ w → coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      coeff i (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) :=
  fun i hi => (h.wOf (by omega)).symm

/-- **`FreeFirstBorderDataAt` from the borders, the driver and the head sums.**  The borders `B₁`
(source) and `B₂` (mate) have a common top `m` with `G` regular at `f` through degree `d` and
`G(Z₁) - G(Z₂)` small through `d`; `P` is the cell profile (span `p + w`, `P.schur = ε f` linear in
its top letter) whose board coefficients of `W` through degree `w` are those of `W`; `hmate` and
`hsrc` are the head-sum identities on `R_0`; the head matrices and the ratios `ρ_j / ρ_w` are free
of `h_S`. -/
theorem freeFirstBorderDataAt_of_borders {S : ℕ+} {w m p d : ℕ} {W : LambdaField⟦X⟧} {f : Lambda}
    (hp : 1 ≤ p) (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ) {n₁ n₂ t₁ t₂ s₁ s₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (B₁ : BorderHeads jtSeries m n₁ t₁ s₁) (B₂ : BorderHeads jtSeries m n₂ t₂ s₂)
    (hpt₁ : p + w ≤ t₁) (hps₁ : p + w ≤ s₁) (hpt₂ : p + w ≤ t₂) (hps₂ : p + w ≤ s₂)
    (hd₁ : p + w ≤ d) (hd₂ : d ≤ m)
    (hreg₁ : RegSer f d (gOf m jtSeries B₁.Z)) (hreg₂ : RegSer f d (gOf m jtSeries B₂.Z))
    (hG : SmallTo f d (gOf m jtSeries B₁.Z - gOf m jtSeries B₂.Z))
    {n' : ℕ} (P : Profile n') (hw0 : 0 < Prof.span P) {cP r : Lambda} (hfP : Prime P.schur)
    (hfe : P.schur = cP * X (⟨Prof.span P, hw0⟩ : ℕ+) + r) (hc : cP ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars) (hr : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars)
    (hS : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspan : Prof.span P = p + w)
    (hm1 : Prof.span P + 1 ≤ m)
    (hWag : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = coeff i W)
    (hmate : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      B₂.headSum p w hpt₂ hps₂ *ᵥ x = B1 σ *ᵥ x + E.T (-σ) *ᵥ x)
    (hsrc : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      B₁.headSum p w hpt₁ hps₁ *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x)
    (hB : ∀ i k, LetterFree S (B1 σ i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w))) :
    FreeFirstBorderDataAt f S m p E B1 σ := by
  intro j
  obtain ⟨c, hc0, hcS, y, hy⟩ :=
    exists_letterFree_multiple (r0Basis w W j) (letterFree_r0Basis hρ j)
  have hcF : algebraMap Lambda LambdaField c ≠ 0 := fun h =>
    hc0 ((IsFractionRing.injective Lambda LambdaField) (by simpa using h))
  have hu : (algebraMap Lambda LambdaField c • r0Basis w W j) =
      fun i => algebraMap Lambda LambdaField (y i) := by
    funext i; rw [hy i, Pi.smul_apply, smul_eq_mul]
  have hρu : rhoRow w W ⬝ᵥ (algebraMap Lambda LambdaField c • r0Basis w W j) = 0 := by
    rw [dotProduct_smul, rho_r0Basis hW0, smul_zero]
  obtain ⟨D₀, hloc, hsm, hvar⟩ := driver_of_cell_at P hp hspan hw0 hfP hfe hc hcL hr hS hWag y
    (by rw [← hu]; exact hρu) hm1
  refine ⟨algebraMap Lambda LambdaField c, hcF, n₁, n₂, t₁, t₂, s₁, s₂, d, inferInstance,
    inferInstance, B₁, B₂, hpt₁, hps₁, hpt₂, hps₂, hd₁, hd₂, hreg₁, hreg₂, hG,
    ⟨D₀, ?_, ?_, ?_⟩, hmate _ hρu, hsrc _ hρu, hB, hT, fun i => ?_⟩
  · intro a
    rw [hPf] at hloc
    exact floc_of_unit_mul ε (hloc a)
  · refine fsmall_of_unit_mul ε ?_
    rw [← derOn_unit_mul f ε D₀, ← hPf]
    exact hsm
  · rw [hu]; exact hvar
  · rw [Pi.smul_apply, smul_eq_mul]
    exact LetterFree.mul ⟨c, 1, hcS, by simp, one_ne_zero, by simp⟩ (letterFree_r0Basis hρ j i)

/-- **The named inputs of `eq:free-first` for one read, as one bundle.**  Each field names its
producer:
* `hmate`: the head sum of the mate border on `R_0` is `B_1^σ` plus the opposite terminal head
  (`CopyHeadAction.bigP_eq_projOp` for `B_1^σ`; the gauge change
  `CopyGaugeCut.CellRead.terminal_block_eq_of_cut` with the cut at `g + p`,
  `CopyPrime.hcut_of_heights`, and `CopyWindow.hT_window` for `E.T`);
* `hsrc`: the head sum of the source border on `R_0` is the common terminal sum
  (`CopyInputs.hsrc_of_profiles`, `CopyNeutralCap.hneut_of_cap_pair` with the caps of the source);
* `hB`, `hT`: the head matrices are free of `h_S` (`CopyInputs.bigP_head_letterFree_of_bal`,
  `CopyInputs.lowCoeffs_unitU_of_bal`);
* `hρ`: the ratios `ρ_j / ρ_w` are free of `h_S` (`CopyInputs.lowCoeffs_W_of_cell`);
* `hWag`: the coefficients of `W` through degree `w` are those of the board of the cell profile `P`
  (`hWag_of_uagree` from `Windows.UAgreeBelow`, the first-window equality of the cell). -/
structure FreeFirstNamedInputs {S : ℕ+} {w m p : ℕ} {W : LambdaField⟦X⟧}
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ) {n₁ n₂ t₁ t₂ s₁ s₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (B₁ : BorderHeads jtSeries m n₁ t₁ s₁) (B₂ : BorderHeads jtSeries m n₂ t₂ s₂)
    (hpt₁ : p + w ≤ t₁) (hps₁ : p + w ≤ s₁) (hpt₂ : p + w ≤ t₂) (hps₂ : p + w ≤ s₂)
    {n' : ℕ} (P : Profile n') : Prop where
  hmate : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
    B₂.headSum p w hpt₂ hps₂ *ᵥ x = B1 σ *ᵥ x + E.T (-σ) *ᵥ x
  hsrc : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
    B₁.headSum p w hpt₁ hps₁ *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x
  hB : ∀ i k, LetterFree S (B1 σ i k)
  hT : ∀ τ i k, LetterFree S (E.T τ i k)
  hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w))
  hWag : ∀ i, i ≤ w →
    coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = coeff i W


/-- `freeFirstBorderDataAt_of_borders` with the named inputs as one bundle. -/
theorem freeFirstBorderDataAt_of_inputs {S : ℕ+} {w m p d : ℕ} {W : LambdaField⟦X⟧} {f : Lambda}
    (hp : 1 ≤ p) (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ) {n₁ n₂ t₁ t₂ s₁ s₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (B₁ : BorderHeads jtSeries m n₁ t₁ s₁) (B₂ : BorderHeads jtSeries m n₂ t₂ s₂)
    (hpt₁ : p + w ≤ t₁) (hps₁ : p + w ≤ s₁) (hpt₂ : p + w ≤ t₂) (hps₂ : p + w ≤ s₂)
    (hd₁ : p + w ≤ d) (hd₂ : d ≤ m)
    (hreg₁ : RegSer f d (gOf m jtSeries B₁.Z)) (hreg₂ : RegSer f d (gOf m jtSeries B₂.Z))
    (hG : SmallTo f d (gOf m jtSeries B₁.Z - gOf m jtSeries B₂.Z))
    {n' : ℕ} (P : Profile n') (hw0 : 0 < Prof.span P) {cP r : Lambda} (hfP : Prime P.schur)
    (hfe : P.schur = cP * X (⟨Prof.span P, hw0⟩ : ℕ+) + r) (hc : cP ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars) (hr : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars)
    (hS : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspan : Prof.span P = p + w)
    (hm1 : Prof.span P + 1 ≤ m)
    (H : FreeFirstNamedInputs (S := S) E B1 σ B₁ B₂ hpt₁ hps₁ hpt₂ hps₂ P) :
    FreeFirstBorderDataAt f S m p E B1 σ :=
  freeFirstBorderDataAt_of_borders hp hW0 E B1 σ B₁ B₂ hpt₁ hps₁ hpt₂ hps₂ hd₁ hd₂ hreg₁ hreg₂ hG
    P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1 H.hWag H.hmate H.hsrc H.hB H.hT H.hρ

end SkewRestorationClock.Cell
