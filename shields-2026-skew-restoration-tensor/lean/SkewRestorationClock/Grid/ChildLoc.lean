/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChildLoc.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.LocalInverse
import SkewRestorationClock.Grid.BorderComparisonAssembly

/-!
# The inputs of the incident child are regular at `f`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "Only regular truncated coefficients were divided".

The board `Y` of the occurrence `k` of a mate has the sorted minor `±ε ∂_{h_s} f`, prime to `f`
(`hd`), so its inverse has entries regular at `f` (`entries_floc_of_padded`) and all coefficients
of its forward input `U_Y` and turned input `U_{Y*}` are regular at `f`
(`child_locSeries`, `child_locSeries_turned`).  This removes the regularity of `U_{Y*}` from the
field condition of `lem:calibration`: only `U_H` and `U_T` remain (`BorderInputLow'`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries MvPolynomial

variable {f : Lambda} {s : ℕ}

/-- **The occurrence minor is prime to `f`.** -/
theorem child_minor_not_mem (D : MateData f s) (hs : 0 < s) {k : ℕ} (hk : k < D.r)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e k = ((ε : ℤ) : Lambda) * f) :
    bd toep (window D.Qr (D.a (k + 1)) (D.e k + 1)) (window D.Qc (D.a (k + 1)) (D.e k + 1)) ∉
      Ideal.span {f} := by
  obtain ⟨ε, hε⟩ := hε
  have hea := D.e_eq k hk
  have hlt : D.a (k + 1) < D.e k := by omega
  have hei : D.e k ∉ D.Qr := D.data.e_not_mem k (by omega)
  have hai : D.a (k + 1) ∉ D.Qc := D.data.a_not_mem (k + 1) hk
  have hcard : (window D.Qr (D.a (k + 1)) (D.e k + 1)).card =
      (window D.Qc (D.a (k + 1)) (D.e k + 1)).card := D.occ_window_card hk
  have hrows : ∀ w ∈ window D.Qr (D.a (k + 1)) (D.e k + 1), w < D.e k := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hw.2) with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hei
  have hcols : ∀ w ∈ window D.Qc (D.a (k + 1)) (D.e k + 1), D.a (k + 1) < w := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    rcases lt_or_eq_of_le hw.1.2 with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hai
  have hocc : bd toep (insert (D.e k) (window D.Qr (D.a (k + 1)) (D.e k + 1)))
      (insert (D.a (k + 1)) (window D.Qc (D.a (k + 1)) (D.e k + 1))) =
      (((ε : ℤ) : Lambda)) * f := by
    rw [← hε]
    unfold occMinor
    rw [window_insert_row hlt.le, window_insert_col hlt.le]
  have hℓ : ((s.toPNat' : ℕ+) : ℕ) = D.e k - D.a (k + 1) := by
    rw [Nat.toPNat'_coe, if_pos hs]; omega
  have hu : s.toPNat' ∉ ((((ε : ℤ) : Lambda)) : Lambda).vars := free_unit _ ε
  have key := corner_coeff rfl hcard.symm hrows hcols hlt s.toPNat' hℓ hu hocc
  intro hmem
  have h1 : ((ε : ℤ) : Lambda) * pderiv s.toPNat' f ∈ Ideal.span {f} := by
    rw [← key]; exact Ideal.mul_mem_left _ _ hmem
  apply hd
  have h2 : pderiv s.toPNat' f = (((ε⁻¹ : ℤˣ) : ℤ) : Lambda) * (((ε : ℤ) : Lambda) *
      pderiv s.toPNat' f) := by
    rw [← mul_assoc]
    have : (((ε⁻¹ : ℤˣ) : ℤ) : Lambda) * ((ε : ℤ) : Lambda) = 1 := by
      have := ε.inv_mul
      exact_mod_cast congrArg (fun z : ℤ => (z : Lambda)) this
    rw [this, one_mul]
  rw [h2]
  exact Ideal.mul_mem_left _ _ h1

/-- **The entries of the child board are regular at `f`.** -/
theorem child_entries_floc (hf : Prime f) (D : MateData f s) (hs : 0 < s) {k : ℕ} (hk : k < D.r)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e k = ((ε : ℤ) : Lambda) * f)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard D k LY CY IY) : ∀ x y, FLoc f (LY x y) := by
  obtain ⟨hY, hCY, hIY⟩ := h
  have hea := D.e_eq k hk
  have hnot := child_minor_not_mem D hs hk hd hε
  have hW : window D.Qr (D.a (k + 1)) (D.e k + 1) =
      (valSet IY).image fun x => x + D.a (k + 1) := by
    ext w
    simp only [Finset.mem_image, mem_valSet]
    constructor
    · intro hw
      have hw' := hw
      simp only [window, above, Finset.mem_filter] at hw'
      refine ⟨w - D.a (k + 1), ⟨by omega, (hIY _ (by omega)).2 ?_⟩, by omega⟩
      have : D.a (k + 1) + (w - D.a (k + 1)) = w := by omega
      rw [this]; exact hw
    · rintro ⟨x, ⟨hx, hmem⟩, rfl⟩
      have := (hIY x hx).1 hmem
      rw [show x + D.a (k + 1) = D.a (k + 1) + x from add_comm _ _]
      exact this
  have hW' : window D.Qc (D.a (k + 1)) (D.e k + 1) =
      (valSet CY).image fun x => x + D.a (k + 1) := by
    ext w
    simp only [Finset.mem_image, mem_valSet]
    constructor
    · intro hw
      have hw' := hw
      simp only [window, above, Finset.mem_filter] at hw'
      refine ⟨w - D.a (k + 1), ⟨by omega, (hCY _ (by omega)).2 ?_⟩, by omega⟩
      have : D.a (k + 1) + (w - D.a (k + 1)) = w := by omega
      rw [this]; exact hw
    · rintro ⟨x, ⟨hx, hmem⟩, rfl⟩
      have := (hCY x hx).1 hmem
      rw [show x + D.a (k + 1) = D.a (k + 1) + x from add_comm _ _]
      exact this
  rw [hW, hW', bd_toep_shift _ _ (by rw [card_valSet, card_valSet]; exact (padded_card_eq hY).symm)]
    at hnot
  exact entries_floc_of_padded hf hY hnot

/-- **The coefficients of `U_Y` are regular at `f`.** -/
theorem child_locSeries (hf : Prime f) (D : MateData f s) (hs : 0 < s) {k : ℕ} (hk : k < D.r)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e k = ((ε : ℤ) : Lambda) * f)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard D k LY CY IY) : LocSeries f s (unitU s LY jtSeries) :=
  locSeries_unitU_of_entries hf (child_entries_floc hf D hs hk hd hε h)

/-- **The coefficients of `U_{Y*}` are regular at `f`.** -/
theorem child_locSeries_turned (hf : Prime f) (D : MateData f s) (hs : 0 < s) {k : ℕ}
    (hk : k < D.r) (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e k = ((ε : ℤ) : Lambda) * f)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard D k LY CY IY) : LocSeries f s (unitU s (antiT LY) jtSeries) :=
  locSeries_unitU_of_entries hf (fun x y => child_entries_floc hf D hs hk hd hε h _ _)

/-- **`BorderInput` with the field condition reduced to `U_H` and `U_T`.**  The regularity of
`U_{Y*}` is derived (`child_locSeries_turned`). -/
def BorderInputLow' {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
    (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) (S : ℕ+) (p m : ℕ)
    (Rp : LambdaField⟦X⟧) : Prop :=
  ∃ (UT ΓE ΓK g₂ : LambdaField⟦X⟧),
    Rp = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * UT⁻¹ ∧
    constantCoeff UT = 1 ∧
    LowCoeffs S m (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ∧
    LowCoeffs S m UT ∧
    (∀ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard O₂.mate 0 LY CY IY →
      AgreeBelow (m + 1) (UT * unitU s (antiT LY) jtSeries) (ΓK * g₂)) ∧
    (∀ UL UR : LambdaField⟦X⟧, EndForward O₁ UL → EndTurned O₁ UR →
      ∃ g₁, AgreeBelow (m + 1) (UL * UR) (ΓE * g₁) ∧ GriddedBelow p (m + 1) g₁) ∧
    constantCoeff ΓK ≠ 0 ∧ constantCoeff g₂ ≠ 0 ∧
    GriddedBelow p (m + 1) g₂ ∧ GriddedBelow p (m + 1) (ΓE * ΓK⁻¹)

/-- **`BorderInput` from `BorderInputLow'`.** -/
theorem borderInput_of_low' {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {c r : Lambda}
    (hf : Prime f) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε₂ : ∃ ε : ℤˣ, occMinor O₂.mate.Qr O₂.mate.Qc O₂.mate.a O₂.mate.e 0 =
      ((ε : ℤ) : Lambda) * f) {S : ℕ+} {p m : ℕ} (hms : m ≤ s)
    {Rp : LambdaField⟦X⟧} (hfe : f = c * X S + r) (hc : c ≠ 0)
    (hcS : S ∉ c.vars) (hrS : S ∉ r.vars) (h : BorderInputLow' O₁ O₂ S p m Rp) :
    BorderInput O₁ O₂ S p m Rp := by
  obtain ⟨UT, ΓE, ΓK, g₂, hR, hUT, hUH, hUTl, hend, hsrc, hΓK, hg₂, hg2, hratio⟩ := h
  have hr : 0 < O₂.r := O₂.r_pos
  refine ⟨UT, ΓE, ΓK, g₂, hR, hUT, fun LY CY IY hY => ?_, hsrc, hΓK, hg₂, hg2, hratio, ?_⟩
  · have hY' := child_locSeries_turned hf O₂.mate hs hr hd hε₂ hY
    exact ⟨LocSeries.mul hf (hUTl.locSeries hf hfe hc hcS hrS) (fun d hd' => hY' d (by omega)), hend LY CY IY hY⟩
  · have := hUH.mul (hUTl.inv hUT)
    rw [hR]
    exact this m le_rfl

theorem LowCoeffs.mono {S : ℕ+} {m m' : ℕ} {U : PowerSeries LambdaField} (h : LowCoeffs S m U)
    (hm : m' ≤ m) : LowCoeffs S m' U := fun j hj => h j (le_trans hj hm)

/-- **The low coefficients of the input of a profile's parent board.**  If the proper flags of the
profile `P` are balanced at `p` (the weak height is zero there) and `0 < p ≤ S`, the coefficients of
`U_P` through degree `p - 1` are quotients free of `h_S`. -/
theorem lowCoeffs_parent {n : ℕ} (P : Profile n) {p : ℕ} (hp0 : 0 < p)
    (hbal : Bal (profRows P) (profCols P) p) (hp : p ≤ Prof.span P + 1) {S : ℕ+} (hpS : p ≤ (S : ℕ)) :
    LowCoeffs S (p - 1) (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) := by
  have hv : ∀ (A : Finset (Fin (Prof.span P + 1))) (B : Finset ℕ), (∀ c, c ∈ posSet A ↔ c ∈ B) →
      valSet A = B := fun A B h => by
    ext c; rw [mem_valSet, h]
  have hI := hv _ _ (mem_posSet_properRow P)
  have hC := hv _ _ (mem_posSet_properCol P)
  refine lowCoeffs_of_cut (Prof.isPaddedInverse_properPaddedInverse P)
    (Prof.properPadded_zero_notMem P) hp0 hp ?_ hpS
  rw [hI, hC]
  exact hbal

end SkewRestorationClock.Grid
