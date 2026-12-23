/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermReg.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionTermKappa
import SkewRestorationClock.Compensation.Comp2HeadDlog

/-!
# Regularity of the terminal factor along a local derivation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "an incident child has strip derivative by `eq:strip`, even at its terminal by
the vanishing correction and fixed monic."

For a terminal datum `T : TermDataStrip` of span `M ≥ 2` and the prime `f = c h_S + r`,
`S = M p + w`, along a derivation `D` with `LocDer f D` every coefficient of the terminal factor is
regular at `f` (`reg_terminalFactor`).  The terminal factor depends on `D` only through
`serD D (U_R l(z^p))`, and the rest is a product and an inverse of series regular in every degree:

* `properDet_not_dvd_rowStrip`: the proper determinant of the board of `ω ∘ R` for a row outer `R`
  of span `N` lies in the letters below `p`, hence is prime to `f` when `p ≤ S`
  (`properDet_mem_supported_of_heights`: the heights are those of `cellProfile`, not of cells equal
  to `ω ∘ R`);
* `locSeries_diagU_rowStrip`, `locSeries_diagU_composite`: every coefficient of `U_R`, `U_A`
  is regular;
* `locSeries_gridExpand_termL`: the coarse input `l` is regular, recovered from `U_A` and `U_R` by
  the strip identity below degree `M p`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Compensation SkewRestorationClock.Strip
  SkewRestorationClock.Domino SkewRestorationClock.Words PowerSeries MvPolynomial

section RowDet

/-- **The proper determinant of a row strip uses only the letters below `p`**, from the heights of
the profile (`heightB` of `PF.cells` at the heads), not from an equality of cells. -/
theorem properDet_mem_supported_of_heights {n : ℕ} (PF : Profile n) {ω : MarkedInner}
    {p M : ℕ} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0)
    (hcells : ∀ k, k ≤ M * p + ω.width → heightB PF.cells k = heightB (ω.compose R) k)
    (hspan : Prof.span PF = M * p + ω.width) :
    (jtMatrix (PF.xi ∘ Fin.succ) (PF.zeta ∘ Fin.castSucc)).det ∈
      supported ℚ {k : ℕ+ | (k : ℕ) < p} := by
  have hw := width_lt_of_legal hω hp
  have hbal : ∀ j : ℕ, j < M →
      Bal (profRows PF) (profCols PF) (j * p + ω.width + 1) := by
    intro j hj
    have h1 := heightB_compose_head hω hp hf hR (j := j) (by omega)
    rw [heightB_row hR hspR hRrow (j := j) hj] at h1
    have hMp : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hj
    have hc := isCut_properPadded_generic PF (d := j * p + ω.width + 1) (by omega)
      (by rw [hspan]; nlinarith)
      (by
        rw [show j * p + ω.width + 1 - 1 = j * p + ω.width by omega,
          hcells _ (by nlinarith)]
        exact h1)
    exact bal_of_isCut_profile PF hc
  have hx0 : PF.xi 0 = (Prof.span PF : ℤ) := by
    have := PF.xi_pos 0
    unfold Prof.span
    omega
  exact Cell.det_mem_supported (p := p) (fun i : Fin n => PF.xi i.succ)
    (fun j : Fin n => PF.zeta j.castSucc) (Prof.span PF : ℤ) (fun j => PF.zeta_nonneg _)
    (fun i => by
      have := PF.xi_strictAnti (Fin.succ_pos i)
      omega)
    (fun z x hz hx hzx => by
      obtain ⟨z', rfl⟩ := Int.eq_ofNat_of_zero_le hz
      obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ x)
      set j := (z' + p - ω.width - 1) / p with hj
      have hdm := Nat.div_add_mod (z' + p - ω.width - 1) p
      have hr := Nat.mod_lt (z' + p - ω.width - 1) (by omega : 0 < p)
      have hjt : j * p + (z' + p - ω.width - 1) % p = z' + p - ω.width - 1 := by
        rw [Nat.mul_comm]; exact hdm
      have hjM : j < M := by
        by_contra hMj
        have h1 : M * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
        have hxN : x' ≤ M * p + ω.width := by
          have : (x' : ℤ) ≤ (Prof.span PF : ℤ) := hx
          omega
        omega
      refine ⟨((j * p + ω.width + 1 : ℕ) : ℤ), by push_cast; omega, by push_cast; omega, ?_⟩
      exact Cell.card_eq_of_bal PF (hbal j hjM))

end RowDet

section Reg

variable {f : Lambda}

/-- A nonzero polynomial in the letters below `q ≤ S` is prime to `f = c h_S + r`. -/
theorem not_dvd_of_supported {c r : Lambda} {S : ℕ+} (hfe : f = c * X S + r) (hc : c ≠ 0)
    (hcS : S ∉ c.vars) (hr : S ∉ r.vars) {D : Lambda} (hD0 : D ≠ 0) {q : ℕ}
    (hD : D ∈ supported ℚ {k : ℕ+ | (k : ℕ) < q}) (hqS : q ≤ (S : ℕ)) : ¬ f ∣ D := by
  have hDS : S ∉ D.vars := fun hv => by
    have := (mem_supported.1 hD) (by simpa using hv)
    simp only [Set.mem_ofPred_eq] at this
    omega
  intro hdvd
  rw [hfe] at hdvd
  exact hD0 (eq_zero_of_mem_span_of_free_gen hc hcS hr hDS (Ideal.mem_span_singleton.2 hdvd))

/-- **Every coefficient of the input of a row strip `ω ∘ R` is regular at `f`** when `p ≤ S`:
the proper determinant of its board lies in the letters below `p`. -/
theorem locSeries_diagU_rowStrip {p N : ℕ} {c r : Lambda} {S : ℕ+} {ω : MarkedInner}
    (hf : Prime f) (hfe : f = c * X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) {R : Diagram} (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hpS : p ≤ (S : ℕ)) (m : ℕ) :
    LocSeries f m (diagU (ω.compose R)) := by
  intro d _
  have hC := hω.isConnectedSkew_compose hR
  set PF := (cellProfile (ω.compose R)).2 with hPF
  have hspan : Prof.span PF = N * p + ω.width := by
    rw [hPF, strip_span hω hp hR, hspR]
  have hsupp := properDet_mem_supported_of_heights PF hω hp hf2 hR hspR hRrow
    (fun k hk => heightB_cellProfile hC (by
      rw [span_compose_nat hω hp hR, hspR]; exact hk)) hspan
  have hD0 : (jtMatrix (PF.xi ∘ Fin.succ) (PF.zeta ∘ Fin.castSucc)).det ≠ 0 :=
    det_jtMatrix_ne_zero (PF.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
      (PF.zeta_strictAnti.comp_strictMono (Fin.strictMono_castSucc))
      (fun i => PF.zeta_le_xi_succ i)
  exact locSeries_unitU_proper PF hf (not_dvd_of_supported hfe hc hcS hr hD0 hsupp hpS) d

/-- **The strip identity below degree `M p` for the coarse data of a terminal datum.** -/
theorem termStrip_grid {p : ℕ} {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf2 : 2 ≤ p) {s t : ℕ} (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A)
    {R : Diagram} {N : ℕ} (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hMN : span A < N) (c : LambdaField⟦X⟧)
    (Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
      LambdaField)
    (hHc : ∀ i, coeff i c =
      coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
      (Finset.univ.image (Prof.properCol (cellProfile A).2))
      (Finset.univ.image (Prof.properRow (cellProfile A).2))) :
    ∀ n, n < span A * p → coeff n (diagU (ω.compose A)) =
      coeff n (diagU (ω.compose R) *
        gridExpand p (unitU (Prof.span (cellProfile A).2) Lc c)) := by
  obtain ⟨l, l', c₀', h0, h0', h1, -, -, -, -, ⟨Lc₀, hLc₀, hl⟩, ⟨s₀, t₀, hph₀, -, hHc₀⟩⟩ :=
    lem_strip (M := span A) (N := N) hω hp hf2 hA hR rfl hspR hMN hRrow
  have hss : s = s₀ := by
    have := hasPhases_fst_unique hph hph₀
    exact_mod_cast this
  subst hss
  obtain rfl : c = c₀' := PowerSeries.ext fun i => by rw [hHc₀ i, hHc i]
  have hLeq : Lc = Lc₀ := hLc.unique hLc₀
  subst hLeq
  subst hl
  exact h1

theorem coeff_unitU_of_gt {K : Type*} [Field K] {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (H : K⟦X⟧) {j : ℕ} (hj : m < j) : coeff j (unitU m L H) = 0 := by
  unfold unitU
  rw [map_sub, coeff_ofVec_of_not_lt _ (by omega), PowerSeries.coeff_one,
    ite_eq_right_iff.2 (fun h => by omega), sub_zero]

/-- **The coarse input `l` of a terminal datum is regular at `f`.**  Below degree `M p` it is
recovered from `U_A = U_R · l(z^p)`; it has degree `M - 1`. -/
theorem floc_termL {p a : ℕ} {c r : Lambda} {S : ℕ+} (hf : Prime f) (hfe : f = c * X S + r)
    (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars) (T : TermDataStrip f p a)
    (hS : T.M * p + T.ω.width ≤ (S : ℕ)) (hpS : p ≤ (S : ℕ)) (j : ℕ) :
    FLoc f (coeff j T.l) := by
  have hp0 : 0 < p := by have := T.hf2; omega
  by_cases hjM : j < T.M
  · have hUR := locSeries_diagU_rowStrip hf hfe hc hcS hr T.hω T.hp T.hf2 T.hR T.hspR T.hRrow hpS
    have hUA : ∀ m, LocSeries f m (diagU (T.ω.compose T.A)) := fun m =>
      locSeries_diagU_of_span_le hf hfe hc hcS hr (T.hω.isConnectedSkew_compose T.hA)
        (by rw [span_compose_nat T.hω T.hp T.hA, T.hspA]; exact hS) m
    have hgrid := termStrip_grid T.hω T.hp T.hf2 T.hph T.hA T.hR T.hspR T.hRrow
      (by have := T.hMN; have := T.hspA; omega) T.c T.Lc T.hHc T.hLc
    have hspA : span T.A = T.M := T.hspA
    rw [hspA] at hgrid
    have hag : AgreeBelow (T.M * p) (diagU (T.ω.compose T.A))
        (diagU (T.ω.compose T.R) * gridExpand p T.l) := fun n hn => hgrid n hn
    have hunit : diagU (T.ω.compose T.R) * (diagU (T.ω.compose T.R))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_diagU]; exact one_ne_zero)
    have hkey : AgreeBelow (T.M * p) ((diagU (T.ω.compose T.R))⁻¹ * diagU (T.ω.compose T.A))
        (gridExpand p T.l) := by
      have := AgreeBelow.mul (AgreeBelow.refl (T.M * p) (diagU (T.ω.compose T.R))⁻¹) hag
      intro n hn
      rw [this n hn]
      have e : (diagU (T.ω.compose T.R))⁻¹ * (diagU (T.ω.compose T.R) * gridExpand p T.l) =
          gridExpand p T.l := by
        rw [← mul_assoc, mul_comm _ (diagU (T.ω.compose T.R)), hunit, one_mul]
      rw [e]
    have hreg : FLoc f (coeff (j * p) ((diagU (T.ω.compose T.R))⁻¹ * diagU (T.ω.compose T.A))) :=
      (LocSeries.mul hf (LocSeries.inv hf (hUR (j * p)) (constantCoeff_diagU _))
        (hUA (j * p))) (j * p) le_rfl
    rw [hkey (j * p) (by nlinarith), coeff_gridExpand_mul_left hp0] at hreg
    exact hreg
  · by_cases hjeq : j = T.M
    · subst hjeq
      have := T.toTermData.hlM
      change coeff T.M T.l = 0 at this
      rw [this]; exact FLoc.zero hf
    · have hgt : T.M < j := by omega
      have : coeff j T.l = 0 := by
        unfold TermDataStrip.l
        exact coeff_unitU_of_gt _ _ (by rw [T.span_eq]; exact hgt)
      rw [this]; exact FLoc.zero hf

/-- **`hregT`: the terminal factor is regular along a local derivation.**  For a terminal datum
`T` of span `M ≥ 2` with `S = M p + w`, the prime `f = c h_S + r`, and a derivation `D` with
`LocDer f D`, every coefficient of `terminalFactor` is regular at `f`.  `D` enters only through
`serD D (U_R l(z^p))`; `U_R`, `U_{ω ∘ cell}`, `l` are regular in every degree, the inverted series
has constant term one because `M ≥ 2`, and the correction coefficient is small (`T.hκ`). -/
theorem reg_terminalFactor {p a : ℕ} {c r : Lambda} {S : ℕ+} (hf : Prime f)
    (hfe : f = c * X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (T : TermDataStrip f p a) (hS : (S : ℕ) = T.M * p + T.ω.width) (hM2 : 2 ≤ T.M)
    {D : DerOn LambdaField} (hloc : LocDer f D) :
    ∀ n, Reg f (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D)) := by
  have hp0 : 0 < p := by have := T.hf2; omega
  have hMp : 2 * p ≤ T.M * p := Nat.mul_le_mul_right p hM2
  have hpS : p ≤ (S : ℕ) := by omega
  have hUR := locSeries_diagU_rowStrip hf hfe hc hcS hr T.hω T.hp T.hf2 T.hR T.hspR T.hRrow hpS
  have hU1 : ∀ m, LocSeries f m (diagU (T.ω.compose cell1)) := fun m =>
    locSeries_diagU_of_span_le hf hfe hc hcS hr (T.hω.isConnectedSkew_compose cell1_connected)
      (by rw [span_compose_nat T.hω T.hp cell1_connected, span_cell1]; omega) m
  have hGl : ∀ m, LocSeries f m (gridExpand p T.l) := fun m n _ => by
    by_cases h : p ∣ n
    · obtain ⟨j, rfl⟩ := h
      rw [Nat.mul_comm, coeff_gridExpand_mul_left hp0]
      exact floc_termL hf hfe hc hcS hr T (by omega) hpS j
    · rw [coeff_gridExpand_of_not_dvd _ h]; exact FLoc.zero hf
  have hl0 : coeff 0 T.l = 1 := T.toTermData.hl0
  have hUG0 : constantCoeff (diagU (T.ω.compose T.R) * gridExpand p T.l) = 1 := by
    rw [map_mul, constantCoeff_diagU, ← coeff_zero_eq_constantCoeff_apply]
    have := coeff_gridExpand_mul_left hp0 T.l 0
    rw [Nat.zero_mul, hl0] at this
    rw [this, one_mul]
  set UG := diagU (T.ω.compose T.R) * gridExpand p T.l with hUG
  have hUGl : ∀ m, LocSeries f m UG := fun m => LocSeries.mul hf (hUR m) (hGl m)
  set Kc : LambdaField⟦X⟧ := PowerSeries.X ^ ((T.M - 1) * p) * (diagU (T.ω.compose cell1) -
    diagU (T.ω.compose T.R)) with hKc
  have hXk : ∀ m, LocSeries f m ((PowerSeries.X : LambdaField⟦X⟧) ^ ((T.M - 1) * p)) :=
    fun m n _ => by
    rw [PowerSeries.coeff_X_pow]; split_ifs
    · exact FLoc.one hf
    · exact FLoc.zero hf
  have hKcl : ∀ m, LocSeries f m Kc := fun m =>
    LocSeries.mul hf (hXk m) (fun n hn => by
      rw [map_sub]; exact FLoc.add hf (hU1 m n hn) (FLoc.neg (hUR m n hn)))
  have hk1 : 1 ≤ (T.M - 1) * p := by
    have : 1 ≤ T.M - 1 := by omega
    nlinarith
  have hKc0 : constantCoeff Kc = 0 := by
    rw [hKc, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
  have hκ : FLoc f (coeff T.M (T.c * T.l) / coeff 1 T.c) := by
    obtain ⟨a', b', -, hb, h⟩ := T.hκ
    rw [map_one, one_mul] at h
    exact ⟨a', b', hb, h⟩
  have hCκ : ∀ m, LocSeries f m (PowerSeries.C (coeff T.M (T.c * T.l) / coeff 1 T.c)) :=
    fun m n _ => by
      rw [PowerSeries.coeff_C]; split_ifs
      · exact hκ
      · exact FLoc.zero hf
  set Mod := UG + PowerSeries.C (coeff T.M (T.c * T.l) / coeff 1 T.c) * Kc with hMod
  have hMod0 : constantCoeff Mod = 1 := by
    rw [hMod, map_add, hUG0, map_mul, hKc0, mul_zero, add_zero]
  have hModl : ∀ m, LocSeries f m Mod := fun m =>
    fun n hn => FLoc.add hf (hUGl m n hn) (LocSeries.mul hf (hCκ m) (hKcl m) n hn)
  intro n
  have key : LocSeries f n (Kc * Mod⁻¹ * (UG⁻¹ * serD D UG)) :=
    LocSeries.mul hf (LocSeries.mul hf (hKcl n) (LocSeries.inv hf (hModl n) hMod0))
      (LocSeries.mul hf (LocSeries.inv hf (hUGl n) hUG0)
        (LocSeries.serD hf hloc (hUGl n)))
  obtain ⟨a', b', hb, h⟩ := key n le_rfl
  exact ⟨a', b', hb, h⟩

end Reg

end SkewRestorationClock.Grid
