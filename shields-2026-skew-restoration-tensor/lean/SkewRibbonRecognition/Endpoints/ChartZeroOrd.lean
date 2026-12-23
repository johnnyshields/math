-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/ChartZeroOrd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/ChartZeroOrd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/ChartZeroOrd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartBaseOrd
import SkewRibbonRecognition.Cofaces.ChartBaseSystem
import SkewRibbonRecognition.Comparison.LandingPulses
import SkewRibbonRecognition.Comparison.LandingBridge

/-!
# The order-zero left record of the ordinary chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`) and appendix "Endpoint scalars and
ordinary reflection" (`app:endpoints`, `ph:endpoint-splice`): the constant coefficient of the left
record `L = ℋ_{s - C₀} D(u)⁻¹` of an ordinary finer is `-cf_{r + b} / cf_{r + s}` at a mark row
`b ≤ v` and zero above, with `cf` the left coframe of `J`.

* `leftRecord_zero_of_flags`: the statement over any letters, from the flags of `J`.
* `leftRecord_zero_ordinary_det`: the flags read off an ordinary finer.
* `chartBase_leftRecord_zero`: the statement for the wave-free alphabet of the landing chart.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- **The order-zero left record from the flags of `J`.** -/
theorem leftRecord_zero_of_flags (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (s t v : ℤ) (hsv : s ≤ v) (hvr : v < r) (hs0 : 0 < s)
    (X Y W : Finset ℤ) (hXlow : ∀ x ∈ X, 0 < x) (hXr : (r : ℤ) ∉ X)
    (hXhigh : ∀ x ∈ X, (r : ℤ) < x → ∃ w ∈ W, x = r + w) (hWX : ∀ w ∈ W, (r : ℤ) + w ∈ X)
    (hWdef : ∀ w, w ∈ W ↔ w = s ∨ (w ∈ X ∧ w ≤ v)) (hsX : s ∉ X)
    (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ X ∧ 0 < x ∧ x < r)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ Y ∧ 0 ≤ y ∧ y < r ∧ y ≠ t)
    (hYhigh : ∀ y ∈ Y, 0 ≤ y → y < r → y ≤ v → y ≠ t → (r : ℤ) + y ∈ Y)
    (h0 : (blockZero h B₀ C₀).det ≠ 0)
    (cf : ℤ → K) (hcf : ∀ y ∈ Y, y ≠ 0 → ∑ x ∈ X, cf x * h (x - y) = 0)
    (hcf0 : cf ((r : ℤ) + s) ≠ 0) (b : Fin k) :
    PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b) =
      if B₀ b ≤ v then -cf ((r : ℤ) + B₀ b) / cf ((r : ℤ) + s) else 0 := by
  have hW0 : ∀ w ∈ W, 0 < w := fun w hw => by
    rcases (hWdef w).1 hw with rfl | ⟨hx, -⟩
    · exact hs0
    · exact hXlow w hx
  have hr0 : (0 : ℤ) < r := by omega
  have hsplit := sum_flag_split (K := K) X W r hXlow hXr hXhigh hWX hW0
  have hnat := sum_native_rows (K := K) X r hXlow B₀ hBi hB
  have hsW : s ∈ W := (hWdef s).2 (Or.inl rfl)
  have key := leftRecord_order_zero_eq h hneg r s v hsv B₀ C₀ h0 cf (-1 / cf ((r : ℤ) + s)) W
    ?_ ?_ (by field_simp) b
  · rw [key]
    split_ifs
    · ring
    · rfl
  · intro f
    rw [← Finset.add_sum_erase W f hsW, ← Finset.sum_filter, ← Finset.sum_image
      (fun a _ b _ hab => hBi hab)]
    congr 2
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxs, hxW⟩
      rcases (hWdef x).1 hxW with rfl | ⟨hx, hxv⟩
      · exact absurd rfl hxs
      · obtain ⟨b', hb'⟩ := Finset.mem_image.1 ((hB x).2 ⟨hx, hXlow x hx, by omega⟩)
        have hb'' := hb'.2
        exact ⟨b', by rw [hb'']; exact hxv, hb''⟩
    · rintro ⟨b', hb', rfl⟩
      obtain ⟨hx, hx0, -⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b'))
      exact ⟨fun h' => hsX (h' ▸ hx), (hWdef _).2 (Or.inr ⟨hx, hb'⟩)⟩
  · intro c hc
    have hcy := (hC (C₀ c)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    obtain ⟨hyY, hy0, hyr, hyt⟩ := hcy
    have hY' := hYhigh _ hyY hy0 hyr hc hyt
    have := hcf _ hY' (by omega)
    rw [hsplit, hnat] at this
    have hz : ∑ b, cf (B₀ b) * h (B₀ b - ((r : ℤ) + C₀ c)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      obtain ⟨-, -, hbr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      rw [hneg _ (by omega), mul_zero]
    rw [hz, zero_add] at this
    rw [← this]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 2; ring

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Local

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph hneg

/-- **The order-zero left record of an ordinary finer** is `-cf_{r+b} / cf_{r+s}` at a mark row
`b ≤ v` and zero above, with `cf` the left coframe of `J`. -/
theorem leftRecord_zero_ordinary_det {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (h0 : (blockZero hk B₀ C₀).det ≠ 0)
    (hdetT : (jtK hk (properRows (cellProfile μ.E).2.rotate)
      (properCols (cellProfile μ.E).2.rotate)).det ≠ 0)
    (hcf0 : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) ≠ 0) (b : Fin k) :
    PowerSeries.coeff 0 (leftRecord hk μ.period.toNat s B₀ C₀ b) =
      if B₀ b ≤ μ.width then
        -cfK hk (cellProfile μ.E).2 (μ.period + B₀ b) / cfK hk (cellProfile μ.E).2 (μ.period + s)
      else 0 := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hph
  have hcol := ordinary_col_flag hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have key := leftRecord_zero_of_flags hk hneg μ.period.toNat s t μ.width hsv
    (by omega) (by omega) (betaX μ.E) (betaY μ.E) (ordMarkRows μ s) hXlow
    (by rw [hrz]; exact hXr) (by rw [hrz]; exact hXhigh) (by rw [hrz]; exact hWX)
    (fun w => mem_ordMarkRows) hsX B₀ C₀ hBi (by rw [hrz]; exact hB) (by rw [hrz]; exact hC)
    (by rw [hrz]; exact hcol) h0 (cfK hk (cellProfile μ.E).2) ?_ (by rw [hrz]; exact hcf0) b
  · rw [hrz] at key; exact key
  · intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    exact cfK_relation_det hk _ hdetT k''

end Local

section Base

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

set_option maxHeartbeats 800000 in
/-- **The order-zero left record of the wave-free ordinary chart.** -/
theorem chartBase_leftRecord_zero {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t)
    (b : Fin k) :
    PowerSeries.coeff 0 (leftRecord (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat s
        B₀ C₀ b) =
      if B₀ b ≤ L.μ.width then
        -cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2
            (L.μ.period + B₀ b) /
          cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s)
      else 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  set P := (cellProfile L.μ.E).2 with hPdef
  have hN : P.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hsp
  have hag : ∀ m ≤ P.xi 0, landingAlphabet L s.toNat t.toNat m =
      landingBaseAlphabet L s.toNat t.toNat m := fun m hm =>
    landingAlphabet_eq_base_low L _ _ m (by rw [hrz]; omega)
  have hneg : ∀ m < 0, landingBaseAlphabet L s.toNat t.toNat m = 0 := fun m hm => by
    unfold landingBaseAlphabet chartAlphabet; simp [hm]
  obtain ⟨h0f, hdetTf, hcf0f⟩ := chart_local_hyps hc hW hph B₀ C₀ hBi hCi hB hC
  have hcf := cfK_congr (landingAlphabet L s.toNat t.toNat)
    (landingBaseAlphabet L s.toNat t.toNat) P hag
  have hbr : ∀ i : Fin k, B₀ i < L.μ.period := fun i =>
    ((hB (B₀ i)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2.2
  have hcn : ∀ j : Fin k, 0 ≤ C₀ j := fun j =>
    ((hC (C₀ j)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2.1
  have e0 : blockZero (landingBaseAlphabet L s.toNat t.toNat) B₀ C₀ =
      blockZero (landingAlphabet L s.toNat t.toNat) B₀ C₀ := by
    ext i j; simp only [blockZero, Matrix.of_apply]
    exact (hag _ (by have := hbr i; have := hcn j; omega)).symm
  have hrow : ∀ i : Fin (cellProfile L.μ.E).1, properRows P.rotate i ≤ P.xi 0 := fun i => by
    have := P.rotate.xi_strictAnti.antitone (Fin.zero_le i.succ)
    have hQ0 : P.rotate.xi 0 = P.xi 0 := by
      rw [Profile.xi_rotate]; simp [Profile.zeta_last]
    simp only [properRows]; omega
  have hcol : ∀ j : Fin (cellProfile L.μ.E).1, 0 ≤ properCols P.rotate j := fun j => by
    simp only [properCols]
    have := P.rotate.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [Profile.zeta_last] at this; exact this
  have eT : jtK (landingBaseAlphabet L s.toNat t.toNat) (properRows P.rotate)
      (properCols P.rotate) =
      jtK (landingAlphabet L s.toNat t.toNat) (properRows P.rotate) (properCols P.rotate) := by
    ext i j; simp only [jtK, Matrix.of_apply]
    exact (hag _ (by have := hrow i; have := hcol j; omega)).symm
  have hcf0 : cfK (landingBaseAlphabet L s.toNat t.toNat) P ((L.μ.period : ℤ) + s) ≠ 0 := by
    rw [← hcf]; exact hcf0f
  exact leftRecord_zero_ordinary_det _ hneg hl hW hc hph B₀ C₀ hBi hCi hB hC
    (by rw [e0]; exact h0f) (by rw [eT]; exact hdetTf) hcf0 b

set_option maxHeartbeats 800000 in
/-- **The left coframe of `J` over the chart alphabet is nonzero at every row of `J`.** -/
theorem chart_cfK_ne_zero_of_mem {x : ℤ} (hx : x ∈ betaX L.μ.E) :
    cfK (landingAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 x ≠ 0 := by
  classical
  obtain ⟨R, _, f, φ, hR, hf, hfR, hφ⟩ := ordinary_chart_specialization hc hW hph
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  set M : ℤ := 2 * L.μ.period with hM
  have hr1 : 1 ≤ L.μ.period := by omega
  set P := (cellProfile L.μ.E).2 with hPdef
  have hN : P.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hsp
  have hQ0 : P.rotate.xi 0 = P.xi 0 := by
    rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  have hrow : ∀ i : Fin (cellProfile L.μ.E).1, properRows P.rotate i < M := fun i => by
    have := P.rotate.xi_strictAnti.antitone (Fin.zero_le i.succ)
    simp only [properRows]; omega
  have hcol : ∀ j : Fin (cellProfile L.μ.E).1, 0 ≤ properCols P.rotate j := fun j => by
    simp only [properCols]
    have := P.rotate.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [Profile.zeta_last] at this; exact this
  have hb2 : ∀ i j, properRows P.rotate i - properCols P.rotate j < M := fun i j => by
    have := hrow i; have := hcol j; omega
  have hcf0 : cfK (fun n => f (hR n)) P x ≠ 0 := by
    obtain ⟨k0, -, hk0⟩ := Finset.mem_image.1 hx
    rw [← hk0]
    clear hk0
    induction k0 using Fin.cases with
    | zero => rw [cfK_xi_zero]; exact one_ne_zero
    | succ j =>
      rw [cfK_xi_succ]
      unfold cofaceGK
      refine neg_ne_zero.mpr ?_
      refine inv_mulVec_ne_zero_of_spec f hf φ hR M (fun n hn => hφ n hn) _ _ hb2
        (fun i => hrow i) j.rev ?_
      have := cofaceG_ne_zero P.rotate j.rev
      unfold cofaceG at this
      exact fun h => this (by rw [h, neg_zero])
  rw [← hfR]
  exact hcf0

/-- The same over the wave-free alphabet. -/
theorem chartBase_cfK_ne_zero_of_mem {x : ℤ} (hx : x ∈ betaX L.μ.E) :
    cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 x ≠ 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hN : (cellProfile L.μ.E).2.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hsp
  rw [← cfK_congr (landingAlphabet L s.toNat t.toNat) (landingBaseAlphabet L s.toNat t.toNat) _
    (fun m hm => landingAlphabet_eq_base_low L _ _ m (by rw [hrz]; omega))]
  exact chart_cfK_ne_zero_of_mem hc hW hph hx

/-- The base denominator is nonzero at a column `y ≤ v` of `J` other than `t`. -/
theorem coeff_landingBaseG_ne_zero_of_col (y : ℕ) (hy : (y : ℤ) ∈ betaY L.μ.E)
    (hyv : (y : ℤ) ≤ L.μ.width) (hyt : (y : ℤ) ≠ t) :
    (landingBaseG L s.toNat t.toNat).coeff y ≠ 0 := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords L.legal hW hc hph
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  unfold landingBaseG
  rw [if_neg (not_isMixed_of_a hc), sub_zero, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow]
  have e1 : (if y = t.toNat then (1 : CoordField (LandingCoords L)) else 0) = 0 := by
    rw [if_neg]; rintro rfl; exact hyt htz
  have e2 : (∑ k ∈ lowGPositions L t.toNat,
      Polynomial.C (landingX L (.inr (.inr (.inl (.inr k))))) * Polynomial.X ^ k).coeff y =
      landingX L (.inr (.inr (.inl (.inr y)))) := by
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    rw [if_pos]
    simp only [lowGPositions, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun h => hyt (by rw [h, htz]), hy⟩
  have e3 : (∑ g : OutsideG L.μ.E L.μ.width,
      Polynomial.C (landingX L (landingGC L g)) * Polynomial.X ^ g.val.toNat).coeff y = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro hyg
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hpos : 0 < g.val := by
      have := hg.1.1
      have : (0 : ℤ) ≤ L.μ.width := by positivity
      omega
    have : (y : ℤ) = g.val := by rw [hyg]; exact Int.toNat_of_nonneg hpos.le
    omega
  rw [e1, e2, e3, zero_add, add_zero]
  exact landingX_ne_zero _

set_option maxHeartbeats 800000 in
/-- **The endpoint duality on the actual chart.**  For the contact phases `(s, t) = (v, 0)` and
`0 < w < v`, the `n = 0` row value `[u⁰] L_w = -G'_δ`, `δ = v - w`, of the wave-free chart gives
`w ∈ X_J ↔ δ ∈ Y_J`. -/
theorem chartBase_endpoint_duality {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t)
    {w : ℤ} (hw0 : 0 < w) (hwv : w < s) (hsv' : s = L.μ.width) (ht0' : t = 0)
    (hrow : PowerSeries.coeff 0 (rowRecordAt (landingBaseAlphabet L s.toNat t.toNat)
        L.μ.period.toNat s B₀ C₀ w) =
      -(landingBaseG L s.toNat t.toNat).coeff (s - w).toNat) :
    w ∈ betaX L.μ.E ↔ (s - w) ∈ betaY L.μ.E := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  have hδz : (((s - w).toNat : ℕ) : ℤ) = s - w := Int.toNat_of_nonneg (by omega)
  have hc0 : cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2
      (L.μ.period + s) ≠ 0 :=
    chartBase_cfK_ne_zero_of_mem hc hW hph (hWX s (mem_ordMarkRows.2 (Or.inl rfl)))
  unfold rowRecordAt at hrow
  constructor
  · intro hw
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 ((hB w).2 ⟨hw, hw0, by omega⟩)
    have hex : ∃ b, B₀ b = w := ⟨b, hb⟩
    rw [dite_eq_left hex] at hrow
    rw [chartBase_leftRecord_zero hc hW hph B₀ C₀ hBi hCi hB hC, hex.choose_spec,
      if_pos (by omega)] at hrow
    have ha := chartBase_cfK_ne_zero_of_mem hc hW hph
      (hWX w (mem_ordMarkRows.2 (Or.inr ⟨hw, by omega⟩)))
    by_contra hnot
    have hz := coeff_landingBaseG_support hc hW hph (s - w).toNat (by rw [hδz]; exact hnot)
    rw [hz, neg_zero, neg_div, neg_eq_zero, div_eq_zero_iff] at hrow
    tauto
  · intro hd
    have hG := coeff_landingBaseG_ne_zero_of_col hc hW hph (s - w).toNat (by rw [hδz]; exact hd)
      (by omega) (by omega)
    by_contra hnot
    have hex : ¬ ∃ b, B₀ b = w := fun ⟨b, hb⟩ => hnot (by
      have := ((hB (B₀ b)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b))).1
      rwa [hb] at this)
    rw [dite_eq_right hex] at hrow
    simp at hrow
    exact hG hrow

end Base

end SkewRibbonRecognition
