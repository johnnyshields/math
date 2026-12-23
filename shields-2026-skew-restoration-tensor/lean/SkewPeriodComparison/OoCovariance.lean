-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OoCovariance.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OoCovariance.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OoCovariance.lean (dependency closure of the cell admission)
import SkewMarkedFactor.Covariance
import SkewMarkedFactor.MixedCovariance
import SkewMarkedFactor.MixedReadout
import SkewPeriodComparison.CompositionBridge
import SkewRibbonPeriod.Faithful.FreshCoefficient
import SkewRibbonPeriod.Coincident.Hat.RowCount
import CornerGluing.TransportCoefficient
import CornerGluing.RowErosion

/-!
# Ordinary and mixed covariance of the modified map

Formalizes `shields-2026-skew-period-comparison.tex`, «Positive ordinary comparison»
(`sec:positive-oo`, `lem:oo-covariance`) and «Discrete-source entry and high identities»
(`sec:recovered-entry`, `lem:mixed-covariance`).

For a legal ordinary mark `X` with modified map `Φ_X = compositionMap`, put `σ = 1` in case
`(H,H)` (case (a)) and `σ = -1` in case `(V,V)` (case (b)), `χ = σ δ_P s_X` and
`ρ = P - N_O`.  Then `|ρ| < P`, `δ_{jP} Φ_X = σ χ^j Φ_X δ_j` and
`V_{jP} Φ_X = χ^j Φ_X (P V_j + ρ δ_j)`.  The top coefficient `γ_X(j) = [h_{jP+w}] Φ_X(h_j)`,
read as the derivative in the pivot, satisfies `γ_X(j) = γ_X(1) χ^{j-1}`; the row power of
`j` copies has `r_X - (j - 1) v₁` rows, and `χ = (-1)^{v₁} A B Z`.

For a legal case-`(V,H)` mark (case (d)) with phases `s, t`,
`V_{kp} b_j = (p (j - k) + ρ) (-1)^{-k v₁} (B Z)^k b_{j-k}` with `b_0 = A`, and for every
legal mixed mark `V_{kp} Φ_ω = χ^k Φ_ω (p V_k + ρ δ_k)` on the whole algebra, with
`0 < ρ < p`, `χ = (-1)^{-v₁} A B Z`, and every source normalizer killed by `V_{kp}`.

Sorry-free.
-/

noncomputable section
namespace SkewPeriodComparison

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

variable {η : MarkedInner}

/-! ### `lem:oo-covariance`: the scalars -/

/-- The sign `σ` of `lem:oo-covariance`: `1` for a horizontal ordinary mark, `-1` for a
vertical one. -/
def ooSigma (η : MarkedInner) : Lambda := if η.case = .b then -1 else 1

/-- The multiplier `χ = σ δ_P s_X` of `lem:oo-covariance`. -/
def ooChi (η : MarkedInner) : Lambda := ooSigma η * xi η

/-- `P = N_X - w_X`: the period of a legal mark is the inner span minus the width. -/
theorem oo_period_eq (hη : η.IsLegal) : η.period = (span η.E : ℤ) - η.width := by
  have := hη.1.span_eq
  omega

/-- Antitransposition does not change the phase `ρ`. -/
theorem ordTheta_anti (η : MarkedInner) : ordTheta η.anti = ordTheta η := by
  unfold ordTheta
  rw [MarkedInner.middle_anti, minContent_antitranspose, maxContent_antitranspose,
    MarkedInner.period_anti]

/-- **`ρ = P - N_O`** (`lem:oo-covariance`): the phase is the period minus the span of the
middle `O = X \ (W₋ ∪ W₊)`. -/
theorem ordTheta_eq_period_sub_span (hη : η.IsLegal) :
    ordTheta η = η.period - span η.middle := by
  by_cases hW : η.W = ∅
  · have hmid : η.middle = η.E := by
      simp [MarkedInner.middle, MarkedInner.upper, hW, SkewGluing.translate]
    rw [ordTheta_eq_zero_empty ⟨hη, hW⟩, hmid, MarkedInner.IsLegalEmpty.span_eq ⟨hη, hW⟩]
    ring
  · have h : η.IsLegalNonempty := ⟨hη, Finset.nonempty_iff_ne_empty.mpr hW⟩
    obtain ⟨s, t, hph⟩ := h.exists_phases
    have hc := h.contents_middle hph
    have hq := h.width_lt_period
    obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
    rw [ordTheta_eq_phases h hph, span, hc, Int.card_Icc]
    omega

/-- **`|ρ| < P`** (`lem:oo-covariance`). -/
theorem ordTheta_abs_lt (hη : η.IsLegal) : |ordTheta η| < η.period :=
  abs_lt.mpr (ordTheta_bound hη)

/-! ### `lem:oo-covariance`: the Hall and weighted laws -/

/-- **The Hall law** (`lem:oo-covariance`): `δ_{jP} Φ_X(Q) = σ χ^j Φ_X(δ_j Q)`. -/
theorem oo_hall_covariance (hη : η.IsLegal) (ho : η.IsOrdinary) {k : ℕ} (hk : 1 ≤ k)
    (f : Lambda) :
    pDeriv (k * η.period.toNat) (compositionMap η f) =
      ooSigma η * ooChi η ^ k * compositionMap η (pDeriv k f) := by
  rw [ordinary_hall_covariance hη ho hk f]
  congr 1
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold ordinarySign ooChi ooSigma
  split_ifs
  · simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
    ring
  · simp

/-- **The weighted law** (`lem:oo-covariance`): `V_{jP} Φ_X(Q) = χ^j Φ_X((P V_j + ρ δ_j) Q)`
with `ρ = ordTheta η = P - N_O`. -/
theorem oo_weighted_covariance (hη : η.IsLegal) (ho : η.IsOrdinary) {k : ℕ} (hk : 1 ≤ k)
    (f : Lambda) :
    wDeriv (k * η.period.toNat) (compositionMap η f) =
      ooChi η ^ k * compositionMap η (mixedOp (η.period : ℚ) ((ordTheta η : ℤ) : ℚ) k f) := by
  by_cases hb : η.case = .b
  · have h := readout_weighted_covariance hη ho hk (schurInvolution f)
    simp only [readoutMap, readoutOffset, hb, ite_true, AlgHom.comp_apply,
      schurInvolution_involutive f] at h
    rw [h, mixedOp_schurInvolution _ _ hk, map_mul, map_pow, map_neg, map_one,
      schurInvolution_involutive _, ordTheta_anti]
    have e : -(((-ordTheta η : ℤ)) : ℚ) = ((ordTheta η : ℤ) : ℚ) := by push_cast; ring
    rw [e]
    simp only [ooChi, ooSigma, hb, ite_true, map_mul, map_pow, map_neg, map_one]
    ring
  · have hca : η.case = .a := by
      unfold MarkedInner.IsOrdinary at ho
      cases hcc : η.case <;> simp_all [AttachCase.IsMixed]
    rw [ordinary_weighted_covariance_a hη hca hk f]
    simp [ooChi, ooSigma, hb]

/-! ### `lem:oo-covariance`: the top-coefficient recurrence -/

/-- The top coefficient `γ_X(j) = [h_{jP+w}] Φ_X(h_j)`, read as the derivative in the pivot
`h_{jP+w}` (in which `Φ_X(h_j)` is affine, `ooGamma_spec`). -/
def ooGamma (η : MarkedInner) (hη : η.IsLegal) (j : ℕ+) : Lambda :=
  pderiv (SkewRibbonPeriod.pv (SkewRibbonPeriod.periodPNat η hη) η.width j)
    (compositionMap η (X j))

/-- `γ_X(j)` is the coefficient of the pivot: `Φ_X(h_j) = γ_X(j) h_{jP+w} + d` with `d` below
the pivot, and `γ_X(j)` is nonzero and below the period. -/
theorem ooGamma_spec (hη : η.IsLegal) (j : ℕ+) :
    ∃ d : Lambda,
      SkewRibbonPeriod.IsBelow
        (SkewRibbonPeriod.pv (SkewRibbonPeriod.periodPNat η hη) η.width j) d ∧
      compositionMap η (X j) = ooGamma η hη j *
        X (SkewRibbonPeriod.pv (SkewRibbonPeriod.periodPNat η hη) η.width j) + d ∧
      ooGamma η hη j ≠ 0 ∧ SkewRibbonPeriod.IsBelow η.period.toNat (ooGamma η hη j) := by
  obtain ⟨c, d, x, hx, he, hc0, hc, hd⟩ := SkewRibbonPeriod.fresh_pivot_coefficient hη j
  have hxp : x = SkewRibbonPeriod.pv (SkewRibbonPeriod.periodPNat η hη) η.width j :=
    PNat.eq (by rw [hx, SkewRibbonPeriod.pv_coe, SkewRibbonPeriod.periodPNat_coe])
  subst hxp
  have hg : ooGamma η hη j = c := by
    set L := SkewRibbonPeriod.pv (SkewRibbonPeriod.periodPNat η hη) η.width j with hL
    have hd0 : pderiv L d = 0 :=
      pderiv_eq_zero_of_notMem_vars
        (SkewRibbonPeriod.notMem_vars_of_mem_supported' hd (by simp))
    have hc' : c ∈ supported ℚ {k : ℕ+ | (k : ℕ) < SkewRibbonPeriod.periodPNat η hη} := hc
    have hc0' : pderiv L c = 0 := SkewRibbonPeriod.pderiv_pv_low hc' j
    have e1 : ooGamma η hη j = pderiv L (c * X L + d) := by
      unfold ooGamma; rw [he]
    rw [e1, map_add, Derivation.leibniz, hc0', pderiv_X_self, hd0]
    simp
  rw [hg]
  exact ⟨d, hd, he, hc0, hc⟩

/-- The one-row outer of `j` cells is the corner library's horizontal row. -/
theorem rowCells_eq_horizontalRow (j : ℕ) :
    rowCells 0 (j : ℤ) = CornerGluing.horizontalRow j := by
  ext ⟨a, b⟩
  rw [mem_rowCells, CornerGluing.mem_horizontalRow]

/-- The row power of `j ≥ 1` copies is the union of the translates `X + i v`, `i < j`. -/
theorem mem_compose_rowCells {j : ℕ} (hj : 1 ≤ j) {x : ℤ × ℤ} :
    x ∈ η.compose (rowCells 0 (j : ℤ)) ↔ ∃ i : ℕ, i < j ∧ x - (i : ℤ) • η.v ∈ η.E := by
  rw [rowCells_eq_horizontalRow, ← SkewRibbonPeriod.toCornerMark_compose,
    CornerGluing.MarkedInner.compose_horizontalRow _ hj]
  simp only [CornerGluing.MarkedInner.rowCopies, Finset.mem_biUnion, Finset.mem_range,
    CornerGluing.mem_translate]
  rfl

private theorem content_sub_smul (x v : ℤ × ℤ) (i : ℤ) :
    content (x - i • v) = content x - i * (v.2 - v.1) := by
  simp only [content, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **The rows of the row power** (`lem:oo-covariance`, proof): the `j`-copy row power has
`r_X - (j - 1) v₁` rows. -/
theorem card_rows_compose_rowCells (hη : η.IsLegal) (n : ℕ) :
    (((η.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))).image Prod.fst).card : ℤ) =
      ((η.E.image Prod.fst).card : ℤ) - (n : ℤ) * η.v.1 := by
  set D := η.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)) with hDdef
  have hE : IsConnectedSkew η.E := hη.1.1
  have hD : IsConnectedSkew D :=
    hη.isConnectedSkew_compose (isConnectedSkew_rowCells (by omega))
  have hP : η.period = η.v.2 - η.v.1 := rfl
  have hp := hη.period_pos
  have hw := hη.2.2.1.2
  have hspan := hη.1.span_eq
  have hsp2 := span_eq_of_isConnectedSkew hE
  have hw0 : (0 : ℤ) ≤ η.width := Int.natCast_nonneg _
  have hmem : ∀ x, x ∈ D ↔ ∃ i : ℕ, i < n + 1 ∧ x - (i : ℤ) • η.v ∈ η.E :=
    fun x => mem_compose_rowCells (by omega)
  have hbd : ∀ y ∈ η.E, minContent η.E ≤ content y ∧ content y ≤ maxContent η.E :=
    fun y hy => ⟨minContent_le (content_mem_contents hy), le_maxContent (content_mem_contents hy)⟩
  -- the southwest end lies in the first copy
  have hlow : ∀ x ∈ D, content x < minContent η.E + η.period → x ∈ η.E := by
    intro x hx hc
    obtain ⟨i, -, hi⟩ := (hmem x).1 hx
    have hb := (hbd _ hi).1
    rw [content_sub_smul, ← hP] at hb
    have hi0 : i = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      nlinarith
    simpa [hi0] using hi
  have hsub : ∀ y ∈ η.E, y ∈ D := fun y hy => (hmem y).2 ⟨0, by omega, by simpa using hy⟩
  have hge : ∀ x ∈ D, minContent η.E ≤ content x := by
    intro x hx
    obtain ⟨i, -, hi⟩ := (hmem x).1 hx
    have hb := (hbd _ hi).1
    rw [content_sub_smul, ← hP] at hb
    have : (0 : ℤ) ≤ (i : ℤ) * η.period := mul_nonneg (Int.natCast_nonneg _) hp.le
    linarith
  have hminD : minContent D = minContent η.E := by
    apply minContent_eq_of
    · exact Finset.image_subset_image (fun y hy => hsub y hy) (minContent_mem hE.2.1)
    · intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      exact hge x hx
  have hswD : diagLo D (minContent D) = diagLo η.E (minContent η.E) := by
    rw [hminD]
    apply diagLo_eq_of (hsub _ (diagLo_mem (minContent_mem hE.2.1)))
    intro i hi
    have hc : content (i, i + minContent η.E) = minContent η.E := by simp [content]
    exact diagLo_le (hlow _ hi (by rw [hc]; linarith)) (by ring)
  -- the northeast end lies in the last copy
  have hle : ∀ x ∈ D, content x ≤ maxContent η.E + n * η.period := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := (hmem x).1 hx
    have hb := (hbd _ hix).2
    rw [content_sub_smul, ← hP] at hb
    have hin : (i : ℤ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
    have : (i : ℤ) * η.period ≤ n * η.period := mul_le_mul_of_nonneg_right hin hp.le
    linarith
  have hhigh : ∀ x ∈ D, content x = maxContent η.E + n * η.period →
      x - (n : ℤ) • η.v ∈ η.E := by
    intro x hx hc
    obtain ⟨i, hi, hix⟩ := (hmem x).1 hx
    have hb := (hbd _ hix).2
    rw [content_sub_smul, ← hP] at hb
    have hin : i = n := by
      by_contra hne
      have h1 : (i : ℤ) + 1 ≤ n := by exact_mod_cast (by omega : i + 1 ≤ n)
      have : ((i : ℤ) + 1) * η.period ≤ n * η.period := mul_le_mul_of_nonneg_right h1 hp.le
      nlinarith
    rwa [hin] at hix
  obtain ⟨zr, hzr⟩ := mem_contents_iff.mp (maxContent_mem hE.2.1)
  set l := diagLo η.E (maxContent η.E) with hl
  have hlmem : (l, l + maxContent η.E) ∈ η.E := diagLo_mem (maxContent_mem hE.2.1)
  have hshift : ∀ y : ℤ × ℤ, y ∈ η.E → y + (n : ℤ) • η.v ∈ D := by
    intro y hy
    refine (hmem _).2 ⟨n, by omega, ?_⟩
    simpa using hy
  have hmaxD : maxContent D = maxContent η.E + n * η.period := by
    apply maxContent_eq_of
    · have h := hshift _ hlmem
      have hc : content ((l, l + maxContent η.E) + (n : ℤ) • η.v) =
          maxContent η.E + n * η.period := by
        simp only [content, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, hP]
        ring
      rw [← hc]
      exact content_mem_contents h
    · intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      exact hle x hx
  have hneD : diagLo D (maxContent D) = l + n * η.v.1 := by
    rw [hmaxD]
    apply diagLo_eq_of
    · have h := hshift _ hlmem
      have e : (l, l + maxContent η.E) + (n : ℤ) • η.v =
          (l + n * η.v.1, l + n * η.v.1 + (maxContent η.E + n * η.period)) := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hP]; ring
      rwa [e] at h
    · intro i hi
      have h := hhigh _ hi (by simp [content])
      have hlo := diagLo_le (k := maxContent η.E) h (by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hP]
        ring)
      simp only [Prod.smul_fst, smul_eq_mul] at hlo
      linarith
  have hrows : ∀ X : Diagram, numRows X = (X.image Prod.fst).card := fun _ => rfl
  rw [← hrows, ← hrows, SkewRibbonPeriod.Coincident.Hat.numRows_eq hD,
    SkewRibbonPeriod.Coincident.Hat.numRows_eq hE]
  simp only [sw, ne]
  rw [hswD, hneD]
  ring

private theorem neg_one_pow_rows (a b n : ℕ) (v : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : (a : ℤ) = b - n * v) :
    (-1 : Lambda) ^ (a - 1) = (-1) ^ (b - 1) * ((-1) ^ v.natAbs) ^ n := by
  rw [← pow_mul]
  have hcast : ((v.natAbs * n : ℕ) : ℤ) = (v.natAbs : ℤ) * n := by push_cast; ring
  rcases le_or_gt 0 v with hv | hv
  · have hm' : ((v.natAbs * n : ℕ) : ℤ) = n * v := by
      rw [hcast, Int.natAbs_of_nonneg hv]; ring
    generalize v.natAbs * n = m at hm' ⊢
    generalize (n : ℤ) * v = u at h hm'
    have e : b - 1 = a - 1 + m := by omega
    rw [e, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  · have hm' : ((v.natAbs * n : ℕ) : ℤ) = -(n * v) := by
      rw [hcast, Int.ofNat_natAbs_of_nonpos hv.le]; ring
    generalize v.natAbs * n = m at hm' ⊢
    generalize (n : ℤ) * v = u at h hm'
    have e : a - 1 = b - 1 + m := by omega
    rw [e, pow_add]

/-- **The signed period law** `χ = (-1)^{v₁} A B Z` for an ordinary mark (`lem:oo-covariance`,
proof, with `k = -v₁`), including the vertical gauge. -/
theorem ooChi_eq (hη : η.IsLegal) (ho : η.IsOrdinary) :
    ooChi η = (-1) ^ η.v.1.natAbs *
      (normalizerRow η * normalizerColumn η * normalizerDiagonal η) := by
  rw [ooChi, xi_factor_normalizers hη.readoutLegal ho]
  unfold ooSigma edgeSign
  cases hc : η.case <;> simp <;> ring

/-- **The top-coefficient recurrence** (`lem:oo-covariance`): `γ_X(j) = γ_X(1) χ^{j-1}`.

**Differs from the paper's route.**  The paper reads the signed top coefficient of the row power
off its row count and corner; here the map is read in the corner library, where the top
generator's derivative of the modified generator is `A^{j-1} (-1)^{r-1} Θ Z^j B^{j-1}`, and the
ratio `γ(j) / γ(1)` is identified with `χ^{j-1}` through the signed period law `ooChi_eq`. -/
theorem ooGamma_recurrence (hη : η.IsLegal) (ho : η.IsOrdinary) (j : ℕ+) :
    ooGamma η hη j = ooGamma η hη 1 * ooChi η ^ ((j : ℕ) - 1) := by
  set ωc := SkewRibbonPeriod.toCornerMark η
  have hc : ωc.IsLegal := SkewRibbonPeriod.toCornerMark_isLegal hη
  have hp := hη.period_pos
  have key : ∀ M : ℕ+, ooGamma η hη M =
      ωc.normalA hc ^ ((M : ℕ) - 1) *
        ((-1) ^ (((η.compose (rowCells 0 ((M : ℕ) : ℤ))).image Prod.fst).card - 1) *
          (ωc.normalTheta hc * ωc.normalC hc ^ (M : ℕ) * ωc.normalB hc ^ ((M : ℕ) - 1))) := by
    intro M
    have hL : ((SkewRibbonPeriod.pv (SkewRibbonPeriod.periodPNat η hη) η.width M : ℕ+) : ℤ) =
        (M : ℤ) * ωc.period + ωc.width := by
      rw [SkewRibbonPeriod.toCornerMark_period, SkewRibbonPeriod.toCornerMark_width]
      push_cast [SkewRibbonPeriod.pv_coe, SkewRibbonPeriod.periodPNat_coe]
      rw [Int.toNat_of_nonneg hp.le]
    have hX : ωc.modifiedCompositionMap hc (X M) = ωc.modifiedGenerator hc M :=
      bind₁_X_right _ _
    unfold ooGamma
    rw [compositionMap_eq_modified hη, hX, hc.pderiv_modifiedGenerator_top M _ hL,
      SkewRibbonPeriod.toCornerMark_compose, ← rowCells_eq_horizontalRow]
  have hcard : ∀ M : ℕ+, 1 ≤ ((η.compose (rowCells 0 ((M : ℕ) : ℤ))).image Prod.fst).card :=
    fun M => Finset.card_pos.mpr ((hη.isConnectedSkew_compose
      (isConnectedSkew_rowCells (by exact_mod_cast M.pos))).2.1.image _)
  obtain ⟨n, hn⟩ : ∃ n, (j : ℕ) = n + 1 := ⟨(j : ℕ) - 1, by have := j.pos; omega⟩
  have hrj := card_rows_compose_rowCells hη n
  have hr1 := card_rows_compose_rowCells hη 0
  have hs := neg_one_pow_rows _ _ n η.v.1 (hcard j) (hcard 1) (by
    rw [hn, hrj, PNat.one_coe, (by rfl : (1 : ℕ) = 0 + 1), hr1]
    ring)
  rw [key j, key 1, ooChi_eq hη ho, SkewRibbonPeriod.normalizerRow_eq hη,
    SkewRibbonPeriod.normalizerColumn_eq hη, SkewRibbonPeriod.normalizerDiagonal_eq hη, hs]
  simp only [hn, PNat.one_coe, Nat.add_sub_cancel, Nat.sub_self, pow_zero, pow_one]
  ring

/-! ### `lem:mixed-covariance` -/

/-- `b_0 = A`: the empty row power is the mark. -/
theorem mixed_row_zero (η : MarkedInner) :
    cellSchur (η.compose (rowCells 0 ((0 : ℕ) : ℤ))) = normalizerRow η := by
  rw [Nat.cast_zero, compose_rowCells_zero]
  rfl

/-- **The row-power law** (`lem:mixed-covariance`, proof): for a legal case-`(V,H)` mark with
phases `s, t`, `V_{kp} b_j = (p (j - k) + ρ) (-1)^{-k v₁} (B Z)^k b_{j-k}`, `ρ = s - t`,
including `j = k` with `b_0 = A` (`mixed_row_zero`). -/
theorem mixed_row_covariance (h : η.IsLegalNonempty) (hd : η.case = .d) {s t : ℤ}
    (hph : η.IsPhases s t) {j k : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) :
    wDeriv (k * η.period.toNat) (cellSchur (η.compose (rowCells 0 (j : ℤ)))) =
      ((η.period * ((j : ℤ) - k) + (s - t) : ℤ) : Lambda) *
        (-1 : Lambda) ^ (k * (-η.v.1).toNat) *
        (normalizerColumn η * normalizerDiagonal η) ^ k *
        cellSchur (η.compose (rowCells 0 ((j - k : ℕ) : ℤ))) := by
  have hlt := h.phases_lt (Or.inr hd) hph
  rw [wDeriv_rowComposite h hd hph hlt (by omega) hk hkj]
  simp only [normalizerColumn, normalizerDiagonal]
  push_cast
  ring

/-- **Mixed covariance** (`lem:mixed-covariance`).  For a legal mixed mark, with `s, t` the
phases of its case-`(V,H)` form, `ρ = s - t` satisfies `0 < ρ < p`, `χ = (-1)^{-v₁} A B Z`,
`V_{kp} Φ_ω(Q) = χ^k Φ_ω(p V_k Q + ρ δ_k Q)` on the whole algebra, and every source normalizer
is fixed (killed) by `V_{kp}`. -/
theorem mixed_covariance_paper (h : η.IsLegal) (hm : η.case.IsMixed) {s t : ℤ}
    (hph : η.dForm.IsPhases s t) :
    (0 < s - t ∧ s - t < η.period) ∧
      mixedChi η = (-1 : Lambda) ^ (-η.v.1).toNat *
        (normalizerRow η * normalizerColumn η * normalizerDiagonal η) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ f : Lambda,
        wDeriv (k * η.period.toNat) (compositionMap η f) =
          mixedChi η ^ k * compositionMap η (mixedOp (η.period : ℚ) ((s - t : ℤ) : ℚ) k f)) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ D : Diagram, wDeriv (k * η.period.toNat) (fullNormalizer η D) = 0 := by
  have hn := dForm_legalNonempty h hm
  have hlt := hn.phases_lt (Or.inr (dForm_case_d hm)) hph
  have hq := hn.width_lt_period
  rw [dForm_period] at hq
  have hw : η.dForm.widthZ = (η.dForm.width : ℤ) := rfl
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  refine ⟨⟨by omega, by omega⟩, rfl, fun k hk f => mixed_covariance h hm hph hk f,
    fun k hk D => vKilled_fullNormalizer h D k (by omega)⟩

end SkewPeriodComparison
