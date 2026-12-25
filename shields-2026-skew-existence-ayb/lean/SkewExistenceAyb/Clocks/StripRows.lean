/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.CapStatic
import SkewExistenceAyb.Grids.StripIdentification
import SkewExistenceAyb.Grids.Restoration
import SkewExistenceAyb.Boundary.Polarization
import SkewRestorationClock.Strip.WordsStripBelow
import SkewRestorationClock.Strip.ChiFormula

/-!
# The strip identity over any number of bands, and `lem:cap-period`

The companion paper's strip lemma holds for an outer of any span `J`: the input of `ω ∘ A` agrees
below `J f` with the input `γ` of a long row strip times a series in `z ^ f`.  From it:

* `eq:port-heat`: the coarse letters of the strips of `ω` and of `ω^*` agree;
* the period-motion identity: off the pitch, shifting the output and the input of a log row by
  `f` preserves its derivative;
* the neutral row: at an output `m f`, the difference of the log rows of `ω ∘ T` and `ω^* ∘ T` has
  no derivative at the inputs `m f + ω.width` and above.

The last statement replaces the two facts the paper uses on the neutral part.

**Differs from the paper's route.**  The neutral row is reduced to the row outer of span `2 m`,
where it is a diagonal entry of the skew matrix of `prop:polarization` and therefore vanishes.

These give `lem:cap-period` with `thm:first-mark` below `N` and the data of the lemma as the only
inputs.
-/

namespace SkewExistenceAyb.Clocks.StripRows

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Domino SkewRestorationClock.Ribbon
  SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.ClosingColumn
  SkewExistenceAyb.Grids
open PowerSeries (coeff mk X C constantCoeff)

/-! ## Logarithmic derivatives in `z` -/

/-- `z u' / u`. -/
noncomputable def zl (u : PowerSeries HField) : PowerSeries HField :=
  X * PowerSeries.derivative u * u⁻¹

theorem zlog_eq_zl {A : Diagram} (hA : IsConnectedSkew A) : zlog hA = zl (uS hA) := rfl

theorem coeff_X_deriv (u : PowerSeries HField) (n : ℕ) :
    coeff n (X * PowerSeries.derivative u) = n * coeff n u := by
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

theorem zl_mul_self {u : PowerSeries HField} (hu : constantCoeff u ≠ 0) :
    zl u * u = X * PowerSeries.derivative u := by
  rw [zl, mul_assoc, PowerSeries.inv_mul_cancel _ hu, mul_one]

theorem zl_congr {u v : PowerSeries HField} (hu : constantCoeff u ≠ 0) (hv : constantCoeff v ≠ 0)
    {k : ℕ} (h : ∀ n ≤ k, coeff n u = coeff n v) : coeff k (zl u) = coeff k (zl v) := by
  have agree : ∀ n ≤ k, coeff n (zl u) = coeff n (zl v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro nk
      have e : coeff n (zl u * u) = coeff n (zl v * v) := by
        rw [zl_mul_self hu, zl_mul_self hv, coeff_X_deriv, coeff_X_deriv, h n nk]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ] at e
      have rest : ∑ x ∈ range n, coeff x (zl u) * coeff (n - x) u
          = ∑ x ∈ range n, coeff x (zl v) * coeff (n - x) v := by
        refine sum_congr rfl fun x hx => ?_
        rw [mem_range] at hx
        rw [ih x hx (by omega), h (n - x) (by omega)]
      rw [rest, Nat.sub_self] at e
      have e' := add_left_cancel e
      rw [← h 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply] at e'
      exact mul_right_cancel₀ hu e'
  exact agree k le_rfl

theorem zl_mul {u v : PowerSeries HField} (hu : constantCoeff u ≠ 0) (hv : constantCoeff v ≠ 0) :
    zl (u * v) = zl u + zl v := by
  have hu' := PowerSeries.mul_inv_cancel u hu
  have hv' := PowerSeries.mul_inv_cancel v hv
  unfold zl
  rw [Derivation.leibniz, PowerSeries.mul_inv_rev, smul_eq_mul, smul_eq_mul]
  linear_combination (X * PowerSeries.derivative v * v⁻¹) * hu' +
    (X * PowerSeries.derivative u * u⁻¹) * hv'

/-- The logarithmic derivative of `l(z ^ f)` is `f` times that of `l`, in `z ^ f`. -/
theorem coeff_zl_grid {f : ℕ} (f0 : 0 < f) {l : PowerSeries HField} (hl : constantCoeff l ≠ 0)
    (n : ℕ) : coeff n (zl (gridExpand f l)) = if f ∣ n then f * coeff (n / f) (zl l) else 0 := by
  have hf : f ≠ 0 := f0.ne'
  rw [gridExpand_eq_expand hf l]
  have hinv : (PowerSeries.expand f hf l)⁻¹ = PowerSeries.expand f hf l⁻¹ := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simpa using hl), ← map_mul,
      PowerSeries.inv_mul_cancel l hl, map_one]
  have hd : X * PowerSeries.derivative (PowerSeries.expand f hf l)
      = C (f : HField) * PowerSeries.expand f hf (X * PowerSeries.derivative l) := by
    ext k
    rw [coeff_X_deriv, PowerSeries.coeff_C_mul, PowerSeries.coeff_expand,
      PowerSeries.coeff_expand]
    split_ifs with h
    · rw [coeff_X_deriv, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' h]
    · simp
  rw [zl, hd, hinv, mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_expand]
  split_ifs with h
  · rfl
  · rw [mul_zero]

theorem constantCoeff_diagU_ne (B : Diagram) : constantCoeff (diagU B) ≠ (0 : HField) := by
  rw [constantCoeff_diagU]; exact one_ne_zero

theorem coeff_uS {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} (hk : k ≤ span A) :
    coeff k (uS hA) = coeff k (diagU A) := by
  rw [uS, PowerSeries.coeff_mk, uA_eq_coeff_diagU hA hk]

theorem coeff_zlog_diagU {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} (hk : k ≤ span A) :
    coeff k (zlog hA) = coeff k (zl (diagU A)) :=
  zl_congr (constantCoeff_uS hA) (constantCoeff_diagU_ne _)
    fun _ hn => coeff_uS hA (hn.trans hk)

/-! ## The derivations -/

theorem letterDer_eq_pderiv (k : ℕ+) (a : Lambda) :
    letterDer (k : ℕ) a = MvPolynomial.pderiv k a := by
  have hk : 0 < (k : ℕ) := k.pos
  have C0 : ∀ q : ℚ, letterDer (k : ℕ) (MvPolynomial.C q) = 0 := by
    intro q
    have hd : (q.den : Lambda) * MvPolynomial.C q
        = (q.num : Lambda) := by
      rw [← map_natCast (MvPolynomial.C (σ := ℕ+) (R := ℚ)), ← map_mul, ← map_intCast
        (MvPolynomial.C (σ := ℕ+) (R := ℚ))]
      congr 1
      rw [mul_comm]; exact Rat.mul_den_eq_num q
    have := congrArg (letterDer (k : ℕ)) hd
    rw [Derivation.leibniz, Derivation.map_natCast, Derivation.map_intCast, smul_zero,
      add_zero, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast q.den_nz)
  induction a using MvPolynomial.induction_on with
  | C q => rw [C0, MvPolynomial.pderiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp =>
    have hX : letterDer (k : ℕ) (MvPolynomial.X j) = MvPolynomial.pderiv k (MvPolynomial.X j) := by
      have hj : hPos (j : ℕ) = MvPolynomial.X j := by
        simp [hPos]
        rfl
      rw [← hj, letterDer_hPos _ _ hk, hj, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases c : j = k
      · simp [c]
      · rw [ite_eq_right (mt PNat.coe_injective.eq_iff.1 c), ite_eq_right c]
    rw [Derivation.leibniz, Derivation.leibniz, hp, hX]

/-- `∂_{h_k}` as a derivation of the letter field. -/
noncomputable def Dh (k : ℕ+) : DerOn LambdaField := extendDer (letterDer (k : ℕ))

theorem Dh_eq_dh (k : ℕ+) (z : HField) : Dh k z = dh k z := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Lambda) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  rw [dh_div k a hb0]
  have φ0 : algebraMap Lambda HField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr hb0
  have e : algebraMap Lambda HField b * (algebraMap Lambda HField a / algebraMap Lambda HField b)
      = algebraMap Lambda HField a := mul_div_cancel₀ _ φ0
  have h := congrArg (Dh k) e
  unfold Dh at h ⊢
  rw [derOn_mul, extendDer_algebraMap, extendDer_algebraMap,
    letterDer_eq_pderiv, letterDer_eq_pderiv] at h
  rw [eq_div_iff (pow_ne_zero 2 φ0), map_sub, map_mul, map_mul, ← h]
  field_simp
  ring

theorem serD_Dh_jt (k : ℕ+) : serD (Dh k) jtSeries = (X : PowerSeries LambdaField) ^ (k : ℕ) :=
  serD_letterDer _ k.pos

theorem Dh_low (k : ℕ+) {i : ℕ} (hi : i < k) : Dh k (coeff i jtSeries) = 0 := by
  have := congrArg (coeff i) (serD_Dh_jt k)
  rwa [coeff_serD, PowerSeries.coeff_X_pow, ite_eq_right hi.ne] at this

/-- The log row, differentiated: the difference of the two `∂ log U`. -/
theorem dh_logRow {A T : Diagram} (hA : IsConnectedSkew A) (hT : IsConnectedSkew T) (ℓ : ℕ+)
    {i : ℕ} (i0 : 0 < i) :
    dh ℓ (logRow hA hT i) = coeff i (qS hT ℓ) - coeff i (qS hA ℓ) := by
  have h0 : (i : HField) ≠ 0 := Nat.cast_ne_zero.2 i0.ne'
  have e : logRow hA hT i * i = coeff i (zlog hT) - coeff i (zlog hA) := by
    rw [logRow, div_mul_cancel₀ _ h0]
  have := congrArg (Dh ℓ) e
  have nat : Dh ℓ (i : HField) = 0 := by
    have := dh_algebraMap ℓ (i : Lambda)
    rw [map_natCast, Derivation.map_natCast, map_zero] at this
    rw [Dh_eq_dh, this]
  rw [derOn_mul, nat, mul_zero, zero_add, map_sub, Dh_eq_dh,
    Dh_eq_dh, Dh_eq_dh, dh_coeff_zlog, dh_coeff_zlog, ← mul_sub] at this
  exact mul_left_cancel₀ h0 this

/-! ## Rows and their composites -/

/-- `R` is the row of `n` cells, by its two words. -/
def RowWords (R : Diagram) (n : ℕ) : Prop :=
  IsConnectedSkew R ∧ span R = n ∧
    ∀ k ≤ n, wordX R k = (if k = n then 1 else 0) ∧ wordY R k = (if k = 0 then 1 else 0)

theorem exists_rowWords {n : ℕ} (n0 : 0 < n) : ∃ R, RowWords R n := exists_row n0

theorem RowWords.y {R : Diagram} {n : ℕ} (h : RowWords R n) :
    ∀ i, 1 ≤ i → i ≤ n → wordY R i = 0 := fun i h1 h2 => by
  rw [(h.2.2 i h2).2, ite_eq_right (by omega)]

/-- The coarse letters of the strip of `ω` read on the row `R`, at the phase `s`. -/
noncomputable def coarse (ω : MarkedInner) (p : ℕ) (R : Diagram) (s : ℕ) : PowerSeries HField :=
  mk fun i => coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
    coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))

/-- The data of the strip lemma for one mark, one row strip and one outer. -/
structure OuterStrip (ω : MarkedInner) (p : ℕ) (c γ : PowerSeries HField) (A : Diagram) (M : ℕ)
    (l : PowerSeries HField) : Prop where
  unit : ∃ Lc, IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
      (univ.image (Prof.properCol (cellProfile A).2))
      (univ.image (Prof.properRow (cellProfile A).2)) ∧
    l = unitU (Prof.span (cellProfile A).2) Lc c
  l0 : coeff 0 l = 1
  lY : ∀ j, 1 ≤ j → j ≤ M → wordY A j = 0 → coeff j l = 0
  lX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0
  agree : ∀ n, n < M * p → coeff n (diagU (ω.compose A)) = coeff n (γ * gridExpand p l)

theorem exists_outerStrip {ω : MarkedInner} {p N M s t : ℕ} {R A : Diagram} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) (hR : RowWords R N)
    (hA : IsConnectedSkew A) (hspA : span A = M) (hMN : M < N) :
    ∃ l, OuterStrip ω p (coarse ω p R s) (diagU (ω.compose R)) A M l := by
  obtain ⟨l, _, c, hl0, -, hstrip, -, -, -, -, ⟨Lc, hLc, hl⟩, ⟨s', t', hph', -, hc⟩⟩ :=
    lem_strip hω hp hf hA hR.1 hspA hR.2.1 hMN hR.y
  have hs : s' = s := by exact_mod_cast (hasPhases_unique hph' hph).1
  have ec : c = coarse ω p R s := by
    ext i
    rw [hc i, coarse, PowerSeries.coeff_mk, hs]
  subst ec
  have fl := unitU_flags (cellProfile A).2 hLc
  have hspan : Prof.span (cellProfile A).2 = M := by
    rw [SkewRestorationClock.Domino.span_cellProfile hA, hspA]
  refine ⟨l, ⟨⟨Lc, hLc, hl⟩, hl0, fun j h1 h2 hy => ?_, fun j h1 hx => ?_, hstrip⟩⟩
  · rw [hl]
    refine fl.2.1 j h1 (by omega) ?_
    rw [← SkewRestorationClock.Domino.wordY_cellProfile hA]
    exact hy
  · rw [hl]
    exact fl.2.2 j (by omega) (by rw [← SkewRestorationClock.Domino.wordX_cellProfile hA]; exact hx)

/-- The monic of a composite is the top coefficient of `H U`. -/
theorem coeff_top_eq_chi {A : Diagram} (hA : IsConnectedSkew A) :
    coeff (span A) (jtSeries * diagU A) = chi hA := by
  rw [← vA_span hA, ← coeff_hS_mul_uS hA, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [coeff_uS hA (by omega)]
  congr 1

theorem chi_congr {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (h : A = B) :
    chi hA = chi hB := by
  subst h; rfl

/-- The monic formula of the strip identity: `χ_{ω ∘ A} = χ_{ω ∘ □} / c_1 · [z^M] c l`. -/
theorem chi_outer {ω : MarkedInner} {p N M s t : ℕ} {R A : Diagram} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) (hR : RowWords R N)
    (hA : IsConnectedSkew A) (hspA : span A = M) (hMN : M < N) {l : PowerSeries HField}
    (O : OuterStrip ω p (coarse ω p R s) (diagU (ω.compose R)) A M l) :
    coeff 1 (coarse ω p R s) ≠ 0 ∧
      chi (hω.isConnectedSkew_compose hA)
        = chi (hω.isConnectedSkew_compose cell1_connected) / coeff 1 (coarse ω p R s)
          * coeff M (coarse ω p R s * l) := by
  have N1 : 1 < N := by
    have := SkewRestorationClock.Words.span_pos hA
    omega
  have hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0 := by
    obtain ⟨_, _, _, -, -, -, -, -, -, -, -, ⟨s', t', hph', hσ, -⟩⟩ :=
      lem_strip hω hp hf hA hR.1 hspA hR.2.1 hMN hR.y
    have hs : s' = s := by exact_mod_cast (hasPhases_unique hph' hph).1
    rwa [hs] at hσ
  have h := chi_formula (c := coarse ω p R s) (l := l) hω hp hf hph hA hR.1 hspA hR.2.1 hMN hR.y
    hσ (fun i => by rw [coarse, PowerSeries.coeff_mk]) O.l0
    (fun j h1 h2 hy => O.lY j h1 h2.le hy) O.lX
    (O.lY M (by have := SkewRestorationClock.Words.span_pos hA; omega) le_rfl (by
      rw [← hspA]
      have := (closedWord_wordX_wordY hA)
      exact this.cap_span.1))
  obtain ⟨c1, -, e⟩ := h
  refine ⟨c1, ?_⟩
  have s1 := span_compose_nat hω hp hA
  have s2 := span_compose_nat hω hp cell1_connected
  rw [hspA] at s1
  rw [span_cell1, one_mul] at s2
  rw [← coeff_top_eq_chi, ← coeff_top_eq_chi, s1, s2]
  exact e

/-! ## `eq:port-heat` -/

/-- The column of two cells. -/
def col2 : Diagram := skewOf [1, 1] []

theorem col2_connected : IsConnectedSkew col2 := by decide +kernel

theorem col2_facts : span col2 = 2 ∧ wordX col2 1 = 1 ∧ wordY col2 2 = 0 ∧
    wordX (SkewGluing.rotate col2) 1 = 1 ∧ wordY (SkewGluing.rotate col2) 2 = 0 := by
  decide +kernel

/-- **`eq:port-heat`**: the coarse letters of the strips of `ω` and of its turn agree. -/
theorem port_heat {ω : MarkedInner} {p N s t s' t' : ℕ} {R : Diagram} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) (hph' : ω.rotate.HasPhases s' t')
    (hR : RowWords R N) (N2 : 2 < N) {j : ℕ} (hj : j < N) :
    coeff j (coarse ω p R s) = coeff j (coarse ω.rotate p R s') := by
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  set c := coarse ω p R s with hc
  set c' := coarse ω.rotate p R s' with hc'
  have c0 : ∀ (ω : MarkedInner) (s : ℕ),
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0 →
      coeff 0 (coarse ω p R s) = 1 := fun ω s h => by
    rw [coarse, PowerSeries.coeff_mk, zero_mul, zero_add, div_self h]
  have σne : ∀ (ω : MarkedInner) (s t : ℕ), ω.IsLegal → ω.period = p → ω.HasPhases s t →
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0 := by
    intro ω s t hω hp hph
    obtain ⟨_, _, _, -, -, -, -, -, -, -, -, ⟨s', t', hph', hσ, -⟩⟩ :=
      lem_strip hω hp hf cell1_connected hR.1 span_cell1 hR.2.1 (by omega : 1 < N) hR.y
    have hs : s' = s := by exact_mod_cast (hasPhases_unique hph' hph).1
    rwa [hs] at hσ
  -- equal monics on an outer and its turn
  have key : ∀ (A : Diagram) (M : ℕ) (hA : IsConnectedSkew A), span A = M → M < N →
      ∀ l l', OuterStrip ω p c (diagU (ω.compose R)) A M l →
        OuterStrip ω.rotate p c' (diagU (ω.rotate.compose R)) (SkewGluing.rotate A) M l' →
        coeff 1 c ≠ 0 ∧ coeff 1 c' ≠ 0 ∧
          coeff M (c * l) / coeff 1 c = coeff M (c' * l') / coeff 1 c' := by
    intro A M hA hsA hMN l l' O O'
    have hAr : IsConnectedSkew (SkewGluing.rotate A) := isConnectedSkew_rotate hA
    have hsAr : span (SkewGluing.rotate A) = M := by rw [span_rotate]; exact hsA
    obtain ⟨c1, e⟩ := chi_outer hω hp hf hph hR hA hsA hMN O
    obtain ⟨c1', e'⟩ := chi_outer hω' hp' hf hph' hR hAr hsAr hMN O'
    have rot : ∀ (B : Diagram) (hB : IsConnectedSkew B),
        chi (hω'.isConnectedSkew_compose (isConnectedSkew_rotate hB))
          = chi (hω.isConnectedSkew_compose hB) := fun B hB => by
      rw [chi_congr _ (isConnectedSkew_rotate (hω.isConnectedSkew_compose hB))
        (MarkedInner.rotate_compose hB.2.1 ω), chi_rotate]
    have cell : chi (hω'.isConnectedSkew_compose cell1_connected)
        = chi (hω.isConnectedSkew_compose cell1_connected) := by
      have ec : SkewGluing.rotate cell1 = cell1 := by decide +kernel
      rw [← rot cell1 cell1_connected]
      exact chi_congr _ _ (by rw [ec])
    have := rot A hA
    rw [e, e', cell] at this
    refine ⟨c1, c1', ?_⟩
    have χ0 := chi_ne_zero (hω.isConnectedSkew_compose cell1_connected)
    refine (mul_left_cancel₀ χ0 ?_).symm
    linear_combination this
  -- rows
  have rows : ∀ j, 1 ≤ j → j < N → coeff 1 c ≠ 0 ∧ coeff 1 c' ≠ 0 ∧
      coeff j c / coeff 1 c = coeff j c' / coeff 1 c' := by
    intro j j1 jN
    obtain ⟨A, hA⟩ := exists_rowWords (n := j) (by omega)
    obtain ⟨l, O⟩ := exists_outerStrip hω hp hf hph hR hA.1 hA.2.1 jN
    have hAr : IsConnectedSkew (SkewGluing.rotate A) := isConnectedSkew_rotate hA.1
    have hsAr : span (SkewGluing.rotate A) = j := by rw [span_rotate]; exact hA.2.1
    obtain ⟨l', O'⟩ := exists_outerStrip hω' hp' hf hph' hR hAr hsAr jN
    have row : ∀ (b l : PowerSeries HField), coeff 0 l = 1 →
        (∀ i, 1 ≤ i → i ≤ j → coeff i l = 0) → coeff j (b * l) = coeff j b := by
      intro b l h0 hz
      rw [PowerSeries.coeff_mul, sum_eq_single (j, 0)]
      · rw [h0, mul_one]
      · intro x hx ne
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        have : x.2 ≠ 0 := fun c => ne (Prod.ext (by simp only; omega) c)
        rw [hz x.2 (by omega) (by omega), mul_zero]
      · exact fun h => absurd (by rw [HasAntidiagonal.mem_antidiagonal]; rfl) h
    have h := key A j hA.1 hA.2.1 jN l l' O O'
    rw [row c l O.l0 (fun i h1 h2 => O.lY i h1 h2 (hA.y i h1 h2)),
      row c' l' O'.l0 (fun i h1 h2 => O'.lY i h1 h2
        (wordY_rotate_row hA.1 hA.2.1 hA.y i h1 h2))] at h
    exact h
  -- the column
  have col : coeff 1 c = coeff 1 c' := by
    obtain ⟨hs, wx, wy, wx', wy'⟩ := col2_facts
    have hA := col2_connected
    obtain ⟨l, O⟩ := exists_outerStrip hω hp hf hph hR hA hs N2
    have hAr : IsConnectedSkew (SkewGluing.rotate col2) := isConnectedSkew_rotate hA
    have hsAr : span (SkewGluing.rotate col2) = 2 := by rw [span_rotate]; exact hs
    obtain ⟨l', O'⟩ := exists_outerStrip hω' hp' hf hph' hR hAr hsAr N2
    have two : ∀ (b l : PowerSeries HField), coeff 0 b = 1 → coeff 0 l = 1 → coeff 2 l = 0 →
        coeff 1 (b * l) = 0 → coeff 2 (b * l) = coeff 2 b - coeff 1 b * coeff 1 b := by
      intro b l b0 h0 h2 h1
      have e1 : coeff 1 (b * l) = coeff 1 b + coeff 1 l := by
        rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
          sum_range_one]
        simp [b0, h0, add_comm]
      have e2 : coeff 2 (b * l) = coeff 2 b + coeff 1 b * coeff 1 l := by
        rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
          sum_range_succ, sum_range_one]
        simp [b0, h0, h2, add_comm]
      rw [e1] at h1
      rw [e2]
      linear_combination coeff 1 b * h1
    have b0 := c0 ω s (σne ω s t hω hp hph)
    have b0' := c0 ω.rotate s' (σne _ s' t' hω' hp' hph')
    have h := key col2 2 hA hs N2 l l' O O'
    rw [two c l b0 O.l0 (O.lY 2 (by omega) le_rfl wy) (O.lX 1 (by omega) wx),
      two c' l' b0' O'.l0 (O'.lY 2 (by omega) le_rfl wy') (O'.lX 1 (by omega) wx')] at h
    obtain ⟨c1, c1', h⟩ := h
    have r2 := (rows 2 (by omega) N2).2.2
    rw [sub_div, sub_div, r2, mul_div_cancel_right₀ _ c1, mul_div_cancel_right₀ _ c1'] at h
    exact sub_right_injective h
  rcases Nat.eq_zero_or_pos j with rfl | j1
  · rw [c0 ω s (σne ω s t hω hp hph), c0 ω.rotate s' (σne _ s' t' hω' hp' hph')]
  obtain ⟨c1, c1', h⟩ := rows j j1 hj
  rw [← col] at h
  exact (div_left_inj' c1).1 h

/-- The coarse inputs of one outer through `ω` and through `ω^*` are equal. -/
theorem outerStrip_turn_eq {ω : MarkedInner} {p N M s t s' t' : ℕ} {R T : Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hph' : ω.rotate.HasPhases s' t') (hR : RowWords R N) (N2 : 2 < N) (hT : IsConnectedSkew T)
    (TN : span T < N) {γ γ' l l' : PowerSeries HField}
    (O : OuterStrip ω p (coarse ω p R s) γ T M l)
    (O' : OuterStrip ω.rotate p (coarse ω.rotate p R s') γ' T M l') : l = l' := by
  have sP : Prof.span (cellProfile T).2 = span T :=
    SkewRestorationClock.Domino.span_cellProfile hT
  have eq : ∀ j ≤ span T,
      coeff j (coarse ω p R s) = coeff j (coarse ω.rotate p R s') := fun j hj =>
    port_heat hω hp hf hph hph' hR N2 (by omega)
  obtain ⟨Lc, hLc, hl⟩ := O.unit
  obtain ⟨Lc', hLc', hl'⟩ := O'.unit
  have em : mulMat (Prof.span (cellProfile T).2) (coarse ω p R s)
      = mulMat (Prof.span (cellProfile T).2) (coarse ω.rotate p R s') := by
    ext i j
    rw [mulMat_apply, mulMat_apply]
    split_ifs
    · exact eq _ (by have := i.isLt; omega)
    · rfl
  have ec : coeffVec (Prof.span (cellProfile T).2) (coarse ω p R s)
      = coeffVec (Prof.span (cellProfile T).2) (coarse ω.rotate p R s') := by
    funext i
    exact eq _ (by have := i.isLt; omega)
  rw [← em] at hLc'
  rw [hl, hl', ← hLc.unique hLc']
  unfold unitU
  rw [ec]

/-! ## The neutral row -/

/-- The log coefficient of a composite below the strip, split into the strip and coarse parts. -/
theorem coeff_zlog_split {ω : MarkedInner} {p M : ℕ} {c : PowerSeries HField} {R A l}
    (hω : ω.IsLegal) (hp : ω.period = p) (f0 : 0 < p)
    (O : OuterStrip ω p c (diagU (ω.compose R)) A M l) (hA : IsConnectedSkew A)
    (hspA : span A = M) {k : ℕ} (hk : k < M * p) :
    coeff k (zlog (hω.isConnectedSkew_compose hA))
      = coeff k (zl (diagU (ω.compose R))) + if p ∣ k then p * coeff (k / p) (zl l) else 0 := by
  have hl : constantCoeff l ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, O.l0]; exact one_ne_zero
  have hg : constantCoeff (gridExpand p l) ≠ 0 := by
    rw [gridExpand_eq_expand f0.ne' l]; simpa using hl
  have sA := span_compose_nat hω hp hA
  rw [hspA] at sA
  rw [coeff_zlog_diagU _ (by omega), ← coeff_zl_grid f0 hl, ← map_add,
    ← zl_mul (constantCoeff_diagU_ne _) hg]
  exact zl_congr (constantCoeff_diagU_ne _)
    (by rw [map_mul]; exact mul_ne_zero (constantCoeff_diagU_ne _) hg)
    fun n hn => O.agree n (by omega)

/-- **The neutral row on a row outer of span `2 m`**: it is a diagonal entry of the skew matrix of
`prop:polarization`. -/
theorem neutral_row {ω : MarkedInner} {p m : ℕ} {R : Diagram} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (m0 : 0 < m) (hR : RowWords R (2 * m))
    (hX : IsConnectedSkew (ω.compose R)) (ℓ : ℕ+) (hℓ : m * p + ω.width ≤ (ℓ : ℕ)) :
    coeff (m * p) (qS (isConnectedSkew_rotate hX) ℓ) - coeff (m * p) (qS hX ℓ) = 0 := by
  have p0 : 0 < p := by omega
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  set N := 2 * m * p + ω.width with hN
  have sX : span (ω.compose R) = N := by rw [span_compose_nat hω hp hR.1, hR.2.1]
  have h : Coequal (ω.compose R) (SkewGluing.rotate (ω.compose R)) N :=
    ⟨hX, isConnectedSkew_rotate hX, (cellSchur_rotate _).symm, sX⟩
  have mp : 0 < m * p := Nat.mul_pos m0 p0
  have mpN : 2 * m * p = m * p + m * p := by ring
  -- above the cut both derivatives vanish
  have low : ∀ (ω' : MarkedInner) (R' : Diagram), ω'.IsLegal → ω'.period = p →
      ω'.width = ω.width → IsConnectedSkew R' → span R' = 2 * m →
      (∀ i, 1 ≤ i → i ≤ 2 * m → wordY R' i = 0) → ∀ (hQ : IsConnectedSkew (ω'.compose R'))
      (a : ℕ+), m * p + ω.width < a → coeff (m * p) (qS hQ a) = 0 := by
    intro ω' R' hω₁ hp₁ hw hR' sR' yR' hQ a ha
    have sQ : span (ω'.compose R') = N := by
      rw [span_compose_nat hω₁ hp₁ hR', sR', hw]
    have cut : heightB (ω'.compose R') (m * p + ω.width) = 1 := by
      rw [← hw, heightB_compose_head hω₁ hp₁ hf hR' (by omega),
        heightB_row hR' sR' yR' (by omega)]
    have z := deriv_diagU_low hQ (q := m * p + ω.width) (by omega) cut (Dh a)
      (fun i hi => Dh_low a (by omega))
    rw [qS, PowerSeries.coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    have : coeff x.1 (dS a (uS hQ)) = 0 := by
      rw [dS, PowerSeries.coeff_mk, ← Dh_eq_dh, coeff_uS hQ (by omega)]
      exact z x.1 (by omega)
    rw [this, zero_mul]
  have lowX := low ω R hω hp rfl hR.1 hR.2.1 hR.y hX
  have lowT : ∀ a : ℕ+, m * p + ω.width < a →
      coeff (m * p) (qS (isConnectedSkew_rotate hX) a) = 0 := by
    intro a ha
    have e := MarkedInner.rotate_compose hR.1.2.1 ω
    have hQ := hω'.isConnectedSkew_compose (isConnectedSkew_rotate hR.1)
    have := low ω.rotate (SkewGluing.rotate R) hω' hp' (MarkedInner.width_rotate ω)
      (isConnectedSkew_rotate hR.1) (by rw [span_rotate]; exact hR.2.1)
      (wordY_rotate_row hR.1 hR.2.1 hR.y) hQ a ha
    have q : ∀ {B B' : Diagram} (hB : IsConnectedSkew B) (hB' : IsConnectedSkew B'), B = B' →
        qS hB a = qS hB' a := fun _ _ e => by subst e; rfl
    rwa [q hQ (isConnectedSkew_rotate hX) e] at this
  by_cases top : (ℓ : ℕ) = m * p + ω.width
  swap
  · have : m * p + ω.width < ℓ := by omega
    rw [lowT ℓ this, lowX ℓ this, sub_zero]
  clear hℓ
  have hℓ := top
  have skew : ent h.xM (m * p) (m * p) = 0 := by
    have := h.ent_skew (m * p) (m * p)
    have two : (2 : HField) * ent h.xM (m * p) (m * p) = 0 := by linear_combination this
    exact (mul_eq_zero.1 two).resolve_left two_ne_zero
  have mN : m * p < N + 1 := by omega
  have dQv : ∀ (a : Fin (N + 1)) (a0 : 0 < (a : ℕ)),
      h.dQ ⟨m * p, mN⟩ a
        = coeff (m * p) (qS h.right ⟨a, a0⟩) - coeff (m * p) (qS h.left ⟨a, a0⟩) := by
    intro a a0
    have col : ∀ (B : Diagram) (hB : IsConnectedSkew B) (sB : span B = N),
        qM hB sB ⟨m * p, mN⟩ a = coeff (m * p) (qS hB ⟨a, a0⟩) := by
      intro B hB sB
      have := congrFun (qM_mulVec_eVec hB sB ⟨a, a0⟩) ⟨m * p, mN⟩
      have ev : eVec N ((⟨a, a0⟩ : ℕ+) : ℕ) = Pi.single a 1 := by
        funext y
        simp only [eVec, Pi.single_apply, Fin.ext_iff]
        simp [vec, PowerSeries.coeff_X_pow]
      erw [ev, mulVec_single_one] at this
      exact this
    rw [Coequal.dQ, Matrix.sub_apply, col, col]
  have entry : ent h.xM (m * p) (m * p)
      = h.dQ ⟨m * p, mN⟩ ⟨ℓ, by omega⟩ * coeff 0 (wS h.left)⁻¹ := by
    rw [ent_of_lt _ mN mN, h.xM_eq, Matrix.mul_apply]
    have rv : (Fin.rev (⟨m * p, mN⟩ : Fin (N + 1)) : ℕ) = ℓ := by
      rw [Fin.val_rev]; simp only; omega
    rw [sum_eq_single (⟨ℓ, by omega⟩ : Fin (N + 1))]
    · congr 1
      unfold hankelInv
      simp only [submatrix_apply, id_eq, toep, of_apply]
      rw [ite_eq_left (by rw [Fin.le_def, rv]), rv, Nat.sub_self]
    · intro a _ ne
      have ne' : (a : ℕ) ≠ ℓ := fun c => ne (Fin.ext c)
      rcases Nat.lt_or_gt_of_ne ne' with lt | gt
      · have : (hankelInv N (wS h.left)) a ⟨m * p, mN⟩ = 0 := by
          unfold hankelInv
          simp only [submatrix_apply, id_eq, toep, of_apply]
          rw [ite_eq_right (by rw [Fin.le_def, rv]; omega)]
        rw [this, mul_zero]
      · have a0 : 0 < (a : ℕ) := by omega
        have gt' : m * p + ω.width < ((⟨a, a0⟩ : ℕ+) : ℕ) := by
          change m * p + ω.width < (a : ℕ)
          omega
        rw [dQv a a0, lowX _ gt']
        change (coeff (m * p) (qS (isConnectedSkew_rotate hX) ⟨a, a0⟩) - 0) * _ = 0
        rw [lowT _ gt', sub_zero, zero_mul]
    · exact fun c => absurd (mem_univ _) c
  rw [entry] at skew
  have w0 : coeff 0 (wS h.left)⁻¹ ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
    exact inv_ne_zero (constantCoeff_wS _)
  have z := (mul_eq_zero.1 skew).resolve_right w0
  rw [dQv _ ℓ.pos] at z
  exact z

/-- **The neutral row**: for every connected outer `T` and every output `m f` below its span, the
log row of `ω ∘ T` against `ω^* ∘ T` has no derivative at the inputs `m f + ω.width` and
above. -/
theorem neutral {ω : MarkedInner} {p m : ℕ} {T : Diagram} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) (hT : IsConnectedSkew T) (m0 : 0 < m) (mT : m < span T)
    (hC : IsConnectedSkew (ω.compose T)) (hC' : IsConnectedSkew (ω.rotate.compose T))
    (ℓ : ℕ+) (hℓ : m * p + ω.width ≤ (ℓ : ℕ)) :
    dh ℓ (logRow hC hC' (m * p)) = 0 := by
  have p0 : 0 < p := by omega
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  obtain ⟨s, t, hph⟩ : ∃ s t : ℕ, ω.HasPhases s t := by
    obtain ⟨s, t, h⟩ := MarkedInner.IsLegal.exists_hasPhases hω
    obtain ⟨⟨hs, -, ht, -⟩, -⟩ := MarkedInner.HasPhases.facts hω h
    exact ⟨s.toNat, t.toNat, by rwa [Int.toNat_of_nonneg hs, Int.toNat_of_nonneg ht]⟩
  obtain ⟨s', t', hph'⟩ : ∃ s t : ℕ, ω.rotate.HasPhases s t := by
    obtain ⟨s, t, h⟩ := MarkedInner.IsLegal.exists_hasPhases hω'
    obtain ⟨⟨hs, -, ht, -⟩, -⟩ := MarkedInner.HasPhases.facts hω' h
    exact ⟨s.toNat, t.toNat, by rwa [Int.toNat_of_nonneg hs, Int.toNat_of_nonneg ht]⟩
  obtain ⟨R, hR⟩ := exists_rowWords (n := span T + 2 * m + 3) (by omega)
  obtain ⟨Q, hQ⟩ := exists_rowWords (n := 2 * m) (by omega)
  have TN : span T < span T + 2 * m + 3 := by omega
  have QN : 2 * m < span T + 2 * m + 3 := by omega
  obtain ⟨l, O⟩ := exists_outerStrip hω hp hf hph hR hT rfl TN
  obtain ⟨l', O'⟩ := exists_outerStrip hω' hp' hf hph' hR hT rfl TN
  obtain ⟨g, G⟩ := exists_outerStrip hω hp hf hph hR hQ.1 hQ.2.1 QN
  have hQr : IsConnectedSkew (SkewGluing.rotate Q) := isConnectedSkew_rotate hQ.1
  have sQr : span (SkewGluing.rotate Q) = 2 * m := by rw [span_rotate]; exact hQ.2.1
  obtain ⟨g', G'⟩ := exists_outerStrip hω' hp' hf hph' hR hQr sQr QN
  have ll : l = l' := outerStrip_turn_eq hω hp hf hph hph' hR (by omega) hT TN O O'
  -- the coarse input of the short row does not reach degree `m`
  have short : ∀ (g : PowerSeries HField), coeff 0 g = 1 →
      (∀ j, 1 ≤ j → j ≤ 2 * m → coeff j g = 0) → coeff m (zl g) = 0 := by
    intro g g0 gz
    have g0' : constantCoeff g ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, g0]; exact one_ne_zero
    rw [zl_congr g0' (v := 1) (by simp) (k := m) (fun n hn => ?_)]
    · simp [zl]
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · rw [g0]; simp
    · rw [gz n n0 (by omega), PowerSeries.coeff_one, ite_eq_right n0.ne']
  have sg : coeff m (zl g) = 0 :=
    short g G.l0 fun j h1 h2 => G.lY j h1 h2 (hQ.y j h1 h2)
  have sg' : coeff m (zl g') = 0 :=
    short g' G'.l0 fun j h1 h2 => G'.lY j h1 h2 (wordY_rotate_row hQ.1 hQ.2.1 hQ.y j h1 h2)
  have mp : 0 < m * p := Nat.mul_pos m0 p0
  have mT' : m * p < span T * p := Nat.mul_lt_mul_of_pos_right mT p0
  have mQ : m * p < 2 * m * p := Nat.mul_lt_mul_of_pos_right (by omega) p0
  have dv : p ∣ m * p := dvd_mul_left p m
  have dq : m * p / p = m := Nat.mul_div_cancel m p0
  have hX := hω.isConnectedSkew_compose hQ.1
  have hY := hω'.isConnectedSkew_compose hQr
  have reduce : logRow hC hC' (m * p) = logRow hX hY (m * p) := by
    unfold logRow
    rw [coeff_zlog_split hω' hp' p0 O' hT rfl mT', coeff_zlog_split hω hp p0 O hT rfl mT',
      coeff_zlog_split hω' hp' p0 G' hQr sQr mQ, coeff_zlog_split hω hp p0 G hQ.1 hQ.2.1 mQ,
      ite_eq_left dv, ite_eq_left dv, ite_eq_left dv, ite_eq_left dv, dq, sg, sg', ll]
    ring
  have turn : logRow hX hY (m * p) = logRow hX (isConnectedSkew_rotate hX) (m * p) := by
    have e1 : uA hY = uA (isConnectedSkew_rotate hX) :=
      Induction.uA_congr _ _ (MarkedInner.rotate_compose hQ.1.2.1 ω)
    have z : zlog hY = zlog (isConnectedSkew_rotate hX) := by
      have : uS hY = uS (isConnectedSkew_rotate hX) := by
        unfold uS; rw [e1]
      rw [zlog_eq_zl, zlog_eq_zl, this]
    unfold logRow
    rw [z]
  rw [reduce, turn, dh_logRow _ _ _ mp]
  exact neutral_row hω hp hf m0 hQ hX ℓ hℓ

/-! ## Motion of the pitch -/

theorem phaseVec_X_mul {f : ℕ} (g : PowerSeries LambdaField) :
    phaseVec f ((X : PowerSeries LambdaField) ^ f * g)
      = fun i => X * phaseVec f g i := by
  funext i
  ext n
  have hi := i.isLt
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, phaseVec, coeff_phase, zero_mul, zero_add,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  | succ n =>
    have e : (n + 1) * f + (i : ℕ) = (n * f + i) + f := by ring
    rw [PowerSeries.coeff_succ_X_mul, phaseVec, phaseVec, coeff_phase, coeff_phase, e,
      PowerSeries.coeff_X_pow_mul]

/-- **The period motion of a strip signal**: `∂_{h_{j+f}} û = z ^ f ∂_{h_j} û`. -/
theorem serD_shift {f : ℕ} (f0 : 0 < f) {S : AnyStrip LambdaField f jtSeries}
    (cyc : IsCycSignal S.L jtSeries S.û) (j j' : ℕ+) (hj : (j' : ℕ) = j + f) :
    serD (Dh j') S.û = (X : PowerSeries LambdaField) ^ f * serD (Dh j) S.û := by
  have val : ∀ k : ℕ+, phaseVec f (serD (Dh k) S.û)
      = -(S.L *ᵥ phaseVec f ((X : PowerSeries LambdaField) ^ (k : ℕ) * S.û)) := by
    intro k
    have h := cyc (Dh k)
    rw [serD_Dh_jt, ← phaseVec_mul] at h
    rw [← h]
    funext i
    rw [serDer_apply]
    exact phase_serD (Dh k) S.û i
  refine phaseVec_injective f0 ?_
  rw [phaseVec_X_mul, val j', val j, hj, pow_add, mul_comm ((X : PowerSeries LambdaField) ^ _),
    mul_assoc, phaseVec_X_mul]
  funext i
  simp only [Pi.neg_apply, mulVec, dotProduct, mul_neg, mul_sum]
  exact congrArg Neg.neg (sum_congr rfl fun k _ => by ring)

/-- On a composite of the mark on a long row, the derivative of the log coefficient repeats under
a shift of output and input by the pitch. -/
theorem qS_shift (hP : PitchStatement) {χ : Chart} {A : Diagram} (hχ : χ.IsProperLegal)
    (hA : χ.IsChartOf A) {f : ℕ} (hf : χ.period = f) {R : Diagram} {n : ℕ} (hR : RowWords R n)
    (n2 : 2 ≤ n) (hQ : IsConnectedSkew (χ.ω.compose R)) (i : ℕ) (i0 : 0 < i)
    (hi : i + f < n * f) (j j' : ℕ+) (hj : (j' : ℕ) = j + f) :
    coeff (i + f) (qS hQ j') = coeff i (qS hQ j) := by
  obtain ⟨-, -, f2, -⟩ := chart_numbers hχ hA hf
  have f0 : 0 < f := by omega
  obtain ⟨R2, hR2⟩ := exists_rowWords (n := 2) (by omega)
  obtain ⟨S, -, cyc, row, -⟩ := exists_strip_signal hP hχ hA hf hR2.1 hR2.2.1 hR2.2.2
  obtain ⟨c, c0, agree⟩ := row R n hR.1 hR.2.1 n2 hR.2.2 hQ
  have û0 : constantCoeff S.û ≠ 0 := S.û_const_ne f0
  have hC : constantCoeff (C c * S.û) ≠ 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C]; exact mul_ne_zero c0 û0
  have key : ∀ (k : ℕ), 0 < k → k < n * f → ∀ a : ℕ+,
      coeff k (qS hQ a) = coeff k (S.û⁻¹ * serD (Dh a) S.û) := by
    intro k k0 kn a
    have e1 : qS hQ a = (uS hQ)⁻¹ * serD (Dh a) (uS hQ) := by
      rw [qS, mul_comm]
      congr 1
      ext m
      rw [dS, PowerSeries.coeff_mk, coeff_serD, Dh_eq_dh]
    have e2 := coeff_logDeriv_congr (m := k) (Dh a) (G := uS hQ) (G' := C c * S.û)
      (constantCoeff_uS hQ) hC (fun m hm => by
        rw [uS, PowerSeries.coeff_mk, agree m (by omega), PowerSeries.coeff_C_mul]) k le_rfl
    have e3 : (C c * S.û)⁻¹ * serD (Dh a) (C c * S.û)
        = C (c⁻¹ * Dh a c) + S.û⁻¹ * serD (Dh a) S.û := by
      have d : serD (Dh a) (C c * S.û) = C (Dh a c) * S.û + C c * serD (Dh a) S.û := by
        ext m
        rw [coeff_serD, PowerSeries.coeff_C_mul, derOn_mul, map_add, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_C_mul, coeff_serD]
        ring
      have inv : (C c * S.û)⁻¹ = C c⁻¹ * S.û⁻¹ := by
        rw [PowerSeries.inv_eq_iff_mul_eq_one hC, mul_mul_mul_comm, ← map_mul,
          inv_mul_cancel₀ c0, map_one, one_mul, PowerSeries.inv_mul_cancel _ û0]
      have c1 : (C c⁻¹ : PowerSeries LambdaField) * C c = 1 := by
        rw [← map_mul, inv_mul_cancel₀ c0, map_one]
      have u1 := PowerSeries.inv_mul_cancel S.û û0
      rw [d, inv, map_mul]
      linear_combination (C c⁻¹ * C (Dh a c)) * u1 + (S.û⁻¹ * serD (Dh a) S.û) * c1
    rw [e1, e2, e3, map_add, PowerSeries.coeff_C, ite_eq_right k0.ne', zero_add]
  rw [key (i + f) (by omega) hi j', key i i0 (by omega) j, serD_shift f0 cyc j j' hj,
    mul_left_comm, PowerSeries.coeff_X_pow_mul]

/-- **The period motion on the log rows** of the comparison of `A` with the turn of `B`, two
words with charts through one inner: off the pitch and below `J f`, shifting output and input by
`f` preserves the derivative. -/
theorem motion (hP : PitchStatement) {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) {χ χ' : Chart} {f : ℕ} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (chA : χ.IsChartOf A) (chB : χ'.IsChartOf B)
    (hf : χ.period = f) (spanD : span χ'.D = span χ.D) (i : ℕ) (i0 : 0 < i) (fi : ¬ f ∣ i)
    (hi : i + f < span χ.D * f) (j j' : ℕ+) (hj : (j' : ℕ) = j + f) :
    dh j' (logRow hA (isConnectedSkew_rotate hB) (i + f))
      = dh j (logRow hA (isConnectedSkew_rotate hB) i) := by
  obtain ⟨-, -, f2, -⟩ := chart_numbers hχ chA hf
  have f0 : 0 < f := by omega
  have hg : χ.ω.IsLegal := hχ.2.2.2
  have hg' : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hg
  have hp : χ.ω.period = f := hf
  have hp' : χ.ω.rotate.period = f := by rw [MarkedInner.period_rotate]; exact hp
  set T := SkewGluing.rotate χ'.D with hTd
  have hT : IsConnectedSkew T := isConnectedSkew_rotate hχ'.1
  have sT : span T = span χ.D := by rw [hTd, span_rotate]; exact spanD
  -- the chart of the turn of `B`
  set ψ : Chart := ⟨T, χ.ω.rotate⟩ with hψd
  have hψ : ψ.IsProperLegal := by
    refine ⟨hT, ?_, ?_, hg'⟩
    · change 2 ≤ (SkewGluing.rotate χ'.D).card
      rw [SkewGluing.Chart.card_rotate]
      exact hχ'.2.1
    · change 2 ≤ χ.ω.rotate.E.card
      rw [MarkedInner.rotate_E, SkewGluing.Chart.card_rotate]
      exact hχ.2.2.1
  obtain ⟨v, hv⟩ := chB
  have eB : IsTranslate (χ.ω.rotate.compose T) (SkewGluing.rotate B) := by
    refine ⟨-v, ?_⟩
    rw [hv, Chart.parent, hω, hTd, MarkedInner.rotate_compose hχ'.1.2.1 χ.ω,
      SkewGluing.rotate_translate_eq]
  have chC : ψ.IsChartOf (SkewGluing.rotate B) := eB
  have hC := hg'.isConnectedSkew_compose hT
  have eu : uA (isConnectedSkew_rotate hB) = uA hC := by
    have sp : span (χ.ω.rotate.compose T) = span (SkewGluing.rotate B) := by
      obtain ⟨w, hw⟩ := eB
      rw [hw, SkewGluing.span_translate]
    exact (SkewExistenceAyb.uA_congr hC (isConnectedSkew_rotate hB) sp
      fun _ h => words_of_isTranslate hC eB h).symm
  have ez : zlog (isConnectedSkew_rotate hB) = zlog hC := by
    have : uS (isConnectedSkew_rotate hB) = uS hC := by unfold uS; rw [eu]
    rw [zlog_eq_zl, zlog_eq_zl, this]
  have eA : zlog hA = zlog (hg.isConnectedSkew_compose hχ.1) := by
    obtain ⟨w, hw⟩ := chA
    have h0 := hg.isConnectedSkew_compose hχ.1
    have t : IsTranslate (χ.ω.compose χ.D) A := ⟨w, hw⟩
    have sp : span (χ.ω.compose χ.D) = span A := by rw [hw, SkewGluing.span_translate, Chart.parent]
    have e : uA hA = uA h0 := (SkewExistenceAyb.uA_congr h0 hA sp
      fun _ h => words_of_isTranslate h0 t h).symm
    have : uS hA = uS h0 := by unfold uS; rw [e]
    rw [zlog_eq_zl, zlog_eq_zl, this]
  obtain ⟨s, t, hph⟩ : ∃ s t : ℕ, χ.ω.HasPhases s t := by
    obtain ⟨s, t, h⟩ := MarkedInner.IsLegal.exists_hasPhases hg
    obtain ⟨⟨hs, -, ht, -⟩, -⟩ := MarkedInner.HasPhases.facts hg h
    exact ⟨s.toNat, t.toNat, by rwa [Int.toNat_of_nonneg hs, Int.toNat_of_nonneg ht]⟩
  obtain ⟨s', t', hph'⟩ : ∃ s t : ℕ, χ.ω.rotate.HasPhases s t := by
    obtain ⟨s, t, h⟩ := MarkedInner.IsLegal.exists_hasPhases hg'
    obtain ⟨⟨hs, -, ht, -⟩, -⟩ := MarkedInner.HasPhases.facts hg' h
    exact ⟨s.toNat, t.toNat, by rwa [Int.toNat_of_nonneg hs, Int.toNat_of_nonneg ht]⟩
  obtain ⟨R, hR⟩ := exists_rowWords (n := span χ.D + 2) (by omega)
  have lt : span χ.D < span χ.D + 2 := by omega
  obtain ⟨l, O⟩ := exists_outerStrip hg hp f2 hph hR hχ.1 rfl lt
  obtain ⟨l', O'⟩ := exists_outerStrip hg' hp' f2 hph' hR hT sT lt
  have XR := hg.isConnectedSkew_compose hR.1
  have XR' := hg'.isConnectedSkew_compose hR.1
  have sXR : span (χ.ω.compose R) = (span χ.D + 2) * f + χ.ω.width := by
    rw [span_compose_nat hg hp hR.1, hR.2.1]
  have sXR' : span (χ.ω.rotate.compose R) = (span χ.D + 2) * f + χ.ω.width := by
    rw [span_compose_nat hg' hp' hR.1, hR.2.1, MarkedInner.width_rotate]
  have big : span χ.D * f < (span χ.D + 2) * f := Nat.mul_lt_mul_of_pos_right (by omega) f0
  have row : ∀ k, 0 < k → ¬ f ∣ k → k < span χ.D * f →
      logRow hA (isConnectedSkew_rotate hB) k = logRow XR XR' k := by
    intro k k0 fk kn
    unfold logRow
    rw [ez, eA, coeff_zlog_split hg' hp' f0 O' hT sT kn, coeff_zlog_split hg hp f0 O hχ.1 rfl kn,
      ite_eq_right fk, ite_eq_right fk, add_zero, add_zero,
      coeff_zlog_diagU XR (by omega), coeff_zlog_diagU XR' (by omega)]
  have fi' : ¬ f ∣ i + f := fun h => fi ((Nat.dvd_add_left (dvd_refl f)).1 h)
  rw [row (i + f) (by omega) fi' hi, row i i0 fi (by omega), dh_logRow _ _ _ (by omega),
    dh_logRow _ _ _ i0]
  have chR' : ψ.ω = χ.ω.rotate := rfl
  rw [qS_shift hP hχ chA hf hR (by omega) XR i i0 (by omega) j j' hj,
    qS_shift hP hψ chC (by rw [Chart.period, chR', ← hp']) hR (by omega) XR' i i0
      (by omega) j j' hj]

/-! ## `lem:cap-period` -/

/-- The data of `lem:cap-period` on the words. -/
structure CapData {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (N d e : ℕ) (r₀ : ℤ) (b : ZMod d → HField) : Prop where
  /-- `thm:first-mark` at all smaller spans. -/
  smaller : FirstMarkBelow N
  /-- The inputs of the two words agree through `d - 1`. -/
  agree : ∀ i < d, uA hA i = uA hB i
  /-- The span holds two periods. -/
  long : 2 * d ≤ span A
  /-- The repeated cycle is not zero. -/
  nonzero : b ≠ 0
  /-- The center: `r₀ = c₀ - e` modulo `d`, where `c₀` is the residue of the span. -/
  center : (d : ℤ) ∣ (span A : ℤ) - e - r₀
  /-- On the proper positions the derivative of the log row `i` at input `i + e` is the cycle. -/
  lead : ∀ i, 0 < i → i + e < span A →
    dh (i + e).toPNat' (logRow hA (isConnectedSkew_rotate hB) i) = b (i : ZMod d)

/-- The inputs of `cap_period`: motion and `eq:coarse-leading` are proved from the strip
identity. -/
theorem CapData.inputs {A B : Diagram} {hA : IsConnectedSkew A} {hB : IsConnectedSkew B}
    {N d e : ℕ} {r₀ : ℤ} {b : ZMod d → HField} (D : CapData hA hB N d e r₀ b)
    (co : cellSchur A = cellSchur B) (cyc : CapCycle d e r₀ b) : CapInputs hA hB N d e r₀ b := by
  have d0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) cyc.e_lt
  have : NeZero d := ⟨d0.ne'⟩
  have long := D.long
  have elt := cyc.e_lt
  have pnat : ∀ k : ℕ, 0 < k → ((k.toPNat' : ℕ+) : ℕ) = k := fun k hk => by
    rw [Nat.toPNat'_coe, ite_eq_left hk]
  refine
    { maximal := fun h => Cited.maximal h
      smaller := D.smaller
      pitch := Cited.pitch
      faithful := Cited.faithfulComposition
      agree := D.agree
      opposed := ?_
      moves := fun χ χ' f hχ hχ' hω chA chB hf i i0 fi fit => ?_
      coarse := fun χ χ' f hχ hχ' hω chA chB hf fd fne _ fr m m0 mf hm => ?_ }
  · obtain ⟨i, i0, id, hi⟩ := exists_ne_zero_pos cyc.odd D.nonzero
    by_contra hcon
    push Not at hcon
    refine hi ?_
    rw [← D.lead i i0 (by omega), logRow_eq_zero hA (isConnectedSkew_rotate hB)
      (fun j hj => hcon j (by omega)), dh_zero]
  · have Jf : span χ.D * f ≤ span A := by
      obtain ⟨sA, -⟩ := chart_numbers hχ chA hf
      omega
    have coD : cellSchur χ.D = cellSchur χ'.D :=
      cellSchur_outer_eq Cited.faithfulComposition hχ hχ' hω chA chB co
    have spanD : span χ'.D = span χ.D := (coequal_invariants hχ.1 hχ'.1 coD).1.symm
    have m := motion Cited.pitch hA hB hχ hχ' hω chA chB hf spanD i i0 fi (by omega)
      (i + e).toPNat' (i + f + e).toPNat'
      (by rw [pnat _ (by omega), pnat _ (by omega)]; omega)
    rw [D.lead (i + f) (by omega) (by omega), D.lead i i0 (by omega), Nat.cast_add] at m
    exact m
  · obtain ⟨sA, -, f2, wf⟩ := chart_numbers hχ chA hf
    have coD : cellSchur χ.D = cellSchur χ'.D :=
      cellSchur_outer_eq Cited.faithfulComposition hχ hχ' hω chA chB co
    by_contra hcon
    push Not at hcon
    refine hm ?_
    have hC : IsConnectedSkew (χ.ω.compose (SkewGluing.rotate χ'.D)) :=
      hχ.2.2.2.isConnectedSkew_compose (isConnectedSkew_rotate hχ'.1)
    have mp : 0 < m * f := Nat.mul_pos m0 (by omega)
    have small : m * f < span A := by omega
    have ag := inputs_agree_of_outers hA hχ hχ' coD chA hf hC small hcon
    have zero := logRow_eq_zero hA hC (i := m * f) fun j hj => ag j hj
    have split : logRow hA (isConnectedSkew_rotate hB) (m * f)
        = logRow hC (isConnectedSkew_rotate hB) (m * f) := by
      unfold logRow at zero ⊢
      linear_combination zero
    rw [← D.lead (m * f) mp (by omega), split]
    -- the turn of `B` is the composite through the turned inner
    set T := SkewGluing.rotate χ'.D with hTd
    have hT : IsConnectedSkew T := isConnectedSkew_rotate hχ'.1
    have hg' : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hχ.2.2.2
    have hC' := hg'.isConnectedSkew_compose hT
    obtain ⟨v, hv⟩ := chB
    have eB : IsTranslate (χ.ω.rotate.compose T) (SkewGluing.rotate B) := by
      refine ⟨-v, ?_⟩
      rw [hv, Chart.parent, hω, hTd, MarkedInner.rotate_compose hχ'.1.2.1 χ.ω,
        SkewGluing.rotate_translate_eq]
    have eu : uA (isConnectedSkew_rotate hB) = uA hC' := by
      have sp : span (χ.ω.rotate.compose T) = span (SkewGluing.rotate B) := by
        obtain ⟨w, hw⟩ := eB
        rw [hw, SkewGluing.span_translate]
      exact (SkewExistenceAyb.uA_congr hC' (isConnectedSkew_rotate hB) sp
        fun _ h => words_of_isTranslate hC' eB h).symm
    have ez : logRow hC (isConnectedSkew_rotate hB) (m * f) = logRow hC hC' (m * f) := by
      have : uS (isConnectedSkew_rotate hB) = uS hC' := by unfold uS; rw [eu]
      unfold logRow
      rw [zlog_eq_zl (isConnectedSkew_rotate hB), zlog_eq_zl hC', this]
    rw [ez]
    -- the input is `m f + width + E f`
    have fe : (f : ℤ) ∣ (span A : ℤ) - e := by
      have h1 : (f : ℤ) ∣ (span A : ℤ) - e - r₀ :=
        dvd_trans (by exact_mod_cast fd) D.center
      simpa using dvd_add h1 fr
    have fw : (f : ℤ) ∣ (e : ℤ) - χ.ω.width := by
      have h1 : (f : ℤ) ∣ (span χ.D : ℤ) * f := dvd_mul_left _ _
      have := dvd_sub h1 fe
      have eq : (span χ.D : ℤ) * f - ((span A : ℤ) - e) = (e : ℤ) - χ.ω.width := by
        have : (span A : ℤ) = (span χ.D : ℤ) * f + χ.ω.width := by exact_mod_cast sA
        rw [this]; ring
      rwa [eq] at this
    have emod : e % f = χ.ω.width := by
      have h := Int.emod_emod_of_dvd (e : ℤ) (dvd_refl (f : ℤ))
      have : (χ.ω.width : ℤ) % f = (e : ℤ) % f := Int.modEq_iff_dvd.2 fw
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast wf)] at this
      exact_mod_cast this.symm
    have mJ : m < span T := by
      rw [hTd, span_rotate, ← (coequal_invariants hχ.1 hχ'.1 coD).1]
      by_contra h
      have h1 : span χ.D * f ≤ m * f := Nat.mul_le_mul_right f (by omega)
      have h2 : span A < (span χ.D + 1) * f := by rw [Nat.add_mul, one_mul]; omega
      have h3 : (span χ.D + 1) * f ≤ 2 * (span χ.D * f) := by
        have := chart_numbers hχ chA hf
        have : f ≤ span χ.D * f := Nat.le_mul_of_pos_left f (by omega)
        rw [Nat.add_mul, one_mul]; omega
      omega
    refine neutral hχ.2.2.2 hf f2 hT m0 mJ hC hC' _ ?_
    have := Nat.mod_le e f
    rw [pnat _ (by omega)]
    omega

/-- **`lem:cap-period` on the words**: the only inputs are `thm:first-mark` below `N` and the data
of the lemma. -/
theorem cap_period_strip {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) {N d e : ℕ} {r₀ : ℤ} {b : ZMod d → HField}
    (hN : span A < N) (cyc : CapCycle d e r₀ b) (D : CapData hA hB N d e r₀ b) :
    IsTranslate A B ∨ ∃ f : ℕ, d ∣ f ∧ 2 ≤ f ∧ f ≤ span A / 2 ∧ CommonTemplate f A B ∧
      LagLt hA (isConnectedSkew_rotate hB) f :=
  cap_period hA hB co hN cyc (D.inputs co cyc)

/-- The hypotheses of `neutral` hold for a concrete mark, a row outer of span `2` and the first
output. -/
example : ∃ (T : Diagram) (hC : IsConnectedSkew (markP3W1.compose T))
    (hC' : IsConnectedSkew (markP3W1.rotate.compose T)) (ℓ : ℕ+),
    (ℓ : ℕ) = 3 + markP3W1.width ∧ dh ℓ (logRow hC hC' 3) = 0 := by
  obtain ⟨T, hT⟩ := exists_rowWords (n := 2) (by omega)
  have hC := markP3W1_legal.isConnectedSkew_compose hT.1
  have hC' := (MarkedInner.isLegal_rotate markP3W1_legal).isConnectedSkew_compose hT.1
  refine ⟨T, hC, hC', (3 + markP3W1.width).toPNat', ?_, ?_⟩
  · rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
  · have := neutral (m := 1) (p := 3) markP3W1_legal markP3W1_period (by omega) hT.1
      Nat.one_pos (by rw [hT.2.1]; omega) hC hC' (3 + markP3W1.width).toPNat'
      (by rw [Nat.toPNat'_coe, ite_eq_left (by omega)])
    simpa using this

end SkewExistenceAyb.Clocks.StripRows
