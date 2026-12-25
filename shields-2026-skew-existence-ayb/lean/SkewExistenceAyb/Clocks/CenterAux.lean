/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.StripRows
import SkewExistenceAyb.CellsSec.Composite
import SkewExistenceAyb.Boundary.Chi

/-!
# The rows of the auxiliary word of `lem:center-reading`

The auxiliary of `eq:auxiliary-outer` is `A₀ ∘ L` against `A₀^* ∘ L`; its opposed comparison is
`A₀ ∘ L` against `A₀ ∘ L^*`, both outers `A₀` on the transported inner readings.

* Off the pitch `f` of the marked inner the log rows of a comparison `T ∘ L` against `T' ∘ L^*` do
  not depend on the outers, and with equal outers they do not depend on them at multiples of `f`
  either (`eq:static-log`, `eq:port-heat`).
* Their derivatives repeat under a shift of output and input by `f` (the period-motion identity).
* The raw upper bound `i + η` therefore passes to every row of the auxiliary: off the pitch from
  the original rows; at multiples of `f` from the neutral row, or, when `η < ω.width`, from the
  original row `f`, whose coarse part is constant by the triangularity of the coarse letters; on
  the last head from `prop:polarization`.

The bound of period `b` on the auxiliary composite, which `center_reading` assumes, is **not**
proved here.
-/

namespace SkewExistenceAyb.Clocks.CenterAux

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Ribbon SkewExistenceAyb.Clocks.StripRows
  SkewExistenceAyb.CellsSec
open PowerSeries (coeff)

variable {ω : MarkedInner} {f : ℕ}

/-- **`eq:static-log` off the grid**: the log row of `ω ∘ T` against `ω^* ∘ T'` at an output off
the pitch and below both spans does not depend on the outers. -/
theorem logRow_outer_indep (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f)
    {T T' S S' : Diagram} (hT : IsConnectedSkew T) (hT' : IsConnectedSkew T')
    (hS : IsConnectedSkew S) (hS' : IsConnectedSkew S') {i : ℕ} (_i0 : 0 < i) (fi : ¬ f ∣ i)
    (iT : i < span T * f) (iT' : i < span T' * f) (iS : i < span S * f)
    (iS' : i < span S' * f) :
    logRow (hω.isConnectedSkew_compose hT)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT') i
      = logRow (hω.isConnectedSkew_compose hS)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') i := by
  have f0 : 0 < f := by omega
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = f := by rw [MarkedInner.period_rotate]; exact hp
  have nat : ∀ {ω : MarkedInner}, ω.IsLegal → ∃ s t : ℕ, ω.HasPhases s t := by
    intro ω hω
    obtain ⟨s, t, h⟩ := MarkedInner.IsLegal.exists_hasPhases hω
    obtain ⟨⟨hs, -, ht, -⟩, -⟩ := MarkedInner.HasPhases.facts hω h
    exact ⟨s.toNat, t.toNat, by rwa [Int.toNat_of_nonneg hs, Int.toNat_of_nonneg ht]⟩
  obtain ⟨s, t, hph⟩ := nat hω
  obtain ⟨s', t', hph'⟩ := nat hω'
  set N := span T + span T' + span S + span S' + 1 with hN
  obtain ⟨R, hR⟩ := exists_rowWords (n := N) (by omega)
  have part : ∀ {ω : MarkedInner} {s t : ℕ}, ω.IsLegal → ω.period = f → ω.HasPhases s t →
      ∀ {A : Diagram} (hA : IsConnectedSkew A), span A < N → i < span A * f →
      ∀ (hQ : IsConnectedSkew (ω.compose A)),
        coeff i (zlog hQ)
          = coeff i (StripRows.zl (SkewRestorationClock.Strip.diagU (ω.compose R))) := by
    intro ω s t hω hp hph A hA AN iA hQ
    obtain ⟨l, O⟩ := exists_outerStrip hω hp hf hph hR hA rfl AN
    rw [coeff_zlog_split hω hp f0 O hA rfl iA, ite_eq_right fi, add_zero]
  unfold logRow
  rw [part hω' hp' hph' hT' (by omega) iT', part hω hp hph hT (by omega) iT,
    part hω' hp' hph' hS' (by omega) iS', part hω hp hph hS (by omega) iS]

/-- **The period motion of the auxiliary**, for a comparison of two composites through `ω` with
any outers. -/
theorem motion_outer (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) (hE : 2 ≤ ω.E.card)
    {T T' : Diagram} (hT : IsConnectedSkew T) (hT' : IsConnectedSkew T') {i : ℕ} (i0 : 0 < i)
    (fi : ¬ f ∣ i) (iT : i + f < span T * f) (iT' : i + f < span T' * f) (j j' : ℕ+)
    (hj : (j' : ℕ) = j + f) :
    dh j' (logRow (hω.isConnectedSkew_compose hT)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT') (i + f))
      = dh j (logRow (hω.isConnectedSkew_compose hT)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT') i) := by
  have f0 : 0 < f := by omega
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = f := by rw [MarkedInner.period_rotate]; exact hp
  set N := span T + span T' + 2 with hN
  obtain ⟨R, hR⟩ := exists_rowWords (n := N) (by omega)
  have XR := hω.isConnectedSkew_compose hR.1
  have XR' := hω'.isConnectedSkew_compose hR.1
  have big : i + f < N * f := iT.trans_le (Nat.mul_le_mul_right f (by omega))
  have fi' : ¬ f ∣ i + f := fun h => fi ((Nat.dvd_add_left (dvd_refl f)).1 h)
  rw [logRow_outer_indep hω hp hf hT hT' hR.1 hR.1 (by omega) fi' iT iT'
      (by rw [hR.2.1]; exact big) (by rw [hR.2.1]; exact big),
    logRow_outer_indep hω hp hf hT hT' hR.1 hR.1 i0 fi (by omega) (by omega)
      (by rw [hR.2.1]; omega) (by rw [hR.2.1]; omega),
    dh_logRow _ _ _ (by omega), dh_logRow _ _ _ i0]
  have card : 2 ≤ R.card :=
    mixFold_two_le_card_of_span (n := 2) (by rw [hR.2.1]; omega)
  have chart : ∀ {ω : MarkedInner}, ω.IsLegal → 2 ≤ ω.E.card →
      (⟨R, ω⟩ : Chart).IsProperLegal ∧ (⟨R, ω⟩ : Chart).IsChartOf (ω.compose R) :=
    fun hω hE => ⟨⟨hR.1, card, hE, hω⟩, 0, by
      change _ = SkewGluing.translate 0 (MarkedInner.compose R _)
      simp [SkewGluing.translate]⟩
  have hE' : 2 ≤ ω.rotate.E.card := by
    rw [MarkedInner.rotate_E, SkewGluing.Chart.card_rotate]; exact hE
  rw [qS_shift Cited.pitch (chart hω hE).1 (chart hω hE).2 hp hR (by omega) XR i i0 big j j' hj,
    qS_shift Cited.pitch (chart hω' hE').1 (chart hω' hE').2 hp' hR (by omega) XR' i i0 big j j'
      hj]

/-- **Every derivative of a row of the auxiliary is one of the original comparison.**  The outers
`T`, `T'` are those of the auxiliary, `S`, `S'` those of the original words; `i` is an output off
the pitch below the original spans, shifted by `k` pitches below the auxiliary spans. -/
theorem auxiliary_row (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) (hE : 2 ≤ ω.E.card)
    {T T' S S' : Diagram} (hT : IsConnectedSkew T) (hT' : IsConnectedSkew T')
    (hS : IsConnectedSkew S) (hS' : IsConnectedSkew S') {i : ℕ} (i0 : 0 < i) (fi : ¬ f ∣ i)
    (iS : i < span S * f) (iS' : i < span S' * f) (k : ℕ) (iT : i + k * f < span T * f)
    (iT' : i + k * f < span T' * f) (r r' : ℕ+) (hr : (r' : ℕ) = r + k * f) :
    dh r' (logRow (hω.isConnectedSkew_compose hT)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT') (i + k * f))
      = dh r (logRow (hω.isConnectedSkew_compose hS)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') i) := by
  induction k generalizing r' with
  | zero =>
    have e : r' = r := PNat.coe_injective (by simpa using hr)
    simp only [zero_mul, add_zero] at iT iT' ⊢
    rw [e, logRow_outer_indep hω hp hf hT hT' hS hS' i0 fi iT iT' iS iS']
  | succ k ih =>
    have e1 : i + (k + 1) * f = i + k * f + f := by ring
    have fk : ¬ f ∣ i + k * f := fun h => fi ((Nat.dvd_add_left (dvd_mul_left f k)).1 h)
    set q : ℕ+ := ⟨r + k * f, Nat.add_pos_left r.pos _⟩ with hq
    have hr' : (r' : ℕ) = q + f := by
      rw [hr, hq]
      change (r : ℕ) + (k + 1) * f = r + k * f + f
      ring
    rw [e1] at iT iT' ⊢
    rw [motion_outer hω hp hf hE hT hT' (by omega) fk iT iT' q r' hr']
    exact ih (by omega) (by omega) q rfl

/-- **The raw upper bound on the auxiliary** (`lem:center-reading`, the global reach off the
pitch): if in the original comparison no row `0 < i < f` has a derivative above the input
`i + η`, then no row of the auxiliary off the pitch and below its spans has one. -/
theorem auxiliary_reach (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) (hE : 2 ≤ ω.E.card)
    {T T' S S' : Diagram} (hT : IsConnectedSkew T) (hT' : IsConnectedSkew T')
    (hS : IsConnectedSkew S) (hS' : IsConnectedSkew S') (sS : 1 ≤ span S) (sS' : 1 ≤ span S')
    {η : ℕ}
    (reach : ∀ i, 0 < i → i < f → ∀ j : ℕ+, i + η < (j : ℕ) →
      dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') i) = 0)
    (i : ℕ) (fi : ¬ f ∣ i) (iT : i < span T * f) (iT' : i < span T' * f) (j : ℕ+)
    (hj : i + η < (j : ℕ)) :
    dh j (logRow (hω.isConnectedSkew_compose hT)
      ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT') i) = 0 := by
  have f0 : 0 < f := by omega
  have m0 : 0 < i % f := Nat.pos_of_ne_zero fun c => fi (Nat.dvd_of_mod_eq_zero c)
  have mf : i % f < f := Nat.mod_lt _ f0
  have e : i = i % f + i / f * f := (Nat.mod_add_div' i f).symm
  have fm : ¬ f ∣ i % f := fun h => by
    have := Nat.le_of_dvd m0 h
    omega
  set r : ℕ+ := ⟨(j : ℕ) - i / f * f, by omega⟩ with hr
  have hr' : (j : ℕ) = r + i / f * f := by
    change (j : ℕ) = (j : ℕ) - i / f * f + i / f * f
    omega
  have h := auxiliary_row hω hp hf hE hT hT' hS hS' m0 fm
    (mf.trans_le (Nat.le_mul_of_pos_left f sS)) (mf.trans_le (Nat.le_mul_of_pos_left f sS'))
    (i / f) (by rwa [← e]) (by rwa [← e]) r j hr'
  rw [← e] at h
  rw [h]
  refine reach _ m0 mf r ?_
  change i % f + η < (j : ℕ) - i / f * f
  omega

/-! ## Equal outers: every output -/

theorem exists_phases {ω : MarkedInner} (hω : ω.IsLegal) : ∃ s t : ℕ, ω.HasPhases s t := by
  obtain ⟨s, t, h⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs, -, ht, -⟩, -⟩ := MarkedInner.HasPhases.facts hω h
  exact ⟨s.toNat, t.toNat, by rwa [Int.toNat_of_nonneg hs, Int.toNat_of_nonneg ht]⟩

/-- **With equal outers the log rows do not depend on the outer at any output** below its span:
the coarse parts of the two composites cancel (`eq:port-heat`). -/
theorem logRow_diag_indep (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f)
    {T S : Diagram} (hT : IsConnectedSkew T) (hS : IsConnectedSkew S) {i : ℕ}
    (iT : i < span T * f) (iS : i < span S * f) :
    logRow (hω.isConnectedSkew_compose hT)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT) i
      = logRow (hω.isConnectedSkew_compose hS)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS) i := by
  have f0 : 0 < f := by omega
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = f := by rw [MarkedInner.period_rotate]; exact hp
  obtain ⟨s, t, hph⟩ := exists_phases hω
  obtain ⟨s', t', hph'⟩ := exists_phases hω'
  set N := span T + span S + 3 with hN
  obtain ⟨R, hR⟩ := exists_rowWords (n := N) (by omega)
  have part : ∀ {A : Diagram} (hA : IsConnectedSkew A), span A < N → i < span A * f →
      ∀ (hQ : IsConnectedSkew (ω.compose A)) (hQ' : IsConnectedSkew (ω.rotate.compose A)),
        logRow hQ hQ' i
          = (coeff i (StripRows.zl (diagU (ω.rotate.compose R)))
              - coeff i (StripRows.zl (diagU (ω.compose R)))) / i := by
    intro A hA AN iA hQ hQ'
    obtain ⟨l, O⟩ := exists_outerStrip hω hp hf hph hR hA rfl AN
    obtain ⟨l', O'⟩ := exists_outerStrip hω' hp' hf hph' hR hA rfl AN
    have ll : l = l' := outerStrip_turn_eq hω hp hf hph hph' hR (by omega) hA AN O O'
    unfold logRow
    rw [coeff_zlog_split hω hp f0 O hA rfl iA, coeff_zlog_split hω' hp' f0 O' hA rfl iA, ll]
    ring
  rw [part hT (by omega) iT, part hS (by omega) iS]

/-- The period motion on row composites, at every positive output. -/
theorem motion_row (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) (hE : 2 ≤ ω.E.card)
    {R : Diagram} {N : ℕ} (hR : RowWords R N) (N2 : 2 ≤ N) {i : ℕ} (i0 : 0 < i)
    (big : i + f < N * f) (j j' : ℕ+) (hj : (j' : ℕ) = j + f) :
    dh j' (logRow (hω.isConnectedSkew_compose hR.1)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hR.1) (i + f))
      = dh j (logRow (hω.isConnectedSkew_compose hR.1)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hR.1) i) := by
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = f := by rw [MarkedInner.period_rotate]; exact hp
  rw [dh_logRow _ _ _ (by omega), dh_logRow _ _ _ i0]
  have card : 2 ≤ R.card :=
    mixFold_two_le_card_of_span (n := 2) (by rw [hR.2.1]; omega)
  have chart : ∀ {ω : MarkedInner}, ω.IsLegal → 2 ≤ ω.E.card →
      (⟨R, ω⟩ : Chart).IsProperLegal ∧ (⟨R, ω⟩ : Chart).IsChartOf (ω.compose R) :=
    fun hω hE => ⟨⟨hR.1, card, hE, hω⟩, 0, by
      change _ = SkewGluing.translate 0 (MarkedInner.compose R _)
      simp [SkewGluing.translate]⟩
  have hE' : 2 ≤ ω.rotate.E.card := by
    rw [MarkedInner.rotate_E, SkewGluing.Chart.card_rotate]; exact hE
  rw [qS_shift Cited.pitch (chart hω hE).1 (chart hω hE).2 hp hR N2
      (hω.isConnectedSkew_compose hR.1) i i0 big j j' hj,
    qS_shift Cited.pitch (chart hω' hE').1 (chart hω' hE').2 hp' hR N2
      (hω'.isConnectedSkew_compose hR.1) i i0 big j j' hj]

/-- **Every derivative of a row of a comparison with equal outers** repeats under a shift of
output and input by `f`, at every output. -/
theorem diag_row (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) (hE : 2 ≤ ω.E.card)
    {T : Diagram} (hT : IsConnectedSkew T) {i : ℕ} (i0 : 0 < i) (k : ℕ)
    (iT : i + k * f < span T * f) (r r' : ℕ+) (hr : (r' : ℕ) = r + k * f) :
    dh r' (logRow (hω.isConnectedSkew_compose hT)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT) (i + k * f))
      = dh r (logRow (hω.isConnectedSkew_compose hT)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT) i) := by
  induction k generalizing r' with
  | zero =>
    have e : r' = r := PNat.coe_injective (by simpa using hr)
    simp only [zero_mul, add_zero, e]
  | succ k ih =>
    have f0 : 0 < f := by omega
    set N := span T + 2 with hN
    obtain ⟨R, hR⟩ := exists_rowWords (n := N) (by omega)
    have e1 : i + (k + 1) * f = i + k * f + f := by ring
    set q : ℕ+ := ⟨r + k * f, Nat.add_pos_left r.pos _⟩ with hq
    have hr' : (r' : ℕ) = q + f := by
      rw [hr, hq]
      change (r : ℕ) + (k + 1) * f = r + k * f + f
      ring
    rw [e1] at iT ⊢
    have big : i + k * f + f < N * f := iT.trans_le (Nat.mul_le_mul_right f (by omega))
    have m := motion_row hω hp hf hE hR (by omega) (i := i + k * f) (by omega) big q r' hr'
    rw [logRow_diag_indep hω hp hf hR.1 hT (by rw [hR.2.1]; exact big) iT,
      logRow_diag_indep hω hp hf hR.1 hT (by rw [hR.2.1]; omega) (by omega)] at m
    rw [m]
    exact ih (by omega) q rfl

/-! ## The coarse letters and the row `f` -/

/-- `h_n` does not occur in a skew Schur function of span below `n`, and occurs in the monic of
span `n` with coefficient one. -/
theorem dh_chi {A : Diagram} (hA : IsConnectedSkew A) (a : ℕ+) :
    (span A < a → dh a (chi hA) = 0) ∧ ((a : ℕ) = span A → dh a (chi hA) = 1) := by
  obtain ⟨num, hnum, den, hden, den0, e⟩ := chi_eq_add hA
  have zero : ∀ {p : Lambda}, p ∈ MvPolynomial.supported ℚ (lettersBelow (span A)) →
      span A ≤ a → MvPolynomial.pderiv a p = 0 := fun hp le => by
    refine MvPolynomial.pderiv_eq_zero_of_notMem_vars fun h => ?_
    have := MvPolynomial.mem_supported.1 hp h
    change (a : ℕ) < span A at this
    omega
  have frac : span A ≤ a → dh a (algebraMap Lambda HField num / algebraMap Lambda HField den)
      = 0 := fun le => by
    rw [dh_div a num den0, zero hnum le, zero hden le]
    simp
  have split : dh a (chi hA)
      = dh a (algebraMap Lambda HField (MvPolynomial.X (lastLetter hA)))
        + dh a (algebraMap Lambda HField num / algebraMap Lambda HField den) := by
    rw [e, ← Dh_eq_dh, map_add, Dh_eq_dh, Dh_eq_dh]
  have last : ((lastLetter hA : ℕ+) : ℕ) = span A := rfl
  constructor
  · intro lt
    rw [split, frac lt.le, add_zero, dh_algebraMap, MvPolynomial.pderiv_X_of_ne, map_zero]
    intro c
    rw [c] at last
    omega
  · intro eq
    have : lastLetter hA = a := PNat.coe_injective (last.trans eq.symm)
    rw [split, frac eq.ge, add_zero, dh_algebraMap, this, MvPolynomial.pderiv_X_self, map_one]

/-- **The coarse letters are triangular** in the letters `h_(jf+w)`: `c_k` involves none above
`kf + w`, and `h_(kf+w)` with nonzero coefficient. -/
theorem coarse_triangular (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) {s t N : ℕ}
    (hph : ω.HasPhases s t) {R : Diagram} (hR : RowWords R N) {k : ℕ} (k0 : 0 < k)
    (kN : k < N) (j : ℕ+) (j0 : ℕ) (j1 : 0 < j0) (hj : (j : ℕ) = j0 * f + ω.width) :
    (k < j0 → dh j (coeff k (coarse ω f R s)) = 0) ∧
      (j0 = k → dh j (coeff k (coarse ω f R s)) ≠ 0) := by
  obtain ⟨A, hA⟩ := exists_rowWords (n := k) k0
  obtain ⟨_, _, c, -, -, -, -, ⟨α, α0, αlow, hχ⟩, -, -, -, -⟩ :=
    lem_strip hω hp hf hA.1 hR.1 hA.2.1 hR.2.1 kN hR.y
  obtain ⟨l, O⟩ := exists_outerStrip hω hp hf hph hR hA.1 hA.2.1 kN
  -- the monic of the row composite is a low multiple of `c_k`
  have key : ∃ β : HField, β ≠ 0 ∧ Dh j β = 0 ∧
      chi (hω.isConnectedSkew_compose hA.1) = β * coeff k (coarse ω f R s) := by
    obtain ⟨_, _, c', hl0, -, hs, -, ⟨β, β0, βlow, hβ⟩, -, -, ⟨Lc, hLc, hl⟩,
      ⟨s', t', hph', -, hc⟩⟩ := lem_strip hω hp hf hA.1 hR.1 hA.2.1 hR.2.1 kN hR.y
    have es : s' = s := by exact_mod_cast (SkewExistenceAyb.Grids.hasPhases_unique hph' hph).1
    have ec : c' = coarse ω f R s := by
      ext n
      rw [hc n, coarse, PowerSeries.coeff_mk, es]
    have row : ∀ (l : PowerSeries HField), coeff 0 l = 1 →
        (∀ i, 1 ≤ i → i ≤ k → coeff i l = 0) →
        coeff k (coarse ω f R s * l) = coeff k (coarse ω f R s) := by
      intro l h0 hz
      rw [PowerSeries.coeff_mul, sum_eq_single (k, 0)]
      · rw [h0, mul_one]
      · intro x hx ne
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        have : x.2 ≠ 0 := fun c => ne (Prod.ext (by simp only; omega) c)
        rw [hz x.2 (by omega) (by omega), mul_zero]
      · exact fun h => absurd (by rw [HasAntidiagonal.mem_antidiagonal]; rfl) h
    have fl := unitU_flags (cellProfile A).2 hLc
    have sP : Prof.span (cellProfile A).2 = k := by
      rw [SkewRestorationClock.Domino.span_cellProfile hA.1, hA.2.1]
    refine ⟨β, β0, βlow (Dh j) (fun i hi => Dh_low j ?_), ?_⟩
    · have : f ≤ j0 * f := Nat.le_mul_of_pos_left f j1
      have := SkewRestorationClock.Strip.width_lt_of_legal hω hp
      omega
    have top : span (ω.compose A) = k * f + ω.width := by
      rw [span_compose_nat hω hp hA.1, hA.2.1]
    rw [← coeff_top_eq_chi, top, hβ, ec, row]
    · exact hl0
    · intro i h1 h2
      rw [hl]
      refine fl.2.1 i h1 (by omega) ?_
      rw [← SkewRestorationClock.Domino.wordY_cellProfile hA.1]
      exact hA.y i h1 h2
  obtain ⟨β, β0, Dβ, e⟩ := key
  have d : dh j (chi (hω.isConnectedSkew_compose hA.1))
      = β * dh j (coeff k (coarse ω f R s)) := by
    rw [e, ← Dh_eq_dh, derOn_mul, Dβ, mul_zero, add_zero, Dh_eq_dh]
  have top : span (ω.compose A) = k * f + ω.width := by
    rw [span_compose_nat hω hp hA.1, hA.2.1]
  have χ := dh_chi (hω.isConnectedSkew_compose hA.1) j
  constructor
  · intro lt
    have : span (ω.compose A) < (j : ℕ) := by
      rw [top, hj]
      have := Nat.mul_lt_mul_of_pos_right lt (show 0 < f by omega)
      omega
    rw [χ.1 this] at d
    exact (mul_eq_zero.1 d.symm).resolve_left β0
  · intro eq h
    have : (j : ℕ) = span (ω.compose A) := by rw [top, hj, eq]
    rw [χ.2 this, h, mul_zero] at d
    exact one_ne_zero d

/-- **The derivative of the coarse row of order one is linear in the derivatives of the coarse
letters**, with coefficients independent of the derivation. -/
theorem coarse_row_one {n : ℕ} (n0 : 0 < n) (c : PowerSeries HField)
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField} {C I : Finset (Fin (n + 1))}
    (hL : IsPaddedInverse (mulMat n c) L C I) (K : ℕ) (hK : n ≤ K) :
    ∃ a : ℕ → HField, ∀ D : DerOn LambdaField,
      D (coeff 1 (unitU n L c)) = ∑ k ∈ range (K + 1), a k * D (coeff k c) := by
  set M := mulMat n c with hM
  set cv := coeffVec n c with hcv
  set v := L *ᵥ cv with hv
  set u : Fin (n + 1) → HField := fun j => (if j = 0 then 1 else 0) - v j with hu
  set one : Fin (n + 1) := ⟨1, by omega⟩ with hone
  have col : ∀ i, cv i = M i 0 := fun i => by simp [hcv, hM, mulMat]
  have u1 : coeff 1 (unitU n L c) = -v one := by
    rw [unitU, map_sub, PowerSeries.coeff_one, ofVec, PowerSeries.coeff_mk,
      dite_eq_left (show 1 < n + 1 by omega), ite_eq_right one_ne_zero, zero_sub]
  refine ⟨fun k => -∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if (j : ℕ) ≤ i ∧ (i : ℕ) - j = k then L one i * u j else 0,
    fun D => ?_⟩
  have dv : D (v one) = ∑ i, ∑ j, L one i * (D (M i j) * u j) := by
    have dL : ∀ i j, D (L i j) = -∑ x, ∑ y, L i x * D (M x y) * L y j := by
      intro i j
      have h := congrFun (congrFun (hL.matD_eq D) i) j
      simp only [matD, Matrix.map_apply, Matrix.neg_apply, mul_apply] at h
      rw [h]
      simp only [sum_mul]
      rw [sum_comm]
    have e1 : D (v one) = ∑ j, (D (L one j) * cv j + L one j * D (cv j)) := by
      rw [hv, mulVec, dotProduct, map_sum]
      exact sum_congr rfl fun j _ => by rw [derOn_mul]; ring
    have e2 : ∑ j, D (L one j) * cv j = -∑ x, ∑ y, L one x * (D (M x y) * v y) := by
      simp only [dL, neg_mul, sum_neg_distrib, sum_mul]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [hv, mulVec, dotProduct, mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have e3 : ∑ j, L one j * D (cv j)
        = ∑ x, ∑ y, L one x * (D (M x y) * if y = 0 then 1 else 0) := by
      refine sum_congr rfl fun x _ => ?_
      rw [col, sum_eq_single 0]
      · simp
      · intro y _ ne
        rw [ite_eq_right ne, mul_zero, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    rw [e1, sum_add_distrib, e2, e3, neg_add_eq_sub, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by simp only [hu]; ring
  have dM : ∀ i j : Fin (n + 1),
      D (M i j) = if (j : ℕ) ≤ i then D (coeff ((i : ℕ) - j) c) else 0 := by
    intro i j
    rw [hM, mulMat_apply]
    split_ifs
    · rfl
    · exact map_zero D
  rw [u1, map_neg, dv]
  simp only [neg_mul, sum_neg_distrib, sum_mul]
  refine congrArg Neg.neg (Eq.symm ?_)
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [dM]
  split_ifs with h
  · rw [sum_eq_single ((i : ℕ) - j)]
    · rw [ite_eq_left ⟨h, rfl⟩]; ring
    · intro k _ ne
      rw [ite_eq_right (fun x => ne x.2.symm), zero_mul]
    · intro hn
      have := i.isLt
      exact absurd (mem_range.2 (by omega)) hn
  · rw [zero_mul, mul_zero]
    exact sum_eq_zero fun k _ => by rw [ite_eq_right (fun x => h x.1), zero_mul]

/-! ## The raw upper bound on the whole auxiliary -/

theorem coeff_one_zl {l : PowerSeries HField} (l0 : coeff 0 l = 1) :
    coeff 1 (StripRows.zl l) = coeff 1 l := by
  have c0 : PowerSeries.constantCoeff l = 1 := by
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at l0
  have h := congrArg (coeff 1) (zl_mul_self (u := l) (by rw [c0]; exact one_ne_zero))
  have z0 : coeff 0 (StripRows.zl l) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, StripRows.zl, map_mul, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, zero_mul]
  rw [coeff_X_deriv, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, sum_range_one] at h
  simpa [z0, c0] using h

/-- **When `η < ω.width` the row `f` of the auxiliary has the derivatives of the original row
`f`**: the coarse part of the latter is constant. -/
theorem pitch_row_deriv (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f)
    {T S S' : Diagram} (hT : IsConnectedSkew T) (hS : IsConnectedSkew S)
    (hS' : IsConnectedSkew S') (sT : 2 ≤ span T) (sS : 2 ≤ span S) (sS' : 2 ≤ span S') {η : ℕ}
    (wη : η < ω.width)
    (reach : ∀ j : ℕ+, f + η < (j : ℕ) →
      dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') f) = 0)
    (j : ℕ+) :
    dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') f)
      = dh j (logRow (hω.isConnectedSkew_compose hT)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT) f) := by
  have f0 : 0 < f := by omega
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = f := by rw [MarkedInner.period_rotate]; exact hp
  have neut : ∀ a : ℕ+, f + ω.width ≤ (a : ℕ) →
      dh a (logRow (hω.isConnectedSkew_compose hT) (hω'.isConnectedSkew_compose hT) f) = 0 := by
    intro a ha
    have := neutral (m := 1) hω hp hf hT one_pos (by omega) (hω.isConnectedSkew_compose hT)
      (hω'.isConnectedSkew_compose hT) a (by rwa [one_mul])
    rwa [one_mul] at this
  obtain ⟨s, t, hph⟩ := exists_phases hω
  obtain ⟨s', t', hph'⟩ := exists_phases hω'
  set K := span S + span S' with hK
  set N := K + span T + 3 with hN
  obtain ⟨R, hR⟩ := exists_rowWords (n := N) (by omega)
  set c := coarse ω f R s with hc
  obtain ⟨l, O⟩ := exists_outerStrip hω hp hf hph hR hS rfl (by omega : span S < N)
  obtain ⟨l', O'⟩ := exists_outerStrip hω' hp' hf hph' hR hS' rfl (by omega : span S' < N)
  obtain ⟨g, G⟩ := exists_outerStrip hω hp hf hph hR hT rfl (by omega : span T < N)
  obtain ⟨g', G'⟩ := exists_outerStrip hω' hp' hf hph' hR hT rfl (by omega : span T < N)
  have gg : g = g' := outerStrip_turn_eq hω hp hf hph hph' hR (by omega) hT (by omega) G G'
  have sP : Prof.span (cellProfile S).2 = span S :=
    SkewRestorationClock.Domino.span_cellProfile hS
  have sP' : Prof.span (cellProfile S').2 = span S' :=
    SkewRestorationClock.Domino.span_cellProfile hS'
  obtain ⟨Lc, hLc, hl⟩ := O.unit
  obtain ⟨Lc', hLc', hl'⟩ := O'.unit
  -- the second strip has the same coarse letters
  have heat : ∀ k ≤ span S', coeff k (coarse ω.rotate f R s') = coeff k c := fun k hk =>
    (port_heat hω hp hf hph hph' hR (by omega) (by omega)).symm
  have em : mulMat (Prof.span (cellProfile S').2) (coarse ω.rotate f R s')
      = mulMat (Prof.span (cellProfile S').2) c := by
    ext a b
    rw [mulMat_apply, mulMat_apply]
    split_ifs
    · exact heat _ (by have := a.isLt; omega)
    · rfl
  have ec : coeffVec (Prof.span (cellProfile S').2) (coarse ω.rotate f R s')
      = coeffVec (Prof.span (cellProfile S').2) c := by
    funext a
    exact heat _ (by have := a.isLt; omega)
  have hl'' : l' = unitU (Prof.span (cellProfile S').2) Lc' c := by
    rw [hl']
    unfold unitU
    rw [ec]
  rw [em] at hLc'
  obtain ⟨a, ha⟩ := coarse_row_one (n := Prof.span (cellProfile S).2) (by omega) c hLc K
    (by omega)
  obtain ⟨a', ha'⟩ := coarse_row_one (n := Prof.span (cellProfile S').2) (by omega) c hLc' K
    (by omega)
  -- the original row is the auxiliary row plus the coarse part
  have mf : ∀ {A : Diagram}, 2 ≤ span A → f < span A * f := fun h =>
    (Nat.lt_mul_iff_one_lt_left f0).2 (by omega)
  have split : logRow (hω.isConnectedSkew_compose hS) (hω'.isConnectedSkew_compose hS') f
      = logRow (hω.isConnectedSkew_compose hT) (hω'.isConnectedSkew_compose hT) f
        + (coeff 1 l' - coeff 1 l) := by
    unfold logRow
    rw [coeff_zlog_split hω' hp' f0 O' hS' rfl (mf sS'), coeff_zlog_split hω hp f0 O hS rfl (mf sS),
      coeff_zlog_split hω' hp' f0 G' hT rfl (mf sT), coeff_zlog_split hω hp f0 G hT rfl (mf sT),
      ite_eq_left (dvd_refl f), ite_eq_left (dvd_refl f), ite_eq_left (dvd_refl f),
      ite_eq_left (dvd_refl f), Nat.div_self f0, coeff_one_zl O'.l0, coeff_one_zl O.l0, gg]
    have : (f : HField) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    ring
  set b : ℕ → HField := fun k => a' k - a k with hb
  have dg : ∀ D : DerOn LambdaField,
      D (coeff 1 l' - coeff 1 l) = ∑ k ∈ range (K + 1), b k * D (coeff k c) := by
    intro D
    rw [map_sub, hl'', hl, ha, ha', ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [hb]; ring
  have split_d : ∀ a : ℕ+, dh a (coeff 1 l' - coeff 1 l)
      = dh a (logRow (hω.isConnectedSkew_compose hS) (hω'.isConnectedSkew_compose hS') f)
        - dh a (logRow (hω.isConnectedSkew_compose hT) (hω'.isConnectedSkew_compose hT) f) := by
    intro a
    rw [split, dh_add]
    ring
  have d0 : ∀ D : DerOn LambdaField, D (coeff 0 c) = 0 := by
    intro D
    rw [hc, coarse, PowerSeries.coeff_mk, zero_mul, zero_add]
    by_cases z : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) = 0
    · rw [z, div_zero, map_zero]
    · rw [div_self z, derOn_map_one]
  -- descending in the raws `k f + width`
  have vanish : ∀ n k, K - k = n → 0 < k → k ≤ K → b k = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hn k0 kK
      set q : ℕ+ := ⟨k * f + ω.width, Nat.add_pos_left (Nat.mul_pos k0 f0) _⟩ with hq
      have qv : (q : ℕ) = k * f + ω.width := rfl
      have fk : f ≤ k * f := Nat.le_mul_of_pos_left f k0
      have z : dh q (coeff 1 l' - coeff 1 l) = 0 := by
        rw [split_d, reach q (by omega), neut q (by omega), sub_zero]
      rw [← Dh_eq_dh, dg, sum_eq_single k] at z
      · have nz := (coarse_triangular hω hp hf hph hR k0 (by omega) q k k0 qv).2 rfl
        rw [← Dh_eq_dh] at nz
        exact (mul_eq_zero.1 z).resolve_right nz
      · intro i hi ne
        rw [mem_range] at hi
        rcases Nat.lt_or_gt_of_ne ne with lt | gt
        · rcases Nat.eq_zero_or_pos i with rfl | i0
          · rw [d0, mul_zero]
          have zi := (coarse_triangular hω hp hf hph hR i0 (by omega) q k k0 qv).1 lt
          rw [← Dh_eq_dh] at zi
          rw [zi, mul_zero]
        · rw [ih (K - i) (by omega) i rfl (by omega) (by omega), zero_mul]
      · exact fun h => absurd (mem_range.2 (by omega)) h
  have const : ∀ D : DerOn LambdaField, D (coeff 1 l' - coeff 1 l) = 0 := by
    intro D
    rw [dg]
    refine sum_eq_zero fun k hk => ?_
    rw [mem_range] at hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [d0, mul_zero]
    · rw [vanish _ k rfl k0 (by omega), zero_mul]
  have z := split_d j
  rw [← Dh_eq_dh j (coeff 1 l' - coeff 1 l), const] at z
  exact sub_eq_zero.1 z.symm

/-- **The row `f` of the auxiliary** (`lem:center-reading`, "at multiples of `f`").  The raw upper
bound `f + η` holds on it: from the neutral row when `ω.width ≤ η`, and otherwise from the bound
on the original row `f`, whose coarse part is then constant. -/
theorem pitch_row_reach (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f)
    {T S S' : Diagram} (hT : IsConnectedSkew T) (hS : IsConnectedSkew S)
    (hS' : IsConnectedSkew S') (sT : 2 ≤ span T) (sS : 2 ≤ span S) (sS' : 2 ≤ span S') {η : ℕ}
    (reach : η < ω.width → ∀ j : ℕ+, f + η < (j : ℕ) →
      dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') f) = 0)
    (j : ℕ+) (hj : f + η < (j : ℕ)) :
    dh j (logRow (hω.isConnectedSkew_compose hT)
      ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT) f) = 0 := by
  have f0 : 0 < f := by omega
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = f := by rw [MarkedInner.period_rotate]; exact hp
  have neut : ∀ a : ℕ+, f + ω.width ≤ (a : ℕ) →
      dh a (logRow (hω.isConnectedSkew_compose hT) (hω'.isConnectedSkew_compose hT) f) = 0 := by
    intro a ha
    have := neutral (m := 1) hω hp hf hT one_pos (by omega) (hω.isConnectedSkew_compose hT)
      (hω'.isConnectedSkew_compose hT) a (by rwa [one_mul])
    rwa [one_mul] at this
  rcases le_or_gt ω.width η with wη | wη
  · exact neut j (by omega)
  rw [← pitch_row_deriv hω hp hf hT hS hS' sT sS sS' wη (reach wη) j]
  exact reach wη j hj

/-- **The raw upper bound on the auxiliary below its last head.** -/
theorem auxiliary_reach_below (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f)
    (hE : 2 ≤ ω.E.card) {T S S' : Diagram} (hT : IsConnectedSkew T) (hS : IsConnectedSkew S)
    (hS' : IsConnectedSkew S') (sT : 2 ≤ span T) (sS : 2 ≤ span S) (sS' : 2 ≤ span S') {η : ℕ}
    (reach : ∀ i, 0 < i → i < f → ∀ j : ℕ+, i + η < (j : ℕ) →
      dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') i) = 0)
    (reachRow : η < ω.width → ∀ j : ℕ+, f + η < (j : ℕ) →
      dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') f) = 0)
    (i : ℕ) (i0 : 0 < i) (iT : i < span T * f) (j : ℕ+) (hj : i + η < (j : ℕ)) :
    dh j (logRow (hω.isConnectedSkew_compose hT)
      ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT) i) = 0 := by
  have f0 : 0 < f := by omega
  set k := (i - 1) / f with hk
  set m := (i - 1) % f + 1 with hm
  have e : i = m + k * f := by
    have := Nat.mod_add_div' (i - 1) f
    rw [hm, hk]
    omega
  have mf : m ≤ f := Nat.mod_lt _ f0
  have m0 : 0 < m := Nat.succ_pos _
  set r : ℕ+ := ⟨(j : ℕ) - k * f, by omega⟩ with hr
  have rv : (r : ℕ) = (j : ℕ) - k * f := rfl
  have h := diag_row hω hp hf hE hT m0 k (by rwa [← e]) r j (by omega)
  rw [← e] at h
  rw [h]
  have big : ∀ {A : Diagram}, 2 ≤ span A → f < span A * f := fun h =>
    (Nat.lt_mul_iff_one_lt_left f0).2 (by omega)
  rcases mf.lt_or_eq with lt | eq
  · have fm : ¬ f ∣ m := fun h => by
      have := Nat.le_of_dvd m0 h
      omega
    rw [logRow_outer_indep hω hp hf hT hT hS hS' m0 fm (lt.trans (big sT)) (lt.trans (big sT))
      (lt.trans (big sS)) (lt.trans (big sS'))]
    exact reach m m0 lt r (by omega)
  · rw [eq]
    exact pitch_row_reach hω hp hf hT hS hS' sT sS sS' reachRow r (by omega)

/-- The entries of `Q_G - Q_F` are the differences of the derivatives of the log inputs. -/
theorem dQ_apply {F G : Diagram} {N : ℕ} (h : Coequal F G N) (i a : Fin (N + 1))
    (a0 : 0 < (a : ℕ)) :
    h.dQ i a = coeff i (qS h.right ⟨a, a0⟩) - coeff i (qS h.left ⟨a, a0⟩) := by
  have col : ∀ (B : Diagram) (hB : IsConnectedSkew B) (sB : span B = N),
      qM hB sB i a = coeff i (qS hB ⟨a, a0⟩) := by
    intro B hB sB
    have := congrFun (qM_mulVec_eVec hB sB ⟨a, a0⟩) i
    have ev : eVec N ((⟨a, a0⟩ : ℕ+) : ℕ) = Pi.single a 1 := by
      funext y
      simp only [eVec, Pi.single_apply, Fin.ext_iff]
      simp [vec, PowerSeries.coeff_X_pow]
    erw [ev, mulVec_single_one] at this
    exact this
  rw [Coequal.dQ, Matrix.sub_apply, col, col]

/-- **The raw upper bound `i + η` on every row of the auxiliary** (`lem:center-reading`, the global
reach).  `T` is the outer of the auxiliary, `S`, `S'` those of the original opposed comparison;
the bound is assumed on the original rows `0 < i < f`, and on the original row `f` when
`η < ω.width`.  The rows of the last head are treated through `prop:polarization`. -/
theorem auxiliary_reach_all (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f)
    (hE : 2 ≤ ω.E.card) {T S S' : Diagram} (hT : IsConnectedSkew T) (hS : IsConnectedSkew S)
    (hS' : IsConnectedSkew S') (sT : 2 ≤ span T) (sS : 2 ≤ span S) (sS' : 2 ≤ span S') {η : ℕ}
    (reach : ∀ i, 0 < i → i < f → ∀ j : ℕ+, i + η < (j : ℕ) →
      dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') i) = 0)
    (reachRow : η < ω.width → ∀ j : ℕ+, f + η < (j : ℕ) →
      dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') f) = 0)
    (i : ℕ) (i0 : 0 < i) (iM : i ≤ span T * f + ω.width) (j : ℕ+) (hj : i + η < (j : ℕ))
    (jM : (j : ℕ) ≤ span T * f + ω.width) :
    dh j (logRow (hω.isConnectedSkew_compose hT)
      ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT) i) = 0 := by
  have below := auxiliary_reach_below hω hp hf hE hT hS hS' sT sS sS' reach reachRow
  rcases lt_or_ge i (span T * f) with lt | ge
  · exact below i i0 lt j hj
  have f0 : 0 < f := by omega
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  set N := span T * f + ω.width with hN
  have wf := SkewRestorationClock.Strip.width_lt_of_legal hω hp
  have big : f ≤ span T * f := Nat.le_mul_of_pos_left f (by omega)
  have sX : span (ω.compose T) = N := span_compose_nat hω hp hT
  have schur : cellSchur (ω.compose T) = cellSchur (ω.rotate.compose T) := by
    have hTr : IsConnectedSkew (SkewGluing.rotate T) := isConnectedSkew_rotate hT
    have e : ω.rotate.compose T = SkewGluing.rotate (ω.compose (SkewGluing.rotate T)) := by
      rw [← MarkedInner.rotate_compose hTr.2.1 ω, SkewGluing.rotate_rotate]
    rw [e, cellSchur_rotate]
    exact cellSchur_compose_eq hω hT hTr (cellSchur_rotate T).symm
  have h : Coequal (ω.compose T) (ω.rotate.compose T) N :=
    ⟨hω.isConnectedSkew_compose hT, hω'.isConnectedSkew_compose hT, schur, sX⟩
  have row : ∀ (k : ℕ) (kN : k < N + 1), 0 < k → ∀ (a : Fin (N + 1)) (a0 : 0 < (a : ℕ)),
      h.dQ ⟨k, kN⟩ a
        = dh ⟨a, a0⟩ (logRow (hω.isConnectedSkew_compose hT)
            (hω'.isConnectedSkew_compose hT) k) := by
    intro k kN k0 a a0
    exact (dQ_apply h _ a a0).trans (dh_logRow _ _ _ k0).symm
  have iN : i < N + 1 := by omega
  have jN : (j : ℕ) < N + 1 := by omega
  -- the reflected entries of the row `i`
  have refl : ∀ k : Fin (N + 1), (k : ℕ) + j ≤ N → h.xM ⟨i, iN⟩ k = 0 := by
    intro k hk
    have sk := h.ent_skew i k
    rw [ent_of_lt _ iN k.isLt, ent_of_lt _ k.isLt iN] at sk
    rw [show (⟨(k : ℕ), k.isLt⟩ : Fin (N + 1)) = k from rfl] at sk
    rw [sk, neg_eq_zero]
    rcases Nat.eq_zero_or_pos (k : ℕ) with k0 | k0
    · rw [show k = 0 from Fin.ext k0]
      exact h.xM_zero_row _
    rw [h.xM_eq, Matrix.mul_apply]
    refine sum_eq_zero fun a _ => ?_
    have rv : (Fin.rev (⟨i, iN⟩ : Fin (N + 1)) : ℕ) = N - i := by
      rw [Fin.val_rev]; simp only; omega
    rcases lt_or_ge (a : ℕ) (N - i) with alt | age
    · have : (hankelInv N (wS h.left)) a ⟨i, iN⟩ = 0 := by
        unfold hankelInv
        simp only [submatrix_apply, id_eq, toep, of_apply]
        rw [ite_eq_right (by rw [Fin.le_def, rv]; omega)]
      rw [this, mul_zero]
    have a0 : 0 < (a : ℕ) := by omega
    have z := below k k0 (by omega) ⟨a, a0⟩ (by change (k : ℕ) + η < a; omega)
    rw [show h.dQ k a = 0 from (row k k.isLt k0 a a0).trans z, zero_mul]
  have z : h.dQ ⟨i, iN⟩ ⟨j, jN⟩ = 0 := by
    rw [← h.xM_mul_hankelW, Matrix.mul_apply]
    refine sum_eq_zero fun k _ => ?_
    rcases le_or_gt ((k : ℕ) + j) N with le | gt
    · rw [refl k le, zero_mul]
    · have : (hankelW N (wS h.left)) k ⟨j, jN⟩ = 0 := by
        unfold hankelW
        simp only [submatrix_apply, id_eq, toep, of_apply]
        rw [ite_eq_right (by rw [Fin.le_def, Fin.val_rev]; simp only; omega)]
      rw [this, mul_zero]
  rw [row i iN i0 ⟨j, jN⟩ j.pos] at z
  exact z

/-- **The global reach on the auxiliary of `eq:auxiliary-outer`**, outer `+ + a − a −`. -/
theorem auxiliary_reach_auxOuter (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f)
    (hE : 2 ≤ ω.E.card) {S S' : Diagram} (hS : IsConnectedSkew S) (hS' : IsConnectedSkew S')
    (sS : 2 ≤ span S) (sS' : 2 ≤ span S') {η : ℕ}
    (reach : ∀ i, 0 < i → i < f → ∀ j : ℕ+, i + η < (j : ℕ) →
      dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') i) = 0)
    (reachRow : η < ω.width → ∀ j : ℕ+, f + η < (j : ℕ) →
      dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') f) = 0)
    (i : ℕ) (i0 : 0 < i) (iM : i ≤ 5 * f + ω.width) (j : ℕ+) (hj : i + η < (j : ℕ))
    (jM : (j : ℕ) ≤ 5 * f + ω.width) :
    dh j (logRow (hω.isConnectedSkew_compose auxOuter_connected)
      ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose auxOuter_connected) i) = 0 :=
  auxiliary_reach_all hω hp hf hE auxOuter_connected hS hS' (by rw [span_auxOuter]; norm_num)
    sS sS' reach reachRow i i0 (by rwa [span_auxOuter]) j hj (by rwa [span_auxOuter])

/-- **The fitted lists on the auxiliary.**  The entry of an auxiliary row `i` off the pitch at the
input `i + η - v`, `v < f`, is the entry of an original row `i₀ < 2 f` of the same class at the
input `i₀ + η - v`: the representative `i mod f`, or the next one when that input would not be
positive. -/
theorem auxiliary_list (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) (hE : 2 ≤ ω.E.card)
    {T S S' : Diagram} (hT : IsConnectedSkew T) (hS : IsConnectedSkew S)
    (hS' : IsConnectedSkew S') (sS : 2 ≤ span S) (sS' : 2 ≤ span S') {η v : ℕ} (vf : v < f)
    (i : ℕ) (fi : ¬ f ∣ i) (iT : i < span T * f) (j : ℕ+) (hj : (j : ℕ) + v = i + η) :
    ∃ (i₀ : ℕ) (r : ℕ+), i₀ < 2 * f ∧ i₀ % f = i % f ∧ (r : ℕ) + v = i₀ + η ∧
      dh j (logRow (hω.isConnectedSkew_compose hT)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT) i)
        = dh r (logRow (hω.isConnectedSkew_compose hS)
            ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') i₀) := by
  have f0 : 0 < f := by omega
  have m0 : 0 < i % f := Nat.pos_of_ne_zero fun c => fi (Nat.dvd_of_mod_eq_zero c)
  have mf : i % f < f := Nat.mod_lt _ f0
  have e : i = i % f + i / f * f := (Nat.mod_add_div' i f).symm
  have two : ∀ {A : Diagram}, 2 ≤ span A → 2 * f ≤ span A * f := fun h =>
    Nat.mul_le_mul_right f h
  -- a representative `i % f + d f` below `2 f`, `k` pitches below `i`
  have rep : ∀ d k : ℕ, d ≤ 1 → i % f + d * f + k * f = i → k * f < j →
      ∃ (i₀ : ℕ) (r : ℕ+), i₀ < 2 * f ∧ i₀ % f = i % f ∧ (r : ℕ) + v = i₀ + η ∧
        dh j (logRow (hω.isConnectedSkew_compose hT)
            ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hT) i)
          = dh r (logRow (hω.isConnectedSkew_compose hS)
              ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') i₀) := by
    intro d k d1 ei kj
    set i₀ := i % f + d * f with hi₀
    have df : d * f ≤ 1 * f := Nat.mul_le_mul_right f d1
    have lt : i₀ < 2 * f := by omega
    have md : i₀ % f = i % f := by
      rw [hi₀, Nat.add_mul_mod_self_right, Nat.mod_mod]
    have fm : ¬ f ∣ i₀ := fun h => by
      rw [Nat.dvd_iff_mod_eq_zero, md] at h
      omega
    set r : ℕ+ := ⟨(j : ℕ) - k * f, by omega⟩ with hr
    have rv : (r : ℕ) = (j : ℕ) - k * f := rfl
    refine ⟨i₀, r, lt, md, by omega, ?_⟩
    have h := auxiliary_row hω hp hf hE hT hT hS hS' (i := i₀) (by omega) fm
      (lt.trans_le (two sS)) (lt.trans_le (two sS')) k (by rw [ei]; exact iT)
      (by rw [ei]; exact iT) r j (by omega)
    rwa [ei] at h
  by_cases c : i / f * f < j
  · exact rep 0 (i / f) zero_le_one (by rw [zero_mul, add_zero]; exact e.symm) c
  have q0 : 0 < i / f := Nat.pos_of_ne_zero fun z => c (by rw [z, zero_mul]; exact j.pos)
  have ek : (i / f - 1) * f + f = i / f * f := by
    rw [← Nat.succ_mul]; congr 1; omega
  exact rep 1 (i / f - 1) le_rfl (by omega) (by omega)

/-- The hypotheses of `auxiliary_reach_auxOuter` are jointly satisfiable: `markP3W1`, the
original outers both `+ + a − a −`, and `η = 15`, above which the rows below `15` have no letter.
The case `η < ω.width` is not instantiated by this. -/
example : ∀ i, 0 < i → i ≤ 5 * 3 + markP3W1.width → ∀ j : ℕ+, i + 15 < (j : ℕ) →
    (j : ℕ) ≤ 5 * 3 + markP3W1.width →
    dh j (logRow (markP3W1_legal.isConnectedSkew_compose auxOuter_connected)
      ((MarkedInner.isLegal_rotate markP3W1_legal).isConnectedSkew_compose auxOuter_connected)
      i) = 0 := by
  have hr := MarkedInner.isLegal_rotate markP3W1_legal
  have pr : markP3W1.rotate.period = 3 := by
    rw [MarkedInner.period_rotate]; exact markP3W1_period
  -- no letter above the last cut occurs in the rows below it
  have low : ∀ (ω : MarkedInner) (hω : ω.IsLegal), ω.period = (3 : ℕ) → ∀ i, 0 < i → i < 15 →
      ∀ j : ℕ+, 15 ≤ (j : ℕ) →
      coeff i (qS (hω.isConnectedSkew_compose auxOuter_connected) j) = 0 := by
    intro ω hω hp i i0 i15 j hj
    set hQ := hω.isConnectedSkew_compose auxOuter_connected
    have sQ : span (ω.compose auxOuter) = 15 + ω.width := by
      rw [span_compose_nat hω hp auxOuter_connected, span_auxOuter]
    have cut : heightB (ω.compose auxOuter) 14 = 1 := by
      have := heightB_compose_cut hω hp (by omega) auxOuter_connected
      rwa [span_auxOuter] at this
    have z := deriv_diagU_low hQ (q := 14) (by omega) cut (Dh j)
      (fun k hk => Dh_low j (by omega))
    rw [qS, PowerSeries.coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    have : coeff x.1 (dS j (uS hQ)) = 0 := by
      have e : coeff x.1 (uS hQ) = coeff x.1 (diagU (ω.compose auxOuter)) :=
        StripRows.coeff_uS hQ (by omega)
      rw [dS, PowerSeries.coeff_mk, e, ← Dh_eq_dh]
      exact z x.1 (by omega)
    rw [this, zero_mul]
  have zero : ∀ i, 0 < i → i < 15 → ∀ j : ℕ+, 15 ≤ (j : ℕ) →
      dh j (logRow (markP3W1_legal.isConnectedSkew_compose auxOuter_connected)
        (hr.isConnectedSkew_compose auxOuter_connected) i) = 0 := by
    intro i i0 i15 j hj
    rw [dh_logRow _ _ _ i0, low _ hr pr i i0 i15 j hj,
      low _ markP3W1_legal markP3W1_period i i0 i15 j hj, sub_zero]
  have card : 2 ≤ markP3W1.E.card := by decide +kernel
  intro i i0 iM j hj jM
  exact auxiliary_reach_auxOuter markP3W1_legal markP3W1_period (by omega) card
    auxOuter_connected auxOuter_connected (by rw [span_auxOuter]; omega)
    (by rw [span_auxOuter]; omega) (η := 15)
    (fun i i0 i3 j hj => zero i i0 (by omega) j (by omega))
    (fun _ j hj => zero 3 (by omega) (by omega) j (by omega)) i i0 iM j hj jM

/-! ## Bridges to the statements on matrices and on words -/

/-- **The raw upper bound as vanishing of entries**: on the opposed reading `Y = h.turn.xM` of the
auxiliary, `[Y]_{i,k} = 0` for `i + k + η < N`.  This is the form of the field `reach` of the
lists of `lem:two-offsets`, at `η = H + c`. -/
theorem auxiliary_entries (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f)
    (hE : 2 ≤ ω.E.card) {T S S' : Diagram} (hT : IsConnectedSkew T) (hS : IsConnectedSkew S)
    (hS' : IsConnectedSkew S') (sT : 2 ≤ span T) (sS : 2 ≤ span S) (sS' : 2 ≤ span S') {η : ℕ}
    (reach : ∀ i, 0 < i → i < f → ∀ j : ℕ+, i + η < (j : ℕ) →
      dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') i) = 0)
    (reachRow : η < ω.width → ∀ j : ℕ+, f + η < (j : ℕ) →
      dh j (logRow (hω.isConnectedSkew_compose hS)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') f) = 0)
    {N : ℕ} (hN : N = span T * f + ω.width)
    (h : Coequal (ω.compose T) (ω.compose (SkewGluing.rotate T)) N) (i k : ℕ)
    (hik : i + k + η < N) : SkewExistenceAyb.ent h.turn.xM i k = 0 := by
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have iN : i < N + 1 := by omega
  have kN : k < N + 1 := by omega
  rw [ent_of_lt _ iN kN]
  rcases Nat.eq_zero_or_pos i with i0 | i0
  · rw [show (⟨i, iN⟩ : Fin (N + 1)) = 0 from Fin.ext i0]
    exact h.turn.xM_zero_row _
  have eG : SkewGluing.rotate (ω.compose (SkewGluing.rotate T)) = ω.rotate.compose T := by
    rw [← MarkedInner.rotate_compose (isConnectedSkew_rotate hT).2.1 ω, SkewGluing.rotate_rotate]
  have q : ∀ (a : ℕ+), qS h.turn.right a = qS (hω'.isConnectedSkew_compose hT) a := by
    intro a
    have c : ∀ {B B' : Diagram} (hB : IsConnectedSkew B) (hB' : IsConnectedSkew B'), B = B' →
        qS hB a = qS hB' a := fun _ _ e => by subst e; rfl
    exact c _ _ eG
  rw [h.turn.xM_eq, Matrix.mul_apply]
  refine sum_eq_zero fun a _ => ?_
  have rv : (Fin.rev (⟨k, kN⟩ : Fin (N + 1)) : ℕ) = N - k := by
    rw [Fin.val_rev]; simp only; omega
  rcases lt_or_ge (a : ℕ) (N - k) with alt | age
  · have : (hankelInv N (wS h.turn.left)) a ⟨k, kN⟩ = 0 := by
      unfold hankelInv
      simp only [submatrix_apply, id_eq, toep, of_apply]
      rw [ite_eq_right (by rw [Fin.le_def, rv]; omega)]
    rw [this, mul_zero]
  have a0 : 0 < (a : ℕ) := by omega
  have z := auxiliary_reach_all hω hp hf hE hT hS hS' sT sS sS' reach reachRow i i0 (by omega)
    ⟨a, a0⟩ (by change i + η < (a : ℕ); omega)
    (by have := a.isLt; change (a : ℕ) ≤ _; omega)
  have : h.turn.dQ ⟨i, iN⟩ a = 0 := by
    have d := (dh_logRow (hω.isConnectedSkew_compose hT) (hω'.isConnectedSkew_compose hT)
      ⟨a, a0⟩ i0).symm.trans z
    rw [dQ_apply h.turn _ a a0]
    have e := congrArg (coeff i) (q ⟨a, a0⟩)
    exact (congrArg (· - _) e).trans d
  rw [this, zero_mul]

/-- **A chart at `b` gives ordered bounds at `b`**: two masks of period `b`, differing in at most
two labeled positions, enclose the support labels. -/
theorem obeys_of_chart {F : Diagram} {χ : Chart} (hχ : χ.IsProperLegal)
    (hA : χ.IsChartOf F) {b : ℕ} (hb : χ.period = b) :
    ∃ lo up : Label → ℕ → ℤ, TwoFree b lo up ∧ Obeys b lo up F := by
  classical
  obtain ⟨sF, sD, b2, -⟩ := Induction.chart_numbers hχ hA hb
  have b0 : 0 < b := by omega
  have hω := hχ.2.2.2
  have hC := hω.isConnectedSkew_compose hχ.1
  obtain ⟨s, t, hph⟩ := exists_phases hω
  have V := card_diagramVariesSet_compose_le hω hb b2 hph hχ.1
  obtain ⟨v, hv⟩ := hA
  have tr : IsTranslate (χ.ω.compose χ.D) F := ⟨v, hv⟩
  have sp : span F = span (χ.ω.compose χ.D) := by rw [hv, SkewGluing.span_translate, Chart.parent]
  set G := χ.ω.compose χ.D with hG
  set S := diagramVariesSet G b with hS
  set lab := support (wordX G) (wordY G) with hlab
  have big : b ≤ span G := by
    rw [← sp, sF]
    have : b ≤ span χ.D * b := Nat.le_mul_of_pos_left b (by omega)
    omega
  refine ⟨fun ℓ r => if (ℓ, r) ∈ S then 0 else lab ℓ r,
    fun ℓ r => if (ℓ, r) ∈ S then 1 else lab ℓ r, ⟨S, V, fun ℓ r _ h => by simp [h]⟩, ?_⟩
  intro ℓ i hi
  have iG : i ≤ span G := sp ▸ hi
  have w := words_of_isTranslate hC tr iG
  have same : support (wordX F) (wordY F) ℓ i = lab ℓ i := by
    cases ℓ
    · simp only [hlab, support, w.1]
    · exact w.2
  rw [same]
  have rb : i % b < b := Nat.mod_lt _ b0
  by_cases h : (ℓ, i % b) ∈ S
  · simp only [ite_eq_left h]
    rcases support_binary hC ℓ iG with e | e <;> rw [hlab, e] <;> omega
  · simp only [ite_eq_right h]
    have nv : ¬ Varies (span G) b (wordX G) (wordY G) ℓ (i % b) := fun c =>
      h (mem_variesSet.2 ⟨rb, c⟩)
    have e := not_varies_iff.1 nv i (i % b) iG (by omega) rfl (Nat.mod_mod _ _)
    have : lab ℓ i = lab ℓ (i % b) := by
      cases ℓ
      · simp only [word] at e
        simp only [hlab, support, e]
      · exact e
    exact ⟨this.ge, this.le⟩

/-- **`lem:center-reading` from a chart of the auxiliary** at `b`: if `ω ∘ (+ + a − a −)` has a
proper chart at `b ∣ f`, then every realization with an outer of span at least two has one. -/
theorem center_reading_of_aux_chart {w : ℕ} (hω : ω.IsLegal) (hp : ω.period = f)
    (hwid : ω.width = w) (hw : w < f) {s t : ℕ} (hph : ω.HasPhases s t) {b : ℕ} (hbf : b ∣ f)
    {χ₀ : Chart} (hχ₀ : χ₀.IsProperLegal) (hA₀ : χ₀.IsChartOf (ω.compose auxOuter))
    (hb : χ₀.period = b) {A : Diagram} (hA : IsConnectedSkew A) (hs : 2 ≤ span A) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (ω.compose A) ∧ χ.period = b := by
  obtain ⟨lo, up, free, ob⟩ :=
    obeys_of_chart hχ₀ hA₀ hb
  have b2 : 2 ≤ b := (Induction.chart_numbers hχ₀ hA₀ hb).2.2.1
  exact center_reading hω hp hwid hw hph b2 hbf free ob hA hs

end SkewExistenceAyb.Clocks.CenterAux
