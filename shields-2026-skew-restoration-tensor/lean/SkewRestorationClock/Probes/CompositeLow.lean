/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CompositeLow.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.MateComposite
import SkewRestorationClock.Strip.WordsPeriodLow

/-!
# Band periodicity of a composite strip for all columns `y ≥ 1`, and the stationary principal blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The private
squares repeat on the strip with the same exterior gauges", and «Calibration on the pitch grid»: "The paired
principal sums agree and are stationary by the source strip."

With lane-strip2's `Strip.rowStrip_periodic_ge_one` (all columns `y ≥ 1`), `stripPeriodic_composite_low`
gives `StripPeriodic` (the full form) for every composite and `compositeStrip_full` for both readings of a
composite.  `stp_of_periodic` is the stationarity of the principal blocks of a reading on the private windows
`(w + 1) + i p` from `StripPeriodic`, with no cuts of the board.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

variable {ω : MarkedInner} {p s t s' t' : ℕ} {A R : Diagram} {M N : ℕ} {l l' : LambdaField⟦X⟧}

theorem stripPeriodic_composite_of_rowStrip_low (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hperR : ∀ x y, x + p < M * p → ¬ p ∣ x → 1 ≤ y →
      entryP (ω.compose R) (x + p) (y + p) = entryP (ω.compose R) x y) :
    StripPeriodic (Pplus (ω.compose A)) p M := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hH1 := stripRows_composite hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip
  have hm : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_bd hC, hsA]
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  intro x y hx hnd hy
  rw [ext_Pplus_eq_entryP, ext_Pplus_eq_entryP]
  have hnd' : ¬ p ∣ x + p := fun h => hnd ((Nat.dvd_add_left (dvd_refl p)).1 h)
  have hM1 : 1 ≤ M := by
    by_contra hM0
    have : M = 0 := by omega
    subst this
    omega
  by_cases hyc : y + p ≤ span (ω.compose A)
  · rw [row_entry_agreement hω hp hf hA hR hspA hspR hMN hl0 hstrip hx hnd' (by omega) hyc,
      row_entry_agreement hω hp hf hA hR hspA hspR hMN hl0 hstrip (by omega) hnd (by omega) (by omega)]
    exact hperR x y hx hnd hy
  · -- both entries vanish: the column `y + p` is beyond the board, and `y` is beyond the band of `x`
    have hbig : M * p + ω.width < y + p := by rw [span_bd hC] at hm; omega
    have hdiv : x / p + 1 ≤ M - 1 := by
      have : x / p < M - 1 := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [Nat.mul_comm]
        have : (M - 1) * p + p = M * p := by
          obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
          simp [Nat.add_mul]
        omega
      omega
    have hband : (x / p + 1) * p ≤ y := by
      have h1 : (x / p + 1) * p ≤ (M - 1) * p := Nat.mul_le_mul_right p hdiv
      have : (M - 1) * p + p = M * p := by
        obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        simp [Nat.add_mul]
      omega
    have hz1 : entryP (ω.compose A) (x + p) (y + p) = 0 := by
      unfold entryP
      rw [dif_neg]
      intro h
      have := h.2
      rw [hm] at this
      omega
    have hz2 : entryP (ω.compose A) x y = 0 := by
      rw [← ext_Pplus_eq_entryP]
      exact hH1 x y (by omega) hnd hband
    rw [hz1, hz2]


/-- **`StripPeriodic` (all columns `y ≥ 1`) of a composite.** -/
theorem stripPeriodic_composite_low {s t : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l)) :
    StripPeriodic (Pplus (ω.compose A)) p M :=
  stripPeriodic_composite_of_rowStrip_low hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip
    (fun x y hx hnd hy => rowStrip_periodic_ge_one hω hp hf hph hR hspR hRrow x y
      (Nat.pos_of_ne_zero (fun h => hnd (by rw [h]; exact dvd_zero p)))
      (lt_of_lt_of_le hx (Nat.mul_le_mul_right p hMN)) hy)

/-- **Both readings of a composite: the row bound and the full band periodicity.** -/
theorem compositeStrip_full (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hph' : ω.rotate.HasPhases s' t')
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (diagU (ω.rotate.compose (rotate A))) =
        coeff n (diagU (ω.rotate.compose (rotate R)) * gridExpand p l')) :
    (StripRows (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) p M ∧
      StripPeriodic (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
        jtSeries) p M) ∧
    (StripRows (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) p M ∧
      StripPeriodic (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) p M) := by
  have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  have hAr : IsConnectedSkew (rotate A) := isConnectedSkew_rotate hA
  have hRr : IsConnectedSkew (rotate R) := isConnectedSkew_rotate hR
  have hB : IsConnectedSkew (ω.compose A) := hω.isConnectedSkew_compose hA
  have r1 := stripRows_composite hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip
  have p1 := stripPeriodic_composite_low hω hp hf hph hA hR hspA hspR hMN hRrow hl0 hstrip
  have r2 := stripRows_composite hωr hpr hf hAr hRr (by rw [span_rotate]; exact hspA)
    (by rw [span_rotate]; exact hspR) hMN (wordY_rotate_row hR hspR hRrow) hl0' hstrip'
  have p2 := stripPeriodic_composite_low hωr hpr hf hph' hAr hRr (by rw [span_rotate]; exact hspA)
    (by rw [span_rotate]; exact hspR) hMN (wordY_rotate_row hR hspR hRrow) hl0' hstrip'
  rw [MarkedInner.rotate_compose hA.2.1 ω] at r2 p2
  exact ⟨⟨r1, p1⟩, strip_turned_of_rotate hB ⟨r2, p2⟩⟩

end SkewRestorationClock.Probes

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries

variable {K : Type*} [Field K] {m : ℕ}

/-- **Stationarity of the principal blocks on the private windows from `StripPeriodic`**: no cuts. -/
theorem stp_of_periodic (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {p w Mw : ℕ} (hp : 0 < p)
    (hw : w + 2 ≤ p) (hMw : 1 ≤ Mw) (H : StripPeriodic P p Mw) :
    ∀ i ≤ Mw - 1, blk P ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) =
      blk P (w + 1) (w + 1) (p - w - 2 + 1) := by
  intro i hi
  ext x y
  simp only [blk, Matrix.of_apply]
  have hx : x.val ≤ p - w - 2 := by have := x.2; omega
  have hy : y.val ≤ p - w - 2 := by have := y.2; omega
  have hnd : ¬ p ∣ (w + 1 + x.val) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hM : (i + 1) * p ≤ Mw * p := Nat.mul_le_mul_right p (by omega)
  have e : (i + 1) * p = i * p + p := by ring
  have key := H.shift (w + 1 + x.val) (w + 1 + y.val) hnd (by omega) i (by omega)
  rw [show w + 1 + i * p + x.val = (w + 1 + x.val) + i * p by ring,
    show w + 1 + i * p + y.val = (w + 1 + y.val) + i * p by ring, key]

end SkewRestorationClock.Operators
