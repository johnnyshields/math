/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapNarrowLagConvolution

/-! # Compensated first-read regular test -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]
variable {X Y : ℕ → ℕ → K} {n e H δ d t w s : ℕ} {f : ZMod d → K}

/-- Actual binomial-weighted lag source created by a short common shift. -/
def lagImpulse (Y : ℕ → ℕ → K) (θ : K) (n d t w i : ℕ) : K :=
  ((t : K) * θ) * ∑ b ∈ lagCandidates n d t w i, lagTerm Y θ n t w i b

/-- The two leading older-table sources in the first moved private layer. -/
def carrierSource (X : ℕ → ℕ → K) (n H w x : ℕ) : K :=
  ((n - x - w : ℕ) : K) * X (n - x - w) (x + w - H) +
    ((x - H : ℕ) : K) * X (n - x) (x - H)

/-- The measured cubic contribution of the first moved `X` layer on the two physical legs. -/
noncomputable def firstMovedCubic (X Y : ℕ → ℕ → K) (θ : K) (n H w u i j k : ℕ) : K :=
  tabC (substXY (shift θ w) Y) n u i *
    (θ * (carrierSource X n H w j + carrierSource X n H w k))

/-- The compensated post entry is exactly the original physical entry. This is an identity
for one actual common shift, not an assertion that the shifted entry itself is zero. -/
theorem Cycle.compensated_row_identity
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (wd : w < d) {i : ℕ}
    (i0 : 0 < i) (id : i < d) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ u < s, BandAt Y n d t u) :
    substXY (shift θ w) Y (t + w) (n - i) - lagImpulse Y θ n d t w i =
      Y (t + w) (n - i) := by
  have h := S.narrow_row_grid_correction θ w0 wd i0 iN tN row sn rowFit ih
  rw [S.band.narrow_lag_grid_cutoff θ i0 id iN,
    S.band.narrow_lag_binomial_sum θ w0] at h
  unfold lagImpulse lagTerm
  rw [h]
  ring

/-- At fitted private legs, the first moved layer has precisely the two physical sources. -/
theorem Band.first_moved_pair (B : Band X Y n e H δ d t f)
    (θ : K) (w0 : 0 < w) (above : H < w + δ) {j k : ℕ}
    (jH : H ≤ j) (kH : H ≤ k) (jfit : j + w ≤ n) (kfit : k + w ≤ n) :
    tabX (substXY (shift θ w) X) n δ (w - (H - δ)) j +
      tabX (substXY (shift θ w) X) n δ (w - (H - δ)) k =
    tabX X n δ (w - (H - δ)) j + tabX X n δ (w - (H - δ)) k +
      θ * (carrierSource X n H w j + carrierSource X n H w k) := by
  rw [B.narrow_first_private_update θ w0 above jH jfit,
    B.narrow_first_private_update θ w0 above kH kfit]
  unfold carrierSource
  ring

/-- The actual binomial impulse pays precisely the three full polarized correction terms. -/
theorem Cycle.compensated_source_measured
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (wd : w < d) (above : H < w + δ)
    {i : ℕ} {j k : ℤ} (i0 : 0 < i) (id : i < d) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ v < s, BandAt Y n d t v)
    (j0 : 0 ≤ j) (jN : j ≤ n) (k0 : 0 ≤ k) (kN : k ≤ n)
    (dj : ¬(d : ℤ) ∣ j) (dk : ¬(d : ℤ) ∣ k)
    (fit : (i : ℤ) + j + k = n + δ - s) :
    lagImpulse Y θ n d t w i * (f j + f k) =
      narrowResidual (fun a b => substXY (shift θ w) X a b - X a b) Y n H δ s i j k +
      narrowResidual X (fun a b => substXY (shift θ w) Y a b - Y a b) n H δ s i j k +
      narrowResidual (fun a b => substXY (shift θ w) X a b - X a b)
        (fun a b => substXY (shift θ w) Y a b - Y a b) n H δ s i j k := by
  have h := S.narrow_three_term_residual θ w0 wd above i0 id iN tN row sn rowFit ih
    j0 jN k0 kN dj dk fit
  rw [S.band.narrow_lag_binomial_sum θ w0] at h
  simpa only [lagImpulse, lagTerm] using h

/-- The fitted first-read cubic after subtracting both the exact binomial lag impulse and
the actual first-private-layer movement. `u` is the genuinely earlier grade paired with
`r=w-R`; the displayed residual retains all other terms. -/
theorem Cycle.compensated_first_cubic
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (wd : w < d) (above : H < w + δ)
    {i j k u : ℕ} (i0 : 0 < i) (id : i < d) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ v < s, BandAt Y n d t v)
    (age : u + (w - (H - δ)) = s)
    (jH : H ≤ j) (kH : H ≤ k) (jfit : j + w ≤ n) (kfit : k + w ≤ n)
    (dj : ¬(d : ℤ) ∣ (j : ℤ)) (dk : ¬(d : ℤ) ∣ (k : ℤ))
    (fit : (i : ℤ) + j + k = n + δ - s) :
    (substXY (shift θ w) Y (t + w) (n - i) - lagImpulse Y θ n d t w i =
      Y (t + w) (n - i)) ∧ u < s ∧
    ((substXY (shift θ w) Y (t + w) (n - i) - lagImpulse Y θ n d t w i) *
        (f j + f k) - firstMovedCubic X Y θ n H w u i j k =
      narrowResidual (substXY (shift θ w) X) (substXY (shift θ w) Y) n H δ s i j k -
        tabC (substXY (shift θ w) Y) n u i *
          (tabX (substXY (shift θ w) X) n δ (w - (H - δ)) j +
           tabX (substXY (shift θ w) X) n δ (w - (H - δ)) k) +
        tabC (substXY (shift θ w) Y) n u i *
          (tabX X n δ (w - (H - δ)) j + tabX X n δ (w - (H - δ)) k) -
        lagImpulse Y θ n d t w i * (f j + f k)) := by
  have δH := S.band.δ_le
  have up : u < s := by omega
  refine ⟨S.compensated_row_identity θ w0 wd i0 id iN tN row sn rowFit ih, up, ?_⟩
  have eq := (S.band.subst_above θ above w0).narrow_physical_balance iN row
    (j := (j : ℤ)) (k := (k : ℤ)) (by omega) (by omega) (by omega) (by omega) fit
  rw [S.band.narrow_pulse_unchanged θ w0 above,
    S.band.narrow_pulse_unchanged θ w0 above,
    S.band.actual _ (by omega) (by omega) dj, S.band.actual _ (by omega) (by omega) dk] at eq
  simp only [Int.cast_natCast] at eq
  have moved := S.band.first_moved_pair θ w0 above jH kH jfit kfit
  unfold firstMovedCubic
  rw [moved]
  linear_combination eq

-- TODO-COPIED: lean/SkewExistenceAyb/TermWindows/OverlapNarrowBalance.lean (the first-read
-- conversion from `PostRowsUpTo` to the physical coefficient is needed before compensation).
/-- The compensated first-read post test follows from the actual pre-change regular post test
at any lag; it does not impose a zero on the new physical entry. -/
theorem Cycle.compensated_first_test
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e d δ d t p L f F)
    (θ : K) {i : ℕ} (idef : i = d - e - 1) (row : i + s = t + w)
    (wR : d - δ < w) (shortWindow : w + (d - δ) < d)
    (ih : ∀ v < s, BandAt Y n d t v) (pre : PostRowsUpTo Y n e d t s) :
    substXY (shift θ w) Y (t + w) (n - i) - lagImpulse Y θ n d t w i = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have width := S.band.width
  obtain ⟨i0, id, ilow, large, small, sn⟩ :=
    first_read_geometry width rfl (by omega) wR shortWindow idef row
  have dw : w < d := by omega
  have w0 : 0 < w := by omega
  have dle : d ≤ t := Nat.le_of_dvd (by omega) dt
  have iN : i ≤ n := by omega
  have tN : t ≤ n := by omega
  have rowFit : t + w ≤ n := by omega
  have offi : ¬(d : ℤ) ∣ (i : ℤ) := fun h => by
    have h' := Nat.le_of_dvd i0 (Int.natCast_dvd_natCast.1 h)
    omega
  have offis : ¬(d : ℤ) ∣ (i : ℤ) + s := fun h => by
    have h' : (d : ℤ) ∣ (w : ℤ) := by
      have ht := Int.natCast_dvd_natCast.2 dt
      have h'' := h.sub ht
      convert h'' using 1
      omega
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < w) h'
    omega
  have old := pre s le_rfl ih i offi offis (by omega)
  have value : tabC Y n s i = -Y (t + w) (n - i) := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    have h1 : ((n : ℤ) - i).toNat = n - i := by omega
    have h2 : ((i : ℤ) + s).toNat = t + w := by omega
    rw [h1, h2, S.band.Y_skew]
  rw [value, neg_eq_zero] at old
  rw [S.compensated_row_identity θ w0 dw i0 id iN tN row sn rowFit ih, old]

/-- Using the compensated first test in the fitted cubic leaves exactly the moved-`X`
correction and the remaining measured residual; neither is discarded. -/
theorem Cycle.first_cubic_of_compensated_test
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e d δ d t p L f F)
    (θ : K) {i j k u : ℕ} (idef : i = d - e - 1) (row : i + s = t + w)
    (wR : d - δ < w) (shortWindow : w + (d - δ) < d)
    (ih : ∀ v < s, BandAt Y n d t v) (pre : PostRowsUpTo Y n e d t s)
    (age : u + (w - (d - δ)) = s)
    (jH : d ≤ j) (kH : d ≤ k) (jfit : j + w ≤ n) (kfit : k + w ≤ n)
    (dj : ¬(d : ℤ) ∣ (j : ℤ)) (dk : ¬(d : ℤ) ∣ (k : ℤ))
    (fit : (i : ℤ) + j + k = n + δ - s) :
    u < s ∧
      -firstMovedCubic X Y θ n d w u i j k =
        narrowResidual (substXY (shift θ w) X) (substXY (shift θ w) Y) n d δ s i j k -
          tabC (substXY (shift θ w) Y) n u i *
            (tabX (substXY (shift θ w) X) n δ (w - (d - δ)) j +
             tabX (substXY (shift θ w) X) n δ (w - (d - δ)) k) +
          tabC (substXY (shift θ w) Y) n u i *
            (tabX X n δ (w - (d - δ)) j + tabX X n δ (w - (d - δ)) k) -
          lagImpulse Y θ n d t w i * (f j + f k) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have width := S.band.width
  obtain ⟨i0, id, ilow, large, small, sn⟩ :=
    first_read_geometry width rfl (by omega) wR shortWindow idef row
  have dw : w < d := by omega
  have w0 : 0 < w := by omega
  have dle : d ≤ t := Nat.le_of_dvd (by omega) dt
  have iN : i ≤ n := by omega
  have tN : t ≤ n := by omega
  have rowFit : t + w ≤ n := by omega
  obtain ⟨_, up, eq⟩ := S.compensated_first_cubic θ w0 dw (by omega)
    i0 id iN tN row sn rowFit ih age jH kH jfit kfit dj dk fit
  have test := S.compensated_first_test θ idef row wR shortWindow ih pre
  rw [test, zero_mul, zero_sub] at eq
  exact ⟨up, eq⟩

/-- The same compensated evidence in the exact `tabC` orientation consumed by
`Band.regular`: the shifted value is the negative binomial impulse. -/
theorem Cycle.compensated_tabC_first_test
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e d δ d t p L f F)
    (θ : K) {i : ℕ} (idef : i = d - e - 1) (row : i + s = t + w)
    (wR : d - δ < w) (shortWindow : w + (d - δ) < d)
    (ih : ∀ v < s, BandAt Y n d t v) (pre : PostRowsUpTo Y n e d t s) :
    tabC (substXY (shift θ w) Y) n s i + lagImpulse Y θ n d t w i = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have width := S.band.width
  obtain ⟨i0, id, ilow, large, small, sn⟩ :=
    first_read_geometry width rfl (by omega) wR shortWindow idef row
  have dle : d ≤ t := Nat.le_of_dvd (by omega) dt
  have iN : i ≤ n := by omega
  have value : tabC (substXY (shift θ w) Y) n s i =
      -substXY (shift θ w) Y (t + w) (n - i) := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    have h1 : ((n : ℤ) - i).toNat = n - i := by omega
    have h2 : ((i : ℤ) + s).toNat = t + w := by omega
    rw [h1, h2, Layers.substXY_skew _ _ S.band.Y_skew]
  have h := S.compensated_first_test θ idef row wR shortWindow ih pre
  rw [value]
  linear_combination -h

/-- The first uncorrected `Band.regular` test follows from compensated evidence exactly when
the explicit impulse itself vanishes. -/
theorem Cycle.first_read_actual_zero_iff_impulse
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e d δ d t p L f F)
    (θ : K) {i : ℕ} (idef : i = d - e - 1) (row : i + s = t + w)
    (wR : d - δ < w) (shortWindow : w + (d - δ) < d)
    (ih : ∀ v < s, BandAt Y n d t v) (pre : PostRowsUpTo Y n e d t s) :
    tabC (substXY (shift θ w) Y) n s i = 0 ↔ lagImpulse Y θ n d t w i = 0 := by
  have h := S.compensated_tabC_first_test θ idef row wR shortWindow ih pre
  constructor
  · intro zero
    rw [zero, zero_add] at h
    exact h
  · intro zero
    rw [zero, add_zero] at h
    exact h

/-- The compensated test alone does not justify `Band.regular`'s uncorrected conclusion:
under the checked singleton-pivot gates it is zero while the actual entry is nonzero.
This is conditional and does not assert that those gates are inhabited. -/
theorem Cycle.compensated_not_physical [CharZero K]
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (θ0 : θ ≠ 0) (w0 : 0 < w) (wd : w < d)
    {i : ℕ} (i0 : 0 < i) (id : i < d) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ u < s, BandAt Y n d t u) (old : Y (t + w) (n - i) = 0)
    (only : lagCandidates n d t w i = {n - t})
    (weight : (n - i - (n - t)) / w ≤ n - t) :
    (substXY (shift θ w) Y (t + w) (n - i) - lagImpulse Y θ n d t w i = 0) ∧
      substXY (shift θ w) Y (t + w) (n - i) ≠ 0 := by
  constructor
  · rw [S.compensated_row_identity θ w0 wd i0 id iN tN row sn rowFit ih, old]
  · exact S.unique_pivot_changes_test θ θ0 w0 wd i0 id iN tN row sn rowFit ih old only weight

/-- At the earliest regular start, the singleton-pivot gates exhibit the exact failure of the
uncorrected conclusion while the compensated first test remains valid. -/
theorem Cycle.first_read_compensated_separation [CharZero K]
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e d δ d t p L f F)
    (θ : K) (θ0 : θ ≠ 0) {i : ℕ} (idef : i = d - e - 1) (row : i + s = t + w)
    (wR : d - δ < w) (shortWindow : w + (d - δ) < d)
    (ih : ∀ v < s, BandAt Y n d t v) (pre : PostRowsUpTo Y n e d t s)
    (only : lagCandidates n d t w i = {n - t})
    (weight : (n - i - (n - t)) / w ≤ n - t) :
    (substXY (shift θ w) Y (t + w) (n - i) - lagImpulse Y θ n d t w i = 0) ∧
      substXY (shift θ w) Y (t + w) (n - i) ≠ 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have width := S.band.width
  obtain ⟨i0, id, ilow, large, small, sn⟩ :=
    first_read_geometry width rfl (by omega) wR shortWindow idef row
  have dw : w < d := by omega
  have w0 : 0 < w := by omega
  have dle : d ≤ t := Nat.le_of_dvd (by omega) dt
  have iN : i ≤ n := by omega
  have tN : t ≤ n := by omega
  have rowFit : t + w ≤ n := by omega
  have corrected := S.compensated_first_test θ idef row wR shortWindow ih pre
  have old : Y (t + w) (n - i) = 0 := by
    rw [S.compensated_row_identity θ w0 dw i0 id iN tN row sn rowFit ih] at corrected
    exact corrected
  exact S.compensated_not_physical θ θ0 w0 dw i0 id iN tN row sn rowFit ih old only weight

/-- In `Band.regular` coordinates, the conditional singleton branch has zero compensated test
but nonzero actual test at the very first read. -/
theorem Cycle.first_read_tabC_separation [CharZero K]
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e d δ d t p L f F)
    (θ : K) (θ0 : θ ≠ 0) {i : ℕ} (idef : i = d - e - 1) (row : i + s = t + w)
    (wR : d - δ < w) (shortWindow : w + (d - δ) < d)
    (ih : ∀ v < s, BandAt Y n d t v) (pre : PostRowsUpTo Y n e d t s)
    (only : lagCandidates n d t w i = {n - t})
    (weight : (n - i - (n - t)) / w ≤ n - t) :
    (tabC (substXY (shift θ w) Y) n s i + lagImpulse Y θ n d t w i = 0) ∧
      tabC (substXY (shift θ w) Y) n s i ≠ 0 := by
  have physical := S.first_read_compensated_separation θ θ0 idef row wR shortWindow ih pre only weight
  have impulseNe : lagImpulse Y θ n d t w i ≠ 0 := fun zero => physical.2 <| by
    have eq := sub_eq_zero.mp physical.1
    rw [zero] at eq
    exact eq
  refine ⟨S.compensated_tabC_first_test θ idef row wR shortWindow ih pre, ?_⟩
  intro zero
  exact impulseNe ((S.first_read_actual_zero_iff_impulse θ idef row wR shortWindow ih pre).1 zero)

end SkewExistenceAyb.TermWindows
