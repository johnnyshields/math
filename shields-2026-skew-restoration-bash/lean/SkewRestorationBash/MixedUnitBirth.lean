/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedUnitBirthSplit
import SkewRestorationBash.MixedUnitRotate
import SkewRestorationBash.MixedUnitEnergy
import SkewRestorationBash.MixedUnitGradient
import SkewRestorationBash.SourceStartLists

/-!
# The offset-zero exclusion for the scalar units of the private windows

`MixedUnitExcluded` (no drift of the diagonal of the adjacent private differences when they are
lower triangular, for a gradient `d` with `d_0 ≠ 0` and `d_q = 0` for `q > 0`) is the offset-zero
case of the private exclusion for caps of ranks `r` and `r + 1`.  Its proof is the `B = 0` form of
the product-birth argument of `rs:mixed-private`, with the scalar unit `h₀ = ν` in the role of the
prime of span `B`.  The steps, and what each uses:

1. **The zero-offset square.**  `BalancedPrivateTraces.square` at `q = 0` reads the sum of squares
   of the diagonal entries of an adjacent difference as `c s 0` times its trace.  Summing the
   stride-one and stride-`(M - 1)` equations with `c 1 0 + c (M - 1) 0 = 2 μ`
   (`connection_stride_of_bands` ties `d_0` to both connections, and
   `capLogGradient_unit_of_pos_zero` makes `μ` the difference of the ranks of the caps) gives the
   sum of the squares of all adjacent and extreme diagonal increments as `2 μ` times the trace of
   the extreme difference: `ordinary_balanced_two_stride_energy` at shift zero, in the integer form
   `mixed_unit_energy_identity`.
2. **The unit count.**  When the diagonal increments are the increments of the scalar-unit
   occupancy (`hDiag`), the traces are the first and last unit counts, so a drifting seat gives
   `μ (n_first - n_last) > 0`, and with `n_first + n_last = 2 n` (`hPair`) the window with the
   larger count has strictly more units than the native count `n`: `mixed_unit_count_excess`.  For
   `μ < 0` the excess is in the last window, which is the first window of the reflected reading
   (`unit_rotate_window_count`, from `mixedUnitStarts_rotate`).
3. **The birth.**  The reflected reading of the mate then has `r_- + n + 1` unit starts below
   `p`, and the other reading `r_+` below `w`.  The first coefficient of unit pole order
   `r + n + 1` of the intact coherent product of the mate is at degree at most `p - 1 + w`, by the
   first-birth order of the units `mixed_unit_first_product_order` (the proof of
   `MixedUnitFirstProductOrder`, through the parity embedding) and the product band of equal wholes
   transported to the coherent coframe (`coh_cell_coframe_product_band`).
4. **The source cutoff.**  The source's coherent product has pole order at most `r + n` below
   `p + w`: `mixed_source_product_pole_cutoff` for a `MixedSourceBirthWindows` of offset zero
   (`MixedSourceBirthWindows.split_cutoff` allows `B = 0`), with the occurrence cut
   `coherent_physical_coframe_occurrence_cut` of the unit starts.  The windows are the cap,
   private, reflected head and later segments of the unit start lists of the two source readings
   (`SourceStartLists`, from `mixed_unit_source_lists`).
5. **The contradiction and the assembly.**  `mixed_unit_excess_split_false`,
   `mixed_unit_excess_false_of_counts` and `mixed_unit_window_excess_false` are the unit
   counterparts of `mixed_positive_excess_split_false`, `balanced_excess_false_of_placed` and
   `balanced_birth_side_false`; `mixed_unit_excluded_of_data` assembles steps 1 to 5 into
   `MixedUnitExcluded`, and `mixed_unit_excluded_of_data_cap` specializes it to the cap
   log-gradient of the two actual caps.

What is not derived here, and is a hypothesis of `mixed_unit_excluded_of_data`:

* `hDiag`: on a window cut at both ends, the diagonal of the normalized inverse at a detached
  seat is `-1` for a retained unit and `0` for a vacancy (`ordinary_seat_normalized_bit`), but at a
  seat inside a positive component it is a rational function.  `hDiag` states that the diagonal
  increments of adjacent windows are the unit increments, that is, that the positive private
  components are stationary on the diagonal.
* `hL`, through `mixed_unit_source_lists`: the reflection of the first private windows of the two
  source readings, and the two cap relations of the head windows, for the unit starts.
* `hr`: the cap totals of the unit starts of the mate and of the source agree.
* `hPair`: the paired first and last window counts of the false reading, `n_first + n_last = 2 n`.
* `hlink`, `hint`: the stride link at index zero, and the integrality of `d_0`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing SkewCoframeRigidity.Coframe
open CornerGluing (Profile)

attribute [local instance] Classical.propDecidable

/-- The number of starts in the cap window `[1, w]`. -/
def unitCapLen (w : ℕ) (L : List ℤ) : ℕ :=
  (L.filter (fun x => decide (x < (w : ℤ) + 1))).length

/-- The number of starts in the first private window `[w + 1, p - 1]`. -/
def unitPrivLen (p w : ℕ) (L : List ℤ) : ℕ :=
  (L.filter (fun x => decide ((w : ℤ) + 1 ≤ x ∧ x < (p : ℤ)))).length

theorem private_count_eq_window_count (L : List ℤ) (hL : L.Nodup) (a dd : ℕ) :
    (∑ i : Fin dd, if decide (((a + i.val : ℕ) : ℤ) ∈ L) = true then (1 : ℕ) else 0) =
      windowListCount L a dd := by
  classical
  unfold windowListCount
  have h1 : (L.filter (fun x => decide ((a : ℤ) ≤ x ∧ x < (a : ℤ) + dd))).length =
      (L.toFinset.filter (fun x => (a : ℤ) ≤ x ∧ x < (a : ℤ) + dd)).card := by
    rw [← List.toFinset_card_of_nodup (hL.filter _), List.toFinset_filter]
    congr
    ext x
    simp
  rw [h1]
  have h2 : (L.toFinset.filter (fun x => (a : ℤ) ≤ x ∧ x < (a : ℤ) + dd)) =
      (Finset.univ.filter (fun i : Fin dd => ((a + i.val : ℕ) : ℤ) ∈ L)).image
        (fun i : Fin dd => ((a + i.val : ℕ) : ℤ)) := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, h1, h2⟩
      refine ⟨⟨(x - a).toNat, by omega⟩, ?_, by simp only; omega⟩
      have : ((a + (x - a).toNat : ℕ) : ℤ) = x := by omega
      simpa only [this] using hx
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hi, ?_, ?_⟩ <;> push_cast <;> omega
  rw [h2, Finset.card_image_of_injective _ (by
    intro i j hij
    apply Fin.ext
    have := congrArg (fun z : ℤ => z) hij
    simp only [Nat.cast_add] at this
    omega)]
  simp [Finset.sum_boole]

theorem unit_cap_priv_count_le (L : List ℤ) (p w : ℤ) (hwp : w < p) :
    (L.filter (fun x => decide (x < w + 1))).length +
        (L.filter (fun x => decide (w + 1 ≤ x ∧ x < p))).length ≤
      (L.filter (fun x => decide (x ≤ p - 1))).length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    by_cases h1 : a < w + 1
    · have h2 : ¬ (w + 1 ≤ a ∧ a < p) := fun h => by omega
      have h3 : a ≤ p - 1 := by omega
      simp only [List.filter_cons, h1, h3, decide_true, ite_true, List.length_cons,
        h2, decide_false, Bool.false_eq_true, ite_false]
      omega
    · by_cases h2 : w + 1 ≤ a ∧ a < p
      · have h3 : a ≤ p - 1 := by omega
        simp only [List.filter_cons, h1, h3, h2, decide_true, ite_true, List.length_cons,
          decide_false, Bool.false_eq_true, ite_false, and_self]
        omega
      · by_cases h3 : a ≤ p - 1
        · simp only [List.filter_cons, h1, h2, h3, decide_true, ite_true, List.length_cons,
            decide_false, Bool.false_eq_true, ite_false]
          omega
        · simp only [List.filter_cons, h1, h2, h3, decide_false, Bool.false_eq_true, ite_false]
          omega

theorem mixedUnitStarts_nodup (G : Diagram) : (mixedUnitStarts G).Nodup :=
  Finset.sort_nodup _ _

/-- **No excess of scalar units in a private window of the reflected mate.**  If the source lists
have the window data of a source, the caps of the two readings of the mate have the same total as
those of the source, and the first private window of the reflected reading of the mate has more
unit starts than the source's, then the product-birth contradiction holds: the reflected reading
has `r_- + n + 1` unit starts below `p`, the other at least `r_+` below `w`, and `p - 1 + w` is
below the cutoff `p + w`. -/
theorem mixed_unit_window_excess_false {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) {p w : ℕ} (hwp : w < p)
    (hL : SourceStartLists (p : ℤ) (w : ℤ) 0 (mixedUnitStarts (rotate F)) (mixedUnitStarts F))
    (hdN : p - 1 + w < span F)
    (hr : unitCapLen w (mixedUnitStarts (rotate H)) + unitCapLen w (mixedUnitStarts H) =
      unitCapLen w (mixedUnitStarts (rotate F)) + unitCapLen w (mixedUnitStarts F))
    (hex : unitPrivLen p w (mixedUnitStarts (rotate F)) <
      unitPrivLen p w (mixedUnitStarts (rotate H))) : False := by
  classical
  obtain ⟨W, hm, hpl, hcM, hcP, hpM⟩ := hL.windows
  have hcapM : W.capMinus.length = unitCapLen w (mixedUnitStarts (rotate F)) := by
    rw [hcM]; rfl
  have hcapP : W.capPlus.length = unitCapLen w (mixedUnitStarts F) := by
    rw [hcP]; rfl
  have hprivM : W.privateMinus.length = unitPrivLen p w (mixedUnitStarts (rotate F)) := by
    rw [hpM]; rfl
  have hcast : (((p - 1 : ℕ)) : ℤ) = (p : ℤ) - 1 := by omega
  refine mixed_unit_excess_false_of_counts hF hH hwhole W (by positivity)
    (by exact_mod_cast hwp) hm hpl
    (i := unitCapLen w (mixedUnitStarts (rotate H)) +
      unitPrivLen p w (mixedUnitStarts (rotate F)) + 1)
    (j := unitCapLen w (mixedUnitStarts H)) (x := p - 1) (y := w) (by omega) ?_ ?_ ?_ ?_ hdN
  · rw [hcapM, hcapP, hprivM]; omega
  · have h := unit_cap_priv_count_le (mixedUnitStarts (rotate H)) (p : ℤ) (w : ℤ)
      (by exact_mod_cast hwp)
    rw [hcast]
    unfold unitCapLen unitPrivLen at *
    omega
  · right
    unfold unitCapLen
    apply le_of_eq
    congr 1
    apply List.filter_congr
    intro x _
    simp only [decide_eq_decide]
    omega
  · rw [hcast]
    omega

/-- The occupancy of the seat `i` of the `j`-th private window of a diagram by a scalar unit: the
coordinate is a start of the unit inventory. -/
noncomputable def unitSeat (G : Diagram) (p w : ℕ) (j : ℕ) (i : Fin (p - w - 1)) : Bool :=
  decide (((w + 1 + j * p + i.val : ℕ) : ℤ) ∈ mixedUnitStarts G)

theorem unit_seat_count (G : Diagram) (p w j : ℕ) :
    privateSelectedCount (unitSeat G p w) j = windowListCount (mixedUnitStarts G) (w + 1 + j * p)
      (p - w - 1) :=
  private_count_eq_window_count _ (mixedUnitStarts_nodup G) _ _

theorem unit_priv_len_eq_window (G : Diagram) {p w : ℕ} (hwp : w < p) :
    windowListCount (mixedUnitStarts G) (w + 1 + 0 * p) (p - w - 1) =
      unitPrivLen p w (mixedUnitStarts G) := by
  unfold windowListCount unitPrivLen
  congr 1
  apply List.filter_congr
  intro x _
  simp only [decide_eq_decide]
  push_cast [Nat.sub_sub, Nat.cast_sub (show w + 1 ≤ p by omega)]
  omega

/-- The two private counts of a source agree: the first private window of one reading is the
reflection of that of the other. -/
theorem unit_priv_len_rotate {F : Diagram} {p w : ℕ}
    (hL : SourceStartLists (p : ℤ) (w : ℤ) 0 (mixedUnitStarts (rotate F)) (mixedUnitStarts F)) :
    unitPrivLen p w (mixedUnitStarts F) = unitPrivLen p w (mixedUnitStarts (rotate F)) := by
  have := congrArg List.length hL.priv
  rw [mixed_birth_reflect_length] at this
  exact this

/-- **The exclusion at offset `0`, from the energy identity and the product birth of scalar
units.**  For a prescribed first-row gradient `d` with `d_0 ≠ 0` and `d_q = 0` for `q > 0`, whose
unit coordinate is an integer `μ`, and lower-triangular adjacent private differences, no diagonal
entry changes.

The energy identity (`mixed_unit_energy_identity`) gives a drifting seat a strict excess of scalar
units in one of the two extreme private windows of the false reading
(`mixed_unit_count_excess`); the window with the excess is the first when `0 < μ` and the last
when `μ < 0`, in which case `unit_rotate_window_count` carries it to the first window of the
reflected reading.  `mixed_unit_window_excess_false` turns that excess into a contradiction in
the intact coherent product, the reflected reading or the reading itself being the mate according
to the sign.

The hypotheses other than the grid data are the chart facts that remain open:
`hint` (the unit coordinate of the gradient is an integer), `hlink` (the stride link at index `0`),
`hDiag` (the diagonal increments of adjacent windows are the increments of the scalar-unit
occupancy), `hL` (the window data of the source's unit starts), `hr` (the cap totals agree) and
`hPair` (the paired first and last window counts). -/
theorem mixed_unit_excluded_of_data {N : ℕ} {ω : MarkedInner} {D H : Diagram}
    (hH : IsConnectedSkew H) (hNH : span H = N + 1) (d : Fin (ω.width + 1) → CohField)
    (hF : IsConnectedSkew (ω.compose D)) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hgrid : BalancedGridData ω D H hH hNH)
    (hint : (∀ q (hq : q ≤ ω.width), 0 < q → d ⟨q, by omega⟩ = 0) →
      ∃ μ : ℤ, d ⟨0, by omega⟩ = μ)
    (hlink : ∀ k, 0 < k → k < span D →
      noTailConnection (oneTailOriginalRead H hH hNH false) (k * ω.period.toNat) 0 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (k * ω.period.toNat) 0 0 =
        d ⟨0, by omega⟩)
    (hDiag : ∀ j, j + 1 < span D → ∀ i : Fin (ω.period.toNat - ω.width - 1),
      (noTailWindow (oneTailOriginalRead H hH hNH false)
            (ω.width + 1 + (j + 1) * ω.period.toNat) (ω.period.toNat - ω.width - 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1)) i i =
        ((privateSelectedIncrement (unitSeat H ω.period.toNat ω.width) j i : ℤ) : CohField))
    (hL : SourceStartLists (ω.period.toNat : ℤ) (ω.width : ℤ) 0
      (mixedUnitStarts (rotate (ω.compose D))) (mixedUnitStarts (ω.compose D)))
    (hr : unitCapLen ω.width (mixedUnitStarts (rotate H)) + unitCapLen ω.width (mixedUnitStarts H) =
      unitCapLen ω.width (mixedUnitStarts (rotate (ω.compose D))) +
        unitCapLen ω.width (mixedUnitStarts (ω.compose D)))
    (hPair : windowListCount (mixedUnitStarts H) (ω.width + 1 + 0 * ω.period.toNat)
        (ω.period.toNat - ω.width - 1) +
      windowListCount (mixedUnitStarts H) (ω.width + 1 + (span D - 1) * ω.period.toNat)
        (ω.period.toNat - ω.width - 1) =
      2 * unitPrivLen ω.period.toNat ω.width (mixedUnitStarts (rotate (ω.compose D)))) :
    MixedUnitExcluded ω D H hH hNH d := by
  classical
  intro hd0 hpos hUpper j hj i k hik
  have hik' : i = k := Fin.ext (by omega)
  subst hik'
  by_contra hne
  have hM := hgrid.hM
  have hwp := hgrid.hp
  have hN := hgrid.hN
  have hNF := hgrid.hNF
  have hdN : ω.period.toNat - 1 + ω.width < span (ω.compose D) := by
    have : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hM
    omega
  -- the traces and the bias
  have obs := ordinary_balanced_private_traces_at_grid hF hH hwhole hNF hNH hN hwp hM hgrid.cF
    hgrid.cFr hgrid.cH hgrid.cHr (hgrid.hSource hF)
  obtain ⟨μ, hμ⟩ := hint hpos
  have hBias0 : noTailConnection (oneTailOriginalRead H hH hNH false) (1 * ω.period.toNat) 0 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * ω.period.toNat) 0 0 +
      (noTailConnection (oneTailOriginalRead H hH hNH false) ((span D - 1) * ω.period.toNat) 0 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) ((span D - 1) * ω.period.toNat)
          0 0) =
      2 * (μ : CohField) := by
    rw [hlink 1 (by omega) (by omega), hlink (span D - 1) (by omega) (by omega), hμ]
    ring
  -- a drifting seat
  have hChange : ∃ (j : Fin (span D - 1)) (i : Fin (ω.period.toNat - ω.width - 1)),
      unitSeat H ω.period.toNat ω.width j.val i ≠
        unitSeat H ω.period.toNat ω.width (j.val + 1) i := by
    refine ⟨⟨j, by omega⟩, i, ?_⟩
    intro heq
    apply hne
    change (noTailWindow (oneTailOriginalRead H hH hNH false)
        (ω.width + 1 + (j + 1) * ω.period.toNat) (ω.period.toNat - ω.width - 1) -
      noTailWindow (oneTailOriginalRead H hH hNH false)
        (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1)) i i = 0
    rw [hDiag j hj i]
    unfold privateSelectedIncrement
    simp only [heq, sub_self]
    simp
  have hPair' : privateSelectedCount (unitSeat H ω.period.toNat ω.width) 0 +
      privateSelectedCount (unitSeat H ω.period.toNat ω.width) (span D - 1) =
      2 * unitPrivLen ω.period.toNat ω.width (mixedUnitStarts (rotate (ω.compose D))) := by
    rw [unit_seat_count, unit_seat_count]
    exact hPair
  have hdpos : 0 < ω.period.toNat - ω.width - 1 := by
    have := i.isLt
    omega
  have hcount := mixed_unit_count_excess hM hdpos
    (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
      (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1))
    (fun s q => noTailConnection (oneTailOriginalRead H hH hNH false) (s * ω.period.toNat) q 0 -
      noTailConnection (oneTailOriginalRead H hH hNH true) (s * ω.period.toNat) q 0) obs μ hBias0
    hUpper (unitSeat H ω.period.toNat ω.width) hDiag hChange _ hPair'
  have hμne : μ ≠ 0 := by
    intro h0
    apply hd0
    rw [hμ, h0]
    simp
  rcases lt_or_gt_of_ne hμne with hneg | hposμ
  · -- the last window carries the excess, and it is the first window of the reflected reading
    obtain ⟨-, -, hlast⟩ := hcount
    obtain ⟨hn, -⟩ := hlast hneg
    rw [unit_seat_count] at hn
    rw [← unit_rotate_window_count hH (M := span D) (by omega) hwp (by omega),
      unit_priv_len_eq_window _ (by omega)] at hn
    exact mixed_unit_window_excess_false hF hH hwhole hwp hL hdN hr hn
  · obtain ⟨-, hfirst, -⟩ := hcount
    obtain ⟨hn, -⟩ := hfirst hposμ
    rw [unit_seat_count] at hn
    have hnP := unit_priv_len_rotate hL
    have hFr := isConnectedSkew_rotate hF
    have hHr := isConnectedSkew_rotate hH
    have hLr : SourceStartLists (ω.period.toNat : ℤ) (ω.width : ℤ) 0
        (mixedUnitStarts (rotate (rotate (ω.compose D))))
        (mixedUnitStarts (rotate (ω.compose D))) := by
      rw [rotate_rotate]
      exact hL.symm
    refine mixed_unit_window_excess_false hFr hHr
      (by rw [cellSchur_rotate, cellSchur_rotate]; exact hwhole) hwp hLr
      (by rw [span_rotate]; exact hdN) ?_ ?_
    · rw [rotate_rotate, rotate_rotate]
      omega
    · rw [rotate_rotate, rotate_rotate, hnP]
      rw [unit_priv_len_eq_window H (by omega)] at hn
      exact hn

/-- **The source's window data from its three unit-specific relations.**  The strict order, the
positivity and the seat bounds of the unit starts are automatic: the starts are the sorted
positive least columns of the actual unit blocks, and a unit occupies one coordinate.  What
remains is the reflection of the first private windows and the two cap relations of the head
windows. -/
theorem mixed_unit_source_lists {F : Diagram} {p w : ℕ} (hwp : w < p)
    (hpriv : (mixedUnitStarts F).filter (fun x => decide ((w : ℤ) + 1 ≤ x ∧ x < (p : ℤ))) =
      mixedBirthReflect ((p : ℤ) + w - 0)
        ((mixedUnitStarts (rotate F)).filter
          (fun x => decide ((w : ℤ) + 1 ≤ x ∧ x < (p : ℤ)))))
    (hsufM : (mixedBirthReflect ((p : ℤ) + w - 0)
          ((mixedUnitStarts F).filter (fun x => decide ((p : ℤ) ≤ x ∧ x < (p : ℤ) + w + 1))) =
        0 :: (mixedUnitStarts (rotate F)).filter (fun x => decide (x < (w : ℤ) + 1))) ∨
      ∃ early : List ℤ, (mixedUnitStarts (rotate F)).filter (fun x => decide (x < (w : ℤ) + 1)) =
        early ++ mixedBirthReflect ((p : ℤ) + w - 0)
          ((mixedUnitStarts F).filter (fun x => decide ((p : ℤ) ≤ x ∧ x < (p : ℤ) + w + 1))))
    (hsufP : (mixedBirthReflect ((p : ℤ) + w - 0)
          ((mixedUnitStarts (rotate F)).filter
            (fun x => decide ((p : ℤ) ≤ x ∧ x < (p : ℤ) + w + 1))) =
        0 :: (mixedUnitStarts F).filter (fun x => decide (x < (w : ℤ) + 1))) ∨
      ∃ early : List ℤ, (mixedUnitStarts F).filter (fun x => decide (x < (w : ℤ) + 1)) =
        early ++ mixedBirthReflect ((p : ℤ) + w - 0)
          ((mixedUnitStarts (rotate F)).filter
            (fun x => decide ((p : ℤ) ≤ x ∧ x < (p : ℤ) + w + 1)))) :
    SourceStartLists (p : ℤ) (w : ℤ) 0 (mixedUnitStarts (rotate F)) (mixedUnitStarts F) := by
  have hpos (G : Diagram) : ∀ a ∈ mixedUnitStarts G, 1 ≤ a := fun a ha =>
    mixedUnitStarts_pos G a ha
  exact
    { hw0 := by positivity
      hwp := by omega
      sortedM := (Finset.sortedLT_sort _).pairwise
      sortedP := (Finset.sortedLT_sort _).pairwise
      posM := hpos _
      posP := hpos _
      seatM := fun a _ h => by omega
      seatP := fun a _ h => by omega
      priv := hpriv
      suffixM := hsufM
      suffixP := hsufP }

/-- **The exclusion at offset `0` for the cap log-gradient of the two actual caps.**
`mixed_unit_excluded_of_data` at the first-row gradient of the two `ofCut` caps: the integer unit
coordinate is the difference of the ranks of the caps (`capLogGradient_unit_of_pos_zero`), so the
hypothesis `hint` is discharged. -/
theorem mixed_unit_excluded_of_data_cap {N : ℕ} {ω : MarkedInner} {D H : Diagram}
    (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (hd₀ : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (d : Fin (ω.width + 1) → CohField)
    (hd : ∀ q, d q = capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard q)
    (hF : IsConnectedSkew (ω.compose D)) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hgrid : BalancedGridData ω D H hH hNH)
    (hlink : ∀ k, 0 < k → k < span D →
      noTailConnection (oneTailOriginalRead H hH hNH false) (k * ω.period.toNat) 0 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (k * ω.period.toNat) 0 0 =
        d ⟨0, by omega⟩)
    (hDiag : ∀ j, j + 1 < span D → ∀ i : Fin (ω.period.toNat - ω.width - 1),
      (noTailWindow (oneTailOriginalRead H hH hNH false)
            (ω.width + 1 + (j + 1) * ω.period.toNat) (ω.period.toNat - ω.width - 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1)) i i =
        ((privateSelectedIncrement (unitSeat H ω.period.toNat ω.width) j i : ℤ) : CohField))
    (hL : SourceStartLists (ω.period.toNat : ℤ) (ω.width : ℤ) 0
      (mixedUnitStarts (rotate (ω.compose D))) (mixedUnitStarts (ω.compose D)))
    (hr : unitCapLen ω.width (mixedUnitStarts (rotate H)) + unitCapLen ω.width (mixedUnitStarts H) =
      unitCapLen ω.width (mixedUnitStarts (rotate (ω.compose D))) +
        unitCapLen ω.width (mixedUnitStarts (ω.compose D)))
    (hPair : windowListCount (mixedUnitStarts H) (ω.width + 1 + 0 * ω.period.toNat)
        (ω.period.toNat - ω.width - 1) +
      windowListCount (mixedUnitStarts H) (ω.width + 1 + (span D - 1) * ω.period.toNat)
        (ω.period.toNat - ω.width - 1) =
      2 * unitPrivLen ω.period.toNat ω.width (mixedUnitStarts (rotate (ω.compose D)))) :
    MixedUnitExcluded ω D H hH hNH d := by
  refine mixed_unit_excluded_of_data hH hNH d hF hwhole hgrid ?_ hlink hDiag hL hr hPair
  intro hpos
  have h := capLogGradient_unit_of_pos_zero (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
    (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard (fun q hq => by
      rw [← hd]; exact hpos q.val (by omega) hq)
  have key : ∀ (x y : ℕ) (z : CohField), z = (x : CohField) - y → ∃ μ : ℤ, z = μ :=
    fun x y z hz => ⟨(x : ℤ) - y, by rw [hz]; push_cast; ring⟩
  exact key _ _ _ ((hd ⟨0, by omega⟩).trans h)

end SkewRestorationBash
