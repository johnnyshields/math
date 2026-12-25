/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CanonicalUnionMasks.lean (cited tensor)
import SkewRestorationTensor.ActualContinuationMasks
import SkewRestorationTensor.RiseJoin

/-!
# The repeated union of the actual neutral masks

The mask construction preceding `lem:starts`. Only the restored slot on the appropriate side
is added before reducing the masks. The tested output rows are complemented before taking
images, so an occupied output from any lift supplies that residue.
-/

namespace SkewRestorationTensor
namespace CanonicalUnionMasks

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Words PowerSeries

variable {p c : ℕ}

/-- The actual allowed input phases, including the restored slot if it is an input. -/
def inputSeats : AnyStrip LambdaField p jtSeries → Finset (Fin p)
  | .inp S => insert S.s S.C
  | .out S => S.C

/-- The actual allowed output phases, including the restored slot if it is an output. -/
def outputSeats : AnyStrip LambdaField p jtSeries → Finset (Fin p)
  | .inp S => S.Iᶜ
  | .out S => insert S.r S.Iᶜ

/-- Reduce an occupied phase set modulo `c`, taking a union rather than an intersection
of the supplying phases. -/
def reduceMask (hc : 0 < c) (seats : Finset (Fin p)) (i : Fin c) : Bool :=
  decide (i ∈ seats.image fun j ↦ (⟨j.val % c, Nat.mod_lt _ hc⟩ : Fin c))

/-- The output label in the repeated union, in the convention of `RiseJoin.ObeysUnion`. -/
def unionX (hc : 0 < c) (S : AnyStrip LambdaField p jtSeries) : Fin c → Bool :=
  reduceMask hc (outputSeats S)

/-- The input label in the repeated union, in the convention of `RiseJoin.ObeysUnion`. -/
def unionY (hc : 0 < c) (S : AnyStrip LambdaField p jtSeries) : Fin c → Bool :=
  reduceMask hc (inputSeats S)

/-- A reduced slot is occupied exactly when a phase of the actual mask supplies it. -/
theorem reduceMask_eq_true {hc : 0 < c} {seats : Finset (Fin p)} {i : Fin c} :
    reduceMask hc seats i = true ↔ ∃ j ∈ seats, j.val % c = i.val := by
  simp [reduceMask, Fin.ext_iff]

private theorem input_zero_of_not_mem (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (n : ℕ) (hn : (⟨n % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ inputSeats S) :
    coeff n (PowerSeries.C S.a * S.û) = 0 := by
  cases S with
  | inp T =>
    let i : Fin p := ⟨n % p, Nat.mod_lt _ hp⟩
    have h : i ≠ T.s ∧ i ∉ T.C := by
      simpa only [inputSeats, Finset.mem_insert, not_or] using hn
    have e := (cyclic_input_masks T.hL T.s).1 _ h.2
    rw [ite_eq_right h.1] at e
    have hz := coeff_eq_zero_of_phase_zero n e
    change coeff n (PowerSeries.C T.a * T.û) = 0
    rw [coeff_C_mul, show coeff n T.û = 0 from hz, mul_zero]
  | out T =>
    have e := (cyclic_output_masks T.hL T.r).1 _ hn
    have hz := coeff_eq_zero_of_phase_zero n e
    change coeff n (PowerSeries.C T.a * T.û) = 0
    rw [coeff_C_mul, show coeff n T.û = 0 from hz, mul_zero]

private theorem output_zero_of_not_mem (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (n : ℕ) (hn : (⟨n % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ outputSeats S) :
    coeff n (jtSeries * (PowerSeries.C S.a * S.û)) = 0 := by
  rw [show jtSeries * (PowerSeries.C S.a * S.û) =
    PowerSeries.C S.a * (jtSeries * S.û) by ring, coeff_C_mul]
  cases S with
  | inp T =>
    have hI : (⟨n % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ T.I := by
      simpa [outputSeats] using hn
    have e := (cyclic_input_masks T.hL T.s).2 _ hI
    change T.a * coeff n (jtSeries * T.û) = 0
    rw [show coeff n (jtSeries * T.û) = 0 from coeff_eq_zero_of_phase_zero n e, mul_zero]
  | out T =>
    let i : Fin p := ⟨n % p, Nat.mod_lt _ hp⟩
    have h : i ≠ T.r ∧ i ∉ T.Iᶜ := by
      simpa only [outputSeats, Finset.mem_insert, not_or] using hn
    have hI : (⟨n % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ T.I := by simpa using h.2
    have e := (cyclic_output_masks T.hL T.r).2 _ hI
    rw [ite_eq_right h.1] at e
    change T.a * coeff n (jtSeries * T.û) = 0
    rw [show coeff n (jtSeries * T.û) = 0 from coeff_eq_zero_of_phase_zero n e, mul_zero]

/-- Both actual neutral signals obey the repeated union in every degree, not just on the
physical comparison board. -/
theorem obeys_canonical_union (hp : 0 < p) (hc : 0 < c) (hcp : c ∣ p)
    (S : AnyStrip LambdaField p jtSeries) :
    RiseJoin.ObeysUnion hc (unionX hc S) (unionY hc S) jtSeries (PowerSeries.C S.a * S.û) := by
  constructor
  · intro n hn
    apply input_zero_of_not_mem hp S n
    intro hs
    have he : unionY hc S ⟨n % c, Nat.mod_lt _ hc⟩ = true :=
      reduceMask_eq_true.mpr ⟨⟨n % p, Nat.mod_lt _ hp⟩, hs, Nat.mod_mod_of_dvd n hcp⟩
    rw [hn] at he
    contradiction
  · intro n hn
    apply output_zero_of_not_mem hp S n
    intro hs
    have he : unionX hc S ⟨n % c, Nat.mod_lt _ hc⟩ = true :=
      reduceMask_eq_true.mpr ⟨⟨n % p, Nat.mod_lt _ hp⟩, hs, Nat.mod_mod_of_dvd n hcp⟩
    rw [hn] at he
    contradiction

/-- Both signals have their actual unit coefficient at the origin. No extra origin label
has been inserted to arrange this. -/
theorem canonical_signal_origin (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    constantCoeff (PowerSeries.C S.a * S.û) = 1 ∧
      constantCoeff (jtSeries * (PowerSeries.C S.a * S.û)) = 1 := by
  have h : constantCoeff (PowerSeries.C S.a * S.û) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_C_mul, ← S.U_eq hp 0 (by omega),
      coeff_zero_eq_constantCoeff]
    cases S with
    | inp T => exact constantCoeff_unitU _ _ (T.hLf.row_eq_zero 0 T.h0)
    | out T => exact constantCoeff_unitU _ _ (T.hLf.row_eq_zero 0 T.h0)
  exact ⟨h, by simp [constantCoeff_jtSeries, h]⟩

/-- The support of the physical closed word in the first ambient period is covered by
the neutral phase selections and their actual restored phase. -/
def CoversFirstPeriod (B : Diagram) (S : AnyStrip LambdaField p jtSeries) : Prop :=
  (∀ i : Fin p, wordX B i.val = 0 → i ∈ outputSeats S) ∧
    (∀ i : Fin p, wordY B i.val = 1 → i ∈ inputSeats S)

private theorem phase_at_val (hp : 0 < p) (i : Fin p) :
    (⟨i.val % p, Nat.mod_lt _ hp⟩ : Fin p) = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- For two realizations with the actual neutral selections and the same proper signal,
the restored input and output phases are the same. This compares the actual nonzero
restored coefficient on its own side, not just the number of occupied phases. -/
private theorem restored_masks_eq {n : ℕ} (hp : 0 < p) (P : Profile n)
    (S T : AnyStrip LambdaField p jtSeries)
    (hS : IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC P p) (neutralI P p))
    (hT : IsPaddedInverse (phaseMat p jtSeries) T.L (neutralC P p) (neutralI P p))
    (hSU : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (hTU : T.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) :
    inputSeats S = inputSeats T ∧ outputSeats S = outputSeats T := by
  have hcols (U : AnyStrip LambdaField p jtSeries) : stripPhaseCols U ⊆ inputSeats U := by
    cases U <;> simp [stripPhaseCols, inputSeats]
  have hrows (U : AnyStrip LambdaField p jtSeries) : (stripPhaseRows U)ᶜ ⊆ outputSeats U := by
    cases U <;> simp [stripPhaseRows, outputSeats]
  have incl (A D : AnyStrip LambdaField p jtSeries)
      (hA : IsPaddedInverse (phaseMat p jtSeries) A.L (neutralC P p) (neutralI P p))
      (hD : IsPaddedInverse (phaseMat p jtSeries) D.L (neutralC P p) (neutralI P p))
      (hAU : A.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (hDU : D.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) :
      inputSeats A ⊆ inputSeats D ∧ outputSeats A ⊆ outputSeats D := by
    have hAm := stripPhase_eq_neutral P A hA
    have hDm := stripPhase_eq_neutral P D hD
    have hC : stripPhaseCols A ⊆ inputSeats D := by rw [hAm.1, ← hDm.1]; exact hcols D
    have hI : (stripPhaseRows A)ᶜ ⊆ outputSeats D := by rw [hAm.2, ← hDm.2]; exact hrows D
    have hin (i : Fin p) : coeff i.val (PowerSeries.C A.a * A.û) =
        coeff i.val (PowerSeries.C D.a * D.û) :=
      (canonicalSignal_eq_proper_before P hp A hAU _ (by have := i.isLt; omega)).trans
        (canonicalSignal_eq_proper_before P hp D hDU _ (by have := i.isLt; omega)).symm
    have hout (i : Fin p) : coeff i.val (jtSeries * (PowerSeries.C A.a * A.û)) =
        coeff i.val (jtSeries * (PowerSeries.C D.a * D.û)) :=
      (canonicalOutput_eq_proper_before P hp A hAU _ (by have := i.isLt; omega)).trans
        (canonicalOutput_eq_proper_before P hp D hDU _ (by have := i.isLt; omega)).symm
    cases A with
    | inp U =>
      refine ⟨?_, hI⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · by_contra hn
        have hz := input_zero_of_not_mem hp D U.s.val (by simpa only [phase_at_val hp] using hn)
        have he := hin U.s
        change coeff U.s.val (PowerSeries.C U.a * U.û) = _ at he
        rw [coeff_C_mul, ← U.U_eq hp _ (by have := U.s.isLt; omega), hz] at he
        exact U.a_ne hp he
      · exact hC hi'
    | out U =>
      refine ⟨hC, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · by_contra hn
        have hz := output_zero_of_not_mem hp D U.r.val (by simpa only [phase_at_val hp] using hn)
        have hU := canonicalOutput_eq_proper_before P hp (.out U) hAU U.r.val
          (by have := U.r.isLt; omega)
        have he := hout U.r
        rw [hz, hU, ← hAU] at he
        exact U.a_ne hp he
      · exact hI hi'
  have e := incl S T hS hT hSU hTU
  have f := incl T S hT hS hTU hSU
  exact ⟨Finset.Subset.antisymm e.1 f.1, Finset.Subset.antisymm e.2 f.2⟩

/-- The first-period cover for the actual canonical strip of a supplied proper domino chart.
The word cases give a strip with the same proper signal and neutral selections; their
nonzero restored coefficients identify its augmented masks with those of the supplied strip. -/
theorem chart_covers_first_period {B : Diagram} {χ : Chart}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (houter : span χ.D = 2)
    (S : AnyStrip LambdaField p jtSeries)
    (hS : IsPaddedInverse (phaseMat p jtSeries) S.L
      (neutralC (cellProfile B).2 p) (neutralI (cellProfile B).2 p))
    (hSU : S.U = unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries) :
    CoversFirstPeriod B S := by
  let P := (cellProfile B).2
  have hp := (chart_numerics hper.symm hχ).2.1
  have hp₀ : 0 < p := by omega
  have hw := (chart_numerics hper.symm hχ).2.2.2.1
  have hN : span B = 2 * p + χ.ω.width := by
    simpa only [houter] using (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have hm : 2 * p ≤ Prof.span P := by
    change 2 * p ≤ Prof.span (cellProfile B).2
    rw [span_cellProfile hB, hN]
    omega
  have hvar := chart_at_most_two_slots hB hχ hch hper
  have hC (i : Fin p) : wordY B (p + i.val) = 1 → i ∈ neutralC P p := by
    rw [wordY_cellProfile hB]
    simp [neutralC, P]
  have hI (i : Fin p) : i ∈ neutralI P p → wordX B (p + i.val) = 1 := by
    rw [wordX_cellProfile hB]
    simp [neutralI, P]
  have enough (T : AnyStrip LambdaField p jtSeries)
      (hT : IsPaddedInverse (phaseMat p jtSeries) T.L (neutralC P p) (neutralI P p))
      (hTU : T.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (h : CoversFirstPeriod B T) : CoversFirstPeriod B S := by
    have e := restored_masks_eq hp₀ P T S hT hS hTU hSU
    exact ⟨fun i hi ↦ e.2 ▸ h.1 i hi, fun i hi ↦ e.1 ▸ h.2 i hi⟩
  rcases (domino_word_facts hB hp hw hN hvar).1 with
    ⟨s, hs, hY, hX, hseat, hzero⟩ | ⟨r, hr, hY, hX, hzero⟩
  · let j : Fin p := ⟨s, hs⟩
    let T := DominoStrip.ofWords P hp₀ hm S.L j hS
      (fun k hk hy h0 ↦ by rw [← wordY_cellProfile hB] at hy ⊢; exact hY k hk hy h0)
      (fun i hx ↦ by rw [← wordX_cellProfile hB] at hx ⊢; exact hX i.val i.isLt hx)
      (by rw [← wordY_cellProfile hB]; exact hseat)
      (by rw [← wordY_cellProfile hB]; exact hzero)
    apply enough (.inp T) hS rfl
    constructor
    · intro i hi
      change i ∈ (neutralI P p)ᶜ
      rw [Finset.mem_compl]
      intro h
      exact zero_ne_one (hi.symm.trans (hX i.val i.isLt (hI i h)))
    · intro i hi
      change i ∈ insert j (neutralC P p)
      apply Finset.mem_insert.mpr
      by_cases h0 : i.val = 0
      · rcases hzero with h | h
        · exact Or.inr (hC i (by simpa [h0] using h))
        · exact Or.inl (Fin.ext (h0.trans h.symm))
      · rcases hY i.val (by have := i.isLt; omega) hi h0 with h | h
        · exact Or.inr (hC i (by simpa [Nat.mod_eq_of_lt i.isLt] using h))
        · exact Or.inl (Fin.ext h)
  · let j : Fin p := ⟨r, hr⟩
    let T := DominoStripOut.ofWords P hp₀ hm S.L j hS
      (fun k hk hy h0 ↦ by rw [← wordY_cellProfile hB] at hy ⊢; exact hY k hk hy h0)
      (fun i hx hne ↦ by
        rw [← wordX_cellProfile hB] at hx ⊢
        exact hX i.val i.isLt hx (fun e ↦ hne (Fin.ext e)))
      (by rwa [← wordY_cellProfile hB])
    apply enough (.out T) hS rfl
    constructor
    · intro i hi
      change i ∈ insert j (neutralI P p)ᶜ
      apply Finset.mem_insert.mpr
      by_cases he : i = j
      · exact Or.inl he
      · refine Or.inr (Finset.mem_compl.mpr fun h ↦ ?_)
        exact zero_ne_one (hi.symm.trans
          (hX i.val i.isLt (hI i h) (fun e ↦ he (Fin.ext e))))
    · intro i hi
      change i ∈ neutralC P p
      apply hC
      by_cases h0 : i.val = 0
      · simpa [h0] using hzero
      · have h := hY i.val (by have := i.isLt; omega) hi h0
        simpa [Nat.mod_eq_of_lt i.isLt] using h

/-- The first `c` physical labels are included in the repeated union of the actual masks.
Each label is supplied by its original first-period position. -/
theorem covers_reduced_period {B : Diagram} {S : AnyStrip LambdaField p jtSeries}
    (hp : 0 < p) (hc : 0 < c) (hcp : c ∣ p) (h : CoversFirstPeriod B S) :
    (∀ i : Fin c, wordX B i.val = 0 → unionX hc S i = true) ∧
      (∀ i : Fin c, wordY B i.val = 1 → unionY hc S i = true) := by
  have hle := Nat.le_of_dvd hp hcp
  exact ⟨fun i hi ↦ reduceMask_eq_true.mpr
    ⟨⟨i.val, i.isLt.trans_le hle⟩, h.1 _ hi, Nat.mod_eq_of_lt i.isLt⟩,
    fun i hi ↦ reduceMask_eq_true.mpr
    ⟨⟨i.val, i.isLt.trans_le hle⟩, h.2 _ hi, Nat.mod_eq_of_lt i.isLt⟩⟩

/-- Both origin labels already occur after reduction, because both actual signals
have nonzero constant coefficient. -/
theorem canonical_union_origin (hp : 0 < p) (hc : 0 < c) (hcp : c ∣ p)
    (S : AnyStrip LambdaField p jtSeries) :
    unionX hc S ⟨0, hc⟩ = true ∧ unionY hc S ⟨0, hc⟩ = true := by
  have hs := canonical_signal_origin hp S
  have hu := obeys_canonical_union hp hc hcp S
  constructor
  · by_contra! h
    have hz := hu.2 0 (by simpa only [Nat.zero_mod] using Bool.eq_false_iff.mpr h)
    rw [coeff_zero_eq_constantCoeff, hs.2] at hz
    exact one_ne_zero hz
  · by_contra! h
    have hz := hu.1 0 (by simpa only [Nat.zero_mod] using Bool.eq_false_iff.mpr h)
    rw [coeff_zero_eq_constantCoeff, hs.1] at hz
    exact one_ne_zero hz

/-- The actual repeated union of a supplied proper domino chart has positive drift
and a permanent rise at the restored origin. No equality of the observed periods
or uniqueness of the rise is asserted here. -/
theorem chart_canonical_union_walk {B : Diagram} {χ : Chart}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (houter : span χ.D = 2)
    (S : AnyStrip LambdaField p jtSeries)
    (hS : IsPaddedInverse (phaseMat p jtSeries) S.L
      (neutralC (cellProfile B).2 p) (neutralI (cellProfile B).2 p))
    (hSU : S.U = unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries)
    (hc : 0 < c) (hcp : c ∣ p) :
    let X := unionX hc S
    let Y := unionY hc S
    let f := periodicHeight (unionStep X Y) c
    let R := periodPrefix (unionStep X Y) c
    DriftWalk f c R ∧ (∀ a, (permanentRisesIn f a c).card = R.toNat) ∧ LastRise f (f 0) 0 := by
  have hp : 0 < p := by have := (chart_numerics hper.symm hχ).2.1; omega
  have hcp' := Nat.le_of_dvd hp hcp
  have hN : span B = 2 * p + χ.ω.width := by
    simpa only [houter] using (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have cover := covers_reduced_period hp hc hcp
    (chart_covers_first_period hB hχ hch hper houter S hS hSU)
  exact permanent_rises_of_covered_word hB hc (by omega) (unionX hc S) (unionY hc S)
    cover.1 cover.2

end CanonicalUnionMasks
end SkewRestorationTensor
