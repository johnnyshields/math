/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedCapEdgePole
import SkewRestorationBash.Exit.MixedCapEdgeEnergy
import SkewRestorationBash.Exit.CapEdgeCeiling
import SkewRestorationBash.Exit.MixedCornerRegular

/-!
# The ceiling of the change from the cap window to the first band, mixed (c) forward owner

Mixed analog of `all_east_cap_edge_ceiling`: the change from the cap window to the first marked band
has no non-first-row entry at an offset at or above the owner span `d = w - c_f`, in either
reading.  Offsets above `d` vanish by the stationarity of the first band
(`mixed_band_stationary_above`),
and at offset `d` the strain obeys the energy identity (`cap_edge_energy_first_row`, with the
first-row source increments of `mixed_source_owner_data`) and the pole argument
(`mixed_cap_edge_pole_forward`, `edge_diag_strain_zero`).  The entry `(c_f, w)` is the premise
`hceil` of the cap-move inputs.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
/-- **The ceiling of the first-band change of the mixed (c) mate, forward owner.** -/
theorem mixed_cap_edge_ceiling_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (hexact : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1) :
    ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), 0 < i.val → i.val + (χ.ω.width - cf.val) ≤ j.val →
      (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1)) i j = 0 := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hpole' := mixed_cap_edge_pole_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst hlt hexact
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrd⟩ := mixed_source_owner_data hχ hW hc hI hph ht0 hF
    hNF hFTop hGr hAE hcut hcutr hcf hct htf hst hlt
  have hband := mixed_band_stationary_above hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have ha : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram (span χ.D) p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hcuts : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) ∧
        HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    intro D hD
    refine ⟨by simpa using (hGrid D hD).1 1 (by omega) (by omega), ?_, ?_⟩
    · have := (hGrid D hD).2 1 (by omega)
      rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
    · have := (hGrid D hD).2 0 (by omega)
      rwa [show 0 * p + w + 1 = w + 1 by omega] at this
  have cut0 : ∀ D : NoTailRead N, HasPhysicalSquareCutBefore D.diagram 0 := fun D i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have band0 : ∀ R : NoTailRead N, oneTailBand R p w 0 = noTailWindow R 0 (w + 1) := by
    intro R; simp [oneTailBand]
  have win : ∀ (R : NoTailRead N) (a : ℕ) (hb : a + (w + 1) ≤ N + 1),
      noTailWindow R a (w + 1) = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun R a hb => dite_eq_left hb
  have hd0 : 0 < w - cf.val := by omega
  have hdw : w - cf.val ≤ w := by omega
  -- upper cuts of the change, both readings
  have UC : ∀ (σ : Bool) (a b : Fin (w + 1)), a.val + (w - cf.val) < b.val →
      noTailWindow (h σ) p (w + 1) a b = noTailWindow (h σ) 0 (w + 1) a b := by
    intro σ a b hab
    have := hband σ a b (by
      have : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
      omega)
    rwa [band1, band0] at this
  -- the source increments
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  have hfitS1 : 1 * p + (w + 1) ≤ N + 1 := by omega
  have hfitS0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have sfP : noTailWindow (f false) p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (1 * p) w := by
    have := (band1 (f false)).symm.trans (padWin_eq_band_false hF hNF hFTop hfitS1).symm
    exact this
  have sf0 : noTailWindow (f false) 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_false hF hNF hFTop hfitS0).symm
  have stP : noTailWindow (f true) p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (1 * p) w :=
    (band1 (f true)).symm.trans (padWin_eq_band_true hF hNF hFTop hfitS1).symm
  have st0 : noTailWindow (f true) 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_true hF hNF hFTop hfitS0).symm
  have hSf : noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) r := by
    rw [sfP, sf0]; exact hrS
  have hSt : noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y := by
    rw [stP, st0]; exact hyS
  have hsF : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) i j = 0 := by
    intro i j hi
    rw [hSf]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi]
  have hsF0 : (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) 0
      ⟨w - cf.val, by omega⟩ = 0 := by
    rw [hSf]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
    exact hrd _ rfl
  have hsFa : ∀ j : Fin (w + 1), w - cf.val < j.val →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) 0 j = 0 := by
    intro j hj
    rw [hSf]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
    exact hrs j hj
  have hsT : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 := by
    intro i j hi
    rw [hSt]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi]
  have hcs : ∀ i j : Fin (w + 1), i.val + (w - cf.val) < j.val →
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 := by
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      rw [hSt]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
      exact hys j (by simpa using hij)
    · exact hsT i j hi
  have hZpair : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
      noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
    rw [win _ p ha, win _ p ha, win _ p ha, win _ p ha]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow ha) (strideWindow ha)) hEq
  have hIpair : noTailWindow (h false) 0 (w + 1) + noTailWindow (h true) 0 (w + 1) =
      noTailWindow (f false) 0 (w + 1) + noTailWindow (f true) 0 (w + 1) := by
    rw [win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow hfit0) (strideWindow hfit0)) hEq
  have hpair : (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) +
      (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) =
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) +
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) := by
    rw [sub_add_sub_comm, sub_add_sub_comm, hZpair, hIpair]
  have hdI : (⟨w - cf.val, by omega⟩ : Fin (w + 1)).val = w - cf.val := rfl
  have hIz : ∀ (σ : Bool) (b : Fin (w + 1)), noTailWindow (h σ) 0 (w + 1) 0 b = 0 := by
    intro σ b
    exact window_zero_first_row (h σ) hfit0 (by simpa using (hcuts _ (by cases σ <;> simp)).2.2) b
  have hIzs : ∀ b : Fin (w + 1), noTailWindow (f true) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f true) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  have htr := cap_edge_traces h f hEq hpos hd0 hdw ha hcuts
  dsimp only at htr
  obtain ⟨hE, hS1, hS0⟩ := htr
  have hen := cap_edge_energy_first_row (K := CohField) (w := w) (d := w - cf.val) hdw
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    (fun i j hij => by rw [Matrix.sub_apply, UC false i j hij, sub_self])
    (fun i j hij => by rw [Matrix.sub_apply, UC true i j hij, sub_self])
    hcs hsF hsF0 hsFa hsT hpair
    (hIz false _) (hIz true _) (hIzs _) hE hS1 hS0
  have hoff : ∀ k i : Fin (w + 1), k ≠ 0 →
      (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) k i +
        (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) k i = 0 := by
    intro k i hk
    have h1 := congrFun (congrFun hpair k) i
    simp only [Matrix.add_apply] at h1
    rw [h1, hsF k i hk, hsT k i hk, zero_add]
  have hUpper : ∀ σ : Bool, BalancedPrivateUpperCut (w - cf.val)
      (noTailWindow (h σ) p (w + 1) - noTailWindow (h σ) 0 (w + 1)) := by
    intro σ i j hij
    rw [Matrix.sub_apply, UC σ i j hij, sub_self]
  have hcutσ : ∀ σ : Bool, h σ ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)) := by
    intro σ; cases σ <;> simp
  have ef : ∀ σ : Bool, ∃ q : actualField, positiveRawEmbedding q =
      (noTailWindow (h σ) p (w + 1) - noTailWindow (h σ) 0 (w + 1)) 0 ⟨w - cf.val, by omega⟩ := by
    intro σ
    obtain ⟨Num, h1, -, -⟩ := window_entry_form (h σ) (B := w - cf.val) hfit0 ha (cut0 _)
      (by simpa using (hcuts _ (hcutσ σ)).2.2) (hcuts _ (hcutσ σ)).1 (hcuts _ (hcutσ σ)).2.1
      (hUpper σ) 0 ⟨w - cf.val, by omega⟩ (by simp)
    exact ⟨originalMap Num / originalMap (properJT (h σ)).det, h1.symm⟩
  have step : ∀ σ₀ : Bool,
      (∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP),
      (∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - cf.val, by omega⟩) ∨
        ∀ i k : Fin (w + 1), k.val = i.val + (w - cf.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k) →
      (∑ i : Fin (w + 1), ((ordinaryStrideShift CohField (w + 1) (w - cf.val) *
          (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1))) i i) ^ 2 =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
            ⟨w - cf.val, by omega⟩ *
          ∑ i : Fin (w + 1), (ordinaryStrideShift CohField (w + 1) (w - cf.val) *
            (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1))) i i) →
      ∀ i k : Fin (w + 1), i ≠ 0 → k.val = i.val + (w - cf.val) →
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k = 0 := by
    intro σ₀ hσ hid i k hi hik
    obtain ⟨q₀, hq₀⟩ := ef σ₀
    obtain ⟨q₁, hq₁⟩ := ef (!σ₀)
    have hcc : (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - cf.val, by omega⟩ =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) 0 ⟨w - cf.val, by omega⟩ -
          (noTailWindow (h (!σ₀)) p (w + 1) - noTailWindow (h (!σ₀)) 0 (w + 1)) 0
            ⟨w - cf.val, by omega⟩ := by
      simp only [Matrix.sub_apply, hIz]
      ring
    have hccA : positiveRawEmbedding (q₀ - q₁) =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - cf.val, by omega⟩ := by
      rw [map_sub, hq₀, hq₁, hcc]
    exact edge_diag_strain_zero (h σ₀) (B := w - cf.val) hfit0 ha (cut0 _)
      (by simpa using (hcuts _ (hcutσ σ₀)).2.2) (hcuts _ (hcutσ σ₀)).1 (hcuts _ (hcutσ σ₀)).2.1
      hd0 (by omega) (hUpper σ₀) _ (q₀ - q₁) hccA hid (by
        intro P hP cS
        rcases hσ P hP cS with ⟨z, hz'⟩ | hall
        · left
          refine ⟨z, positiveRawEmbedding.injective ?_⟩
          rw [hz', hccA]
        · right
          exact hall) i k hik
  obtain ⟨σ₀, hσ₀⟩ := hpole'
  have hx₀ : ∀ i k : Fin (w + 1), i ≠ 0 → k.val = i.val + (w - cf.val) →
      (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k = 0 := by
    cases σ₀
    · exact step false hσ₀ hen.1
    · exact step true hσ₀ hen.2
  intro σ i j hi hij
  by_cases hlt : i.val + (w - cf.val) < j.val
  · rw [Matrix.sub_apply, UC σ i j hlt, sub_self]
  · have hj : j.val = i.val + (w - cf.val) := by omega
    have hi0 : i ≠ 0 := fun h0 => by subst h0; simp at hi
    cases σ₀ <;> cases σ
    · exact hx₀ i j hi0 hj
    · have := hoff i j hi0
      rw [hx₀ i j hi0 hj, zero_add] at this
      exact this
    · have := hoff i j hi0
      rw [hx₀ i j hi0 hj, add_zero] at this
      exact this
    · exact hx₀ i j hi0 hj

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, forward owner, from the cap-head relation and the
rows `d < n ≤ c` alone.**  The ceiling `hceil` is derived from the energy identity of the
cap-to-first-band
edge (`mixed_cap_edge_ceiling_forward`); the premises are `hmid` (empty when the owner start is at
most `d`) and the cap-head relation `hCapHead`, which is not proved for the mixed source. -/
theorem mixed_c_cap_move_inputs_forward_of_cap_head_closed {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 3 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (hmid : (χ.ω.width - cf.val) < cf.val → CapDefectMid (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width cf.val (χ.ω.width - cf.val))
    (hCapHead : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) {a : ℤ}, 1 ≤ a → a ≤ χ.ω.width →
      (a ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2) ↔
        a + χ.ω.period.toNat ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2))) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      ∃ X Y L I R C : Finset ℤ, X.card = Y.card ∧
          (∀ i ∈ X, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (∀ i ∈ Y, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧
          (∀ i ∈ C, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (0 : ℤ) ∉ C ∧
          MixedCapDeletes X Y L I ∧
          MixedCapKeepsRows (mixedReflectFlags (χ.ω.width : ℤ) Y)
            (mixedReflectFlags (χ.ω.width : ℤ) X) R C ∧
          (∀ k, 0 ≤ height X Y k) ∧ (∀ k, 0 ≤ height L I k) ∧ (∀ k, 0 ≤ height R C k) ∧
          mixedFlagWeight L I + mixedFlagWeight R C =
            mixedFlagWeight X Y +
              mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) Y)
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ)) 
  
  
  
  := by
  classical
  have hexact := mixed_hexact_of_lists_forward hχ hW hI hF hNF hH hs hNH hcut hcutr hcf
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_forward hχ hW hI hph hF hNF hcut hcf U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 => hCapHead U hU hcN hwN hspanU hprime h1 h2))
  have hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 cf
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) cf (Fin.last χ.ω.width) :=
            by
    intro σ
    have h0 := mixed_cap_edge_ceiling_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut hcutr hcf hct htf hst hlt hexact σ cf (Fin.last χ.ω.width) hcf.pos
      (by simp only [Fin.val_last]; have := cf.isLt; omega)
    rw [Matrix.sub_apply, sub_eq_zero] at h0
    have e1 : oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 =
        noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) := by
      simp [oneTailBand]
    rw [e1]; exact h0
  exact mixed_c_cap_move_inputs_forward_of_cap_head hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hM3 hcut hcutr hcf hct htf hst hlt hceil hmid hCapHead

end SkewRestorationBash
