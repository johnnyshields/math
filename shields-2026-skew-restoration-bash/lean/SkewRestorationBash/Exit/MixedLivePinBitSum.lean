/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqCapBitSum
import SkewRestorationBash.Exit.MixedMateHeadsLive
import SkewRestorationBash.Exit.MixedMateHeadsTurnedLive

/-!
# The bits of the two readings at a live pin corner sum to two

At a window `[a, a + w]` between square cuts of four reads `R₁ R₂ R_f R_t` with
`Q_{R₁} + Q_{R₂} = Q_{R_f} + Q_{R_t}`, if both `R_f` and `R_t` carry a placed copy of a connected
prime of span `w` at the corner `(a, a + w)`, then `R₁` and `R₂` carry it as well: the residues of
the corner entries at the selected coordinate of the prime add up on both sides
(`pair_corner_bit_sum`).  For the source of a mixed (c) chart all of whose interior steps are live
both source reads carry the mark itself at every interior pin, so the two readings of any mate have
the bit `1` at every interior pin corner (`mixed_live_pin_bit_sum`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
-- The proof assembles four corner entries and their residues in one context.
/-- **The bits of two reads that sum to two reads sum to the bits of the two reads.**  The
corner `(a, a + w)` of a window between square cuts, for a prime of span `w`. -/
theorem pair_corner_bit_sum {N w a : ℕ} (R₁ R₂ Rf Rt : NoTailRead N)
    (hR₁ : IsConnectedSkew R₁.diagram) (hR₂ : IsConnectedSkew R₂.diagram)
    (hEq : R₁.Q + R₂.Q = Rf.Q + Rt.Q)
    (hfit : a + (w + 1) ≤ N + 1) (ha : 0 < a)
    (c₀₁ : HasPhysicalSquareCutBefore R₁.diagram a)
    (c₁₁ : HasPhysicalSquareCutBefore R₁.diagram (a + (w + 1)))
    (c₀₂ : HasPhysicalSquareCutBefore R₂.diagram a)
    (c₁₂ : HasPhysicalSquareCutBefore R₂.diagram (a + (w + 1)))
    (c₀f : HasPhysicalSquareCutBefore Rf.diagram a)
    (c₁f : HasPhysicalSquareCutBefore Rf.diagram (a + (w + 1)))
    (c₀t : HasPhysicalSquareCutBefore Rt.diagram a)
    (c₁t : HasPhysicalSquareCutBefore Rt.diagram (a + (w + 1)))
    (hRf : IsConnectedSkew Rf.diagram) (hRt : IsConnectedSkew Rt.diagram)
    (U : Diagram) (hU : IsConnectedSkew U) (hspan : span U = w)
    (h1 : a < N + 1) (h2 : a + w < N + 1)
    (hpf : OrdinaryPlacedPrivatePrime Rf ⟨a, h1⟩ ⟨a + w, h2⟩ (CornerGluing.cellSchur U hU.1))
    (hpt : OrdinaryPlacedPrivatePrime Rt ⟨a, h1⟩ ⟨a + w, h2⟩ (CornerGluing.cellSchur U hU.1)) :
    placedBit R₁ ⟨a, h1⟩ ⟨a + w, h2⟩ (CornerGluing.cellSchur U hU.1) +
      placedBit R₂ ⟨a, h1⟩ ⟨a + w, h2⟩ (CornerGluing.cellSchur U hU.1) = 2 := by
  classical
  have hdw : w < w + 1 := Nat.lt_succ_self w
  have hrow : ∀ b : Fin (w + 1), w < b.val → ∀ R : NoTailRead N,
      noTailWindow R a (w + 1) 0 b = 0 := fun b hb _ => absurd hb (by have := b.isLt; omega)
  have corner : ∀ (R : NoTailRead N) (c₀ : HasPhysicalSquareCutBefore R.diagram a)
      (c₁ : HasPhysicalSquareCutBefore R.diagram (a + (w + 1))),
      R.Q ⟨a, h1⟩ ⟨a + w, h2⟩ = ordinaryPrivateRaw R ⟨a, h1⟩ ⟨a + w, h2⟩ := by
    intro R c₀ c₁
    have h := band_first_row_entry_eq_raw R hfit c₀ c₁ hdw (hrow · · R)
    rw [noTailWindow_apply' R hfit 0 ⟨w, hdw⟩] at h
    have e1 : strideWindow hfit 0 = ⟨a, h1⟩ := Fin.ext (by simp [strideWindow])
    have e2 : strideWindow hfit ⟨w, hdw⟩ = ⟨a + w, h2⟩ := Fin.ext (by simp [strideWindow])
    rw [e1, e2] at h
    exact h
  have hsum : ordinaryPrivateRaw R₁ ⟨a, h1⟩ ⟨a + w, h2⟩ + ordinaryPrivateRaw R₂ ⟨a, h1⟩ ⟨a + w, h2⟩ =
      ordinaryPrivateRaw Rf ⟨a, h1⟩ ⟨a + w, h2⟩ + ordinaryPrivateRaw Rt ⟨a, h1⟩ ⟨a + w, h2⟩ := by
    rw [← corner R₁ c₀₁ c₁₁, ← corner R₂ c₀₂ c₁₂, ← corner Rf c₀f c₁f, ← corner Rt c₀t c₁t]
    have := congrFun (congrFun hEq ⟨a, h1⟩) ⟨a + w, h2⟩
    simpa only [Matrix.add_apply] using this
  let cU : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  have hspan' : CornerGluing.span U = w := hspan
  have hinj := private_physical_local_injective cU
  have hij : (⟨a + w, h2⟩ : Fin (N + 1)).val = (⟨a, h1⟩ : Fin (N + 1)).val + CornerGluing.span U := by
    simp [hspan']
  obtain ⟨z₁, hz₁, hr₁⟩ := ordinary_private_raw_span_residue cU R₁ hR₁ ⟨a, h1⟩ ⟨a + w, h2⟩ ha hij
  obtain ⟨z₂, hz₂, hr₂⟩ := ordinary_private_raw_span_residue cU R₂ hR₂ ⟨a, h1⟩ ⟨a + w, h2⟩ ha hij
  obtain ⟨zf, hzf, hrf⟩ := ordinary_private_raw_span_residue cU Rf hRf ⟨a, h1⟩ ⟨a + w, h2⟩ ha hij
  obtain ⟨zt, hzt, hrt⟩ := ordinary_private_raw_span_residue cU Rt hRt ⟨a, h1⟩ ⟨a + w, h2⟩ ha hij
  have hz : z₁ + z₂ = zf + zt := by
    apply hinj
    rw [map_add, map_add, hz₁, hz₂, hzf, hzt, ← mul_add, ← mul_add, hsum]
  have hres := congrArg cU.regularResidue hz
  rw [map_add, map_add, hr₁, hr₂, hrf, hrt, if_pos hpf, if_pos hpt] at hres
  unfold placedBit
  have hq : ∀ (P : Prop) [Decidable P],
      ((if P then -1 else 0 : OtherField cU.top)) =
        -(((if P then 1 else 0 : ℤ)) : OtherField cU.top) := by
    intro P _
    split_ifs <;> simp
  rw [hq, hq] at hres
  have hcast : ((((if OrdinaryPlacedPrivatePrime R₁ ⟨a, h1⟩ ⟨a + w, h2⟩
        (CornerGluing.cellSchur U hU.1) then 1 else 0 : ℤ) +
      (if OrdinaryPlacedPrivatePrime R₂ ⟨a, h1⟩ ⟨a + w, h2⟩
        (CornerGluing.cellSchur U hU.1) then 1 else 0 : ℤ) : ℤ)) : OtherField cU.top) =
      ((2 : ℤ) : OtherField cU.top) := by
    rw [Int.cast_add, show ((2 : ℤ) : OtherField cU.top) = 1 + 1 by norm_num]
    linear_combination -hres
  exact_mod_cast hcast


set_option maxHeartbeats 6400000 in
-- The proof assembles the pin words of four reads, their cuts and the pair identity.
/-- **At a live interior pin both readings of the mate carry the mark's prime at the corner.**
For a mixed (c) chart all of whose interior steps at the pins `j` and `M - j` are live, the bits
of the two readings of a mate with the same Schur function, at the corner `(jp, jp + w)`, sum to
two. -/
theorem mixed_live_pin_bit_sum {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hbit' : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = true)
    (h1 : j * χ.ω.period.toNat < N + 1)
    (h2 : j * χ.ω.period.toNat + χ.ω.width < N + 1) :
    placedBit (oneTailOriginalRead H hH hNH false) ⟨j * χ.ω.period.toNat, h1⟩
        ⟨j * χ.ω.period.toNat + χ.ω.width, h2⟩ (cellSchur χ.ω.W) +
      placedBit (oneTailOriginalRead H hH hNH true) ⟨j * χ.ω.period.toNat, h1⟩
        ⟨j * χ.ω.period.toNat + χ.ω.width, h2⟩ (cellSchur χ.ω.W) = 2 := by
  classical
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD := hχ.1.1
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hwz : span χ.ω.W = w := rfl
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hpos : 0 < p := by omega
  have hfit : j * p + (w + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  -- the words of the source at a live pin
  have pinW : ∀ j', 0 < j' → j' < M → ordinarySourceLiveBit χ.D (j' : ℤ) = true → ∀ k : ℕ,
      k ≤ w →
      Xw (χ.ω.compose χ.D) ((j' * p + k : ℕ) : ℤ) = Xw χ.ω.W k ∧
        Yw (χ.ω.compose χ.D) ((j' * p + k : ℕ) : ℤ) = Yw χ.ω.W k := by
    intro j' hj0 hjl hb k hk
    have hp' := mixed_c_source_pin_words hχ hW hc hph hjl.le hk
    have hXD : Xw χ.D (j' : ℤ) = 1 := by
      unfold ordinarySourceLiveBit at hb
      have h := Xw_bit hD (by positivity : (0 : ℤ) ≤ j') (by exact_mod_cast hjl.le)
      rcases h with h | h
      · simp [h] at hb
      · exact h
    have hYD : Yw χ.D (j' : ℤ) = 1 := by rw [ribbon_Yw_eq_Xw hD hI hj0 hjl]; exact hXD
    refine ⟨?_, hp'.2⟩
    rw [hp'.1]
    by_cases hks : (k : ℤ) = s
    · rw [if_pos hks, hXD, hks, hXs]
    · rw [if_neg hks]
      by_cases hkt : (k : ℤ) = t
      · rw [if_pos hkt, hkt, hXt, hYD]; norm_num
      · rw [if_neg hkt]
  have grid : ∀ τ : Bool, OrdinaryRibbonGridCuts (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF τ).diagram
      M p w := by
    intro τ; cases τ
    · exact cF
    · exact cFr
  have gridH : ∀ τ : Bool, OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH τ).diagram M p w := by
    intro τ; cases τ
    · exact cH
    · exact cHr
  have c₀ : ∀ (R : NoTailRead N), OrdinaryRibbonGridCuts R.diagram M p w →
      HasPhysicalSquareCutBefore R.diagram (j * p) := fun R g => g.1 j hj hjM.le
  have c₁ : ∀ (R : NoTailRead N), OrdinaryRibbonGridCuts R.diagram M p w →
      HasPhysicalSquareCutBefore R.diagram (j * p + (w + 1)) := fun R g => by
    have := g.2 j hjM
    rwa [show j * p + w + 1 = j * p + (w + 1) by omega] at this
  have hRc : ∀ τ : Bool, IsConnectedSkew (oneTailOriginalRead H hH hNH τ).diagram := by
    intro τ; cases τ
    · simpa [oneTailOriginalRead] using hH
    · simpa [oneTailOriginalRead] using isConnectedSkew_rotate hH
  have hFc : ∀ τ : Bool, IsConnectedSkew (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF τ).diagram := by
    intro τ; cases τ
    · simpa [oneTailOriginalRead] using hF
    · simpa [oneTailOriginalRead] using isConnectedSkew_rotate hF
  have hEq := no_tail_q_pair hF hH hs (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
    (oneTailOriginalRead H hH hNH false).top (oneTailOriginalRead H hH hNH true).top
  have hπ : cellSchur χ.ω.W = CornerGluing.cellSchur χ.ω.W hWc.1 :=
    SkewRibbonPeriod.cellSchur_eq_corner hWc
  -- the forward source read carries the mark
  have hpf : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨j * p, h1⟩ ⟨j * p + w, h2⟩ (CornerGluing.cellSchur χ.ω.W hWc.1) := by
    refine ⟨χ.ω.W, hWc, hπ, by simp [hwz], c₀ _ (grid false), ?_, fun k hk => ?_⟩
    · have := (grid false).2 j hjM
      simpa using this
    · exact pinW j hj hjM hbit k (by rw [hwz] at hk; exact hk)
  -- the turned source read carries the half-turn of the mark
  have hpt : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      ⟨j * p, h1⟩ ⟨j * p + w, h2⟩ (CornerGluing.cellSchur χ.ω.W hWc.1) := by
    refine ⟨rotate χ.ω.W, isConnectedSkew_rotate hWc, (cellSchur_rotate χ.ω.W).trans hπ,
      by simp [span_rotate, hwz], c₀ _ (grid true), ?_, fun k hk => ?_⟩
    · have := (grid true).2 j hjM
      simpa using this
    · rw [span_rotate, hwz] at hk
      have hkz : (k : ℤ) ≤ (span (χ.ω.compose χ.D) : ℤ) := by
        have : (k : ℤ) ≤ w := by exact_mod_cast hk
        have : (w : ℤ) ≤ span (χ.ω.compose χ.D) := by rw [hFspan]; push_cast; nlinarith [Nat.zero_le (M * p)]
        omega
      have hpin := pinW (M - j) (by omega) (by omega) hbit' (w - k) (by omega)
      have hMj : M * p = (M - j) * p + j * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hjM.le]
      have hpos' : ((span (χ.ω.compose χ.D) : ℕ) : ℤ) - ((j * p + k : ℕ) : ℤ) =
          (((M - j) * p + (w - k) : ℕ) : ℤ) := by
        have h : span (χ.ω.compose χ.D) = (M - j) * p + (w - k) + (j * p + k) := by omega
        have h' : ((span (χ.ω.compose χ.D) : ℕ) : ℤ) =
            (((M - j) * p + (w - k) : ℕ) : ℤ) + ((j * p + k : ℕ) : ℤ) := by exact_mod_cast h
        linarith
      have hspanW : (span χ.ω.W : ℤ) = w := by rw [hwz]
      refine ⟨?_, ?_⟩
      · change Xw (rotate (χ.ω.compose χ.D)) _ = Xw (rotate χ.ω.W) k
        rw [Xw_rotate_eq hF (by positivity) (by
            have : ((j * p + k : ℕ) : ℤ) ≤ (span (χ.ω.compose χ.D) : ℤ) := by
              have h : span (χ.ω.compose χ.D) = (M - j) * p + (w - k) + (j * p + k) := by omega
              omega
            exact this),
          Xw_rotate_eq hWc (by positivity) (by rw [hspanW]; exact_mod_cast hk), hpos', hspanW]
        have := hpin.2
        rw [show ((w - k : ℕ) : ℤ) = (w : ℤ) - k by push_cast [Nat.cast_sub hk]; ring] at this
        exact this
      · change Yw (rotate (χ.ω.compose χ.D)) _ = Yw (rotate χ.ω.W) k
        rw [Yw_rotate_eq hF (by positivity) (by
            have : ((j * p + k : ℕ) : ℤ) ≤ (span (χ.ω.compose χ.D) : ℤ) := by
              have h : span (χ.ω.compose χ.D) = (M - j) * p + (w - k) + (j * p + k) := by omega
              omega
            exact this),
          Yw_rotate_eq hWc (by positivity) (by rw [hspanW]; exact_mod_cast hk), hpos', hspanW]
        have := hpin.1
        rw [show ((w - k : ℕ) : ℤ) = (w : ℤ) - k by push_cast [Nat.cast_sub hk]; ring] at this
        exact this
  have h := pair_corner_bit_sum (a := j * p) (w := w)
    (oneTailOriginalRead H hH hNH false) (oneTailOriginalRead H hH hNH true)
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
    (hRc false) (hRc true) hEq hfit (Nat.mul_pos hj hpos)
    (c₀ _ (gridH false)) (c₁ _ (gridH false)) (c₀ _ (gridH true)) (c₁ _ (gridH true))
    (c₀ _ (grid false)) (c₁ _ (grid false)) (c₀ _ (grid true)) (c₁ _ (grid true))
    (hFc false) (hFc true) χ.ω.W hWc hwz h1 h2 hpf hpt
  rw [hπ]
  exact h

end SkewRestorationBash
