/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteDuality
import SkewRestorationBash.Exit.LiveSiteEndsAll
import SkewRestorationBash.Exit.LiveSiteCompReadings
import SkewRestorationBash.OrdinaryBalancedEnergy

/-!
# The balanced consumer on the actual paths

The paths of the two-cap energy are the windows of the padded normalized wholes of the mate, of its
half-turn, of the source and of its half-turn.  Given the live-site windows of the source, the
corner entries of the mate, and the equality of the zero-reference sums, every hypothesis of the
nonspanning balanced consumer holds, and its conclusion is that the defect of the mate over its zero
reference vanishes on and above the diagonal.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Core

variable {w : ℕ}

/-- A reading of the raw matrix before the pole, mapped to the coherent field. -/
noncomputable abbrev lsMapped {α : markedCapLowerField w}
    (R : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α)) :
    OrdinaryBalancedReading (physicalRawMatrix (w + 1))
      (positiveRawEmbedding (ordinaryBalancedRaw w α)) :=
  R.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w)

theorem padPath_add {N : ℕ} (Q Q' : Matrix (Fin N) (Fin N) CohField) (p d j : ℕ) :
    padPath (Q + Q') p d j = padPath Q p d j + padPath Q' p d j := by
  unfold padPath
  split_ifs with h
  · rfl
  · simp

theorem padPath_sub {N : ℕ} (Q Q' : Matrix (Fin N) (Fin N) CohField) (p d j : ℕ) :
    padPath (Q - Q') p d j = padPath Q p d j - padPath Q' p d j := by
  unfold padPath
  split_ifs with h
  · rfl
  · simp


/-- The data of a pair of readings that turn into each other. -/
def ReadingPairData {α : markedCapLowerField w}
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α)) : Prop :=
  Ra.left = Rb.center ∧ Rb.left = Ra.center ∧
    ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse ∧
    ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse ∧
    ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse ∧
    ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse ∧
    (∀ n ≤ w, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0) ∧
    (∀ n ≤ w, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0)

section Upper

variable {n : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)

/-- **The nonspanning consumer on the actual paths.** -/
theorem live_site_upper_zero {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {M p : ℕ}
    (hNF : span F = n + 1) (hNH : span H = n + 1)
    (hFTop : (cellProfile F).2.xi 0 = Top) (hHTop : (cellProfile H).2.xi 0 = Top)
    (hN : n + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M) (hw0 : 0 < w)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (cF0 : HasPhysicalSquareCutBefore F (w + 1))
    (cFr0 : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (cH0 : HasPhysicalSquareCutBefore H (w + 1))
    (cHr0 : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (AF : OneTailActualCap F w) (AFr : OneTailActualCap (rotate F) w)
    (AH : OneTailActualCap H w) (AHr : OneTailActualCap (rotate H) w)
    {α : markedCapLowerField w}
    (Sa Sb Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hSa : Sa.cap = AF.physicalBoard) (hSb : Sb.cap = AFr.physicalBoard)
    (hRa : Ra.cap = AH.physicalBoard) (hRb : Rb.cap = AHr.physicalBoard)
    (hSag : Sa.gauge = ordinaryMarkedCapUnit F w cF0)
    (hSbg : Sb.gauge = ordinaryMarkedCapUnit (rotate F) w cFr0)
    (hRag : Ra.gauge = ordinaryMarkedCapUnit H w cH0)
    (hRbg : Rb.gauge = ordinaryMarkedCapUnit (rotate H) w cHr0)
    (hSP : ReadingPairData Sa Sb) (hRP : ReadingPairData Ra Rb)
    (hconv : ∀ m ≤ w,
      Shields.convCoeff
        (wholeCreationCoefficients (cellProfile F).2 (oneTailOriginalRead F hF hNF false).top)
        (wholeCreationCoefficients (cellProfile (rotate F)).2
          (oneTailOriginalRead F hF hNF true).top) m =
      Shields.convCoeff
        (wholeCreationCoefficients (cellProfile H).2 (oneTailOriginalRead H hH hNH false).top)
        (wholeCreationCoefficients (cellProfile (rotate H)).2
          (oneTailOriginalRead H hH hNH true).top) m)
    (ε : ℕ → CohField) (he0 : ε 0 = 0) (heM : ε M = 0)
    (hSrc : ∀ j, 0 < j → j < M →
      padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1) j =
          (lsMapped Sa).normalized (lsMapped Sa).zero.physicalInverse -
            ε j • ((positiveRawEmbedding (ordinaryBalancedRaw w α))⁻¹ •
              Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
                (coframeRow w (((lsMapped Sa).gauge : PowerSeries CohField) *
                  ((lsMapped Sb).gauge : PowerSeries CohField)))) ∧
        padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
            ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) j =
          (lsMapped Sb).normalized (lsMapped Sb).zero.physicalInverse -
            ε j • ((positiveRawEmbedding (ordinaryBalancedRaw w α))⁻¹ •
              Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
                (coframeRow w (((lsMapped Sa).gauge : PowerSeries CohField) *
                  ((lsMapped Sb).gauge : PowerSeries CohField)))))
    (hz : (lsMapped Ra).normalized (lsMapped Ra).zero.physicalInverse +
        (lsMapped Rb).normalized (lsMapped Rb).zero.physicalInverse =
      (lsMapped Sa).normalized (lsMapped Sa).zero.physicalInverse +
        (lsMapped Sb).normalized (lsMapped Sb).zero.physicalInverse)
    (hcor : ∀ j, 0 < j → j < M →
      padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j 0
          (Fin.last w) =
        (lsMapped Ra).normalized (lsMapped Ra).zero.physicalInverse 0 (Fin.last w) -
          ε j * (positiveRawEmbedding (ordinaryBalancedRaw w α))⁻¹)
    (hEdge : ∀ (q : Fin (w + 1)) j, j < M →
      let edge (Q : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField) :=
        pathEdge (ordinaryStrideShift CohField (w + 1) q.val)
          (balancedMarkedMultiplier (padPath Q p (w + 1) 1 *ᵥ Pi.single q 1))
          (padPath Q p (w + 1) j) (padPath Q p (w + 1) (j + 1))
      edge (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized +
        edge (paddedWholeCoframeCap (cellProfile H).2.rotate
          ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized =
      edge (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized +
        edge (paddedWholeCoframeCap (cellProfile F).2.rotate
          ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized)
    (hSelf : ∀ (v : ℕ) (_hv : v ≤ w) (ρ : CohField) j, j ≤ M →
      let T := ordinaryStrideShift CohField (w + 1) v -
        ρ • ordinaryStrideShift CohField (w + 1) w
      tracePair T T (padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j)
          (padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j) +
        tracePair T T (padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
            ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized p (w + 1) j)
          (padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
            ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized p (w + 1) j) =
      tracePair T T (padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1) j)
          (padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1) j) +
        tracePair T T (padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
            ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) j)
          (padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
            ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) j)) :
    (∀ j, 0 < j → j < M →
      padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
          ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized p (w + 1) j =
        (lsMapped Rb).normalized (lsMapped Rb).zero.physicalInverse -
          (padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j -
            (lsMapped Ra).normalized (lsMapped Ra).zero.physicalInverse +
            ε j • ((positiveRawEmbedding (ordinaryBalancedRaw w α))⁻¹ •
              Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
                (coframeRow w (((lsMapped Ra).gauge : PowerSeries CohField) *
                  ((lsMapped Rb).gauge : PowerSeries CohField))))) -
          ε j • ((positiveRawEmbedding (ordinaryBalancedRaw w α))⁻¹ •
            Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
              (coframeRow w (((lsMapped Ra).gauge : PowerSeries CohField) *
                ((lsMapped Rb).gauge : PowerSeries CohField))))) ∧
    ∀ j ≤ M, ∀ x y : Fin (w + 1), x ≤ y →
      (if 0 < j ∧ j < M then
        padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j -
          (lsMapped Ra).normalized (lsMapped Ra).zero.physicalInverse +
          ε j • ((positiveRawEmbedding (ordinaryBalancedRaw w α))⁻¹ •
            Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
              (coframeRow w (((lsMapped Ra).gauge : PowerSeries CohField) *
                ((lsMapped Rb).gauge : PowerSeries CohField))))
      else 0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) x y = 0 := by
  classical
  obtain ⟨hLeS, hLeoS, hLS, hZS, hLS', hZS', hqS, hqS'⟩ := hSP
  obtain ⟨hLeR, hLeoR, hLR, hZR, hLR', hZR', hqR, hqR'⟩ := hRP
  have hmp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hw : w < n + 1 := by omega
  have hχ'0 : positiveRawEmbedding (ordinaryBalancedRaw w α) ≠ 0 :=
    balancedRaw_embed_ne_zero hw0 α
  -- the ends of the paths
  obtain ⟨⟨hH0, hH0'⟩, ⟨hHM, hHM'⟩, ⟨hIR, hIR'⟩, ⟨hCR, hCR'⟩⟩ :=
    live_site_ends hH hw0 hNH hHTop hN hp hM cH cHr AH AHr cH0 cHr0 α Ra Rb hRa hRb hRag hRbg
      hLeR hLeoR hLR hZR hLR' hZR' hqR hqR'
  obtain ⟨⟨hF0, hF0'⟩, ⟨hFM, hFM'⟩, ⟨hIS, hIS'⟩, ⟨hCS, hCS'⟩⟩ :=
    live_site_ends hF hw0 hNF hFTop hN hp hM cF cFr AF AFr cF0 cFr0 α Sa Sb hSa hSb hSag hSbg
      hLeS hLeoS hLS hZS hLS' hZS' hqS hqS'
  obtain ⟨-, -, -, -, hψR, hψR'⟩ := mapped_reading_turn_correction hw0 Ra Rb hLeR hLeoR hLR hZR hLR'
    hZR' hqR hqR'
  obtain ⟨-, -, -, -, hψS, hψS'⟩ := mapped_reading_turn_correction hw0 Sa Sb hLeS hLeoS hLS hZS hLS'
    hZS' hqS hqS'
  obtain ⟨hCompR, hCompR'⟩ := mapped_reading_comp hw0 Ra Rb hLeR hLeoR hLR hZR hLR' hZR' hqR hqR'
  obtain ⟨hCompS, hCompS'⟩ := mapped_reading_comp hw0 Sa Sb hLeS hLeoS hLS hZS hLS' hZS' hqS hqS'
  -- the products of the gauges of the source and of the mate agree
  have hprod := gauge_product_coeff_eq hF hH hNF hNH hw cF0 cFr0 cH0 cHr0 Sa Sb Ra Rb hSag hSbg
    hRag hRbg hconv
  have hρ : coframeRow w (((lsMapped Sa).gauge : PowerSeries CohField) *
        ((lsMapped Sb).gauge : PowerSeries CohField)) =
      coframeRow w (((lsMapped Ra).gauge : PowerSeries CohField) *
        ((lsMapped Rb).gauge : PowerSeries CohField)) := by
    funext j
    exact hprod j.rev.val (Nat.lt_succ_iff.mp j.rev.isLt)
  have hψSR : ordinaryCapFrameTurn (lsMapped Sa).gauge (lsMapped Sb).gauge =
      ordinaryCapFrameTurn (lsMapped Ra).gauge (lsMapped Rb).gauge :=
    frame_turn_congr_prod fun i hi => by
      rw [Units.val_mul, Units.val_mul, mul_comm,
        mul_comm ((lsMapped Rb).gauge : PowerSeries CohField)]
      exact hprod i hi
  -- the ends and the identities of the readings, in the notation of the consumer
  have hSchur : (cellProfile F).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hpair := padded_whole_normalized_pair (cellProfile F).2 (cellProfile H).2 hFTop hHTop hSchur
  have hpp : ∀ j,
      padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j +
        padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
          ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized p (w + 1) j =
      padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1) j +
        padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
          ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) j := by
    intro j
    rw [← padPath_add, ← padPath_add, hpair]
  have hFMρ : padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1) M =
      (lsMapped Sa).normalized (lsMapped Sa).zero.physicalInverse -
        Matrix.vecMulVec ((lsMapped Sa).normalized (lsMapped Sa).zero.physicalInverse *ᵥ
          Pi.single (Fin.last w) 1)
          (coframeRow w (((lsMapped Sa).gauge : PowerSeries CohField) *
            ((lsMapped Sb).gauge : PowerSeries CohField))) := hFM
  have hFM'ρ : padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) M =
      (lsMapped Sb).normalized (lsMapped Sb).zero.physicalInverse -
        Matrix.vecMulVec ((lsMapped Sb).normalized (lsMapped Sb).zero.physicalInverse *ᵥ
          Pi.single (Fin.last w) 1)
          (coframeRow w (((lsMapped Sa).gauge : PowerSeries CohField) *
            ((lsMapped Sb).gauge : PowerSeries CohField))) := hFM'
  have hCSρ : Matrix.vecMulVec ((lsMapped Sa).normalized (lsMapped Sa).zero.physicalInverse *ᵥ
          Pi.single (Fin.last w) 1)
          (coframeRow w (((lsMapped Sa).gauge : PowerSeries CohField) *
            ((lsMapped Sb).gauge : PowerSeries CohField))) =
      ordinaryCapFrameTurn (lsMapped Sa).gauge (lsMapped Sb).gauge
        (Matrix.vecMulVec (Pi.single 0 1)
          ((Pi.single 0 1 : Fin (w + 1) → CohField) ᵥ*
            (lsMapped Sb).normalized (lsMapped Sb).zero.physicalInverse)) := hCS
  have hCS'ρ : Matrix.vecMulVec ((lsMapped Sb).normalized (lsMapped Sb).zero.physicalInverse *ᵥ
          Pi.single (Fin.last w) 1)
          (coframeRow w (((lsMapped Sa).gauge : PowerSeries CohField) *
            ((lsMapped Sb).gauge : PowerSeries CohField))) =
      ordinaryCapFrameTurn (lsMapped Sa).gauge (lsMapped Sb).gauge
        (Matrix.vecMulVec (Pi.single 0 1)
          ((Pi.single 0 1 : Fin (w + 1) → CohField) ᵥ*
            (lsMapped Sa).normalized (lsMapped Sa).zero.physicalInverse)) := hCS'
  rw [hρ] at hFMρ hFM'ρ hCSρ hCS'ρ hCompS hCompS'
  simp only [lsMapped] at *
  -- notation
  set χ' := positiveRawEmbedding (ordinaryBalancedRaw w α) with hχ'def
  set R := Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w) with hRdef
  set R' := Rb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w) with hR'def
  set S := Sa.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w) with hSdef
  set S' := Sb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w) with hS'def
  set ρ := coframeRow w ((R.gauge : PowerSeries CohField) * (R'.gauge : PowerSeries CohField))
    with hρdef
  set UR : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    χ'⁻¹ • Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) ρ with hURdef
  set Hp := padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) with hHp
  set Hp' := padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
    ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized p (w + 1) with hHp'
  set Fp := padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1)
    with hFp
  set Fp' := padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
    ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) with hFp'
  set ZR := R.normalized R.zero.physicalInverse with hZRdef
  set ZR' := R'.normalized R'.zero.physicalInverse with hZR'def
  set ZS := S.normalized S.zero.physicalInverse with hZSdef
  set ZS' := S'.normalized S'.zero.physicalInverse with hZS'def
  set ψ := ordinaryCapFrameTurn (w := w) R.gauge R'.gauge with hψdef
  rw [hρ] at hSrc
  simp only [← hχ'def] at hSrc hcor
  simp only [← hURdef] at hSrc
  have hε1 : (1 : ℕ) < M := by omega
  have hM1 : M - 1 + 1 = M := by omega
  have hM1' : M - (M - 1) = 1 := by omega
  -- the pole tensor
  have hUl : UR 0 (Fin.last w) = χ'⁻¹ := by
    have hρlast : ρ (Fin.last w) = 1 := by
      change PowerSeries.coeff (Fin.last w).rev.val
        ((R.gauge : PowerSeries CohField) * (R'.gauge : PowerSeries CohField)) = 1
      rw [Fin.rev_last, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_mul, R.unit_gauge, R'.unit_gauge, one_mul]
    simp [hURdef, Matrix.vecMulVec_apply, hρlast]
  have hψU : ψ UR = UR := by
    rw [hURdef, hψdef, frame_turn_smul]
    exact congrArg _ (frame_turn_pole R.gauge R'.gauge)
  -- the two bits at the ends of the reflection agree
  have hdualF := live_site_window_duality hF hNF hFTop hN hp hM cF cFr cF0 cFr0 Sa Sb hSag hSbg
    (j := M - 1) (Nat.sub_le M 1)
  rw [hM1'] at hdualF
  have hdualH := live_site_window_duality hH hNH hHTop hN hp hM cH cHr cH0 cHr0 Ra Rb hRag hRbg
    (j := M - 1) (Nat.sub_le M 1)
  rw [hM1'] at hdualH
  have hεeq : ε (M - 1) = ε 1 := by
    have h1 := hSrc (M - 1) (by omega) (by omega)
    have h2 := hSrc 1 (by omega) (by omega)
    have hd : ψ (Fp (M - 1)) = Fp' 1 := by rw [← hψSR]; exact hdualF
    rw [h1.1, h2.2] at hd
    have hsub : ψ (ZS - ε (M - 1) • UR) = ψ ZS - ε (M - 1) • ψ UR := by
      rw [hψdef, reading_frame_turn_sub, frame_turn_smul]
    rw [hsub, hψU, ← hψSR, hψS'] at hd
    have hv : (ε (M - 1) • UR) 0 (Fin.last w) = (ε 1 • UR) 0 (Fin.last w) := by
      have h3 : ε (M - 1) • UR = ε 1 • UR := sub_right_inj.mp hd
      rw [h3]
    rw [Matrix.smul_apply, Matrix.smul_apply, hUl, smul_eq_mul, smul_eq_mul] at hv
    exact mul_right_cancel₀ (inv_ne_zero hχ'0) hv
  let X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    fun j => if 0 < j ∧ j < M then Hp j - ZR + ε j • UR else 0
  have hXj : ∀ j, 0 < j → j < M → X j = Hp j - ZR + ε j • UR :=
    fun j hj hjM => if_pos ⟨hj, hjM⟩
  have hx0 : X 0 = 0 := if_neg (fun h => absurd h.1 (lt_irrefl 0))
  have hxM : X M = 0 := if_neg (fun h => absurd h.2 (lt_irrefl M))
  have hNat : ∀ j, 0 < j → j < M →
      Hp j = ZR + X j - ε j • UR ∧ Hp' j = ZR' - X j - ε j • UR ∧
        Fp j = ZS - ε j • UR ∧ Fp' j = ZS' - ε j • UR := by
    intro j hj hjM
    obtain ⟨hf, hf'⟩ := hSrc j hj hjM
    refine ⟨?_, ?_, hf, hf'⟩
    · rw [hXj j hj hjM]; abel
    · have h2 : Hp' j = Fp j + Fp' j - Hp j := by rw [← hpp j]; abel
      have hz' : ZS = ZR + ZR' - ZS' := by rw [hz]; abel
      rw [h2, hf, hf', hXj j hj hjM, hz']
      abel
  have hcorner : ∀ j ≤ M, X j 0 (Fin.last w) = 0 := by
    intro j hj
    by_cases h : 0 < j ∧ j < M
    · rw [hXj j h.1 h.2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, hUl,
        hcor j h.1 h.2, smul_eq_mul]
      ring
    · have h0 : X j = 0 := if_neg h
      rw [h0]
      rfl
  have hXM : X (M - 1) = -ψ (X 1) := by
    have hdualH' : ψ (Hp (M - 1)) = Hp' 1 := hdualH
    have hPQ : Hp (M - 1) = ψ (Hp' 1) := by
      rw [← hdualH']
      exact (frame_turn_frame_turn R.gauge R'.gauge _).symm
    obtain ⟨hP, -, -, -⟩ := hNat (M - 1) (by omega) (by omega)
    obtain ⟨-, hQ, -, -⟩ := hNat 1 (by omega) (by omega)
    rw [hεeq] at hP
    exact balanced_reflect_native_defect R.gauge R'.gauge χ' (ε 1) (Hp (M - 1)) (Hp' 1) ZR ZR'
      (X (M - 1)) (X 1) hP hQ hPQ hψR
  have hi : R.normalized R.cap.physicalInverse + R'.normalized R'.cap.physicalInverse =
      S.normalized S.cap.physicalInverse + S'.normalized S'.cap.physicalInverse := by
    rw [← hH0, ← hH0', ← hF0, ← hF0']
    exact hpp 0
  have key := ordinary_balanced_nonspanning_upper_of_exact_reads (M := M) hM χ' R R' S S'
    Hp Hp' Fp Fp' X ε hx0 hxM he0 heM hcorner
  refine ⟨fun j hj hjM => ?_, ?_⟩
  · have h := (hNat j hj hjM).2.1
    rw [hXj j hj hjM] at h
    exact h
  intro j hj x y hxy
  refine key hz hi ?_ ⟨hH0, hH0', hF0, hF0'⟩ ⟨hHM, hHM', hFMρ, hFM'ρ⟩ ⟨hCR, hCR', hCSρ, hCS'ρ⟩ hXM
    ⟨hCompR, hCompR', hCompS, hCompS'⟩ hNat hEdge ?_ j hj x y hxy
  · intro B hB
    rcases hB with rfl | rfl | rfl | rfl
    exacts [hIR, hIR', hIS, hIS']
  · intro v j hj
    exact hSelf v.val (Nat.lt_succ_iff.mp v.isLt) (ρ v) j hj

end Upper

end Core

end SkewRestorationBash
