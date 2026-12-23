/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWeakLiftBuild
import SkewRestorationBash.Exit.RibbonLiveWindowDichotomy
import SkewRestorationBash.Exit.RibbonOrdinaryAsymEmbedRange
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHXBuildZm
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerRefl
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMateLiveIndep
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPairSum

/-!
# The weak lift of the mate's unknown heads

At a pin of the forward reading of the mate whose window has a zero corner, the window is a
normalized embedded inverse of a board of the physical raw matrix, and the board has a polynomial
inverse over the affine raw matrix.  The boards are indexed by `Fin m`, and the defects of the
unknown pins against one zero reference pin are weakly lifted.
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

private theorem submatrix_reindex_mul {n s s' : Type*} [Fintype n] [Fintype s] [Fintype s']
    {K : Type*} [CommRing K] (A : Matrix n n K) (r c : s ↪ n) (e : s' ≃ s) (B : Matrix s s K) :
    A.submatrix (r ∘ e) (c ∘ e) * B.submatrix e e = (A.submatrix r c * B).submatrix e e := by
  rw [← Matrix.submatrix_mul_equiv (A.submatrix r c) B e e e]; rfl

/-- The window at a pin with a zero corner, as a `Fin`-indexed board with polynomial inverse. -/
theorem pin_board_fin {ω : MarkedInner} {M N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
    (hz : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = 0) :
    ∃ (m : ℕ) (r c : Fin m ↪ Fin (ω.width + 1)) (V : Matrix (Fin m) (Fin m) CohField)
      (Vp : Matrix (Fin m) (Fin m) (markedCapLowerField ω.width)[X])
      (Gh : (Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1))
        (markedCapLowerField ω.width)[X])ˣ),
      (physicalRawMatrix (ω.width + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (ω.width + 1)).submatrix r c = 1 ∧
      Vp.map (noTailTopEval ω.width) = V ∧
      (affineHeadRaw ω.width (livePhysicalLowerLetters ω.width)).submatrix r c * Vp = 1 ∧
      toeplitzGaugeUnit (ω.width + 1) hg =
        Units.map (noTailTopEval ω.width).mapMatrix.toMonoidHom Gh ∧
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j =
        normalizedInverse (toeplitzGaugeUnit (ω.width + 1) hg) (embeddedNegativeInverse r c V) := by
  classical
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (Nat.succ_le_of_lt hjM)
    rw [Nat.succ_mul] at this; omega
  have hcutL : HasPhysicalSquareCutBefore H (j * ω.period.toNat) := cH.1 j hj hjM.le
  have hcutR : HasPhysicalSquareCutBefore H (j * ω.period.toNat + (ω.width + 1)) := by
    rw [← Nat.add_assoc]; exact cH.2 j hjM
  obtain ⟨hg', s, r, c, V, hAV, hVA, -, -, hQj, -, -⟩ :=
    link_window_data' H hTop hjb hcutL hcutR
  have hband : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j =
      normalizedInverse (toeplitzGaugeUnit (ω.width + 1) hg) (embeddedNegativeInverse r c V) :=
    (dite_eq_left hjb).trans hQj
  have hzero : ∀ top bot, r top = Fin.last ω.width → c bot = 0 → V bot top = 0 := by
    intro top bot htop hbot
    have h := congrFun (congrFun hband 0) (Fin.last ω.width)
    rw [normalizedInverse_corner hg ω.width] at h
    have h2 := embed_apply_flags r c V bot top
    rw [hbot, htop] at h2
    have h3 : embeddedNegativeInverse r c V 0 (Fin.last ω.width) = 0 := h.symm.trans hz
    rw [h2] at h3
    exact neg_eq_zero.mp h3
  have hlt : ω.width < N + 1 := by omega
  obtain ⟨Gh, Vp, hGg, hVp, hAX⟩ :=
    board_poly_data_of_corner_zero hw hlt hTop hg hcap r c V hAV hzero
  -- reindex the finite board by `Fin m`
  let e : Fin (Fintype.card ↥s) ≃ ↥s := (Fintype.equivFin ↥s).symm
  let r' : Fin (Fintype.card ↥s) ↪ Fin (ω.width + 1) := e.toEmbedding.trans r
  let c' : Fin (Fintype.card ↥s) ↪ Fin (ω.width + 1) := e.toEmbedding.trans c
  have hVA' : V.submatrix e e * (physicalRawMatrix (ω.width + 1)).submatrix r' c' = 1 := by
    have h := Matrix.submatrix_mul_equiv V ((physicalRawMatrix (ω.width + 1)).submatrix r c) e e e
    have h' : (physicalRawMatrix (ω.width + 1)).submatrix r' c' =
        ((physicalRawMatrix (ω.width + 1)).submatrix r c).submatrix e e := rfl
    rw [h', h, hVA]; exact Matrix.submatrix_one_equiv e
  have hrr : Set.range r' = Set.range r := by
    change Set.range (r ∘ e) = _
    exact e.surjective.range_comp r
  have hcc : Set.range c' = Set.range c := by
    change Set.range (c ∘ e) = _
    exact e.surjective.range_comp c
  have hAV' : (physicalRawMatrix (ω.width + 1)).submatrix r' c' * V.submatrix e e = 1 := by
    exact (submatrix_reindex_mul _ r c e _).trans (by rw [hAV]; exact Matrix.submatrix_one_equiv e)
  refine ⟨Fintype.card ↥s, r', c', V.submatrix e e, Vp.submatrix e e, Gh, hAV', hVA', ?_, ?_, hGg, ?_⟩
  · ext i k; simpa using congrFun (congrFun hVp (e i)) (e k)
  · exact (submatrix_reindex_mul _ r c e _).trans (by rw [hAX]; exact Matrix.submatrix_one_equiv e)
  · rw [hband]
    congr 1
    exact embedded_eq_of_range _ r c V r' c' (V.submatrix e e) hrr.symm hcc.symm hAV hVA'

/-- **The weak lift of the unknown heads of the forward reading.**  The heads at the unknown pins
differ from the zero reference pin `k₀` by the defects, and every unknown pin and the reference pin
have a zero corner. -/
theorem weak_lift_of_mate_false {ω : MarkedInner} {M N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (α : markedCapLowerField ω.width) (known : ℕ → Prop)
    (X : ℕ → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) CohField)
    {k₀ : ℕ} (hk₀ : 0 < k₀) (hk₀M : k₀ < M)
    (hz₀ : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width k₀ 0
      (Fin.last ω.width) = 0)
    (hz : ∀ k, 0 < k → k < M → ¬ known k →
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width k 0
        (Fin.last ω.width) = 0)
    (hX : ∀ k, 0 < k → k < M → ¬ known k →
      X k = oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width k -
        oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width k₀)
    (hkn : ∀ k, 0 < k → k < M → known k → X k = 0) :
    ∃ X₀ : ℕ → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width),
      (∀ k, 0 < k → k < M →
        RemoteMatrixValue (noTailTopEval ω.width) α (X k) (X₀ k)) ∧
      Nonempty (RemoteOriginalWeakLift (w := ω.width) M known X₀ X) := by
  classical
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  have hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1 :=
    embedded_creation_coefficient_zero _ _ _ (whole_proper_cols_ne_zero _ hTop)
  obtain ⟨m₀, r₀, c₀, V₀, Vp₀, Gh, h1₀, h2₀, hVp₀, hAX₀, hGg, hb₀⟩ :=
    pin_board_fin hw hwp hH hNH hN cH hcap hk₀ hk₀M hTop hg hz₀
  have hpin : ∀ k : ℕ, ∃ (m : ℕ) (r c : Fin m ↪ Fin (ω.width + 1))
      (V : Matrix (Fin m) (Fin m) CohField)
      (Vp : Matrix (Fin m) (Fin m) (markedCapLowerField ω.width)[X]),
      (physicalRawMatrix (ω.width + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (ω.width + 1)).submatrix r c = 1 ∧
      Vp.map (noTailTopEval ω.width) = V ∧
      (affineHeadRaw ω.width (livePhysicalLowerLetters ω.width)).submatrix r c * Vp = 1 ∧
      (0 < k → k < M → ¬ known k →
        oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width k =
          normalizedInverse (toeplitzGaugeUnit (ω.width + 1) hg)
            (embeddedNegativeInverse r c V)) := by
    intro k
    by_cases hk : 0 < k ∧ k < M ∧ ¬ known k
    · obtain ⟨m, r, c, V, Vp, -, h1, h2, hVp, hAX, -, hb⟩ :=
        pin_board_fin hw hwp hH hNH hN cH hcap hk.1 hk.2.1 hTop hg (hz k hk.1 hk.2.1 hk.2.2)
      exact ⟨m, r, c, V, Vp, h1, h2, hVp, hAX, fun _ _ _ => hb⟩
    · exact ⟨m₀, r₀, c₀, V₀, Vp₀, h1₀, h2₀, hVp₀, hAX₀, fun a b c => (hk ⟨a, b, c⟩).elim⟩
  choose m r c V Vp h1 h2 hVp hAX hb using hpin
  exact weak_lift_of_window_boards (M := M) α known X
    (toeplitzGaugeUnit (ω.width + 1) hg) Gh hGg m₀ r₀ c₀ V₀ Vp₀ h1₀ h2₀ hVp₀ hAX₀
    m r c V Vp h1 h2 hVp hAX
    (fun k hk hkM hkn' => by
      rw [hX k hk hkM hkn', hb k hk hkM hkn', hb₀])
    hkn

/-- **The weak lift from the mate's decomposition.**  A pin of the forward reading with a zero corner
bit, taken as the zero reference of that reading, fixes `Zm false` as its band, and the unknown
pins' bands are then the defects. -/
theorem weak_lift_of_mate_decomp {ω : MarkedInner} {M N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (α : markedCapLowerField ω.width)
    (r : Fin (ω.width + 1) → Polynomial (markedCapLowerField ω.width))
    (Zm : Bool → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) CohField)
    (X : ℕ → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) CohField)
    (hMD : MateDecomposition (M := M) (p := ω.period.toNat) hH hNH α r Zm
      (readingCornerBits (oneTailOriginalRead H hH hNH) ω.period.toNat ω.width) X)
    (hKn : OrdinaryKnownSitesZeroDefect M
      (readingCornerBits (oneTailOriginalRead H hH hNH) ω.period.toNat ω.width) X)
    {k₀ : ℕ} (hk₀ : 0 < k₀) (hk₀M : k₀ < M)
    (hb₀ : readingCornerBits (oneTailOriginalRead H hH hNH) ω.period.toNat ω.width false k₀ =
      false)
    (hZ : Zm false =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width k₀) :
    ∃ X₀ : ℕ → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width),
      (∀ k, 0 < k → k < M →
        RemoteMatrixValue (noTailTopEval ω.width) α (X k) (X₀ k)) ∧
      Nonempty (RemoteOriginalWeakLift (w := ω.width) M
        (fun k => readingCornerBits (oneTailOriginalRead H hH hNH) ω.period.toNat ω.width
            false k = true ∨
          readingCornerBits (oneTailOriginalRead H hH hNH) ω.period.toNat ω.width true k = true)
        X₀ X) := by
  have hzc : ∀ k, readingCornerBits (oneTailOriginalRead H hH hNH) ω.period.toNat ω.width
      false k = false →
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width k 0
        (Fin.last ω.width) = 0 := by
    intro k hk
    unfold readingCornerBits cornerBit at hk
    simpa using hk
  refine weak_lift_of_mate_false hw hwp hH hNH hN cH hcap α _ X hk₀ hk₀M (hzc _ hb₀)
    (fun k _ _ hk => hzc _ (by simpa using (not_or.mp hk).1)) ?_ ?_
  · intro k hk hkM hkn
    have h := hMD false k hk hkM
    have hbf : readingCornerBits (oneTailOriginalRead H hH hNH) ω.period.toNat ω.width
        false k = false := by simpa using (not_or.mp hkn).1
    rw [hbf] at h
    simp only [eloopBit, Bool.false_eq_true, ite_false, zero_smul, sub_zero,
      Bool.false_eq_true] at h
    rw [h, ← hZ]
    abel
  · intro k hk hkM hkn
    rcases hkn with h | h
    · exact hKn false k hk hkM h
    · exact hKn true k hk hkM h

/-- **A zero-bit pin of the forward reading.**  The mate's corner bits pair like the source's, the
source is asymmetric at \(j\), and the turned reading's bit at \(j\) is the forward reading's bit
at \(M-j\), so the forward reading has a false bit at \(j\) or at \(M-j\). -/
theorem exists_zero_bit_pin {N : ℕ} {read : Bool → NoTailRead N} {p w M : ℕ}
    {bF : Bool → ℕ → Bool}
    (hRefl : OrdinaryCornerReflection read p w M)
    (hMatch : OrdinaryBitPairsMatch M (readingCornerBits read p w) bF)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (hAs : bF false j ≠ bF true j) :
    ∃ k₀, 0 < k₀ ∧ k₀ < M ∧ readingCornerBits read p w false k₀ = false ∧
      readingCornerBits read p w true k₀ = true := by
  have hne : readingCornerBits read p w false j ≠ readingCornerBits read p w true j := by
    rcases hMatch j hj hjM with h | h
    · rw [h, h]; exact hAs
    · rw [h, h]; simpa using hAs.symm
  by_cases hf : readingCornerBits read p w false j = false
  · refine ⟨j, hj, hjM, hf, ?_⟩
    revert hne hf
    cases readingCornerBits read p w true j <;> cases readingCornerBits read p w false j <;> simp
  · have ht : readingCornerBits read p w true j = false := by
      revert hne hf
      cases readingCornerBits read p w false j <;> cases readingCornerBits read p w true j <;> simp
    have hf' : readingCornerBits read p w false j = true := by
      revert hf; cases readingCornerBits read p w false j <;> simp
    refine ⟨M - j, by omega, by omega,
      (cornerBits_reflect_of_cornerReflection hRefl j hj hjM).symm.trans ht, ?_⟩
    have h2 := cornerBits_reflect_of_cornerReflection hRefl (M - j) (by omega) (by omega)
    rw [h2, show M - (M - j) = j by omega]
    exact hf'

/-- **The exit's `hX`, with the weak lift discharged.**  Only the words conclusion remains in
`hRest`. -/
theorem hX_of_sources_zm_words {H : Diagram} {χ : Chart} {s : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hph : χ.ω.IsPhases s 0)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    {N : ℕ} (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hMate : ∀ (α : markedCapLowerField χ.ω.width)
      (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
      (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2 →
      noTailTopEval χ.ω.width (r (Fin.last χ.ω.width)) = 1 →
      OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
        (poleTensor α r) ZF (sourceBits χ.D) →
      ∃ (Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
        (Zpm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
          (Polynomial (markedCapLowerField χ.ω.width))),
        (∀ σ, Zm σ = (Zpm σ).map (noTailTopEval χ.ω.width)) ∧
        ZeroBitPairSum ZF Zm ∧
        (∀ σ, Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
            (fun i => noTailTopEval χ.ω.width (r i)) *
              ordinaryStrideShift CohField (χ.ω.width + 1) χ.ω.width * Zm σ +
            Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
              (fun i => noTailTopEval χ.ω.width (r i)) * zeroConnection (Zm σ) =
          Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
            (fun i => noTailTopEval χ.ω.width (r i)) *
              ordinaryStrideShift CohField (χ.ω.width + 1) χ.ω.width * ZF false +
            Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
              (fun i => noTailTopEval χ.ω.width (r i)) * zeroConnection (ZF false)) ∧
        Zm false 0 (Fin.last χ.ω.width) = 0 ∧
        (∀ σ k, 0 < k → k < span χ.D →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
            Zm σ - poleTensor α r) ∧
        (∀ k₀, 0 < k₀ → k₀ < span χ.D →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false k₀ =
            false →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true k₀ =
            true →
          Zm false =
            oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k₀))
    (hRest : ∀ (α : markedCapLowerField χ.ω.width)
      (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
      (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (hF : IsConnectedSkew (χ.ω.compose χ.D))
      (Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2 →
      noTailTopEval χ.ω.width (r (Fin.last χ.ω.width)) = 1 →
      OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
        (poleTensor α r) ZF (sourceBits χ.D) →
      ZeroBitPairSum ZF Zm →
      (∀ σ k, 0 < k → k < span χ.D →
        readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
          Zm σ - poleTensor α r) →
      ∀ (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      MateDecomposition (M := span χ.D) (p := χ.ω.period.toNat) hH hNH α r Zm
        (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X →
        ((∀ j, 0 < j → j < span χ.D → ∀ i k : Fin (χ.ω.width + 1), i ≤ k → X j i k = 0) →
          ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
            OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
            OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)) :
    ∃ (α : markedCapLowerField χ.ω.width)
      (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
      (_ : (fun i => noTailTopEval χ.ω.width (r i)) (Fin.last χ.ω.width) = 1)
      (_ : (fun i => (r i).eval α) (Fin.last χ.ω.width) = 1)
      (R : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      (∀ k, 0 < k → k < span χ.D → X k 0 (Fin.last χ.ω.width) = 0) ∧
      OrdinaryKnownSitesZeroDefect (span χ.D)
        (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X ∧
      (OrdinaryKnownSitesZeroDefect (span χ.D)
          (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X →
        ∃ X₀ : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
            (markedCapLowerField χ.ω.width),
          (∀ k, 0 < k → k < span χ.D →
            RemoteMatrixValue (w := χ.ω.width) (noTailTopEval χ.ω.width) α (X k) (X₀ k)) ∧
          Nonempty (RemoteOriginalWeakLift (w := χ.ω.width) (span χ.D)
            (fun k => readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
                χ.ω.width false k = true ∨
              readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
                true k = true) X₀ X)) ∧
      (∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
        OrdinaryCalibratedPinFrames (M := span χ.D) (p := χ.ω.period.toNat) hF hH hNF hNH
          (noTailTopEval χ.ω.width) α (fun i => noTailTopEval χ.ω.width (r i)) R
          (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width)
          (sourceBits χ.D) X) ∧
      ((∀ j, 0 < j → j < span χ.D → ∀ i k : Fin (χ.ω.width + 1), i ≤ k → X j i k = 0) →
        ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
          OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
          OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y) := by
  have hF : IsConnectedSkew (χ.ω.compose χ.D) :=
    SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
      χ.ω.width (span χ.D) :=
    sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hF hNF hN cF cFr
  have hm := (ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  have hAs' : sourceBits χ.D false j ≠ sourceBits χ.D true j := by
    simpa [sourceBits] using hAs
  obtain ⟨k₀, hk₀, hk₀M, hb₀, hbt₀⟩ := exists_zero_bit_pin
    (ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr) hm hj hjM hAs'
  refine hX_of_sources_zm hχ hH hEq hI hW hHH hph hj hjM hAs hNF hNH hMate ?_
  intro α r ZF hF' Zm hα hr hdec hsum hKB X hMD hZ0
  refine ⟨fun hKn => ?_, hRest α r ZF hF' Zm hα hr hdec hsum hKB X hMD⟩
  exact weak_lift_of_mate_decomp (by omega) hpw hH hNH hN cH
    (by simpa using cH.2 0 (by omega)) α r Zm X hMD hKn hk₀ hk₀M hb₀ (hZ0 k₀ hk₀ hk₀M hb₀ hbt₀)

/-- **The live band of each reading of the mate is one matrix.**  Every pin whose corner bit is
true in a reading carries the same band there, so the live band of the reading is a single matrix
`Lm σ`, and `Zm σ = Lm σ + poleTensor α r` satisfies the live-bit band equation. -/
theorem mate_live_band_const {χ : Chart} {N : ℕ} {s : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s 0)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width)) :
    ∃ Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField,
      ∀ σ k, 0 < k → k < span χ.D →
        readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
          Zm σ - poleTensor α r := by
  classical
  let Lm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField := fun σ =>
    if h : ∃ k, 0 < k ∧ k < span χ.D ∧
        readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true
    then oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width h.choose
    else 0
  refine ⟨fun σ => Lm σ + poleTensor α r, fun σ k hk hkM hb => ?_⟩
  have hex : ∃ k, 0 < k ∧ k < span χ.D ∧
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true :=
    ⟨k, hk, hkM, hb⟩
  have hne : ∀ k', readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
      σ k' = true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k' 0
        (Fin.last χ.ω.width) ≠ 0 := by
    intro k' h
    unfold readingCornerBits cornerBit at h
    simpa using h
  have hc := hex.choose_spec
  have := mate_live_band_indep hχ hW hHH hI hH hEq hph hNF hNH hSrc hj hjM hAs α hα σ
    hk hkM hc.1 hc.2.1 (hne k hb) (hne _ hc.2.2)
  simp only [Lm, dif_pos hex]
  rw [this]; abel

/-- **The pair sum of the zero references from the paired live identities.**  The live bands
`Lm σ` of the mate's two readings are the live matrices `V`, `W` of the cleared identities, the
source's live bands are `ZF σ - U`, and the sums of the actual cap windows agree. -/
theorem zeroBitPairSum_of_pair_sum {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {w : ℕ} (hw₀ : 0 < w) (hw : w < span F)
    (hFl : hwd F w = 1) (hFr : hwd (rotate F) w = 1)
    (hHl : hwd H w = 1) (hHr : hwd (rotate H) w = 1)
    (α : markedCapLowerField w)
    (hχ : positiveRawEmbedding (ordinaryBalancedRaw w α) ≠ 0)
    {Lf Lt Lf' Lt' : PowerSeries PhysicalCoframeField}
    (hLf : ∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding Lf) =
      PowerSeries.coeff i (capCenterCoh (rotate H) w α))
    (hLt : ∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding Lt) =
      PowerSeries.coeff i (capCenterCoh H w α))
    (hLf' : ∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding Lf') =
      PowerSeries.coeff i (capCenterCoh (rotate F) w α))
    (hLt' : ∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding Lt') =
      PowerSeries.coeff i (capCenterCoh F w α))
    {I J I' J' : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField} (hcap : I + J = I' + J')
    (ZF Zm Lm : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hZm : ∀ σ, Zm σ = Lm σ + U)
    (hV : positiveRawEmbedding (ordinaryBalancedRaw w α) • Lm false =
      positiveRawEmbedding (ordinaryBalancedRaw w α) • I - coframeTensor w 1
        (PowerSeries.map positiveRawEmbedding
          (Lf * (directedMarkedCap H w : PowerSeries PhysicalCoframeField))))
    (hW : positiveRawEmbedding (ordinaryBalancedRaw w α) • Lm true =
      positiveRawEmbedding (ordinaryBalancedRaw w α) • J - coframeTensor w 1
        (PowerSeries.map positiveRawEmbedding
          (Lt * (directedMarkedCap (rotate H) w : PowerSeries PhysicalCoframeField))))
    (hV' : positiveRawEmbedding (ordinaryBalancedRaw w α) • (ZF false - U) =
      positiveRawEmbedding (ordinaryBalancedRaw w α) • I' - coframeTensor w 1
        (PowerSeries.map positiveRawEmbedding
          (Lf' * (directedMarkedCap F w : PowerSeries PhysicalCoframeField))))
    (hW' : positiveRawEmbedding (ordinaryBalancedRaw w α) • (ZF true - U) =
      positiveRawEmbedding (ordinaryBalancedRaw w α) • J' - coframeTensor w 1
        (PowerSeries.map positiveRawEmbedding
          (Lt' * (directedMarkedCap (rotate F) w : PowerSeries PhysicalCoframeField)))) :
    ZeroBitPairSum ZF Zm :=
  zeroBitPairSum_of_live_sum ZF Zm Lm U hZm
    (live_pair_sum_cohfield hF hH hwhole hw₀ hw hFl hFr hHl hHr α hχ hLf hLt hLf' hLt' hcap
      hV hW hV' hW')

end SkewRestorationBash
