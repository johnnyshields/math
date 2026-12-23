-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedSecondCutoffs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedSecondCutoffs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedSecondCutoffs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedArrayGraded
import SkewRibbonRecognition.Cofaces.MixedThetaDeriv
import SkewRibbonRecognition.Cofaces.MixedGradient

/-!
# The weight components of the mixed cutoff equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`
(`ph:second-cutoffs`): the cutoff equation at cutoff `a`,
`∑ ΔA(j,k)([k<a] - [M<j+a])(-F_{j+a-k}) + ∑_{m ≤ a} ∂T_m J_{a+τ+1-m} = 0`,
is a sum over the fine-response order `q` of pieces `Y_q` that are values of weighted homogeneous
polynomials in the returned letters of weight `|V| + a + τ - q`: the array `ΔA(j,k)` has weight
`|V| - (j - k)`, the `q`-th component of `F_n` is `[u^{n-q}]ψ(F_q)` of weight `n - q`, the
`q`-th component of `∂T_m` is `[u^{m-q}]ψ(∂T_q)` of weight `m - q`, and `J_b` has weight
`|V| + b - 1`.  Splitting by the letter weight `wt_c(H_i) = i` is therefore the same as splitting
by the fine-response order, and the letters being independent over the fine field, every `Y_q`
vanishes separately.

* `secondCutoffPiece`, `secondCutoffPiece_eq_zero`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints SkewRibbonRecognition

variable {L : LandingData}

/-- The order-`q'` piece of the cutoff equation: the `(q' - τ)`-th component of the response
and the `q'`-th component of `∂T`. -/
noncomputable def secondCutoffPiece (L : LandingData) (s a τ : ℕ)
    (Ff dT : ℕ → CoordField (FineCoords L)) (q' : ℕ) : CoordField (LandingCoords L) :=
  (if τ ≤ q' then
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      mixedArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
        (-(if ((q' - τ : ℕ) : ℤ) ≤ (j : ℤ) + a - k then
          PowerSeries.coeff (((j : ℤ) + a - k - (q' - τ : ℕ)).toNat)
            (mixedTwistMap L s (Ff (q' - τ))) else 0)))
   else 0)
  + ∑ m ∈ Finset.range (a + 1),
      (if q' ≤ m then PowerSeries.coeff (m - q') (mixedTwistMap L s (dT q')) else 0) *
        jacobiForm (mixedArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ)

/-- The two-sided condition on one piece: in the weight component for `q' ≤ K`, zero beyond. -/
def PieceOK (L : LandingData) (K q' : ℕ) (x : CoordField (LandingCoords L)) : Prop :=
  (q' ≤ K → x ∈ Sq (fineMap L) retWt (returnedLetters L) (K - q')) ∧ (K < q' → x = 0)

theorem PieceOK_zero (K q' : ℕ) : PieceOK L K q' 0 :=
  ⟨fun _ => Sq_zero _, fun _ => rfl⟩

theorem PieceOK_add {K q' : ℕ} {x y : CoordField (LandingCoords L)} (hx : PieceOK L K q' x)
    (hy : PieceOK L K q' y) : PieceOK L K q' (x + y) :=
  ⟨fun h => Sq_add (hx.1 h) (hy.1 h), fun h => by rw [hx.2 h, hy.2 h, add_zero]⟩

theorem PieceOK_sum {K q' : ℕ} {ι : Type*} (S : Finset ι) (x : ι → CoordField (LandingCoords L))
    (h : ∀ i ∈ S, PieceOK L K q' (x i)) : PieceOK L K q' (∑ i ∈ S, x i) :=
  ⟨fun hq => Sq_sum _ _ fun i hi => (h i hi).1 hq,
   fun hq => Finset.sum_eq_zero fun i hi => (h i hi).2 hq⟩

theorem secondCutoffPiece_ok (s a τ : ℕ) (Ff dT : ℕ → CoordField (FineCoords L)) (q' : ℕ) :
    PieceOK L (landingArea L + a + τ).toNat q' (secondCutoffPiece L s a τ Ff dT q') := by
  classical
  unfold secondCutoffPiece
  refine PieceOK_add ?_ ?_
  · by_cases hτq : τ ≤ q'
    · rw [if_pos hτq]
      refine PieceOK_sum _ _ fun j _ => PieceOK_sum _ _ fun k _ => ?_
      by_cases hneg : arrayWeight L ((j : ℤ) - k) < 0
      · rw [mixedArray_eq_zero_of_neg s j k hneg, zero_mul]; exact PieceOK_zero _ _
      by_cases hn : ((q' - τ : ℕ) : ℤ) ≤ (j : ℤ) + a - k
      · rw [if_pos hn]
        have hA := mixedArray_Sq (L := L) s j k
        have hc := graded_mixedTwistMap (L := L) s (Ff (q' - τ)) (((j : ℤ) + a - k - (q' - τ : ℕ)).toNat)
        have hind : (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0) :
            CoordField (LandingCoords L))) ∈ Sq (fineMap L) retWt (returnedLetters L) 0 := by
          have : ((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0) :
              CoordField (LandingCoords L)) =
              fineMap L (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0) :
                CoordField (FineCoords L))) := by
            split_ifs <;> simp
          rw [this]; exact Sq_const _
        have hprod := Sq_mul hA (Sq_mul hind (Sq_neg hc))
        refine ⟨fun hq => ?_, fun hq => ?_⟩
        · have e : (arrayWeight L ((j : ℤ) - k)).toNat +
              (0 + (((j : ℤ) + a - k - (q' - τ : ℕ)).toNat)) =
              (landingArea L + a + τ).toNat - q' := by
            unfold arrayWeight at *
            omega
          rwa [e] at hprod
        · exfalso
          unfold arrayWeight at hneg
          omega
      · rw [if_neg hn, neg_zero, mul_zero, mul_zero]; exact PieceOK_zero _ _
    · rw [if_neg hτq]; exact PieceOK_zero _ _
  · refine PieceOK_sum _ _ fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    by_cases hqm : q' ≤ m
    · rw [if_pos hqm]
      by_cases hJ : landingArea L + ((a - m + 1 + τ : ℕ) : ℤ) - 1 < 0
      · rw [jacobiForm_eq_zero_of_neg s _ hJ, mul_zero]; exact PieceOK_zero _ _
      · have hc := graded_mixedTwistMap (L := L) s (dT q') (m - q')
        have hJm := jacobiForm_Sq (L := L) s (a - m + 1 + τ)
        have hprod := Sq_mul hc hJm
        refine ⟨fun hq => ?_, fun hq => ?_⟩
        · have e : (m - q') + (landingArea L + ((a - m + 1 + τ : ℕ) : ℤ) - 1).toNat =
              (landingArea L + a + τ).toNat - q' := by omega
          rwa [e] at hprod
        · exfalso; omega
    · rw [if_neg hqm, zero_mul]; exact PieceOK_zero _ _

theorem sum_range_ite_le {B : Type*} [AddCommMonoid B] (N' m : ℕ) (g : ℕ → B) (hN : m + 1 ≤ N') :
    ∑ q ∈ Finset.range N', (if q ≤ m then g q else 0) = ∑ q ∈ Finset.range (m + 1), g q := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_range_shift {B : Type*} [AddCommMonoid B] (N0 τ : ℕ) (hτ : τ ≤ 1) (h : ℕ → B) :
    ∑ q' ∈ Finset.range (N0 + τ), (if τ ≤ q' then h (q' - τ) else 0)
      = ∑ q ∈ Finset.range N0, h q := by
  interval_cases τ
  · simp
  · rw [Finset.sum_range_succ']
    simp

/-- **The decomposition of the cutoff sum into its orders.** -/
theorem secondCutoff_decomp (s a τ : ℕ) (hτ : τ ≤ 1) (Ff dT : ℕ → CoordField (FineCoords L))
    (Fv : ℤ → CoordField (LandingCoords L)) (Tv : ℕ → CoordField (LandingCoords L))
    (hF0 : ∀ n : ℤ, n < 0 → Fv n = 0)
    (hFp : ∀ n : ℕ, Fv n = ∑ q ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - q) (mixedTwistMap L s (Ff q)))
    (hT : ∀ m : ℕ, Tv m = ∑ q ∈ Finset.range (m + 1),
      PowerSeries.coeff (m - q) (mixedTwistMap L s (dT q))) :
    (∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
        mixedArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
          (-Fv ((j : ℤ) + a - k))))
      + ∑ m ∈ Finset.range (a + 1), Tv m *
        jacobiForm (mixedArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ)
    = ∑ q' ∈ Finset.range (L.M + a + 1 + τ), secondCutoffPiece L s a τ Ff dT q' := by
  classical
  set N0 := L.M + a + 1 with hN0
  -- the response as a sum over the orders
  have hFdec : ∀ j ∈ Finset.Icc 1 L.M, ∀ k ∈ Finset.range L.M,
      Fv ((j : ℤ) + a - k) = ∑ q ∈ Finset.range N0,
        (if ((q : ℕ) : ℤ) ≤ (j : ℤ) + a - k then
          PowerSeries.coeff (((j : ℤ) + a - k - q).toNat) (mixedTwistMap L s (Ff q)) else 0) := by
    intro j hj k hk
    have hj' := Finset.mem_Icc.mp hj
    have hk' := Finset.mem_range.mp hk
    by_cases hn : (0 : ℤ) ≤ (j : ℤ) + a - k
    · obtain ⟨n, hnn⟩ : ∃ n : ℕ, ((n : ℕ) : ℤ) = (j : ℤ) + a - k := ⟨((j : ℤ) + a - k).toNat, by omega⟩
      rw [← hnn, hFp n]
      have := sum_range_ite_le N0 n (fun q => PowerSeries.coeff (n - q) (mixedTwistMap L s (Ff q)))
        (by omega)
      simp only [Nat.cast_le]
      rw [← this]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q ≤ n
      · rw [if_pos hq, if_pos hq]; congr 2; omega
      · rw [if_neg hq, if_neg hq]
    · rw [hF0 _ (by omega)]
      symm
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg (by omega)]
  have hTdec : ∀ m ∈ Finset.range (a + 1), Tv m = ∑ q ∈ Finset.range (N0 + τ),
      (if q ≤ m then PowerSeries.coeff (m - q) (mixedTwistMap L s (dT q)) else 0) := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    rw [hT m, sum_range_ite_le (N0 + τ) m (fun q => PowerSeries.coeff (m - q) (mixedTwistMap L s (dT q)))
      (by omega)]
  -- first part
  have hS1 : (∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
        mixedArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
          (-Fv ((j : ℤ) + a - k))))
      = ∑ q ∈ Finset.range N0, ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
          mixedArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
            (-(if ((q : ℕ) : ℤ) ≤ (j : ℤ) + a - k then
              PowerSeries.coeff (((j : ℤ) + a - k - q).toNat) (mixedTwistMap L s (Ff q))
              else 0))) := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hFdec j hj k hk, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
  have hS2 : (∑ m ∈ Finset.range (a + 1), Tv m *
        jacobiForm (mixedArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ))
      = ∑ q' ∈ Finset.range (N0 + τ), ∑ m ∈ Finset.range (a + 1),
          (if q' ≤ m then PowerSeries.coeff (m - q') (mixedTwistMap L s (dT q')) else 0) *
            jacobiForm (mixedArray L s)
              (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hTdec m hm, Finset.sum_mul]
  have hN : L.M + a + 1 + τ = N0 + τ := rfl
  rw [hS1, hS2, hN]
  unfold secondCutoffPiece
  rw [Finset.sum_add_distrib]
  congr 1
  rw [sum_range_shift N0 τ hτ (fun q => ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
    mixedArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
      (-(if ((q : ℕ) : ℤ) ≤ (j : ℤ) + a - k then
        PowerSeries.coeff (((j : ℤ) + a - k - q).toNat) (mixedTwistMap L s (Ff q)) else 0))))]

/-- **Every order of the cutoff equation vanishes separately.**  Splitting the cutoff equation by
the letter weight `wt_c(H_i) = i` is splitting it by the fine-response order `q`: the array,
the response and `∂T` have weights `|V| - (j - k)`, `n - q` and `m - q`, and `J_b` has weight
`|V| + b - 1`, so the `q`-th pieces all have the same total weight `|V| + a + τ - q`, different
for different `q`.  The letters being independent over the fine field, each piece is zero; at
`q' = 2 + τ` this is `ph:second-cutoffs` with `f = F₂` and `ψ₀ = ∂T_{2+τ}`. -/
theorem secondCutoff_piece_eq_zero (s a τ : ℕ) (hτ : τ ≤ 1)
    (Ff dT : ℕ → CoordField (FineCoords L))
    (Fv : ℤ → CoordField (LandingCoords L)) (Tv : ℕ → CoordField (LandingCoords L))
    (hF0 : ∀ n : ℤ, n < 0 → Fv n = 0)
    (hFp : ∀ n : ℕ, Fv n = ∑ q ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - q) (mixedTwistMap L s (Ff q)))
    (hT : ∀ m : ℕ, Tv m = ∑ q ∈ Finset.range (m + 1),
      PowerSeries.coeff (m - q) (mixedTwistMap L s (dT q)))
    (hcut : (∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
        mixedArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
          (-Fv ((j : ℤ) + a - k))))
      + ∑ m ∈ Finset.range (a + 1), Tv m *
        jacobiForm (mixedArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ) = 0)
    : ∀ q' ∈ Finset.range (L.M + a + 1 + τ), secondCutoffPiece L s a τ Ff dT q' = 0 := by
  have hdec := secondCutoff_decomp s a τ hτ Ff dT Fv Tv hF0 hFp hT
  rw [hcut] at hdec
  exact Sq_family_eq_zero returnedLetters_independent (landingArea L + a + τ).toNat
    (L.M + a + 1 + τ) (secondCutoffPiece L s a τ Ff dT)
    (fun q' _ hq => (secondCutoffPiece_ok s a τ Ff dT q').1 hq)
    (fun q' _ hq => (secondCutoffPiece_ok s a τ Ff dT q').2 hq) hdec.symm

set_option maxHeartbeats 3200000 in
/-- Each weight component of the mixed cutoff equation vanishes at an unwrapped shifted
denominator target. This supplies `ph:intercept-exclusion` and `ph:second-cutoffs`. -/
theorem mixed_cutoff_piece_unwrapped (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hHT : HalfTurnPair L) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : natColsMix L s t σ = s) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (L.M + τ) * r + s) (a : ℕ) (haM : a ≤ L.M)
    (g : OutsideG L.μ.E L.μ.width) (hgv : v < g.val.toNat) (hgr : g.val.toNat < r + v)
    (hok : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g.val.toNat))
    (hpriv : 0 ≤ (g.val.toNat : ℤ) - L.δ) (hprivr : (g.val.toNat : ℤ) - L.δ < r)
    (Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L))))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) false false
      ((L.M - a) * r + g.val.toNat) ((L.M - a) * r + g.val.toNat) = 1)
    (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t) (hr0 : L.μ.period.toNat ≠ 0)
    (hl : MixedWholeLists L (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det)
    (hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ))
    (hBβ' : ∀ b, ((natRows L b : ℕ) : ℤ) - (((g.val.toNat : ℤ) - L.δ).toNat : ℕ) <
      (L.μ.period.toNat : ℤ))
    (q' : ℕ) (hq' : q' < L.M + a + 1 + τ)
    : secondCutoffPiece L s a τ
      (fun q => PowerSeries.coeff q (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
        (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
        ((((g.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ)))
      (fun q => partialField (inFine L (.inr g)) (PowerSeries.coeff q
        (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
          (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
          (β : ℤ)))) q' = 0 := by
  have hcut := mixed_cutoff_den_unwrapped hM hcurE hc hHT hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a haM g
    hgv hgr hok hpriv hprivr Ginv hGinv
  have hrt : L.μ.period.toNat = r := by omega
  rw [← hrt] at hcut
  refine secondCutoff_piece_eq_zero s a τ hτ _ _
    (mixedResp L s t L.μ.period.toNat (natRows L) (natColsMix L s t) σ
      (((g.val.toNat : ℤ) - L.δ).toNat) 0)
    (fun m => partialField (landingGC L g) (mixedThetaRecord L s t L.μ.period.toNat (natRows L)
      (natColsMix L s t) σ β m)) ?_ ?_ ?_ hcut q' (Finset.mem_range.mpr hq')
  · intro n hn
    unfold mixedResp
    rw [if_neg (by omega)]
  · intro n
    have := mixedResp_eq_twist s t hmix hs hr0 (natRows L) (natColsMix L s t) σ
      (((g.val.toNat : ℤ) - L.δ).toNat) 0 hl hD hBβ' (n : ℤ) (by omega)
    simpa using this
  · intro m
    exact partialField_mixedThetaRecord s t hmix hs hr0 (natRows L) (natColsMix L s t) σ β hl hD
      hBβ (.inr g) m

theorem partialField_jacobiForm (s : ℕ) (o : OutIn L) (b : ℕ) :
    partialField (inCoord L o) (jacobiForm (mixedArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M b) = 0 := by
  classical
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  unfold jacobiForm
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Derivation.leibniz, partialField_mixedArray, Derivation.leibniz]
  have h1 : partialField (inCoord L o)
      ((if k < b then 1 else 0) - (if (L.M : ℤ) - b < j then 1 else 0) :
        CoordField (LandingCoords L)) = 0 := by
    split_ifs <;> simp
  have h2 : partialField (inCoord L o)
      ((fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) ((j : ℤ) - k + b - 1)) = 0 := by
    beta_reduce
    split_ifs
    · exact partialField_landingR o _
    · exact map_zero _
  rw [h1, h2]
  simp

set_option maxHeartbeats 3200000 in
/-- Differentiating the full baseline gives every terminal component with the response absent.
This supplies the terminal identity in `ph:intercept-exclusion` and `ph:second-terminal`. -/
theorem mixed_terminal_piece (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hHT : HalfTurnPair L) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : natColsMix L s t σ = s) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (L.M + τ) * r + s) (g : OutsideG L.μ.E L.μ.width)
    (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t) (hr0 : L.μ.period.toNat ≠ 0)
    (hl : MixedWholeLists L (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det)
    (hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ))
    (q' : ℕ) (hq' : q' < L.M + L.M + 1 + τ)
    : secondCutoffPiece L s L.M τ (fun _ => 0)
      (fun q => partialField (inFine L (.inr g)) (PowerSeries.coeff q
        (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
          (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
          (β : ℤ)))) q' = 0 := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hbase := mixed_baselineJ hM hcurE hc hHT hph σ hσ hr hv Q β τ hQ hβ hτ hQβ
  unfold BaselineJ at hbase
  have hrt : L.μ.period.toNat = r := by omega
  have hder := congrArg (partialField (inCoord L (.inr g))) hbase
  rw [map_zero, map_sum] at hder
  have hterm : ∀ n ∈ Finset.range (L.M + 1),
      partialField (inCoord L (.inr g)) (mixedThetaRecord L s t r (natRows L) (natColsMix L s t)
        σ β n * jacobiForm (mixedArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (L.M - n + 1 + τ))
      = partialField (landingGC L g) (mixedThetaRecord L s t r (natRows L) (natColsMix L s t)
        σ β n) * jacobiForm (mixedArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (L.M - n + 1 + τ) := by
    intro n _
    rw [Derivation.leibniz, partialField_jacobiForm]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
    rw [mul_comm]
    rfl
  rw [Finset.sum_congr rfl hterm] at hder
  refine secondCutoff_piece_eq_zero s L.M τ hτ _ _ (fun _ => 0)
    (fun m => partialField (landingGC L g) (mixedThetaRecord L s t L.μ.period.toNat (natRows L)
      (natColsMix L s t) σ β m)) (fun _ _ => rfl) ?_ ?_ ?_ q' (Finset.mem_range.mpr hq')
  · intro n; simp
  · intro m
    exact partialField_mixedThetaRecord s t hmix hs hr0 (natRows L) (natColsMix L s t) σ β hl hD
      hBβ (.inr g) m
  · simp only [Pi.zero_apply, neg_zero, mul_zero, Finset.sum_const_zero, zero_mul, zero_add]
    rw [hrt]
    exact hder

end SkewRibbonRecognition.Comparison
