/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairRunStart.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairRunStartAbs
import SkewRestorationClock.Compensation.Comp2PairRunGen

/-!
# A run that starts at a head acting on `R_0` as the reference, on the boards of a mate

`run_native_on_boards_start` is `run_native_on_boards_gen` for a run that starts at the head `i` where
`(P_i - P_{s₀}) v = 0` on `R_0` (`hXdi`: `lem:free-action` at `a = i`, `i ∈ {1, t}`).  The run has no
predecessor: no stop at `i - 1`, no edge into the head `i`, no cuts at `i - 1`.  The stop is the head
`i + mr` (either orientation).  The conclusion is at the heads `l` and `M - l` of the run.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem run_native_on_boards_start {m w M p : ℕ} (hmM : m = M * p + w) (hp : 1 ≤ p) (hwp : w < p)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ m + 1)
    (J : ℕ → Prop) (hJ : ∀ i, 1 ≤ i → i < M → J i → J (M - i))
    (hcutF : ∀ i, 1 ≤ i → i < M → J i → IsCut LF (i * p) ∧ IsCut LF (i * p + (w + 1)) ∧
      IsCut (antiT LF) (i * p) ∧ IsCut (antiT LF) (i * p + (w + 1)))
    (hcutH : ∀ i, 1 ≤ i → i < M → J i → IsCut LH (i * p) ∧ IsCut LH (i * p + (w + 1)) ∧
      IsCut (antiT LH) (i * p) ∧ IsCut (antiT LH) (i * p + (w + 1)))
    (hcut0 : IsCut LF (w + 1) ∧ IsCut (antiT LF) (w + 1) ∧ IsCut LH (w + 1) ∧
      IsCut (antiT LH) (w + 1))
    (hincl : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i < M), J i →
      Incl w (i * p) (by omega) (hwin i h2) CF IF ∧
      Incl w (i * p) (by omega) (hwin i h2) (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding))
    {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M) (hJs : J s₀)
    {r₁ r₂ : Fin (w + 1) → LambdaField}
    (hC : pB m LH (s₀ * p) w - pB m LH 0 w = Matrix.vecMulVec (e0 w) r₁)
    (hD : pB m (antiT LH) ((M - s₀) * p) w - pB m (antiT LH) 0 w = Matrix.vecMulVec (e0 w) r₂)
    (i mr : ℕ) (hi : 1 ≤ i) (hmr : 1 ≤ mr) (hiM : i + mr < M)
    (hJrun : ∀ l, i ≤ l → l ≤ i + mr → J l) (hJ1 : J 1)
    (hGram : gram w (bW m LF) = gram w (bW m LH))
    (hiniP : pB m LF 0 w = pB m LH 0 w) (hiniT : pB m (antiT LF) 0 w = pB m (antiT LH) 0 w)
    (hsrcP : ∀ l, 1 ≤ l → l < M → J l → ∃ r : Fin (w + 1) → LambdaField,
      pB m LF (l * p) w - pB m LF 0 w = Matrix.vecMulVec (e0 w) r)
    (hsrcM : ∀ l, 1 ≤ l → l < M → J l → ∃ r : Fin (w + 1) → LambdaField,
      pB m (antiT LF) (l * p) w - pB m (antiT LF) 0 w = Matrix.vecMulVec (e0 w) r)
    (hpsum : ∀ l, 1 ≤ l → i ≤ l → l ≤ i + mr →
      pB m LF (l * p) w + pB m (antiT LF) (l * p) w =
        pB m LH (l * p) w + pB m (antiT LH) (l * p) w)
    (hz1 : ∀ l, i ≤ l → l < i + mr → corner (pB m LH (l * p) w) = 0)
    (hz2 : ∀ l, i ≤ l → l < i + mr → corner (pB m (antiT LH) (l * p) w) = 0)
    (hstopForm : ∀ j, j = i + mr →
      ((∃ r : Fin (w + 1) → LambdaField,
        pB m LH (j * p) w - pB m LH 0 w = Matrix.vecMulVec (e0 w) r) ∧
      (∃ r : Fin (w + 1) → LambdaField,
        pB m (antiT LH) ((M - j) * p) w - pB m (antiT LH) 0 w = Matrix.vecMulVec (e0 w) r)) ∨
      ((∃ r : Fin (w + 1) → LambdaField,
        pB m LH ((M - j) * p) w - pB m LH 0 w = Matrix.vecMulVec (e0 w) r) ∧
      (∃ r : Fin (w + 1) → LambdaField,
        pB m (antiT LH) (j * p) w - pB m (antiT LH) 0 w = Matrix.vecMulVec (e0 w) r)))
    (hXd : ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m LH) ⬝ᵥ v = 0 →
      (pB m LH (1 * p) w - pB m LH (s₀ * p) w) *ᵥ v = 0)
    (hXdi : ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m LH) ⬝ᵥ v = 0 →
      (pB m LH (i * p) w - pB m LH (s₀ * p) w) *ᵥ v = 0)
    (hreach : ∀ l, i ≤ l → l < i + mr →
      FirstRowReach (pB m LH (l * p) w - pB m LH (s₀ * p) w +
        (corner (pB m LH (s₀ * p) w) / constantCoeff (bW m LH)) • E0 w (bW m LH))) :
    ∀ l, i ≤ l → l < i + mr →
      (∃ r : Fin (w + 1) → LambdaField,
        pB m LH (l * p) w - pB m LH 0 w = Matrix.vecMulVec (e0 w) r) ∧
      (∃ r : Fin (w + 1) → LambdaField,
        pB m LH ((M - l) * p) w - pB m LH 0 w = Matrix.vecMulVec (e0 w) r) := by
  classical
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff (bW m LH) ≠ 0 := by
    rw [bW, map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  have hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    fun k hk _ => Domino.exists_variation_series m _ (by
      rw [map_pow, constantCoeff_X, zero_pow (by omega)])
  have hvarAll : ∀ u : LambdaField⟦X⟧, constantCoeff u = 0 →
      ∃ D : DerL, IsVariation D m jtSeries u := fun u hu => Domino.exists_variation_series m u hu
  set c : LambdaField := corner (pB m LH (s₀ * p) w) / constantCoeff (bW m LH) with hc
  obtain ⟨S, hSA, hSB, hS0, hSM, hSr⟩ := boardHeadSplit_sub hmM hp hF hH h0F h0H hlastF hlastH hχ
    hwin J hJ hcutF hcutH hcut0 hincl hvar hs1 hs2 hJs c hC hD
  have hSBp : ∀ j, 1 ≤ j → j < M → J j → S.Bp j = pB m LH (j * p) w := fun j h1 h2 h3 =>
    (hSB j h1 h2 h3).1
  have hSBm : ∀ j, 1 ≤ j → j < M → J j → S.Bm j = pB m (antiT LH) (j * p) w := fun j h1 h2 h3 =>
    (hSB j h1 h2 h3).2
  have hmwa : ∀ j, j < M → j * p + (w + 1) + (M - j) * p = m + 1 := fun j hj => by
    have : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  have hcornerA : corner S.A = 0 := by
    rw [hSA]
    have hE : corner (E0 w (bW m LH)) = constantCoeff (bW m LH) := corner_E0 _
    rw [corner_sub, corner_smul, hE, hc, div_mul_cancel₀ _ hW, sub_self]
  -- star duality on `J`
  have hstarS : ∀ j, 1 ≤ j → j < M → J j →
      S.Bm (M - j) = adj (gram w (bW m LH)) (S.Bp j) := by
    intro j h1 h2 h3
    have hJm := hJ j h1 h2 h3
    rw [hSBm (M - j) (by omega) (by omega) hJm, hSBp j h1 h2 h3]
    exact star_blocks (hmwa j h2) hH h0H hlastH (hcutH j h1 h2 h3).1 (hcutH j h1 h2 h3).2.1
      (hcutH (M - j) (by omega) (by omega) hJm).2.2.1
      (hcutH (M - j) (by omega) (by omega) hJm).2.2.2
  -- the corners
  have hlam : ∀ l, i ≤ l → l < i + mr → S.lamP l = 0 ∧ S.lamM l = 0 := fun l h1 h2 => by
    have hJl := hJrun l (by omega) (by omega)
    refine ⟨lamP_eq_of_corners hW S l hcornerA ?_, lamM_eq_of_corners hW S l hcornerA ?_⟩
    · show (S.Bp l) 0 (Fin.last w) = 0
      rw [hSBp l (by omega) (by omega) hJl]; exact hz1 l h1 h2
    · show (S.Bm l) 0 (Fin.last w) = 0
      rw [hSBm l (by omega) (by omega) hJl]; exact hz2 l h1 h2
  -- the self identity
  have hself : ∀ l, i ≤ l → l < i + mr → ∀ x : LambdaField⟦X⟧, ∃ c' : LambdaField,
      selfExpr S l x = c' • E0 w (bW m LH) := fun l h1 h2 => by
    have hJl := hJrun l (by omega) (by omega)
    have hwm : w < m := by
      have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      omega
    have hJm := hJ s₀ hs1 hs2 hJs
    exact selfAll_actual hwm (hmwa s₀ hs2) hH h0H hlastH hvarAll
      (hcutH s₀ hs1 hs2 hJs).1 (hcutH s₀ hs1 hs2 hJs).2.1 hcut0.2.2.1
      (hcutH (M - s₀) (by omega) (by omega) hJm).2.2.1
      (hcutH (M - s₀) (by omega) (by omega) hJm).2.2.2 hcut0.2.2.2 r₁ r₂ hC hD c (hwin l (by omega))
      (hcutH l (by omega) (by omega) hJl).1 (hcutH l (by omega) (by omega) hJl).2.1
      (hcutH l (by omega) (by omega) hJl).2.2.1 (hcutH l (by omega) (by omega) hJl).2.2.2
      S hSA (hSBp l (by omega) (by omega) hJl) (hSBm l (by omega) (by omega) hJl)
      (hlam l h1 h2).1 (hlam l h1 h2).2
  -- the source heads are references of the mate modulo `E_0`
  have hstarF : ∀ j, 1 ≤ j → j < M → J j →
      pB m (antiT LF) ((M - j) * p) w = adj (gram w (bW m LH)) (pB m LF (j * p) w) := by
    intro j h1 h2 h3
    have hJm := hJ j h1 h2 h3
    rw [← hGram]
    exact star_blocks (hmwa j h2) hF h0F hlastF (hcutF j h1 h2 h3).1 (hcutF j h1 h2 h3).2.1
      (hcutF (M - j) (by omega) (by omega) hJm).2.2.1
      (hcutF (M - j) (by omega) (by omega) hJm).2.2.2
  have hrefs := source_refs_of_initial_J hW S J hJ (fun j => pB m LF (j * p) w)
    (fun j => pB m (antiT LF) (j * p) w) (pB m LH 0 w) (pB m (antiT LH) 0 w) hs1 hs2 hJs c
    (by rw [hSA, hSBp s₀ hs1 hs2 hJs])
    hstarF hstarS
    (fun j h1 h2 h3 => by
      obtain ⟨r, hr⟩ := hsrcP j h1 h2 h3
      exact ⟨r, by rw [← hiniP]; exact hr⟩)
    (fun j h1 h2 h3 => by
      obtain ⟨r, hr⟩ := hsrcM j h1 h2 h3
      exact ⟨r, by rw [← hiniT]; exact hr⟩)
    ⟨r₁, by rw [hSBp s₀ hs1 hs2 hJs]; exact hC⟩
    ⟨r₂, by rw [hSBm (M - s₀) (by omega) (by omega) (hJ s₀ hs1 hs2 hJs)]; exact hD⟩
  -- the paired edge value
  have hPair : ∀ l, i ≤ l → l < i + mr → ∀ u : LambdaField⟦X⟧,
      rhoRow w (bW m LH) ⬝ᵥ coeffVec w u = 0 → EdgePairMod S u l 1 (l + 1) := by
    intro l h1 h2 u hu
    have hJj : ∀ j, j = 1 ∨ j = l ∨ j = l + 1 → 1 ≤ j ∧ j < M ∧ J j := by
      intro j hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨le_rfl, by omega, hJ1⟩
      · exact ⟨by omega, by omega, hJrun _ (by omega) (by omega)⟩
      · exact ⟨by omega, by omega, hJrun _ (by omega) (by omega)⟩
    exact edgePair_on_boards hmM hp hwp hF hH h0F h0H hlastF hlastH hχ (by omega) (by omega)
      (fun j hj => hcutF j (hJj j hj).1 (hJj j hj).2.1 (hJj j hj).2.2)
      (fun j hj => hcutH j (hJj j hj).1 (hJj j hj).2.1 (hJj j hj).2.2)
      S (fun j hj => hSBp j (hJj j hj).1 (hJj j hj).2.1 (hJj j hj).2.2)
      (fun j hj => hSBm j (hJj j hj).1 (hJj j hj).2.1 (hJj j hj).2.2)
      (fun j hj => (hrefs j (hJj j hj).1 (hJj j hj).2.1 (hJj j hj).2.2).1)
      (fun j hj => (hrefs j (hJj j hj).1 (hJj j hj).2.1 (hJj j hj).2.2).2)
      (fun j hj => hpsum j (by rcases hj with rfl | rfl <;> omega)
        (by rcases hj with rfl | rfl <;> omega) (by rcases hj with rfl | rfl <;> omega)) hu
  -- the driver head
  have hXdS : ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m LH) ⬝ᵥ v = 0 → S.X 1 *ᵥ v = 0 := by
    intro v hv
    have hp1 := S.plus 1
    have hEv : E0 w (bW m LH) *ᵥ v = 0 := by
      rw [E0_mulVec, rhoLin_apply, hv, zero_smul]
    have hX1 : S.X 1 = S.Bp 1 - (pB m LH (s₀ * p) w - c • E0 w (bW m LH)) -
        S.lamP 1 • E0 w (bW m LH) := by
      rw [← hSA, hp1]; abel
    rw [hX1, hSBp 1 le_rfl (by omega) hJ1, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, hEv, smul_zero, smul_zero, sub_zero, sub_zero]
    have := hXd v hv
    rw [Matrix.sub_mulVec] at this
    rw [sub_eq_zero] at this ⊢
    exact this
  have hXiS : ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m LH) ⬝ᵥ v = 0 → S.X i *ᵥ v = 0 := by
    intro v hv
    have hp1 := S.plus i
    have hEv : E0 w (bW m LH) *ᵥ v = 0 := by
      rw [E0_mulVec, rhoLin_apply, hv, zero_smul]
    have hJi := hJrun i le_rfl (by omega)
    have hX1 : S.X i = S.Bp i - (pB m LH (s₀ * p) w - c • E0 w (bW m LH)) -
        S.lamP i • E0 w (bW m LH) := by
      rw [← hSA, hp1]; abel
    rw [hX1, hSBp i (by omega) (by omega) hJi, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, hEv, smul_zero, smul_zero, sub_zero, sub_zero]
    have := hXdi v hv
    rw [Matrix.sub_mulVec] at this
    rw [sub_eq_zero] at this ⊢
    exact this
  -- the stops
  have hA1 : ∃ ra : Fin (w + 1) → LambdaField,
      S.A - pB m LH 0 w = Matrix.vecMulVec (e0 w) ra := by
    rw [hSA]
    exact fr_sub_E0 _ _ _ r₁ c hC
  have hA2 : ∃ rb : Fin (w + 1) → LambdaField,
      adj (gram w (bW m LH)) S.A - pB m (antiT LH) 0 w = Matrix.vecMulVec (e0 w) rb := by
    have hs := hstarS s₀ hs1 hs2 hJs
    rw [hSBm (M - s₀) (by omega) (by omega) (hJ s₀ hs1 hs2 hJs), hSBp s₀ hs1 hs2 hJs] at hs
    have : adj (gram w (bW m LH)) S.A = pB m (antiT LH) ((M - s₀) * p) w - c • E0 w (bW m LH) := by
      rw [hSA, adj_sub, adj_smul, adj_E0 hW]
      exact congrArg (· - c • E0 w (bW m LH)) hs.symm
    rw [this]
    exact fr_sub_E0 _ _ _ r₂ c hD
  have hXforms : ∀ j, 1 ≤ j → j < M → J j →
      (∃ r : Fin (w + 1) → LambdaField,
        pB m LH (j * p) w - pB m LH 0 w = Matrix.vecMulVec (e0 w) r) →
      (∃ r : Fin (w + 1) → LambdaField,
        pB m (antiT LH) ((M - j) * p) w - pB m (antiT LH) 0 w = Matrix.vecMulVec (e0 w) r) →
      S.X j = 0 := by
    intro j hj1 hj2 hJj ⟨r, hr⟩ ⟨r', hr'⟩
    obtain ⟨ra, hra⟩ := hA1
    obtain ⟨rb, hrb⟩ := hA2
    refine headSplit_X_zero_of_firstRows hW S (pB m LH 0 w) (pB m (antiT LH) 0 w) j r r' ra rb
      (hstarS j hj1 hj2 hJj) ?_ ?_ hra hrb
    · rw [hSBp j hj1 hj2 hJj]; exact hr
    · rw [hSBm (M - j) (by omega) (by omega) (hJ j hj1 hj2 hJj)]; exact hr'
  have hXrefl : ∀ j, j ≤ M → S.X (M - j) = 0 → S.X j = 0 := by
    intro j hj h
    have := hSr (M - j) (by omega)
    rw [show M - (M - j) = j by omega, h] at this
    rw [this]
    simp [adj]
  have hXstop : ∀ j, j = i + mr → S.X j = 0 := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    have hj2 : j < M := by omega
    have hJj : J j := hJrun j (by omega) (by omega)
    rcases hstopForm j hj with ⟨hr, hr'⟩ | ⟨hr, hr'⟩
    · exact hXforms j hj1 hj2 hJj hr hr'
    · refine hXrefl j hj2.le ?_
      refine hXforms (M - j) (by omega) (by omega) (hJ j hj1 hj2 hJj) hr ?_
      rw [show M - (M - j) = j by omega]; exact hr'
  have hreachS : ∀ l, i ≤ l → l < i + mr → FirstRowReach (S.X l) := by
    intro l h1 h2
    have hJl := hJrun l (by omega) (by omega)
    have hX : S.X l = pB m LH (l * p) w - pB m LH (s₀ * p) w + c • E0 w (bW m LH) := by
      have hp1 := S.plus l
      rw [(hlam l h1 h2).1, zero_smul, add_zero] at hp1
      have e : S.X l = S.Bp l - S.A := by rw [hp1]; abel
      rw [e, hSBp l (by omega) (by omega) hJl, hSA]
      abel
    rw [hX]
    exact hreach l h1 h2
  have hz : ∀ l, i ≤ l → l < i + mr → S.X l = 0 :=
    X_zero_along_run_start hW S i mr hlam hself hPair hXdS hXiS hreachS (hXstop (i + mr) rfl)
  intro l h1 h2
  obtain ⟨ra, hra⟩ := hA1
  have hJl := hJrun l (by omega) (by omega)
  have hJm := hJ l (by omega) (by omega) hJl
  refine ⟨?_, ?_⟩
  · obtain ⟨r', hr'⟩ := firstRow_of_X_zero S l (pB m LH 0 w) ra hra (hz l h1 h2)
    exact ⟨r', by rw [← hSBp l (by omega) (by omega) hJl]; exact hr'⟩
  · have hx : S.X (M - l) = 0 := by
      have := hSr l (by omega)
      rw [this, hz l h1 h2]; simp [adj]
    obtain ⟨r', hr'⟩ := firstRow_of_X_zero S (M - l) (pB m LH 0 w) ra hra hx
    exact ⟨r', by rw [← hSBp (M - l) (by omega) (by omega) hJm]; exact hr'⟩

end SkewRestorationClock.Compensation
