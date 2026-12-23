/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndMate.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndPaired
import SkewRestorationClock.Operators.UniqueEndGauge
import SkewRestorationClock.Operators.UniqueEndLoss
import SkewRestorationClock.Operators.TiedCuts

/-!
# The opposition of the start changes on the actual heads of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "the two changes are opposite".

`opp_startInd`: for the plus reading `L` of a board with the cuts at the ends of the windows `[0, w]`
and `[p, p + w]` in both readings, and the gauged changes `B_p - B_0` of the principal blocks of the
two readings (`B_a = blk P a a (w + 1)`) with no entry above the displacement `b` and with opposite
rows `i ≠ 0`, the changes of the start indicators `startInd` of the color of `s` of the two readings
(`e` for the plus reading, `turnPair e` for the minus reading) are opposite at every position
`1 ≤ k ≤ w`.  This is the input `hopp` of `unique_end_loss_starts`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

theorem opp_startInd {m w p : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hwp : p + (w + 1) ≤ m + 1)
    (c1 : IsCut L (0 + (w + 1))) (c2 : IsCut L p) (c3 : IsCut L (p + (w + 1)))
    (d1 : IsCut (antiT L) (0 + (w + 1))) (d2 : IsCut (antiT L) p)
    (d3 : IsCut (antiT L) (p + (w + 1)))
    {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q)
    (hvanP : ∀ a c : Fin (w + 1), (a : ℕ) + b < (c : ℕ) →
      (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) a c = 0)
    (hvanM : ∀ a c : Fin (w + 1), (a : ℕ) + b < (c : ℕ) →
      (blk (projOp m (antiT L) jtSeries) p p (w + 1) -
        blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) a c = 0)
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) i j +
        (blk (projOp m (antiT L) jtSeries) p p (w + 1) -
          blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) i j = 0) :
    ∀ k, 1 ≤ k → k ≤ w →
      startInd (startsColor (turnPair e) s) p 1 k - startInd (startsColor (turnPair e) s) p 0 k =
        -(startInd (startsColor e s) p 1 k - startInd (startsColor e s) p 0 k) := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have he' := turnPair_mono e he
  have hw' := turnPair_weak e hweak
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have c0 : IsCut L 0 := isCut_zero L
  have d0 : IsCut (antiT L) 0 := isCut_zero _
  set H0P := HeadBoard.ofWindow he hweak hL hw0 c0 c1 with hH0P
  set H1P := HeadBoard.ofWindow he hweak hL hwp c2 c3 with hH1P
  set H0M := HeadBoard.ofWindow he' hw' hL' hw0 d0 d1 with hH0M
  set H1M := HeadBoard.ofWindow he' hw' hL' hwp d2 d3 with hH1M
  have gP : mulMat w (unitU m L jtSeries)⁻¹ * (H1P.L - H0P.L) * mulMat w (valueV m L jtSeries) =
      blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) := by
    rw [projOp_head he hweak hL h0 hwp c2 c3, projOp_head he hweak hL h0 hw0 c0 c1]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have gM : mulMat w (unitU m (antiT L) jtSeries)⁻¹ * (H1M.L - H0M.L) *
        mulMat w (valueV m (antiT L) jtSeries) =
      blk (projOp m (antiT L) jtSeries) p p (w + 1) -
        blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) := by
    rw [projOp_head he' hw' hL' h0' hwp d2 d3, projOp_head he' hw' hL' h0' hw0 d0 d1]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have key := opposite_start_changes ι hs hirr hι H0P H1P H0M H1M
    (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) (unitU m (antiT L) jtSeries)⁻¹
    (valueV m (antiT L) jtSeries) (gauge_inv_const hL h0) (valueV_const hL h0)
    (gauge_inv_const hL' h0') (valueV_const hL' h0')
    (fun a c h => by rw [gP]; exact hvanP a c h) (fun a c h => by rw [gM]; exact hvanM a c h)
    (fun a c ha => by rw [gP, gM]; exact hopp a ha c)
  intro k hk1 hkw
  have s1 : ∀ (H : HeadBoard w) {SC : Finset ℕ} (a : ℕ),
      (∀ x, H.start s x = 1 ↔ (a + x ∈ SC ∧ x < w + 1)) →
      H.start s k = if a + k ∈ SC then 1 else 0 := by
    intro H SC a h
    by_cases hm : a + k ∈ SC
    · rw [if_pos hm]; exact (h k).mpr ⟨hm, by omega⟩
    · rw [if_neg hm]
      unfold HeadBoard.start at *
      by_contra hne
      have : (if ColorStart H.e s k then (1 : ℤ) else 0) = 1 := by
        unfold HeadBoard.start at hne
        split_ifs at hne ⊢ <;> simp_all
      exact hm ((h k).mp this).1
  have e0P := s1 H0P 0 (fun x => ofWindow_start he hweak hL hw0 c0 c1 hirr x)
  have e1P := s1 H1P p (fun x => ofWindow_start he hweak hL hwp c2 c3 hirr x)
  have e0M := s1 H0M 0 (fun x => ofWindow_start he' hw' hL' hw0 d0 d1 hirr x)
  have e1M := s1 H1M p (fun x => ofWindow_start he' hw' hL' hwp d2 d3 hirr x)
  have := key k (by omega)
  rw [e0P, e1P, e0M, e1M] at this
  simp only [startInd, zero_mul, one_mul, zero_add] at this ⊢
  exact this

theorem simplePole_add' {f g : LaurentSeries KK} {a b : KK} (hf : SimplePole f a)
    (hg : SimplePole g b) : SimplePole (f + g) (a + b) := by
  obtain ⟨f', hf', rfl⟩ := hf
  obtain ⟨g', hg', rfl⟩ := hg
  refine ⟨f' + g', hf'.add hg', ?_⟩
  rw [HahnSeries.single_add]
  abel

/-- **The paired start indicators at the local position `0` are common to mate and source.**  The
gauged `(0, b)` entries of the heads have simple poles at the color of span `b` with the start
indicator at `0` as residue (`gauge_row0`, `simplePole_dDiag`), when the bare first rows have no
entry above `b`; if the paired sums of these entries agree, so do the paired sums of the indicators. -/
theorem start_sum_eq {w : ℕ} (ι : LambdaField →+* LaurentSeries KK) {b : ℕ+}
    {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q)
    (HP HM HSP HSM : HeadBoard w) (uP vP uM vM uSP vSP uSM vSM : LambdaField⟦X⟧)
    (huP : constantCoeff uP = 1) (hvP : constantCoeff vP = 1)
    (huM : constantCoeff uM = 1) (hvM : constantCoeff vM = 1)
    (huSP : constantCoeff uSP = 1) (hvSP : constantCoeff vSP = 1)
    (huSM : constantCoeff uSM = 1) (hvSM : constantCoeff vSM = 1)
    (hrP : ∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) → HP.L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) → HM.L 0 y = 0)
    (hrSP : ∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) → HSP.L 0 y = 0)
    (hrSM : ∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) → HSM.L 0 y = 0)
    (hsum : dDiag (mulMat w uP * HP.L * mulMat w vP) b 0 +
        dDiag (mulMat w uM * HM.L * mulMat w vM) b 0 =
      dDiag (mulMat w uSP * HSP.L * mulMat w vSP) b 0 +
        dDiag (mulMat w uSM * HSM.L * mulMat w vSM) b 0) :
    HP.start s 0 + HM.start s 0 = HSP.start s 0 + HSM.start s 0 := by
  have pole : ∀ (H : HeadBoard w) (u v : LambdaField⟦X⟧), constantCoeff u = 1 → constantCoeff v = 1 →
      (∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) → H.L 0 y = 0) →
      SimplePole (ι (dDiag (mulMat w u * H.L * mulMat w v) b 0)) ((H.start s 0 : ℤ) : KK) := by
    intro H u v hu hv hr
    rw [gauge_row0 u v hu hv b H.L hr]
    exact simplePole_dDiag H hs hirr ι hι 0
  have p1 := pole HP uP vP huP hvP hrP
  have p2 := pole HM uM vM huM hvM hrM
  have p3 := pole HSP uSP vSP huSP hvSP hrSP
  have p4 := pole HSM uSM vSM huSM hvSM hrSM
  have h := congrArg (fun x => ι x) hsum
  simp only [map_add] at h
  have c1 := (simplePole_add' p1 p2).coeff_neg_one
  have c2 := (simplePole_add' p3 p4).coeff_neg_one
  rw [h] at c1
  have := c1.symm.trans c2
  apply Int.cast_injective (α := KK)
  push_cast
  exact this

/-- The gauged `(0, b)` entry of the principal block of a board at a cut window has a simple pole at
the color of span `b` with the start indicator at the local position `0` as residue. -/
theorem simplePole_blk_first {m w a : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw : a + (w + 1) ≤ m + 1) (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1)))
    (ι : LambdaField →+* LaurentSeries KK) {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀)
    (hirr : Irreducible s)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q)
    (hr : ∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hw c1 c2).L 0 y = 0) :
    dDiag (blk (projOp m L jtSeries) a a (w + 1)) b 0 =
        dDiag (mulMat w (unitU m L jtSeries)⁻¹ * (HeadBoard.ofWindow he hweak hL hw c1 c2).L *
          mulMat w (valueV m L jtSeries)) b 0 ∧
      SimplePole (ι (dDiag (blk (projOp m L jtSeries) a a (w + 1)) b 0))
        (((HeadBoard.ofWindow he hweak hL hw c1 c2).start s 0 : ℤ) : KK) := by
  have h := projOp_head he hweak hL h0 hw c1 c2
  refine ⟨by rw [h], ?_⟩
  rw [h, gauge_row0 _ _ (gauge_inv_const hL h0) (valueV_const hL h0) b _ hr]
  exact simplePole_dDiag _ hs hirr ι hι 0

/-- **The paired start indicators at the local position `0` of a head from the paired first rows.**
Four boards (the plus and minus readings of the mate, `P`, `M`, and of the source, `S`, `T`) with the
cuts at the ends of the window `[a, a + w]`; if the paired sums of the `(0, b)` entries of the
principal blocks agree, so do the paired sums of the start indicators of the color of span `b` at the
local position `0`.  The hypothesis is the `b`-th entry of `hf` (`enter_observed_first`). -/
theorem start_sum_blocks {m w a : ℕ} (hwa : a + (w + 1) ≤ m + 1)
    (ι : LambdaField →+* LaurentSeries KK) {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀)
    (hirr : Irreducible s)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q)
    {CP IP : Finset (Fin (m + 1))} {LP : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {eP : CP ≃ IP}
    (heP : ∀ c d : CP, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eP c : Fin (m + 1)) : ℕ) < ((eP d : Fin (m + 1)) : ℕ))
    (hwP : ∀ c : CP, ((c : Fin (m + 1)) : ℕ) ≤ ((eP c : Fin (m + 1)) : ℕ))
    (hLP : IsPaddedInverse (mulMat m jtSeries) LP CP IP) (h0P : (0 : Fin (m + 1)) ∉ CP)
    (c1P : IsCut LP a) (c2P : IsCut LP (a + (w + 1)))
    (hrP : ∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) →
      (HeadBoard.ofWindow heP hwP hLP hwa c1P c2P).L 0 y = 0)
    {CM IM : Finset (Fin (m + 1))} {LM : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {eM : CM ≃ IM}
    (heM : ∀ c d : CM, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eM c : Fin (m + 1)) : ℕ) < ((eM d : Fin (m + 1)) : ℕ))
    (hwM : ∀ c : CM, ((c : Fin (m + 1)) : ℕ) ≤ ((eM c : Fin (m + 1)) : ℕ))
    (hLM : IsPaddedInverse (mulMat m jtSeries) LM CM IM) (h0M : (0 : Fin (m + 1)) ∉ CM)
    (c1M : IsCut LM a) (c2M : IsCut LM (a + (w + 1)))
    (hrM : ∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) →
      (HeadBoard.ofWindow heM hwM hLM hwa c1M c2M).L 0 y = 0)
    {CS IS : Finset (Fin (m + 1))} {LS : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {eS : CS ≃ IS}
    (heS : ∀ c d : CS, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eS c : Fin (m + 1)) : ℕ) < ((eS d : Fin (m + 1)) : ℕ))
    (hwS : ∀ c : CS, ((c : Fin (m + 1)) : ℕ) ≤ ((eS c : Fin (m + 1)) : ℕ))
    (hLS : IsPaddedInverse (mulMat m jtSeries) LS CS IS) (h0S : (0 : Fin (m + 1)) ∉ CS)
    (c1S : IsCut LS a) (c2S : IsCut LS (a + (w + 1)))
    (hrS : ∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) →
      (HeadBoard.ofWindow heS hwS hLS hwa c1S c2S).L 0 y = 0)
    {CT IT : Finset (Fin (m + 1))} {LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {eT : CT ≃ IT}
    (heT : ∀ c d : CT, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eT c : Fin (m + 1)) : ℕ) < ((eT d : Fin (m + 1)) : ℕ))
    (hwT : ∀ c : CT, ((c : Fin (m + 1)) : ℕ) ≤ ((eT c : Fin (m + 1)) : ℕ))
    (hLT : IsPaddedInverse (mulMat m jtSeries) LT CT IT) (h0T : (0 : Fin (m + 1)) ∉ CT)
    (c1T : IsCut LT a) (c2T : IsCut LT (a + (w + 1)))
    (hrT : ∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) →
      (HeadBoard.ofWindow heT hwT hLT hwa c1T c2T).L 0 y = 0)
    (hsum : dDiag (blk (projOp m LP jtSeries) a a (w + 1)) b 0 +
        dDiag (blk (projOp m LM jtSeries) a a (w + 1)) b 0 =
      dDiag (blk (projOp m LS jtSeries) a a (w + 1)) b 0 +
        dDiag (blk (projOp m LT jtSeries) a a (w + 1)) b 0) :
    (HeadBoard.ofWindow heP hwP hLP hwa c1P c2P).start s 0 +
        (HeadBoard.ofWindow heM hwM hLM hwa c1M c2M).start s 0 =
      (HeadBoard.ofWindow heS hwS hLS hwa c1S c2S).start s 0 +
        (HeadBoard.ofWindow heT hwT hLT hwa c1T c2T).start s 0 := by
  obtain ⟨e1, p1⟩ := simplePole_blk_first heP hwP hLP h0P hwa c1P c2P ι hs hirr hι hrP
  obtain ⟨e2, p2⟩ := simplePole_blk_first heM hwM hLM h0M hwa c1M c2M ι hs hirr hι hrM
  obtain ⟨e3, p3⟩ := simplePole_blk_first heS hwS hLS h0S hwa c1S c2S ι hs hirr hι hrS
  obtain ⟨e4, p4⟩ := simplePole_blk_first heT hwT hLT h0T hwa c1T c2T ι hs hirr hι hrT
  have h := congrArg (fun x => ι x) hsum
  simp only [map_add] at h
  have c1 := (simplePole_add' p1 p2).coeff_neg_one
  have c2 := (simplePole_add' p3 p4).coeff_neg_one
  rw [h] at c1
  have := c1.symm.trans c2
  apply Int.cast_injective (α := KK)
  push_cast
  exact this

theorem opp_start_win {m w a a' : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hw0 : a + (w + 1) ≤ m + 1) (hwp : a' + (w + 1) ≤ m + 1)
    (c0 : IsCut L a) (c1 : IsCut L (a + (w + 1))) (c2 : IsCut L a')
    (c3 : IsCut L (a' + (w + 1)))
    (d0 : IsCut (antiT L) a) (d1 : IsCut (antiT L) (a + (w + 1)))
    (d2 : IsCut (antiT L) a') (d3 : IsCut (antiT L) (a' + (w + 1)))
    {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q)
    (hvanP : ∀ x y : Fin (w + 1), (x : ℕ) + b < (y : ℕ) →
      (blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m L jtSeries) a a (w + 1)) x y = 0)
    (hvanM : ∀ x y : Fin (w + 1), (x : ℕ) + b < (y : ℕ) →
      (blk (projOp m (antiT L) jtSeries) a' a' (w + 1) -
        blk (projOp m (antiT L) jtSeries) a a (w + 1)) x y = 0)
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m L jtSeries) a a (w + 1)) i j +
        (blk (projOp m (antiT L) jtSeries) a' a' (w + 1) -
          blk (projOp m (antiT L) jtSeries) a a (w + 1)) i j = 0) :
    ∀ k, 1 ≤ k → k ≤ w →
      (if a' + k ∈ startsColor (turnPair e) s then (1 : ℤ) else 0) -
          (if a + k ∈ startsColor (turnPair e) s then 1 else 0) =
        -((if a' + k ∈ startsColor e s then (1 : ℤ) else 0) -
          (if a + k ∈ startsColor e s then 1 else 0)) := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have he' := turnPair_mono e he
  have hw' := turnPair_weak e hweak
  set H0P := HeadBoard.ofWindow he hweak hL hw0 c0 c1 with hH0P
  set H1P := HeadBoard.ofWindow he hweak hL hwp c2 c3 with hH1P
  set H0M := HeadBoard.ofWindow he' hw' hL' hw0 d0 d1 with hH0M
  set H1M := HeadBoard.ofWindow he' hw' hL' hwp d2 d3 with hH1M
  have gP : mulMat w (unitU m L jtSeries)⁻¹ * (H1P.L - H0P.L) * mulMat w (valueV m L jtSeries) =
      blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m L jtSeries) a a (w + 1) := by
    rw [projOp_head he hweak hL h0 hwp c2 c3, projOp_head he hweak hL h0 hw0 c0 c1]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have gM : mulMat w (unitU m (antiT L) jtSeries)⁻¹ * (H1M.L - H0M.L) *
        mulMat w (valueV m (antiT L) jtSeries) =
      blk (projOp m (antiT L) jtSeries) a' a' (w + 1) -
        blk (projOp m (antiT L) jtSeries) a a (w + 1) := by
    rw [projOp_head he' hw' hL' h0' hwp d2 d3, projOp_head he' hw' hL' h0' hw0 d0 d1]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have key := opposite_start_changes ι hs hirr hι H0P H1P H0M H1M
    (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) (unitU m (antiT L) jtSeries)⁻¹
    (valueV m (antiT L) jtSeries) (gauge_inv_const hL h0) (valueV_const hL h0)
    (gauge_inv_const hL' h0') (valueV_const hL' h0')
    (fun x y h => by rw [gP]; exact hvanP x y h) (fun x y h => by rw [gM]; exact hvanM x y h)
    (fun x y hx => by rw [gP, gM]; exact hopp x hx y)
  intro k hk1 hkw
  have s1 : ∀ (H : HeadBoard w) {SC : Finset ℕ} (a : ℕ),
      (∀ x, H.start s x = 1 ↔ (a + x ∈ SC ∧ x < w + 1)) →
      H.start s k = if a + k ∈ SC then 1 else 0 := by
    intro H SC a h
    by_cases hm : a + k ∈ SC
    · rw [if_pos hm]; exact (h k).mpr ⟨hm, by omega⟩
    · rw [if_neg hm]
      unfold HeadBoard.start at *
      by_contra hne
      have : (if ColorStart H.e s k then (1 : ℤ) else 0) = 1 := by
        unfold HeadBoard.start at hne
        split_ifs at hne ⊢ <;> simp_all
      exact hm ((h k).mp this).1
  have e0P := s1 H0P a (fun x => ofWindow_start he hweak hL hw0 c0 c1 hirr x)
  have e1P := s1 H1P a' (fun x => ofWindow_start he hweak hL hwp c2 c3 hirr x)
  have e0M := s1 H0M a (fun x => ofWindow_start he' hw' hL' hw0 d0 d1 hirr x)
  have e1M := s1 H1M a' (fun x => ofWindow_start he' hw' hL' hwp d2 d3 hirr x)
  have := key k (by omega)
  rw [e0P, e1P, e0M, e1M] at this
  exact this

end SkewRestorationClock.Operators
