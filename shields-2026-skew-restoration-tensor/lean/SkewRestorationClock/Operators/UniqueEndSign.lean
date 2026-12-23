/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndSign.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndMate
import SkewRestorationClock.Operators.UniqueEndInterior
import SkewRestorationClock.Operators.UniqueEndTop
import SkewRestorationClock.Operators.UniqueEndEnter
import SkewRestorationClock.Operators.UniqueEndUpper
import SkewRestorationClock.Operators.EnterObserved

/-!
# `eq:sign-path` on an interior edge of the actual mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:sign-path`).

`hint_of_mate`: the input `hint` of `unique_end_loss_starts` for the interior edge `i → i + 1`
(windows `[i p, i p + w]`, `[(i + 1) p, (i + 1) p + w]`) of the plus reading of the mate: from the
energy of the edge (`interior_energy_zero`), the opposition of the start changes (`opp_start_win`
off `0`, and the stationarity of the paired sum at `0` as the input `hopp0`), the head `1` as the
reference of the moving multiplier, the complementary indicators of the head `1` at `0` (`hcomp`) and
the vanishing of the gauged change above the displacement `b`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

theorem HeadBoard.start_eq_zero {w : ℕ} (H : HeadBoard w) (s : Lambda) {x : ℕ} (hx : w < x) :
    H.start s x = 0 := by
  classical
  unfold HeadBoard.start
  rw [if_neg]
  rintro ⟨k, P, -, hx'⟩
  have := ((P.openC : H.C) : Fin (w + 1)).2
  omega

theorem HeadBoard.start_eq_ite {w a : ℕ} (H : HeadBoard w) (s : Lambda) {SC : Finset ℕ}
    (h : ∀ x, H.start s x = 1 ↔ (a + x ∈ SC ∧ x < w + 1)) {x : ℕ} (hx : x ≤ w) :
    H.start s x = if a + x ∈ SC then 1 else 0 := by
  classical
  by_cases hm : a + x ∈ SC
  · rw [if_pos hm]; exact (h x).mpr ⟨hm, by omega⟩
  · rw [if_neg hm]
    have hn : ¬ H.start s x = 1 := fun h1 => hm ((h x).mp h1).1
    unfold HeadBoard.start at hn ⊢
    split_ifs at hn ⊢ <;> simp_all

theorem ext_zero_of_cutAt {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {d r : ℕ}
    (hc : CutAt P d) (hr : r < d) {k : ℕ} (hk : d ≤ k) : ext P r k = 0 := by
  unfold ext
  split_ifs with h
  · exact hc ⟨r, h.1⟩ ⟨k, h.2⟩ hr hk
  · rfl

/-- **`hint` of the loss path on the actual mate, for the interior edge `i → i + 1`.** -/
theorem hint_of_mate {m w p i b : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hw : i * p + p + (w + 1) ≤ m + 1) (hpw : p + (w + 1) ≤ m + 1)
    (cH : FiveCuts L (i * p) p w) (cK : FiveCuts (antiT L) (i * p) p w)
    (cF : FiveCuts LF (i * p) p w) (cG : FiveCuts (antiT LF) (i * p) p w)
    (cr : IsCut L (p + (w + 1))) (cr' : IsCut (antiT L) (p + (w + 1)))
    (cr0 : IsCut L p) (cr0' : IsCut (antiT L) p)
    (statP : blk (projOp m LF jtSeries) (i * p + p) (i * p + p) (w + 1) =
      blk (projOp m LF jtSeries) (i * p) (i * p) (w + 1))
    (statM : blk (projOp m (antiT LF) jtSeries) (i * p + p) (i * p + p) (w + 1) =
      blk (projOp m (antiT LF) jtSeries) (i * p) (i * p) (w + 1))
    (hb1 : 1 ≤ b) (hbm : p + b ≤ m)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    {bb : ℕ+} (hbb : (bb : ℕ) = b) {s a₀ R₀ : Lambda} (hs : LinForm bb s a₀ R₀)
    (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom bb (expPoint a₀ R₀) q)
    (hvanP : ∀ x y : Fin (w + 1), (x : ℕ) + b < (y : ℕ) →
      (blk (projOp m L jtSeries) (i * p + p) (i * p + p) (w + 1) -
        blk (projOp m L jtSeries) (i * p) (i * p) (w + 1)) x y = 0)
    (hvanM : ∀ x y : Fin (w + 1), (x : ℕ) + b < (y : ℕ) →
      (blk (projOp m (antiT L) jtSeries) (i * p + p) (i * p + p) (w + 1) -
        blk (projOp m (antiT L) jtSeries) (i * p) (i * p) (w + 1)) x y = 0)
    (hopp : ∀ x : Fin (w + 1), x ≠ 0 → ∀ y,
      (blk (projOp m L jtSeries) (i * p + p) (i * p + p) (w + 1) -
          blk (projOp m L jtSeries) (i * p) (i * p) (w + 1)) x y +
        (blk (projOp m (antiT L) jtSeries) (i * p + p) (i * p + p) (w + 1) -
          blk (projOp m (antiT L) jtSeries) (i * p) (i * p) (w + 1)) x y = 0)
    (hopp0 : startInd (startsColor (turnPair e) s) p (i + 1) 0 -
        startInd (startsColor (turnPair e) s) p i 0 =
      -(startInd (startsColor e s) p (i + 1) 0 - startInd (startsColor e s) p i 0))
    (hrP : ∀ y : Fin (w + 1), b < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hpw cr0 cr).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), b < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hpw cr0' cr').L 0 y = 0)
    (hcomp : startInd (startsColor (turnPair e) s) p 1 0 =
      1 - startInd (startsColor e s) p 1 0) :
    SignPath (range (w + 1))
      (fun l => startInd (startsColor e s) p (i + 1) l - startInd (startsColor e s) p i l)
      (2 * startInd (startsColor e s) p 1 0 - 1) := by
  classical
  subst hbb
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have he' := turnPair_mono e he
  have hw' := turnPair_weak e hweak
  have ha1 : (i + 1) * p = i * p + p := by ring
  have hwa : i * p + (w + 1) ≤ m + 1 := by omega
  obtain ⟨cs, ca, caw, cas, casw⟩ := cH
  obtain ⟨ks, ka, kaw, kas, kasw⟩ := cK
  have cs' : IsCut L (i * p + p + (w + 1)) := by simpa [add_assoc] using casw
  set H0P := HeadBoard.ofWindow he hweak hL hwa ca caw with hH0P
  set H1P := HeadBoard.ofWindow he hweak hL hw cas (by simpa [add_assoc] using casw) with hH1P
  set H0M := HeadBoard.ofWindow he' hw' hL' hwa ka kaw with hH0M
  set H1M := HeadBoard.ofWindow he' hw' hL' hw kas (by simpa [add_assoc] using kasw) with hH1M
  set HrP := HeadBoard.ofWindow he hweak hL hpw cr0 cr with hHrP
  set HrM := HeadBoard.ofWindow he' hw' hL' hpw cr0' cr' with hHrM
  have gP : mulMat w (unitU m L jtSeries)⁻¹ * (H1P.L - H0P.L) * mulMat w (valueV m L jtSeries) =
      blk (projOp m L jtSeries) (i * p + p) (i * p + p) (w + 1) -
        blk (projOp m L jtSeries) (i * p) (i * p) (w + 1) := by
    rw [projOp_head he hweak hL h0 hw cas (by simpa [add_assoc] using casw),
      projOp_head he hweak hL h0 hwa ca caw]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have gM : mulMat w (unitU m (antiT L) jtSeries)⁻¹ * (H1M.L - H0M.L) *
        mulMat w (valueV m (antiT L) jtSeries) =
      blk (projOp m (antiT L) jtSeries) (i * p + p) (i * p + p) (w + 1) -
        blk (projOp m (antiT L) jtSeries) (i * p) (i * p) (w + 1) := by
    rw [projOp_head he' hw' hL' h0' hw kas (by simpa [add_assoc] using kasw),
      projOp_head he' hw' hL' h0' hwa ka kaw]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hE := interior_energy_zero hF hL h0F h0 hlastF hlast hχ (by omega) cF cG
    ⟨cr0, ca, caw, cas, casw⟩ ⟨cr0', ka, kaw, kas, kasw⟩ statP statM hb1 hbm hvar
  have hrowP : ∀ k : ℕ, p + (w + 1) ≤ k → ext (projOp m L jtSeries) p k = 0 := fun k hk =>
    ext_zero_of_cutAt _ (cutAt_projOp_of_isCut L jtSeries cr) (by omega) hk
  have hrowM : ∀ k : ℕ, p + (w + 1) ≤ k → ext (projOp m (antiT L) jtSeries) p k = 0 := fun k hk =>
    ext_zero_of_cutAt _ (cutAt_projOp_of_isCut _ jtSeries cr') (by omega) hk
  have zP := constantCoeff_zeta (b := (bb : ℕ)) _ hpw hrowP
  have zM := constantCoeff_zeta (b := (bb : ℕ)) _ hpw hrowM
  -- the start indicators of the windows
  have st : ∀ (H : HeadBoard w) (SC : Finset ℕ) (a : ℕ),
      (∀ x, H.start s x = 1 ↔ (a + x ∈ SC ∧ x < w + 1)) → ∀ x, x ≤ w →
      H.start s x = if a + x ∈ SC then 1 else 0 := by
    intro H SC a h x hx
    exact H.start_eq_ite s h hx
  have s0P := st H0P ( startsColor e s) (i * p)
    (fun x => ofWindow_start he hweak hL hwa ca caw hirr x)
  have s1P := st H1P ( startsColor e s) (i * p + p)
    (fun x => ofWindow_start he hweak hL hw cas (by simpa [add_assoc] using casw) hirr x)
  have s0M := st H0M ( startsColor (turnPair e) s) (i * p)
    (fun x => ofWindow_start he' hw' hL' hwa ka kaw hirr x)
  have s1M := st H1M ( startsColor (turnPair e) s) (i * p + p)
    (fun x => ofWindow_start he' hw' hL' hw kas (by simpa [add_assoc] using kasw) hirr x)
  have srP := st HrP ( startsColor e s) p
    (fun x => ofWindow_start he hweak hL hpw cr0 cr hirr x)
  have srM := st HrM ( startsColor (turnPair e) s) p
    (fun x => ofWindow_start he' hw' hL' hpw cr0' cr' hirr x)
  have hopp' : ∀ x, H1M.start s x - H0M.start s x = -(H1P.start s x - H0P.start s x) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      rw [s0P 0 (Nat.zero_le _), s1P 0 (Nat.zero_le _), s0M 0 (Nat.zero_le _),
        s1M 0 (Nat.zero_le _)]
      simp only [startInd, ha1, add_zero] at hopp0 ⊢
      exact hopp0
    · by_cases hxw : x ≤ w
      · have := opp_start_win he hweak hL h0 hlast hwa hw ca caw cas (by simpa [add_assoc] using casw)
          ka kaw kas (by simpa [add_assoc] using kasw) hs hirr ι hι 
          hvanP hvanM
          (fun x hx y => hopp x hx y) x (Nat.pos_of_ne_zero hx0) hxw
        rw [s0P x hxw, s1P x hxw, s0M x hxw, s1M x hxw]
        exact this
      · rw [H1M.start_eq_zero s (by omega), H0M.start_eq_zero s (by omega),
          H1P.start_eq_zero s (by omega), H0P.start_eq_zero s (by omega)]
        simp
  have hvP' : ∀ x y : Fin (w + 1), (x : ℕ) + (bb : ℕ) < (y : ℕ) →
      (mulMat w (unitU m L jtSeries)⁻¹ * (H1P.L - H0P.L) * mulMat w (valueV m L jtSeries)) x y = 0 :=
    fun x y h => by rw [gP]; exact hvanP x y h
  have hvM' : ∀ x y : Fin (w + 1), (x : ℕ) + (bb : ℕ) < (y : ℕ) →
      (mulMat w (unitU m (antiT L) jtSeries)⁻¹ * (H1M.L - H0M.L) *
        mulMat w (valueV m (antiT L) jtSeries)) x y = 0 :=
    fun x y h => by rw [gM]; exact hvanM x y h
  have hζP : constantCoeff (zetaSeries (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ (bb : ℕ)) p) =
      dDiag (mulMat w (unitU m L jtSeries)⁻¹ * HrP.L * mulMat w (valueV m L jtSeries)) bb 0 := by
    rw [← projOp_head he hweak hL h0 hpw cr0 cr]; exact zP
  have hζM : constantCoeff (zetaSeries (projOp m (antiT L) jtSeries) ((X : LambdaField⟦X⟧) ^ (bb : ℕ)) p) =
      dDiag (mulMat w (unitU m (antiT L) jtSeries)⁻¹ * HrM.L *
        mulMat w (valueV m (antiT L) jtSeries)) bb 0 := by
    rw [← projOp_head he' hw' hL' h0' hpw cr0' cr']; exact zM
  have hE' : edgeEnergy (w := w) bb (zetaSeries (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ (bb : ℕ)) p)
        (mulMat w (unitU m L jtSeries)⁻¹ * (H1P.L - H0P.L) * mulMat w (valueV m L jtSeries)) +
      edgeEnergy (w := w) bb (zetaSeries (projOp m (antiT L) jtSeries) ((X : LambdaField⟦X⟧) ^ (bb : ℕ)) p)
        (mulMat w (unitU m (antiT L) jtSeries)⁻¹ * (H1M.L - H0M.L) *
          mulMat w (valueV m (antiT L) jtSeries)) = edgeEnergy (w := w) bb 0 0 := by
    rw [gP, gM, edgeEnergy_zero]; exact hE
  have hcc : HrM.start s 0 = 1 - HrP.start s 0 := by
    rw [srM 0 (Nat.zero_le _), srP 0 (Nat.zero_le _)]
    simp only [startInd, one_mul, mul_one, add_zero, zero_mul] at hcomp ⊢
    exact hcomp
  have key := interior_edge_sign_path ι hs hirr hι H0P H1P H0M H1M HrP HrM
    (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) (unitU m (antiT L) jtSeries)⁻¹
    (valueV m (antiT L) jtSeries) (gauge_inv_const hL h0) (valueV_const hL h0)
    (gauge_inv_const hL' h0') (valueV_const hL' h0') hvP' hvM' hrP hrM _ _ 0 0 hζP hζM rfl hE'
    hopp' hcc
  unfold SignPath at key ⊢
  have e1 : ∀ x ∈ range (w + 1), H1P.start s x - H0P.start s x =
      startInd (startsColor e s) p (i + 1) x - startInd (startsColor e s) p i x := by
    intro x hx
    have hxw : x ≤ w := by simpa [Nat.lt_succ_iff] using hx
    rw [s0P x hxw, s1P x hxw]
    simp only [startInd, ha1]
  have e2 : HrP.start s 0 = startInd (startsColor e s) p 1 0 := by
    rw [srP 0 (Nat.zero_le _)]; simp [startInd]
  have hs2 : ∑ l ∈ range (w + 1),
      (startInd (startsColor e s) p (i + 1) l - startInd (startsColor e s) p i l) ^ 2 =
      ∑ x ∈ range (w + 1), (H1P.start s x - H0P.start s x) ^ 2 :=
    Finset.sum_congr rfl (fun x hx => by rw [e1 x hx])
  have hs1 : ∑ l ∈ range (w + 1),
      (startInd (startsColor e s) p (i + 1) l - startInd (startsColor e s) p i l) =
      ∑ x ∈ range (w + 1), (H1P.start s x - H0P.start s x) :=
    Finset.sum_congr rfl (fun x hx => by rw [e1 x hx])
  rw [hs2, hs1, ← e2]
  exact key

/-- **`hvan` for the first edge on the actual mate**: the gauged change `B_p - B_0` has no entry above
the displacement `b` (`upper_zero_above` for the `X` of `lem_enter_mate`, and the first row of the
change is the first row of `B_p`, which is zero above `b` by the bare first rows). -/
theorem hvan_first_of_mate {m w p : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : p + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF p) (cF2 : IsCut LF (p + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) p) (cG2 : IsCut (antiT LF) (p + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut L p) (cH2 : IsCut L (p + (w + 1))) (cH0 : IsCut L (w + 1))
    (cK1 : IsCut (antiT L) p) (cK2 : IsCut (antiT L) (p + (w + 1)))
    (cK0 : IsCut (antiT L) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb p w hws j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb p w hws j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb p w hws j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb p w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hs1 : 1 ≤ p)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    {bb : ℕ+} (hbw : (bb : ℕ) ≤ w) {s a₀ R₀ : Lambda} (hs : LinForm bb s a₀ R₀)
    (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom bb (expPoint a₀ R₀) q)
    (hrP : ∀ y : Fin (w + 1), (bb : ℕ) < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), (bb : ℕ) < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws cK1 cK2).L 0 y = 0) :
    (∀ x y : Fin (w + 1), (x : ℕ) + bb < (y : ℕ) →
      (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y = 0) ∧
    ∀ x y : Fin (w + 1), (x : ℕ) + bb < (y : ℕ) →
      (blk (projOp m (antiT L) jtSeries) p p (w + 1) -
        blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) x y = 0 := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have he' := turnPair_mono e he
  have hw' := turnPair_weak e hweak
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  have c0 : IsCut L 0 := isCut_zero L
  have cH0z : IsCut L (0 + (w + 1)) := by simpa using cH0
  obtain ⟨Y, hY0, hp, hm, -, hpolar⟩ := lem_enter_mate hF hL h0F h0 hlastF hlast hχ hws cF1 cF2 cF0
    cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar
  have hz1 := proj_blk_first_row_zero (w := w) hL h0 hwm cH0
  have r1 := gauged_row0_zero (unitU m L jtSeries)⁻¹ (valueV m L jtSeries)
    (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L bb hrP
  have r2 := gauged_row0_zero (unitU m (antiT L) jtSeries)⁻¹ (valueV m (antiT L) jtSeries)
    (HeadBoard.ofWindow he' hw' hL' hws cK1 cK2).L bb hrM
  rw [← projOp_head he hweak hL h0 hws cH1 cH2] at r1
  rw [← projOp_head he' hw' hL' h0' hws cK1 cK2] at r2
  have hz : ∀ k : Fin (w + 1), (bb : ℕ) < (k : ℕ) →
      (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m (antiT L) jtSeries) p p (w + 1)) 0 k
        = 0 := by
    intro k hk
    rw [Matrix.sub_apply, r1 k hk, r2 k hk, sub_zero]
  have hY : ∀ x y : Fin (w + 1), x ≠ 0 →
      Y x y = (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y := by
    intro x y hx
    have := congrFun (congrFun hp x) y
    rw [Matrix.add_apply, Matrix.smul_apply, one_smul] at this
    have hv : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) p p (w + 1) 0)) x y = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hx]
    rw [hv, zero_add] at this
    exact this.symm
  have hup := upper_zero_above (blk (projOp m L jtSeries) p p (w + 1) -
    blk (projOp m (antiT L) jtSeries) p p (w + 1)) Y hbw hz hY0 hpolar
  have hz1' := proj_blk_first_row_zero (w := w) hL' h0' hwm cK0
  have hYm : ∀ x y : Fin (w + 1), x ≠ 0 →
      Y x y = -(blk (projOp m (antiT L) jtSeries) p p (w + 1) -
        blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) x y := by
    intro x y hx
    have := congrFun (congrFun hm x) y
    rw [Matrix.add_apply, Matrix.smul_apply] at this
    have hv : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m (antiT L) jtSeries) p p (w + 1) 0)) x y = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hx]
    rw [hv, zero_add] at this
    rw [this]; simp
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩
  · by_cases hx : x = 0
    · subst hx
      rw [Matrix.sub_apply, r1 y (by omega), hz1 y]; simp
    · rw [← hY x y hx]; exact hup x y h
  · by_cases hx : x = 0
    · subst hx
      rw [Matrix.sub_apply, r2 y (by omega), hz1' y]; simp
    · have := hup x y h
      rw [hYm x y hx] at this
      simp only [Matrix.sub_apply, Matrix.neg_apply] at this ⊢
      linear_combination -this

/-- **`hvan` for the first edge on the actual mate, at the displacement `b = 0` as well**: the gauged change `B_p - B_0` has no entry above
the displacement `b` (`upper_zero_above` for the `X` of `lem_enter_mate`, and the first row of the
change is the first row of `B_p`, which is zero above `b` by the bare first rows). -/
theorem hvan_first_of_mate_nat {m w p b : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : p + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF p) (cF2 : IsCut LF (p + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) p) (cG2 : IsCut (antiT LF) (p + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut L p) (cH2 : IsCut L (p + (w + 1))) (cH0 : IsCut L (w + 1))
    (cK1 : IsCut (antiT L) p) (cK2 : IsCut (antiT L) (p + (w + 1)))
    (cK0 : IsCut (antiT L) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb p w hws j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb p w hws j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb p w hws j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb p w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hs1 : 1 ≤ p)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hbw : b ≤ w)
    (hrP : ∀ y : Fin (w + 1), b < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), b < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws cK1 cK2).L 0 y = 0) :
    (∀ x y : Fin (w + 1), (x : ℕ) + b < (y : ℕ) →
      (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y = 0) ∧
    ∀ x y : Fin (w + 1), (x : ℕ) + b < (y : ℕ) →
      (blk (projOp m (antiT L) jtSeries) p p (w + 1) -
        blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) x y = 0 := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have he' := turnPair_mono e he
  have hw' := turnPair_weak e hweak
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  have c0 : IsCut L 0 := isCut_zero L
  have cH0z : IsCut L (0 + (w + 1)) := by simpa using cH0
  obtain ⟨Y, hY0, hp, hm, -, hpolar⟩ := lem_enter_mate hF hL h0F h0 hlastF hlast hχ hws cF1 cF2 cF0
    cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar
  have hz1 := proj_blk_first_row_zero (w := w) hL h0 hwm cH0
  have r1 := gauged_row0_zero (unitU m L jtSeries)⁻¹ (valueV m L jtSeries)
    (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L b hrP
  have r2 := gauged_row0_zero (unitU m (antiT L) jtSeries)⁻¹ (valueV m (antiT L) jtSeries)
    (HeadBoard.ofWindow he' hw' hL' hws cK1 cK2).L b hrM
  rw [← projOp_head he hweak hL h0 hws cH1 cH2] at r1
  rw [← projOp_head he' hw' hL' h0' hws cK1 cK2] at r2
  have hz : ∀ k : Fin (w + 1), b < (k : ℕ) →
      (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m (antiT L) jtSeries) p p (w + 1)) 0 k
        = 0 := by
    intro k hk
    rw [Matrix.sub_apply, r1 k hk, r2 k hk, sub_zero]
  have hY : ∀ x y : Fin (w + 1), x ≠ 0 →
      Y x y = (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y := by
    intro x y hx
    have := congrFun (congrFun hp x) y
    rw [Matrix.add_apply, Matrix.smul_apply, one_smul] at this
    have hv : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) p p (w + 1) 0)) x y = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hx]
    rw [hv, zero_add] at this
    exact this.symm
  have hup := upper_zero_above (blk (projOp m L jtSeries) p p (w + 1) -
    blk (projOp m (antiT L) jtSeries) p p (w + 1)) Y hbw hz hY0 hpolar
  have hz1' := proj_blk_first_row_zero (w := w) hL' h0' hwm cK0
  have hYm : ∀ x y : Fin (w + 1), x ≠ 0 →
      Y x y = -(blk (projOp m (antiT L) jtSeries) p p (w + 1) -
        blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) x y := by
    intro x y hx
    have := congrFun (congrFun hm x) y
    rw [Matrix.add_apply, Matrix.smul_apply] at this
    have hv : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m (antiT L) jtSeries) p p (w + 1) 0)) x y = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hx]
    rw [hv, zero_add] at this
    rw [this]; simp
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩
  · by_cases hx : x = 0
    · subst hx
      rw [Matrix.sub_apply, r1 y (by omega), hz1 y]; simp
    · rw [← hY x y hx]; exact hup x y h
  · by_cases hx : x = 0
    · subst hx
      rw [Matrix.sub_apply, r2 y (by omega), hz1' y]; simp
    · have := hup x y h
      rw [hYm x y hx] at this
      simp only [Matrix.sub_apply, Matrix.neg_apply] at this ⊢
      linear_combination -this

/-- **`hfirst` and `hz0` of the loss path on the actual mate** (the first edge `0 → 1`): the
conclusion of `lem_enter_mate` (`B^± - A^± = e f_± ± X`, `eq:polar`) gives the top square
(`top_square`) and, at the poles of the color, `eq:sign-path`. -/
theorem hfirst_of_mate {m w p : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : p + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF p) (cF2 : IsCut LF (p + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) p) (cG2 : IsCut (antiT LF) (p + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut L p) (cH2 : IsCut L (p + (w + 1))) (cH0 : IsCut L (w + 1))
    (cK1 : IsCut (antiT L) p) (cK2 : IsCut (antiT L) (p + (w + 1)))
    (cK0 : IsCut (antiT L) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb p w hws j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb p w hws j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb p w hws j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb p w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hs1 : 1 ≤ p)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    {bb : ℕ+} (hbw : (bb : ℕ) ≤ w) {s a₀ R₀ : Lambda} (hs : LinForm bb s a₀ R₀)
    (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom bb (expPoint a₀ R₀) q)
    (hrP : ∀ y : Fin (w + 1), (bb : ℕ) < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), (bb : ℕ) < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws cK1 cK2).L 0 y = 0)
    (hcomp : startInd (startsColor (turnPair e) s) p 1 0 =
      1 - startInd (startsColor e s) p 1 0) :
    SignPath (range (w + 1))
      (fun l => startInd (startsColor e s) p 1 l - startInd (startsColor e s) p 0 l)
      (2 * startInd (startsColor e s) p 1 0 - 1) ∧
    (startInd (startsColor e s) p 1 0 - startInd (startsColor e s) p 0 0) ^ 2 =
      (2 * startInd (startsColor e s) p 1 0 - 1) *
        (startInd (startsColor e s) p 1 0 - startInd (startsColor e s) p 0 0) := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have he' := turnPair_mono e he
  have hw' := turnPair_weak e hweak
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  have c0 : IsCut L 0 := isCut_zero L
  have cH0z : IsCut L (0 + (w + 1)) := by simpa using cH0
  have hvanP := (hvan_first_of_mate he hweak hL h0 hlast hF h0F hlastF hχ hws cF1 cF2 cF0 cG1 cG2 cG0
    cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar hbw hs hirr ι hι hrP hrM).1
  obtain ⟨Y, hY0, hp, hm, -, hpolar⟩ := lem_enter_mate hF hL h0F h0 hlastF hlast hχ hws cF1 cF2 cF0
    cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar
  set H0P := HeadBoard.ofWindow he hweak hL hwm c0 cH0z with hH0P
  set H1P := HeadBoard.ofWindow he hweak hL hws cH1 cH2 with hH1P
  set HrM := HeadBoard.ofWindow he' hw' hL' hws cK1 cK2 with hHrM
  have gP : mulMat w (unitU m L jtSeries)⁻¹ * (H1P.L - H0P.L) * mulMat w (valueV m L jtSeries) =
      blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) := by
    rw [projOp_head he hweak hL h0 hws cH1 cH2, projOp_head he hweak hL h0 hwm c0 cH0z]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  obtain ⟨eP, pP⟩ := simplePole_blk_first he hweak hL h0 hws cH1 cH2 ι hs hirr hι hrP
  obtain ⟨eM, pM⟩ := simplePole_blk_first he' hw' hL' h0' hws cK1 cK2 ι hs hirr hι hrM
  have hcc : HrM.start s 0 = 1 - H1P.start s 0 := by
    have a1 := (HrM.start_eq_ite s (SC := startsColor (turnPair e) s) (a := p)
      (fun x => ofWindow_start he' hw' hL' hws cK1 cK2 hirr x) (Nat.zero_le w))
    have a2 := (H1P.start_eq_ite s (SC := startsColor e s) (a := p)
      (fun x => ofWindow_start he hweak hL hws cH1 cH2 hirr x) (Nat.zero_le w))
    rw [a1, a2]
    simp only [startInd, one_mul, add_zero] at hcomp
    exact hcomp
  have hz : ∀ k : Fin (w + 1), (bb : ℕ) < (k : ℕ) →
      (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m (antiT L) jtSeries) p p (w + 1)) 0 k
        = 0 := by
    intro k hk
    have r1 := gauged_row0_zero (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) H1P.L bb hrP k hk
    have r2 := gauged_row0_zero (unitU m (antiT L) jtSeries)⁻¹ (valueV m (antiT L) jtSeries)
      HrM.L bb hrM k hk
    rw [← projOp_head he hweak hL h0 hws cH1 cH2] at r1
    rw [← projOp_head he' hw' hL' h0' hws cK1 cK2] at r2
    rw [Matrix.sub_apply, r1, r2, sub_zero]
  have hY : ∀ x y : Fin (w + 1), x ≠ 0 →
      Y x y = (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y := by
    intro x y hx
    have := congrFun (congrFun hp x) y
    rw [Matrix.add_apply, Matrix.smul_apply, one_smul] at this
    have hv : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) p p (w + 1) 0)) x y = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hx]
    rw [hv, zero_add] at this
    exact this.symm
  have hup : ∀ x y : Fin (w + 1), (x : ℕ) + bb < (y : ℕ) → Y x y = 0 := by
    intro x y h
    by_cases hx : x = 0
    · subst hx; exact hY0 y
    · rw [hY x y hx]; exact hvanP x y h
  have hb0 : 0 < (bb : ℕ) := bb.pos
  have hpol := hpolar ((X : LambdaField⟦X⟧) ^ (bb : ℕ)) ((X : LambdaField⟦X⟧) ^ (bb : ℕ))
  have hid := top_square (blk (projOp m L jtSeries) p p (w + 1) -
    blk (projOp m (antiT L) jtSeries) p p (w + 1)) Y bb hb0 hbw hz hY0 hup hpol
  have hσ : SimplePole (ι ((blk (projOp m L jtSeries) p p (w + 1) -
      blk (projOp m (antiT L) jtSeries) p p (w + 1)) ⟨0, by omega⟩ ⟨bb, by omega⟩))
      ((2 * H1P.start s 0 - 1 : ℤ) : KK) := by
    have e1 : (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m (antiT L) jtSeries) p p (w + 1))
        ⟨0, by omega⟩ ⟨bb, by omega⟩ =
        dDiag (blk (projOp m L jtSeries) p p (w + 1)) bb 0 -
          dDiag (blk (projOp m (antiT L) jtSeries) p p (w + 1)) bb 0 := by
      simp [dDiag, Matrix.sub_apply, hbw, Nat.lt_succ_of_le hbw]
    rw [e1, map_sub]
    have := pP.sub pM
    rw [hcc] at this
    convert this using 1
    push_cast; ring
  have hz0 : (H1P.start s 0 - H0P.start s 0) ^ 2 =
      (2 * H1P.start s 0 - 1) * (H1P.start s 0 - H0P.start s 0) := by
    have a0 := H0P.start_eq_ite s (SC := startsColor e s) (a := 0)
      (fun x => ofWindow_start he hweak hL hwm c0 cH0z hirr x) (Nat.zero_le w)
    have a1 := H1P.start_eq_ite s (SC := startsColor e s) (a := p)
      (fun x => ofWindow_start he hweak hL hws cH1 cH2 hirr x) (Nat.zero_le w)
    have hn : (0 : ℕ) ∉ startsColor e s := by simpa using zero_notMem_startsColor s h0
    rw [a0, a1]
    simp only [add_zero, if_neg hn]
    split_ifs <;> norm_num
  have key := first_edge_sign_path ι hs hirr hι H0P H1P (unitU m L jtSeries)⁻¹
    (valueV m L jtSeries) (gauge_inv_const hL h0) (valueV_const hL h0)
    (fun x y h => by rw [gP]; exact hvanP x y h) Y
    (fun x y hx => by rw [gP]; exact hY x y hx) hY0 _ hid _ hσ hz0
  have st : ∀ (H : HeadBoard w) (SC : Finset ℕ) (a : ℕ),
      (∀ x, H.start s x = 1 ↔ (a + x ∈ SC ∧ x < w + 1)) → ∀ x, x ≤ w →
      H.start s x = if a + x ∈ SC then 1 else 0 := by
    intro H SC a h x hx
    exact H.start_eq_ite s h hx
  have s0P := st H0P (startsColor e s) 0
    (fun x => ofWindow_start he hweak hL hwm c0 cH0z hirr x)
  have s1P := st H1P (startsColor e s) p
    (fun x => ofWindow_start he hweak hL hws cH1 cH2 hirr x)
  have e1 : ∀ x ∈ range (w + 1), H1P.start s x - H0P.start s x =
      startInd (startsColor e s) p 1 x - startInd (startsColor e s) p 0 x := by
    intro x hx
    have hxw : x ≤ w := by simpa [Nat.lt_succ_iff] using hx
    rw [s0P x hxw, s1P x hxw]
    simp only [startInd, zero_mul, one_mul, zero_add]
  have e2 : H1P.start s 0 = startInd (startsColor e s) p 1 0 := by
    rw [s1P 0 (Nat.zero_le _)]; simp [startInd]
  have e3 : H0P.start s 0 = startInd (startsColor e s) p 0 0 := by
    rw [s0P 0 (Nat.zero_le _)]; simp [startInd]
  refine ⟨?_, by rw [← e2, ← e3]; exact hz0⟩
  unfold SignPath at key ⊢
  have hs2 : ∑ l ∈ range (w + 1),
      (startInd (startsColor e s) p 1 l - startInd (startsColor e s) p 0 l) ^ 2 =
      ∑ x ∈ range (w + 1), (H1P.start s x - H0P.start s x) ^ 2 :=
    Finset.sum_congr rfl (fun x hx => by rw [e1 x hx])
  have hs1' : ∑ l ∈ range (w + 1),
      (startInd (startsColor e s) p 1 l - startInd (startsColor e s) p 0 l) =
      ∑ x ∈ range (w + 1), (H1P.start s x - H0P.start s x) :=
    Finset.sum_congr rfl (fun x hx => by rw [e1 x hx])
  rw [hs2, hs1', ← e2]
  exact key

end SkewRestorationClock.Operators
