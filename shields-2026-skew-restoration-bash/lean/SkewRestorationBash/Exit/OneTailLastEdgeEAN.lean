/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailFirstEdgeEAN
import SkewRestorationBash.Exit.OneTailPlacedRotate

/-!
# The last-edge equation for the placed-prime occupancy changes

On the last grid edge \(M-1\to M\) the placed-prime indicators of the forward reading at the
offset-\(d\) corners are the indicators of the half-turned reading at the reflected corners, which
are the corners of its first edge.  At the first edge the two readings' changes sum to the
indicator of the first-row slot, so the last-edge changes of the forward reading satisfy the same
equation
\[
\sum_iz_i^2=(2u_1-1)\sum_iz_i
\]
as the interior and first edges.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- The placed-prime indicator of the half-turn at the reflected corner. -/
theorem placedBit_rotate {N : ℕ} (R R' : NoTailRead N) (hR' : R'.diagram = rotate R.diagram)
    (hc : IsConnectedSkew R.diagram) (hspan : span R.diagram = N + 1) (i j : Fin (N + 1))
    (π : Lambda) (hi : 0 < i.val) (hj : 0 < j.val) :
    placedBit R i j π =
      placedBit R' ⟨N + 1 - j.val, by omega⟩ ⟨N + 1 - i.val, by omega⟩ π := by
  classical
  have hR : R.diagram = rotate R'.diagram := by rw [hR', rotate_rotate]
  have hc' : IsConnectedSkew R'.diagram := by rw [hR']; exact isConnectedSkew_rotate hc
  have hspan' : span R'.diagram = N + 1 := by rw [hR', span_rotate]; exact hspan
  have hiN := i.isLt
  have hjN := j.isLt
  unfold placedBit
  by_cases h : OrdinaryPlacedPrivatePrime R i j π
  · rw [if_pos h, if_pos (placedPrime_rotate R R' hR' hc hspan i j π hi hj h)]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    have := placedPrime_rotate R' R hR hc' hspan' ⟨N + 1 - j.val, by omega⟩
      ⟨N + 1 - i.val, by omega⟩ π (by simp only; omega) (by simp only; omega) h'
    have e1 : (⟨N + 1 - (N + 1 - i.val), by omega⟩ : Fin (N + 1)) = i :=
      Fin.ext (by simp only; omega)
    have e2 : (⟨N + 1 - (N + 1 - j.val), by omega⟩ : Fin (N + 1)) = j :=
      Fin.ext (by simp only; omega)
    rw [e1, e2] at this
    exact this

/-- The indicator at a pair of positions, against the reflected pair. -/
theorem seatBit_rotate {N : ℕ} (R R' : NoTailRead N) (hR' : R'.diagram = rotate R.diagram)
    (hc : IsConnectedSkew R.diagram) (hspan : span R.diagram = N + 1) (x y : ℕ)
    (π : Lambda) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxN : x ≤ N) (hyN : y ≤ N) :
    seatBit R x y π = seatBit R' (N + 1 - y) (N + 1 - x) π := by
  unfold seatBit
  rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
  exact placedBit_rotate R R' hR' hc hspan ⟨x, by omega⟩ ⟨y, by omega⟩ π hx hy

/-- A reflection of the supports turns a sum into a sum. -/
theorem sum_reflect_support {w d : ℕ} (hdw : d ≤ w) (E G : ℕ → ℤ)
    (hE : ∀ i, i < d → E i = 0) (hG : ∀ k, k < d → G k = 0)
    (hEG : ∀ i, d ≤ i → i ≤ w → E i = -G (w + d - i)) :
    ∑ i ∈ Finset.range (w + 1), E i = -∑ k ∈ Finset.range (w + 1), G k ∧
      ∑ i ∈ Finset.range (w + 1), E i ^ 2 = ∑ k ∈ Finset.range (w + 1), G k ^ 2 := by
  have hsplit : ∀ F : ℕ → ℤ, (∀ i, i < d → F i = 0) →
      ∑ i ∈ Finset.range (w + 1), F i = ∑ i ∈ Finset.Ico d (w + 1), F i := by
    intro F hF
    rw [← Finset.sum_range_add_sum_Ico _ (show d ≤ w + 1 by omega)]
    rw [Finset.sum_eq_zero (fun i hi => hF i (Finset.mem_range.mp hi)), zero_add]
  have hrefl : ∀ F : ℕ → ℤ, ∑ i ∈ Finset.Ico d (w + 1), F (w + d - i) =
      ∑ k ∈ Finset.Ico d (w + 1), F k := by
    intro F
    have := Finset.sum_Ico_reflect F d (show w + 1 ≤ w + d + 1 by omega)
    have e1 : w + d + 1 - (w + 1) = d := by omega
    have e2 : w + d + 1 - d = w + 1 := by omega
    rw [e1, e2] at this
    exact this
  have hE2 : ∀ i, i < d → E i ^ 2 = 0 := fun i hi => by rw [hE i hi]; ring
  have hG2 : ∀ i, i < d → G i ^ 2 = 0 := fun i hi => by rw [hG i hi]; ring
  constructor
  · rw [hsplit E hE, hsplit G hG, ← hrefl G, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_Ico.mp hi
      exact hEG i this.1 (by omega)
  · rw [hsplit (fun i => E i ^ 2) hE2, hsplit (fun i => G i ^ 2) hG2,
      ← hrefl (fun i => G i ^ 2)]
    exact Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_Ico.mp hi
      simp only [hEG i this.1 (by omega), neg_sq]

/-- **The last-edge equation from the first-edge data.** -/
theorem last_edge_of_first {N w d p M : ℕ} (Rmf Rmt : NoTailRead N) (π : Lambda)
    (hRt : Rmt.diagram = rotate Rmf.diagram) (hcR : IsConnectedSkew Rmf.diagram)
    (hspR : span Rmf.diagram = N + 1) (hN : N + 1 = M * p + w) (hM : 2 ≤ M) (hwp : w < p)
    (hd0 : 0 < d) (hdw : d < w)
    (heq : ∑ i : Fin (w + 1), (firstEdgeBit Rmf p d π i.val) ^ 2 =
      (2 * seatBit Rmf (1 * p) (1 * p + d) π - 1) * ∑ i : Fin (w + 1), firstEdgeBit Rmf p d π i.val)
    (hpair : ∀ i : Fin (w + 1), firstEdgeBit Rmf p d π i.val + firstEdgeBit Rmt p d π i.val =
      if i.val = d then 1 else 0) :
    ∑ i : Fin (w + 1), (edgeBit Rmf p d (M - 1) π i.val) ^ 2 =
      (2 * seatBit Rmf (1 * p) (1 * p + d) π - 1) *
        ∑ i : Fin (w + 1), edgeBit Rmf p d (M - 1) π i.val := by
  classical
  obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hMp : M * p = M' * p + p := by rw [hM', Nat.add_mul, one_mul]
  have hM1 : M - 1 = M' := by omega
  have hM1p : (M - 1 + 1) * p = M * p := by rw [Nat.sub_add_cancel (by omega)]
  have hp1 : 1 ≤ p := by omega
  have hMp1 : p ≤ M' * p := Nat.le_mul_of_pos_left p (by omega)
  have sb : ∀ x x' y y' : ℕ, x = x' → y = y' → ∀ R : NoTailRead N,
      seatBit R x y π = seatBit R x' y' π := by
    intro x x' y y' hx hy R; subst hx; subst hy; rfl
  let E : ℕ → ℤ := fun i => edgeBit Rmf p d (M - 1) π i
  let G : ℕ → ℤ := fun k => firstEdgeBit Rmt p d π k
  let h : ℕ → ℤ := fun k => firstEdgeBit Rmf p d π k
  have hE : ∀ i, i < d → E i = 0 := fun i hi => by
    simp only [E, edgeBit]; rw [if_neg (by omega)]
  have hG : ∀ k, k < d → G k = 0 := fun k hk => by
    simp only [G, firstEdgeBit]; rw [if_neg (by omega)]
  have hEG : ∀ i, d ≤ i → i ≤ w → E i = -G (w + d - i) := by
    intro i hdi hiw
    have hk : d ≤ w + d - i := by omega
    simp only [E, G, edgeBit, firstEdgeBit]
    rw [if_pos hdi, if_pos hk, hM1p]
    have t2 : seatBit Rmf ((M - 1) * p + (i - d)) ((M - 1) * p + i) π =
        seatBit Rmt (1 * p + (w + d - i - d)) (1 * p + (w + d - i)) π := by
      rw [seatBit_rotate Rmf Rmt hRt hcR hspR _ _ π (by rw [hM1]; omega) (by rw [hM1]; omega)
        (by rw [hM1]; omega) (by rw [hM1]; omega)]
      exact sb _ _ _ _ (by rw [hM1]; omega) (by rw [hM1]; omega) Rmt
    rw [t2]
    by_cases hiw' : i = w
    · rw [hiw']
      have : w + d - w = d := by omega
      rw [this, if_pos rfl]
      have h0 : seatBit Rmf (M * p + (w - d)) (M * p + w) π = 0 := by
        unfold seatBit; rw [dif_neg (by omega)]
      rw [h0]; ring
    · have hne : ¬ w + d - i = d := by omega
      rw [if_neg hne]
      have t1 : seatBit Rmf (M * p + (i - d)) (M * p + i) π =
          seatBit Rmt (w + d - i - d) (w + d - i) π := by
        rw [seatBit_rotate Rmf Rmt hRt hcR hspR _ _ π (by omega) (by omega) (by omega) (by omega)]
        exact sb _ _ _ _ (by omega) (by omega) Rmt
      rw [t1]; ring
  have hGh : ∀ k, k ≤ w → G k = (if k = d then 1 else 0) - h k := by
    intro k hk
    have := hpair ⟨k, by omega⟩
    simp only [G, h]
    simp only at this
    linarith
  obtain ⟨hs1, hs2⟩ := sum_reflect_support (le_of_lt hdw) E G hE hG hEG
  have hδ : ∑ k ∈ Finset.range (w + 1), (if k = d then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']; simp; omega
  have hδh : ∑ k ∈ Finset.range (w + 1), (if k = d then (1 : ℤ) else 0) * h k = h d := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']; simp; omega
  have hSG : ∑ k ∈ Finset.range (w + 1), G k = 1 - ∑ k ∈ Finset.range (w + 1), h k := by
    rw [Finset.sum_congr rfl fun k hk => hGh k (by simpa [Nat.lt_succ_iff] using hk),
      Finset.sum_sub_distrib, hδ]
  have hSG2 : ∑ k ∈ Finset.range (w + 1), G k ^ 2 =
      1 - 2 * h d + ∑ k ∈ Finset.range (w + 1), h k ^ 2 := by
    have : ∀ k ∈ Finset.range (w + 1), G k ^ 2 =
        (if k = d then (1 : ℤ) else 0) -
          2 * ((if k = d then (1 : ℤ) else 0) * h k) + h k ^ 2 := by
      intro k hk
      rw [hGh k (by simpa [Nat.lt_succ_iff] using hk)]
      by_cases hkd : k = d <;> simp [hkd] <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hδ, hδh]
  have hsum : ∀ F : ℕ → ℤ, ∑ i : Fin (w + 1), F i.val = ∑ i ∈ Finset.range (w + 1), F i :=
    fun F => Fin.sum_univ_eq_sum_range F (w + 1)
  have heq' : ∑ k ∈ Finset.range (w + 1), h k ^ 2 =
      (2 * seatBit Rmf (1 * p) (1 * p + d) π - 1) * ∑ k ∈ Finset.range (w + 1), h k := by
    have e1 : ∑ i : Fin (w + 1), firstEdgeBit Rmf p d π i.val ^ 2 =
        ∑ k ∈ Finset.range (w + 1), h k ^ 2 := hsum (fun i => firstEdgeBit Rmf p d π i ^ 2)
    have e2 : ∑ i : Fin (w + 1), firstEdgeBit Rmf p d π i.val =
        ∑ k ∈ Finset.range (w + 1), h k := hsum (fun i => firstEdgeBit Rmf p d π i)
    rw [e1, e2] at heq
    exact heq
  have hhd : h d = seatBit Rmf (1 * p) (1 * p + d) π := by
    simp [h, firstEdgeBit]
  have e1 : ∑ i : Fin (w + 1), E i.val ^ 2 = ∑ i ∈ Finset.range (w + 1), E i ^ 2 :=
    hsum (fun i => E i ^ 2)
  have e2 : ∑ i : Fin (w + 1), E i.val = ∑ i ∈ Finset.range (w + 1), E i := hsum E
  change ∑ i : Fin (w + 1), E i.val ^ 2 = _ * ∑ i : Fin (w + 1), E i.val
  rw [e1, e2, hs1, hs2, hSG2, heq', ← hhd]
  linear_combination (2 * h d - 1) * hSG

/-- **The last-edge equation (EAN).** -/
theorem mate_last_edge_ean {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∀ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU →
        ∑ i : Fin (χ.ω.width + 1),
            (edgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
              (χ.ω.width - c.val) (span χ.D - 1) (cellSchur U) i.val) ^ 2 =
          (2 * seatBit (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
              (1 * χ.ω.period.toNat + (χ.ω.width - c.val)) (cellSchur U) - 1) *
            ∑ i : Fin (χ.ω.width + 1),
              edgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
                (χ.ω.width - c.val) (span χ.D - 1) (cellSchur U) i.val := by
  intro c U hU hspec
  obtain ⟨heq, hpair⟩ :=
    mate_first_edge_ean hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c U hU hspec
  obtain ⟨-, -, hc0, hcw, hspanU, -⟩ := hspec
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hRf : (oneTailOriginalRead H hH hNH false).diagram = H := by
    simp [oneTailOriginalRead]
  have hRt : (oneTailOriginalRead H hH hNH true).diagram =
      rotate (oneTailOriginalRead H hH hNH false).diagram := by
    simp [oneTailOriginalRead]
  exact last_edge_of_first (oneTailOriginalRead H hH hNH false) (oneTailOriginalRead H hH hNH true)
    (cellSchur U) hRt (by rw [hRf]; exact hH) (by rw [hRf]; exact hNH)
    (hNF.symm.trans hFspan) hM hwp (by omega) (by omega) heq hpair

end SkewRestorationBash
