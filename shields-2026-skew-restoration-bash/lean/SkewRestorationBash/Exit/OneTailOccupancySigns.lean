/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailLastEdgeEAN
import SkewRestorationBash.Exit.OneTailOccupancy

/-!
# The occupancy sequences of the mate are monotone

For the all-east one-tail source and its specified mate, the binary occupancy of a placed copy of
the terminal prime at the offset-\(d\) corners, along the grid sites \(0,\dots,M\) of a reading,
changes on every edge by zero or by the one common sign \(2u_1-1\).  The half-turn reflects the
sequence of the forward reading and reverses the order of the sites, so its changes carry the
opposite sign.  Hence one of the two readings is nonincreasing along the grid and the other is
nondecreasing.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- The binary occupancy of the placed prime at the offset-\(d\) corner at diagonal position
\(i\) of the grid site \(j\); the cap window has no corner in its first row. -/
noncomputable def occBit {N : ℕ} (R : NoTailRead N) (p d : ℕ) (π : Lambda) (j i : ℕ) : ℤ :=
  if d ≤ i then
    (if j = 0 then (if i = d then 0 else seatBit R (i - d) i π)
      else seatBit R (j * p + (i - d)) (j * p + i) π)
  else 0

theorem seatBit_bin {N : ℕ} (R : NoTailRead N) (x y : ℕ) (π : Lambda) :
    seatBit R x y π = 0 ∨ seatBit R x y π = 1 := by
  classical
  unfold seatBit placedBit
  by_cases h : x < N + 1 ∧ y < N + 1
  · rw [dif_pos h]; by_cases h2 : OrdinaryPlacedPrivatePrime R ⟨x, h.1⟩ ⟨y, h.2⟩ π <;> simp [h2]
  · rw [dif_neg h]; left; rfl

theorem occBit_bin {N : ℕ} (R : NoTailRead N) (p d : ℕ) (π : Lambda) (j i : ℕ) :
    occBit R p d π j i = 0 ∨ occBit R p d π j i = 1 := by
  unfold occBit
  by_cases h : d ≤ i
  · rw [if_pos h]
    by_cases h0 : j = 0
    · rw [if_pos h0]
      by_cases hi : i = d
      · rw [if_pos hi]; left; rfl
      · rw [if_neg hi]; exact seatBit_bin R _ _ π
    · rw [if_neg h0]; exact seatBit_bin R _ _ π
  · rw [if_neg h]; left; rfl

/-- The reflection of the occupancy sequence, with the order of the sites reversed. -/
theorem occBit_reflect {N w d p M : ℕ} (Rmf Rmt : NoTailRead N) (π : Lambda)
    (hRt : Rmt.diagram = rotate Rmf.diagram) (hcR : IsConnectedSkew Rmf.diagram)
    (hspR : span Rmf.diagram = N + 1) (hN : N + 1 = M * p + w) (hM : 2 ≤ M) (hwp : w < p)
    (hd0 : 0 < d) (hdw : d < w) {j i : ℕ} (hj : j ≤ M) (hdi : d ≤ i) (hiw : i ≤ w) :
    occBit Rmt p d π j i = occBit Rmf p d π (M - j) (w + d - i) := by
  have hRf : Rmf.diagram = rotate Rmt.diagram := by rw [hRt, rotate_rotate]
  have hcT : IsConnectedSkew Rmt.diagram := by rw [hRt]; exact isConnectedSkew_rotate hcR
  have hspT : span Rmt.diagram = N + 1 := by rw [hRt, span_rotate]; exact hspR
  have sb : ∀ x x' y y' : ℕ, x = x' → y = y' → ∀ R : NoTailRead N,
      seatBit R x y π = seatBit R x' y' π := by
    intro x x' y y' hx hy R; subst hx; subst hy; rfl
  have hp1 : 1 ≤ p := by omega
  have hMp : p ≤ (M - 1) * p := Nat.le_mul_of_pos_left p (by omega)
  have hMp0 : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hMj : ∀ j', j' ≤ M → M * p = (M - j') * p + j' * p := by
    intro j' hj'
    rw [← Nat.add_mul, Nat.sub_add_cancel hj']
  have hsw : ∀ x y : ℕ, ¬ (x < N + 1 ∧ y < N + 1) → seatBit Rmf x y π = 0 := by
    intro x y h; unfold seatBit; rw [dif_neg h]
  have hswt : ∀ x y : ℕ, ¬ (x < N + 1 ∧ y < N + 1) → seatBit Rmt x y π = 0 := by
    intro x y h; unfold seatBit; rw [dif_neg h]
  unfold occBit
  rw [if_pos hdi, if_pos (show d ≤ w + d - i by omega)]
  by_cases hj0 : j = 0
  · have e0 : (M - j) * p = M * p := by rw [hj0, Nat.sub_zero]
    rw [if_pos hj0, if_neg (show ¬ M - j = 0 by omega)]
    by_cases hid : i = d
    · rw [if_pos hid, hsw _ _ (by intro h; have := h.2; omega)]
    · rw [if_neg hid]
      rw [seatBit_rotate Rmt Rmf hRf hcT hspT _ _ π (by omega) (by omega) (by omega) (by omega)]
      exact sb _ _ _ _ (by omega) (by omega) Rmf
  · rw [if_neg hj0]
    by_cases hjM : j = M
    · have e1 : j * p = M * p := by rw [hjM]
      rw [if_pos (by omega : M - j = 0)]
      by_cases hiw' : i = w
      · rw [if_pos (by omega : w + d - i = d), hswt _ _ (by intro h; have := h.2; omega)]
      · rw [if_neg (by omega : ¬ w + d - i = d)]
        rw [seatBit_rotate Rmt Rmf hRf hcT hspT _ _ π (by omega) (by omega) (by omega)
          (by omega)]
        exact sb _ _ _ _ (by omega) (by omega) Rmf
    · rw [if_neg (by omega : ¬ M - j = 0)]
      have hjM' : j < M := by omega
      have hj1 : p ≤ j * p := Nat.le_mul_of_pos_left p (by omega)
      have hj2 : (M - j) * p + j * p = M * p := (hMj j hj).symm
      have hj3 : j * p ≤ (M - 1) * p := Nat.mul_le_mul_right p (by omega)
      have hj4 : (M - 1) * p + p = M * p := by
        have := Nat.add_mul (M - 1) 1 p
        rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
        exact this.symm
      rw [seatBit_rotate Rmt Rmf hRf hcT hspT _ _ π (by omega) (by omega) (by omega) (by omega)]
      exact sb _ _ _ _ (by omega) (by omega) Rmf

theorem occBit_first_edge {N : ℕ} (R : NoTailRead N) (p d : ℕ) (π : Lambda) (i : ℕ) :
    occBit R p d π 1 i - occBit R p d π 0 i = firstEdgeBit R p d π i := by
  unfold occBit firstEdgeBit
  by_cases h : d ≤ i
  · simp [h]
  · simp [h]

theorem occBit_edge {N : ℕ} (R : NoTailRead N) (p d : ℕ) (π : Lambda) {j : ℕ} (hj : 1 ≤ j)
    (i : ℕ) : occBit R p d π (j + 1) i - occBit R p d π j i = edgeBit R p d j π i := by
  unfold occBit edgeBit
  by_cases h : d ≤ i
  · have h1 : ¬ j + 1 = 0 := by omega
    have h2 : ¬ j = 0 := by omega
    simp [h, h1, h2]
  · simp [h]

/-- **Signs of the occupancy changes.**  If the changes of the forward sequence on every edge
satisfy the equation with the common sign `b`, they are `0` or `b`, and the half-turned sequence,
which is the reflection of the forward one with the order of sites reversed, changes by `0` or
`-b`. -/
theorem occupancy_signs_of_edges {N w d p M : ℕ} (Rmf Rmt : NoTailRead N) (π : Lambda)
    (hRt : Rmt.diagram = rotate Rmf.diagram) (hcR : IsConnectedSkew Rmf.diagram)
    (hspR : span Rmf.diagram = N + 1) (hN : N + 1 = M * p + w) (hM : 2 ≤ M) (hwp : w < p)
    (hd0 : 0 < d) (hdw : d < w) (b : ℤ) (hb : b = 1 ∨ b = -1)
    (hedge : ∀ j < M, ∑ i : Fin (w + 1),
        (occBit Rmf p d π (j + 1) i.val - occBit Rmf p d π j i.val) ^ 2 =
      b * ∑ i : Fin (w + 1), (occBit Rmf p d π (j + 1) i.val - occBit Rmf p d π j i.val)) :
    (∀ j < M, ∀ i : Fin (w + 1),
      occBit Rmf p d π (j + 1) i.val - occBit Rmf p d π j i.val = 0 ∨
        occBit Rmf p d π (j + 1) i.val - occBit Rmf p d π j i.val = b) ∧
    (∀ j < M, ∀ i : Fin (w + 1),
      occBit Rmt p d π (j + 1) i.val - occBit Rmt p d π j i.val = 0 ∨
        occBit Rmt p d π (j + 1) i.val - occBit Rmt p d π j i.val = -b) := by
  have hF : ∀ j < M, ∀ i : Fin (w + 1),
      occBit Rmf p d π (j + 1) i.val - occBit Rmf p d π j i.val = 0 ∨
        occBit Rmf p d π (j + 1) i.val - occBit Rmf p d π j i.val = b := by
    intro j hj
    have := occupancy_change_sign (fun i : Fin (w + 1) =>
      occBit Rmf p d π (j + 1) i.val - occBit Rmf p d π j i.val) b hb (fun i => by
        rcases occBit_bin Rmf p d π (j + 1) i.val with h1 | h1 <;>
          rcases occBit_bin Rmf p d π j i.val with h2 | h2 <;> simp [h1, h2]) (hedge j hj)
    exact this
  refine ⟨hF, ?_⟩
  intro j hj i
  by_cases hdi : d ≤ i.val
  · have hiw : i.val ≤ w := Nat.lt_succ_iff.mp i.isLt
    have e1 := occBit_reflect (j := j + 1) Rmf Rmt π hRt hcR hspR hN hM hwp hd0 hdw (by omega) hdi hiw
    have e0 := occBit_reflect (j := j) Rmf Rmt π hRt hcR hspR hN hM hwp hd0 hdw (by omega) hdi hiw
    rw [e1, e0]
    have hk : w + d - i.val < w + 1 := by omega
    have := hF (M - (j + 1)) (by omega) ⟨w + d - i.val, hk⟩
    have hMj : M - j = M - (j + 1) + 1 := by omega
    rw [hMj]
    rcases this with h | h
    · left; simp only at h; linarith
    · right; simp only at h; linarith
  · left
    unfold occBit
    rw [if_neg hdi, if_neg hdi]; ring

/-- **The occupancy sequences of the mate are monotone.**  With the reader start `c` and the
terminal prime `U` of the source, and `u₁` the indicator at the first-row corner of the first
interior window, one of the two readings has nonincreasing occupancy at every position along the
grid and the other has nondecreasing occupancy: the forward reading is nonincreasing when
`u₁ = 0` and nondecreasing when `u₁ = 1`. -/
theorem mate_occupancy_monotone {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU ∧
      ((seatBit (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
            (1 * χ.ω.period.toNat + (χ.ω.width - c.val)) (cellSchur U) = 0 ∧
          (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
            occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) (j + 1) i.val ≤
            occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) j i.val) ∧
          (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
            occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) j i.val ≤
            occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) (j + 1) i.val)) ∨
        (seatBit (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
            (1 * χ.ω.period.toNat + (χ.ω.width - c.val)) (cellSchur U) = 1 ∧
          (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
            occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) j i.val ≤
            occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) (j + 1) i.val) ∧
          (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
            occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) (j + 1) i.val ≤
            occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) j i.val))) := by
  obtain ⟨c, U, hU, hspec⟩ :=
    mate_first_row_bit_sum hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  refine ⟨c, U, hU, hspec, ?_⟩
  have eF := mate_first_edge_ean hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c U hU
    hspec
  have eI := mate_interior_ean hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c U hU
    hspec
  have eL := mate_last_edge_ean hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c U hU
    hspec
  obtain ⟨-, -, hc0, hcw, hspanU, -⟩ := hspec
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hRf : (oneTailOriginalRead H hH hNH false).diagram = H := by
    simp [oneTailOriginalRead]
  have hRt : (oneTailOriginalRead H hH hNH true).diagram =
      rotate (oneTailOriginalRead H hH hNH false).diagram := by
    simp [oneTailOriginalRead]
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hbin := seatBit_bin (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
    (1 * χ.ω.period.toNat + (χ.ω.width - c.val)) (cellSchur U)
  set u := seatBit (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
    (1 * χ.ω.period.toNat + (χ.ω.width - c.val)) (cellSchur U) with hu
  have hb : (2 * u - 1) = 1 ∨ (2 * u - 1) = -1 := by
    rcases hbin with h | h <;> [right; left] <;> rw [h] <;> norm_num
  have hedge : ∀ j < span χ.D, ∑ i : Fin (χ.ω.width + 1),
      (occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width - c.val)
        (cellSchur U) (j + 1) i.val -
        occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width - c.val)
          (cellSchur U) j i.val) ^ 2 =
      (2 * u - 1) * ∑ i : Fin (χ.ω.width + 1),
        (occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width - c.val)
          (cellSchur U) (j + 1) i.val -
          occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) j i.val) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [occBit_first_edge, zero_add]
      exact eF.1
    · have hj1 : 1 ≤ j := by omega
      simp only [occBit_edge _ _ _ _ hj1]
      by_cases hjl : j + 1 < span χ.D
      · exact eI j hj1 hjl
      · have : span χ.D - 1 = j := by omega
        have := eL
        rw [‹span χ.D - 1 = j›] at this
        exact this
  obtain ⟨sF, sT⟩ := occupancy_signs_of_edges (oneTailOriginalRead H hH hNH false)
    (oneTailOriginalRead H hH hNH true) (cellSchur U) hRt (by rw [hRf]; exact hH)
    (by rw [hRf]; exact hNH) hN hM hwp (by omega) (by omega) _ hb hedge
  rcases hbin with h | h
  · left
    refine ⟨h, fun j hj i => ?_, fun j hj i => ?_⟩
    · rcases sF j hj i with h' | h' <;> (try rw [h] at h') <;> linarith
    · rcases sT j hj i with h' | h' <;> (try rw [h] at h') <;> linarith
  · right
    refine ⟨h, fun j hj i => ?_, fun j hj i => ?_⟩
    · rcases sF j hj i with h' | h' <;> (try rw [h] at h') <;> linarith
    · rcases sT j hj i with h' | h' <;> (try rw [h] at h') <;> linarith

end SkewRestorationBash
