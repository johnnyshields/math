/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPlacedBlock
import SkewRestorationBash.Exit.CellsTerminalRun
import SkewRestorationBash.Exit.CellsRunAssembly
import SkewRestorationBash.Exit.CellsFreeHeads

/-!
# The terminal block of a run from the free nodes

`terminal_kill_of_run` takes, at each node, the two strict cuts of the mate, the cuts of the source,
and the connected diagrams `U_j`, `V` with the words of the mate and the source on the terminal block.
Here they are derived from the nodes' own data: at a node free in both reads, the ceiling on the
window difference in the last column and the source's cut and nonzero corner give the mate's cut and
connected blocks on both reads (`node_block_diagrams`).  The source's block is the same at every
node because its words are: the source repeats with period `p`, the one input kept here.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

open Classical in
/-- **The terminal block of every node of a run is native, from the node data.**  The ceiling
`X_j b w = 0` at every output `b ≤ s` (the offset `w - b` exceeds the ceiling of the run), the
source's strict cut at `g_j p + s`, its nonzero corner at `(s, w)`, free heads in both reads, and
the source's terminal-block words repeating from the first node give `TerminalKill L (X_j)`. -/
theorem terminal_kill_of_nodes {F H : Diagram} {n p w L s r : ℕ} (c0 : CohField) (gr : ℕ → ℕ)
    (hs : s + L = w) (hL : 0 < L) (hLw : L < w) (hs1 : 1 ≤ s) (hp : 0 < p)
    (hH : IsConnectedSkew H) (hF : IsConnectedSkew F)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hgauge : ∀ k ≤ L, wholeCreationCoefficients (cellProfile H).2 hHT k =
      wholeCreationCoefficients (cellProfile F).2 hFT k)
    (hgH : wholeCreationCoefficients (cellProfile H).2 hHT 0 = 1)
    (gs : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.constantCoeff (gs : PowerSeries CohField) = 1)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hX : ∀ j, 1 ≤ j → j ≤ r →
      X j = headWin hHT p w (gr j) - headWin hFT p w (gr j))
    (hen : ∑ j ∈ Finset.range (r + 1), X (j + 1) *
      (ordinaryStrideShift CohField (w + 1) L - c0 • ordinaryStrideShift CohField (w + 1) w) *
      (X (j + 1) - X j) = 0)
    (hfit : ∀ j, 1 ≤ j → j ≤ r → gr j * p + 0 + (w + 1) ≤ n + 1)
    (hg1 : ∀ j, 1 ≤ j → j ≤ r → 1 ≤ gr j)
    (hfH : ∀ j, 1 ≤ j → j ≤ r → FreeAt H p w (gr j))
    (hfF : ∀ j, 1 ≤ j → j ≤ r → FreeAt F p w (gr j))
    (hceil : ∀ j, 1 ≤ j → j ≤ r → ∀ b : Fin (w + 1), b.val ≤ s → X j b (Fin.last w) = 0)
    (cF₀ : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore F (gr j * p + s))
    (hFc : ∀ j, 1 ≤ j → j ≤ r →
      headWin hFT p w (gr j) ⟨s, by omega⟩ (Fin.last w) ≠ 0)
    (hFper : ∀ j, 1 ≤ j → j ≤ r → ∀ k : ℕ, k ≤ L →
      Xw F ((gr j * p + s + k : ℕ) : ℤ) = Xw F ((gr 1 * p + s + k : ℕ) : ℤ) ∧
      Yw F ((gr j * p + s + k : ℕ) : ℤ) = Yw F ((gr 1 * p + s + k : ℕ) : ℤ)) :
    ∀ j, 1 ≤ j → j ≤ r → TerminalKill L (X j) := by
  classical
  by_cases hr0 : r = 0
  · intro j h1 h2; omega
  have hLeq : w - s = L := by omega
  have hnode : ∀ j, 1 ≤ j → j ≤ r →
      HasPhysicalSquareCutBefore H (gr j * p + s) ∧
      ∃ U V : Diagram, IsConnectedSkew U ∧ span U = L ∧ IsConnectedSkew V ∧ span V = L ∧
        (∀ k : ℕ, k ≤ L → Xw H ((gr j * p + s + k : ℕ) : ℤ) = Xw U (k : ℤ) ∧
          Yw H ((gr j * p + s + k : ℕ) : ℤ) = Yw U (k : ℤ)) ∧
        (∀ k : ℕ, k ≤ L → Xw F ((gr j * p + s + k : ℕ) : ℤ) = Xw V (k : ℤ) ∧
          Yw F ((gr j * p + s + k : ℕ) : ℤ) = Yw V (k : ℤ)) := by
    intro j h1 h2
    have := node_block_diagrams hF hH hFT hHT hp (hg1 j h1 h2) hs1 (by omega) (hfit j h1 h2)
      (hfH j h1 h2) (hfF j h1 h2) gs hg0 gH gF
      (fun b hb => by rw [← hX j h1 h2]; exact hceil j h1 h2 b hb) (cF₀ j h1 h2) (hFc j h1 h2)
    rw [hLeq] at this
    exact this
  choose! cH UH VV hUc hUs hVc hVs hUw hVw using hnode
  have h1r : 1 ≤ r := Nat.pos_of_ne_zero hr0
  refine terminal_kill_of_run c0 gr hs hL hLw hH hF hHT hFT hgauge hgH X h0 hr hX hen hfit
    (fun j h1 h2 => by have := hg1 j h1 h2; have := Nat.mul_pos (show 0 < gr j by omega) hp; omega)
    cH ?_ cF₀ ?_ UH (VV 1) hUc hUs (hVc 1 le_rfl h1r) (hVs 1 le_rfl h1r) hUw ?_ ?_
  · intro j h1 h2
    have := (freeAt_cuts (hg1 j h1 h2) (hfH j h1 h2)).2
    have e : gr j * p + s + (L + 1) = gr j * p + w + 1 := by omega
    rw [e]; exact this
  · intro j h1 h2
    have := (freeAt_cuts (hg1 j h1 h2) (hfF j h1 h2)).2
    have e : gr j * p + s + (L + 1) = gr j * p + w + 1 := by omega
    rw [e]; exact this
  · intro j h1 h2 k hk
    rw [(hFper j h1 h2 k hk).1, (hFper j h1 h2 k hk).2]
    exact hVw 1 le_rfl h1r k hk
  · intro j h1 h2
    have := hceil j h1 h2 ⟨s, by omega⟩ le_rfl
    exact this

open Classical in
/-- **The terminal block of every node, with the source read from its native zero table.**  The
source at every node of the run is a zero/zero pair: its head window is the native zero model `N` and
its words are the rows and columns of the native zero board.  The terminal block starts at the first
nonzero output `s` of the last column of the board's physical inverse.  The source's cut at `g p + s`,
its nonzero corner and the repetition of its block words are then those of the board. -/
theorem terminal_kill_of_native_source {F H : Diagram} {n p w L s r : ℕ} (c0 : CohField)
    (gr : ℕ → ℕ)
    (hs : s + L = w) (hL : 0 < L) (hLw : L < w) (hs1 : 1 ≤ s) (hp : 0 < p)
    (hH : IsConnectedSkew H) (hF : IsConnectedSkew F)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hgauge : ∀ k ≤ L, wholeCreationCoefficients (cellProfile H).2 hHT k =
      wholeCreationCoefficients (cellProfile F).2 hFT k)
    (hgH : wholeCreationCoefficients (cellProfile H).2 hHT 0 = 1)
    (N : H8NativeRead w)
    (hlastrow : Fin.last w ∈ N.zero.rows)
    (hz : ∀ b : Fin (w + 1), b.val < s → N.zero.physicalInverse b (Fin.last w) = 0)
    (hne : N.zero.physicalInverse ⟨s, by omega⟩ (Fin.last w) ≠ 0)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hX : ∀ j, 1 ≤ j → j ≤ r →
      X j = headWin hHT p w (gr j) - headWin hFT p w (gr j))
    (hen : ∑ j ∈ Finset.range (r + 1), X (j + 1) *
      (ordinaryStrideShift CohField (w + 1) L - c0 • ordinaryStrideShift CohField (w + 1) w) *
      (X (j + 1) - X j) = 0)
    (hfit : ∀ j, 1 ≤ j → j ≤ r → gr j * p + 0 + (w + 1) ≤ n + 1)
    (hg1 : ∀ j, 1 ≤ j → j ≤ r → 1 ≤ gr j)
    (hfH : ∀ j, 1 ≤ j → j ≤ r → FreeAt H p w (gr j))
    (hfF : ∀ j, 1 ≤ j → j ≤ r → FreeAt F p w (gr j))
    (hceil : ∀ j, 1 ≤ j → j ≤ r → ∀ b : Fin (w + 1), b.val ≤ s → X j b (Fin.last w) = 0)
    (hFnode : ∀ j, 1 ≤ j → j ≤ r → headWin hFT p w (gr j) = N.zeroModel)
    (hrows : ∀ j, 1 ≤ j → j ≤ r → ∀ i : Fin (w + 1),
      (i ∈ N.zero.rows ↔ Xw F ((gr j * p + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ N.zero.cols ↔ Yw F ((gr j * p + 0 + i.val : ℕ) : ℤ) = 1)) :
    ∀ j, 1 ≤ j → j ≤ r → TerminalKill L (X j) := by
  classical
  have hcnt := gapBoard_cut_of_last_column N.zero hlastrow hz ⟨s, by omega⟩ rfl hne
  have hbit : ∀ j, 1 ≤ j → j ≤ r → ∀ m : ℕ, m ≤ w →
      (Xw F ((gr j * p + m : ℕ) : ℤ) = 0 ∨ Xw F ((gr j * p + m : ℕ) : ℤ) = 1) ∧
      (Yw F ((gr j * p + m : ℕ) : ℤ) = 0 ∨ Yw F ((gr j * p + m : ℕ) : ℤ) = 1) := by
    intro j h1 h2 m hm
    have spF : span F = n + 1 := by
      have := (SkewRibbonPeriod.span_eq_xi_zero hF).trans hFT
      exact_mod_cast this
    have hle := hfit j h1 h2
    refine ⟨Xw_bit hF (by positivity) ?_, Yw_bit hF (by positivity) ?_⟩ <;>
      · rw [spF]; push_cast; exact_mod_cast (by omega : gr j * p + m ≤ n + 1)
  refine terminal_kill_of_nodes c0 gr hs hL hLw hs1 hp hH hF hHT hFT hgauge hgH
    (N.gauge) hg0 gH gF X h0 hr hX hen hfit hg1 hfH hfF hceil ?_ ?_ ?_
  · intro j h1 h2
    exact window_cut_lift hF hFT (hg1 j h1 h2) hp (hfit j h1 h2) (by omega)
      (freeAt_cuts (hg1 j h1 h2) (hfF j h1 h2)).1 N.zero (fun i => (hrows j h1 h2 i).1)
      (fun i => (hrows j h1 h2 i).2) hcnt
  · intro j h1 h2
    rw [hFnode j h1 h2]
    unfold H8NativeRead.zeroModel
    rw [norm_last_at_s N.gauge hg0 N.zero.physicalInverse ⟨s, by omega⟩ (fun b hb => hz b hb)]
    exact hne
  · intro j h1 h2 k hk
    have hr1 : 1 ≤ r := h1.trans h2
    have hk' : s + k < w + 1 := by omega
    have A := hrows j h1 h2 ⟨s + k, hk'⟩
    have B := hrows 1 le_rfl hr1 ⟨s + k, hk'⟩
    simp only [Nat.add_zero, Fin.val_mk] at A B
    have ej : gr j * p + s + k = gr j * p + (s + k) := by omega
    have e1 : gr 1 * p + s + k = gr 1 * p + (s + k) := by omega
    rw [ej, e1]
    exact ⟨cells_bit_eq_of_iff (hbit j h1 h2 (s + k) (by omega)).1
        (hbit 1 le_rfl hr1 (s + k) (by omega)).1 (A.1.symm.trans B.1),
      cells_bit_eq_of_iff (hbit j h1 h2 (s + k) (by omega)).2
        (hbit 1 le_rfl hr1 (s + k) (by omega)).2 (A.2.symm.trans B.2)⟩

open Classical in
/-- **The terminal block of a run from the equations of the run at the shifts `d ≥ L`.**  The entering,
exit, interior-edge and same-index equations at the shifts `d ≥ L` (the entering and exit ones under
the ceiling `d`) give no entry of any node at offset `L` and above (`run_offsets_zero_of_ingredients`),
which is the ceiling of `terminal_kill_of_native_source`, and the energy identity at the shift `L`,
which is its energy hypothesis.  The terminal block of every node is then native.

**Choice of `L`.**  `L = w - s` is the width of the last component of the native zero board `N.zero`
(its last column of the inverse starts at the output `s`).  The equations at the shifts `d ≥ L` are
the ones available when the last column of `D_0 = N.zeroModel - O.zeroModel` is supported on
`[w - L, w]`, so the caller supplies them only for a direction whose terminal component is at least as
wide as that of the half-turned native board; otherwise the theorem is applied to the half-turned
run, whose entering equation is the exit equation of this one. -/
theorem terminal_kill_of_run_equations {F H : Diagram} {n p w L s r : ℕ}
    (gr : ℕ → ℕ) (ρ : ℕ → CohField) (Kd K'd : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hs : s + L = w) (hL : 0 < L) (hLw : L < w) (hs1 : 1 ≤ s) (hp : 0 < p)
    (hH : IsConnectedSkew H) (hF : IsConnectedSkew F)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hgauge : ∀ k ≤ L, wholeCreationCoefficients (cellProfile H).2 hHT k =
      wholeCreationCoefficients (cellProfile F).2 hFT k)
    (hgH : wholeCreationCoefficients (cellProfile H).2 hHT 0 = 1)
    (N : H8NativeRead w)
    (hlastrow : Fin.last w ∈ N.zero.rows)
    (hz : ∀ b : Fin (w + 1), b.val < s → N.zero.physicalInverse b (Fin.last w) = 0)
    (hne : N.zero.physicalInverse ⟨s, by omega⟩ (Fin.last w) ≠ 0)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hX : ∀ j, 1 ≤ j → j ≤ r →
      X j = headWin hHT p w (gr j) - headWin hFT p w (gr j))
    (hent : ∀ d, L ≤ d → d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → X 1 * Kd d = 0)
    (hexit : ∀ d, L ≤ d → d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → K'd d * X r = 0)
    (hint : ∀ d, L ≤ d → d < w → ∀ j, 1 ≤ j → j < r → pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X j) = 0)
    (hsame : ∀ d, L ≤ d → d < w → ∀ j ≤ r, pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X (j + 1)) = 0)
    (hcorner : ∀ j ≤ r + 1, X j 0 (Fin.last w) = 0)
    (hfit : ∀ j, 1 ≤ j → j ≤ r → gr j * p + 0 + (w + 1) ≤ n + 1)
    (hg1 : ∀ j, 1 ≤ j → j ≤ r → 1 ≤ gr j)
    (hfH : ∀ j, 1 ≤ j → j ≤ r → FreeAt H p w (gr j))
    (hfF : ∀ j, 1 ≤ j → j ≤ r → FreeAt F p w (gr j))
    (hFnode : ∀ j, 1 ≤ j → j ≤ r → headWin hFT p w (gr j) = N.zeroModel)
    (hrows : ∀ j, 1 ≤ j → j ≤ r → ∀ i : Fin (w + 1),
      (i ∈ N.zero.rows ↔ Xw F ((gr j * p + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ N.zero.cols ↔ Yw F ((gr j * p + 0 + i.val : ℕ) : ℤ) = 1)) :
    ∀ j, 1 ≤ j → j ≤ r → TerminalKill L (X j) := by
  classical
  haveI : IsFormallyReal CohField := coh_field_isFormallyReal
  have hup := run_offsets_zero_of_ingredients X L r hLw.le ρ Kd K'd h0 hr hent hexit hint hsame hcorner
  have hceilL : ∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (L + 1) ≤ b.val → X j a b = 0 :=
    fun j hj a b h => hup j hj a b (by omega)
  by_cases hr0 : r = 0
  · intro j h1 h2; omega
  have hedgeL := riccati_edges_of_boundary X r (Kd L) (K'd L)
    (ordinaryStrideShift CohField (w + 1) L - ρ L • ordinaryStrideShift CohField (w + 1) w) h0 hr
    (hent L le_rfl hLw hceilL) (hexit L le_rfl hLw hceilL) (hint L le_rfl hLw)
  have hid := run_energy_identity (Kd L) (K'd L)
    (ordinaryStrideShift CohField (w + 1) L - ρ L • ordinaryStrideShift CohField (w + 1) w) X r h0 hr
    hedgeL (hsame L le_rfl hLw)
  have hen : ∑ j ∈ Finset.range (r + 1), X (j + 1) *
      (ordinaryStrideShift CohField (w + 1) L - ρ L • ordinaryStrideShift CohField (w + 1) w) *
      (X (j + 1) - X j) = 0 := by
    have h2 : (2 : CohField) • (∑ j ∈ Finset.range (r + 1), X (j + 1) *
        (ordinaryStrideShift CohField (w + 1) L - ρ L • ordinaryStrideShift CohField (w + 1) w) *
        (X (j + 1) - X j)) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul CohField] at hid
      simpa using hid
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact terminal_kill_of_native_source (ρ L) gr hs hL hLw hs1 hp hH hF hHT hFT hgauge hgH N hlastrow hz hne
    hg0 gH gF X h0 hr hX hen hfit hg1 hfH hfF
    (fun j h1 h2 b hb => hup j (by omega) b (Fin.last w) (by simp only [Fin.val_last]; omega))
    hFnode hrows

end SkewRestorationBash
