/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastWords
import SkewRestorationBash.Exit.OneTailMateStationary

/-!
# The same-index and crossed traces of the interior marked windows of the mate

`ordinary_balanced_private_traces_of_original_windows` is stated for windows `[a + jp, a + jp + d)`
with the square cuts at both ends and the stride cuts `sp`, and the source repeating on them.  At
an all-east source the interior marked windows `[jp, jp + w]`, `1 ≤ j ≤ M - 1`, are such windows
with `a = p`, `d = w + 1` and `M - 1` sites: the cuts are the grid cuts, and the source windows are
constant on the interior sites (`source_window_increments`, the forward windows equal the window
at the origin and the turned windows are equal for `1 ≤ j, k ≤ M`).  The observations are therefore
those of the paper's marked polarization: "the exact E4-style mixed polarization comparing
\(h_{p+q}\) traced against \(T_v\) with \(h_{p+v}\) traced against \(T_q\) goes through on the
complete marked width, with both whole moving coframes retained and the same-index low traces from
their true local identities" (`subsec:private-suffix-e31`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The source windows are constant on the interior marked sites.**  For the all-east source the
forward windows at the sites `1, …, M - 1` equal the window at the origin, and the turned windows are
equal on the sites `1, …, M`. -/
theorem all_east_source_marked_const {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hAE : OneTailAllEast χ) :
    ∀ σ j, j < span χ.D - 1 →
      noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ)
          (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1) =
        noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat
          (χ.ω.width + 1) := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  obtain ⟨c, hcR, hc0, hcw, hfalse, -, htrue, -, -, -, -⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  have hpos : 0 < p := by omega
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hfit : ∀ k, k ≤ M - 1 → k * p + (w + 1) ≤ N + 1 := by
    intro k hk
    have := Nat.mul_le_mul_right p hk
    have h2 : (M - 1) * p + p = M * p := by
      have := Nat.add_mul (M - 1) 1 p
      rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
      exact this.symm
    omega
  have conv : ∀ (σ : Bool) (k : ℕ), k * p + (w + 1) ≤ N + 1 →
      noTailWindow (f σ) (k * p) (w + 1) =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ) (k * p) w := by
    intro σ k hk
    cases σ
    · exact (padWin_eq_band_false hF hNF hFTop hk).symm
    · exact (padWin_eq_band_true hF hNF hFTop hk).symm
  intro σ j hj
  have e1 : p + j * p = (j + 1) * p := by rw [Nat.add_mul, one_mul, add_comm]
  have e0 : p = 1 * p := (one_mul p).symm
  rw [e1]
  conv_rhs => rw [e0]
  rw [conv σ (j + 1) (hfit (j + 1) (by omega)), conv σ 1 (hfit 1 (by omega))]
  cases σ
  · have a1 := hfalse (j + 1) (Nat.succ_pos _) (by omega)
    have a2 := hfalse 1 one_pos (by omega)
    exact a1.trans a2.symm
  · exact htrue (j + 1) 1 (by omega) (by omega) (by omega) (by omega)

/-- **The marked traces of the all-east mate.**  On the interior marked windows (sites
`1, …, M - 1`, `M - 1` windows) of the false reading of the mate, the square and the crossed traces
hold with the first-row connection coefficients at the strides `s p`. -/
theorem all_east_marked_traces {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hAE : OneTailAllEast χ) :
    BalancedPrivateTraces
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))
      (fun u q => noTailConnection (oneTailOriginalRead H hH hNH false) (u * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (u * χ.ω.period.toNat) q 0)
      (span χ.D - 1) χ.ω.width := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  obtain ⟨c, hcR, hc0, hcw, hfalse, -, htrue, -, -, -, -⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  have hpos : 0 < p := by omega
  have hN₀ : 1 < N + 1 := by
    have hMp : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
    omega
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  let h := oneTailOriginalRead H hH hNH
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hfit : ∀ k, k ≤ M - 1 → k * p + (w + 1) ≤ N + 1 := by
    intro k hk
    have := Nat.mul_le_mul_right p hk
    have h2 : (M - 1) * p + p = M * p := by
      have := Nat.add_mul (M - 1) 1 p
      rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
      exact this.symm
    omega
  have hB : ∀ j < M - 1, p + j * p + (w + 1) ≤ N + 1 := by
    intro j hj
    have := hfit (j + 1) (by omega)
    rwa [Nat.add_mul, one_mul, add_comm (j * p) p] at this
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram M p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hCuts : ∀ j < M - 1, ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (p + j * p) ∧
        HasPhysicalSquareCutBefore D.diagram (p + j * p + (w + 1)) := by
    intro j hj D hD
    have hG := hGrid D hD
    have e1 : p + j * p = (j + 1) * p := by rw [Nat.add_mul, one_mul, add_comm]
    constructor
    · rw [e1]; exact hG.1 (j + 1) (Nat.succ_pos _) (by omega)
    · have := hG.2 (j + 1) (by omega)
      rwa [← e1, Nat.add_assoc] at this
  have hDriver : ∀ s, 0 < s → s < M - 1 →
      ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
        HasPhysicalSquareCutBefore D.diagram (s * p) := fun s hs hsM D hD =>
    (hGrid D hD).1 s hs (by omega)
  have hSource := all_east_source_marked_const hχ hW hHH hI hph hshort hF hNF hH hs hAE
  exact ordinary_balanced_private_traces_of_original_windows (N := N) (M := M - 1) (p := p)
    (w := w) (a := p) (d := w + 1) h f hN₀ hpos hwp hEq hB hCuts hDriver hSource

end SkewRestorationBash
