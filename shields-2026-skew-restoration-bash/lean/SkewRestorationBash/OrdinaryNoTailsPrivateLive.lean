/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsOriginalRows

/-!
# Private words of the original live no-tail mate

The common live first row and the reflected true top count exchange the two
actual scalar connections at strides 1 and M−1. The two original nonwrapped
energy comparisons consequently determine every private flag of the mate.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Kphys" => PhysicalCoframeField

private theorem no_tail_private_driver_bound {N M p j : ℕ}
    (hN : N + 1 = M * p + w) (hp : w < p) (hj : j < M) :
    j * p + (w + 1) ≤ N + 1 := by
  have hm := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hm
  omega

private theorem no_tail_private_band_read {N p j : ℕ} (D : NoTailRead N)
    (h : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p w j = D.Q.submatrix (strideWindow h) (strideWindow h) :=
  dite_eq_left h

open scoped Classical in
private theorem no_tail_private_reflect_connection {N a b : ℕ}
    (D E : NoTailRead N) (hD : IsConnectedSkew D.diagram) (hE : E.diagram = rotate D.diagram)
    (ha : a + (w + 1) ≤ N + 1) (hb : b + (w + 1) ≤ N + 1)
    (ha₀ : 0 < a) (hb₀ : 0 < b) (hSum : a + b + w = N + 1)
    (ca₀ : HasPhysicalSquareCutBefore D.diagram a)
    (ca₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (cb₀ : HasPhysicalSquareCutBefore E.diagram b)
    (cb₁ : HasPhysicalSquareCutBefore E.diagram (b + (w + 1)))
    (ρ : Fin (w + 1) → CohField)
    (hDrow : ∀ q : Fin (w + 1), D.Q (strideWindow ha 0) (strideWindow ha q) =
      if D.Q (strideWindow ha 0) (strideWindow ha (Fin.last w)) = 0 then 0 else ρ q)
    (hErow : ∀ q : Fin (w + 1), E.Q (strideWindow hb 0) (strideWindow hb q) =
      if E.Q (strideWindow hb 0) (strideWindow hb (Fin.last w)) = 0 then 0 else ρ q)
    (q : ℕ) : noTailConnection E b q 0 = noTailConnection D a q 0 := by
  classical
  by_cases hq : q ≤ w
  · let i : Fin (w + 1) := ⟨q, Nat.lt_succ_iff.mpr hq⟩
    have hDC := ordinary_no_tail_connection_of_window_row D ha i
    have hEC := ordinary_no_tail_connection_of_window_row E hb i
    change noTailConnection D a q 0 = _ at hDC
    change noTailConnection E b q 0 = _ at hEC
    rw [hEC, hDC, hErow i, hDrow i,
      ordinary_no_tail_marked_corner_turn D E hD hE ha hb ha₀ hb₀ hSum ca₀ ca₁ cb₀ cb₁]
  · have hbeyond (R : NoTailRead N) (e : ℕ)
        (c : HasPhysicalSquareCutBefore R.diagram (e + (w + 1))) :
        noTailConnection R e q 0 = 0 := by
      unfold noTailConnection
      by_cases hqN : e + q < N + 1
      · rw [dite_eq_left hqN, Nat.add_zero e]
        have cc : HasPhysicalSquareCutBefore R.diagram (e + w + 1) := by
          simpa only [Nat.add_assoc] using c
        exact ordinary_no_tail_driver_scalar_beyond R cc ⟨e + q, hqN⟩ (by change e + w < e + q; omega)
      · rw [dite_eq_right hqN]
    rw [hbeyond E b cb₁, hbeyond D a ca₁]

/-- The actual private words are constant across every genuine physical
period of the original live specified mate. This uses the two endpoint
stride comparisons in the original field and also covers an empty private
interval. No period is imposed on the live marking bits. -/
theorem ordinary_no_tail_original_live_private_words {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hD₂ : 2 ≤ D.card) (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2) :
    let w := ω.width
    let p := ω.period.toNat
    ∀ j < span D, ∀ r : ℕ, w < r → r < p →
      Xw H ((j * p + r : ℕ) : ℤ) = Xw H r ∧ Yw H ((j * p + r : ℕ) : ℤ) = Yw H r := by
  classical
  intro w p
  let M := span D
  let L := M - 1
  let a := w + 1
  let d := p - w - 1
  let F := ω.compose D
  let hF := hω.1.isConnectedSkew_compose hD
  let f := oneTailOriginalRead F hF hNF
  let h := oneTailOriginalRead H hH hNH
  have hM : 2 ≤ M := two_le_span_of_two_le_card hD hD₂
  have hpZ : (p : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwZ : (w : ℤ) = ω.widthZ := rfl
  have hwp : w < p := by
    exact_mod_cast (show (w : ℤ) < p by rw [hwZ, hpZ]; exact hω.width_lt_period)
  have hp₀ : 0 < p := by omega
  have hL : 0 < L := by dsimp only [L]; omega
  have hAll : N + 1 = M * p + w := hN
  have hMul : p ≤ M * p := Nat.le_mul_of_pos_left p (show 0 < M by omega)
  have hN₀ : 1 < N + 1 := by omega
  obtain ⟨hs, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨ch, chr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hs hwp cf cfr
  have hPair : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hWhole (f false).top (f true).top (h false).top (h true).top
  have hb (j : ℕ) (hj : j ≤ L) : a + j * p + d ≤ N + 1 := by
    have h := Nat.mul_le_mul_right p (show j + 1 ≤ M by dsimp only [L] at hj; omega)
    rw [Nat.add_mul, one_mul] at h
    dsimp only [a, d]
    omega
  have hsLocal (R : NoTailRead N) (cs : OrdinaryRibbonGridCuts R.diagram M p w)
      (j : ℕ) (hj : j ≤ L) :
      HasPhysicalSquareCutBefore R.diagram (a + j * p) ∧
      HasPhysicalSquareCutBefore R.diagram (a + j * p + d) := by
    have hm : j < M := by dsimp only [L] at hj; omega
    constructor
    · rw [show a + j * p = j * p + w + 1 by dsimp only [a]; omega]
      exact cs.2 j hm
    · rw [show a + j * p + d = (j + 1) * p by
            rw [Nat.add_mul, one_mul]; dsimp only [a, d]; omega]
      exact cs.1 (j + 1) (by omega) (Nat.succ_le_of_lt hm)
  have hCuts (j : ℕ) (hj : j ≤ L) (R : NoTailRead N)
      (hR : R ∈ ({h false, h true, f false, f true} : Set (NoTailRead N))) :
      HasPhysicalSquareCutBefore R.diagram (a + j * p) ∧
      HasPhysicalSquareCutBefore R.diagram (a + j * p + d) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
    rcases hR with rfl | rfl | rfl | rfl
    · exact hsLocal _ ch j hj
    · exact hsLocal _ chr j hj
    · exact hsLocal _ cf j hj
    · exact hsLocal _ cfr j hj
  have hDriver (t : ℕ) (ht : t = 1 ∨ t = L) (R : NoTailRead N)
      (hR : R ∈ ({h false, h true, f false, f true} : Set (NoTailRead N))) :
      HasPhysicalSquareCutBefore R.diagram (t * p) := by
    have ht₀ : 0 < t := by rcases ht with ht | ht <;> omega
    have htM : t ≤ M := by rcases ht with ht | ht <;> dsimp only [L] at * <;> omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
    rcases hR with rfl | rfl | rfl | rfl
    · exact ch.1 t ht₀ htM
    · exact chr.1 t ht₀ htM
    · exact cf.1 t ht₀ htM
    · exact cfr.1 t ht₀ htM
  have hWords (σ : Bool) (j : ℕ) (hj : j ≤ L) (i : Fin d) :
      Xw (f σ).diagram ((a + j * p + i.val : ℕ) : ℤ) = Xw (f σ).diagram (a + i.val : ℕ) ∧
      Yw (f σ).diagram ((a + j * p + i.val : ℕ) : ℤ) = Yw (f σ).diagram (a + i.val : ℕ) := by
    let r := a + i.val
    have hi := i.isLt
    have hr : w < r := by dsimp only [r, a]; omega
    have hrp : r < p := by dsimp only [r, a, d] at *; omega
    have hjM : j < M := by dsimp only [L] at hj; omega
    have he : ((a + j * p + i.val : ℕ) : ℤ) = (j : ℤ) * ω.period + (r : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hpZ]
      simp only [r, a, Nat.cast_add, Nat.cast_one]
      ring
    have hj₀z : 0 ≤ (j : ℤ) := by positivity
    have hjMz : (j : ℤ) < span D := by exact_mod_cast hjM
    have hrz : (0 : ℤ) < r := by exact_mod_cast (show 0 < r by omega)
    have hrpz : (r : ℤ) < ω.period := by rw [← hpZ]; exact_mod_cast hrp
    have hne : (r : ℤ) ≠ ω.widthZ := by rw [← hwZ]; exact_mod_cast hr.ne'
    rw [he]
    cases σ
    · exact ordinary_no_tail_source_repeat hω ha hp hph hD hj₀z hjMz.le hrz hrpz hne
        (fun h => (hjMz.ne h).elim)
    · have ha' : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, AttachCase.rotate, ha]
      have hph' : ω.rotate.IsPhases ω.rotate.widthZ 0 := by
        simpa only [MarkedInner.widthZ_rotate, sub_zero, sub_self] using hω.isPhases_rotate hph
      have hh := ordinary_no_tail_source_repeat hω.rotate ha' (by rwa [MarkedInner.period_rotate])
        hph' (isConnectedSkew_rotate hD) hj₀z (by rw [span_rotate]; exact hjMz.le) hrz
        (by rwa [MarkedInner.period_rotate]) (by rwa [MarkedInner.widthZ_rotate])
        (fun h => (hjMz.ne (by simpa only [span_rotate] using h)).elim)
      rw [MarkedInner.rotate_compose hD.2.1 ω, MarkedInner.period_rotate] at hh
      exact hh
  have hBase : a + d ≤ N + 1 := by simpa only [zero_mul, add_zero] using hb 0 (Nat.zero_le L)
  have src (σ : Bool) (j : ℕ) (hj : j ≤ L) :
      noTailWindow (f σ) (a + j * p) d = noTailWindow (f σ) a d := by
    have hConn : IsConnectedSkew (f σ).diagram := by cases σ; exact hF; exact isConnectedSkew_rotate hF
    have c₀ := hCuts 0 (Nat.zero_le L) (f σ) (by cases σ <;> simp)
    simp only [zero_mul, add_zero] at c₀
    have c₁ := hCuts j hj (f σ) (by cases σ <;> simp)
    have hW := no_tail_word_window_eq (f σ).diagram hConn (f σ).top
      (hb j hj) hBase (by dsimp only [a]; omega) (by dsimp only [a]; omega)
      c₁.1 c₁.2 c₀.1 c₀.2 (hWords σ j hj)
    simpa only [noTailWindow, dite_eq_left (hb j hj), dite_eq_left hBase, NoTailRead.Q] using hW
  have h1M : 1 < M := by omega
  have hLM : L < M := by dsimp only [L]; omega
  have h1 := no_tail_private_driver_bound hAll hwp h1M
  have hLast := no_tail_private_driver_bound hAll hwp hLM
  have hSize : 1 * p + L * p + w = N + 1 := by
    rw [← Nat.add_mul, show 1 + L = M by dsimp only [L]; omega, ← hAll]
  have row (j : ℕ) (hj : 0 < j) (hjM : j < M) (σ : Bool) :
      ∀ q : Fin (w + 1), oneTailBand (h σ) p w j 0 q =
        if oneTailBand (h σ) p w j 0 (Fin.last w) = 0 then 0 else
          noTailLiveRow w α (P.right * P.left) q :=
    (ordinary_no_tail_original_mate_rows hω ha hp hph hD hI hH hWhole hNF hNH hN hj hjM P hα).1 σ
  have hBand (σ : Bool) (j : ℕ) (hj : 0 < j) (hjM : j < M)
      (hB : j * p + (w + 1) ≤ N + 1) (q : Fin (w + 1)) :
      (h σ).Q (strideWindow hB 0) (strideWindow hB q) =
        if (h σ).Q (strideWindow hB 0) (strideWindow hB (Fin.last w)) = 0 then 0
        else noTailLiveRow w α (P.right * P.left) q := by
    have hρ := row j hj hjM σ q
    rw [no_tail_private_band_read (h σ) hB] at hρ
    exact hρ
  have hCut₁ (σ : Bool) : HasPhysicalSquareCutBefore (h σ).diagram (1 * p) ∧
      HasPhysicalSquareCutBefore (h σ).diagram (1 * p + (w + 1)) := by
    cases σ
    · exact ⟨ch.1 1 (by decide) h1M.le, by have c := ch.2 1 h1M; rw [Nat.add_assoc] at c; exact c⟩
    · exact ⟨chr.1 1 (by decide) h1M.le, by have c := chr.2 1 h1M; rw [Nat.add_assoc] at c; exact c⟩
  have hCutL (σ : Bool) : HasPhysicalSquareCutBefore (h σ).diagram (L * p) ∧
      HasPhysicalSquareCutBefore (h σ).diagram (L * p + (w + 1)) := by
    cases σ
    · exact ⟨ch.1 L hL hLM.le, by have c := ch.2 L hLM; rw [Nat.add_assoc] at c; exact c⟩
    · exact ⟨chr.1 L hL hLM.le, by have c := chr.2 L hLM; rw [Nat.add_assoc] at c; exact c⟩
  have hOpp (q : ℕ) (_ : q < d) :
      noTailConnection (h false) (L * p) q 0 - noTailConnection (h true) (L * p) q 0 =
        -(noTailConnection (h false) p q 0 - noTailConnection (h true) p q 0) := by
    have hA := no_tail_private_reflect_connection (h false) (h true) hH rfl h1 hLast
      (Nat.mul_pos (by decide) hp₀) (Nat.mul_pos hL hp₀) hSize
      (hCut₁ false).1 (hCut₁ false).2 (hCutL true).1 (hCutL true).2 _
      (hBand false 1 (by decide) h1M h1) (hBand true L hL hLM hLast) q
    have hB := no_tail_private_reflect_connection (h true) (h false) (isConnectedSkew_rotate hH)
      SkewGluing.rotate_rotate.symm h1 hLast (Nat.mul_pos (by decide) hp₀) (Nat.mul_pos hL hp₀)
      hSize (hCut₁ true).1 (hCut₁ true).2 (hCutL false).1 (hCutL false).2 _
      (hBand true 1 (by decide) h1M h1) (hBand false L hL hLM hLast) q
    rw [hA, hB, neg_sub]
    simp only [one_mul]
  have upper := no_tail_actual_windows_upper h f hN₀ hp₀ hL hPair hb hCuts hDriver src hOpp
  intro j hj r hr hrp
  have hjL : j ≤ L := by dsimp only [L]; omega
  let i : Fin d := ⟨r - a, by dsimp only [a, d]; omega⟩
  have c₀ := hsLocal (h false) ch 0 (Nat.zero_le L)
  simp only [zero_mul, add_zero] at c₀
  have c₁ := hsLocal (h false) ch j hjL
  have hW := ordinary_no_tail_words_of_upper H hH (h false).top (hb j hjL) hBase
    (by dsimp only [a]; omega) (by dsimp only [a]; omega) c₁.1 c₁.2 c₀.1 c₀.2
    (fun x y hxy => by
      have e := upper j hjL x y hxy
      simp only [noTailWindow, dite_eq_left (hb j hjL), dite_eq_left hBase, NoTailRead.Q,
        Matrix.submatrix_apply] at e ⊢
      exact e) i
  change Xw H ((a + j * p + (r - a) : ℕ) : ℤ) = Xw H (a + (r - a) : ℕ) ∧
    Yw H ((a + j * p + (r - a) : ℕ) : ℤ) = Yw H (a + (r - a) : ℕ) at hW
  simpa only [show a + j * p + (r - a) = j * p + r by dsimp only [a]; omega,
    show a + (r - a) = r by dsimp only [a]; omega] using hW

end SkewRestorationBash
