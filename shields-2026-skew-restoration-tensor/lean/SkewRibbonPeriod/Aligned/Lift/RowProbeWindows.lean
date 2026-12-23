-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/RowProbeWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/RowProbeWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/RowProbeWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.WindowLists
import SkewRibbonPeriod.Aligned.Lift.ChainWindows
import SkewRibbonPeriod.Aligned.RibbonImage.Cuts

/-!
# The native two-cap product of the row probes does not depend on the probe

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "the first
and last `q` windows of the original `E` are the complete windows of one permitted transport of
the original marked `U`", read on the row probes `Row_j ∘_η U`, `j ≥ 1`.

The first `q` diagonals of the composite `Row_j ∘_η U` are a translate of the first `q` diagonals
of `E`, and its last `q` diagonals a translate of the last `q` diagonals of `E`
(`compose_first_cells`, `compose_last_cells`).  The probe has label height one at `q - 1` and at
its top label minus `q` (`row_probe_heights`), so the lower and upper endpoint coframes of two
probes agree modulo `z^q` (`lowC_truncEq_of_window`, `upC_truncEq_of_window`), and so do their
cap products (`rowProbeCapIndep`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor Polynomial Response SkewRibbonPeriod

variable {ω : MarkedInner} {D : Diagram}

/-- **The first `q` diagonals of a composite.**  The cells of the profile of `ω.compose D`, a
translate of the composite normalized to content zero, on the diagonals `≤ q - 1` are the cells
of `E` translated by a vector of content `minContent E`. -/
theorem compose_first_cells (hω : ω.IsLegal) (hD : IsConnectedSkew D) (hD0 : minContent D = 0) :
    ∃ u : ℤ × ℤ, content u = minContent ω.E ∧
      ∀ y : ℤ × ℤ, content y ≤ ω.period - 1 →
        (y ∈ (cellProfile (ω.compose D)).2.cells ↔ y + u ∈ ω.E) := by
  have hG := hω.isConnectedSkew_compose hD
  obtain ⟨v, hv⟩ := hG.exists_translate_cells
  have hP : (cellProfile (ω.compose D)).2.cells.Nonempty := Profile.cells_nonempty _
  have hcv : content v = minContent ω.E := by
    have h1 := hω.minContent_compose hD
    have h2 := congrArg minContent hv
    rw [minContent_translate hP, minContent_cells] at h2
    rw [hD0] at h1
    omega
  have hco : content (ω.origin D (sw D)) = 0 := by
    rw [content_origin, content_sw hD.2.1, hD0]; simp
  refine ⟨v - ω.origin D (sw D), by rw [content_sub, hcv, hco]; ring, fun y hy => ?_⟩
  have h := Finset.ext_iff.mp (hω.compose_first_window hD) (y + v)
  simp only [Finset.mem_filter, mem_translate] at h
  rw [hD0, zero_mul, content_sub, content_add, content_origin, content_sw hD.2.1, hD0] at h
  have e1 : y + v ∈ ω.compose D ↔ y ∈ (cellProfile (ω.compose D)).2.cells := by
    have := mem_translate (D := (cellProfile (ω.compose D)).2.cells) (v := v) (y := y + v)
    rw [← hv, add_sub_cancel_right] at this
    exact this
  have e2 : y + (v - ω.origin D (sw D)) = y + v - ω.origin D (sw D) := by abel
  rw [e2, ← e1]
  constructor
  · intro hm
    exact ((h.1 ⟨hm, by omega⟩).1)
  · intro hm
    exact (h.2 ⟨hm, by omega⟩).1

/-- **The last `q` diagonals of a composite.**  The cells of the profile of `ω.compose D` on the
diagonals `≥ M q + w`, `M` the largest content of `D`, are the cells of `E` translated by a vector
of content `minContent E - M q`. -/
theorem compose_last_cells (hω : ω.IsLegal) (hD : IsConnectedSkew D) (hD0 : minContent D = 0) :
    ∃ u : ℤ × ℤ, content u = minContent ω.E - maxContent D * ω.period ∧
      ∀ y : ℤ × ℤ, maxContent D * ω.period + ω.width ≤ content y →
        (y ∈ (cellProfile (ω.compose D)).2.cells ↔ y + u ∈ ω.E) := by
  have hG := hω.isConnectedSkew_compose hD
  obtain ⟨v, hv⟩ := hG.exists_translate_cells
  have hP : (cellProfile (ω.compose D)).2.cells.Nonempty := Profile.cells_nonempty _
  have hcv : content v = minContent ω.E := by
    have h1 := hω.minContent_compose hD
    have h2 := congrArg minContent hv
    rw [minContent_translate hP, minContent_cells] at h2
    rw [hD0] at h1
    omega
  have hco : content (ω.origin D (ne D)) = maxContent D * ω.period := by
    rw [content_origin, content_ne hD.2.1]
  refine ⟨v - ω.origin D (ne D), by rw [content_sub, hcv, hco], fun y hy => ?_⟩
  have h := Finset.ext_iff.mp (hω.compose_last_window hD) (y + v)
  simp only [Finset.mem_filter, mem_translate] at h
  rw [content_sub, content_add, hco, hcv] at h
  have e1 : y + v ∈ ω.compose D ↔ y ∈ (cellProfile (ω.compose D)).2.cells := by
    have := mem_translate (D := (cellProfile (ω.compose D)).2.cells) (v := v) (y := y + v)
    rw [← hv, add_sub_cancel_right] at this
    exact this
  have e2 : y + (v - ω.origin D (ne D)) = y + v - ω.origin D (ne D) := by abel
  rw [e2, ← e1]
  generalize maxContent D * ω.period = M at *
  constructor
  · intro hm
    exact ((h.1 ⟨hm, by omega⟩).1)
  · intro hm
    exact (h.2 ⟨hm, by omega⟩).1

/-- The data of the row probe `Row_K ∘_η U` read in the window lemmas. -/
theorem row_probe_window_data {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) {K : ℕ}
    (hK : 1 ≤ K) :
    let P := (cellProfile (η.compose (rowCells 0 (K : ℤ)))).2
    P.xi 0 = (K : ℤ) * η.period + η.width ∧
    (∀ i : Fin _, P.xi i.succ ≤ (η.period : ℤ) - 1 ↔ P.zeta i.castSucc ≤ (η.period : ℤ) - 1) ∧
    (∀ i : Fin _, P.xi i.succ ≤ P.xi 0 - η.period ↔ P.zeta i.castSucc ≤ P.xi 0 - η.period) ∧
    (∃ u : ℤ × ℤ, content u = minContent η.E ∧
      ∀ y : ℤ × ℤ, content y ≤ η.period - 1 → (y ∈ P.cells ↔ y + u ∈ η.E)) ∧
    (∃ u : ℤ × ℤ, content u = minContent η.E - ((K : ℤ) - 1) * η.period ∧
      ∀ y : ℤ × ℤ, ((K : ℤ) - 1) * η.period + η.width ≤ content y →
        (y ∈ P.cells ↔ y + u ∈ η.E)) := by
  intro P
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  have hRow : IsConnectedSkew (rowCells 0 (K : ℤ)) := isConnectedSkew_rowCells hKz
  have hG := hη.isConnectedSkew_compose hRow
  have hN0 := span_eq_xi_zero hG
  have hsp := MarkedInner.span_compose hRow hη
  rw [SkewMarkedFactor.span_rowCells'] at hsp
  have hN : P.xi 0 = K * η.period + η.width := by rw [← hN0, hsp]
  have hmin : minContent (rowCells 0 (K : ℤ)) = 0 := minContent_rowCells hKz
  have hmax : maxContent (rowCells 0 (K : ℤ)) = (K : ℤ) - 1 := maxContent_rowCells hKz
  obtain ⟨h1, h2⟩ := row_probe_heights hη hq hK
  have hwq := hη.2.2.1.2
  have hqpos := hη.period_pos
  have hw0 : (0 : ℤ) ≤ η.width := by exact_mod_cast Nat.zero_le _
  have hKq : (η.period : ℤ) ≤ K * η.period := by nlinarith
  refine ⟨hN, ?_, ?_, ?_, ?_⟩
  · exact cut_of_height_one P (by omega) (by omega) h1
  · have e : P.xi 0 - η.period = ((K - 1 : ℕ) : ℤ) * η.period + η.widthZ := by
      rw [hN]; push_cast [Nat.cast_sub hK]; unfold MarkedInner.widthZ; ring
    have h2' : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (P.xi 0 - η.period) =
        1 := by rw [e]; exact h2
    exact cut_of_height_one P (by omega) (by omega) h2'
  · exact compose_first_cells hη hRow hmin
  · obtain ⟨u, hu, hy⟩ := compose_last_cells hη hRow hmin
    rw [hmax] at hu hy
    exact ⟨u, hu, hy⟩

/-- **The native two-cap product of the row probes does not depend on the probe.** -/
theorem rowProbeCapIndep {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) :
    RowProbeCapIndep η := by
  intro j k hj hk
  obtain ⟨hNj, lj, uj, ⟨u1, hu1, hw1⟩, ⟨u2, hu2, hw2⟩⟩ := row_probe_window_data hη hq hj
  obtain ⟨hNk, lk, uk, ⟨v1, hv1, hx1⟩, ⟨v2, hv2, hx2⟩⟩ := row_probe_window_data hη hq hk
  have hqpos := hη.period_pos
  have hd : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hqpos.le
  unfold rowCapProd
  have hc1 : SkewGluing.content (v1 - u1) = 0 := by rw [content_sub, hu1, hv1]; ring
  have hc2 : SkewGluing.content (v2 - u2) = ((j : ℤ) - k) * η.period := by
    rw [content_sub, hu2, hv2]; ring
  have hc1' : (v1 - u1).2 = (v1 - u1).1 := by
    simp only [SkewGluing.content] at hc1; omega
  have hc2' : (v2 - u2).2 - (v2 - u2).1 = ((j : ℤ) - k) * η.period := by
    simp only [SkewGluing.content] at hc2; omega
  have hq' : (η.period.toNat : ℤ) = η.period := hd
  refine TruncEq.mul ?_ ?_
  · refine lowC_truncEq_of_window _ _ (q := η.period.toNat) (by omega) (v1 - u1) hc1' ?_ ?_ ?_
    · rw [hd]; exact lj
    · rw [hd]; exact lk
    · intro x hx
      rw [hd] at hx
      have hcx : SkewGluing.content (x - (v1 - u1)) = SkewGluing.content x := by
        rw [content_sub, hc1]; ring
      have e : x - (v1 - u1) + v1 = x + u1 := by abel
      rw [hw1 x hx, hx1 _ (by rw [hcx]; exact hx), e]
  · refine upC_truncEq_of_window _ _ (q := η.period.toNat) (by omega) (v2 - u2) ?_ ?_ ?_ ?_
    · rw [hNj, hNk]; rw [hc2']; ring
    · rw [hd]; exact uj
    · rw [hd]; exact uk
    · intro x hx
      rw [hd, hNj] at hx
      have r1 : ((j : ℤ) - 1) * η.period = j * η.period - η.period := by ring
      have r2 : ((k : ℤ) - 1) * η.period = k * η.period - η.period := by ring
      have r3 : ((j : ℤ) - k) * η.period = j * η.period - k * η.period := by ring
      have hcx : SkewGluing.content (x - (v2 - u2)) =
          SkewGluing.content x - ((j : ℤ) - k) * η.period := by
        rw [content_sub, hc2]
      have e : x - (v2 - u2) + v2 = x + u2 := by abel
      rw [hw2 x (by omega), hx2 _ (by rw [hcx]; omega), e]

end SkewRibbonPeriod
