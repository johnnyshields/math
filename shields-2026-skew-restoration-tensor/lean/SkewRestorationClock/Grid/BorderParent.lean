/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderParent.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.BorderEnds

/-!
# The forward input of the first border against the parent, for a given border board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "At a parent end the solve before the first selected opening retains all
intervening blocks."

`forward_parent_agree` is the forward comparison of `BorderForward.forward_border_agree` for a given
board `Z_0` with the selection of `border_board_sel` (window `[a_0, e_0]`), so that it can be used
with the board that carries `χ` (`matched_G_small_sel`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries

/-- **The forward input of the border board `Z_0` agrees with the parent's below `a_1`.** -/
theorem forward_parent_agree {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s) (hr : 1 ≤ D.r)
    (ha0 : D.a 0 = 0) {Pr Pc : Finset ℕ}
    (hQr : ∀ ρ < D.a 1, ρ ∈ D.Qr ↔ ρ ∈ Pr) (hQc : ∀ c < D.a 1, c ∈ D.Qc ↔ c ∈ Pc)
    (hPc0 : 0 ∉ Pc) (hcardP : Pr.card = Pc.card) (hbal : Bal Pr Pc (D.a 1))
    (hP : bd toep Pr Pc ≠ 0)
    {mH : ℕ} {LH : Matrix (Fin (mH + 1)) (Fin (mH + 1)) LambdaField} {CH IH : Finset (Fin (mH + 1))}
    (hH : IsPaddedInverse (mulMat mH jtSeries) LH CH IH)
    (hCH : ∀ c, c ∈ posSet CH ↔ c ∈ Pc) (hIH : ∀ ρ, ρ ∈ posSet IH ↔ ρ ∈ Pr)
    (hn : D.a 1 ≤ mH + 1)
    {LZ : Matrix (Fin (D.e 0 + 1)) (Fin (D.e 0 + 1)) LambdaField} {CZ IZ : Finset (Fin (D.e 0 + 1))}
    (hZ : IsPaddedInverse (mulMat (D.e 0) jtSeries) LZ CZ IZ)
    (hCZ' : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ CZ ↔
      D.a 0 + x ∈ window D.Qc (D.a 0) (D.e 0 + 1))
    (hIZ' : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ IZ ↔
      D.a 0 + x ∈ window D.Qr (D.a 0) (D.e 0 + 1)) :
    AgreeBelow (D.a 1) (unitU mH LH jtSeries) (unitU (D.e 0) LZ jtSeries) := by
  classical
  have hlt1 : D.a 1 < D.e 0 := by
    have h := D.data.a_lt (i := 0) (j := 1) (by omega) hr
    have := D.e_eq 0 (by omega)
    rw [zero_add] at this
    omega
  have hapos : 0 < D.a 1 := by
    have h := D.data.a_lt (i := 0) (j := 1) (by omega) hr
    omega
  rw [ha0] at hCZ' hIZ'
  have hCZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ CZ ↔
      0 + x ∈ window D.Qc 0 (D.e 0 + 1) := hCZ'
  have hIZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ IZ ↔
      0 + x ∈ window D.Qr 0 (D.e 0 + 1) := hIZ'
  have hmemC : ∀ c < D.a 1, c ∈ posSet CZ ↔ c ∈ Pc := by
    intro c hc
    constructor
    · rintro ⟨hx, hm⟩
      have := (hCZ c hx).1 hm
      simp only [zero_add, window, above, Finset.mem_filter] at this
      exact (hQc c hc).1 this.1.1
    · intro h
      refine ⟨by omega, (hCZ c (by omega)).2 ?_⟩
      simp only [zero_add, window, above, Finset.mem_filter]
      exact ⟨⟨(hQc c hc).2 h, Nat.zero_le _⟩, by omega⟩
  have hmemR : ∀ ρ < D.a 1, ρ ∈ posSet IZ ↔ ρ ∈ Pr := by
    intro ρ hρ
    constructor
    · rintro ⟨hx, hm⟩
      have := (hIZ ρ hx).1 hm
      simp only [zero_add, window, above, Finset.mem_filter] at this
      exact (hQr ρ hρ).1 this.1.1
    · intro h
      refine ⟨by omega, (hIZ ρ (by omega)).2 ?_⟩
      simp only [zero_add, window, above, Finset.mem_filter]
      exact ⟨⟨(hQr ρ hρ).2 h, Nat.zero_le _⟩, by omega⟩
  have h0H : (0 : Fin (mH + 1)) ∉ CH := fun h => hPc0 ((hCH 0).1 ⟨by omega, h⟩)
  have h0Z : (0 : Fin (D.e 0 + 1)) ∉ CZ := fun h => hPc0 ((hmemC 0 hapos).1 ⟨by omega, h⟩)
  have hne : bd toep (below Pr (D.a 1)) (below Pc (D.a 1)) ≠ 0 :=
    bd_below_ne_zero hcardP hbal hP
  have hker : ∀ z : ℕ → LambdaField, (∀ c < D.a 1, c ∉ posSet CH → z c = 0) →
      (∀ ρ < D.a 1, ρ ∈ posSet IH →
        ∑ c ∈ Finset.range (D.a 1), (if c ≤ ρ then coeff (ρ - c) jtSeries else 0) * z c = 0) →
      ∀ c < D.a 1, z c = 0 :=
    hker_of_prefix (C := CH) (I := IH) (R := below Pr (D.a 1)) (Cc := below Pc (D.a 1))
      hbal (fun c hc => (Finset.mem_filter.1 hc).2) (fun ρ hρ => (Finset.mem_filter.1 hρ).2)
      (fun c hc => by rw [hCH]; simp [below, hc])
      (fun ρ hρ => by rw [hIH]; simp [below, hρ]) hne
  exact unitU_prefix hH hZ h0H h0Z hn (by omega)
    (fun c hc => by rw [hCH, hmemC c hc]) (fun ρ hρ => by rw [hIH, hmemR ρ hρ]) hker

end SkewRestorationClock.Grid
