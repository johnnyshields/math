/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.Mix10Hall

/-!
# The mixed state `10` of the alternative scalar on the full beta lists

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `prop:alternative-scalar`, mixed state `10`): "For mixed `10` put
`v = a + σ` and `t = τ`.  The extra column `v` is absent from both coface column sets. ...  Thus
`Z_F̂ ∖ Z_Ê ⊂ (t, v)` and the whole Hall scalar is exactly the contraction in
`eq:extension-inclusion`.  It gives `Z_F̂ ⊆ Z_Ê`."

`Alt.AltMix10.mixed` is the set-level theorem: the Hall zero of the normalized function of the
source gives `Z_F̂ ⊆ Z_Ê` for the modified cofaces `Ê` (rows `X ∩ [1, m]`, columns
`(Y ∩ [0, m]) ∖ {v}`) and `F̂` (the `s`-shifted rows and columns with the extra column `τ`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Response HahnSeries Alt

section Mixed10

variable {X Y : Finset ℤ} {N c σ τ : ℤ} {s : ℕ}

/-- **`prop:alternative-scalar`, mixed state `10`, on the full beta lists.**  The Hall zero of the
normalized function of the source gives `Z_F̂ ⊆ Z_Ê`: every unit of the modified lower coface `F̂`
(rows and columns the `s`-shifts, with the extra column `τ`) is a unit of the modified upper coface
`Ê` (rows `X ∩ [1, N - s]`, columns `(Y ∩ [0, N - s]) ∖ {v}`, `v = N - s - c + σ`). -/
theorem Alt.AltMix10.mixed (h : AltMix10 X Y N (s : ℤ) c σ τ)
    (hc : (Y.erase 0).card = (X.erase N).card)
    (hDz : fracDer (Response.hallDer s)
      (srcF (desc (X.erase N) rfl) (desc (Y.erase 0) hc) N) = 0) :
    rowsF X (s : ℤ) ∩ colsFg Y (s : ℤ) τ ⊆
      rowsE10 X (N - s) ∩ colsE10 Y (N - s) (N - s - c + σ) := by
  classical
  have hq := h.q_pos
  have hca := h.c_lt_a
  have hτr := h.τ_lt_r
  have hrl := h.r_le
  have hrp := h.r_pos
  have hτ0 := h.τ0
  have hc0 := h.c_nonneg
  set v : ℤ := N - s - c + σ with hv
  set A := rowsE10 X (N - s) with hA
  set C := colsE10 Y (N - s) v with hC
  set F := rowsF X (s : ℤ) with hF
  set Cf := colsFg Y (s : ℤ) τ with hCf
  obtain ⟨hcore1, hcore2⟩ := h.core_eq
  rw [← hv, ← hA, ← hC, ← hF, ← hCf] at hcore1 hcore2
  have hCH := h.core_heights
  rw [← hv, ← hA, ← hC] at hCH
  have hX1 : (A \ C) ∪ (A ∩ C) = A := sdiff_union_inter A C
  have hY1 : (C \ A) ∪ (A ∩ C) = C := by rw [inter_comm]; exact sdiff_union_inter C A
  have hX2 : (F \ Cf) ∪ (F ∩ Cf) = F := sdiff_union_inter F Cf
  have hY2 : (Cf \ F) ∪ (F ∩ Cf) = Cf := by rw [inter_comm]; exact sdiff_union_inter Cf F
  have hm1 : 1 ≤ N - (s : ℤ) := by omega
  have hmX : N - (s : ℤ) ∈ A \ C := hCH.top_mem hm1
  have hmA : N - (s : ℤ) ∈ A := (mem_sdiff.mp hmX).1
  have hmF : N - (s : ℤ) ∈ F := by
    rw [hcore1] at hmX; exact (mem_sdiff.mp hmX).1
  have hτC : τ ∈ C := by
    rw [hC, mem_colsE10]; exact ⟨by omega, h.τ_Y, by omega⟩
  have hτCf : τ ∈ Cf := by rw [hCf, mem_colsFg']; exact Or.inl rfl
  have hSt : StandingF (A \ C) (C \ A) (A ∩ C) (F ∩ Cf) (N - s) (N - s) τ := by
    refine ⟨⟨hCH, disjoint_sdiff_sdiff, disjoint_inter_symm A C, hτ0, by omega, le_rfl,
      by rw [hX1]; exact hmA, by rw [hY1]; exact hτC⟩, ?_, ?_, ?_⟩
    · rw [hcore1, hcore2]; exact disjoint_inter_symm F Cf
    · rw [hcore1, hX2]; exact hmF
    · rw [hcore2, hY2]; exact hτCf
  have hvC : v ∉ C := by rw [hC, mem_colsE10]; exact fun h' => h'.1 rfl
  have hvCf : v ∉ Cf := by
    rw [hCf, mem_colsFg']
    rintro (h' | ⟨-, h'⟩)
    · omega
    · exact h.hvq (by rw [show N - c + σ = v + s by rw [hv]; ring]; exact h')
  have hExt : ExtStanding (A \ C) (C \ A) (A ∩ C) (F ∩ Cf) (N - s) τ v :=
    ⟨hSt, by omega, by omega, fun h' => hvC (mem_sdiff.mp h').1,
      fun h' => hvC (mem_inter.mp h').2, fun h' => hvCf (mem_inter.mp h').2⟩
  have hdom := h.hF_dom
  rw [← hv, ← hA, ← hC, ← hF, ← hCf] at hdom
  have hsN : (s : ℤ) < N := by omega
  have hvmem : v ∈ colsE Y (N - s) := by rw [mem_colsE]; exact ⟨h.hv, by omega⟩
  have hEr : (A \ C) ∪ (A ∩ C) = rowsE10 X (N - (s : ℤ)) := by rw [hX1]
  have hEc : insert v ((C \ A) ∪ (A ∩ C)) = colsE Y (N - (s : ℤ)) := by
    rw [hY1, hC]; exact insert_erase hvmem
  have hFr : (A \ C) ∪ (F ∩ Cf) = rowsF X (s : ℤ) := by rw [hcore1]; exact hX2
  have hFc : (C \ A) ∪ (F ∩ Cf) = colsFg Y (s : ℤ) τ := by rw [hcore2]; exact hY2
  exact splice_hall_ext h.H h.hN h.h0 (by omega) hsN hc hExt hdom hEr hEc hFr hFc hDz

end Mixed10

end SkewRibbonPeriod
