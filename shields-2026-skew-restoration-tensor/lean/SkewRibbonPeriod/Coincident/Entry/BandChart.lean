-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/BandChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/BandChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/BandChart.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.CapWindows
import SkewRibbonPeriod.Coincident.Entry.BandLists

/-!
# The marked betas of the reader source, band by band

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `eq:marked-floor`, `lem:coincident-reader`): the marked rows of the coincident
source are `{L g + τ} ∪ ⋃_{a ≤ L} (a g + J_a)` and its marked columns
`{τ} ∪ ⋃_{a ≤ L} (a g + K_a)`, with `(J_a, K_a)` the lists of the band block `B_a`, and
`B_0 = B_A`, `B_L = B_{L-A}` (the caps carry internal band lists).

* `mem_xi_iff_Xw_of`, `mem_zeta_iff_Yw_of`: the beta lists of any profile `P` of `S` are the
  positions of the closed words of `S`; so `reader_cap_lists` holds for every profile.
* `capBand A L a`: the internal band whose lists band `a` carries: `A` at `a = 0`, `L - A` at
  `a = L`, and `a` otherwise.
* `marked_rows_iff`, `marked_cols_iff`: a beta of residue at most `u` is the border or
  `a g + J_a(t)`, respectively `a g + K_a(t)`, for exactly the band lists of `reader_band_lists`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing BandBlock

namespace CapFrame

variable {S : Diagram} {n : ℕ} {P : Profile n} {v : ℤ × ℤ}

/-- **The row betas of any profile of `S` are the positions of the closed upper word.** -/
theorem mem_xi_iff_Xw_of (hS : S = translate v P.cells) (x : ℤ) :
    x ∈ Finset.univ.image P.xi ↔ 0 ≤ x ∧ x ≤ (span S : ℤ) ∧ Xw S x = 1 := by
  have hsp : P.xi 0 = span S := by rw [hS, span_translate, Profile.span_cells]
  have hPc : IsConnectedSkew P.cells := P.isConnectedSkew_cells
  have hspP : (span P.cells : ℤ) = P.xi 0 := by rw [Profile.span_cells]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have hpos := P.xi_pos i
    have hle : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
    refine ⟨hpos.le, by rw [← hsp]; exact hle, ?_⟩
    by_cases h0 : P.xi i = P.xi 0
    · rw [h0, hsp]; exact Xw_span (by have := P.xi_pos 0; omega)
    · have hlt : P.xi i < P.xi 0 := lt_of_le_of_ne hle h0
      rw [Xw_of_mem hpos (by rw [← hsp]; exact hlt), hS,
        wordB_translate hPc v hpos (by rw [hspP]; exact hlt), wordB_cells_eq P hpos hlt]
      exact ite_eq_left ⟨i, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    by_cases hN : x = (span S : ℤ)
    · exact ⟨0, by rw [hsp, hN]⟩
    by_cases hx0 : x = 0
    · subst hx0; rw [Xw_zero] at h2; omega
    have hx1 : 1 ≤ x := by omega
    have hxN : x < P.xi 0 := by rw [hsp]; omega
    rw [Xw_of_mem hx1 (by omega), hS, wordB_translate hPc v hx1 (by rw [hspP]; exact hxN),
      wordB_cells_eq P hx1 hxN] at h2
    by_contra hc
    rw [ite_eq_right (by simpa using hc)] at h2
    exact absurd h2 (by norm_num)

/-- **The column betas of any profile of `S` are the positions of the closed lower word.** -/
theorem mem_zeta_iff_Yw_of (hS : S = translate v P.cells) (y : ℤ) :
    y ∈ Finset.univ.image P.zeta ↔ 0 ≤ y ∧ y ≤ (span S : ℤ) ∧ Yw S y = 1 := by
  have hsp : P.xi 0 = span S := by rw [hS, span_translate, Profile.span_cells]
  have hPc : IsConnectedSkew P.cells := P.isConnectedSkew_cells
  have hspP : (span P.cells : ℤ) = P.xi 0 := by rw [Profile.span_cells]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have hnn := P.zeta_nonneg i
    have hlt : P.zeta i < P.xi 0 := by
      have := P.xi_sub_zeta i; have := P.r_pos i
      have := P.xi_strictAnti.antitone (Fin.zero_le i)
      omega
    refine ⟨hnn, by rw [← hsp]; exact hlt.le, ?_⟩
    by_cases h0 : P.zeta i = 0
    · rw [h0]; exact Yw_zero S
    · have hpos : 1 ≤ P.zeta i := by omega
      rw [Yw_of_mem hpos (by rw [← hsp]; exact hlt), hS,
        wordA_translate hPc v hpos (by rw [hspP]; exact hlt), wordA_cells_eq P hpos hlt]
      exact ite_eq_left ⟨i, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    by_cases hy0 : y = 0
    · refine ⟨Fin.last n, ?_⟩; rw [hy0]; exact P.zeta_last
    by_cases hN : y = (span S : ℤ)
    · subst hN; rw [Yw_span (by have := P.xi_pos 0; omega)] at h2; omega
    have hy1 : 1 ≤ y := by omega
    have hyN : y < P.xi 0 := by rw [hsp]; omega
    rw [Yw_of_mem hy1 (by omega), hS, wordA_translate hPc v hy1 (by rw [hspP]; exact hyN),
      wordA_cells_eq P hy1 hyN] at h2
    by_contra hc
    rw [ite_eq_right (by simpa using hc)] at h2
    exact absurd h2 (by norm_num)

/-- The row betas of two profiles of one diagram agree. -/
theorem image_xi_eq (hSc : IsConnectedSkew S) (hS : S = translate v P.cells) :
    Finset.univ.image P.xi = Finset.univ.image (cellProfile S).2.xi := by
  ext x; rw [mem_xi_iff_Xw_of hS, mem_xi_iff_Xw hSc]

/-- The column betas of two profiles of one diagram agree. -/
theorem image_zeta_eq (hSc : IsConnectedSkew S) (hS : S = translate v P.cells) :
    Finset.univ.image P.zeta = Finset.univ.image (cellProfile S).2.zeta := by
  ext y; rw [mem_zeta_iff_Yw_of hS, mem_zeta_iff_Yw hSc]

end CapFrame

namespace BandLists

variable {n : ℕ} {P : Profile n} {w u : ℤ}

/-- **The row betas in a window are the shifted row list.** -/
theorem mem_window_xi (hw : 1 ≤ w) (hu : 0 ≤ u) (hlo : NoInterior P (w - 1))
    (hξ0 : w + u < P.xi 0) {m : ℕ} (hm : qIdx P w hw + 1 - pIdx P w u = m + 1) {d : ℤ}
    (hd0 : 0 ≤ d) (hdu : d ≤ u) :
    w + d ∈ Finset.univ.image P.xi ↔ ∃ t : Fin (m + 1), winXi P w u (m + 1) t = d := by
  have hq := qIdx_le (P := P) hw
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have hjx : xiN P j = w + d := by rw [xiN_fin]; exact hj
    have hwin := (xi_window_iff hw hu hlo hξ0 j.2).mp ⟨by omega, by omega⟩
    refine ⟨⟨j - pIdx P w u, by omega⟩, ?_⟩
    unfold winXi
    simp only
    rw [show pIdx P w u + (j - pIdx P w u) = j by omega, hjx]; ring
  · rintro ⟨t, ht⟩
    have htq : pIdx P w u + t < n + 1 := by have := t.2; omega
    refine ⟨⟨pIdx P w u + t, htq⟩, ?_⟩
    have := xiN_fin P ⟨pIdx P w u + t, htq⟩
    unfold winXi at ht
    simp only at this
    rw [← this]; omega

/-- **The column betas in a window are the shifted column list.** -/
theorem mem_window_zeta (hw : 1 ≤ w) (hhi : NoInterior P (w + u)) (hξ0 : w + u < P.xi 0)
    {m : ℕ} (hm : qIdx P w hw + 1 - pIdx P w u = m + 1) {d : ℤ} (hd0 : 0 ≤ d) (hdu : d ≤ u) :
    w + d ∈ Finset.univ.image P.zeta ↔ ∃ t : Fin (m + 1), winZeta P w u (m + 1) t = d := by
  have hq := qIdx_le (P := P) hw
  have hp1 := one_le_pIdx (P := P) hξ0
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have hjz : zetaN P j = w + d := by rw [zetaN_fin]; exact hj
    have hwin := (zeta_window_iff hw hhi j.2).mp ⟨by omega, by omega⟩
    refine ⟨⟨j + 1 - pIdx P w u, by omega⟩, ?_⟩
    unfold winZeta
    simp only
    rw [show pIdx P w u - 1 + (j + 1 - pIdx P w u) = j by omega, hjz]; ring
  · rintro ⟨t, ht⟩
    have htq : pIdx P w u - 1 + t < n + 1 := by have := t.2; omega
    refine ⟨⟨pIdx P w u - 1 + t, htq⟩, ?_⟩
    have := zetaN_fin P ⟨pIdx P w u - 1 + t, htq⟩
    unfold winZeta at ht
    simp only at this
    rw [← this]; omega

/-- The internal band whose lists band `a` carries: `A` at `a = 0`, `L - A` at `a ≥ L`, and `a`
otherwise. -/
def capBand (A L a : ℕ) : ℕ := if a = 0 then A else if L ≤ a then L - A else a

theorem capBand_internal {A L : ℕ} (hA1 : 1 ≤ A) (hAL : A < L) (a : ℕ) :
    1 ≤ capBand A L a ∧ capBand A L a < L := by
  unfold capBand; split_ifs <;> omega

theorem capBand_idem {A L : ℕ} (hA1 : 1 ≤ A) (hAL : A < L) (a : ℕ) :
    capBand A L (capBand A L a) = capBand A L a := by
  have := capBand_internal hA1 hAL a
  generalize capBand A L a = c at this ⊢
  unfold capBand; split_ifs <;> omega

theorem capBand_mid {A L a : ℕ} (h1 : 1 ≤ a) (h2 : a < L) : capBand A L a = a := by
  unfold capBand; split_ifs <;> omega

variable {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}

open Finset in
/-- **The marked lists of the reader source, band by band.**  For any profile `P` of `S` there are
a class `φ`, a phase `τ`, a size `κ + 1` and band lists `J_a`, `K_a` (`a ≤ L`, the lists of the
internal band `capBand A L a`) such that every block `(J_a, K_a)` is strictly decreasing with no
empty row and overlapping consecutive rows, has labels in `[0, u]`, the port labels `u` first and
`0` last, and determinant `φ`; the window of each internal band carries its lists; the bottom
window carries `(J_0, K_0 ∪ {τ})` with `τ ∉ K_0`, and the top window `(J_L ∪ {τ}, K_L)` with
`τ ∉ J_L`. -/
theorem reader_marked_lists (hR : ReaderData S χ A B g u m j k L r) {n : ℕ} (P : Profile n)
    (v : ℤ × ℤ) (hS : S = translate v P.cells) :
    ∃ (φ : Lambda) (τ κ : ℕ) (Jv Kv : ℕ → Fin (κ + 1) → ℕ),
      0 < τ ∧ τ < u ∧ phaseS χ.ω = τ ∧
      (∀ a, StrictAnti (Jv a)) ∧ (∀ a, StrictAnti (Kv a)) ∧
      (∀ a t, Kv a t < Jv a t) ∧ (∀ a (t : Fin κ), Kv a t.castSucc ≤ Jv a t.succ) ∧
      (∀ a t, Jv a t ≤ u) ∧ (∀ a, Jv a 0 = u) ∧ (∀ a, Kv a (Fin.last κ) = 0) ∧
      (∀ a, betaDet (fun t => (Jv a t : ℤ)) (fun t => (Kv a t : ℤ)) = φ) ∧
      (∀ a, 1 ≤ a → a < L → ∀ d : ℕ, d ≤ u →
        ((((a * g + d : ℕ) : ℤ) ∈ univ.image P.xi ↔ ∃ t, Jv a t = d) ∧
          (((a * g + d : ℕ) : ℤ) ∈ univ.image P.zeta ↔ ∃ t, Kv a t = d))) ∧
      (∀ d : ℕ, d ≤ u →
        (((d : ℕ) : ℤ) ∈ univ.image P.xi ↔ ∃ t, Jv 0 t = d) ∧
          (((d : ℕ) : ℤ) ∈ univ.image P.zeta ↔ (∃ t, Kv 0 t = d) ∨ d = τ)) ∧
      (∀ t, Kv 0 t ≠ τ) ∧
      (∀ d : ℕ, d ≤ u →
        ((((L * g + d : ℕ) : ℤ) ∈ univ.image P.xi ↔ (∃ t, Jv L t = d) ∨ d = τ) ∧
          (((L * g + d : ℕ) : ℤ) ∈ univ.image P.zeta ↔ ∃ t, Kv L t = d))) ∧
      (∀ t, Jv L t ≠ τ) ∧
      (∀ a, Jv a = Jv (capBand A L a) ∧ Kv a = Kv (capBand A L a)) := by
  obtain ⟨φ, κ, hb⟩ := reader_band_lists hR P v hS
  have hA1 : 1 ≤ A := by have := hR.A_two; omega
  have hAL : A < L := by rw [hR.L_eq]; have := hR.outer_two; have := hR.A_two; nlinarith
  have hSc : IsConnectedSkew S := hR.heights.1
  set Jv : ℕ → Fin (κ + 1) → ℕ := fun a t =>
    (winXi P ((capBand A L a * g : ℕ) : ℤ) u (κ + 1) t).toNat with hJv
  set Kv : ℕ → Fin (κ + 1) → ℕ := fun a t =>
    (winZeta P ((capBand A L a * g : ℕ) : ℤ) u (κ + 1) t).toNat with hKv
  -- the data of the band `capBand a`
  have hd := fun a => hb (capBand A L a) (capBand_internal hA1 hAL a).1
    (capBand_internal hA1 hAL a).2
  have hZnn : ∀ a t, 0 ≤ winZeta P ((capBand A L a * g : ℕ) : ℤ) u (κ + 1) t := fun a t => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hd a; exact h t
  have hXnn : ∀ a t, 0 ≤ winXi P ((capBand A L a * g : ℕ) : ℤ) u (κ + 1) t := fun a t => by
    obtain ⟨-, -, -, -, -, hl, -⟩ := hd a; exact (hZnn a t).trans (hl t).le
  have eJ : ∀ a t, (Jv a t : ℤ) = winXi P ((capBand A L a * g : ℕ) : ℤ) u (κ + 1) t :=
    fun a t => Int.toNat_of_nonneg (hXnn a t)
  have eK : ∀ a t, (Kv a t : ℤ) = winZeta P ((capBand A L a * g : ℕ) : ℤ) u (κ + 1) t :=
    fun a t => Int.toNat_of_nonneg (hZnn a t)
  -- membership in an internal band window
  have memb : ∀ i, 1 ≤ i → i < L → ∀ d : ℕ, d ≤ u →
      ((((i * g + d : ℕ) : ℤ) ∈ univ.image P.xi ↔ ∃ t, Jv i t = d) ∧
        (((i * g + d : ℕ) : ℤ) ∈ univ.image P.zeta ↔ ∃ t, Kv i t = d)) := by
    intro i hi1 hiL d hdu
    obtain ⟨hw, hξ0, hlo, hhi, -, -, -⟩ := reader_band_window hR P v hS hi1 hiL
    obtain ⟨hw', hm, -⟩ := hb i hi1 hiL
    have e : (((i * g + d : ℕ) : ℤ)) = ((i * g : ℕ) : ℤ) + (d : ℤ) := by push_cast; ring
    have hci := capBand_mid (A := A) hi1 hiL
    rw [e, mem_window_xi hw (by positivity) hlo hξ0 hm (by positivity) (by exact_mod_cast hdu),
      mem_window_zeta hw hhi hξ0 hm (by positivity) (by exact_mod_cast hdu)]
    constructor <;> constructor
    · rintro ⟨t, ht⟩; exact ⟨t, by have := eJ i t; rw [hci] at this; omega⟩
    · rintro ⟨t, ht⟩; exact ⟨t, by have := eJ i t; rw [hci] at this; omega⟩
    · rintro ⟨t, ht⟩; exact ⟨t, by have := eK i t; rw [hci] at this; omega⟩
    · rintro ⟨t, ht⟩; exact ⟨t, by have := eK i t; rw [hci] at this; omega⟩
  have hc0 : capBand A L 0 = A := by simp [capBand]
  have hcL : capBand A L L = L - A := by simp [capBand]; omega
  have hcA : capBand A L A = A := capBand_mid hA1 hAL
  have hcLA : capBand A L (L - A) = L - A := capBand_mid (by omega) (by omega)
  have hJ0 : Jv 0 = Jv A := by funext t; simp only [Jv, hc0, hcA]
  have hK0 : Kv 0 = Kv A := by funext t; simp only [Kv, hc0, hcA]
  have hJL : Jv L = Jv (L - A) := by funext t; simp only [Jv, hcL, hcLA]
  have hKL : Kv L = Kv (L - A) := by funext t; simp only [Kv, hcL, hcLA]
  -- the cap windows
  obtain ⟨τ, hτ0, hτu, hph, hcap⟩ := reader_cap_lists hR
  rw [← CapFrame.image_xi_eq hSc hS, ← CapFrame.image_zeta_eq hSc hS] at hcap
  have hτA := (hcap 0 (by omega)).2.2.2.2.1
  have hτLA := (hcap 0 (by omega)).2.2.2.2.2
  refine ⟨φ, τ, κ, Jv, Kv, hτ0, hτu, hph, fun a => ?_, fun a => ?_, fun a t => ?_, fun a t => ?_,
    fun a t => ?_, fun a => ?_, fun a => ?_, fun a => ?_, memb, fun d hdu => ?_, fun t ht => ?_,
    fun d hdu => ?_, fun t ht => ?_, fun a => ⟨?_, ?_⟩⟩
  · obtain ⟨-, -, -, hx, -⟩ := hd a
    intro s t hst; have := hx hst; have := eJ a s; have := eJ a t; omega
  · obtain ⟨-, -, -, -, hz, -⟩ := hd a
    intro s t hst; have := hz hst; have := eK a s; have := eK a t; omega
  · obtain ⟨-, -, -, -, -, hl, -⟩ := hd a
    have := hl t; have := eJ a t; have := eK a t; omega
  · obtain ⟨-, -, -, -, -, -, ho, -⟩ := hd a
    have := ho t; have := eJ a t.succ; have := eK a t.castSucc; omega
  · obtain ⟨-, -, -, -, -, -, -, -, hu', -⟩ := hd a
    have := hu' t; have := eJ a t; omega
  · obtain ⟨-, -, -, -, -, -, -, -, -, h0, -⟩ := hd a
    have := eJ a 0; omega
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, h0⟩ := hd a
    have := eK a (Fin.last κ); omega
  · obtain ⟨-, -, hdet, -⟩ := hd a
    rw [← hdet]
    congr 1 <;> funext t
    · exact eJ a t
    · exact eK a t
  · -- the bottom window
    obtain ⟨c1, c2, -, -, -, -⟩ := hcap d hdu
    have hm := memb A hA1 hAL d hdu
    rw [hJ0, hK0]
    refine ⟨by push_cast at c1 hm ⊢; rw [c1]; exact hm.1, ?_⟩
    push_cast at c2 hm ⊢
    rw [c2, hm.2]
  · rw [hK0] at ht
    exact hτA ((memb A hA1 hAL τ hτu.le).2.mpr ⟨t, ht⟩)
  · -- the top window
    obtain ⟨-, -, c3, c4, -, -⟩ := hcap d hdu
    have hm := memb (L - A) (by omega) (by omega) d hdu
    rw [hJL, hKL]
    refine ⟨?_, ?_⟩
    · rw [c4, hm.1]
    · rw [c3, hm.2]
  · rw [hJL] at ht
    exact hτLA ((memb (L - A) (by omega) (by omega) τ hτu.le).1.mpr ⟨t, ht⟩)
  · funext t; simp only [Jv, capBand_idem hA1 hAL]
  · funext t; simp only [Kv, capBand_idem hA1 hAL]

end BandLists

end SkewRibbonPeriod
