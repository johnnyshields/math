-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/MixedUpperEndpoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/MixedUpperEndpoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/MixedUpperEndpoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.MixedUpperCore
import SkewRibbonRecognition.Children.TerminalSignedExit
import SkewRibbonRecognition.Comparison.MixedFlags
import SkewRibbonPeriod.Core.LastWindow
import SkewGluing.FoldSupplied.HypOrdinary
import SkewGluing.AntitransposeMixed

/-!
# No mixed upper at the endpoint contacts

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-upper-sign`, the endpoint clause:
at a positive ordinary case-(a) finer with contacts `s = v`, `t = 0`, an actual mixed upper of
width `w < v` is impossible (`mixedUpperEndpoint_of_returned`).

The proof reads the three facts of `mixed_upper_corner_d`, `mixed_upper_corner_c` off the landing.

* **The compiler recurrences** on the lower copy `W` of the finer.  The upper mark `ω` of the
  source `E = V ∘_μ J`, of period `Q = N - w`, gives the closed words of `E` on its window
  `[Q, N]` against `[0, w]` (`mixed_Xw_high`, `mixed_Yw_high`, `mixed_slots` in type (d); in type
  (c) the same for the antitransposed mark).  On `[0, w]` the words of `E` are those of `J`, hence
  of `W`; on `[Q, N]` they are those of the last copy of `J` at `r + δ + x`, which the contacts
  `(v, 0)` of `μ` return to `W` at `δ + x`.
* **The singleton count** `C - R = 1` on `[0, δ)` is the height `h_W(δ - 1) = 1` of `ph:pinches`.
* **The returned low equation** `A_{w,0}(W) = A_{v,δ}(W)`, in the full signed mark cofactor gauge,
  is carried as the named input `ReturnedLowEquation`: it is the comparison's returned row value
  at the low slot.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewGluing.MarkedInner SkewRibbonRecognition.Comparison Finset

/-- **The returned low equation** of the proof of `ph:mixed-upper-sign` at `s = v`, `t = 0`: under a
mixed upper of width `w`, the signed cofactors of the lower copy `W` agree at `(w, 0)` and
`(v, δ)`. -/
def ReturnedLowEquation : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a →
    L.μ.IsPhases (L.μ.width : ℤ) 0 → 0 < L.δ → χ.ω.case.IsMixed →
    keyAdj (betaDiagramOf (cellProfile L.μ.W).2) L.w 0 =
      keyAdj (betaDiagramOf (cellProfile L.μ.W).2) L.μ.width L.δ

section Landing

variable (L : LandingData) (hW : L.μ.W.Nonempty) (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
  (hδ : 0 < L.δ)

include hW hph hδ

theorem landing_hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩

omit hph in
theorem delta_eq : L.δ = (L.μ.width : ℤ) - L.w := rfl

/-- The words of `E` on `[1, w]` are those of `W`. -/
theorem words_low {x : ℤ} (h1 : 1 ≤ x) (h2 : x ≤ L.w) :
    wordA L.E x = wordA L.μ.W x ∧ wordB L.E x = wordB L.μ.W x := by
  have hl := landing_hl L hW hph hδ
  have hq := hl.width_lt_period
  have hdl := delta_eq L hW hδ
  have hc := hl.1.period_toNat_cast
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = x := ⟨x.toNat, by omega⟩
  have hk1 : 1 ≤ k := by exact_mod_cast h1
  have hk2 : k < L.μ.period.toNat := by unfold MarkedInner.widthZ at hq; omega
  have e1 := FoldSupplied.wordA_E_eq_compose hl L.connV hk1 hk2
  have e2 := FoldSupplied.wordB_E_eq_compose hl L.connV hk1 hk2
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  refine ⟨?_, ?_⟩
  · change wordA (L.μ.compose L.V) _ = _
    rw [← e1]; exact wordA_E_eq_W hl hph h1 (by omega)
  · change wordB (L.μ.compose L.V) _ = _
    rw [← e2]; exact wordB_E_eq_W hl hph h1 (by omega)

theorem span_E : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width := by
  have hl := landing_hl L hW hph hδ
  have h := hl.span_compose_nat L.connV
  have hc := hl.1.period_toNat_cast
  change (span (L.μ.compose L.V) : ℤ) = _
  rw [h]; push_cast; rw [hc]

/-- The words of `E` at `N - w + x`, `0 ≤ x < w`, are those of `W` at `δ + x`. -/
theorem words_high {x : ℤ} (h0 : 0 ≤ x) (h2 : x ≤ L.w - 1) :
    wordA L.E ((span L.E : ℤ) - L.w + x) = wordA L.μ.W (L.δ + x) ∧
      wordB L.E ((span L.E : ℤ) - L.w + x) = wordB L.μ.W (L.δ + x) := by
  have hl := landing_hl L hW hph hδ
  have hq := hl.width_lt_period
  have hdl := delta_eq L hW hδ
  have hN := span_E L hW hph hδ
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  unfold MarkedInner.widthZ at hq
  have e : (span L.E : ℤ) - L.w + x =
      ((span L.V : ℤ) - 1) * L.μ.period + (L.μ.period + (L.δ + x)) := by rw [hN, hdl]; ring
  rw [e]
  refine ⟨?_, ?_⟩
  · change wordA (L.μ.compose L.V) _ = _
    rw [SkewRibbonPeriod.wordA_compose_last L.legal L.connV (by omega) (by omega),
      wordA_E_shift hl hph (a := L.δ + x) (by omega) (by omega)]
    exact wordA_E_eq_W hl hph (by omega) (by omega)
  · change wordB (L.μ.compose L.V) _ = _
    rw [SkewRibbonPeriod.wordB_compose_last L.legal L.connV (by omega) (by omega),
      wordB_E_shift hl hph (a := L.δ + x) (by omega) (by omega)]
    exact wordB_E_eq_W hl hph (by omega) (by omega)

/-- The closed words of `E` on `[0, w]` are those of `W`. -/
theorem closed_low {x : ℤ} (h0 : 0 ≤ x) (h2 : x ≤ L.w) :
    Xw L.E x = Xw L.μ.W x ∧ Yw L.E x = Yw L.μ.W x := by
  rcases h0.lt_or_eq with h1 | rfl
  · have hl := landing_hl L hW hph hδ
    have hq := hl.width_lt_period
    have hdl := delta_eq L hW hδ
    have hN := span_E L hW hph hδ
    have hV := span_pos L.connV
    have hspW : (span L.μ.W : ℤ) = L.μ.width := rfl
    have hr : 0 < L.μ.period := by unfold MarkedInner.widthZ at hq; omega
    have hNx : x < (span L.E : ℤ) := by rw [hN]; nlinarith
    obtain ⟨a, b⟩ := words_low L hW hph hδ h1 h2
    rw [Xw_of_mem h1 hNx, Xw_of_mem h1 (by omega), Yw_of_mem h1 hNx, Yw_of_mem h1 (by omega),
      a, b]
    exact ⟨rfl, rfl⟩
  · exact ⟨by rw [Xw_zero, Xw_zero], by rw [Yw_zero, Yw_zero]⟩

/-- The closed words of `E` on `[N - w, N]` are those of `W` on `[δ, v]`. -/
theorem closed_high (hEc : IsConnectedSkew L.E) {x : ℤ} (h0 : 0 ≤ x) (h2 : x ≤ L.w) :
    Xw L.E ((span L.E : ℤ) - L.w + x) = Xw L.μ.W (L.δ + x) ∧
      Yw L.E ((span L.E : ℤ) - L.w + x) = Yw L.μ.W (L.δ + x) := by
  have hl := landing_hl L hW hph hδ
  have hq := hl.width_lt_period
  have hdl := delta_eq L hW hδ
  have hN := span_E L hW hph hδ
  have hV := span_pos L.connV
  have hspW : (span L.μ.W : ℤ) = L.μ.width := rfl
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hWp := span_pos hWc
  have hEp := span_pos hEc
  have hr : 0 < L.μ.period := by unfold MarkedInner.widthZ at hq; omega
  have hwN : (L.w : ℤ) < span L.E := by rw [hN]; nlinarith
  rcases (show x < L.w ∨ x = L.w by omega) with hx | rfl
  · obtain ⟨a, b⟩ := words_high L hW hph hδ h0 (by omega)
    rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega),
      Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega), a, b]
    exact ⟨rfl, rfl⟩
  · have e1 : (span L.E : ℤ) - L.w + L.w = span L.E := by ring
    have e2 : L.δ + L.w = span L.μ.W := by rw [hspW, hdl]; ring
    rw [e1, e2, Xw_span hEp, Xw_span hWp, Yw_span hEp, Yw_span hWp]
    exact ⟨rfl, rfl⟩

end Landing

/-! ### The flags of the lower copy as natural numbers -/

section Flags

variable {W : Diagram} (hWc : IsConnectedSkew W)
include hWc

theorem ind_rowsN {k : ℕ} (hk : (k : ℤ) ≤ span W) :
    ind (rowsN (cellProfile W).2) k = Xw W k := by
  have hiff : k ∈ rowsN (cellProfile W).2 ↔ 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ span W ∧ Xw W k = 1 := by
    rw [mem_rowsN, ← mem_betaX_iff_Xw hWc, mem_betaX_iff]
  unfold ind
  rcases Xw_bit hWc (k := k) (by omega) hk with h | h
  · rw [if_neg (by rw [hiff]; omega), h]
  · have hk1 : 1 ≤ (k : ℤ) := by
      by_contra h0
      have : (k : ℤ) = 0 := by omega
      rw [this, Xw_zero] at h; omega
    rw [if_pos (hiff.2 ⟨hk1, hk, h⟩), h]

theorem ind_colsN {k : ℕ} (hk : (k : ℤ) ≤ span W) :
    ind (colsN (cellProfile W).2) k = Yw W k := by
  have hiff : k ∈ colsN (cellProfile W).2 ↔ 0 ≤ (k : ℤ) ∧ (k : ℤ) < span W ∧ Yw W k = 1 := by
    rw [mem_colsN, ← mem_betaY_iff_Yw hWc, mem_betaY_iff]
  unfold ind
  rcases Yw_bit hWc (k := k) (by omega) hk with h | h
  · rw [if_neg (by rw [hiff]; omega), h]
  · have hk1 : (k : ℤ) < span W := by
      by_contra h0
      have : (k : ℤ) = span W := by omega
      rw [this, Yw_span (span_pos hWc)] at h; omega
    rw [if_pos (hiff.2 ⟨by omega, hk1, h⟩), h]

theorem sum_range_hwd {m : ℕ} (hm1 : 1 ≤ m) (hm : (m : ℤ) ≤ span W) :
    ∑ x ∈ range m, (Yw W x - Xw W x) = hwd W ((m : ℤ) - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [hwd_zero, Yw_zero, Xw_zero]
    · rw [Finset.sum_range_succ, ih hm0 (by push_cast at hm; omega)]
      have := hwd_succ W (k := (m : ℤ) - 1) (by omega)
      rw [show (m : ℤ) - 1 + 1 = m by ring] at this
      push_cast
      rw [show (m : ℤ) + 1 - 1 = m by ring, this]

end Flags

/-! ### The endpoint clause -/

section Endpoint

variable (L : LandingData) (hW : L.μ.W.Nonempty) (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
  (hδ : 0 < L.δ) (O : OriginalMark L)

include hW hph hδ

/-- **`ph:mixed-upper-sign` at `s = v`, `t = 0`**, from the returned low equation. -/
theorem false_of_mixed_upper (hmix : O.ω.case.IsMixed)
    (heq : keyAdj (betaDiagramOf (cellProfile L.μ.W).2) L.w 0 =
      keyAdj (betaDiagramOf (cellProfile L.μ.W).2) L.μ.width L.δ) : False := by
  have hl := landing_hl L hW hph hδ
  have hdl := delta_eq L hW hδ
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hspW : (span L.μ.W : ℤ) = L.μ.width := rfl
  have hωl := O.legal
  have hEc : IsConnectedSkew L.E := by rw [← O.inner]; exact hωl.1.1
  have hspω : (span O.ω.E : ℤ) = O.ω.period + O.ω.widthZ := hωl.1.span_eq
  rw [O.inner] at hspω
  have hωw : O.ω.widthZ = (L.w : ℤ) := by unfold MarkedInner.widthZ; rw [O.width_eq]
  rw [hωw] at hspω
  -- the pinch at `δ - 1`
  have hp : Pinches L (L.μ.width : ℤ) 0 :=
    pinches_of_original L hW hph (by unfold MarkedInner.widthZ; omega) O
  have hpd : heightAt L.μ.W (L.δ - 1) = 1 := hp.2.2.2
  -- the profile of `W`
  set P := (cellProfile L.μ.W).2 with hP
  set δN := L.δ.toNat with hδN
  have hδZ : (δN : ℤ) = L.δ := by omega
  have hδ0 : 0 < δN := by omega
  have hv : P.xi 0 = ((L.w + δN : ℕ) : ℤ) := by
    rw [hP, xi_zero_cellProfile hWc, hspW]; push_cast; omega
  have heq' : keyAdj (betaDiagramOf P) ((L.w : ℕ) : ℤ) ((0 : ℕ) : ℤ) =
      keyAdj (betaDiagramOf P) ((L.w + δN : ℕ) : ℤ) ((δN : ℕ) : ℤ) := by
    rw [show ((L.w + δN : ℕ) : ℤ) = L.μ.width by push_cast; omega, hδZ]; exact heq
  -- the singleton count
  have hCR : win (colsN P) 0 δN = win (rowsN P) 0 δN + 1 := by
    have hs := sum_range_hwd hWc (m := δN) hδ0 (by rw [hspW]; omega)
    have hh := hwd_eq_height hWc (k := (δN : ℤ) - 1) (by omega) (by rw [hspW]; omega)
    have hh2 := heightAt_eq hWc (k := L.δ - 1) (by omega) (by rw [hspW]; omega)
    rw [hh] at hs
    rw [show (δN : ℤ) - 1 = L.δ - 1 by omega, ← hh2, hpd] at hs
    unfold win
    simp only [zero_add, Nat.Ico_zero_eq_range]
    have e : ∀ x ∈ range δN, ind (colsN P) x - ind (rowsN P) x =
        Yw L.μ.W x - Xw L.μ.W x := fun x hx => by
      rw [mem_range] at hx
      rw [ind_colsN hWc (by rw [hspW]; omega), ind_rowsN hWc (by rw [hspW]; omega)]
    have := Finset.sum_congr rfl e
    rw [Finset.sum_sub_distrib, hs] at this
    linarith
  -- the closed words of `W` against those of `E`
  have hlow := fun {x : ℤ} => closed_low L hW hph hδ (x := x)
  have hhigh := fun {x : ℤ} => closed_high L hW hph hδ hEc (x := x)
  have hQ : O.ω.period = (span L.E : ℤ) - L.w := by omega
  have hEspan : O.ω.E = L.E := O.inner
  -- the mark is nonempty
  have hωne : O.ω.W.Nonempty := by
    rcases hωl.1.2 with he | hn
    · exfalso; have := he.2.2; unfold AttachCase.IsMixed at hmix; rw [this] at hmix; simp at hmix
    · exact hn.1
  have hωn : O.ω.IsLegalNonempty := ⟨hωl, hωne⟩
  obtain ⟨s, t, hpω⟩ := hωn.exists_phases
  have hHp : O.ω.HasPhases s t := Or.inr ⟨hωne, hpω⟩
  have hs1 := hpω.1; have hs2 := hpω.2.1; have ht1 := hpω.2.2.1
  rw [hωw] at hs2
  -- `ind` on the lower copy at `x` and at `x + δ`
  have iR : ∀ x : ℕ, x ≤ L.w → ind (rowsN P) x = Xw L.μ.W x := fun x hx =>
    ind_rowsN hWc (by rw [hspW]; omega)
  have iC : ∀ x : ℕ, x ≤ L.w → ind (colsN P) x = Yw L.μ.W x := fun x hx =>
    ind_colsN hWc (by rw [hspW]; omega)
  have iR' : ∀ x : ℕ, x ≤ L.w → ind (rowsN P) (x + δN) = Xw L.μ.W (L.δ + x) := fun x hx => by
    rw [ind_rowsN hWc (by rw [hspW]; push_cast; omega)]; push_cast; rw [hδZ, add_comm]
  have iC' : ∀ x : ℕ, x ≤ L.w → ind (colsN P) (x + δN) = Yw L.μ.W (L.δ + x) := fun x hx => by
    rw [ind_colsN hWc (by rw [hspW]; push_cast; omega)]; push_cast; rw [hδZ, add_comm]
  have memR : ∀ k : ℕ, k ∈ rowsN P ↔ ind (rowsN P) k = 1 := fun k => by
    unfold ind; split_ifs with h <;> simp [h]
  have memC : ∀ k : ℕ, k ∈ colsN P ↔ ind (colsN P) k = 1 := fun k => by
    unfold ind; split_ifs with h <;> simp [h]
  have hcase : O.ω.case = .c ∨ O.ω.case = .d := by
    unfold AttachCase.IsMixed at hmix; cases h : O.ω.case <;> simp_all
  rcases hcase with hcc | hcd
  · -- type (c), through the antitransposed mark
    have hna := hωn.anti
    have hcd' : O.ω.anti.case = .d := by rw [anti_case, hcc]; rfl
    have hHp' : O.ω.anti.HasPhases s t := Or.inr ⟨hna.2, hωn.isPhases_anti hpω⟩
    obtain ⟨-, hts, -, -⟩ := mixed_phases hna.1 hcd' hHp'
    obtain ⟨sl1, sl2, -, -⟩ := mixed_slots hna.1 hcd' hHp'
    have hEω := hωl.1.1
    rw [hEspan] at hEω
    have Xa : ∀ k : ℤ, 0 ≤ k → k ≤ (span L.E : ℤ) →
        Xw (antitranspose L.E) k = 1 - Yw L.E k := fun k h1 h2 => Xw_antitranspose hEω h1 h2
    have Ya : ∀ k : ℤ, 0 ≤ k → k ≤ (span L.E : ℤ) →
        Yw (antitranspose L.E) k = 1 - Xw L.E k := fun k h1 h2 => Yw_antitranspose hEω h1 h2
    have hωq := hωl.period_pos
    have hwN : (L.w : ℤ) ≤ span L.E := by omega
    rw [anti_E, hEspan, Ya s (by omega) (by omega)] at sl1
    rw [anti_E, hEspan, Ya t (by omega) (by omega)] at sl2
    -- the recurrences on `E`
    have recX : ∀ x : ℤ, 0 ≤ x → x ≤ L.w →
        Xw L.E ((span L.E : ℤ) - L.w + x) = (if x = s ∨ x = t then 1 else Xw L.E x) := by
      intro x h0 h1
      have h := mixed_Yw_high hna.1 hcd' hHp' (x := x) h0 (by rw [width_anti, O.width_eq]; exact h1)
      rw [anti_E, period_anti, hEspan, hQ, Ya _ (by omega) (by omega),
        Ya _ (by omega) (by omega)] at h
      split_ifs at h ⊢ <;> omega
    have recY : ∀ x : ℤ, 0 ≤ x → x ≤ L.w →
        Yw L.E ((span L.E : ℤ) - L.w + x) = Yw L.E x := by
      intro x h0 h1
      have h := mixed_Xw_high hna.1 hcd' hHp' (x := x) h0 (by rw [width_anti, O.width_eq]; exact h1)
      rw [anti_E, period_anti, hEspan, hQ, Xa _ (by omega) (by omega),
        Xa _ (by omega) (by omega)] at h
      omega
    refine mixed_upper_corner_c P (w := L.w) (δ := δN) (a := t.toNat) (b := s.toNat) hδ0 hv
      (by omega) (by omega) (fun x hx => ?_) (fun x hx => ?_) hCR heq'
    · rw [iR' x hx, iR x hx, ← (hhigh (by omega) (by exact_mod_cast hx)).1,
        ← (hlow (by omega) (by exact_mod_cast hx)).1, recX x (by omega) (by exact_mod_cast hx)]
      unfold contacts
      have es : ((s.toNat : ℕ) : ℤ) = s := by omega
      have et : ((t.toNat : ℕ) : ℤ) = t := by omega
      by_cases hxs : (x : ℤ) = s
      · have : x = s.toNat := by omega
        have hx0 : Xw L.E x = 0 := by rw [hxs]; omega
        rw [if_pos (Or.inl hxs), hx0, if_neg (by omega), if_pos this]; norm_num
      · by_cases hxt : (x : ℤ) = t
        · have : x = t.toNat := by omega
          have hx0 : Xw L.E x = 0 := by rw [hxt]; omega
          rw [if_pos (Or.inr hxt), hx0, if_pos this, if_neg (by omega)]; norm_num
        · rw [if_neg (by tauto), if_neg (by omega), if_neg (by omega)]; ring
    · rw [memC, memC, iC' x hx, iC x hx, ← (hhigh (by omega) (by exact_mod_cast hx)).2,
        ← (hlow (by omega) (by exact_mod_cast hx)).2, recY x (by omega) (by exact_mod_cast hx)]
  · -- type (d)
    obtain ⟨-, hts, -, -⟩ := mixed_phases hωl hcd hHp
    obtain ⟨sl1, sl2, -, -⟩ := mixed_slots hωl hcd hHp
    rw [hEspan] at sl1 sl2
    have recX : ∀ x : ℤ, 0 ≤ x → x ≤ L.w →
        Xw L.E ((span L.E : ℤ) - L.w + x) = Xw L.E x := by
      intro x h0 h1
      have h := mixed_Xw_high hωl hcd hHp (x := x) h0 (by rw [O.width_eq]; exact h1)
      rwa [hEspan, hQ] at h
    have recY : ∀ x : ℤ, 0 ≤ x → x ≤ L.w →
        Yw L.E ((span L.E : ℤ) - L.w + x) = (if x = s ∨ x = t then 0 else Yw L.E x) := by
      intro x h0 h1
      have h := mixed_Yw_high hωl hcd hHp (x := x) h0 (by rw [O.width_eq]; exact h1)
      rwa [hEspan, hQ] at h
    refine mixed_upper_corner_d P (w := L.w) (δ := δN) (a := t.toNat) (b := s.toNat) hδ0 hv
      (by omega) (fun x hx => ?_) (fun x hx => ?_) hCR heq'
    · rw [memR, memR, iR' x hx, iR x hx, ← (hhigh (by omega) (by exact_mod_cast hx)).1,
        ← (hlow (by omega) (by exact_mod_cast hx)).1, recX x (by omega) (by exact_mod_cast hx)]
    · rw [iC' x hx, iC x hx, ← (hhigh (by omega) (by exact_mod_cast hx)).2,
        ← (hlow (by omega) (by exact_mod_cast hx)).2, recY x (by omega) (by exact_mod_cast hx)]
      unfold contacts
      by_cases hxs : (x : ℤ) = s
      · have : x = s.toNat := by omega
        have hx1 : Yw L.E x = 1 := by rw [hxs]; exact sl1
        rw [if_pos (Or.inl hxs), hx1, if_neg (by omega), if_pos this]; norm_num
      · by_cases hxt : (x : ℤ) = t
        · have : x = t.toNat := by omega
          have hx1 : Yw L.E x = 1 := by rw [hxt]; exact sl2
          rw [if_pos (Or.inr hxt), hx1, if_pos this, if_neg (by omega)]; norm_num
        · rw [if_neg (by tauto), if_neg (by omega), if_neg (by omega)]; ring

end Endpoint

/-- **`ph:mixed-upper-sign`, the endpoint clause**, from the returned low equation. -/
theorem mixedUpperEndpoint_of_returned (hR : ReturnedLowEquation) : MixedUpperEndpoint := by
  intro n F H χ ψ L hc hW hca hph hδ hmix
  obtain ⟨-, ⟨t, hE⟩, -, hw⟩ := hc.2.2.2.2.1
  let O : OriginalMark L := ⟨χ.ω.translate t, MarkedInner.isLegal_translate t hc.1.properF.2.2.2,
    by rw [MarkedInner.translate_E, hE], by rw [MarkedInner.width_translate, hw]⟩
  have hmixO : O.ω.case.IsMixed := by
    change (χ.ω.translate t).case.IsMixed; rw [MarkedInner.translate_case]; exact hmix
  exact false_of_mixed_upper L hW hph hδ O hmixO (hR n F H χ ψ L hc hW hca hph hδ hmix)

end SkewRibbonRecognition.Endpoints
