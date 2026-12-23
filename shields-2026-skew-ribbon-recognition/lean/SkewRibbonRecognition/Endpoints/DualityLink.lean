/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Endpoints.EndpointIncidence

/-!
# The height link between an original mark and the finer's lower copy

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`).

The source `E = V ∘ J` carries two window descriptions of its diagonals: through the finer `J`,
whose first `v` and last `v` diagonals are `h_W(a) + [s ≤ a]` and `h_W(a) + [a < t]`
(`height_first_window`, `height_last_window`), and through a legal nonempty mark `ω` of `E` of
width `w`, whose first and last `w` diagonals are `h_{W_ω}(a) + [s' ≤ a]` and
`h_{W_ω}(a) + [a < t']` (`height_mark_first`, `height_mark_last`).  Comparing them gives the
per-diagonal formula `mark_window_height` and, summed over `a < w`, `mark_window_sum`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewGluing.MarkedInner SkewRibbonRecognition.Comparison

/-- The first `v` diagonals of `E` are those of the finer: `h_E(a) = h_W(a) + [s ≤ a]`. -/
theorem height_first_window (L : LandingData) {s t : ℤ} (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases s t) {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ L.μ.widthZ - 1) :
    heightAt L.E a = heightAt L.μ.W a + (if s ≤ a then 1 else 0) := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hq := hl.width_lt_period
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hWspan : (span L.μ.W : ℤ) = L.μ.widthZ := rfl
  have hmW := hl.minContent_W
  have hN := span_compose L.connV L.legal
  have hM : (1 : ℤ) ≤ span L.V := by
    have := span_eq_of_isConnectedSkew L.connV
    have := minContent_le (maxContent_mem L.connV.2.1)
    omega
  have hEc : IsConnectedSkew L.E := by
    unfold LandingData.E; exact L.legal.isConnectedSkew_compose L.connV
  have e1 := heightAt_eq hEc (k := a) h0 (by
    have : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width := hN
    unfold LandingData.E at *
    nlinarith [L.legal.period_pos])
  have e2 := height_compose_first L.legal L.connV (j := a) h0 (by omega)
  have e3 := height_E_lower hl hph (a := a) h0 h1
  have e4 := heightAt_eq hWc (k := a) h0 (by omega)
  rw [hmW] at e4
  unfold LandingData.E at e1 ⊢
  rw [e1, e2, e3, e4]

/-- The last `v` diagonals of `E` are those of the finer: with `k = S - v + a`,
`h_E(k) = h_W(a) + [a < t]`. -/
theorem height_last_window (L : LandingData) {s t : ℤ} (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases s t) {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ L.μ.widthZ - 1) :
    heightAt L.E (L.S - L.μ.widthZ + a) = heightAt L.μ.W a + (if a < t then 1 else 0) := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hq := hl.width_lt_period
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hWspan : (span L.μ.W : ℤ) = L.μ.widthZ := rfl
  have hmW := hl.minContent_W
  have hN := span_compose L.connV L.legal
  have hM : (1 : ℤ) ≤ span L.V := by
    have := span_eq_of_isConnectedSkew L.connV
    have := minContent_le (maxContent_mem L.connV.2.1)
    omega
  have hEc : IsConnectedSkew L.E := by
    unfold LandingData.E; exact L.legal.isConnectedSkew_compose L.connV
  have hS : L.S = (span L.V : ℤ) * L.μ.period + L.μ.width := by
    unfold LandingData.S LandingData.E; exact hN
  have hk : L.S - L.μ.widthZ + a = (span L.V : ℤ) * L.μ.period + a := by omega
  have hk0 : 0 ≤ L.S - L.μ.widthZ + a := by rw [hk]; nlinarith [L.legal.period_pos]
  have hkS : L.S - L.μ.widthZ + a < (span L.E : ℤ) := by
    have : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width := hN
    omega
  have e1 := heightAt_eq hEc hk0 hkS
  have hk1 : ((span L.V : ℤ) - 1) * L.μ.period + L.μ.width ≤ L.S - L.μ.widthZ + a := by
    rw [hk]; nlinarith
  have e2 := height_compose_last L.legal L.connV hk1 (by omega)
  have e : L.S - L.μ.widthZ + a - ((span L.V : ℤ) - 1) * L.μ.period = a + L.μ.period := by
    rw [hk]; ring
  rw [e] at e2
  have e3 := height_E_upper hl hph (a := a) h0 h1
  have e4 := height_upper hl h0 h1
  have e5 := heightAt_eq hWc (k := a) h0 (by omega)
  rw [hmW] at e5
  unfold LandingData.E at e1 ⊢
  rw [e1, e2, e3, e4, e5]

/-- A legal nonempty mark `ω` of the source, of width `w`, has period `Q`. -/
theorem mark_period (L : LandingData) (ω : MarkedInner) (hω : ω.IsLegalNonempty)
    (hE : ω.E = L.E) (hw : (ω.width : ℤ) = L.w) : ω.period = L.Q := by
  have := hω.span_eq
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  unfold LandingData.Q LandingData.S
  rw [← hE]; omega

/-- The first `w` diagonals of `E`, read through the mark `ω`. -/
theorem height_mark_first (L : LandingData) (ω : MarkedInner) (hω : ω.IsLegalNonempty)
    (hE : ω.E = L.E) {s' t' : ℤ} (hph : ω.IsPhases s' t') {a : ℤ} (h0 : 0 ≤ a)
    (h1 : a ≤ ω.widthZ - 1) :
    heightAt L.E a = heightAt ω.W a + (if s' ≤ a then 1 else 0) := by
  have hWc : IsConnectedSkew ω.W := hω.nonemptyMark.2.1
  have hq := hω.width_lt_period
  have hEc : IsConnectedSkew ω.E := by
    rw [hE]; unfold LandingData.E; exact L.legal.isConnectedSkew_compose L.connV
  have hmW := hω.minContent_W
  have hsp : (span ω.E : ℤ) = ω.period + ω.width := hω.span_eq
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have e1 := heightAt_eq hEc (k := a) h0 (by omega)
  have e3 := height_E_lower hω hph h0 h1
  have e4 := heightAt_eq hWc (k := a) h0 (by
    have : (span ω.W : ℤ) = ω.widthZ := rfl
    omega)
  rw [hmW] at e4
  rw [← hE, e1, e3, e4]

/-- The last `w` diagonals of `E`, read through the mark `ω`: at `Q + a`. -/
theorem height_mark_last (L : LandingData) (ω : MarkedInner) (hω : ω.IsLegalNonempty)
    (hE : ω.E = L.E) {s' t' : ℤ} (hph : ω.IsPhases s' t') {a : ℤ} (h0 : 0 ≤ a)
    (h1 : a ≤ ω.widthZ - 1) :
    heightAt L.E (ω.period + a) = heightAt ω.W a + (if a < t' then 1 else 0) := by
  have hWc : IsConnectedSkew ω.W := hω.nonemptyMark.2.1
  have hq := hω.width_lt_period
  have hEc : IsConnectedSkew ω.E := by
    rw [hE]; unfold LandingData.E; exact L.legal.isConnectedSkew_compose L.connV
  have hmW := hω.minContent_W
  have hsp : (span ω.E : ℤ) = ω.period + ω.width := hω.span_eq
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have e1 := heightAt_eq hEc (k := ω.period + a) (by omega) (by omega)
  have e3 := height_E_upper hω hph h0 h1
  have e4 := height_upper hω h0 h1
  have e5 := heightAt_eq hWc (k := a) h0 (by
    have : (span ω.W : ℤ) = ω.widthZ := rfl
    omega)
  rw [hmW] at e5
  rw [← hE, e1, add_comm ω.period a, e3, e4, e5]

/-- **The per-diagonal link.**  For `0 ≤ a < w`, with `δ = v - w`, the finer's lower copy `W`
and the mark's lower copy satisfy
`h_W(a) + [s ≤ a] - h_W(δ + a) - [δ + a < t] = [s' ≤ a] - [a < t']`. -/
theorem mark_window_height (L : LandingData) {s t s' t' : ℤ} (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases s t) (hw : (L.w : ℤ) < L.μ.widthZ) (ω : MarkedInner)
    (hω : ω.IsLegalNonempty) (hE : ω.E = L.E) (hωw : (ω.width : ℤ) = L.w)
    (hph' : ω.IsPhases s' t') {a : ℤ} (h0 : 0 ≤ a) (h1 : a < (L.w : ℤ)) :
    heightAt L.μ.W a + (if s ≤ a then 1 else 0)
      - (heightAt L.μ.W (L.δ + a) + (if L.δ + a < t then 1 else 0))
      = (if s' ≤ a then 1 else 0) - (if a < t' then 1 else 0) := by
  have hQ := mark_period L ω hω hE hωw
  have hwz : ω.widthZ = L.w := hωw
  have hvz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hδ : L.δ = L.μ.widthZ - L.w := rfl
  have f1 := height_first_window L hW hph h0 (by omega)
  have f2 := height_last_window L hW hph (a := L.δ + a) (by omega)
    (by omega)
  have m1 := height_mark_first L ω hω hE hph' h0 (by omega)
  have m2 := height_mark_last L ω hω hE hph' h0 (by omega)
  have e : L.S - L.μ.widthZ + (L.δ + a) = ω.period + a := by
    rw [hQ]; unfold LandingData.Q; omega
  rw [e] at f2
  omega

/-- The windowed sum of the link: summing `mark_window_height` over `a < w` gives
`(S_w + S_δ) - S_v`-type identity in height form. -/
theorem mark_window_sum (L : LandingData) {s t s' t' : ℤ} (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases s t) (hw : (L.w : ℤ) < L.μ.widthZ) (ω : MarkedInner)
    (hω : ω.IsLegalNonempty) (hE : ω.E = L.E) (hωw : (ω.width : ℤ) = L.w)
    (hph' : ω.IsPhases s' t') :
    ∑ a ∈ Finset.range L.w,
      (heightAt L.μ.W (a : ℤ) + (if s ≤ (a : ℤ) then 1 else 0)
        - (heightAt L.μ.W (L.δ + a) + (if L.δ + a < t then 1 else 0)))
      = ∑ a ∈ Finset.range L.w,
        ((if s' ≤ (a : ℤ) then 1 else 0) - (if (a : ℤ) < t' then 1 else 0)) :=
  Finset.sum_congr rfl fun a ha =>
    mark_window_height L hW hph hw ω hω hE hωw hph' (by positivity)
      (by exact_mod_cast Finset.mem_range.mp ha)

/-- Contacts `s = v`, `t = 0` of the finer: the mark's lower phase is `w` exactly when the finer's
lower copy has equal heights at `w - 1` and `v - 1`. -/
theorem mark_lower_phase_iff (L : LandingData) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases L.μ.widthZ 0) (hw : (L.w : ℤ) < L.μ.widthZ) (ω : MarkedInner)
    (hω : ω.IsLegalNonempty) (hE : ω.E = L.E) (hωw : (ω.width : ℤ) = L.w) {s' t' : ℤ}
    (hph' : ω.IsPhases s' t') (hw0 : 0 < L.w) :
    s' = ω.widthZ ↔ heightAt L.μ.W ((L.w : ℤ) - 1) = heightAt L.μ.W (L.μ.widthZ - 1) := by
  have hwz : ω.widthZ = L.w := hωw
  have k := mark_window_height L hW hph hw ω hω hE hωw hph' (a := (L.w : ℤ) - 1) (by omega)
    (by omega)
  have e : L.δ + ((L.w : ℤ) - 1) = L.μ.widthZ - 1 := by
    have : L.δ = L.μ.widthZ - L.w := rfl
    omega
  rw [e] at k
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hph'
  split_ifs at k <;> omega

/-- Contacts `s = v`, `t = 0`: the mark's upper phase is `0` exactly when the finer's lower copy
has equal heights at `0` and `δ`. -/
theorem mark_upper_phase_iff (L : LandingData) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases L.μ.widthZ 0) (hw : (L.w : ℤ) < L.μ.widthZ) (ω : MarkedInner)
    (hω : ω.IsLegalNonempty) (hE : ω.E = L.E) (hωw : (ω.width : ℤ) = L.w) {s' t' : ℤ}
    (hph' : ω.IsPhases s' t') (hw0 : 0 < L.w) :
    t' = 0 ↔ heightAt L.μ.W 0 = heightAt L.μ.W L.δ := by
  have hwz : ω.widthZ = L.w := hωw
  have k := mark_window_height L hW hph hw ω hω hE hωw hph' (a := 0) le_rfl (by omega)
  have hδ : L.δ = L.μ.widthZ - L.w := rfl
  simp only [add_zero] at k
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hph'
  split_ifs at k <;> omega

/-- **The absent-slot duality, reduced.**  With contacts `s = v`, `t = 0`, the mark's phases satisfy
`s' = w ↔ t' = 0` as soon as the finer's lower copy has `h_W(0) = h_W(v - 1)` and
`h_W(w - 1) = h_W(δ)` (the palindromic heights at the two slots). -/
theorem mark_phase_duality (L : LandingData) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases L.μ.widthZ 0) (hw : (L.w : ℤ) < L.μ.widthZ) (ω : MarkedInner)
    (hω : ω.IsLegalNonempty) (hE : ω.E = L.E) (hωw : (ω.width : ℤ) = L.w) {s' t' : ℤ}
    (hph' : ω.IsPhases s' t') (hw0 : 0 < L.w)
    (p0 : heightAt L.μ.W 0 = heightAt L.μ.W (L.μ.widthZ - 1))
    (p1 : heightAt L.μ.W ((L.w : ℤ) - 1) = heightAt L.μ.W L.δ) :
    s' = ω.widthZ ↔ t' = 0 := by
  rw [mark_lower_phase_iff L hW hph hw ω hω hE hωw hph' hw0,
    mark_upper_phase_iff L hW hph hw ω hω hE hωw hph' hw0]
  omega

end SkewRibbonRecognition.Endpoints
