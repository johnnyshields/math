-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/ZeroPortMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/ZeroPortMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/ZeroPortMixed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.ZeroPortCrossed
import SkewRibbonRecognition.Boundary.LiteralMixed

/-!
# Crossed mixed orientations admit no zero-row comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Zero-row comparisons and two-window
sewing" (`sec:boundary`, `ge:zero-port`, the last assertion).

Let `S` carry a proper legal mixed chart through `ω` and `T` one through the rotation `ω*`, both of
span `H = m f + a`.  Then no shift `u` with `H - u ≥ f - 1` gives `X_T(x + u) = X_S(x)` for
`0 ≤ x ≤ H - u` (`zero_port_crossed_mixed`).

Normalize to an inner `μ` of type (d).  One of the two parents is a type-(d) parent `R` read by its
row word, which is periodic with no port and carries `b₀` native ones; the other is the rotation
of a type-(d) parent `C`, whose row word is the reversed column word of `C`, periodic off the two
ports `t`, `s` and carrying `b₀ + 1` filled ones (`sing_r`).  The zero-balance in the two crossed
directions gives `1 = 0` and `-1 = -2` (`mixed_cross_core`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

theorem nat_eq_of_zmod {r a b : ℕ} (ha : a < r) (hb : b < r) (h : (a : ZMod r) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b r).1 h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Reflecting the residues through `M ≥ r - 1` preserves the sum. -/
theorem sum_reflect_sub {r M : ℕ} (hr : 0 < r) (hM : r - 1 ≤ M) (F : ℕ → ℤ) :
    ∑ j ∈ range r, F ((M - j) % r) = ∑ k ∈ range r, F k := by
  have hinv : ∀ j < r, (M - (M - j) % r) % r = j := by
    intro j hj
    have h1 : (M - j) % r < r := Nat.mod_lt _ hr
    apply nat_eq_of_zmod (Nat.mod_lt _ hr) hj
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), ZMod.natCast_mod, Nat.cast_sub (by omega)]
    ring
  refine Finset.sum_nbij' (fun j => (M - j) % r) (fun j => (M - j) % r) ?_ ?_ ?_ ?_ ?_
  · intro j _; exact mem_range.2 (Nat.mod_lt _ hr)
  · intro j _; exact mem_range.2 (Nat.mod_lt _ hr)
  · intro j hj; exact hinv j (mem_range.1 hj)
  · intro j hj; exact hinv j (mem_range.1 hj)
  · intro j _; rfl

/-- **`ge:zero-port`, crossed mixed residue count.**  A row word `X = B₀(· mod r)` with no port
and a column word `Y`, native `C₀` off the ports `t < s ≤ w` with closed caps there, whose filled
count exceeds that of `B₀` by one, admit no reflected zero-row comparison in either direction. -/
theorem mixed_cross_core {r m w t s : ℕ} {X Y Bn Cn : ℕ → ℤ} (hr : 0 < r) (hwr : w < r)
    (hts : t < s) (hsw : s ≤ w)
    (hX : ∀ x ≤ m * r + w, X x = Bn (x % r))
    (hY : ∀ x ≤ m * r + w, x % r ≠ t → x % r ≠ s → Y x = Cn (x % r))
    (hYt : Y t = 1) (hYs : Y s = 1) (hYt' : Y (m * r + t) = 0) (hYs' : Y (m * r + s) = 0)
    (hCt : Cn t = 1) (hCs : Cn s = 1)
    (hsum : ∑ k ∈ range r, Cn k = ∑ k ∈ range r, Bn k + 1)
    {u : ℕ} (huH : u ≤ m * r + w) (hwin : r - 1 ≤ m * r + w - u) :
    (¬ ∀ x ≤ m * r + w - u, Y (m * r + w - x - u) = X x) ∧
      (¬ ∀ x ≤ m * r + w - u, X (x + u) = Y (m * r + w - x)) := by
  set N := m * r + w with hN
  have hmr : m * r ≤ N := by omega
  constructor
  · intro hcmp
    set M := N - u with hM
    have key : ∀ z < r, Cn ((M - z) % r) = Bn z := by
      intro z hz
      set k := (M - z) % r with hk
      have hkr : k < r := Nat.mod_lt _ hr
      have hzk : (M - k) % r = z := by
        have hd := Nat.div_add_mod (M - z) r
        rw [← hk] at hd
        rw [show M - k = z + r * ((M - z) / r) by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hz]
      have hcap : ∀ q, q = k → q ≤ w → Y q = 1 → Bn z = 1 := by
        intro q hq hqw hYq
        have e := hcmp (M - q) (by omega)
        rw [show N - (M - q) - u = q by omega, hYq, hX _ (by omega), hq, hzk] at e
        exact e.symm
      by_cases h1 : k = t
      · rw [h1, hCt]; exact (hcap t h1.symm (by omega) hYt).symm
      by_cases h2 : k = s
      · rw [h2, hCs]; exact (hcap s h2.symm hsw hYs).symm
      have e := hcmp z (by omega)
      rw [show N - z - u = M - z by omega, hY _ (by omega) h1 h2, hX z (by omega),
        Nat.mod_eq_of_lt hz] at e
      exact e
    have := sum_reflect_sub hr (show r - 1 ≤ M by omega) Cn
    rw [sum_congr rfl (fun z hz => key z (mem_range.1 hz))] at this
    linarith
  · intro hcmp
    have key : ∀ j < r, Cn ((N - j) % r) =
        Bn ((j + u) % r) + (if (N - j) % r = t ∨ (N - j) % r = s then 1 else 0) := by
      intro j hj
      set k := (N - j) % r with hk
      have hkr : k < r := Nat.mod_lt _ hr
      have e := hcmp j (by omega)
      rw [hX _ (by omega)] at e
      have hcap : ∀ q, q = k → q ≤ w → Y (m * r + q) = 0 → Bn ((j + u) % r) = 0 := by
        intro q hq hqw hYq
        have hj' : j = w - q := by
          apply nat_eq_of_zmod hj (by omega)
          have h0 : ((k : ℕ) : ZMod r) = ((N - j : ℕ) : ZMod r) := by rw [hk, ZMod.natCast_mod]
          rw [Nat.cast_sub (by omega), hN] at h0
          push_cast at h0
          rw [ZMod.natCast_self, mul_zero, zero_add] at h0
          rw [Nat.cast_sub hqw, hq, h0]
          ring
        have e2 := hcmp (w - q) (by omega)
        rw [show N - (w - q) = m * r + q by omega, hYq, hX _ (by omega), ← hj'] at e2
        exact e2
      by_cases h1 : k = t
      · rw [h1, hCt, hcap t h1.symm (by omega) hYt', ite_eq_left (Or.inl rfl)]; ring
      by_cases h2 : k = s
      · rw [h2, hCs, hcap s h2.symm hsw hYs', ite_eq_left (Or.inr rfl)]; ring
      rw [hY _ (by omega) h1 h2] at e
      rw [ite_eq_right (by tauto), add_zero, e]
    have h1 := sum_reflect_sub hr (show r - 1 ≤ N by omega) Cn
    rw [sum_congr rfl (fun j hj => key j (mem_range.1 hj)), sum_add_distrib] at h1
    have h2 : ∑ j ∈ range r, Bn ((j + u) % r) = ∑ k ∈ range r, Bn k :=
      (sum_shift_eq hr (F := fun z => Bn ((z + u) % r)) (G := Bn) (fun _ _ => rfl)).symm
    have h3 := sum_reflect_sub hr (show r - 1 ≤ N by omega)
      (fun k => if k = t ∨ k = s then (1 : ℤ) else 0)
    have h4 : ∑ k ∈ range r, (if k = t ∨ k = s then (1 : ℤ) else 0) = 2 := by
      rw [sum_boole]
      have : (range r).filter (fun k => k = t ∨ k = s) = {t, s} := by
        ext k; simp only [mem_filter, mem_range, mem_insert, mem_singleton]; omega
      rw [this, card_pair (by omega)]; norm_num
    rw [h2, h3, h4] at h1
    linarith

/-! ### The charts -/

theorem closedX_rotate {P : Diagram} (hP : IsConnectedSkew P) (hpos : 0 < span P) {y : ℕ}
    (hy : y ≤ span P) : closedX (SkewGluing.rotate P) y = closedY P (span P - y) := by
  unfold closedX closedY
  rw [span_rotate]
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [hpos.ne']
  rcases Nat.eq_or_lt_of_le hy with rfl | hyN
  · simp [hpos.ne']
  rw [ite_eq_right hy0.ne', ite_eq_right hyN.ne, ite_eq_right (by omega),
    ite_eq_right (by omega), wordB_rotate hP]
  congr 1; push_cast [hy]; ring

section Native

variable {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hcd : μ.case = .d) {s t : ℤ}
  (hph : μ.IsPhases s t)
include hl hcd hph

theorem mixWords_A_t : 1 ≤ t.toNat → wordA μ.E t.toNat = 1 := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hts := hw.t_lt; have hsv := hw.s_le
  intro ht
  have h1 := hw.copyA t.toNat ht (by omega)
  have h2 := (hw.bits ((μ.period.toNat : ℤ) + t.toNat) (by omega) (by push_cast; omega)).1
  have h3 := (hw.bits t.toNat (by omega) (by push_cast; omega)).1
  rw [ite_eq_right (show t.toNat ≠ s.toNat by omega), ite_eq_left rfl] at h1
  omega

theorem mixWords_A_s : wordA μ.E s.toNat = 1 := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hts := hw.t_lt; have hsv := hw.s_le; have hs1 := hw.s_pos
  rcases Nat.lt_or_ge s.toNat μ.width with hlt | hge
  · have h1 := hw.copyA s.toNat hs1 hlt
    have h2 := (hw.bits ((μ.period.toNat : ℤ) + s.toNat) (by omega) (by push_cast; omega)).1
    have h3 := (hw.bits s.toNat (by omega) (by push_cast; omega)).1
    rw [ite_eq_left rfl, ite_eq_right (show s.toNat ≠ t.toNat by omega)] at h1
    omega
  · have e := hw.A_v
    rw [ite_eq_left (show s.toNat = μ.width by omega)] at e
    rw [show s.toNat = μ.width by omega]; exact e

theorem mixWords_sum :
    ∑ k ∈ range μ.period.toNat, mnA (wordA μ.E) k =
      ∑ k ∈ range μ.period.toNat, mnB (wordB μ.E) k + 1 := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hvr := hw.v_lt; have hv1 := hw.v_pos
  have h := hw.sing_r
  rw [mixFold_ht_eq_sum, show μ.period.toNat - 1 + 1 = μ.period.toNat by omega] at h
  unfold mEps at h
  rw [sum_sub_distrib] at h
  linarith

/-- The closed column caps of a type-(d) parent at its two ports. -/
theorem col_caps {A : Diagram} (hA : IsConnectedSkew A) (hA2 : 2 ≤ span A) :
    closedY (μ.compose A) t.toNat = 1 ∧ closedY (μ.compose A) s.toNat = 1 ∧
      closedY (μ.compose A) (span A * μ.period.toNat + t.toNat) = 0 ∧
      closedY (μ.compose A) (span A * μ.period.toNat + s.toNat) = 0 := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hts := hw.t_lt; have hsv := hw.s_le; have hs1 := hw.s_pos; have hvr := hw.v_lt
  obtain ⟨hN, -, -⟩ := mixed_bridge_d hl hA hcd hA2
  have caps := hl.caps_d hA hcd hph
  obtain ⟨hs0, -, ht0, -, -, -⟩ := id hph
  have hbig : 2 * μ.period.toNat ≤ span A * μ.period.toNat := Nat.mul_le_mul_right _ hA2
  have hwz : μ.widthZ = (μ.width : ℤ) := rfl
  have hsp : (span (μ.compose A) : ℤ) - μ.widthZ = ((span A * μ.period.toNat : ℕ) : ℤ) := by
    rw [hN, hwz]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos t.toNat with h0 | hpos
    · rw [h0]; exact closedY_zero _
    · rw [closedY_interior hpos (by omega), ← wordA_E_eq_compose hl hA hpos (by omega)]
      exact mixWords_A_t hl hcd hph hpos
  · rw [closedY_interior (by omega) (by omega), ← wordA_E_eq_compose hl hA hs1 (by omega)]
    exact mixWords_A_s hl hcd hph
  · rw [closedY_interior (by omega) (by omega)]
    have := caps.2.2.1
    rw [hsp, show (t : ℤ) = (t.toNat : ℤ) by omega] at this
    exact_mod_cast this
  · rcases Nat.lt_or_ge s.toNat μ.width with hlt | hge
    · rw [closedY_interior (by omega) (by omega)]
      have := caps.2.2.2.1 (by omega)
      rw [hsp, show (s : ℤ) = (s.toNat : ℤ) by omega] at this
      exact_mod_cast this
    · rw [show span A * μ.period.toNat + s.toNat = span (μ.compose A) by omega]
      exact closedY_span (by omega)

/-- **The crossed mixed exclusion for one inner.**  For type-(d) parents `R = μ ∘ A` and
`C = μ ∘ A'` of equal span `H`, neither `Y_C(H - x - u) = X_R(x)` nor `X_R(x + u) = Y_C(H - x)`
holds for all `0 ≤ x ≤ H - u` when `H - u ≥ f - 1`. -/
theorem mixed_cross_parents {A A' : Diagram} (hA : IsConnectedSkew A) (hA2 : 2 ≤ span A)
    (hA' : IsConnectedSkew A') (hA2' : 2 ≤ span A') (hspan : span A = span A') {u : ℕ}
    (huH : u ≤ span (μ.compose A)) (hwin : μ.period.toNat - 1 ≤ span (μ.compose A) - u) :
    (¬ ∀ x ≤ span (μ.compose A) - u,
        closedY (μ.compose A') (span (μ.compose A) - x - u) = closedX (μ.compose A) x) ∧
      (¬ ∀ x ≤ span (μ.compose A) - u,
        closedX (μ.compose A) (x + u) = closedY (μ.compose A') (span (μ.compose A) - x)) := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hts := hw.t_lt; have hsv := hw.s_le; have hvr := hw.v_lt
  obtain ⟨hN, -, -⟩ := mixed_bridge_d hl hA hcd hA2
  obtain ⟨hN', -, -⟩ := mixed_bridge_d hl hA' hcd hA2'
  rw [← hspan] at hN'
  obtain ⟨c1, c2, c3, c4⟩ := col_caps hl hcd hph hA' hA2'
  rw [← hspan] at c3 c4
  rw [hN] at huH hwin ⊢
  refine mixed_cross_core (r := μ.period.toNat) (m := span A) (Bn := mnB (wordB μ.E))
    (Cn := mnA (wordA μ.E)) (by omega) hvr hts hsv
    (fun x hx => native_row_compose hl hcd hph hA hA2 x (by rw [hN]; exact hx))
    (fun x hx h1 h2 => native_col_compose hl hcd hph hA' hA2' x (by rw [hN']; exact hx) h1 h2)
    c1 c2 c3 c4 ?_ ?_ (mixWords_sum hl hcd hph) huH hwin
  · simp only [mnA]
    rcases Nat.eq_zero_or_pos t.toNat with h0 | hpos
    · simp [h0]
    · rw [ite_eq_right hpos.ne']; exact mixWords_A_t hl hcd hph hpos
  · simp only [mnA]
    rw [ite_eq_right (by omega)]; exact mixWords_A_s hl hcd hph

end Native

/-- **`ge:zero-port`, crossed mixed orientations are impossible.** -/
theorem zero_port_crossed_mixed {ω : MarkedInner} {D D' S T : Diagram}
    (hχ : (Chart.mk D ω).IsProperLegal) (hχ' : (Chart.mk D' ω.rotate).IsProperLegal)
    (hmix : ω.case.IsMixed) (hS : (Chart.mk D ω).IsChartOf S)
    (hT : (Chart.mk D' ω.rotate).IsChartOf T) (hST : span S = span T) {u : ℕ}
    (huH : u ≤ span S) (hwin : ω.period.toNat - 1 ≤ span S - u) :
    ¬ ∀ x ≤ span S - u, closedX T (x + u) = closedX S x := by
  intro hcmp
  have hω : ω.IsLegal := hχ.2.2.2
  -- reading a chart through the rotation as the rotation of a chart
  have rotRead : ∀ {ν : MarkedInner} {E F : Diagram}, ν.IsLegal → IsConnectedSkew E →
      2 ≤ E.card → (Chart.mk E ν.rotate).IsChartOf F →
      IsConnectedSkew (ν.compose (SkewGluing.rotate E)) ∧
      span F = span (ν.compose (SkewGluing.rotate E)) ∧
      ∀ y ≤ span F, closedX F y = closedY (ν.compose (SkewGluing.rotate E)) (span F - y) := by
    intro ν E F hν hE hE2 hF
    obtain ⟨v, hv⟩ := hF
    change F = SkewGluing.translate v (ν.rotate.compose E) at hv
    have hrE : IsConnectedSkew (SkewGluing.rotate E) := isConnectedSkew_rotate hE
    have hC : IsConnectedSkew (ν.compose (SkewGluing.rotate E)) := hν.isConnectedSkew_compose hrE
    have heq : ν.rotate.compose E = SkewGluing.rotate (ν.compose (SkewGluing.rotate E)) := by
      have := rotate_compose (D := SkewGluing.rotate E) (hE.2.1.image _) ν
      rwa [SkewGluing.rotate_rotate] at this
    have hsp : span F = span (ν.compose (SkewGluing.rotate E)) := by
      rw [hv, span_translate, heq, span_rotate]
    have hpos : 0 < span (ν.compose (SkewGluing.rotate E)) := by
      have h2 : 2 ≤ span (SkewGluing.rotate E) := by
        rw [span_rotate]; exact two_le_span_of_two_le_card hE hE2
      by_cases hW : ν.W = ∅
      · have := span_compose_empty_nat ⟨hν, hW⟩ hrE
        have := hν.period_pos
        have hG := period_toNat hν
        nlinarith
      · have := span_compose_nat ⟨hν, Finset.nonempty_iff_ne_empty.2 hW⟩ hrE
        have := hν.period_pos
        have hG := period_toNat hν
        nlinarith
    refine ⟨hC, hsp, fun y hy => ?_⟩
    have hRc := isConnectedSkew_rotate hC
    have hy' : y ≤ span (ν.compose (SkewGluing.rotate E)) := by rw [← hsp]; exact hy
    rw [hsp, hv, heq, closedX_translate hRc v (by rw [span_rotate]; exact hy'),
      closedX_rotate hC hpos hy']
  have dRead : ∀ {ν : MarkedInner} {E F : Diagram}, ν.IsLegal → IsConnectedSkew E →
      (Chart.mk E ν).IsChartOf F →
      span F = span (ν.compose E) ∧ ∀ y ≤ span F, closedX F y = closedX (ν.compose E) y := by
    intro ν E F hν hE hF
    obtain ⟨v, hv⟩ := hF
    change F = SkewGluing.translate v (ν.compose E) at hv
    have hC : IsConnectedSkew (ν.compose E) := hν.isConnectedSkew_compose hE
    have hsp : span F = span (ν.compose E) := by rw [hv, span_translate]
    exact ⟨hsp, fun y hy => by rw [hv]; exact closedX_translate hC v (by rw [← hsp]; exact hy)⟩
  have hW : ω.W.Nonempty := by
    by_contra hW
    have := (show ω.IsLegalEmpty from ⟨hω, Finset.not_nonempty_iff_eq_empty.1 hW⟩).case_a
    simp [AttachCase.IsMixed, this] at hmix
  rcases hmix with hcc | hcd
  · -- type (c): the rotation `μ = ω*` is of type (d), and `S` is read through `μ*`
    set μ := ω.rotate with hμ
    have hlμ : μ.IsLegalNonempty := rotate_isLegalNonempty ⟨hω, hW⟩
    have hμd : μ.case = .d := by simp [hμ, hcc, AttachCase.rotate]
    obtain ⟨s, t, hph⟩ := hlμ.exists_phases
    have hS' : (Chart.mk D μ.rotate).IsChartOf S := by
      rw [hμ, MarkedInner.rotate_rotate]; exact hS
    obtain ⟨hC, hspS, hXS⟩ := rotRead hlμ.1 hχ.1 hχ.2.1 hS'
    obtain ⟨hspT, hXT⟩ := dRead hlμ.1 hχ'.1 hT
    have hA2 : 2 ≤ span (SkewGluing.rotate D) := by
      rw [span_rotate]; exact two_le_span_of_two_le_card hχ.1 hχ.2.1
    have hA2' : 2 ≤ span D' := two_le_span_of_two_le_card hχ'.1 hχ'.2.1
    have hN1 := (mixed_bridge_d hlμ hχ'.1 hμd hA2').1
    have hN2 := (mixed_bridge_d hlμ (isConnectedSkew_rotate hχ.1) hμd hA2).1
    have hf : 0 < μ.period.toNat := by have := hlμ.1.period_pos; omega
    have hspan : span D' = span (SkewGluing.rotate D) := by
      have h := hST
      rw [hspS, hspT, hN1, hN2] at h
      exact (Nat.eq_of_mul_eq_mul_right hf (Nat.add_right_cancel h)).symm
    have hH : span S = span (μ.compose D') := by rw [hST, hspT]
    rw [hH] at huH hwin hcmp
    refine (mixed_cross_parents hlμ hμd hph hχ'.1 hA2' (isConnectedSkew_rotate hχ.1) hA2 hspan
      huH hwin).2 fun x hx => ?_
    rw [← hXT _ (by rw [hspT]; omega), hcmp x hx, hXS x (by rw [hH]; omega), hH]
  · -- type (d): `T` is read through `ω*`
    have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
    obtain ⟨s, t, hph⟩ := hl.exists_phases
    obtain ⟨hC, hspT, hXT⟩ := rotRead hω hχ'.1 hχ'.2.1 hT
    obtain ⟨hspS, hXS⟩ := dRead hω hχ.1 hS
    have hA2 : 2 ≤ span D := two_le_span_of_two_le_card hχ.1 hχ.2.1
    have hA2' : 2 ≤ span (SkewGluing.rotate D') := by
      rw [span_rotate]; exact two_le_span_of_two_le_card hχ'.1 hχ'.2.1
    have hN1 := (mixed_bridge_d hl hχ.1 hcd hA2).1
    have hN2 := (mixed_bridge_d hl (isConnectedSkew_rotate hχ'.1) hcd hA2').1
    have hf : 0 < ω.period.toNat := by have := hω.period_pos; omega
    have hspan : span D = span (SkewGluing.rotate D') := by
      have h := hST
      rw [hspS, hspT, hN1, hN2] at h
      exact Nat.eq_of_mul_eq_mul_right hf (Nat.add_right_cancel h)
    rw [hspS] at huH hwin hcmp
    refine (mixed_cross_parents hl hcd hph hχ.1 hA2 (isConnectedSkew_rotate hχ'.1) hA2' hspan
      huH hwin).1 fun x hx => ?_
    have e := hcmp x hx
    rw [hXT _ (by rw [← hST, hspS]; omega), hXS x (by rw [hspS]; omega), ← hST, hspS,
      show span (ω.compose D) - (x + u) = span (ω.compose D) - x - u by omega] at e
    exact e

end SkewRibbonRecognition
