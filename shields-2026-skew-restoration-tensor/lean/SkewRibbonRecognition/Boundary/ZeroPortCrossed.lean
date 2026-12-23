-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/ZeroPortCrossed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/ZeroPortCrossed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/ZeroPortCrossed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.ZeroPort
import SkewRibbonRecognition.Boundary.SelfRotation
import SkewGluing.OrdinaryFold.Antitranspose
import SkewGluing.Lines.WordFacts

/-!
# Crossed ordinary charts in a zero-row comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Zero-row comparisons and two-window
sewing" (`sec:boundary`, `ge:zero-port`, the crossed ordinary case).

Let `S` carry a proper legal ordinary chart through `ω` and `T` one through the rotation `ω*`,
both of span `H = m f + a`.  If `X_T(x + u) = X_S(x)` for `0 ≤ x ≤ H - u` with `H - u ≥ f - 1`,
then the full marked inner is self-rotational, `T` has the carried chart through `ω`, and
`f ∣ u` (`zero_port_crossed`).

* `crossed_reflection`: the residue form.  Two closed phase words whose filled native words are,
  on `[0, f)`, a word `F_S` and the reflection `y ↦ F_T(v - y mod f)` of a word `F_T` of the same
  total, compared exactly on a window of length at least `f - 1`, give
  `F_S(z) = F_T(w)` whenever `z + w ≡ p_S + v - p_T (mod f)`.
* `zero_port_crossed_a`: case (a); the filled row word of the rotated chart is the reflected
  completed native column word, so the reflection is the hypothesis of `ge:ordinary-reflection`.
* `zero_port_crossed_b`: case (b), read through the antitransposed inner, whose words are the
  complements.
* `zero_port_crossed_empty`: the EMPTY mark; the two filled row words have equal totals, so the
  row ports align, and the aligned first periods make the two words of `E` reverses of one
  another.
* `zero_port_crossed`: the assembly: self-rotation, the carried chart of `T`, and `f ∣ u`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

theorem refl_mod {f v y : ℕ} (hv : v < f) (hy : y < f) :
    (v + f - y) % f = if y ≤ v then v - y else v + f - y := by
  split_ifs with h
  · rw [show v + f - y = (v - y) + f by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Reflection of the residues preserves the sum. -/
theorem sum_reflect_mod {f v : ℕ} (hv : v < f) (G : ℕ → ℤ) :
    ∑ y ∈ range f, G ((v + f - y) % f) = ∑ k ∈ range f, G k := by
  have hinv : ∀ y < f, (v + f - (v + f - y) % f) % f = y := by
    intro y hy
    have h2 : (v + f - y) % f < f := Nat.mod_lt _ (by omega)
    rw [refl_mod hv h2, refl_mod hv hy]
    split_ifs <;> omega
  refine Finset.sum_nbij' (fun y => (v + f - y) % f) (fun y => (v + f - y) % f) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact mem_range.2 (Nat.mod_lt _ (by omega))
  · intro y _; exact mem_range.2 (Nat.mod_lt _ (by omega))
  · intro y hy; exact hinv y (mem_range.1 hy)
  · intro y hy; exact hinv y (mem_range.1 hy)
  · intro y _; rfl

/-- **`ge:zero-port`, crossed residue form.** -/
theorem crossed_reflection {f m v pS pT u : ℕ} {US UT FS FT : ℕ → ℤ}
    (hS : PhaseCaps f m v pS US) (hT : PhaseCaps f m v pT UT) (hv : v < f)
    (huH : u ≤ m * f + v) (hwin : f - 1 ≤ m * f + v - u)
    (hcmp : ∀ x ≤ m * f + v - u, UT (x + u) = US x)
    (hFS : ∀ z < f, filledNative US pS 1 z = FS z)
    (hFT : ∀ y < f, filledNative UT pT 1 y = FT ((v + f - y) % f))
    (hsum : ∑ k ∈ range f, FT k = ∑ k ∈ range f, FS k) :
    ∀ z w, z < f → w < f → (z + w) % f = (pS + v - pT) % f → FS z = FT w := by
  have hf : 0 < f := by omega
  have hpT := hT.le
  have hpS := hS.le
  have hsum' : ∑ z ∈ range f, filledNative UT pT 1 z =
      ∑ z ∈ range f, filledNative US pS 1 z := by
    rw [sum_congr rfl (fun y hy => hFT y (mem_range.1 hy)), sum_reflect_mod hv,
      sum_congr rfl (fun z hz => hFS z (mem_range.1 hz)), hsum]
  have hal := row_ports_align hS hT hv huH hwin hcmp hsum'
  intro z w hz hw hzw
  have hb := zero_balance hS hT hv huH hwin hcmp hz
  simp only [show ¬ (z = pS ∧ (z + u) % f ≠ pT) from fun h => h.2 (h.1 ▸ hal),
    ↓reduceIte, neg_zero] at hb
  set y := (z + u) % f with hy
  have hyf : y < f := Nat.mod_lt _ hf
  have key : (v + f - y) % f = w := by
    have : NeZero f := ⟨by omega⟩
    rw [← Nat.mod_eq_of_lt hw]
    apply (ZMod.natCast_eq_natCast_iff' _ _ f).1
    have e1 : ((y : ℕ) : ZMod f) = z + u := by rw [hy, ZMod.natCast_mod]; push_cast; ring
    have e2 := (ZMod.natCast_eq_natCast_iff' (pS + u) pT f).2
      (by rw [hal, Nat.mod_eq_of_lt (by omega)])
    have e3 := (ZMod.natCast_eq_natCast_iff' (z + w) (pS + v - pT) f).2 hzw
    push_cast [show y ≤ v + f by omega, show pT ≤ pS + v by omega] at e2 e3 ⊢
    rw [e1, ZMod.natCast_self]
    linear_combination -e3 - e2
  rw [← hFS z hz, ← key, ← hFT y hyf]
  linarith

/-! ### The charts -/

/-- The height argument of `ge:ordinary-reflection` on the words of an ordinary(a) inner. -/
theorem ordWords_reflection {A B : ℕ → ℤ} {r v s t : ℕ} (hw : OrdWords A B r v s t)
    (hR : ∀ z w, z < r → w < r → (z + w) % r = (s + t) % r → natB B s z = natC A w) :
    s + t = v := by
  have hs2 := hw.s_le; have ht := hw.t_lt; have hvr := hw.v_lt
  have hpsum : ∀ z, partialSum (fun i => natC A i - natB B s i) z = Phi A B s z := fun _ => rfl
  refine ordinary_reflection _ _ (by omega) hvr hs2 ht.le hR (fun z hz => ?_) (fun z hz => ?_) ?_
  · rw [hpsum, ← hw.height_native hz]
    exact hw.words.pos z (by omega)
  · have := hw.words.pos (r + z) (by omega)
    rw [hw.height_second hz] at this
    rw [hpsum]
    exact this
  · rw [hpsum]; exact hw.phi_constraints.2.2.1

theorem ordWords_sum {A B : ℕ → ℤ} {r v s t : ℕ} (hw : OrdWords A B r v s t) :
    ∑ k ∈ range r, natC A k = ∑ k ∈ range r, natB B s k := by
  have hvr := hw.v_lt
  have h0 := hw.phi_constraints.2.2.2.2.1
  unfold Phi fN at h0
  rw [show r - 1 + 1 = r by omega, sum_sub_distrib] at h0
  linarith

/-- On the first period, the closed row word of a nonempty chart's parent is the row word of the
inner. -/
theorem closedX_chart_first {ω : MarkedInner} {D S : Diagram} (hχ : (Chart.mk D ω).IsProperLegal)
    (hW : ω.W.Nonempty) (hS : (Chart.mk D ω).IsChartOf S) {z : ℕ} (hz1 : 1 ≤ z)
    (hz : z < ω.period.toNat) : closedX S z = wordB ω.E z := by
  have hω : ω.IsLegal := hχ.2.2.2
  have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
  have hm2 : 2 ≤ span D := two_le_span_of_two_le_card hχ.1 hχ.2.1
  obtain ⟨v, hv⟩ := hS
  change S = SkewGluing.translate v (ω.compose D) at hv
  have hPc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hχ.1
  have h1 : ω.period.toNat < span (ω.compose D) := period_le_span_compose hl hχ.1 hm2
  have e : closedX S z = closedX (ω.compose D) z := by
    rw [hv]; exact closedX_translate hPc v (by omega)
  rw [e, closedX_interior (by omega) (by omega), ← wordB_E_eq_compose hl hχ.1 hz1 hz]

theorem rotate_W_nonempty {ω : MarkedInner} (hW : ω.W.Nonempty) : ω.rotate.W.Nonempty := by
  change (SkewGluing.rotate ω.upper).Nonempty
  exact (hW.image _).image _

theorem rotate_isLegalNonempty {ω : MarkedInner} (hl : ω.IsLegalNonempty) :
    ω.rotate.IsLegalNonempty := ⟨isLegal_rotate hl.1, rotate_W_nonempty hl.2⟩

/-- The row word of a nonempty chart through the rotation reads the reversed column word of the
inner. -/
theorem closedX_rotChart_first {ω : MarkedInner} {D T : Diagram}
    (hχ : (Chart.mk D ω.rotate).IsProperLegal) (hl : ω.IsLegalNonempty)
    (hT : (Chart.mk D ω.rotate).IsChartOf T) {y : ℕ} (hy1 : 1 ≤ y) (hy : y < ω.period.toNat) :
    closedX T y = wordA ω.E ((ω.period.toNat + ω.width - y : ℕ) : ℤ) := by
  have hJ : IsConnectedSkew ω.E := hl.1.1.1
  rw [closedX_chart_first hχ (rotate_W_nonempty hl.2) hT hy1 hy, MarkedInner.rotate_E,
    wordB_rotate hJ, span_E_nat hl]
  congr 1
  push_cast [show y ≤ ω.period.toNat + ω.width by omega]
  ring

/-- The common setup of the two crossed ordinary cases: equal outer spans, both caps. -/
theorem crossed_setup {ω : MarkedInner} {D D' S T : Diagram}
    (hχ : (Chart.mk D ω).IsProperLegal) (hχ' : (Chart.mk D' ω.rotate).IsProperLegal)
    (hW : ω.W.Nonempty) (hmix : ¬ ω.case.IsMixed) (hS : (Chart.mk D ω).IsChartOf S)
    (hT : (Chart.mk D' ω.rotate).IsChartOf T) (hST : span S = span T) {s t : ℤ}
    (hph : ω.IsPhases s t) :
    span S = span D * ω.period.toNat + ω.width ∧ ∃ pS pT : ℕ,
      ((ω.case = .a → (pS : ℤ) = s ∧ (pT : ℤ) = ω.widthZ - t) ∧
        (ω.case = .b → (pS : ℤ) = t ∧ (pT : ℤ) = ω.widthZ - s)) ∧
      PhaseCaps ω.period.toNat (span D) ω.width pS (closedX S) ∧
      PhaseCaps ω.period.toNat (span D) ω.width pT (closedX T) := by
  have hω : ω.IsLegal := hχ.2.2.2
  have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
  have hmix' : ¬ ω.rotate.case.IsMixed := by
    rcases hc : ω.case with _ | _ | _ | _ <;>
      simp [AttachCase.IsMixed, hc, AttachCase.rotate] at hmix ⊢
  obtain ⟨hNS, pS, _, hrelS, capS, -⟩ := chart_bridge_ordinary hχ hmix hS
  obtain ⟨hNT, pT, _, hrelT, capT, -⟩ := chart_bridge_ordinary hχ' hmix' hT
  have hphR := hl.isPhases_rotate hph
  rw [MarkedInner.width_rotate] at hNT capT
  change PhaseCaps ω.period.toNat (span D') ω.width pT (closedX T) at capT
  change span T = span D' * ω.period.toNat + ω.width at hNT
  have hf : 0 < ω.period.toNat := by have := hω.period_pos; omega
  have hmm : span D = span D' := by
    rw [hNS, hNT] at hST
    exact Nat.eq_of_mul_eq_mul_right hf (Nat.add_right_cancel hST)
  rw [← hmm] at capT
  refine ⟨hNS, pS, pT, ?_, capS, capT⟩
  rcases hrelS with ⟨hW0, -, -⟩ | ⟨s', t', hph', ha', hb'⟩
  · exact absurd hW0 (Finset.nonempty_iff_ne_empty.1 hW)
  rcases hrelT with ⟨hW0, -, -⟩ | ⟨s'', t'', hph'', ha'', hb''⟩
  · exact absurd hW0 (Finset.nonempty_iff_ne_empty.1 (rotate_W_nonempty hW))
  obtain ⟨rfl, rfl⟩ := isPhases_unique hph hph'
  obtain ⟨rfl, rfl⟩ := isPhases_unique hphR hph''
  refine ⟨fun hc => ⟨(ha' hc).1, (ha'' (by simp [hc, AttachCase.rotate])).1⟩,
    fun hc => ⟨(hb' hc).1, (hb'' (by simp [hc, AttachCase.rotate])).1⟩⟩

/-- **`ge:zero-port`, crossed case (a).**  The full marked inner is self-rotational. -/
theorem zero_port_crossed_a {ω : MarkedInner} {D D' S T : Diagram}
    (hχ : (Chart.mk D ω).IsProperLegal) (hχ' : (Chart.mk D' ω.rotate).IsProperLegal)
    (hW : ω.W.Nonempty) (hca : ω.case = .a) (hS : (Chart.mk D ω).IsChartOf S)
    (hT : (Chart.mk D' ω.rotate).IsChartOf T) (hST : span S = span T) {u : ℕ}
    (huH : u ≤ span S) (hwin : ω.period.toNat - 1 ≤ span S - u)
    (hcmp : ∀ x ≤ span S - u, closedX T (x + u) = closedX S x) :
    ω.rotate.EquivTranslate ω := by
  have hl : ω.IsLegalNonempty := ⟨hχ.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hmix : ¬ ω.case.IsMixed := by simp [AttachCase.IsMixed, hca]
  obtain ⟨hNS, pS, pT, ⟨hrel, -⟩, capS, capT⟩ :=
    crossed_setup hχ hχ' hW hmix hS hT hST hph
  obtain ⟨hpS, hpT⟩ := hrel hca
  set f := ω.period.toNat with hf
  set v := ω.width with hv
  have hs1 := hw.s_pos; have hs2 := hw.s_le; have ht := hw.t_lt; have hvr := hw.v_lt
  have hv1 := hw.v_pos
  have hs0 := hph.1; have ht0 := hph.2.2.1
  have hpS' : pS = s.toNat := by omega
  have hpT' : pT = v - t.toNat := by
    have : ω.widthZ = (v : ℤ) := rfl
    omega
  set A : ℕ → ℤ := fun k : ℕ => wordA ω.E k with hA
  set B : ℕ → ℤ := fun k : ℕ => wordB ω.E k with hB
  have hFS : ∀ z < f, filledNative (closedX S) pS 1 z = natB B s.toNat z := by
    intro z hz
    unfold filledNative natB
    by_cases hzp : z = pS
    · simp only [hzp, ↓reduceIte, hpS', show s.toNat ≠ 0 by omega]
    · rw [ite_eq_right hzp]
      rcases Nat.eq_zero_or_pos z with rfl | hz0
      · simp [closedX_zero]
      · rw [closedX_chart_first hχ hW hS hz0 hz]
        simp [show z ≠ 0 by omega, show z ≠ s.toNat by omega, hB]
  have hFT : ∀ y < f, filledNative (closedX T) pT 1 y = natC A ((v + f - y) % f) := by
    intro y hy
    rw [refl_mod hvr hy]
    unfold filledNative natC
    by_cases hyp : y = pT
    · rw [ite_eq_left hyp, ite_eq_left (show y ≤ v by omega), show v - y = t.toNat by omega]
      rcases Nat.eq_zero_or_pos t.toNat with h0 | hpos
      · simp [h0]
      · rw [ite_eq_right (by omega)]; exact (hw.capA hpos).symm
    · rw [ite_eq_right hyp]
      rcases Nat.eq_zero_or_pos y with rfl | hy0
      · simp only [closedX_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
          show v ≠ 0 by omega]
        exact hw.A_v.symm
      rw [closedX_rotChart_first hχ' hl hT hy0 hy]
      change A (f + v - y) = _
      rcases lt_trichotomy y v with hyv | hyv | hyv
      · rw [ite_eq_left hyv.le, ite_eq_right (by omega), show f + v - y = f + (v - y) by omega,
          hw.copyA (v - y) (by omega) (by omega), ite_eq_right (by omega), sub_zero]
      · have ht1 : 1 ≤ t.toNat := by
          by_contra h
          exact hyp (by rw [hpT']; omega)
        rw [ite_eq_left hyv.le, show v - y = 0 by omega, show f + v - y = f by omega, hw.A_r,
          ite_eq_left ht1]; simp
      · rw [ite_eq_right (show ¬ y ≤ v by omega), ite_eq_right (show v + f - y ≠ 0 by omega),
          show f + v - y = v + f - y by omega]
  have hsum : ∑ k ∈ range f, natC A k = ∑ k ∈ range f, natB B s.toNat k := ordWords_sum hw
  rw [hNS] at huH hwin hcmp
  have hrefl := crossed_reflection capS capT hvr huH hwin hcmp hFS hFT hsum
  have hc0 : pS + v - pT = s.toNat + t.toNat := by omega
  rw [hc0] at hrefl
  have hR : ∀ z w, z < f → w < f → (z + w) % f = (s.toNat + t.toNat) % f →
      natB B s.toNat z = natC A w := hrefl
  exact rotate_equivTranslate_of_reflection hl hca hph hR (ordWords_reflection hw hR)

theorem anti_isLegalNonempty {ω : MarkedInner} (hl : ω.IsLegalNonempty) :
    ω.anti.IsLegalNonempty :=
  ⟨isLegal_anti hl.1 hl.2, antitranspose_nonempty_iff.2 hl.2⟩

/-- **`ge:zero-port`, crossed case (b)**, read through the antitransposed inner. -/
theorem zero_port_crossed_b {ω : MarkedInner} {D D' S T : Diagram}
    (hχ : (Chart.mk D ω).IsProperLegal) (hχ' : (Chart.mk D' ω.rotate).IsProperLegal)
    (hW : ω.W.Nonempty) (hcb : ω.case = .b) (hS : (Chart.mk D ω).IsChartOf S)
    (hT : (Chart.mk D' ω.rotate).IsChartOf T) (hST : span S = span T) {u : ℕ}
    (huH : u ≤ span S) (hwin : ω.period.toNat - 1 ≤ span S - u)
    (hcmp : ∀ x ≤ span S - u, closedX T (x + u) = closedX S x) :
    ω.rotate.EquivTranslate ω := by
  have hl : ω.IsLegalNonempty := ⟨hχ.2.2.2, hW⟩
  have hla := anti_isLegalNonempty hl
  have hJ : IsConnectedSkew ω.E := hl.1.1.1
  have hcaA : ω.anti.case = .a := by simp [hcb, AttachCase.anti]
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hphA := hl.isPhases_anti hph
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hla hcaA hphA
  have hmix : ¬ ω.case.IsMixed := by simp [AttachCase.IsMixed, hcb]
  obtain ⟨hNS, pS, pT, ⟨-, hrel⟩, capS, capT⟩ :=
    crossed_setup hχ hχ' hW hmix hS hT hST hph
  obtain ⟨hpS, hpT⟩ := hrel hcb
  rw [period_anti, width_anti] at hw
  set f := ω.period.toNat with hf
  set v := ω.width with hv
  have hs1 := hw.s_pos; have hs2 := hw.s_le; have ht := hw.t_lt; have hvr := hw.v_lt
  have hv1 := hw.v_pos
  have hs0 := hph.1; have ht0 := hph.2.2.1
  have hpS' : pS = t.toNat := by omega
  have hpT' : pT = v - s.toNat := by
    have : ω.widthZ = (v : ℤ) := rfl
    omega
  have hN : span ω.E = f + v := span_E_nat hl
  set A : ℕ → ℤ := fun k : ℕ => wordA ω.anti.E k with hA
  set B : ℕ → ℤ := fun k : ℕ => wordB ω.anti.E k with hB
  have eB : ∀ k : ℕ, 1 ≤ k → k < f + v → wordB ω.E k = 1 - A k := by
    intro k hk1 hk2
    change wordB ω.E k = 1 - wordA (antitranspose ω.E) k
    rw [ordFold_wordA_antitranspose hJ (by exact_mod_cast hk1) (by rw [hN]; exact_mod_cast hk2)]
    ring
  have eA : ∀ k : ℕ, 1 ≤ k → k < f + v → wordA ω.E k = 1 - B k := by
    intro k hk1 hk2
    change wordA ω.E k = 1 - wordB (antitranspose ω.E) k
    rw [ordFold_wordB_antitranspose hJ (by exact_mod_cast hk1) (by rw [hN]; exact_mod_cast hk2)]
    ring
  set FS : ℕ → ℤ := fun z => 1 - natC A z + if z = t.toNat then 1 else 0 with hFSd
  set FT : ℕ → ℤ := fun w => 1 - natB B s.toNat w + if w = s.toNat then 1 else 0 with hFTd
  have hFS : ∀ z < f, filledNative (closedX S) pS 1 z = FS z := by
    intro z hz
    simp only [hFSd]
    unfold filledNative natC
    by_cases hzp : z = pS
    · rw [ite_eq_left hzp, ite_eq_left (show z = t.toNat by omega)]
      rcases Nat.eq_zero_or_pos z with h0 | hpos
      · rw [ite_eq_left h0]; ring
      · rw [ite_eq_right (show z ≠ 0 by omega), show z = t.toNat by omega,
          hw.capA (by omega)]; ring
    · rw [ite_eq_right hzp, ite_eq_right (show z ≠ t.toNat by omega), add_zero]
      rcases Nat.eq_zero_or_pos z with h0 | hpos
      · rw [h0, closedX_zero]; simp
      · rw [closedX_chart_first hχ hW hS hpos hz, eB z hpos (by omega),
          ite_eq_right (show z ≠ 0 by omega)]
  have hFT : ∀ y < f, filledNative (closedX T) pT 1 y = FT ((v + f - y) % f) := by
    intro y hy
    simp only [hFTd]
    rw [refl_mod hvr hy]
    unfold filledNative natB
    by_cases hyp : y = pT
    · rw [ite_eq_left hyp, ite_eq_left (show y ≤ v by omega),
        show v - y = s.toNat by omega, ite_eq_right (show s.toNat ≠ 0 by omega),
        ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hyp]
      rcases Nat.eq_zero_or_pos y with h0 | hy0
      · have hsv : s.toNat < v := by
          by_contra h
          exact hyp (by rw [hpT']; omega)
        rw [h0, closedX_zero, ite_eq_left (Nat.zero_le v), Nat.sub_zero,
          ite_eq_right (show v ≠ 0 by omega), ite_eq_right (show v ≠ s.toNat by omega),
          ite_eq_right (show v ≠ s.toNat by omega), hw.B_v, ite_eq_left hsv]
        ring
      rw [closedX_rotChart_first hχ' hl hT hy0 hy, eA _ (by omega) (by omega)]
      rcases lt_trichotomy y v with hyv | hyv | hyv
      · have hbs : v - y ≠ s.toNat := fun h => hyp (by rw [hpT']; omega)
        rw [ite_eq_left hyv.le, ite_eq_right (show v - y ≠ 0 by omega), ite_eq_right hbs,
          ite_eq_right hbs, show f + v - y = f + (v - y) by omega]
        change 1 - B (f + (v - y)) = _
        rw [hw.copyB (v - y) (by omega) (by omega), ite_eq_right hbs]
        ring
      · rw [ite_eq_left hyv.le, show v - y = 0 by omega, ite_eq_left rfl,
          ite_eq_right (show (0 : ℕ) ≠ s.toNat by omega), show f + v - y = f by omega]
        rw [hw.B_r]; ring
      · rw [ite_eq_right (show ¬ y ≤ v by omega), ite_eq_right (show v + f - y ≠ 0 by omega),
          ite_eq_right (show v + f - y ≠ s.toNat by omega),
          ite_eq_right (show v + f - y ≠ s.toNat by omega), show f + v - y = v + f - y by omega]
        ring
  have hsum : ∑ k ∈ range f, FT k = ∑ k ∈ range f, FS k := by
    simp only [hFSd, hFTd, sum_add_distrib, sum_sub_distrib, ordWords_sum hw, sum_ite_eq',
      mem_range]
    rw [ite_eq_left (show s.toNat < f by omega), ite_eq_left (show t.toNat < f by omega)]
  rw [hNS] at huH hwin hcmp
  have hrefl := crossed_reflection capS capT hvr huH hwin hcmp hFS hFT hsum
  have hc0 : pS + v - pT = s.toNat + t.toNat := by omega
  rw [hc0] at hrefl
  have hR : ∀ z w, z < f → w < f → (z + w) % f = (s.toNat + t.toNat) % f →
      natB B s.toNat z = natC A w := by
    intro z w hz hw' hzw
    have e := hrefl w z hw' hz (by rw [Nat.add_comm]; exact hzw)
    have hiff : w = t.toNat ↔ z = s.toNat := by
      constructor
      · intro h; subst h
        have h2 := Nat.ModEq.add_right_cancel' _ (hzw : z + _ ≡ s.toNat + _ [MOD f])
        unfold Nat.ModEq at h2
        rwa [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt (by omega)] at h2
      · intro h; subst h
        have h2 := Nat.ModEq.add_left_cancel' _ (hzw : _ + w ≡ _ + t.toNat [MOD f])
        unfold Nat.ModEq at h2
        rwa [Nat.mod_eq_of_lt hw', Nat.mod_eq_of_lt (by omega)] at h2
    simp only [hFSd, hFTd] at e
    by_cases h1 : w = t.toNat
    · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1)] at e; linarith
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.2 h))] at e; linarith
  have hRA : ∀ z w, z < ω.anti.period.toNat → w < ω.anti.period.toNat →
      (z + w) % ω.anti.period.toNat = (s.toNat + t.toNat) % ω.anti.period.toNat →
      natB (fun k : ℕ => wordB ω.anti.E k) s.toNat z =
        natC (fun k : ℕ => wordA ω.anti.E k) w := by
    rw [period_anti]; exact hR
  have hc := ordWords_reflection hw hR
  refine rotate_equivTranslate_of_anti hl hmix ?_
  exact rotate_equivTranslate_of_reflection hla hcaA hphA hRA (by rw [width_anti]; exact hc)

/-! ### The EMPTY mark -/

theorem rotate_W_empty {ω : MarkedInner} (hW : ω.W = ∅) : ω.rotate.W = ∅ := by
  change SkewGluing.rotate (SkewGluing.translate ω.v ω.W) = ∅
  simp [hW, SkewGluing.rotate, SkewGluing.translate]

/-- On the first period, the closed row word of an EMPTY chart's parent is the row word of the
inner. -/
theorem closedX_chart_first_empty {ω : MarkedInner} {D S : Diagram}
    (hχ : (Chart.mk D ω).IsProperLegal) (hW : ω.W = ∅) (hS : (Chart.mk D ω).IsChartOf S)
    {z : ℕ} (hz1 : 1 ≤ z) (hz : z < ω.period.toNat) : closedX S z = wordB ω.E z := by
  have hω : ω.IsLegal := hχ.2.2.2
  have hm2 : 2 ≤ span D := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hG := period_toNat hω
  obtain ⟨v, hv⟩ := hS
  change S = SkewGluing.translate v (ω.compose D) at hv
  have hPc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hχ.1
  have hN : (span (ω.compose D) : ℤ) = span D * ω.period.toNat := by
    have e := span_compose_empty_nat ⟨hω, hW⟩ hχ.1
    rw [add_zero] at e
    exact_mod_cast e
  have hbig : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hm2
  have hlt : z < span (ω.compose D) := by
    have : (z : ℤ) < span (ω.compose D) := by rw [hN]; nlinarith
    exact_mod_cast this
  rw [hv, closedX_translate hPc v hlt.le, closedX_interior (by omega) hlt,
    hω.wordB_compose_first hχ.1 (by exact_mod_cast hz1) (by omega)]

/-- **`ge:zero-port`, the crossed EMPTY case.**  The row ports align: `f ∣ u`. -/
theorem zero_port_crossed_empty {ω : MarkedInner} {D D' S T : Diagram}
    (hχ : (Chart.mk D ω).IsProperLegal) (hχ' : (Chart.mk D' ω.rotate).IsProperLegal)
    (hW : ω.W = ∅) (hS : (Chart.mk D ω).IsChartOf S)
    (hT : (Chart.mk D' ω.rotate).IsChartOf T) (hST : span S = span T) {u : ℕ}
    (huH : u ≤ span S) (hwin : ω.period.toNat - 1 ≤ span S - u)
    (hcmp : ∀ x ≤ span S - u, closedX T (x + u) = closedX S x) :
    ω.rotate.EquivTranslate ω ∧ ω.period.toNat ∣ u := by
  have hω : ω.IsLegal := hχ.2.2.2
  have he : ω.IsLegalEmpty := ⟨hω, hW⟩
  have heR : ω.rotate.IsLegalEmpty := ⟨isLegal_rotate hω, rotate_W_empty hW⟩
  have hca := he.case_a
  have hmix : ¬ ω.case.IsMixed := by simp [AttachCase.IsMixed, hca]
  have hmix' : ¬ ω.rotate.case.IsMixed := by
    simp [AttachCase.IsMixed, hca, AttachCase.rotate]
  have hJ : IsConnectedSkew ω.E := hω.1.1
  obtain ⟨hNS, pS, _, hrelS, capS, -⟩ := chart_bridge_ordinary hχ hmix hS
  obtain ⟨hNT, pT, _, hrelT, capT, -⟩ := chart_bridge_ordinary hχ' hmix' hT
  have hw0 : ω.width = 0 := width_zero_of_empty hW
  have hpS : pS = 0 := by
    rcases hrelS with ⟨-, h, -⟩ | ⟨s, t, hph, -⟩
    · exact h
    · exact absurd hw0 (width_pos_of_phases hph).ne'
  have hpT : pT = 0 := by
    rcases hrelT with ⟨-, h, -⟩ | ⟨s, t, hph, -⟩
    · exact h
    · exact absurd (width_zero_of_empty heR.2) (width_pos_of_phases hph).ne'
  subst hpS hpT
  rw [MarkedInner.width_rotate] at hNT capT
  change PhaseCaps ω.period.toNat (span D') ω.width 0 (closedX T) at capT
  change span T = span D' * ω.period.toNat + ω.width at hNT
  set f := ω.period.toNat with hfdef
  have hf : 0 < f := by have := hω.period_pos; omega
  have hmm : span D = span D' := by
    rw [hNS, hNT] at hST
    exact Nat.eq_of_mul_eq_mul_right hf (Nat.add_right_cancel hST)
  rw [← hmm] at capT
  have hspE : span ω.E = f := by
    have := he.span_eq; have := period_toNat hω; omega
  -- first-period values
  have hXS : ∀ z, 1 ≤ z → z < f → closedX S z = wordB ω.E z :=
    fun z h1 h2 => closedX_chart_first_empty hχ hW hS h1 h2
  have hXT : ∀ y, 1 ≤ y → y < f → closedX T y = wordA ω.E ((f - y : ℕ) : ℤ) := by
    intro y h1 h2
    rw [closedX_chart_first_empty hχ' heR.2 hT h1 h2, MarkedInner.rotate_E, wordB_rotate hJ, hspE]
    congr 1; push_cast [h2.le]; ring
  have hsumE : ∑ k ∈ Finset.Ico 1 f, wordA ω.E (k : ℤ) =
      ∑ k ∈ Finset.Ico 1 f, wordB ω.E (k : ℤ) := by
    have h := Lines.sum_wordA_eq_sum_wordB hJ
    have himg : Finset.Icc (1 : ℤ) ((span ω.E : ℤ) - 1) =
        (Finset.Ico 1 f).image (fun k : ℕ => (k : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico, hspE]
      constructor
      · intro hx; exact ⟨x.toNat, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [himg, Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
      Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)] at h
    exact h
  have hsum : ∑ z ∈ range f, filledNative (closedX T) 0 1 z =
      ∑ z ∈ range f, filledNative (closedX S) 0 1 z := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hf,
      Finset.sum_eq_sum_Ico_succ_bot hf]
    unfold filledNative
    simp only [↓reduceIte, zero_add]
    have eT : ∑ y ∈ Finset.Ico 1 f, (if y = 0 then (1 : ℤ) else closedX T y) =
        ∑ y ∈ Finset.Ico 1 f, wordA ω.E ((f - y : ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have := Finset.mem_Ico.1 hy
      rw [ite_eq_right (show y ≠ 0 by omega), hXT y this.1 this.2]
    have eS : ∑ z ∈ Finset.Ico 1 f, (if z = 0 then (1 : ℤ) else closedX S z) =
        ∑ z ∈ Finset.Ico 1 f, wordB ω.E (z : ℤ) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have := Finset.mem_Ico.1 hz
      rw [ite_eq_right (show z ≠ 0 by omega), hXS z this.1 this.2]
    have hrefl := Finset.sum_Ico_reflect (fun j : ℕ => wordA ω.E (j : ℤ)) 1 (m := f) (n := f)
      (by omega)
    rw [show f + 1 - f = 1 by omega, show f + 1 - 1 = f by omega] at hrefl
    rw [eT, eS, ← hsumE, ← hrefl]
  rw [hNS] at huH hwin hcmp
  have ha : ω.width < f := by omega
  have h1 := row_ports_align capS capT ha huH hwin hcmp hsum
  rw [zero_add] at h1
  refine ⟨?_, Nat.dvd_of_mod_eq_zero h1⟩
  -- the first periods agree, so the two words of `E` are reverses of one another
  have hrefl : ∀ z, 1 ≤ z → z < f → wordA ω.E ((f - z : ℕ) : ℤ) = wordB ω.E z := by
    intro z hz1 hz
    have hb := zero_balance capS capT ha huH hwin hcmp hz
    have hzu : (z + u) % f = z := by
      rw [Nat.add_mod, h1, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hz]
    rw [hzu] at hb
    unfold filledNative at hb
    simp only [show z ≠ 0 by omega, false_and, ↓reduceIte, neg_zero] at hb
    rw [← hXT z hz1 hz, ← hXS z hz1 hz]
    linarith
  have hrc := isConnectedSkew_rotate hJ
  obtain ⟨t', ht'⟩ := eq_translate_of_bits hJ hrc span_rotate.symm
    (fun k hk1 hk => by
      change wordA ω.E k = wordA (SkewGluing.rotate ω.E) k
      rw [hspE] at hk
      rw [wordA_rotate hJ, hspE]
      have := hrefl (f - k) (by omega) (by omega)
      rw [show f - (f - k) = k by omega] at this
      rw [this]; congr 1; push_cast [hk.le]; ring)
    (fun k hk1 hk => by
      change wordB ω.E k = wordB (SkewGluing.rotate ω.E) k
      rw [hspE] at hk
      rw [wordB_rotate hJ, hspE, ← hrefl k hk1 hk]
      congr 1; push_cast [hk.le]; ring)
  exact rotate_equivTranslate_of_diagram hω (Or.inl hca) ht'

/-- **`ge:zero-port`, the crossed ordinary and EMPTY cases.**  If `S` carries a proper legal
ordinary or EMPTY chart through `ω` and `T` one through `ω*`, both of span `H`, and
`X_T(x + u) = X_S(x)` for `0 ≤ x ≤ H - u` with `H - u ≥ f - 1`, then the full marked inner is
self-rotational, `T` carries the proper legal chart through `ω` itself, and `f ∣ u`. -/
theorem zero_port_crossed {ω : MarkedInner} {D D' S T : Diagram}
    (hχ : (Chart.mk D ω).IsProperLegal) (hχ' : (Chart.mk D' ω.rotate).IsProperLegal)
    (hmix : ¬ ω.case.IsMixed) (hS : (Chart.mk D ω).IsChartOf S)
    (hT : (Chart.mk D' ω.rotate).IsChartOf T) (hST : span S = span T) {u : ℕ}
    (huH : u ≤ span S) (hwin : ω.period.toNat - 1 ≤ span S - u)
    (hcmp : ∀ x ≤ span S - u, closedX T (x + u) = closedX S x) :
    ω.rotate.EquivTranslate ω ∧ (Chart.mk D' ω).IsProperLegal ∧ (Chart.mk D' ω).IsChartOf T ∧
      ω.period.toNat ∣ u := by
  have hrot : ω.rotate.EquivTranslate ω := by
    by_cases hW : ω.W = ∅
    · exact (zero_port_crossed_empty hχ hχ' hW hS hT hST huH hwin hcmp).1
    have hW' : ω.W.Nonempty := Finset.nonempty_iff_ne_empty.2 hW
    rcases (show ω.case = .a ∨ ω.case = .b by
        rcases hc : ω.case with _ | _ | _ | _ <;> simp [AttachCase.IsMixed, hc] at hmix ⊢) with
      hc | hc
    · exact zero_port_crossed_a hχ hχ' hW' hc hS hT hST huH hwin hcmp
    · exact zero_port_crossed_b hχ hχ' hW' hc hS hT hST huH hwin hcmp
  obtain ⟨w, hw⟩ := hrot
  have hrw : ω.rotate = ω.translate (-w) := by
    rw [← MarkedInner.translate_eq_translateBy] at hw
    have h := congrArg (MarkedInner.translate (-w)) hw
    rw [MarkedInner.translate_translate, neg_add_cancel, MarkedInner.translate_zero] at h
    exact h.symm
  have hP : (Chart.mk D' ω).IsProperLegal := by
    refine ⟨hχ'.1, hχ'.2.1, ?_, hχ.2.2.2⟩
    have := hχ'.2.2.1
    change 2 ≤ (SkewGluing.rotate ω.E).card at this
    rwa [Chart.card_rotate] at this
  have hC : (Chart.mk D' ω).IsChartOf T := by
    obtain ⟨v, hv⟩ := hT
    refine ⟨v + -w, ?_⟩
    change T = SkewGluing.translate v (ω.rotate.compose D') at hv
    change T = SkewGluing.translate (v + -w) (ω.compose D')
    rw [hv, hrw, MarkedInner.compose_translate, SkewGluing.translate_translate]
  exact ⟨⟨w, hw⟩, hP, hC, zero_port_carried hχ hP hmix hS hC hST huH hwin hcmp⟩

end SkewRibbonRecognition
