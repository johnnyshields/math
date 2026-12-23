-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/ChartBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/ChartBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/ChartBridge.lean (dependency closure of the cell admission)
import SkewGluing.Coding
import SkewGluing.CommonFactorGraph
import SkewRibbonRecognition.Boundary.Defs
import SkewRibbonRecognition.Boundary.SignedCap

/-!
# From a legal chart to closed phase words

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Actual children and recovery from the two
boundary words" (`sec:children`, the closed words `X_P`, `Y_P`) together with `eq:holes` and
`eq:cap-table` read on the closed interval `[0, N]`.

For a legal chart of period `g`, width `a < g` and outer span `m ≥ 2`, so `N = m g + a`, the closed
row word `X_P` and the complemented closed column word `1 - Y_P` are binary on `[0, N]` and
`g`-periodic at every residue other than their variable phase, across both closed ends.  The
periodicity on `[1, N - 1]` is the boundary coding lemma; across `x = 0` it is the native value at
residue zero (`B = 0`, `A = 1`), and across `x + g = N` the native value at residue `a`
(`B = 1`, `A = 0`), read off the class formulas of the composite.  The caps
`U(p) = 0`, `U(m g + p) = 1` are `eq:cap-table`, with the closed convention supplying the cap that
falls on `0` or `N`.

* `ordinary_bridge_a`, `ordinary_bridge_b`: the two ordinary cases.  In case (a) the row phase is
  `s` and the column phase `t`; in case (b) they are exchanged.
* `empty_bridge`: the EMPTY mark, both phases zero.
* `mixed_bridge_d`: case (d), where the closed row word is `g`-periodic everywhere, with
  `X(0) = 0` and `X(N) = 1`.
* `chart_bridge_ordinary`: a proper legal ordinary or EMPTY chart gives the `PhaseWord` data of
  `ge:signed-cap` for both words; a rotated chart is again a proper legal chart
  (`Chart.IsProperLegal.rotate`), so this covers the rotated cases.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing MarkedInner

/-! ### Closing a periodic interior word -/

/-- A word on `[0, N]`, `N = m g + a`, agreeing in the interior with a word that is `g`-periodic on
`[1, N - 1]` away from the residue `p`, is `g`-periodic away from `p` on all of `[0, N]` once its
two closed values match the native values at residue `0` and at residue `a`. -/
theorem closed_periodic {N g a m p : ℕ} (hN : N = m * g + a) (hm : 2 ≤ m) (ha : a < g)
    {U : ℕ → ℤ} {W : ℤ → ℤ} {S : Finset ℤ} (hU : ∀ k, 0 < k → k < N → U k = W k)
    (hS : ∀ z ∈ S, z = (p : ℤ)) (hper : PeriodWords.PeriodExcept (N - 1) g S W)
    (h0 : p ≠ 0 → W g = U 0) (htop : a ≠ p → W ((N - g : ℕ) : ℤ) = U N) :
    ∀ x, x + g ≤ N → x % g ≠ p → U (x + g) = U x := by
  intro x hx hxp
  have hg : 0 < g := by omega
  have h2g : 2 * g ≤ m * g := Nat.mul_le_mul_right g hm
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · have hp0 : p ≠ 0 := fun e => hxp (by simp [e])
    rw [zero_add, hU g hg (by omega), h0 hp0]
  · by_cases hxN : x + g = N
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      have hxe : x = (m' + 1) * g + a := by
        have : (m' + 2) * g = (m' + 1) * g + g := by ring
        omega
      have hxa : x % g = a := by
        rw [hxe, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
      have hap : a ≠ p := hxa ▸ hxp
      rw [hxN, ← htop hap, hU x hx0 (by omega)]
      congr 1
      omega
    · have hlt : x + g < N := lt_of_le_of_ne hx hxN
      rw [hU (x + g) (by omega) hlt, hU x hx0 (by omega)]
      have hmem : (x : ℤ) ∈ Finset.Icc (1 : ℤ) (((N - 1 : ℕ) : ℤ) - (g : ℤ)) := by
        rw [Finset.mem_Icc]
        constructor <;> omega
      have hnot : (x : ℤ) % (g : ℤ) ∉ S := by
        intro hin
        have := hS _ hin
        apply hxp
        exact_mod_cast this
      have := hper (x : ℤ) hmem hnot
      push_cast
      exact this.symm

/-! ### The closed words are binary -/

theorem closedX_binary {P : Diagram} (hP : IsConnectedSkew P) :
    ∀ k ≤ span P, closedX P k = 0 ∨ closedX P k = 1 := by
  intro k hk
  have hb := (isBitData_of_isConnectedSkew hP).2.1
  unfold closedX
  split_ifs with h0 hN
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hb k (by omega) (by omega)).2

theorem closedY_binary {P : Diagram} (hP : IsConnectedSkew P) :
    ∀ k ≤ span P, closedY P k = 0 ∨ closedY P k = 1 := by
  intro k hk
  have hb := (isBitData_of_isConnectedSkew hP).2.1
  unfold closedY
  split_ifs with h0 hN
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact (hb k (by omega) (by omega)).1

theorem compl_binary {U : ℕ → ℤ} {N : ℕ} (h : ∀ k ≤ N, U k = 0 ∨ U k = 1) :
    ∀ k ≤ N, 1 - U k = 0 ∨ 1 - U k = 1 := by
  intro k hk
  rcases h k hk with h | h <;> rw [h] <;> simp

theorem closedX_interior {P : Diagram} {k : ℕ} (h0 : 0 < k) (hN : k < span P) :
    closedX P k = wordB P k := by
  unfold closedX; simp only [show k ≠ 0 by omega, show k ≠ span P by omega, ↓reduceIte]

theorem closedY_interior {P : Diagram} {k : ℕ} (h0 : 0 < k) (hN : k < span P) :
    closedY P k = wordA P k := by
  unfold closedY; simp only [show k ≠ 0 by omega, show k ≠ span P by omega, ↓reduceIte]

theorem periodExcept_compl {L p : ℕ} {S : Finset ℤ} {W : ℤ → ℤ}
    (h : PeriodWords.PeriodExcept L p S W) : PeriodWords.PeriodExcept L p S (fun k => 1 - W k) := by
  intro x hx hS
  simp only [h x hx hS]

/-! ### The dimensions of a nonempty legal composition -/

section Dims

variable {ω : MarkedInner} {D : Diagram}

theorem period_toNat (h : ω.IsLegal) : ((ω.period.toNat : ℕ) : ℤ) = ω.period :=
  Int.toNat_of_nonneg h.period_pos.le

theorem span_compose_nat (h : ω.IsLegalNonempty) (hD : IsConnectedSkew D) :
    span (ω.compose D) = span D * ω.period.toNat + ω.width := by
  have e := h.span_compose_eq hD
  have e2 := span_eq_of_isConnectedSkew hD
  have e3 := period_toNat h.1
  have : (span (ω.compose D) : ℤ) = (span D : ℤ) * (ω.period.toNat : ℤ) + (ω.width : ℤ) := by
    rw [e, e3, e2]; rfl
  exact_mod_cast this

end Dims

/-! ### Native values at residue zero and residue `a` -/

section Native

variable {ω : MarkedInner} {D : Diagram}

theorem ordinary_native (h : ω.IsLegalNonempty) (hD : IsConnectedSkew D)
    (hmix : ¬ ω.case.IsMixed) {s t : ℤ} (hph : ω.IsPhases s t) (hm : 2 ≤ span D) :
    (ω.ordT = 1 → t ≠ 0 → wordB (ω.compose D) ω.period = 0) ∧
    (ω.ordT = 0 → t ≠ 0 → wordA (ω.compose D) ω.period = 1) ∧
    (ω.ordT = 0 → wordB (ω.compose D) ω.period = 0) ∧
    (ω.ordT = 1 → wordA (ω.compose D) ω.period = 1) ∧
    (s ≠ ω.widthZ →
      wordB (ω.compose D) (((span D : ℤ) - 1) * ω.period + ω.widthZ) = 1 ∧
      wordA (ω.compose D) (((span D : ℤ) - 1) * ω.period + ω.widthZ) = 0) ∧
    (ω.ordT = 1 → wordB (ω.compose D) (((span D : ℤ) - 1) * ω.period + ω.widthZ) = 1) ∧
    (ω.ordT = 0 → wordA (ω.compose D) (((span D : ℤ) - 1) * ω.period + ω.widthZ) = 0) := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hmM : minContent D ≤ maxContent D := minContent_le (maxContent_mem hD.2.1)
  have hsp := span_eq_of_isConnectedSkew hD
  have hc := ord_classRows h hD hmix
  have hmin := h.minContent_compose' hD
  have hz := ordT_eq_zero_iff hmix
  have hT := ordT_cases hmix
  have v0 : ValidClass (minContent D) (maxContent D) ω.widthZ (minContent D + 1) 0 :=
    Or.inl ⟨by omega, by omega⟩
  have vw : ValidClass (minContent D) (maxContent D) ω.widthZ (maxContent D) ω.widthZ :=
    Or.inl ⟨hmM, le_refl _⟩
  have pB0 : wordB (ω.compose D) ω.period = classBitHi ω.period (ω.ordHi D) (minContent D + 1) 0 :=
    hc.wordB_class' hmin (by ring) (le_refl _) (by omega) v0 (fun _ => le_refl _)
  have pA0 : wordA (ω.compose D) ω.period = classBitLo ω.period (ω.ordLo D) (minContent D + 1) 0 :=
    hc.wordA_class' hmin (by ring) (le_refl _) (by omega) v0 (fun _ => le_refl _)
  have epos : ((span D : ℤ) - 1) * ω.period + ω.widthZ =
      (maxContent D - minContent D) * ω.period + ω.widthZ := by rw [hsp]; ring
  have pBw : wordB (ω.compose D) (((span D : ℤ) - 1) * ω.period + ω.widthZ) =
      classBitHi ω.period (ω.ordHi D) (maxContent D) ω.widthZ :=
    hc.wordB_class' hmin epos (by omega) hq vw (fun h0 => by omega)
  have pAw : wordA (ω.compose D) (((span D : ℤ) - 1) * ω.period + ω.widthZ) =
      classBitLo ω.period (ω.ordLo D) (maxContent D) ω.widthZ :=
    hc.wordA_class' hmin epos (by omega) hq vw (fun h0 => by omega)
  have B0 : ∀ (hex : (ω.ordT = 0 → (0 : ℤ) ≠ s) ∧ (ω.ordT = 1 → (0 : ℤ) ≠ t)),
      wordB (ω.compose D) ω.period = 0 := fun hex => by
    rw [pB0, ord_classBitHi h hD hmix hph (le_refl _) (by omega) v0 (fun _ => le_refl _) hex]
    simp
  have A0 : ∀ (hex : (ω.ordT = 0 → (0 : ℤ) ≠ t) ∧ (ω.ordT = 1 → (0 : ℤ) ≠ s)),
      wordA (ω.compose D) ω.period = 1 := fun hex => by
    rw [pA0, ord_classBitLo h hD hmix hph (le_refl _) (by omega) v0 (fun _ => le_refl _) hex]
    simp
  have F := ord_data h hmix hph (a := ω.widthZ) hw (le_refl _)
  obtain ⟨-, -, -, -, F5, F6, -, F8⟩ := F
  have Bw : ∀ (hex : (ω.ordT = 0 → ω.widthZ ≠ s) ∧ (ω.ordT = 1 → ω.widthZ ≠ t)),
      wordB (ω.compose D) (((span D : ℤ) - 1) * ω.period + ω.widthZ) = 1 := fun hex => by
    rw [pBw, ord_classBitHi h hD hmix hph (by omega) hq vw (fun h0 => by omega) hex]
    simp only [show ω.widthZ ≠ 0 by omega, ↓reduceIte]
    rcases hT with h0 | h1
    · have a1 := (F5 h0).2.2.1 (by have := hex.1 h0; omega)
      have a2 := ((F8 rfl).1 h0).2.2
      omega
    · exact ((F8 rfl).2 h1).2.1
  have Aw : ∀ (hex : (ω.ordT = 0 → ω.widthZ ≠ t) ∧ (ω.ordT = 1 → ω.widthZ ≠ s)),
      wordA (ω.compose D) (((span D : ℤ) - 1) * ω.period + ω.widthZ) = 0 := fun hex => by
    rw [pAw, ord_classBitLo h hD hmix hph (by omega) hq vw (fun h0 => by omega) hex]
    simp only [show ω.widthZ ≠ 0 by omega, ↓reduceIte]
    rcases hT with h0 | h1
    · have := ((F8 rfl).1 h0).2.1
      omega
    · have a1 := (F6 h1).2.2.1 (by have := hex.2 h1; omega)
      have a2 := ((F8 rfl).2 h1).2.2
      omega
  refine ⟨fun h1 htt => B0 ⟨fun h0 => by omega, fun _ => fun e => htt e.symm⟩,
    fun h0 htt => A0 ⟨fun _ => fun e => htt e.symm, fun h1 => by omega⟩,
    fun h0 => B0 ⟨fun _ => by omega, fun h1 => by omega⟩,
    fun h1 => A0 ⟨fun h0 => by omega, fun _ => by omega⟩,
    fun hsw => ⟨Bw ⟨fun _ => fun e => hsw e.symm, fun _ => by omega⟩,
      Aw ⟨fun _ => by omega, fun _ => fun e => hsw e.symm⟩⟩,
    fun h1 => Bw ⟨fun h0 => by omega, fun _ => by omega⟩,
    fun h0 => Aw ⟨fun _ => by omega, fun h1 => by omega⟩⟩

end Native

/-! ### Phase words with caps -/

/-- A closed phase word with its caps: `U` is binary on `[0, m g + a]`, `g`-periodic away from the
phase `p ≤ a`, with `U(p) = 0` and `U(m g + p) = 1`. -/
structure PhaseCaps (g m a p : ℕ) (U : ℕ → ℤ) : Prop where
  le : p ≤ a
  word : PhaseWord g (m * g + a) p U
  low : U p = 0
  top : U (m * g + p) = 1

/-- Assembling `PhaseCaps` from an interior periodic word and the closed values. -/
theorem phaseCaps_of {N g a m p : ℕ} (hN : N = m * g + a) (hm : 2 ≤ m) (ha : a < g)
    (hpa : p ≤ a) {U : ℕ → ℤ} {W : ℤ → ℤ} {S : Finset ℤ}
    (hbin : ∀ k ≤ N, U k = 0 ∨ U k = 1) (hU : ∀ k, 0 < k → k < N → U k = W k)
    (hS : ∀ z ∈ S, z = (p : ℤ)) (hper : PeriodWords.PeriodExcept (N - 1) g S W)
    (h0 : p ≠ 0 → W g = U 0) (htop : a ≠ p → W ((N - g : ℕ) : ℤ) = U N)
    (hlow : U p = 0) (hhigh : U (m * g + p) = 1) : PhaseCaps g m a p U := by
  subst hN
  exact ⟨hpa, ⟨hbin, closed_periodic rfl hm ha hU hS hper h0 htop⟩, hlow, hhigh⟩

theorem closedX_zero (P : Diagram) : closedX P 0 = 0 := by simp [closedX]
theorem closedY_zero (P : Diagram) : closedY P 0 = 1 := by simp [closedY]
theorem closedX_span {P : Diagram} (h : 0 < span P) : closedX P (span P) = 1 := by
  simp [closedX, h.ne']
theorem closedY_span {P : Diagram} (h : 0 < span P) : closedY P (span P) = 0 := by
  simp [closedY, h.ne']

/-! ### The ordinary bridge -/

section Ordinary

variable {ω : MarkedInner} {D : Diagram}

/-- **The ordinary chart bridge.**  For a nonempty legal ordinary mark of phases `s, t` and a
connected outer of span `m ≥ 2`, with `g = q` and `a = w`, the closed row word `X_P` and the
complemented closed column word `1 - Y_P` of `P = D ∘_ω E` carry `PhaseCaps`.  Their phases are
`(s, t)` in case (a) and `(t, s)` in case (b). -/
theorem ordinary_bridge (h : ω.IsLegalNonempty) (hD : IsConnectedSkew D)
    (hmix : ¬ ω.case.IsMixed) {s t : ℤ} (hph : ω.IsPhases s t) (hm : 2 ≤ span D) :
    ∃ pX pY : ℕ,
      ((ω.case = .a → (pX : ℤ) = s ∧ (pY : ℤ) = t) ∧
        (ω.case = .b → (pX : ℤ) = t ∧ (pY : ℤ) = s)) ∧
      PhaseCaps ω.period.toNat (span D) ω.width pX (closedX (ω.compose D)) ∧
      PhaseCaps ω.period.toNat (span D) ω.width pY (fun k => 1 - closedY (ω.compose D) k) := by
  set P := ω.compose D with hPdef
  set G := ω.period.toNat with hGdef
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hG : (G : ℤ) = ω.period := period_toNat h.1
  have hN : span P = span D * G + ω.width := span_compose_nat h hD
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hwG : ω.width < G := by omega
  have hbig : 2 * G ≤ span D * G := Nat.mul_le_mul_right G hm
  have hPpos : 0 < span P := by rw [hN]; omega
  have hPc : IsConnectedSkew P := h.1.isConnectedSkew_compose hD
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  obtain ⟨sN, rfl⟩ : ∃ n : ℕ, (n : ℤ) = s := ⟨s.toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨tN, rfl⟩ : ∃ n : ℕ, (n : ℤ) = t := ⟨t.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hsw : sN ≤ ω.width := by omega
  have htw : tN < ω.width := by omega
  have hper := h.periodExcept_ordinary hD hmix hph
  have nat := ordinary_native h hD hmix hph hm
  have hz := ordT_eq_zero_iff hmix
  -- positions
  obtain ⟨m', hm'⟩ : ∃ m', span D = m' + 2 := ⟨span D - 2, by omega⟩
  have eTop : ((span P - G : ℕ) : ℤ) = ((span D : ℤ) - 1) * ω.period + ω.widthZ := by
    rw [← hG, hwz, hN, hm']
    have : (m' + 2) * G + ω.width - G = (m' + 1) * G + ω.width := by
      have : (m' + 2) * G = (m' + 1) * G + G := by ring
      omega
    rw [this]; push_cast; ring
  have eG : ((G : ℕ) : ℤ) = ω.period := hG
  have eCap : ∀ z : ℕ, ((span D * G + z : ℕ) : ℤ) =
      (span P : ℤ) - ω.widthZ + (z : ℤ) := by
    intro z; rw [hN, hwz]; push_cast; ring
  have hX : ∀ k, 0 < k → k < span P → closedX P k = wordB P (k : ℤ) :=
    fun k h0 h1 => closedX_interior h0 h1
  have hY : ∀ k, 0 < k → k < span P → 1 - closedY P k = 1 - wordA P (k : ℤ) :=
    fun k h0 h1 => by rw [closedY_interior h0 h1]
  have bX := closedX_binary hPc
  have bY := compl_binary (closedY_binary hPc)
  rcases (show ω.case = .a ∨ ω.case = .b by
      unfold AttachCase.IsMixed at hmix; cases hh : ω.case <;> simp_all) with hca | hcb
  · have h0 := hz.mpr hca
    have caps := h.caps_a hD hca hph
    refine ⟨sN, tN, ⟨fun _ => ⟨rfl, rfl⟩, fun hb => absurd (hca.symm.trans hb) (by decide)⟩, ?_, ?_⟩
    · refine phaseCaps_of hN hm hwG hsw bX hX (W := wordB P) (S := holesB ω.case sN tN)
        (fun z hz' => by simpa [holesB, hca] using hz') hper.2 ?_ ?_ ?_ ?_
      · intro _; rw [closedX_zero]; exact_mod_cast (by rw [eG]; exact nat.2.2.1 h0)
      · intro hne; rw [closedX_span hPpos, eTop]
        exact (nat.2.2.2.2.1 (fun e => hne (by rw [hwz] at e; exact_mod_cast e.symm))).1
      · rw [hX sN (by omega) (by omega)]; exact caps.2.1
      · rcases Nat.lt_or_ge sN ω.width with hlt | hge
        · rw [hX _ (by omega) (by rw [hN]; omega), eCap]; exact caps.2.2.2 (by omega)
        · rw [show span D * G + sN = span P by rw [hN]; omega]; exact closedX_span hPpos
    · refine phaseCaps_of hN hm hwG htw.le bY hY (W := fun k => 1 - wordA P k)
        (S := holesA ω.case sN tN)
        (fun z hz' => by simpa [holesA, hca] using hz') (periodExcept_compl hper.1) ?_ ?_ ?_ ?_
      · intro hne; simp only [closedY_zero]; rw [eG, nat.2.1 h0 (by exact_mod_cast hne)]
      · intro _; simp only [closedY_span hPpos]; rw [eTop, nat.2.2.2.2.2.2 h0]
      · rcases Nat.eq_zero_or_pos tN with h00 | hpos
        · simp [h00, closedY_zero]
        · rw [closedY_interior hpos (by omega), caps.1 (by exact_mod_cast hpos)]; ring
      · rw [closedY_interior (by omega) (by rw [hN]; omega), eCap, caps.2.2.1]; ring
  · have h1 : ω.ordT = 1 := by simp [ordT, hcb]
    have caps := h.caps_b hD hcb hph
    refine ⟨tN, sN, ⟨fun ha => absurd (hcb.symm.trans ha) (by decide), fun _ => ⟨rfl, rfl⟩⟩, ?_, ?_⟩
    · refine phaseCaps_of hN hm hwG htw.le bX hX (W := wordB P) (S := holesB ω.case sN tN)
        (fun z hz' => by simpa [holesB, hcb] using hz') hper.2 ?_ ?_ ?_ ?_
      · intro hne; rw [closedX_zero]; exact_mod_cast (by rw [eG]; exact nat.1 h1 (by exact_mod_cast hne))
      · intro _; rw [closedX_span hPpos, eTop]; exact nat.2.2.2.2.2.1 h1
      · rcases Nat.eq_zero_or_pos tN with h00 | hpos
        · rw [h00]; exact closedX_zero P
        · rw [hX tN hpos (by omega)]; exact caps.1 (by exact_mod_cast hpos)
      · rw [hX _ (by omega) (by rw [hN]; omega), eCap]; exact caps.2.2.1
    · refine phaseCaps_of hN hm hwG hsw bY hY (W := fun k => 1 - wordA P k)
        (S := holesA ω.case sN tN)
        (fun z hz' => by simpa [holesA, hcb] using hz') (periodExcept_compl hper.1) ?_ ?_ ?_ ?_
      · intro _; simp only [closedY_zero]; rw [eG, nat.2.2.2.1 h1]
      · intro hne; simp only [closedY_span hPpos]
        rw [eTop, (nat.2.2.2.2.1 (fun e => hne (by rw [hwz] at e; exact_mod_cast e.symm))).2]
      · rw [closedY_interior (by omega) (by omega), caps.2.1]; ring
      · rcases Nat.lt_or_ge sN ω.width with hlt | hge
        · rw [closedY_interior (by omega) (by rw [hN]; omega), eCap,
            caps.2.2.2 (by omega)]; ring
        · rw [show span D * G + sN = span P by rw [hN]; omega, closedY_span hPpos]; ring

end Ordinary

/-! ### The EMPTY bridge -/

section Empty

variable {ω : MarkedInner} {D : Diagram}

theorem span_compose_empty_nat (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D) :
    span (ω.compose D) = span D * ω.period.toNat + 0 := by
  have e := h.span_compose_eq hD
  have e2 := span_eq_of_isConnectedSkew hD
  have e3 := period_toNat h.1
  have : (span (ω.compose D) : ℤ) = (span D : ℤ) * (ω.period.toNat : ℤ) := by rw [e, e3, e2]
  rw [add_zero]; exact_mod_cast this

/-- **The EMPTY chart bridge.**  For the empty mark both phases are zero: `X_P` and `1 - Y_P`
carry `PhaseCaps` with `a = 0` and `p = 0`. -/
theorem empty_bridge (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D) (hm : 2 ≤ span D) :
    ω.width = 0 ∧
    PhaseCaps ω.period.toNat (span D) 0 0 (closedX (ω.compose D)) ∧
    PhaseCaps ω.period.toNat (span D) 0 0 (fun k => 1 - closedY (ω.compose D) k) := by
  set P := ω.compose D
  set G := ω.period.toNat
  have hG : (G : ℤ) = ω.period := period_toNat h.1
  have hq := h.period_pos
  have hN : span P = span D * G + 0 := span_compose_empty_nat h hD
  have hbig : 2 * G ≤ span D * G := Nat.mul_le_mul_right G hm
  have hG0 : 0 < G := by omega
  have hPpos : 0 < span P := by rw [hN]; omega
  have hPc : IsConnectedSkew P := h.1.isConnectedSkew_compose hD
  have hper := h.periodExcept hD
  have hw : ω.width = 0 := by have := h.width_zero; unfold widthZ at this; omega
  have hS : ∀ z ∈ ({0} : Finset ℤ), z = ((0 : ℕ) : ℤ) := by simp
  have eN : span D * G + 0 = span P := hN.symm
  refine ⟨hw, phaseCaps_of hN hm hG0 le_rfl (closedX_binary hPc)
      (fun k h0 h1 => closedX_interior h0 h1) hS hper.2 (fun h => absurd rfl h)
      (fun h => absurd rfl h) (closedX_zero P) (by rw [eN]; exact closedX_span hPpos),
    phaseCaps_of hN hm hG0 le_rfl (compl_binary (closedY_binary hPc))
      (W := fun k => 1 - wordA P k) (fun k h0 h1 => by simp only [closedY_interior h0 h1]) hS
      (periodExcept_compl hper.1) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (by simp [closedY_zero]) (by simp only [eN, closedY_span hPpos]; ring)⟩

end Empty

/-! ### The mixed row bridge -/

section Mixed

variable {ω : MarkedInner} {D : Diagram}

/-- **The case-(d) row bridge.**  In case (d) the closed row word `X_P` is binary and `g`-periodic
on all of `[0, N]`, `N = m g + a`. -/
theorem mixed_bridge_d (h : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hcd : ω.case = .d)
    (hm : 2 ≤ span D) :
    span (ω.compose D) = span D * ω.period.toNat + ω.width ∧
    (∀ k ≤ span (ω.compose D), closedX (ω.compose D) k = 0 ∨ closedX (ω.compose D) k = 1) ∧
    ∀ x, x + ω.period.toNat ≤ span (ω.compose D) →
      closedX (ω.compose D) (x + ω.period.toNat) = closedX (ω.compose D) x := by
  set P := ω.compose D
  set G := ω.period.toNat
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hG : (G : ℤ) = ω.period := period_toNat h.1
  have hN : span P = span D * G + ω.width := span_compose_nat h hD
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hwG : ω.width < G := by omega
  have hbig : 2 * G ≤ span D * G := Nat.mul_le_mul_right G hm
  have hPpos : 0 < span P := by rw [hN]; omega
  have hPc : IsConnectedSkew P := h.1.isConnectedSkew_compose hD
  obtain ⟨s, t, hph⟩ := h.exists_phases
  have hper := h.periodExcept_d hD hcd hph
  have caps := h.caps_d hD hcd hph
  have hlt := h.phases_lt (Or.inr hcd) hph
  have hc := mix_classRows h hD hcd hph hlt
  have hmin := h.minContent_compose' hD
  have hsp := span_eq_of_isConnectedSkew hD
  have hmM : minContent D ≤ maxContent D := minContent_le (maxContent_mem hD.2.1)
  obtain ⟨m', hm'⟩ : ∃ m', span D = m' + 2 := ⟨span D - 2, by omega⟩
  have eTop : ((span P - G : ℕ) : ℤ) = (maxContent D - minContent D) * ω.period + ω.widthZ := by
    rw [← hG, hwz, hN, hm']
    have : (m' + 2) * G + ω.width - G = (m' + 1) * G + ω.width := by
      have : (m' + 2) * G = (m' + 1) * G + G := by ring
      omega
    rw [this]
    have : ((m' + 2 : ℕ) : ℤ) = maxContent D - minContent D + 1 := by rw [← hm', hsp]
    push_cast at this ⊢
    nlinarith
  have hholes : holesB ω.case s t = ∅ := by simp [holesB, hcd]
  have key := closed_periodic (p := G) hN hm hwG
    (fun k h0 h1 => closedX_interior h0 h1) (S := holesB ω.case s t)
    (fun z hz => by simp [hholes] at hz) hper.2 (fun _ => ?_) (fun _ => ?_)
  · exact ⟨hN, closedX_binary hPc, fun x hx => key x hx (Nat.mod_lt _ (by omega)).ne⟩
  · rw [closedX_zero, hG]; exact caps.2.2.2.2.2
  · rw [closedX_span hPpos, eTop,
      hc.wordB_class' hmin (J := maxContent D) (a := ω.widthZ) (by ring) (by omega) hq
        (Or.inl ⟨hmM, le_rfl⟩) (fun h0 => by omega)]
    exact mix_classBitHi_w h hcd _

end Mixed

/-! ### Translation and the chart-level statement -/

theorem closedX_translate {P : Diagram} (hP : IsConnectedSkew P) (v : ℤ × ℤ) {k : ℕ}
    (hk : k ≤ span P) :
    closedX (translate v P) k = closedX P k := by
  unfold closedX
  rw [span_translate]
  split_ifs with h0 hN
  · rfl
  · rfl
  · exact wordB_translate hP v (by omega) (by omega)

theorem closedY_translate {P : Diagram} (hP : IsConnectedSkew P) (v : ℤ × ℤ) {k : ℕ}
    (hk : k ≤ span P) :
    closedY (translate v P) k = closedY P k := by
  unfold closedY
  rw [span_translate]
  split_ifs with h0 hN
  · rfl
  · rfl
  · exact wordA_translate hP v (by omega) (by omega)

/-- `PhaseCaps` depends only on the word on `[0, m g + a]`. -/
theorem PhaseCaps.congr {g m a p : ℕ} {U U' : ℕ → ℤ} (h : PhaseCaps g m a p U)
    (hU : ∀ k ≤ m * g + a, U' k = U k) : PhaseCaps g m a p U' := by
  obtain ⟨hpa, ⟨hb, hper⟩, hlo, htop⟩ := h
  refine ⟨hpa, ⟨fun k hk => hU k hk ▸ hb k hk, fun x hx hxp => ?_⟩, ?_, ?_⟩
  · rw [hU _ hx, hU x (by omega)]; exact hper x hx hxp
  · rw [hU _ (by nlinarith)]; exact hlo
  · rw [hU _ (by omega)]; exact htop

/-- **The chart bridge, ordinary and EMPTY charts.**  If `F` has a proper legal ordinary or EMPTY
chart `χ` of period `g`, width `a` and outer span `m`, then `N_F = m g + a` and the closed words
`X_F` and `1 - Y_F` carry `PhaseCaps` with phases `pX`, `pY ≤ a`: both zero for the EMPTY mark, and
`(s, t)` in case (a), `(t, s)` in case (b) for the phases `s, t` of the mark.  A rotated chart is a
proper legal chart (`Chart.IsProperLegal.rotate`), so this applies to it unchanged. -/
theorem chart_bridge_ordinary {χ : Chart} (hχ : χ.IsProperLegal) (hmix : ¬ χ.ω.case.IsMixed)
    {F : Diagram} (hF : χ.IsChartOf F) :
    span F = span χ.D * χ.ω.period.toNat + χ.ω.width ∧
    ∃ pX pY : ℕ,
      ((χ.ω.W = ∅ ∧ pX = 0 ∧ pY = 0) ∨
        ∃ s t : ℤ, χ.ω.IsPhases s t ∧
          (χ.ω.case = .a → (pX : ℤ) = s ∧ (pY : ℤ) = t) ∧
          (χ.ω.case = .b → (pX : ℤ) = t ∧ (pY : ℤ) = s)) ∧
      PhaseCaps χ.ω.period.toNat (span χ.D) χ.ω.width pX (closedX F) ∧
      PhaseCaps χ.ω.period.toNat (span χ.D) χ.ω.width pY (fun k => 1 - closedY F k) := by
  obtain ⟨hD, hD2, -, hω⟩ := hχ
  obtain ⟨v, rfl⟩ := hF
  have hm := two_le_span_of_two_le_card hD hD2
  have hPc : IsConnectedSkew χ.parent := hω.isConnectedSkew_compose hD
  rw [span_translate]
  suffices H : span χ.parent = span χ.D * χ.ω.period.toNat + χ.ω.width ∧
    ∃ pX pY : ℕ,
      ((χ.ω.W = ∅ ∧ pX = 0 ∧ pY = 0) ∨
        ∃ s t : ℤ, χ.ω.IsPhases s t ∧
          (χ.ω.case = .a → (pX : ℤ) = s ∧ (pY : ℤ) = t) ∧
          (χ.ω.case = .b → (pX : ℤ) = t ∧ (pY : ℤ) = s)) ∧
      PhaseCaps χ.ω.period.toNat (span χ.D) χ.ω.width pX (closedX χ.parent) ∧
      PhaseCaps χ.ω.period.toNat (span χ.D) χ.ω.width pY (fun k => 1 - closedY χ.parent k) by
    obtain ⟨hN, pX, pY, hrel, h1, h2⟩ := H
    refine ⟨hN, pX, pY, hrel, h1.congr fun k hk => closedX_translate hPc v (by omega),
      h2.congr fun k hk => ?_⟩
    simp only [closedY_translate hPc v (show k ≤ span χ.parent by omega)]
  by_cases hW : χ.ω.W = ∅
  · have he : χ.ω.IsLegalEmpty := ⟨hω, hW⟩
    obtain ⟨hw, h1, h2⟩ := empty_bridge he hD hm
    refine ⟨?_, 0, 0, Or.inl ⟨hW, rfl, rfl⟩, ?_, ?_⟩
    · rw [hw]; exact span_compose_empty_nat he hD
    · rw [hw]; exact h1
    · rw [hw]; exact h2
  · have hn : χ.ω.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.mpr hW⟩
    obtain ⟨s, t, hph⟩ := hn.exists_phases
    obtain ⟨pX, pY, hrel, h1, h2⟩ := ordinary_bridge hn hD hmix hph hm
    exact ⟨span_compose_nat hn hD, pX, pY, Or.inr ⟨s, t, hph, hrel⟩, h1, h2⟩

/-! ### Feeding the signed cap lemma -/

/-- Two closed phase words with caps, and the one-error comparison, are the data of
`ge:signed-cap`. -/
theorem SignedCapData.ofPhaseCaps {g m a p q u e : ℕ} {US UT : ℕ → ℤ}
    (hS : PhaseCaps g m a p US) (hT : PhaseCaps g m a q UT) (hg : 2 ≤ g) (hm : 2 ≤ m)
    (ha : a < g) (hu : 0 < u) (huH : u < m * g + a) (he : e ≤ m * g + a - u)
    (cmp : ∀ x ≤ m * g + a - u, UT (x + u) - US x = if x = e then 1 else 0) :
    SignedCapData g m a p q u e US UT :=
  ⟨hg, hm, ha, hS.le, hT.le, hu, huH, he, hS.word, hT.word, hS.low, hT.low, hS.top, hT.top, cmp⟩

end SkewRibbonRecognition
