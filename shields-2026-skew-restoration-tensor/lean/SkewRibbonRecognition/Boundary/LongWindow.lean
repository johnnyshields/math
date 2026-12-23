-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/LongWindow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/LongWindow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/LongWindow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.CrossedCover
import SkewRibbonRecognition.Boundary.CarriedSigned
import SkewRibbonRecognition.BoundaryApp.EndpointProducer

/-!
# The long window: the lower root has period at most `L`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The original terminal coface and its
genuine endpoint exits" (`app:boundary`, `ge:terminal-signed`), the paragraph ending
"Consequently `g ≤ L`", for ordinary and EMPTY lower roots: a line outer gives a literal or
rotational child pair; otherwise, with `g > L`, one complete proper return string is untouched by
the single row error of the shared comparison and is constant, so its outer is a line.

* `line_of_const_word`: a connected diagram of span at least two with one constant interior word
  is a row or a column (the last height forces the other word to agree).
* `ports_const_line`: if one complete proper port string of a chart's parent is constant, the
  outer of the chart is a line.
* `strings_clean`: two capped phase words compared under the shift `L < g` with one error and
  unaligned phases: the proper ports of one of them are constant.
* `mates_of_line`: a line outer gives literal or rotated mates, for any mark.
* `long_window_carried`: carried ordinary or EMPTY children with equal outer functions and the
  shared row comparison at `L < g` are equal.
* `long_window`: carried or crossed: `T = S` or `T = S*`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-! ### Lines -/

theorem lineOuter_line {m : ℕ} {lam : ℤ} (hl : lam = 0 ∨ lam = 1) :
    LineOuter (lineOuter m lam) := by
  have hb : ∀ k : ℕ, bitsLo (fun _ => lam) k = -(k : ℤ) * lam := by
    intro k; simp [bitsLo]
  rcases hl with rfl | rfl
  · left
    refine ⟨0, fun ⟨i, j⟩ hx => ?_⟩
    unfold lineOuter at hx
    rw [mem_fromBits'] at hx
    obtain ⟨k, -, -, h1, h2⟩ := hx
    rw [hb] at h1 h2
    simp only [mul_zero] at h1 h2
    change i = 0; omega
  · right
    refine ⟨0, fun ⟨i, j⟩ hx => ?_⟩
    unfold lineOuter at hx
    rw [mem_fromBits'] at hx
    obtain ⟨k, -, hj, h1, h2⟩ := hx
    rw [hb] at h1 h2
    change j = 0; simp only [mul_one] at h1 h2; omega

theorem lineOuter_translate {D : Diagram} (h : LineOuter D) (v : ℤ × ℤ) :
    LineOuter (SkewGluing.translate v D) := by
  rcases h with ⟨r, hr⟩ | ⟨c, hc⟩
  · refine Or.inl ⟨r + v.1, fun x hx => ?_⟩
    rw [mem_translate] at hx
    have := hr _ hx
    simp only [Prod.fst_sub] at this; omega
  · refine Or.inr ⟨c + v.2, fun x hx => ?_⟩
    rw [mem_translate] at hx
    have := hc _ hx
    simp only [Prod.snd_sub] at this; omega

/-- **A constant interior word makes a line.** -/
theorem line_of_const_word {D : Diagram} (hD : IsConnectedSkew D) (h2 : 2 ≤ span D) {c : ℤ}
    (hc : (∀ k : ℕ, 1 ≤ k → k < span D → wordA D k = c) ∨
      (∀ k : ℕ, 1 ≤ k → k < span D → wordB D k = c)) : LineOuter D := by
  have hbd := isBitData_of_isConnectedSkew hD
  obtain ⟨-, hbits, -, hlast⟩ := hbd
  set N := span D with hN
  set A : ℕ → ℤ := fun k => bitA D (minContent D + k) with hA
  set B : ℕ → ℤ := fun k => bitB D (minContent D + k) with hB
  have eA : ∀ k : ℕ, A k = wordA D k := fun k => rfl
  have eB : ∀ k : ℕ, B k = wordB D k := fun k => rfl
  have hsum : ∑ i ∈ range (N - 1), (A (i + 1) - B (i + 1)) = 0 := by
    unfold heightWord at hlast; linarith
  have hc01 : c = 0 ∨ c = 1 := by
    rcases hc with hc | hc
    · rw [← hc 1 le_rfl (by omega), ← eA]; exact (hbits 1 le_rfl (by omega)).1
    · rw [← hc 1 le_rfl (by omega), ← eB]; exact (hbits 1 le_rfl (by omega)).2
  -- both words are constant
  have hboth : ∀ k : ℕ, 1 ≤ k → k < N → A k = c ∧ B k = c := by
    have key : ∀ (U W : ℕ → ℤ), (∀ k, 1 ≤ k → k < N → U k = c) →
        (∀ k, 1 ≤ k → k < N → W k = 0 ∨ W k = 1) →
        (∑ i ∈ range (N - 1), (U (i + 1) - W (i + 1)) = 0) →
        ∀ k, 1 ≤ k → k < N → W k = c := by
      intro U W hU hW hs k hk1 hk
      have hsum' : ∑ i ∈ range (N - 1), (c - W (i + 1)) = 0 := by
        rw [← hs]; exact sum_congr rfl fun i hi => by
          rw [mem_range] at hi; rw [hU (i + 1) (by omega) (by omega)]
      have hmem : k - 1 ∈ range (N - 1) := mem_range.2 (by omega)
      rcases hc01 with rfl | rfl
      · have := (sum_eq_zero_iff_of_nonpos (fun i hi => by
          rw [mem_range] at hi
          rcases hW (i + 1) (by omega) (by omega) with h | h <;> rw [h] <;> norm_num)).1 hsum'
          (k - 1) hmem
        rw [show k - 1 + 1 = k by omega] at this; linarith
      · have := (sum_eq_zero_iff_of_nonneg (fun i hi => by
          rw [mem_range] at hi
          rcases hW (i + 1) (by omega) (by omega) with h | h <;> rw [h] <;> norm_num)).1 hsum'
          (k - 1) hmem
        rw [show k - 1 + 1 = k by omega] at this; linarith
    rcases hc with hc | hc
    · have hW := key A B (fun k h1 h2 => by rw [eA]; exact hc k h1 h2)
        (fun k h1 h2 => (hbits k h1 h2).2) hsum
      exact fun k h1 h2 => ⟨by rw [eA]; exact hc k h1 h2, hW k h1 h2⟩
    · have hsum2 : ∑ i ∈ range (N - 1), (B (i + 1) - A (i + 1)) = 0 := by
        rw [← neg_eq_zero, ← sum_neg_distrib]
        rw [← hsum]; exact sum_congr rfl fun i _ => by ring
      have hW := key B A (fun k h1 h2 => by rw [eB]; exact hc k h1 h2)
        (fun k h1 h2 => (hbits k h1 h2).1) hsum2
      exact fun k h1 h2 => ⟨hW k h1 h2, by rw [eB]; exact hc k h1 h2⟩
  have hnorm := normalize_eq_fromBits hD
  have hline : normalize D = lineOuter N c := by
    rw [hnorm]
    unfold lineOuter
    exact fromBits_congr (fun k h1 h2 => (hboth k h1 h2).1) (fun k h1 h2 => (hboth k h1 h2).2)
  have hDn : D = SkewGluing.translate (sw D) (normalize D) := by
    unfold SkewGluing.normalize
    rw [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]
  rw [hDn, hline]
  exact lineOuter_translate (lineOuter_line hc01) _

/-! ### Constant port strings -/

/-- **A constant complete port string makes the outer a line.** -/
theorem ports_const_line {K : MarkedInner} {A P : Diagram} (hχ : (Chart.mk A K).IsProperLegal)
    (hP : (Chart.mk A K).IsChartOf P) (hmix : ¬ K.case.IsMixed) {pX pY : ℕ}
    (hrel : BridgePhases K pX pY) {c : ℤ}
    (hc : (∀ k, 1 ≤ k → k < span A → closedX P (k * K.period.toNat + pX) = c) ∨
      (∀ k, 1 ≤ k → k < span A → closedY P (k * K.period.toNat + pY) = c)) :
    LineOuter A := by
  have hω : K.IsLegal := hχ.2.2.2
  have hA : IsConnectedSkew A := hχ.1
  have hm2 := two_le_span_of_two_le_card hA hχ.2.1
  set g := K.period.toNat with hgdef
  have hgZ : (g : ℤ) = K.period := hω.period_toNat_cast
  obtain ⟨v, hv⟩ := hP
  change P = SkewGluing.translate v (K.compose A) at hv
  have hC : IsConnectedSkew (K.compose A) := hω.isConnectedSkew_compose hA
  obtain ⟨hN, -⟩ := chart_bridge_ordinary hχ hmix ⟨v, hv⟩
  have hsp : span P = span (K.compose A) := by rw [hv, span_translate]
  have hpX : pX ≤ K.width := by
    rcases hrel with ⟨-, rfl, -⟩ | ⟨s, t, hph, ha, hb⟩
    · omega
    · have := hph.2.1; have := hph.2.2.2.1
      rcases (show K.case = .a ∨ K.case = .b by
          rcases hc' : K.case with _ | _ | _ | _ <;> simp [AttachCase.IsMixed, hc'] at hmix ⊢) with
        h | h
      · have := (ha h).1; unfold widthZ at *; omega
      · have := (hb h).1; unfold widthZ at *; omega
  have hpY : pY ≤ K.width := by
    rcases hrel with ⟨-, -, rfl⟩ | ⟨s, t, hph, ha, hb⟩
    · omega
    · have := hph.2.1; have := hph.2.2.2.1
      rcases (show K.case = .a ∨ K.case = .b by
          rcases hc' : K.case with _ | _ | _ | _ <;> simp [AttachCase.IsMixed, hc'] at hmix ⊢) with
        h | h
      · have := (ha h).2; unfold widthZ at *; omega
      · have := (hb h).2; unfold widthZ at *; omega
  have hag : K.width < g := by
    have := hω.2.2.1; unfold IsNarrow at this
    have : K.widthZ = (K.width : ℤ) := rfl
    omega
  -- reading the parent at a port
  have rdX : ∀ k, 1 ≤ k → k < span A → ∀ r ≤ K.width,
      Xw (K.compose A) ((k : ℤ) * K.period + r) = closedX P (k * g + r) := by
    intro k h1 h2 r hr
    rw [show (k : ℤ) * K.period + r = ((k * g + r : ℕ) : ℤ) by push_cast; rw [hgZ], Xw_natCast,
      hv, closedX_translate hC v (by rw [← hsp, hN]; nlinarith)]
  have rdY : ∀ k, 1 ≤ k → k < span A → ∀ r ≤ K.width,
      Yw (K.compose A) ((k : ℤ) * K.period + r) = closedY P (k * g + r) := by
    intro k h1 h2 r hr
    rw [show (k : ℤ) * K.period + r = ((k * g + r : ℕ) : ℤ) by push_cast; rw [hgZ], Yw_natCast,
      hv, closedY_translate hC v (by rw [← hsp, hN]; nlinarith)]
  have hspA : (1 : ℤ) ≤ span A := span_pos hA
  have wB : ∀ k : ℕ, 1 ≤ k → k < span A → Xw A k = wordB A k := fun k h1 h2 =>
    Xw_of_mem (by exact_mod_cast h1) (by exact_mod_cast h2)
  have wA : ∀ k : ℕ, 1 ≤ k → k < span A → Yw A k = wordA A k := fun k h1 h2 =>
    Yw_of_mem (by exact_mod_cast h1) (by exact_mod_cast h2)
  -- the phases and the port table
  obtain ⟨s, t, hph, hcase⟩ : ∃ s t : ℤ, K.HasPhases s t ∧
      ((K.case = .a ∧ (pX : ℤ) = s ∧ (pY : ℤ) = t) ∨
        (K.case = .b ∧ (pX : ℤ) = t ∧ (pY : ℤ) = s)) := by
    rcases hrel with ⟨hW, rfl, rfl⟩ | ⟨s, t, hph', ha, hb⟩
    · exact ⟨0, 0, Or.inl ⟨hW, rfl, rfl⟩,
        Or.inl ⟨(show K.IsLegalEmpty from ⟨hω, hW⟩).case_a, rfl, rfl⟩⟩
    · have hW : K.W.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hW
        have := width_pos_of_phases hph'; rw [width_zero_of_empty hW] at this; omega
      refine ⟨s, t, Or.inr ⟨hW, hph'⟩, ?_⟩
      rcases (show K.case = .a ∨ K.case = .b by
          rcases hc' : K.case with _ | _ | _ | _ <;> simp [AttachCase.IsMixed, hc'] at hmix ⊢) with
        h | h
      · exact Or.inl ⟨h, ha h⟩
      · exact Or.inr ⟨h, hb h⟩
  have hports := hω.compose_ports hph hA
  have port : ∀ k : ℕ, 1 ≤ k → k < span A →
      portDecode K.case s t K.period (K.compose A) k = (Xw A k, Yw A k) :=
    fun k h1 h2 => hports k (by positivity) (by exact_mod_cast h2.le)
  rcases hcase with ⟨hca, hsX, htY⟩ | ⟨hcb, htX, hsY⟩
  · rcases hc with hc | hc
    · refine line_of_const_word hA hm2 (c := c) (Or.inr fun k h1 h2 => ?_)
      have e := congrArg Prod.fst (port k h1 h2)
      rw [hca] at e
      simp only [portDecode] at e
      rw [← wB k h1 h2, ← e, ← hsX, rdX k h1 h2 pX hpX, hc k h1 h2]
    · refine line_of_const_word hA hm2 (c := c) (Or.inl fun k h1 h2 => ?_)
      have e := congrArg Prod.snd (port k h1 h2)
      rw [hca] at e
      simp only [portDecode] at e
      rw [← wA k h1 h2, ← e, ← htY, rdY k h1 h2 pY hpY, hc k h1 h2]
  · rcases hc with hc | hc
    · refine line_of_const_word hA hm2 (c := 1 - c) (Or.inl fun k h1 h2 => ?_)
      have e := congrArg Prod.snd (port k h1 h2)
      rw [hcb] at e
      simp only [portDecode] at e
      rw [← wA k h1 h2, ← e, ← htX, rdX k h1 h2 pX hpX, hc k h1 h2]
    · refine line_of_const_word hA hm2 (c := 1 - c) (Or.inr fun k h1 h2 => ?_)
      have e := congrArg Prod.fst (port k h1 h2)
      rw [hcb] at e
      simp only [portDecode] at e
      rw [← wB k h1 h2, ← e, ← hsY, rdY k h1 h2 pY hpY, hc k h1 h2]

/-! ### One clean string -/

/-- A capped phase word reads its first-period value at any position of another residue. -/
theorem PhaseCaps.reduce {g m a p : ℕ} {U : ℕ → ℤ} (h : PhaseCaps g m a p U)
    {x : ℕ} (hx : x ≤ m * g + a) (hxp : x % g ≠ p) : U x = U (x % g) := by
  have e := h.word.add_mul_eq (x / g) (x % g) (by
    have := Nat.mod_add_div x g; rw [Nat.mul_comm] at this; omega) (by rwa [Nat.mod_mod])
  rw [← e]
  congr 1
  have := Nat.mod_add_div x g; rw [Nat.mul_comm] at this; omega

/-- **One string is clean.**  Two capped phase words `US` (phase `p`) and `UT` (phase `q`) of
period `g`, compared by `UT(x - L) - US(x) = -[x = α]` on `[L, m g + a]` with `0 < L < g` and
unaligned phases, have one of their two complete proper port strings constant. -/
theorem strings_clean {g m a p q L α : ℕ} {US UT : ℕ → ℤ} (hS : PhaseCaps g m a p US)
    (hT : PhaseCaps g m a q UT) (ha : a < g) (hL0 : 0 < L) (hLg : L < g)
    (hcmp : ∀ x, L ≤ x → x ≤ m * g + a → UT (x - L) - US x = -(if x = α then 1 else 0))
    (hal : (q + L) % g ≠ p) :
    (∃ c, ∀ k, 1 ≤ k → k < m → US (k * g + p) = c) ∨
      (∃ c, ∀ k, 1 ≤ k → k < m → UT (k * g + q) = c) := by
  have hp := hS.le; have hq := hT.le
  have hg : 0 < g := by omega
  have hkm : ∀ k, k < m → k * g + g ≤ m * g := fun k hk => by
    have := Nat.mul_le_mul_right g (show k + 1 ≤ m from hk); rwa [Nat.add_mul, Nat.one_mul] at this
  have hkg : ∀ k, 1 ≤ k → g ≤ k * g := fun k hk => Nat.le_mul_of_pos_left g hk
  by_cases hα : α % g = p
  · -- the target string is untouched
    right
    refine ⟨US ((q + L) % g), fun k h1 h2 => ?_⟩
    have := hkm k h2; have := hkg k h1
    have hres : (k * g + q + L) % g = (q + L) % g := by
      rw [show k * g + q + L = (q + L) + k * g by ring, Nat.add_mul_mod_self_right]
    have e := hcmp (k * g + q + L) (by omega) (by omega)
    rw [show k * g + q + L - L = k * g + q by omega,
      ite_eq_right (fun h => hal (by rw [← hres, h, hα]))] at e
    rw [show UT (k * g + q) = US (k * g + q + L) by linarith,
      hS.reduce (by omega) (by rw [hres]; exact hal), hres]
  · -- the source string is untouched
    left
    have hr0 : (g + p - L) % g ≠ q := by
      intro h
      apply hal
      have : (q + L) % g = (g + p - L + L) % g := by
        rw [← h, Nat.mod_add_mod]
      rw [this, show g + p - L + L = p + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨UT ((g + p - L) % g), fun k h1 h2 => ?_⟩
    have := hkm k h2; have := hkg k h1
    have hres : (k * g + p - L) % g = (g + p - L) % g := by
      rw [show k * g + p - L = (g + p - L) + (k - 1) * g by
        rw [Nat.sub_mul, Nat.one_mul]; omega, Nat.add_mul_mod_self_right]
    have e := hcmp (k * g + p) (by omega) (by omega)
    have hpm : (k * g + p) % g = p := mod_phase (by omega)
    rw [ite_eq_right (fun h => hα (by rw [← h, hpm]))] at e
    rw [show US (k * g + p) = UT (k * g + p - L) by linarith,
      hT.reduce (by omega) (by rw [hres]; exact hr0), hres]

/-! ### The assembly -/

/-- A span-two connected diagram is a line. -/
theorem line_of_span_two {D : Diagram} (hD : IsConnectedSkew D) (h2 : span D = 2) :
    LineOuter D :=
  line_of_const_word hD (by omega) (c := wordB D 1) (Or.inr fun k h1 h2' => by
    rw [show k = 1 by omega]; simp)

theorem compose_translate_equiv (ω : MarkedInner) {A : Diagram} (hA : A.Nonempty) (w : ℤ × ℤ) :
    ∃ u, ω.compose (SkewGluing.translate w A) = SkewGluing.translate u (ω.compose A) :=
  ⟨_, MarkedInner.compose_translate_outer w hA ω⟩

/-- **The long window, carried.**  Carried ordinary or EMPTY children with equal outer functions
and the shared row comparison at `0 < L < g` are equal. -/
theorem long_window_carried {K : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hmix : ¬ K.case.IsMixed) (hχ' : (Chart.mk B K).IsProperLegal)
    (hT : (Chart.mk B K).IsChartOf T)
    (hAB : cellSchur A = cellSchur B) (hST : span S = span T) {L α : ℕ} (hL0 : 0 < L)
    (hLg : L < K.period.toNat) (hα : L ≤ α ∧ α ≤ span S)
    (hG : ∀ x, L ≤ x → x ≤ span S → closedX T (x - L) - closedX S x = -(if x = α then 1 else 0)) :
    ∃ u, T = SkewGluing.translate u S := by
  have hω : K.IsLegal := hχ.2.2.2
  have hA : IsConnectedSkew A := hχ.1
  have hAne : A.Nonempty := hA.2.1
  have hB : IsConnectedSkew B := hχ'.1
  set g := K.period.toNat with hgdef
  have hg2 : 2 ≤ g := by
    have hc := hω.period_toNat_cast
    have := two_le_span_of_two_le_card hω.1.1 hχ.2.2.1
    by_cases hW : K.W = ∅
    · have h1 := (show K.IsLegalEmpty from ⟨hω, hW⟩).span_eq
      omega
    · have hl : K.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.2 hW⟩
      have := hl.width_lt_period
      have := hl.width_pos
      omega
  have hag : K.width < g := by
    have := hω.2.2.1; unfold IsNarrow at this
    have := hω.period_toNat_cast
    have : K.widthZ = (K.width : ℤ) := rfl
    omega
  have hgL : ¬ g ∣ L := fun h => absurd (Nat.le_of_dvd hL0 h) (by omega)
  obtain ⟨vS, hvS⟩ := hS
  change S = SkewGluing.translate vS (K.compose A) at hvS
  -- a line outer
  by_cases hAl : LineOuter A ∨ LineOuter B
  · have hAl' : LineOuter A ∧ ∃ w, B = SkewGluing.translate w A := by
      rcases hAl with h | h
      · exact ⟨h, eq_translate_of_cellSchur_eq_of_isLine hA h hB.1 hAB.symm⟩
      · obtain ⟨w, hw⟩ := eq_translate_of_cellSchur_eq_of_isLine hB h hA.1 hAB
        refine ⟨by rw [hw]; exact lineOuter_translate h w, -w, ?_⟩
        rw [hw, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    obtain ⟨hAl, w, hw⟩ := hAl'
    obtain ⟨vT, hvT⟩ := hT
    change T = SkewGluing.translate vT (K.compose B) at hvT
    obtain ⟨u, hu⟩ := compose_translate_equiv K hAne w
    refine ⟨vT + u + -vS, ?_⟩
    rw [hvT, hw, hu, hvS, SkewGluing.translate_translate, SkewGluing.translate_translate]
    congr 1; abel
  push Not at hAl
  obtain ⟨hAl, hBl⟩ := hAl
  have hm2 := two_le_span_of_two_le_card hA hχ.2.1
  have hS' : (Chart.mk A K).IsChartOf S := ⟨vS, hvS⟩
  exfalso
  obtain ⟨hN, pX, pY, hrelS, cXS, -⟩ := chart_bridge_ordinary hχ hmix hS'
  obtain ⟨hNT, pX', pY', hrelT, cXT, -⟩ := chart_bridge_ordinary hχ' hmix hT
  obtain ⟨rfl, rfl⟩ := bridgePhases_unique hmix hrelS hrelT
  change span S = span A * g + K.width at hN
  change span T = span B * g + K.width at hNT
  change PhaseCaps g (span A) K.width pX (closedX S) at cXS
  change PhaseCaps g (span B) K.width pX (closedX T) at cXT
  have hmm : span B = span A := by
    rw [hN, hNT] at hST
    exact (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel hST)).symm
  rw [hmm] at cXT
  rcases strings_clean cXS cXT hag hL0 hLg (fun x h1 h2 => hG x h1 (by omega))
    (add_mod_ne_self_of_not_dvd (by have := cXS.le; omega) hgL) with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact hAl (ports_const_line hχ hS' hmix hrelS (c := c) (Or.inl hc))
  · exact hBl (ports_const_line hχ' hT hmix hrelS (c := c)
      (Or.inl fun k h1 h2 => hc k h1 (by omega)))

/-- **A line outer gives literal or rotated mates.**  If `S` and `T` carry proper legal charts
through `K` and through `K` or `K*`, with outers `A`, `B` of equal functions one of which is a line,
then `T` is a translate of `S` or of `S*`. -/
theorem mates_of_line {K : MarkedInner} {A B S T : Diagram} (hχ : (Chart.mk A K).IsProperLegal)
    (hS : (Chart.mk A K).IsChartOf S)
    (hTch : ((Chart.mk B K).IsProperLegal ∧ (Chart.mk B K).IsChartOf T) ∨
      ((Chart.mk B K.rotate).IsProperLegal ∧ (Chart.mk B K.rotate).IsChartOf T))
    (hAB : cellSchur A = cellSchur B) (hAl : LineOuter A ∨ LineOuter B) :
    (∃ u, T = SkewGluing.translate u S) ∨
      (∃ u, T = SkewGluing.translate u (SkewGluing.rotate S)) := by
  have hA : IsConnectedSkew A := hχ.1
  have hAne : A.Nonempty := hA.2.1
  have hB : IsConnectedSkew B := by rcases hTch with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h.1
  obtain ⟨vS, hvS⟩ := hS
  change S = SkewGluing.translate vS (K.compose A) at hvS
  have hAl' : LineOuter A ∧ ∃ w, B = SkewGluing.translate w A := by
    rcases hAl with h | h
    · exact ⟨h, eq_translate_of_cellSchur_eq_of_isLine hA h hB.1 hAB.symm⟩
    · obtain ⟨w, hw⟩ := eq_translate_of_cellSchur_eq_of_isLine hB h hA.1 hAB
      refine ⟨by rw [hw]; exact lineOuter_translate h w, -w, ?_⟩
      rw [hw, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  obtain ⟨hAl, w, hw⟩ := hAl'
  rcases hTch with ⟨-, vT, hvT⟩ | ⟨-, vT, hvT⟩
  · left
    change T = SkewGluing.translate vT (K.compose B) at hvT
    obtain ⟨u, hu⟩ := compose_translate_equiv K hAne w
    refine ⟨vT + u + -vS, ?_⟩
    rw [hvT, hw, hu, hvS, SkewGluing.translate_translate, SkewGluing.translate_translate]
    congr 1; abel
  · right
    change T = SkewGluing.translate vT (K.rotate.compose B) at hvT
    obtain ⟨w', hw'⟩ := rotate_eq_translate_of_line hA hAl
    have hA' : A = SkewGluing.translate (-w') (SkewGluing.rotate A) := by
      rw [hw', SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    have hRne : (SkewGluing.rotate A).Nonempty := hAne.image _
    obtain ⟨u, hu⟩ := compose_translate_equiv K.rotate hAne w
    obtain ⟨u', hu'⟩ := compose_translate_equiv K.rotate hRne (-w')
    refine ⟨vT + u + u' + vS, ?_⟩
    rw [hvT, hw, hu, hA', hu', MarkedInner.rotate_compose hAne, hvS,
      rotate_translate_eq, SkewGluing.translate_translate, SkewGluing.translate_translate,
      SkewGluing.translate_translate]
    congr 1; abel

/-- **`ge:terminal-signed`, the long window.**  Let `S` carry a proper legal ordinary or EMPTY
chart through `K` with outer `A`, and `T` one through `K` or `K*` with outer `B` of the same
outer function, both of span `H`, with the shared row comparison
`X_T(x - L) - X_S(x) = -[x = α]` on `[L, H]`, `α ∈ [L, H]`, and `0 < L < g`.  Then `T = S` or
`T = S*`; aligned crossed holes make the mark carried, and the carried case follows. -/
theorem long_window {K : MarkedInner} {A B S T : Diagram} (hχ : (Chart.mk A K).IsProperLegal)
    (hS : (Chart.mk A K).IsChartOf S) (hmix : ¬ K.case.IsMixed)
    (hTch : ((Chart.mk B K).IsProperLegal ∧ (Chart.mk B K).IsChartOf T) ∨
      ((Chart.mk B K.rotate).IsProperLegal ∧ (Chart.mk B K.rotate).IsChartOf T))
    (hAB : cellSchur A = cellSchur B) (hST : span S = span T) {L α : ℕ} (hL0 : 0 < L)
    (hLg : L < K.period.toNat) (hα : L ≤ α ∧ α ≤ span S)
    (hG : ∀ x, L ≤ x → x ≤ span S → closedX T (x - L) - closedX S x = -(if x = α then 1 else 0)) :
    (∃ u, T = SkewGluing.translate u S) ∨
      (∃ u, T = SkewGluing.translate u (SkewGluing.rotate S)) := by
  have hω : K.IsLegal := hχ.2.2.2
  have hA : IsConnectedSkew A := hχ.1
  have hAne : A.Nonempty := hA.2.1
  have hB : IsConnectedSkew B := by rcases hTch with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h.1
  set g := K.period.toNat with hgdef
  have hg2 : 2 ≤ g := by
    have hc := hω.period_toNat_cast
    have := two_le_span_of_two_le_card hω.1.1 hχ.2.2.1
    by_cases hW : K.W = ∅
    · have h1 := (show K.IsLegalEmpty from ⟨hω, hW⟩).span_eq
      omega
    · have hl : K.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.2 hW⟩
      have := hl.width_lt_period
      have := hl.width_pos
      omega
  have hag : K.width < g := by
    have := hω.2.2.1; unfold IsNarrow at this
    have := hω.period_toNat_cast
    have : K.widthZ = (K.width : ℤ) := rfl
    omega
  have hgL : ¬ g ∣ L := fun h => absurd (Nat.le_of_dvd hL0 h) (by omega)
  obtain ⟨vS, hvS⟩ := hS
  change S = SkewGluing.translate vS (K.compose A) at hvS
  -- a line outer
  by_cases hAl : LineOuter A ∨ LineOuter B
  · exact mates_of_line hχ ⟨vS, hvS⟩ hTch hAB hAl
  push Not at hAl
  obtain ⟨hAl, hBl⟩ := hAl
  have hm2 := two_le_span_of_two_le_card hA hχ.2.1
  have hm3 : 3 ≤ span A := by
    by_contra h
    exact hAl (line_of_span_two hA (by omega))
  have hS' : (Chart.mk A K).IsChartOf S := ⟨vS, hvS⟩
  rcases hTch with ⟨hχ', hT⟩ | ⟨hχ', hT⟩
  · -- carried
    exfalso
    obtain ⟨hN, pX, pY, hrelS, cXS, -⟩ := chart_bridge_ordinary hχ hmix hS'
    obtain ⟨hNT, pX', pY', hrelT, cXT, -⟩ := chart_bridge_ordinary hχ' hmix hT
    obtain ⟨rfl, rfl⟩ := bridgePhases_unique hmix hrelS hrelT
    change span S = span A * g + K.width at hN
    change span T = span B * g + K.width at hNT
    change PhaseCaps g (span A) K.width pX (closedX S) at cXS
    change PhaseCaps g (span B) K.width pX (closedX T) at cXT
    have hmm : span B = span A := by
      rw [hN, hNT] at hST
      exact (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel hST)).symm
    rw [hmm] at cXT
    rcases strings_clean cXS cXT hag hL0 hLg (fun x h1 h2 => hG x h1 (by omega))
      (add_mod_ne_self_of_not_dvd (by have := cXS.le; omega) hgL) with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact hAl (ports_const_line hχ hS' hmix hrelS (c := c) (Or.inl hc))
    · exact hBl (ports_const_line hχ' hT hmix hrelS (c := c)
        (Or.inl fun k h1 h2 => hc k h1 (by omega)))
  · -- crossed
    obtain ⟨hN, hmm, pX, pY, hpX, hpY, hrelS, hrelT, cXS, -, cXT, -⟩ :=
      crossed_words hχ hχ' hmix hS' hT hST
    set a := K.width with hadef
    by_cases hal : (a - pY + L) % g = pX
    · left
      have hH : span S = span A * g + a := hN
      have hcmp : ∀ x ≤ span A * g + a - L,
          closedX S (x + L) - closedX T x = if x = α - L then 1 else 0 := by
        intro x hx
        have e := hG (x + L) (by omega) (by omega)
        rw [show x + L - L = x by omega] at e
        by_cases h1 : x = α - L
        · rw [ite_eq_left h1, ite_eq_left (by omega)] at *; linarith
        · rw [ite_eq_right h1, ite_eq_right (by omega)] at *; linarith
      have DX := SignedCapData.ofPhaseCaps cXT cXS hg2 hm2 hag hL0 (by nlinarith) (e := α - L)
        (by omega) hcmp
      have hb : g ≤ α - L ∨ α - L + g ≤ DX.V := by
        simp only [SignedCapData.V]
        by_cases h : g ≤ α - L
        · exact Or.inl h
        · right
          have : 3 * g ≤ span A * g := Nat.mul_le_mul_right g hm3
          omega
      have hagr := DX.signed_cap_aligned hal hb
      have hχR : (Chart.mk A K.rotate.rotate).IsProperLegal := by
        rw [MarkedInner.rotate_rotate]; exact hχ
      have hSR : (Chart.mk A K.rotate.rotate).IsChartOf S := by
        rw [MarkedInner.rotate_rotate]; exact hS'
      have e1 : a - (a - pX) = pX := by omega
      have := carried_of_agree hχ' hχR (not_mixed_rotate hmix) hT hSR hrelT
        (by rw [MarkedInner.period_rotate, MarkedInner.width_rotate, e1]; exact hal)
        (by rw [MarkedInner.period_rotate, MarkedInner.width_rotate, e1]; exact hagr)
      rw [MarkedInner.rotate_rotate] at this
      obtain ⟨hχc, hTc⟩ := chart_of_rotate_equiv this hχ' hT
      exact long_window_carried hχ hS' hmix hχc hTc hAB hST hL0 hLg hα hG
    · exfalso
      rcases strings_clean cXS cXT hag hL0 hLg (fun x h1 h2 => hG x h1 (by omega)) hal with
        ⟨c, hc⟩ | ⟨c, hc⟩
      · exact hAl (ports_const_line hχ hS' hmix hrelS (c := c) (Or.inl hc))
      · exact hBl (ports_const_line hχ' hT (not_mixed_rotate hmix) hrelT (c := c)
          (Or.inl fun k h1 h2 => hc k h1 (by rw [← hmm]; exact h2)))

end SkewRibbonRecognition
