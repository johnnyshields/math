-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineRowProofs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineRowProofs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineRowProofs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineRowSplit
import SkewRibbonRecognition.Completion.LineFinerFlags

/-!
# The upper marks of a row-inflated source are literal rows of case (a)

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, `g = 1`), the first paragraph of the proof past
the aligned case: `LineRowMarks`.

Let `ω` be a legal mark of a source `E` with the row-inflated profile `P.lift s` and with
`s.q ∤ Q`, where `Q` is the period of `ω`.  Row flags of `E` lie in the residue `s.w` modulo
`s.q` and column flags in the residue `0`, and the span `S = Q + w` is a row flag.

* no row flag in `0 < x < w` and no column flag in `Q < y < S` (`lineFlags_window`);
* no row flag at `w`, since `s.q ∣ S - w`, and no column flag at `Q`, since `s.q ∣ Q`;
* the private diagonals `w` and `Q - 1` of a legal mark are singletons.

The row flags `hi` and the column flags `lo` of `E` are monotone on the diagonals, so the
diagonals `0, …, w` are single cells in the row of `sw(E)`, and the diagonals `Q - 1, …, S - 1`
single cells in one row.  Hence the lower copy lies in one row, and neither attachment is
vertical, which leaves case (a).

**Differs from the paper's route.**  The paper excludes the hole-position flags (a column flag at
the upper phase `t`, a row flag at `Q + s`) through the phases.  Here the flags at `w` and `Q`
are excluded by residues and the singleton private diagonals force the row structure directly,
so no hole position is ever examined.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- A function that does not change at the steps `a < k ≤ b` is constant from `a` to `b`. -/
theorem seq_const (f : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b)
    (h : ∀ k, a < k → k ≤ b → f k = f (k - 1)) : f b = f a := by
  induction b, hab using Int.leInduction with
  | base => rfl
  | succ n hn ih =>
    have h1 := h (n + 1) (by omega) le_rfl
    rw [show n + 1 - 1 = n by ring] at h1
    rw [h1]
    exact ih (fun k hk1 hk2 => h k hk1 (by omega))

theorem Xw_eq_diagHi {E : Diagram} {k : ℤ} (h1 : 1 ≤ k) (h2 : k < (span E : ℤ)) :
    Xw E k = diagHi E (minContent E + k - 1) - diagHi E (minContent E + k) := by
  rw [Xw_of_mem h1 h2]
  unfold wordB bitB
  rfl

theorem Yw_eq_diagLo {E : Diagram} {k : ℤ} (h1 : 1 ≤ k) (h2 : k < (span E : ℤ)) :
    Yw E k = diagLo E (minContent E + k - 1) - diagLo E (minContent E + k) := by
  rw [Yw_of_mem h1 h2]
  unfold wordA bitA
  rfl

/-- **The upper mark of a row-inflated source is a literal row mark of case (a).** -/
theorem rowMark_case_of_lift {ω : MarkedInner} (hl : ω.IsLegal) {k : ℕ} {P : Profile k}
    {s : RowShift} (hP : cellProfile ω.E = ⟨k, P.lift s⟩) (hQ : ¬ (s.q : ℤ) ∣ ω.period) :
    IsRowMark ω ∧ ω.case = .a ∧
      (1 ≤ (ω.width : ℤ) → Xw ω.E ω.period = 0 ∧ Yw ω.E ω.width = 0) := by
  rcases hl.1.2 with hemp | hne
  · refine ⟨isRowMark_of_isEmptyMark hemp, hemp.2.2, fun h => ?_⟩
    have hw : ω.width = 0 := by unfold MarkedInner.width; rw [hemp.1]; rfl
    omega
  have hE : IsConnectedSkew ω.E := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hw1 : 1 ≤ (ω.width : ℤ) := by
    have := span_pos hne.2.1
    unfold MarkedInner.width
    omega
  obtain ⟨hwin1, hwin2⟩ := lineFlags_window hl hP hQ
  have hDE := isConnectedSkew_iff_diagonal.mp hE
  have hEne : ω.E.Nonempty := hE.2.1
  have hspE := span_eq_of_isConnectedSkew hE
  have hmemE : ∀ c, minContent ω.E ≤ c → c ≤ maxContent ω.E → c ∈ contents ω.E :=
    fun c h1 h2 => hDE.mem_contents_iff.mpr ⟨h1, h2⟩
  have hSx : (span ω.E : ℤ) = (P.lift s).xi 0 := xi_zero_profile hE hP
  have hXe := fun (k : ℤ) (h1 : 1 ≤ k) (h2 : k < (span ω.E : ℤ)) =>
    Xw_eq_diagHi (E := ω.E) h1 h2
  have hYe := fun (k : ℤ) (h1 : 1 ≤ k) (h2 : k < (span ω.E : ℤ)) =>
    Yw_eq_diagLo (E := ω.E) h1 h2
  obtain ⟨hsing1, hsing2⟩ := hl.private_singletons
  have hwZ : ω.widthZ = (ω.width : ℤ) := rfl
  rw [hwZ] at hsing1
  unfold MarkedInner.lo MarkedInner.hi at hsing1 hsing2
  have hlohi0 : diagLo ω.E (minContent ω.E) = diagHi ω.E (minContent ω.E) :=
    hDE.2.2.2.2 _ (minContent_mem hEne) (Or.inl (fun hm' => by
      have := minContent_le hm'; omega))
  have hlohiN : diagLo ω.E (maxContent ω.E) = diagHi ω.E (maxContent ω.E) :=
    hDE.2.2.2.2 _ (maxContent_mem hEne) (Or.inr (fun hm' => by
      have := le_maxContent hm'; omega))
  have hbd := (hne.content_bounds hE).1
  have hq : ω.period = ω.v.2 - ω.v.1 := by
    simp [MarkedInner.period, content]
  have hmemU : ∀ x, x ∈ ω.upper → x - ω.v ∈ ω.W := fun x hx => by
    unfold MarkedInner.upper at hx
    exact mem_translate.mp hx
  have hWE := hne.2.2.1
  have hUE := hne.2.2.2.1
  have hmid : ∀ x, x ∈ ω.middle → x ∈ ω.E := fun x hx => by
    unfold MarkedInner.middle at hx
    exact (Finset.mem_sdiff.mp hx).1
  have hatt := hne.2.2.2.2.2.2
  have hcase := ω.case
  have hmaxE : maxContent ω.E = minContent ω.E + (span ω.E : ℤ) - 1 := by omega
  -- flags of the profile
  have hX : ∀ x : ℤ, 0 < x → x ≤ (ω.width : ℤ) → Xw ω.E x = 0 := by
    intro x hx0 hxw
    rcases Xw_bit hE (k := x) (by omega) (by omega) with h | h
    · exact h
    exfalso
    have hxb : x ∈ betaX ω.E := (mem_betaX_iff_Xw hE x).mpr ⟨by omega, by omega, h⟩
    by_cases hxlt : x < (ω.width : ℤ)
    · exact hwin1 x hx0 hxlt hxb
    · have hxw' : x = (ω.width : ℤ) := by omega
      obtain ⟨i, hi⟩ := (mem_betaX_profile hP x).mp hxb
      rw [Profile.xi_lift] at hi
      rw [Profile.xi_lift] at hSx
      exact hQ ⟨P.xi 0 - P.xi i, by linear_combination (-1 : ℤ) * hsp + hSx + hi + hxw'⟩
  have hY : ∀ y : ℤ, ω.period ≤ y → y < ω.period + (ω.width : ℤ) → Yw ω.E y = 0 := by
    intro y hy1 hy2
    rcases Yw_bit hE (k := y) (by omega) (by omega) with h | h
    · exact h
    exfalso
    have hyb : y ∈ betaY ω.E := (mem_betaY_iff_Yw hE y).mpr ⟨by omega, by omega, h⟩
    by_cases hyQ : ω.period < y
    · exact hwin2 y hyQ (by omega) hyb
    · have hyQ' : y = ω.period := by omega
      obtain ⟨j, hj⟩ := (mem_betaY_profile hP y).mp hyb
      rw [Profile.zeta_lift] at hj
      exact hQ ⟨P.zeta j, by rw [← hyQ']; exact hj.symm⟩
  have hSQ : (span ω.E : ℤ) = ω.period + (ω.width : ℤ) := hsp
  clear hSx
  generalize hm : minContent ω.E = m at *
  generalize hQe : ω.period = Q at *
  generalize hwe : (ω.width : ℤ) = w at *
  have hcont : ∀ i j : ℤ, (i, j) ∈ ω.E → m ≤ j - i ∧ j - i ≤ m + Q + w - 1 := by
    intro i j hij
    have h1 := minContent_le (content_mem_contents hij)
    have h2 := le_maxContent (content_mem_contents hij)
    simp only [content] at h1 h2
    omega
  -- the low window: single cells in the row of `sw`
  have hcW : ∀ a : ℤ, 0 ≤ a → a ≤ w → m + a ∈ contents ω.E := fun a h1 h2 =>
    hmemE _ (by omega) (by omega)
  have hc0 : m ∈ contents ω.E := by rw [← hm]; exact minContent_mem hEne
  have hhiW : diagHi ω.E (m + w) = diagHi ω.E m := by
    have := seq_const (fun a => diagHi ω.E (m + a)) (a := 0) (b := w) (by omega)
      (fun k hk1 hk2 => by
        have h := hXe k (by omega) (by omega)
        rw [hX k (by omega) hk2] at h
        rw [show m + (k - 1) = m + k - 1 by ring]
        omega)
    simpa using this
  have hrowLow : ∀ a : ℤ, 0 ≤ a → a ≤ w →
      diagLo ω.E (m + a) = diagHi ω.E m ∧ diagHi ω.E (m + a) = diagHi ω.E m := by
    intro a ha0 haw
    have l1 := hDE.diagLo_anti hc0 (hcW a ha0 haw) (by omega)
    have l2 := hDE.diagLo_anti (hcW a ha0 haw) (hcW w (by omega) le_rfl) (by omega)
    have h1 := hDE.diagHi_anti hc0 (hcW a ha0 haw) (by omega)
    have h2 := hDE.diagHi_anti (hcW a ha0 haw) (hcW w (by omega) le_rfl) (by omega)
    have e1 := diagLo_le_diagHi (hcW a ha0 haw)
    omega
  -- the high window: single cells in one row
  have hcH : ∀ a : ℤ, Q - 1 ≤ a → a ≤ Q + w - 1 → m + a ∈ contents ω.E := fun a h1 h2 =>
    hmemE _ (by omega) (by omega)
  have hloH : diagLo ω.E (m + (Q + w - 1)) = diagLo ω.E (m + (Q - 1)) := by
    exact seq_const (fun a => diagLo ω.E (m + a)) (a := Q - 1) (b := Q + w - 1) (by omega)
      (fun k hk1 hk2 => by
        have h := hYe k (by omega) (by omega)
        rw [hY k (by omega) (by omega)] at h
        rw [show m + (k - 1) = m + k - 1 by ring]
        omega)
  have hrowHigh : ∀ a : ℤ, Q - 1 ≤ a → a ≤ Q + w - 1 →
      diagLo ω.E (m + a) = diagLo ω.E (m + (Q - 1)) ∧
        diagHi ω.E (m + a) = diagLo ω.E (m + (Q - 1)) := by
    intro a h1 h2
    have c0 := hcH (Q - 1) le_rfl (by omega)
    have c1 := hcH a h1 h2
    have c2 := hcH (Q + w - 1) (by omega) le_rfl
    have l1 := hDE.diagLo_anti c0 c1 (by omega)
    have l2 := hDE.diagLo_anti c1 c2 (by omega)
    have g1 := hDE.diagHi_anti c0 c1 (by omega)
    have g2 := hDE.diagHi_anti c1 c2 (by omega)
    have eN : diagLo ω.E (m + (Q + w - 1)) = diagHi ω.E (m + (Q + w - 1)) := by
      have : m + (Q + w - 1) = maxContent ω.E := by omega
      rw [this]; exact hlohiN
    have e1 := diagLo_le_diagHi c1
    omega
  -- cells of the windows lie in one row
  have hcellLow : ∀ i j : ℤ, (i, j) ∈ ω.E → m ≤ j - i → j - i ≤ m + w →
      i = diagHi ω.E m := by
    intro i j hz h1 h2
    have hr := hrowLow (j - i - m) (by omega) (by omega)
    have e : m + (j - i - m) = j - i := by ring
    rw [e] at hr
    have a1 := diagLo_le hz (show j - i = j - i from rfl)
    have a2 := le_diagHi hz (show j - i = j - i from rfl)
    omega
  have hcellHigh : ∀ i j : ℤ, (i, j) ∈ ω.E → m + Q - 1 ≤ j - i → j - i ≤ m + Q + w - 1 →
      i = diagLo ω.E (m + (Q - 1)) := by
    intro i j hz h1 h2
    have hr := hrowHigh (j - i - m) (by omega) (by omega)
    have e : m + (j - i - m) = j - i := by ring
    rw [e] at hr
    have a1 := diagLo_le hz (show j - i = j - i from rfl)
    have a2 := le_diagHi hz (show j - i = j - i from rfl)
    omega
  refine ⟨fun ⟨a, b⟩ hx ⟨c, d⟩ hy => ?_, ?_, fun hw1' => ?_⟩
  · have hx' := hbd _ hx
    have hy' := hbd _ hy
    simp only [content] at hx' hy'
    have ex := hcellLow a b (hWE hx) (by omega) (by omega)
    have ey := hcellLow c d (hWE hy) (by omega) (by omega)
    change a = c
    omega
  · have hnoV : ¬ ω.LowerV := by
      rintro ⟨⟨a, b⟩, hxO, -, hxW⟩
      change (a + 1, b) ∈ ω.W at hxW
      have hy := hbd _ hxW
      simp only [content] at hy
      have ey := hcellLow (a + 1) b (hWE hxW) (by omega) (by omega)
      have ex := hcellLow a b (hmid _ hxO) (by omega) (by omega)
      omega
    have hnoU : ¬ ω.UpperV := by
      rintro ⟨⟨a, b⟩, hxO, -, hxU⟩
      change (a - 1, b) ∈ ω.upper at hxU
      have hyE : (a - 1, b) ∈ ω.E := hUE hxU
      have hb := hbd _ (hmemU _ hxU)
      simp only [content, Prod.fst_sub, Prod.snd_sub] at hb
      have hb1 := hcont (a - 1) b hyE
      have hb2 := hcont a b (hmid _ hxO)
      have ey := hcellHigh (a - 1) b hyE (by omega) (by omega)
      have ex := hcellHigh a b (hmid _ hxO) (by omega) (by omega)
      omega
    obtain ⟨h1, h2, h3, h4⟩ := hatt
    cases hc : ω.case
    · rfl
    · exact absurd (h2 hc).1 hnoV
    · exact absurd (h3 hc).2 hnoU
    · exact absurd (h4 hc).1 hnoV
  · constructor
    · have e1 := hXe Q (by omega) (by omega)
      have r1 := hrowHigh (Q - 1) le_rfl (by omega)
      have r2 := hrowHigh Q (by omega) (by omega)
      rw [show m + Q - 1 = m + (Q - 1) by ring] at e1
      omega
    · have e1 := hYe w hw1' (by omega)
      have r1 := hrowLow (w - 1) (by omega) (by omega)
      have r2 := hrowLow w (by omega) le_rfl
      rw [show m + w - 1 = m + (w - 1) by ring] at e1
      omega

/-- **`LineRowMarks`.**  At a horizontal finer with `gcd (r, Q) = 1`, both actual upper marks are
literal rows `Row_w` of case (a). -/
theorem lineRowMarks : LineRowMarks := by
  intro n F H χ ψ η₂ μ V V' hset hg hrowμ
  obtain ⟨h, hp, -, -, hη, hVmin, hV'min, -, -, hnd, -⟩ := hset
  have hμ := hVmin.1
  have hV : IsConnectedSkew V := hμ.1
  have hV' : IsConnectedSkew V' := hV'min.1.1
  obtain ⟨s, u, hsμ⟩ := exists_isRowMark_of_row hμ.2.2.2 hrowμ hμ.2.2.1
  have hq : μ.period = s.q := hsμ.period
  have hlχ : χ.ω.IsLegal := h.properF.2.2.2
  have hlη : η₂.IsLegal := by
    rcases hη with rfl | rfl
    · exact h.properH.2.2.2
    · exact MarkedInner.isLegal_rotate h.properH.2.2.2
  have hpη : η₂.period = χ.period := by
    rw [hp]; rcases hη with rfl | rfl
    · rfl
    · exact MarkedInner.period_rotate _
  have hQ : ¬ (s.q : ℤ) ∣ χ.period := by rw [← hq]; exact hnd
  obtain ⟨t0, ht0⟩ := hVmin.2.1
  obtain ⟨t1, ht1⟩ := hV'min.2.1
  rcases hPV : cellProfile V with ⟨k, P⟩
  rcases hPV' : cellProfile V' with ⟨k', P'⟩
  obtain ⟨-, hEP⟩ := cellProfile_inner_of_row hsμ hV ht0 hPV
  obtain ⟨-, hUP⟩ := cellProfile_inner_of_row hsμ hV' ht1 hPV'
  obtain ⟨h1, h2, -⟩ := rowMark_case_of_lift hlχ hEP hQ
  obtain ⟨h3, h4, -⟩ := rowMark_case_of_lift hlη hUP (by rw [hpη]; exact hQ)
  exact ⟨h1, h2, h3, h4⟩

end SkewRibbonRecognition
