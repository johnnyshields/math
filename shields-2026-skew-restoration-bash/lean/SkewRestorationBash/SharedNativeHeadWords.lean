/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.UniformSharedHeads
import SkewRestorationBash.TerminalNativeDictionary

/-!
# The complete native choices in the shared head frame

Absolute windows read the actual contact phases, and those phases together
with the carried overlap read every native flag, including the port values.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

private theorem equal_diagonal_rows {D Z : Diagram} {k : ℤ}
    (h : ∀ x : ℤ × ℤ, content x = k → (x ∈ D ↔ x ∈ Z)) :
    diagLo D k = diagLo Z k ∧ diagHi D k = diagHi Z k := by
  have he : diagRows D k = diagRows Z k := by
    ext i
    rw [mem_diagRows, mem_diagRows]
    exact h (i, i + k) (by simp [content])
  exact ⟨congrArg (fun S : Finset ℤ => if hn : S.Nonempty then S.min' hn else 0) he,
    congrArg (fun S : Finset ℤ => if hn : S.Nonempty then S.max' hn else 0) he⟩

/-- Both complete closed words at the marked end positions, including their
true exterior flags, agree in the same normalized head windows. -/
theorem normalized_closed_head_words {E Z : Diagram} {w : ℕ}
    (hE : IsConnectedSkew E) (hZ : IsConnectedSkew Z) (hN : span E = span Z)
    (hw : w < span E) (M : AbsoluteHeadWindows E Z w) :
    let D := SkewGluing.normalize E
    let Y := SkewGluing.normalize Z
    let p := (span E : ℤ) - w
    ∀ x : ℤ, 0 ≤ x → x ≤ (w : ℤ) →
      (Xw D x = Xw Y x ∧ Yw D x = Yw Y x) ∧
      (Xw D (p + x) = Xw Y (p + x) ∧ Yw D (p + x) = Yw Y (p + x)) := by
  let D := SkewGluing.normalize E
  let Y := SkewGluing.normalize Z
  let p : ℤ := (span E : ℤ) - w
  change ∀ x : ℤ, 0 ≤ x → x ≤ (w : ℤ) →
    (Xw D x = Xw Y x ∧ Yw D x = Yw Y x) ∧
    (Xw D (p + x) = Xw Y (p + x) ∧ Yw D (p + x) = Yw Y (p + x))
  have hD := isConnectedSkew_normalize hE
  have hY := isConnectedSkew_normalize hZ
  have hDspan : (span D : ℤ) = span E := by
    change (span (SkewGluing.normalize E) : ℤ) = _
    rw [span_normalize]
  have hYspan : (span Y : ℤ) = span E := by
    change (span (SkewGluing.normalize Z) : ℤ) = _
    rw [span_normalize, ← hN]
  have hminD : minContent D = 0 := by
    have h := content_sw hD.2.1
    rw [show sw D = (0, 0) from sw_normalize_eq hE] at h
    simpa [content] using h.symm
  have hminY : minContent Y = 0 := by
    have h := content_sw hY.2.1
    rw [show sw Y = (0, 0) from sw_normalize_eq hZ] at h
    simpa [content] using h.symm
  have hwE : (w : ℤ) < (span E : ℤ) := by exact_mod_cast hw
  have hp : 0 < p := sub_pos.mpr hwE
  have hd (k : ℤ) (hk : 1 ≤ k) (hkn : k < (span E : ℤ))
      (hla : diagLo D (k - 1) = diagLo Y (k - 1) ∧ diagHi D (k - 1) = diagHi Y (k - 1))
      (hlb : diagLo D k = diagLo Y k ∧ diagHi D k = diagHi Y k) :
      Xw D k = Xw Y k ∧ Yw D k = Yw Y k := by
    rw [Xw_of_mem hk (by rwa [hDspan]), Xw_of_mem hk (by rwa [hYspan]),
      Yw_of_mem hk (by rwa [hDspan]), Yw_of_mem hk (by rwa [hYspan])]
    unfold wordA wordB bitA bitB
    rw [hminD, hminY, zero_add, hla.1, hla.2, hlb.1, hlb.2]
    exact ⟨rfl, rfl⟩
  have lo (k : ℤ) (hk : 0 ≤ k) (hkw : k ≤ (w : ℤ)) :
      diagLo D k = diagLo Y k ∧ diagHi D k = diagHi Y k :=
    equal_diagonal_rows fun x hx => M.lower x (by rw [hx]; exact hk) (by rw [hx]; exact hkw)
  have hi (k : ℤ) (hk : (span E : ℤ) - w - 1 ≤ k) (hkw : k ≤ (span E : ℤ) - 1) :
      diagLo D k = diagLo Y k ∧ diagHi D k = diagHi Y k :=
    equal_diagonal_rows fun x hx => M.upper x (by rw [hx]; exact hk) (by rw [hx]; exact hkw)
  intro x hx₀ hx₁
  constructor
  · by_cases h : x = 0
    · simp [h, Xw_zero, Yw_zero]
    exact hd x (by omega) (hx₁.trans_lt hwE)
      (lo _ (by omega) (by omega)) (lo _ hx₀ hx₁)
  · by_cases h : x = (w : ℤ)
    · have hEnd : p + x = (span E : ℤ) := by change (span E : ℤ) - w + x = _; omega
      have hDE : p + x = (span D : ℤ) := hEnd.trans hDspan.symm
      have hYE : p + x = (span Y : ℤ) := hEnd.trans hYspan.symm
      exact ⟨by rw [hDE, Xw_span (span_pos hD), ← hDE, hYE, Xw_span (span_pos hY)],
        by rw [hDE, Yw_span (span_pos hD), ← hDE, hYE, Yw_span (span_pos hY)]⟩
    have hBound : p + x < (span E : ℤ) := by change (span E : ℤ) - w + x < _; omega
    refine hd (p + x) (by omega) hBound (hi _ ?_ (by omega)) (hi _ ?_ (by omega))
    · change (span E : ℤ) - w - 1 ≤ (span E : ℤ) - w + x - 1
      omega
    · change (span E : ℤ) - w - 1 ≤ (span E : ℤ) - w + x
      omega

private theorem same_seat_on_interval {w a A : ℤ} (ha : 0 ≤ a ∧ a ≤ w)
    (h : ∀ x, 0 ≤ x → x ≤ w → seat a x = seat A x) : a = A := by
  have he := h a ha.1 ha.2
  by_contra hne
  simp [seat, hne] at he

private theorem same_two_seats_on_interval {w s t S T : ℤ}
    (hs : 0 ≤ s ∧ s ≤ w) (ht : 0 ≤ t ∧ t ≤ w) (hts : t < s) (hTS : T < S)
    (h : ∀ x, 0 ≤ x → x ≤ w → seat s x + seat t x = seat S x + seat T x) :
    s = S ∧ t = T := by
  have hs' : s = S ∨ s = T := by
    by_contra! he
    have ht' := h s hs.1 hs.2
    simp [seat, hts.ne', he.1, he.2] at ht'
  have ht' : t = S ∨ t = T := by
    by_contra! he
    have hh := h t ht.1 ht.2
    simp [seat, hts.ne, he.1, he.2] at hh
  omega

/-- The actual phases are determined by both complete end comparisons.
There is no assumption that two geometrically admitted marks already have
the same phases. -/
theorem same_phases_of_closed_comparisons {α β : MarkedInner}
    (hα : α.IsLegalNonempty) (hβ : β.IsLegalNonempty) (hcs : α.case = β.case)
    (hp : α.period = β.period) (hw : α.widthZ = β.widthZ)
    {s t S T : ℤ} (hst : α.IsPhases s t) (hST : β.IsPhases S T)
    (hc : ∀ x, 0 ≤ x → x ≤ α.widthZ →
      (Xw α.E x = Xw β.E x ∧ Yw α.E x = Yw β.E x) ∧
      (Xw α.E (α.period + x) = Xw β.E (α.period + x) ∧
        Yw α.E (α.period + x) = Yw β.E (α.period + x))) :
    s = S ∧ t = T := by
  have hs : 0 ≤ s ∧ s ≤ α.widthZ := ⟨by have := hst.1; omega, hst.2.1⟩
  have ht : 0 ≤ t ∧ t ≤ α.widthZ := ⟨hst.2.2.1, hst.2.2.2.1.le⟩
  have compare (x : ℤ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ α.widthZ) :
      upperRowChange α.case s t x = upperRowChange α.case S T x ∧
      upperColChange α.case s t x = upperColChange α.case S T x := by
    obtain ⟨⟨hXL, hYL⟩, hXH, hYH⟩ := hc x hx₀ hx₁
    obtain ⟨hX, hY⟩ := actual_mark_comparison hα hst hx₀ hx₁
    obtain ⟨hX', hY'⟩ := actual_mark_comparison hβ hST hx₀ (hw ▸ hx₁)
    rw [← hp, ← hcs] at hX' hY'
    rw [hXL, hXH] at hX
    rw [hYL, hYH] at hY
    exact ⟨hX.symm.trans hX', hY.symm.trans hY'⟩
  cases hcase : α.case with
  | a => exact ⟨same_seat_on_interval hs (fun x hx₀ hx₁ => by
      simpa only [hcase, upperRowChange] using (compare x hx₀ hx₁).1),
      same_seat_on_interval ht (fun x hx₀ hx₁ => by
        simpa only [hcase, upperColChange, neg_inj] using (compare x hx₀ hx₁).2)⟩
  | b => exact ⟨same_seat_on_interval hs (fun x hx₀ hx₁ => by
      simpa only [hcase, upperColChange, neg_inj] using (compare x hx₀ hx₁).2),
      same_seat_on_interval ht (fun x hx₀ hx₁ => by
        simpa only [hcase, upperRowChange] using (compare x hx₀ hx₁).1)⟩
  | c =>
    have hbc : β.case = .c := hcs.symm.trans hcase
    exact same_two_seats_on_interval hs ht (hα.phases_lt (Or.inl hcase) hst)
      (hβ.phases_lt (Or.inl hbc) hST) (fun x hx₀ hx₁ => by
        simpa only [hcase, upperRowChange] using (compare x hx₀ hx₁).1)
  | d =>
    have hbd : β.case = .d := hcs.symm.trans hcase
    exact same_two_seats_on_interval hs ht (hα.phases_lt (Or.inr hcase) hst)
      (hβ.phases_lt (Or.inr hbd) hST) (fun x hx₀ hx₁ => by
        simpa only [hcase, upperColChange, neg_inj] using (compare x hx₀ hx₁).2)

private theorem equal_port_words {cs : AttachCase} {s t p i j x : ℤ} {D Z : Diagram}
    (h : portDecode cs s t p D i = portDecode cs s t p Z j) :
    (x ∈ holesB cs s t → Xw D (i * p + x) = Xw Z (j * p + x)) ∧
    (x ∈ holesA cs s t → Yw D (i * p + x) = Yw Z (j * p + x)) := by
  cases cs <;> simp only [portDecode, Prod.mk.injEq] at h
  · constructor
    · intro hx
      have hx' : x = s := by simpa [holesB] using hx
      subst x
      exact h.1
    · intro hx
      have hx' : x = t := by simpa [holesA] using hx
      subst x
      exact h.2
  · constructor
    · intro hx
      have hx' : x = t := by simpa [holesB] using hx
      subst x
      have he := h.2
      omega
    · intro hx
      have hx' : x = s := by simpa [holesA] using hx
      subst x
      have he := h.1
      omega
  · constructor
    · intro hx
      have hx' : x = t ∨ x = s := by simpa [holesB] using hx
      rcases hx' with rfl | rfl
      · have he := h.2
        omega
      · exact h.1
    · simp [holesA]
  · constructor
    · simp [holesB]
    · intro hx
      have hx' : x = t ∨ x = s := by simpa [holesA] using hx
      rcases hx' with rfl | rfl
      · exact h.2
      · have he := h.1
        omega

/-- For two actual full marks with the same normalized overlap and phases,
every resident native choice is the same closed row/column board, with no
exception at a port. The two actual outers need only agree at the
corresponding pair of compiled outer bits. -/
theorem shared_native_band_words {α β : MarkedInner} (hα : α.IsLegalNonempty)
    (hβ : β.IsLegalNonempty) (hW : α.W = β.W) (hcs : α.case = β.case)
    (hp : α.period = β.period) (hp₂ : 2 ≤ α.period) {s t : ℤ}
    (ha : α.IsPhases s t) (hb : β.IsPhases s t)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {i j x : ℤ}
    (hi₀ : 0 ≤ i) (hi₁ : i ≤ (span A : ℤ)) (hj₀ : 0 ≤ j) (hj₁ : j ≤ (span B : ℤ))
    (he : Xw A i = Xw B j ∧ Yw A i = Yw B j) (hx₀ : 0 ≤ x) (hx₁ : x ≤ α.widthZ) :
    Xw (α.compose A) (i * α.period + x) = Xw (β.compose B) (j * β.period + x) ∧
      Yw (α.compose A) (i * α.period + x) = Yw (β.compose B) (j * β.period + x) := by
  have hw : α.widthZ = β.widthZ := by
    change (span α.W : ℤ) = (span β.W : ℤ)
    rw [hW]
  have haP := hα.1.compose_ports (Or.inr ⟨hα.2, ha⟩) hA i hi₀ hi₁
  have hbP := hβ.1.compose_ports (Or.inr ⟨hβ.2, hb⟩) hB j hj₀ hj₁
  rw [← hcs, ← hp] at hbP
  rw [he.1, he.2] at haP
  have hports := equal_port_words (x := x) (haP.trans hbP.symm)
  have haN := terminal_native_word_nonport hα ha hp₂ hA hi₀ hi₁ hx₀ hx₁
  have hbN := terminal_native_word_nonport hβ hb (hp ▸ hp₂) hB hj₀ hj₁ hx₀ (hw ▸ hx₁)
  rw [← hW, ← hcs, ← hp] at hbN
  rw [← hp]
  constructor
  · by_cases h : x ∈ holesB α.case s t
    · exact hports.1 h
    · exact (haN.1 h).trans (hbN.1 h).symm
  · by_cases h : x ∈ holesA α.case s t
    · exact hports.2 h
    · exact (haN.2 h).trans (hbN.2 h).symm

/-- Complete closed native bands of two marks agree on matching actual outer
bits. The offsets are those of the original actual grid on each side. -/
def SameNativeMarkBands (α β : MarkedInner) : Prop :=
  ∀ {A B : Diagram}, IsConnectedSkew A → IsConnectedSkew B →
    ∀ {i j x : ℤ}, 0 ≤ i → i ≤ (span A : ℤ) → 0 ≤ j → j ≤ (span B : ℤ) →
      Xw A i = Xw B j ∧ Yw A i = Yw B j → 0 ≤ x → x ≤ α.widthZ →
      Xw (α.compose A) (i * α.period + x) = Xw (β.compose B) (j * β.period + x) ∧
        Yw (α.compose A) (i * α.period + x) = Yw (β.compose B) (j * β.period + x)

/-- The two native alternatives in `a27geometry:shared-heads` are common in
the very frame chosen by `actual_shared_heads_and_mark`. This reads the
actual phases from the complete windows and applies every signed port of
the legal compiler. There is no hypothesis of equal native head templates. -/
theorem actual_carried_native_mark_bands {ω : MarkedInner} (hω : ω.IsLegal)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hS : cellSchur ω.E = cellSchur Z)
    (h₂ : 2 ≤ ω.period) (M : AbsoluteHeadWindows ω.E Z ω.width) :
    let α := ω.translate (-(sw ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, ω.v, ω.case⟩
    let γ := β.translate (sw Z)
    γ.IsLegal → SameNativeMarkBands α β := by
  let α := ω.translate (-(sw ω.E))
  let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, ω.v, ω.case⟩
  let γ := β.translate (sw Z)
  change γ.IsLegal → SameNativeMarkBands α β
  intro hγ
  have hα : α.IsLegal := isLegal_translate _ hω
  have hβ : β.IsLegal := by
    have h := isLegal_translate (-(sw Z)) hγ
    change (MarkedInner.translate (-(sw Z)) (MarkedInner.translate (sw Z) β)).IsLegal at h
    rwa [MarkedInner.translate_translate, neg_add_cancel, MarkedInner.translate_zero] at h
  have hp : α.period = β.period := rfl
  have hp₂ : 2 ≤ α.period := h₂
  have hw : α.widthZ = β.widthZ := rfl
  have hwidth : α.width = ω.width := width_translate _ _
  intro A B hA hB i j x hi₀ hi₁ hj₀ hj₁ hMatch hx₀ hx₁
  by_cases he : α.W = ∅
  · have hα' : α.IsLegalEmpty := ⟨hα, he⟩
    have hβ' : β.IsLegalEmpty := ⟨hβ, he⟩
    have hx : x = 0 := by have := hα'.width_zero; omega
    subst x
    rw [add_zero, add_zero]
    have hc := terminal_empty_native_band_words hα' hA hi₀ hi₁
    have hc' := terminal_empty_native_band_words hβ' hB hj₀ hj₁
    exact ⟨hc.1.trans (hMatch.1.trans hc'.1.symm), hc.2.trans (hMatch.2.trans hc'.2.symm)⟩
  have hne : α.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  have hα' : α.IsLegalNonempty := ⟨hα, hne⟩
  have hβ' : β.IsLegalNonempty := ⟨hβ, hne⟩
  have hSpan : span ω.E = span Z := span_eq_of_cellSchur_eq hω.1.1 hZ hS
  have hSω : (span ω.E : ℤ) = ω.period + (ω.width : ℤ) := hω.1.span_eq
  have hpos := hω.period_pos
  have hwN : ω.width < span ω.E := by
    exact_mod_cast (show (ω.width : ℤ) < (span ω.E : ℤ) by omega)
  have hcmp := normalized_closed_head_words hω.1.1 hZ hSpan hwN M
  have hL : (span ω.E : ℤ) - (ω.width : ℤ) = α.period := by
    change (span ω.E : ℤ) - (ω.width : ℤ) = ω.period
    omega
  have cmp (x : ℤ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ α.widthZ) :
      (Xw α.E x = Xw β.E x ∧ Yw α.E x = Yw β.E x) ∧
      (Xw α.E (α.period + x) = Xw β.E (α.period + x) ∧
        Yw α.E (α.period + x) = Yw β.E (α.period + x)) := by
    change x ≤ (α.width : ℤ) at hx₁
    rw [hwidth] at hx₁
    have h := hcmp x hx₀ hx₁
    change (Xw α.E x = Xw β.E x ∧ Yw α.E x = Yw β.E x) ∧
      (Xw α.E ((span ω.E : ℤ) - ω.width + x) = Xw β.E ((span ω.E : ℤ) - ω.width + x) ∧
        Yw α.E ((span ω.E : ℤ) - ω.width + x) = Yw β.E ((span ω.E : ℤ) - ω.width + x)) at h
    rwa [hL] at h
  obtain ⟨s, t, hst⟩ := hα'.exists_phases
  obtain ⟨S, T, hST⟩ := hβ'.exists_phases
  obtain ⟨hS, hT⟩ := same_phases_of_closed_comparisons hα' hβ' rfl hp hw hst hST cmp
  subst S
  subst T
  exact shared_native_band_words hα' hβ' rfl rfl hp hp₂ hst hST
    hA hB hi₀ hi₁ hj₀ hj₁ hMatch hx₀ hx₁

/-- The opposite native choices are inherited by the actual whole rotation,
with the two flag words exchanged at the true complementary grid. -/
theorem SameNativeMarkBands.rotated {α β : MarkedInner}
    (h : SameNativeMarkBands α β) (hα : α.IsLegal) (hβ : β.IsLegal)
    (hw : α.widthZ = β.widthZ) {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {i j x : ℤ} (hi₀ : 0 ≤ i) (hi₁ : i ≤ (span A : ℤ))
    (hj₀ : 0 ≤ j) (hj₁ : j ≤ (span B : ℤ)) (hx₀ : 0 ≤ x) (hx₁ : x ≤ α.widthZ)
    (hc : Xw A ((span A : ℤ) - i) = Xw B ((span B : ℤ) - j) ∧
      Yw A ((span A : ℤ) - i) = Yw B ((span B : ℤ) - j)) :
    Xw (SkewGluing.rotate (α.compose A)) (i * α.period + x) =
      Xw (SkewGluing.rotate (β.compose B)) (j * β.period + x) ∧
    Yw (SkewGluing.rotate (α.compose A)) (i * α.period + x) =
      Yw (SkewGluing.rotate (β.compose B)) (j * β.period + x) := by
  have ha := terminal_turned_native_band_words hα hA hi₀ hi₁ hx₀ hx₁
  have hb := terminal_turned_native_band_words hβ hB hj₀ hj₁ hx₀ (hw ▸ hx₁)
  dsimp only at ha hb
  have he := h hA hB (i := (span A : ℤ) - i) (j := (span B : ℤ) - j)
    (x := α.widthZ - x) (by omega) (by omega) (by omega) (by omega) hc (by omega) (by omega)
  rw [← hw] at hb
  exact ⟨ha.1.trans (he.2.trans hb.1.symm), ha.2.trans (he.1.trans hb.2.symm)⟩

/-- Literal finite row and column lists at the two actual matching grids.
This is the complete weak-board data, including either retained zero slot. -/
theorem SameNativeMarkBands.flags {α β : MarkedInner} (h : SameNativeMarkBands α β)
    (hw : α.widthZ = β.widthZ) {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {i j : ℤ} (hi₀ : 0 ≤ i) (hi₁ : i ≤ (span A : ℤ))
    (hj₀ : 0 ≤ j) (hj₁ : j ≤ (span B : ℤ)) (hc : Xw A i = Xw B j ∧ Yw A i = Yw B j) :
    terminalClosedRows (α.compose A) (i * α.period) α.widthZ =
      terminalClosedRows (β.compose B) (j * β.period) β.widthZ ∧
    terminalClosedCols (α.compose A) (i * α.period) α.widthZ =
      terminalClosedCols (β.compose B) (j * β.period) β.widthZ := by
  rw [← hw]
  constructor
  · ext x
    simp only [terminalClosedRows, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨hx, (h hA hB hi₀ hi₁ hj₀ hj₁ hc hx.1 hx.2).1.symm.trans he⟩
    · rintro ⟨hx, he⟩
      exact ⟨hx, (h hA hB hi₀ hi₁ hj₀ hj₁ hc hx.1 hx.2).1.trans he⟩
  · ext x
    simp only [terminalClosedCols, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨hx, (h hA hB hi₀ hi₁ hj₀ hj₁ hc hx.1 hx.2).2.symm.trans he⟩
    · rintro ⟨hx, he⟩
      exact ⟨hx, (h hA hB hi₀ hi₁ hj₀ hj₁ hc hx.1 hx.2).2.trans he⟩

/-- The exact `a27geometry:shared-heads` handoff: both actual gauges and both
complete native choices are the original ones in one common child frame.
The proper source chart supplies the period bound for the closed compiler. -/
theorem actual_shared_free_head_geometry {n : ℕ} (hJ : SkewAreaInduction.JointPackage n)
    {F Y : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hF : F.card = n + 1)
    (hY : IsConnectedSkew Y) (hS : cellSchur χ.ω.E = cellSchur Y) :
    ∃ Z, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
      AbsoluteHeadWindows χ.ω.E Z χ.ω.width ∧
      markedHeadGauge χ.ω.E χ.ω.width = markedHeadGauge Z χ.ω.width ∧
      markedHeadGauge (SkewGluing.rotate χ.ω.E) χ.ω.width =
        markedHeadGauge (SkewGluing.rotate Z) χ.ω.width ∧
      let α := χ.ω.translate (-(sw χ.ω.E))
      let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
      let γ := β.translate (sw Z)
      SameNativeMarkBands α β ∧
        γ.IsLegal ∧ γ.E = Z ∧ γ.period = χ.ω.period ∧ γ.width = χ.ω.width ∧
          γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  obtain ⟨Z, hZ, D, hG, hmark⟩ := actual_shared_heads_and_mark hJ hχ hF hY hS
  have hZs : IsConnectedSkew Z ∧ cellSchur χ.ω.E = cellSchur Z := by
    rcases hZ with h | h
    · rw [h]
      exact ⟨hY, hS⟩
    · rw [h, cellSchur_rotate]
      exact ⟨isConnectedSkew_rotate hY, hS⟩
  have hp : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by exact_mod_cast hχ.1.two_le_period
  rw [hχ.1.period_toNat] at hp
  let α := χ.ω.translate (-(sw χ.ω.E))
  let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
  have hBands : SameNativeMarkBands α β :=
    actual_carried_native_mark_bands hχ.1.2.2.2 hZs.1 hZs.2 hp D hmark.1
  refine ⟨Z, hZ, D, marked_head_gauge_eq (fun k hk => (hG k hk).1),
    marked_head_gauge_eq (fun k hk => (hG k hk).2), ?_, hmark⟩
  intro A B hA hB i j x hi₀ hi₁ hj₀ hj₁ hMatch hx₀ hx₁
  exact @hBands A B hA hB i j x hi₀ hi₁ hj₀ hj₁ hMatch hx₀ hx₁

end SkewRestorationBash
