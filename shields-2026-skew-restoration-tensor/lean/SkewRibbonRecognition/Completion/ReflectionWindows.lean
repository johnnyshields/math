-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ReflectionWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ReflectionWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ReflectionWindows.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ReflectionUpper

/-!
# The end windows of a self-reflecting composite

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`: "The first and last `r`-diagonal
windows of `E` are the respective end windows of its actual copies of `J`", with `J = J*`.

* `firstWin`, `lastWin`: the first and last `q` diagonals of a diagram, and their behavior under
  translation and half-turn.
* `firstWin_compose`, `lastWin_compose`: the end windows of `μ.compose V` are translates of the end
  windows of `μ.E` (`IsLegal.compose_first_window`, `IsLegal.compose_last_window`).

Sorry-free.
-/

namespace SkewGluing

/-- The first `q` diagonals of a diagram. -/
def firstWin (D : Diagram) (q : ℤ) : Diagram :=
  D.filter fun x => content x ≤ minContent D + q - 1

/-- The last `q` diagonals of a diagram. -/
def lastWin (D : Diagram) (q : ℤ) : Diagram :=
  D.filter fun x => maxContent D - q + 1 ≤ content x

theorem mem_firstWin {D : Diagram} {q : ℤ} {x : ℤ × ℤ} :
    x ∈ firstWin D q ↔ x ∈ D ∧ content x ≤ minContent D + q - 1 := by
  unfold firstWin; rw [Finset.mem_filter]

theorem mem_lastWin {D : Diagram} {q : ℤ} {x : ℤ × ℤ} :
    x ∈ lastWin D q ↔ x ∈ D ∧ maxContent D - q + 1 ≤ content x := by
  unfold lastWin; rw [Finset.mem_filter]

theorem firstWin_translate {D : Diagram} (hD : D.Nonempty) (p : ℤ × ℤ) (q : ℤ) :
    firstWin (translate p D) q = translate p (firstWin D q) := by
  ext x
  rw [mem_firstWin, mem_translate, mem_translate, mem_firstWin, minContent_translate hD,
    MarkedInner.content_sub]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem lastWin_translate {D : Diagram} (hD : D.Nonempty) (p : ℤ × ℤ) (q : ℤ) :
    lastWin (translate p D) q = translate p (lastWin D q) := by
  ext x
  rw [mem_lastWin, mem_translate, mem_translate, mem_lastWin, maxContent_translate hD,
    MarkedInner.content_sub]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem firstWin_rotate {D : Diagram} (hD : D.Nonempty) (q : ℤ) :
    firstWin (rotate D) q = rotate (lastWin D q) := by
  ext x
  rw [mem_firstWin, mem_rotate, mem_rotate, mem_lastWin, minContent_rotate hD,
    MarkedInner.content_neg_cell]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem lastWin_rotate {D : Diagram} (hD : D.Nonempty) (q : ℤ) :
    lastWin (rotate D) q = rotate (firstWin D q) := by
  ext x
  rw [mem_lastWin, mem_rotate, mem_rotate, mem_firstWin, maxContent_rotate hD,
    MarkedInner.content_neg_cell]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem firstWin_compose {ω : MarkedInner} {D : Diagram} (hω : ω.IsLegal)
    (hD : IsConnectedSkew D) :
    firstWin (ω.compose D) ω.period =
      translate (ω.origin D (sw D)) (firstWin ω.E ω.period) := by
  have h := hω.compose_first_window hD
  ext x
  rw [mem_firstWin, hω.minContent_compose hD, mem_translate, mem_firstWin]
  have hx := Finset.ext_iff.mp h x
  rw [Finset.mem_filter, mem_translate, Finset.mem_filter] at hx
  exact hx

theorem lastWin_compose {ω : MarkedInner} {D : Diagram} (hω : ω.IsLegal)
    (hD : IsConnectedSkew D) :
    lastWin (ω.compose D) ω.period =
      translate (ω.origin D (ne D)) (lastWin ω.E ω.period) := by
  have h := hω.compose_last_window hD
  have hsp := hω.1.span_eq
  have hspan := span_eq_of_isConnectedSkew hω.1.1
  ext x
  rw [mem_lastWin, hω.maxContent_compose hD, mem_translate, mem_lastWin]
  have hx := Finset.ext_iff.mp h x
  rw [Finset.mem_filter, mem_translate, Finset.mem_filter] at hx
  constructor
  · rintro ⟨a, b⟩
    have := hx.mp ⟨a, by omega⟩
    exact ⟨this.1, by omega⟩
  · rintro ⟨a, b⟩
    have := hx.mpr ⟨a, by omega⟩
    exact ⟨this.1, by omega⟩

theorem sw_firstWin {D : Diagram} (hD : IsConnectedSkew D) {q : ℤ} (hq : 1 ≤ q) :
    sw (firstWin D q) = sw D := by
  have hne := hD.2.1
  have hsw : sw D ∈ firstWin D q := by
    rw [mem_firstWin, content_sw hne]
    exact ⟨sw_mem hne, by omega⟩
  have hFne : (firstWin D q).Nonempty := ⟨_, hsw⟩
  have hmem : sw (firstWin D q) ∈ D := (mem_firstWin.mp (sw_mem hFne)).1
  have hle : minContent (firstWin D q) ≤ minContent D := by
    have := minContent_le (content_mem_contents hsw)
    rwa [content_sw hne] at this
  have hge : minContent D ≤ minContent (firstWin D q) := by
    have h1 := content_sw hFne
    have h2 : minContent D ≤ content (sw (firstWin D q)) := by
      have := minContent_le (content_mem_contents hmem)
      exact this
    omega
  exact MarkedInner.eq_sw_of_content hD hmem (by rw [content_sw hFne]; omega)

theorem maxContent_lastWin {D : Diagram} (hD : IsConnectedSkew D) {q : ℤ} (hq : 1 ≤ q) :
    maxContent (lastWin D q) = maxContent D := by
  have hne := hD.2.1
  have hne' : ne D ∈ lastWin D q := by
    rw [mem_lastWin, content_ne hne]
    exact ⟨ne_mem hne, by omega⟩
  have hFne : (lastWin D q).Nonempty := ⟨_, hne'⟩
  apply le_antisymm
  · have h1 := (mem_lastWin.mp (ne_mem hFne)).1
    have h2 := le_maxContent (content_mem_contents h1)
    rw [← content_ne hFne]
    exact h2
  · have := le_maxContent (content_mem_contents hne')
    rwa [content_ne hne] at this

/-- **Equal end windows give the mark-locality windows.**  If the first `q` diagonals of `E` and
`E'` are translates of one diagram `P`, and the last `q` diagonals translates of one diagram `Q`,
then `E` and `E'` satisfy the window hypotheses of
`shields-2026-skew-gluing.tex#lem:gluing-mark-locality` for every width
`w < q`. -/
theorem markWindows_of_windows {E E' P Q : Diagram} {N w : ℕ} {q : ℤ}
    (hE : IsConnectedSkew E) (hE' : IsConnectedSkew E')
    (hsw : sw E = (0, 0)) (hsw' : sw E' = (0, 0))
    (hN : span E = N) (hN' : span E' = N)
    (hw : 1 ≤ w) (hwq : (w : ℤ) + 1 ≤ q) (hw2 : 2 * w < N)
    (hP : P.Nonempty) (hQ : Q.Nonempty) {a b a' b' : ℤ × ℤ}
    (hF : firstWin E q = translate a P) (hF' : firstWin E' q = translate b P)
    (hL : lastWin E q = translate a' Q) (hL' : lastWin E' q = translate b' Q) :
    ∃ τ : ℤ × ℤ, MarkWindows E E' τ N w := by
  have hq1 : (1 : ℤ) ≤ q := by omega
  have hmin : minContent E = 0 := by
    have := content_sw hE.2.1
    rw [hsw] at this
    simpa [content] using this.symm
  have hmin' : minContent E' = 0 := by
    have := content_sw hE'.2.1
    rw [hsw'] at this
    simpa [content] using this.symm
  have hmax : maxContent E = (N : ℤ) - 1 := by
    have := span_eq_of_isConnectedSkew hE
    rw [hN] at this; omega
  have hmax' : maxContent E' = (N : ℤ) - 1 := by
    have := span_eq_of_isConnectedSkew hE'
    rw [hN'] at this; omega
  have hab : a = b := by
    have h1 := sw_firstWin hE hq1
    have h2 := sw_firstWin hE' hq1
    rw [hF, sw_translate hP, hsw] at h1
    rw [hF', sw_translate hP, hsw'] at h2
    have := h1.trans h2.symm
    simpa using this
  subst hab
  have hca : content a' = content b' := by
    have h1 := maxContent_lastWin hE hq1
    have h2 := maxContent_lastWin hE' hq1
    rw [hL, maxContent_translate hQ] at h1
    rw [hL', maxContent_translate hQ] at h2
    omega
  refine ⟨b' - a', ⟨hE, hE', hsw, hsw', hN, hN', hw, hw2, ?_, ?_, ?_⟩⟩
  · intro x h0 h1
    have e1 : x ∈ E ↔ x ∈ firstWin E q := by
      rw [mem_firstWin]; constructor
      · intro h; exact ⟨h, by omega⟩
      · exact fun h => h.1
    have e2 : x ∈ E' ↔ x ∈ firstWin E' q := by
      rw [mem_firstWin]; constructor
      · intro h; exact ⟨h, by omega⟩
      · exact fun h => h.1
    rw [e1, e2, hF, hF']
  · intro x h0 h1
    have e1 : x ∈ E' ↔ x ∈ lastWin E' q := by
      rw [mem_lastWin]; constructor
      · intro h; exact ⟨h, by omega⟩
      · exact fun h => h.1
    have hc : content (x - (b' - a')) = content x := by
      rw [MarkedInner.content_sub, MarkedInner.content_sub]; omega
    rw [e1, hL', mem_translate, mem_translate]
    have e2 : x - (b' - a') ∈ E ↔ x - (b' - a') ∈ lastWin E q := by
      rw [mem_lastWin]; constructor
      · intro h; exact ⟨h, by omega⟩
      · exact fun h => h.1
    rw [e2, hL, mem_translate]
    have : x - (b' - a') - a' = x - b' := by abel
    rw [this]
  · rw [MarkedInner.content_sub]; omega

theorem firstWin_nonempty {D : Diagram} (hD : IsConnectedSkew D) {q : ℤ} (hq : 1 ≤ q) :
    (firstWin D q).Nonempty := by
  refine ⟨sw D, ?_⟩
  rw [mem_firstWin, content_sw hD.2.1]
  exact ⟨sw_mem hD.2.1, by omega⟩

theorem lastWin_nonempty {D : Diagram} (hD : IsConnectedSkew D) {q : ℤ} (hq : 1 ≤ q) :
    (lastWin D q).Nonempty := by
  refine ⟨ne D, ?_⟩
  rw [mem_lastWin, content_ne hD.2.1]
  exact ⟨ne_mem hD.2.1, by omega⟩

end SkewGluing

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **The end windows of a self-rotational landing are exchanged by the half-turn.**  For `E = V ∘_μ J`
with `J` a translate of its half-turn, the first and last `r`-diagonal windows of `E` and of the
normalized half-turn of `E` are translates of the end windows of `J`
(`IsLegal.compose_first_window`, `IsLegal.compose_last_window`), so
`shields-2026-skew-gluing.tex#lem:gluing-mark-locality`
applies to every width `w < r`. -/
theorem reflectionWindows : ReflectionWindows := by
  intro L hRef _ hw1
  obtain ⟨t, ht⟩ := hRef
  have hJ : L.μ.E = translate t (rotate L.μ.E) := by
    have := congrArg MarkedInner.E ht
    rw [← MarkedInner.translate_eq_translateBy, MarkedInner.translate_E,
      MarkedInner.rotate_E] at this
    exact this
  have hrJ : rotate L.μ.E = translate (-t) L.μ.E := by
    calc rotate L.μ.E = translate 0 (rotate L.μ.E) := SkewGluing.translate_zero.symm
      _ = translate (-t) (translate t (rotate L.μ.E)) := by
        rw [SkewGluing.translate_translate]; simp
      _ = translate (-t) L.μ.E := by rw [← hJ]
  have hμ := L.legal
  have hJc : IsConnectedSkew L.μ.E := hμ.1.1
  have hA : IsConnectedSkew L.E := hμ.isConnectedSkew_compose L.connV
  have hr1 : (1 : ℤ) ≤ (L.μ.period : ℤ) := by have := L.w_lt; omega
  have hPne := firstWin_nonempty hJc hr1
  have hQne := lastWin_nonempty hJc hr1
  have hE0c : IsConnectedSkew (SkewGluing.normalize L.E) := isConnectedSkew_normalize hA
  have hRc : IsConnectedSkew (rotate (SkewGluing.normalize L.E)) := isConnectedSkew_rotate hE0c
  have hE0'c : IsConnectedSkew (SkewGluing.normalize (rotate (SkewGluing.normalize L.E))) :=
    isConnectedSkew_normalize hRc
  have hF1 : ∃ a, firstWin (SkewGluing.normalize L.E) L.μ.period =
      translate a (firstWin L.μ.E L.μ.period) := by
    rw [show SkewGluing.normalize L.E = translate (-sw L.E) L.E from rfl,
      firstWin_translate hA.2.1, LandingData.E, firstWin_compose hμ L.connV,
      SkewGluing.translate_translate]
    exact ⟨_, rfl⟩
  have hF3 : ∃ a, lastWin (SkewGluing.normalize L.E) L.μ.period =
      translate a (lastWin L.μ.E L.μ.period) := by
    rw [show SkewGluing.normalize L.E = translate (-sw L.E) L.E from rfl,
      lastWin_translate hA.2.1, LandingData.E, lastWin_compose hμ L.connV,
      SkewGluing.translate_translate]
    exact ⟨_, rfl⟩
  have hrP : rotate (lastWin L.μ.E L.μ.period) = translate (-t) (firstWin L.μ.E L.μ.period) := by
    rw [← firstWin_rotate hJc.2.1, hrJ, firstWin_translate hJc.2.1]
  have hrQ : rotate (firstWin L.μ.E L.μ.period) = translate (-t) (lastWin L.μ.E L.μ.period) := by
    rw [← lastWin_rotate hJc.2.1, hrJ, lastWin_translate hJc.2.1]
  obtain ⟨a, ha⟩ := hF1
  obtain ⟨a', ha'⟩ := hF3
  have hF2 : ∃ b, firstWin (SkewGluing.normalize (rotate (SkewGluing.normalize L.E)))
      L.μ.period = translate b (firstWin L.μ.E L.μ.period) := by
    rw [show SkewGluing.normalize (rotate (SkewGluing.normalize L.E)) =
        translate (-sw (rotate (SkewGluing.normalize L.E))) (rotate (SkewGluing.normalize L.E))
        from rfl,
      firstWin_translate hRc.2.1, firstWin_rotate hE0c.2.1, ha', rotate_translate_eq, hrP,
      SkewGluing.translate_translate, SkewGluing.translate_translate]
    exact ⟨_, rfl⟩
  have hF4 : ∃ b, lastWin (SkewGluing.normalize (rotate (SkewGluing.normalize L.E)))
      L.μ.period = translate b (lastWin L.μ.E L.μ.period) := by
    rw [show SkewGluing.normalize (rotate (SkewGluing.normalize L.E)) =
        translate (-sw (rotate (SkewGluing.normalize L.E))) (rotate (SkewGluing.normalize L.E))
        from rfl,
      lastWin_translate hRc.2.1, lastWin_rotate hE0c.2.1, ha, rotate_translate_eq, hrQ,
      SkewGluing.translate_translate, SkewGluing.translate_translate]
    exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hF2
  obtain ⟨b', hb'⟩ := hF4
  have hspan := landing_span_E_eq L
  have hw_lt := L.w_lt
  have hsv := L.span_ge
  have hwid : (0 : ℤ) ≤ L.μ.width := by positivity
  have hw2 : (2 * L.w : ℤ) < (span L.E : ℤ) := by
    rw [hspan]; nlinarith
  have hw2' : 2 * L.w < span L.E := by exact_mod_cast hw2
  have hN0 : span (SkewGluing.normalize L.E) = span L.E := span_translate _
  have hN1 : span (SkewGluing.normalize (rotate (SkewGluing.normalize L.E))) = span L.E := by
    rw [show SkewGluing.normalize (rotate (SkewGluing.normalize L.E)) =
        translate (-sw (rotate (SkewGluing.normalize L.E))) (rotate (SkewGluing.normalize L.E))
        from rfl, span_translate, span_rotate, hN0]
  have hwq : (L.w : ℤ) + 1 ≤ L.μ.period := by omega
  exact markWindows_of_windows (N := span L.E) (w := L.w) (q := L.μ.period)
    (P := firstWin L.μ.E L.μ.period) (Q := lastWin L.μ.E L.μ.period)
    hE0c hE0'c (sw_normalize_zero hA) (sw_normalize_zero hRc) hN0 hN1
    hw1 hwq hw2' hPne hQne ha hb ha' hb'

end SkewRibbonRecognition
