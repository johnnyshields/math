-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointCrossed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointCrossed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointCrossed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.EndpointPeriodLe
import SkewGluing.EqualPeriods

/-!
# The crossed lower-FULL pairs at the endpoint

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`): "A crossed mixed pair has a fully periodic
word on one side and two distinct returned strings on the other.  Both whole proper strings are in
the displayed ranges; the clean comparison makes each equal its opposite native bit.  One constant
string already makes that outer a line [...].  Since `g ≤ δ`, the identical actual end windows
reconstruct the same unmarked `K`.  If its marks were crossed ordinary, rotation would give the
same-type displacement on this one inner; equal-period mark uniqueness gives the same full mark.
If they were crossed mixed, they would give two incompatible mixed displacements on that same
inner, forbidden by the same full gluing theorem."

Let `χ = (D, ω)` be the lower-FULL chart of `S` and let the chart of `T` carry `ω*`.

* `lowWin_eq_translate`, `highWin_eq_translate`: the first and last `g` diagonals of a diagram are
  translates of the first and last `g` diagonals of its content windows of width `d ≥ g`.  So the
  identical end windows of `S` and `T` give translated first and last `g` diagonals, and
  `IsLegal.exists_translate_of_windows` (`shields-2026-skew-gluing.tex#lem:gluing-local` (3)) gives
  `ω*.E = ω.E + t`
  (`endpoint_crossed_inner`).
* `rotate_translate_eq_self`: a legal mark whose rotation has the same attachment case and a
  translated inner is self-rotational (`IsLegal.displacement_adjacent`, `IsLegal.double_cases`,
  `IsLegal.eq_of_displacement`); a mixed mark is never (`IsLegal.eq_of_isMixed`).
* `endpoint_crossed_mixed_gt`: at `g > δ` a mixed chart of `S` with a crossed chart of `T` makes the
  outer a line.  In type (c) the closed row word of `T` (type (d)) is `g`-periodic, so the shared
  comparison makes every row port of `S` one bit, and the ports of a type-(c) mark read the outer
  row word there; type (d) is the same on the column words.
* `endpointCrossedMixedExclusion`, `endpointCrossedCarried`: the two crossed Props.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison
  SkewRibbonRecognition.Endpoints MarkedInner Finset

/-! ### End windows of diagrams -/

theorem translate_sw_normalize (X : Diagram) :
    SkewGluing.translate (sw X) (SkewGluing.normalize X) = X := by
  unfold SkewGluing.normalize
  rw [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]

theorem minContent_normalize_zero {X : Diagram} (hX : X.Nonempty) :
    minContent (SkewGluing.normalize X) = 0 := by
  unfold SkewGluing.normalize
  rw [minContent_translate hX, content_neg_cell, content_sw hX]; ring

/-- The first `g` diagonals of `X` are a translate of the first `g` diagonals of its content window
`[0, d - 1]`, for `1 ≤ g ≤ d`. -/
theorem lowWin_eq_translate {X : Diagram} (hX : X.Nonempty) {g d : ℤ} (hg : 1 ≤ g) (hgd : g ≤ d) :
    ∃ τ, X.filter (fun x => content x ≤ minContent X + g - 1) =
      SkewGluing.translate τ ((contentWindow X 0 (d - 1)).filter fun x => content x ≤ g - 1) := by
  set X0 := SkewGluing.normalize X with hX0d
  have hX0ne : X0.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    exact ⟨x - sw X, by rw [hX0d]; unfold SkewGluing.normalize; rw [mem_translate]; simpa [sub_eq_add_neg]⟩
  have hmin0 : minContent X0 = 0 := minContent_normalize_zero hX
  have hge : ∀ x ∈ X0, 0 ≤ content x := fun x hx => hmin0 ▸ minContent_le (content_mem_contents hx)
  set PX := X0.filter (fun x => 0 ≤ content x ∧ content x ≤ d - 1) with hPXd
  obtain ⟨i, hi⟩ := mem_contents_iff.mp (hmin0 ▸ minContent_mem hX0ne)
  have hiP : (i, i + 0) ∈ PX := mem_filter.2 ⟨hi, by simp [content]; omega⟩
  have hPXne : PX.Nonempty := ⟨_, hiP⟩
  have hminP : minContent PX = 0 := by
    apply minContent_eq_of (mem_contents_iff.mpr ⟨i, hiP⟩)
    intro k hk
    obtain ⟨j, hj⟩ := mem_contents_iff.mp hk
    have := (mem_filter.1 hj).2.1
    simpa [content] using this
  have hCW : contentWindow X 0 (d - 1) = SkewGluing.normalize PX := rfl
  have e1 := translate_filter_content_le (sw X) X0 (g - 1)
  rw [translate_sw_normalize, content_sw hX] at e1
  have e2 : X0.filter (fun x => content x ≤ g - 1) = PX.filter (fun x => content x ≤ g - 1) := by
    ext x
    simp only [hPXd, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hge x h1, by omega⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  have e3 := translate_filter_content_le (sw PX) (SkewGluing.normalize PX) (g - 1)
  rw [translate_sw_normalize, content_sw hPXne, hminP, add_zero] at e3
  refine ⟨sw X + sw PX, ?_⟩
  rw [hCW, ← SkewGluing.translate_translate, e3, ← e2, e1]
  congr 1; ext x; constructor <;> intro h <;> omega

/-- The last `g` diagonals of a connected `X` of span `N + d` are a translate of the last `g`
diagonals of its content window `[N, N + d - 1]`, for `1 ≤ g ≤ d`. -/
theorem highWin_eq_translate {X : Diagram} (hX : IsConnectedSkew X) {N g d : ℤ} (hN : 0 ≤ N)
    (hspan : (span X : ℤ) = N + d) (hg : 1 ≤ g) (hgd : g ≤ d) :
    ∃ τ, X.filter (fun x => maxContent X - g + 1 ≤ content x) =
      SkewGluing.translate τ ((contentWindow X N (N + d - 1)).filter fun x => d - g ≤ content x) := by
  have hXne := hX.2.1
  set X0 := SkewGluing.normalize X with hX0d
  have hX0c : IsConnectedSkew X0 := isConnectedSkew_normalize hX
  have hmin0 : minContent X0 = 0 := minContent_normalize_zero hXne
  have hmax0 : maxContent X0 = N + d - 1 := by
    rw [hX0d, MarkedInner.maxContent_normalize hX, hspan]
  have hle : ∀ x ∈ X0, content x ≤ N + d - 1 :=
    fun x hx => hmax0 ▸ le_maxContent (content_mem_contents hx)
  set PX := X0.filter (fun x => N ≤ content x ∧ content x ≤ N + d - 1) with hPXd
  have hNmem : N ∈ contents X0 :=
    (hasDiagonalShape_of_isConnectedSkew hX0c).mem_contents_iff.mpr ⟨by omega, by omega⟩
  obtain ⟨i, hi⟩ := mem_contents_iff.mp hNmem
  have hiP : (i, i + N) ∈ PX := mem_filter.2 ⟨hi, by simp [content]; omega⟩
  have hPXne : PX.Nonempty := ⟨_, hiP⟩
  have hminP : minContent PX = N := by
    apply minContent_eq_of (mem_contents_iff.mpr ⟨i, hiP⟩)
    intro k hk
    obtain ⟨j, hj⟩ := mem_contents_iff.mp hk
    have := (mem_filter.1 hj).2.1
    simpa [content] using this
  have hCW : contentWindow X N (N + d - 1) = SkewGluing.normalize PX := rfl
  have hmaxX : maxContent X = N + d - 1 + content (sw X) := by
    conv_lhs => rw [← translate_sw_normalize X]
    rw [maxContent_translate hX0c.2.1, hmax0]
  have e1 := translate_filter_content_ge (sw X) X0 (N + d - g)
  rw [translate_sw_normalize] at e1
  have e2 : X0.filter (fun x => N + d - g ≤ content x) =
      PX.filter (fun x => N + d - g ≤ content x) := by
    ext x
    simp only [hPXd, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega, hle x h1⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  have e3 := translate_filter_content_ge (sw PX) (SkewGluing.normalize PX) (d - g)
  rw [translate_sw_normalize, content_sw hPXne, hminP] at e3
  refine ⟨sw X + sw PX, ?_⟩
  rw [hCW, ← SkewGluing.translate_translate, e3]
  rw [show d - g + N = N + d - g by ring, ← e2, e1, hmaxX]
  congr 1; ext x; constructor <;> intro h <;> omega

theorem lowWin_translate {P : Diagram} (hP : P.Nonempty) (u : ℤ × ℤ) (g : ℤ) :
    (SkewGluing.translate u P).filter (fun x => content x ≤ minContent (SkewGluing.translate u P) +
      g - 1) = SkewGluing.translate u (P.filter fun x => content x ≤ minContent P + g - 1) := by
  rw [translate_filter_content_le, minContent_translate hP]
  congr 1; ext x; constructor <;> intro h <;> omega

theorem highWin_translate {P : Diagram} (hP : P.Nonempty) (u : ℤ × ℤ) (g : ℤ) :
    (SkewGluing.translate u P).filter (fun x => maxContent (SkewGluing.translate u P) - g + 1 ≤
      content x) = SkewGluing.translate u (P.filter fun x => maxContent P - g + 1 ≤ content x) := by
  rw [translate_filter_content_ge, maxContent_translate hP]
  congr 1; ext x; constructor <;> intro h <;> omega

/-! ### Mark uniqueness under rotation -/

theorem MarkedInner.ext_fields {ω ω' : MarkedInner} (hE : ω'.E = ω.E) (hW : ω'.W = ω.W)
    (hv : ω'.v = ω.v) (hc : ω'.case = ω.case) : ω' = ω := by
  cases ω; cases ω'; simp_all

/-- **Equal-period mark uniqueness under rotation.**  If the rotated mark has the same attachment
case and its inner is a translate `ω.E + t` of `ω.E`, then `ω* - t = ω`. -/
theorem rotate_translate_eq_self {ω : MarkedInner} (hω : ω.IsLegal) (hc : ω.rotate.case = ω.case)
    {t : ℤ × ℤ} (hE : ω.rotate.E = SkewGluing.translate t ω.E) : ω.rotate.translate (-t) = ω := by
  set ω'' := ω.rotate.translate (-t) with hω''
  have h'' : ω''.IsLegal := isLegal_translate _ (isLegal_rotate hω)
  have hE'' : ω''.E = ω.E := by
    rw [hω'', translate_E, hE, SkewGluing.translate_translate, neg_add_cancel,
      SkewGluing.translate_zero]
  have hw'' : ω''.width = ω.width := by rw [hω'', width_translate, width_rotate]
  have hc'' : ω''.case = ω.case := by rw [hω'', translate_case, hc]
  by_cases hW : ω.W = ∅
  · have hW'' : ω''.W = ∅ := by
      rw [hω'', translate_W, rotate_W_empty hW]; rfl
    have m := IsLegalEmpty.isEmptyMark ⟨hω, hW⟩
    have m'' := IsLegalEmpty.isEmptyMark ⟨h'', hW''⟩
    refine MarkedInner.ext_fields hE'' (by rw [hW'', hW]) ?_ hc''
    rw [m''.2.1, m.2.1, hE'']
  · have hWn : ω.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    have hW'' : ω''.W.Nonempty := by
      rw [hω'', translate_W]; exact (rotate_W_nonempty hWn).image _
    rcases hω.displacement_adjacent h'' hWn hW'' hE'' hw'' with a | a | a
    · exact hω.eq_of_displacement h'' hWn hW'' hE'' a
    · obtain ⟨c1, c2⟩ := hω.double_cases h'' hWn hW'' hE'' hw'' a
      rw [hc'', c1] at c2; exact absurd c2 (by decide)
    · obtain ⟨c1, c2⟩ := h''.double_cases hω hW'' hWn hE''.symm hw''.symm a
      rw [hc'', c2] at c1; exact absurd c1 (by decide)

/-- A legal mixed mark is never self-rotational with a translated inner. -/
theorem not_rotate_inner_of_mixed {ω : MarkedInner} (hω : ω.IsLegal) (hmix : ω.case.IsMixed)
    {t : ℤ × ℤ} (hE : ω.rotate.E = SkewGluing.translate t ω.E) : False := by
  set ω'' := ω.rotate.translate (-t) with hω''
  have h'' : ω''.IsLegal := isLegal_translate _ (isLegal_rotate hω)
  have hE'' : ω''.E = ω.E := by
    rw [hω'', translate_E, hE, SkewGluing.translate_translate, neg_add_cancel,
      SkewGluing.translate_zero]
  have hw'' : ω''.width = ω.width := by rw [hω'', width_translate, width_rotate]
  have hWn := nonempty_of_mixed' hω hmix
  have hW'' : ω''.W.Nonempty := by
    rw [hω'', translate_W]; exact (rotate_W_nonempty hWn).image _
  have e := hω.eq_of_isMixed h'' hWn hW'' hE'' hw'' hmix
  have hc := congrArg MarkedInner.case e
  rw [hω'', translate_case, rotate_case] at hc
  rcases hmix with h | h <;> rw [h] at hc <;> exact absurd hc (by decide)

/-! ### The same unmarked inner at `g ≤ δ` -/

theorem translate_shuffle {A B C : Diagram} {a b c d : ℤ × ℤ}
    (h1 : SkewGluing.translate a A = SkewGluing.translate b C)
    (h2 : SkewGluing.translate c B = SkewGluing.translate d C) :
    SkewGluing.translate (-c + d + (-b + a)) A = B := by
  have hC : C = SkewGluing.translate (-b + a) A := by
    rw [← SkewGluing.translate_translate, h1, translate_neg_translate_cancel]
  have hB : B = SkewGluing.translate (-c + d) C := by
    rw [← SkewGluing.translate_translate, ← h2, translate_neg_translate_cancel]
  rw [hB, hC, SkewGluing.translate_translate]

/-- **`ge:endpoint-splice`, the identical end windows.**  At `g ≤ δ` a chart of `T` through `ω*` has
the inner of the chart of `S` up to translation. -/
theorem endpoint_crossed_inner {L : LandingData} {n : ℕ} {χ : Chart}
    (ctx : EndpointLowerChart L n χ) (hle : χ.period ≤ L.δ) {A' : Diagram}
    (hA' : IsConnectedSkew A') (hT : (Chart.mk A' χ.ω.rotate).IsChartOf (childT L)) :
    ∃ t, χ.ω.rotate.E = SkewGluing.translate t χ.ω.E := by
  obtain ⟨hy, hph, -, -, hχ, -⟩ := ctx
  obtain ⟨hSc, hspS, -, -, -⟩ := childS_words L n hy hph
  obtain ⟨hTc, hspT, -, -, -⟩ := childT_words L n hy hph
  obtain ⟨-, wS0, wT0, wSN, wTN, -⟩ := (hph hy).2
  have hχp : χ.IsProperLegal := hχ.1
  have hω : χ.ω.IsLegal := hχp.2.2.2
  have hg1 : 1 ≤ χ.ω.period := hω.period_pos
  have hle' : χ.ω.period ≤ L.δ := hle
  obtain ⟨u, hu⟩ := hχ.2.1
  obtain ⟨u', hu'⟩ := hT
  change childS L = SkewGluing.translate u (χ.ω.compose χ.D) at hu
  change childT L = SkewGluing.translate u' (χ.ω.rotate.compose A') at hu'
  have hP : (χ.ω.compose χ.D).Nonempty := (hω.isConnectedSkew_compose hχp.1).2.1
  have hP' : (χ.ω.rotate.compose A').Nonempty :=
    ((isLegal_rotate hω).isConnectedSkew_compose hA').2.1
  have hN0 : (0 : ℤ) ≤ (span L.μ.E : ℤ) := Int.natCast_nonneg _
  have hCW0 : contentWindow (childS L) 0 (L.δ - 1) = contentWindow (childT L) 0 (L.δ - 1) := by
    unfold childS childT; rw [wS0, wT0]
  have hCWN : contentWindow (childS L) (span L.μ.E : ℤ) ((span L.μ.E : ℤ) + L.δ - 1) =
      contentWindow (childT L) (span L.μ.E : ℤ) ((span L.μ.E : ℤ) + L.δ - 1) := by
    unfold childS childT; rw [wSN, wTN]
  obtain ⟨τS, eS⟩ := lowWin_eq_translate hSc.2.1 hg1 hle'
  obtain ⟨τT, eT⟩ := lowWin_eq_translate hTc.2.1 hg1 hle'
  obtain ⟨σS, fS⟩ := highWin_eq_translate hSc hN0 (by rw [hspS]; ring) hg1 hle'
  obtain ⟨σT, fT⟩ := highWin_eq_translate hTc hN0 (by rw [hspT]; ring) hg1 hle'
  rw [hCW0] at eS
  rw [hCWN] at fS
  have lS := lowWin_translate hP u χ.ω.period
  have lT := lowWin_translate hP' u' χ.ω.period
  have kS := highWin_translate hP u χ.ω.period
  have kT := highWin_translate hP' u' χ.ω.period
  rw [← hu] at lS kS
  rw [← hu'] at lT kT
  exact hω.exists_translate_of_windows (isLegal_rotate hω) hχp.1 hA' (period_rotate _)
    (width_rotate _) (translate_shuffle (lS.symm.trans eS) (lT.symm.trans eT))
    (translate_shuffle (kS.symm.trans fS) (kT.symm.trans fT))

/-- **`EndpointCrossedCarried`.**  At `g ≤ δ` the crossed chart of `T` has the inner of the chart of
`S`; an ordinary or EMPTY mark keeps its case under rotation, so equal-period mark uniqueness makes
the rotated mark a translate of `ω`, and the chart of `T` carries `ω`. -/
theorem endpointCrossedCarried (L : LandingData) (n : ℕ) : EndpointCrossedCarried L n := by
  intro χ ctx _ hmix hle A' hA' hA'2 hQ hT
  have hω : χ.ω.IsLegal := ctx.2.2.2.2.1.1.2.2.2
  obtain ⟨t, ht⟩ := endpoint_crossed_inner ctx hle hA' hT
  have hc : χ.ω.rotate.case = χ.ω.case := by
    rw [rotate_case]
    rcases h : χ.ω.case with _ | _ | _ | _
    · rfl
    · rfl
    · exact absurd (by rw [h]; exact Or.inl rfl) hmix
    · exact absurd (by rw [h]; exact Or.inr rfl) hmix
  have e := rotate_translate_eq_self hω hc ht
  obtain ⟨u, hu⟩ := hT
  refine ⟨A', hA', hA'2, hQ, u + t, ?_⟩
  change childT L = SkewGluing.translate (u + t) (χ.ω.compose A')
  change childT L = SkewGluing.translate u (χ.ω.rotate.compose A') at hu
  conv_rhs => rw [← e]
  rw [MarkedInner.compose_translate, SkewGluing.translate_translate, hu]
  congr 1; abel

/-! ### The crossed mixed pair -/

/-- The ports of a proper legal mixed chart read the outer: in type (c) the closed row word of the
parent at `j g + s` is the row word of the outer, in type (d) the closed column word at `j g + t`
is its column word. -/
theorem mixed_port_closed {ω : MarkedInner} {A F : Diagram} (hχ : (Chart.mk A ω).IsProperLegal)
    (hF : (Chart.mk A ω).IsChartOf F) {s t : ℤ} (hph : ω.IsPhases s t) {j : ℕ} (hj : j ≤ span A) :
    (ω.case = .c → closedX F (j * ω.period.toNat + s.toNat) = closedX A j) ∧
      (ω.case = .d → closedY F (j * ω.period.toNat + t.toNat) = closedY A j) := by
  have hω : ω.IsLegal := hχ.2.2.2
  have hA : IsConnectedSkew A := hχ.1
  have hW : ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hW
    have := width_pos_of_phases hph; rw [width_zero_of_empty hW] at this; omega
  have hPc : IsConnectedSkew (ω.compose A) := hω.isConnectedSkew_compose hA
  have hgc : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.period_toNat_cast
  have hN : (span (ω.compose A) : ℤ) = (span A : ℤ) * ω.period + ω.widthZ := span_compose hA hω
  have hwq : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hs1 := hph.1; have hs2 := hph.2.1; have ht0 := hph.2.2.1; have ht1 := hph.2.2.2.1
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have h0 : 0 ≤ ω.period := by have := hω.period_pos; omega
  have hjA : (j : ℤ) * ω.period ≤ (span A : ℤ) * ω.period :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h0
  obtain ⟨v, rfl⟩ := hF
  have hports := hω.compose_ports (Or.inr ⟨hW, hph⟩) hA j (by positivity) (by exact_mod_cast hj)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hpos : j * ω.period.toNat + s.toNat ≤ span (ω.compose A) := by
      have : ((j * ω.period.toNat + s.toNat : ℕ) : ℤ) ≤ span (ω.compose A) := by
        push_cast; rw [hgc, hN, Int.toNat_of_nonneg (by omega)]; omega
      exact_mod_cast this
    change closedX (SkewGluing.translate v (ω.compose A)) _ = _
    rw [closedX_translate hPc v hpos, ← Xw_natCast, ← Xw_natCast]
    rw [hc] at hports
    simp only [portDecode, Prod.mk.injEq] at hports
    rw [← hports.1]
    congr 1; push_cast; rw [hgc, Int.toNat_of_nonneg (by omega)]
  · have hpos : j * ω.period.toNat + t.toNat ≤ span (ω.compose A) := by
      have : ((j * ω.period.toNat + t.toNat : ℕ) : ℤ) ≤ span (ω.compose A) := by
        push_cast; rw [hgc, hN, Int.toNat_of_nonneg ht0]; omega
      exact_mod_cast this
    change closedY (SkewGluing.translate v (ω.compose A)) _ = _
    rw [closedY_translate hPc v hpos, ← Yw_natCast, ← Yw_natCast]
    rw [hc] at hports
    simp only [portDecode, Prod.mk.injEq] at hports
    rw [← hports.2]
    congr 1; push_cast; rw [hgc, Int.toNat_of_nonneg ht0]

/-- **`ge:endpoint-splice`, a crossed mixed pair at `g > δ`.**  The returned word of `T` is fully
periodic; the shared comparison makes every proper port of `S` one bit, and the outer is a line. -/
theorem endpoint_crossed_mixed_gt {L : LandingData} {n : ℕ} {χ : Chart}
    (ctx : EndpointLowerChart L n χ) (hmix : χ.ω.case.IsMixed) (hgt : L.δ < χ.period)
    {A' : Diagram} (hA' : IsConnectedSkew A') (hA'2 : 2 ≤ A'.card)
    (hT : (Chart.mk A' χ.ω.rotate).IsChartOf (childT L)) : LineOuter χ.D := by
  obtain ⟨hy, hph, -, -, hχ, -⟩ := ctx
  obtain ⟨hSc, hspS, hSJ, -, -⟩ := childS_words L n hy hph
  obtain ⟨hTc, hspT, hTJ, -, -⟩ := childT_words L n hy hph
  obtain ⟨-, hδ0, -, -⟩ := hy.shiftNat_eq
  have hχp : χ.IsProperLegal := hχ.1
  have hω : χ.ω.IsLegal := hχp.2.2.2
  have hχS : (Chart.mk χ.D χ.ω).IsChartOf (childS L) := hχ.2.1
  have hχT : (Chart.mk A' χ.ω.rotate).IsProperLegal := by
    refine ⟨hA', hA'2, ?_, MarkedInner.isLegal_rotate hω⟩
    change 2 ≤ (SkewGluing.rotate χ.ω.E).card
    rw [SkewGluing.rotate, Finset.card_image_of_injective _ neg_injective]
    exact hχp.2.2.1
  have hWn := nonempty_of_mixed' hω hmix
  obtain ⟨s, t, hphs⟩ := (show χ.ω.IsLegalNonempty from ⟨hω, hWn⟩).exists_phases
  have hs1 := hphs.1; have hs2 := hphs.2.1; have ht0 := hphs.2.2.1; have ht1 := hphs.2.2.2.1
  have hwz : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
  set N : ℕ := span L.μ.E with hNdef
  set δN : ℕ := L.δ.toNat with hδN
  have hδc : (δN : ℤ) = L.δ := Int.toNat_of_nonneg hδ0.le
  set g : ℕ := χ.ω.period.toNat with hgdef
  have hgc : ((g : ℕ) : ℤ) = χ.ω.period := hω.period_toNat_cast
  have hgδ : δN < g := by
    have : (δN : ℤ) < g := by rw [hgc, hδc]; exact hgt
    exact_mod_cast this
  have hwg : χ.ω.width < g := by
    have : (χ.ω.width : ℤ) < g := by rw [hgc]; exact hω.2.2.1.2
    exact_mod_cast this
  set m := span χ.D with hm
  set a := χ.ω.width with ha
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hχp.1 hχp.2.1
  have hH : span (childS L) = δN + N := by have := hspS; omega
  have hHT : span (childT L) = δN + N := by have := hspT; omega
  have hNS : span (childS L) = m * g + a := by
    have := span_compose hχp.1 hω
    obtain ⟨v, hv⟩ := hχS
    change childS L = SkewGluing.translate v (χ.ω.compose χ.D) at hv
    have e : (span (childS L) : ℤ) = (m : ℤ) * χ.ω.period + χ.ω.widthZ := by
      rw [hv, span_translate]; exact this
    rw [← hgc, hwz] at e
    exact_mod_cast e
  have hHm : δN + N = m * g + a := by rw [← hH]; exact hNS
  have hsN : s.toNat ≤ a := by omega
  have htN : t.toNat < a := by omega
  have hδpos : 0 < δN := by omega
  have h2g : 2 * g ≤ m * g := Nat.mul_le_mul_right g hm2
  rcases hmix with hcc | hcd
  · -- type (c): `T` is type (d), its row word is periodic
    have hcdT : (Chart.mk A' χ.ω.rotate).ω.case = .d := by
      change χ.ω.rotate.case = .d; rw [rotate_case, hcc]; rfl
    obtain ⟨-, perT⟩ := closedX_periodic_d hχT hcdT hT
    change ∀ x, x + χ.ω.rotate.period.toNat ≤ span (childT L) → _ at perT
    rw [period_rotate] at perT
    have perT' : ∀ k x, x + k * g ≤ span (childT L) →
        closedX (childT L) (x + k * g) = closedX (childT L) x := by
      intro k
      induction k with
      | zero => intro x _; simp
      | succ k ih =>
        intro x hx
        rw [Nat.add_mul, one_mul] at hx
        rw [show x + (k + 1) * g = x + k * g + g by ring, perT _ (by omega), ih x (by omega)]
    set b := closedX (childS L) (g + s.toNat) with hbdef
    have hbin : b = 0 ∨ b = 1 := closedX_binary hSc _ (by omega)
    have hall : ∀ j ∈ Ico 1 m, closedX χ.D j = b := by
      intro j hj
      obtain ⟨hj1, hjm⟩ := mem_Ico.1 hj
      have h1 : 1 * g ≤ j * g := Nat.mul_le_mul_right g hj1
      have h2 : (j + 1) * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
      rw [Nat.add_mul, one_mul] at h2
      have hp := (mixed_port_closed hχp hχS hphs (j := j) (by omega)).1 hcc
      rw [← hgdef] at hp
      rw [← hp]
      have shared : ∀ x : ℕ, 0 < x → x < N →
          closedX (childS L) x = closedX (childT L) (x + δN) := by
        intro x h0 h1
        rw [closedX_interior h0 (by omega), closedX_interior (by omega) (by omega)]
        have e1 := (hSJ (x : ℤ) (by omega) (by omega)).2
        have e2 := (hTJ (x : ℤ) (by omega) (by omega)).2
        have e3 : ((x + δN : ℕ) : ℤ) = (x : ℤ) + L.δ := by push_cast; omega
        rw [e1, e3, ← e2]
      rw [hbdef, shared _ (by omega) (by omega), shared _ (by omega) (by omega)]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_mul, one_mul] at h2 ⊢
      have e1 := perT' j' (g + s.toNat + δN) (by rw [hHT]; omega)
      rw [← e1]
      congr 1
      ring
    exact line_of_const hχp.1 hm2 hbin (Or.inl hall)
  · -- type (d): `T` is type (c), its column word is periodic
    have hccT : (Chart.mk A' χ.ω.rotate).ω.case = .c := by
      change χ.ω.rotate.case = .c; rw [rotate_case, hcd]; rfl
    obtain ⟨-, perT⟩ := closedY_periodic_c hχT hccT hT hTc
    change ∀ y, y + χ.ω.rotate.period.toNat ≤ span (childT L) → _ at perT
    rw [period_rotate] at perT
    have perT' : ∀ k x, x + k * g ≤ span (childT L) →
        closedY (childT L) (x + k * g) = closedY (childT L) x := by
      intro k
      induction k with
      | zero => intro x _; simp
      | succ k ih =>
        intro x hx
        rw [Nat.add_mul, one_mul] at hx
        rw [show x + (k + 1) * g = x + k * g + g by ring, perT _ (by omega), ih x (by omega)]
    set b := closedY (childS L) (g + t.toNat) with hbdef
    have hbin : b = 0 ∨ b = 1 := closedY_binary hSc _ (by omega)
    have hall : ∀ j ∈ Ico 1 m, closedY χ.D j = b := by
      intro j hj
      obtain ⟨hj1, hjm⟩ := mem_Ico.1 hj
      have h1 : 1 * g ≤ j * g := Nat.mul_le_mul_right g hj1
      have h2 : (j + 1) * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
      rw [Nat.add_mul, one_mul] at h2
      have hp := (mixed_port_closed hχp hχS hphs (j := j) (by omega)).2 hcd
      rw [← hgdef] at hp
      rw [← hp]
      have shared : ∀ x : ℕ, 0 < x → x < N →
          closedY (childS L) x = closedY (childT L) (x + δN) := by
        intro x h0 h1
        rw [closedY_interior h0 (by omega), closedY_interior (by omega) (by omega)]
        have e1 := (hSJ (x : ℤ) (by omega) (by omega)).1
        have e2 := (hTJ (x : ℤ) (by omega) (by omega)).1
        have e3 : ((x + δN : ℕ) : ℤ) = (x : ℤ) + L.δ := by push_cast; omega
        rw [e1, e3, ← e2]
      rw [hbdef, shared _ (by omega) (by omega), shared _ (by omega) (by omega)]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_mul, one_mul] at h2 ⊢
      have e1 := perT' j' (g + t.toNat + δN) (by rw [hHT]; omega)
      rw [← e1]
      congr 1
      ring
    exact line_of_const hχp.1 hm2 hbin (Or.inr hall)

/-- **`EndpointCrossedMixedExclusion`.**  At `g > δ` a crossed mixed pair makes the outer a line; at
`g ≤ δ` the identical end windows give the rotated mark the same inner, which a mixed mark forbids. -/
theorem endpointCrossedMixedExclusion (L : LandingData) (n : ℕ) :
    EndpointCrossedMixedExclusion L n := by
  intro χ ctx hnl hmix A' hA' hA'2 _ hT
  rcases le_or_gt χ.period L.δ with hle | hgt
  · obtain ⟨t, ht⟩ := endpoint_crossed_inner ctx hle hA' hT
    exact not_rotate_inner_of_mixed ctx.2.2.2.2.1.1.2.2.2 hmix ht
  · exact hnl (endpoint_crossed_mixed_gt ctx hmix hgt hA' hA'2 hT)

/-- **`ge:endpoint-splice`**, with every step between lower FULL and the restriction proved. -/
theorem endpoint_splice_proved (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n) :
    EndpointSpliceConclusion L :=
  endpoint_splice_dvd L n hy hph hJ (endpointCrossedMixedExclusion L n) (endpointPeriodLe L n)
    (endpointCrossedCarried L n)

end SkewRibbonRecognition
