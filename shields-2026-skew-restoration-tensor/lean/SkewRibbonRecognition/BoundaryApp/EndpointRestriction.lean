-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointRestriction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointRestriction.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointRestriction.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.EndpointRowCap
import SkewGluing.OrdinaryFold.Realize
import SkewGluing.OrdinaryFold.Empty

/-!
# The restriction chart `ge:eq:endpoint-restriction`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`, the paragraph ending in
`ge:eq:endpoint-restriction`).

A proper legal chart of the strict child `S = D ◁ J` of period `g ∣ δ`, in the original
`00`-seam frame (type (a) with phases `(a, 0)`, or EMPTY), restricts to an actual proper chart
`J = A_J ∘_κ K` of the same inner and period, again in that frame (`endpoint_restriction`).  The
words of `J` are those of `S` below `N`; with `N = j g + a` they satisfy `SlotWords` (or
`EmptyWords` at `a = 0`), with the zero-filled native words of `K` as generic bits.  The cap and
pinch conditions at the far end of `J` are the
paper's coarse seam computation: the source singleton at `N - 1` and the zero seam at `N` give
`H_S(j g) = H_S(j g - 1) = 1` and `A_S(j g) = 0` (the crossing span `S_j = 1` with
`A_j = B_j = 0`), and the full block ending at the seam gives `H_S(N - g) = 1`.

`exists_root_phases` is `SlotWords.exists_root` with the phases of the realized mark recorded.

`endpointRestrictionProducer_of_steps` reduces `EndpointRestrictionProducer` to the steps before
the restriction: the exclusion of a line outer (`EndpointNonline`), of carried mixed roots
(`EndpointMixedExclusion`), `g ≤ δ` (`EndpointPeriodLe`), `g ∣ δ` (`EndpointPeriodDvd`), and the
original `00`-seam frame (`EndpointFrameOf`).

Sorry-free.
-/

namespace SkewRibbonRecognition

namespace EndpointRoot

open SkewGluing SkewGluing.OrdinaryFold SkewGluing.OrdinaryDrift

variable {A B A0 B0 : ℕ → ℤ} {N g M wg τ σ : ℕ}

/-- `SlotWords.exists_root`, with the phases `(σ, τ)` of the realized mark. -/
theorem exists_root_phases (h : SlotWords A B A0 B0 N g M wg τ σ) {F : Diagram}
    (hF : IsConnectedSkew F) (hspF : span F = N)
    (hFA : ∀ k : ℕ, 1 ≤ k → k < N → wordA F k = A k)
    (hFB : ∀ k : ℕ, 1 ≤ k → k < N → wordB F k = B k) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = g ∧ χ.ω.case = .a ∧
      χ.ω.W.Nonempty ∧ χ.ω.width = wg ∧ χ.ω.IsPhases σ τ := by
  have hN := h.N_eq
  have hM2 := h.M_ge
  have hwg := h.wg_lt
  have hwg1 := h.wg_pos
  have hτ := h.τ_lt
  have hσ := h.σ_le
  have hσ1 := h.σ_pos
  have hg2 : 2 ≤ g := by omega
  set AG := innerA A0 g τ with hAG
  set BG := innerB B0 g wg σ with hBG
  have hbd := h.isBitData_inner
  have hsw : heightWord AG BG wg = 1 := by
    rw [h.height_first hwg]; exact h.pinch_wg
  have hsq : heightWord AG BG (g - 1) = 1 := by
    rw [h.height_first (by omega)]; exact h.pinch_g
  have hpos : ∀ r, r < wg → 1 + (if σ ≤ r then 1 else 0) ≤ heightWord AG BG r := by
    intro r hr
    rw [h.height_first (by omega)]
    exact h.pos r hr
  have sg := slotGeom_of_generic hwg1 hwg hτ hσ1 hσ h.delta h.rho hbd hsw hsq hpos h.A_wg h.B_zero
  set v₁ := A0 τ - ∑ j ∈ Finset.range g, A0 j with hv₁
  set Gd := fromBits (g + wg) AG BG with hGd
  have hG : DiagSet Gd 0 ((g : ℤ) + wg - 1) (loZ AG) (loZ BG) := by
    have := diagSet_fromBits hbd
    have e1 : ((g + wg : ℕ) : ℤ) - 1 = (g : ℤ) + wg - 1 := by push_cast; ring
    rw [e1] at this
    exact this
  set ω := SlotGeom.mark Gd (g : ℤ) (wg : ℤ) (σ : ℤ) v₁ (loZ BG) with hω
  have hleg : ω.IsLegal := SlotGeom.mark_isLegal hG sg
  have hnon : ω.W.Nonempty := SlotGeom.mark_nonempty hG sg
  have hmf : MarkFacts ω AG BG g wg τ σ := by
    refine ⟨⟨hleg, hnon⟩, rfl, SlotGeom.mark_phases hG sg, SlotGeom.mark_period, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact SlotGeom.mark_width hG sg
    · exact hG.minContent_eq sg.shape
    · intro a ha
      have := SlotGeom.mark_lo hG sg (a := (a : ℤ)) (by omega) (by omega)
      rw [this, loZ_natCast]
    · intro a ha
      have := SlotGeom.mark_hi hG sg (a := (a : ℤ)) (by omega) (by omega)
      rw [this, loZ_natCast]
    · intro z hz
      have hW := SlotGeom.diagSet_lowerCopy hG sg.w_pos sg.w_lt (σ := (σ : ℤ))
        (hi := loZ BG)
      have hmin : minContent ω.E = 0 := hG.minContent_eq sg.shape
      rw [hmin, zero_add]
      change diagLo (SlotGeom.lowerCopy Gd (wg : ℤ) (σ : ℤ) (loZ BG)) (z : ℤ) = ω.lo z
      rw [hW.diagLo_eq (SlotGeom.shape_lowerCopy sg) (by omega) (by omega)]
      rw [SlotGeom.mark_lo hG sg (by omega) (by omega)]
    · intro z hz
      have hW := SlotGeom.diagSet_lowerCopy hG sg.w_pos sg.w_lt (σ := (σ : ℤ))
        (hi := loZ BG)
      have hmin : minContent ω.E = 0 := hG.minContent_eq sg.shape
      rw [hmin, zero_add]
      change diagHi (SlotGeom.lowerCopy Gd (wg : ℤ) (σ : ℤ) (loZ BG)) (z : ℤ) = ω.hi z -
        if σ ≤ z then 1 else 0
      rw [hW.diagHi_eq (SlotGeom.shape_lowerCopy sg) (by omega) (by omega)]
      rw [SlotGeom.mark_hi hG sg (by omega) (by omega)]
      unfold SlotGeom.hiW
      simp only [Nat.cast_le]
  -- the outer
  have hDbd := h.isBitData_outer
  set Dd := fromBits M (outerWord A g τ) (outerWord B g σ) with hDd
  have hDcs : IsConnectedSkew Dd := isConnectedSkew_fromBits hDbd
  have hm0 : minContent Dd = 0 := minContent_fromBits hDbd
  have hM : maxContent Dd = (M : ℤ) - 1 := maxContent_fromBits hDbd
  have hspD : span Dd = M := span_fromBits hDbd
  have hAD : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ M → bitA Dd j = A (j * g + τ) := by
    intro j hj1 hj2
    have := bitA_fromBits hDbd hj1 (by omega)
    rw [hm0, zero_add] at this
    exact this
  have hBD : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ M → bitB Dd j = B (j * g + σ) := by
    intro j hj1 hj2
    have := bitB_fromBits hDbd hj1 (by omega)
    rw [hm0, zero_add] at this
    exact this
  have hspan : (span (ω.compose Dd) : ℤ) = N := by
    rw [MarkedInner.span_compose hDcs hleg, hspD, SlotGeom.mark_period (G := Gd) (q := (g : ℤ))
      (w := (wg : ℤ)) (σ := (σ : ℤ)) (v₁ := v₁) (hi := loZ BG)]
    have := SlotGeom.mark_width hG sg
    rw [hN]
    push_cast
    have e : ((ω.width : ℕ) : ℤ) = wg := this
    rw [e]
  have hcsF' : IsConnectedSkew (ω.compose Dd) := hleg.isConnectedSkew_compose hDcs
  have hwA := h.wordA_compose hAG hmf hDcs hm0 hM hAD hspan
  have hwB := h.wordB_compose hBG hmf hDcs hm0 hM hBD hspan
  have hspN : span (ω.compose Dd) = N := by exact_mod_cast hspan
  obtain ⟨t, ht⟩ := eq_translate_of_bits hcsF' hF (by rw [hspN, hspF])
    (fun k hk1 hk2 => by
      have e1 := hwA k hk1 (by omega)
      have e2 := hFA k hk1 (by omega)
      unfold wordA at e1 e2
      rw [e1, e2])
    (fun k hk1 hk2 => by
      have e1 := hwB k hk1 (by omega)
      have e2 := hFB k hk1 (by omega)
      unfold wordB at e1 e2
      rw [e1, e2])
  refine ⟨⟨Dd, ω⟩, ⟨hDcs, ?_, ?_, hleg⟩, ⟨t, ht⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change 2 ≤ Dd.card
    have h1 : span Dd ≤ Dd.card := Finset.card_image_le
    omega
  · change 2 ≤ Gd.card
    have h1 : span Gd ≤ Gd.card := Finset.card_image_le
    have h2 : span Gd = g + wg := span_fromBits hbd
    omega
  · exact SlotGeom.mark_period
  · rfl
  · exact hnon
  · have := SlotGeom.mark_width hG sg
    exact_mod_cast this
  · exact SlotGeom.mark_phases hG sg

end EndpointRoot

open SkewGluing SkewGluing.FoldSupplied SkewGluing.OrdinaryDrift SkewGluing.OrdinaryFold
  SkewCoframeRigidity   SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints

/-- The words of the strict child `S` agree with those of `J` below `N`, and both vanish at the seam
`N`; `S` is connected of span `N + δ`. -/
theorem childS_words (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) :
    IsConnectedSkew (childS L) ∧ (span (childS L) : ℤ) = L.δ + span L.μ.E ∧
      (∀ x : ℤ, 0 < x → x < (span L.μ.E : ℤ) →
        wordA (childS L) x = wordA L.μ.E x ∧ wordB (childS L) x = wordB L.μ.E x) ∧
      wordA (childS L) (span L.μ.E : ℤ) = 0 ∧ wordB (childS L) (span L.μ.E : ℤ) = 0 := by
  obtain ⟨⟨hBc, hDc, hBs, hDs, hSc, -⟩, -⟩ := hph hy
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hw, hseam, -⟩ := endpointSplice_words L hJ hBc hBs
  set N : ℤ := (span L.μ.E : ℤ) with hN
  have hJrow : (betaDiagramOf (cellProfile L.μ.E).2).row 0 = N := xi_zero_cellProfile hJ
  have hDrow : (betaDiagramOf (cellProfile (capD L)).2).row 0 = L.δ := by
    rw [← hDs]; exact xi_zero_cellProfile hDc
  have hrowS : (spliceS L).row 0 = L.δ + N := by
    unfold spliceS profileSplice spliceOfProfiles
    rw [splice_row_zero, hDrow, hJrow]
  obtain ⟨-, hδ0, -, -⟩ := hy.shiftNat_eq
  have hN0 : 0 < N := by have := hJ.2.1; have := span_pos hJ; omega
  refine ⟨betaCells_connected _ (spliceS_norm L) hSc, ?_, fun x h0 h1 => ?_, ?_, ?_⟩
  · unfold childS; rw [span_betaCells _ (spliceS_norm L) hSc, hrowS]
  · have e := (hw x h0 h1)
    have e' := e.1.trans e.2
    rw [betaWord_cellProfile hJ h0 h1] at e'
    unfold childS
    rw [wordA_betaCells _ (spliceS_norm L) hSc (by omega) (by rw [hrowS]; omega),
      wordB_betaCells _ (spliceS_norm L) hSc (by omega) (by rw [hrowS]; omega), e']
    exact ⟨rfl, rfl⟩
  · unfold childS
    rw [wordA_betaCells _ (spliceS_norm L) hSc (by omega) (by rw [hrowS]; omega), hseam]
  · unfold childS
    rw [wordB_betaCells _ (spliceS_norm L) hSc (by omega) (by rw [hrowS]; omega), hseam]

theorem zeroFilledRow_zero {K : Diagram} {g a : ℕ} (ha : 1 ≤ a) : zeroFilledRow K g a 0 = 0 := by
  unfold zeroFilledRow nativeRowSet
  rw [ite_eq_right]
  rintro ⟨hm, -⟩
  rcases Finset.mem_insert.1 hm with h | h
  · omega
  · simp at h

theorem zeroFilledRow_self {K : Diagram} {g a : ℕ} : zeroFilledRow K g a a = 0 := by
  simp [zeroFilledRow]

theorem zeroFilledCol_zero {K : Diagram} {g : ℕ} : zeroFilledCol K g 0 = 0 := by
  simp [zeroFilledCol]

section Restrict

variable {S J : Diagram} {χ : Chart} {N e : ℕ}

/-- **`ge:eq:endpoint-restriction`, type (a).**  The words of `J` are in the slot form with slots
`(τ, σ) = (0, a)` and generic bits the zero-filled native words of `K`. -/
theorem restrict_slot
    (hSc : IsConnectedSkew S) (hJ : IsConnectedSkew J) (hNJ : span J = N)
    (hsS : span S = e * χ.ω.period.toNat + N) (he1 : 0 < e) (h2g : 2 * χ.ω.period.toNat < N)
    (hSJ : ∀ x : ℤ, 0 < x → x < (N : ℤ) → wordA S x = wordA J x ∧ wordB S x = wordB J x)
    (hA_N : wordA S (N : ℤ) = 0) (hB_N : wordB S (N : ℤ) = 0) (hχ : χ.IsProperLegal)
    (hχS : χ.IsChartOf S)
    (hca : χ.ω.case = .a) (hW : χ.ω.W.Nonempty) (hph' : χ.ω.IsPhases (χ.ω.width : ℤ) 0) :
    ∃ κ : Chart, κ.IsProperLegal ∧ κ.IsChartOf J ∧ ¬ κ.ω.case.IsMixed ∧ EndpointFrame κ ∧
      κ.period = χ.period := by
  set g := χ.ω.period.toNat with hg
  have hgc : ((g : ℕ) : ℤ) = χ.ω.period := hχ.2.2.2.period_toNat_cast
  have hD : IsConnectedSkew χ.D := hχ.1
  obtain ⟨u, hu⟩ := hχS
  have hPc : IsConnectedSkew χ.parent := hχ.2.2.2.isConnectedSkew_compose hD
  have hspP : span χ.parent = span S := by rw [hu, span_translate]
  have hspC : span (χ.ω.compose χ.D) = span S := hspP
  have trA : ∀ y : ℕ, 1 ≤ y → y < span S → wordA S y = wordA χ.parent y := fun y h1 h2 => by
    rw [hu]; exact wordA_translate hPc u (by exact_mod_cast h1) (by rw [hspP]; exact_mod_cast h2)
  have trB : ∀ y : ℕ, 1 ≤ y → y < span S → wordB S y = wordB χ.parent y := fun y h1 h2 => by
    rw [hu]; exact wordB_translate hPc u (by exact_mod_cast h1) (by rw [hspP]; exact_mod_cast h2)
  set AS : ℕ → ℤ := fun k => wordA S k with hAS
  set BS : ℕ → ℤ := fun k => wordB S k with hBS
  set AJ : ℕ → ℤ := fun k => wordA J k with hAJ
  set BJ : ℕ → ℤ := fun k => wordB J k with hBJ
  have hWS := ordFold_wordData_wA_wB hSc
  have hWJ := ordFold_wordData_wA_wB hJ
  rw [hNJ] at hWJ
  have hJS : ∀ k, k < N → heightWord AJ BJ k = heightWord AS BS k := fun k hk =>
    heightWord_congr fun x h1 h2 => by
      have := hSJ x (by exact_mod_cast h1) (by omega)
      exact ⟨this.1.symm, this.2.symm⟩
  have hNpos : 0 < N := by omega
  have hSN1 : heightWord AS BS (N - 1) = 1 := by
    rw [← hJS _ (by omega)]; exact hWJ.last
  have hSN : heightWord AS BS N = 1 := by
    have := heightWord_succ AS BS (N - 1)
    rw [show N - 1 + 1 = N by omega, hSN1] at this
    rw [this]
    change 1 + (wordA S ((N : ℕ) : ℤ) - wordB S ((N : ℕ) : ℤ)) = 1
    rw [hA_N, hB_N]; ring
  have first : ∀ k : ℕ, 1 ≤ k → k < g →
      AS k = wordA χ.ω.E k ∧ BS k = wordB χ.ω.E k := by
    intro k h1 h2
    have hfb := SmallOverlap.wordAB_compose_first hχ.2.2.2 hD (k := k) (by exact_mod_cast h1)
      (by rw [← hgc]; omega)
    refine ⟨?_, ?_⟩
    · change wordA S k = _
      rw [trA k h1 (by omega)]; exact hfb.1
    · change wordB S k = _
      rw [trB k h1 (by omega)]; exact hfb.2
  have hsSN := hsS
  have heg : g ≤ e * g := Nat.le_mul_of_pos_left g he1
  have hκl : χ.ω.IsLegalNonempty := ⟨hχ.2.2.2, hW⟩
  have hκw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hκl hca hph'
  simp only [Int.toNat_natCast, Int.toNat_zero] at hκw
  set a := χ.ω.width with ha
  have hwzκ : χ.ω.widthZ = (a : ℤ) := rfl
  have hag : a < g := by have := hκl.width_lt_period; omega
  have ha1 : 1 ≤ a := by have := hκl.width_pos; omega
  have hsc0 := hκl.span_compose_nat hD
  have hsc : span S = span χ.D * g + a := by rw [← hspP]; exact hsc0
  -- `N = j g + a`
  set j := span χ.D - e with hj
  have hjN : N = j * g + a := by
    have h1 : j * g = span χ.D * g - e * g := Nat.sub_mul _ _ _
    have : e * g ≤ span χ.D * g := by omega
    omega
  have hj2 : 2 ≤ j := by
    by_contra hcon
    have : j * g ≤ 1 * g := Nat.mul_le_mul_right g (by omega)
    omega
  set A0 : ℕ → ℤ := zeroFilledCol χ.ω.E g with hA0
  set B0 : ℕ → ℤ := zeroFilledRow χ.ω.E g a with hB0
  have genA : ∀ x, 1 ≤ x → x < span S → x % g ≠ 0 → AS x = A0 (x % g) := by
    intro x h1 h2 h3
    change wordA (S) x = _
    rw [trA x h1 h2]; exact readA_ord hκl hD hca hph' (by rw [hspC]; exact h2) h3
  have genB : ∀ x, 1 ≤ x → x < span S → x % g ≠ a → BS x = B0 (x % g) := by
    intro x h1 h2 h3
    change wordB (S) x = _
    rw [trB x h1 h2]; exact readB_ord hκl hD hca hph' h1 (by rw [hspC]; exact h2) h3
  have hBa : BS a = 0 := by rw [(first a ha1 hag).2]; exact hκw.capB
  have hSg : heightWord AS BS (g - 1) = 1 := by
    rw [heightWord_congr (A' := fun k : ℕ => wordA χ.ω.E k) (B' := fun k : ℕ => wordB χ.ω.E k)
      fun x h1 h2 => first x h1 (by omega)]
    exact hκw.sing_r
  have delta : ∑ c ∈ Finset.range g, A0 c = ∑ c ∈ Finset.range g, B0 c := by
    have key : ∀ m ∈ Finset.range (g - 1), A0 (m + 1) - B0 (m + 1) = AS (m + 1) - BS (m + 1) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have h1 := genA (m + 1) (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      rw [h1]
      by_cases hma : m + 1 = a
      · rw [hma, hBa]; simp [hB0, zeroFilledRow]
      · have h2 := genB (m + 1) (by omega) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; exact hma)
        rw [Nat.mod_eq_of_lt (by omega)] at h2
        rw [h2]
    have hsum : ∑ c ∈ Finset.range g, (A0 c - B0 c) = 0 := by
      rw [show Finset.range g = Finset.range (g - 1 + 1) by rw [Nat.sub_add_cancel (by omega)],
        Finset.sum_range_succ', Finset.sum_congr rfl key]
      have : A0 0 - B0 0 = 0 := by rw [hA0, hB0, zeroFilledCol_zero, zeroFilledRow_zero ha1]; ring
      rw [this, add_zero]
      have := hSg
      unfold heightWord at this
      linarith
    rw [Finset.sum_sub_distrib] at hsum
    linarith
  have rho : A0 0 = B0 a := by rw [hA0, hB0, zeroFilledCol_zero, zeroFilledRow_self]
  -- the partial block ending at `N - 1`
  have hpart : ∀ c, c < a →
      heightWord AS BS (j * g + c) = heightWord AS BS (j * g) + heightWord AS BS c - 1 := by
    intro c
    induction c with
    | zero => intro _; simp [heightWord]
    | succ c ih =>
      intro hc
      have e1 := heightWord_succ AS BS (j * g + c)
      have e2 := heightWord_succ AS BS c
      have hm1 : (j * g + c + 1) % g = c + 1 := by
        rw [show j * g + c + 1 = (c + 1) + g * j by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      have hm2 : (c + 1) % g = c + 1 := Nat.mod_eq_of_lt (by omega)
      have a1 := genA (j * g + c + 1) (by omega) (by omega) (by rw [hm1]; omega)
      have a2 := genA (c + 1) (by omega) (by omega) (by rw [hm2]; omega)
      have b1 := genB (j * g + c + 1) (by omega) (by omega) (by rw [hm1]; omega)
      have b2 := genB (c + 1) (by omega) (by omega) (by rw [hm2]; omega)
      rw [hm1] at a1 b1
      rw [hm2] at a2 b2
      rw [show j * g + (c + 1) = j * g + c + 1 by ring, e1, e2, ih (by omega), a1, a2, b1, b2]
      ring
  have hposS : ∀ k, k < span S → 0 < heightWord AS BS k := hWS.pos
  have hjg : heightWord AS BS (j * g) = 1 := by
    have p := hpart (a - 1) (by omega)
    rw [show j * g + (a - 1) = N - 1 by omega, hSN1] at p
    have q1 := hposS (a - 1) (by omega)
    have q2 := hposS (j * g) (by omega)
    omega
  have hAjg : AS (j * g) = 0 ∧ heightWord AS BS (j * g - 1) = 1 := by
    have e1 := heightWord_succ AS BS (j * g - 1)
    rw [show j * g - 1 + 1 = j * g by
      have : g ≤ j * g := Nat.le_mul_of_pos_left g (by omega)
      omega] at e1
    have hm : (j * g) % g = 0 := Nat.mul_mod_left j g
    have b1 := genB (j * g) (by omega) (by omega) (by rw [hm]; omega)
    rw [hm] at b1
    have hb0 : B0 0 = 0 := by rw [hB0, zeroFilledRow_zero ha1]
    rw [b1, hb0, hjg] at e1
    have hbit := (hWS.bits (j * g) (by omega) (by omega)).1
    have q := hposS (j * g - 1) (by omega)
    change AS (j * g) = 0 ∨ AS (j * g) = 1 at hbit
    omega
  have hNg : heightWord AS BS (N - g) = 1 := by
    have hx0 : (N - g) % g = a := by
      have e1 : N - g = a + g * (j - 1) := by
        have : g * (j - 1) + g = j * g := by
          rw [mul_comm g, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hag]
    have w := height_window_gen (A := AS) (B := BS) (A0 := A0) (B0 := B0) (N := span S) (by omega)
      hag (Nat.zero_le a) le_rfl genA genB delta rho hx0 (by omega)
    rw [show N - g + g - a + 0 = j * g by omega, show N - g + g - a + a = N by omega,
      show N - g + g = N by omega, hSN, hAjg.1] at w
    have : BS N = 0 := hB_N
    rw [this] at w
    linarith
  have sw : SlotWords AJ BJ A0 B0 N g j a 0 a := by
    refine ⟨hjN, hj2, ha1, hag, by omega, ha1, le_rfl, hWJ, ?_, ?_, delta, rho, ?_, ?_,
      fun h => absurd h (by omega), ?_, ?_, fun h => absurd h (lt_irrefl _), ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, fun h => absurd h (by omega)⟩
    · intro c _; simp only [hA0, zeroFilledCol]; split_ifs <;> simp
    · intro c _; simp only [hB0, zeroFilledRow]; split_ifs <;> simp
    · intro x h1 h2 h3
      change wordA J x = _
      rw [← (hSJ x (by exact_mod_cast h1) (by exact_mod_cast h2)).1]
      exact genA x h1 (by omega) h3
    · intro x h1 h2 h3
      change wordB J x = _
      rw [← (hSJ x (by exact_mod_cast h1) (by exact_mod_cast h2)).2]
      exact genB x h1 (by omega) h3
    · change wordB J a = 0
      rw [← (hSJ a (by exact_mod_cast ha1) (by omega)).2]; exact hBa
    · change wordA J ((N - a + 0 : ℕ) : ℤ) = 0
      rw [← (hSJ _ (by push_cast; omega) (by push_cast; omega)).1,
        show N - a + 0 = j * g by omega]
      exact hAjg.1
    · rw [hJS a (by omega), heightWord_congr (A' := fun k : ℕ => wordA χ.ω.E k)
        (B' := fun k : ℕ => wordB χ.ω.E k) fun x h1 h2 => first x h1 (by omega)]
      exact hκw.sing_v
    · rw [hJS _ (by omega)]; exact hSg
    · rw [hJS _ (by omega)]; exact hNg
    · rw [hJS _ (by omega), show N - 1 - a = j * g - 1 by omega]; exact hAjg.2
    · intro r hr
      have : 0 < heightWord AJ BJ r := hWJ.pos r (by omega)
      simp only [show ¬ a ≤ r by omega, ite_false, add_zero]
      omega
    · simp only [hA0, zeroFilledCol_eq hag (fun h => (hκw.words.bits a h (by omega)).1),
        show a ≠ 0 by omega, ite_false]
      exact hκw.A_v
    · rw [hB0, zeroFilledRow_zero ha1]
  obtain ⟨κ, k1, k2, k3, k4, k5, k6, k7⟩ := EndpointRoot.exists_root_phases sw hJ hNJ
    (fun k _ _ => rfl) (fun k _ _ => rfl)
  refine ⟨κ, k1, k2, by simp [k4, AttachCase.IsMixed], Or.inl ⟨k4, k5, ?_⟩, ?_⟩
  · rw [k6]; exact k7
  · rw [k3]; exact hgc

/-- **`ge:eq:endpoint-restriction`, EMPTY.**  The words of `J` are in the empty-root form with generic
bits the completed native words of `K`. -/
theorem restrict_empty
    (hSc : IsConnectedSkew S) (hJ : IsConnectedSkew J) (hNJ : span J = N)
    (hsS : span S = e * χ.ω.period.toNat + N) (he1 : 0 < e) (h2g : 2 * χ.ω.period.toNat < N)
    (hSJ : ∀ x : ℤ, 0 < x → x < (N : ℤ) → wordA S x = wordA J x ∧ wordB S x = wordB J x)
    (hA_N : wordA S (N : ℤ) = 0) (hB_N : wordB S (N : ℤ) = 0) (hχ : χ.IsProperLegal)
    (hχS : χ.IsChartOf S)
    (hW : χ.ω.W = ∅) :
    ∃ κ : Chart, κ.IsProperLegal ∧ κ.IsChartOf J ∧ ¬ κ.ω.case.IsMixed ∧ EndpointFrame κ ∧
      κ.period = χ.period := by
  set g := χ.ω.period.toNat with hg
  have hgc : ((g : ℕ) : ℤ) = χ.ω.period := hχ.2.2.2.period_toNat_cast
  have hD : IsConnectedSkew χ.D := hχ.1
  obtain ⟨u, hu⟩ := hχS
  have hPc : IsConnectedSkew χ.parent := hχ.2.2.2.isConnectedSkew_compose hD
  have hspP : span χ.parent = span S := by rw [hu, span_translate]
  have hspC : span (χ.ω.compose χ.D) = span S := hspP
  have trA : ∀ y : ℕ, 1 ≤ y → y < span S → wordA S y = wordA χ.parent y := fun y h1 h2 => by
    rw [hu]; exact wordA_translate hPc u (by exact_mod_cast h1) (by rw [hspP]; exact_mod_cast h2)
  have trB : ∀ y : ℕ, 1 ≤ y → y < span S → wordB S y = wordB χ.parent y := fun y h1 h2 => by
    rw [hu]; exact wordB_translate hPc u (by exact_mod_cast h1) (by rw [hspP]; exact_mod_cast h2)
  set AS : ℕ → ℤ := fun k => wordA S k with hAS
  set BS : ℕ → ℤ := fun k => wordB S k with hBS
  set AJ : ℕ → ℤ := fun k => wordA J k with hAJ
  set BJ : ℕ → ℤ := fun k => wordB J k with hBJ
  have hWS := ordFold_wordData_wA_wB hSc
  have hWJ := ordFold_wordData_wA_wB hJ
  rw [hNJ] at hWJ
  have hJS : ∀ k, k < N → heightWord AJ BJ k = heightWord AS BS k := fun k hk =>
    heightWord_congr fun x h1 h2 => by
      have := hSJ x (by exact_mod_cast h1) (by omega)
      exact ⟨this.1.symm, this.2.symm⟩
  have hNpos : 0 < N := by omega
  have hSN1 : heightWord AS BS (N - 1) = 1 := by
    rw [← hJS _ (by omega)]; exact hWJ.last
  have hSN : heightWord AS BS N = 1 := by
    have := heightWord_succ AS BS (N - 1)
    rw [show N - 1 + 1 = N by omega, hSN1] at this
    rw [this]
    change 1 + (wordA S ((N : ℕ) : ℤ) - wordB S ((N : ℕ) : ℤ)) = 1
    rw [hA_N, hB_N]; ring
  have first : ∀ k : ℕ, 1 ≤ k → k < g →
      AS k = wordA χ.ω.E k ∧ BS k = wordB χ.ω.E k := by
    intro k h1 h2
    have hfb := SmallOverlap.wordAB_compose_first hχ.2.2.2 hD (k := k) (by exact_mod_cast h1)
      (by rw [← hgc]; omega)
    refine ⟨?_, ?_⟩
    · change wordA S k = _
      rw [trA k h1 (by omega)]; exact hfb.1
    · change wordB S k = _
      rw [trB k h1 (by omega)]; exact hfb.2
  have hsSN := hsS
  have heg : g ≤ e * g := Nat.le_mul_of_pos_left g he1
  have hg2 : 2 ≤ g := by
    have h1 := two_le_span_of_two_le_card hχ.2.2.2.1.1 hχ.2.2.1
    have := MarkedInner.IsLegalEmpty.span_eq ⟨hχ.2.2.2, hW⟩
    omega
  have hκl : χ.ω.IsLegalEmpty := ⟨hχ.2.2.2, hW⟩
  have hsc : span S = span χ.D * g := by
    have := hκl.span_compose_eq hD
    rw [← span_eq_of_isConnectedSkew hD, ← hgc] at this
    have h2 : (span S : ℤ) = ((span χ.D * g : ℕ) : ℤ) := by
      rw [← hspP]; push_cast; exact this
    exact_mod_cast h2
  set j := span χ.D - e with hj
  have hjN : N = j * g := by
    have h1 : j * g = span χ.D * g - e * g := Nat.sub_mul _ _ _
    omega
  have hj2 : 2 ≤ j := by
    by_contra hcon
    have : j * g ≤ 1 * g := Nat.mul_le_mul_right g (by omega)
    omega
  set A0 : ℕ → ℤ := completedA χ.ω.E 0 with hA0
  set B0 : ℕ → ℤ := completedB χ.ω.E 0 with hB0
  have genA : ∀ x, 1 ≤ x → x < span S → x % g ≠ 0 → AS x = A0 (x % g) := by
    intro x h1 h2 h3
    change wordA (S) x = _
    rw [trA x h1 h2]; exact (read_empty hκl hD h1 (by rw [hspC]; exact h2) h3).1
  have genB : ∀ x, 1 ≤ x → x < span S → x % g ≠ 0 → BS x = B0 (x % g) := by
    intro x h1 h2 h3
    change wordB (S) x = _
    rw [trB x h1 h2]; exact (read_empty hκl hD h1 (by rw [hspC]; exact h2) h3).2
  have hspK : span χ.ω.E = g := by
    have := hκl.span_eq
    have h2 : ((span χ.ω.E : ℕ) : ℤ) = ((g : ℕ) : ℤ) := by rw [this, hgc]
    exact_mod_cast h2
  have hSg : heightWord AS BS (g - 1) = 1 := by
    rw [heightWord_congr (A' := fun k : ℕ => wordA χ.ω.E k) (B' := fun k : ℕ => wordB χ.ω.E k)
      fun x h1 h2 => first x h1 (by omega)]
    have := (ordFold_wordData_wA_wB hκl.1.1.1).last
    rw [hspK] at this
    exact this
  have delta : ∑ c ∈ Finset.range g, A0 c = ∑ c ∈ Finset.range g, B0 c := by
    have key : ∀ m ∈ Finset.range (g - 1), A0 (m + 1) - B0 (m + 1) = AS (m + 1) - BS (m + 1) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have h1 := genA (m + 1) (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have h2 := genB (m + 1) (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [Nat.mod_eq_of_lt (by omega)] at h1 h2
      rw [h1, h2]
    have hsum : ∑ c ∈ Finset.range g, (A0 c - B0 c) = 0 := by
      rw [show Finset.range g = Finset.range (g - 1 + 1) by rw [Nat.sub_add_cancel (by omega)],
        Finset.sum_range_succ', Finset.sum_congr rfl key]
      have : A0 0 - B0 0 = 0 := by simp [hA0, hB0, completedA, completedB]
      rw [this, add_zero]
      have := hSg
      unfold heightWord at this
      linarith
    rw [Finset.sum_sub_distrib] at hsum
    linarith
  have rho : A0 0 = B0 0 := by simp [hA0, hB0, completedA, completedB]
  have hNg : heightWord AS BS (N - g) = 1 := by
    have hx0 : (N - g) % g = 0 := by
      have e1 : N - g = g * (j - 1) := by
        have : g * (j - 1) + g = j * g := by
          rw [mul_comm g, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      rw [e1]; exact Nat.mul_mod_right _ _
    have w := height_window_gen (A := AS) (B := BS) (A0 := A0) (B0 := B0) (N := span S)
      (wg := 0) (τ := 0) (σ := 0) (by omega) (by omega) le_rfl le_rfl genA genB delta rho hx0
      (by omega)
    rw [show N - g + g - 0 + 0 = N by omega, show N - g + g = N by omega, hSN] at w
    have h1 : AS N = 0 := hA_N
    have h2 : BS N = 0 := hB_N
    rw [h1, h2] at w
    linarith
  have ew : EmptyWords AJ BJ A0 B0 N g j := by
    refine ⟨hjN, hj2, hg2, hWJ, ?_, ?_, delta, rho, ?_, ?_⟩
    · intro x h1 h2 h3
      change wordA J x = _
      rw [← (hSJ x (by exact_mod_cast h1) (by exact_mod_cast h2)).1]
      exact genA x h1 (by omega) h3
    · intro x h1 h2 h3
      change wordB J x = _
      rw [← (hSJ x (by exact_mod_cast h1) (by exact_mod_cast h2)).2]
      exact genB x h1 (by omega) h3
    · rw [hJS _ (by omega)]; exact hSg
    · rw [hJS _ (by omega)]; exact hNg
  obtain ⟨κ, k1, k2, k3, k4⟩ := ew.exists_root hJ hNJ (fun k _ _ => rfl) (fun k _ _ => rfl)
  refine ⟨κ, k1, k2, ?_, Or.inr k4, ?_⟩
  · have := MarkedInner.IsLegalEmpty.case_a ⟨k1.2.2.2, k4⟩
    simp [this, AttachCase.IsMixed]
  · rw [k3]; exact hgc


end Restrict

/-- **`ge:endpoint-splice`, `ge:eq:endpoint-restriction`.**  A proper legal chart of the strict child
`S` of period `g ∣ δ`, in the original `00`-seam frame, restricts to an actual proper chart of `J`
with the same inner and period, in that frame. -/
theorem endpoint_restriction (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) {χ : Chart} (hχ : χ.IsProperLegal)
    (hχS : χ.IsChartOf (childS L)) (hf : EndpointFrame χ) (hd : χ.period ∣ L.δ) :
    ∃ κ : Chart, κ.IsProperLegal ∧ κ.IsChartOf L.μ.E ∧ ¬ κ.ω.case.IsMixed ∧ EndpointFrame κ ∧
      κ.period = χ.period := by
  obtain ⟨hSc, hspS, hSJ, hA_N, hB_N⟩ := childS_words L n hy hph
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨-, hδ0, hδv, hvr⟩ := hy.shiftNat_eq
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hy.nonempty⟩
  have hNrv : (span L.μ.E : ℤ) = L.μ.period + L.μ.width := hl.span_eq
  have hgc : ((χ.ω.period.toNat : ℕ) : ℤ) = χ.ω.period := hχ.2.2.2.period_toNat_cast
  have hχpos : 0 < χ.ω.period := hχ.2.2.2.period_pos
  obtain ⟨e, he⟩ := hd
  change L.δ = χ.ω.period * e at he
  have hgδ : χ.ω.period ≤ L.δ := Int.le_of_dvd hδ0 ⟨e, he⟩
  have he0 : 0 ≤ e := by
    by_contra h
    have : χ.ω.period * e < 0 := mul_neg_of_pos_of_neg hχpos (by omega)
    omega
  obtain ⟨e', rfl⟩ : ∃ e' : ℕ, e = e' := ⟨e.toNat, by omega⟩
  have he1 : 0 < e' := by
    rcases Nat.eq_zero_or_pos e' with h | h
    · rw [h] at he; simp at he; omega
    · exact h
  have hsS : span (childS L) = e' * χ.ω.period.toNat + span L.μ.E := by
    have : (span (childS L) : ℤ) = ((e' * χ.ω.period.toNat + span L.μ.E : ℕ) : ℤ) := by
      rw [hspS, he]; push_cast; rw [hgc]; ring
    exact_mod_cast this
  have h2g : 2 * χ.ω.period.toNat < span L.μ.E := by
    have : ((2 * χ.ω.period.toNat : ℕ) : ℤ) < (span L.μ.E : ℤ) := by
      push_cast; rw [hgc, hNrv]; omega
    exact_mod_cast this
  rcases hf with ⟨hca, hW, hph'⟩ | hW
  · exact restrict_slot hSc hJ rfl hsS he1 h2g hSJ hA_N hB_N hχ hχS hca hW hph'
  · exact restrict_empty hSc hJ rfl hsS he1 h2g hSJ hA_N hB_N hχ hχS hW

end SkewRibbonRecognition
