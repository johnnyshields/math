/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ChartStationary.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.PrivateFlags
import SkewRestorationClock.Ribbon.ChartMate
import SkewRestorationClock.Ribbon.PrivateWindows
import SkewRestorationClock.Ribbon.PoleDataBoard

/-!
# The private words of the mate on an actual chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:private-count`, second assertion): "Thus the first counts agree individually.  The
last private square is the turn of the opposite first one, so both end determinants and ranks agree.
Apply `lem:stationary`."

Helpers: `isCut_of_antiT_cut`, `winSel_map_rev` (the window of the turned selection is the reflected
window), `chainCuts_of_isCut`, and `chart_cuts_all`: the four boards of a chart with ribbon outer
(source, mate, and their turns) have `IsCut` at every `j p`, `0 ≤ j ≤ M`, and at every `i p + w + 1`,
`i < M`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

section Helpers

variable {K : Type*} [Field K] {m : ℕ}

/-- A cut of the turned board is a cut of the board at the reflected boundary. -/
theorem isCut_of_antiT_cut (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {d : ℕ} (hd : d ≤ m + 1)
    (h : IsCut (antiT L) d) : IsCut L (m + 1 - d) := by
  have := isCut_antiT_of (antiT L) (d := m + 1 - d) (by omega) (by rwa [show m + 1 - (m + 1 - d) = d
    by omega])
  have hh : antiT (antiT L) = L := by ext i j; simp only [antiT_apply, Fin.rev_rev]
  rwa [hh] at this

/-- A cut of a matrix gives the cuts of the chain of its projection. -/
theorem chainCuts_of_isCut (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) {s ℓ a M : ℕ}
    (h1 : IsCut L s) (h2 : ∀ i ≤ M, IsCut L (a + i * s)) (h3 : ∀ i ≤ M, IsCut L (a + i * s + ℓ)) :
    ChainCuts (projOp m L H) s ℓ a M :=
  ⟨cutAt_projOp_of_isCut L H h1, fun i hi => cutAt_projOp_of_isCut L H (h2 i hi),
    fun i hi => cutAt_projOp_of_isCut L H (h3 i hi)⟩

/-- **The window of the turned selection is the reflected window.** -/
theorem winSel_map_rev (S : Finset (Fin (m + 1))) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hw' : (m - a - w) + (w + 1) ≤ m + 1) (h : a + w ≤ m) :
    winSel a w hw (S.map Fin.revPerm.toEmbedding) =
      (winSel (m - a - w) w hw' S).map Fin.revPerm.toEmbedding := by
  ext j
  rw [mem_winSel_iff, mem_rev_map, mem_rev_map, mem_winSel_iff]
  have : Fin.rev (winEmb a w hw j) = winEmb (m - a - w) w hw' (Fin.rev j) :=
    Fin.ext (by simp [winEmb, Fin.val_rev]; omega)
  rw [this]

/-- The cuts at the end `M p = m - w` from the cuts at `w + 1`. -/
theorem cuts_at_end (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {M p w : ℕ} (hm : m = M * p + w)
    (h1 : IsCut L (w + 1)) (h2 : IsCut (antiT L) (w + 1)) :
    IsCut L (M * p) ∧ IsCut (antiT L) (M * p) := by
  constructor
  · have := isCut_of_antiT_cut L (d := w + 1) (by omega) h2
    rwa [show m + 1 - (w + 1) = M * p by omega] at this
  · exact isCut_antiT_of L (d := M * p) (by omega) (by rwa [show m + 1 - M * p = w + 1 by omega])

end Helpers

open Classical in
/-- `card_turn_window` for every prime: with no start on either board both counts are `0`, otherwise
the span of the color comes from a block. -/
theorem card_turn_window_any {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) {x₀ x₁ : ℕ} (h01 : x₀ ≤ x₁) (hx₁ : x₁ ≤ m + 1)
    (hc0 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < x₀ → ((e c : Fin (m + 1)) : ℕ) < x₀)
    (hc1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < x₁ → ((e c : Fin (m + 1)) : ℕ) < x₁) :
    ((startsColor (turnPair e) s).filter fun t => m + 1 - x₁ ≤ t ∧ t < m + 1 - x₀).card =
      ((startsColor e s).filter fun t => x₀ ≤ t ∧ t < x₁).card := by
  by_cases h1 : (startsColor e s).Nonempty
  · obtain ⟨a, ha⟩ := h1
    obtain ⟨σ, -, -, -, hCS, -⟩ := poleData_of_start he hweak hs ha
    exact card_turn_window he hweak hs hCS h01 hx₁ hc0 hc1
  by_cases h2 : (startsColor (turnPair e) s).Nonempty
  · obtain ⟨a, ha⟩ := h2
    obtain ⟨σ, -, -, -, hCS, -⟩ := poleData_of_start (turnPair_mono e he) (turnPair_weak e hweak) hs ha
    exact card_turn_window he hweak hs hCS h01 hx₁ hc0 hc1
  rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2]
  simp

/-- **The cuts of the four boards of a chart with ribbon outer.** -/
theorem chart_cuts_all {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) :
    ∃ hm : Prof.span PH = Prof.span PF,
      (∀ j, j ≤ span χ.D →
        (IsCut (Prof.properPaddedInverse PF) (j * p) ∧
          IsCut (antiT (Prof.properPaddedInverse PF)) (j * p)) ∧
        (IsCut (hm ▸ Prof.properPaddedInverse PH) (j * p) ∧
          IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p))) ∧
      (∀ i, i < span χ.D →
        (IsCut (Prof.properPaddedInverse PF) (i * p + χ.ω.width + 1) ∧
          IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + χ.ω.width + 1)) ∧
        (IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p + χ.ω.width + 1) ∧
          IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p + χ.ω.width + 1))) := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hB := PF.isConnectedSkew_cells
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm, -⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := 0) (by omega)
  refine ⟨hm, fun j hj => ?_, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have h0 : ∀ (L : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField),
          IsCut L (0 * p) := fun L k l hk _ => absurd hk (by simp)
      exact ⟨⟨h0 _, h0 _⟩, h0 _, h0 _⟩
    rcases hj.lt_or_eq with hjM | rfl
    · obtain ⟨hm', cF, cH⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := j) hjM
      exact ⟨⟨cF.1, cF.2.2.1⟩, cH.1, cH.2.2.1⟩
    · obtain ⟨hm', cF, cH⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := 0) (by omega)
      simp only [zero_mul, zero_add] at cF cH
      exact ⟨cuts_at_end _ hspanP cF.2.1 cF.2.2.2, cuts_at_end _ hspanP cH.2.1 cH.2.2.2⟩
  · obtain ⟨hm', cF, cH⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := i) hi
    exact ⟨⟨cF.2.1, cF.2.2.2⟩, cH.2.1, cH.2.2.2⟩

/-- **The private words of the mate are stationary** (`lem:private-count`, second assertion), from the
end ranks.  For a proper legal chart with ribbon outer and a Schur-equal connected mate `H`: the
consecutive private windows `[i p + w + 1, (i + 1) p)`, `0 ≤ i ≤ M - 1`, of each reading of the mate
have equal selected rows and columns, provided the plus reading of the mate has the same number of
selected columns (the rank) in the first and in the last private window (`hrankc`).  The counts of
the starts of every prime color in the two windows are `chart_private_count` and `card_turn_window`;
the rank, which sees the isolated units, is the one input that is not derived. -/
theorem chart_private_flags {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p) {L M' : ℕ}
    (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ)) :
    ∃ hm : Prof.span PH = Prof.span PF, ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      ∀ (eH : CH ≃ IH)
        (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
        (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤
          ((eH c : Fin (Prof.span PF + 1)) : ℕ)),
        (∀ (hwM : χ.ω.width + 1 + M' * p + (L + 1) ≤ Prof.span PF + 1)
          (hw0 : χ.ω.width + 1 + (L + 1) ≤ Prof.span PF + 1),
          (winSel (χ.ω.width + 1 + M' * p) L hwM CH).card =
            (winSel (χ.ω.width + 1) L hw0 CH).card) →
        ∀ i < M', ∀ (hw1 : χ.ω.width + 1 + i * p + (L + 1) ≤ Prof.span PF + 1)
          (hw3 : χ.ω.width + 1 + (i + 1) * p + (L + 1) ≤ Prof.span PF + 1),
        (winSel (χ.ω.width + 1 + (i + 1) * p) L hw3 CH =
            winSel (χ.ω.width + 1 + i * p) L hw1 CH ∧
          winSel (χ.ω.width + 1 + (i + 1) * p) L hw3 IH =
            winSel (χ.ω.width + 1 + i * p) L hw1 IH) ∧
        (winSel (χ.ω.width + 1 + (i + 1) * p) L hw3 (IH.map Fin.revPerm.toEmbedding) =
            winSel (χ.ω.width + 1 + i * p) L hw1 (IH.map Fin.revPerm.toEmbedding) ∧
          winSel (χ.ω.width + 1 + (i + 1) * p) L hw3 (CH.map Fin.revPerm.toEmbedding) =
            winSel (χ.ω.width + 1 + i * p) L hw1 (CH.map Fin.revPerm.toEmbedding)) := by
  obtain ⟨hm, CH, IH, hH, h0H, hlH, hχ', hcnt⟩ :=
    chart_private_count hχ hF hD PF PH v hFeq hS hw2 e he hweak
  refine ⟨hm, CH, IH, hH, fun eH heH hwH hrankc => ?_⟩
  obtain ⟨hm0, hcutJ, hcutI⟩ := chart_cuts_all hχ hF hD PF PH v hFeq hS
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hB := PF.isConnectedSkew_cells
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hMp : Prof.span PF = M' * p + p + χ.ω.width := by
    rw [hspanP, hM', Nat.add_mul, one_mul]
  have hN : span PF.cells = span χ.D * p + χ.ω.width := by rw [Prof.span_cells]; exact hspanP
  have hV := varies_le_two_of_chartOf hχ hF hB v hFeq
  obtain ⟨cs, s0, t0, R, C0, hs0, ht0, -, hset, -⟩ := capTable_of_diagram hB hp hM hw hN hV
  -- the windows of the source repeat
  have hrepS : ∀ j ≤ M', ∀ (hwj : χ.ω.width + 1 + j * p + (L + 1) ≤ Prof.span PF + 1)
      (hw0 : χ.ω.width + 1 + (L + 1) ≤ Prof.span PF + 1),
      winSel (χ.ω.width + 1 + j * p) L hwj (Finset.univ.image (Prof.properRow PF)) =
          winSel (χ.ω.width + 1) L hw0 (Finset.univ.image (Prof.properRow PF)) ∧
        winSel (χ.ω.width + 1 + j * p) L hwj (Finset.univ.image (Prof.properCol PF)) =
          winSel (χ.ω.width + 1) L hw0 (Finset.univ.image (Prof.properCol PF)) := by
    intro j hj hwj hw0
    have hjp : j * p ≤ M' * p := Nat.mul_le_mul_right p hj
    have hres : ∀ x, x ≤ L → (χ.ω.width + 1 + x) % p = χ.ω.width + 1 + x := fun x hx =>
      Nat.mod_eq_of_lt (by omega)
    have := winSel_repeat_slots PF (cs := cs) (s := s0) (t := t0) (p := p)
      (a := χ.ω.width + 1) (a' := χ.ω.width + 1 + j * p) (w := L) (by omega) hset hw0 hwj
      (by omega) (by omega) (by omega) (by omega)
      (by rw [Nat.add_mul_mod_self_right]) (fun x hx => by
        rw [hres x hx]; intro hmem
        have := rowSlots_le hs0 ht0 hmem; omega) (fun x hx => by
        rw [hres x hx]; intro hmem
        have := colSlots_le hs0 ht0 hmem; omega)
    exact ⟨this.1.symm, this.2.symm⟩
  have hMlt : M' * p + p + χ.ω.width = Prof.span PF := hMp.symm
  -- the chain of cuts of the source readings
  have hJ : ∀ j ≤ M' + 1, IsCut (Prof.properPaddedInverse PF) (j * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (j * p) := fun j hj =>
    (hcutJ j (by omega)).1
  have hI : ∀ i ≤ M', IsCut (Prof.properPaddedInverse PF) (i * p + χ.ω.width + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + χ.ω.width + 1) := fun i hi =>
    (hcutI i (by omega)).1
  have hwin : ∀ i ≤ M', χ.ω.width + 1 + i * p + (L + 1) = (i + 1) * p := fun i hi => by
    rw [hL, Nat.add_mul, one_mul]; omega
  have cFp : ChainCuts (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) p (L + 1)
      (χ.ω.width + 1) M' :=
    chainCuts_of_isCut _ _ (by simpa using (hJ 1 (by omega)).1)
      (fun i hi => by
        have := (hI i hi).1
        rwa [show i * p + χ.ω.width + 1 = χ.ω.width + 1 + i * p by ring] at this)
      (fun i hi => by rw [hwin i hi]; exact (hJ (i + 1) (by omega)).1)
  have cFm : ChainCuts (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) p
      (L + 1) (χ.ω.width + 1) M' :=
    chainCuts_of_isCut _ _ (by simpa using (hJ 1 (by omega)).2)
      (fun i hi => by
        have := (hI i hi).2
        rwa [show i * p + χ.ω.width + 1 = χ.ω.width + 1 + i * p by ring] at this)
      (fun i hi => by rw [hwin i hi]; exact (hJ (i + 1) (by omega)).2)
  have hw0 : χ.ω.width + 1 + (L + 1) ≤ Prof.span PF + 1 := by omega
  have hwi : ∀ i ≤ M', χ.ω.width + 1 + i * p + (L + 1) ≤ Prof.span PF + 1 := fun i hi => by
    have := Nat.mul_le_mul_right p hi
    omega
  -- the flags of the source windows
  have hSp : ∀ i ≤ M', ∀ (hwi : χ.ω.width + 1 + i * p + (L + 1) ≤ Prof.span PF + 1)
      (hw0 : χ.ω.width + 1 + (L + 1) ≤ Prof.span PF + 1),
      winSel (χ.ω.width + 1 + i * p) L hwi (Finset.univ.image (Prof.properCol PF)) =
          winSel (χ.ω.width + 1) L hw0 (Finset.univ.image (Prof.properCol PF)) ∧
        winSel (χ.ω.width + 1 + i * p) L hwi (Finset.univ.image (Prof.properRow PF)) =
          winSel (χ.ω.width + 1) L hw0 (Finset.univ.image (Prof.properRow PF)) :=
    fun i hi hwi hw0 => ⟨(hrepS i hi hwi hw0).2, (hrepS i hi hwi hw0).1⟩
  have hrefl' : ∀ (S : Finset (Fin (Prof.span PF + 1))) (a a' : ℕ)
      (ha : a + (L + 1) ≤ Prof.span PF + 1) (ha' : a' + (L + 1) ≤ Prof.span PF + 1),
      a' = Prof.span PF - a - L → a + L ≤ Prof.span PF →
      winSel a L ha (S.map Fin.revPerm.toEmbedding) =
        (winSel a' L ha' S).map Fin.revPerm.toEmbedding := by
    intro S a a' ha ha' h hle
    have := winSel_map_rev S ha (by rw [← h]; exact ha') hle
    rw [this]
    subst h
    rfl
  have hSm_gen : ∀ S : Finset (Fin (Prof.span PF + 1)),
      (∀ j ≤ M', ∀ hwj : χ.ω.width + 1 + j * p + (L + 1) ≤ Prof.span PF + 1,
        winSel (χ.ω.width + 1 + j * p) L hwj S = winSel (χ.ω.width + 1) L hw0 S) →
      ∀ i ≤ M', ∀ hwi' : χ.ω.width + 1 + i * p + (L + 1) ≤ Prof.span PF + 1,
        winSel (χ.ω.width + 1 + i * p) L hwi' (S.map Fin.revPerm.toEmbedding) =
          winSel (χ.ω.width + 1) L hw0 (S.map Fin.revPerm.toEmbedding) := by
    intro S hS i hi hwi'
    have key : ∀ j ≤ M', Prof.span PF - (χ.ω.width + 1 + j * p) - L =
        χ.ω.width + 1 + (M' - j) * p := by
      intro j hj
      obtain ⟨k, rfl⟩ : ∃ k, M' = j + k := ⟨M' - j, by omega⟩
      rw [Nat.add_sub_cancel_left]
      have : Prof.span PF = (j * p + k * p) + p + χ.ω.width := by rw [hMp, Nat.add_mul]
      omega
    have hjp : ∀ j ≤ M', j * p ≤ M' * p := fun j hj => Nat.mul_le_mul_right p hj
    rw [hrefl' S _ _ hwi' (hwi (M' - i) (Nat.sub_le _ _)) (key i hi).symm
      (by have := hjp i hi; omega),
      hS (M' - i) (Nat.sub_le _ _) (hwi (M' - i) (Nat.sub_le _ _)),
      hrefl' S (χ.ω.width + 1) (χ.ω.width + 1 + M' * p) hw0 (hwi M' le_rfl)
        (by have := key 0 (Nat.zero_le _); simp at this; omega) (by omega),
      hS M' le_rfl (hwi M' le_rfl)]
  have hSm : ∀ i ≤ M', ∀ (hwi : χ.ω.width + 1 + i * p + (L + 1) ≤ Prof.span PF + 1)
      (hw0 : χ.ω.width + 1 + (L + 1) ≤ Prof.span PF + 1),
      winSel (χ.ω.width + 1 + i * p) L hwi
          ((Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding) =
        winSel (χ.ω.width + 1) L hw0
          ((Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding) ∧
      winSel (χ.ω.width + 1 + i * p) L hwi
          ((Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) =
        winSel (χ.ω.width + 1) L hw0
          ((Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :=
    fun i hi hwi' hw0' => ⟨hSm_gen _ (fun j hj hwj => (hrepS j hj hwj hw0).1) i hi hwi',
      hSm_gen _ (fun j hj hwj => (hrepS j hj hwj hw0).2) i hi hwi'⟩
  -- the counts at the first and at the last window of the plus reading of the mate
  have hcount : ∀ q : Lambda, Prime q →
      ((startsColor eH q).filter fun t => χ.ω.width + 1 ≤ t ∧ t < χ.ω.width + 1 + (L + 1)).card =
        ((startsColor eH q).filter fun t => χ.ω.width + 1 + M' * p ≤ t ∧
          t < χ.ω.width + 1 + M' * p + (L + 1)).card := by
    intro q hq
    obtain ⟨n, -, hn2, hn3⟩ := hcnt eH heH hwH q hq
    have hfirst : ((startsColor eH q).filter fun t =>
        χ.ω.width + 1 ≤ t ∧ t < χ.ω.width + 1 + (L + 1)).card = n := by
      rw [← hn2]
      congr 1
      ext t
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
    have hbal : ∀ {d : ℕ}, IsCut (hm ▸ Prof.properPaddedInverse PH) d →
        ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < d → ((eH c : Fin (Prof.span PF + 1)) : ℕ) < d :=
      fun {d} hc c hcd => balanced_of_isCut heH hwH hH hc c hcd
    have hx0 := hbal (d := χ.ω.width + 1 + M' * p) (by
      have := (hcutI M' (by omega)).2.1
      rwa [show M' * p + χ.ω.width + 1 = χ.ω.width + 1 + M' * p by ring] at this)
    have hx1 := hbal (d := χ.ω.width + 1 + M' * p + (L + 1)) (by
      have := (hcutJ (M' + 1) (by omega)).2.1
      rwa [show (M' + 1) * p = χ.ω.width + 1 + M' * p + (L + 1) by
        rw [hL, Nat.add_mul, one_mul]; omega] at this)
    have hturn := card_turn_window_any heH hwH hq (x₀ := χ.ω.width + 1 + M' * p)
      (x₁ := χ.ω.width + 1 + M' * p + (L + 1)) (by omega) (by omega) hx0 hx1
    rw [hfirst, ← hturn, ← hn3]
    congr 1
    ext t
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, by omega⟩
  have hMpp : p ≤ M' * p := Nat.le_mul_of_pos_left p (by omega)
  have hrank : Matrix.trace (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
        (χ.ω.width + 1 + M' * p) (χ.ω.width + 1 + M' * p) (L + 1)) =
      Matrix.trace (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
        (χ.ω.width + 1) (χ.ω.width + 1) (L + 1)) := by
    have hU : constantCoeff (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ≠ 0 := by
      rw [constantCoeff_unitU _ jtSeries (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
    have hc0 : IsCut (hm ▸ Prof.properPaddedInverse PH) (χ.ω.width + 1) := by
      have := (hcutI 0 (by omega)).2.1
      simpa using this
    have hc0' : IsCut (hm ▸ Prof.properPaddedInverse PH) (χ.ω.width + 1 + (L + 1)) := by
      have := (hcutJ 1 (by omega)).2.1
      rwa [show 1 * p = χ.ω.width + 1 + (L + 1) by omega] at this
    have hcM : IsCut (hm ▸ Prof.properPaddedInverse PH) (χ.ω.width + 1 + M' * p) := by
      have := (hcutI M' (by omega)).2.1
      rwa [show M' * p + χ.ω.width + 1 = χ.ω.width + 1 + M' * p by ring] at this
    have hcM' : IsCut (hm ▸ Prof.properPaddedInverse PH) (χ.ω.width + 1 + M' * p + (L + 1)) := by
      have := (hcutJ (M' + 1) (by omega)).2.1
      rwa [show (M' + 1) * p = χ.ω.width + 1 + M' * p + (L + 1) by
        rw [hL, Nat.add_mul, one_mul]; omega] at this
    have e1 := trace_blk_projOpOf hH (hwi M' le_rfl) hcM hcM' _ hU
    have e2 := trace_blk_projOpOf hH hw0 hc0 hc0' _ hU
    show Matrix.trace (blk (projOpOf _ jtSeries (unitU _ _ jtSeries)) _ _ _) =
      Matrix.trace (blk (projOpOf _ jtSeries (unitU _ _ jtSeries)) _ _ _)
    rw [e1, e2, hrankc (hwi M' le_rfl) hw0]
  exact private_flags_stationary (Prof.isPaddedInverse_properPaddedInverse PF) hH
    (Prof.properPadded_zero_notMem PF) h0H (Prof.properPadded_last_notMem PF) hlH hχ'
    (s := p) (w := L) (a := χ.ω.width + 1) (M := M') (by omega) (by omega) (by omega) cFp cFm
    hSp hSm eH heH hwH hcount hrank

end SkewRestorationClock.Ribbon
