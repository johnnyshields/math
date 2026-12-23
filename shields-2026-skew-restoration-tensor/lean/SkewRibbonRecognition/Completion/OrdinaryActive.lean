-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdinaryActive.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdinaryActive.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdinaryActive.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AssemblyGcd
import SkewRibbonRecognition.Completion.NativeCycles
import SkewRibbonRecognition.Completion.WholeAntitranspose
import SkewRibbonRecognition.Cofaces.ActiveDichotomy
import SkewRibbonRecognition.Cofaces.TwoCopyActual

/-!
# The ordinary active exit from the active pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, proof of `thm:recognition`, paragraph
"Ordinary and empty finers", second half: "If the first matrix is nonzero, choose an actual active
`PG` edge, retaining its two coface equations and complete component products.  The full endpoint
and head analysis in `ph:coface-data`, `ph:transpose`, `ph:active-dichotomy` puts a terminal edge
in the signed comparison of `ge:terminal-signed` [...].  When all active inputs and both targets
are private, the complete two-copy identity `ph:ordinary-two-copy` and `ge:ordinary-amplified` give
the same alternatives."

An active pair of a positive ordinary case-(a) finer `J = μ.E` compares the coface coordinates of
`J` with those of `J* = μ.rotate.E` (`OrdinaryPair`, the identities `ph:ordinary-pair`).  The head
analysis `ordinary_active_dichotomy` splits it into a terminal `G`- or `P`-pair or a wholly private
pair, and the inputs are:

* `OrdinaryActivePairs` (`ph:finite-block`, `ph:first-response`, `ph:coface-data`,
  `ph:ordinary-pair`): a nonzero first matrix supplies an active pair;
* `TerminalSigned` (`ge:terminal-signed`): at a terminal pair, marked reflection or an improving
  chart;
* `OrdinaryAmplified` (`ge:ordinary-amplified`, positive finer): at a wholly private pair, with the
  actual coframes of `Row₂ ∘_μ J` (`ordinary_twoCopy_coframes`), the same alternatives;
* `EmptyActivePairs` and `EmptyAmplified`: the same at an empty finer, where every active pair is
  private (`active_private_empty`).

`ordinaryActiveExitA` assembles the positive case-(a) and empty exits; the case-(b) exit is the
prescribed fiber, by `ordinaryCaseB` over the whole case-(a) argument
(`ordinaryActiveExit_of_pairs`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- **`ph:ordinary-pair`.**  The complete physical identities of an active ordinary `PG` pair
`(i, j)` of a case-(a) finer with phases `s`, `t`, between the coface coordinates of `J = μ.E` and
of `J* = μ.rotate.E`: with `ε = v - s - t`, the proper column `j + ε` of `J*` against `j` of `J`,
the available row `i + ε` of `J*` against `i` of `J`, `G*_{j+ε} = σ G_j`, `P*_{i+ε} = σ P_i` with
`σ = ±1`, all four inputs above `v`, and the weight `i + j = N_J + δ - ε`. -/
def OrdinaryPair (μ : MarkedInner) (s t δ : ℤ) (jk : Fin (cellProfile μ.E).1)
    (jk' : Fin (cellProfile μ.rotate.E).1) (i : ℤ) : Prop :=
  properCols (cellProfile μ.rotate.E).2 jk' =
      properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t) ∧
    0 < i ∧ (∀ x, (cellProfile μ.E).2.xi x ≠ i) ∧ i < (cellProfile μ.E).2.xi 0 ∧
    (∀ x, (cellProfile μ.rotate.E).2.xi x ≠ i + ((μ.width : ℤ) - s - t)) ∧
    i + ((μ.width : ℤ) - s - t) < (cellProfile μ.rotate.E).2.xi 0 ∧
    (∃ σ : ℚ, (σ = 1 ∨ σ = -1) ∧
      cofaceG (cellProfile μ.rotate.E).2 jk' =
        (σ : FractionRing Lambda) * cofaceG (cellProfile μ.E).2 jk ∧
      cofaceP (cellProfile μ.rotate.E).2 (i + ((μ.width : ℤ) - s - t)) =
        (σ : FractionRing Lambda) * cofaceP (cellProfile μ.E).2 i) ∧
    (μ.width : ℤ) < i + ((μ.width : ℤ) - s - t) ∧
    (μ.width : ℤ) < properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t) ∧
    (μ.width : ℤ) < i ∧ (μ.width : ℤ) < properCols (cellProfile μ.E).2 jk ∧
    i + properCols (cellProfile μ.E).2 jk = (μ.period + μ.width) + δ - ((μ.width : ℤ) - s - t)

/-- A terminal pair: both `G` inputs, or both `P` inputs, at least `r`. -/
def TerminalPair (μ : MarkedInner) (s t : ℤ) (jk : Fin (cellProfile μ.E).1) (i : ℤ) : Prop :=
  (μ.period ≤ properCols (cellProfile μ.E).2 jk ∧
      μ.period ≤ properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t)) ∨
    (μ.period ≤ i ∧ μ.period ≤ i + ((μ.width : ℤ) - s - t))

/-- A wholly private pair: all four inputs below `r` and both targets `i - δ`, `j - δ` in
`(v, r)`. -/
def PrivatePair (μ : MarkedInner) (s t δ : ℤ) (jk : Fin (cellProfile μ.E).1) (i : ℤ) : Prop :=
  (i < μ.period ∧ properCols (cellProfile μ.E).2 jk < μ.period ∧
      i + ((μ.width : ℤ) - s - t) < μ.period ∧
      properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t) < μ.period) ∧
    ((μ.width : ℤ) < i - δ ∧ i - δ < μ.period) ∧
    ((μ.width : ℤ) < properCols (cellProfile μ.E).2 jk - δ ∧
      properCols (cellProfile μ.E).2 jk - δ < μ.period)

/-- **`ph:finite-block`, `ph:first-response`, `ph:coface-data`, `ph:ordinary-pair`.**  At a positive
ordinary case-(a) finer with a nonzero first matrix there is an active `PG` pair with its complete
physical identities; a terminal pair occurs only at `δ = v - w > 0` (negative-`δ` terminal activity
is excluded by `ph:first-response`). -/
def OrdinaryActivePairs : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.W.Nonempty → L.μ.case = .a → landingAct L →
    ∃ (s t : ℤ) (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
      L.μ.IsPhases s t ∧ OrdinaryPair L.μ s t L.δ jk jk' i ∧
        (TerminalPair L.μ s t jk i → 0 < L.δ)

/-- **`ge:terminal-signed`**, as consumed: at an active pair of a positive ordinary case-(a) finer
whose `G`-pair or `P`-pair is terminal, at `δ > 0`, `J` is literally self-rotational with its full
original mark, or an actual aligned strict chart improves the minimum held on `E`.  The theorem
covers a terminal numerator after whole antitransposition and either sign of `ε = v - s - t` after
the own-field swap (`ph:transpose`, `ph:active-dichotomy`). -/
def TerminalSigned : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t →
    OrdinaryPair L.μ s t L.δ jk jk' i → TerminalPair L.μ s t jk i → 0 < L.δ →
    Reflection L ∨ ImprovingChart L

/-- **`ge:ordinary-amplified`**, positive finer: at the wholly private ordinary active-pair
interface, the actual finite two-copy coface equation (`ph:ordinary-two-copy`, whose coframe
statement `ordinary_twoCopy_coframes` is supplied) forces literal marked reflection of `J` or an
improving chart at the original held source minimum. -/
def OrdinaryAmplified : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ)
    (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) (hph : L.μ.IsPhases s t),
    BranchCtx n F H χ ψ L → type_of% (ordinary_twoCopy_coframes L.legal hW hca hph) →
    OrdinaryPair L.μ s t L.δ jk jk' i → PrivatePair L.μ s t L.δ jk i →
    Reflection L ∨ ImprovingChart L

/-- **`ph:finite-block`, `ph:first-response`, `ph:coface-data`**, empty finer.  At an empty finer
with a nonzero first matrix there is an active `PG` pair: a proper column `j` and an available row
`i` of `J`, both positive, of weight `i + j = r - w`, with `G*_j = σ G_j` and `P*_i = σ P_i`,
`σ = ±1` (`ε = 0`). -/
def EmptyActivePairs : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.W = ∅ → landingAct L →
    ∃ (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
      properCols (cellProfile L.μ.rotate.E).2 jk' = properCols (cellProfile L.μ.E).2 jk ∧
      0 < i ∧ 0 < properCols (cellProfile L.μ.E).2 jk ∧
      (∀ x, (cellProfile L.μ.E).2.xi x ≠ i) ∧ (∀ x, (cellProfile L.μ.rotate.E).2.xi x ≠ i) ∧
      (∃ σ : ℚ, (σ = 1 ∨ σ = -1) ∧
        cofaceG (cellProfile L.μ.rotate.E).2 jk' =
          (σ : FractionRing Lambda) * cofaceG (cellProfile L.μ.E).2 jk ∧
        cofaceP (cellProfile L.μ.rotate.E).2 i =
          (σ : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 i) ∧
      i + properCols (cellProfile L.μ.E).2 jk = L.μ.period - L.w

/-- **`ge:ordinary-amplified`**, empty finer: at a strictly private empty active pair, literal
marked reflection of `J` or an improving chart at the original held source minimum. -/
def EmptyAmplified : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → L.μ.W = ∅ →
    properCols (cellProfile L.μ.rotate.E).2 jk' = properCols (cellProfile L.μ.E).2 jk →
    (∀ x, (cellProfile L.μ.E).2.xi x ≠ i) → (∀ x, (cellProfile L.μ.rotate.E).2.xi x ≠ i) →
    (∃ σ : ℚ, (σ = 1 ∨ σ = -1) ∧
      cofaceG (cellProfile L.μ.rotate.E).2 jk' =
        (σ : FractionRing Lambda) * cofaceG (cellProfile L.μ.E).2 jk ∧
      cofaceP (cellProfile L.μ.rotate.E).2 i =
        (σ : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 i) →
    0 < i → 0 < properCols (cellProfile L.μ.E).2 jk →
    i < L.μ.period → properCols (cellProfile L.μ.E).2 jk < L.μ.period →
    Reflection L ∨ ImprovingChart L

/-- The rotated finer of a positive case-(a) finer is a positive case-(a) finer of the same
period, with phases. -/
theorem rotate_caseA {μ : MarkedInner} (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) :
    μ.rotate.IsLegal ∧ μ.rotate.W.Nonempty ∧ μ.rotate.case = .a ∧
      ∃ s' t', μ.rotate.IsPhases s' t' := by
  have hl := MarkedInner.isLegal_rotate hμ
  have hW' : μ.rotate.W.Nonempty := by
    obtain ⟨x, hx⟩ := hW
    refine ⟨-(x + μ.v), ?_⟩
    change -(x + μ.v) ∈ SkewGluing.rotate μ.upper
    simp only [SkewGluing.rotate, Finset.mem_image]
    exact ⟨x + μ.v, by simp [MarkedInner.upper, mem_translate, hx], rfl⟩
  have hc : μ.rotate.case = .a := by rw [MarkedInner.rotate_case, hca]; rfl
  exact ⟨hl, hW', hc, (show μ.rotate.IsLegalNonempty from ⟨hl, hW'⟩).exists_phases⟩

/-- **The active exit at a positive case-(a) finer.** -/
theorem ordinaryActiveExit_caseA (hP : OrdinaryActivePairs) (hT : TerminalSigned)
    (hO : OrdinaryAmplified) {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hc : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a)
    (hact : landingAct L) : Reflection L ∨ ImprovingChart L := by
  obtain ⟨s, t, jk, jk', i, hph, hpair, hδ⟩ := hP n F H χ ψ L hc hW hca hact
  obtain ⟨hl', hW', hca', s', t', hph'⟩ := rotate_caseA L.legal hW hca
  obtain ⟨hjk', hi0, hine, hiN, hine', hiN', ⟨σ, -, hG, hPe⟩, hiε, hjε, -, -, hw⟩ := id hpair
  rcases ordinary_active_dichotomy L.legal hW hca hph hl' hW' hca' hph'
      (MarkedInner.period_rotate L.μ) jk jk' hjk' hi0 hine hiN hine' hiN' hG hPe hiε hjε hw with
    hter | hter | hpriv
  · exact hT n F H χ ψ L s t jk jk' i hc hW hca hph
      hpair (Or.inl hter)
      (hδ (Or.inl hter))
  · exact hT n F H χ ψ L s t jk jk' i hc hW hca hph
      hpair (Or.inr hter)
      (hδ (Or.inr hter))
  · exact hO n F H χ ψ L s t jk jk' i hW hca hph hc
      (ordinary_twoCopy_coframes L.legal hW hca hph)
      hpair hpriv

/-- **The active exit at an empty finer.**  Every active pair is private (`active_private_empty`). -/
theorem emptyActiveExit (hP : EmptyActivePairs) (hE : EmptyAmplified) {n : ℕ} {F H : Diagram}
    {χ ψ : Chart} {L : LandingData} (hc : BranchCtx n F H χ ψ L) (hW : L.μ.W = ∅)
    (hact : landingAct L) : Reflection L ∨ ImprovingChart L := by
  obtain ⟨jk, jk', i, hjk', hi0, hj0, hine, hine', hσ, hw⟩ := hP n F H χ ψ L hc hW hact
  obtain ⟨hi, hj⟩ := active_private_empty (Int.natCast_nonneg L.w) hi0 hj0 hw
  exact hE n F H χ ψ L jk jk' i hc hW hjk' hine hine' hσ hi0 hj0 hi hj

/-- The prescribed fiber at a positive case-(a) finer, from the zero and active exits. -/
theorem mainFiber_caseA (act : LandingData → Prop) (hZ : OrdinaryZeroResponse act)
    (hA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.W.Nonempty → L.μ.case = .a → act L → Reflection L ∨ ImprovingChart L)
    (hS : SelfInner) (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData)
    (hc : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) : MainFiber H χ := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  rcases hZ n F H χ ψ L s t hc hW hca hph with hact | hsh
  · rcases hA n F H χ ψ L hc hW hca hact with h | h
    · exact hS n F H χ ψ L hc h
    · exact absurd h (not_improvingChart L)
  obtain ⟨hpos, hlt⟩ := shiftNat_pos_lt L hl
  set g := Nat.gcd (shiftNat L) L.μ.period.toNat with hg
  rcases Nat.lt_or_ge g 2 with hg1 | hg2
  · have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
    have hcop : Nat.Coprime (shiftNat L) L.μ.period.toNat := by unfold Nat.Coprime; omega
    exact hS n F H χ ψ L hc (primitiveReflection L s t L.legal hW hca hph hsh hcop)
  obtain ⟨hB', hC'⟩ := nativeCycles L s t L.legal hW hca hph hsh hg2
  have hgr : g ∣ L.μ.period.toNat := Nat.gcd_dvd_right _ _
  have hglt : g < L.μ.period.toNat :=
    lt_of_le_of_lt (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) hlt
  obtain ⟨χ', h1, h2, h3, -⟩ := ordinary_fold L.legal hW hca hph hg2 hgr hglt hB' hC'
  have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg L.legal.period_pos.le
  refine absurd ⟨χ', h1, h2, ?_, ?_⟩ (not_improvingChart L)
  · rw [h3, ← hrc]; exact_mod_cast hgr
  · rw [h3, ← hrc]; exact_mod_cast hglt

/-- **`OrdinaryActiveExit landingAct`** from the active pairs, `ge:terminal-signed` and
`ge:ordinary-amplified`.  The case-(b) exit is the prescribed fiber by `ordinaryCaseB`. -/
theorem ordinaryActiveExit_of_pairs (hP : OrdinaryActivePairs) (hT : TerminalSigned)
    (hO : OrdinaryAmplified) (hEP : EmptyActivePairs) (hE : EmptyAmplified)
    (hZ : OrdinaryZeroResponse landingAct) (hS : SelfInner) :
    OrdinaryActiveExit landingAct := by
  intro n F H χ ψ L hc hmix hact
  by_cases hW : L.μ.W = ∅
  · exact Or.inr (emptyActiveExit hEP hE hc hW hact)
  have hWn : L.μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
  have hA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.W.Nonempty → L.μ.case = .a → landingAct L → Reflection L ∨ ImprovingChart L :=
    fun _ _ _ _ _ _ hc hW hca hact => ordinaryActiveExit_caseA hP hT hO hc hW hca hact
  cases hcase : L.μ.case with
  | a => exact Or.inr (ordinaryActiveExit_caseA hP hT hO hc hWn hcase hact)
  | b =>
    exact Or.inl (ordinaryCaseB (mainFiber_caseA landingAct hZ hA hS) n F H χ ψ L hc hWn hcase)
  | c => exact absurd (by rw [hcase]; exact Or.inl rfl) hmix
  | d => exact absurd (by rw [hcase]; exact Or.inr rfl) hmix

end SkewRibbonRecognition
