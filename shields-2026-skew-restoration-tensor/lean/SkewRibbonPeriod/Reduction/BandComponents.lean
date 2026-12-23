-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/BandComponents.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/BandComponents.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/BandComponents.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CoincidentCoreChain
import SkewRibbonPeriod.Reduction.CounterpartCharge

/-!
# Every internal marked band carries a component

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, "The whole marked-band determinant"): "An original coincident ribbon seam has
whole height `Ω_r + 1` on its marked band.  The `g`-periodic height propagates this to every
internal marked band.  Each such band is consequently one connected actual proper component `B_i`
of span `u`."

* `frame_height_two`: on the frame chart of the coincident source the first internal block has
  height at least two at its marked residue `0` (`height_compose_coin`, a row outer of height one).
* `height_two_of_hasP`: `𝒫(g, u)` carries that height to the marked residue `0` of every internal
  band `1 ≤ i < L`.
* `bandComponents_nonempty`: every internal band has an interior component confined to its window
  `[i g, i g + u - 1]`, since the diagonals `i g - 1` and `i g + u` of `𝒫(g, u)` are singletons and
  carry no interior cell.
* `CoincidentBandClass`: the analytic half of `CoincidentMarkedClass`, that all band components
  share one Schur class.  `coincidentMarkedClass_of_bandClass` assembles the marked class from it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **Height two on the first internal block of the frame.** -/
theorem frame_height_two {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hfr : ReaderFrame S χS A B g u m j k L r) :
    2 ≤ SkewGluing.height S (minContent S + ((A * g : ℕ) : ℤ)) := by
  obtain ⟨hχS, ⟨t, hSt⟩, -⟩ := hfr.minimal
  have hwpos : 0 < χS.ω.width := by rw [hfr.width]; have := hfr.width_two; omega
  have hW : χS.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : χS.ω.width = 0 := by simp [width, span, contents, h]
    omega
  have hl : χS.ω.IsLegalNonempty := ⟨hχS.2.2.2, hW⟩
  obtain ⟨s, t', hph⟩ := hl.exists_phases
  have hst : s = t' := by
    obtain ⟨e1, e2⟩ := phase_eq hl hph
    rw [← e1, ← e2]
    exact hfr.coincident.1
  rw [← hst] at hph
  have hmix : ¬ χS.ω.case.IsMixed := by
    rw [hfr.case_a]; simp [AttachCase.IsMixed]
  have hD := hχS.1
  have hP : IsConnectedSkew (χS.ω.compose χS.D) := hχS.2.2.2.isConnectedSkew_compose hD
  have hper := hfr.period
  have hp : 0 < χS.ω.period := hχS.2.2.2.period_pos
  have hm2 := hfr.outer_two
  have hspD := hfr.outer_span
  have hs1 : 1 ≤ s := hph.1
  have key := height_compose_coin hl hmix hph hD (j := 1) (a := 0) le_rfl hp (by norm_num)
    (by rw [hspD]; exact_mod_cast (by omega : 1 < m)) (fun _ => le_rfl)
  have hwz : (0 : ℤ) < χS.ω.widthZ := by
    have : χS.ω.widthZ = (χS.ω.width : ℤ) := rfl
    omega
  rw [if_pos ⟨hwz, by omega⟩] at key
  have hE : χS.ω.E.Nonempty := hχS.2.2.2.1.1.2.1
  have h1 : χS.ω.lo 0 ≤ χS.ω.hi 0 := by
    unfold MarkedInner.lo MarkedInner.hi
    rw [add_zero]
    exact diagLo_le_diagHi (minContent_mem hE)
  have h2 : 1 ≤ SkewGluing.height χS.D (minContent χS.D + 1 - 1) := by
    unfold SkewGluing.height
    rw [add_sub_cancel_right]
    have := diagLo_le_diagHi (minContent_mem hD.2.1)
    omega
  have hspP : ((A * g : ℕ) : ℕ) < span (χS.ω.compose χS.D) := by
    have := hfr.span_eq
    rw [hSt, span_translate] at this
    change span χS.parent > _
    rw [this]
    rcases hfr.regime with ⟨-, -⟩ | ⟨-, -, -, -⟩ <;>
    · rw [hfr.L_eq]
      have : A * g < m * A * g := by
        have : 1 * (A * g) < m * (A * g) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by have := hfr.A_two; omega)
            (by have := hfr.width_lt; omega))
        nlinarith
      omega
  rw [hSt]
  change 2 ≤ SkewGluing.height (SkewGluing.translate t (χS.ω.compose χS.D))
    (minContent (SkewGluing.translate t (χS.ω.compose χS.D)) + ((A * g : ℕ) : ℤ))
  rw [height_translate_at hP t hspP]
  have e : ((A * g : ℕ) : ℤ) = 1 * χS.ω.period + 0 := by rw [hper]; ring
  rw [e, key]
  omega

/-- **`𝒫(g, u)` carries the height at the marked residue `0` across the internal bands.** -/
theorem height_band_eq {S : Diagram} {g u L : ℕ} (hH : HasPHeights S g u) (hL : span S / g = L)
    (hug : u < g) {i₁ i₂ : ℕ} (h1 : 1 ≤ i₁) (h2 : i₁ ≤ i₂) (h3 : i₂ < L) :
    SkewGluing.height S (minContent S + ((i₂ * g : ℕ) : ℤ)) =
      SkewGluing.height S (minContent S + ((i₁ * g : ℕ) : ℤ)) := by
  obtain ⟨-, -, -, hper, -⟩ := hH
  rw [hL] at hper
  induction i₂, h2 using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [← ih (by omega)]
    have := hper (i * g) (by nlinarith) (by
      have : (i + 1) * g < L * g := Nat.mul_lt_mul_of_pos_right h3 (by omega)
      nlinarith)
    rw [show (i + 1) * g = i * g + g by ring]
    exact_mod_cast this

/-- An interior cell lies on a diagonal of height at least two, and conversely. -/
theorem exists_interior_of_height {S : Diagram} (hS : IsSkew S) {c : ℤ} (hc : c ∈ contents S)
    (h : 2 ≤ SkewGluing.height S c) : ∃ x ∈ interior S, content x = c := by
  have hl := diagLo_le_diagHi hc
  refine ⟨(diagLo S c, diagLo S c + c), ?_, by simp [content]⟩
  unfold SkewGluing.height at h
  refine Finset.mem_filter.mpr ⟨(hS.mem_diag_iff).mpr ⟨hc, le_rfl, hl⟩, ?_⟩
  have : (diagLo S c, diagLo S c + c) + eCell = (diagLo S c + 1, (diagLo S c + 1) + c) := by
    simp [eCell]; ring
  rw [this]
  exact (hS.mem_diag_iff).mpr ⟨hc, by omega, by omega⟩

/-- **Every internal band carries a component confined to its window.** -/
theorem bandComponents_nonempty {S : Diagram} {g u L : ℕ} (hH : HasPHeights S g u)
    (hL : span S / g = L) (hug : u < g) (hu : 0 < u)
    (h2 : ∀ i, 1 ≤ i → i < L → 2 ≤ SkewGluing.height S (minContent S + ((i * g : ℕ) : ℤ)))
    {i : ℕ}
    (hi1 : 1 ≤ i) (hiL : i < L) : (bandComponents S g u i).Nonempty := by
  have hS := hH.1
  obtain ⟨-, -, hN, -, hsing⟩ := hH
  rw [hL] at hN hsing
  have hsp := span_eq_of_isConnectedSkew hS
  have hc : ∀ {k : ℤ}, k ∈ contents S ↔ minContent S ≤ k ∧ k ≤ maxContent S :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hS).mem_contents_iff (k := k)
  set c := minContent S + ((i * g : ℕ) : ℤ) with hcdef
  have hcS : c ∈ contents S := by
    rw [hc]
    have : (i * g : ℕ) < span S := by
      rw [hN]; have : i * g < L * g := Nat.mul_lt_mul_of_pos_right hiL (by omega); omega
    constructor <;> push_cast at this ⊢ <;> omega
  obtain ⟨x, hxI, hxc⟩ := exists_interior_of_height hS.1 hcS (h2 i hi1 hiL)
  obtain ⟨C, hCm, hxC⟩ : ∃ C ∈ edgeComponents (interior S), x ∈ C := by
    classical
    exact ⟨_, mem_edgeComponents.mpr ⟨x, hxI, rfl⟩,
      Finset.mem_filter.mpr ⟨hxI, Relation.ReflTransGen.refl⟩⟩
  have hCc := isEdgeConnected_component hCm
  -- the two adjacent singleton diagonals carry no interior cell
  have hsg1 := (hsing (i - 1) (by omega)).2
  have hsg2 := (hsing i hiL).1
  rw [isSingletonAt_iff_height] at hsg1 hsg2
  have e1 : (((((i - 1) + 1) * g - 1 : ℕ)) : ℤ) = ((i * g : ℕ) : ℤ) - 1 := by
    have : 1 ≤ i * g := Nat.mul_pos (by omega) (by omega)
    rw [show i - 1 + 1 = i by omega]; push_cast [Nat.cast_sub this]; ring
  have e2 : (((u + i * g : ℕ)) : ℤ) = ((i * g : ℕ) : ℤ) + u := by push_cast; ring
  rw [e1] at hsg1
  rw [e2] at hsg2
  have hav : ∀ y ∈ C, content y ≠ c - 1 ∧ content y ≠ c + u := by
    intro y hy
    have := height_ge_two_of_interior (component_subset hCm hy)
    constructor
    · intro he; rw [he, hcdef, show minContent S + ((i * g : ℕ) : ℤ) - 1 =
        minContent S + (((i * g : ℕ) : ℤ) - 1) by ring] at this; omega
    · intro he; rw [he, hcdef, add_assoc] at this; omega
  have hu0 : (0 : ℤ) < u := by exact_mod_cast hu
  have hbt := component_contents_between hCc hxC (lo := c - 1) (hi := c + u)
    (by rw [hxc]; linarith) (by rw [hxc]; linarith) hav
  refine ⟨C, Finset.mem_filter.mpr ⟨hCm, ⟨x, hxC⟩, fun y hy => ?_⟩⟩
  have := hbt y hy
  constructor <;> omega

/-- **The geometric half of the marked class**: every internal band of the coincident source
carries a component confined to its window. -/
theorem coincident_bands_nonempty (hCh : CoincidentCoreChain) {n : ℕ} {F H : Diagram}
    {χ χ' : Chart} (c : Comparison n F H χ χ') {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hnd : ¬ c.q ∣ c.p) (hcase : CoincidentCase c)
    (hS : CoincidentSource c S χS A B g u m j k L r) {i : ℕ} (hi1 : 1 ≤ i) (hiL : i < L) :
    (bandComponents S g u i).Nonempty := by
  have hH := coincident_heights hCh c hnd hcase hS
  have hfr := hS.frame
  have hug := hfr.width_lt
  have hg : 0 < g := by omega
  have hL : span S / g = L := by
    rw [hfr.span_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hug, zero_add]
  have hAL : A < L := by
    rw [hfr.L_eq]; have := hfr.outer_two; have := hfr.A_two; nlinarith
  refine bandComponents_nonempty hH hL hug (by have := hfr.width_two; omega) (fun i' h1 h2 => ?_) hi1 hiL
  have h0 := frame_height_two hfr
  have hA1 : 1 ≤ A := by have := hfr.A_two; omega
  rcases le_total i' A with h | h
  · rw [height_band_eq hH hL hug h1 h hAL] at h0; exact h0
  · rw [height_band_eq hH hL hug hA1 h h2]; exact h0

/-- **The single class of the band components** (`lem:mark-pair`, `lem:one-coincident-entry`,
"All internal marked components on both parents have one common entire Schur class"): the
analytic half of `CoincidentMarkedClass`. -/
def CoincidentBandClass : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r →
      ∃ φ : Lambda, ∀ i, 1 ≤ i → i < L → ∀ C ∈ bandComponents S g u i, cellSchur C = φ

/-- **`CoincidentMarkedClass` from the band class.** -/
theorem coincidentMarkedClass_of_bandClass (hB : CoincidentBandClass) : CoincidentMarkedClass := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS
  obtain ⟨φ, hφ⟩ := hB c S χS A B g u m j k L r hnd hcase hS
  exact ⟨φ, fun i h1 h2 =>
    ⟨coincident_bands_nonempty coincidentCoreChain c hnd hcase hS h1 h2, hφ i h1 h2⟩⟩

/-- **`thm:reduction`**, with the marked class reduced to its analytic half and the clock to the
line outer and the sign of the counterpart. -/
theorem reduction_of_band_class (hAR : AlignedReconstruction) (hRC : RibbonClassification)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hB : CoincidentBandClass)
    (hL : CounterpartLineOuter) (hS : CounterpartChargeSign) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_counterpart hAR hRC hEmp hZ1 hZ2 hF hT (coincidentMarkedClass_of_bandClass hB)
    hL hS hSync c

end SkewRibbonPeriod
