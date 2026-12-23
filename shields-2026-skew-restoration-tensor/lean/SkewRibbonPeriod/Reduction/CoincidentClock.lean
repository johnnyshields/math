-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoincidentClock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoincidentClock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoincidentClock.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CoincidentCoreChain
import SkewRibbonPeriod.Empty.RowPower

/-!
# The clock of a line chart, and the original clock on the coincident source

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`eq:whole-observers`): "For an ordinary case-(a) line chart with `J` cells and phase offset
`θ = s_f - t_f`, the clock is `λ = ε q (J - 1) + θ`, `ε = 1` for a row, `ε = -1` for a column.
Indeed composition covariance acts on `h_J` or `e_J` ... A mixed chart instead supplies
`δ_q Q_S = 0`", and appendix "Positive coincident attachment phases" (`eq:all-coincident-clocks`):
"For the one-coincident entry the wide row chart has width `u + k g` and phase difference `k g`;
its actual ordinary-(a) clock is `B g (j - 1) + k g = r g`.  The actual ordinary-(b) transported
ratio is its negative.  An original mixed chart supplies the Hall zero."

* `line_chart_clock`: for a legal ordinary mark `η` of period `p` with read-outer offset `θ` and a
  connected outer whose read-outer function is `h_J` (resp. `e_J`), the clocked derivation
  `𝔇_p(λ)` kills `s_{D ∘_η E}` at `λ = p (J - 1) + θ` (resp. `λ = -p (J - 1) + θ`).  The read-outer
  convention covers case (b) through `ι`, so `ε` is the sign of the read-outer line.
* `clockDer_schurInvolution`: `𝔇_q(λ) ι = (-1)^q ι 𝔇_q(-λ)`, which is why the signed clock of a
  whole antitransposition is the negative one.
* `LineCharge η D u`: the outer is a line and the read-outer offset is `±(w - u)`, the sign that of
  the read-outer line: the signed form of `eq:coincident-charge` together with the line outer of
  the counterpart.  `clock_of_lineCharge`: then `𝔇_p(± (N - p - u))` kills the parent function,
  `N` its span.
* `CoincidentCounterpartCharge`: an ordinary counterpart of the coincident source carries
  `LineCharge` at the coincident width (a mixed counterpart supplies the Hall zero unconditionally,
  `mixed_period_derivative_zero`).  `coincidentClock_of_charge`: it gives `CoincidentClock`, and
  `reduction_of_coincident_parts_charge` is the reduction with the clock so replaced.
  `LineCharge` is invariant under whole antitransposition, since `AT(D ∘_η E) = D ∘_{η^{AT}} AT(E)`
  turns the read-outer `h_J` into `ι h_J` and negates the offset.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan MvPolynomial SkewMarkedFactor

theorem hallDer_eq_pDeriv (q : ℕ) : Response.hallDer q = pDeriv q := rfl

theorem readoutMap_C (η : MarkedInner) (a : ℚ) : readoutMap η (C a) = C a := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem schurInvolution_C (a : ℚ) : schurInvolution (C a) = C a := by
  simp [schurInvolution, MvPolynomial.algebraMap_eq]

/-- **`𝔇_q(λ)` against `ι`.** -/
theorem clockDer_schurInvolution {q : ℕ} (hq : 0 < q) (lam : ℚ) (f : Lambda) :
    Response.clockDer q lam (schurInvolution f) =
      (-1) ^ q * schurInvolution (Response.clockDer q (-lam) f) := by
  rw [clockDer_eq_wDeriv_sub q hq, clockDer_eq_wDeriv_sub q hq, Derivation.sub_apply,
    Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, wDeriv_schurInvolution,
    pDeriv_schurInvolution hq, smul_eq_C_mul, smul_eq_C_mul, map_sub, map_mul, schurInvolution_C]
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ, C_neg]
  ring

/-- The clock reading of composition covariance, before choosing the line. -/
theorem clock_of_readout {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) {D : Diagram}
    (hD : IsConnectedSkew D) {x : Lambda} {lam : ℚ} (h1 : pDeriv 1 (readoutOuter η D) = x)
    (h2 : mixedOp (η.period : ℚ) ((readoutOffset η : ℤ) : ℚ) 1 (readoutOuter η D) = C lam * x) :
    Response.clockDer η.period.toNat lam (cellSchur (η.compose D)) = 0 := by
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  obtain ⟨hhall, hcov, -, -⟩ := ordinary_covariance hη ho
  obtain ⟨hNp, hNw⟩ := fullNormalizer_killed hη (k := 1) one_pos D
  rw [one_mul] at hNp hNw
  have hN0 := fullNormalizer_ne_zero hη D
  have hRO := readoutMap_outer hη hD
  have e1 := hcov 1 le_rfl (readoutOuter η D)
  have e2 := hhall 1 le_rfl (readoutOuter η D)
  rw [one_mul, pow_one, hRO, derivation_mul_of_killed _ hNw, h2, map_mul, readoutMap_C] at e1
  rw [one_mul, pow_one, hRO, derivation_mul_of_killed _ hNp, h1] at e2
  have key : fullNormalizer η D * Response.clockDer η.period.toNat lam
      (cellSchur (η.compose D)) = 0 := by
    rw [clockDer_eq_wDeriv_sub _ hp, Derivation.sub_apply, Derivation.smul_apply, mul_sub, e1,
      smul_eq_C_mul]
    linear_combination (-(C lam : Lambda)) * e2
  exact (mul_eq_zero.mp key).resolve_left hN0

/-- **The clock of a line chart** (`eq:whole-observers`). -/
theorem line_chart_clock {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) {D : Diagram}
    (hD : IsConnectedSkew D) {J : ℕ} (hJ : 1 ≤ J) :
    (readoutOuter η D = hPos J → Response.clockDer η.period.toNat
      ((η.period : ℚ) * ((J : ℚ) - 1) + ((readoutOffset η : ℤ) : ℚ))
      (cellSchur (η.compose D)) = 0) ∧
    (readoutOuter η D = schurInvolution (hPos J) → Response.clockDer η.period.toNat
      (-((η.period : ℚ) * ((J : ℚ) - 1)) + ((readoutOffset η : ℤ) : ℚ))
      (cellSchur (η.compose D)) = 0) := by
  have hp1 : pDeriv 1 (hPos J) = hPos (J - 1) := by simp [pDeriv_hPos one_pos, hJ]
  have hw1 : wDeriv 1 (hPos J) = C (((J : ℚ) - 1)) * hPos (J - 1) := by
    rw [wDeriv_hPos 1 (by omega)]
    by_cases h : 1 < J
    · simp [h]
    · have : J = 1 := by omega
      subst this; simp
  constructor
  · intro hf
    refine clock_of_readout hη ho hD (x := hPos (J - 1)) (by rw [hf, hp1]) ?_
    rw [hf, mixedOp_apply, hw1, hp1, C_add, C_mul]
    ring
  · intro hf
    refine clock_of_readout hη ho hD (x := schurInvolution (hPos (J - 1)))
      (by rw [hf, pDeriv_schurInvolution one_pos, hp1]; simp) ?_
    rw [hf, mixedOp_apply, wDeriv_schurInvolution, pDeriv_schurInvolution one_pos, hw1, hp1,
      map_mul, schurInvolution_C, C_add, C_neg, C_mul]
    ring

/-- **The signed charge of a line counterpart**: the outer is a line and the read-outer offset is
`w - u` on a read-outer row, `u - w` on a read-outer column. -/
def LineCharge (η : MarkedInner) (D : Diagram) (u : ℕ) : Prop :=
  IsLine D ∧
    ((readoutOuter η D = hPos D.card ∧ readoutOffset η = (η.width : ℤ) - u) ∨
      (readoutOuter η D = schurInvolution (hPos D.card) ∧ readoutOffset η = (u : ℤ) - η.width))

/-- **The clock of a charged line chart.** -/
theorem clock_of_lineCharge {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary)
    {D : Diagram} (hD : IsConnectedSkew D) {u : ℕ} (h : LineCharge η D u) :
    Response.clockDer η.period.toNat
        (((span (η.compose D) : ℤ) - η.period - u : ℤ) : ℚ) (cellSchur (η.compose D)) = 0 ∨
      Response.clockDer η.period.toNat
        (-(((span (η.compose D) : ℤ) - η.period - u : ℤ) : ℚ)) (cellSchur (η.compose D)) = 0 := by
  obtain ⟨hl, hc⟩ := h
  have hJ : 1 ≤ D.card := Finset.card_pos.mpr hD.2.1
  have hcs := card_eq_span_of_line hl
  have hsp := MarkedInner.span_compose hD hη
  rw [← hcs] at hsp
  obtain ⟨c1, c2⟩ := line_chart_clock hη ho hD hJ
  rcases hc with ⟨hf, hθ⟩ | ⟨hf, hθ⟩
  · left
    have := c1 hf
    convert this using 2
    rw [hθ, hsp]; push_cast; ring_nf
  · right
    have := c2 hf
    convert this using 2
    rw [hθ, hsp]; push_cast; ring_nf

/-- An ordinary counterpart of the coincident source is a charged line chart. -/
def CounterpartCharge (ρ : Chart) (u : ℕ) : Prop :=
  ρ.ω.IsOrdinary → LineCharge ρ.ω ρ.D u

/-- **The counterpart charge** (`lem:coincident-width`, `eq:coincident-charge`, with the line
outer and phase sign of `lem:one-coincident-entry` and of the primitive two-coincident regime):
the original chart opposite the coincident source, when ordinary, carries `LineCharge` at the
coincident width `u`. -/
def CoincidentCounterpartCharge : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r →
      (markKind χ.ω = .coincident → IsTransportOf S F → χ'.period = ((B * g : ℕ) : ℤ) →
        CounterpartCharge χ' u) ∧
      (markKind χ'.ω = .coincident → IsTransportOf S H → χ.period = ((B * g : ℕ) : ℤ) →
        CounterpartCharge χ u)

/-- The function of a transport of `P` is that of `P` or its image under `ι`. -/
theorem cellSchur_of_transport {S P : Diagram} (h : IsTransportOf S P) :
    cellSchur S = cellSchur P ∨ cellSchur S = schurInvolution (cellSchur P) := by
  obtain ⟨t, rfl | rfl⟩ := h
  · exact Or.inl (cellSchur_translate t P)
  · exact Or.inr (by rw [cellSchur_translate, cellSchur_antitranspose])

theorem span_of_transport {S P : Diagram} (h : IsTransportOf S P) : span S = span P := by
  obtain ⟨t, rfl | rfl⟩ := h
  · exact span_translate t
  · rw [span_translate, span_antitranspose]

/-- `ClockEquation` is closed under `ι`. -/
theorem ClockEquation.of_function {S S' : Diagram} {B g r : ℕ} (hBg : 0 < B * g)
    (h : cellSchur S' = schurInvolution (cellSchur S)) (hS : ClockEquation S B g r) :
    ClockEquation S' B g r := by
  unfold ClockEquation at hS ⊢
  rw [h, clockDer_schurInvolution hBg, clockDer_schurInvolution hBg, hallDer_eq_pDeriv,
    pDeriv_schurInvolution hBg]
  rw [hallDer_eq_pDeriv] at hS
  rcases hS with e | e | e
  · right; left; rw [neg_neg, e]; simp
  · left; rw [e]; simp
  · right; right; rw [e]; simp

/-- The clock equation on a source `S`, transported from a counterpart parent `Q`. -/
theorem clockEquation_of_counterpart {S P Q : Diagram} {ρ χS : Chart} {A B g u m j k L r : ℕ}
    (hfr : ReaderFrame S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q)
    (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ))
    (hch : CounterpartCharge ρ u) : ClockEquation S B g r := by
  have hleg := hρ.2.2.2
  have hg : 0 < g := by have := hfr.width_two; have := hfr.width_lt; omega
  have hBg : 0 < B * g := Nat.mul_pos (by have := hfr.B_two; omega) hg
  have hpn : ρ.ω.period.toNat = B * g := by
    have : ρ.ω.period = ((B * g : ℕ) : ℤ) := hper
    rw [this, Int.toNat_natCast]
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  have hCc : IsConnectedSkew (ρ.ω.compose ρ.D) := hleg.isConnectedSkew_compose hρ.1
  obtain ⟨tQ, hQ⟩ := hρQ
  have sQ : cellSchur Q = cellSchur (ρ.ω.compose ρ.D) := by
    rw [hQ, cellSchur_translate]; rfl
  have hspC : span (ρ.ω.compose ρ.D) = L * g + u := by
    rw [← hfr.span_eq, span_of_transport hSP, span_eq_of_cellSchur_eq hPc hQc hs, hQ,
      span_translate]; rfl
  have hBL : B ≤ L := by
    rcases hfr.regime with ⟨h1, -⟩ | ⟨-, h2, -, h3⟩
    · rw [h1]; have := hfr.A_two; nlinarith
    · rw [h3]; nlinarith
  -- the equation on the composite
  have hC : ClockEquation (ρ.ω.compose ρ.D) B g r := by
    unfold ClockEquation
    by_cases hm : ρ.ω.case.IsMixed
    · right; right
      have := mixed_period_derivative_zero hleg.readoutLegal hm hρ.1 (k := 1) one_pos
      rw [one_mul, hpn] at this
      rw [hallDer_eq_pDeriv]; exact this
    · have hθ : ((((span (ρ.ω.compose ρ.D) : ℤ) - ρ.ω.period - u : ℤ)) : ℚ) =
          ((r * g : ℕ) : ℚ) := by
        have hp' : ρ.ω.period = ((B * g : ℕ) : ℤ) := hper
        rw [hspC, hp', hfr.range_eq]
        push_cast
        rw [Nat.cast_sub hBL]
        ring
      have hcl := clock_of_lineCharge hleg hm hρ.1 (hch hm)
      rw [hpn, hθ] at hcl
      rcases hcl with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  -- transport to `S`
  have sP : cellSchur P = cellSchur (ρ.ω.compose ρ.D) := by rw [hs, sQ]
  rcases cellSchur_of_transport hSP with e | e
  · unfold ClockEquation at hC ⊢; rw [e, sP]; exact hC
  · exact hC.of_function hBg (by rw [e, sP])

/-- **`eq:all-coincident-clocks` from the counterpart charge.** -/
theorem coincidentClock_of_charge (hch : CoincidentCounterpartCharge) : CoincidentClock := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  obtain ⟨h1, h2⟩ := hch c S χS A B g u m j k L r hnd hcase hS
  rcases hS.side with ⟨hk, hT, -, hq, -⟩ | ⟨hk, hT, -, hp, -⟩
  · exact clockEquation_of_counterpart hS.frame hT hFc c.minH.1 c.minH.2.1 c.schur hq
      (h1 hk hT hq)
  · exact clockEquation_of_counterpart hS.frame hT hHc c.minF.1 c.minF.2.1 c.schur.symm hp
      (h2 hk hT hp)

/-- **`thm:reduction`**, with the coincident chain discharged and the clock reduced to the
counterpart charge. -/
theorem reduction_of_coincident_parts_charge (hAR : AlignedReconstruction)
    (hRC : RibbonClassification) (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit)
    (hMC : CoincidentMarkedClass) (hCh : CoincidentCounterpartCharge)
    (hSync : ClockSynchronization) {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_coincident_parts_chain hAR hRC hEmp hZ1 hZ2 hF hT hMC
    (coincidentClock_of_charge hCh) hSync c

end SkewRibbonPeriod
