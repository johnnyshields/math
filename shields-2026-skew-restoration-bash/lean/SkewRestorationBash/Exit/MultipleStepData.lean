/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleRunFlags
import SkewRestorationBash.Exit.MultipleRunAssembly
import SkewRestorationBash.Exit.MultipleAssembly
import SkewRestorationBash.Exit.MultipleSweepChild

/-!
# The step of the sweep from a run

`gapPositions_of_numerator` asks for the equal label sets of the numerator window and the reference
window (`hflags`).  `window_flags_of_run_conclusion` produces them from the conclusion of
`gap_run_returns` at the node of the window.  `gapPositions_of_run` is the composite, and
`GapStepData` is the bundle of its hypotheses at one gap: the run (its node, edge and self equations
and its two zero values) and the identification of the node blocks with the normalized blocks of the
two windows.

`GapStepData` is an intermediate form, not a closer.  Its run fields are where the open items of the
exit sit: the node equation of the run at unknown windows is the paired identity of the grid unknowns
(BANK-104, BANK-105), and the zero value of its first edge at window 0 is BANK-93.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewAreaInduction

section Step

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- **A run of nodes.**  The data and equations `gap_run_returns` consumes, for blocks of size
`d`: the two readings' node blocks `A₁`, `A₂` over `s … s + L` against the references `F₁`, `F₂`,
the shift series `τ` with their commuting connections, the node, edge and self equations, and the
two zero values.  The node equation `hNode` is the paired identity (`rs:native-pockets`: "every
interior pair has the exact low identity \(R_j=R_0-X_j\)"), whose producer at the unknown windows
is the grid-unknown statement (BANK-104, BANK-105); `h₀` at window 0 is BANK-93. -/
structure RunNodeData (d : ℕ) where
  A₁ : ℕ → Matrix (Fin d) (Fin d) (OtherField c.top)
  A₂ : ℕ → Matrix (Fin d) (Fin d) (OtherField c.top)
  F₁ : Matrix (Fin d) (Fin d) (OtherField c.top)
  F₂ : Matrix (Fin d) (Fin d) (OtherField c.top)
  s : ℕ
  L : ℕ
  τ : ℕ → ℕ → OtherField c.top
  hτ0 : ∀ q < d, ∀ r < q, τ q r = 0
  hτq : ∀ q < d, τ q q = 1
  W₁ : ℕ → Matrix (Fin d) (Fin d) (OtherField c.top)
  W₂ : ℕ → Matrix (Fin d) (Fin d) (OtherField c.top)
  V₁ : ℕ → Matrix (Fin d) (Fin d) (OtherField c.top)
  V₂ : ℕ → Matrix (Fin d) (Fin d) (OtherField c.top)
  hW₁ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (W₁ q)
  hW₂ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (W₂ q)
  hV₁ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (V₁ q)
  hV₂ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (V₂ q)
  hNode : ∀ i ≤ L, A₁ (s + i) + A₂ (s + i) = F₁ + F₂
  hEdge : ∀ q < d, ∀ i < L,
    pathEdge (Shields.toeplitzLower (τ q) d) (W₁ q) (A₁ (s + i)) (A₁ (s + i + 1)) +
      pathEdge (Shields.toeplitzLower (τ q) d) (W₂ q) (A₂ (s + i)) (A₂ (s + i + 1)) =
    pathEdge (Shields.toeplitzLower (τ q) d) (V₁ q) F₁ F₁ +
      pathEdge (Shields.toeplitzLower (τ q) d) (V₂ q) F₂ F₂
  hSelf : ∀ q < d, ∀ i ≤ L,
    tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d)
        (A₁ (s + i)) (A₁ (s + i)) +
      tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d)
        (A₂ (s + i)) (A₂ (s + i)) =
    tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d) F₁ F₁ +
      tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d) F₂ F₂
  h₀ : A₁ s = F₁
  h₁ : A₁ (s + L) = F₁

/-- The conclusion of the run: the diagonal and upper triangle of `A₁ (s+i) − F₁` vanish. -/
theorem RunNodeData.upper_zero {d : ℕ} (R : RunNodeData c d) :
    ∀ i ≤ R.L, ∀ a b : Fin d, a.val ≤ b.val → (R.A₁ (R.s + i) - R.F₁) a b = 0 :=
  gap_run_returns c R.A₁ R.A₂ R.F₁ R.F₂ R.s R.L R.τ R.hτ0 R.hτq R.W₁ R.W₂ R.V₁ R.V₂ R.hW₁ R.hW₂
    R.hV₁ R.hV₂ R.hNode R.hEdge R.hSelf R.h₀ R.h₁

/-- **The run supplies the equal label sets of the numerator window.** -/
theorem run_flags_of_node {N M d : ℕ} {I I₀ J J' : Type*}
    [Fintype I] [Fintype I₀] [Fintype J] [Fintype J'] [DecidableEq I] [DecidableEq I₀]
    [DecidableEq J] [DecidableEq J']
    {r s' : J ↪ Fin (d + 1)} {r' s'' : J' ↪ Fin (d + 1)}
    (W : ResidueChildWindow c N (d + 1) I J r s')
    (U : ResidueChildWindow c M (d + 1) I₀ J' r' s'')
    (G : (Matrix (Fin N) (Fin N) (OtherField c.top))ˣ)
    (Gref : (Matrix (Fin M) (Fin M) (OtherField c.top))ˣ)
    (hG : (↑G : Matrix (Fin N) (Fin N) (OtherField c.top)).IsLowerTriangular)
    (hR : (↑Gref : Matrix (Fin M) (Fin M) (OtherField c.top)).IsLowerTriangular)
    (R : RunNodeData c (d + 1)) (i : ℕ) (hi : i ≤ R.L)
    (hA : R.A₁ (R.s + i) = (normalizedInverse G W.negative).submatrix (strideWindow W.fits)
      (strideWindow W.fits))
    (hF : R.F₁ = (normalizedInverse Gref U.negative).submatrix (strideWindow U.fits)
      (strideWindow U.fits)) :
    Set.range r = Set.range r' ∧ Set.range s' = Set.range s'' :=
  window_flags_of_run_conclusion c W U G Gref hG hR (R.A₁ (R.s + i)) R.F₁ hA hF
    (fun a b hab => R.upper_zero c i hi a b hab)

/-- **The constant run.**  If the actual node blocks equal the references throughout
(`A₁ i = F₁`, `A₂ i = F₂`), every equation of the run holds for the connections `W₁ = V₁`,
`W₂ = V₂`: this is the zero-defect run of an actual window against an equal reference. -/
noncomputable def RunNodeData.const {d : ℕ} (F₁ F₂ : Matrix (Fin d) (Fin d) (OtherField c.top)) (L : ℕ) :
    RunNodeData c d where
  A₁ := fun _ => F₁
  A₂ := fun _ => F₂
  F₁ := F₁
  F₂ := F₂
  s := 0
  L := L
  τ := fun q r => if q = r then 1 else 0
  hτ0 := fun q _ r hr => by simp [Nat.ne_of_gt hr]
  hτq := fun q _ => by simp
  W₁ := fun _ => 0
  W₂ := fun _ => 0
  V₁ := fun _ => 0
  V₂ := fun _ => 0
  hW₁ := fun q _ => Commute.zero_right _
  hW₂ := fun q _ => Commute.zero_right _
  hV₁ := fun q _ => Commute.zero_right _
  hV₂ := fun q _ => Commute.zero_right _
  hNode := fun i _ => rfl
  hEdge := fun q _ i _ => rfl
  hSelf := fun q _ i _ => rfl
  h₀ := rfl
  h₁ := rfl

/-- **`GapPositions` from a run.**  `gapPositions_of_numerator` with its `hflags` produced from the
conclusion of the run at the node of the numerator window. -/
theorem gapPositions_of_run {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {s₀ t₀ : ℤ} (hph : η.HasPhases s₀ t₀) {D H : Diagram} (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hspanH : span H = span D * η.period.toNat + η.width)
    {n1 nx d : ℕ} {J J' : Type*} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)}
    (Qc : CornerGluing.Profile n1) (Paux : CornerGluing.Profile nx)
    (W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n1) J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s')
    (hWr : W.rows = (Fin.succEmb n1).trans (residueProbeRows Qc))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Qc))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    (G : (Matrix (Fin ((Qc.topVar : ℕ) + 1)) (Fin ((Qc.topVar : ℕ) + 1)) (OtherField c.top))ˣ)
    (Gref : (Matrix (Fin ((Paux.topVar : ℕ) + 1)) (Fin ((Paux.topVar : ℕ) + 1))
      (OtherField c.top))ˣ)
    (hG : (↑G : Matrix (Fin ((Qc.topVar : ℕ) + 1)) (Fin ((Qc.topVar : ℕ) + 1))
      (OtherField c.top)).IsLowerTriangular)
    (hR : (↑Gref : Matrix (Fin ((Paux.topVar : ℕ) + 1)) (Fin ((Paux.topVar : ℕ) + 1))
      (OtherField c.top)).IsLowerTriangular)
    (R : RunNodeData c (d + 1)) (i : ℕ) (hi : i ≤ R.L)
    (hA : R.A₁ (R.s + i) = (normalizedInverse G W.negative).submatrix (strideWindow W.fits)
      (strideWindow W.fits))
    (hF : R.F₁ = (normalizedInverse Gref U.negative).submatrix (strideWindow U.fits)
      (strideWindow U.fits))
    {m k j : ℕ} (hrec : NativeForwardWordReceipt η Paux.cells m s₀ t₀) (hk : k < m)
    (hj : j < span D) (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    (hUs : U.start = k * η.period.toNat + (η.width + 1))
    (hZR : ∀ i : Fin (d + 1), (((W.start + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin n1 => Qc.xi x.succ) ↔
      ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ)))
    (hZC : ∀ i : Fin (d + 1), (((W.start + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin n1 => Qc.zeta x.castSucc) ↔
      ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc)))
    (hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells) :
    GapPositions η D H j :=
  gapPositions_of_numerator hη hq hph hD hH hspanH Qc Paux W U hWr hWc hUr hUc
    (run_flags_of_node c W U G Gref hG hR R i hi hA hF) hrec hk hj hdp hUs hZR hZC hpU

end Step

/-- **The data of one gap step, as a structure.**  Everything `gapPositions_of_run` consumes for the
gap `j` of the mark `η` on `D`, `H`: a selected coordinate, the numerator window `W` of the ending
child's numerator profile `Qc` and the reference window `U` of the native probe profile `Paux`
(with their embeddings), the lower triangular gauges of the two boards, the run of nodes with the
identification of the node blocks with the normalized window blocks, the native word receipt of the
reference, and the identification of the numerator's window positions with the mate's (the flag
lemmas of `MultipleAssembly`).

The fields where the open items of the exit sit are `run` (its `hNode` is the paired identity of the
grid unknowns, BANK-104 and BANK-105; its `h₀` at window 0 is BANK-93) and the gauges `G`, `Gref`.
This is an intermediate form: it does not close the exit and carries no README row. -/
structure GapStepData (η : MarkedInner) (D H : Diagram) (j : ℕ) where
  X : CornerGluing.Diagram
  hX : CornerGluing.IsConnectedSkew X
  c : SelectedCoordinate X hX
  n1 : ℕ
  nx : ℕ
  d : ℕ
  J : Type
  J' : Type
  [fJ : Fintype J]
  [dJ : DecidableEq J]
  [fJ' : Fintype J']
  [dJ' : DecidableEq J']
  r : J ↪ Fin (d + 1)
  s : J ↪ Fin (d + 1)
  r' : J' ↪ Fin (d + 1)
  s' : J' ↪ Fin (d + 1)
  Qc : CornerGluing.Profile n1
  Paux : CornerGluing.Profile nx
  W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n1) J r s
  U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s'
  hWr : W.rows = (Fin.succEmb n1).trans (residueProbeRows Qc)
  hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Qc)
  hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux)
  hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux)
  G : (Matrix (Fin ((Qc.topVar : ℕ) + 1)) (Fin ((Qc.topVar : ℕ) + 1)) (OtherField c.top))ˣ
  Gref : (Matrix (Fin ((Paux.topVar : ℕ) + 1)) (Fin ((Paux.topVar : ℕ) + 1))
    (OtherField c.top))ˣ
  hG : (↑G : Matrix (Fin ((Qc.topVar : ℕ) + 1)) (Fin ((Qc.topVar : ℕ) + 1))
    (OtherField c.top)).IsLowerTriangular
  hR : (↑Gref : Matrix (Fin ((Paux.topVar : ℕ) + 1)) (Fin ((Paux.topVar : ℕ) + 1))
    (OtherField c.top)).IsLowerTriangular
  run : RunNodeData c (d + 1)
  node : ℕ
  hnode : node ≤ run.L
  hA : run.A₁ (run.s + node) = (normalizedInverse G W.negative).submatrix (strideWindow W.fits)
    (strideWindow W.fits)
  hF : run.F₁ = (normalizedInverse Gref U.negative).submatrix (strideWindow U.fits)
    (strideWindow U.fits)
  s₀ : ℤ
  t₀ : ℤ
  m : ℕ
  k : ℕ
  hph : η.HasPhases s₀ t₀
  hrec : NativeForwardWordReceipt η Paux.cells m s₀ t₀
  hk : k < m
  hdp : η.width + 1 + (d + 1) = η.period.toNat
  hUs : U.start = k * η.period.toNat + (η.width + 1)
  hZR : ∀ i : Fin (d + 1), (((W.start + i.val : ℕ) : ℤ) ∈
      Set.range (fun x : Fin n1 => Qc.xi x.succ) ↔
    ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ∈
      Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ))
  hZC : ∀ i : Fin (d + 1), (((W.start + i.val : ℕ) : ℤ) ∈
      Set.range (fun x : Fin n1 => Qc.zeta x.castSucc) ↔
    ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ∈
      Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc))
  hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells

attribute [instance] GapStepData.fJ GapStepData.dJ GapStepData.fJ' GapStepData.dJ'

/-- A gap step yields the position sets at its gap. -/
theorem GapStepData.positions {η : MarkedInner} {D H : Diagram} {j : ℕ}
    (S : GapStepData η D H j) (hη : η.IsLegal) (hq : 2 ≤ η.period) (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hspanH : span H = span D * η.period.toNat + η.width)
    (hj : j < span D) : GapPositions η D H j :=
  gapPositions_of_run S.c hη hq S.hph hD hH hspanH S.Qc S.Paux S.W S.U S.hWr S.hWc S.hUr S.hUc
    S.G S.Gref S.hG S.hR S.run S.node S.hnode S.hA S.hF S.hrec S.hk hj S.hdp S.hUs S.hZR S.hZC
    S.hpU

/-- **The packed exit from gap steps.**  `multiple_packed_exit_of_sweep_child` with its step produced
from `GapStepData` at every gap where a child ends.  The remaining hypotheses are those of the
sweep itself; the inputs of the exit are the `GapStepData` records. -/
theorem multiple_packed_exit_of_steps {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hk : hasInteriorTopology χ.D .multipleNoncell)
    (hpk : MultiplePacked χ.D) (hnl : ¬ LineInner χ.ω) (hwpos : 0 < χ.ω.width)
    (hsteps : ∀ ω : MarkedInner, (ω = χ.ω ∨ ω = χ.ω.rotate) → ∀ j : ℕ, 1 ≤ j →
      j + 1 < span χ.D → ChildEnds χ H j → (∀ j' : ℕ, 1 ≤ j' → j' < j → GapWordsAt χ ω H j') →
        Nonempty (GapStepData ω χ.D H j)) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  have hFc : IsConnectedSkew F := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hq0 : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).period_toNat] at hnat
    exact hnat
  have hpz := Int.toNat_of_nonneg hω0.period_pos.le
  have hspanF : (span F : ℤ) = span χ.D * χ.ω.period + χ.ω.widthZ := by
    rw [ht0, span_translate]
    exact MarkedInner.span_compose_Z hω0 hD
  have hspanH : span F = span H := span_eq_of_cellSchur_eq hFc hH hs
  have hspan : span H = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    have : (span H : ℤ) = ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by
      push_cast
      rw [← hspanH, hspanF, hpz]
      rfl
    exact_mod_cast this
  refine multiple_packed_exit_of_sweep_child hJ hχ hn hH hs hk hpk hnl hwpos ?_
  intro ω hωm j hj1 hj2 hce hprev
  have hη : ω.IsLegal := by
    rcases hωm with rfl | rfl
    · exact hω0
    · exact MarkedInner.isLegal_rotate hω0
  have hper : ω.period = χ.ω.period := by
    rcases hωm with rfl | rfl <;> rfl
  have hwid : ω.width = χ.ω.width := by
    rcases hωm with rfl | rfl
    · rfl
    · exact MarkedInner.width_rotate _
  obtain ⟨S⟩ := hsteps ω hωm j hj1 hj2 hce hprev
  exact S.positions hη (by rw [hper]; exact hq0) hD hH
    (by rw [hper, hwid]; exact hspan) (by omega)

end SkewRestorationBash
