/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleStepData
import SkewRestorationBash.Exit.MultipleReflectedRun
import SkewRestorationBash.Exit.MultipleReadings
import SkewRestorationBash.Exit.MultiplePeriodicWindow

/-!
# The step of the sweep with the run tied to the board

`GapStepData` ties one node of its run to a window and leaves the other nodes, the second reading,
the right seed and the caps free.  `GapRunStep` carries the clauses of the paper's run
(`rs:native-pockets`, `rs:regular-end-seed`) that are producible from real windows:

* the forward blocks `A₁ i = G⁻¹ P_{B_i} G` at every node are the windows of the one numerator
  board at the consecutive central bands `I_{a₀/p + i}`, with the caps `G`, `C` lower Toeplitz
  matrices of two series with constant term `1`;
* the reflected blocks `A₂ i = C⁻¹ (P_{B_{L-i}})^* C` are the half-turn of the mirrored window, so
  the second reading is the half-turn of the same board (`normalized_window_halfTurn`);
* the references are `F₁ = G⁻¹ P G` and `F₂ = C⁻¹ P^* C` for the native block `P`;
* the unknown node lies strictly between the two seeds (`0 < node < L`), the left seed is native
  (`h₀`), and the right seed is not assumed: it is derived from the node equation and the
  half-turn (`hrefl_of_node`), as in `gap_run_returns_halfTurn`;
* the actual complete cuts at the two ends of every central band of the run.

What stays a hypothesis is the content of the open items: the node equation `hNode` (the paired
identity of the grid unknowns), the adjacent and diagonal equations with their connections, and the
native left seed.  `GapRunStep.toStepData` is the bridge to `GapStepData`, so
`multiple_packed_exit_of_steps` applies to it unchanged.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewAreaInduction Shields

section Helpers

variable {N : ℕ} {K : Type*}

/-- The `d × d` block of `M` at the window starting at `a`, zero where the window leaves `Fin N`. -/
def windowBlock [Zero K] (M : Matrix (Fin N) (Fin N) K) (a d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun x y =>
    if hx : a + x.val < N then
      (if hy : a + y.val < N then M ⟨a + x.val, hx⟩ ⟨a + y.val, hy⟩ else 0)
    else 0

theorem windowBlock_eq [Zero K] (M : Matrix (Fin N) (Fin N) K) {a d : ℕ} (h : a + d ≤ N) :
    windowBlock M a d = M.submatrix (strideWindow h) (strideWindow h) := by
  ext x y
  have hx : a + x.val < N := (Nat.add_lt_add_left x.isLt a).trans_le h
  have hy : a + y.val < N := (Nat.add_lt_add_left y.isLt a).trans_le h
  simp [windowBlock, hx, hy, strideWindow]

theorem isUnit_det_toeplitzLower [CommRing K] {g : ℕ → K} (hg : g 0 = 1) (n : ℕ) :
    IsUnit (toeplitzLower g n).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (toeplitzGaugeUnit (a := g) n hg).isUnit

end Helpers

section Window

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  {c : SelectedCoordinate X hX}

/-- The window block of the normalization by a Toeplitz cap is the cap conjugation of the
unnormalized window block, whenever the board has its two cuts. -/
theorem window_normalized_toeplitz {g : ℕ → OtherField c.top} (hg : g 0 = 1) {N a d : ℕ}
    (P : Matrix (Fin N) (Fin N) (OtherField c.top)) (h : a + d ≤ N)
    (hb : HasPhysicalInverseCut P a) (ha : HasPhysicalInverseCut P (a + d)) :
    (normalizedInverse (toeplitzGaugeUnit N hg) P).submatrix (strideWindow h) (strideWindow h) =
      (toeplitzLower g d)⁻¹ * windowBlock P a d * toeplitzLower g d := by
  rw [normalized_regular_window h _ P (toeplitzGaugeUnit_lower hg) hb ha, windowBlock_eq P h]
  unfold normalizedInverse
  rw [Matrix.coe_units_inv, regularWindowGauge_toeplitzUnit c h g hg]
  rfl

end Window

section Step

/-- **The board of a gap step.**  The numerator profile `Qc` with its window `W` at the unknown
band, the native reference profile `Paux` with its window `U`, the two cap series, and the geometry
of the run: the consecutive bands start at `a₀ + i p`, the unknown one is node `node`, strictly
between the seeds `0` and `L`, and every band of the run before the right seed has both of its
cuts (the right seed is read in the half-turned board, where it has its own cuts). -/
structure GapRunBoard (η : MarkedInner) (D H : Diagram) (j : ℕ) where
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
  gcap : ℕ → OtherField c.top
  ccap : ℕ → OtherField c.top
  hg0 : gcap 0 = 1
  hc0 : ccap 0 = 1
  a₀ : ℕ
  L : ℕ
  node : ℕ
  hnode0 : 0 < node
  hnodeL : node < L
  hstart : W.start = a₀ + node * η.period.toNat
  hfit : a₀ + L * η.period.toNat + (d + 1) ≤ (Qc.topVar : ℕ) + 1
  hcut : ∀ i < L, HasPhysicalInverseCut W.negative (a₀ + i * η.period.toNat) ∧
    HasPhysicalInverseCut W.negative (a₀ + i * η.period.toNat + (d + 1))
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

attribute [instance] GapRunBoard.fJ GapRunBoard.dJ GapRunBoard.fJ' GapRunBoard.dJ'

namespace GapRunBoard

variable {η : MarkedInner} {D H : Diagram} {j : ℕ} (B : GapRunBoard η D H j)

/-- The block size of the run is `d + 1`. -/
abbrev Blk := Matrix (Fin (B.d + 1)) (Fin (B.d + 1)) (OtherField B.c.top)

/-- The lower cap `G`. -/
noncomputable def Gw : B.Blk := toeplitzLower B.gcap (B.d + 1)

/-- The upper cap `C`. -/
noncomputable def Cw : B.Blk := toeplitzLower B.ccap (B.d + 1)

/-- The native block `P` of the reference window. -/
noncomputable def P : B.Blk := windowBlock B.U.negative B.U.start (B.d + 1)

/-- The actual block `P_{B_i}` of the numerator board at the `i`-th band of the run. -/
noncomputable def Pb (i : ℕ) : B.Blk :=
  windowBlock B.W.negative (B.a₀ + i * η.period.toNat) (B.d + 1)

/-- The forward normalized block `L_i = G⁻¹ P_{B_i} G`. -/
noncomputable def A₁ (i : ℕ) : B.Blk := B.Gw⁻¹ * B.Pb i * B.Gw

/-- The reflected normalized block `R_i = C⁻¹ (P_{B_{L-i}})^* C`: the half-turn of the mirrored band
of the same board. -/
noncomputable def A₂ (i : ℕ) : B.Blk := B.Cw⁻¹ * revConj (B.Pb (B.L - i)) * B.Cw

/-- The virtual native forward block `L_0 = G⁻¹ P G`. -/
noncomputable def F₁ : B.Blk := B.Gw⁻¹ * B.P * B.Gw

/-- The virtual native reflected block `R_0 = C⁻¹ P^* C`. -/
noncomputable def F₂ : B.Blk := B.Cw⁻¹ * revConj B.P * B.Cw

end GapRunBoard

/-- **The step of the sweep with the run tied to the board.**  The equations of the run are stated
for the actual forward and reflected blocks of the board.  `hNode` is the paired identity
(`R_j = R_0 - X_j`), `hEdge` and `hSelf` are the adjacent and diagonal equations with their
connections, and `h₀` is the native left seed.  The right seed is not a field. -/
structure GapRunStep (η : MarkedInner) (D H : Diagram) (j : ℕ) extends GapRunBoard η D H j where
  τ : ℕ → ℕ → OtherField c.top
  hτ0 : ∀ q < d + 1, ∀ r < q, τ q r = 0
  hτq : ∀ q < d + 1, τ q q = 1
  W₁ : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top)
  W₂ : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top)
  V₁ : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top)
  V₂ : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top)
  hW₁ : ∀ q < d + 1, Commute (toeplitzLower (τ q) (d + 1)) (W₁ q)
  hW₂ : ∀ q < d + 1, Commute (toeplitzLower (τ q) (d + 1)) (W₂ q)
  hV₁ : ∀ q < d + 1, Commute (toeplitzLower (τ q) (d + 1)) (V₁ q)
  hV₂ : ∀ q < d + 1, Commute (toeplitzLower (τ q) (d + 1)) (V₂ q)
  hNode : ∀ i ≤ L, toGapRunBoard.A₁ i + toGapRunBoard.A₂ i =
    toGapRunBoard.F₁ + toGapRunBoard.F₂
  hEdge : ∀ q < d + 1, ∀ i < L,
    pathEdge (toeplitzLower (τ q) (d + 1)) (W₁ q) (toGapRunBoard.A₁ i) (toGapRunBoard.A₁ (i + 1)) +
      pathEdge (toeplitzLower (τ q) (d + 1)) (W₂ q) (toGapRunBoard.A₂ i)
        (toGapRunBoard.A₂ (i + 1)) =
    pathEdge (toeplitzLower (τ q) (d + 1)) (V₁ q) toGapRunBoard.F₁ toGapRunBoard.F₁ +
      pathEdge (toeplitzLower (τ q) (d + 1)) (V₂ q) toGapRunBoard.F₂ toGapRunBoard.F₂
  hSelf : ∀ q < d + 1, ∀ i ≤ L,
    tracePair (toeplitzLower (τ q) (d + 1)) (toeplitzLower (τ q) (d + 1))
        (toGapRunBoard.A₁ i) (toGapRunBoard.A₁ i) +
      tracePair (toeplitzLower (τ q) (d + 1)) (toeplitzLower (τ q) (d + 1))
        (toGapRunBoard.A₂ i) (toGapRunBoard.A₂ i) =
    tracePair (toeplitzLower (τ q) (d + 1)) (toeplitzLower (τ q) (d + 1))
        toGapRunBoard.F₁ toGapRunBoard.F₁ +
      tracePair (toeplitzLower (τ q) (d + 1)) (toeplitzLower (τ q) (d + 1))
        toGapRunBoard.F₂ toGapRunBoard.F₂
  h₀ : toGapRunBoard.A₁ 0 = toGapRunBoard.F₁

namespace GapRunStep

variable {η : MarkedInner} {D H : Diagram} {j : ℕ} (S : GapRunStep η D H j)

/-- **The right seed from the left one.**  The node equation at the first node, the half-turn of the
windows and the caps fixed by the reversed transpose give `Ψ(X_L) = -X_0`, so the right seed is
native when the left one is. -/
theorem right_seed : S.A₁ (0 + S.L) = S.F₁ := by
  have hGu := isUnit_det_toeplitzLower S.hg0 (S.d + 1)
  have hCu := isUnit_det_toeplitzLower S.hc0 (S.d + 1)
  have hGr := revConj_toeplitzLower S.gcap (d := S.d + 1)
  have hrefl := hrefl_of_node S.Gw S.Cw hGu hCu hGr S.P S.Pb S.A₁ S.A₂ S.F₁ S.F₂ 0 S.L
    (fun i _ => by rw [Nat.zero_add]; rfl) (fun i _ => by rw [Nat.zero_add]; rfl) rfl rfl
    (S.hNode 0 (Nat.zero_le _))
  exact run_right_end_of_reflection (S.Gw * S.Cw) S.A₁ S.F₁ 0 S.L
    (by rw [Matrix.det_mul]; exact hGu.mul hCu) hrefl S.h₀

/-- **The node equation at the left seed forces the forward block at the right seed to be native.**
With `A₂ 0 = C⁻¹ (P_{B_L})^* C` the equation `A₁ 0 + A₂ 0 = F₁ + F₂` and `A₁ 0 = F₁` give
`P_{B_L} = P`. -/
theorem right_block_eq : S.Pb S.L = S.P := by
  have hCu := isUnit_det_toeplitzLower S.hc0 (S.d + 1)
  have h := S.hNode 0 (Nat.zero_le _)
  rw [S.h₀] at h
  have h2 : S.A₂ 0 = S.F₂ := add_left_cancel h
  have h3 : revConj (S.Pb S.L) = revConj S.P := by
    have e := congrArg (fun M => S.Cw * M * S.Cw⁻¹) h2
    simp only [GapRunBoard.A₂, GapRunBoard.F₂, Nat.sub_zero] at e
    have h1 : S.Cw * S.Cw⁻¹ = 1 := Matrix.mul_nonsing_inv S.Cw hCu
    have h2' : S.Cw⁻¹ * S.Cw = 1 := Matrix.nonsing_inv_mul S.Cw hCu
    have k : ∀ X : S.Blk, S.Cw * (S.Cw⁻¹ * X) = X := fun X => by
      rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    simpa [Matrix.mul_assoc, h1, h2', k] using e
  have := congrArg revConj h3
  rwa [revConj_revConj, revConj_revConj] at this

/-- **The bridge to `GapStepData`.**  The gauges are the Toeplitz units of the caps, the run is the
run of the board with the right seed from `right_seed`, and the node blocks are the window blocks
of the normalizations by those units. -/
noncomputable def toStepData : GapStepData η D H j where
  X := S.X
  hX := S.hX
  c := S.c
  n1 := S.n1
  nx := S.nx
  d := S.d
  J := S.J
  J' := S.J'
  r := S.r
  s := S.s
  r' := S.r'
  s' := S.s'
  Qc := S.Qc
  Paux := S.Paux
  W := S.W
  U := S.U
  hWr := S.hWr
  hWc := S.hWc
  hUr := S.hUr
  hUc := S.hUc
  G := toeplitzGaugeUnit ((S.Qc.topVar : ℕ) + 1) S.hg0
  Gref := toeplitzGaugeUnit ((S.Paux.topVar : ℕ) + 1) S.hg0
  hG := toeplitzGaugeUnit_lower S.hg0
  hR := toeplitzGaugeUnit_lower S.hg0
  run :=
    { A₁ := S.A₁
      A₂ := S.A₂
      F₁ := S.F₁
      F₂ := S.F₂
      s := 0
      L := S.L
      τ := S.τ
      hτ0 := S.hτ0
      hτq := S.hτq
      W₁ := S.W₁
      W₂ := S.W₂
      V₁ := S.V₁
      V₂ := S.V₂
      hW₁ := S.hW₁
      hW₂ := S.hW₂
      hV₁ := S.hV₁
      hV₂ := S.hV₂
      hNode := fun i hi => by rw [Nat.zero_add]; exact S.hNode i hi
      hEdge := fun q hq i hi => by simp only [Nat.zero_add]; exact S.hEdge q hq i hi
      hSelf := fun q hq i hi => by simp only [Nat.zero_add]; exact S.hSelf q hq i hi
      h₀ := S.h₀
      h₁ := S.right_seed }
  node := S.node
  hnode := S.hnodeL.le
  hA := by
    change S.A₁ (0 + S.node) = _
    rw [Nat.zero_add, window_normalized_toeplitz S.hg0 S.W.negative S.W.fits
      S.W.negative_cuts.1 S.W.negative_cuts.2, S.hstart]
    rfl
  hF := by
    rw [window_normalized_toeplitz S.hg0 S.U.negative S.U.fits S.U.negative_cuts.1
      S.U.negative_cuts.2]
    rfl
  s₀ := S.s₀
  t₀ := S.t₀
  m := S.m
  k := S.k
  hph := S.hph
  hrec := S.hrec
  hk := S.hk
  hdp := S.hdp
  hUs := S.hUs
  hZR := S.hZR
  hZC := S.hZC
  hpU := S.hpU

include S in
/-- A gap step with its run tied to the board gives the position sets at its gap. -/
theorem positions (hη : η.IsLegal) (hq : 2 ≤ η.period) (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hspanH : span H = span D * η.period.toNat + η.width)
    (hj : j < span D) : GapPositions η D H j :=
  GapStepData.positions S.toStepData hη hq hD hH hspanH hj

end GapRunStep

end Step

end SkewRestorationBash
