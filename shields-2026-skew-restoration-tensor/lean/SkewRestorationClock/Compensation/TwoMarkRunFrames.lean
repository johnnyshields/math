/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkRunFrames.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2Caps
import SkewRestorationClock.Cell.InitialTripleSum
import SkewRestorationClock.Operators.HeadsSelfUnitBoards
import SkewRestorationClock.Operators.HeadsPairSum
import SkewRestorationClock.Grid.TerminalCap
import SkewRestorationClock.Domino.OrderedMotion2

/-!
# Two-mark frame algebra and paired initial-triple comparison

Formalizes the frame-comparison layer of `shields-2026-skew-restoration-clock.tex`,
«Transport of the last column» (`sec:compensation`, `eq:two-frames`, `eq:outgoing`),
without identifying the initial blocks or Gram matrices of source and mate (`P_0^F = P_0^H`
is false when the mate uses a distinct marked inner `ω_K`).

Main results:

* `edgeGen_firstRow_congr` / `edgeGen_initialCap_congr`: modifying the three heads in
  `Cell.edgeGen` by arbitrary first-row matrices leaves rows `1, …, w` unchanged (`Cell.RowEq`).
* `twoMark_initial_triple_sum_rowEq`: for any proper source and mate boards with equal
  terminal value and
  initial cuts at `w + 1`, the paired initial-triple sum `edgeGen I^+ + edgeGen I^-` agrees in
  rows `1, …, w` between source and mate for every driver `u` (including `u = 1` by idempotence).
* `ref_triple_sum_rowEq_twoMark`: for any two-mark neutral pairs `(A, B)` and `(A', B')`
  satisfying `InitialCap` against the mate and source initial blocks respectively, the paired
  reference edge expressions agree in rows `1, …, w` for every driver `u`.
* `twoMark_two_frames_low_deriv_rowEq`: the direct differentiation of `eq:two-frames`
  (`A + B - A' - B' = α E_0`) yields the same row agreement for low self derivatives.
* `local_projOpOf_corner`, `local_projOpOf_idem`, `local_projOpOf_adj`: corner, idempotence,
  and star duality for a local neutral projection `projOpOf L_A H U` in the mate's actual gauge.
* `twoMark_neutral_congr_E0`: any two neutral projections satisfying `InitialCap` in both
  readings differ by a multiple of `E_0`, hence agree on `R_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

section FirstRow

variable {K : Type*} [Field K] {w : ℕ}

/-- `InitialCap I N` as a first-row matrix difference `N - I = e_0 ⊗ r`. -/
theorem firstRow_diff_of_initialCap {I N : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (h : InitialCap I N) :
    ∃ r : Fin (w + 1) → K, N - I = Matrix.vecMulVec (e0 w) r := by
  refine ⟨fun j => N 0 j - I 0 j, ?_⟩
  ext i j
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi, h i j hi]

/-- A first-row difference `N - I = e_0 ⊗ r` gives `InitialCap I N`. -/
theorem initialCap_of_firstRow_diff {I N : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {r : Fin (w + 1) → K} (h : N - I = Matrix.vecMulVec (e0 w) r) :
    InitialCap I N := by
  intro i j hi
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply, hi, ↓reduceIte,
    zero_mul] at hij
  exact sub_eq_zero.mp hij

/-- `InitialCap I N` is equivalent to `Cell.RowEq N I`. -/
theorem initialCap_iff_rowEq {I N : Matrix (Fin (w + 1)) (Fin (w + 1)) K} :
    InitialCap I N ↔ Cell.RowEq N I := by
  constructor
  · intro h i hi j
    exact h i j (fun e => hi (by simp [e]))
  · intro h i j hi
    exact h i (fun e => hi (Fin.ext e)) j

/-- **First-row invariance of `edgeGen` in rows `1, …, w`.**  Modifying each of the three heads
of `edgeGen` by a first-row matrix `e_0 ⊗ r` does not change any row `i ≠ 0`. -/
theorem edgeGen_firstRow_congr (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (a b c : Fin (w + 1) → K) (u : K⟦X⟧) :
    Cell.RowEq
      (Cell.edgeGen (P + Matrix.vecMulVec (e0 w) a) (P + Matrix.vecMulVec (e0 w) b)
        (P + Matrix.vecMulVec (e0 w) c) u)
      (Cell.edgeGen P P P u) := by
  set Ea := Matrix.vecMulVec (e0 w) a with hEa
  set Eb := Matrix.vecMulVec (e0 w) b with hEb
  set Ec := Matrix.vecMulVec (e0 w) c with hEc
  set T := mulMat w u with hT
  set Z := mulMat w (act P u) with hZ
  set α : K := c ⬝ᵥ coeffVec w u with hα
  have hact : act (P + Ec) u = act P u + α • (1 : K⟦X⟧) := by
    rw [act_add]
    congr 1
    exact act_eq_smul_one Ec u α (by rw [hEc, vecMulVec_e0_mulVec])
  have hZc : mulMat w (act (P + Ec) u) = Z + α • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) := by
    rw [hact, mulMat_add, mulMat_smul, mulMat_one]
  have hcancel : Z * Eb = P * T * Eb := by
    calc Z * Eb = Matrix.vecMulVec (Z *ᵥ e0 w) b := Matrix.mul_vecMulVec _ _ _
      _ = Matrix.vecMulVec (P *ᵥ coeffVec w u) b := by
            rw [hZ, mulMat_mulVec_e0, coeffVec_act]
      _ = Matrix.vecMulVec ((P * T) *ᵥ e0 w) b := by
            rw [← Matrix.mulVec_mulVec, hT, mulMat_mulVec_e0]
      _ = (P * T) * Eb := (Matrix.mul_vecMulVec _ _ _).symm
  have hdiff : Cell.edgeGen (P + Ea) (P + Eb) (P + Ec) u - Cell.edgeGen P P P u =
      Ea * (T * (1 - (P + Eb)) - Z - α • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K)) +
        α • Eb := by
    unfold Cell.edgeGen
    rw [← hT, hZc, ← hZ]
    have h1 : (P + Ea) * T * (1 - (P + Eb)) + (Z + α • 1) * (P + Eb) - (P + Ea) * (Z + α • 1) -
        (P * T * (1 - P) + Z * P - P * Z) =
        (Z * Eb - P * T * Eb) +
          Ea * (T * (1 - (P + Eb)) - Z - α • 1) + α • Eb := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, smul_add, smul_sub]
      abel
    rw [h1, hcancel, sub_self, zero_add]
  intro i hi j
  have hi0 : i ≠ 0 := fun e => hi (by simp [e])
  have hsub := congrFun (congrFun hdiff i) j
  have hE0 : ∀ (r : Fin (w + 1) → K) (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K),
      (Matrix.vecMulVec (e0 w) r * Q) i j = 0 := by
    intro r Q
    rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    simp [hi0]
  have hEb0 : Eb i j = 0 := by
    rw [hEb, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    simp [hi0]
  rw [Matrix.add_apply, hEa, hE0, zero_add, Matrix.smul_apply, hEb0, smul_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- **First-row invariance of `edgeGen` from `InitialCap`.** -/
theorem edgeGen_initialCap_congr {P Qk Qj Qd : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hk : InitialCap P Qk) (hj : InitialCap P Qj) (hd : InitialCap P Qd) (u : K⟦X⟧) :
    Cell.RowEq (Cell.edgeGen Qk Qj Qd u) (Cell.edgeGen P P P u) := by
  obtain ⟨rk, hrk⟩ := firstRow_diff_of_initialCap hk
  obtain ⟨rj, hrj⟩ := firstRow_diff_of_initialCap hj
  obtain ⟨rd, hrd⟩ := firstRow_diff_of_initialCap hd
  have ek : Qk = P + Matrix.vecMulVec (e0 w) rk := by rw [← hrk]; abel
  have ej : Qj = P + Matrix.vecMulVec (e0 w) rj := by rw [← hrj]; abel
  have ed : Qd = P + Matrix.vecMulVec (e0 w) rd := by rw [← hrd]; abel
  rw [ek, ej, ed]
  exact edgeGen_firstRow_congr P rk rj rd u

/-- For an idempotent `P` with `P e_0 ∈ K e_0`, `edgeGen P P P 1 = 0`. -/
theorem edgeGen_one_eq_zero {P : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (hidem : P * P = P)
    {s : K} (hPe : P *ᵥ e0 w = s • e0 w) : Cell.edgeGen P P P 1 = 0 := by
  have hact : act P (1 : K⟦X⟧) = s • (1 : K⟦X⟧) :=
    act_eq_smul_one P 1 s (by rw [← e0_eq_coeffVec]; exact hPe)
  unfold Cell.edgeGen
  rw [hact, mulMat_smul, mulMat_one]
  simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    hidem, sub_self, add_zero, zero_add]

end FirstRow

section LocalNeutral

variable {K : Type*} [Field K] {w : ℕ}

/-- Corner of a local projection `projOpOf L H U`: `corner (projOpOf L H U) = H(0) * corner L`. -/
theorem local_projOpOf_corner {H U : K⟦X⟧} (hU : constantCoeff U ≠ 0)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    corner (projOpOf L H U) = constantCoeff H * corner L := by
  unfold corner projOpOf
  have hleft : ∀ k : Fin (w + 1), (mulMat w U⁻¹ * L) 0 k = (constantCoeff U)⁻¹ * L 0 k := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · simp [mulMat_apply, coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
    · intro j _ hj
      rw [mulMat_apply]
      split_ifs with h
      · exact absurd (Fin.ext (by simpa using h)) hj
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · rw [hleft (Fin.last w), mulMat_apply]
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul]
    field_simp [hU]
  · intro k _ hk
    rw [mulMat_apply]
    split_ifs with h
    · exact absurd (Fin.ext (by have := k.2; simp only [Fin.val_last] at h ⊢; omega)) hk
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Idempotence of `projOpOf L H U` for any padded inverse `L` of `mulMat w H`. -/
theorem local_projOpOf_idem {H U : K⟦X⟧} {L : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {C I : Finset (Fin (w + 1))} (hL : IsPaddedInverse (mulMat w H) L C I)
    (hU : constantCoeff U ≠ 0) :
    projOpOf L H U * projOpOf L H U = projOpOf L H U :=
  projOpOf_idem L H U hL.mul_mul_self hU

/-- Star duality of a local projection `projOpOf L H U`: its adjoint for `W = H U U'` is
`projOpOf (antiT L) H U'`. -/
theorem local_projOpOf_adj {H U U' : K⟦X⟧} (hH : constantCoeff H ≠ 0) (hU : constantCoeff U ≠ 0)
    (hU' : constantCoeff U' ≠ 0) (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    adj (gram w (H * U * U')) (projOpOf L H U) = projOpOf (antiT L) H U' :=
  (Grid.projOpOf_antiT_adj hH hU hU' L).symm

/-- **Two neutral projections satisfying `InitialCap` in both readings differ by `c E_0`**, hence
agree on `R_0`.  This eliminates `RefNativeRho` when comparing the nonspanning neutral choice with
any other neutral choice of the same cap table. -/
theorem twoMark_neutral_congr_E0 {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    {Ip Im N₀ N₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (h0p : InitialCap Ip N₀) (h1p : InitialCap Ip N₁)
    (h0m : InitialCap Im (adj (gram w W) N₀)) (h1m : InitialCap Im (adj (gram w W) N₁)) :
    (∃ c : K, N₁ - N₀ = c • E0 w W) ∧
      (∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → N₁ *ᵥ v = N₀ *ᵥ v) := by
  obtain ⟨r0p, hr0p⟩ := firstRow_diff_of_initialCap h0p
  obtain ⟨r1p, hr1p⟩ := firstRow_diff_of_initialCap h1p
  obtain ⟨r0m, hr0m⟩ := firstRow_diff_of_initialCap h0m
  obtain ⟨r1m, hr1m⟩ := firstRow_diff_of_initialCap h1m
  have hdP : N₁ - N₀ = Matrix.vecMulVec (e0 w) (r1p - r0p) := by
    have e : N₁ - N₀ = (N₁ - Ip) - (N₀ - Ip) := by abel
    rw [e, hr1p, hr0p]
    ext a b; simp [Matrix.vecMulVec_apply, mul_sub]
  have hdM : adj (gram w W) (N₁ - N₀) = Matrix.vecMulVec (e0 w) (r1m - r0m) := by
    have e : adj (gram w W) (N₁ - N₀) = (adj (gram w W) N₁ - Im) - (adj (gram w W) N₀ - Im) := by
      rw [adj_sub]; abel
    rw [e, hr1m, hr0m]
    ext a b; simp [Matrix.vecMulVec_apply, mul_sub]
  rw [hdP] at hdM
  obtain ⟨c, hc⟩ := firstRow_adj_E0 hW (r1p - r0p) (r1m - r0m) hdM
  have hE : N₁ - N₀ = c • E0 w W := by rw [hdP, hc]
  refine ⟨⟨c, hE⟩, fun v hv => ?_⟩
  have hEv : E0 w W *ᵥ v = 0 := by rw [E0_mulVec, rhoLin_apply, hv, zero_smul]
  have hsub : (N₁ - N₀) *ᵥ v = 0 := by rw [hE, Matrix.smul_mulVec, hEv, smul_zero]
  rw [Matrix.sub_mulVec] at hsub
  exact sub_eq_zero.mp hsub

/-- **Direct differentiation of `eq:two-frames` (`A + B - A' - B' = α E_0`).**  If `(A, B)` and
`(A', B')` satisfy `eq:two-frames`, their low self derivatives agree off the first row. -/
theorem twoMark_two_frames_low_deriv_rowEq {W : K⟦X⟧} (D : Derivation ℤ K K)
    {A B A' B' Ip Im Ip' Im' : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {u : K⟦X⟧}
    (htf : ∃ α : K, A + B - A' - B' = α • E0 w W)
    (hA : InitialCap Ip A) (hB : InitialCap Im B)
    (hA' : InitialCap Ip' A') (hB' : InitialCap Im' B')
    (dA : matD D A = Cell.edgeGen A A Ip u) (dB : matD D B = Cell.edgeGen B B Im u)
    (dA' : matD D A' = Cell.edgeGen A' A' Ip' u) (dB' : matD D B' = Cell.edgeGen B' B' Im' u) :
    Cell.RowEq (Cell.edgeGen A A A u + Cell.edgeGen B B B u)
      (Cell.edgeGen A' A' A' u + Cell.edgeGen B' B' B' u) := by
  obtain ⟨α, hα⟩ := htf
  have hsum : Cell.RowEq (matD D A + matD D B) (matD D A' + matD D B') := by
    intro i hi j
    have hi0 : i ≠ 0 := fun e => hi (by simp [e])
    have hij := congrFun (congrFun hα i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, E0, Matrix.vecMulVec_apply,
      e0, Pi.single_apply, hi0, ↓reduceIte, zero_mul, smul_zero] at hij
    have heq : A i j + B i j = A' i j + B' i j := by linear_combination hij
    have hD := congrArg D heq
    simpa only [Matrix.add_apply, matD_apply, map_add] using hD
  have h1 : Cell.RowEq (Cell.edgeGen A A A u) (Cell.edgeGen A A Ip u) := by
    have c1 := edgeGen_initialCap_congr hA hA hA u
    have c2 := edgeGen_initialCap_congr hA hA (fun _ _ _ => rfl) u
    exact c1.trans' c2.symm'
  have h2 : Cell.RowEq (Cell.edgeGen B B B u) (Cell.edgeGen B B Im u) := by
    have c1 := edgeGen_initialCap_congr hB hB hB u
    have c2 := edgeGen_initialCap_congr hB hB (fun _ _ _ => rfl) u
    exact c1.trans' c2.symm'
  have h3 : Cell.RowEq (Cell.edgeGen A' A' A' u) (Cell.edgeGen A' A' Ip' u) := by
    have c1 := edgeGen_initialCap_congr hA' hA' hA' u
    have c2 := edgeGen_initialCap_congr hA' hA' (fun _ _ _ => rfl) u
    exact c1.trans' c2.symm'
  have h4 : Cell.RowEq (Cell.edgeGen B' B' B' u) (Cell.edgeGen B' B' Im' u) := by
    have c1 := edgeGen_initialCap_congr hB' hB' hB' u
    have c2 := edgeGen_initialCap_congr hB' hB' (fun _ _ _ => rfl) u
    exact c1.trans' c2.symm'
  rw [← dA] at h1
  rw [← dB] at h2
  rw [← dA'] at h3
  rw [← dB'] at h4
  exact ((h1.add'' h2).trans' hsum).trans' (h3.add'' h4).symm'

end LocalNeutral

section InitialTriple

/-- **The paired initial-triple sum agrees in rows `1, …, w` between source and mate for EVERY
driver `u`**, without assuming `P_0^F = P_0^H` or `gram F = gram H`. -/
theorem twoMark_initial_triple_sum_rowEq {m w : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hw : w + 1 ≤ m + 1)
    (cF : IsCut LF (w + 1)) (cG : IsCut (antiT LF) (w + 1))
    (cH : IsCut LH (w + 1)) (cK : IsCut (antiT LH) (w + 1))
    (u : LambdaField⟦X⟧) :
    Cell.RowEq
      (Cell.edgeGen (blk (projOp m LH jtSeries) 0 0 (w + 1))
          (blk (projOp m LH jtSeries) 0 0 (w + 1))
          (blk (projOp m LH jtSeries) 0 0 (w + 1)) u +
        Cell.edgeGen (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u)
      (Cell.edgeGen (blk (projOp m LF jtSeries) 0 0 (w + 1))
          (blk (projOp m LF jtSeries) 0 0 (w + 1))
          (blk (projOp m LF jtSeries) 0 0 (w + 1)) u +
        Cell.edgeGen (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) u) := by
  obtain ⟨hF', h0F', -⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  refine Cell.rowEq_of_monomials (w := w)
    (fun v => Cell.edgeGen (blk (projOp m LH jtSeries) 0 0 (w + 1))
          (blk (projOp m LH jtSeries) 0 0 (w + 1))
          (blk (projOp m LH jtSeries) 0 0 (w + 1)) v +
        Cell.edgeGen (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) v)
    (fun v => Cell.edgeGen (blk (projOp m LF jtSeries) 0 0 (w + 1))
          (blk (projOp m LF jtSeries) 0 0 (w + 1))
          (blk (projOp m LF jtSeries) 0 0 (w + 1)) v +
        Cell.edgeGen (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) v)
    (fun a b => by simp only [Cell.edgeGen_add]; abel)
    (fun c a => by simp only [Cell.edgeGen_smul, smul_add])
    (fun a b hab => by simp only [Cell.edgeGen_congr _ _ _ hab])
    (fun a b => by simp only [Cell.edgeGen_add]; abel)
    (fun c a => by simp only [Cell.edgeGen_smul, smul_add])
    (fun a b hab => by simp only [Cell.edgeGen_congr _ _ _ hab])
    (fun k hk => ?_) u
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [pow_zero]
    have zcut : ∀ (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField), IsCut L 0 :=
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    have eH := edgeGen_one_eq_zero (s := 0)
      (blk_idem_board hH h0H (by omega) (zcut LH) (by simpa using cH) cH).2
      (by rw [zero_smul]; exact blk_init_mulVec_e0 hH hw)
    have eK := edgeGen_one_eq_zero (s := 0)
      (blk_idem_board hH' h0H' (by omega) (zcut (antiT LH)) (by simpa using cK) cK).2
      (by rw [zero_smul]; exact blk_init_mulVec_e0 hH' hw)
    have eF := edgeGen_one_eq_zero (s := 0)
      (blk_idem_board hF h0F (by omega) (zcut LF) (by simpa using cF) cF).2
      (by rw [zero_smul]; exact blk_init_mulVec_e0 hF hw)
    have eG := edgeGen_one_eq_zero (s := 0)
      (blk_idem_board hF' h0F' (by omega) (zcut (antiT LF)) (by simpa using cG) cG).2
      (by rw [zero_smul]; exact blk_init_mulVec_e0 hF' hw)
    rw [eH, eK, eF, eG]
    exact Cell.RowEq.refl' _
  · obtain ⟨D1, hD1⟩ := Domino.exists_variation_series m ((X : LambdaField⟦X⟧) ^ k) (by
      rw [map_pow, constantCoeff_X, zero_pow (by omega)])
    have hmono : ∀ n, w < n → coeff n ((X : LambdaField⟦X⟧) ^ k) = 0 := fun n hn => by
      rw [coeff_X_pow]; simp only [ite_eq_right_iff]; intro h; omega
    have hsum := Cell.edge_sum_common_row (s := 0) (a := 0) hF hH h0F h0H hlastF hlastH hχ
      (by omega) (by omega) (Cell.edgeCutSet3W_zero cF) (Cell.edgeCutSet3W_zero cG)
      (Cell.edgeCutSet3W_zero cH) (Cell.edgeCutSet3W_zero cK)
      (u := (X : LambdaField⟦X⟧) ^ k) (D1 := D1) hmono
      (by rw [pow_zero, one_mul]; exact hD1)
    simpa only [Nat.add_zero] using hsum

/-- **Two-mark paired reference comparison in rows `1, …, w`.**  For any references `(A, B)` of the
mate and `(A', B')` of the source satisfying `InitialCap` against their own initial blocks, the
paired reference edge sums agree in rows `1, …, w` for every driver `u`. -/
theorem ref_triple_sum_rowEq_twoMark {m w : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hw : w + 1 ≤ m + 1)
    (cF : IsCut LF (w + 1)) (cG : IsCut (antiT LF) (w + 1))
    (cH : IsCut LH (w + 1)) (cK : IsCut (antiT LH) (w + 1))
    {A B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hA : InitialCap (blk (projOp m LH jtSeries) 0 0 (w + 1)) A)
    (hB : InitialCap (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) B)
    (hA' : InitialCap (blk (projOp m LF jtSeries) 0 0 (w + 1)) A')
    (hB' : InitialCap (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) B')
    (u : LambdaField⟦X⟧) :
    Cell.RowEq (Cell.edgeGen A A A u + Cell.edgeGen B B B u)
      (Cell.edgeGen A' A' A' u + Cell.edgeGen B' B' B' u) := by
  have hH1 := edgeGen_initialCap_congr hA hA hA u
  have hH2 := edgeGen_initialCap_congr hB hB hB u
  have hF1 := edgeGen_initialCap_congr hA' hA' hA' u
  have hF2 := edgeGen_initialCap_congr hB' hB' hB' u
  have hI := twoMark_initial_triple_sum_rowEq hF hH h0F h0H hlastF hlastH hχ hw cF cG cH cK u
  exact ((hH1.add'' hH2).trans' hI).trans' (hF1.add'' hF2).symm'

end InitialTriple

end SkewRestorationClock.Compensation
