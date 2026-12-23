/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryRemotePoleValues
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# The remote derivative at the actual paired pole

The complete original projected derivative first fixes the common double
pole coefficient from its true corner. Only after canceling the whole
quadratic term is the simple pole read. It is the complete EZZ matrix,
with the two original defect signs and the actual scalar commutator.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial
open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" S => Matrix Seat Seat S

/-- One actual direction's regular zero reference and its complete moving
connection. The two identities are the calibrated row/column receipts:
the incoming term cancels, and the surviving outgoing row is common. -/
structure RemoteNativeEdgeFrame (e : L[X] →+* K) (α : L) (T U R : Mat K) where
  zero : Mat K
  connection : Mat K
  zeroAt : Mat L
  connectionAt : Mat L
  zero_value : RemoteMatrixValue e α zero zeroAt
  connection_value : RemoteMatrixValue e α connection connectionAt
  incoming : connection * U = zero * T * U
  outgoing : U * T * zero + U * connection = R

private def remotePoleCount (k j t : L) : L := k * j + (k - j) * t

private def remoteLinear {S : Type*} [Field S] (T U R Xj Xk : Mat S) (k j t : S) : Mat S :=
  k • R + j • (Xk * T * U) + k • (U * T * Xj) + t • (Xk - Xj)

/-- The actual complete local derivative as expressed by its calibrated
zero frame, two full defects, and the three original head choices. The
normalizer's scalar term is retained at the known asymmetric driver. -/
noncomputable def remoteCalibratedEdge {e : L[X] →+* K} {α : L} {T U R : Mat K}
    (A : RemoteNativeEdgeFrame (w := w) e α T U R) (Xj Xk : Mat K) (k j t : L) : Mat K :=
  let χ := e (X - C α)
  pathEdge T (A.connection - (e (C t) / χ) • (1 : Mat K))
    (A.zero + Xj - (e (C j) / χ) • U) (A.zero + Xk - (e (C k) / χ) • U)

private theorem remote_cleared_edge {e : L[X] →+* K} {α : L} {T U R : Mat K}
    (A : RemoteNativeEdgeFrame (w := w) e α T U R) (Xj Xk : Mat K) (k j t : L)
    (hχ : e (X - C α) ≠ 0) (hU : U * T * U = U) :
    let χ := e (X - C α)
    χ ^ 2 • remoteCalibratedEdge A Xj Xk k j t =
      e (C (remotePoleCount k j t)) • U -
        χ • (remoteLinear T U R Xj Xk (e (C k)) (e (C j)) (e (C t)) -
          χ • pathEdge T A.connection (A.zero + Xj) (A.zero + Xk)) := by
  intro χ
  let Z := A.zero
  let W := A.connection
  have hIn : W * U = Z * T * U := A.incoming
  have hOut : U * T * Z + U * W = R := A.outgoing
  change χ ^ 2 • pathEdge T (W - (e (C t) / χ) • (1 : Mat K))
      (Z + Xj - (e (C j) / χ) • U) (Z + Xk - (e (C k) / χ) • U) =
    e (C (remotePoleCount k j t)) • U -
      χ • (remoteLinear T U R Xj Xk (e (C k)) (e (C j)) (e (C t)) -
        χ • pathEdge T W (Z + Xj) (Z + Xk))
  rw [← hOut]
  apply Matrix.ext
  intro i l
  simp only [remotePoleCount, map_add, map_sub, map_mul, pathEdge,
    remoteLinear, mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, smul_add, smul_sub, smul_smul, hU, hIn,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  have hχ' : χ ≠ 0 := hχ
  field_simp [hχ'] <;> ring

private theorem remote_regular_remainder {e : L[X] →+* K} {α : L} {T U R : Mat K}
    (A : RemoteNativeEdgeFrame (w := w) e α T U R) (Xj Xk : Mat K) (J K₀ T₀ : Mat L)
    (hT : RemoteMatrixValue e α T T₀) (hχ : e (X - C α) ≠ 0)
    (hJ : RemoteMatrixValue e α Xj J) (hK : RemoteMatrixValue e α Xk K₀) :
    RemoteMatrixValue e α (pathEdge T A.connection (A.zero + Xj) (A.zero + Xk))
      (pathEdge T₀ A.connectionAt (A.zeroAt + J) (A.zeroAt + K₀)) := by
  have hj := RemoteMatrixValue.add hχ A.zero_value hJ
  have hk := RemoteMatrixValue.add hχ A.zero_value hK
  unfold pathEdge
  exact RemoteMatrixValue.sub hχ
    (RemoteMatrixValue.add hχ (RemoteMatrixValue.mul (RemoteMatrixValue.mul hk hT) hj)
      (RemoteMatrixValue.mul hk A.connection_value)) (RemoteMatrixValue.mul A.connection_value hj)

private theorem remote_regular_linear {e : L[X] →+* K} {α : L} {T U R : Mat K}
    (Xj Xk : Mat K) (J K₀ T₀ U₀ R₀ : Mat L) (k j t : L)
    (hT : RemoteMatrixValue e α T T₀) (hU : RemoteMatrixValue e α U U₀)
    (hR : RemoteMatrixValue e α R R₀) (hχ : e (X - C α) ≠ 0)
    (hJ : RemoteMatrixValue e α Xj J) (hK : RemoteMatrixValue e α Xk K₀) :
    RemoteMatrixValue e α (remoteLinear T U R Xj Xk (e (C k)) (e (C j)) (e (C t)))
      (remoteLinear T₀ U₀ R₀ J K₀ k j t) := by
  unfold remoteLinear
  have h₁ := RemoteMatrixValue.constant_smul k hR
  have h₂ := RemoteMatrixValue.constant_smul j (RemoteMatrixValue.mul (RemoteMatrixValue.mul hK hT) hU)
  have h₃ := RemoteMatrixValue.constant_smul k (RemoteMatrixValue.mul (RemoteMatrixValue.mul hU hT) hJ)
  have h₄ := RemoteMatrixValue.constant_smul t (RemoteMatrixValue.sub hχ hK hJ)
  exact RemoteMatrixValue.add hχ (RemoteMatrixValue.add hχ (RemoteMatrixValue.add hχ h₁ h₂) h₃) h₄

private theorem remote_regular_zero {e : L[X] →+* K} (α : L) :
    RemoteMatrixValue e α (0 : Mat K) (0 : Mat L) := by
  simpa only [Matrix.map_zero, map_zero] using RemoteMatrixValue.constant e α (0 : Mat L)

/-- EZZ from the genuine full paired remote derivative. The source and mate
have their own regular reference connections. Their calibrated outgoing row
is shared, and the source defect is zero; individual ordered allocations
are not identified. Both quadratic and linear terms are compared as full
matrices. -/
theorem ordinary_remote_EZZ_of_projected_edge
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (T U R Xj Xk : Mat K) (T₀ U₀ R₀ J K₀ : Mat L)
    (A₀ A₁ F₀ F₁ : RemoteNativeEdgeFrame (w := w) e α T U R)
    (kj kt kt' : Bool → L) (fj ft ft' : Bool → L)
    (hT : RemoteMatrixValue e α T T₀) (hU : RemoteMatrixValue e α U U₀)
    (hR : RemoteMatrixValue e α R R₀)
    (hXj : RemoteMatrixValue e α Xj J) (hXk : RemoteMatrixValue e α Xk K₀)
    (hUnit : U₀ 0 (Fin.last w) = 1) (hProd : U * T * U = U)
    (hCount : kj false + kj true = fj false + fj true)
    (hEdge : remoteCalibratedEdge A₀ Xj Xk (kj false) (kt false) (kt' false) +
        remoteCalibratedEdge A₁ (-Xj) (-Xk) (kj true) (kt true) (kt' true) =
      remoteCalibratedEdge F₀ 0 0 (fj false) (ft false) (ft' false) +
        remoteCalibratedEdge F₁ 0 0 (fj true) (ft true) (ft' true)) :
    (kt' false - kt' true) • (K₀ - J) + (kj false - kj true) • (U₀ * T₀ * J) +
      (kt false - kt true) • (K₀ * T₀ * U₀) = 0 := by
  let χ := e (X - C α)
  have hχ : χ ≠ 0 := (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero α)
  have h₀ := remote_cleared_edge A₀ Xj Xk (kj false) (kt false) (kt' false) hχ hProd
  have h₁ := remote_cleared_edge A₁ (-Xj) (-Xk) (kj true) (kt true) (kt' true) hχ hProd
  have hf₀ := remote_cleared_edge F₀ 0 0 (fj false) (ft false) (ft' false) hχ hProd
  have hf₁ := remote_cleared_edge F₁ 0 0 (fj true) (ft true) (ft' true) hχ hProd
  let q := remotePoleCount (kj false) (kt false) (kt' false) +
    remotePoleCount (kj true) (kt true) (kt' true)
  let qF := remotePoleCount (fj false) (ft false) (ft' false) +
    remotePoleCount (fj true) (ft true) (ft' true)
  let V := (remoteLinear T U R Xj Xk (e (C (kj false))) (e (C (kt false))) (e (C (kt' false))) -
      χ • pathEdge T A₀.connection (A₀.zero + Xj) (A₀.zero + Xk)) +
    (remoteLinear T U R (-Xj) (-Xk) (e (C (kj true))) (e (C (kt true))) (e (C (kt' true))) -
      χ • pathEdge T A₁.connection (A₁.zero + -Xj) (A₁.zero + -Xk))
  let VF := (remoteLinear T U R 0 0 (e (C (fj false))) (e (C (ft false))) (e (C (ft' false))) -
      χ • pathEdge T F₀.connection (F₀.zero + 0) (F₀.zero + 0)) +
    (remoteLinear T U R 0 0 (e (C (fj true))) (e (C (ft true))) (e (C (ft' true))) -
      χ • pathEdge T F₁.connection (F₁.zero + 0) (F₁.zero + 0))
  have hclear : e (C q) • U - χ • V = e (C qF) • U - χ • VF := by
    have h := congrArg (fun B : Mat K => χ ^ 2 • B) hEdge
    simp only [smul_add] at h
    rw [h₀, h₁, hf₀, hf₁] at h
    simp only [q, qF, V, VF, χ, map_add, add_smul, smul_add] at h ⊢
    convert h using 1 <;> abel
  let JH := remoteLinear T₀ U₀ R₀ J K₀ (kj false) (kt false) (kt' false) +
    remoteLinear T₀ U₀ R₀ (-J) (-K₀) (kj true) (kt true) (kt' true)
  let JF := remoteLinear T₀ U₀ R₀ 0 0 (fj false) (ft false) (ft' false) +
    remoteLinear T₀ U₀ R₀ 0 0 (fj true) (ft true) (ft' true)
  have hValue (A : RemoteNativeEdgeFrame (w := w) e α T U R)
      (Yj Yk : Mat K) (Jj Jk : Mat L) (k j t : L)
      (hJj : RemoteMatrixValue e α Yj Jj) (hJk : RemoteMatrixValue e α Yk Jk) :
      RemoteMatrixValue e α
        (remoteLinear T U R Yj Yk (e (C k)) (e (C j)) (e (C t)) -
          χ • pathEdge T A.connection (A.zero + Yj) (A.zero + Yk))
        (remoteLinear T₀ U₀ R₀ Jj Jk k j t) := by
    have hl := remote_regular_linear Yj Yk Jj Jk T₀ U₀ R₀ k j t hT hU hR hχ hJj hJk
    have hrest := remote_regular_remainder A Yj Yk Jj Jk T₀ hT hχ hJj hJk
    simpa only [sub_zero] using RemoteMatrixValue.sub hχ hl (RemoteMatrixValue.pole_smul hrest)
  have hZero := remote_regular_zero (w := w) (K := K) (e := e) α
  have hV : RemoteMatrixValue e α V JH := RemoteMatrixValue.add hχ
    (hValue A₀ Xj Xk J K₀ (kj false) (kt false) (kt' false) hXj hXk)
    (hValue A₁ (-Xj) (-Xk) (-J) (-K₀) (kj true) (kt true) (kt' true)
      (RemoteMatrixValue.neg hXj) (RemoteMatrixValue.neg hXk))
  have hVF : RemoteMatrixValue e α VF JF := RemoteMatrixValue.add hχ
    (hValue F₀ 0 0 0 0 (fj false) (ft false) (ft' false) hZero hZero)
    (hValue F₁ 0 0 0 0 (fj true) (ft true) (ft' true) hZero hZero)
  have hqH : RemoteMatrixValue e α (e (C q) • U - χ • V) (q • U₀) := by
    simpa only [sub_zero] using RemoteMatrixValue.sub hχ
      (RemoteMatrixValue.constant_smul q hU) (RemoteMatrixValue.pole_smul hV)
  have hqF : RemoteMatrixValue e α (e (C qF) • U - χ • VF) (qF • U₀) := by
    simpa only [sub_zero] using RemoteMatrixValue.sub hχ
      (RemoteMatrixValue.constant_smul qF hU) (RemoteMatrixValue.pole_smul hVF)
  rw [hclear] at hqH
  have hq := RemoteMatrixValue.unique he hχ hqH hqF
  have hScalar : q = qF := by
    have h := congrArg (fun A : Mat L => A 0 (Fin.last w)) hq
    simpa only [Matrix.smul_apply, smul_eq_mul, hUnit, mul_one] using h
  rw [hScalar] at hclear
  have hχV : χ • V = χ • VF := by
    have h := congrArg (fun M : Mat K => e (C qF) • U - M) hclear
    simpa only [sub_sub_cancel] using h
  have hVeq : V = VF := by
    have h := congrArg (fun M : Mat K => χ⁻¹ • M) hχV
    simpa only [smul_smul, inv_mul_cancel₀ hχ, one_smul] using h
  rw [hVeq] at hV
  have hLin := RemoteMatrixValue.unique he hχ hV hVF
  have hCount' := congrArg (fun c : L => c • R₀) hCount
  rw [add_smul, add_smul] at hCount'
  have hCommon : JF = kj false • R₀ + kj true • R₀ := by
    simp only [JF, remoteLinear, mul_zero, zero_mul, sub_self, smul_zero, add_zero]
    exact hCount'.symm
  calc
    _ = (remoteLinear T₀ U₀ R₀ J K₀ (kj false) (kt false) (kt' false) +
      remoteLinear T₀ U₀ R₀ (-J) (-K₀) (kj true) (kt true) (kt' true)) -
      (kj false • R₀ + kj true • R₀) := by
        simp only [remoteLinear, smul_sub, mul_neg, neg_mul, sub_smul, smul_neg]
        abel
    _ = 0 := by
      change JH - (kj false • R₀ + kj true • R₀) = 0
      exact sub_eq_zero.mpr (hLin.trans hCommon)

/-- Use the original remote derivative before specializing any pole. The
input equalities identify its own complete projected rectangles with the
calibrated frames on the same original indices. -/
theorem ordinary_original_remote_calibrated_pair {F H : Diagram} {N M p j t : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hp : w < p)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (hj : 0 < j) (ht : 0 < t) (hjt : j + t < M)
    {e : L[X] →+* CohField} {α : L} (U R Xj Xk : Mat CohField)
    (AH AF : Bool → RemoteNativeEdgeFrame (w := w) e α
      (ordinaryStrideShift CohField (w + 1) w) U R)
    (kj kt kt' fj ft ft' : Bool → L) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    (∀ σ, oneTailMarkedEdge (h σ) p w j t (Fin.last w) =
      remoteCalibratedEdge (AH σ) (if σ then -Xj else Xj) (if σ then -Xk else Xk)
        (kj σ) (kt σ) (kt' σ)) →
    (∀ σ, oneTailMarkedEdge (f σ) p w j t (Fin.last w) =
      remoteCalibratedEdge (AF σ) 0 0 (fj σ) (ft σ) (ft' σ)) →
    remoteCalibratedEdge (AH false) Xj Xk (kj false) (kt false) (kt' false) +
      remoteCalibratedEdge (AH true) (-Xj) (-Xk) (kj true) (kt true) (kt' true) =
    remoteCalibratedEdge (AF false) 0 0 (fj false) (ft false) (ft' false) +
      remoteCalibratedEdge (AF true) 0 0 (fj true) (ft true) (ft' true) := by
  intro f h hm hf
  have hEdge := ordinary_one_tail_original_marked_edges hF hH hWhole hNF hNH hN hp
    cF cFr cH cHr hj ht hjt (Fin.last w)
  change oneTailMarkedEdge (h false) p w j t (Fin.last w) +
      oneTailMarkedEdge (h true) p w j t (Fin.last w) =
    oneTailMarkedEdge (f false) p w j t (Fin.last w) +
      oneTailMarkedEdge (f true) p w j t (Fin.last w) at hEdge
  rw [hm false, hm true, hf false, hf true] at hEdge
  simpa only [Bool.false_eq_true, ite_false, ite_true] using hEdge

/-- The only full-width entry of the actual inserted shift is its true
terminal-row/initial-column corner. -/
theorem ordinary_remote_top_shift {S : Type*} [Field S] (w : ℕ) :
    ordinaryStrideShift S (w + 1) w =
      Matrix.vecMulVec (Pi.single (Fin.last w) (1 : S)) (Pi.single (0 : Fin (w + 1)) (1 : S)) := by
  apply Matrix.ext
  intro i j
  have he : i.val = j.val + w ↔ i = Fin.last w ∧ j = 0 := by
    constructor
    · intro h
      have hi := i.isLt
      exact ⟨Fin.ext (by change i.val = w; omega), Fin.ext (by change j.val = 0; omega)⟩
    · rintro ⟨rfl, rfl⟩
      simp
  by_cases hi : i = Fin.last w
  · by_cases hj : j = 0 <;> simp [ordinaryStrideShift, he, Matrix.vecMulVec_apply, hi, hj]
  · have hc : i.val ≠ w := fun h => hi (Fin.ext h)
    by_cases hj : j = 0 <;> simp [ordinaryStrideShift, he, Matrix.vecMulVec_apply, hi, hj, hc]

/-- The exact first-output and terminal-row factors of EZZ, and their
annihilation on a defect with zero northeast corner. -/
theorem ordinary_remote_tensor_projections {S : Type*} [Field S]
    (ρ : Seat → S) (hρ : ρ (Fin.last w) = 1) :
    let e₀ : Seat → S := Pi.single 0 1
    let eₜ : Seat → S := Pi.single (Fin.last w) 1
    let U := Matrix.vecMulVec e₀ ρ
    let T := ordinaryStrideShift S (w + 1) w
    let P := Matrix.vecMulVec e₀ e₀
    let V := Matrix.vecMulVec eₜ ρ
    U * T = P ∧ T * U = V ∧ U * T * U = U ∧
      ∀ X : Mat S, X 0 (Fin.last w) = 0 → P * X * V = 0 := by
  intro e₀ eₜ U T P V
  have hT : T = Matrix.vecMulVec eₜ e₀ := ordinary_remote_top_shift w
  have hd₀ : e₀ ⬝ᵥ e₀ = 1 := by
    change (Pi.single (0 : Seat) (1 : S) : Seat → S) ⬝ᵥ
      (Pi.single (0 : Seat) (1 : S)) = 1
    rw [dotProduct_single, Pi.single_eq_same, mul_one]
  have hdₜ : ρ ⬝ᵥ eₜ = 1 := by
    change ρ ⬝ᵥ (Pi.single (Fin.last w) (1 : S)) = 1
    rw [dotProduct_single, hρ, mul_one]
  have hUT : U * T = P := by
    rw [hT]
    change Matrix.vecMulVec e₀ ρ * Matrix.vecMulVec eₜ e₀ = Matrix.vecMulVec e₀ e₀
    rw [Matrix.vecMulVec_mul_vecMulVec, hdₜ, one_smul]
  have hTU : T * U = V := by
    rw [hT]
    change Matrix.vecMulVec eₜ e₀ * Matrix.vecMulVec e₀ ρ = Matrix.vecMulVec eₜ ρ
    rw [Matrix.vecMulVec_mul_vecMulVec, hd₀, one_smul]
  refine ⟨hUT, hTU, ?_, ?_⟩
  · rw [hUT]
    change Matrix.vecMulVec e₀ e₀ * Matrix.vecMulVec e₀ ρ = Matrix.vecMulVec e₀ ρ
    rw [Matrix.vecMulVec_mul_vecMulVec, hd₀, one_smul]
  · intro X hX
    change Matrix.vecMulVec e₀ e₀ * X * Matrix.vecMulVec eₜ ρ = 0
    rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec]
    have hd : (e₀ ᵥ* X) ⬝ᵥ eₜ = 0 := by
      change ((Pi.single (0 : Seat) (1 : S) : Seat → S) ᵥ* X) ⬝ᵥ
        (Pi.single (Fin.last w) (1 : S)) = 0
      rw [Matrix.single_one_vecMul, dotProduct_single, mul_one]
      exact hX
    rw [hd, zero_smul]
    apply Matrix.ext
    intro i j
    simp only [Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero, Matrix.zero_apply]

/-- A zero actual northeast entry remains zero in the exact regular value
read at the physical pole. -/
theorem ordinary_remote_value_zero_corner {e : L[X] →+* K} (he : Function.Injective e)
    {α : L} {A : Mat K} {V : Mat L} (h : RemoteMatrixValue e α A V)
    (hA : A 0 (Fin.last w) = 0) : V 0 (Fin.last w) = 0 := by
  obtain ⟨N, d, hd, hN, hV⟩ := h
  have heN : e (N 0 (Fin.last w)) = e (0 : L[X]) := by
    have h := congrArg (fun X : Mat K => X 0 (Fin.last w)) hN
    simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hA, mul_zero, map_zero] using h
  have hN₀ := he heN
  have h := congrArg (fun X : Mat L => X 0 (Fin.last w)) hV
  change (N 0 (Fin.last w)).eval α = d.eval α * V 0 (Fin.last w) at h
  rw [hN₀, eval_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd

end SkewRestorationBash
