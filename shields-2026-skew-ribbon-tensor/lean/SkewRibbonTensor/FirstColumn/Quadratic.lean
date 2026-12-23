/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.FirstColumn.QuadraticCoefficients

/-!
# First-column cubic transfer and six-slot lemma

The cubic transfer and last-edge equations (`eq:transfer-cubic`, `eq:transfer-paths`,
`eq:last-edge`) and `lem:six-slots`.
-/

open scoped Matrix

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonTensor Finset MvPolynomial

private lemma basis3_add {m s j c k l : ℕ} (f0 fx fY fx2 fxY fx2Y g0 gx gY gx2 gxY gx2Y : ℚ) :
    basis3 m s j c k l f0 fx fY fx2 fxY fx2Y + basis3 m s j c k l g0 gx gY gx2 gxY gx2Y =
      basis3 m s j c k l (f0 + g0) (fx + gx) (fY + gY) (fx2 + gx2) (fxY + gxY)
        (fx2Y + gx2Y) := by
  funext r; simp only [basis3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
  ring

private lemma basis3_smul {m s j c k l : ℕ} (a f0 fx fY fx2 fxY fx2Y : ℚ) :
    (C a : R2) • basis3 m s j c k l f0 fx fY fx2 fxY fx2Y =
      basis3 m s j c k l (a * f0) (a * fx) (a * fY) (a * fx2) (a * fxY) (a * fx2Y) := by
  funext r; simp only [basis3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private lemma basis3_sub {m s j c k l : ℕ} (f0 fx fY fx2 fxY fx2Y g0 gx gY gx2 gxY gx2Y : ℚ) :
    basis3 m s j c k l f0 fx fY fx2 fxY fx2Y - basis3 m s j c k l g0 gx gY gx2 gxY gx2Y =
      basis3 m s j c k l (f0 - g0) (fx - gx) (fY - gY) (fx2 - gx2) (fxY - gxY)
        (fx2Y - gx2Y) := by
  funext r; simp only [basis3, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub]
  ring

/-! ### Cubic transfer and path expansions (`eq:transfer-cubic`, `eq:transfer-paths`,
`eq:last-edge`) -/

section TransferCubic

/-- Diagonal path difference `Δ_i = (B_i - b) - (A_i - a)` (`subsec:switches`). -/
def pathDelta {m : ℕ} (A B : Fin m → ℤ) (i : Fin m) : ℤ :=
  (B i - B ⟨0, i.pos⟩) - (A i - A ⟨0, i.pos⟩)

/-- One-step path contribution `L_{v i} = B_v(1 + B_i) - A_i(1 + A_v) - 2(b - a)`
(`subsec:switches`). -/
def pathL {m : ℕ} (A B : Fin m → ℤ) (v i : Fin m) : ℤ :=
  B v * (1 + B i) - A i * (1 + A v) - 2 * (B ⟨0, v.pos⟩ - A ⟨0, v.pos⟩)

/-- Two-step path contribution `M_{v r i}` (`subsec:switches`). -/
def pathM {m : ℕ} (A B : Fin m → ℤ) (v r i : Fin m) : ℤ :=
  B v - A i + B v * B r * (1 + B i) - A i * A r * (1 + A v) -
    3 * (B ⟨0, v.pos⟩ - A ⟨0, v.pos⟩)

/-- At `c = 2s`, when `s` is not a jump, `B_c = b` and either `A_c = a` or `a = P_c = Q_c = 0`. -/
lemma center_slot_bits {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) (hσs : sigma P Q (minSwitch H) = 1)
    (hBs : B ⟨minSwitch H, (mem_switchSet_iff.mp (minSwitch_mem H)).2.1⟩ = B ⟨0, H.hm⟩)
    (hAs : A ⟨minSwitch H, (mem_switchSet_iff.mp (minSwitch_mem H)).2.1⟩ = A ⟨0, H.hm⟩) :
    let s := minSwitch H; let c := 2 * s; have hc : c < m := two_mul_minSwitch_lt_m H
    B ⟨c, hc⟩ = B ⟨0, H.hm⟩ ∧
      (A ⟨c, hc⟩ = A ⟨0, H.hm⟩ ∨ (A ⟨0, H.hm⟩ = 0 ∧ P ⟨c, hc⟩ = 0 ∧ Q ⟨c, hc⟩ = 0)) := by
  intro s c hc
  have hs0 : 0 < s := minSwitch_pos H
  have hs_lt : s < m := (mem_switchSet_iff.mp (minSwitch_mem H)).2.1
  have hts : tau P Pb s = 0 := by
    rcases sigma_disjoint_tau H s with h | h
    · rw [hσs] at h; omega
    · exact h
  have htc : tau P Pb c = 0 := by
    by_contra hne; have := disc_bounds H (by omega : 0 < c) hc hne; omega
  have hds : d P Q A B ⟨s, hs_lt⟩ = 0 := by
    unfold d; split_ifs <;> [exact sub_eq_zero.mpr hBs; rfl]
  have hrhos : rho P Pb A B ⟨s, hs_lt⟩ = 0 := by
    unfold rho; rw [ite_eq_right hs0.ne']
    have hphi : phi A B ⟨s, hs_lt⟩ = 0 := by unfold phi; rw [hBs, hAs, sub_self]
    have hpsi : psi A B ⟨s, hs_lt⟩ = 0 := by unfold psi; rw [hBs, hAs, sub_self]
    rw [hBs, hAs, hphi, hpsi]; ring
  have hq := switch_quadratic H (i := ⟨s, hs_lt⟩) (j := ⟨s, hs_lt⟩) (k := ⟨c, hc⟩)
    hs0 hs0 (by change 2 * s = s + s; omega)
  rw [hσs, hts, hds, hrhos] at hq
  have hrhoc : rho P Pb A B ⟨c, hc⟩ = 0 := by omega
  have hPbc : Pb ⟨c, hc⟩ = P ⟨c, hc⟩ := by rw [tau_of_lt hc] at htc; omega
  have hrho_eq : rho P Pb A B ⟨c, hc⟩ =
      (1 + B ⟨0, H.hm⟩ + P ⟨c, hc⟩) * (B ⟨c, hc⟩ - B ⟨0, H.hm⟩) -
        (A ⟨0, H.hm⟩ + P ⟨c, hc⟩) * (A ⟨c, hc⟩ - A ⟨0, H.hm⟩) := by
    unfold rho; rw [ite_eq_right (by omega : c ≠ 0), hPbc]
    have hsub := phi_sub_psi A B ⟨c, hc⟩; unfold phi psi at hsub ⊢
    linear_combination P ⟨c, hc⟩ * hsub
  rw [hrho_eq] at hrhoc
  have hBc : B ⟨c, hc⟩ = B ⟨0, H.hm⟩ := by
    rcases H.hA ⟨0, H.hm⟩ with ha | ha <;> rcases H.hB ⟨0, H.hm⟩ with hb | hb <;>
      rcases H.hA ⟨c, hc⟩ with hA | hA <;> rcases H.hB ⟨c, hc⟩ with hB | hB <;>
      rcases H.hP ⟨c, hc⟩ with hP | hP <;> norm_num [ha, hb, hA, hB, hP] at hrhoc <;>
      norm_num [hb, hB]
  refine ⟨hBc, ?_⟩
  by_cases hAc : A ⟨c, hc⟩ = A ⟨0, H.hm⟩
  · exact Or.inl hAc
  · right
    rw [hBc, sub_self, mul_zero, zero_sub, neg_eq_zero] at hrhoc
    have hsum := (mul_eq_zero.mp hrhoc).resolve_right (sub_ne_zero.mpr hAc)
    have hQ : Q ⟨c, hc⟩ = P ⟨c, hc⟩ := by
      by_contra hne
      have hs := (switch_eq_at H (i := ⟨c, hc⟩) (by change 0 < 2 * s; omega)
        (by change sigma P Q c ≠ 0; rw [sigma_of_lt hc]; exact sub_ne_zero.mpr hne)).2
      have hz : 0 = A ⟨c, hc⟩ - A ⟨0, H.hm⟩ := by simpa only [hBc, sub_self] using hs
      exact hAc (sub_eq_zero.mp hz.symm)
    have ha := H.hA ⟨0, H.hm⟩
    have hP := H.hP ⟨c, hc⟩
    omega

private def b3Mul (x y : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1, x.1 * y.2.2.1 + x.2.2.1 * y.1,
    x.1 * y.2.2.2.1 + x.2.2.2.1 * y.1 + x.2.1 * y.2.1,
    x.1 * y.2.2.2.2.1 + x.2.2.2.2.1 * y.1 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1,
    x.1 * y.2.2.2.2.2 + x.2.2.2.2.2 * y.1 + x.2.1 * y.2.2.2.2.1 + x.2.2.2.2.1 * y.2.1 +
      x.2.2.1 * y.2.2.2.1 + x.2.2.2.1 * y.2.2.1)

private def b3Add (x y : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2.1 + y.2.2.2.1,
    x.2.2.2.2.1 + y.2.2.2.2.1, x.2.2.2.2.2 + y.2.2.2.2.2)

private def b3Sub (x y : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2.1 - y.2.2.2.1,
    x.2.2.2.2.1 - y.2.2.2.2.1, x.2.2.2.2.2 - y.2.2.2.2.2)

private def b3OpX (x : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  (x.1, x.2.1 + x.1, x.2.2.1 + x.1, x.2.2.2.1 + x.2.1 + x.1,
    x.2.2.2.2.1 + x.2.1 + x.2.2.1 + 2 * x.1,
    x.2.2.2.2.2 + x.2.2.2.2.1 + x.2.2.2.1 + 2 * x.2.1 + x.2.2.1 + 3 * x.1)

private def b3OpD (D0 Ds Dj Dc Dk Dl : ℚ) (x : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) :
    ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  (D0 * x.1, Ds * (x.2.1 + D0 * x.1), Dj * (x.2.2.1 + D0 * x.1),
    Dc * (x.2.2.2.1 + Ds * x.2.1 + D0 * Ds * x.1),
    Dk * (x.2.2.2.2.1 + Ds * x.2.1 + Dj * x.2.2.1 + D0 * (Ds + Dj) * x.1),
    Dl * (x.2.2.2.2.2 + Dc * (x.2.2.2.1 + Ds * x.2.1 + D0 * Ds * x.1) +
      Dk * (x.2.2.2.2.1 + Ds * x.2.1 + Dj * x.2.2.1 + D0 * (Ds + Dj) * x.1)))

private def b3Inv (x : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  (1, -x.2.1, -x.2.2.1, -x.2.2.2.1 + x.2.1 ^ 2, -x.2.2.2.2.1 + 2 * x.2.1 * x.2.2.1,
    -x.2.2.2.2.2 + 2 * x.2.1 * x.2.2.2.2.1 + 2 * x.2.2.1 * x.2.2.2.1 - 3 * x.2.1 ^ 2 * x.2.2.1)

private noncomputable abbrev b3Basis (m s j c k l : ℕ) (x : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) : Trunc m R2 :=
  basis3 m s j c k l x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

private lemma b3_add_congr {m s j c k l : ℕ} {f g : Trunc m R2}
    (x y : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ)
    (hf : TruncCongrBox 2 1 f (b3Basis m s j c k l x))
    (hg : TruncCongrBox 2 1 g (b3Basis m s j c k l y)) :
    TruncCongrBox 2 1 (f + g) (b3Basis m s j c k l (b3Add x y)) := by
  simpa only [b3Basis, b3Add, basis3_add] using TruncCongrBox.add hf hg

private lemma b3_mul_congr {m s j c k l : ℕ} {f g : Trunc m R2}
    (hs0 : 0 < s) (hj0 : 0 < j) (hl : l < m)
    (hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s)
    (x y : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ)
    (hf : TruncCongrBox 2 1 f (b3Basis m s j c k l x))
    (hg : TruncCongrBox 2 1 g (b3Basis m s j c k l y)) :
    TruncCongrBox 2 1 (tMul f g) (b3Basis m s j c k l (b3Mul x y)) :=
  TruncCongrBox.trans (TruncCongrBox.tMul hf hg)
    (basis3_tMul hs0 hj0 hl hc_eq hk_eq hl_eq
      x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
      y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2)

private lemma basis3_U {m s j c k l : ℕ} (hs0 : 0 < s) (hj0 : 0 < j) (hl : l < m)
    (hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s) (hm : 0 < m)
    (Cmask : Fin m → ℤ) (hC0 : Cmask ⟨0, hm⟩ = 1) :
    let y3 := basis3 m s j c k l 0 1 1 0 0 0
    let U := b3OpD 1 (Cmask ⟨s, by omega⟩) (Cmask ⟨j, by omega⟩) (Cmask ⟨c, by omega⟩)
      (Cmask ⟨k, by omega⟩) (Cmask ⟨l, hl⟩) (1, 0, 0, 0, 0, 0)
    TruncCongrBox 2 1 (prefixU y3 (fun r => (C (Cmask r : ℚ) : R2)))
      (basis3 m s j c k l U.1 U.2.1 U.2.2.1 U.2.2.2.1 U.2.2.2.2.1 U.2.2.2.2.2) := by
  have h1 := basis3_opD hs0 hj0 hl hc_eq hk_eq hl_eq Cmask
    (TruncCongrBox.refl (basis3 m s j c k l 1 0 0 0 0 0))
  have ht : basis3 m s j c k l 1 0 0 0 0 0 = tOne := by funext r; simp [basis3, basisVec, tOne]
  rw [ht] at h1; simpa [prefixU, hC0, b3OpD] using h1

private lemma basis3_opPhi_term {m s j c k l : ℕ} (hs0 : 0 < s) (hj0 : 0 < j) (hl : l < m)
    (hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s) (hm : 0 < m)
    (Cmask A B : Fin m → ℤ) (hC0 : Cmask ⟨0, hm⟩ = 1) :
    let y3 := basis3 m s j c k l 0 1 1 0 0 0
    let a : ℚ := A ⟨0, hm⟩; let b : ℚ := B ⟨0, hm⟩
    let As : ℚ := A ⟨s, by omega⟩; let Aj : ℚ := A ⟨j, by omega⟩
    let Ac : ℚ := A ⟨c, by omega⟩; let Ak : ℚ := A ⟨k, by omega⟩; let Al : ℚ := A ⟨l, hl⟩
    let Bs : ℚ := B ⟨s, by omega⟩; let Bj : ℚ := B ⟨j, by omega⟩
    let Bc : ℚ := B ⟨c, by omega⟩; let Bk : ℚ := B ⟨k, by omega⟩; let Bl : ℚ := B ⟨l, hl⟩
    let Cs : ℚ := Cmask ⟨s, by omega⟩; let Cj : ℚ := Cmask ⟨j, by omega⟩
    let Cc : ℚ := Cmask ⟨c, by omega⟩; let Ck : ℚ := Cmask ⟨k, by omega⟩
    let Cl : ℚ := Cmask ⟨l, hl⟩
    let U := b3OpD 1 Cs Cj Cc Ck Cl (1, 0, 0, 0, 0, 0)
    let V := b3OpD b Bs Bj Bc Bk Bl (b3Add (b3OpX U) (b3OpD a As Aj Ac Ak Al U))
    let T := b3Mul V (b3Inv U)
    TruncCongrBox 2 1
      (tMul (opPhi y3 (fun r => (C (A r : ℚ) : R2)) (fun r => (C (B r : ℚ) : R2)) *ᵥ
          prefixU y3 (fun r => (C (Cmask r : ℚ) : R2)))
        (tInv (prefixU y3 (fun r => (C (Cmask r : ℚ) : R2))) 1))
      (basis3 m s j c k l T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2) := by
  intro y3 a b As Aj Ac Ak Al Bs Bj Bc Bk Bl Cs Cj Cc Ck Cl U V T
  let u := prefixU y3 (fun r => (C (Cmask r : ℚ) : R2))
  have hy0 : ∀ h0 : 0 < m, y3 ⟨0, h0⟩ = 0 := fun h0 => by
    simp [y3, basis3, basisVec, hs0.ne, hj0.ne]
  have hU : TruncCongrBox 2 1 u (b3Basis m s j c k l U) :=
    basis3_U hs0 hj0 hl hc_eq hk_eq hl_eq hm Cmask hC0
  have hU0 : ∀ h0 : 0 < m, u ⟨0, h0⟩ = 1 := fun h0 =>
    prefixU_zero hy0 _ (by simp [hC0])
  let DA := b3OpD a As Aj Ac Ak Al U
  let W := b3Add (b3OpX U) DA
  have hX : TruncCongrBox 2 1 (opX y3 *ᵥ u) (b3Basis m s j c k l (b3OpX U)) :=
    basis3_opX hs0 hj0 hl hc_eq hk_eq hl_eq hU
  have hA : TruncCongrBox 2 1 (opD y3 (fun r => C (A r : ℚ)) *ᵥ u) (b3Basis m s j c k l DA) :=
    basis3_opD hs0 hj0 hl hc_eq hk_eq hl_eq A hU
  have hXA : TruncCongrBox 2 1 ((opX y3 + opD y3 (fun r => C (A r : ℚ))) *ᵥ u)
      (b3Basis m s j c k l W) := by
    rw [Matrix.add_mulVec]
    exact b3_add_congr (b3OpX U) DA hX hA
  have hV : TruncCongrBox 2 1 (opPhi y3 (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) *ᵥ u)
      (b3Basis m s j c k l V) := by
    rw [opPhi, ← Matrix.mulVec_mulVec]
    exact basis3_opD hs0 hj0 hl hc_eq hk_eq hl_eq B hXA
  have hU1 : U.1 = 1 := by change (1 : ℚ) * 1 = 1; exact mul_one 1
  have hU' : TruncCongrBox 2 1 u (basis3 m s j c k l 1 U.2.1 U.2.2.1 U.2.2.2.1
      U.2.2.2.2.1 U.2.2.2.2.2) := by
    simpa only [b3Basis, hU1] using hU
  have hInv : TruncCongrBox 2 1 (tInv u 1) (b3Basis m s j c k l (b3Inv U)) :=
    basis3_tInv hs0 hj0 hl hc_eq hk_eq hl_eq hU0 hU'
  exact b3_mul_congr hs0 hj0 hl hc_eq hk_eq hl_eq V (b3Inv U) hV hInv

private lemma basis3_opPsi_term {m s j c k l : ℕ} (hs0 : 0 < s) (hj0 : 0 < j) (hl : l < m)
    (hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s) (hm : 0 < m)
    (Cmask A B : Fin m → ℤ) (hC0 : Cmask ⟨0, hm⟩ = 1) :
    let y3 := basis3 m s j c k l 0 1 1 0 0 0
    let a : ℚ := A ⟨0, hm⟩; let b : ℚ := B ⟨0, hm⟩
    let As : ℚ := A ⟨s, by omega⟩; let Aj : ℚ := A ⟨j, by omega⟩
    let Ac : ℚ := A ⟨c, by omega⟩; let Ak : ℚ := A ⟨k, by omega⟩; let Al : ℚ := A ⟨l, hl⟩
    let Bs : ℚ := B ⟨s, by omega⟩; let Bj : ℚ := B ⟨j, by omega⟩
    let Bc : ℚ := B ⟨c, by omega⟩; let Bk : ℚ := B ⟨k, by omega⟩; let Bl : ℚ := B ⟨l, hl⟩
    let Cs : ℚ := Cmask ⟨s, by omega⟩; let Cj : ℚ := Cmask ⟨j, by omega⟩
    let Cc : ℚ := Cmask ⟨c, by omega⟩; let Ck : ℚ := Cmask ⟨k, by omega⟩
    let Cl : ℚ := Cmask ⟨l, hl⟩
    let U := b3OpD 1 Cs Cj Cc Ck Cl (1, 0, 0, 0, 0, 0)
    let DA := b3OpD a As Aj Ac Ak Al U
    let V := b3Add (b3OpX DA) (b3OpD b Bs Bj Bc Bk Bl DA)
    let T := b3Mul V (b3Inv U)
    TruncCongrBox 2 1
      (tMul (opPsi y3 (fun r => (C (A r : ℚ) : R2)) (fun r => (C (B r : ℚ) : R2)) *ᵥ
          prefixU y3 (fun r => (C (Cmask r : ℚ) : R2)))
        (tInv (prefixU y3 (fun r => (C (Cmask r : ℚ) : R2))) 1))
      (basis3 m s j c k l T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2) := by
  intro y3 a b As Aj Ac Ak Al Bs Bj Bc Bk Bl Cs Cj Cc Ck Cl U DA V T
  let u := prefixU y3 (fun r => (C (Cmask r : ℚ) : R2))
  let au := opD y3 (fun r => C (A r : ℚ)) *ᵥ u
  have hy0 : ∀ h0 : 0 < m, y3 ⟨0, h0⟩ = 0 := fun h0 => by
    simp [y3, basis3, basisVec, hs0.ne, hj0.ne]
  have hU : TruncCongrBox 2 1 u (b3Basis m s j c k l U) :=
    basis3_U hs0 hj0 hl hc_eq hk_eq hl_eq hm Cmask hC0
  have hU0 : ∀ h0 : 0 < m, u ⟨0, h0⟩ = 1 := fun h0 =>
    prefixU_zero hy0 _ (by simp [hC0])
  have hA : TruncCongrBox 2 1 au (b3Basis m s j c k l DA) :=
    basis3_opD hs0 hj0 hl hc_eq hk_eq hl_eq A hU
  have hX : TruncCongrBox 2 1 (opX y3 *ᵥ au) (b3Basis m s j c k l (b3OpX DA)) :=
    basis3_opX hs0 hj0 hl hc_eq hk_eq hl_eq hA
  have hB : TruncCongrBox 2 1 (opD y3 (fun r => C (B r : ℚ)) *ᵥ au)
      (b3Basis m s j c k l (b3OpD b Bs Bj Bc Bk Bl DA)) :=
    basis3_opD hs0 hj0 hl hc_eq hk_eq hl_eq B hA
  have hV : TruncCongrBox 2 1 (opPsi y3 (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) *ᵥ u)
      (b3Basis m s j c k l V) := by
    rw [opPsi, ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
    exact b3_add_congr (b3OpX DA) (b3OpD b Bs Bj Bc Bk Bl DA) hX hB
  have hU1 : U.1 = 1 := by change (1 : ℚ) * 1 = 1; exact mul_one 1
  have hU' : TruncCongrBox 2 1 u (basis3 m s j c k l 1 U.2.1 U.2.2.1 U.2.2.2.1
      U.2.2.2.2.1 U.2.2.2.2.2) := by
    simpa only [b3Basis, hU1] using hU
  have hInv : TruncCongrBox 2 1 (tInv u 1) (b3Basis m s j c k l (b3Inv U)) :=
    basis3_tInv hs0 hj0 hl hc_eq hk_eq hl_eq hU0 hU'
  exact b3_mul_congr hs0 hj0 hl hc_eq hk_eq hl_eq V (b3Inv U) hV hInv

/-- The shifted operator `𝒩 = Φ - Ψ - (b - a) X²` (`subsec:switches`). -/
def opN {m : ℕ} {R : Type*} [CommRing R] (y : Trunc m R) (A B : Fin m → R) (hm : 0 < m) :
    Matrix (Fin m) (Fin m) R :=
  opPhi y A B - opPsi y A B - (B ⟨0, hm⟩ - A ⟨0, hm⟩) • (opX y * opX y)

set_option maxHeartbeats 1200000 in
-- Normalizing the four prefix products in the six-slot ring is the expensive step.
set_option maxRecDepth 2048 in
/-- The three coefficient expansions in `eq:transfer-paths`, followed by
`eq:transfer-cubic` in those coefficients and its negative-switch specialization `eq:last-edge`. -/
theorem transfer_cubic_and_paths {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) (hσs : sigma P Q (minSwitch H) = 1)
    (hBs : B ⟨minSwitch H, (mem_switchSet_iff.mp (minSwitch_mem H)).2.1⟩ = B ⟨0, H.hm⟩)
    (hAs : A ⟨minSwitch H, (mem_switchSet_iff.mp (minSwitch_mem H)).2.1⟩ = A ⟨0, H.hm⟩)
    {j k l : ℕ} (hj0 : 0 < j) (hk_eq : k = j + minSwitch H)
    (hl_eq : l = j + 2 * minSwitch H) (hl : l < m)
    (hnj : ∀ h : ℕ, 0 < h → h ∣ m → Pb = P → Qb = Q →
      (∀ i : Fin m, h ∣ i.val → P i = Q i) →
      (∀ i : Fin m, A ⟨(i.val + h) % m, Nat.mod_lt _ H.hm⟩ = A i) →
      (∀ i : Fin m, B ⟨(i.val + h) % m, Nat.mod_lt _ H.hm⟩ = B i) → ¬ h ∣ j)
    (htj : tau P Pb j = 0) (htl : tau P Pb l = 0) :
    let s := minSwitch H; let c := 2 * s; have hc : c < m := two_mul_minSwitch_lt_m H
    let i0 : Fin m := ⟨0, H.hm⟩; let is : Fin m := ⟨s, by omega⟩
    let ij : Fin m := ⟨j, by omega⟩; let ic : Fin m := ⟨c, hc⟩
    let ik : Fin m := ⟨k, by omega⟩; let il : Fin m := ⟨l, hl⟩
    let y3 := basis3 m s j c k l 0 1 1 0 0 0
    let Nmat := opN y3 (fun r => (C (A r : ℚ) : R2)) (fun r => (C (B r : ℚ) : R2)) H.hm
    let U := prefixU y3 (fun r => (C (P r : ℚ) : R2))
    let T := prefixU y3 (fun r => (C (Q r : ℚ) : R2)) - U
    let T_xY := Q ik * (1 + Q ij) - P ij * P ik
    let T_x2Y := -P ij * P ik * P il + Q ic * Q il + Q ij * Q ik * Q il + Q ik * Q il
    let NT_x2Y := pathDelta A B il * T_x2Y + pathL A B il ik * T_xY +
      Q ic * pathL A B il ic + sigma P Q j * pathM A B il ik ij +
      pathM A B il ik is + pathM A B il ic is
    let NU_xY := P ij * P ik * pathDelta A B ik + P ij * pathL A B ik ij +
      pathM A B ik ij i0 + pathM A B ik is i0
    let NU_Y := P ij * pathDelta A B ij + pathL A B ij i0
    ((Nmat *ᵥ T) il).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = (NT_x2Y : ℚ) ∧
    ((Nmat *ᵥ U) ik).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = (NU_xY : ℚ) ∧
    ((Nmat *ᵥ U) ij).coeff (Finsupp.single 1 1) = (NU_Y : ℚ) ∧
    (NT_x2Y - NU_xY - Q ic * NU_Y + P ij * tau P Pb k * (psi A B ik - psi A B il) = 0) ∧
    (∀ z : ℤ, A i0 = z → B i0 = z → tau P Pb k = 0 → sigma P Q k = -1 →
      ∀ v w w' : ℤ, (A ij = v ∨ (z = 0 ∧ P ij = 0 ∧ Q ij = 0)) →
      B ij = v → A ik = w → B ik = w → B il = w' →
      let θ := w' - A il
      (θ ≠ 0 → w = z ∧ Q il = P il) →
      2 * (1 + z) * (w' - w) + (Q ic - P ij + (1 + w) * sigma P Q j + w - z) * (w' - v) +
        θ * ((P il + z) * (Q ic - P ij) + z * (2 + v * sigma P Q j)) = 0) := by
  intro s c hc i0 is ij ic ik il y3 Nmat U T T_xY T_x2Y NT_x2Y NU_xY NU_Y
  have hs0 : 0 < s := minSwitch_pos H
  have hs_lt : s < m := (mem_switchSet_iff.mp (minSwitch_mem H)).2.1
  have hc_eq : c = 2 * s := rfl
  have hkj : k = j + s := hk_eq
  have hlj : l = j + 2 * s := hl_eq
  have hns : ∀ h : ℕ, 0 < h → h ∣ m → (∀ i : Fin m, h ∣ i.val → P i = Q i) → ¬ h ∣ s := by
    intro h _ _ hgrid hd; have heq := hgrid is hd; rw [sigma_of_lt hs_lt] at hσs
    change Q is - P is = 1 at hσs; omega
  obtain ⟨hBc, hAc_disj⟩ := center_slot_bits H hσs hBs hAs
  have htc : tau P Pb c = 0 := by
    by_contra hne; have := disc_bounds H (by omega : 0 < c) hc hne; omega
  have hts : tau P Pb s = 0 := by
    rcases sigma_disjoint_tau H s with h | h
    · exfalso
      exact (by decide : (1 : ℤ) ≠ 0) (hσs.symm.trans h)
    · exact h
  have hPs0 : P is = 0 := by
    have := H.hP is; have := H.hQ is; rw [sigma_of_lt hs_lt] at hσs
    change Q is - P is = 1 at hσs; omega
  have hQs1 : Q is = 1 := by
    rw [sigma_of_lt hs_lt] at hσs; change Q is - P is = 1 at hσs; omega
  have hPbs0 : Pb is = 0 := by
    have ht := hts
    rw [tau_of_lt hs_lt] at ht
    change Pb is - P is = 0 at ht
    exact (sub_eq_zero.mp ht).trans hPs0
  have hQbs1 : Qb is = 1 := by
    simpa only [hPbs0, hPs0, hQs1, sub_zero, eq_comm] using H.hpair is
  have hPbj : Pb ij = P ij := by
    have ht := htj
    rw [tau_of_lt (by omega : j < m)] at ht
    exact sub_eq_zero.mp ht
  have hQbj : Qb ij = Q ij := by
    have h := H.hpair ij
    rw [hPbj] at h
    exact (sub_left_inj.mp h).symm
  have hPbc : Pb ic = P ic := by
    have ht := htc
    rw [tau_of_lt hc] at ht
    exact sub_eq_zero.mp ht
  have hQbc : Qb ic = Q ic := by
    have h := H.hpair ic
    rw [hPbc] at h
    exact (sub_left_inj.mp h).symm
  have hPbl : Pb il = P il := by
    have ht := htl
    rw [tau_of_lt hl] at ht
    exact sub_eq_zero.mp ht
  have hQbl : Qb il = Q il := by
    have h := H.hpair il
    rw [hPbl] at h
    exact (sub_left_inj.mp h).symm
  have hPbk : Pb ik = P ik + tau P Pb k := by
    rw [tau_of_lt (by omega : k < m)]
    change Pb ik = P ik + (Pb ik - P ik)
    omega
  have hQbk : Qb ik = Q ik + tau P Pb k := by
    have h := H.hpair ik
    linear_combination hPbk - h
  have hcase : tau P Pb k = 0 ∨
      (P ij = 1 ∧ Q ij = 0 ∧ P ik = Q ik ∧ P il = 0 ∧ Q il = 1) := by
    by_cases ht : tau P Pb k = 0
    · exact Or.inl ht
    · right
      obtain ⟨_, _, hj, hk, hl'⟩ :=
        disc_neighbors H hσs hj0 (hlj ▸ hl) (hkj ▸ ht)
      rw [← hkj] at hk
      rw [← hlj] at hl'
      rw [sigma_of_lt ij.isLt] at hj
      rw [sigma_of_lt ik.isLt] at hk
      rw [sigma_of_lt il.isLt] at hl'
      change Q ij - P ij = -1 at hj
      change Q ik - P ik = 0 at hk
      change Q il - P il = 1 at hl'
      have hpj := H.hP ij; have hqj := H.hQ ij
      have hpl := H.hP il; have hql := H.hQ il
      omega
  have hgrid0 : ∀ hm : 0 < m, gridSeries m ⟨0, hm⟩ = 0 := fun hm => by simp [gridSeries]
  have heval : (fun r => eval2Hom s j (prefixDiff (gridSeries m) (intMask P) (intMask Q)
      (intMask Pb) (intMask Qb) (intMask A) (intMask B) r)) =
      prefixDiff y3 (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ))
        (fun r => C (Pb r : ℚ)) (fun r => C (Qb r : ℚ))
        (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) := by
    rw [map_prefixDiff (eval2Hom s j) hgrid0
      (fun hm => by simp [intMask, H.hP0]) (fun hm => by simp [intMask, H.hQ0])
      (fun hm => by simp [intMask, H.hPb0]) (fun hm => by simp [intMask, H.hQb0])]
    rw [eval2Hom_gridSeries_basis3 hs0 hj0 hl hc_eq hkj hlj]; simp [intMask, y3]
  have hQ := basis3_opPhi_term hs0 hj0 hl hc_eq hkj hlj H.hm Q A B H.hQ0
  have hP := basis3_opPhi_term hs0 hj0 hl hc_eq hkj hlj H.hm P A B H.hP0
  have hQb := basis3_opPsi_term hs0 hj0 hl hc_eq hkj hlj H.hm Qb A B H.hQb0
  have hPb := basis3_opPsi_term hs0 hj0 hl hc_eq hkj hlj H.hm Pb A B H.hPb0
  have hdiff := TruncCongrBox.sub (TruncCongrBox.sub hQ hP) (TruncCongrBox.sub hQb hPb)
  rw [basis3_sub, basis3_sub, basis3_sub] at hdiff
  let slots (D : Fin m → ℤ) := b3OpD 1 (D is) (D ij) (D ic) (D ik) (D il) (1, 0, 0, 0, 0, 0)
  let u := slots P
  let q := slots Q
  let t := b3Sub q u
  have hU : TruncCongrBox 2 1 U (basis3 m s j c k l u.1 u.2.1 u.2.2.1 u.2.2.2.1
      u.2.2.2.2.1 u.2.2.2.2.2) :=
    basis3_U hs0 hj0 hl hc_eq hkj hlj H.hm P H.hP0
  have hUQ : TruncCongrBox 2 1 (prefixU y3 (fun r => C (Q r : ℚ)))
      (basis3 m s j c k l q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) :=
    basis3_U hs0 hj0 hl hc_eq hkj hlj H.hm Q H.hQ0
  have hT : TruncCongrBox 2 1 T (basis3 m s j c k l t.1 t.2.1 t.2.2.1 t.2.2.2.1
      t.2.2.2.2.1 t.2.2.2.2.2) := by
    simpa only [basis3_sub, t, b3Sub] using TruncCongrBox.sub hUQ hU
  have hN_congr : ∀ {f : Trunc m R2} {x : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ},
      TruncCongrBox 2 1 f (basis3 m s j c k l x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2) →
      let a' : ℚ := A i0; let b' : ℚ := B i0
      let Phi_f := b3OpD b' (B is) (B ij) (B ic) (B ik) (B il)
        (b3Add (b3OpX x) (b3OpD a' (A is) (A ij) (A ic) (A ik) (A il) x))
      let DA_f := b3OpD a' (A is) (A ij) (A ic) (A ik) (A il) x
      let Psi_f := b3Add (b3OpX DA_f) (b3OpD b' (B is) (B ij) (B ic) (B ik) (B il) DA_f)
      let X2_f := b3OpX (b3OpX x)
      let N_f := b3Sub (b3Sub Phi_f Psi_f)
        ((b' - a') * X2_f.1, (b' - a') * X2_f.2.1, (b' - a') * X2_f.2.2.1,
         (b' - a') * X2_f.2.2.2.1, (b' - a') * X2_f.2.2.2.2.1, (b' - a') * X2_f.2.2.2.2.2)
      TruncCongrBox 2 1 (Nmat *ᵥ f)
        (basis3 m s j c k l N_f.1 N_f.2.1 N_f.2.2.1 N_f.2.2.2.1 N_f.2.2.2.2.1 N_f.2.2.2.2.2) := by
    intro f x hf
    have hX1 := basis3_opX hs0 hj0 hl hc_eq hkj hlj hf
    have hA1 := basis3_opD hs0 hj0 hl hc_eq hkj hlj A hf
    have hXA := TruncCongrBox.add hX1 hA1
    rw [basis3_add, ← Matrix.add_mulVec] at hXA
    have hPhi := basis3_opD hs0 hj0 hl hc_eq hkj hlj B hXA
    have hX2 := basis3_opX hs0 hj0 hl hc_eq hkj hlj hA1
    have hB2 := basis3_opD hs0 hj0 hl hc_eq hkj hlj B hA1
    have hPsi := TruncCongrBox.add hX2 hB2
    rw [basis3_add, ← Matrix.add_mulVec, Matrix.mulVec_mulVec, ← opPsi] at hPsi
    have hXX := basis3_opX hs0 hj0 hl hc_eq hkj hlj hX1
    have hscale : ∀ {f g : Trunc m R2}, TruncCongrBox 2 1 f g →
        TruncCongrBox 2 1 ((C ((B i0 : ℚ) - A i0) : R2) • f)
          ((C ((B i0 : ℚ) - A i0) : R2) • g) := by
      intro f g h r
      simpa only [Pi.smul_apply, smul_eq_mul, mul_sub] using
        isIdealBox_mul_left (C ((B i0 : ℚ) - A i0)) (h r)
    have hsmul := hscale hXX
    rw [basis3_smul, Matrix.mulVec_mulVec, map_sub, ← Matrix.smul_mulVec] at hsmul
    dsimp only [Nmat, opN]
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, opPhi, ← Matrix.mulVec_mulVec]
    simpa only [basis3_sub, b3Sub, b3Add, b3OpX, b3OpD] using
      TruncCongrBox.sub (TruncCongrBox.sub hPhi hPsi) hsmul
  have hNT := hN_congr (x := t) hT
  have hNU := hN_congr (x := u) hU
  have hNT_eq :
      ((Nmat *ᵥ T) il).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = (NT_x2Y : ℚ) := by
    have hbox := (hNT il) (Finsupp.single 0 2 + Finsupp.single 1 1) (by simp) (by simp)
    rw [coeff_sub, basis3_coeff_x2Y hs0 hj0 hl hc_eq hkj hlj] at hbox
    rw [sub_eq_zero.mp hbox]
    simp only [NT_x2Y, T_x2Y, T_xY, pathDelta, pathL, pathM, sigma_of_lt (by omega : j < m),
      t, q, u, slots, b3Sub, b3Add, b3OpX, b3OpD, hPs0, hQs1]
    push_cast
    ring
  have hNU_xY_eq :
      ((Nmat *ᵥ U) ik).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = (NU_xY : ℚ) := by
    have hbox := (hNU ik) (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp) (by simp)
    rw [coeff_sub, basis3_coeff_xY hs0 hj0 hl hc_eq hkj hlj] at hbox
    rw [sub_eq_zero.mp hbox]
    simp only [NU_xY, pathDelta, pathL, pathM, u, slots, b3Sub, b3Add, b3OpX, b3OpD, hPs0]
    push_cast
    ring
  have hNU_Y_eq : ((Nmat *ᵥ U) ij).coeff (Finsupp.single 1 1) = (NU_Y : ℚ) := by
    have hbox := (hNU ij) (Finsupp.single 1 1) (by simp) (by simp)
    rw [coeff_sub, basis3_coeff_Y hs0 hj0 hl hc_eq hkj hlj] at hbox
    rw [sub_eq_zero.mp hbox]
    simp only [NU_Y, pathDelta, pathL, u, slots, b3Sub, b3Add, b3OpX, b3OpD]
    push_cast
    ring
  have hpdiff_ideal : ∀ r : Fin m, IsIdealBox 2 1
      (eval2Hom s j (prefixDiff (gridSeries m) (intMask P) (intMask Q)
        (intMask Pb) (intMask Qb) (intMask A) (intMask B) r)) := by
    intro r ν h0 h1
    by_cases hν0 : ν = 0
    · subst hν0
      have h0' := (hdiff r) 0 (by simp) (by simp)
      rw [coeff_sub, basis3_coeff_0 hs0 hj0 hl hc_eq hkj hlj] at h0'
      rw [congrFun heval r]
      by_cases hr : r.val = 0
      · have hz : ∀ a b : ℚ, (b * (1 + a) - b * (1 + a)) -
            (a + b * a - (a + b * a)) = 0 := by intros; ring
        simpa only [ite_eq_left hr, b3Mul, b3OpX, b3OpD, b3Inv, b3Add, mul_one, hz, sub_zero,
          prefixDiff, Pi.sub_apply, y3] using h0'
      · simpa only [ite_eq_right hr, sub_zero, prefixDiff, Pi.sub_apply, y3] using h0'
    · exact eval3_prefixDiff_vanish (s := s) (j := j) H hns hnj r hν0 h0 h1
  have hprod_zero : (tMul (prefixDiff y3 (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ))
      (fun r => C (Pb r : ℚ)) (fun r => C (Qb r : ℚ))
      (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)))
      (prefixU y3 (fun r => C (Q r : ℚ))) il).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 1) = 0 := by
    rw [← heval]
    have h0 : TruncCongrBox 2 1 (fun r => eval2Hom s j (prefixDiff (gridSeries m) (intMask P)
        (intMask Q) (intMask Pb) (intMask Qb) (intMask A) (intMask B) r)) 0 :=
      fun r => by rw [Pi.zero_apply, sub_zero]; exact hpdiff_ideal r
    have h1 := ((TruncCongrBox.tMul h0 hUQ) il) (Finsupp.single 0 2 + Finsupp.single 1 1)
      (by simp) (by simp)
    have hz : tMul (0 : Trunc m R2) (basis3 m s j c k l q.1 q.2.1 q.2.2.1 q.2.2.2.1
        q.2.2.2.2.1 q.2.2.2.2.2) il = 0 := by simp [tMul]
    simpa only [hz, sub_zero] using h1
  have hprod_basis := TruncCongrBox.trans (TruncCongrBox.tMul hdiff hUQ)
    (basis3_tMul hs0 hj0 hl hc_eq hkj hlj _ _ _ _ _ _ _ _ _ _ _ _)
  have hlhs_eq := (hprod_basis il) (Finsupp.single 0 2 + Finsupp.single 1 1) (by simp) (by simp)
  change (tMul (prefixDiff y3 (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ))
    (fun r => C (Pb r : ℚ)) (fun r => C (Qb r : ℚ)) (fun r => C (A r : ℚ))
    (fun r => C (B r : ℚ))) (prefixU y3 (fun r => C (Q r : ℚ))) il - _).coeff _ = 0 at hlhs_eq
  rw [coeff_sub, hprod_zero, zero_sub, neg_eq_zero,
    basis3_coeff_x2Y hs0 hj0 hl hc_eq hkj hlj] at hlhs_eq
  dsimp only [q, slots, i0, is, ij, ic, ik, il] at hlhs_eq
  dsimp only [is, ij, ic, ik, il] at hPs0 hQs1 hPbs0 hQbs1 hPbj hQbj hPbc hQbc hPbl hQbl hPbk hQbk
  simp only [b3Mul, b3OpX, b3OpD, b3Inv, b3Add, hPs0, hQs1, hPbs0, hQbs1, hPbj, hQbj,
    hPbc, hQbc, hPbl, hQbl, hPbk, hQbk] at hlhs_eq
  push_cast at hlhs_eq
  have hAsq : (A ⟨s, hs_lt⟩ : ℚ) = A ⟨0, H.hm⟩ := by exact_mod_cast hAs
  have hBsq : (B ⟨s, hs_lt⟩ : ℚ) = B ⟨0, H.hm⟩ := by exact_mod_cast hBs
  have hBcq : (B ⟨c, hc⟩ : ℚ) = B ⟨0, H.hm⟩ := by exact_mod_cast hBc
  simp only [hAsq, hBsq, hBcq] at hlhs_eq
  have htr : NT_x2Y - NU_xY - Q ic * NU_Y +
      P ij * tau P Pb k * (psi A B ik - psi A B il) = 0 := by
    have hq : ((NT_x2Y - NU_xY - Q ic * NU_Y +
        P ij * tau P Pb k * (psi A B ik - psi A B il) : ℤ) : ℚ) = 0 := by
      simp only [NT_x2Y, NU_xY, NU_Y, T_x2Y, T_xY, pathDelta, pathL, pathM, psi,
        sigma_of_lt (by omega : j < m), i0, is, ij, ic, ik, il]
      push_cast
      simp only [hAsq, hBsq, hBcq]
      have hcenter : A ⟨c, hc⟩ = A ⟨0, H.hm⟩ ∨
          (A ⟨0, H.hm⟩ = 0 ∧ P ⟨c, hc⟩ = 0 ∧ Q ⟨c, hc⟩ = 0) := hAc_disj
      rcases hcase with ht | ⟨hPj, hQj, hPk, hPl, hQl⟩
      · rcases hcenter with hAc | ⟨ha, hPc, hQc⟩
        · rcases H.hA i0 with ha | ha <;> rcases H.hB i0 with hb | hb <;>
            norm_num [i0, hAc, ha, hb, ht] at hlhs_eq ⊢ <;> linear_combination hlhs_eq
        · rcases H.hB i0 with hb | hb <;>
            norm_num [i0, ha, hb, hPc, hQc, ht] at hlhs_eq ⊢ <;> linear_combination hlhs_eq
      · rcases hcenter with hAc | ⟨ha, hPc, hQc⟩
        · rcases H.hA i0 with ha | ha <;> rcases H.hB i0 with hb | hb <;>
            norm_num [i0, ij, ik, il, hAc, ha, hb, hPj, hQj, ← hPk, hPl, hQl] at hlhs_eq ⊢ <;>
            linear_combination hlhs_eq
        · rcases H.hB i0 with hb | hb <;>
            norm_num [i0, ij, ik, il, ha, hb, hPc, hQc, hPj, hQj, ← hPk, hPl, hQl] at hlhs_eq ⊢ <;>
            linear_combination hlhs_eq
    exact_mod_cast hq
  refine ⟨hNT_eq, hNU_xY_eq, hNU_Y_eq, htr, ?_⟩
  intro z haz hbz htk hσk v w w' hAj hBj hAk hBk hBl θ hθ
  have hPk1 : P ik = 1 := by
    have := H.hP ik; have := H.hQ ik; rw [sigma_of_lt (by omega : k < m)] at hσk
    change Q ik - P ik = -1 at hσk; omega
  have hQk0 : Q ik = 0 := by
    rw [sigma_of_lt (by omega : k < m)] at hσk; change Q ik - P ik = -1 at hσk; omega
  have hsig_j : sigma P Q j = Q ij - P ij := sigma_of_lt (by omega)
  have hz_bin : z = 0 ∨ z = 1 := haz ▸ H.hA i0
  have hAsz : A is = z := hAs.trans haz
  have hBsz : B is = z := hBs.trans hbz
  have hBcz : B ic = z := hBc.trans hbz
  have haz₀ : A ⟨0, H.hm⟩ = z := haz
  have hbz₀ : B ⟨0, H.hm⟩ = z := hbz
  have hAc : A ic = z ∨ (z = 0 ∧ P ic = 0 ∧ Q ic = 0) := by
    rcases hAc_disj with h | ⟨h, hp, hq⟩
    · exact Or.inl (h.trans haz)
    · exact Or.inr ⟨haz.symm.trans h, hp, hq⟩
  have hw : (w' - A il) * (w - z) = 0 := by
    by_cases hzero : θ = 0
    · change w' - A il = 0 at hzero
      simp [hzero]
    · simp [(hθ hzero).1]
  have hmasks : (w' - A il) * (Q il - P il) = 0 := by
    by_cases hzero : θ = 0
    · change w' - A il = 0 at hzero
      simp [hzero]
    · simp [(hθ hzero).2]
  have hw_term : (P ij - (Q ij - P ij) * v - z) * ((w' - A il) * (w - z)) = 0 := by
    rw [hw, mul_zero]
  have hmask_term : Q ic * ((w' - A il) * (Q il - P il)) = 0 := by
    rw [hmasks, mul_zero]
  dsimp only [θ]
  rw [hsig_j]
  simp only [NT_x2Y, NU_xY, NU_Y, T_x2Y, T_xY, pathDelta, pathL, pathM, hsig_j, htk,
    zero_mul, mul_zero, add_zero, hAsz, hBsz, hBcz, haz₀, hbz₀, haz, hbz, hBj, hAk, hBk, hBl,
    hPk1, hQk0] at htr
  rcases hAj with hAj | ⟨rfl, hPj0, hQj0⟩
  · rcases hz_bin with rfl | rfl
    · rcases hAc with hAc | ⟨_, hPc0, hQc0⟩
      · norm_num [hAj, hAc] at htr
        linear_combination htr + hw_term - hmask_term
      · norm_num [hAj, hPc0, hQc0] at htr ⊢
        linear_combination htr + hw_term
    · have hAc1 : A ic = 1 := hAc.resolve_right (fun h => (by decide : (1 : ℤ) ≠ 0) h.1)
      norm_num [hAj, hAc1] at htr
      linear_combination htr + hw_term - hmask_term
  · rcases hAc with hAc | ⟨_, hPc0, hQc0⟩
    · norm_num [hPj0, hQj0, hAc] at htr ⊢
      linear_combination htr - hmask_term
    · norm_num [hPj0, hQj0, hPc0, hQc0] at htr ⊢
      linear_combination htr

end TransferCubic

/-! ### The six-slot lemma (`lem:six-slots`) -/

section SixSlots

lemma zeta_table {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) {z : ℤ}
    (ha : A ⟨0, H.hm⟩ = z) (hb : B ⟨0, H.hm⟩ = z) {i : Fin m} (hi0 : 0 < i.val)
    (hti : tau P Pb i.val = 0) :
    (0 < zeta P Pb A B i ↔ B i ≠ z) ∧ (zeta P Pb A B i = 1 → B i ≠ z) ∧
    ((zeta P Pb A B i = 1 + omega A B i) →
      B i = 1 - z ∧ A i = z ∧ P i = z ∧ Q i = z ∧
        zeta P Pb A B i = 1 + 2 * z ∧ omega A B i = 2 * z ∧ sigma P Q i.val = 0) ∧
    zeta P Pb A B i ≠ 3 + omega A B i ∧
    (sigma P Q i.val ≠ 0 →
      (zeta P Pb A B i = 0 ∨ zeta P Pb A B i = 1) ∧
        zeta P Pb A B i = (1 - 2 * z) * d P Q A B i) := by
  have hPi_eq : Pb i = P i := by rw [tau_of_lt i.isLt] at hti; simp only [Fin.eta] at hti; omega
  have hz_bin : z = 0 ∨ z = 1 := by rcases H.hA ⟨0, H.hm⟩ with h | h <;> omega
  have hζ_val : zeta P Pb A B i =
      (1 - 2 * z) * ((1 + z) * (B i - z) - z * (A i - z) + P i * (B i - A i)) := by
    unfold zeta rho; rw [ite_eq_right hi0.ne', ha, hb, hPi_eq]
    have hsub := phi_sub_psi A B i; unfold phi psi at hsub ⊢; rw [ha, hb] at hsub ⊢
    linear_combination (1 - 2 * z) * P i * hsub
  have h1 : 0 < zeta P Pb A B i ↔ B i ≠ z := by
    rw [hζ_val]
    rcases hz_bin with rfl | rfl <;> rcases H.hA i with hA | hA <;> rcases H.hB i with hB | hB <;>
      rcases H.hP i with hP | hP <;> simp [hA, hB, hP]
  have h2 : zeta P Pb A B i = 1 → B i ≠ z := fun heq => h1.mp (by omega)
  have h3 : zeta P Pb A B i = 1 + omega A B i →
      B i = 1 - z ∧ A i = z ∧ P i = z ∧ Q i = z ∧
        zeta P Pb A B i = 1 + 2 * z ∧ omega A B i = 2 * z ∧ sigma P Q i.val = 0 := by
    intro heq
    have hne_sw : sigma P Q i.val = 0 := by
      by_contra hsw; have hAB := (switch_eq_at H hi0 hsw).2; rw [ha, hb] at hAB
      have hω : omega A B i = 1 := by unfold omega; omega
      rw [hω, hζ_val] at heq
      rcases hz_bin with rfl | rfl <;> rcases H.hA i with hA | hA <;> rcases H.hB i with hB | hB <;>
        rcases H.hP i with hP | hP <;> simp_all
    have hQi : Q i = P i := by
      rw [sigma_of_lt i.isLt] at hne_sw; simp only [Fin.eta] at hne_sw; omega
    rw [hζ_val] at heq; unfold omega at heq ⊢
    rcases hz_bin with rfl | rfl <;> rcases H.hA i with hA | hA <;> rcases H.hB i with hB | hB <;>
      rcases H.hP i with hP | hP <;> simp_all
  have h4 : zeta P Pb A B i ≠ 3 + omega A B i := by
    rw [hζ_val]; unfold omega
    rcases hz_bin with rfl | rfl <;> rcases H.hA i with hA | hA <;> rcases H.hB i with hB | hB <;>
      rcases H.hP i with hP | hP <;> simp [hA, hB, hP]
  have h5 : sigma P Q i.val ≠ 0 → (zeta P Pb A B i = 0 ∨ zeta P Pb A B i = 1) ∧
      zeta P Pb A B i = (1 - 2 * z) * d P Q A B i := by
    intro hsw; have hAB := (switch_eq_at H hi0 hsw).2; rw [ha, hb] at hAB
    have hd_eq : d P Q A B i = B i - z := by
      unfold d; rw [sigma_of_lt i.isLt] at hsw; simp only [Fin.eta] at hsw
      rw [ite_eq_left (by omega), hb]
    rw [hζ_val, hd_eq]
    rcases hz_bin with rfl | rfl <;> rcases H.hA i with hA | hA <;> rcases H.hB i with hB | hB <;>
      rcases H.hP i with hP | hP <;> norm_num [hA, hB] at hAB <;> norm_num [hA, hB, hP]
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma bit_jump_heads {a b A B : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hA : A = 0 ∨ A = 1) (hB : B = 0 ∨ B = 1) (h : B - b = A - a) :
    (a - b) * (B - b) = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    norm_num at h <;> norm_num

private lemma bits_eq_of_discrepancy_balance {a b x y u v p q : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1)
    (hju : (a - b) * (u - b) = 0) (hjv : (a - b) * (v - b) = 0)
    (hbal : 2 * ((1 + 2 * b) * (x - b) - a * (y - a)) =
      (b + q) * (v - b) + (2 + b - q) * (u - b))
    (hc : (1 - (q - p)) * (v - u) = 0) : u = x ∧ x = v := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases hq with rfl | rfl
    · have huv : v - u = 0 :=
        (mul_eq_zero.mp hc).resolve_left (by omega)
      norm_num at hbal
      omega
    · norm_num at hbal
      omega
  · have huv : u = 1 ∧ v = 1 := by norm_num at hju hjv; omega
    norm_num [huv.1, huv.2] at hbal
    omega
  · have huv : u = 0 ∧ v = 0 := by norm_num at hju hjv; omega
    norm_num [huv.1, huv.2] at hbal
    omega
  · rcases hq with rfl | rfl <;> norm_num at hbal <;> omega

private lemma last_edge_bound_of_cancel {F G z pl : ℤ}
    (hz : z = 0 ∨ z = 1) (hpl : pl = 0 ∨ pl = 1)
    (hF : 1 + z ≤ F) (hG : -pl ≤ G) (hFG : F + G = 0) : z = 0 ∧ pl = 1 := by omega

private lemma bit_eq_of_ne_same {a b c : ℤ} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hab : a ≠ b) (hac : a ≠ c) :
    b = c := by omega

private lemma last_edge_bits {z v w w' a p q pc pl σ : ℤ}
    (hz : z = 0 ∨ z = 1) (hv : v = 0 ∨ v = 1) (hw : w = 0 ∨ w = 1)
    (hw' : w' = 0 ∨ w' = 1) (ha : a = 0 ∨ a = 1) (hp : p = 0 ∨ p = 1)
    (hq : q = 0 ∨ q = 1) (hpc : pc = 0 ∨ pc = 1) (hpl : pl = 0 ∨ pl = 1)
    (hσ : -1 ≤ σ ∧ σ ≤ 1)
    (hθ : w' - a ≠ 0 → w = z)
    (hperiod : v = w → w' ≠ w → q + σ = pc)
    (hedge : 2 * (1 + z) * (w' - w) + (q - p + (1 + w) * σ + w - z) * (w' - v) +
      (w' - a) * ((pl + z) * (q - p) + z * (2 + v * σ)) = 0) :
    w' = w ∨ (z = 0 ∧ w = 0 ∧ w' = 1 ∧ a = 0 ∧ pl = 1) := by
  by_cases hww' : w' = w
  · exact Or.inl hww'
  · right
    let F := 2 * (1 + z) + if v = w then q - p + (1 + w) * σ + w - z else 0
    let G := (pl + z) * (q - p) + z * (2 + v * σ)
    have hF : 1 + z ≤ F := by
      dsimp only [F]
      split_ifs with hvw
      · have hQ := hperiod hvw hww'
        have hnonneg : 0 ≤ w * (1 + σ) := mul_nonneg (by omega) (by omega)
        have hrewrite : 2 * (1 + z) + (q - p + (1 + w) * σ + w - z) =
            2 + z + pc - p + w * (1 + σ) := by linear_combination hQ
        rw [hrewrite]
        omega
      · omega
    have hG : -pl ≤ G := by
      have hprod₁ : 0 ≤ (pl + z) * (q - p + 1) := mul_nonneg (by omega) (by omega)
      have hprod₂ : 0 ≤ z * (1 + v * σ) := by
        apply mul_nonneg (by omega)
        rcases hv with rfl | rfl
        · norm_num
        · simp only [one_mul]
          omega
      dsimp only [G]
      nlinarith only [hprod₁, hprod₂]
    have hfac : (w' - w) * F + (w' - a) * G = 0 := by
      change 2 * (1 + z) * (w' - w) + (q - p + (1 + w) * σ + w - z) * (w' - v) +
        (w' - a) * G = 0 at hedge
      by_cases hvw : v = w
      · dsimp only [F]
        rw [ite_eq_left hvw]
        rw [hvw] at hedge
        linear_combination hedge
      · have hvw' : v = w' := by omega
        dsimp only [F]
        rw [ite_eq_right hvw]
        rw [hvw'] at hedge
        linear_combination hedge
    have hne : w' - a ≠ 0 := by
      intro hzero
      simp only [hzero, zero_mul, add_zero] at hfac
      have hFzero := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hww')
      have hzpos : 0 < 1 + z := by rcases hz with rfl | rfl <;> decide
      exact (ne_of_gt (hzpos.trans_le hF)) hFzero
    have haw : a = w := bit_eq_of_ne_same hw' ha hw (sub_ne_zero.mp hne) hww'
    have heq : w' - a = w' - w := congrArg (w' - ·) haw
    have hf' : (w' - w) * (F + G) = 0 :=
      (mul_add (w' - w) F G).trans ((congrArg (fun t => (w' - w) * F + t * G) heq.symm).trans hfac)
    have hFG : F + G = 0 := (mul_eq_zero.mp hf').resolve_left (sub_ne_zero.mpr hww')
    obtain ⟨hz0, hpl1⟩ := last_edge_bound_of_cancel hz hpl hF hG hFG
    have hw0 := (hθ hne).trans hz0
    have hw'1 : w' = 1 := hw'.resolve_left (fun h => hww' (h.trans hw0.symm))
    exact ⟨hz0, hw0, hw'1, haw.trans hw0, hpl1⟩

private lemma sigma_step_from_discrepancy {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) {s j k : Fin m}
    (hk : k.val = j.val + s.val) (hs : sigma P Q s.val = 1)
    (htj : tau P Pb j.val ≠ 0) (htk : tau P Pb k.val = 0) :
    sigma P Q k.val = 1 := by
  rcases H.mode with ⟨_, _, hsigned, _, _⟩ | ⟨_, _, _, hPbe, _, _, _, _, _, _⟩
  · have : NeZero m := ⟨H.hm.ne'⟩
    have hval (i : Fin m) : ((i.val : ℕ) : ZMod m).val = i.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    have hsum : (s.val : ZMod m) + (j.val : ZMod m) = (k.val : ZMod m) := by
      rw [hk, Nat.cast_add, add_comm]
    have hprod : sigma P Q (s.val : ZMod m).val * tau P Pb (j.val : ZMod m).val ≠ 0 := by
      rw [hval s, hval j, hs, one_mul]
      exact htj
    have h := hsigned (s.val : ZMod m) (j.val : ZMod m) hprod
    dsimp only at h
    rw [hsum, hval s, hval j, hval k, hs, htk, mul_zero, zero_add] at h
    have hm : (1 - sigma P Q k.val) * tau P Pb j.val = 0 := by linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right htj)).symm
  · have hzero : tau P Pb j.val = 0 := by
      rw [tau_of_lt j.isLt]
      exact sub_eq_zero.mpr (congrFun hPbe j)
    exact (htj hzero).elim

private lemma equal_flags_of_equal_zeta {z u v x y : ℤ} (hz : z = 0 ∨ z = 1)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hx : 0 < x ↔ u ≠ z) (hy : 0 < y ↔ v ≠ z) (hxy : x = y) :
    u = v := by omega

set_option maxHeartbeats 1400000 in
-- The discrepancy and negative-switch proofs combine three slot equations with the cubic transfer.
/-- The specialization in the proof of `lem:six-slots` where the cubic is available. -/
theorem lem_six_slots {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) (hσs : sigma P Q (minSwitch H) = 1)
    (hBs : B ⟨minSwitch H, (mem_switchSet_iff.mp (minSwitch_mem H)).2.1⟩ = B ⟨0, H.hm⟩)
    (hAs : A ⟨minSwitch H, (mem_switchSet_iff.mp (minSwitch_mem H)).2.1⟩ = A ⟨0, H.hm⟩)
    {j k l : ℕ} (hj0 : 0 < j) (hk_eq : k = j + minSwitch H)
    (hl_eq : l = j + 2 * minSwitch H) (hl : l < m)
    (hnj : ∀ h : ℕ, 0 < h → h ∣ m → Pb = P → Qb = Q →
      (∀ i : Fin m, h ∣ i.val → P i = Q i) →
      (∀ i : Fin m, A ⟨(i.val + h) % m, Nat.mod_lt _ H.hm⟩ = A i) →
      (∀ i : Fin m, B ⟨(i.val + h) % m, Nat.mod_lt _ H.hm⟩ = B i) → ¬ h ∣ j) :
    let ij : Fin m := ⟨j, by omega⟩; let ik : Fin m := ⟨k, by omega⟩
    let il : Fin m := ⟨l, hl⟩
    (tau P Pb k ≠ 0 → B ij = B ik ∧ B ik = B il) ∧
    (∀ z : ℤ, A ⟨0, H.hm⟩ = z → B ⟨0, H.hm⟩ = z → tau P Pb k = 0 → tau P Pb l = 0 →
      (B ik ≠ z → B il ≠ z) ∧ (zeta P Pb A B il = 1 → zeta P Pb A B ik = 1) ∧
      ((z = 1 ∨ tau P Pb j ≠ 0) → B ik = B il)) := by
  intro ij ik il
  set s := minSwitch H; set c := 2 * s
  have hs0 : 0 < s := minSwitch_pos H
  have hs_lt : s < m := (mem_switchSet_iff.mp (minSwitch_mem H)).2.1
  have hc : c < m := two_mul_minSwitch_lt_m H
  let i0 : Fin m := ⟨0, H.hm⟩; let is : Fin m := ⟨s, hs_lt⟩; let ic : Fin m := ⟨c, hc⟩
  have hts : tau P Pb s = 0 := by
    rcases sigma_disjoint_tau H s with h | h
    · exfalso
      exact (by decide : (1 : ℤ) ≠ 0) (hσs.symm.trans h)
    · exact h
  have htc : tau P Pb c = 0 := by
    by_contra hne; have := disc_bounds H (by omega : 0 < c) hc hne; omega
  have hds : d P Q A B is = 0 := by unfold d; split_ifs <;> [exact sub_eq_zero.mpr hBs; rfl]
  have hpsis : psi A B is = 0 := by unfold psi; rw [hAs, hBs, sub_self]
  have hrhos : rho P Pb A B is = 0 := by
    unfold rho; rw [ite_eq_right hs0.ne']
    have hphi : phi A B is = 0 := by unfold phi; rw [hBs, hAs, sub_self]
    rw [hBs, hAs, hphi, hpsis]; ring
  obtain ⟨hBc, hAc_disj⟩ := center_slot_bits H hσs hBs hAs
  have hdc : d P Q A B ic = 0 := by unfold d; split_ifs <;> [exact sub_eq_zero.mpr hBc; rfl]
  have hrhoc : rho P Pb A B ic = 0 := by
    have hq := switch_quadratic H (i := is) (j := is) (k := ic) hs0 hs0
      (by change 2 * s = s + s; omega)
    rw [hσs, hts, hds, hrhos] at hq
    omega
  refine ⟨?_, ?_⟩
  · intro htk
    have hlt : j + 2 * minSwitch H < m := by omega
    obtain ⟨htj, htl, hσj, hσk, hσl⟩ := disc_neighbors H hσs hj0 hlt (hk_eq ▸ htk)
    rw [← hk_eq] at hσk
    rw [← hl_eq] at htl hσl
    have hPj1 : P ij = 1 := by
      have := H.hP ij; have := H.hQ ij; rw [sigma_of_lt (by omega : j < m)] at hσj
      change Q ij - P ij = -1 at hσj; omega
    have hQj0 : Q ij = 0 := by
      rw [sigma_of_lt (by omega : j < m)] at hσj; change Q ij - P ij = -1 at hσj; omega
    have hPkQk : P ik = Q ik := by
      rw [sigma_of_lt (by omega : k < m)] at hσk; change Q ik - P ik = 0 at hσk; omega
    have hPl0 : P il = 0 := by
      have := H.hP il; have := H.hQ il; rw [sigma_of_lt hl] at hσl
      change Q il - P il = 1 at hσl; omega
    have hQl1 : Q il = 1 := by
      rw [sigma_of_lt hl] at hσl; change Q il - P il = 1 at hσl; omega
    have hswj : sigma P Q ij.val ≠ 0 := by change sigma P Q j ≠ 0; rw [hσj]; decide
    have hswl : sigma P Q il.val ≠ 0 := by change sigma P Q l ≠ 0; rw [hσl]; decide
    obtain ⟨hphij, hsw_j⟩ := switch_eq_at H hj0 hswj
    obtain ⟨hphil, hsw_l⟩ := switch_eq_at H (i := il) (by change 0 < l; omega) hswl
    change B ij - B i0 = A ij - A i0 at hsw_j
    change B il - B i0 = A il - A i0 at hsw_l
    have hdj : d P Q A B ij = B ij - B i0 := by unfold d; rw [ite_eq_left (by omega)]
    have hdl : d P Q A B il = B il - B i0 := by unfold d; rw [ite_eq_left (by omega)]
    have hheads_j : (A i0 - B i0) * (B ij - B i0) = 0 :=
      bit_jump_heads (H.hA i0) (H.hB i0) (H.hA ij) (H.hB ij) hsw_j
    have hheads_l : (A i0 - B i0) * (B il - B i0) = 0 :=
      bit_jump_heads (H.hA i0) (H.hB i0) (H.hA il) (H.hB il) hsw_l
    have hrhoj : rho P Pb A B ij = d P Q A B ij := by
      have hPbj : Pb ij = P ij := by
        rw [tau_of_lt (by omega : j < m)] at htj
        exact sub_eq_zero.mp htj
      unfold rho; rw [ite_eq_right hj0.ne', hPbj, hphij, hdj]
      change (1 + B i0) * (B ij - B i0) - A i0 * (A ij - A i0) +
        P ij * psi A B ij - P ij * psi A B ij = B ij - B i0
      linear_combination A i0 * hsw_j - hheads_j
    have hrhol : rho P Pb A B il = d P Q A B il := by
      have hPbl : Pb il = P il := by
        rw [tau_of_lt hl] at htl
        exact sub_eq_zero.mp htl
      unfold rho; rw [ite_eq_right (by omega : l ≠ 0), hPbl, hphil, hdl]
      change (1 + B i0) * (B il - B i0) - A i0 * (A il - A i0) +
        P il * psi A B il - P il * psi A B il = B il - B i0
      linear_combination A i0 * hsw_l - hheads_l
    have hq_sj := switch_quadratic H (i := is) (j := ij) (k := ik) hs0 hj0
      (by change k = s + j; omega)
    simp only [show is.val = s from rfl, show ij.val = j from rfl, show ik.val = k from rfl,
      hσs, hσj, hσk, hts, htj, hds, hrhos, hrhoj] at hq_sj
    have hd_omk : d P Q A B ij * (omega A B ik - 1) = 0 := by linear_combination hq_sj
    have hq_sk := switch_quadratic H (i := is) (j := ik) (k := il) hs0 (by change 0 < k; omega)
      (by change l = s + k; omega)
    simp only [show is.val = s from rfl, show ik.val = k from rfl, show il.val = l from rfl,
      hσs, hσk, hσl, hts, hds, hrhos, hpsis, hrhol] at hq_sk
    have hrhok_eq : rho P Pb A B ik + tau P Pb k * psi A B il = d P Q A B il := by
      linear_combination -hq_sk
    have hq_cj := switch_quadratic H (i := ic) (j := ij) (k := il) (by change 0 < c; omega) hj0
      (by change l = c + j; omega)
    simp only [show ic.val = c from rfl, show ij.val = j from rfl, show il.val = l from rfl,
      hσj, htc, htj, hdc, hrhoc, hrhoj, hrhol] at hq_cj
    have hdj_oml : d P Q A B ij * omega A B il = d P Q A B ij := by
      by_cases h0 : d P Q A B ij = 0
      · simp [h0]
      · have hdjne : B ij - B i0 ≠ 0 := fun h => h0 (hdj.trans h)
        have hab : A i0 = B i0 := sub_eq_zero.mp ((mul_eq_zero.mp hheads_j).resolve_right hdjne)
        have hom : omega A B il = 1 := by unfold omega; omega
        rw [hom, mul_one]
    have hsig_c : (1 - sigma P Q c) * (d P Q A B il - d P Q A B ij) = 0 := by
      linear_combination -hq_cj + hdj_oml
    have htr := (transfer_cubic_and_paths H hσs hBs hAs hj0 hk_eq hl_eq hl hnj htj htl).2.2.2.1
    set dj := d P Q A B ij; set dl := d P Q A B il
    set Cval := (1 + 2 * B i0) * (B ik - B i0) - A i0 * (A ik - A i0)
    have hAs' : A is = A i0 := hAs
    have hBs' : B is = B i0 := hBs
    have hBc' : B ic = B i0 := hBc
    have hAc' : A ic = A i0 ∨ (A i0 = 0 ∧ P ic = 0 ∧ Q ic = 0) := hAc_disj
    have hσj' : sigma P Q j = -1 := hσj
    have h2C : 2 * Cval = (B i0 + Q ic) * dl + (2 + B i0 - Q ic) * dj := by
      have hPbk : Pb ik = P ik + tau P Pb k := by
        rw [tau_of_lt (by omega : k < m)]
        change Pb ik = P ik + (Pb ik - P ik)
        omega
      have hrhok_def : rho P Pb A B ik = (1 + B i0) * (B ik - B i0) - A i0 * (A ik - A i0) +
          P ik * (phi A B ik - psi A B ik) - tau P Pb k * psi A B ik := by
        unfold rho; rw [ite_eq_right (by omega : k ≠ 0), hPbk]; ring
      have hsub_k : phi A B ik - psi A B ik = B ik - B i0 - (A ik - A i0) := phi_sub_psi A B ik
      have hAj_eq : A ij = A i0 + dj := by omega
      have hBj_eq : B ij = B i0 + dj := by omega
      have hAl_eq : A il = A i0 + dl := by omega
      have hBl_eq : B il = B i0 + dl := by omega
      have hdiff_ab_dj : (A i0 - B i0) * dj = 0 := by simpa only [hdj] using hheads_j
      have hdiff_ab_dl : (A i0 - B i0) * dl = 0 := by simpa only [hdl] using hheads_l
      have hd_AB : dj * (A ik - B ik) = 0 := by
        have : omega A B ik - 1 = A ik - B ik := by unfold omega; ring
        rwa [this] at hd_omk
      have hrem : (B i0 + Q ic) * dl + (2 + B i0 - Q ic) * dj - 2 * Cval =
          (pathDelta A B il * (-P ij * P ik * P il + Q ic * Q il + Q ij * Q ik * Q il +
              Q ik * Q il) +
            pathL A B il ik * (Q ik * (1 + Q ij) - P ij * P ik) + Q ic * pathL A B il ic +
            sigma P Q j * pathM A B il ik ij + pathM A B il ik is + pathM A B il ic is -
            (P ij * P ik * pathDelta A B ik + P ij * pathL A B ik ij + pathM A B ik ij i0 +
              pathM A B ik is i0) -
            Q ic * (P ij * pathDelta A B ij + pathL A B ij i0) +
            P ij * tau P Pb k * (psi A B ik - psi A B il)) +
          (tau P Pb k * psi A B il - (dl - rho P Pb A B ik)) := by
        have hiA (r : Fin m) : A ⟨0, r.pos⟩ = A i0 := rfl
        have hiB (r : Fin m) : B ⟨0, r.pos⟩ = B i0 := rfl
        simp only [pathDelta, pathL, pathM, Cval, hrhok_def, hsub_k, hσj',
          hPj1, hQj0, hPl0, hQl1, ← hPkQk, hAj_eq, hBj_eq, hAl_eq, hBl_eq, hAs', hBs', hBc',
          hiA il, hiB il]
        rcases hAc' with hAc | ⟨ha0, _, hQc0⟩
        · rw [hAc]
          rcases H.hA i0 with ha | ha <;> rcases H.hB i0 with hb | hb
          · rw [ha, hb]; linear_combination -((2 + dl) * hd_AB)
          · have hdj0 : dj = 0 := by
              simpa only [ha, hb, zero_sub, neg_one_mul, neg_eq_zero] using hdiff_ab_dj
            have hdl0 : dl = 0 := by
              simpa only [ha, hb, zero_sub, neg_one_mul, neg_eq_zero] using hdiff_ab_dl
            rw [ha, hb, hdj0, hdl0]; ring
          · have hdj0 : dj = 0 := by simpa only [ha, hb, sub_zero, one_mul] using hdiff_ab_dj
            have hdl0 : dl = 0 := by simpa only [ha, hb, sub_zero, one_mul] using hdiff_ab_dl
            rw [ha, hb, hdj0, hdl0]; ring
          · rw [ha, hb]; linear_combination -((4 + dl) * hd_AB)
        · simp only [ha0, hQc0]
          rcases H.hB i0 with hb | hb
          · rw [hb]; linear_combination -((2 + dl) * hd_AB)
          · have hdj0 : dj = 0 := by
              simpa only [ha0, hb, zero_sub, neg_one_mul, neg_eq_zero] using hdiff_ab_dj
            have hdl0 : dl = 0 := by
              simpa only [ha0, hb, zero_sub, neg_one_mul, neg_eq_zero] using hdiff_ab_dl
            rw [hb, hdj0, hdl0]; ring
      linear_combination -hrem - htr - hrhok_eq
    have hsig_c_eq : (1 - (Q ic - P ic)) * (dl - dj) = 0 := by
      rwa [sigma_of_lt hc] at hsig_c
    apply bits_eq_of_discrepancy_balance (H.hA i0) (H.hB i0) (H.hB ik) (H.hA ik)
      (H.hB ij) (H.hB il) (H.hP ic) (H.hQ ic) hheads_j hheads_l
    · simpa only [Cval, hdj, hdl] using h2C
    · rw [hdj, hdl] at hsig_c_eq
      linear_combination hsig_c_eq
  · intro z haz hbz htk htl
    have hz_bin : z = 0 ∨ z = 1 := by
      have ha := H.hA i0
      change A i0 = z at haz
      omega
    have hq_sk := switch_quadratic H (i := is) (j := ik) (k := il) hs0 (by change 0 < k; omega)
      (by change l = s + k; omega)
    simp only [show is.val = s from rfl, show ik.val = k from rfl,
      hσs, hts, htk, hds, hrhos, mul_zero, zero_add, add_zero, sub_zero] at hq_sk
    have hζ_sk : (1 + sigma P Q k) * zeta P Pb A B il =
        zeta P Pb A B ik * (1 + sigma P Q k * omega A B il) := by
      have hk_rel : sigma P Q k * d P Q A B ik * (1 - 2 * z) =
          sigma P Q k * zeta P Pb A B ik := by
        by_cases hsw : sigma P Q k = 0
        · simp [hsw]
        · have h5 := (zeta_table H haz hbz (i := ik) (by change 0 < k; omega) htk).2.2.2.2 hsw
          rw [h5.2]; ring
      unfold zeta at hk_rel ⊢
      rw [haz] at hk_rel ⊢
      linear_combination (1 - 2 * z) * hq_sk + omega A B il * hk_rel
    have htk_not_j : tau P Pb j ≠ 0 → sigma P Q k = 1 := fun htj =>
      sigma_step_from_discrepancy H (s := is) (j := ij) (k := ik) hk_eq hσs htj htk
    have ht_tab_k := zeta_table H haz hbz (i := ik) (by change 0 < k; omega) htk
    have ht_tab_l := zeta_table H haz hbz (i := il) (by change 0 < l; omega) htl
    rcases sigma_vals H k with hσk | hσk | hσk
    · have htj0 : tau P Pb j = 0 := by
        by_contra hne; exact absurd (htk_not_j hne) (by rw [hσk]; decide)
      have hσk_ne : sigma P Q ik.val ≠ 0 := by
        change sigma P Q k ≠ 0
        rw [hσk]
        decide
      have hsw_k := (switch_eq_at H (i := ik) (by change 0 < k; omega) hσk_ne).2
      rw [haz, hbz] at hsw_k
      set v := B ij; set w := B ik; set w' := B il
      have hAk : A ik = w := (sub_left_inj.mp hsw_k).symm
      set θ := w' - A il
      have hζk_θ : zeta P Pb A B ik * θ = 0 := by
        rw [hσk] at hζ_sk
        have hom : 1 - omega A B il = θ := by unfold omega; dsimp [θ, w']; ring
        rw [← hom]
        linear_combination -hζ_sk
      have hθ_hyp : θ ≠ 0 → w = z ∧ Q il = P il := by
        intro hθ
        have hζk0 : zeta P Pb A B ik = 0 := (mul_eq_zero.mp hζk_θ).resolve_right hθ
        have hwz : w = z := by by_contra hne; have := ht_tab_k.1.mpr hne; omega
        have hQlPl : Q il = P il := by
          by_contra hne
          have hsw_l := (switch_eq_at H (i := il) (by change 0 < l; omega)
            (by change sigma P Q l ≠ 0; rw [sigma_of_lt hl]; exact sub_ne_zero.mpr hne)).2
          rw [haz, hbz] at hsw_l; exact hθ (by dsimp [θ, w']; omega)
        exact ⟨hwz, hQlPl⟩
      have hq_sj := switch_quadratic H (i := is) (j := ij) (k := ik) hs0 hj0
        (by change k = s + j; omega)
      have hωk1 : omega A B ik = 1 := by unfold omega; rw [hAk]; change 1 - w + w = 1; ring
      simp only [show is.val = s from rfl, show ij.val = j from rfl, show ik.val = k from rfl,
        hσs, hts, htj0, hds, hrhos, hωk1, mul_zero, zero_add, add_zero, sub_zero, mul_one] at hq_sj
      have hζ_sj : (1 + sigma P Q j) * (zeta P Pb A B ik - zeta P Pb A B ij) = 0 := by
        have hj_rel : sigma P Q j * d P Q A B ij * (1 - 2 * z) =
            sigma P Q j * zeta P Pb A B ij := by
          by_cases hswj : sigma P Q j = 0
          · simp [hswj]
          · have h5 := (zeta_table H haz hbz (i := ij) hj0 htj0).2.2.2.2 hswj
            rw [h5.2]
            ring
        unfold zeta at hj_rel ⊢
        rw [haz] at hj_rel ⊢
        linear_combination (1 - 2 * z) * hq_sj + hj_rel
      have hζj_01 : zeta P Pb A B ij = 0 ∨ zeta P Pb A B ij = 1 := by
        have hζk_01 := (ht_tab_k.2.2.2.2 hσk_ne).1
        rcases sigma_vals H j with hσj | hσj | hσj
        · exact (zeta_table H haz hbz (i := ij) hj0 htj0).2.2.2.2
            (by change sigma P Q j ≠ 0; rw [hσj]; decide) |>.1
        · rw [hσj] at hζ_sj; omega
        · rw [hσj] at hζ_sj; omega
      have hAj_disj : A ij = v ∨ (z = 0 ∧ P ij = 0 ∧ Q ij = 0) := by
        by_cases hswj : sigma P Q j = 0
        · have hQi_j : Q ij = P ij := by
            rw [sigma_of_lt (by omega : j < m)] at hswj
            exact sub_eq_zero.mp hswj
          have hPbj : Pb ij = P ij := by
            rw [tau_of_lt (by omega : j < m)] at htj0
            exact sub_eq_zero.mp htj0
          have hζj_val : zeta P Pb A B ij =
              (1 - 2 * z) * ((1 + z) * (v - z) - z * (A ij - z) + P ij * (v - A ij)) := by
            unfold zeta rho; rw [ite_eq_right hj0.ne', haz, hbz, hPbj]
            have hsub := phi_sub_psi A B ij; unfold phi psi at hsub ⊢; rw [haz, hbz] at hsub ⊢
            linear_combination (1 - 2 * z) * P ij * hsub
          rw [hζj_val] at hζj_01
          change A ij = B ij ∨ (z = 0 ∧ P ij = 0 ∧ Q ij = 0)
          rcases hz_bin with rfl | rfl <;>
            rcases H.hA ij with hAj | hAj <;> rcases H.hB ij with hBj | hBj <;>
            rcases H.hP ij with hPj | hPj <;>
            norm_num [v, hAj, hBj, hPj] at hζj_01 <;> norm_num [hAj, hBj, hPj, hQi_j]
        · left
          have h := (switch_eq_at H (i := ij) hj0 hswj).2
          rw [haz, hbz] at h
          change A ij = B ij
          omega
      have hlast : 2 * (1 + z) * (w' - w) +
          (Q ic - P ij + (1 + w) * sigma P Q j + w - z) * (w' - v) +
          (w' - A il) * ((P il + z) * (Q ic - P ij) + z * (2 + v * sigma P Q j)) = 0 :=
        (transfer_cubic_and_paths H hσs hBs hAs hj0 hk_eq hl_eq hl hnj htj0 htl).2.2.2.2
          z haz hbz htk hσk v w w' hAj_disj rfl hAk rfl rfl hθ_hyp
      have hq_cj_eq : v = w → w' ≠ w → Q ic + sigma P Q j = P ic := by
        intro hvw hww'
        have hζjk : zeta P Pb A B ij = zeta P Pb A B ik := by
          have := hζj_01; have := (ht_tab_k.2.2.2.2 hσk_ne).1
          have h1 := (zeta_table H haz hbz (i := ij) hj0 htj0).1
          have h2 := ht_tab_k.1
          change B ij = B ik at hvw
          omega
        have hωl1 : zeta P Pb A B ik = 1 → omega A B il = 1 := fun h1 => by
          have hθ0 : θ = 0 := by
            by_contra hne
            have hwne : w ≠ z := ht_tab_k.2.1 h1
            exact hwne (hθ_hyp hne).1
          change B il - A il = 0 at hθ0
          unfold omega
          linear_combination -hθ0
        have hq_cj := switch_quadratic H (i := ic) (j := ij) (k := il) (by change 0 < c; omega) hj0
          (by change l = c + j; omega)
        simp only [show ic.val = c from rfl, show ij.val = j from rfl, show il.val = l from rfl,
          htc, htj0, hdc, hrhoc, zero_add, mul_zero, add_zero, sub_zero] at hq_cj
        have hζ_cj : (sigma P Q c + sigma P Q j) * (zeta P Pb A B il - zeta P Pb A B ij) =
            sigma P Q j * ((1 - 2 * z) * d P Q A B ij) * (omega A B il - 1) := by
          have hj_rel : sigma P Q j * ((1 - 2 * z) * d P Q A B ij) =
              sigma P Q j * zeta P Pb A B ij := by
            by_cases hsw : sigma P Q j = 0
            · simp [hsw]
            · rw [((zeta_table H haz hbz (i := ij) hj0 htj0).2.2.2.2 hsw).2]
          unfold zeta at hj_rel ⊢
          rw [haz] at hj_rel ⊢
          linear_combination (1 - 2 * z) * hq_cj + hj_rel
        have hrhs0 : sigma P Q j * ((1 - 2 * z) * d P Q A B ij) * (omega A B il - 1) = 0 := by
          by_cases hswj : sigma P Q j = 0
          · simp [hswj]
          · have h5 := (zeta_table H haz hbz (i := ij) hj0 htj0).2.2.2.2 hswj
            rw [← h5.2, hζjk]
            rcases (ht_tab_k.2.2.2.2 hσk_ne).1 with h0 | h1
            · rw [h0]; ring
            · rw [hωl1 h1]; ring
        rw [hrhs0] at hζ_cj
        have hne_ζ : zeta P Pb A B il - zeta P Pb A B ij ≠ 0 := by
          rw [hζjk, sub_ne_zero]
          intro heq
          have hsame : w ≠ z ↔ w' ≠ z := by
            change B ik ≠ z ↔ B il ≠ z
            rw [← ht_tab_k.1, ← ht_tab_l.1, heq]
          have hw := H.hB ik
          have hw' := H.hB il
          change w = 0 ∨ w = 1 at hw
          change w' = 0 ∨ w' = 1 at hw'
          omega
        have hsig_cj0 : sigma P Q c + sigma P Q j = 0 :=
          (mul_eq_zero.mp hζ_cj).resolve_right hne_ζ
        have hc_sig : sigma P Q c = Q ic - P ic := sigma_of_lt hc
        rw [hc_sig] at hsig_cj0
        linear_combination hsig_cj0
      have hσ_bounds : -1 ≤ sigma P Q j ∧ sigma P Q j ≤ 1 := by
        have h := sigma_vals H j
        omega
      have hbits := last_edge_bits hz_bin (H.hB ij) (H.hB ik) (H.hB il) (H.hA il)
        (H.hP ij) (H.hQ ic) (H.hP ic) (H.hP il) hσ_bounds (fun h => (hθ_hyp h).1) hq_cj_eq hlast
      have h_res : (w ≠ z → w' ≠ z) ∧ (zeta P Pb A B il = 1 → zeta P Pb A B ik = 1) ∧
          (z = 1 → w = w') := by
        rcases hbits with hww' | ⟨hz0, hw0, hw'1, hAl0, hPl1⟩
        · refine ⟨fun h h' => h (hww'.symm.trans h'), fun hζl => ?_, fun _ => hww'.symm⟩
          have hw_ne : w ≠ z := fun h => (ht_tab_l.2.1 hζl) (hww'.trans h)
          have hζk01 := (ht_tab_k.2.2.2.2 hσk_ne).1
          have hζk_pos := ht_tab_k.1.mpr hw_ne
          omega
        · have hPbl : Pb il = P il := by
            rw [tau_of_lt hl] at htl
            exact sub_eq_zero.mp htl
          have hζl : zeta P Pb A B il = 2 := by
            unfold zeta rho phi psi
            have hl0 : il.val ≠ 0 := by change l ≠ 0; omega
            norm_num [hl0, haz, hbz, hz0, hPbl, hw'1, hAl0, hPl1]
          exact ⟨by omega, by omega, by omega⟩
      exact ⟨h_res.1, h_res.2.1, fun hdisj => by
        rcases hdisj with hz1 | htj
        · exact h_res.2.2 hz1
        · exact absurd (htk_not_j htj) (by rw [hσk]; decide)⟩
    · rw [hσk] at hζ_sk
      have hζ_eq : zeta P Pb A B il = zeta P Pb A B ik := by omega
      refine ⟨fun hne => ht_tab_l.1.mp (hζ_eq.symm ▸ ht_tab_k.1.mpr hne), fun h1 => hζ_eq ▸ h1,
        fun hdisj => ?_⟩
      rcases hdisj with hz1 | htj
      · exact equal_flags_of_equal_zeta hz_bin (H.hB ik) (H.hB il) ht_tab_k.1 ht_tab_l.1 hζ_eq.symm
      · exact absurd (htk_not_j htj) (by rw [hσk]; decide)
    · rw [hσk] at hζ_sk
      have hζk_01 := (ht_tab_k.2.2.2.2 (by rw [hσk]; omega)).1
      have hωl_bounds : 0 ≤ omega A B il ∧ omega A B il ≤ 2 := by
        unfold omega; rcases H.hA il with hA | hA <;> rcases H.hB il with hB | hB <;> omega
      have hζl_eq : zeta P Pb A B il = zeta P Pb A B ik := by
        rcases hζk_01 with h0 | h1
        · rw [h0] at hζ_sk ⊢
          omega
        · rw [h1] at hζ_sk ⊢
          omega
      have hBeq : B ik = B il :=
        equal_flags_of_equal_zeta hz_bin (H.hB ik) (H.hB il) ht_tab_k.1 ht_tab_l.1 hζl_eq.symm
      exact ⟨fun hne => hBeq ▸ hne, fun h1 => hζl_eq ▸ h1, fun _ => hBeq⟩

/-- `lem:six-slots` without an artificial restriction on the specialization.
If a restricted period divides `j`, periodicity supplies all three bits directly. -/
theorem six_slots {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) (hσs : sigma P Q (minSwitch H) = 1)
    (hBs : B ⟨minSwitch H, (mem_switchSet_iff.mp (minSwitch_mem H)).2.1⟩ = B ⟨0, H.hm⟩)
    {j k l : ℕ} (hj0 : 0 < j) (hk_eq : k = j + minSwitch H)
    (hl_eq : l = j + 2 * minSwitch H) (hl : l < m) :
    let ij : Fin m := ⟨j, by omega⟩; let ik : Fin m := ⟨k, by omega⟩
    let il : Fin m := ⟨l, hl⟩
    (tau P Pb k ≠ 0 → B ij = B ik ∧ B ik = B il) ∧
    (∀ z : ℤ, A ⟨0, H.hm⟩ = z → B ⟨0, H.hm⟩ = z → tau P Pb k = 0 → tau P Pb l = 0 →
      (B ik ≠ z → B il ≠ z) ∧ (zeta P Pb A B il = 1 → zeta P Pb A B ik = 1) ∧
      ((z = 1 ∨ tau P Pb j ≠ 0) → B ik = B il)) := by
  classical
  intro ij ik il
  let s := minSwitch H
  have hs0 : 0 < s := minSwitch_pos H
  have hs : s < m := (mem_switchSet_iff.mp (minSwitch_mem H)).2.1
  have hc : 2 * s < m := two_mul_minSwitch_lt_m H
  have hAs : A ⟨s, hs⟩ = A ⟨0, H.hm⟩ := by
    have heq := (switch_eq_at H (i := ⟨s, hs⟩) hs0 (by rw [hσs]; omega)).2
    rw [hBs, sub_self] at heq
    exact sub_eq_zero.mp heq.symm
  by_cases hnj : ∀ h : ℕ, 0 < h → h ∣ m → Pb = P → Qb = Q →
      (∀ i : Fin m, h ∣ i.val → P i = Q i) →
      (∀ i : Fin m, A ⟨(i.val + h) % m, Nat.mod_lt _ H.hm⟩ = A i) →
      (∀ i : Fin m, B ⟨(i.val + h) % m, Nat.mod_lt _ H.hm⟩ = B i) → ¬ h ∣ j
  · exact lem_six_slots H hσs hBs hAs hj0 hk_eq hl_eq hl hnj
  · push Not at hnj
    obtain ⟨h, _, _, _, _, _, _, hper, hj⟩ := hnj
    obtain ⟨n, hn⟩ := hj
    have hiter (r : ℕ) (hr : r < m) (n : ℕ) :
        B ⟨(r + n * h) % m, Nat.mod_lt _ H.hm⟩ = B ⟨r, hr⟩ := by
      induction n with
      | zero => simp [Nat.mod_eq_of_lt hr]
      | succ n ih =>
        have hstep := hper ⟨(r + n * h) % m, Nat.mod_lt _ H.hm⟩
        change B ⟨((r + n * h) % m + h) % m, Nat.mod_lt _ H.hm⟩ =
          B ⟨(r + n * h) % m, Nat.mod_lt _ H.hm⟩ at hstep
        have heq : (⟨((r + n * h) % m + h) % m, Nat.mod_lt _ H.hm⟩ : Fin m) =
            ⟨(r + (n + 1) * h) % m, Nat.mod_lt _ H.hm⟩ :=
          Fin.ext (by simp only [Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc])
        exact (congrArg B heq.symm).trans (hstep.trans ih)
    have hadd (r : ℕ) (hr : r < m) (hjr : j + r < m) :
        B ⟨j + r, hjr⟩ = B ⟨r, hr⟩ := by
      have hstep := hiter r hr n
      have heq : r + n * h = j + r := by rw [hn]; ring
      have hindex : (⟨(r + n * h) % m, Nat.mod_lt _ H.hm⟩ : Fin m) = ⟨j + r, hjr⟩ :=
        Fin.ext (by change (r + n * h) % m = j + r; rw [heq, Nat.mod_eq_of_lt hjr])
      exact (congrArg B hindex.symm).trans hstep
    have hBj : B ij = B ⟨0, H.hm⟩ := hadd 0 H.hm (by omega)
    have hBk : B ik = B ⟨0, H.hm⟩ := by
      have hjs : j + s < m := by omega
      have hindex : ik = ⟨j + s, hjs⟩ := Fin.ext hk_eq
      exact (congrArg B hindex).trans ((hadd s hs hjs).trans hBs)
    have hBl : B il = B ⟨0, H.hm⟩ := by
      have hjc : j + 2 * s < m := by omega
      have hindex : il = ⟨j + 2 * s, hjc⟩ := Fin.ext hl_eq
      have hBc := (center_slot_bits H hσs hBs hAs).1
      exact (congrArg B hindex).trans ((hadd (2 * s) hc hjc).trans hBc)
    refine ⟨fun _ => ⟨hBj.trans hBk.symm, hBk.trans hBl.symm⟩, ?_⟩
    intro z haz hbz _ htl
    refine ⟨fun h => absurd (hBk.trans hbz) h, fun h => ?_, fun _ => hBk.trans hBl.symm⟩
    exact absurd (hBl.trans hbz)
      ((zeta_table H haz hbz (i := il) (by change 0 < l; omega) htl).2.1 h)

end SixSlots

end SkewRibbonTensor.FirstColumn
