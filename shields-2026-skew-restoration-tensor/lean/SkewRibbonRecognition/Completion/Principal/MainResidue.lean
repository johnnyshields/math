-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Principal/MainResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Principal/MainResidue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Principal/MainResidue.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Principal.ChartTop
import SkewRibbonRecognition.Completion.Principal.TailPorts
import SkewRibbonRecognition.Completion.SourceReductionMainPos

/-!
# Main Residue

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`.
The main-channel sum leaves the supported least-label tail pair.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing Comparison MvPolynomial LineTail

section Main
variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t) (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

local notation "F" => FractionRing Lambda
local notation "f" => algebraMap Lambda F
local notation "T" => MvPolynomial ℕ F
local notation "𝔸" => jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))
local notation "𝒞" => jtDet hh (cutBm μ) (cutCm μ)
local notation "pw" => pivW μ.period μ.width
local notation "M" => span V
local notation "m" => Finset.card (betaX V)
local notation "G" => coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V) (portYs V)
local notation "ρ" => (fun x : Fin (betaX V).card => 2 * (portXs V x : ℤ))
local notation "γ" => (fun y : Fin (betaX V).card => 2 * (portYs V y : ℤ))

noncomputable def principalMainPort (S : PrincipalChart μ s t M) (w : ℤ) (ℓ : ℕ) (n : ℕ+)
    (x y : Fin m) : T :=
  C (((f 𝒞) ^ (2*M+ℓ))⁻¹) *
    (C (f (eRl μ t V x * eSl μ t V y)) * S.tag n (mainKernelWeight V ℓ x y)
      (eKernelNum hl hc hph hW (V := V) (μ.period * M + μ.width - w) x y))

include hl hc hph hW hV in
private theorem top_coarse_pair {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width)
    {L0 : ℤ} (hL : 0 < L0) (n : ℕ+) (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (S : PrincipalChart μ s t M) (y0 x0 x y : Fin m) :
    S.topMap (ztop pw (eCoarseWeight V y0 x0 x y) (eCoarsePair μ s t V y0 x0 x y)) =
      (C (f 𝔸) : T) ^ (2 * (m - 1)) *
        ((principalFreeJT V).adjugate y0 x * (principalFreeJT V).adjugate y x0) *
        C (f (eRl μ t V x * eSl μ t V y)) := by
  obtain ⟨hs0,hsv,hsB,ht0,htv,htC⟩ := eHyps hl hc hph hW
  have hM : ∀ a b, Jet pw (dh n) (ρ a - γ b) (2*L0+2) (G a b) :=
    coarseGm_jet (ordinaryNativeData hl hc hph hW) hs0 hsv hsB ht0 htv htC (portXs V) (portYs V)
      hL (e := 2*(μ.width : ℤ)-w) (by omega) n (by rw [hn]; ring)
  have hx := (Jet.adjugate _ ρ γ hM y0 x).1
  have hy := (Jet.adjugate _ ρ γ hM y x0).1
  have hr := (eRl_jet hl hc hph hW hw0 hwv hL n hn (2*L0+2) x).1
  have hs := (eSl_jet hl hc hph hW hw0 hwv hL n hn (2*L0+2) y).1
  unfold eCoarseWeight eCoarsePair
  rw [ztop_mul ((hr.mul hs).mul hx) hy, ztop_mul (hr.mul hs) hx]
  simp only [add_zero]
  rw [map_mul, map_mul, S.top_const hl hc hph hW (by simpa only [add_zero] using hr.mul hs),
    S.top_adjugate hl hc hph hW hV, S.top_adjugate hl hc hph hW hV, pow_mul]
  ring

set_option maxHeartbeats 2200000 in
include hl hc hph hW hV in
/-- The actual leading tagged derivative of the main channel has only the two
coarse cofactor weights and the differentiated restoration kernel. -/
theorem principal_main_tag {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width)
    (ℓ : ℕ) (hℓ : 0 < (ℓ : ℤ)) (n : ℕ+) (hn : (n : ℤ) = μ.period * ℓ + 2 * μ.width - w)
    (S : PrincipalChart μ s t M) (y0 x0 : Fin m) (hy0 : portYs V y0 = 0) (hx0 : portXs V x0 = M)
    (D : ℕ) (hD : (D : ℤ) = 2 * (∑ a, 2 * (portXs V a : ℤ)) - 2 * (∑ b, 2 * (portYs V b : ℤ)) - 2 * ℓ)
    (hqt : ∀ k : Fin M, ZDeg wPiv ((wPiv k : ℤ) - 2 * (ℓ : ℤ) - 2) (dD n (S.q k)))
    (hnpiv : ∀ j : Fin M, pivIdx μ.period μ.width j ≠ n)
    (hker : ∀ x y : Fin m,
      S.topMap (ztop pw (mainKernelWeight V ℓ x y)
        (dh n (eKernelNum hl hc hph hW (V := V) (μ.period * M + μ.width - w) x y))) =
        S.tag n (mainKernelWeight V ℓ x y) (eKernelNum hl hc hph hW (V := V)
          (μ.period * M + μ.width - w) x y)) :
    (C (((f 𝒞) ^ (2*M+ℓ))⁻¹) : T) *
        (C (((f 𝔸) ^ (2 * (m - 1)))⁻¹) *
          S.tag n D (eMainX hl hc hph hW V (μ.period * M + μ.width - w) y0 x0)) =
      ∑ x, ∑ y, ((principalFreeJT V).adjugate y0 x * (principalFreeJT V).adjugate y x0) *
        principalMainPort hl hc hph hW S w ℓ n x y := by
  change _ * (_ * MvPolynomial.rename _ (ztop _ _ (dD n (substΨ _ S.q _)))) = _
  rw [e_main_top hl hc hph hW hV hw0 hwv hℓ n hn S.q S.bounded hqt hnpiv y0 x0 hy0 hx0 D hD]
  change _ * (_ * S.topMap (∑ x, ∑ y, mainTerm hl hc hph hW V w ℓ n y0 x0 x y)) = _
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold mainTerm principalMainPort
  rw [map_mul, top_coarse_pair hl hc hph hW hV hw0 hwv hℓ n hn S, hker]
  have hA : f 𝔸 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Lambda F)).2
    (pivot_A_prime hl hc hph hW).ne_zero
  have e : (C (((f 𝔸) ^ (2 * (m - 1)))⁻¹) : T) * C (f 𝔸) ^ (2 * (m - 1)) = 1 := by
    rw [← (MvPolynomial.C : F →+* T).map_pow, ← (MvPolynomial.C : F →+* T).map_mul,
      inv_mul_cancel₀ (pow_ne_zero _ hA), map_one]
  linear_combination ((C (((f 𝒞) ^ (2*M+ℓ))⁻¹) : T) *
    ((principalFreeJT V).adjugate y0 x * (principalFreeJT V).adjugate y x0) *
    C (f (eRl μ t V x * eSl μ t V y)) *
    S.tag n (mainKernelWeight V ℓ x y)
      (eKernelNum hl hc hph hW (V := V) (μ.period * M + μ.width - w) x y)) * e

set_option maxHeartbeats 2000000 in
include hl hc hph hW hV in
/-- Sum the normalized port residues at the first supported label. The step is
independent of the native choices: those affect only the kernel residue and its unit. -/
theorem principal_main_sum_error (S : PrincipalChart μ s t M) (w : ℤ) (ℓ : ℕ) (n : ℕ+)
    (y0 x0 : Fin m) (hy0 : portYs V y0 = 0) (hx0 : portXs V x0 = M)
    {k : ℕ} (P : Profile (k+1)) (hP : cellProfile V = ⟨k+1,P⟩)
    (hle : (ℓ : ℤ) - M ≤ leastLabel P) (u : F)
    (hport : ∀ x y : Fin m, PrincipalResidue (localAtPrime 𝔸 (pivot_A_prime hl hc hph hW)) (f 𝔸)
      (principalMainPort hl hc hph hW S w ℓ n x y -
        (if (portXs V x : ℤ) - portYs V y = (ℓ : ℤ) - M then C u else 0))) :
    PrincipalResidue (localAtPrime 𝔸 (pivot_A_prime hl hc hph hW)) (f 𝔸)
      ((∑ x, ∑ y, ((principalFreeJT V).adjugate y0 x * (principalFreeJT V).adjugate y x0) *
          principalMainPort hl hc hph hW S w ℓ n x y) -
        C u * principalLetters (principalTailAt P ((ℓ : ℤ) - M))) := by
  classical
  set O := localAtPrime 𝔸 (pivot_A_prime hl hc hph hW)
  let a (x y : Fin m) := (principalFreeJT V).adjugate y0 x * (principalFreeJT V).adjugate y x0
  let e (x y : Fin m) : T := if (portXs V x : ℤ) - portYs V y = (ℓ : ℤ) - M then C u else 0
  have hreg (x y : Fin m) (ν : ℕ →₀ ℕ) : (a x y).coeff ν ∈ O := by
    dsimp [a]
    rw [principalFreeAdj_eq hV, principalFreeAdj_eq hV, ← map_mul]
    exact principalLetters_regular (pivot_A_prime hl hc hph hW) _ ν
  have he : (∑ x, ∑ y, a x y * e x y) = C u * principalLetters (principalTailAt P ((ℓ : ℤ) - M)) := by
    rw [← principal_tail_ports hV P hP _ hle y0 x0 hy0 hx0]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp only [e, a]
    split_ifs <;> ring
  change PrincipalResidue O (f 𝔸) ((∑ x, ∑ y, a x y * principalMainPort hl hc hph hW S w ℓ n x y) - _)
  rw [← he, ← Finset.sum_sub_distrib]
  refine PrincipalResidue.sum _ _ fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine PrincipalResidue.sum _ _ fun y _ => ?_
  rw [← mul_sub]
  exact PrincipalResidue.mul_regular (hreg x y) (hport x y)

set_option maxHeartbeats 1800000 in
include hl hc hph hW hV in
/-- The normalized leading tagged derivative of the whole main channel leaves
exactly the least-label cofactor pair modulo the local prime. -/
theorem principal_main_error (S : PrincipalChart μ s t M) {w : ℤ}
    (hw0 : 0 ≤ w) (hwv : w < μ.width) (ℓ d : ℕ) (hℓ : 0 < ℓ) (hMd : M = ℓ + d)
    (n : ℕ+) (hn : (n : ℤ) = μ.period * ℓ + 2*μ.width - w)
    (p q : Fin (Finset.card (cutBp μ)) ⊕ Unit)
    (hp : markRowLab (Bp := cutBp μ) s p = μ.width)
    (hq : markColLab (ordinaryNativeData hl hc hph hW).hcp t q = 0)
    (y0 x0 : Fin m) (hy0 : portYs V y0 = 0) (hx0 : portXs V x0 = M)
    (D : ℕ) (hD : (D : ℤ) = 2 * (∑ a, 2 * (portXs V a : ℤ)) -
      2 * (∑ b, 2 * (portYs V b : ℤ)) - 2 * ℓ)
    {k : ℕ} (P : Profile (k+1)) (hP : cellProfile V = ⟨k+1,P⟩)
    (hle : (ℓ : ℤ) - M ≤ leastLabel P) :
    PrincipalResidue (localAtPrime 𝔸 (pivot_A_prime hl hc hph hW)) (f 𝔸)
      (C (((f 𝒞) ^ (2*M+ℓ))⁻¹) * (C (((f 𝔸) ^ (2 * (m - 1)))⁻¹) *
        S.tag n D (eMainX hl hc hph hW V (μ.period * M + μ.width - w) y0 x0)) -
        C (PrincipalChart.extremeWeight hl hc hph hW M ℓ d p q) *
          principalLetters (principalTailAt P ((ℓ : ℤ) - M))) := by
  have hlz : 0 < (ℓ : ℤ) := by exact_mod_cast hℓ
  have hv := (ord_bounds hl hc hph hW).2.2
  have hqt := ord_tag_bound hl hc hph hW hlz (e := 2 * (μ.width : ℤ)-w)
    (by omega) (by omega) n (by rw [hn]; ring) S.q S.bounded S.probe
  have hnp : ∀ j : Fin M, pivIdx μ.period μ.width j ≠ n :=
    PrincipalChart.tag_nonpivot hl hc hph hW hw0 hwv ℓ n hn
  have hker := fun x y => (PrincipalChart.kernel_tag_top hl hc hph hW hV S hw0 hwv ℓ hℓ n hn x y).symm
  rw [principal_main_tag hl hc hph hW hV hw0 hwv ℓ hlz n hn S y0 x0 hy0 hx0 D hD hqt hnp hker]
  apply principal_main_sum_error hl hc hph hW hV S w ℓ n y0 x0 hy0 hx0 P hP hle
  intro x y ν
  unfold principalMainPort
  rw [← hker x y]
  exact PrincipalChart.main_port_residue hl hc hph hW hV S hw0 hwv ℓ d hℓ hMd n hn p q hp hq x y ν

end Main

end SkewRibbonRecognition
