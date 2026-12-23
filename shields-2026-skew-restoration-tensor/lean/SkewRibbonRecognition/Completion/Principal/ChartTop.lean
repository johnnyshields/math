-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Principal/ChartTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Principal/ChartTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Principal/ChartTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Principal.TailPorts
import SkewRibbonRecognition.Completion.SourceReductionTopAdj
import SkewRibbonRecognition.Completion.SourceReductionMainPos

/-!
# Chart Top

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`.
The common triangular pivot solution and the tagged leading form for each actual port.

Sorry-free.
-/

namespace SkewRibbonRecognition
open SkewGluing Comparison LineTail Matrix MvPolynomial

/-- One common solution of the triangular chart, independent of the port lists. -/
structure PrincipalChart (μ : MarkedInner) (s t : ℤ) (M : ℕ) where
  q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda)
  bounded : ∀ k, WDeg (wPiv (M := M)) (wPiv k) (q k)
  probe : ∀ k : Fin M, substΨ (fun j : Fin M => pivIdx μ.period μ.width j) q
    (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ)+1)) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X k

namespace PrincipalChart
variable {μ : MarkedInner} {s t : ℤ} {M : ℕ}
local notation "F" => FractionRing Lambda
local notation "f" => algebraMap Lambda F
local notation "A" => jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))
local notation "pw" => pivW μ.period μ.width
local notation "T" => MvPolynomial ℕ F

noncomputable def solve (hl : μ.IsLegal) (hc : μ.case = .a) (hp : μ.IsPhases s t)
    (hw : μ.W.Nonempty) (M : ℕ) : PrincipalChart μ s t M :=
  let h := pivot_coordinates hl hc hp hw M
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩

noncomputable def topMap (S : PrincipalChart μ s t M) : Lambda →+* T :=
  (MvPolynomial.rename (R := F) (fun i : Fin M => (i : ℕ)+1)).toRingHom.comp
    (MvPolynomial.aeval (qTop (r := μ.period) (v := μ.width) S.q)).toRingHom

noncomputable def tag (S : PrincipalChart μ s t M) (n : ℕ+) (k : ℤ) (p : Lambda) : T :=
  MvPolynomial.rename (fun i : Fin M => (i : ℕ)+1)
    (ztop (wPiv (M := M)) k (dD n (substΨ (fun j : Fin M => pivIdx μ.period μ.width j) S.q p)))

variable (hl : μ.IsLegal) (hc : μ.case = .a) (hp : μ.IsPhases s t) (hw : μ.W.Nonempty)
include hl hc hp hw

/-- The homogeneous evaluation of a zero-cost polynomial is its constant image. -/
theorem top_const (S : PrincipalChart μ s t M) {p : Lambda} (h : ZDeg pw 0 p) :
    S.topMap (ztop pw 0 p) = MvPolynomial.C (f p) := by
  obtain ⟨hr,hv0,hv⟩ := ord_bounds hl hc hp hw
  rw [ztop_zero_self h]; simp [topMap, aeval_qTop_zero hr hv0 hv S.q h]

/-- Positive probes after leading-form substitution. Only the component at the probe's
weight is evaluated; no regularity of the complete rational pivot is needed. -/
theorem top_probe (S : PrincipalChart μ s t M) (k : Fin M) :
    S.topMap (ztop pw (wPiv k) (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t)
      (cutCm μ) s t ((k : ℕ)+1))) = MvPolynomial.C (f A) * MvPolynomial.X ((k : ℕ)+1) := by
  obtain ⟨hr,hv0,hv⟩ := ord_bounds hl hc hp hw
  obtain ⟨hs0,hsv,hsB,ht0,htv,htC⟩ := eHyps hl hc hp hw
  let raw := insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ)+1)
  have hb : WDeg pw (wPiv k) raw := by
    intro d hd
    have h := insG_zdeg (ordinaryNativeData hl hc hp hw) hs0 hsv ht0 htv hsB htC
      ((k : ℕ)+1) d hd
    unfold wPiv; exact_mod_cast h
  have hm : ((MvPolynomial.aeval S.q).restrictScalars ℚ).comp
      (coord (fun j : Fin M => pivIdx μ.period μ.width j)) =
        MvPolynomial.aeval (qSub (r := μ.period) (v := μ.width) S.q) := by
    apply MvPolynomial.algHom_ext; intro j; simp [coord,qSub]
  have hprobe : MvPolynomial.aeval (qSub (r := μ.period) (v := μ.width) S.q) raw =
      MvPolynomial.C (f A) * MvPolynomial.X k := (congrArg (fun g => g raw) hm).symm.trans (S.probe k)
  have h := ztop_aeval_alg hb _ (qSub_wdeg hr hv0 hv S.q S.bounded)
  rw [hprobe] at h
  have hx := ztop_mul (w := wPiv (M := M)) (ZDeg.of_wdeg (WDeg.const (f A)))
    (ZDeg.of_wdeg (WDeg.var (w := wPiv (M := M)) (K := F) k))
  simp only [Nat.cast_zero, zero_add, ztop_C, ztop_X, ite_true] at hx
  rw [hx] at h
  change MvPolynomial.C (f A) * MvPolynomial.X k =
    MvPolynomial.aeval (qTop (r := μ.period) (v := μ.width) S.q) (ztop pw (wPiv k) raw) at h
  change MvPolynomial.rename _ (MvPolynomial.aeval _ (ztop pw (wPiv k) raw)) = _
  rw [← h, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]

variable {V : Diagram} (hV : IsConnectedSkew V)
local notation "G" => coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V) (portYs V)
local notation "ρ" => (fun x : Fin (betaX V).card => 2 * (portXs V x : ℤ))
local notation "γ" => (fun y : Fin (betaX V).card => 2 * (portYs V y : ℤ))

include hV in
theorem top_matrix (S : PrincipalChart μ s t (span V)) :
    (topMat pw ρ γ G).map S.topMap = (MvPolynomial.C (f A) : T) • principalFreeJT V := by
  apply Matrix.ext; intro x y
  change S.topMap (ztop pw (2*(portXs V x : ℤ) - 2*(portYs V y : ℤ))
    (if portYs V y ≤ portXs V x then insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t)
    (cutCm μ) s t (portXs V x - portYs V y) else 0)) = MvPolynomial.C (f A) *
      (if portYs V y < portXs V x then MvPolynomial.X (portXs V x - portYs V y)
       else if portYs V y = portXs V x then 1 else 0)
  rcases lt_trichotomy (portYs V y) (portXs V x) with h | h | h
  · rw [ite_eq_left h.le, ite_eq_left h]
    let k : Fin (span V) := ⟨portXs V x - portYs V y - 1, by have := portXs_le hV x; omega⟩
    have hk : (k : ℕ)+1 = portXs V x - portYs V y := by dsimp [k]; omega
    have hkw : (wPiv k : ℤ) = 2*(portXs V x : ℤ)-2*(portYs V y : ℤ) := by unfold wPiv; omega
    simpa only [hk,hkw] using top_probe hl hc hp hw S k
  · rw [h, ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), ite_eq_left rfl, mul_one, sub_self, Nat.sub_self]
    have h0 : insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0 = A := by
      simp [insG,insDet,chainUnion,nativeBlock,shiftSet_zero]
    rw [h0]
    apply top_const hl hc hp hw
    obtain ⟨hr,hv0,hv⟩ := ord_bounds hl hc hp hw
    obtain ⟨hs0,hsv,hsB,ht0,htv,htC⟩ := eHyps hl hc hp hw
    simpa only [h0, Nat.cast_zero, mul_zero] using
      insG_zdeg (ordinaryNativeData hl hc hp hw) hs0 hsv ht0 htv hsB htC 0
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, ztop_zero, map_zero]

include hV in
theorem top_adjugate (S : PrincipalChart μ s t (span V)) (y x : Fin (betaX V).card) :
    S.topMap (ztop pw ((∑ a, ρ a - ρ x) - (∑ b, γ b - γ y)) (Matrix.adjugate G y x)) =
      MvPolynomial.C (f A) ^ ((betaX V).card - 1) * (principalFreeJT V).adjugate y x := by
  obtain ⟨hs0,hsv,hsB,ht0,htv,htC⟩ := eHyps hl hc hp hw
  have hm (a b : Fin (betaX V).card) : ZDeg pw (ρ a - γ b) (G a b) := by
    unfold coarseGm; simp only [Matrix.of_apply]; split_ifs with h
    · have hdeg := insG_zdeg (ordinaryNativeData hl hc hp hw) hs0 hsv ht0 htv hsB htC (portXs V a-portYs V b)
      convert hdeg using 1
      push_cast [Nat.cast_sub h]
      ring
    · exact ZDeg.zero _
  rw [show ((∑ a, ρ a - ρ x) - (∑ b, γ b - γ y)) = (∑ a, ρ a) - (∑ b, γ b) - ρ x + γ y by ring,
    ztop_adjugate_entry G ρ γ hm]
  change (S.topMap.mapMatrix (topMat pw ρ γ G).adjugate) y x = _
  rw [RingHom.map_adjugate, RingHom.mapMatrix_apply, top_matrix hl hc hp hw hV S,
    Matrix.adjugate_smul, Fintype.card_fin]
  rfl

end PrincipalChart
end SkewRibbonRecognition

namespace SkewRibbonRecognition
open Matrix Finset MvPolynomial SkewGluing Comparison
namespace PrincipalChart
variable {μ : MarkedInner} {s t : ℤ} {V : Diagram}
variable (hl : μ.IsLegal) (hc : μ.case = .a) (hp : μ.IsPhases s t) (hw : μ.W.Nonempty)
  (hV : IsConnectedSkew V)
local notation "F" => FractionRing Lambda
local notation "φ" => algebraMap Lambda F
local notation "A" => jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))
local notation "B" => jtDet hh (cutBp μ) (cutCp μ t)
local notation "H" => jtDet hh (cutBm μ) (cutCm μ)
local notation "O" => localAtPrime A (pivot_A_prime hl hc hp hw)
local notation "pw" => pivW μ.period μ.width
local notation "c" => (MvPolynomial.C : F →+* MvPolynomial ℕ F)
set_option quotPrecheck false
local notation "κ" => eKernelNum hl hc hp hw (V := V)
local notation "b₀" => ((cutBp μ).card + (cutBm μ).card)
local notation "E" => (ordinaryNativeData hl hc hp hw).hcp

include hl hc hp hw in
theorem tag_nonpivot {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width) (ℓ : ℕ) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * ℓ + 2 * μ.width - w) {M : ℕ} (i : Fin M) :
    pivIdx μ.period μ.width i ≠ n := by
  obtain ⟨hr,hv0,hv⟩ := ord_bounds hl hc hp hw
  intro he
  have h := pivIdx_coe hr hv0 i
  rw [he, hn] at h
  have hm : μ.period * (((i : ℕ) : ℤ)+1-ℓ) = μ.width-w := by linarith only [h]
  by_cases ha : ((i : ℕ) : ℤ)+1-ℓ ≤ 0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le ha]
  · have hh : 1 ≤ ((i : ℕ) : ℤ)+1-ℓ := by omega
    nlinarith [mul_le_mul_of_nonneg_left hh hr.le]

include hl hc hp hw hV in
theorem kernel_tag_top (S : PrincipalChart μ s t (span V)) {w : ℤ}
    (hw0 : 0 ≤ w) (hwv : w < μ.width) (ℓ : ℕ) (hℓ : 0 < ℓ) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * ℓ + 2 * μ.width - w) (x y : Fin (betaX V).card) :
    let wt := mainKernelWeight V (ℓ : ℤ) x y
    let p := κ (μ.period * span V + μ.width - w) x y
    S.tag n wt p = S.topMap (ztop pw wt (dh n p)) := by
  dsimp only
  obtain ⟨hr,hv0,hv⟩ := ord_bounds hl hc hp hw
  let k := mainKernelWeight V (ℓ : ℤ) x y
  by_cases hkn : 0 ≤ k
  · have he : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkn
    have hqt := ord_tag_bound hl hc hp hw (show 0 < (ℓ : ℤ) by exact_mod_cast hℓ)
      (e := 2 * (μ.width : ℤ)-w) (by omega) (by omega) n (by rw [hn]; ring) S.q S.bounded S.probe
    have hder := e_dh_kernelNum_zdeg hl hc hp hw hV hw0 hwv n (ℓ : ℤ) hn x y
    change ZDeg pw k _ at hder
    have h := ztop_dD_substΨ hr hv0 hv n (tag_nonpivot hl hc hp hw hw0 hwv ℓ n hn) (ℓ : ℤ) S.q
      S.bounded hqt (e_kernelNum_zdeg hl hc hp hw hV hw0 hwv.le x y) k.toNat he
      (by rw [he]; exact hder)
    rw [he] at h
    exact congrArg (MvPolynomial.rename (fun i : Fin (span V) => (i : ℕ)+1)) h
  · change MvPolynomial.rename _ (ztop _ k _) = S.topMap (ztop _ k _)
    simp [ztop,hkn]

include hl hc hp hw in
theorem diagonal_pair (x y : Fin (betaX V).card) :
    eRl μ t V x * eSl μ t V y = (-1) ^ ((portXs V x + portYs V y)*b₀) *
      (B*H) ^ (portXs V x + (span V - portYs V y)) := by
  have he : (cutCp μ t).card + (cutCm μ).card = b₀ := by
    rw [(ordinaryNativeData hl hc hp hw).hcp,(ordinaryNativeData hl hc hp hw).hcm]
  unfold eRl eSl eBC
  rw [he,add_mul,pow_add,pow_add]; ring

/-- Common signed multiplier of the extreme. `C` has already canceled, and `B`
is a unit at the marked prime. -/
noncomputable def extremeWeight (M ℓ d : ℕ) (p q : Fin (cutBp μ).card ⊕ Unit) : F :=
  (-1) ^ (d*b₀) * φ B ^ ℓ * (φ B ^ (M+1)) ^ 2 * markLW E (s := s) p * markRW E (t := t) q

theorem diagonal_clear {K : Type*} [Field K] (b h : K) (hh : h ≠ 0) (M ℓ k : ℕ) :
    (h ^ (2*M+ℓ))⁻¹ * (b*h)^(ℓ+k) * h^(2*M) = b^(ℓ+k)*h^k := by
  rw [mul_pow, pow_add h (2*M), pow_add h ℓ]
  field_simp

include hl hc hp hw hV in
/-- The cleared main kernel at every actual port, *before* multiplication by either
coarse cofactor. This is an equality modulo the prime, not membership of an individual
uncleared pivot. The witness selectors and signed unit are fixed once for the pair. -/
theorem main_port_residue [CharZero F] (S : PrincipalChart μ s t (span V)) {w : ℤ}
    (hw0 : 0 ≤ w) (hwv : w < μ.width) (ℓ d : ℕ) (hℓ : 0 < ℓ) (hM : span V = ℓ+d)
    (n : ℕ+) (hn : (n : ℤ) = μ.period * ℓ + 2 * μ.width - w)
    (p q : Fin (cutBp μ).card ⊕ Unit) (hpr : markRowLab (Bp := cutBp μ) s p = μ.width)
    (hqc : markColLab E t q = 0) (x y : Fin (betaX V).card) (ν : ℕ →₀ ℕ) :
    let wt := mainKernelWeight V ℓ x y
    let D := κ (μ.period * span V + μ.width-w) x y
    ∃ z ∈ O, (c ((φ H ^ (2*span V+ℓ))⁻¹) * (c (φ (eRl μ t V x * eSl μ t V y)) *
      S.topMap (ztop pw wt (dh n D))) -
      (if (portXs V x : ℤ) - portYs V y = (ℓ : ℤ) - span V then
        c (extremeWeight hl hc hp hw (span V) ℓ d p q) else 0)).coeff ν = φ A * z := by
  dsimp only
  let X := portXs V x
  let Y := portYs V y
  let M := span V
  let b := φ B
  let h := φ H
  let sign : F := (-1)^((X+Y)*b₀)
  have hYn : Y ≤ M := portYs_le hV y
  have hc0 : h ≠ 0 := by change φ H ≠ 0; rw [← jtDet_hΛ_eq]; exact eHC hl hc hp hw
  have hdiag : φ (eRl μ t V x * eSl μ t V y) = sign * (b*h) ^ (X+(M-Y)) := by
    rw [diagonal_pair hl hc hp hw]; simp [b,h,sign,X,Y,M]
  rw [← kernel_tag_top hl hc hp hw hV S hw0 hwv ℓ hℓ n hn x y, hdiag]
  let eqw := mainKernelWeight V (ℓ : ℤ) x y
  let Z := κ (μ.period * (span V : ℤ) + μ.width-w) x y
  have eqw_def : eqw = 2*((M : ℤ)+X-Y-ℓ) := by dsimp [eqw,mainKernelWeight,X,Y,M]; ring
  change ∃ z ∈ O, (c ((h^(2*M+ℓ))⁻¹) * (c (sign*(b*h)^(X+(M-Y))) * S.tag n eqw Z) -
    (if (X : ℤ)-Y=(ℓ : ℤ)-M then c _ else 0)).coeff ν = φ A * z
  rcases lt_trichotomy ((M : ℤ)+X-Y-ℓ) 0 with hneg | hext | hpos
  · have h0 : S.tag n eqw Z = 0 := by simp [tag,ztop,show ¬ 0 ≤ eqw by omega]
    exact ⟨0,(O).zero_mem,by simp [h0,show ¬ (X : ℤ)-Y=(ℓ : ℤ)-M by omega]⟩
  · have hxy : (X : ℤ)-Y=(ℓ : ℤ)-M := by omega
    have he := principal_port_extreme hl hc hp hw hV hw0 hwv (show 0 < (ℓ : ℤ) by exact_mod_cast hℓ)
      n hn S.q S.bounded S.probe x y hxy p q hpr hqc
    have hker : S.tag n eqw Z = c ((h^M*b^(M+1))^2 * markLW E (s := s) p * markRW E (t := t) q) := by
      unfold tag; rw [show eqw=0 by omega,he]; simp [b,h,M]
    have hm : M = ℓ+d := hM
    have hY : Y = X+d := by omega
    have hs : sign = (-1:F)^(d*b₀) := by
      dsimp [sign]; rw [show (X+Y)*b₀ = (X*b₀ + X*b₀) + d*b₀ by rw [hY]; ring,pow_add,
        Even.neg_one_pow (show Even (X*b₀+X*b₀) from ⟨_,rfl⟩),one_mul]
    have hlen : X+(M-Y)=ℓ := by omega
    refine ⟨0,(O).zero_mem,?_⟩
    rw [ite_eq_left hxy,hker,← map_mul,← map_mul,hlen,hs]
    have heq : (h^(2*M+ℓ))⁻¹ * ((-1:F)^(d*b₀)*(b*h)^ℓ *
        ((h^M*b^(M+1))^2*markLW E (s := s) p*markRW E (t := t) q)) =
      extremeWeight hl hc hp hw M ℓ d p q := by
      have hcan := diagonal_clear b h hc0 M ℓ 0
      simp only [add_zero,pow_zero,mul_one] at hcan
      unfold extremeWeight
      change _ = (-1:F)^(d*b₀)*b^ℓ*(b^(M+1))^2*_*_
      rw [mul_pow (h^M) (b^(M+1)),← pow_mul,Nat.mul_comm M 2]
      linear_combination (-1:F)^(d*b₀) * (b^(M+1))^2 * markLW E (s := s) p * markRW E (t := t) q * hcan
    rw [heq]; simp [M]
  · let k := ((M : ℤ)+X-Y-ℓ).toNat
    have hk : (k : ℤ)=(M : ℤ)+X-Y-ℓ := Int.toNat_of_nonneg hpos.le
    have hk' : 0 < k := by omega
    obtain ⟨W,hW,hReg⟩ := principal_port_positive hl hc hp hw hV hw0 hwv
      (show 0 < (ℓ : ℤ) by exact_mod_cast hℓ) n hn S.q S.bounded S.probe x y hk' hk
    let ret := MvPolynomial.rename (R := F) (fun j : Fin M => (j : ℕ)+1)
    have hker : S.tag n eqw Z = c (h^(2*M)) * ret W := by
      unfold tag; rw [show eqw = ((2*k : ℕ) : ℤ) by omega,hW]; simp [ret,h,M]
    obtain ⟨z,hz,he⟩ := hReg ν
    change h^k * (ret W).coeff ν = φ A * z at he
    have hob : b ∈ O := alg_mem_localAtPrime _ _
    have hos : sign ∈ O := (O).pow_mem ((O).neg_mem (O).one_mem) _
    refine ⟨sign*b^(ℓ+k)*z,(O).mul_mem ((O).mul_mem hos ((O).pow_mem hob _)) hz,?_⟩
    rw [ite_eq_right (show ¬ (X : ℤ)-Y=(ℓ : ℤ)-M by omega),sub_zero,hker]
    simp only [coeff_C_mul]
    rw [show X+(M-Y)=ℓ+k by omega]
    have hcan := diagonal_clear b h hc0 M ℓ k
    calc _ = sign * ((h^(2*M+ℓ))⁻¹*(b*h)^(ℓ+k)*h^(2*M)) * (ret W).coeff ν := by ring
         _ = _ := by rw [hcan]; linear_combination sign*b^(ℓ+k)*he

end PrincipalChart
end SkewRibbonRecognition
