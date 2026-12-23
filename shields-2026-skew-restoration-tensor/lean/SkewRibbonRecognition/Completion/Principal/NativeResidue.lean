-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Principal/NativeResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Principal/NativeResidue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Principal/NativeResidue.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Principal.ChartTop
import SkewRibbonRecognition.Completion.SourceReductionNativeNativeZero
import SkewRibbonRecognition.Completion.Principal.TailPorts

/-!
# Native Residue

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`.
The differentiated one-native channels and their vanishing at the marked prime.

Sorry-free.
-/

namespace SkewRibbonRecognition
open SkewGluing Finset Comparison Matrix MvPolynomial
namespace PrincipalChart
variable {μ : MarkedInner} {s t : ℤ} {V : Diagram}
local notation "F" => FractionRing Lambda
local notation "φ" => algebraMap Lambda F
local notation "pw" => pivW μ.period μ.width
local notation "A" => jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))
local notation "C₀" => (MvPolynomial.C : F →+* MvPolynomial ℕ F)
variable (hl : μ.IsLegal) (hc : μ.case = .a) (hp : μ.IsPhases s t) (hw : μ.W.Nonempty)
set_option quotPrecheck false
local notation "G" => coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V) (portYs V)
local notation "rX" => (fun x : Fin (betaX V).card => 2*(portXs V x : ℤ))
local notation "rY" => (fun y : Fin (betaX V).card => 2*(portYs V y : ℤ))
local notation "area" => ((∑ x, rX x) - ∑ y, rY y)
local notation "potAt" => fun p : Fin (eIM μ V).card => pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl p)

/-- Substitution commutes with the critical derivative at integer weight, including
negative weights. The strict derivative loss of the moving pivots is essential. -/
theorem tag_critical {M : ℕ} (S : PrincipalChart μ s t M) {n : ℕ+} {ℓ k : ℤ}
    (hr : 0 < μ.period) (hv0 : 0 ≤ (μ.width : ℤ)) (hv : (μ.width : ℤ) < μ.period)
    (hnp : ∀ i : Fin M, pivIdx μ.period μ.width i ≠ n)
    (hqt : ∀ i : Fin M, ZDeg (wPiv (M := M)) ((wPiv i : ℤ)-2*ℓ-2) (dD n (S.q i)))
    {p : Lambda} (hb : ZDeg pw (k+2*ℓ) p) (hd : ZDeg pw k (dh n p)) :
    S.tag n k p = S.topMap (ztop pw k (dh n p)) := by
  by_cases hk : 0 ≤ k
  · have e : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    have h := ztop_dD_substΨ hr hv0 hv n hnp ℓ S.q S.bounded hqt hb k.toNat (by omega)
      (by rw [e]; exact hd)
    rw [e] at h
    exact congrArg (MvPolynomial.rename (fun i : Fin M => (i : ℕ)+1)) h
  · simp [tag,ztop,hk]

theorem tag_mul_jet {M : ℕ} (S : PrincipalChart μ s t M) {n : ℕ+} {ℓ a k : ℤ}
    (hr : 0 < μ.period) (hv0 : 0 ≤ (μ.width : ℤ)) (hv : (μ.width : ℤ) < μ.period)
    (hnp : ∀ i : Fin M, pivIdx μ.period μ.width i ≠ n)
    (hqt : ∀ i : Fin M, ZDeg (wPiv (M := M)) ((wPiv i : ℤ)-2*ℓ-2) (dD n (S.q i)))
    {p b : Lambda} (hp : Jet pw (dh n) a (2*ℓ+2) p) (hb : ZDeg pw (k+2*ℓ) b)
    (hd : ZDeg pw k (dh n b)) :
    S.tag n (a+k) (p*b) = S.topMap (ztop pw a p) * S.tag n k b := by
  have hp' : ZDeg pw (a+k+2*ℓ) (p*b) := by rw [add_assoc]; exact hp.1.mul hb
  rw [tag_critical S hr hv0 hv hnp hqt hp' (zdeg_dh_mul_jet hp hb hd (by omega)),
    ztop_dh_mul_jet hp hb hd (by omega),map_mul,tag_critical S hr hv0 hv hnp hqt hb hd]

theorem tag_sum {M : ℕ} (S : PrincipalChart μ s t M) (n : ℕ+) (k : ℤ) {ι : Type*}
    (I : Finset ι) (g : ι → Lambda) : S.tag n k (∑ i ∈ I, g i) = ∑ i ∈ I, S.tag n k (g i) := by
  simp only [tag,substΨ,map_sum,dD_sum,ztop_sum]

variable (hV : IsConnectedSkew V)
include hl hc hp hw hV in
theorem top_det (S : PrincipalChart μ s t (span V)) :
    S.topMap (ztop pw area (Matrix.det G)) = (C₀ (φ A))^(betaX V).card * (principalFreeJT V).det := by
  obtain ⟨hs0,hsv,hsB,ht0,htv,htC⟩ := eHyps hl hc hp hw
  have hm (a b : Fin (betaX V).card) : ZDeg pw (rX a - rY b) (G a b) := by
    unfold coarseGm; simp only [Matrix.of_apply]; split_ifs with h
    · have hdeg := insG_zdeg (ordinaryNativeData hl hc hp hw) hs0 hsv ht0 htv hsB htC (portXs V a-portYs V b)
      convert hdeg using 1
      push_cast [Nat.cast_sub h]
      ring
    · exact ZDeg.zero _
  rw [ztop_det G rX rY hm]
  change S.topMap ((topMat pw rX rY G).det) = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, top_matrix hl hc hp hw hV S, Matrix.det_smul, Fintype.card_fin]

set_option maxHeartbeats 1600000 in
include hl hc hp hw hV in
/-- Geometry and leading coefficients of a single native channel, with *both* orientations
using port depth `j`. For the right native selector use `a=y₀,b=x` and `left=false`;
for the left selector use `a=y,b=x₀`. -/
theorem native_kernel_bounds [CharZero F] {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (n : ℕ+) (hn : (n : ℤ) = μ.period * ℓ + 2 * μ.width - w)
    (left : Bool) (i : Fin (betaX V).card) (p : Fin (eIM μ V).card)
    (hpot : (potAt) p = if left then 0 else 2*(span V : ℤ)) :
    let j := if left then portYs V i else span V - portXs V i
    let Q := μ.period * (span V : ℤ) + μ.width-w
    let g := if left then eNatLeftInner hl hc hp hw (V := V) Q p i else eNatRightInner hl hc hp hw (V := V) Q p i
    ZDeg pw (2*((span V : ℤ)-j)) g ∧ ZDeg pw (2*((span V : ℤ)-j)-2*ℓ) (dh n g) := by
  obtain ⟨hs0,hsv,hsB,ht0,htv,htC⟩ := eHyps hl hc hp hw
  obtain ⟨T, -, -, -⟩ := native_channel_bundle (ordinaryNativeData hl hc hp hw) (ord_bounds hl hc hp hw).1
    (span V) rfl (eCM_card hl hc hp hw V) hs0 hsv ht0 htv hw0 hwv
    (portXs_le hV) (portYs_le hV) n (ℓ : ℤ) (by exact_mod_cast hℓ) hn
  cases left with
  | true =>
    change (potAt) p = 0 at hpot
    have r := selectorRow_rowVec T (by change ((potAt) p)%2=0; rw [hpot]; rfl)
    have b := bilinear_form_zdeg T r (colVec_uNum T i)
    have d := dh_bilinear_form_zdeg T r (colVec_uNum T i)
    change ZDeg pw (2*(span V:ℤ)+(potAt) p-2*(portYs V i:ℤ)) _ at b
    change ZDeg pw (2*(span V:ℤ)+(potAt) p-2*(portYs V i:ℤ)-2*ℓ) _ at d
    rw [hpot] at b d
    refine ⟨ZDeg.mono ?_ b,ZDeg.mono ?_ d⟩ <;> simp only [ite_true] <;> omega
  | false =>
    change (potAt) p = 2*(span V : ℤ) at hpot
    have r := selectorCol_colVec T (by change ((potAt) p)%2=0; rw [hpot]; omega)
    have b := bilinear_form_zdeg T (rowVec_ellNum T i) r
    have d := dh_bilinear_form_zdeg T (rowVec_ellNum T i) r
    change ZDeg pw (2*(span V:ℤ)+2*(portXs V i:ℤ)-(potAt) p) _ at b
    change ZDeg pw (2*(span V:ℤ)+2*(portXs V i:ℤ)-(potAt) p-2*ℓ) _ at d
    rw [hpot] at b d
    have hb := portXs_le hV i
    refine ⟨ZDeg.mono ?_ b,ZDeg.mono ?_ d⟩ <;> simp only [Bool.false_eq_true,ite_false,Nat.cast_sub hb] <;> omega

end PrincipalChart
end SkewRibbonRecognition

namespace SkewRibbonRecognition
open SkewGluing Comparison Matrix MvPolynomial Finset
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
local notation "C₀" => (MvPolynomial.C : F →+* MvPolynomial ℕ F)
set_option quotPrecheck false
local notation "G" => coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V) (portYs V)
local notation "rX" => (fun x : Fin (betaX V).card => 2*(portXs V x : ℤ))
local notation "rY" => (fun y : Fin (betaX V).card => 2*(portYs V y : ℤ))
local notation "a₂" => ((∑ x, rX x) - ∑ y, rY y)
local notation "potAt" => fun p : Fin (eIM μ V).card => pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl p)
local notation "m₁" => ((betaX V).card-1)

include hl hc hp hw hV in
/-- The native coefficient at port depth `j` *before* convolution with coarse minors.
The extra `A` from the coarse determinant is retained even at weight zero. -/
theorem native_port_residue [CharZero F] (S : PrincipalChart μ s t (span V)) {w : ℤ}
    (hw0 : 0 ≤ w) (hwv : w < μ.width) (ℓ d : ℕ) (hℓ : 0 < ℓ) (hM : span V = ℓ+d)
    (n : ℕ+) (hn : (n : ℤ) = μ.period * ℓ + 2 * μ.width - w)
    (left : Bool) (p : Fin (eIM μ V).card) (i : Fin (betaX V).card)
    (hpot : (potAt) p = if left then 0 else 2*(span V : ℤ)) (ν : ℕ →₀ ℕ) :
    let j := if left then portYs V i else span V - portXs V i
    let Q := μ.period * (span V : ℤ) + μ.width-w
    let g := if left then eNatLeftInner hl hc hp hw (V := V) Q p i else eNatRightInner hl hc hp hw (V := V) Q p i
    let v := if left then eSl μ t V i else eRl μ t V i
    ∃ z ∈ O, (C₀ ((φ H^(2*span V+ℓ))⁻¹ * φ A * φ v) * S.tag n (2*((d:ℤ)-j)) g).coeff ν =
      φ A ^ (1+ν.degree) * z := by
  dsimp only
  let M := span V
  let j := if left then portYs V i else span V - portXs V i
  let v := if left then eSl μ t V i else eRl μ t V i
  let Q := μ.period * (span V : ℤ) + μ.width-w
  let g := if left then eNatLeftInner hl hc hp hw (V := V) Q p i else eNatRightInner hl hc hp hw (V := V) Q p i
  change ∃ z ∈ O, (C₀ ((φ H^(2*M+ℓ))⁻¹ * φ A * φ v) * S.tag n (2*((d:ℤ)-j)) g).coeff ν = _
  have hC : φ H ≠ 0 := by rw [← jtDet_hΛ_eq]; exact eHC hl hc hp hw
  by_cases hle : j ≤ d
  · let k := d-j
    have hk : d = j+k := by dsimp [k]; omega
    have hm : M = ℓ + d := hM
    have hu : ∃ u : F, u ∈ O ∧ φ v = u * (φ B * φ H)^(ℓ+k) := by
      cases left with
      | false =>
        change d = M-portXs V i+k at hk
        have hb := portXs_le hV i
        have ex : portXs V i = ℓ+k := by change portXs V i ≤ M at hb; omega
        refine ⟨φ ((-1 : Lambda)^(portXs V i*((cutBp μ).card+(cutBm μ).card))),alg_mem_localAtPrime _ _,?_⟩
        simp [v,eRl,eBC,ex]
      | true =>
        change d = portYs V i+k at hk
        have ex : M-portYs V i = ℓ+k := by omega
        refine ⟨φ ((-1 : Lambda)^(portYs V i*((cutCp μ t).card+(cutCm μ).card))),alg_mem_localAtPrime _ _,?_⟩
        simp [v,eSl,eBC,show span V-portYs V i=ℓ+k from ex]
    obtain ⟨u,hu,hv⟩ := hu
    obtain ⟨W,he,hGood⟩ : ∃ W : MvPolynomial (Fin (span V)) F,
        S.tag n (2*((d:ℤ)-j)) g = C₀ (φ H ^ (2*M)) * MvPolynomial.rename (fun i : Fin (span V) => (i:ℕ)+1) W ∧
        GoodAt O (φ A) (φ H) k (MvPolynomial.rename (fun i : Fin (span V) => (i:ℕ)+1) W) := by
      have hwt : 2*((d:ℤ)-j) = ((2*k : ℕ) : ℤ) := by omega
      cases left with
      | true =>
        change (potAt) p = 0 at hpot
        obtain ⟨W,he,hgood⟩ := e_mask_budget_native_left hl hc hp hw hV hw0 hwv
          (show 0 < (ℓ:ℤ) by exact_mod_cast hℓ) n hn S.q S.bounded S.probe (pp := p)
          (by change ((potAt) p)%2=0; rw [hpot]; rfl) i k (by
            change ((2*k:ℕ):ℤ)=2*(span V:ℤ)+(potAt) p-2*(portYs V i:ℤ)-2*ℓ
            rw [hpot]; change d = portYs V i+k at hk; omega)
        refine ⟨W,?_,hgood⟩
        simpa [tag,hwt,g,Q,eNatLeftInner,M,two_mul] using
          congrArg (MvPolynomial.rename (fun i : Fin (span V) => (i:ℕ)+1)) he
      | false =>
        change (potAt) p = 2*(span V : ℤ) at hpot
        have hi := portXs_le hV i
        obtain ⟨W,he,hgood⟩ := e_mask_budget_native_right hl hc hp hw hV hw0 hwv
          (show 0 < (ℓ:ℤ) by exact_mod_cast hℓ) n hn S.q S.bounded S.probe i (qq := p)
          (by change ((potAt) p)%2=0; rw [hpot]; omega) k (by
            change ((2*k:ℕ):ℤ)=2*(span V:ℤ)+2*(portXs V i:ℤ)-(potAt) p-2*ℓ
            rw [hpot]; change d = span V-portXs V i+k at hk; omega)
        refine ⟨W,?_,hgood⟩
        simpa [tag,hwt,g,Q,eNatRightInner,M,two_mul] using
          congrArg (MvPolynomial.rename (fun i : Fin (span V) => (i:ℕ)+1)) he
    obtain ⟨z,hz,hz'⟩ := hGood.2 ν
    refine ⟨u * φ B^(ℓ+k) * z,(O).mul_mem ((O).mul_mem hu ((O).pow_mem (alg_mem_localAtPrime _ _) _)) hz,?_⟩
    rw [he,hv]; simp only [coeff_C_mul]
    rw [hz',pow_add (φ A) 1 ν.degree,pow_one]
    have hcan := diagonal_clear (φ B) (φ H) hC M ℓ k
    calc _ = ((φ H^(2*M+ℓ))⁻¹*(φ B*φ H)^(ℓ+k)*φ H^(2*M)) *
            (φ A*u*φ A^ν.degree*z*(φ H^k)⁻¹) := by ring
         _ = _ := by rw [hcan]; field_simp
  · have h0 : S.tag n (2*((d:ℤ)-j)) g = 0 := by simp [tag,ztop,show ¬ 0 ≤ 2*((d:ℤ)-j) by omega]
    exact ⟨0,(O).zero_mem,by simp [h0]⟩

end PrincipalChart
end SkewRibbonRecognition

namespace SkewRibbonRecognition
open SkewGluing Comparison LineTail Finset Matrix MvPolynomial
namespace PrincipalChart
variable {μ : MarkedInner} {s t : ℤ} {V : Diagram}
variable (hl : μ.IsLegal) (hc : μ.case = .a) (hp : μ.IsPhases s t) (hw : μ.W.Nonempty) (hV : IsConnectedSkew V)
local notation "F" => FractionRing Lambda
local notation "φ" => algebraMap Lambda F
local notation "A" => jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))
local notation "H" => jtDet hh (cutBm μ) (cutCm μ)
local notation "O" => localAtPrime A (pivot_A_prime hl hc hp hw)
local notation "pw" => pivW μ.period μ.width
local notation "C₀" => (MvPolynomial.C : F →+* MvPolynomial ℕ F)
set_option quotPrecheck false
local notation "G" => coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V) (portYs V)
local notation "rX" => (fun x : Fin (betaX V).card => 2*(portXs V x : ℤ))
local notation "rY" => (fun y : Fin (betaX V).card => 2*(portYs V y : ℤ))
local notation "a₂" => ((∑ x, rX x) - ∑ y, rY y)
local notation "potAt" => fun p : Fin (eIM μ V).card => pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl p)
local notation "m₁" => ((betaX V).card-1)

include hl hc hp hw hV in
/-- The complete one-native channel has zero residue under the same normalization as
`eMainX`. `b` is an optional local multiplier; its jet hypothesis is the only property used. -/
theorem native_sum [CharZero F] (S : PrincipalChart μ s t (span V)) {w : ℤ}
    (hw0 : 0 ≤ w) (hwv : w < μ.width) (ℓ d : ℕ) (hℓ : 0 < ℓ) (hM : span V = ℓ+d)
    (n : ℕ+) (hn : (n : ℤ) = μ.period * ℓ + 2 * μ.width - w)
    (left : Bool) (p : Fin (eIM μ V).card) (x0 y0 : Fin (betaX V).card)
    (hx0 : portXs V x0 = span V) (hy0 : portYs V y0 = 0)
    (hpot : (potAt) p = if left then 0 else 2*(span V : ℤ))
    (b : Lambda) (hb : Jet pw (dh n) 0 (2*(ℓ:ℤ)+2) b) :
    let Q := μ.period * (span V : ℤ) + μ.width-w
    let X := if left then eNatLeftX hl hc hp hw (V := V) Q x0 p else eNatRightX hl hc hp hw (V := V) Q y0 p
    PrincipalResidue O (φ A) (C₀ ((φ H ^ (2*span V+ℓ))⁻¹) * (C₀ ((φ A ^ (2*m₁))⁻¹) *
      S.tag n (2*a₂-2*ℓ) (b*(Matrix.det G*X)))) := by
  classical
  let Q := μ.period*(span V : ℤ)+μ.width-w
  let u (i : Fin (betaX V).card) := if left then eSl μ t V i else eRl μ t V i
  let j (i : Fin (betaX V).card) := if left then portYs V i else span V-portXs V i
  let g (i : Fin (betaX V).card) := if left then eNatLeftInner hl hc hp hw (V := V) Q p i else
    eNatRightInner hl hc hp hw (V := V) Q p i
  let yy (i : Fin (betaX V).card) := if left then i else y0
  let xx (i : Fin (betaX V).card) := if left then x0 else i
  let adjW (i : Fin (betaX V).card) := ((∑ a, rX a - rX (xx i)) - (∑ a, rY a - rY (yy i)))
  let c (i : Fin (betaX V).card) := (b * Matrix.det G) * (u i * Matrix.adjugate G (yy i) (xx i))
  let wt (i : Fin (betaX V).card) : ℤ := 2*((d:ℤ)-j i)
  let deg : ℤ := 2*a₂-2*ℓ
  have hℓz : 0 < (ℓ:ℤ) := by exact_mod_cast hℓ
  have hz := eHyps hl hc hp hw
  obtain ⟨hs0,hsv,hsB,ht0,htv,htC⟩ := hz
  have dat := ordinaryNativeData hl hc hp hw
  have hraw (i k : Fin (betaX V).card) := coarseGm_jet dat hs0 hsv hsB ht0 htv htC
    (portXs V) (portYs V) hℓz (e := 2*(μ.width:ℤ)-w) (by omega) n (by rw [hn]; ring) i k
  have hdet := Jet.det G rX rY hraw
  have hu (i) : Jet pw (dh n) 0 (2*(ℓ:ℤ)+2) (u i) := by
    cases left
    · exact eRl_jet hl hc hp hw hw0 hwv hℓz n hn _ _
    · exact eSl_jet hl hc hp hw hw0 hwv hℓz n hn _ _
  have hadj (i) : Jet pw (dh n) (adjW i) (2*(ℓ:ℤ)+2) (Matrix.adjugate G (yy i) (xx i)) :=
    Jet.adjugate G rX rY hraw _ _
  have hco (i) : Jet pw (dh n) (a₂+adjW i) (2*(ℓ:ℤ)+2) (c i) := by
    simpa only [zero_add] using (hb.mul hdet).mul ((hu i).mul (hadj i))
  have hdeg (i) : a₂+adjW i+wt i = deg := by
    have hi := portXs_le hV i
    have hm : (span V : ℤ) = ℓ+d := by exact_mod_cast hM
    cases left <;> dsimp [adjW,yy,xx,wt,j,deg] <;>
      simp only [hx0,hy0,Nat.cast_zero,Nat.cast_sub hi] <;> linarith only [hm]
  have hexp : b*(Matrix.det G*(if left then eNatLeftX hl hc hp hw (V := V) Q x0 p
      else eNatRightX hl hc hp hw (V := V) Q y0 p)) = ∑ i, c i*g i := by
    cases left <;> simp [eNatLeftX,eNatRightX,c,u,yy,xx,g,Finset.mul_sum,mul_assoc]
  dsimp only; rw [hexp,tag_sum,Finset.mul_sum,Finset.mul_sum]
  apply PrincipalResidue.sum
  intro i _
  obtain ⟨hr,hv0,hv⟩ := ord_bounds hl hc hp hw
  have hqt := ord_tag_bound hl hc hp hw hℓz (e := 2*(μ.width:ℤ)-w) (by omega) (by omega)
    n (by rw [hn]; ring) S.q S.bounded S.probe
  obtain ⟨hg0,hgd⟩ := native_kernel_bounds hl hc hp hw hV hw0 hwv ℓ hℓ n hn left i p hpot
  have hj : 2*((span V : ℤ)-j i)=wt i+2*ℓ := by dsimp [wt]; omega
  change ZDeg pw (2*((span V : ℤ)-j i)) (g i) at hg0
  change ZDeg pw (2*((span V : ℤ)-j i)-2*ℓ) (dh n (g i)) at hgd
  rw [hj] at hg0 hgd; rw [add_sub_cancel_right] at hgd
  have hprod := tag_mul_jet S hr hv0 hv (tag_nonpivot hl hc hp hw hw0 hwv ℓ n hn) hqt
    (hco i) hg0 hgd
  rw [hdeg i] at hprod
  have htop : S.topMap (ztop pw (a₂+adjW i) (c i)) = C₀ (φ b) *
       (C₀ (φ A) ^ (betaX V).card * (principalFreeJT V).det) *
       (C₀ (φ (u i)) * (C₀ (φ A)^m₁*(principalFreeJT V).adjugate (yy i) (xx i))) := by
    unfold c
    have h := ztop_mul (hb.1.mul hdet.1) ((hu i).1.mul (hadj i).1)
    simp only [zero_add] at h
    rw [h,← zero_add a₂,ztop_mul hb.1 hdet.1,← zero_add (adjW i),ztop_mul (hu i).1 (hadj i).1]
    simp only [map_mul,top_const hl hc hp hw S hb.1,top_const hl hc hp hw S (hu i).1,
      top_det hl hc hp hw hV S,top_adjugate hl hc hp hw hV S,adjW]
  change PrincipalResidue O (φ A) (_*(_*S.tag n deg (c i*g i)))
  rw [hprod,htop]
  have ha : φ A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Lambda F)).2 (pivot_A_prime hl hc hp hw).ne_zero
  have hcpos := Fin.pos i
  have hcm : (betaX V).card=m₁+1 := by omega
  have hcancel : (φ A ^ (2*m₁))⁻¹ * φ A ^ (betaX V).card * φ A ^ m₁ = φ A := by
    let m := m₁
    change (φ A ^ (2*m))⁻¹ * φ A ^ (betaX V).card * φ A ^ m = φ A
    change (betaX V).card=m+1 at hcm
    rw [hcm,pow_succ]
    simp only [two_mul,pow_add]
    field_simp
  let P := (cellProfile V).2
  let cof := (LineTail.jt P).adjugate (portEquiv V (yy i)) (portEquiv V (xx i))
  have eDet : (principalFreeJT V).det = principalLetters P.schur := by
    rw [principalFreeJT_eq V hV,det_submatrix_equiv_self,← RingHom.map_det]; rfl
  rw [eDet,principalFreeAdj_eq hV]
  have hreg : PrincipalResidue O (φ A) (C₀ ((φ H^(2*span V+ℓ))⁻¹*φ A*φ (u i)) * S.tag n (wt i) (g i)) := by
    intro ν
    obtain ⟨z,hz,he⟩ := native_port_residue hl hc hp hw hV S hw0 hwv ℓ d hℓ hM n hn left p i hpot ν
    change (C₀ _ * S.tag n (wt i) (g i)).coeff ν = _ at he
    exact ⟨φ A^ν.degree*z,(O).mul_mem ((O).pow_mem (alg_mem_localAtPrime _ _) _) hz,by rw [he,pow_add (φ A) 1 ν.degree,pow_one]; ring⟩
  have hr := hreg.mul_regular (principalLetters_regular (pivot_A_prime hl hc hp hw) (P.schur*cof))
  have hbreg : ∀ ν, (C₀ (φ b)).coeff ν ∈ O := by intro ν; rw [coeff_C]; split <;> first | exact alg_mem_localAtPrime _ _ | exact (O).zero_mem
  have hh := hr.mul_regular hbreg
  change PrincipalResidue O (φ A) (C₀ (φ b) * (principalLetters (P.schur*cof) * _)) at hh
  rw [map_mul principalLetters] at hh
  convert hh using 1
  simp only [map_mul]
  have hhC := congrArg C₀ hcancel
  simp only [map_mul,map_pow] at hhC
  linear_combination C₀ ((φ H^(2*span V+ℓ))⁻¹) * C₀ (φ b) * C₀ (φ (u i)) *
    principalLetters P.schur * principalLetters cof * S.tag n (wt i) (g i) * hhC

end PrincipalChart
end SkewRibbonRecognition
