-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Principal/SourceResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Principal/SourceResidue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Principal/SourceResidue.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Principal.NativeResidue
import SkewRibbonRecognition.Completion.Principal.MainResidue
import SkewRibbonRecognition.Completion.Principal.LocalJet
import SkewRibbonRecognition.Completion.Principal.SourceClear

/-!
# Source Residue

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`.
All four channel calculations in the common solved chart for one source.

Sorry-free.
-/

namespace SkewRibbonRecognition
open SkewGluing Comparison LineTail Finset Matrix MvPolynomial PrincipalChart
variable {μ : MarkedInner} {s t : ℤ} {V : Diagram}
variable (hl : μ.IsLegal) (hc : μ.case = .a) (hp : μ.IsPhases s t) (hw : μ.W.Nonempty) (hV : IsConnectedSkew V)
local notation "F" => FractionRing Lambda
local notation "φ" => algebraMap Lambda F
local notation "A" => jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))
local notation "O" => localAtPrime A (pivot_A_prime hl hc hp hw)
local notation "C₀" => (MvPolynomial.C : F →+* MvPolynomial ℕ F)
local notation "pw" => pivW μ.period μ.width
set_option quotPrecheck false
local notation "dat" => (ordinaryNativeData hl hc hp hw)
local notation "τ" => ((-1:Lambda)^(span V*((cutBp μ).card+(cutBm μ).card)))
local notation "ε" => ((-1:Lambda)^(((cutBp μ).filter (· < s)).card+((cutCp μ t).filter (· < t)).card))
local notation "G" => (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V) (portYs V)).det
local notation "m" => (betaX V).card
local notation "rX" => (fun x : Fin (betaX V).card => 2*(portXs V x : ℤ))
local notation "rY" => (fun y : Fin (betaX V).card => 2*(portYs V y : ℤ))

set_option maxHeartbeats 2400000 in
include hl hc hp hw hV in
/-- A single-source congruence in the solved chart of the pair; no equality of
decks or of the two global contractions is assumed here. -/
theorem principal_source_error [CharZero F] (S : PrincipalChart μ s t (span V)) {w : ℤ}
    (hw0 : 0 ≤ w) (hwv : w < μ.width) (ℓ d : ℕ) (hℓ : 0 < ℓ) (hM : span V = ℓ+d)
    (n : ℕ+) (hn : (n : ℤ)=μ.period * ℓ+2*μ.width-w)
    (p q : Fin (cutBp μ).card ⊕ Unit) (hr : markRowLab (Bp := cutBp μ) s p = μ.width)
    (ht : markColLab (dat).hcp t q=0) (l : PrincipalLeftFlag hl hc hp hw V q)
    (r : PrincipalRightFlag (μ := μ) (s := s) V p) (y x : Fin m)
    (hy : portYs V y=0) (hx : portXs V x=span V) (D : ℕ)
    (hD : (D : ℤ) = 2*(∑ x, rX x) - 2*(∑ y, rY y) -2*ℓ)
    {k : ℕ} (P : Profile (k+1)) (hP : cellProfile V=⟨k+1,P⟩) (hle : (ℓ:ℤ)-span V ≤ leastLabel P) :
    PrincipalResidue O (φ A) (S.normalized m ℓ n D
      (principalSourceX hl hc hp hw (μ.period*span V+μ.width-w) y x l r) -
        C₀ (φ (principalMainScale hl hc hp hw (span V) p q) * extremeWeight hl hc hp hw (span V) ℓ d p q) *
          principalLetters (principalTailAt P ((ℓ:ℤ)-span V))) := by
  classical
  let Q := μ.period*span V+μ.width-w
  let MM := eMainX hl hc hp hw V Q y x
  let LL := eNatLeftX hl hc hp hw (V := V) Q x
  let RR := eNatRightX hl hc hp hw (V := V) Q y
  let NN := eNatNatX hl hc hp hw (V := V) Q
  let tail := principalLetters (principalTailAt P ((ℓ:ℤ)-span V))
  let τD := S.normalized m ℓ n D
  let J (b : Lambda) := Jet pw (dh n) 0 (2*(ℓ:ℤ)+2) b
  let err (Z : Lambda) (e : F) := PrincipalResidue O (φ A) (τD Z-C₀ e*tail)
  let zeroRes (Z : Lambda) := PrincipalResidue O (φ A) (τD Z)
  have hdeg : (D:ℤ)=2*((∑ x,rX x)-∑ y,rY y)-2*ℓ := by linarith only [hD]
  have hℓz : 0 < (ℓ:ℤ) := by exact_mod_cast hℓ
  have hvn : (μ.width : ℤ) < n := by have hper := (ord_bounds hl hc hp hw).1; nlinarith only [hn,hwv,mul_pos hper hℓz]
  have hτ : J τ := Jet.negOnePow _ _
  have hε : J ε := Jet.negOnePow _ _
  have hu (i : Fin (cutBp μ).card) := one_port_jets hl hc hp hw n hvn (2*(ℓ:ℤ)+2) i
  have hadd {Z Z' : Lambda} {e : F} (h : err Z e) (h' : zeroRes Z') : err (Z+Z') e :=
    normalized_add_zero S m ℓ n D h h'
  have hmain (b : Lambda) (hb : J b) : err (b*MM) (φ b*extremeWeight hl hc hp hw (span V) ℓ d p q) :=
    normalized_main_scale hl hc hp hw S m ℓ n D hb
      (principal_main_error hl hc hp hw hV S hw0 hwv ℓ d hℓ hM n hn p q hr ht y x hy hx D hD P hP hle)
  have hleft (b : Lambda) (hb : J b) (i : Fin (cutBp μ).card) (z : Fin (eIM μ V).card) (hz : (z:ℕ)=i) :
      zeroRes (b*(G*LL z)) := by
    have h := native_sum hl hc hp hw hV S hw0 hwv ℓ d hℓ hM n hn true z x y hx hy
      (e_pot_first_block hl hc hp hw i z hz) b hb
    change PrincipalResidue O (φ A) (S.normalized m ℓ n D _) ; rw [hdeg]; exact h
  have hright (b : Lambda) (hb : J b) (z : Fin (eIM μ V).card)
      (hz : (eIM μ V).orderEmbOfFin rfl z=μ.period*(span V:ℤ)+μ.width) : zeroRes (b*(G*RR z)) := by
    have h := native_sum hl hc hp hw hV S hw0 hwv ℓ d hℓ hM n hn false z x y hx hy
      (e_pot_right_flag hl hc hp hw z hz) b hb
    change PrincipalResidue O (φ A) (S.normalized m ℓ n D _) ; rw [hdeg]; exact h
  have hnn (i : Fin (cutBp μ).card) (z z' : Fin (eIM μ V).card) (hz : (z:ℕ)=i)
      (hz' : (eIM μ V).orderEmbOfFin rfl z'=μ.period*(span V:ℤ)+μ.width) : zeroRes (G^2*NN z z') := by
    have hv := (ord_bounds hl hc hp hw).2.2
    have hqt := ord_tag_bound hl hc hp hw hℓz (e:=2*(μ.width:ℤ)-w) (by omega) (by omega) n
      (by rw [hn]; ring) S.q S.bounded S.probe
    have h := e_natnat_term_ztop_zero hl hc hp hw hV hw0 hwv hℓz n hn S.q S.bounded hqt
      (tag_nonpivot hl hc hp hw hw0 hwv ℓ n hn) (e_pot_first_block hl hc hp hw i z hz)
      (e_pot_right_flag hl hc hp hw z' hz') D hdeg
    change PrincipalResidue O (φ A) (C₀ _ * (C₀ _ * MvPolynomial.rename _ (ztop _ _ _)))
    rw [h,map_zero,mul_zero,mul_zero]; exact fun ν => ⟨0,(O).zero_mem,by simp⟩
  change err (principalSourceX hl hc hp hw Q y x l r) _
  cases l with
  | selected h0 =>
    cases r with
    | selected hs => simpa only [principalSourceX,principalMainScale,mul_one] using hmain τ hτ
    | native i z hz hf =>
      have hh := hadd (hmain (τ*onePortLNum (dat).hcp s i) (local_mul_jet hτ (hu i).1)) (hright ε hε z hf)
      simpa only [principalSourceX,principalMainScale,mul_one,mul_assoc] using hh
  | native i z hz hf =>
    cases r with
    | selected hs =>
      have hh := hadd (hmain (τ*onePortUNum (dat).hcp t i) (local_mul_jet hτ (hu i).2))
        (hleft (τ*ε) (local_mul_jet hτ hε) i z hz)
      simpa only [principalSourceX,principalMainScale,mul_one,mul_add,mul_assoc] using hh
    | native j z' hz' hf' =>
      have hh := hadd (hadd (hadd (hmain (τ*onePortUNum (dat).hcp t i*onePortLNum (dat).hcp s j)
        (local_mul_jet (local_mul_jet hτ (hu i).2) (hu j).1))
        (hright (ε*onePortUNum (dat).hcp t i) (local_mul_jet hε (hu i).2) z' hf'))
        (hleft (τ*ε*onePortLNum (dat).hcp s j) (local_mul_jet (local_mul_jet hτ hε) (hu j).1) i z hz))
        (hnn i z z' hz hf')
      simpa only [principalSourceX,principalMainScale,eTotalX,mul_assoc] using hh

end SkewRibbonRecognition
