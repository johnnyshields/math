-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Principal/LocalJet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Principal/LocalJet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Principal/LocalJet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Principal.ChartTop
import SkewRibbonRecognition.Completion.SourceReductionNativeNativeZero
import SkewRibbonRecognition.Completion.Principal.TailPorts

/-!
# Local Jet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`.
The local scalar factors commute with extracting the tagged leading component.

Sorry-free.
-/

namespace SkewRibbonRecognition
open SkewGluing Comparison MvPolynomial Matrix Finset
namespace PrincipalChart
variable {μ : MarkedInner} {s t : ℤ}
local notation "F" => FractionRing Lambda
local notation "φ" => algebraMap Lambda F
local notation "pw" => pivW μ.period μ.width
set_option quotPrecheck false

/-- The two marked numerators involve only small marked moments. The same entry jet
bound covers the complete adjugate of the local marked matrix, including size one. -/
theorem one_port_jets (hl : μ.IsLegal) (hc : μ.case = .a) (hp : μ.IsPhases s t) (hw : μ.W.Nonempty)
    (n : ℕ+) (hn : (μ.width : ℤ) < n) (δ : ℤ) (i : Fin (cutBp μ).card) :
    Jet pw (dh n) 0 δ (onePortLNum (ordinaryNativeData hl hc hp hw).hcp s i) ∧
    Jet pw (dh n) 0 δ (onePortUNum (ordinaryNativeData hl hc hp hw).hcp t i) := by
  have hd := ordinaryNativeData hl hc hp hw
  obtain ⟨hr,hv0,hv⟩ := ord_bounds hl hc hp hw
  obtain ⟨hs0,hsv,hsB,ht0,htv,htC⟩ := eHyps hl hc hp hw
  have hentry {x y : ℤ} (hx : 0 ≤ x ∧ x ≤ μ.width) (hy : 0 ≤ y ∧ y ≤ μ.width) :
      Jet pw (dh n) 0 δ (hh (x-y)) := by
    apply Jet.of_dh_zero
    · have z := entry_zdeg hr hv0 hv x y
      rw [pot_small hr hv hx.1 hx.2,pot_small hr hv hy.1 hy.2,sub_self] at z; exact z
    · rw [dh_hh,ite_eq_right (by omega)]
  have hrow (a : Fin (cutBp μ).card) := hd.hp _ (orderEmbOfFin_mem _ rfl a)
  have hcol (a : Fin (cutBp μ).card) := hd.hp' _ (orderEmbOfFin_mem _ hd.hcp.symm a)
  let N := jtMatL (cutBp μ) (cutCp μ t) hd.hcp
  have hmat (a b : Fin (cutBp μ).card) : Jet pw (dh n) ((fun _ => (0:ℤ)) a-(fun _ => (0:ℤ)) b) δ (N a b) := by
    simpa only [sub_self,N,jtMatL,SkewRibbonRecognition.jtMat,Matrix.of_apply] using hentry (hrow a) (hcol b)
  have hadj (a b) : Jet pw (dh n) 0 δ (N.adjugate a b) := by
    simpa using Jet.adjugate N (fun _ => 0) (fun _ => 0) hmat a b
  constructor
  · unfold onePortLNum
    apply Jet.neg; apply Jet.sum; intro j _
    simpa only [zero_add] using (hentry ⟨hs0,hsv⟩ (hcol j)).mul (hadj j i)
  · unfold onePortUNum
    apply Jet.neg; apply Jet.sum; intro j _
    simpa only [zero_add] using (hadj i j).mul (hentry (hrow j) ⟨ht0,htv⟩)

theorem tag_add {M : ℕ} (S : PrincipalChart μ s t M) (n : ℕ+) (k : ℤ) (a b : Lambda) :
    S.tag n k (a+b)=S.tag n k a+S.tag n k b := by
  simp only [tag,substΨ,map_add,dD_add,ztop_add]

/-- Unlike a general pivot, a zero-cost jet with positive loss is a genuine
spectator for this derivative. This equality holds at *every* weight. -/
theorem tag_mul_local (hl : μ.IsLegal) (hc : μ.case = .a) (hp : μ.IsPhases s t) (hw : μ.W.Nonempty)
    {M : ℕ} (S : PrincipalChart μ s t M) (n : ℕ+) (k : ℤ) {δ : ℤ} (hδ : 0 < δ)
    {b : Lambda} (hb : Jet pw (dh n) 0 δ b) (X : Lambda) :
    S.tag n k (b*X)= MvPolynomial.C (φ b) * S.tag n k X := by
  obtain ⟨hr,hv0,hv⟩ := ord_bounds hl hc hp hw
  have hb0 : dh n b = 0 := zdeg_neg_eq_zero (by omega : 0-δ < 0) hb.2
  let π := fun i : Fin M => pivIdx μ.period μ.width i
  have hpi : Function.Injective π := pivIdx_injective hr hv0 M
  have hconst := coord_eq_cst π hpi (p := b) (by
    intro m hm i
    by_contra h
    have := letters_of_zdeg_zero hb.1 hm (Finsupp.mem_support_iff.mpr h)
    rw [pivW_pivIdx hr hv0 hv] at this; unfold wPiv at this; omega)
  have hb' : substΨ π S.q b = MvPolynomial.C (φ b) := by
    unfold substΨ; rw [hconst,cst_apply,MvPolynomial.aeval_C]; rfl
  have hfix : dD n (substΨ π S.q b)=0 := by rw [hb',dD_C,dK_alg,hb0,map_zero,map_zero]
  have hx : substΨ π S.q (b*X) = substΨ π S.q b * substΨ π S.q X := by simp [substΨ]
  change MvPolynomial.rename _ (ztop _ k (dD n (substΨ π S.q (b*X)))) = _
  rw [hx,dD_mul,hfix,mul_zero,add_zero,hb',ztop_mul_zero (ZDeg.of_wdeg (WDeg.const (φ b))),map_mul]
  simp [tag,π]

end PrincipalChart
end SkewRibbonRecognition

namespace SkewRibbonRecognition
open MvPolynomial Comparison SkewGluing
namespace PrincipalChart
variable {μ : MarkedInner} {s t : ℤ} {M : ℕ}
local notation "F" => FractionRing Lambda
local notation "φ" => algebraMap Lambda F
local notation "A" => jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))
local notation "H" => jtDet hh (cutBm μ) (cutCm μ)
local notation "pw" => pivW μ.period μ.width
local notation "C₀" => (MvPolynomial.C : F →+* MvPolynomial ℕ F)

noncomputable def normalized (S : PrincipalChart μ s t M) (m ℓ : ℕ) (n : ℕ+) (k : ℤ) (b : Lambda) :=
  C₀ ((φ H ^ (2*M+ℓ))⁻¹) * (C₀ ((φ A ^ (2*(m-1)))⁻¹) * S.tag n k b)

theorem normalized_add (S : PrincipalChart μ s t M) (m ℓ : ℕ) (n : ℕ+) (k : ℤ) (a b : Lambda) :
    S.normalized m ℓ n k (a+b)=S.normalized m ℓ n k a+S.normalized m ℓ n k b := by
  simp only [normalized,tag_add,mul_add]

variable (hl : μ.IsLegal) (hc : μ.case = .a) (hp : μ.IsPhases s t) (hw : μ.W.Nonempty)
local notation "O" => localAtPrime A (pivot_A_prime hl hc hp hw)

include hl hc hp hw in
theorem normalized_mul_local (S : PrincipalChart μ s t M) (m ℓ : ℕ) (n : ℕ+) (k : ℤ)
    {b : Lambda} (hb : Jet pw (dh n) 0 (2*(ℓ:ℤ)+2) b) (X : Lambda) :
    S.normalized m ℓ n k (b*X)=C₀ (φ b)*S.normalized m ℓ n k X := by
  unfold normalized; rw [tag_mul_local hl hc hp hw S n k (by positivity) hb X]; ring

theorem local_mul_jet {n : ℕ+} {δ : ℤ} {b c : Lambda} (hb : Jet pw (dh n) 0 δ b)
    (hc : Jet pw (dh n) 0 δ c) : Jet pw (dh n) 0 δ (b*c) := by simpa only [zero_add] using hb.mul hc

theorem obs_add {K : Type*} [Field K] {R : Subring K} {p : K} {X Y : MvPolynomial ℕ K}
    (hX : PrincipalResidue R p X) (hY : PrincipalResidue R p Y) : PrincipalResidue R p (X+Y) := by
  intro ν
  obtain ⟨x,hx,ex⟩ := hX ν; obtain ⟨y,hy,ey⟩ := hY ν
  exact ⟨x+y,R.add_mem hx hy,by change X.coeff ν + Y.coeff ν = _; rw [ex,ey,mul_add]⟩

theorem obs_scale {K : Type*} [Field K] {R : Subring K} {p z : K} {X : MvPolynomial ℕ K}
    (hz : z ∈ R) (hX : PrincipalResidue R p X) : PrincipalResidue R p (MvPolynomial.C z*X) := by
  intro ν; obtain ⟨x,hx,ex⟩ := hX ν
  exact ⟨z*x,R.mul_mem hz hx,by rw [coeff_C_mul,ex]; ring⟩

include hl hc hp hw in
theorem normalized_main_scale (S : PrincipalChart μ s t M) (m ℓ : ℕ) (n : ℕ+) (k : ℤ)
    {b : Lambda} (hb : Jet pw (dh n) 0 (2*(ℓ:ℤ)+2) b) {X : Lambda} {u : F}
    {P : MvPolynomial ℕ F} (h : PrincipalResidue O (φ A) (S.normalized m ℓ n k X - C₀ u*P)) :
    PrincipalResidue O (φ A) (S.normalized m ℓ n k (b*X) - C₀ (φ b*u)*P) := by
  rw [normalized_mul_local hl hc hp hw S m ℓ n k hb X,map_mul,mul_assoc,← mul_sub]
  exact obs_scale (alg_mem_localAtPrime _ _) h

theorem normalized_add_zero (S : PrincipalChart μ s t M) (m ℓ : ℕ) (n : ℕ+) (k : ℤ)
    {R : Subring F} {z : F} {X Y : Lambda} {P : MvPolynomial ℕ F}
    (hX : PrincipalResidue R z (S.normalized m ℓ n k X - P))
    (hY : PrincipalResidue R z (S.normalized m ℓ n k Y)) :
    PrincipalResidue R z (S.normalized m ℓ n k (X+Y) - P) := by
  rw [normalized_add,add_sub_right_comm]; exact obs_add hX hY

end PrincipalChart
end SkewRibbonRecognition
