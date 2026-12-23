/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.BoundaryResponse
import SkewRibbonThickening.CutSupport
import SkewRibbonThickening.Specialization

/-!
# Actual recovery at unequal ends

Formalizes the unequal-end part of `thm:aligned-inverse` in
`shields-2026-skew-ribbon-thickening.tex`. The whole equality is transported
to the finite alphabet of the actual selected increasing indices.
-/

namespace SkewRibbonThickening

open SkewGluing BoundaryBoard BoundaryResponse CutSupport
open scoped Matrix

private abbrev K := SkewCoframeRigidity.RowCap.K

private def leftStream {m : ℕ} (x : BoundedTwoVariable m) : Bool := !x.val.isLeft

private def degree {m : ℕ} (x : BoundedTwoVariable m) : ℤ := twoVariableDegree x.val

private theorem degree_pos {m : ℕ} (x : BoundedTwoVariable m) : 0 < degree x := by
  rcases x with ⟨x, hx⟩
  cases x <;> simp only [degree, twoVariableDegree, Sum.elim_inl, Sum.elim_inr] <;> positivity

private def raw {r m : ℕ} (B : Period (r + 1)) (head : Fin (r + 1))
    (x : BoundedTwoVariable m) : ℤ :=
  degree x * B.d + B.a + if leftStream x then (B.cut head : ℤ) else 0

private theorem raw_injective {r m : ℕ} (B : Period (r + 1)) (hb : B.Valid)
    (hends : B.cut (Fin.last r) + B.a < B.d) (head : Fin (r + 1)) :
    Function.Injective (raw (m := m) B head) := by
  have hhead := hb.mono.monotone (Fin.le_last head)
  have hpos := hb.pos
  have hlo := hb.mono.monotone (Fin.zero_le head)
  rw [hb.first] at hlo
  have hcut : 0 < B.cut head := hpos.trans_le hlo
  have hd : 0 ≤ (B.d : ℤ) := by positivity
  have hbounds (x : BoundedTwoVariable m) :
      degree x * B.d < raw B head x ∧ raw B head x < (degree x + 1) * B.d := by
    unfold raw
    rw [add_mul, one_mul]
    split <;> omega
  intro x y he
  have hxy : degree x = degree y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmul := mul_le_mul_of_nonneg_right (show degree x + 1 ≤ degree y by omega) hd
      have h₁ := (hbounds x).2
      have h₂ := (hbounds y).1
      omega
    · have hmul := mul_le_mul_of_nonneg_right (show degree y + 1 ≤ degree x by omega) hd
      have h₁ := (hbounds y).2
      have h₂ := (hbounds x).1
      omega
  apply Subtype.ext
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  cases x <;> cases y <;>
    simp only [raw, degree, leftStream, twoVariableDegree, Sum.elim_inl, Sum.elim_inr,
      Sum.isLeft_inl, Sum.isLeft_inr, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false] at *
  · congr 1
    exact PNat.coe_inj.mp (by exact_mod_cast hxy)
  · rw [hxy] at he
    omega
  · rw [hxy] at he
    omega
  · congr 1
    exact PNat.coe_inj.mp (by exact_mod_cast hxy)

/-- At unequal ends equality of the actual thickened parent functions recovers the
complete outer grid. No independent-coordinate hypothesis is supplied by the caller. -/
theorem unequal_parent_cut_inverse {r m l : ℕ} (B : Period (r + 1)) (hb : B.Valid)
    (hends : B.cut (Fin.last r) + B.a < B.d) (t v : Grid m l)
    (he : cellSchur (thickening B.a (parentProfile B hb t)).cells =
      cellSchur (thickening B.a (parentProfile B hb v)).cells) : t.cut = v.cut := by
  classical
  let I := BoundedTwoVariable m
  let : Fintype I := Fintype.ofFinite I
  let R := MvPolynomial I K
  let F := FractionRing R
  let f : R →+* F := algebraMap R F
  let g : K →+* F := algebraMap K F
  obtain ⟨head, hs, hs'⟩ := exists_initial_slope hb
  let lab : I → ℤ := raw B head
  let poly : ℤ → R := selectedAlphabet lab completeFrac
  let h : ℤ → F := f ∘ poly
  have ha := hb.pos
  have hcut := hb.last
  have hraw (x : I) : (B.d : ℤ) < lab x := by
    have hm := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ degree x by have := degree_pos x; omega)
      (show (0 : ℤ) ≤ B.d by positivity)
    rw [one_mul] at hm
    unfold lab raw
    split <;> omega
  have hlow (j : ℤ) (hj : j ≤ B.d) : h j = g (completeFrac j) := by
    have hm : ¬ ∃ x : I, lab x = j := by
      rintro ⟨x, hx⟩
      exact (not_lt_of_ge (hx.symm ▸ hj)) (hraw x)
    change f (selectedAlphabet lab completeFrac j) = _
    rw [selectedAlphabet_of_notMem _ hm]
    exact IsScalarTower.algebraMap_apply K R F _ |>.symm
  have hBpos : 0 < B.d := by omega
  have hn (j : ℤ) (hj : j < 0) : h j = 0 := by
    rw [hlow j (by omega), completeFrac_of_neg hj, map_zero]
  have hz : h 0 = 1 := by rw [hlow 0 (by omega), completeFrac_zero, map_one]
  have hG : G B h 0 = (G B completeFrac 0).map g := by
    apply Matrix.ext
    intro i j
    apply hlow
    have hu := G_period_bound hb 0 i j
    simp only [zero_mul, zero_add, one_mul] at hu
    omega
  have hA : A B h 0 = g ∘ A B completeFrac 0 := by
    funext i
    apply hlow
    have hu := A_period_bound hb 0 i
    simp only [zero_mul, zero_add, one_mul] at hu
    simpa only [zero_mul, zero_add] using hu
  have hC : C B h 0 = g ∘ C B completeFrac 0 := by
    funext i
    apply hlow
    have hu := C_index_le hb 0 i
    simp only [zero_mul, zero_add] at hu
    omega
  have hg₀ : (G B completeFrac 0).det ≠ 0 := G_zero_det_ne_zero hb
  have hu := isUnit_iff_ne_zero.mpr hg₀
  have hg : (G B h 0).det ≠ 0 := by
    rw [hG, ← RingHom.mapMatrix_apply, ← g.map_det]
    exact fun hn => hg₀ (g.injective (hn.trans g.map_zero.symm))
  have hginv : (G B h 0)⁻¹ = ((G B completeFrac 0)⁻¹).map g := by
    apply Matrix.inv_eq_right_inv
    rw [hG]
    have hmul := congrArg g.mapMatrix (Matrix.mul_nonsing_inv _ hu)
    simpa only [map_mul, map_one, RingHom.mapMatrix_apply] using hmul
  let c := stream B completeFrac true true 0
  have hNegA : A B h (-1) = 0 := by
    rw [A_neg_one hb hn hz, ite_eq_right hends.ne]
  have hNegA' : A B completeFrac (-1) = 0 := by
    rw [A_neg_one hb (fun _ h => completeFrac_of_neg h) completeFrac_zero, ite_eq_right hends.ne]
  have h0 : stream B h true true 0 = g c := by
    unfold c
    rw [Z_zero, Z_zero, hNegA, hNegA', hA, hC, hginv, hlow (B.a : ℤ) (by omega)]
    simp only [Matrix.mulVec_zero, dotProduct_zero, sub_zero, add_zero, map_sub]
    rw [RingHom.map_dotProduct]
    congr 2
    exact (funext fun i => RingHom.map_mulVec g _ _ i).symm
  have hpoly := two_stream_polynomial_independence hb completeFrac head hs hs'
    (degree (m := m)) degree_pos leftStream (raw_injective B hb hends head)
  let p : I → R := fun i => streamFrom B poly ((G B completeFrac 0)⁻¹.map MvPolynomial.C)
    (leftStream i) false (degree i)
  have hp : AlgebraicIndependent K p := hpoly
  have hD : (((G B completeFrac 0)⁻¹).map MvPolynomial.C).map f = (G B h 0)⁻¹ := by
    rw [hginv]
    apply Matrix.ext
    intro i j
    exact IsScalarTower.algebraMap_apply K R F _ |>.symm
  have hfamily : (fun x : I => twoAlphabet
      (fun n => stream B h false false n) (stream B h true true) x.val) = f ∘ p := by
    funext i
    rw [Function.comp_apply, map_streamFrom B f poly _ hD]
    rcases i with ⟨i, hi⟩
    cases i
    · rfl
    · change stream B h true true _ = stream B h true false _
      exact stream_eq_of_forcing_zero hNegA true _
  have hind : AlgebraicIndependent K (fun x : I => twoAlphabet
      (fun n => stream B h false false n) (stream B h true true) x.val) := by
    rw [hfamily]
    exact hp.map' (f := IsScalarTower.toAlgHom K R F) (IsFractionRing.injective R F)
  exact cut_eq_of_unequal_boundary_outer_eq_bounded B hb h hn hz t v c
    (unequal_Z_zero_ne hb hends) hends hind h0
    (outer_eq_of_whole_under_specialization B hb t v h hn hz hg he)

end SkewRibbonThickening
