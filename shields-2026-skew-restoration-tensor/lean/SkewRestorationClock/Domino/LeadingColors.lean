/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadingColors.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SkewLawDomino
import SkewRestorationClock.Domino.ColorFacts
import SkewRestorationClock.Domino.Colored

/-!
# The two leading levels

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals», `eq:transform`) and «The two leading levels».

`tCoeff_neg_formula`: the coefficient of `s^{-a}` in the entry `d_{ij}` is
`ζ^{c a} (1/p) P_a(ζ^{i-j})`, `c = p - j mod p`, where `P_a` is the level polynomial of `D(0)`; in
particular it vanishes exactly when `i - j` is outside the support of the level `a`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} {ζ : L}

theorem tCoeff_mod (hζ : ζ ^ p = 1) (D : Fin p → Fin p → K⟦X⟧) (i j a : ℕ) :
    tCoeff p ζ D i j (-(a : ℤ)) = tCoeff p ζ D (i % p) (j % p) (-(a : ℤ)) := by
  have hz : ∀ m n : ℕ, m % p = n % p → ζ ^ m = ζ ^ n := fun m n h => by
    rw [pow_eq_pow_mod m hζ, pow_eq_pow_mod n hζ, h]
  rw [tCoeff_neg, tCoeff_neg]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : ζ ^ (i * (r : ℕ)) = ζ ^ ((i % p) * (r : ℕ)) :=
    hz _ _ (Nat.mod_mul_mod i r p).symm
  have h2 : ∀ b : ℕ, ζ ^ (j * b) = ζ ^ ((j % p) * b) := fun b =>
    hz _ _ (Nat.mod_mul_mod j b p).symm
  simp only [h1, h2]

theorem tCoeff_neg_formula [NeZero p] (hζ : IsPrimitiveRoot ζ p) (D : Fin p → Fin p → K⟦X⟧)
    (i j a : ℕ) :
    tCoeff p ζ D i j (-(a : ℤ)) =
      ζ ^ ((p - j % p) * a) * ((p : L)⁻¹ *
        Polynomial.aeval (ζ ^ (((i : ZMod p) - j).val)) (levelPoly (constMat D) p a)) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  set c := p - j % p with hc
  have hjp : j % p < p := Nat.mod_lt _ hp
  have h1 : (j + c) % p = 0 := by
    have : j + c = p * (j / p + 1) := by
      have := Nat.mod_add_div j p
      rw [hc]; rw [mul_add, mul_one]; omega
    rw [this]; exact Nat.mul_mod_right _ _
  have h2 : (((i : ZMod p) - j).val) = (i + c) % p := by
    have : ((i : ZMod p) - j) = ((i + c : ℕ) : ZMod p) := by
      rw [hc, Nat.cast_add, Nat.cast_sub hjp.le, ZMod.natCast_self, ZMod.natCast_mod]
      ring
    rw [this, ZMod.val_natCast]
  have hsh := tCoeff_neg_shift hζ0 D i j c a
  rw [tCoeff_mod hζ.pow_eq_one D (i + c) (j + c) a, h1, ← h2] at hsh
  have hsh' : tCoeff p ζ D (((i : ZMod p) - j).val) 0 (-(a : ℤ)) = (ζ ^ (c * a))⁻¹ *
      tCoeff p ζ D i j (-(a : ℤ)) := hsh
  rw [tCoeff_zero_neg] at hsh'
  have hne : ζ ^ (c * a) ≠ 0 := pow_ne_zero _ hζ0
  rw [hsh']
  field_simp

/-- **The coefficient at degree `-a` vanishes exactly off the support of the level `a`.** -/
theorem tCoeff_ne_zero_iff [NeZero p] (hζ : IsPrimitiveRoot ζ p) (hpL : (p : L) ≠ 0)
    (D : Fin p → Fin p → K⟦X⟧) (i j a : ℕ) :
    tCoeff p ζ D i j (-(a : ℤ)) ≠ 0 ↔
      ((i : ZMod p) - j) ∈ levelSupport ζ (constMat D) p a := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  rw [tCoeff_neg_formula hζ, mul_ne_zero_iff, mul_ne_zero_iff]
  simp [levelSupport, pow_ne_zero _ hζ0, hpL]

/-- If all levels above `h` vanish, every entry is `O(s^{-h})`. -/
theorem ordGe_of_reach [NeZero p] (hζ : IsPrimitiveRoot ζ p) (D : Fin p → Fin p → K⟦X⟧) {h : ℕ}
    (hD : ∀ a, h < a → a < p → levelPoly (constMat D) p a = 0) (i j : ℕ) :
    OrdGe (-(h : ℤ)) (tSeries p ζ D i j) := by
  intro e he
  rw [coeff_tSeries]
  by_cases h1 : e < 1 - (p : ℤ)
  · exact tCoeff_eq_zero_of_lt D i j h1
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, e = -(a : ℤ) := ⟨(-e).toNat, by omega⟩
    rw [tCoeff_neg_formula hζ, hD a (by omega) (by omega)]
    simp

/-- The coefficient of the lowest total degree of a product. -/
theorem coeff_mul_lead {F : Type*} [Field F] {x y : LaurentSeries F} {m n : ℤ} (hx : OrdGe m x)
    (hy : OrdGe n y) : (x * y).coeff (m + n) = x.coeff m * y.coeff n := by
  rw [HahnSeries.coeff_mul]
  rw [Finset.sum_eq_single (m, n)]
  · intro ij hij hne
    obtain ⟨a, b⟩ := ij
    rw [Finset.mem_antidiagonal] at hij
    obtain ⟨-, -, hab⟩ := hij
    by_cases ha : a < m
    · simp [hx a ha]
    by_cases hb : b < n
    · simp [hy b hb]
    exfalso
    apply hne
    simp only at hab
    simp only [Prod.mk.injEq]
    omega
  · intro hn
    by_cases hx0 : x.coeff m = 0
    · simp [hx0]
    by_cases hy0 : y.coeff n = 0
    · simp [hy0]
    exfalso
    apply hn
    rw [Finset.mem_antidiagonal]
    exact ⟨hx0, hy0, rfl⟩

/-- The coefficient of `s^{-a}` in the entry `(x, y)` of the transformed matrix, for residues. -/
noncomputable def leadCoeff (ζ : L) (D : Fin p → Fin p → K⟦X⟧) (a : ℕ) (x y : ZMod p) : L :=
  (tSeries p ζ D x.val y.val).coeff (-(a : ℤ))

theorem leadCoeff_ne_iff [NeZero p] (hζ : IsPrimitiveRoot ζ p) (hpL : (p : L) ≠ 0)
    (D : Fin p → Fin p → K⟦X⟧) (a : ℕ) (x y : ZMod p) :
    leadCoeff ζ D a x y ≠ 0 ↔ x - y ∈ levelSupport ζ (constMat D) p a := by
  unfold leadCoeff
  rw [coeff_tSeries, tCoeff_ne_zero_iff hζ hpL, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- The hypotheses on the transformed differences `D`, `B` independent of the reaches: `lam` are
the weights of `eq:skew`, and `eq:skew`, the diagonal order, `eq:disjoint` and `eq:columns` hold. -/
structure LeadBase (ζ : L) (D B : Fin p → Fin p → K⟦X⟧) (lam : Fin p → LaurentSeries L) : Prop where
  lam_ord : ∀ i, OrdGe 0 (lam i)
  lam_ne : ∀ i, (lam i).coeff 0 ≠ 0
  skewD : ∀ i j : Fin p, OrdGe ((p : ℤ) + 1) (lam i * tSeries p ζ D i j + lam j * tSeries p ζ D j i)
  skewB : ∀ i j : Fin p, OrdGe ((p : ℤ) + 1) (lam i * tSeries p ζ B i j + lam j * tSeries p ζ B j i)
  diagD : ∀ j : Fin p, OrdGe ((p : ℤ) + 1) (tSeries p ζ D j j)
  diagB : ∀ j : Fin p, OrdGe ((p : ℤ) + 1) (tSeries p ζ B j j)
  disj : ∀ i j : Fin p, OrdGe 2 (tSeries p ζ D i j * tSeries p ζ B i j)
  col : ∀ i j k : Fin p,
    OrdGe 2 (tSeries p ζ D i j * tSeries p ζ B i k + tSeries p ζ D i k * tSeries p ζ B i j -
      (tSeries p ζ D i j * tSeries p ζ B j k + tSeries p ζ D i k * tSeries p ζ B k j +
        tSeries p ζ B i j * tSeries p ζ D j k + tSeries p ζ B i k * tSeries p ζ D k j))

/-- `LeadBase` together with upper bounds `h`, `b` of the reaches of `D`, `B`. -/
structure LeadHyp (ζ : L) (D B : Fin p → Fin p → K⟦X⟧) (h b : ℕ)
    (lam : Fin p → LaurentSeries L) : Prop extends LeadBase ζ D B lam where
  reachD : ∀ a, h < a → a < p → levelPoly (constMat D) p a = 0
  reachB : ∀ a, b < a → a < p → levelPoly (constMat B) p a = 0

/-- A residue as an element of `Fin p`. -/
def toFin [NeZero p] (x : ZMod p) : Fin p := ⟨x.val, ZMod.val_lt x⟩

section Lead

variable [NeZero p]

/-- **Symmetry of a leading level** (from `eq:skew`): if the coefficient at degree `-a` of
`d_{xy}` is nonzero, so is that of `d_{yx}`. -/
theorem leadCoeff_symm (hζ : IsPrimitiveRoot ζ p) (M : Fin p → Fin p → K⟦X⟧) {a : ℕ}
    (hreach : ∀ a', a < a' → a' < p → levelPoly (constMat M) p a' = 0)
    {lam : Fin p → LaurentSeries L} (hlo : ∀ i, OrdGe 0 (lam i)) (hln : ∀ i, (lam i).coeff 0 ≠ 0)
    (hsk : ∀ i j : Fin p, OrdGe ((p : ℤ) + 1)
      (lam i * tSeries p ζ M i j + lam j * tSeries p ζ M j i))
    (x y : ZMod p) (hxy : leadCoeff ζ M a x y ≠ 0) : leadCoeff ζ M a y x ≠ 0 := by
  intro hyx
  have h1 := hsk (toFin x) (toFin y) (-(a : ℤ)) (by omega)
  rw [HahnSeries.coeff_add'] at h1
  simp only [Pi.add_apply] at h1
  have e1 := coeff_mul_lead (hlo (toFin x)) (ordGe_of_reach hζ M hreach (toFin x).val (toFin y).val)
  have e2 := coeff_mul_lead (hlo (toFin y)) (ordGe_of_reach hζ M hreach (toFin y).val (toFin x).val)
  rw [zero_add] at e1 e2
  rw [e1, e2] at h1
  unfold leadCoeff at hxy hyx
  have hyx' : (tSeries p ζ M (toFin y).val (toFin x).val).coeff (-(a : ℤ)) = 0 := hyx
  rw [hyx', mul_zero, add_zero] at h1
  exact hxy ((mul_eq_zero.mp h1).resolve_left (hln _))

/-- **The leading support avoids zero** (the diagonal has order `p + 1`). -/
theorem zero_notMem_levelSupport (hζ : IsPrimitiveRoot ζ p) (hpL : (p : L) ≠ 0)
    (M : Fin p → Fin p → K⟦X⟧) (a : ℕ) (hd : ∀ j : Fin p, OrdGe ((p : ℤ) + 1) (tSeries p ζ M j j)) :
    (0 : ZMod p) ∉ levelSupport ζ (constMat M) p a := by
  intro h0
  have := (leadCoeff_ne_iff hζ hpL M a 0 0).mpr (by simpa using h0)
  apply this
  unfold leadCoeff
  exact hd (toFin 0) _ (by omega)

variable {D B : Fin p → Fin p → K⟦X⟧} {h b : ℕ} {lam : Fin p → LaurentSeries L}
  (hζ : IsPrimitiveRoot ζ p) (H : LeadHyp ζ D B h b lam)

include hζ H

/-- **`eq:columns` at total degree `-h - b`**, exactly, for the leading coefficients. -/
theorem leadCoeff_columns (x y z : ZMod p) :
    leadCoeff ζ D h x y * leadCoeff ζ B b x z + leadCoeff ζ D h x z * leadCoeff ζ B b x y =
      leadCoeff ζ D h x y * leadCoeff ζ B b y z + leadCoeff ζ D h x z * leadCoeff ζ B b z y +
        leadCoeff ζ B b x y * leadCoeff ζ D h y z + leadCoeff ζ B b x z * leadCoeff ζ D h z y := by
  have hc := H.col (toFin x) (toFin y) (toFin z) (-(h : ℤ) + -(b : ℤ)) (by omega)
  have od : ∀ u v : ℕ, OrdGe (-(h : ℤ)) (tSeries p ζ D u v) := ordGe_of_reach hζ D H.reachD
  have ob : ∀ u v : ℕ, OrdGe (-(b : ℤ)) (tSeries p ζ B u v) := ordGe_of_reach hζ B H.reachB
  have m1 : ∀ u v u' v' : ℕ, (tSeries p ζ D u v * tSeries p ζ B u' v').coeff (-(h : ℤ) + -(b : ℤ)) =
      (tSeries p ζ D u v).coeff (-(h : ℤ)) * (tSeries p ζ B u' v').coeff (-(b : ℤ)) :=
    fun u v u' v' => coeff_mul_lead (od u v) (ob u' v')
  have m2 : ∀ u v u' v' : ℕ, (tSeries p ζ B u v * tSeries p ζ D u' v').coeff (-(h : ℤ) + -(b : ℤ)) =
      (tSeries p ζ B u v).coeff (-(b : ℤ)) * (tSeries p ζ D u' v').coeff (-(h : ℤ)) := by
    intro u v u' v'
    rw [mul_comm, m1, mul_comm]
  simp only [HahnSeries.coeff_sub', HahnSeries.coeff_add', Pi.sub_apply, Pi.add_apply, m1, m2] at hc
  simp only [toFin] at hc
  unfold leadCoeff
  linear_combination hc

variable (hpL : (p : L) ≠ 0) (hh : h < p) (hb : b < p)

include hpL hh hb

/-- **The leading supports are disjoint**, by `eq:disjoint`. -/
theorem disjoint_levelSupport :
    Disjoint (levelSupport ζ (constMat D) p h) (levelSupport ζ (constMat B) p b) := by
  rw [Set.disjoint_left]
  intro u hD hB
  have h1 := (leadCoeff_ne_iff hζ hpL D h u 0).mpr (by simpa using hD)
  have h2 := (leadCoeff_ne_iff hζ hpL B b u 0).mpr (by simpa using hB)
  unfold leadCoeff at h1 h2
  rw [coeff_tSeries] at h1 h2
  exact red_blue_disjoint D B u.val (0 : ZMod p).val (H.disj (toFin u) (toFin 0))
    ⟨⟨h, hh, h1⟩, ⟨b, hb, h2⟩⟩

/-- **Every sum of a red and a blue frequency is colored** (leading levels). -/
theorem sum_levelSupport {r s : ZMod p} (hr : r ∈ levelSupport ζ (constMat D) p h)
    (hs : s ∈ levelSupport ζ (constMat B) p b) :
    r + s ∈ levelSupport ζ (constMat D) p h ∪ levelSupport ζ (constMat B) p b := by
  have symD := leadCoeff_symm hζ D H.reachD H.lam_ord H.lam_ne H.skewD
  have disj := disjoint_levelSupport hζ H hpL hh hb
  have hr' : -r ∈ levelSupport ζ (constMat D) p h := by
    have := (leadCoeff_ne_iff hζ hpL D h r 0).mpr (by simpa using hr)
    have := (leadCoeff_ne_iff hζ hpL D h 0 r).mp (symD _ _ this)
    simpa using this
  have e1' : s - (s + r) = -r := by ring
  have c1 : leadCoeff ζ D h s (s + r) ≠ 0 :=
    (leadCoeff_ne_iff hζ hpL D h s (s + r)).mpr (by rw [e1']; exact hr')
  have c2 : leadCoeff ζ B b s 0 ≠ 0 :=
    (leadCoeff_ne_iff hζ hpL B b s 0).mpr (by simpa using hs)
  have c3 : leadCoeff ζ D h s 0 = 0 := by
    by_contra hne
    have := (leadCoeff_ne_iff hζ hpL D h s 0).mp hne
    exact Set.disjoint_left.mp disj (by simpa using this) hs
  have c4 : leadCoeff ζ B b s (s + r) = 0 := by
    by_contra hne
    have := (leadCoeff_ne_iff hζ hpL B b s (s + r)).mp hne
    rw [e1'] at this
    exact Set.disjoint_left.mp disj hr' this
  have key := leadCoeff_columns hζ H s (s + r) 0
  rw [c3, c4] at key
  have hne : leadCoeff ζ D h s (s + r) * leadCoeff ζ B b s 0 ≠ 0 := mul_ne_zero c1 c2
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  have e1 : leadCoeff ζ B b (s + r) 0 = 0 := by
    by_contra hne'
    have := (leadCoeff_ne_iff hζ hpL B b (s + r) 0).mp hne'
    rw [sub_zero, add_comm] at this
    exact hcon.2 this
  have e2 : leadCoeff ζ D h 0 (s + r) = 0 := by
    by_contra hne'
    have h3 := leadCoeff_symm hζ D H.reachD H.lam_ord H.lam_ne H.skewD _ _ hne'
    have := (leadCoeff_ne_iff hζ hpL D h (s + r) 0).mp h3
    rw [sub_zero, add_comm] at this
    exact hcon.1 this
  apply hne
  simp only [zero_mul, mul_zero, add_zero, e1, e2] at key
  linear_combination key

end Lead

/-- A nonzero level has a nonempty support. -/
theorem levelSupport_nonempty (hζ : IsPrimitiveRoot ζ p) (D : Fin p → Fin p → K⟦X⟧) {a : ℕ}
    (ha : a < p) (hne : levelPoly (constMat D) p a ≠ 0) :
    (levelSupport ζ (constMat D) p a).Nonempty := by
  classical
  have h := card_nonvanishing_ge hζ (levelPoly (constMat D) p a) hne
    (natDegree_levelPoly_le (constMat D) p a)
  have hpos : 0 < ((Finset.range p).filter fun u =>
      Polynomial.aeval (ζ ^ u) (levelPoly (constMat D) p a) ≠ 0).card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_range] at hu
  refine ⟨(u : ZMod p), ?_⟩
  have : ((u : ZMod p)).val = u := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu.1]
  simp only [levelSupport, Set.mem_ofPred_eq, this]
  exact hu.2


/-- **The color data of the two leading levels, derived.**  The red and blue frequencies are the
supports of the levels `h`, `b` (the greatest reaches) of the transformed differences `D`, `B`;
`B` has a nonzero level `b` (the blue color occurs). -/
noncomputable def colorDataOfLeadHyp {σ : Type*} {L : Type*} [Field L]
    [Algebra (FractionRing (MvPolynomial σ ℚ)) L] {ζ : L} [NeZero p] (hζ : IsPrimitiveRoot ζ p)
    (hpL : (p : L) ≠ 0) {D B : Fin p → Fin p → (FractionRing (MvPolynomial σ ℚ))⟦X⟧} {h b : ℕ}
    {lam : Fin p → LaurentSeries L} (H : LeadHyp ζ D B h b lam) (hh : h < p) (hb : b < p)
    (hBne : levelPoly (constMat B) p b ≠ 0) : ColorData p :=
  colorDataOfLevels hζ (constMat D) (constMat B) h b (disjoint_levelSupport hζ H hpL hh hb)
    (zero_notMem_levelSupport hζ hpL D h H.diagD) (zero_notMem_levelSupport hζ hpL B b H.diagB)
    (levelSupport_nonempty hζ B hb hBne) (fun _ hr _ hs => sum_levelSupport hζ H hpL hh hb hr hs)

end SkewRestorationClock.Domino
