/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Colored.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.Packets
import SkewRestorationClock.Domino.Frequencies
import SkewRestorationClock.Domino.Leading

/-!
# Red positions are the colored differences

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `eq:transform` and the paragraph after it).

A position `(i, j)` of the transformed matrix is red when the entry has nonpositive order
(`IsRed`).  `isRed_iff_isColored` identifies this, for `i = j + u`, with the property that some
level polynomial `Σ_r D(0)_{r,r+a} X^r` does not vanish at `ζ^u` (`IsColored`).  Over the field of
the letters the property depends only on `gcd(u, p)` (`isRed_iff_of_gcd`): the colors are unions of
full packets.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} {ζ : L}

/-- The matrix `D(0)` as a function on `ℕ × ℕ`, zero outside `[0,p)²`. -/
noncomputable def constMat (D : Fin p → Fin p → K⟦X⟧) (r b : ℕ) : K :=
  if h : r < p ∧ b < p then constantCoeff (D ⟨r, h.1⟩ ⟨b, h.2⟩) else 0

/-- The entry `d_{u,0}` at degree `-a` is `(1/p)` times the level polynomial at `ζ^u`. -/
theorem tCoeff_zero_neg (D : Fin p → Fin p → K⟦X⟧) (u a : ℕ) :
    tCoeff p ζ D u 0 (-(a : ℤ)) =
      (p : L)⁻¹ * Polynomial.aeval (ζ ^ u) (levelPoly (constMat D) p a) := by
  rw [tCoeff_neg]
  congr 1
  unfold levelPoly
  rw [map_sum]
  set g : ℕ → L := fun r => algebraMap K L (constMat D r (r + a)) * (ζ ^ u) ^ r with hg
  have e1 : ∀ r ∈ Finset.range (p - a),
      Polynomial.aeval (ζ ^ u) (Polynomial.C (constMat D r (r + a)) * Polynomial.X ^ r) = g r := by
    intro r _; simp [hg]
  rw [Finset.sum_congr rfl e1]
  have e2 : (∑ r : Fin p, if h : (r : ℕ) + a < p then
        ζ ^ (u * (r : ℕ)) * (ζ ^ (0 * ((r : ℕ) + a)))⁻¹ *
          algebraMap K L (PowerSeries.constantCoeff (D r ⟨(r : ℕ) + a, h⟩)) else 0) =
      ∑ r ∈ Finset.range p, g r := by
    rw [← Fin.sum_univ_eq_sum_range g p]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : (r : ℕ) + a < p
    · simp only [h, ↓reduceDIte, hg, constMat, r.2, and_self, zero_mul, pow_zero, inv_one, mul_one]
      rw [pow_mul]
      exact mul_comm _ _
    · simp [h, hg, constMat]
  rw [e2]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun r hr hr' => ?_
  have : ¬ r + a < p := by simp only [Finset.mem_range] at hr hr'; omega
  simp [constMat, this]

/-- **Red positions are the colored differences.** -/
theorem isRed_iff_isColored (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) (D : Fin p → Fin p → K⟦X⟧)
    (j u : ℕ) : IsRed p ζ D (j + u) j ↔ IsColored ζ (constMat D) p u := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  have hp0 : (p : L)⁻¹ ≠ 0 := by
    have : NeZero p := ⟨hp.ne'⟩
    exact inv_ne_zero hζ.neZero'.out
  unfold IsRed IsColored
  refine exists_congr fun a => and_congr_right fun _ => ?_
  have h := tCoeff_neg_shift hζ0 D u 0 j a
  rw [zero_add, add_comm u j] at h
  rw [h, tCoeff_zero_neg]
  have : (ζ ^ (j * a))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hζ0)
  rw [mul_ne_zero_iff, mul_ne_zero_iff]
  simp [this, hp0]

/-- Over the field of the letters, redness of `(j + u, j)` depends only on `gcd(u, p)`: the red
set is a union of packets. -/
theorem isRed_iff_of_gcd {σ : Type*} {L : Type*} [Field L]
    [Algebra (FractionRing (MvPolynomial σ ℚ)) L] {ζ : L} (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p)
    (D : Fin p → Fin p → (FractionRing (MvPolynomial σ ℚ))⟦X⟧) (j : ℕ) {u u' : ℕ}
    (h : Nat.gcd u p = Nat.gcd u' p) : IsRed p ζ D (j + u) j ↔ IsRed p ζ D (j + u') j := by
  rw [isRed_iff_isColored hp hζ, isRed_iff_isColored hp hζ]
  unfold IsColored
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [Ne, Ne, aeval_pow_eq_zero_iff_of_gcd_letters hp hζ _ h]

/-- The Fourier support of the level `a`: the residues `x` modulo `p` at which the level polynomial
does not vanish at `ζ^x`. -/
def levelSupport (ζ : L) (D0 : ℕ → ℕ → K) (p a : ℕ) : Set (ZMod p) :=
  {x | Polynomial.aeval (ζ ^ x.val) (levelPoly D0 p a) ≠ 0}

omit [Algebra K L] in
/-- Elements of `ℤ/pℤ` of the same additive order have the same gcd with `p`. -/
theorem gcd_val_eq_of_addOrderOf_eq [NeZero p] {x y : ZMod p}
    (h : addOrderOf x = addOrderOf y) : Nat.gcd x.val p = Nat.gcd y.val p := by
  have hx := ZMod.addOrderOf_coe x.val (NeZero.ne p)
  have hy := ZMod.addOrderOf_coe y.val (NeZero.ne p)
  rw [ZMod.natCast_zmod_val] at hx hy
  rw [hx, hy] at h
  have h1 : Nat.gcd p x.val ∣ p := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd p y.val ∣ p := Nat.gcd_dvd_left _ _
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have e1 : p / Nat.gcd p x.val * Nat.gcd p x.val = p := Nat.div_mul_cancel h1
  have e2 : p / Nat.gcd p y.val * Nat.gcd p y.val = p := Nat.div_mul_cancel h2
  rw [h] at e1
  have hq : 0 < p / Nat.gcd p y.val :=
    Nat.div_pos (Nat.le_of_dvd hp h2) (Nat.gcd_pos_of_pos_left _ hp)
  rw [Nat.gcd_comm x.val p, Nat.gcd_comm y.val p]
  exact Nat.eq_of_mul_eq_mul_left hq (e1.trans e2.symm)

/-- **Packets.**  Every level support is a union of packets: it contains all residues of the same
additive order as any of its members. -/
theorem levelSupport_packet {σ : Type*} {L : Type*} [Field L]
    [Algebra (FractionRing (MvPolynomial σ ℚ)) L] {ζ : L} [NeZero p] (hζ : IsPrimitiveRoot ζ p)
    (D0 : ℕ → ℕ → FractionRing (MvPolynomial σ ℚ)) (a : ℕ) :
    ∀ x y : ZMod p, addOrderOf x = addOrderOf y → x ∈ levelSupport ζ D0 p a →
      y ∈ levelSupport ζ D0 p a := by
  intro x y hxy hx
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have := aeval_pow_eq_zero_iff_of_gcd_letters hp hζ (levelPoly D0 p a)
    (gcd_val_eq_of_addOrderOf_eq hxy)
  simp only [levelSupport, Set.mem_ofPred_eq, Ne, ← this] at hx ⊢
  exact hx

/-- **The color data of the two leading levels from the Fourier supports.**  The red and blue
frequencies are the supports of the levels `h` of `Z` and `b` of `B₀`; their packet property is
proved (`levelSupport_packet`).  The remaining fields are the operator statements of `eq:skew`,
`eq:disjoint` and `eq:columns` at the two leading levels, taken as hypotheses. -/
noncomputable def colorDataOfLevels {σ : Type*} {L : Type*} [Field L]
    [Algebra (FractionRing (MvPolynomial σ ℚ)) L] {ζ : L} [NeZero p] (hζ : IsPrimitiveRoot ζ p)
    (Z B : ℕ → ℕ → FractionRing (MvPolynomial σ ℚ)) (h b : ℕ)
    (hdisj : Disjoint (levelSupport ζ Z p h) (levelSupport ζ B p b))
    (hz1 : (0 : ZMod p) ∉ levelSupport ζ Z p h) (hz2 : (0 : ZMod p) ∉ levelSupport ζ B p b)
    (hne : (levelSupport ζ B p b).Nonempty)
    (hsum : ∀ r ∈ levelSupport ζ Z p h, ∀ s ∈ levelSupport ζ B p b,
      r + s ∈ levelSupport ζ Z p h ∪ levelSupport ζ B p b) : ColorData p where
  red := levelSupport ζ Z p h
  blue := levelSupport ζ B p b
  red_packet := levelSupport_packet hζ Z h
  blue_packet := levelSupport_packet hζ B b
  disjoint := hdisj
  zero_notMem_red := hz1
  zero_notMem_blue := hz2
  blue_nonempty := hne
  sum_colored := hsum

/-- **`lem:leading`, the divisibility part.**  If the largest order `m₀` occurring in the two
leading supports occurs in red, then `1 < q`, `q ∣ m₀` and `m₀ ∣ p`, where `q` is the order of the
subgroup generated by the blue support. -/
theorem leading_arith [NeZero p] (cd : ColorData p) {m₀ : ℕ}
    (hm₀ : ∃ x ∈ cd.red, addOrderOf x = m₀ ∧ ∀ y ∈ cd.red ∪ cd.blue, addOrderOf y ≤ m₀) :
    1 < blueOrder cd ∧ blueOrder cd ∣ m₀ ∧ m₀ ∣ p := by
  obtain ⟨x, _, hx, _⟩ := id hm₀
  exact ⟨one_lt_blueOrder cd, blueOrder_dvd cd hm₀, hx ▸ addOrderOf_dvd_p x⟩

end SkewRestorationClock.Domino
