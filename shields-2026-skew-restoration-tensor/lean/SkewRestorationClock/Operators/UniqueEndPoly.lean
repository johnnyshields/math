/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndPoly.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.UniqueEndPoles
import SkewRestorationClock.Operators.UniqueEndWeight
import SkewRestorationClock.Operators.UniqueEndChange

/-!
# Polynomiality of the upper entries and the vanishing of a pole-free difference

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "The bare upper entries have only simple poles in their own
connected squares.  Thus there are no poles left; weight `-d` forces zero for `d > 0`."

* `upper_entry_cases`: a nonzero upper entry of a head is `n / s` with `s` the determinant of a
  positive block and `n ∈ Λ`.
* `dvd_of_regular`: if `n = f s` for an irreducible linear form `s` with `ι(f)` regular at the pole of
  `s`, then `s ∣ n`.
* `poly_of_regular`: the difference of two upper entries of heads that is regular at every pole is
  in `Λ`.
* `diag_entry_eq`: with the weight argument (`weight_neg_zero`), two upper entries at the same
  positive reach whose difference is regular at every pole are equal.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries MvPolynomial Matrix HahnSeries

section Core

/-- **A quotient of a polynomial by a linear form that is regular at its pole is a polynomial.** -/
theorem dvd_of_regular (E : PoleExp) (n : Lambda) (f : LambdaField)
    (hn : algebraMap Lambda LambdaField n = f * algebraMap Lambda LambdaField E.s)
    (hf : Regular (E.ι f)) : E.s ∣ n := by
  obtain ⟨a', r', ha', hform, hc⟩ := others_form E.hs
  have hexp : expandHom E.b (expPoint E.a₀ E.R₀) E.s =
      HahnSeries.C (letter E.a₀) * HahnSeries.single (1 : ℤ) (1 : KK) := by
    rw [E.hs.eq]
    exact expand_linear E.hs.ne E.a₀ E.R₀ E.hs.fa E.hs.fR rfl
  have h1 : E.ι (algebraMap Lambda LambdaField n) =
      E.ι f * (HahnSeries.C (letter E.a₀) * HahnSeries.single (1 : ℤ) (1 : KK)) := by
    rw [hn, map_mul, E.hι, hexp]
  have h2 : (expandHom E.b (expPoint E.a₀ E.R₀) n).coeff 0 = 0 := by
    rw [← E.hι, h1]
    have e : (HahnSeries.C (letter E.a₀) * HahnSeries.single (1 : ℤ) (1 : KK) : LaurentSeries KK) =
        HahnSeries.single (1 : ℤ) (letter E.a₀) := by
      rw [HahnSeries.C_apply, HahnSeries.single_mul_single]; simp
    rw [e]
    have := HahnSeries.coeff_mul_single_add (r := letter E.a₀) (x := E.ι f) (a := (-1 : ℤ))
      (b := (1 : ℤ))
    have h0 : (-1 : ℤ) + 1 = 0 := by norm_num
    rw [h0] at this
    rw [this, hf.coeff_neg (show (-1 : ℤ) < 0 by norm_num), zero_mul]
  have hirr' : Irreducible (rename (Subtype.val : Others E.b → ℕ+) a' * X E.b +
      rename (Subtype.val : Others E.b → ℕ+) r') := by rw [hform]; exact E.hirr
  have := dvd_of_coeff_zero E.b a' r' ha' hirr' n (by rw [hc]; exact h2)
  rwa [hform] at this

/-- **The expansion at the pole of a positive block.** -/
theorem exists_blockPole {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) {k : ℕ} (P : PosBlock e k) :
    ∃ E : PoleExp, E.s = bdet e k := by
  obtain ⟨R, hlin⟩ := P.linForm he
  obtain ⟨ι, hι⟩ := exists_expansion_hom (F := LambdaField) (P.span he)
    (expPoint ((-1 : Lambda) ^ P.n * ((jtInc P.rows P.cols).submatrix (Fin.last P.n).succAbove
      (0 : Fin (P.n + 1)).succAbove).det) R)
  exact ⟨⟨P.span he, bdet e k, _, R, hlin, P.irreducible he, ι, hι⟩, rfl⟩

/-- A polynomial over a block determinant of another color is regular at the pole. -/
theorem regular_quot_nonassoc (E : PoleExp) (n s' : Lambda) (hirr' : Irreducible s')
    (hna : ¬ Associated E.s s') :
    Regular (E.ι (algebraMap Lambda LambdaField n / algebraMap Lambda LambdaField s')) := by
  rw [map_div₀, E.hι, E.hι]
  exact regular_div_of_ne_zero (regular_of_expand _ _ _) (regular_of_expand _ _ _)
    (evalAt_ne_zero_nonassoc E.hs E.hirr s' hirr' hna)

/-- **The entries of a block of a head are quotients by the block determinant.** -/
theorem block_entry_eq {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {k : ℕ} (P : PosBlock e k)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) (t t' : Fin (P.n + 1)) :
    ∃ q : Lambda, L (P.φ t).1 (e (P.φ t').1) =
      algebraMap Lambda LambdaField q / algebraMap Lambda LambdaField (bdet e k) := by
  classical
  have hcut : ∀ c c' : C, compIdx e c < compIdx e c' →
      ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)) := sorted_cut
  have hinv : (Matrix.of fun i j : Fin (P.n + 1) => L (P.φ i).1 (e (P.φ j).1)) *
      (Matrix.of fun i j : Fin (P.n + 1) => mulMat m jtSeries (e (P.φ i).1) (P.φ j).1) = 1 :=
    fiber_inv_mul hL e (compIdx e) hcut k (P.n + 1) P.φ.toEquiv
  have hmat : (Matrix.of fun i j : Fin (P.n + 1) =>
      mulMat m jtSeries (e (P.φ i).1) (P.φ j).1) =
      (jtInc P.rows P.cols).map (algebraMap Lambda LambdaField) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.map_apply, mulMat_apply, jtSeries, coeff_mk, jtInc,
      PosBlock.rows, PosBlock.cols]
    split_ifs with h
    · rw [Nat.cast_sub h]
    · rw [hh_of_neg (by omega), map_zero]
  rw [hmat] at hinv
  have hLinv := Matrix.inv_eq_left_inv hinv
  refine ⟨(jtInc P.rows P.cols).adjugate t t', ?_⟩
  rw [P.bdet_eq, ← map_inv_entry, hLinv]
  rfl

/-- **A nonzero upper entry of a head is a polynomial over a block determinant.** -/
theorem upper_entry_cases {w : ℕ} (H : HeadBoard w) (x y : Fin (w + 1)) (hxy : (x : ℕ) < y) :
    H.L x y = 0 ∨ ∃ (k : ℕ) (P : PosBlock H.e k) (t t' : Fin (P.n + 1)) (q : Lambda),
      (((P.φ t).1 : H.C) : Fin (w + 1)).val = x ∧ ((H.e (P.φ t').1 : Fin (w + 1)) : ℕ) = y ∧
      H.L x y = algebraMap Lambda LambdaField q /
        algebraMap Lambda LambdaField (bdet H.e k) := by
  classical
  by_cases hz : H.L x y = 0
  · exact Or.inl hz
  right
  have hxC : x ∈ H.C := by
    by_contra h; exact hz (H.hL.row_eq_zero x h y)
  have hyI : y ∈ H.I := by
    by_contra h; exact hz (H.hL.col_eq_zero x y h)
  obtain ⟨c', hc'⟩ := H.e.surjective ⟨y, hyI⟩
  have hcut : ∀ c c' : H.C, compIdx H.e c < compIdx H.e c' →
      ((H.e c : Fin (w + 1)) : ℕ) < (c' : Fin (w + 1)) := sorted_cut
  have hec : ((H.e c' : H.I) : Fin (w + 1)) = y := by rw [hc']
  set cx : H.C := ⟨x, hxC⟩ with hcx
  have hlt : ((cx : Fin (w + 1)) : ℕ) < ((H.e c' : Fin (w + 1)) : ℕ) := by
    rw [hec]; exact hxy
  have hne : H.L (cx : Fin (w + 1)) (H.e c' : Fin (w + 1)) ≠ 0 := by
    rw [hec]; exact hz
  have hcomp := L_upper_same_comp H.hL H.e (compIdx H.e) hcut cx c' hlt hne
  rcases block_cases H.e H.he H.hweak (compIdx H.e cx) ⟨cx, rfl⟩ with ⟨c₀, hc₀, hone, hee⟩ | ⟨⟨P⟩⟩
  · exfalso
    have h1 : cx = c₀ := hone cx rfl
    have h2 : c' = c₀ := hone c' hcomp.symm
    have : ((H.e c' : Fin (w + 1)) : ℕ) = ((c' : H.C) : Fin (w + 1)) := by rw [h2]; exact hee
    rw [hec] at this
    have h3 : ((cx : H.C) : Fin (w + 1)) = ((c' : H.C) : Fin (w + 1)) := by rw [h1, h2]
    have h4 := congrArg Fin.val h3
    simp only [hcx] at h4
    omega
  · obtain ⟨t, ht⟩ := P.φ.surjective ⟨cx, rfl⟩
    obtain ⟨t', ht'⟩ := P.φ.surjective ⟨c', hcomp.symm⟩
    have e1 : (P.φ t).1 = cx := congrArg Subtype.val ht
    have e2 : (P.φ t').1 = c' := congrArg Subtype.val ht'
    obtain ⟨q, hq⟩ := block_entry_eq H.hL P H.he t t'
    refine ⟨_, P, t, t', q, by rw [e1], by rw [e2, hec], ?_⟩
    rw [e1, e2, hec] at hq
    exact hq

/-- A quotient `n / s` regular at the pole of the irreducible linear form `s` is a polynomial. -/
theorem exists_of_regular (E : PoleExp) (n : Lambda) (f : LambdaField)
    (hn : algebraMap Lambda LambdaField n = f * algebraMap Lambda LambdaField E.s)
    (hf : Regular (E.ι f)) : ∃ m : Lambda, algebraMap Lambda LambdaField m = f := by
  obtain ⟨m, hm⟩ := dvd_of_regular E n f hn hf
  refine ⟨m, ?_⟩
  have hs0 : algebraMap Lambda LambdaField E.s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mpr E.hirr.ne_zero
  apply mul_right_cancel₀ hs0
  rw [← hn, hm, map_mul, mul_comm]

/-- **The difference of two upper entries of heads that is regular at every pole is in `Λ`.** -/
theorem poly_of_regular {w : ℕ} (H H0 : HeadBoard w) (x y : Fin (w + 1)) (hxy : (x : ℕ) < y)
    (hreg : ∀ E : PoleExp, Regular (E.ι (H.L x y - H0.L x y))) :
    ∃ p : Lambda, algebraMap Lambda LambdaField p = H.L x y - H0.L x y := by
  have hne : ∀ s : Lambda, Irreducible s → algebraMap Lambda LambdaField s ≠ 0 := fun s hs =>
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mpr hs.ne_zero
  rcases upper_entry_cases H x y hxy with hA | ⟨kA, PA, tA, tA', qA, -, -, hA⟩ <;>
    rcases upper_entry_cases H0 x y hxy with hB | ⟨kB, PB, tB, tB', qB, -, -, hB⟩
  · exact ⟨0, by rw [hA, hB]; simp⟩
  · obtain ⟨E, hE⟩ := exists_blockPole H0.he PB
    have hs0 := hne _ (PB.irreducible H0.he)
    obtain ⟨m, hm⟩ := exists_of_regular E (-qB) (H.L x y - H0.L x y) (by
      rw [hE, hA, hB]; simp only [map_neg, zero_sub]; field_simp) (hreg E)
    exact ⟨m, hm⟩
  · obtain ⟨E, hE⟩ := exists_blockPole H.he PA
    have hs0 := hne _ (PA.irreducible H.he)
    obtain ⟨m, hm⟩ := exists_of_regular E qA (H.L x y - H0.L x y) (by
      rw [hE, hA, hB]; simp only [sub_zero]; field_simp) (hreg E)
    exact ⟨m, hm⟩
  · obtain ⟨EA, hEA⟩ := exists_blockPole H.he PA
    obtain ⟨EB, hEB⟩ := exists_blockPole H0.he PB
    have hsA := hne _ (PA.irreducible H.he)
    have hsB := hne _ (PB.irreducible H0.he)
    by_cases hass : Associated (bdet H.e kA) (bdet H0.e kB)
    · obtain ⟨u, hu⟩ := hass
      have hu' : algebraMap Lambda LambdaField (u : Lambda) *
          algebraMap Lambda LambdaField ((u⁻¹ : Lambdaˣ) : Lambda) = 1 := by
        rw [← map_mul]; simp
      have hua : algebraMap Lambda LambdaField (u : Lambda) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mpr u.ne_zero
      have hb : algebraMap Lambda LambdaField ((u⁻¹ : Lambdaˣ) : Lambda) =
          (algebraMap Lambda LambdaField (u : Lambda))⁻¹ := eq_inv_of_mul_eq_one_right hu'
      obtain ⟨m, hm⟩ := exists_of_regular EA (qA - qB * ((u⁻¹ : Lambdaˣ) : Lambda))
        (H.L x y - H0.L x y) (by
          rw [hEA, hA, hB, ← hu]
          simp only [map_sub, map_mul, hb]
          field_simp) (hreg EA)
      exact ⟨m, hm⟩
    · have hnaA : ¬ Associated EA.s (bdet H0.e kB) := by rw [hEA]; exact hass
      have hnaB : ¬ Associated EB.s (bdet H.e kA) := by
        rw [hEB]; exact fun h => hass h.symm
      have rA := regular_quot_nonassoc EA qB (bdet H0.e kB) (PB.irreducible H0.he) hnaA
      have rB := regular_quot_nonassoc EB qA (bdet H.e kA) (PA.irreducible H.he) hnaB
      have hAreg : Regular (EA.ι (H.L x y)) := by
        have h1 : EA.ι (H.L x y) = EA.ι (H.L x y - H0.L x y) + EA.ι (H0.L x y) := by
          rw [← map_add]; congr 1; ring
        have h2 : EA.ι (H0.L x y) = EA.ι (algebraMap Lambda LambdaField qB /
            algebraMap Lambda LambdaField (bdet H0.e kB)) := by rw [hB]
        rw [h1, h2]
        exact (hreg EA).add rA
      have hBreg : Regular (EB.ι (H0.L x y)) := by
        have h1 : EB.ι (H0.L x y) = EB.ι (H.L x y) - EB.ι (H.L x y - H0.L x y) := by
          rw [← map_sub]; congr 1; ring
        have h2 : EB.ι (H.L x y) = EB.ι (algebraMap Lambda LambdaField qA /
            algebraMap Lambda LambdaField (bdet H.e kA)) := by rw [hA]
        rw [h1, h2]
        exact rB.sub (hreg EB)
      obtain ⟨mA, hmA⟩ := exists_of_regular EA qA (H.L x y) (by
        rw [hEA, hA]; field_simp) hAreg
      obtain ⟨mB, hmB⟩ := exists_of_regular EB qB (H0.L x y) (by
        rw [hEB, hB]; field_simp) hBreg
      exact ⟨mA - mB, by rw [map_sub, hmA, hmB]⟩

end Core

/-- **Two upper entries of heads at the same positive reach with a difference regular at every pole
are equal** (polynomiality, then weight `-d < 0`). -/
theorem diag_entry_eq {w : ℕ} (H H0 : HeadBoard w) (x y : Fin (w + 1)) (d : ℕ) (hd : 0 < d)
    (hy : (y : ℕ) = x + d) (hreg : ∀ E : PoleExp, Regular (E.ι (H.L x y - H0.L x y))) :
    H.L x y = H0.L x y := by
  obtain ⟨p, hp⟩ := poly_of_regular H H0 x y (by omega) hreg
  have := weight_neg_zero H.hL H0.hL x y x y d hd hy hy p hp
  rw [this, map_zero] at hp
  exact (sub_eq_zero.mp hp.symm)

/-- **The `d`-diagonal of the change of a head is zero** when its entries are regular at every
pole. -/
theorem dDiag_change_zero {w : ℕ} (H H0 : HeadBoard w) (d : ℕ) (hd : 0 < d)
    (hreg : ∀ (x y : Fin (w + 1)), (y : ℕ) = x + d →
      ∀ E : PoleExp, Regular (E.ι (H.L x y - H0.L x y))) (l : ℕ) :
    dDiag (H.L - H0.L) d l = 0 := by
  unfold dDiag
  split_ifs with h
  · simp only [Matrix.sub_apply]
    rw [diag_entry_eq H H0 ⟨l, by omega⟩ ⟨l + d, h⟩ d hd rfl (hreg _ _ rfl), sub_self]
  · rfl

end SkewRestorationClock.Operators
