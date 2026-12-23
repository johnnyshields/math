/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.HalfSpanRecognition
import SkewRestorationBash.Exit.WholeProductEquivalence
import SkewRestorationBash.OrdinaryNoTailsGauge
import SkewRibbonPeriod.Aligned.Conormal.LinkCap

/-!
# Half-span recognition from an observation modulo the whole

Every coefficient of a complete own coframe of a connected diagram of span `S` is fixed by
`∂_{h_m}` for `m ≥ S`, so lies in the field of fractions of the raws below `S`.  The whole `f`
is affine of degree one in the top raw `h_S`, so a fraction of the low raws that vanishes
modulo `f` is zero.  Hence an equality of the coframe prefixes observed only modulo `f` lifts to
the exact equality (`a22half:recognition`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewRibbonPeriod.Response MvPolynomial

/-- The coefficients of the complete lower coframe of a profile are fixed by `∂_{h_m}` for
`m` at least the top label. -/
theorem profileForwardCoframe_coeff_high {r : ℕ} (P : Profile r) (m : ℕ+)
    (hm : P.xi 0 ≤ ((m : ℕ) : ℤ)) (t : ℕ) :
    gradK m ((profileForwardCoframe P).coeff t) = 0 := by
  unfold profileForwardCoframe
  rw [gradK_srcR_coeff, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · have hpos : ∀ k : Fin r, 0 < wholeProperColFlags P k := fun k => by
      change 0 < P.zeta k.castSucc
      have h : P.zeta (Fin.last r) < P.zeta k.castSucc :=
        P.zeta_strictAnti (Fin.castSucc_lt_last k)
      have := P.zeta_last
      omega
    have hκ : (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det ≠ 0 :=
      SkewRibbonPeriod.kappa_ne_zero_profile P
    refine gradK_srcU_tail (wholeProperRowFlags P) (wholeProperColFlags P) hpos hκ (k := 0)
      (fun i j hj => absurd hj (Nat.not_lt_zero _)) ?_ j (Nat.zero_le _)
    intro i _
    change P.xi i.succ < ((m : ℕ) : ℤ)
    have := P.xi_strictAnti (Fin.succ_pos i)
    omega
  · rfl

/-- A fraction of the raws below `S` that vanishes modulo the prime `f`, which has degree at
least one in the raw `h_S`, is zero. -/
theorem lamK_low_zero_of_mod {S : ℕ+} {f : Lambda} (hf : Prime f)
    (hfS : S ∈ f.vars) {x : LamK}
    (hx : ∀ m : ℕ+, S ≤ m → gradK m x = 0) {a c : Lambda} (hfc : ¬ f ∣ c)
    (hxc : x * iota c = iota a) (hfa : f ∣ a) : x = 0 := by
  obtain ⟨a', c', hc'0, ha', hc', hx'⟩ := exists_low_frac (q := (S : ℕ)) (x := x)
    (fun m hm => hx m (by exact_mod_cast hm))
  have hcross : a * c' = a' * c := by
    apply IsFractionRing.injective Lambda LamK
    simp only [map_mul]
    rw [← hxc, ← hx']
    ring
  have hf' : f ∣ a' := by
    have : f ∣ a' * c := hcross ▸ Dvd.dvd.mul_right hfa c'
    exact (hf.dvd_or_dvd this).resolve_right hfc
  have ha'0 : a' = 0 := by
    by_contra hne
    obtain ⟨q, hq⟩ := hf'
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hne hq
    have hf0 : f ≠ 0 := hf.ne_zero
    have h1 := degreeOf_mul_eq (n := S) hf0 hq0
    rw [← hq] at h1
    have h2 : degreeOf S a' = 0 := by
      by_contra h
      have hmem : S ∈ a'.vars := mem_vars_iff_degreeOf_ne_zero.2 h
      have := (mem_supported.mp ha') (Finset.mem_coe.mpr hmem)
      simp only [Set.mem_ofPred_eq] at this
      omega
    have h3 : degreeOf S f ≠ 0 := mem_vars_iff_degreeOf_ne_zero.1 hfS
    omega
  rw [ha'0, map_zero] at hx'
  exact (mul_eq_zero.mp hx').resolve_right
    ((map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hc'0)

/-- **`a22half:recognition`, observation modulo the whole.**  Coequal connected diagrams `Y, E` of
span `S ≤ 2m` whose lower coframes agree modulo `(f, z^m)`, `f = s_E`, as an observation of the
complete own coframes (each coefficient difference, cleared by a denominator prime to `f`,
is divisible by `f`), are equal up to translation. -/
theorem half_span_recognition_mod_whole {Y E : Diagram} (hY : IsConnectedSkew Y)
    (hE : IsConnectedSkew E) (hwhole : cellSchur Y = cellSchur E) {m : ℕ}
    (hspan : span Y ≤ 2 * m)
    (hobs : ∀ t < m, ∃ a c : Lambda, ¬ ((cellProfile E).2.schur ∣ c) ∧
      ((profileForwardCoframe (cellProfile Y).2).coeff t -
        (profileForwardCoframe (cellProfile E).2).coeff t) * iota c = iota a ∧
      (cellProfile E).2.schur ∣ a) : ∃ v, Y = translate v E := by
  have hSY := span_eq_of_cellSchur_eq hY hE hwhole
  have hpos : 0 < span E := by exact_mod_cast SkewGluing.span_pos hE
  let S : ℕ+ := ⟨span E, hpos⟩
  have hX0 : (span E : ℤ) = (cellProfile E).2.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hE
  have hY0 : (span Y : ℤ) = (cellProfile Y).2.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hY
  have hfS : S ∈ ((cellProfile E).2.schur).vars := by
    by_contra hn
    have hz : MvPolynomial.pderiv S (cellProfile E).2.schur = 0 :=
      pderiv_eq_zero_of_notMem_vars hn
    have := profile_top_derivative_ne_zero (cellProfile E).2 S hX0
    rw [hz, map_zero] at this
    exact this rfl
  have hprime : Prime ((cellProfile E).2.schur) :=
    (SkewGluing.barekatIrreducibility _ (cellProfile E).2).prime
  apply half_span_recognition hY hE hwhole hspan
  intro t ht
  obtain ⟨a, c, hfc, hxc, hfa⟩ := hobs t ht
  have hY' := (no_tail_intrinsic_coframe_pair Y hY).1
  have hE' := (no_tail_intrinsic_coframe_pair E hE).1
  rw [← hY', ← hE']
  have hzero := lamK_low_zero_of_mod (S := S) hprime hfS (x :=
      (profileForwardCoframe (cellProfile Y).2).coeff t -
        (profileForwardCoframe (cellProfile E).2).coeff t)
    (fun m' hm' => by
      rw [map_sub, profileForwardCoframe_coeff_high (cellProfile Y).2 m'
          (by
            have h1 : (S : ℕ) ≤ m' := hm'
            have h2 : ((S : ℕ) : ℤ) = (span E : ℤ) := rfl
            have h3 : (span Y : ℤ) = (span E : ℤ) := by rw [hSY]
            have h4 : (((S : ℕ) : ℤ)) ≤ ((m' : ℕ) : ℤ) := by exact_mod_cast h1
            omega) t,
        profileForwardCoframe_coeff_high (cellProfile E).2 m'
          (by
            have h1 : (S : ℕ) ≤ m' := hm'
            have h2 : ((S : ℕ) : ℤ) = (span E : ℤ) := rfl
            have h3 : (span Y : ℤ) = (span E : ℤ) := by rw [hSY]
            have h4 : (((S : ℕ) : ℤ)) ≤ ((m' : ℕ) : ℤ) := by exact_mod_cast h1
            omega) t, sub_zero])
    hfc hxc hfa
  exact sub_eq_zero.mp hzero

end SkewRestorationBash
