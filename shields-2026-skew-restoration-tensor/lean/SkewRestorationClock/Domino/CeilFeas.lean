/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CeilFeas.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OddCofactor
import SkewRestorationClock.Domino.CeilArith
import SkewRestorationClock.Operators.UpperWitnesses

/-!
# Nonzero entries of the neutral inverse: the converse of the cut

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "A nonzero entry of reach `b - a > 0` requires a single component
containing `[a, b]`" and "deleting the two seats leaves a feasible sorted minor by strict internal
height", for the `t = 0` neutral inverse over the field of the generic letters.

For a padded inverse `L` of `toep p 𝓗` (`𝓗 = jtSeries`) for the selection `(C, I)`:

* `inj_of_feas_jt`: a feasible sorted square of `toep p 𝓗` is injective (its determinant is a skew
  Schur function with the diagonal monomial of coefficient one).
* `L0_ne_zero_of_feas`: if deleting `c ∈ C` and `i ∈ I` leaves a feasible pair, `L c i ≠ 0`.
* `L0_ne_zero_of_nocut`: if `c < i` and the weak height is positive on `[c, i)`, `L c i ≠ 0`.
* `corner_unique`: two nonzero entries of the greatest reach `R` whose spans meet coincide; with
  `p < 2 R + 2` any two nonzero entries of reach `R` coincide.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem toep_jt_apply (i c : Fin p) :
    toep p jtSeries i c = algebraMap Lambda LambdaField (hh (((i : ℕ) : ℤ) - ((c : ℕ) : ℤ))) := by
  rw [toep, constM_phaseMat]
  by_cases h : (c : ℕ) ≤ (i : ℕ)
  · simp only [h, ↓reduceIte, jtSeries, coeff_mk]
    congr 2
    omega
  · simp only [h, ↓reduceIte]
    have : ((i : ℕ) : ℤ) - ((c : ℕ) : ℤ) < 0 := by omega
    rw [hh_of_neg this, map_zero]

/-- **A feasible sorted square of `toep p 𝓗` is injective.** -/
theorem inj_of_feas_jt {K R : Finset (Fin p)} (hF : Feas K R) (w : Fin p → LambdaField)
    (hw : ∀ c, c ∉ K → w c = 0) (h : ∀ i ∈ R, ∑ c, toep p jtSeries i c * w c = 0) : w = 0 := by
  classical
  obtain ⟨hcard, hcnt⟩ := hF
  set k := K.card with hk
  have hR : R.card = k := hcard.symm
  let kE := K.orderEmbOfFin (rfl : K.card = k)
  let rE := R.orderEmbOfFin hR
  have hs := sorted_of_feas (rfl : K.card = k) hR hcnt
  let N : Matrix (Fin k) (Fin k) LambdaField := Matrix.of fun u v => toep p jtSeries (rE u) (kE v)
  let N0 : Matrix (Fin k) (Fin k) Lambda :=
    Matrix.of fun u v => hh (((rE u : Fin p) : ℕ) - ((kE v : Fin p) : ℕ) : ℤ)
  have hN : N = N0.map (algebraMap Lambda LambdaField) := by
    ext u v
    simp only [N, N0, Matrix.of_apply, Matrix.map_apply]
    rw [toep_jt_apply]
  have hdet0 : N0.det ≠ 0 := by
    have := jt_det_ne_zero_of_feasible (n := k) (fun u => ((rE u : Fin p) : ℕ))
      (fun v => ((kE v : Fin p) : ℕ))
      (fun a b hab => by simp only; exact_mod_cast Fin.lt_def.mp (rE.strictMono hab))
      (fun a b hab => by simp only; exact_mod_cast Fin.lt_def.mp (kE.strictMono hab))
      (fun t => by exact_mod_cast hs t)
    exact this
  have hdet : N.det ≠ 0 := by
    rw [hN, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mpr hdet0
  have hv : N *ᵥ (fun v => w (kE v)) = 0 := by
    funext u
    have hu : rE u ∈ R := Finset.orderEmbOfFin_mem R hR u
    have := h (rE u) hu
    rw [Matrix.mulVec, dotProduct]
    simp only [N, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    have himg : ∀ x, x ∈ K ↔ x ∈ univ.image kE := by
      intro x
      simp only [mem_image, mem_univ, true_and]
      constructor
      · intro hx
        have : x ∈ Set.range kE := by rw [Finset.range_orderEmbOfFin]; exact hx
        exact this
      · rintro ⟨v, rfl⟩; exact Finset.orderEmbOfFin_mem K rfl v
    have e1 : ∑ i, toep p jtSeries (rE u) (kE i) * w (kE i) =
        ∑ c ∈ univ.image kE, toep p jtSeries (rE u) c * w c :=
      (Finset.sum_image (f := fun c => toep p jtSeries (rE u) c * w c) (g := kE)
        (fun a _ b _ h => kE.injective h)).symm
    have e2 : ∑ c ∈ univ.image kE, toep p jtSeries (rE u) c * w c =
        ∑ c, toep p jtSeries (rE u) c * w c :=
      Finset.sum_subset (Finset.subset_univ _) (fun c _ hc => by
        rw [hw c (fun hcK => hc ((himg c).mp hcK)), mul_zero])
    exact e1.trans e2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  funext c
  by_cases hc : c ∈ K
  · have : c ∈ Set.range kE := by rw [Finset.range_orderEmbOfFin]; exact hc
    obtain ⟨v, rfl⟩ := this
    exact congrFun h0 v
  · exact hw c hc

/-- The padded inverse of `toep p 𝓗` has a feasible selection. -/
theorem feas_of_padded_jt {L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (toep p jtSeries) L C I) : Feas C I := by
  have hcard : I.card = C.card := SkewRestorationClock.Domino.IsPaddedInverse.card_eq hL
  have hs := sorted_le_of_paddedInverse hL (fun i c h => by
    exact isLower_constM_phaseMat jtSeries i c h) hcard
  exact ⟨hcard.symm, fun x => feas_of_sorted (rfl : C.card = C.card) hcard hs x⟩

/-- **A nonzero entry from a feasible deletion.** -/
theorem L0_ne_zero_of_feas {L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (toep p jtSeries) L C I) {c i : Fin p} (hc : c ∈ C) (hi : i ∈ I)
    (hF : Feas (C.erase c) (I.erase i)) : L c i ≠ 0 := by
  classical
  intro h0
  have hw : ∀ c', c' ∉ C.erase c → (fun c' => L c' i) c' = 0 := by
    intro c' hc'
    by_cases hcc : c' = c
    · subst hcc; exact h0
    · exact hL.row_eq_zero c' (fun hcC => hc' (mem_erase.mpr ⟨hcc, hcC⟩)) i
  have hker : ∀ i' ∈ I.erase i, ∑ c', toep p jtSeries i' c' * (fun c' => L c' i) c' = 0 := by
    intro i' hi'
    have := hL.mul_apply_right i' i
    rw [Matrix.mul_apply] at this
    simp only [mem_erase] at hi'
    rw [this, hL.right i' hi'.2 i hi, if_neg hi'.1]
  have := inj_of_feas_jt hF (fun c' => L c' i) hw hker
  have h1 := hL.right i hi i hi
  rw [if_pos rfl] at h1
  have : ∀ c', L c' i = 0 := fun c' => congrFun this c'
  simp [this] at h1

theorem cnt_erase_add {S : Finset (Fin p)} {s : Fin p} (hs : s ∈ S) (x : ℕ) :
    cnt (S.erase s) x + (if (s : ℕ) ≤ x then 1 else 0) = cnt S x := by
  classical
  unfold cnt
  rw [Finset.filter_erase]
  by_cases h : (s : ℕ) ≤ x
  · rw [if_pos h, Finset.card_erase_of_mem (by simp [hs, h])]
    have : 0 < (S.filter fun c : Fin p => (c : ℕ) ≤ x).card :=
      Finset.card_pos.mpr ⟨s, by simp [hs, h]⟩
    omega
  · rw [if_neg h, Finset.erase_eq_of_notMem (by simp [h])]
    rfl

/-- **The converse of the cut**: if `c < i` and no cut lies in `[c, i)`, then `L c i ≠ 0`. -/
theorem L0_ne_zero_of_nocut {L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (toep p jtSeries) L C I) {c i : Fin p} (hc : c ∈ C) (hi : i ∈ I)
    (hci : (c : ℕ) < i)
    (hnc : ∀ x : ℕ, (c : ℕ) ≤ x → x < (i : ℕ) → cnt I x ≠ cnt C x) : L c i ≠ 0 := by
  have hF := feas_of_padded_jt hL
  refine L0_ne_zero_of_feas hL hc hi ⟨?_, fun x => ?_⟩
  · have h1 := Finset.card_erase_of_mem hc
    have h2 := Finset.card_erase_of_mem hi
    have h3 := hF.1
    have : 0 < C.card := Finset.card_pos.mpr ⟨c, hc⟩
    omega
  · have e1 := cnt_erase_add hc x
    have e2 := cnt_erase_add hi x
    have h3 := hF.2 x
    by_cases hcx : (c : ℕ) ≤ x
    · by_cases hxi : (i : ℕ) ≤ x
      · rw [if_pos hcx] at e1; rw [if_pos hxi] at e2; omega
      · push Not at hxi
        have := hnc x hcx hxi
        rw [if_pos hcx] at e1; rw [if_neg (by omega)] at e2; omega
    · push Not at hcx
      have hxi : ¬ (i : ℕ) ≤ x := by omega
      rw [if_neg (by omega)] at e1; rw [if_neg hxi] at e2; omega

/-- **Two corners of the greatest reach `R` whose spans meet coincide.** -/
theorem corner_unique_overlap {L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (toep p jtSeries) L C I) {R : ℕ}
    (hmax : ∀ x y : Fin p, (x : ℕ) + R < y → L x y = 0) {a b a' b' : Fin p}
    (hab : (a : ℕ) + R = b) (hab' : (a' : ℕ) + R = b') (hne : L a b ≠ 0) (hne' : L a' b' ≠ 0)
    (hov : (a' : ℕ) ≤ b) (hle : (a : ℕ) ≤ a') : a = a' := by
  by_contra hne2
  have hlt : (a : ℕ) < a' := lt_of_le_of_ne hle (fun h => hne2 (Fin.ext h))
  have haC : a ∈ C := by by_contra h; exact hne (hL.row_eq_zero a h b)
  have hb'I : b' ∈ I := by by_contra h; exact hne' (hL.col_eq_zero a' b' h)
  have hbI : b ∈ I := by by_contra h; exact hne (hL.col_eq_zero a b h)
  have hnz : L a b' ≠ 0 := by
    refine L0_ne_zero_of_nocut hL haC hb'I (by omega) fun x hax hxb' hcut => ?_
    by_cases hxb : x < (b : ℕ)
    · exact hne (L_cut_zero hL (fun i c hic => isLower_constM_phaseMat jtSeries i c hic) hcut hax hxb)
    · push Not at hxb
      have : (a' : ℕ) ≤ x := le_trans hov hxb
      exact hne' (L_cut_zero hL (fun i c hic => isLower_constM_phaseMat jtSeries i c hic) hcut
        this hxb')
  exact hnz (hmax a b' (by omega))

/-- **Any two corners of the greatest reach `R` coincide when `p < 2 R + 2`.** -/
theorem corner_unique {L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (toep p jtSeries) L C I) {R : ℕ}
    (hmax : ∀ x y : Fin p, (x : ℕ) + R < y → L x y = 0) {a b a' b' : Fin p}
    (hab : (a : ℕ) + R = b) (hab' : (a' : ℕ) + R = b') (hne : L a b ≠ 0) (hne' : L a' b' ≠ 0)
    (hp : p < 2 * R + 2) : a = a' := by
  rcases le_total (a : ℕ) a' with h | h
  · by_cases hov : (a' : ℕ) ≤ b
    · exact corner_unique_overlap hL hmax hab hab' hne hne' hov h
    · push Not at hov
      have := b'.2
      omega
  · by_cases hov : (a : ℕ) ≤ b'
    · exact (corner_unique_overlap hL hmax hab' hab hne' hne hov h).symm
    · push Not at hov
      have := b.2
      omega

end SkewRestorationClock.Domino
