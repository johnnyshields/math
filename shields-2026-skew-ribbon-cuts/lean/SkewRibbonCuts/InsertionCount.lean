/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.InsertionCollapse
import SkewRibbonCuts.Finest

/-!
# `lem:insertion`

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `lem:insertion` (`eq:insertion`).

By `collapse_count` the number of coarsenings of `F` (and of `H`) with gaps `d M_t ⊔ B` is a sum,
over the sub-multisets `M'` of `M_t` and the starts `a`, of the sampled marked counts weighted by
the window count `mult (d (n - t')) (windowCuts d F a (n - t')) ((M_t - M') d ⊔ B)`, which
depends on `a` only through the window.  For `M' ≠ M_t` the exterior has smaller total `t' < t`, all births up
to `t'` preserve the windows, and the sampled counts agree on every union of components
(`ctx_balanced`).  For `M' = M_t` the differences on a union of components are `-ε_t` at the one
containing `0` and `ε_t` at the one containing `t` (`bridge`, `joinDisc_closed`).
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-! ### Windows -/

/-- Equal windows give equal window cut sets. -/
lemma windowCuts_eq_of_windowFam {d n t a b : ℕ} {F : Finset ℕ} (h : windowFam d n F t a b) :
    windowCuts d F a (n - t) = windowCuts d F b (n - t) := by
  ext i
  simp only [windowCuts, Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨hi, hnd, hF⟩
    refine ⟨hi, hnd, ?_⟩
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp at hi
      · exact hd
    have hq : i / d < n - t := by
      apply (Nat.div_lt_iff_lt_mul hd).2
      rw [Nat.mul_comm]; exact hi.2
    have hr : i % d ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    have hrd : i % d < d := Nat.mod_lt _ hd
    have hw := (internalWord_eq_iff d F (a + i / d) (b + i / d)).1 (h _ hq) (i % d - 1) (by omega)
    have e1 : d * a + i = d * (a + i / d) + (i % d - 1) + 1 := by
      have := Nat.div_add_mod i d
      rw [Nat.mul_add]; omega
    have e2 : d * b + i = d * (b + i / d) + (i % d - 1) + 1 := by
      have := Nat.div_add_mod i d
      rw [Nat.mul_add]; omega
    rw [e2]
    rw [e1] at hF
    exact hw.1 hF
  · rintro ⟨hi, hnd, hF⟩
    refine ⟨hi, hnd, ?_⟩
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp at hi
      · exact hd
    have hq : i / d < n - t := by
      apply (Nat.div_lt_iff_lt_mul hd).2
      rw [Nat.mul_comm]; exact hi.2
    have hr : i % d ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    have hrd : i % d < d := Nat.mod_lt _ hd
    have hw := (internalWord_eq_iff d F (a + i / d) (b + i / d)).1 (h _ hq) (i % d - 1) (by omega)
    have e1 : d * a + i = d * (a + i / d) + (i % d - 1) + 1 := by
      have := Nat.div_add_mod i d
      rw [Nat.mul_add]; omega
    have e2 : d * b + i = d * (b + i / d) + (i % d - 1) + 1 := by
      have := Nat.div_add_mod i d
      rw [Nat.mul_add]; omega
    rw [e1]
    rw [e2] at hF
    exact hw.2 hF

/-- Two ribbons agreeing off the grid have the same window cut sets. -/
lemma windowCuts_congr {d n : ℕ} {F H : Finset ℕ}
    (hag : ∀ x, 0 < x → x < d * n → ¬ d ∣ x → (x ∈ F ↔ x ∈ H)) {a ℓ : ℕ} (hal : a + ℓ ≤ n) :
    windowCuts d F a ℓ = windowCuts d H a ℓ := by
  ext i
  simp only [windowCuts, Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨hi, hnd, hF⟩
    refine ⟨hi, hnd, ?_⟩
    have hdn : d * (a + ℓ) ≤ d * n := Nat.mul_le_mul_left _ hal
    have hnd' : ¬ d ∣ d * a + i := fun h' => hnd ((Nat.dvd_add_right (Dvd.intro a rfl)).1 h')
    exact (hag _ (by omega) (by rw [Nat.mul_add] at hdn; omega) hnd').1 hF
  · rintro ⟨hi, hnd, hF⟩
    refine ⟨hi, hnd, ?_⟩
    have hdn : d * (a + ℓ) ≤ d * n := Nat.mul_le_mul_left _ hal
    have hnd' : ¬ d ∣ d * a + i := fun h' => hnd ((Nat.dvd_add_right (Dvd.intro a rfl)).1 h')
    exact (hag _ (by omega) (by rw [Nat.mul_add] at hdn; omega) hnd').2 hF

/-! ### Exterior of a birth -/

lemma birthData_pos {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) :
    ∀ x ∈ (birthData P Q t).1, 0 < x := by
  classical
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ha : (t ∈ P ↔ t ∉ Q)
    · rw [birthData_a ht ha]
      intro x hx
      simp only [Multiset.mem_singleton] at hx
      subst hx
      exact births_birth_pos ht
    · obtain ⟨s, hs, _, _, hd⟩ := birthData_b ht ha
      have hst := births_subset hs
      rw [hd]
      intro x hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact ih s (by omega) (mem_births_self hs) x hx
      · simp only [Multiset.mem_singleton] at hx
        omega

/-! ### Windows are constant on the components below the first differing birth -/

lemma windowFam_of_reach_lt {d n : ℕ} {F : Finset ℕ} {Bs : Finset ℕ} {t' : ℕ}
    (hBs : ∀ e ∈ Bs, ∀ b < n - e, internalWord d F b = internalWord d F (b + e)) {a b : ℕ}
    (hab : Reach Bs t' a b) : windowFam d n F t' a b := by
  induction hab with
  | refl => exact windowFam.refl _ _
  | @tail x y _ hxy ih =>
    refine ih.trans ?_
    obtain ⟨hx, hy, e, he, hxe⟩ := hxy
    have hZ := hBs e he
    have key : ∀ u, u + e ≤ t' → windowFam d n F t' u (u + e) := by
      intro u hu i hi
      have := hZ (u + i) (by omega)
      rw [this]
      congr 1
      omega
    rcases hxe with hxe | hxe
    · subst hxe; exact key x hy
    · subst hxe; exact (key y hx).symm

/-! ### The count -/

/-- `lem:insertion`: at the first birth at which the endpoint windows differ,
`I_F(d M_t ⊔ B) - I_H(d M_t ⊔ B) = ε_t (I_Y(B) - I_X(B))` for every `B` of total `m` whose nonempty
proper sub-multisets have totals off the `d`-grid. The singleton case uses `mult_grid`. -/
theorem insertion {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) {t : ℕ}
    (ht : FirstDiffBirth d n F H t) {B : Multiset ℕ} (hB : OffGridSub d (d * (n - t)) B) :
    (mult (d * n) F (insertionLengths d n F H t B) : ℤ) -
        (mult (d * n) H (insertionLengths d n F H t B) : ℤ) =
      (birthData (sampleCuts d n F) (sampleCuts d n H) t).2 *
        ((mult (d * (n - t)) (windowY d t (d * (n - t)) F) B : ℤ) -
          (mult (d * (n - t)) (windowX (d * (n - t)) F) B : ℤ)) := by
  classical
  have hP := sampleCuts_isCutSet d n F
  have hQ := sampleCuts_isCutSet d n H
  have hpos := h.pos
  obtain ⟨hmem, -, hfirst⟩ := ht
  have htb := births_subset hmem
  have hbt : t ∈ births (sampleCuts d n F) (sampleCuts d n H) t := mem_births_self hmem
  have hnew : t ∉ births (sampleCuts d n F) (sampleCuts d n H) (t - 1) := fun h' => by
    have := (births_subset h').2; omega
  have hMsum := birthData_sum hbt
  have hMpos := birthData_pos hbt
  unfold insertionLengths
  set M := (birthData (sampleCuts d n F) (sampleCuts d n H) t).1 with hM
  set ε := (birthData (sampleCuts d n F) (sampleCuts d n H) t).2 with hε
  have hdt : 0 < d * (n - t) := Nat.mul_pos h.hd (by omega)
  by_cases hB2 : 2 ≤ Multiset.card B
  · have hsum : d * M.sum + B.sum = d * n := by
      rw [hMsum, hB.1, ← Nat.mul_add]
      congr 1
      omega
    rw [collapse_count h.hd h.hF hB2 hB.2 hsum, collapse_count h.hd h.hH hB2 hB.2 hsum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    -- the window counts of `F` and `H` agree
    have hterm : ∀ M' ∈ M.powerset.toFinset,
        (∑ a ∈ range (M'.sum + 1), (markedCount n (sampleCuts d n F) M'.sum M' a : ℤ) *
            (mult (d * (n - M'.sum)) (windowCuts d F a (n - M'.sum))
              ((M - M').map (d * ·) + B) : ℤ))
          - (∑ a ∈ range (M'.sum + 1), (markedCount n (sampleCuts d n H) M'.sum M' a : ℤ) *
            (mult (d * (n - M'.sum)) (windowCuts d H a (n - M'.sum))
              ((M - M').map (d * ·) + B) : ℤ))
        = ∑ a ∈ range (M'.sum + 1),
            ((markedCount n (sampleCuts d n F) M'.sum M' a : ℤ) -
              markedCount n (sampleCuts d n H) M'.sum M' a) *
            (mult (d * (n - M'.sum)) (windowCuts d F a (n - M'.sum))
              ((M - M').map (d * ·) + B) : ℤ) := by
      intro M' hM'
      have hle : M' ≤ M := Multiset.mem_powerset.1 (Multiset.mem_toFinset.1 hM')
      have hsl : M'.sum ≤ t := by rw [← hMsum]; exact sum_le_of_le hle
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a + (n - M'.sum) ≤ n := by
        have := Finset.mem_range.1 ha
        omega
      rw [windowCuts_congr h.agree ha']
      ring
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_eq_single M]
    · -- the full exterior
      simp only [hMsum, tsub_self, Multiset.map_zero, zero_add]
      have hBs : ∀ e ∈ births (sampleCuts d n F) (sampleCuts d n H) (t - 1),
          ∀ b < n - e, internalWord d F b = internalWord d F (b + e) := by
        intro e he
        have hes := births_subset he
        exact hfirst e (births_mono (by omega) he) (by omega)
      have hφ : ∀ a b, a ≤ t → b ≤ t →
          Reach (births (sampleCuts d n F) (sampleCuts d n H) (t - 1)) t a b →
          (mult (d * (n - t)) (windowCuts d F a (n - t)) B : ℤ) =
            (mult (d * (n - t)) (windowCuts d F b (n - t)) B : ℤ) := by
        intro a b _ _ hab
        rw [windowCuts_eq_of_windowFam (windowFam_of_reach_lt hBs hab)]
      have hf : ∀ K, IsClosed (births (sampleCuts d n F) (sampleCuts d n H) (t - 1)) t K →
          ∑ a ∈ K, ((markedCount n (sampleCuts d n F) t M a : ℤ) -
              markedCount n (sampleCuts d n H) t M a) =
            (if 0 ∈ K then -ε else 0) + (if t ∈ K then ε else 0) := by
        intro K hK
        rw [sum_markedCount_sub hP hQ (by omega) hK.1 M]
        have hbr := bridge hpos.hP hpos.hQ hpos.hG (by omega : t < n) hK
        have hD := joinDisc_closed hbt hnew K hK
        have hc := congrArg (fun p : Poly => (p.coeff M : ℤ)) hbr
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Nat.cast_add] at hc
        unfold joinDisc at hD
        rw [← hM, ← hε] at hD
        linarith
      have := sum_closed_eq _ _ (-ε) ε hφ hf (range (t + 1))
        ⟨subset_rfl, fun a _ b hb _ => Finset.mem_range.2 (by omega)⟩
      rw [this]
      have hX : mult (d * (n - t)) (windowCuts d F 0 (n - t)) B =
          mult (d * (n - t)) (windowX (d * (n - t)) F) B :=
        mult_congr_offgrid hB.2 (windowCuts_isCutSet d F 0 (n - t)) (windowX_isCutSet _ F)
          (fun i hi0 him hnd => by
            simp [windowCuts, windowX, Finset.mem_filter, Finset.mem_Ioo, hi0, him, hnd])
      have hY : mult (d * (n - t)) (windowCuts d F t (n - t)) B =
          mult (d * (n - t)) (windowY d t (d * (n - t)) F) B :=
        mult_congr_offgrid hB.2 (windowCuts_isCutSet d F t (n - t)) (windowY_isCutSet _ _ _ F)
          (fun i hi0 him hnd => by
            simp [windowCuts, windowY, Finset.mem_filter, Finset.mem_Ioo, hi0, him, hnd])
      have h0 : (0 : ℕ) ∈ range (t + 1) := Finset.mem_range.2 (by omega)
      have ht0 : t ∈ range (t + 1) := Finset.mem_range.2 (by omega)
      rw [ite_eq_left h0, ite_eq_left ht0]
      show -ε * ((mult (d * (n - t)) (windowCuts d F 0 (n - t)) B : ℕ) : ℤ) +
        ε * ((mult (d * (n - t)) (windowCuts d F t (n - t)) B : ℕ) : ℤ) = _
      rw [hX, hY]
      ring
    · intro M' hM' hne
      have hle : M' ≤ M := Multiset.mem_powerset.1 (Multiset.mem_toFinset.1 hM')
      have hsl : M'.sum < t := by
        obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.1 hle
        have hC0 : C ≠ 0 := by
          rintro rfl
          exact hne (by rw [hC, add_zero])
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hC0
        have hxM : x ∈ M := by rw [hC]; exact Multiset.mem_add.2 (Or.inr hx)
        have hxpos := hMpos x hxM
        have hxs : x ≤ C.sum := Multiset.le_sum_of_mem hx
        have : M.sum = M'.sum + C.sum := by rw [hC]; simp
        omega
      have hBs : ∀ e ∈ births (sampleCuts d n F) (sampleCuts d n H) M'.sum,
          ∀ b < n - e, internalWord d F b = internalWord d F (b + e) := by
        intro e he
        have hes := births_subset he
        exact hfirst e (births_mono (by omega) he) (by omega)
      apply sum_closed_zero
      · intro a b _ _ hab
        rw [windowCuts_eq_of_windowFam (windowFam_of_reach_lt hBs hab)]
      · intro K hK
        rw [sum_markedCount_sub hP hQ (by omega) hK.1 M']
        rw [ctx_balanced hpos.hP hpos.hQ hpos.hG (by omega : M'.sum < n) hK, sub_self]
    · intro hMn
      exact absurd (Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 le_rfl)) hMn
  · -- a single part: all parts are multiples of `d`
    have hB0 : B ≠ 0 := by
      intro h0
      have := hB.1
      rw [h0, Multiset.sum_zero] at this
      omega
    have hc1 : Multiset.card B = 1 := by
      have : 0 < Multiset.card B := Multiset.card_pos.2 hB0
      omega
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 hc1
    have hx : x = d * (n - t) := by simpa using hB.1
    subst hx
    have hΛ : M.map (d * ·) + {d * (n - t)} = (M + {n - t}).map (d * ·) := by
      simp [Multiset.map_add]
    have hpos : ∀ y ∈ M + {n - t}, 0 < y := by
      intro y hy
      rcases Multiset.mem_add.1 hy with hy | hy
      · exact hMpos y hy
      · simp only [Multiset.mem_singleton] at hy
        omega
    rw [hΛ, mult_grid h.hd h.hF _ hpos, mult_grid h.hd h.hH _ hpos,
      mult_eq_of_G_eq h.hn hP hQ h.inv (M + {n - t}), mult_single (windowX_isCutSet _ F),
      mult_single (windowY_isCutSet _ _ _ F)]
    simp

end SkewRibbonCuts
