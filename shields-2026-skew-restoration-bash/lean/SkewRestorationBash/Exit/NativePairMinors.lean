/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveContactMinor
import SkewCofactorIndependence.WeightedReadings
import SkewCofactorIndependence.CornerMinors

/-!
# The native-pair minors (`hi:native-pair`, `M ≠ 0` and `Φ ∤ M`)

For a connected overlap `Ω = (X, Y)` of span `w` (weak height at least one on `[0, w)`, zero from
`w` on) with contacts `σ`, `τ`, the minor `M` of the native pair is, in the ordinary type (a),
`det (h_{x-y})` on `X ∖ {σ}`, `Y ∖ {τ}` and, in the mixed type (d), on `X`, `(Y ∖ {τ}) ∪ {σ}`.
Both boards are weakly feasible, the height dropping by at most one, so `M ≠ 0`.  In type (d)
`M` has weight `|Ω| + τ - σ < |Ω|`, and a nonzero homogeneous polynomial cannot divide one of
smaller weight, so `Φ = s_Ω ∤ M`.

This module covers those clauses, as polynomials in the complete generators.  The identification of
the local baseline determinants with `Φ` and `M`, the native labels `𝖫_τ`, `𝖧_σ`, and the equality
at the reflected end are not part of it.
-/

namespace SkewRestorationBash

open Finset SkewRibbonPeriod SkewCofactorIndependence

/-- The weak height of a board `(R, C)` at `x`: columns at most `x` minus rows at most `x`. -/
def weakHeightZ (R C : Finset ℤ) (x : ℤ) : ℤ :=
  ((C.filter (· ≤ x)).card : ℤ) - (R.filter (· ≤ x)).card

/-- **Sorted pairing from weak feasibility.**  If the columns dominate the rows in every initial
count, the `i`th largest column is at most the `i`th largest row. -/
theorem decK_le_of_height {R C : Finset ℤ} {k : ℕ} (hR : R.card = k) (hC : C.card = k)
    (hh : ∀ x, 0 ≤ weakHeightZ R C x) (i : Fin k) : decK C hC i ≤ decK R hR i := by
  by_contra hlt
  push Not at hlt
  set x := decK R hR i with hx
  have hA : k - i.val ≤ (R.filter (· ≤ x)).card := by
    have h1 : (Finset.Ici i).image (decK R hR) ⊆ R.filter (· ≤ x) := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_filter.mpr
        ⟨decK_mem hR j, (decK_strictAnti hR).antitone (Finset.mem_Ici.mp hj)⟩
    have := Finset.card_le_card h1
    rwa [Finset.card_image_of_injective _ (decK_strictAnti hR).injective, Fin.card_Ici] at this
  have hB : (C.filter (· ≤ x)).card ≤ k - 1 - i.val := by
    have h1 : C.filter (· ≤ x) ⊆ (Finset.Ioi i).image (decK C hC) := by
      intro c hc
      obtain ⟨hcC, hcx⟩ := Finset.mem_filter.mp hc
      have hr : c ∈ univ.image (decK C hC) := by rw [decK_image hC]; exact hcC
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Ioi.mpr ?_, rfl⟩
      by_contra hji
      push Not at hji
      have := (decK_strictAnti hC).antitone hji
      omega
    have := Finset.card_le_card h1
    calc _ ≤ ((Finset.Ioi i).image (decK C hC)).card := this
      _ ≤ (Finset.Ioi i).card := Finset.card_image_le
      _ = k - 1 - i.val := Fin.card_Ioi i
  have := hh x
  unfold weakHeightZ at this
  have := i.isLt
  omega

theorem card_filter_erase_le_int (S : Finset ℤ) {a : ℤ} (ha : a ∈ S) (x : ℤ) :
    (((S.erase a).filter (· ≤ x)).card : ℤ) =
      ((S.filter (· ≤ x)).card : ℤ) - (if a ≤ x then 1 else 0) := by
  rw [Finset.filter_erase]
  by_cases h : a ≤ x
  · have hm : a ∈ S.filter (· ≤ x) := Finset.mem_filter.mpr ⟨ha, h⟩
    have := Finset.card_pos.mpr ⟨a, hm⟩
    rw [Finset.card_erase_of_mem hm, if_pos h]
    omega
  · have hn : a ∉ S.filter (· ≤ x) := fun hh => h (Finset.mem_filter.mp hh).2
    rw [Finset.erase_eq_of_notMem hn, if_neg h]
    simp

theorem card_filter_insert_le' (S : Finset ℤ) {a : ℤ} (ha : a ∉ S) (x : ℤ) :
    (((insert a S).filter (· ≤ x)).card : ℤ) =
      ((S.filter (· ≤ x)).card : ℤ) + (if a ≤ x then 1 else 0) := by
  rw [Finset.filter_insert]
  by_cases h : a ≤ x
  · have hn : a ∉ S.filter (· ≤ x) := fun hh => ha (Finset.mem_filter.mp hh).1
    rw [if_pos h, Finset.card_insert_of_notMem hn, if_pos h]
    push_cast; ring
  · rw [if_neg h, if_neg h]
    simp

/-- Deleting the column `τ` and the row `σ` changes the height by `-[τ ≤ x] + [σ ≤ x]`. -/
theorem weakHeightZ_erase {R C : Finset ℤ} {σ τ : ℤ} (hσ : σ ∈ R) (hτ : τ ∈ C) (x : ℤ) :
    weakHeightZ (R.erase σ) (C.erase τ) x =
      weakHeightZ R C x - (if τ ≤ x then 1 else 0) + (if σ ≤ x then 1 else 0) := by
  unfold weakHeightZ
  rw [card_filter_erase_le_int C hτ x, card_filter_erase_le_int R hσ x]
  ring

/-- Deleting the column `τ` and inserting the new column `σ` changes the height by
`-[τ ≤ x] + [σ ≤ x]`. -/
theorem weakHeightZ_replace {R C : Finset ℤ} {σ τ : ℤ} (hσ : σ ∉ C) (hτ : τ ∈ C) (x : ℤ) :
    weakHeightZ R (insert σ (C.erase τ)) x =
      weakHeightZ R C x - (if τ ≤ x then 1 else 0) + (if σ ≤ x then 1 else 0) := by
  unfold weakHeightZ
  have hσ' : σ ∉ C.erase τ := fun h => hσ (Finset.mem_of_mem_erase h)
  rw [card_filter_insert_le' _ hσ', card_filter_erase_le_int C hτ x]
  ring

/-- **A connected overlap** of span `w`: lists `X`, `Y` of equal size in `[0, w]` whose weak height
is at least one on `[0, w)` (and hence zero elsewhere). -/
structure ConnectedOverlap (w : ℕ) (X Y : Finset ℤ) : Prop where
  card_eq : X.card = Y.card
  nonneg_X : ∀ z ∈ X, 0 ≤ z
  nonneg_Y : ∀ z ∈ Y, 0 ≤ z
  le_X : ∀ z ∈ X, z ≤ w
  le_Y : ∀ z ∈ Y, z ≤ w
  height_pos : ∀ x : ℤ, 0 ≤ x → x < w → 1 ≤ weakHeightZ X Y x

theorem ConnectedOverlap.height_nonneg {w : ℕ} {X Y : Finset ℤ} (h : ConnectedOverlap w X Y)
    (x : ℤ) : 0 ≤ weakHeightZ X Y x := by
  unfold weakHeightZ
  by_cases h0 : x < 0
  · have e1 : Y.filter (· ≤ x) = ∅ := Finset.filter_eq_empty_iff.mpr fun z hz => by
      have := h.nonneg_Y z hz; omega
    have e2 : X.filter (· ≤ x) = ∅ := Finset.filter_eq_empty_iff.mpr fun z hz => by
      have := h.nonneg_X z hz; omega
    simp [e1, e2]
  · by_cases hw : x < w
    · have := h.height_pos x (by omega) hw
      unfold weakHeightZ at this
      omega
    · have e1 : Y.filter (· ≤ x) = Y := Finset.filter_true_of_mem fun z hz => by
        have := h.le_Y z hz; omega
      have e2 : X.filter (· ≤ x) = X := Finset.filter_true_of_mem fun z hz => by
        have := h.le_X z hz; omega
      rw [e1, e2, h.card_eq]
      simp

/-- **Type (a) minor.**  `Φ = det (h_{x-y})_{X,Y}` and `M = det (h_{x-y})_{X∖σ, Y∖τ}` for the
sorted lists, in the complete generators. -/
theorem nativePair_M_ne_zero_a {w : ℕ} {X Y : Finset ℤ} (h : ConnectedOverlap w X Y)
    {σ τ : ℤ} (hσ : σ ∈ X) (hτ : τ ∈ Y) (hτ0 : 0 ≤ τ) (hσw : σ ≤ w)
    {r : ℕ} (hr : X.card = r) :
    ∃ (hXe : (X.erase σ).card = r - 1) (hYe : (Y.erase τ).card = r - 1),
      (betaBoard (decK (X.erase σ) hXe) (decK (Y.erase τ) hYe)).det ≠ 0 := by
  have hXe : (X.erase σ).card = r - 1 := by rw [Finset.card_erase_of_mem hσ, hr]
  have hYe : (Y.erase τ).card = r - 1 := by rw [Finset.card_erase_of_mem hτ, ← h.card_eq, hr]
  refine ⟨hXe, hYe, ?_⟩
  have hfeas : ∀ x, 0 ≤ weakHeightZ (X.erase σ) (Y.erase τ) x := by
    intro x
    rw [weakHeightZ_erase hσ hτ]
    have h0 := h.height_nonneg x
    by_cases h1 : τ ≤ x
    · by_cases h2 : σ ≤ x
      · simp [h1, h2]; omega
      · have := h.height_pos x (by omega) (by omega)
        simp [h1, h2]; omega
    · simp [h1]; split_ifs <;> omega
  exact betaBoard_det_ne_zero _ _ (decK_strictAnti hXe) (decK_strictAnti hYe)
    (decK_le_of_height hXe hYe hfeas)

/-- **Type (d) minor.** -/
theorem nativePair_M_ne_zero_d {w : ℕ} {X Y : Finset ℤ} (h : ConnectedOverlap w X Y)
    {σ τ : ℤ} (hτ : τ ∈ Y) (hσY : σ ∉ Y) (hτσ : τ < σ) (hτ0 : 0 ≤ τ) (hσw : σ ≤ w)
    {r : ℕ} (hr : X.card = r) :
    ∃ hY' : (insert σ (Y.erase τ)).card = r,
      (betaBoard (decK X hr) (decK (insert σ (Y.erase τ)) hY')).det ≠ 0 := by
  have hσ' : σ ∉ Y.erase τ := fun hh => hσY (Finset.mem_of_mem_erase hh)
  have hY' : (insert σ (Y.erase τ)).card = r := by
    rw [Finset.card_insert_of_notMem hσ', Finset.card_erase_of_mem hτ, ← h.card_eq, hr]
    have h1 : 0 < Y.card := Finset.card_pos.mpr ⟨τ, hτ⟩
    have h2 := h.card_eq
    omega
  refine ⟨hY', ?_⟩
  have hfeas : ∀ x, 0 ≤ weakHeightZ X (insert σ (Y.erase τ)) x := by
    intro x
    rw [weakHeightZ_replace hσY hτ]
    have h0 := h.height_nonneg x
    by_cases h1 : τ ≤ x
    · by_cases h2 : σ ≤ x
      · simp [h1, h2]; omega
      · have := h.height_pos x (by omega) (by omega)
        simp [h1, h2]; omega
    · simp [h1]; split_ifs <;> omega
  exact betaBoard_det_ne_zero _ _ (decK_strictAnti hr) (decK_strictAnti hY')
    (decK_le_of_height hr hY' hfeas)

theorem sum_decK (S : Finset ℤ) {k : ℕ} (h : S.card = k) : ∑ i, decK S h i = ∑ x ∈ S, x := by
  have := Finset.sum_image (f := fun x : ℤ => x) (s := (Finset.univ : Finset (Fin k)))
    (g := decK S h) (fun i _ j _ hij => (decK_strictAnti h).injective hij)
  rw [decK_image h] at this
  exact this.symm

/-- `Φ = s_Ω ≠ 0`. -/
theorem nativePair_Phi_ne_zero {w : ℕ} {X Y : Finset ℤ} (h : ConnectedOverlap w X Y) {r : ℕ}
    (hX : X.card = r) (hY : Y.card = r) :
    (betaBoard (decK X hX) (decK Y hY)).det ≠ 0 :=
  betaBoard_det_ne_zero _ _ (decK_strictAnti hX) (decK_strictAnti hY)
    (decK_le_of_height hX hY h.height_nonneg)

/-- **`Φ ∤ M` in the mixed type (d).**  `M` has weight `|Ω| + τ - σ < |Ω|`, and a nonzero
homogeneous polynomial does not divide a nonzero homogeneous polynomial of smaller weight. -/
theorem nativePair_not_dvd_d {w : ℕ} {X Y : Finset ℤ} (h : ConnectedOverlap w X Y)
    {σ τ : ℤ} (hτ : τ ∈ Y) (hσY : σ ∉ Y) (hτσ : τ < σ) (hτ0 : 0 ≤ τ) (hσw : σ ≤ w)
    {r : ℕ} (hX : X.card = r) (hY : Y.card = r) {hY' : (insert σ (Y.erase τ)).card = r}
    (hM : (betaBoard (decK X hX) (decK (insert σ (Y.erase τ)) hY')).det ≠ 0) :
    ¬ (betaBoard (decK X hX) (decK Y hY)).det ∣
      (betaBoard (decK X hX) (decK (insert σ (Y.erase τ)) hY')).det := by
  have hΦ := nativePair_Phi_ne_zero h hX hY
  have hσ' : σ ∉ Y.erase τ := fun hh => hσY (Finset.mem_of_mem_erase hh)
  have hsum : ∑ x ∈ insert σ (Y.erase τ), x = σ + (∑ x ∈ Y, x - τ) := by
    rw [Finset.sum_insert hσ', Finset.sum_erase_eq_sub hτ]
  refine reverseIndexWeight_degree_lt_not_dvd hΦ hM
    (betaBoard_reverse_homogeneous (decK X hX) (decK Y hY))
    (betaBoard_reverse_homogeneous (decK X hX) (decK (insert σ (Y.erase τ)) hY')) ?_
  rw [sum_decK, sum_decK, sum_decK, hsum]
  have : (∑ x ∈ X, x) - (σ + (∑ x ∈ Y, x - τ)) < (∑ x ∈ X, x) - ∑ x ∈ Y, x := by omega
  exact_mod_cast this

/-- **Strict sorted pairing of a connected overlap**: every row is strictly above its paired
column. -/
theorem decK_lt_of_connected {w : ℕ} {X Y : Finset ℤ} (h : ConnectedOverlap w X Y) (hw : 0 < w)
    {r : ℕ} (hX : X.card = r) (hY : Y.card = r) (i : Fin r) : decK Y hY i < decK X hX i := by
  by_contra hle
  push Not at hle
  set s := decK X hX i with hs
  set t := decK Y hY i with ht
  have hsX : s ∈ X := decK_mem hX i
  have hs0 := h.nonneg_X s hsX
  have hsw := h.le_X s hsX
  have hA : (Y.filter (· < s)).card ≤ r - 1 - i.val := by
    have h1 : Y.filter (· < s) ⊆ (Finset.Ioi i).image (decK Y hY) := by
      intro c hc
      obtain ⟨hcY, hcs⟩ := Finset.mem_filter.mp hc
      have hr : c ∈ univ.image (decK Y hY) := by rw [decK_image hY]; exact hcY
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Ioi.mpr ?_, rfl⟩
      by_contra hji
      push Not at hji
      have := (decK_strictAnti hY).antitone hji
      omega
    have := Finset.card_le_card h1
    calc _ ≤ ((Finset.Ioi i).image (decK Y hY)).card := this
      _ ≤ (Finset.Ioi i).card := Finset.card_image_le
      _ = r - 1 - i.val := Fin.card_Ioi i
  have hB : r - 1 - i.val ≤ (X.filter (· < s)).card := by
    have h1 : (Finset.Ioi i).image (decK X hX) ⊆ X.filter (· < s) := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_filter.mpr ⟨decK_mem hX j, (decK_strictAnti hX) (Finset.mem_Ioi.mp hj)⟩
    have := Finset.card_le_card h1
    rwa [Finset.card_image_of_injective _ (decK_strictAnti hX).injective, Fin.card_Ioi] at this
  by_cases hs1 : 1 ≤ s
  · have hp := h.height_pos (s - 1) (by omega) (by omega)
    unfold weakHeightZ at hp
    have e1 : Y.filter (· ≤ s - 1) = Y.filter (· < s) :=
      Finset.filter_congr fun z _ => by omega
    have e2 : X.filter (· ≤ s - 1) = X.filter (· < s) :=
      Finset.filter_congr fun z _ => by omega
    rw [e1, e2] at hp
    omega
  · have hs00 : s = 0 := by omega
    have hp := h.height_pos 0 le_rfl (by exact_mod_cast hw)
    unfold weakHeightZ at hp
    have e1 : (Y.filter (· ≤ 0)).card ≤ 1 := by
      have : Y.filter (· ≤ 0) ⊆ {0} := fun z hz => by
        have := (Finset.mem_filter.mp hz).2
        have := h.nonneg_Y z (Finset.mem_filter.mp hz).1
        simp; omega
      simpa using Finset.card_le_card this
    have e2 : 1 ≤ (X.filter (· ≤ 0)).card := by
      refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨?_, le_rfl⟩⟩
      rw [← hs00]; exact hsX
    omega

/-- `totalDegree` of a product of distinct-or-repeated variables. -/
theorem totalDegree_prod_X {ι : Type*} (S : Finset ι) (f : ι → ℕ+) :
    (∏ i ∈ S, (MvPolynomial.X (f i) : CompleteRing)).totalDegree = S.card ∧
      (∏ i ∈ S, (MvPolynomial.X (f i) : CompleteRing)) ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hne : (MvPolynomial.X (f a) : CompleteRing) * ∏ i ∈ S, MvPolynomial.X (f i) ≠ 0 :=
      mul_ne_zero (MvPolynomial.X_ne_zero _) ih.2
    refine ⟨?_, hne⟩
    rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero _) ih.2, ih.1,
      MvPolynomial.totalDegree_X]
    ring

theorem totalDegree_complete_le (k : ℤ) : (complete k).totalDegree ≤ 1 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [complete_of_neg hk]; simp
  · simp
  · rw [complete_of_pos hk]; exact (MvPolynomial.totalDegree_X _).le

theorem totalDegree_betaBoard_det_le {n : ℕ} (u v : Fin n → ℤ) :
    (betaBoard u v).det.totalDegree ≤ n := by
  rw [Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin n, (betaBoard u v (σ i) i).totalDegree ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ => totalDegree_complete_le _
    _ = n := by simp

/-- `Φ` has total degree at least the number of rows, when every row is strictly above its
paired column: the minimum-square monomial is the product of the row lengths. -/
theorem totalDegree_betaBoard_det_ge {n : ℕ} (u v : Fin n → ℤ) (hu : StrictAnti u)
    (hv : StrictAnti v) (hlt : ∀ i, v i < u i) :
    n ≤ (betaBoard u v).det.totalDegree := by
  have hf : ∀ i, v i ≤ u i := fun i => (hlt i).le
  have hform := betaBoard_square_initialForm u v hu hv hf
  have hprod : ∏ i, complete (u i - v i) =
      ∏ i : Fin n, (MvPolynomial.X (⟨(u i - v i).toNat, by have := hlt i; omega⟩ : ℕ+) :
        CompleteRing) :=
    Finset.prod_congr rfl fun i _ => complete_of_pos (by have := hlt i; omega)
  obtain ⟨hdeg, hne⟩ := totalDegree_prod_X (Finset.univ : Finset (Fin n))
    (fun i => (⟨(u i - v i).toNat, by have := hlt i; omega⟩ : ℕ+))
  have hsub : (Base.initialForm Base.squareWeight.generatorWeight (betaBoard u v).det).support ⊆
      (betaBoard u v).det.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    unfold Base.initialForm at hd
    rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hd
    by_contra h0
    apply hd
    simp [h0]
  have := MvPolynomial.totalDegree_le_of_support_subset hsub
  rw [hform, hprod, hdeg] at this
  simpa using this

/-- **`Φ ∤ M` in the ordinary type (a).**  `Φ` has total degree at least `r` and `M` is a
`(r-1)`-row determinant of total degree at most `r - 1`. -/
theorem nativePair_not_dvd_a {w : ℕ} {X Y : Finset ℤ} (h : ConnectedOverlap w X Y) (hw : 0 < w)
    {σ : ℤ} {τ : ℤ} (hσ : σ ∈ X) {r : ℕ} (hX : X.card = r) (hY : Y.card = r)
    {hXe : (X.erase σ).card = r - 1} {hYe : (Y.erase τ).card = r - 1}
    (hM : (betaBoard (decK (X.erase σ) hXe) (decK (Y.erase τ) hYe)).det ≠ 0) :
    ¬ (betaBoard (decK X hX) (decK Y hY)).det ∣
      (betaBoard (decK (X.erase σ) hXe) (decK (Y.erase τ) hYe)).det := by
  intro hd
  have h1 := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd hM
  have h2 := totalDegree_betaBoard_det_ge (decK X hX) (decK Y hY) (decK_strictAnti hX)
    (decK_strictAnti hY) (decK_lt_of_connected h hw hX hY)
  have h3 := totalDegree_betaBoard_det_le (decK (X.erase σ) hXe) (decK (Y.erase τ) hYe)
  have hr : 0 < r := by rw [← hX]; exact Finset.card_pos.mpr ⟨σ, hσ⟩
  omega

end SkewRestorationBash
