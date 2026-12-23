/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Periods.Scaling
import SkewCoframeRigidity.Periods.FirstRejecting
import SkewCoframeRigidity.Exchange.Distinct

/-!
# Erasing common flags componentwise

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Erasing common flags»
(`sc:componentwise-erasure`).

For a union `O` of components of the gap-zero graph of `thm:finite-exchange` the common flags
`J_D = X_D ∩ Y_D ∩ O` are erased from both lists of each diagram of a setting.  The erased boards
keep their top row (span), occupied weight (area) and boundary heights and are normalized
connected diagrams; the erased minors agree in the generic causal alphabet; the counts of
`(1_{Y_D}, 1 - 1_{X_D})` agree on each gap-zero component; and the erased comparison has an exact
inclusive gcd that is a multiple of `g`.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange

variable {n : ℕ}

/-- `D'` has the flag lists of `D` with the common flags in `O` deleted from both. -/
def IsErasedOf (D : BetaDiagram (n + 1)) (O : Finset ℕ) {m : ℕ} (D' : BetaDiagram m) : Prop :=
  rowFlags D' = rowFlags D \ (commonFlags D O).image (Nat.cast : ℕ → ℤ) ∧
    colFlags D' = colFlags D \ (commonFlags D O).image (Nat.cast : ℕ → ℤ)

variable {S : Setting n}

theorem flagX_eq_image (D : BetaDiagram (n + 1)) :
    flagX D = (rowFlags D).image Int.toNat := by
  unfold flagX rowFlags
  rw [Finset.image_image]; rfl

theorem flagY_eq_image (D : BetaDiagram (n + 1)) :
    flagY D = (colFlags D).image Int.toNat := by
  unfold flagY colFlags
  rw [Finset.image_image]; rfl

theorem mem_rowFlags_iff {m : ℕ} (D : BetaDiagram m) (z : ℤ) :
    z ∈ rowFlags D ↔ ∃ i, D.row i = z := by
  simp [rowFlags]

theorem mem_colFlags_iff {m : ℕ} (D : BetaDiagram m) (z : ℤ) :
    z ∈ colFlags D ↔ ∃ i, D.col i = z := by
  simp [colFlags]

theorem natCast_mem_rowFlags_iff {D : BetaDiagram (n + 1)} (hr : ∀ i, 0 ≤ D.row i) (x : ℕ) :
    (x : ℤ) ∈ rowFlags D ↔ x ∈ flagX D := by
  rw [flagX_eq_image, Finset.mem_image]
  constructor
  · intro h; exact ⟨x, h, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_rowFlags_iff D z).1 hz
    rw [Int.toNat_of_nonneg (hr i)]; exact hz

theorem natCast_mem_colFlags_iff {D : BetaDiagram (n + 1)} (hc : ∀ i, 0 ≤ D.col i) (x : ℕ) :
    (x : ℤ) ∈ colFlags D ↔ x ∈ flagY D := by
  rw [flagY_eq_image, Finset.mem_image]
  constructor
  · intro h; exact ⟨x, h, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_colFlags_iff D z).1 hz
    rw [Int.toNat_of_nonneg (hc i)]; exact hz

theorem natCast_mem_image_iff (J : Finset ℕ) (x : ℕ) :
    (x : ℤ) ∈ J.image (Nat.cast : ℕ → ℤ) ↔ x ∈ J := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, h⟩; have := Nat.cast_injective h; rwa [← this]
  · intro h; exact ⟨x, h, rfl⟩

/-- The ℕ-flags of an erased board are the ℕ-flags of the diagram minus the common flags. -/
theorem flagX_of_erased {D : BetaDiagram (n + 1)} (hr : ∀ i, 0 ≤ D.row i) {O : Finset ℕ} {m : ℕ}
    {D' : BetaDiagram (m + 1)}
    (h : rowFlags D' = rowFlags D \ (commonFlags D O).image (Nat.cast : ℕ → ℤ)) :
    flagX D' = flagX D \ commonFlags D O := by
  ext x
  rw [flagX_eq_image, Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [h, Finset.mem_sdiff] at hz
    obtain ⟨i, rfl⟩ := (mem_rowFlags_iff D z).1 hz.1
    have e : (((D.row i).toNat : ℕ) : ℤ) = D.row i := Int.toNat_of_nonneg (hr i)
    refine ⟨(natCast_mem_rowFlags_iff hr _).1 (by rw [e]; exact hz.1), fun hx => hz.2 ?_⟩
    rw [← e]
    exact (natCast_mem_image_iff _ _).2 hx
  · rintro ⟨hx, hxn⟩
    refine ⟨(x : ℤ), ?_, by simp⟩
    rw [h, Finset.mem_sdiff]
    exact ⟨(natCast_mem_rowFlags_iff hr x).2 hx, fun h' => hxn ((natCast_mem_image_iff _ _).1 h')⟩

theorem flagY_of_erased {D : BetaDiagram (n + 1)} (hc : ∀ i, 0 ≤ D.col i) {O : Finset ℕ} {m : ℕ}
    {D' : BetaDiagram (m + 1)}
    (h : colFlags D' = colFlags D \ (commonFlags D O).image (Nat.cast : ℕ → ℤ)) :
    flagY D' = flagY D \ commonFlags D O := by
  ext x
  rw [flagY_eq_image, Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [h, Finset.mem_sdiff] at hz
    obtain ⟨i, rfl⟩ := (mem_colFlags_iff D z).1 hz.1
    have e : (((D.col i).toNat : ℕ) : ℤ) = D.col i := Int.toNat_of_nonneg (hc i)
    refine ⟨(natCast_mem_colFlags_iff hc _).1 (by rw [e]; exact hz.1), fun hx => hz.2 ?_⟩
    rw [← e]
    exact (natCast_mem_image_iff _ _).2 hx
  · rintro ⟨hx, hxn⟩
    refine ⟨(x : ℤ), ?_, by simp⟩
    rw [h, Finset.mem_sdiff]
    exact ⟨(natCast_mem_colFlags_iff hc x).2 hx, fun h' => hxn ((natCast_mem_image_iff _ _).1 h')⟩

/-- The erased board of any normalized connected diagram and any set `O` of positions: erasing the
common flags `X ∩ Y ∩ O` gives a normalized connected diagram with the same top row (hence span),
occupied weight (area) and boundary heights.  No hypothesis on `O`. -/
theorem exists_erased_board_of_any {D : BetaDiagram (n + 1)} (hC : D.Connected)
    (hN : D.col (Fin.last n) = 0) (O : Finset ℕ) :
    ∃ (m : ℕ) (D' : BetaDiagram (m + 1)), IsErasedOf D O D' ∧ D'.Connected ∧
      D'.col (Fin.last m) = 0 ∧ D'.row 0 = D.row 0 ∧ occupiedWeight D' = occupiedWeight D ∧
      ∀ k, boundaryHeight D' k = boundaryHeight D k := by
  have hc : ∀ i, 0 ≤ D.col i := fun i => by
    have := D.col_strictAnti.antitone (Fin.le_last i); omega
  have hr : ∀ i, 0 ≤ D.row i := fun i => by
    have := D.row_nonempty i; have := hc i; omega
  obtain ⟨m, D', h1, h2, h3, h4, h5, h6, h7⟩ := exists_erase (J := (commonFlags D O).image
      (Nat.cast : ℕ → ℤ)) n D hC hN
    (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact (natCast_mem_rowFlags_iff hr x).2 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).1)
    (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact (natCast_mem_colFlags_iff hc x).2 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2)
    (by
      intro hz
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hz
      have hxY := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2
      have := (natCast_mem_colFlags_iff hc x).2 hxY
      rw [hxe] at this
      obtain ⟨j, hj⟩ := (mem_colFlags_iff D _).1 this
      have h1 := D.row_nonempty j
      have h2 : D.row j ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le j)
      omega)
  exact ⟨m, D', ⟨h1, h2⟩, h3, h4, h5, h6, h7⟩

/-- The erased board of a diagram of a setting (`exists_erased_board_of_any`). -/
theorem exists_erased_board {D : BetaDiagram (n + 1)} (hD : S.IsMember D) (O : Finset ℕ) :
    ∃ (m : ℕ) (D' : BetaDiagram (m + 1)), IsErasedOf D O D' ∧ D'.Connected ∧
      D'.col (Fin.last m) = 0 ∧ D'.row 0 = D.row 0 ∧ occupiedWeight D' = occupiedWeight D ∧
      ∀ k, boundaryHeight D' k = boundaryHeight D k :=
  exists_erased_board_of_any hD.connected hD.normalized O

theorem card_rowFlags {m : ℕ} (D : BetaDiagram m) : (rowFlags D).card = m := by
  unfold rowFlags
  rw [Finset.card_image_of_injective _ D.row_strictAnti.injective, Finset.card_univ,
    Fintype.card_fin]

section ErasedFacts

variable {D : BetaDiagram (n + 1)} (hD : S.IsMember D) {O : Finset ℕ} {m : ℕ}
  {D' : BetaDiagram (m + 1)} (hE : IsErasedOf D O D')

include hD hE

theorem erased_row_mem (i : Fin (m + 1)) : D'.row i ∈ rowFlags D := by
  have : D'.row i ∈ rowFlags D' := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  rw [hE.1] at this
  exact (Finset.mem_sdiff.1 this).1

theorem erased_col_mem (i : Fin (m + 1)) : D'.col i ∈ colFlags D := by
  have : D'.col i ∈ colFlags D' := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  rw [hE.2] at this
  exact (Finset.mem_sdiff.1 this).1

theorem erased_row_nonneg (i : Fin (m + 1)) : 0 ≤ D'.row i := by
  obtain ⟨j, hj⟩ := (mem_rowFlags_iff D _).1 (erased_row_mem hD hE i)
  rw [← hj]; exact member_row_nonneg hD j

theorem erased_col_nonneg (i : Fin (m + 1)) : 0 ≤ D'.col i := by
  obtain ⟨j, hj⟩ := (mem_colFlags_iff D _).1 (erased_col_mem hD hE i)
  rw [← hj]; exact col_nonneg_of_member hD j

theorem erased_row_le (i : Fin (m + 1)) : D'.row i ≤ S.M := by
  obtain ⟨j, hj⟩ := (mem_rowFlags_iff D _).1 (erased_row_mem hD hE i)
  rw [← hj]; exact row_le_of_member' hD j

theorem erased_flagX : flagX D' = flagX D \ commonFlags D O :=
  flagX_of_erased (fun i => member_row_nonneg hD i) hE.1

theorem erased_flagY : flagY D' = flagY D \ commonFlags D O :=
  flagY_of_erased (fun i => col_nonneg_of_member hD i) hE.2

theorem erased_card : m + 1 = n + 1 - (commonFlags D O).card := by
  have h1 := card_rowFlags D'
  rw [hE.1, Finset.card_sdiff_of_subset (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact (natCast_mem_rowFlags_iff (fun i => member_row_nonneg hD i) x).2
      (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).1),
    Finset.card_image_of_injective _ Nat.cast_injective, card_rowFlags] at h1
  omega

theorem erased_row_zero (hN : D'.col (Fin.last m) = 0) : D'.row 0 = S.M := by
  have hM : D.row 0 = S.M := by
    have h1 := hD.span_eq
    have h2 := hD.normalized
    have h3 := D.largestLabel_pos
    unfold span at h1
    unfold BetaDiagram.largestLabel at h1 h3
    omega
  have hle : D'.row 0 ≤ S.M := erased_row_le hD hE 0
  have hmem : D.row 0 ∈ rowFlags D' := by
    rw [hE.1, Finset.mem_sdiff]
    refine ⟨Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩, fun hz => ?_⟩
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hz
    have hxY := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2
    have := (natCast_mem_colFlags_iff (fun i => col_nonneg_of_member hD i) x).2 hxY
    rw [hxe] at this
    obtain ⟨j, hj⟩ := (mem_colFlags_iff D _).1 this
    have h1 := D.row_nonempty j
    have h2 : D.row j ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le j)
    omega
  obtain ⟨i, hi⟩ := (mem_rowFlags_iff D' _).1 hmem
  have : D'.row i ≤ D'.row 0 := D'.row_strictAnti.antitone (Fin.zero_le i)
  omega

end ErasedFacts

section Main

variable {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- The erased comparison: normalized connected diagrams `A'`, `B'` with the same Schur
polynomial, whose flags are those of `A`, `B` minus the common flags in `O`. -/
theorem exists_erased_setting {O : Finset ℕ} (hO : IsGapZeroUnion p.sigma S.M O) :
    ∃ (m : ℕ) (S' : Setting m), IsErasedOf S.A O S'.A ∧ IsErasedOf S.B O S'.B := by
  have hA : S.IsMember S.A := Or.inl rfl
  have hB : S.IsMember S.B := Or.inr rfl
  obtain ⟨m, A', hEA, hCA, hNA, -, -, -⟩ := exists_erased_board hA O
  obtain ⟨m', B', hEB, hCB, hNB, -, -, -⟩ := exists_erased_board hB O
  obtain ⟨hcard, hmin⟩ := erased_minors_eq p hO A' B'
    (erased_row_nonneg hA hEA) (erased_col_nonneg hA hEA) (erased_row_le hA hEA)
    (erased_row_nonneg hB hEB) (erased_col_nonneg hB hEB) (erased_row_le hB hEB)
    (erased_flagX hA hEA) (erased_flagY hA hEA) (erased_flagX hB hEB) (erased_flagY hB hEB)
  have hmm : m = m' := by
    have h1 := erased_card hA hEA
    have h2 := erased_card hB hEB
    omega
  subst hmm
  have hsch : A'.schur = B'.schur := by
    have e1 := toeplitzC_minorOf A' (erased_row_le hA hEA) (erased_row_nonneg hA hEA)
      (erased_col_nonneg hA hEA) (Sg := p.sigma) (M := S.M)
    have e2 := toeplitzC_minorOf B' (erased_row_le hB hEB) (erased_row_nonneg hB hEB)
      (erased_col_nonneg hB hEB) (Sg := p.sigma) (M := S.M)
    rw [← e1, ← e2, hmin]
  exact ⟨m, ⟨A', B', hCA, hCB, hNA, hNB, hsch⟩, hEA, hEB⟩

theorem eq_of_flags_eq {m : ℕ} {A B : BetaDiagram m} (h1 : rowFlags A = rowFlags B)
    (h2 : colFlags A = colFlags B) : A = B := by
  have hrow : A.row = B.row := by
    refine (StrictAnti.range_inj_of_wellFoundedGT A.row_strictAnti B.row_strictAnti).1 ?_
    ext k
    have := congrArg (fun F => k ∈ F) h1
    simpa [rowFlags, Set.mem_range] using this
  have hcol : A.col = B.col := by
    refine (StrictAnti.range_inj_of_wellFoundedGT A.col_strictAnti B.col_strictAnti).1 ?_
    ext k
    have := congrArg (fun F => k ∈ F) h2
    simpa [colFlags, Set.mem_range] using this
  cases A; cases B
  simp only at hrow hcol
  subst hrow; subst hcol; rfl

/-- The inclusive gcd of any point of the erased comparison is a multiple of `g`: the erased minors
agree in the complete `g`-periodic alphabet, and `thm:periodic-gcd` applies to the erased
comparison.  For `Σ = ∅` (so `A = B`) both gcds are `0`. -/
theorem erased_gcd_dvd {O : Finset ℕ} (hO : IsGapZeroUnion p.sigma S.M O) {m : ℕ} (S' : Setting m) {E' : Type*} [Field E'] [CharZero E']
    (p' : Point S' E') (hA' : IsErasedOf S.A O S'.A) (hB' : IsErasedOf S.B O S'.B) :
    p.sigma.gcd id ∣ p'.sigma.gcd id := by
  have hA : S.IsMember S.A := Or.inl rfl
  have hB : S.IsMember S.B := Or.inr rfl
  obtain ⟨-, hmin⟩ := erased_minors_eq p hO S'.A S'.B
    (erased_row_nonneg hA hA') (erased_col_nonneg hA hA') (erased_row_le hA hA')
    (erased_row_nonneg hB hB') (erased_col_nonneg hB hB') (erased_row_le hB hB')
    (erased_flagX hA hA') (erased_flagY hA hA') (erased_flagX hB hB') (erased_flagY hB hB')
  by_cases hs : p.sigma = ∅
  · -- `A = B`: the erased diagrams coincide and `Σ' = ∅`
    have hAB : S.A = S.B := by
      by_contra hne
      exact Finset.nonempty_iff_ne_empty.1 (p.sigma_nonempty_of_ne hne) hs
    have hcf : commonFlags S.A O = commonFlags S.B O := by rw [hAB]
    have hS' : S'.A = S'.B := by
      refine eq_of_flags_eq ?_ ?_
      · rw [hA'.1, hB'.1, hcf, hAB]
      · rw [hA'.2, hB'.2, hcf, hAB]
    have hsig : p'.sigma = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc] at hj
      obtain ⟨⟨hj1, -⟩, hj2⟩ := hj
      have hb : p'.beta = 1 := by
        unfold Point.beta
        rw [← hS']
        exact PowerSeries.mul_inv_cancel _ (p'.constantCoeff_ne_zero_U S'.A)
      rw [hb, PowerSeries.coeff_one, if_neg (by omega)] at hj2
      exact hj2 rfl
    rw [hs, hsig]
  have hg := gcd_pos p (Finset.nonempty_iff_ne_empty.2 hs)
  have hd : ∀ j ∈ p.sigma, p.sigma.gcd id ∣ j := fun j hj => Finset.gcd_dvd (f := id) hj
  have hM : S'.M = S.M := by
    have := erased_row_zero hA hA' S'.normalized_A
    have h3 := S'.A.largestLabel_pos
    have h2 := S'.normalized_A
    show span S'.A = S.M
    unfold span BetaDiagram.largestLabel at *
    omega
  refine (periodicMinor_eq_iff p' hg).1 ?_
  rw [hM]
  rw [← toPeriodic_minorOf (M := S.M) (d := p.sigma.gcd id) hd,
    ← toPeriodic_minorOf (M := S.M) (d := p.sigma.gcd id) hd, hmin]

/-- The numbers of common flags in a union `O` of gap-zero components agree. -/
theorem commonFlags_card_eq {O : Finset ℕ} (hO : IsGapZeroUnion p.sigma S.M O) :
    (commonFlags S.A O).card = (commonFlags S.B O).card := by
  have hA : S.IsMember S.A := Or.inl rfl
  have hB : S.IsMember S.B := Or.inr rfl
  obtain ⟨m, A', hEA, -, -, -, -, -⟩ := exists_erased_board hA O
  obtain ⟨m', B', hEB, -, -, -, -, -⟩ := exists_erased_board hB O
  exact (erased_minors_eq p hO A' B'
    (erased_row_nonneg hA hEA) (erased_col_nonneg hA hEA) (erased_row_le hA hEA)
    (erased_row_nonneg hB hEB) (erased_col_nonneg hB hEB) (erased_row_le hB hEB)
    (erased_flagX hA hEA) (erased_flagY hA hEA) (erased_flagX hB hEB) (erased_flagY hB hEB)).1

/-- On a union `O` of gap-zero components the four counts of the bit pairs
`(1_{Y_D}, 1 - 1_{X_D})` agree between the two diagrams: `(1,0)` is `X ∩ Y ∩ O`, `(1,1)` is
`(Y ∩ O) ∖ X`, `(0,0)` is `(X ∩ O) ∖ Y` and `(0,1)` is `O ∖ (X ∪ Y)`. -/
theorem four_counts_eq {O : Finset ℕ} (hO : IsGapZeroUnion p.sigma S.M O) :
    (flagX S.A ∩ flagY S.A ∩ O).card = (flagX S.B ∩ flagY S.B ∩ O).card ∧
    ((flagY S.A ∩ O) \ flagX S.A).card = ((flagY S.B ∩ O) \ flagX S.B).card ∧
    ((flagX S.A ∩ O) \ flagY S.A).card = ((flagX S.B ∩ O) \ flagY S.B).card ∧
    (O \ (flagX S.A ∪ flagY S.A)).card = (O \ (flagX S.B ∪ flagY S.B)).card := by
  classical
  obtain ⟨hX, hY⟩ := flag_counts_eq p hO
  have he := commonFlags_card_eq p hO
  unfold commonFlags at he
  have key : ∀ D : BetaDiagram (n + 1),
      ((flagY D ∩ O) \ flagX D).card + (flagX D ∩ flagY D ∩ O).card = (flagY D ∩ O).card ∧
      ((flagX D ∩ O) \ flagY D).card + (flagX D ∩ flagY D ∩ O).card = (flagX D ∩ O).card ∧
      (O \ (flagX D ∪ flagY D)).card + (flagX D ∩ O).card + (flagY D ∩ O).card =
        O.card + (flagX D ∩ flagY D ∩ O).card := by
    intro D
    have h1 := Finset.card_sdiff_add_card_inter (flagY D ∩ O) (flagX D)
    have h2 := Finset.card_sdiff_add_card_inter (flagX D ∩ O) (flagY D)
    have h3 := Finset.card_sdiff_add_card_inter O (flagX D ∪ flagY D)
    have h4 := Finset.card_union_add_card_inter (flagX D ∩ O) (flagY D ∩ O)
    have e1 : (flagY D ∩ O) ∩ flagX D = flagX D ∩ flagY D ∩ O := by
      ext x; simp only [Finset.mem_inter]; tauto
    have e2 : (flagX D ∩ O) ∩ flagY D = flagX D ∩ flagY D ∩ O := by
      ext x; simp only [Finset.mem_inter]; tauto
    have e3 : O ∩ (flagX D ∪ flagY D) = (flagX D ∩ O) ∪ (flagY D ∩ O) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    have e4 : (flagX D ∩ O) ∩ (flagY D ∩ O) = flagX D ∩ flagY D ∩ O := by
      ext x; simp only [Finset.mem_inter]; tauto
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    rw [e4] at h4
    refine ⟨h1, h2, ?_⟩
    omega
  obtain ⟨a1, a2, a3⟩ := key S.A
  obtain ⟨b1, b2, b3⟩ := key S.B
  refine ⟨he, ?_, ?_, ?_⟩ <;> omega

/-- The gap-zero component of the start `a`. -/
noncomputable def gapZeroComp (Sg : Finset ℕ) (M a : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.range (M + 1)).filter fun y => Quot.mk (joinRel Sg M 0) y = Quot.mk (joinRel Sg M 0) a

theorem isGapZeroUnion_comp (Sg : Finset ℕ) (M a : ℕ) :
    IsGapZeroUnion Sg M (gapZeroComp Sg M a) := by
  classical
  refine ⟨Finset.filter_subset _ _, fun y y' hy hy' h => ?_⟩
  unfold gapZeroComp
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, h1⟩; exact ⟨by omega, h.symm.trans h1⟩
  · rintro ⟨-, h1⟩; exact ⟨by omega, h.trans h1⟩

theorem erased_minors_eq' {O : Finset ℕ} (hO : IsGapZeroUnion p.sigma S.M O) {m m' : ℕ}
    (A' : BetaDiagram (m + 1)) (B' : BetaDiagram (m' + 1))
    (hEA : IsErasedOf S.A O A') (hEB : IsErasedOf S.B O B') :
    minorOf (genericL p.sigma S.M) A' = minorOf (genericL p.sigma S.M) B' := by
  have hA : S.IsMember S.A := Or.inl rfl
  have hB : S.IsMember S.B := Or.inr rfl
  exact (erased_minors_eq p hO A' B'
    (erased_row_nonneg hA hEA) (erased_col_nonneg hA hEA) (erased_row_le hA hEA)
    (erased_row_nonneg hB hEB) (erased_col_nonneg hB hEB) (erased_row_le hB hEB)
    (erased_flagX hA hEA) (erased_flagY hA hEA) (erased_flagX hB hEB) (erased_flagY hB hEB)).2

/-- `sc:componentwise-erasure`.  Let `O` be a union of components of the gap-zero graph of
`thm:finite-exchange`.  The first and fourth conjuncts hold for every set `O`
(`exists_erased_board_of_any`) and need no union hypothesis; the others use `hO`.  The literal case
`A = B` is included (`Σ = ∅`: the erased diagrams coincide and both gcds are `0`).  Erasing `J_D = X_D ∩ Y_D ∩ O` from
both lists of each diagram `D` gives a normalized connected board with the same span, area and
boundary heights; the erased minors agree in the generic causal alphabet; the four counts of
`(1_{Y_D}, 1 - 1_{X_D})` agree on each gap-zero component; the erased comparison is a setting, and
the inclusive gcd of any point of it is a multiple of `g`. -/
theorem componentwise_erasure {O : Finset ℕ}
    (hO : IsGapZeroUnion p.sigma S.M O) :
    (∀ D : BetaDiagram (n + 1), S.IsMember D → ∃ (m : ℕ) (D' : BetaDiagram (m + 1)),
      IsErasedOf D O D' ∧ D'.Connected ∧ D'.col (Fin.last m) = 0 ∧ span D' = span D ∧
        occupiedWeight D' = occupiedWeight D ∧ ∀ k, boundaryHeight D' k = boundaryHeight D k) ∧
    (commonFlags S.A O).card = (commonFlags S.B O).card ∧
    (∀ {m m' : ℕ} (A' : BetaDiagram (m + 1)) (B' : BetaDiagram (m' + 1)),
      IsErasedOf S.A O A' → IsErasedOf S.B O B' →
        minorOf (genericL p.sigma S.M) A' = minorOf (genericL p.sigma S.M) B') ∧
    (∀ a : ℕ,
      (flagX S.A ∩ flagY S.A ∩ gapZeroComp p.sigma S.M a).card =
          (flagX S.B ∩ flagY S.B ∩ gapZeroComp p.sigma S.M a).card ∧
      ((flagY S.A ∩ gapZeroComp p.sigma S.M a) \ flagX S.A).card =
          ((flagY S.B ∩ gapZeroComp p.sigma S.M a) \ flagX S.B).card ∧
      ((flagX S.A ∩ gapZeroComp p.sigma S.M a) \ flagY S.A).card =
          ((flagX S.B ∩ gapZeroComp p.sigma S.M a) \ flagY S.B).card ∧
      (gapZeroComp p.sigma S.M a \ (flagX S.A ∪ flagY S.A)).card =
          (gapZeroComp p.sigma S.M a \ (flagX S.B ∪ flagY S.B)).card) ∧
    (∃ (m : ℕ) (S' : Setting m), IsErasedOf S.A O S'.A ∧ IsErasedOf S.B O S'.B) ∧
    (∀ {m : ℕ} (S' : Setting m) {E' : Type*} [Field E'] [CharZero E'] (p' : Point S' E'),
      IsErasedOf S.A O S'.A → IsErasedOf S.B O S'.B →
        p.sigma.gcd id ∣ p'.sigma.gcd id) := by
  refine ⟨fun D hD => ?_, commonFlags_card_eq p hO,
    fun A' B' hEA hEB => erased_minors_eq' p hO A' B' hEA hEB,
    fun a => four_counts_eq p (isGapZeroUnion_comp _ _ a), exists_erased_setting p hO, ?_⟩
  swap
  · intro m S' E' _ _ p' hA' hB'
    exact erased_gcd_dvd p hO S' p' hA' hB'
  obtain ⟨m, D', hE, hC, hN, h0, hw, hh⟩ :=
    exists_erased_board_of_any hD.connected hD.normalized O
  refine ⟨m, D', hE, hC, hN, ?_, hw, hh⟩
  change D'.largestLabel.toNat = D.largestLabel.toNat
  unfold BetaDiagram.largestLabel
  rw [hN, h0, hD.normalized]

/-- `sc:componentwise-erasure` for a nonliteral comparison `A ≠ B` (the hypothesis is not needed:
see `componentwise_erasure`). -/
theorem componentwise_erasure_of_ne {O : Finset ℕ}
    (hO : IsGapZeroUnion p.sigma S.M O) :
    (∀ D : BetaDiagram (n + 1), S.IsMember D → ∃ (m : ℕ) (D' : BetaDiagram (m + 1)),
      IsErasedOf D O D' ∧ D'.Connected ∧ D'.col (Fin.last m) = 0 ∧ span D' = span D ∧
        occupiedWeight D' = occupiedWeight D ∧ ∀ k, boundaryHeight D' k = boundaryHeight D k) ∧
    (commonFlags S.A O).card = (commonFlags S.B O).card ∧
    (∀ {m m' : ℕ} (A' : BetaDiagram (m + 1)) (B' : BetaDiagram (m' + 1)),
      IsErasedOf S.A O A' → IsErasedOf S.B O B' →
        minorOf (genericL p.sigma S.M) A' = minorOf (genericL p.sigma S.M) B') ∧
    (∃ (m : ℕ) (S' : Setting m), IsErasedOf S.A O S'.A ∧ IsErasedOf S.B O S'.B) ∧
    (∀ {m : ℕ} (S' : Setting m) {E' : Type*} [Field E'] [CharZero E'] (p' : Point S' E'),
      IsErasedOf S.A O S'.A → IsErasedOf S.B O S'.B →
        p.sigma.gcd id ∣ p'.sigma.gcd id) := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := componentwise_erasure p hO
  exact ⟨h1, h2, h3, h5, h6⟩

end Main

end SkewCoframeRigidity.Periods
