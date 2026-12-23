/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/LiveCapAssembly.lean (dependency closure of the cell admission)
import SkewRestorationClock.LiveCapFlags
import SkewRestorationClock.LivePoleInventory

/-!
# The complete paired live residue and true cap recovery

A residue is a specialization of a regular numerator
of the physically cleared normalized inverse. Equality of the original paired
matrices is used before specialization, including every entry of the nonmatching
head. The polarizations with one and two live occurrences are kept separate.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationClock

open Polynomial

section Clearing

variable {L K : Type*} [Field L] [Field K]
variable {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))

/-- A single denominator regular at the selected root clears every entry of the
matrix after multiplication by the selected monic pole. -/
def HasClearedLiveMatrix (e : L[X] →+* K) (α : L) (Q : Mat K) (V : Mat L) : Prop :=
  ∃ (N : Mat (L[X])) (d : L[X]), d.eval α ≠ 0 ∧
    N.map e = e d • (e (X - C α) • Q) ∧
    N.map (evalRingHom α) = d.eval α • V

/-- A polynomial cleared numerator is a regular representative with denominator one. -/
theorem hasClearedLiveMatrix_of_exact (e : L[X] →+* K) (α : L) {Q : Mat K} {V : Mat L}
    (N : Mat (L[X])) (he : N.map e = e (X - C α) • Q)
    (hρ : N.map (evalRingHom α) = V) : HasClearedLiveMatrix e α Q V :=
  ⟨N, 1, by simp, by simpa only [map_one, one_smul] using he,
    by simpa only [eval_one, one_smul] using hρ⟩

/-- Add full cleared residues using the product of their regular denominators. -/
theorem cleared_live_matrix_add (e : L[X] →+* K) (α : L)
    {Q₁ Q₂ : Mat K} {V₁ V₂ : Mat L}
    (h₁ : HasClearedLiveMatrix e α Q₁ V₁) (h₂ : HasClearedLiveMatrix e α Q₂ V₂) :
    HasClearedLiveMatrix e α (Q₁ + Q₂) (V₁ + V₂) := by
  obtain ⟨N₁, d₁, hd₁, he₁, hρ₁⟩ := h₁
  obtain ⟨N₂, d₂, hd₂, he₂, hρ₂⟩ := h₂
  refine ⟨d₂ • N₁ + d₁ • N₂, d₁ * d₂, ?_, ?_, ?_⟩
  · rw [eval_mul]; exact mul_ne_zero hd₁ hd₂
  · ext i j
    have h₁' : e (N₁ i j) = e d₁ * (e (X - C α) * Q₁ i j) :=
      congrArg (fun M : Mat K => M i j) he₁
    have h₂' : e (N₂ i j) = e d₂ * (e (X - C α) * Q₂ i j) :=
      congrArg (fun M : Mat K => M i j) he₂
    change e (d₂ * N₁ i j + d₁ * N₂ i j) =
      e (d₁ * d₂) * (e (X - C α) * (Q₁ i j + Q₂ i j))
    simp only [map_add, map_mul, h₁', h₂']
    ring
  · ext i j
    have h₁' : (N₁ i j).eval α = d₁.eval α * V₁ i j :=
      congrArg (fun M : Mat L => M i j) hρ₁
    have h₂' : (N₂ i j).eval α = d₂.eval α * V₂ i j :=
      congrArg (fun M : Mat L => M i j) hρ₂
    change (d₂ * N₁ i j + d₁ * N₂ i j).eval α = (d₁ * d₂).eval α * (V₁ i j + V₂ i j)
    simp only [eval_add, eval_mul, h₁', h₂']
    ring

/-- A cleared matrix in the original field has a unique value at its pole. -/
theorem cleared_live_matrix_unique (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    {Q : Mat K} {V₁ V₂ : Mat L}
    (h₁ : HasClearedLiveMatrix e α Q V₁) (h₂ : HasClearedLiveMatrix e α Q V₂) : V₁ = V₂ := by
  obtain ⟨N₁, d₁, hd₁, he₁, hρ₁⟩ := h₁
  obtain ⟨N₂, d₂, hd₂, he₂, hρ₂⟩ := h₂
  ext i j
  have h₁' : e (N₁ i j) = e d₁ * (e (X - C α) * Q i j) :=
    congrArg (fun M : Mat K => M i j) he₁
  have h₂' : e (N₂ i j) = e d₂ * (e (X - C α) * Q i j) :=
    congrArg (fun M : Mat K => M i j) he₂
  have hs : d₂ * N₁ i j = d₁ * N₂ i j := he (by simp only [map_mul, h₁', h₂']; ring)
  have h₁'' : (N₁ i j).eval α = d₁.eval α * V₁ i j :=
    congrArg (fun M : Mat L => M i j) hρ₁
  have h₂'' : (N₂ i j).eval α = d₂.eval α * V₂ i j :=
    congrArg (fun M : Mat L => M i j) hρ₂
  have ht := congrArg (fun p : L[X] => p.eval α) hs
  simp only [eval_mul, h₁'', h₂''] at ht
  apply mul_left_cancel₀ (mul_ne_zero hd₁ hd₂)
  calc
    _ = d₂.eval α * (d₁.eval α * V₁ i j) := by ring
    _ = d₁.eval α * (d₂.eval α * V₂ i j) := ht
    _ = _ := by ring

/-- Specialize the complete original paired equality. No comparison of the separate
regular terms or gauges is made, and a vanishing corner alone is not used. -/
theorem paired_live_matrix_specialize (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    {F₁ F₂ H₁ H₂ : Mat K} {f₁ f₂ h₁ h₂ : Mat L}
    (hf₁ : HasClearedLiveMatrix e α F₁ f₁) (hf₂ : HasClearedLiveMatrix e α F₂ f₂)
    (hh₁ : HasClearedLiveMatrix e α H₁ h₁) (hh₂ : HasClearedLiveMatrix e α H₂ h₂)
    (hpair : F₁ + F₂ = H₁ + H₂) : f₁ + f₂ = h₁ + h₂ := by
  have hf := cleared_live_matrix_add e α hf₁ hf₂
  rw [hpair] at hf
  exact cleared_live_matrix_unique e he α hf (cleared_live_matrix_add e α hh₁ hh₂)

end Clearing

section RegularHead

variable {ι I C R K : Type*} [CommRing R] [Field K] [DecidableEq ι]
variable [Fintype I] [Fintype C]

/-- Mapping the retained inverse does not change either of its literal flag inclusions. -/
theorem live_cap_embedded_map (e : R →+* K)
    (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I R) :
    (embeddedNegativeInverse rows cols B).map e =
      embeddedNegativeInverse rows cols (B.map e) := by
  let Er : Matrix I ι R := (1 : Matrix ι ι R).submatrix rows id
  let Ec : Matrix C ι R := (1 : Matrix ι ι R).submatrix cols id
  have hr : Er.map e = (1 : Matrix ι ι K).submatrix rows id := by
    ext i j
    change e ((1 : Matrix ι ι R) (rows i) j) = (1 : Matrix ι ι K) (rows i) j
    by_cases h : rows i = j <;> simp [Matrix.one_apply, h]
  have hc : Ec.transpose.map e = ((1 : Matrix ι ι K).submatrix cols id).transpose := by
    ext i j
    change e ((1 : Matrix ι ι R) (cols j) i) = (1 : Matrix ι ι K) (cols j) i
    by_cases h : cols j = i <;> simp [Matrix.one_apply, h]
  change ((-(Ec.transpose * B * Er) : Matrix ι ι R)).map e = _
  rw [Matrix.map_neg e (map_neg e), Matrix.map_mul, Matrix.map_mul, hc, hr]
  rfl

private theorem embedded_smul (s : K) (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) :
    embeddedNegativeInverse rows cols (s • B) = s • embeddedNegativeInverse rows cols B := by
  let Er : Matrix I ι K := (1 : Matrix ι ι K).submatrix rows id
  let Ec : Matrix C ι K := (1 : Matrix ι ι K).submatrix cols id
  change -(Ec.transpose * (s • B) * Er) = s • -(Ec.transpose * B * Er)
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_neg]

end RegularHead

section OffPole

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))

/-- If the actual full head determinant remains nonzero at the selected root, the
whole normalized inverse is regular there. Its adjugate gives one common denominator
for every entry. Multiplying by the selected pole specializes the matrix to zero. -/
theorem regular_head_cleared_live_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (H : Mat (L[X])) (rows cols : I ↪ Fin (w + 1)) (g : (PowerSeries L[X])ˣ)
    (hdet : ((H.submatrix rows cols).det).eval α ≠ 0) :
    HasClearedLiveMatrix e α (normalizedInverse (liveGauge w e g)
      (embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹)) 0 := by
  let A := H.submatrix rows cols
  let d := A.det
  let δ : L[X] := X - C α
  let P := embeddedNegativeInverse rows cols A.adjugate
  let G := powerSeriesToeplitz w (g : PowerSeries L[X])
  let Gi := powerSeriesToeplitz w (↑g⁻¹ : PowerSeries L[X])
  have hde : e d ≠ 0 := (map_ne_zero_iff e he).2 (fun h => hdet (by simp [d, A, h]))
  have hadj : A.adjugate.map e = (A.map e).adjugate := e.map_adjugate A
  have hAe : (A.map e).det = e d := by
    change (e.mapMatrix A).det = e A.det
    exact (e.map_det A).symm
  have hP : P.map e = e d • embeddedNegativeInverse rows cols (A.map e)⁻¹ := by
    change (embeddedNegativeInverse rows cols A.adjugate).map e = _
    rw [live_cap_embedded_map, hadj]
    rw [Matrix.inv_def, Ring.inverse_eq_inv', hAe, embedded_smul, smul_smul,
      mul_inv_cancel₀ hde, one_smul]
  refine ⟨Gi * (δ • P) * G, d, hdet, ?_, ?_⟩
  · change (Gi * (δ • P) * G).map e = e d •
      (e δ • (Gi.map e * embeddedNegativeInverse rows cols (A.map e)⁻¹ * G.map e))
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_smul' e δ P (map_mul e), hP]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_comm (e δ) (e d)]
  · let ρ := evalRingHom α
    change (Gi * (δ • P) * G).map ρ = d.eval α • (0 : Mat L)
    have hz : ρ δ = 0 := by change (X - C α).eval α = 0; simp
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_smul' ρ δ P (map_mul ρ), hz,
      zero_smul, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- The entire normalized inverse of a connected spanning head at a distinct monic
pole contributes zero, not just zero in its top corner. -/
theorem distinct_head_cleared_live_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (hdistinct : α ≠ liveSchurRoot a rows cols B) (g : (PowerSeries L[X])ˣ) :
    HasClearedLiveMatrix e α (normalizedInverse (liveGauge w e g)
      (embeddedNegativeInverse rows cols
        (((affineHeadRaw w a).submatrix rows cols).map e)⁻¹)) 0 := by
  apply regular_head_cleared_live_matrix e he α
  intro h
  have ht := (affine_head_det_map_eq_zero_iff (evalRingHom α) a rows cols hr hc B hAB).mp h
  change (X - C (liveSchurRoot a rows cols B)).eval α = 0 at ht
  exact hdistinct (sub_eq_zero.mp (by simpa only [eval_sub, eval_X, eval_C] using ht))

private theorem affine_head_entry_constant (a : ℕ → L) (i j : Fin (w + 1))
    (h : i.val < w ∨ 0 < j.val) :
    affineHeadRaw w a i j = C (Shields.toeplitzLower a (w + 1) i j) := by
  by_cases hij : j.val ≤ i.val
  · have hi := i.isLt
    have hne : i.val - j.val ≠ w := by rcases h with h | h <;> omega
    simp [affineHeadRaw, hij, hne]
  · simp [affineHeadRaw, hij]

private theorem square_cut_det {I : Type*} [Fintype I] [DecidableEq I]
    {R : Type*} [CommRing R] (A : Matrix I I R) (u : I → ℕ) (c : ℕ)
    (hz : ∀ i j, u i < c → ¬ u j < c → A i j = 0) :
    A.det = (A.toSquareBlockProp (fun i => u i < c)).det *
      (A.toSquareBlockProp (fun i => ¬ u i < c)).det := by
  let E := cutFlagEquiv u c
  have hE : A.submatrix E E = Matrix.fromBlocks (A.toSquareBlockProp (fun i => u i < c))
      0 (A.toBlock (fun i => ¬ u i < c) (fun i => u i < c))
      (A.toSquareBlockProp (fun i => ¬ u i < c)) := by
    ext (i | i) (j | j)
    · rfl
    · exact hz i.val j.val i.property j.property
    · rfl
    · rfl
  rw [← Matrix.det_submatrix_equiv_self E, hE, Matrix.det_fromBlocks_zero₁₂]

private theorem nonspanning_head_det_constant {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℕ → L) (rows cols : I ↪ Fin (w + 1))
    (hnon : 0 ∉ Set.range cols ∨ Fin.last w ∉ Set.range rows ∨
      ∃ c, 0 < c ∧ c ≤ w ∧ HasSquareCutBefore (fun i => (rows i).val) (fun j => (cols j).val) c) :
    ((affineHeadRaw w a).submatrix rows cols).det =
      C (((Shields.toeplitzLower a (w + 1)).submatrix rows cols).det) := by
  let A := (affineHeadRaw w a).submatrix rows cols
  let B := (Shields.toeplitzLower a (w + 1)).submatrix rows cols
  let B' := (C : L →+* L[X]).mapMatrix B
  have he (i j : I) (h : (rows i).val < w ∨ 0 < (cols j).val) : A i j = B' i j :=
    affine_head_entry_constant a (rows i) (cols j) h
  have hB : B'.det = C B.det := ((C : L →+* L[X]).map_det B).symm
  change A.det = C B.det
  rw [← hB]
  rcases hnon with h | h | ⟨c, hc, hcw, hcut⟩
  · congr 1
    apply Matrix.ext
    intro i j
    exact he i j (Or.inr (Nat.pos_of_ne_zero (fun hz => h ⟨j, Fin.ext hz⟩)))
  · congr 1
    apply Matrix.ext
    intro i j
    have hi := (rows i).isLt
    by_cases hv : (rows i).val = w
    · exact False.elim (h ⟨i, Fin.ext hv⟩)
    · exact he i j (Or.inl (by omega))
  · let u := fun i => (rows i).val
    have hup (i j : I) (hi : u i < c) (hj : ¬ u j < c) :
        ¬ (cols j).val ≤ (rows i).val := by
      have hj' := (row_col_from_cut_iff hcut j).mp (Nat.le_of_not_gt hj)
      exact not_le_of_gt (lt_of_lt_of_le hi hj')
    rw [square_cut_det A u c (fun i j hi hj => by
      change affineHeadRaw w a (rows i) (cols j) = 0
      simp [affineHeadRaw, hup i j hi hj]),
      square_cut_det B' u c (fun i j hi hj => by
        change C (Shields.toeplitzLower a (w + 1) (rows i) (cols j)) = 0
        simp [hup i j hi hj])]
    have hLo : A.toSquareBlockProp (fun i => u i < c) =
        B'.toSquareBlockProp (fun i => u i < c) := by
      apply Matrix.ext
      intro i j
      exact he i.val j.val (Or.inl (i.property.trans_le hcw))
    have hHi : A.toSquareBlockProp (fun i => ¬ u i < c) =
        B'.toSquareBlockProp (fun i => ¬ u i < c) := by
      apply Matrix.ext
      intro i j
      have hj := (row_col_from_cut_iff hcut j.val).mp (Nat.le_of_not_gt j.property)
      exact he i.val j.val (Or.inr (hc.trans_le hj))
    rw [hLo, hHi]

/-- A nonspanning actual head has no full-matrix residue: its determinant is
independent of the top letter even when a split head retains both extremes. -/
theorem nonspanning_head_cleared_live_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (a : ℕ → L) (rows cols : I ↪ Fin (w + 1)) (g : (PowerSeries L[X])ˣ)
    (hnon : 0 ∉ Set.range cols ∨ Fin.last w ∉ Set.range rows ∨
      ∃ c, 0 < c ∧ c ≤ w ∧ HasSquareCutBefore (fun i => (rows i).val) (fun j => (cols j).val) c)
    (hdet : e ((affineHeadRaw w a).submatrix rows cols).det ≠ 0) :
    HasClearedLiveMatrix e α (normalizedInverse (liveGauge w e g)
      (embeddedNegativeInverse rows cols
        (((affineHeadRaw w a).submatrix rows cols).map e)⁻¹)) 0 := by
  apply regular_head_cleared_live_matrix e he α
  have hc := nonspanning_head_det_constant a rows cols hnon
  rw [hc, eval_C]
  intro h
  apply hdet
  rw [hc, h, map_zero, map_zero]

end OffPole

section MatchingHead

variable {L K : Type*} [Field L] [Field K] {w : ℕ}

/-- A matching physical head supplies the full signed tensor with its explicit
specialized creation factors. The source or mate gauge need not be native. -/
theorem matching_head_cleared_live_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (hroot : liveSchurRoot a rows cols B = α)
    (g : (PowerSeries L[X])ˣ) (hg : PowerSeries.constantCoeff (g : PowerSeries L[X]) = 1) :
    let H := affineHeadRaw w a
    let D := B.map (C : L →+* L[X])
    let ρ := evalRingHom α
    let r := PowerSeries.map ρ (windowSeries (placedAnchorOutput cols D
      (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ())))))
    let l := PowerSeries.map ρ (windowSeries (fun j => placedAnchorInput rows D
      (fun i => H (rows (Sum.inr ())) (cols (Sum.inl i))) j.rev))
    let u := PowerSeries.map ρ (↑g⁻¹ : PowerSeries L[X]) * r
    let v := l * PowerSeries.map ρ (g : PowerSeries L[X])
    HasClearedLiveMatrix e α (normalizedInverse (liveGauge w e g)
      (embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹))
      (-coframeTensor w u v) ∧ PowerSeries.constantCoeff u = 1 ∧
        PowerSeries.constantCoeff v = 1 ∧ u * v = r * l := by
  let H := affineHeadRaw w a
  let ρ := evalRingHom α
  obtain ⟨hAB', hχ⟩ := affine_head_data a rows cols hr hc B hAB
  have hdet : e (H.submatrix rows cols).det ≠ 0 := by
    intro h
    have hh := (affine_head_det_map_eq_zero_iff e a rows cols hr hc B hAB).mp h
    have hz := he (hh.trans (map_zero e).symm)
    have h1 := congrArg (fun p : L[X] => p.coeff 1) hz
    simp at h1
  have hres : ρ (H.submatrix rows cols).det = 0 := by
    apply (affine_head_det_map_eq_zero_iff ρ a rows cols hr hc B hAB).mpr
    change (X - C (liveSchurRoot a rows cols B)).eval α = 0
    simp [hroot]
  obtain ⟨M, hMe, hMρ, hu, hv, hprod⟩ := physical_anchor_normalized_residue w e ρ H rows cols
    hr hc (B.map (C : L →+* L[X])) hAB' g hg hdet hres
  dsimp only
  refine ⟨hasClearedLiveMatrix_of_exact e α M ?_ ?_, ?_, ?_, ?_⟩
  · exact hMe.trans (congrArg (fun x : L[X] => e x • normalizedInverse (liveGauge w e g)
      (embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹))
      (hχ.trans (congrArg (fun y => X - C y) hroot)))
  · simpa only [map_mul] using hMρ
  · simpa only [map_mul] using hu
  · simpa only [map_mul] using hv
  · simpa only [map_mul] using hprod

end MatchingHead

section TrueGauge

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))

/-- The actual creation solve commutes with raw evaluation on the same two flag lists. -/
theorem live_cap_creation_map {R I C : Type*} [CommRing R] [Fintype I] [Fintype C]
    (e : R →+* K) (H : Mat R) (rows : I ↪ Fin (w + 1)) (cols : C ↪ Fin (w + 1))
    (B : Matrix C I R) :
    e ∘ creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1) =
      creationColumn (embeddedNegativeInverse rows cols (B.map e)) (H.map e) (Pi.single 0 1) := by
  let eR : Fin (w + 1) → R := Pi.single 0 1
  let eK : Fin (w + 1) → K := Pi.single 0 1
  have h₀ : e ∘ eR = eK := by
    funext i
    by_cases hi : i = 0 <;> simp [eR, eK, hi]
  have hH : e ∘ (H *ᵥ eR) = H.map e *ᵥ eK := by
    funext i
    change e ((H *ᵥ eR) i) = _
    rw [RingHom.map_mulVec, h₀]
  funext i
  change e (eR i + (embeddedNegativeInverse rows cols B *ᵥ (H *ᵥ eR)) i) =
    eK i + (embeddedNegativeInverse rows cols (B.map e) *ᵥ (H.map e *ᵥ eK)) i
  rw [map_add, RingHom.map_mulVec, hH, live_cap_embedded_map]
  exact congrArg (fun x : K => x +
    (embeddedNegativeInverse rows cols (B.map e) *ᵥ (H.map e *ᵥ eK)) i) (congrFun h₀ i)

private theorem window_series_coeff_fin {S : Type*} [CommRing S]
    (v : Fin (w + 1) → S) (i : Fin (w + 1)) :
    PowerSeries.coeff i.val (windowSeries v) = v i :=
  congrFun (coframe_column_window_series v) i

/-- The affine true cap creation solve, on its actual true flag lists. Its coefficients
are polynomials in the sole transversal raw since its inverse is over the lower field. -/
noncomputable def liveCapPolynomialSeries (a : ℕ → L) {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) L) : PowerSeries L[X] :=
  windowSeries (creationColumn (embeddedNegativeInverse
    (capFlag rows) (capFlag cols) (B.map (C : L →+* L[X])))
    (affineHeadRaw w a) (Pi.single 0 1))

private theorem live_cap_polynomial_constant (a : ℕ → L) {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) L) (hz : 0 ∉ cols) :
    PowerSeries.constantCoeff (liveCapPolynomialSeries a B) = 1 := by
  let P := embeddedNegativeInverse (capFlag rows) (capFlag cols) (B.map (C : L →+* L[X]))
  let H := affineHeadRaw w a
  have he (j : ↥cols) :
      ((1 : Mat (L[X])).submatrix (capFlag cols) id).transpose 0 j = 0 := by
    apply Matrix.one_apply_ne
    intro hj
    change (j : Fin (w + 1)) = 0 at hj
    exact hz (hj ▸ j.property)
  have hp (j : Fin (w + 1)) : P 0 j = 0 := by
    change (-(((1 : Mat (L[X])).submatrix (capFlag cols) id).transpose * B.map C *
      (1 : Mat (L[X])).submatrix (capFlag rows) id)) 0 j = 0
    simp only [Matrix.neg_apply, Matrix.mul_apply, he, zero_mul, Finset.sum_const_zero, neg_zero]
  change PowerSeries.constantCoeff (windowSeries (creationColumn P H (Pi.single 0 1))) = 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change PowerSeries.coeff (0 : Fin (w + 1)).val
    (windowSeries (creationColumn P H (Pi.single 0 1))) = 1
  rw [window_series_coeff_fin]
  simp only [creationColumn, Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct, hp,
    zero_mul, Finset.sum_const_zero, add_zero]

/-- The polynomial gauge is a unit before evaluation, and hence at the selected root
as well. The reciprocal is built from the true constant coefficient one. -/
noncomputable def liveCapPolynomialGauge (a : ℕ → L) {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) L) (hz : 0 ∉ cols) : (PowerSeries L[X])ˣ :=
  normalizedSeriesUnit (liveCapPolynomialSeries a B) (live_cap_polynomial_constant a B hz)

/-- Evaluating the coefficients of the gauge gives the complete creation solve with
the evaluated actual raw matrix on the same flag lists. -/
theorem live_cap_gauge_coeff_map (e : L[X] →+* K) (a : ℕ → L)
    {rows cols : Finset (Fin (w + 1))} (B : Matrix (↥cols) (↥rows) L)
    (hz : 0 ∉ cols) (i : Fin (w + 1)) :
    PowerSeries.coeff i.val (PowerSeries.map e (liveCapPolynomialGauge a B hz : PowerSeries L[X])) =
      creationColumn (embeddedNegativeInverse (capFlag rows) (capFlag cols)
        ((B.map (C : L →+* L[X])).map e)) ((affineHeadRaw w a).map e) (Pi.single 0 1) i := by
  rw [PowerSeries.coeff_map]
  change e (PowerSeries.coeff i.val (windowSeries _)) = _
  rw [window_series_coeff_fin]
  exact congrFun (live_cap_creation_map e (affineHeadRaw w a) (capFlag rows) (capFlag cols)
    (B.map (C : L →+* L[X]))) i

/-- In the original field the regular gauge is exactly the existing physical
cap multiplier formed from the original true inverse. -/
theorem live_cap_gauge_map_physical (e : L[X] →+* K) (a : ℕ → L)
    {rows cols : Finset (Fin (w + 1))} (B : Matrix (↥cols) (↥rows) L) (hz : 0 ∉ cols) :
    liveGauge w e (liveCapPolynomialGauge a B hz) =
      physicalCapGauge ((affineHeadRaw w a).map e) (capFlag rows) (capFlag cols)
        ((B.map (C : L →+* L[X])).map e) (by
          rintro ⟨i, hi⟩
          change (i : Fin (w + 1)) = 0 at hi
          exact hz (hi ▸ i.property)) := by
  let g := creationColumn (embeddedNegativeInverse (capFlag rows) (capFlag cols)
    ((B.map (C : L →+* L[X])).map e)) ((affineHeadRaw w a).map e) (Pi.single 0 1)
  apply Units.ext
  change (powerSeriesToeplitz w (liveCapPolynomialGauge a B hz : PowerSeries L[X])).map e =
    Shields.toeplitzLower (columnCoefficients g) (w + 1)
  apply Matrix.ext
  intro i j
  change e (Shields.toeplitzLower (fun k =>
    PowerSeries.coeff k (liveCapPolynomialGauge a B hz : PowerSeries L[X])) (w + 1) i j) = _
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h, ite_eq_left h]
    let k : Fin (w + 1) := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hk : columnCoefficients g k.val = g k := by simp [columnCoefficients, k.isLt]
    exact (live_cap_gauge_coeff_map e a B hz k).trans hk.symm
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

end TrueGauge

section Polarization

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))

/-- A source cap that solves its native connected rows at the pole has the common
reference tensor. Only the inclusive coefficient window and the intrinsic product
are used, so the source cap need not be the same series away from the pole. -/
theorem native_live_reference_of_cap_eq (e : L[X] →+* K) (α : L)
    (F : Mat K) (g : (PowerSeries L)ˣ) (r l S : PowerSeries L)
    (hg : PowerSeries.trunc (w + 1) (g : PowerSeries L) = PowerSeries.trunc (w + 1) r)
    (hp : PowerSeries.trunc (w + 1) (r * l) = PowerSeries.trunc (w + 1) S)
    (h : HasClearedLiveMatrix e α F
      (-coframeTensor w ((↑g⁻¹ : PowerSeries L) * r) (l * (g : PowerSeries L)))) :
    HasClearedLiveMatrix e α F (-coframeTensor w 1 S) := by
  have hu : PowerSeries.trunc (w + 1) ((↑g⁻¹ : PowerSeries L) * r) =
      PowerSeries.trunc (w + 1) 1 := by
    have ht := congrArg (fun p : L[X] =>
      PowerSeries.trunc (w + 1) ((↑g⁻¹ : PowerSeries L) * (p : PowerSeries L))) hg
    simpa only [PowerSeries.trunc_mul_trunc, Units.inv_mul] using ht.symm
  have hv : PowerSeries.trunc (w + 1) (l * (g : PowerSeries L)) =
      PowerSeries.trunc (w + 1) S := by
    have ht := congrArg (fun p : L[X] =>
      PowerSeries.trunc (w + 1) ((p : PowerSeries L) * l)) hg
    rw [mul_comm l (g : PowerSeries L)]
    exact (by simpa only [PowerSeries.trunc_trunc_mul] using ht :
      PowerSeries.trunc (w + 1) ((g : PowerSeries L) * l) =
        PowerSeries.trunc (w + 1) (r * l)).trans hp
  have hn : coframeTensor w ((↑g⁻¹ : PowerSeries L) * r) (l * (g : PowerSeries L)) =
      coframeTensor w 1 S := by
    apply Matrix.ext
    intro i j
    have hi := congrArg (fun p : L[X] => p.coeff i.val) hu
    have hj := congrArg (fun p : L[X] => p.coeff j.rev.val) hv
    simp only [PowerSeries.coeff_trunc, ite_eq_left i.isLt] at hi
    simp only [PowerSeries.coeff_trunc, ite_eq_left j.rev.isLt] at hj
    simp only [coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn, hi, hj]
  rwa [hn] at h

/-- The two possible residue readings after actual pole allocation. Nonmatching
heads carry their full zero residue, and the two matching rows keep their own
individual intrinsic product rather than only its sum. -/
inductive LiveCapResidueBranch (e : L[X] →+* K) (α : L)
    (F : Mat K) (H : Bool → Mat K) (g : Bool → (PowerSeries L)ˣ)
    (r : Bool → PowerSeries L) (S : PowerSeries L) : Prop
  | one (σ : Bool) (v : PowerSeries L)
      (hF : HasClearedLiveMatrix e α F (-coframeTensor w 1 S))
      (hH : HasClearedLiveMatrix e α (H σ)
        (-coframeTensor w ((↑(g σ)⁻¹ : PowerSeries L) * r σ) v))
      (hZ : HasClearedLiveMatrix e α (H (!σ)) 0)
      (hv : PowerSeries.constantCoeff v = 1)
  | two (v₀ v₁ : PowerSeries L)
      (hF : HasClearedLiveMatrix e α F (-(coframeTensor w 1 S + coframeTensor w 1 S)))
      (h₀ : HasClearedLiveMatrix e α (H false)
        (-coframeTensor w ((↑(g false)⁻¹ : PowerSeries L) * r false) v₀))
      (h₁ : HasClearedLiveMatrix e α (H true)
        (-coframeTensor w ((↑(g true)⁻¹ : PowerSeries L) * r true) v₁))
      (hv₀ : PowerSeries.constantCoeff v₀ = 1) (hv₁ : PowerSeries.constantCoeff v₁ = 1)
      (hprod₀ : PowerSeries.trunc (w + 1) (((↑(g false)⁻¹ : PowerSeries L) * r false) * v₀) =
        PowerSeries.trunc (w + 1) S)
      (hprod₁ : PowerSeries.trunc (w + 1) (((↑(g true)⁻¹ : PowerSeries L) * r true) * v₁) =
        PowerSeries.trunc (w + 1) S)

private theorem normalized_output_constant (g : (PowerSeries L)ˣ) (r : PowerSeries L)
    (hg : PowerSeries.constantCoeff (g : PowerSeries L) = 1)
    (hr : PowerSeries.constantCoeff r = 1) :
    PowerSeries.constantCoeff ((↑g⁻¹ : PowerSeries L) * r) = 1 := by
  have hi : PowerSeries.constantCoeff (↑g⁻¹ : PowerSeries L) = 1 := by
    simpa only [map_mul, map_one, hg, mul_one] using
      congrArg (fun p : PowerSeries L => PowerSeries.constantCoeff p) (Units.inv_mul g)
  rw [map_mul, hi, hr, mul_one]

private theorem trunc_gauge_of_normalized_output (n : ℕ) (g : (PowerSeries L)ˣ)
    (r : PowerSeries L)
    (h : PowerSeries.trunc n ((↑g⁻¹ : PowerSeries L) * r) = PowerSeries.trunc n 1) :
    PowerSeries.trunc n (g : PowerSeries L) = PowerSeries.trunc n r := by
  have hh := congrArg (fun p : L[X] =>
    PowerSeries.trunc n ((g : PowerSeries L) * (p : PowerSeries L))) h
  simpa only [PowerSeries.trunc_mul_trunc, ← mul_assoc, Units.mul_inv, one_mul, mul_one] using
    hh.symm

variable [CharZero L]

/-- The original full paired sum recovers both cap gauges at the live pole. When
only one head matches, the other gauge is recovered using the *paired cap series
product*, not by treating the other head as a second live residue. -/
theorem live_gauges_of_original_pair (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (F : Mat K) (H : Bool → Mat K) (g : Bool → (PowerSeries L)ˣ)
    (r : Bool → PowerSeries L) (S : PowerSeries L)
    (hpair : F = H false + H true)
    (hg : ∀ σ, PowerSeries.constantCoeff (g σ : PowerSeries L) = 1)
    (hr : ∀ σ, PowerSeries.constantCoeff (r σ) = 1)
    (hS : PowerSeries.constantCoeff S = 1)
    (hcap : PowerSeries.trunc (w + 1) ((g false : PowerSeries L) * (g true : PowerSeries L)) =
      PowerSeries.trunc (w + 1) (r false * r true))
    (hres : LiveCapResidueBranch e α F H g r S) :
    ∀ σ, PowerSeries.trunc (w + 1) (g σ : PowerSeries L) =
      PowerSeries.trunc (w + 1) (r σ) := by
  cases hres with
  | one σ v hF hH hZ hv =>
    have hs : F = H σ + H (!σ) := by
      cases σ
      · exact hpair
      · exact hpair.trans (add_comm _ _)
    have h := cleared_live_matrix_add e α hH hZ
    rw [← hs, add_zero] at h
    have ht := cleared_live_matrix_unique e he α h hF
    have ht' : coframeTensor w ((↑(g σ)⁻¹ : PowerSeries L) * r σ) v =
        coframeTensor w 1 S := neg_injective ht
    have hl := (trunc_factors_of_normalized_coframe_tensor_eq w
      (normalized_output_constant (g σ) (r σ) (hg σ) (hr σ)) hv (map_one _) hS ht').1
    have hsame := trunc_gauge_of_normalized_output (w + 1) (g σ) (r σ) hl
    have hboth :
        PowerSeries.trunc (w + 1) (g false : PowerSeries L) = PowerSeries.trunc (w + 1) (r false) ∧
        PowerSeries.trunc (w + 1) (g true : PowerSeries L) =
          PowerSeries.trunc (w + 1) (r true) := by
      apply trunc_coframe_factors_eq (w + 1) (hr false) (hr true) hcap
      cases σ
      · exact Or.inl hsame
      · exact Or.inr hsame
    intro τ
    cases τ
    · exact hboth.1
    · exact hboth.2
  | two v₀ v₁ hF h₀ h₁ hv₀ hv₁ hprod₀ hprod₁ =>
    have h := cleared_live_matrix_add e α h₀ h₁
    rw [← hpair] at h
    have ht := cleared_live_matrix_unique e he α h hF
    have ht' : coframeTensor w ((↑(g false)⁻¹ : PowerSeries L) * r false) v₀ +
        coframeTensor w ((↑(g true)⁻¹ : PowerSeries L) * r true) v₁ =
          2 • coframeTensor w 1 S := by
      rw [two_smul]
      exact neg_injective (by simpa only [neg_add] using ht)
    have hp₀ : PowerSeries.trunc (w + 1) (((↑(g false)⁻¹ : PowerSeries L) * r false) * v₀) =
        PowerSeries.trunc (w + 1) (1 * S) := by rw [one_mul]; exact hprod₀
    have hp₁ : PowerSeries.trunc (w + 1) (((↑(g true)⁻¹ : PowerSeries L) * r true) * v₁) =
        PowerSeries.trunc (w + 1) (1 * S) := by rw [one_mul]; exact hprod₁
    obtain ⟨hzero, hone⟩ := trunc_factors_of_normalized_coframe_pair_eq_two w
      (normalized_output_constant (g false) (r false) (hg false) (hr false))
      (normalized_output_constant (g true) (r true) (hg true) (hr true)) hv₀ hv₁
      (map_one _) hS two_ne_zero ht' hp₀ hp₁
    intro τ
    cases τ
    · exact trunc_gauge_of_normalized_output (w + 1) (g false) (r false) hzero.1
    · exact trunc_gauge_of_normalized_output (w + 1) (g true) (r true) hone.1

end Polarization

section ActualCaps

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (span rowSet colSet)
open SkewAreaInduction (PhysicalCoframeField physicalCoframe physicalCoframeLetters
  physicalCoframe_coeff_zero)

local notation "Kphys" => PhysicalCoframeField
variable {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))
local notation "Low" => markedCapLowerField w
local notation "incl" => algebraMap Low Kphys

/-- The true cap gauge as a unit series at the selected physical pole. -/
noncomputable def liveCapGaugeResidue (α : Low) {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) Low) (hz : 0 ∉ cols) : (PowerSeries Low)ˣ :=
  Units.map (PowerSeries.map (evalRingHom α)).toMonoidHom
    (liveCapPolynomialGauge (livePhysicalLowerLetters w) B hz)

private theorem true_cap_raw_pole_map (α : Low) :
    (affineHeadRaw w (livePhysicalLowerLetters w)).map
      ((incl : Low →+* Kphys).comp (evalRingHom α)) =
      Shields.toeplitzLower (fun k => if k = w then (α : Kphys) else physicalCoframeLetters k)
        (w + 1) := by
  let H := affineHeadRaw w (livePhysicalLowerLetters w)
  let e := markedCapRawEval w
  let f := (incl : Low →+* Kphys).comp (evalRingHom α)
  have hconst (k : Low) : f (C k) = e (C k) := by
    change incl ((C k).eval α) = e (C k)
    rw [eval_C]
    exact (Polynomial.aeval_C (physicalCoframeLetters w) k).symm
  apply Matrix.ext
  intro i j
  change f (H i j) =
    Shields.toeplitzLower (fun k => if k = w then (α : Kphys) else physicalCoframeLetters k)
      (w + 1) i j
  by_cases h : j.val ≤ i.val
  · have hn := congrArg (fun M : Mat Kphys => M i j) (affine_head_raw_maps_to_physical w)
    change e (H i j) = Shields.toeplitzLower physicalCoframeLetters (w + 1) i j at hn
    change e (if j.val ≤ i.val then
      (if i.val - j.val = w then X else C (livePhysicalLowerLetters w (i.val - j.val)))
      else 0) = _ at hn
    change f (if j.val ≤ i.val then
      (if i.val - j.val = w then X else C (livePhysicalLowerLetters w (i.val - j.val)))
      else 0) = _
    rw [Shields.toeplitzLower_apply, ite_eq_left h, ite_eq_left h]
    rw [Shields.toeplitzLower_apply, ite_eq_left h, ite_eq_left h] at hn
    by_cases htop : i.val - j.val = w
    · rw [ite_eq_left htop, ite_eq_left htop]
      change incl (X.eval α) = incl α
      rw [eval_X]
    · rw [ite_eq_right htop, ite_eq_right htop]
      rw [ite_eq_right htop] at hn
      exact (hconst _).trans hn
  · change f (if j.val ≤ i.val then
      (if i.val - j.val = w then X else C (livePhysicalLowerLetters w (i.val - j.val)))
      else 0) = _
    rw [Shields.toeplitzLower_apply, ite_eq_right h, ite_eq_right h, map_zero]

/-- The actual cap restriction has no exterior input column, so its full fixed-unit
physical raw matrix on those flags is the embedding of the lower-raw matrix. -/
theorem live_cap_lower_raw_map {rows cols : Finset (Fin (w + 1))} (hz : 0 ∉ cols) :
    (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) =
      ((Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
        (capFlag rows) (capFlag cols)).map incl := by
  change (Shields.toeplitzLower physicalCoframeLetters (w + 1)).submatrix
    (capFlag rows) (capFlag cols) = _
  rw [← affine_head_raw_maps_to_physical]
  apply Matrix.ext
  intro i j
  change markedCapRawEval w (affineHeadRaw w (livePhysicalLowerLetters w)
    (capFlag rows i) (capFlag cols j)) =
      incl (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)
        (capFlag rows i) (capFlag cols j))
  have hj : 0 < (capFlag cols j).val := by
    apply Nat.pos_of_ne_zero
    intro h
    apply hz
    have hh : capFlag cols j = (0 : Fin (w + 1)) := Fin.ext h
    change (j : Fin (w + 1)) = 0 at hh
    exact hh ▸ j.property
  rw [affine_head_entry_constant _ _ _ (Or.inr hj)]
  exact Polynomial.aeval_C _ _

/-- A coefficient of the cap gauge evaluated at a particular affine physical pole is
the corresponding actual specialized creation coefficient. -/
theorem live_cap_residue_coeff {rows cols : Finset (Fin (w + 1))} (α : Low)
    (B : Matrix (↥cols) (↥rows) Low) (hz : 0 ∉ cols) (i : Fin (w + 1)) :
    incl (PowerSeries.coeff i.val (liveCapGaugeResidue α B hz : PowerSeries Low)) =
      liveCapCreationAtPole (α : Kphys) (B.map incl) i := by
  let f := (incl : Low →+* Kphys).comp (evalRingHom α)
  have h := live_cap_gauge_coeff_map f (livePhysicalLowerLetters w) B hz i
  rw [true_cap_raw_pole_map α] at h
  have hb : (B.map (C : Low →+* Low[X])).map f = B.map incl := by
    apply Matrix.ext
    intro j k
    change incl ((C (B j k)).eval α) = incl (B j k)
    rw [eval_C]
  rw [hb, PowerSeries.coeff_map] at h
  change incl (PowerSeries.coeff i.val
    (PowerSeries.map (evalRingHom α)
      (liveCapPolynomialGauge (livePhysicalLowerLetters w) B hz : PowerSeries Low[X]))) = _
  rw [PowerSeries.coeff_map]
  exact h

/-- The original paired head comparison and the original paired true-cap trace give
both literal true caps. The `rσ` are the actual connected coframes through the width;
`hcoframe` places them in the physical coefficient field. They are not cap coframes
by hypothesis; that equality is obtained from the paired residue branch. -/
theorem live_cap_assembly {r : ℕ} (hw : 0 < w)
    (D : Bool → BetaDiagram (r + 1)) (hD : ∀ σ, (D σ).Connected) (hwidth : ∀ σ, span (D σ) = w)
    (α : Low) (rows cols : Bool → Finset (Fin (w + 1)))
    (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) Low) (hz : ∀ σ, 0 ∉ cols σ)
    (hAB : ∀ σ, (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) * B σ = 1)
    (hBA : ∀ σ, B σ * (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) = 1)
    (R : Bool → PowerSeries Low) (S : PowerSeries Low)
    (hS : PowerSeries.constantCoeff S = 1)
    (hcoframe : ∀ σ (i : Fin (w + 1)), incl (PowerSeries.coeff i.val (R σ)) =
      (physicalCoframe (D σ)).coeff i.val)
    (hcap : PowerSeries.trunc (w + 1)
        ((liveCapGaugeResidue α (B false) (hz false) : PowerSeries Low) *
          (liveCapGaugeResidue α (B true) (hz true) : PowerSeries Low)) =
        PowerSeries.trunc (w + 1) (R false * R true))
    (F : Mat Kphys) (H : Bool → Mat Kphys) (hpair : F = H false + H true)
    (hres : LiveCapResidueBranch (markedCapRawEval w) α F H
      (fun σ => liveCapGaugeResidue α (B σ) (hz σ)) R S)
    (htrace : -Matrix.trace ((liveCapNormalized ((B false).map incl) (hz false) +
      liveCapNormalized ((B true).map incl) (hz true)) * rawBeforePole w) = ((r + r : ℕ) : Kphys)) :
    ∀ σ, (cols σ).map Fin.valEmbedding = colSet (D σ) ∧
      ∃ s ∈ insert w (rowSet (D σ)), s ∉ (rows σ).map Fin.valEmbedding ∧
        (rows σ).map Fin.valEmbedding = (insert w (rowSet (D σ))).erase s := by
  let g := fun σ => liveCapGaugeResidue α (B σ) (hz σ)
  have hg σ : PowerSeries.constantCoeff (g σ : PowerSeries Low) = 1 := by
    change PowerSeries.constantCoeff (PowerSeries.map (evalRingHom α)
      (liveCapPolynomialGauge (livePhysicalLowerLetters w) (B σ) (hz σ) :
        PowerSeries Low[X])) = 1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change (evalRingHom α) (PowerSeries.constantCoeff
      (liveCapPolynomialSeries (livePhysicalLowerLetters w) (B σ))) = 1
    rw [live_cap_polynomial_constant _ (B σ) (hz σ), map_one]
  have hr σ : PowerSeries.constantCoeff (R σ) = 1 := by
    apply (incl : Low →+* Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using hcoframe σ 0
  have ht := live_gauges_of_original_pair (markedCapRawEval w) (marked_cap_raw_eval_injective hw)
    α F H g R S hpair hg hr hS hcap hres
  apply live_cap_flags_of_pole_coframes D hD hwidth (α : Kphys) rows cols
    (fun σ => (B σ).map incl) hz ?_ ?_ ?_ htrace
  · intro σ
    rw [live_cap_lower_raw_map (hz σ), ← Matrix.map_mul, hAB σ]
    exact Matrix.map_one incl (map_zero incl) (map_one incl)
  · intro σ
    rw [live_cap_lower_raw_map (hz σ), ← Matrix.map_mul, hBA σ]
    exact Matrix.map_one incl (map_zero incl) (map_one incl)
  · intro σ
    funext i
    have h := congrArg (fun p : Low[X] => p.coeff i.val) (ht σ)
    simp only [PowerSeries.coeff_trunc, ite_eq_left i.isLt] at h
    rw [← live_cap_residue_coeff α (B σ) (hz σ) i]
    exact (congrArg incl h).trans (hcoframe σ i)

end ActualCaps

end SkewRestorationClock
