/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Chronological.Shear

/-!
# From equal minors on the commutant to equal colored word counts

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`), the forward direction: if every supported shift is a multiple of
`d`, the odd and even blocks of a product of colored shears commute with the supported shifts,
so equal minors on such matrices (`eq:exchange-minors`) give equal target coordinates, and the
coefficient linear in each parameter of the shears is the colored word count.

`ExchangeInput` is the content of `eq:exchange-minors` used here: for every causal matrix over a
`ℚ`-algebra commuting with the supported shifts, the minors on the two flag pairs agree.
`colorCount_eq_of_exchange` is the forward direction of `thm:chronological-periods` from it.

**Differs from the paper's route.**  The paper continues the equality of target coordinates
polynomially from `P + t·1` to singular odd blocks `P`.  Here the parameters of the shears are
nilpotent (`a² = 0`) in an arbitrary `ℚ`-algebra and the product is followed by the shear `1 + e`
of all even hops, so the odd block is `1` plus a nilpotent matrix and has unit determinant; the
chronological coefficient is peeled letter by letter with dual numbers.  The factor `exp(D_e)`
is then removed by the bidegree of a complete history.

Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewParityWord Finset

variable {N r : ℕ}

/-- The content of `eq:exchange-minors` used by the forward direction: for every causal matrix
over a `ℚ`-algebra commuting with `S^j`, `j ∈ Sg`, the minors on the two flag pairs agree. -/
def ExchangeInput (A B : FlagPair N r) (Sg : Finset ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R] (L : Matrix (Fin (N + 1)) (Fin (N + 1)) R),
    (∀ x y, x < y → L x y = 0) →
    (∀ j ∈ Sg, L * contentShift N R ^ j = contentShift N R ^ j * L) →
    flagMinor A L = flagMinor B L

/-! ## The commutant is closed under the quotient `Q P⁻¹` -/

theorem inv_mul_comm {R : Type*} [CommRing R] {n : ℕ} (P S : Matrix (Fin n) (Fin n) R)
    (hP : IsUnit P.det) (h : P * S = S * P) : P⁻¹ * S = S * P⁻¹ := by
  calc P⁻¹ * S = P⁻¹ * S * (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    _ = P⁻¹ * (S * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = P⁻¹ * (P * S) * P⁻¹ := by rw [h]
    _ = S * P⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]

theorem ColorGood.quotient_lower {R : Type*} [CommRing R] {d : ℕ}
    {g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R} (hg : ColorGood d g)
    (hP : IsUnit (oddBlock g).det) (x y : Fin (N + 1)) (hxy : x < y) :
    (evenBlock g * (oddBlock g)⁻¹) x y = 0 := by
  have : Invertible (oddBlock g) := Matrix.invertibleOfIsUnitDet _ hP
  have hQ : (evenBlock g).BlockTriangular (OrderDual.toDual : Fin (N + 1) → (Fin (N + 1))ᵒᵈ) :=
    fun i j hij ↦ hg.evenBlock_lower i j hij
  have hP' : (oddBlock g).BlockTriangular (OrderDual.toDual : Fin (N + 1) → (Fin (N + 1))ᵒᵈ) :=
    fun i j hij ↦ hg.oddBlock_lower i j hij
  have := (hQ.mul (Matrix.blockTriangular_inv_of_blockTriangular hP')) (i := x) (j := y)
  exact this hxy

theorem ColorGood.quotient_comm {R : Type*} [CommRing R] {d : ℕ}
    {g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R} (hg : ColorGood d g)
    (hP : IsUnit (oddBlock g).det) (k : ℕ) :
    (evenBlock g * (oddBlock g)⁻¹) * contentShift N R ^ (d * k) =
      contentShift N R ^ (d * k) * (evenBlock g * (oddBlock g)⁻¹) := by
  have h1 : Commute (evenBlock g * (oddBlock g)⁻¹) (contentShift N R ^ d) := by
    unfold Commute SemiconjBy
    rw [Matrix.mul_assoc, inv_mul_comm _ _ hP hg.oddBlock_comm, ← Matrix.mul_assoc,
      hg.evenBlock_comm, Matrix.mul_assoc]
  rw [pow_mul]
  exact (h1.pow_right k).eq

/-- The minors on the two flag pairs agree on the quotient of the blocks of a `d`-good matrix
with invertible odd block, when `d` divides every supported shift. -/
theorem flagMinor_eq_of_colorGood {A B : FlagPair N r} {Sg : Finset ℕ} {d : ℕ}
    (hSg : ∀ j ∈ Sg, d ∣ j) (hex : ExchangeInput A B Sg) {R : Type} [CommRing R] [Algebra ℚ R]
    {g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R} (hg : ColorGood d g)
    (hP : IsUnit (oddBlock g).det) :
    flagMinor A (evenBlock g * (oddBlock g)⁻¹) = flagMinor B (evenBlock g * (oddBlock g)⁻¹) := by
  refine hex R _ (hg.quotient_lower hP) fun j hj ↦ ?_
  obtain ⟨k, rfl⟩ := hSg j hj
  exact hg.quotient_comm hP k

/-- Equal minors give equal target coordinates, up to the fixed signs. -/
theorem cmp_stT_sign_eq {A B : FlagPair N r} {Sg : Finset ℕ} {d : ℕ}
    (hSg : ∀ j ∈ Sg, d ∣ j) (hex : ExchangeInput A B Sg) {R : Type} [CommRing R] [Algebra ℚ R]
    {g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R} (hg : ColorGood d g)
    (hP : IsUnit (oddBlock g).det) :
    (B.eps : R) * cmp g A.stT (groundSt N) = (A.eps : R) * cmp g B.stT (groundSt N) := by
  rw [cmp_stT_eq A g hP, cmp_stT_eq B g hP, flagMinor_eq_of_colorGood hSg hex hg hP]
  ring

/-! ## Peeling the chronological coefficient -/

/-- `HypC d lam w`: the functional `lam` on coordinates vanishes on `[B] g v_G`, for every product
`g` of colored shears along the word `w` with nilpotent parameters (in any `ℚ`-algebra), followed
by the extra `e`-shear `1 + e`. -/
def HypC (d : ℕ) (lam : St N → ℤ) (w : List (Fin (2 * d))) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R] (l : List (Fin (2 * d) × R)),
    l.map Prod.fst = w → (∀ x ∈ l, x.2 * x.2 = 0) →
    ∑ S, (lam S : R) * cmp (shearProdC d l * (1 + slotE N R)) S (groundSt N) = 0

/-- The functional `lam` composed with the hop operator of a slot class. -/
def lamStepB (lam : St N → ℤ) (f : SlotClass) (S : St N) : ℤ :=
  ∑ S'', lam S'' * dopB (N := N) ℤ f S'' S

/-- Peeling the last letter: adjoining one more nilpotent parameter (the dual-number unit `ε`)
and taking the `ε`-coefficient moves the hop operator of the last color onto the functional. -/
theorem hypC_peel {d : ℕ} (lam : St N → ℤ) (w : List (Fin (2 * d))) (c : Fin (2 * d))
    (H : HypC d lam (w ++ [c])) : HypC d (lamStepB lam (colorClass d c)) w := by
  intro R _ _ l hl hn
  let Q := DualNumber R
  let φ : R →+* Q := algebraMap R Q
  have hε : (DualNumber.eps : Q) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  have h := H Q (l.map (fun x ↦ (x.1, φ x.2)) ++ [(c, DualNumber.eps)])
    (by simpa [List.map_map, Function.comp_def] using hl)
    (by
      intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨y, hy, rfl⟩ | rfl
      · simp only
        rw [← map_mul, hn y hy, map_zero]
      · exact hε)
  rw [shearProdC_append_singleton, ← shearProdC_map φ] at h
  set P := shearProdC (N := N) d l with hP
  have hE : (slotE N R).map φ = slotE N Q := slotOf_map φ Letter.O
  have hM : (shearC (N := N) d c (DualNumber.eps : Q) * P.map φ * (1 + slotE N Q)) =
      shearC d c (DualNumber.eps : Q) * ((P * (1 + slotE N R)).map φ) := by
    have h1 : (P * (1 + slotE N R)).map φ = P.map φ * (1 + slotE N Q) := by
      have := map_mul φ.mapMatrix P (1 + slotE N R)
      simp only [RingHom.mapMatrix_apply, map_add, map_one, hE] at this
      exact this
    rw [h1, mul_assoc]
  simp only at h
  rw [hM, cmp_mul] at h
  have hsh : cmp (shearC (N := N) d c (DualNumber.eps : Q)) =
      (1 + (DualNumber.eps : Q) • (dopB (N := N) R (colorClass d c)).map φ :
        Matrix (St N) (St N) Q) := by
    have := cmp_one_add_nil (N := N) (DualNumber.eps : Q) hε (slotHopB (N := N) (R := R)
      (colorClass d c))
    rw [← phi_slotHopB (N := N) (R := R) (colorClass d c)]
    unfold shearC hopC
    rw [← slotHopB_map φ]
    exact this
  rw [hsh, cmp_map] at h
  set CM := cmp (P * (1 + slotE N R)) with hCM
  set G := groundSt N
  have hmapmul : ((dopB (N := N) R (colorClass d c) * CM).map φ) =
      (dopB (N := N) R (colorClass d c)).map φ * CM.map φ := by
    have := map_mul φ.mapMatrix (dopB (N := N) R (colorClass d c)) CM
    simpa only [RingHom.mapMatrix_apply] using this
  have key : ∀ S : St N, ((1 + (DualNumber.eps : Q) • (dopB (N := N) R (colorClass d c)).map φ :
      Matrix (St N) (St N) Q) * CM.map φ) S G =
      φ (CM S G) + (DualNumber.eps : Q) * φ ((dopB (N := N) R (colorClass d c) * CM) S G) := by
    intro S
    simp [add_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply,
      Finset.mul_sum, mul_assoc, map_sum, map_mul, Matrix.one_apply, ite_mul,
      Finset.sum_add_distrib]
  simp only [key, mul_add, Finset.sum_add_distrib] at h
  have hA : ∑ x, (lam x : Q) * φ (CM x G) = φ (∑ x, (lam x : R) * CM x G) := by
    simp [map_sum, map_mul]
  have hB : ∑ x, (lam x : Q) * ((DualNumber.eps : Q) *
      φ ((dopB (N := N) R (colorClass d c) * CM) x G)) =
      (DualNumber.eps : Q) * φ (∑ x, (lam x : R) *
        (dopB (N := N) R (colorClass d c) * CM) x G) := by
    simp only [map_sum, map_mul, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hA, hB] at h
  have hsnd := congrArg TrivSqZeroExt.snd h
  have hφ : ∀ x : R, φ x = TrivSqZeroExt.inl x := fun x ↦ rfl
  simp only [hφ, DualNumber.eps] at hsnd
  rw [snd_aux] at hsnd
  have hD : ∀ S'' S : St N, ((dopB (N := N) ℤ (colorClass d c) S'' S : ℤ) : R) =
      dopB (N := N) R (colorClass d c) S'' S := by
    intro S'' S
    simp [dopB]
  have hsnd0 : ∑ x, (lam x : R) * (dopB (N := N) R (colorClass d c) * CM) x G = 0 := by
    simpa using hsnd
  rw [← hsnd0]
  simp only [lamStepB, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, hD]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- The coordinate vector `D_w exp(D_e) v_G` of a word of colors. -/
noncomputable def cwC (d : ℕ) (w : List (Fin (2 * d))) (S : St N) : ℚ :=
  (dprodB (N := N) ℚ (w.map (colorClass d)) * lMat N) S (groundSt N)

/-- A functional annihilating all shear coordinates annihilates `D_w exp(D_e) v_G`. -/
theorem hypC_to_vec {d : ℕ} (w : List (Fin (2 * d))) (lam : St N → ℤ) (H : HypC d lam w) :
    ∑ S, (lam S : ℚ) * cwC d w S = 0 := by
  induction w using List.reverseRecOn generalizing lam with
  | nil =>
    have := H ℚ [] rfl (by simp)
    simpa [shearProdC, dprodB, cwC, lMat] using this
  | append_singleton w c ih =>
    have h1 := ih _ (hypC_peel lam w c H)
    rw [← h1]
    have hD : ∀ S'' S : St N, ((dopB (N := N) ℤ (colorClass d c) S'' S : ℤ) : ℚ) =
        dopB (N := N) ℚ (colorClass d c) S'' S := by
      intro S'' S
      simp [dopB]
    have hp : dprodB (N := N) ℚ ((w ++ [c]).map (colorClass d)) =
        dopB ℚ (colorClass d c) * dprodB ℚ (w.map (colorClass d)) := by
      rw [List.map_append, dprodB_append]; simp [dprodB]
    have hC : ∀ S, cwC (N := N) d (w ++ [c]) S =
        ∑ T, dopB (N := N) ℚ (colorClass d c) S T * cwC d w T := by
      intro S
      unfold cwC
      rw [hp, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hC, lamStepB, Int.cast_sum, Int.cast_mul, hD, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- The hop operator of the parity letter is the hop operator of its slot class. -/
theorem dop_eq_dopB {R : Type*} [CommRing R] (c : Letter) :
    dop (N := N) R c = dopB R (letterClass c) := by
  ext S' S
  simp [dop, dopB, letterClass]

/-- At a target, `D_w exp(D_e) v_G` has the coordinate `C_B^{(d)}(w)` when the parity word of `w`
has the bidegree of a complete history (`eq:bidegree`): the terms with extra even hops at the
start do not occur. -/
theorem cwC_stT {d : ℕ} (F : FlagPair N r) (w : List (Fin (2 * d)))
    (hb : ((w.map (letterOfColor d)).count Letter.O : ℤ) -
      (w.map (letterOfColor d)).count Letter.E = N + 1 - r) :
    cwC d w F.stT = (colorCount d F w : ℚ) := by
  obtain ⟨K, hKpos, hK⟩ := lMat_eq N
  have hterm : ∀ j : ℕ, (dprodB (N := N) ℚ (w.map (colorClass d)) *
      dop (N := N) ℚ Letter.O ^ j) F.stT (groundSt N) =
      (histCountB (List.replicate j (letterClass Letter.O) ++ w.map (colorClass d))
        (ground N) F.target : ℚ) := by
    intro j
    rw [dop_eq_dopB, ← dprodB_replicate, ← dprodB_append, dprodB_apply]
    rfl
  unfold cwC
  rw [hK, Matrix.mul_sum, Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_apply, hterm, smul_eq_mul]
  rw [Finset.sum_eq_single 0]
  · simp [colorCount]
  · intro j _ hj
    have : histCountB (List.replicate j (letterClass Letter.O) ++ w.map (colorClass d))
        (ground N) F.target = 0 := by
      have hle : histCountB (List.replicate j (letterClass Letter.O) ++ w.map (colorClass d))
          (ground N) F.target ≤
          histCount (List.replicate j Letter.O ++ w.map (letterOfColor d)) (ground N) F.target := by
        rw [← histCountB_letter, List.map_append, List.map_replicate, List.map_map]
        refine histCountB_mono (List.rel_append (List.forall₂_same.2 ?_)
          (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
            (List.forall₂_same.2 fun i _ s hs ↦ colorClass_le_letterClass d i s hs)))) _ _
        intro f _ s hs
        exact hs
      have hz : histCount (List.replicate j Letter.O ++ w.map (letterOfColor d)) (ground N)
          F.target = 0 := by
        by_contra hne
        have hd := (F.bidegree _ hne).2
        simp only [List.count_append, List.count_replicate] at hd
        simp at hd
        omega
      omega
    simp [this]
  · intro h0; exact absurd (Finset.mem_range.2 hKpos) h0

/-- Equal minors on the commutant give the signed equality of target coordinates for every
product of colored shears. -/
theorem hypC_of_exchange {d : ℕ} {A B : FlagPair N r} {Sg : Finset ℕ} (hSg : ∀ j ∈ Sg, d ∣ j)
    (hex : ExchangeInput A B Sg) (w : List (Fin (2 * d))) : HypC d (lamFF A B) w := by
  intro R _ _ l hl hn
  set g := shearProdC (N := N) d l * (1 + slotE N R) with hg
  have hgood : ColorGood d g := (colorGood_shearProdC d l).mul (colorGood_one_add_slotE d)
  have hP : IsUnit (oddBlock g).det := isUnit_det_oddBlock d l hn
  have hid := cmp_stT_sign_eq hSg hex hgood hP
  have hsum : ∑ S, (lamFF A B S : R) * cmp g S (groundSt N) =
      (B.eps : R) * cmp g A.stT (groundSt N) - (A.eps : R) * cmp g B.stT (groundSt N) := by
    simp [lamFF, sub_mul, Finset.sum_sub_distrib]
  rw [hsum, hid, sub_self]

/-- **`thm:chronological-periods`, forward direction.**  If every supported shift is a multiple of
`d` and the minors agree on the commutant (`eq:exchange-minors`), the colored word counts of the
two flag pairs agree.

**Differs from the paper's route.**  The paper continues the equality of target coordinates
polynomially from `P + t·1` to singular odd blocks `P` and takes the coefficient linear in each
parameter of generic shears.  Here the parameters are nilpotent and the product of shears is
followed by the shear `1 + e` of all even hops, so the odd block is `1` plus a nilpotent matrix
and invertible; the coefficient is peeled one letter at a time and the extra factor is removed by
the bidegree of a complete history. -/
theorem colorCount_eq_of_exchange {d : ℕ} (hd : 0 < d) {A B : FlagPair N r} {Sg : Finset ℕ}
    (hSg : ∀ j ∈ Sg, d ∣ j) (hex : ExchangeInput A B Sg) (w : List (Fin (2 * d))) :
    colorCount d A w = colorCount d B w := by
  have key : ∀ w : List (Fin (2 * d)),
      (B.eps : ℚ) * (colorCount d A w : ℚ) = (A.eps : ℚ) * (colorCount d B w : ℚ) := by
    intro w
    by_cases hb : ((w.map (letterOfColor d)).count Letter.O : ℤ) -
        (w.map (letterOfColor d)).count Letter.E = N + 1 - r
    · have h0 := hypC_to_vec w (lamFF A B) (hypC_of_exchange hSg hex w)
      have hsum : ∑ S, ((lamFF A B S : ℤ) : ℚ) * cwC d w S =
          (B.eps : ℚ) * cwC d w A.stT - (A.eps : ℚ) * cwC d w B.stT := by
        simp [lamFF, sub_mul, Finset.sum_sub_distrib]
      rw [hsum, cwC_stT A w hb, cwC_stT B w hb] at h0
      linarith
    · have h1 : colorCount d A w = 0 := by
        by_contra hc
        exact hb (A.bidegree _ (by have := colorCount_le d A w; omega)).2
      have h2 : colorCount d B w = 0 := by
        by_contra hc
        exact hb (B.bidegree _ (by have := colorCount_le d B w; omega)).2
      simp [h1, h2]
  obtain ⟨w0, hw0⟩ := exists_colorCount_pos hd A
  have hpm : ∀ G : FlagPair N r, G.eps = 1 ∨ G.eps = -1 := fun G ↦ by
    unfold FlagPair.eps; exact neg_one_pow_eq_or ℤ _
  have k := key w
  have k0 := key w0
  have hc0 : (0 : ℚ) < (colorCount d A w0 : ℚ) := by exact_mod_cast hw0
  have hc1 : (0 : ℚ) ≤ (colorCount d B w0 : ℚ) := Nat.cast_nonneg _
  rcases hpm A with e | e <;> rcases hpm B with e' | e'
  · rw [e, e'] at k; simp only [Int.cast_one, one_mul, Nat.cast_inj] at k; exact_mod_cast k
  · rw [e, e'] at k0; simp at k0; linarith
  · rw [e, e'] at k0; simp at k0; linarith
  · rw [e, e'] at k
    simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_inj,
      Nat.cast_inj] at k
    exact_mod_cast k

end SkewCoframeRigidity.Chronological
