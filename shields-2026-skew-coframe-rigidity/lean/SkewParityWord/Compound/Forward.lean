/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Compound/Forward.lean (hop-history model for the chronological departure colors)
import Mathlib
import SkewParityWord.Intervals
import SkewParityWord.Compound.Phi
import SkewParityWord.Compound.Slot
import SkewParityWord.Compound.Hop
import SkewParityWord.Minor.Target

/-!
# From equal determinants to equal word counts

Formalizes `shields-2026-skew-parity-word.tex`, «Equality of the word counts and the
determinant» (`sec:equivalence`), the proof of `thm:parity` from `s_{X,Y} = s_{X',Y'}`: the two
target coordinates agree up to the fixed sign ratio for every product of shears, and the
chronological coefficient of a word is extracted.

**Differs from the paper's route.**  The paper takes a generic product of shears, adds an
independent `e`-shear so that `u(0) v(0) ≠ 0` holds on an open set, continues the signed equality
polynomially and sets the extra parameter to zero.  Here the parameters of the shears are
nilpotent (`a² = 0`) in an arbitrary `ℚ`-algebra, so `u(0) v(0)` is a unit with the extra
`e`-shear fixed at `1` and no continuation is needed; the chronological coefficient is extracted
by adjoining one new nilpotent parameter at a time (`hyp_peel`), using the dual numbers.  The
extra `e`-shear then contributes `exp(D_e)`, which the bidegree identity removes
(`cw_stT`).

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-- The `snd` coordinate of `a + ε b` in the dual numbers is `b`. -/
theorem snd_aux {R : Type} [CommRing R] (A B : R) :
    TrivSqZeroExt.snd ((TrivSqZeroExt.inl A : DualNumber R) +
      TrivSqZeroExt.inr 1 * TrivSqZeroExt.inl B) = B := by
  rw [TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_inr]
  simp

/-- `Hyp lam w`: the functional `lam` on coordinates vanishes on `[B] g v_G`, for every product `g`
of shears along the word `w` with nilpotent parameters (in any `ℚ`-algebra), followed by the
extra `e`-shear `1 + e`. -/
def Hyp (lam : St N → ℤ) (w : List Letter) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R] (l : List (Letter × R)),
    l.map Prod.fst = w → (∀ x ∈ l, x.2 * x.2 = 0) →
    ∑ S, (lam S : R) * cmp (shearProd (N := N) l * (1 + slotE N R)) S (groundSt N) = 0

/-- The functional `lam` composed with the hop operator of the letter `c`. -/
def lamStep (lam : St N → ℤ) (c : Letter) (S : St N) : ℤ :=
  ∑ S'', lam S'' * dop (N := N) ℤ c S'' S

/-- Peeling the last letter: adjoining one more nilpotent parameter (the dual-number unit `ε`)
and taking the `ε`-coefficient moves the hop operator of the last letter onto the functional. -/
theorem hyp_peel (lam : St N → ℤ) (w : List Letter) (c : Letter) (H : Hyp lam (w ++ [c])) :
    Hyp (lamStep lam c) w := by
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
  rw [shearProd_append_singleton, ← shearProd_map φ l] at h
  set P := shearProd (N := N) l with hP
  have hE : (slotE N R).map φ = slotE N Q := slotOf_map φ Letter.O
  have hM : (shear (N := N) c (DualNumber.eps : Q) * P.map φ * (1 + slotE N Q)) =
      shear c (DualNumber.eps : Q) * ((P * (1 + slotE N R)).map φ) := by
    have h1 : (P * (1 + slotE N R)).map φ = P.map φ * (1 + slotE N Q) := by
      have := map_mul φ.mapMatrix P (1 + slotE N R)
      simp only [RingHom.mapMatrix_apply, map_add, map_one, hE] at this
      exact this
    rw [h1, mul_assoc]
  simp only at h
  rw [hM, cmp_mul] at h
  have hsh : cmp (shear (N := N) c (DualNumber.eps : Q)) =
      (1 + (DualNumber.eps : Q) • (dop (N := N) R c).map φ : Matrix (St N) (St N) Q) := by
    have := cmp_one_add_nil (N := N) (DualNumber.eps : Q) hε (slotOf N R c)
    rw [← phi_slotOf (N := N) c]
    unfold shear
    rw [← slotOf_map φ c]
    exact this
  rw [hsh, cmp_map] at h
  set CM := cmp (P * (1 + slotE N R)) with hCM
  set G := groundSt N
  have hmapmul : ((dop (N := N) R c * CM).map φ) = (dop (N := N) R c).map φ * CM.map φ := by
    have := map_mul φ.mapMatrix (dop (N := N) R c) CM
    simpa only [RingHom.mapMatrix_apply] using this
  have key : ∀ S : St N, ((1 + (DualNumber.eps : Q) • (dop (N := N) R c).map φ :
      Matrix (St N) (St N) Q) * CM.map φ) S G =
      φ (CM S G) + (DualNumber.eps : Q) * φ ((dop (N := N) R c * CM) S G) := by
    intro S
    simp [add_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply,
      Finset.mul_sum, mul_assoc, map_sum, map_mul, Matrix.one_apply, ite_mul,
      Finset.sum_add_distrib]
  simp only [key, mul_add, Finset.sum_add_distrib] at h
  have hA : ∑ x, (lam x : Q) * φ (CM x G) = φ (∑ x, (lam x : R) * CM x G) := by
    simp [map_sum, map_mul]
  have hB : ∑ x, (lam x : Q) * ((DualNumber.eps : Q) * φ ((dop (N := N) R c * CM) x G)) =
      (DualNumber.eps : Q) * φ (∑ x, (lam x : R) * (dop (N := N) R c * CM) x G) := by
    simp only [map_sum, map_mul, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hA, hB] at h
  have hsnd := congrArg TrivSqZeroExt.snd h
  have hφ : ∀ x : R, φ x = TrivSqZeroExt.inl x := fun x ↦ rfl
  simp only [hφ, DualNumber.eps] at hsnd
  rw [snd_aux] at hsnd
  have hD : ∀ S'' S : St N, ((dop (N := N) ℤ c S'' S : ℤ) : R) = dop (N := N) R c S'' S := by
    intro S'' S
    simp [dop]
  have hsnd0 : ∑ x, (lam x : R) * (dop (N := N) R c * CM) x G = 0 := by
    simpa using hsnd
  rw [← hsnd0]
  simp only [lamStep, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, hD]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- The compound matrix of the extra `e`-shear `1 + e` over `ℚ`. -/
noncomputable def lMat (N : ℕ) : Matrix (St N) (St N) ℚ := cmp (1 + slotE N ℚ)

/-- The coordinate vector `D_w exp(D_e) v_G`. -/
noncomputable def cw (w : List Letter) (S : St N) : ℚ :=
  (dprod (N := N) ℚ w * lMat N) S (groundSt N)

/-- A functional annihilating all shear coordinates annihilates `D_w exp(D_e) v_G`. -/
theorem hyp_to_vec (w : List Letter) (lam : St N → ℤ) (H : Hyp lam w) :
    ∑ S, (lam S : ℚ) * cw w S = 0 := by
  induction w using List.reverseRecOn generalizing lam with
  | nil =>
    have := H ℚ [] rfl (by simp)
    simpa [shearProd, dprod, cw, lMat] using this
  | append_singleton w c ih =>
    have h1 := ih _ (hyp_peel lam w c H)
    rw [← h1]
    have hD : ∀ S'' S : St N, ((dop (N := N) ℤ c S'' S : ℤ) : ℚ) = dop (N := N) ℚ c S'' S := by
      intro S'' S
      simp [dop]
    have hp : dprod (N := N) ℚ (w ++ [c]) = dop ℚ c * dprod ℚ w := by
      rw [dprod_append]; simp [dprod]
    have hC : ∀ S, cw (N := N) (w ++ [c]) S = ∑ T, dop (N := N) ℚ c S T * cw w T := by
      intro S
      unfold cw
      rw [hp, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hC, lamStep, Int.cast_sum, Int.cast_mul, hD, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- A sum of nilpotent elements of a commutative ring is nilpotent. -/
theorem isNilpotent_list_sum {R : Type*} [CommRing R] (L : List R) (h : ∀ a ∈ L, IsNilpotent a) :
    IsNilpotent L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.sum_cons]
    exact Commute.isNilpotent_add (Commute.all _ _) (h a (by simp))
      (ih fun b hb ↦ h b (by simp [hb]))

/-- The entry `u(0) = 1 + ∑` of the first column is a unit for nilpotent parameters. -/
theorem isUnit_col_zero_of_nil {R : Type*} [CommRing R] (l : List (Letter × R))
    (hn : ∀ x ∈ l, x.2 * x.2 = 0) :
    IsUnit (1 + ((l.filter fun x ↦ x.1 = Letter.O).map Prod.snd).sum) := by
  have : IsNilpotent ((l.filter fun x ↦ x.1 = Letter.O).map Prod.snd).sum := by
    apply isNilpotent_list_sum
    intro a ha
    simp only [List.mem_map, List.mem_filter] at ha
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := ha
    exact ⟨2, by rw [pow_two]; exact hn x hx⟩
  exact this.isUnit_one_add
/-- Pulling `K_0` out of each row: `det (K_{x-y}) = K_0^r s_{X,Y}(K_1/K_0, K_2/K_0, …)`. -/
theorem det_kz_eq {R : Type*} [CommRing R] [Algebra ℚ R] (F : FlagPair N r) (K : ℕ → R)
    (hK0 : IsUnit (K 0)) :
    (Matrix.of fun i j : Fin r ↦ kz K ((F.x i : ℤ) - F.y j)).det =
      K 0 ^ r * MvPolynomial.aeval (fun d ↦ K d * ((hK0.unit⁻¹ : Rˣ) : R)) F.s := by
  set c : R := ((hK0.unit⁻¹ : Rˣ) : R) with hc
  have hKc : K 0 * c = 1 := by
    have := hK0.unit.mul_inv
    simp [hc]
  have hz : ∀ d : ℤ, kz K d = K 0 * MvPolynomial.aeval (fun d ↦ K d * c) (hh d) := by
    intro d
    unfold kz hh
    by_cases h1 : d < 0
    · simp [h1]
    · by_cases h2 : d = 0
      · subst h2; simp
      · simp only [h1, ↓reduceIte, h2, MvPolynomial.aeval_X]
        rw [mul_left_comm, hKc, mul_one]
  have hM : (Matrix.of fun i j : Fin r ↦ kz K ((F.x i : ℤ) - F.y j)) =
      K 0 • (((Matrix.of fun i j : Fin r ↦ hh ((F.x i : ℤ) - F.y j)).map
        (MvPolynomial.aeval (fun d ↦ K d * c) : Lam →ₐ[ℚ] R))) := by
    ext i j
    simp [hz]
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  congr 1
  unfold FlagPair.s
  rw [AlgHom.map_det]
  rfl


/-- The two target coordinates of `g v_G` agree up to the fixed sign ratio when `s_{X,Y} =
s_{X',Y'}` (`eq:minor`), for every `g` commuting with `z` with `u(0)` and `v(0)` units. -/
theorem generic_identity (F F' : FlagPair N r) (h : F.s = F'.s) {R : Type*} [CommRing R]
    [Algebra ℚ R] (g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R)
    (hg : g * slotZ N R = slotZ N R * g) (hu : IsUnit (col0 g 1)) (hv : IsUnit (col0 g 0)) :
    (F'.eps : R) * cmp g F.stT (groundSt N) = (F.eps : R) * cmp g F'.stT (groundSt N) := by
  obtain ⟨K, hK⟩ := exists_series_quotient (fun i ↦ col0 g (2 * i + 1))
    (fun i ↦ col0 g (2 * i)) (by simpa using hu)
  have hK' : ∀ d ≤ N, ∑ i ∈ range (d + 1), col0 g (2 * i + 1) * K (d - i) = col0 g (2 * d) :=
    fun d _ ↦ hK d
  have hK0 : IsUnit (K 0) := by
    have h0 := hK 0
    simp only [zero_add, Finset.sum_range_one, mul_zero, Nat.sub_zero] at h0
    have h1 : IsUnit (col0 g 1 * K 0) := by rw [h0]; exact hv
    exact isUnit_of_mul_isUnit_right h1
  rw [eq_minor_cmp F g hg K hK', eq_minor_cmp F' g hg K hK', det_kz_eq F K hK0,
    det_kz_eq F' K hK0, h]
  ring

theorem col0_one_zero {R : Type*} [CommRing R] (g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    col0 g 1 = g ⟨1, by simp only [nSlots]; omega⟩ ⟨0, by simp only [nSlots]; omega⟩ ∧
    col0 g 0 = g ⟨0, by simp only [nSlots]; omega⟩ ⟨0, by simp only [nSlots]; omega⟩ := by
  constructor <;> simp [col0, nSlots]

/-- The functional `ε(F') [F.stT] - ε(F) [F'.stT]` on coordinate vectors. -/
noncomputable def lamFF (F F' : FlagPair N r) (S : St N) : ℤ :=
  F'.eps * (if S = F.stT then 1 else 0) - F.eps * (if S = F'.stT then 1 else 0)

/-- Equal determinants give the signed equality of target coordinates, for every shear
product. -/
theorem hyp_of_eq (F F' : FlagPair N r) (h : F.s = F'.s) (w : List Letter) :
    Hyp (lamFF F F') w := by
  intro R _ _ l hl hn
  set g := shearProd (N := N) l * (1 + slotE N R) with hg
  have hZ : g * slotZ N R = slotZ N R * g := by
    have h1 : (1 + slotE N R) * slotZ N R = slotZ N R * (1 + slotE N R) := by
      rw [add_mul, mul_add, one_mul, mul_one, slotE_mul_slotZ]
    rw [hg, mul_assoc, h1, ← mul_assoc, shearProd_mul_slotZ, mul_assoc]
  obtain ⟨h1, h2⟩ := shearProd_mul_col_zero (N := N) l
  have hv : IsUnit (col0 g 0) := by rw [(col0_one_zero g).2, hg, h1]; exact isUnit_one
  have hu : IsUnit (col0 g 1) := by
    rw [(col0_one_zero g).1, hg, h2]; exact isUnit_col_zero_of_nil l hn
  have hid := generic_identity F F' h g hZ hu hv
  have hsum : ∑ S, (lamFF F F' S : R) * cmp g S (groundSt N) =
      (F'.eps : R) * cmp g F.stT (groundSt N) - (F.eps : R) * cmp g F'.stT (groundSt N) := by
    simp [lamFF, sub_mul, Finset.sum_sub_distrib]
  rw [hsum, hid, sub_self]

/-- The compound matrix of `1 + e` is a finite exponential sum in the hop operator `D_e`. -/
theorem lMat_eq (N : ℕ) : ∃ K : ℕ, 0 < K ∧
    lMat N = ∑ j ∈ Finset.range K, ((j.factorial : ℚ)⁻¹) • dop (N := N) ℚ Letter.O ^ j := by
  obtain ⟨K, hK⟩ := cmp_one_add_of_sq_zero (N := N) (slotE N ℚ) slotE_mul_slotE
  rw [show phi (slotE N ℚ) = dop (N := N) ℚ Letter.O from
    phi_slotOf (N := N) (R := ℚ) Letter.O] at hK
  refine ⟨K, ?_, hK⟩
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · exfalso
    subst h0
    have h1 : lMat N * cmp (1 - slotE N ℚ) = 1 := by
      rw [lMat, ← cmp_mul]
      have : (1 + slotE N ℚ) * (1 - slotE N ℚ) = 1 := by
        have h2 : (1 + slotE N ℚ) * (1 - slotE N ℚ) = 1 - slotE N ℚ * slotE N ℚ := by
          noncomm_ring
        rw [h2, slotE_mul_slotE, sub_zero]
      rw [this, cmp_one]
    have hz : lMat N = 0 := by
      rw [lMat]; exact hK
    rw [hz, zero_mul] at h1
    have h3 := congrFun (congrFun h1 (groundSt N)) (groundSt N)
    simp at h3
  · exact h0

/-- At a target, `D_w exp(D_e) v_G` has the coordinate `C_B(w)` when `w` has the bidegree of a
complete history (`eq:bidegree`): the terms with extra `O` hops at the start do not occur. -/
theorem cw_stT (F : FlagPair N r) (w : List Letter)
    (hb : (w.count Letter.O : ℤ) - w.count Letter.E = N + 1 - r) :
    cw w F.stT = (F.C w : ℚ) := by
  obtain ⟨K, hKpos, hK⟩ := lMat_eq N
  have hterm : ∀ j : ℕ, (dprod (N := N) ℚ w * dop (N := N) ℚ Letter.O ^ j) F.stT (groundSt N) =
      (histCount (List.replicate j Letter.O ++ w) (ground N) F.target : ℚ) := by
    intro j
    rw [← dprod_replicate, ← dprod_append, dprod_apply]
    rfl
  unfold cw
  rw [hK, Matrix.mul_sum, Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_apply, hterm, smul_eq_mul]
  rw [Finset.sum_eq_single 0]
  · simp [FlagPair.C]
  · intro j _ hj
    have : histCount (List.replicate j Letter.O ++ w) (ground N) F.target = 0 := by
      by_contra hne
      have hd := (F.bidegree (List.replicate j Letter.O ++ w) hne).2
      simp only [List.count_append, List.count_replicate] at hd
      simp at hd
      omega
    simp [this]
  · intro h0; exact absurd (Finset.mem_range.2 hKpos) h0

/-- `thm:parity`, forward direction, in a common frame with the same native row count. -/
theorem parity_forward (F F' : FlagPair N r) (h : F.s = F'.s) (w : List Letter) :
    F.C w = F'.C w := by
  have key : ∀ w, (F'.eps : ℚ) * (F.C w : ℚ) = (F.eps : ℚ) * (F'.C w : ℚ) := by
    intro w
    by_cases hb : (w.count Letter.O : ℤ) - w.count Letter.E = N + 1 - r
    · have h0 := hyp_to_vec w (lamFF F F') (hyp_of_eq F F' h w)
      have hsum : ∑ S, ((lamFF F F' S : ℤ) : ℚ) * cw w S =
          (F'.eps : ℚ) * cw w F.stT - (F.eps : ℚ) * cw w F'.stT := by
        simp [lamFF, sub_mul, Finset.sum_sub_distrib]
      rw [hsum, cw_stT F w hb, cw_stT F' w hb] at h0
      linarith
    · have h1 : F.C w = 0 := by
        by_contra hc; exact hb (F.bidegree w hc).2
      have h2 : F'.C w = 0 := by
        by_contra hc; exact hb (F'.bidegree w hc).2
      simp [h1, h2]
  obtain ⟨w0, hw0⟩ := F.exists_hist
  have hpm : ∀ G : FlagPair N r, G.eps = 1 ∨ G.eps = -1 := fun G ↦ by
    unfold FlagPair.eps; exact neg_one_pow_eq_or ℤ _
  have k := key w
  have k0 := key w0
  have hc0 : (0 : ℚ) < (F.C w0 : ℚ) := by exact_mod_cast hw0
  have hc1 : (0 : ℚ) ≤ (F'.C w0 : ℚ) := Nat.cast_nonneg _
  rcases hpm F with e | e <;> rcases hpm F' with e' | e'
  · rw [e, e'] at k; simp only [Int.cast_one, one_mul, Nat.cast_inj] at k; exact_mod_cast k
  · rw [e, e'] at k0; simp at k0; linarith
  · rw [e, e'] at k0; simp at k0; linarith
  · rw [e, e'] at k
    simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_inj,
      Nat.cast_inj] at k
    exact_mod_cast k

end SkewParityWord
