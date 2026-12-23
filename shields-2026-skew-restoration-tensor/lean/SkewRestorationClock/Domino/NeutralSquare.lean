/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/NeutralSquare.lean (neutral strip)
import SkewRestorationClock.Domino.DominoWords
import SkewRestorationClock.Domino.Cut
import SkewRestorationClock.Domino.Cyclic
import SkewRestorationClock.Operators.LogDet
import SkewRestorationClock.Operators.Selection

/-!
# The neutral phase square is the middle block of the finite proper square

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`: "at `t = 0` the selected square is the actual weak head and private interval with
their cut").

For a profile `P` of span `m ≥ 2p` whose closed word has height `1` at `p - 1` and at `2p - 1`, the
finite proper padded inverse `L_fin` is block lower triangular at these two cuts
(`padded_inverse_cut`).  Its middle block `L_mid(k, i) = L_fin(p + k, p + i)` is a padded inverse of
the Toeplitz block `M_t(i, k) = h_{i-k}` (the phase matrix of `𝓗` at `t = 0`) for the neutral phases
`(neutralC, neutralI)` (`midPaddedInverse`).  Hence the neutral phase square has a unit determinant
over `K⟦t⟧` and the padded inverse over `K⟦t⟧` exists (`exists_cyclic_paddedInverse`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset

variable {n : ℕ} (P : Profile n) {p : ℕ}

/-- The middle-block position `p + k`. -/
def posMid (hm : 2 * p ≤ Prof.span P) (k : Fin p) : Fin (Prof.span P + 1) :=
  ⟨p + k, by have := k.2; omega⟩

theorem mulMat_lower {m : ℕ} (g : PowerSeries LambdaField) (i c : Fin (m + 1)) (h : (i : ℕ) < c) :
    mulMat m g i c = 0 := by
  rw [mulMat_apply]
  exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)

/-- The Toeplitz block `M_t` of the phase matrix at `t = 0`. -/
noncomputable def toeplitzBlock (p : ℕ) : Matrix (Fin p) (Fin p) LambdaField :=
  (phaseMat p jtSeries).map (PowerSeries.constantCoeff)

theorem mulMat_posMid (hm : 2 * p ≤ Prof.span P) (i k : Fin p) :
    mulMat (Prof.span P) jtSeries (posMid P hm i) (posMid P hm k) = toeplitzBlock p i k := by
  rw [mulMat_apply]
  simp only [toeplitzBlock, Matrix.map_apply, posMid]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_phaseMat]
  by_cases h : (k : ℕ) ≤ i
  · have h1 : p + (k : ℕ) ≤ p + i := by omega
    have h2 : (k : ℕ) ≤ 0 * p + i := by omega
    simp only [h1, h2, ↓reduceIte]
    have e : p + (i : ℕ) - (p + k) = 0 * p + i - k := by omega
    rw [e]
  · have h1 : ¬ p + (k : ℕ) ≤ p + i := by omega
    have h2 : ¬ (k : ℕ) ≤ 0 * p + i := by omega
    simp only [h1, h2, ↓reduceIte]

theorem posMid_val (hm : 2 * p ≤ Prof.span P) (k : Fin p) : (posMid P hm k : ℕ) = p + k := rfl

theorem posMid_inj (hm : 2 * p ≤ Prof.span P) : Function.Injective (posMid P hm) := fun a b h => by
  have := congrArg Fin.val h
  simp only [posMid_val] at this
  exact Fin.ext (by omega)

/-- A sum over a set of seats supported on the middle block reindexes to the phases. -/
theorem sum_mid (hm : 2 * p ≤ Prof.span P) (S : Finset (Fin (Prof.span P + 1))) (T : Finset (Fin p))
    (hST : ∀ i0, posMid P hm i0 ∈ S ↔ i0 ∈ T) (f : Fin (Prof.span P + 1) → LambdaField)
    (hf : ∀ i ∈ S, f i ≠ 0 → p ≤ (i : ℕ) ∧ (i : ℕ) < 2 * p) :
    ∑ i ∈ S, f i = ∑ i0 ∈ T, f (posMid P hm i0) := by
  let emb : Fin p ↪ Fin (Prof.span P + 1) := ⟨posMid P hm, posMid_inj P hm⟩
  have h1 : ∑ i0 ∈ T, f (posMid P hm i0) = ∑ i ∈ T.map emb, f i := (Finset.sum_map T emb f).symm
  rw [h1]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    obtain ⟨i0, hi0, rfl⟩ := Finset.mem_map.mp hx
    exact (hST i0).mpr hi0
  · intro x hx hnx
    by_contra hne
    obtain ⟨h1, h2⟩ := hf x hx hne
    let i0 : Fin p := ⟨(x : ℕ) - p, by omega⟩
    have hxe : posMid P hm i0 = x := Fin.ext (by simp only [posMid_val, i0]; omega)
    apply hnx
    refine Finset.mem_map.mpr ⟨i0, (hST i0).mp (hxe ▸ hx), hxe⟩

theorem posMid_mem_Cf (hm : 2 * p ≤ Prof.span P) (k : Fin p) :
    posMid P hm k ∈ Finset.univ.image (Prof.properCol P) ↔ k ∈ neutralC P p := by
  rw [mem_properCol_iff]
  simp only [neutralC, Finset.mem_filter, Finset.mem_univ, true_and, posMid_val]
  constructor
  · exact fun h => h.1
  · intro h; refine ⟨h, fun e => ?_⟩
    have := congrArg Fin.val e; simp [posMid_val] at this; have := k.2; omega

theorem posMid_mem_If (hm : 2 * p ≤ Prof.span P) (k : Fin p) :
    posMid P hm k ∈ Finset.univ.image (Prof.properRow P) ↔ k ∈ neutralI P p := by
  rw [mem_properRow_iff]
  simp only [neutralI, Finset.mem_filter, Finset.mem_univ, true_and, posMid_val]
  constructor
  · exact fun h => h.1
  · intro h; refine ⟨h, fun e => ?_⟩
    have := congrArg Fin.val e; simp [posMid_val] at this; have := k.2; omega

/-- **The middle block of the finite padded inverse is a padded inverse of the Toeplitz block.** -/
theorem midPaddedInverse (hp : 0 < p) (hm : 2 * p ≤ Prof.span P)
    (h1 : heightB P.cells (p - 1) = 1) (h2 : heightB P.cells (2 * p - 1) = 1) :
    IsPaddedInverse (toeplitzBlock p)
      (Matrix.of fun k i => Prof.properPaddedInverse P (posMid P hm k) (posMid P hm i))
      (neutralC P p) (neutralI P p) := by
  have hLf := Prof.isPaddedInverse_properPaddedInverse P
  set Cf := Finset.univ.image (Prof.properCol P) with hCf
  set If := Finset.univ.image (Prof.properRow P) with hIf
  have cut1 := (cut_iff_heightB P (show p - 1 < Prof.span P by omega)).mpr h1
  have cut2 := (cut_iff_heightB P (show 2 * p - 1 < Prof.span P by omega)).mpr h2
  have z1 : ∀ c ∈ Cf, (c : ℕ) ≤ p - 1 → ∀ b ∈ If, p - 1 < (b : ℕ) →
      Prof.properPaddedInverse P c b = 0 :=
    fun c hc hcp b hb hbp => padded_inverse_cut hLf (mulMat_lower _) cut1 hc hcp hb hbp
  have z2 : ∀ c ∈ Cf, (c : ℕ) ≤ 2 * p - 1 → ∀ b ∈ If, 2 * p - 1 < (b : ℕ) →
      Prof.properPaddedInverse P c b = 0 :=
    fun c hc hcp b hb hbp => padded_inverse_cut hLf (mulMat_lower _) cut2 hc hcp hb hbp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk i
    have : posMid P hm k ∉ Cf := fun h => hk ((posMid_mem_Cf P hm k).mp h)
    exact hLf.row_eq_zero _ this _
  · intro k i hi
    have : posMid P hm i ∉ If := fun h => hi ((posMid_mem_If P hm i).mp h)
    exact hLf.col_eq_zero _ _ this
  · intro k hk k' hk'
    have hl := hLf.left (posMid P hm k) ((posMid_mem_Cf P hm k).mpr hk) (posMid P hm k')
      ((posMid_mem_Cf P hm k').mpr hk')
    rw [sum_mid P hm If (neutralI P p) (posMid_mem_If P hm) _ ?_] at hl
    · simp only [Matrix.of_apply, mulMat_posMid] at hl ⊢
      rw [hl]
      by_cases h : k = k'
      · subst h; simp
      · have hn : posMid P hm k ≠ posMid P hm k' := fun e => h (posMid_inj P hm e)
        simp [h, hn]
    · intro i hi hne
      by_contra hcon
      rcases Nat.lt_or_ge (i : ℕ) p with hlt | hge
      · apply hne
        rw [mulMat_lower _ i (posMid P hm k') (by simp [posMid_val]; omega), mul_zero]
      · have hge2 : 2 * p ≤ (i : ℕ) := by omega
        apply hne
        rw [z2 _ ((posMid_mem_Cf P hm k).mpr hk) (by simp [posMid_val]; have := k.2; omega) i hi
          (by omega), zero_mul]
  · intro i hi i' hi'
    have hr := hLf.right (posMid P hm i) ((posMid_mem_If P hm i).mpr hi) (posMid P hm i')
      ((posMid_mem_If P hm i').mpr hi')
    rw [sum_mid P hm Cf (neutralC P p) (posMid_mem_Cf P hm) _ ?_] at hr
    · simp only [Matrix.of_apply, mulMat_posMid] at hr ⊢
      rw [hr]
      by_cases h : i = i'
      · subst h; simp
      · have hn : posMid P hm i ≠ posMid P hm i' := fun e => h (posMid_inj P hm e)
        simp [h, hn]
    · intro c hc hne
      by_contra hcon
      rcases Nat.lt_or_ge (c : ℕ) p with hlt | hge
      · apply hne
        rw [z1 c hc (by omega) _ ((posMid_mem_If P hm i').mpr hi') (by simp [posMid_val]; omega),
          mul_zero]
      · have hlt2 : (posMid P hm i : ℕ) < c := by
          by_contra hh
          exact hcon ⟨hge, by simp [posMid_val] at hh; have := i.2; omega⟩
        apply hne
        rw [mulMat_lower _ _ c hlt2, zero_mul]

/-- The two selections of a padded inverse have the same size (trace of `L M` and `M L`). -/
theorem card_eq_of_paddedInverse {R : Type*} [CommRing R] [CharZero R] {m : Type*} [Fintype m]
    [DecidableEq m] {M L : Matrix m m R} {C I : Finset m} (h : IsPaddedInverse M L C I) :
    C.card = I.card := by
  have h1 : Matrix.trace (L * M) = (C.card : R) := by
    simp only [Matrix.trace, Matrix.diag_apply, h.flags_left]
    simp [Finset.sum_ite_mem]
  have h2 : Matrix.trace (M * L) = (I.card : R) := by
    simp only [Matrix.trace, Matrix.diag_apply, h.flags_right]
    simp [Finset.sum_ite_mem]
  rw [Matrix.trace_mul_comm] at h1
  exact_mod_cast h1.symm.trans h2

/-- **The neutral phase square is invertible over `K⟦t⟧`.**  The cyclic padded inverse of the
phase square for the neutral phases of a profile with cuts at `p - 1` and `2p - 1` exists. -/
theorem exists_cyclic_paddedInverse (hp : 0 < p) (hm : 2 * p ≤ Prof.span P)
    (h1 : heightB P.cells (p - 1) = 1) (h2 : heightB P.cells (2 * p - 1) = 1) :
    ∃ L : Matrix (Fin p) (Fin p) (PowerSeries LambdaField),
      IsPaddedInverse (phaseMat p jtSeries) L (neutralC P p) (neutralI P p) := by
  have hmid := midPaddedInverse P hp hm h1 h2
  have hcard := card_eq_of_paddedInverse hmid
  let e : (neutralC P p) ≃ (neutralI P p) := Finset.equivOfCardEq hcard
  have hdet := det_square_ne_zero hmid e
  have hmap : squareOf (toeplitzBlock p) e = (squareOf (phaseMat p jtSeries) e).map
      PowerSeries.constantCoeff := by
    ext a b; rfl
  have hdet' : PowerSeries.constantCoeff (squareOf (phaseMat p jtSeries) e).det ≠ 0 := by
    have := RingHom.map_det (PowerSeries.constantCoeff (R := LambdaField))
      (squareOf (phaseMat p jtSeries) e)
    rw [this]
    simpa [RingHom.mapMatrix_apply, ← hmap] using hdet
  have hunit : IsUnit (squareOf (phaseMat p jtSeries) e).det :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hdet')
  exact ⟨paddedInvR _ e, isPaddedInverse_paddedInvR _ e hunit⟩

end SkewRestorationClock.Domino
