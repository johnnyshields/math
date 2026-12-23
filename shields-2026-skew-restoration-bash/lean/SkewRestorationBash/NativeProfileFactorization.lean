/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.NativeGridFactorization
import SkewRestorationBash.NativeProbeFlags

/-!
# Native module of an original retained profile

The geometric fixed/variable split is transferred to the exact original row
and column embeddings. The fixed-column solve is the literal row probe; its
regular inverse and that of the actual chart may be taken in the same residue.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing

private theorem fin_range_cast_iff {I : Type*} {d : ℕ} (f : I ↪ Fin d) (s : I → ℤ)
    (h : ∀ i, ((f i).val : ℤ) = s i) (x : Fin d) :
    x ∈ Set.range f ↔ (x.val : ℤ) ∈ Set.range s := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (h i).symm⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, Fin.ext ?_⟩
    exact_mod_cast (h i).trans hi

/-- The varying coefficients in a horizontal native cap are indexed by its
actual proper grid columns, not by a prescribed number of coarse flags. -/
def nativeProfileGrid {n d : ℕ} (cols : Fin n ↪ Fin (d + 1)) (p : ℕ) :
    {j : Fin n // p ∣ (cols j).val} ↪ Fin (d + 1) :=
  ⟨fun j => cols j.1, fun _ _ h => Subtype.ext (cols.injective h)⟩

/-- A native original cap has its directional grid module over any field of
its actual raw alphabet, provided the two actual proper inverses exist. The
baseline's native supports and local shifts are derived from the literal
row probe on this same closed span. -/
theorem original_native_profile_factorization {K : Type*} [CommRing K] {ω : MarkedInner}
    (hω : ω.IsLegal) (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m n r d : ℕ} (hm : 0 < m) (hspan : (d : ℤ) = (m : ℤ) * ω.period + ω.widthZ)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : NativeForwardWordReceipt ω P.cells m ω.widthZ 0)
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω m))
    (raw : ℕ → K) (rows cols : Fin n ↪ Fin (d + 1)) (rows₀ cols₀ : Fin r ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = P.xi i.succ)
    (hcols : ∀ i, ((cols i).val : ℤ) = P.zeta i.castSucc)
    (hrows₀ : ∀ i, ((rows₀ i).val : ℤ) = Q.xi i.succ)
    (hcols₀ : ∀ i, ((cols₀ i).val : ℤ) = Q.zeta i.castSucc)
    (B : Matrix (Fin n) (Fin n) K) (B₀ : Matrix (Fin r) (Fin r) K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    (hAB₀ : (Shields.toeplitzLower raw (d + 1)).submatrix rows₀ cols₀ * B₀ = 1)
    (hBA₀ : B₀ * (Shields.toeplitzLower raw (d + 1)).submatrix rows₀ cols₀ = 1) :
    let grid := nativeProfileGrid cols ω.period.toNat
    let H := Shields.toeplitzLower raw (d + 1)
    let g₀ := creationColumn (embeddedNegativeInverse rows₀ cols₀ B₀) H (Pi.single 0 1)
    let g := creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1)
    g = Shields.toeplitzLower (columnCoefficients g₀) (d + 1) *ᵥ
      gridQuotientColumn grid (g ∘ grid) := by
  let p := ω.period.toNat
  let grid := nativeProfileGrid cols p
  have hpcast : (p : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hdiv (k : ℕ) : p ∣ k ↔ (k : ℤ) % ω.period = 0 := by
    rw [← hpcast, ← Int.natCast_mod, Int.natCast_eq_zero, Nat.dvd_iff_mod_eq_zero]
  have hR := fin_range_cast_iff rows _ hrows
  have hC := fin_range_cast_iff cols _ hcols
  have hR₀ := fin_range_cast_iff rows₀ _ hrows₀
  have hC₀ := fin_range_cast_iff cols₀ _ hcols₀
  obtain ⟨hrowsPart, hcolsPart, hcolsNoGrid, hrowsShift, hcolsShift⟩ :=
    original_native_probe_flag_partition hω ha hw hp hm P Q hP hQ
  have hrow : Set.range rows₀ ⊆ Set.range rows := fun x hx =>
    (hR x).mpr (hrowsPart ((hR₀ x).mp hx))
  have hcol : Set.range cols = Set.range cols₀ ∪ Set.range grid := by
    ext x
    constructor
    · intro hx
      have he := (hC x).mp hx
      rw [hcolsPart] at he
      rcases he with h | h
      · exact Or.inl ((hC₀ x).mpr h)
      · have hxdiv := (hdiv x.val).mpr h.2
        obtain ⟨j, rfl⟩ := hx
        exact Or.inr ⟨⟨j, hxdiv⟩, rfl⟩
    · rintro (hx | hx)
      · apply (hC x).mpr
        rw [hcolsPart]
        exact Or.inl ((hC₀ x).mp hx)
      · obtain ⟨j, rfl⟩ := hx
        exact ⟨j.1, rfl⟩
  have hzero : (0 : Fin (d + 1)) ∉ Set.range cols := by
    rintro ⟨j, hj⟩
    have hz := hcols j
    rw [hj, Fin.val_zero, Nat.cast_zero] at hz
    have h := P.zeta_strictAnti (Fin.castSucc_lt_last j)
    rw [P.zeta_last] at h
    omega
  apply native_grid_factorization_of_shift_closed_flags raw rows cols rows₀ cols₀ grid B B₀
    hAB hAB₀ hBA₀ hrow hcol hzero p (fun j => j.2)
  · intro i hi
    exact hcolsNoGrid _ ((hC₀ (cols₀ i)).mp ⟨i, rfl⟩) ((hdiv _).mp hi)
  · intro i j hle
    obtain ⟨q, hq⟩ := j.2
    have hq' : ((grid j).val : ℤ) = (q : ℤ) * ω.period := by
      change ((cols j.1).val : ℤ) = _
      rw [hq, Nat.cast_mul, hpcast, mul_comm]
    let k : Fin (d + 1) := ⟨(rows₀ i).val - (grid j).val,
      (Nat.sub_le _ _).trans_lt (rows₀ i).isLt⟩
    have hk : (k.val : ℤ) = ((rows₀ i).val : ℤ) - (q : ℤ) * ω.period := by
      change (((rows₀ i).val - (grid j).val : ℕ) : ℤ) = _
      rw [Nat.cast_sub hle, hq']
    have hkm : k ∈ Set.range rows₀ := by
      apply (hR₀ k).mpr
      rw [hk]
      exact hrowsShift _ ((hR₀ (rows₀ i)).mp ⟨i, rfl⟩) q (by positivity)
        (by rw [← hk]; positivity)
    obtain ⟨l, hl⟩ := hkm
    exact ⟨l, congrArg Fin.val hl⟩
  · intro i j k hAdd
    obtain ⟨q, hq⟩ := j.2
    have hq' : ((grid j).val : ℤ) = (q : ℤ) * ω.period := by
      change ((cols j.1).val : ℤ) = _
      rw [hq, Nat.cast_mul, hpcast, mul_comm]
    have hk' : (k.val : ℤ) = ((cols₀ i).val : ℤ) + (q : ℤ) * ω.period := by
      rw [hAdd, Nat.cast_add, hq']
    have hkb : (k.val : ℤ) ≤ (d : ℤ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
    apply (hC₀ k).mpr
    rw [hk']
    exact hcolsShift _ ((hC₀ (cols₀ i)).mp ⟨i, rfl⟩) q (by positivity)
      (by rw [← hk', ← hspan]; exact hkb)

end SkewRestorationBash
