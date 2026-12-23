/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ProbeQuotient
import SkewRestorationBash.ProfileSolution
import SkewRestorationBash.Exit.MultipleChildWindow

/-!
# The individual quotient of the coframe of an embedded profile against the native probe

For an embedded profile (the link, a cap, or any profile with a two-sided residue inverse of its
proper minor) whose retained columns below `M p` lie on the grid or at the residues `C`, and whose rows
`j p + i` (`i ∈ I`) are retained in each period `j < M`, the coframe `g` solves the directional
equations of the first window.  Against any other solution `g₀` of the same equations with
`g₀ 0 = 1` (the native row probe) it is `g n = ∑_k U_k g₀(n - k p)` below `M p`: the quotient
`U(z^p)` is a series in `z^p`.  The `U_k` are the unknown grid coefficients; their rationality over
the coarse field is a separate input.
-/

namespace SkewRestorationBash

open scoped Matrix

open SkewGluing SkewCornerDescent.Matrix

/-- **The grid quotient of an embedded profile's coframe against the probe.** -/
theorem profile_probe_quotient {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {n : ℕ} (Q : CornerGluing.Profile n)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c ((Q.topVar : ℕ) + 1)).submatrix
      ((Fin.succEmb n).trans (residueProbeRows Q)) (Fin.castSuccEmb.trans (residueProbeCols Q)) * B = 1)
    {p : ℕ} {I C : Finset ℕ} {M : ℕ} (hp : 0 < p) (hI : ∀ i ∈ I, i < p)
    (hC : ∀ c' ∈ C, 1 ≤ c' ∧ c' < p) (hM : 0 < M) (hMp : M * p ≤ (Q.topVar : ℕ) + 1)
    (hA : PeriodicModule.Invertible' I C (residuePhysicalLetters c))
    (hcol : ∀ k : Fin ((Q.topVar : ℕ) + 1),
      k ∈ Set.range (Fin.castSuccEmb.trans (residueProbeCols Q)) → k.val < M * p →
        k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow : ∀ j, j < M → ∀ i ∈ I, ∃ r : Fin n,
      (((Fin.succEmb n).trans (residueProbeRows Q)) r).val = j * p + i)
    {g₀ : ℕ → OtherField c.top}
    (hg₀ : PeriodicModule.IsSolution p I C (residuePhysicalLetters c) M g₀) (h0 : g₀ 0 = 1) :
    let g := columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans (residueProbeRows Q))
        (Fin.castSuccEmb.trans (residueProbeCols Q)) B)
      (Shields.toeplitzLower (residuePhysicalLetters c) ((Q.topVar : ℕ) + 1))
      (Pi.single 0 1))
    PeriodicModule.IsSolution p I C (residuePhysicalLetters c) M g ∧
      ∃ U : ℕ → OtherField c.top, U 0 = g 0 ∧ ∀ k, k < M * p →
        g k = ∑ j ∈ Finset.range M, U j * PeriodicModule.shiftSeq (j * p) g₀ k := by
  intro g
  have hsol : PeriodicModule.IsSolution p I C (residuePhysicalLetters c) M g :=
    PeriodicModule.profile_isSolution (residuePhysicalLetters c)
      ((Fin.succEmb n).trans (residueProbeRows Q)) (Fin.castSuccEmb.trans (residueProbeCols Q)) B
      hAB hMp hI hcol hrow
  exact ⟨hsol, PeriodicModule.solution_eq_probe_conv hp hI hC hA hM hsol hg₀ h0⟩

section Conv

variable {K : Type*} [Field K]

/-- A series in `z^p` extended by zero off the grid. -/
def gridSeries (p : ℕ) (U : ℕ → K) (n : ℕ) : K := if p ∣ n then U (n / p) else 0

theorem gridSeries_supported (p : ℕ) (U : ℕ → K) : NativeGridSupported p (gridSeries p U) := by
  intro k hk
  simp [gridSeries, hk]

theorem gridSeries_zero {p : ℕ} (hp : 0 < p) (U : ℕ → K) : gridSeries p U 0 = U 0 := by
  simp [gridSeries]

/-- The grid combination of shifts is the convolution with the grid series, below `M p`. -/
theorem shift_sum_eq_conv {p M : ℕ} (hp : 0 < p) (U g₀ : ℕ → K) {k : ℕ} (hk : k < M * p) :
    ∑ j ∈ Finset.range M, U j * PeriodicModule.shiftSeq (j * p) g₀ k =
      Shields.convCoeff g₀ (gridSeries p U) k := by
  classical
  unfold Shields.convCoeff
  set S : Finset ℕ := ((Finset.range M).image (fun j => j * p)).filter (fun m => m ≤ k) with hS
  have hsub : ∀ m ∈ Finset.range (k + 1), m ∉ S → g₀ (k - m) * gridSeries p U m = 0 := by
    intro m hm hnot
    have hmk : m ≤ k := by simp only [Finset.mem_range] at hm; omega
    by_cases hd : p ∣ m
    · exfalso
      apply hnot
      obtain ⟨j, rfl⟩ := hd
      rw [hS, Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨j, ?_, by ring⟩, hmk⟩
      rw [Finset.mem_range]
      by_contra hj
      have : M * p ≤ p * j := by nlinarith [not_lt.mp hj]
      omega
    · simp [gridSeries, hd]
  have hS' : S ⊆ Finset.range (k + 1) := by
    intro m hm
    rw [hS, Finset.mem_filter] at hm
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_subset hS' hsub, hS, Finset.sum_filter, Finset.sum_image
    (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab)]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hjk : j * p ≤ k
  · have e : p * j / p = j := Nat.mul_div_cancel_left j hp
    simp [PeriodicModule.shiftSeq, gridSeries, hjk, e, mul_comm]
  · simp [PeriodicModule.shiftSeq, hjk]

end Conv

/-- **The `hprefix` form.**  The coframe of the embedded profile is the convolution of the probe with
a grid-supported unit `a = U(z^p)`, through `M p`. -/
theorem profile_hprefix {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {n : ℕ} (Q : CornerGluing.Profile n)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c ((Q.topVar : ℕ) + 1)).submatrix
      ((Fin.succEmb n).trans (residueProbeRows Q)) (Fin.castSuccEmb.trans (residueProbeCols Q)) * B = 1)
    (h0cols : (0 : Fin ((Q.topVar : ℕ) + 1)) ∉ Set.range (Fin.castSuccEmb.trans (residueProbeCols Q)))
    {p : ℕ} {I C : Finset ℕ} {M : ℕ} (hp : 0 < p) (hI : ∀ i ∈ I, i < p)
    (hC : ∀ c' ∈ C, 1 ≤ c' ∧ c' < p) (hM : 0 < M) (hMp : M * p ≤ (Q.topVar : ℕ) + 1)
    (hA : PeriodicModule.Invertible' I C (residuePhysicalLetters c))
    (hcol : ∀ k : Fin ((Q.topVar : ℕ) + 1),
      k ∈ Set.range (Fin.castSuccEmb.trans (residueProbeCols Q)) → k.val < M * p →
        k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow : ∀ j, j < M → ∀ i ∈ I, ∃ r : Fin n,
      (((Fin.succEmb n).trans (residueProbeRows Q)) r).val = j * p + i)
    {g₀ : ℕ → OtherField c.top}
    (hg₀ : PeriodicModule.IsSolution p I C (residuePhysicalLetters c) M g₀) (h0 : g₀ 0 = 1) :
    let g := columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans (residueProbeRows Q))
        (Fin.castSuccEmb.trans (residueProbeCols Q)) B)
      (Shields.toeplitzLower (residuePhysicalLetters c) ((Q.topVar : ℕ) + 1))
      (Pi.single 0 1))
    ∃ a : ℕ → OtherField c.top, a 0 = 1 ∧ NativeGridSupported p a ∧
      ∀ k, k < M * p → g k = Shields.convCoeff g₀ a k := by
  intro g
  obtain ⟨-, U, hU0, hU⟩ := profile_probe_quotient c Q B hAB hp hI hC hM hMp hA hcol hrow hg₀ h0
  have hg0 : g 0 = 1 := by
    have hz := Contact.embedded_apply_eq_zero ((Fin.succEmb n).trans (residueProbeRows Q))
      (Fin.castSuccEmb.trans (residueProbeCols Q)) B
      (Shields.toeplitzLower (residuePhysicalLetters c) ((Q.topVar : ℕ) + 1) *ᵥ
        (Pi.single 0 1 : Fin ((Q.topVar : ℕ) + 1) → OtherField c.top)) h0cols
    have hpos : 0 < (Q.topVar : ℕ) + 1 := Nat.succ_pos _
    have hz0 : (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans (residueProbeRows Q))
        (Fin.castSuccEmb.trans (residueProbeCols Q)) B)
      (Shields.toeplitzLower (residuePhysicalLetters c) ((Q.topVar : ℕ) + 1))
      (Pi.single 0 1) : Fin ((Q.topVar : ℕ) + 1) → OtherField c.top) 0 = 1 := by
      rw [creationColumn, Pi.add_apply, hz]; simp
    change columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans (residueProbeRows Q))
        (Fin.castSuccEmb.trans (residueProbeCols Q)) B)
      (Shields.toeplitzLower (residuePhysicalLetters c) ((Q.topVar : ℕ) + 1))
      (Pi.single 0 1)) 0 = 1
    rw [columnCoefficients, dif_pos hpos]
    exact hz0
  refine ⟨gridSeries p U, (gridSeries_zero hp U).trans (hU0.trans hg0), gridSeries_supported p U, ?_⟩
  intro k hk
  exact (hU k hk).trans (shift_sum_eq_conv hp U g₀ hk)

end SkewRestorationBash
