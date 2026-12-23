/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotFlagsAll
import SkewRestorationBash.GridAll

/-!
# The module residues of the long native row probe

The proper columns of the `M`-block row probe below `M p` sit at the multiples of `p` and at the
residues `C`: the non-slot residues where the native word of the inner has a column, together with
the column slots (every residue of `holesA`, since the probe retains the column at the slot residue of
the first block in case (a), (d) and of every interior block in cases (b), (d)).  The rows of the
probe at `j p + i`, `j < M`, are present for every non-slot residue `i` where the native word has a
row.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

open Classical in
/-- The row residues of the module: the non-slot residues at which the native word has a row. -/
noncomputable def probeRowResidues (ω : MarkedInner) (s t : ℤ) : Finset ℕ :=
  (Finset.range ω.period.toNat).filter fun i =>
    1 ≤ i ∧ (i : ℤ) ∉ holesB ω.case s t ∧ Xw ω.E (i : ℤ) = 1

open Classical in
/-- The column residues of the module: the non-slot residues at which the native word has a column,
and the column slots. -/
noncomputable def probeColResidues (ω : MarkedInner) (s t : ℤ) : Finset ℕ :=
  (Finset.range ω.period.toNat).filter fun i =>
    1 ≤ i ∧ ((i : ℤ) ∈ holesA ω.case s t ∨ Yw ω.E (i : ℤ) = 1)

/-- Below `M f`, the inner position read at `k` is its nonzero residue. -/
theorem natPos_of_mod_pos {f : ℤ} (hf : 0 < f) {M k : ℤ} (hk : 0 < k) (hkM : k ≤ M * f)
    (hr : 0 < k % f) : natPos f M k = k % f := by
  unfold natPos
  have hk0 : ¬ k ≤ 0 := by omega
  simp only [hk0, ite_false]
  have hlt : k % f < f := Int.emod_lt_of_pos _ hf
  have hdec := Int.mul_ediv_add_emod k f
  have hq : (k - 1) / f = k / f := by
    have e : k - 1 = (k % f - 1) + f * (k / f) := by linarith
    rw [e, Int.add_mul_ediv_left _ _ hf.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  have hqM : k / f < M := by
    by_contra hcon
    have : M ≤ k / f := not_lt.mp hcon
    nlinarith
  have hM1 : 1 ≤ M := by
    have : 0 ≤ k / f := Int.ediv_nonneg hk.le hf.le
    omega
  rw [hq, min_eq_left (by omega)]
  linarith

/-- **The columns of the long probe below `M p` are at the grid or at a module residue.** -/
theorem probe_col_residues {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t)
    (hp : 2 ≤ ω.period) {M r d : ℕ} (hM : 0 < M) (Q : CornerGluing.Profile r)
    (hQ : ∃ v, Q.cells = translate v (nativeRowProbe ω M)) (C₀ : Fin (r + 1) ↪ Fin (d + 1))
    (hC₀ : ∀ i, ((C₀ i).val : ℤ) = Q.zeta i) (cols₀ : Fin r ↪ Fin (d + 1))
    (hcols₀ : cols₀ = Fin.castSuccEmb.trans C₀) :
    ∀ k : Fin (d + 1), k ∈ Set.range cols₀ → k.val < M * ω.period.toNat →
      k.val % ω.period.toNat = 0 ∨ k.val % ω.period.toNat ∈ probeColResidues ω s t := by
  intro k hk hkM
  obtain ⟨i, rfl⟩ := hk
  subst hcols₀
  have hpos := hω.period_pos
  have hpp : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  obtain ⟨hSQ, hwQ⟩ := native_probe_profile_words hω hM Q hQ
  have hr := (profile_beta_range' Q i).2
  rw [hSQ] at hr
  have hz : (((Fin.castSuccEmb.trans C₀) i).val : ℤ) = Q.zeta i.castSucc := hC₀ i.castSucc
  set z : ℤ := Q.zeta i.castSucc with hzdef
  have hY : Yw (nativeRowProbe ω M) z = 1 := ((hwQ z hr.1 hr.2).2).mp ⟨i, rfl⟩
  have hkz : ((Fin.castSuccEmb.trans C₀) i).val = z.toNat := by
    have : (((Fin.castSuccEmb.trans C₀) i).val : ℤ) = z := hz
    omega
  have hzM : z < (M : ℤ) * ω.period := by
    have : (((Fin.castSuccEmb.trans C₀) i).val : ℤ) < ((M * ω.period.toNat : ℕ) : ℤ) := by
      exact_mod_cast hkM
    rw [hz] at this; push_cast at this; rw [hpp] at this; exact this
  have hmod : (z.toNat) % ω.period.toNat = (z % ω.period).toNat := by
    have h1 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
    have h2 : ((z.toNat % ω.period.toNat : ℕ) : ℤ) = z % ω.period := by
      push_cast; rw [h1, hpp]
    have h3 : 0 ≤ z % ω.period := Int.emod_nonneg _ hpos.ne'
    omega
  by_cases hr0 : z % ω.period = 0
  · left
    rw [hkz, hmod, hr0]; rfl
  · right
    have hrlt : z % ω.period < ω.period := Int.emod_lt_of_pos _ hpos
    have hrpos : 0 < z % ω.period := lt_of_le_of_ne (Int.emod_nonneg _ hpos.ne') (Ne.symm hr0)
    rw [hkz, hmod]
    unfold probeColResidues
    simp only [Finset.mem_filter, Finset.mem_range]
    have hcast : (((z % ω.period).toNat : ℕ) : ℤ) = z % ω.period := Int.toNat_of_nonneg (by omega)
    refine ⟨by omega, by omega, ?_⟩
    rw [hcast]
    by_cases hh : z % ω.period ∈ holesA ω.case s t
    · exact Or.inl hh
    · right
      have hspanQ : z ≤ (span (ω.compose (rowCells 0 (M : ℤ))) : ℤ) := by
        have hD : IsConnectedSkew (rowCells 0 (M : ℤ)) :=
          isConnectedSkew_rowCells (by exact_mod_cast hM)
        have h : span (rowCells 0 (M : ℤ)) = M := by
          rw [span_rowCells, sub_zero, Int.toNat_natCast]
        have h2 : (span (ω.compose (rowCells 0 (M : ℤ))) : ℤ) = (M : ℤ) * ω.period + ω.widthZ := by
          rw [MarkedInner.span_compose hD hω, h]; rfl
        have hw0 : 0 ≤ ω.widthZ := hω.2.2.1.1
        omega
      obtain ⟨hnat, -⟩ := native_row_probe_words hω hph hp hM
      have hY' : Yw (ω.compose (rowCells 0 (M : ℤ))) z = 1 := hY
      have := (hnat z (by omega) hspanQ).2 hh
      rw [hY', natPos_of_mod_pos hpos hr.1 hzM.le hrpos] at this
      exact this.symm

/-- **The long probe has a row at every grid copy of a module row residue.** -/
theorem probe_row_residues {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t)
    (hp : 2 ≤ ω.period) {M r d : ℕ} (hM : 0 < M) (Q : CornerGluing.Profile r)
    (hQ : ∃ v, Q.cells = translate v (nativeRowProbe ω M)) (R₀ : Fin (r + 1) ↪ Fin (d + 1))
    (hR₀ : ∀ i, ((R₀ i).val : ℤ) = Q.xi i) (rows₀ : Fin r ↪ Fin (d + 1))
    (hrows₀ : rows₀ = (Fin.succEmb r).trans R₀) :
    ∀ j, j < M → ∀ i ∈ probeRowResidues ω s t,
      ∃ x, (rows₀ x).val = j * ω.period.toNat + i := by
  intro j hj i hi
  subst hrows₀
  have hpos := hω.period_pos
  have hpp : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  obtain ⟨hSQ, hwQ⟩ := native_probe_profile_words hω hM Q hQ
  unfold probeRowResidues at hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hip, hi1, hih, hXE⟩ := hi
  have hip' : (i : ℤ) < ω.period := by rw [← hpp]; exact_mod_cast hip
  have hj' : (j : ℤ) + 1 ≤ M := by exact_mod_cast hj
  set k : ℤ := (j : ℤ) * ω.period + i with hk
  have hk0 : 0 < k := by
    have : (0 : ℤ) ≤ (j : ℤ) * ω.period := by positivity
    have : (1 : ℤ) ≤ i := by exact_mod_cast hi1
    omega
  have hkM : k < (M : ℤ) * ω.period := by
    have := mul_le_mul_of_nonneg_right hj' hpos.le
    nlinarith
  have hkspan : k < (M : ℤ) * ω.period + ω.widthZ := by
    have : 0 ≤ ω.widthZ := hω.2.2.1.1
    omega
  have hmod : k % ω.period = i := by
    rw [hk, show (j : ℤ) * ω.period + i = i + (j : ℤ) * ω.period by ring,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) hip']
  have hrpos : 0 < k % ω.period := by rw [hmod]; exact_mod_cast hi1
  have hspanQ : k ≤ (span (ω.compose (rowCells 0 (M : ℤ))) : ℤ) := by
    have hD : IsConnectedSkew (rowCells 0 (M : ℤ)) :=
      isConnectedSkew_rowCells (by exact_mod_cast hM)
    have h : span (rowCells 0 (M : ℤ)) = M := by
      rw [span_rowCells, sub_zero, Int.toNat_natCast]
    have h2 : (span (ω.compose (rowCells 0 (M : ℤ))) : ℤ) = (M : ℤ) * ω.period + ω.widthZ := by
      rw [MarkedInner.span_compose hD hω, h]; rfl
    omega
  obtain ⟨hnat, -⟩ := native_row_probe_words hω hph hp hM
  have hX := (hnat k hk0.le hspanQ).1 (by rw [hmod]; exact hih)
  rw [natPos_of_mod_pos hpos hk0 hkM.le hrpos, hmod, hXE] at hX
  have hX' : Xw (nativeRowProbe ω M) k = 1 := hX
  obtain ⟨l, hl⟩ := ((hwQ k hk0 hkspan).1).mpr hX'
  refine ⟨l, ?_⟩
  have h1 : ((R₀ l.succ).val : ℤ) = k := (hR₀ l.succ).trans hl
  have : (((Fin.succEmb r).trans R₀) l).val = j * ω.period.toNat + i := by
    have : (((Fin.succEmb r).trans R₀) l).val = (R₀ l.succ).val := rfl
    rw [this]
    have h3 : ((R₀ l.succ).val : ℤ) = ((j * ω.period.toNat + i : ℕ) : ℤ) := by
      rw [h1, hk]; push_cast; rw [hpp]
    exact_mod_cast h3
  exact this

end SkewRestorationBash
