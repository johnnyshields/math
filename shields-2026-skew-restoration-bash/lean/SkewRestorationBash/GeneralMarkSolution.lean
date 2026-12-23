/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.NativeProbeFlags
import SkewRestorationBash.ProfileSolution

/-!
# The coframe of a composite at any legal mark solves the directional equations

For a legal marked inner `ω` with phases `(s, t)` and a connected outer `D` of span `m`, the
retained columns of the composite below `m p` lie on the grid or on a residue of the initial
window, and every retained row of the initial window recurs in every period below `m p`.  The
variable slots of both words read `(x_0, y_0) = (0, 1)` at the initial period, so no slot residue
is an initial row and every slot residue is an initial column; off the slots the words are
periodic.  The creation column of the composite then solves the directional equations of the
periodic module over `m` complete periods, for every attachment case.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing

section Words

variable {ω : MarkedInner} {D : Diagram}

/-- At the initial block the variable slots read `(x_0, y_0) = (0, 1)`: every row slot is absent and
every column slot is present. -/
theorem slot_values_initial (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t)
    (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D) :
    (∀ r ∈ holesB ω.case s t, Xw (ω.compose D) r = 0) ∧
      (∀ r ∈ holesA ω.case s t, Yw (ω.compose D) r = 1) := by
  have h := hω.compose_ports hph hD 0 le_rfl (by positivity)
  rw [Xw_zero, Yw_zero] at h
  revert h
  cases hc : ω.case <;> simp only [portDecode, holesA, holesB, zero_mul, zero_add,
    Prod.mk.injEq, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty] <;>
    intro h <;> constructor <;> intro r hr <;> (try rcases hr with rfl | rfl) <;> omega

/-- Away from the last block, a position's native position depends only on its residue. -/
theorem natPos_of_le {f m k : ℤ} (hf : 0 < f) (hk : 0 < k) (hkm : k ≤ m * f) :
    natPos f m k = 1 + (k - 1) % f := by
  have hq : (k - 1) / f ≤ m - 1 := by
    have : (k - 1) / f < m := (Int.ediv_lt_iff_lt_mul hf).mpr (by linarith)
    omega
  rw [natPos, ite_eq_right hk.not_ge, min_eq_left hq]
  have h : f * ((k - 1) / f) + (k - 1) % f = k - 1 := Int.mul_ediv_add_emod _ _
  linear_combination -h

end Words

section Bounds

private theorem profile_flag_bounds {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n) :
    (0 < P.xi i.succ ∧ P.xi i.succ < (span P.cells : ℤ)) ∧
    (0 < P.zeta i.castSucc ∧ P.zeta i.castSucc < (span P.cells : ℤ)) := by
  have htop : (span P.cells : ℤ) = P.xi 0 := by
    change (CornerGluing.span P.cells : ℤ) = _
    rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
  have hx := P.xi_strictAnti (Fin.succ_pos i)
  rw [← htop] at hx
  have hy := P.zeta_strictAnti (Fin.castSucc_lt_last i)
  rw [P.zeta_last] at hy
  exact ⟨⟨P.xi_pos _, hx⟩, ⟨hy, (P.zeta_le_xi_succ i).trans_lt hx⟩⟩

end Bounds

section Periodic

variable {ω : MarkedInner} {D : Diagram}

private theorem composite_span {ω : MarkedInner} (hω : ω.IsLegal) (hD : IsConnectedSkew D) :
    (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ := by
  rw [MarkedInner.span_compose hD hω]
  rfl

private theorem natPos_residue {k : ℤ} (hω : ω.IsLegal) {m : ℤ} (hk : 0 < k) (hkm : k ≤ m * ω.period)
    (hr : 0 < k % ω.period) :
    natPos ω.period m k = natPos ω.period m (k % ω.period) := by
  have hpos := hω.period_pos
  have hrlt : k % ω.period < ω.period := Int.emod_lt_of_pos _ hpos
  have hq : 0 ≤ k / ω.period := Int.ediv_nonneg hk.le hpos.le
  have hdecomp := Int.mul_ediv_add_emod k ω.period
  have hrk : k % ω.period ≤ k := by nlinarith
  rw [natPos_of_le hpos hk hkm, natPos_of_le hpos hr (hrk.trans hkm)]
  have : k - 1 = (k % ω.period - 1) + ω.period * (k / ω.period) := by linarith
  rw [this, Int.add_mul_emod_self_left]

/-- A column of the composite in a nonfirst period off the variable slots recurs at the same
residue of the initial period. -/
theorem Yw_residue (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) {k : ℤ} (hk : 0 < k) (hkm : k ≤ (span D : ℤ) * ω.period)
    (hr : 0 < k % ω.period) (hs : k % ω.period ∉ holesA ω.case s t) :
    Yw (ω.compose D) k = Yw (ω.compose D) (k % ω.period) := by
  have hpos := hω.period_pos
  have hwn : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hspan := composite_span hω hD (ω := ω)
  have hrlt : k % ω.period < ω.period := Int.emod_lt_of_pos _ hpos
  have hq : 0 ≤ k / ω.period := Int.ediv_nonneg hk.le hpos.le
  have hdecomp := Int.mul_ediv_add_emod k ω.period
  have hrk : k % ω.period ≤ k := by nlinarith
  have hkG : k ≤ (span (ω.compose D) : ℤ) := by rw [hspan]; omega
  have hrG : k % ω.period ≤ (span (ω.compose D) : ℤ) := by omega
  have e1 := (hω.compose_native hph hp hD k hk.le hkG).2 hs
  have e2 := (hω.compose_native hph hp hD (k % ω.period) hr.le hrG).2
    (by rwa [Int.emod_eq_of_lt hr.le hrlt])
  rw [e1, e2, natPos_residue hω hk hkm hr]

theorem Xw_residue (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) {k : ℤ} (hk : 0 < k) (hkm : k ≤ (span D : ℤ) * ω.period)
    (hr : 0 < k % ω.period) (hs : k % ω.period ∉ holesB ω.case s t) :
    Xw (ω.compose D) k = Xw (ω.compose D) (k % ω.period) := by
  have hpos := hω.period_pos
  have hwn : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hspan := composite_span hω hD (ω := ω)
  have hrlt : k % ω.period < ω.period := Int.emod_lt_of_pos _ hpos
  have hq : 0 ≤ k / ω.period := Int.ediv_nonneg hk.le hpos.le
  have hdecomp := Int.mul_ediv_add_emod k ω.period
  have hrk : k % ω.period ≤ k := by nlinarith
  have hkG : k ≤ (span (ω.compose D) : ℤ) := by rw [hspan]; omega
  have hrG : k % ω.period ≤ (span (ω.compose D) : ℤ) := by omega
  have e1 := (hω.compose_native hph hp hD k hk.le hkG).1 hs
  have e2 := (hω.compose_native hph hp hD (k % ω.period) hr.le hrG).1
    (by rwa [Int.emod_eq_of_lt hr.le hrlt])
  rw [e1, e2, natPos_residue hω hk hkm hr]

/-- The creation column of the composite of a connected outer with a legal marked inner solves the
directional equations of the periodic module over `span D` complete periods, with the proper rows
and columns of the initial period as the row and column lists.  The marked inner has any width,
any attachment case and any phases. -/
theorem general_mark_coframe_solution {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {n d : ℕ} (P : CornerGluing.Profile n) (hP : P.cells = ω.compose D)
    (hd : (d : ℤ) = (span P.cells : ℤ)) {K : Type*} [Field K] (raw : ℕ → K)
    (rows cols : Fin n ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = P.xi i.succ)
    (hcols : ∀ i, ((cols i).val : ℤ) = P.zeta i.castSucc)
    (B : Matrix (Fin n) (Fin n) K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1) :
    PeriodicModule.IsSolution ω.period.toNat
      ((Finset.range ω.period.toNat).filter fun i => 1 ≤ i ∧ Xw P.cells (i : ℤ) = 1)
      ((Finset.range ω.period.toNat).filter fun i => 1 ≤ i ∧ Yw P.cells (i : ℤ) = 1)
      raw (span D)
      (columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1))) := by
  have hpos := hω.period_pos
  have hwn : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hp0 : 0 < ω.period.toNat := by omega
  have hspan : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ :=
    composite_span hω hD
  rw [hP] at hd ⊢
  obtain ⟨hslotX, hslotY⟩ := slot_values_initial hω hph hp hD
  have hdm : (d : ℤ) = (span D : ℤ) * ω.period + ω.widthZ := by rw [hd, hspan]
  refine PeriodicModule.profile_isSolution raw rows cols B hAB (p := ω.period.toNat)
    (M := span D) ?_ ?_ ?_ ?_
  · have : ((span D * ω.period.toNat : ℕ) : ℤ) ≤ ((d + 1 : ℕ) : ℤ) := by
      push_cast; rw [hpcast]; omega
    exact_mod_cast this
  · intro i hi
    simpa using (Finset.mem_filter.mp hi).1
  · intro k hk hkM
    obtain ⟨i, hi⟩ := hk
    have hkz : (k.val : ℤ) = P.zeta i.castSucc := by rw [← hi]; exact hcols i
    have hbd := (profile_flag_bounds P i).2
    rw [← hkz, hP] at hbd
    have hk0 : (0 : ℤ) < (k.val : ℤ) := hbd.1
    have hflag := (original_profile_proper_flag_words P hk0 (by rw [hP]; exact hbd.2)).2.mp
      ⟨i, hkz.symm⟩
    rw [hP] at hflag
    have hkm : (k.val : ℤ) ≤ (span D : ℤ) * ω.period := by
      have : ((k.val : ℕ) : ℤ) < ((span D * ω.period.toNat : ℕ) : ℤ) := by exact_mod_cast hkM
      push_cast at this; rw [hpcast] at this; omega
    by_cases h0 : k.val % ω.period.toNat = 0
    · exact Or.inl h0
    · right
      have hmod : (((k.val % ω.period.toNat : ℕ)) : ℤ) = (k.val : ℤ) % ω.period := by
        rw [Int.natCast_mod, hpcast]
      have hr : 0 < (k.val : ℤ) % ω.period := by
        rw [← hmod]; exact_mod_cast Nat.pos_of_ne_zero h0
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp0),
        Nat.pos_of_ne_zero h0, ?_⟩
      rw [hmod]
      by_cases hs : (k.val : ℤ) % ω.period ∈ holesA ω.case s t
      · exact hslotY _ hs
      · rw [← Yw_residue hω hph hp hD hk0 hkm hr hs]; exact hflag
  · intro j hj i hi
    obtain ⟨hi1, hi2, hiX⟩ := (by simpa [Finset.mem_filter, Finset.mem_range] using hi :
      i < ω.period.toNat ∧ 1 ≤ i ∧ Xw (ω.compose D) (i : ℤ) = 1)
    have hkk : (((j * ω.period.toNat + i : ℕ)) : ℤ) = (j : ℤ) * ω.period + i := by
      push_cast; rw [hpcast]
    have hk0 : (0 : ℤ) < (((j * ω.period.toNat + i : ℕ)) : ℤ) := by
      rw [hkk]; have : (0 : ℤ) ≤ (j : ℤ) * ω.period := by positivity
      omega
    have hjm : (j : ℤ) + 1 ≤ span D := by exact_mod_cast hj
    have hip : (i : ℤ) < ω.period := by rw [← hpcast]; exact_mod_cast hi1
    have hkm : (((j * ω.period.toNat + i : ℕ)) : ℤ) < (span D : ℤ) * ω.period := by
      rw [hkk]; nlinarith
    have hmod : (((j * ω.period.toNat + i : ℕ)) : ℤ) % ω.period = (i : ℤ) := by
      rw [hkk, show (j : ℤ) * ω.period + i = (i : ℤ) + (j : ℤ) * ω.period by ring,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hip]
    have hnot : ((i : ℕ) : ℤ) ∉ holesB ω.case s t := fun h => by
      have := hslotX _ h; omega
    have hX : Xw (ω.compose D) (((j * ω.period.toNat + i : ℕ)) : ℤ) = 1 := by
      have := Xw_residue hω hph hp hD hk0 hkm.le (by rw [hmod]; exact_mod_cast hi2)
        (by rw [hmod]; exact hnot)
      rw [this, hmod]; exact hiX
    have hk1 : (((j * ω.period.toNat + i : ℕ)) : ℤ) < (span P.cells : ℤ) := by
      rw [hP, ← hd, hdm]; omega
    obtain ⟨i', hi'⟩ := (original_profile_proper_flag_words P hk0 hk1).1.mpr (by rw [hP]; exact hX)
    refine ⟨i', ?_⟩
    have := hrows i'
    have hi'' : P.xi i'.succ = (((j * ω.period.toNat + i : ℕ)) : ℤ) := hi'
    rw [hi''] at this
    exact_mod_cast this

/-- **The native module at every legal mark.**  When the first-window matrix of the composite is
invertible, its creation column is `γ U(z^p)` below `span D * p`: the unit-grid solution `γ` of the
initial window times its own grid coefficients. -/
theorem general_mark_coframe_factorization {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    (hDpos : 0 < span D) {n d : ℕ} (P : CornerGluing.Profile n) (hP : P.cells = ω.compose D)
    (hd : (d : ℤ) = (span P.cells : ℤ)) {K : Type*} [Field K] (raw : ℕ → K)
    (rows cols : Fin n ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = P.xi i.succ)
    (hcols : ∀ i, ((cols i).val : ℤ) = P.zeta i.castSucc)
    (B : Matrix (Fin n) (Fin n) K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    (hA : PeriodicModule.Invertible' ((Finset.range ω.period.toNat).filter fun i =>
        1 ≤ i ∧ Xw P.cells (i : ℤ) = 1)
      ((Finset.range ω.period.toNat).filter fun i => 1 ≤ i ∧ Yw P.cells (i : ℤ) = 1) raw) :
    ∃ γ : ℕ → K,
      PeriodicModule.IsSolution ω.period.toNat
        ((Finset.range ω.period.toNat).filter fun i => 1 ≤ i ∧ Xw P.cells (i : ℤ) = 1)
        ((Finset.range ω.period.toNat).filter fun i => 1 ≤ i ∧ Yw P.cells (i : ℤ) = 1)
        raw (span D) γ ∧ γ 0 = 1 ∧
      let G := columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1))
      ∀ n, n < span D * ω.period.toNat →
        G n = ∑ k ∈ Finset.range (span D),
          G (k * ω.period.toNat) * PeriodicModule.shiftSeq (k * ω.period.toNat) γ n := by
  have hpos := hω.period_pos
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hp0 : 0 < ω.period.toNat := by omega
  have hsol := general_mark_coframe_solution hω hph hp hD P hP hd raw rows cols hrows hcols B hAB
  have hI : ∀ i : ℕ, i ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Xw P.cells (i : ℤ) = 1) → i < ω.period.toNat :=
    fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hC : ∀ c : ℕ, c ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Yw P.cells (i : ℤ) = 1) → 1 ≤ c ∧ c < ω.period.toNat := fun c hc =>
    ⟨(Finset.mem_filter.mp hc).2.1, Finset.mem_range.mp (Finset.mem_filter.mp hc).1⟩
  obtain ⟨γ, hγ, hγ0, -, -, hconv⟩ := PeriodicModule.periodic_module hp0 hI hC hA hDpos
  exact ⟨γ, hγ, hγ0, fun n hn => hconv _ hsol n hn⟩

end Periodic

end SkewRestorationBash
