/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.NativeSelectedStarts
import CornerGluing.HorizontalRow

/-!
# Literal fixed flags of the native horizontal row probe

On every strictly interior physical coordinate the probe words are periodic.
Its two variable slots are absent, and neither fixed word contributes a flag
at either end of the horizontal singleton seam.
-/

namespace SkewRestorationBash

open SkewGluing

private theorem horizontal_small_hasPhases {ω : MarkedInner} (hω : ω.IsLegal)
    (hw : ω.widthZ ≤ 1) : ω.HasPhases ω.widthZ 0 := by
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hph⟩
  · exact Or.inl ⟨hW, (show ω.IsLegalEmpty from ⟨hω, hW⟩).width_zero, rfl⟩
  · have hs := hph.1
    have hsw := hph.2.1
    have ht := hph.2.2.1
    have htw := hph.2.2.2.1
    have he : s = ω.widthZ := by omega
    have hf : t = 0 := by omega
    rw [he, hf] at hph
    exact Or.inr ⟨hW, hph⟩

private theorem rowCells_closed_interior_zero {m : ℕ} (hm : 0 < m) {j : ℤ}
    (hj : 0 < j) (hjm : j < (m : ℤ)) :
    Xw (rowCells 0 (m : ℤ)) j = 0 ∧ Yw (rowCells 0 (m : ℤ)) j = 0 := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hspan : span (rowCells 0 (m : ℤ)) = m := by
    rw [span_rowCells, sub_zero, Int.toNat_natCast]
  rw [Xw_of_mem (by omega) (by rwa [hspan]), Yw_of_mem (by omega) (by rwa [hspan]),
    wordA, wordB, minContent_rowCells hm', zero_add]
  unfold bitA bitB
  have hl : diagLo (rowCells 0 (m : ℤ)) (j - 1) = 0 := diagLo_rowCells (by omega) (by omega)
  have hl' : diagLo (rowCells 0 (m : ℤ)) j = 0 := diagLo_rowCells hj.le hjm
  have hh : diagHi (rowCells 0 (m : ℤ)) (j - 1) = 0 :=
    CornerGluing.horizontalRow_diagHi (m := m) (by omega) (by omega)
  have hh' : diagHi (rowCells 0 (m : ℤ)) j = 0 :=
    CornerGluing.horizontalRow_diagHi (m := m) hj.le hjm
  rw [hl, hl', hh, hh', sub_self]
  exact ⟨rfl, rfl⟩

private theorem native_position_interior {ω : MarkedInner} (hω : ω.IsLegal)
    (hw : ω.widthZ ≤ 1) (m : ℕ) {k : ℤ} (hk : 0 < k)
    (hkK : k < (m : ℤ) * ω.period + ω.widthZ) :
    natPos ω.period (m : ℤ) k = 1 + (k - 1) % ω.period := by
  have hp := hω.period_pos
  have hq : (k - 1) / ω.period < (m : ℤ) :=
    (Int.ediv_lt_iff_lt_mul hp).mpr (by omega)
  rw [natPos, ite_eq_right hk.not_ge, min_eq_left (by omega)]
  have h : ω.period * ((k - 1) / ω.period) + (k - 1) % ω.period = k - 1 :=
    Int.mul_ediv_add_emod _ _
  linear_combination -h

/-- The fixed native pattern of the literal row probe on strictly interior
physical coordinates. The variable row and column slots have value zero
because the outer diagram is an actual horizontal row. -/
theorem native_row_probe_interior_word {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : 0 < k)
    (hK : k < (m : ℤ) * ω.period + ω.widthZ) :
    Xw (nativeRowProbe ω m) k =
      (if k % ω.period = ω.widthZ then 0 else Xw ω.E (1 + (k - 1) % ω.period)) ∧
    Yw (nativeRowProbe ω m) k =
      if k % ω.period = 0 then 0 else Yw ω.E (1 + (k - 1) % ω.period) := by
  let D := rowCells 0 (m : ℤ)
  let F := nativeRowProbe ω m
  let p := ω.period
  let w := ω.widthZ
  let j := k / p
  let r := k % p
  have hp₀ : 0 < p := hω.period_pos
  have hwn : 0 ≤ w := hω.2.2.1.1
  have hwp : w < p := hω.2.2.1.2
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hDs : span D = m := by dsimp [D]; rw [span_rowCells, sub_zero, Int.toNat_natCast]
  have hFs : (span F : ℤ) = (m : ℤ) * p + w := by
    change (span (ω.compose D) : ℤ) = _
    rw [MarkedInner.span_compose hD hω, hDs]
    rfl
  have hjr : j * p + r = k := by
    have he : p * j + r = k := Int.mul_ediv_add_emod k p
    rwa [mul_comm p j] at he
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ hp₀.ne'
  have hrp : r < p := Int.emod_lt_of_pos _ hp₀
  have hj₀ : 0 ≤ j := Int.ediv_nonneg hk.le hp₀.le
  have hjm : j ≤ (m : ℤ) := by
    by_contra! hh
    have he := mul_le_mul_of_nonneg_right (show (m : ℤ) + 1 ≤ j by omega) hp₀.le
    rw [add_mul, one_mul] at he
    change k < (m : ℤ) * p + w at hK
    omega
  have hph := horizontal_small_hasPhases hω hw
  have hFK : k ≤ (span (ω.compose D) : ℤ) := by
    change k ≤ (span F : ℤ)
    rw [hFs]
    exact hK.le
  have ht := hω.compose_native hph hp hD k hk.le hFK
  rw [hDs, native_position_interior hω hw m hk hK, ha] at ht
  have hport := hω.compose_ports hph hD j hj₀ (by rw [hDs]; exact hjm)
  change portDecode ω.case w 0 p F j = (Xw D j, Yw D j) at hport
  simp only [ha, portDecode, add_zero, Prod.mk.injEq] at hport
  constructor
  · by_cases h : k % p = w
    · rw [ite_eq_left h]
      change r = w at h
      have hread : j * p + w = k := by rw [← h]; exact hjr
      have hjlt : j < (m : ℤ) := by
        by_contra! hnot
        have hh := mul_le_mul_of_nonneg_right hnot hp₀.le
        change k < (m : ℤ) * p + w at hK
        omega
      rw [← hread, hport.1]
      by_cases hzero : j = 0
      · rw [hzero, Xw_zero]
      · exact (rowCells_closed_interior_zero hm (by omega) hjlt).1
    · rw [ite_eq_right h]
      exact ht.1 (by simpa only [holesB, Finset.mem_singleton] using h)
  · by_cases h : k % p = 0
    · rw [ite_eq_left h]
      change r = 0 at h
      have hread : j * p = k := by rwa [h, add_zero] at hjr
      have hjpos : 0 < j := by
        by_contra! hh
        have hzero : j = 0 := by omega
        rw [hzero, zero_mul] at hread
        omega
      rw [← hread, hport.2]
      by_cases hlast : j = (m : ℤ)
      · rw [hlast, ← show ((span D : ℕ) : ℤ) = m by rw [hDs]]
        exact Yw_span (span_pos hD)
      · exact (rowCells_closed_interior_zero hm hjpos (lt_of_le_of_ne hjm hlast)).2
    · rw [ite_eq_right h]
      exact ht.2 (by simpa only [holesA, Finset.mem_singleton] using h)

/-- The two actual interior probe words are invariant under a whole-period
shift, also when the two probes have different lengths. -/
theorem native_row_probe_word_shift {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m M : ℕ} (hm : 0 < m) (hM : 0 < M) {k l q : ℤ}
    (hk : 0 < k) (hl : 0 < l)
    (hkK : k < (m : ℤ) * ω.period + ω.widthZ)
    (hlK : l < (M : ℤ) * ω.period + ω.widthZ) (he : l = k + q * ω.period) :
    Xw (nativeRowProbe ω m) k = Xw (nativeRowProbe ω M) l ∧
      Yw (nativeRowProbe ω m) k = Yw (nativeRowProbe ω M) l := by
  obtain ⟨hx, hy⟩ := native_row_probe_interior_word hω ha hw hp hm hk hkK
  obtain ⟨hx', hy'⟩ := native_row_probe_interior_word hω ha hw hp hM hl hlK
  have h₁ : l % ω.period = k % ω.period := by rw [he, Int.add_mul_emod_self_right]
  have h₂ : (l - 1) % ω.period = (k - 1) % ω.period := by
    rw [show l - 1 = (k - 1) + q * ω.period by rw [he]; ring,
      Int.add_mul_emod_self_right]
  rw [h₁, h₂] at hx' hy'
  exact ⟨hx.trans hx'.symm, hy.trans hy'.symm⟩

/-- Both literal proper probe flags are absent at the grid start and the
marked width phase. The cross-flag at each singleton end is absent by the
actual horizontal two-cap row equalities of the marked inner. -/
theorem native_row_probe_no_seam_flags {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : 0 < k)
    (hK : k < (m : ℤ) * ω.period + ω.widthZ)
    (hseam : k % ω.period = 0 ∨ k % ω.period = ω.widthZ) :
    Xw (nativeRowProbe ω m) k = 0 ∧ Yw (nativeRowProbe ω m) k = 0 := by
  obtain ⟨hx, hy⟩ := native_row_probe_interior_word hω ha hw hp hm hk hK
  by_cases hn : ω.widthZ = 0
  · have he : k % ω.period = 0 := hseam.elim id (fun h => h.trans hn)
    simp only [hn, he, ite_true] at hx hy
    exact ⟨hx, hy⟩
  have hw₀ : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hw₁ : ω.widthZ = 1 := by omega
  have hN : ω.IsLegalNonempty := by
    refine ⟨hω, ?_⟩
    rw [Finset.nonempty_iff_ne_empty]
    intro hW
    exact hn (show ω.IsLegalEmpty from ⟨hω, hW⟩).width_zero
  obtain ⟨hLower, hUpper⟩ := hN.attach.1 ha
  have hlo := (hN.lower_caps_H hLower).2.1
  rw [hw₁, sub_self] at hlo
  have hhi := (hN.upper_caps_H hUpper).2.1
  have hE : (span ω.E : ℤ) = ω.period + 1 := by
    have h := hω.1.span_eq
    change (span ω.E : ℤ) = ω.period + ω.widthZ at h
    exact h.trans (congrArg (ω.period + ·) hw₁)
  have hLo : Yw ω.E 1 = 0 := by
    rw [Yw_of_mem le_rfl (by rw [hE]; omega), wordA, bitA]
    rw [show minContent ω.E + 1 - 1 = minContent ω.E + 0 by ring]
    change ω.lo 0 - ω.lo 1 = 0
    rw [hlo, sub_self]
  have hHi : Xw ω.E ω.period = 0 := by
    rw [Xw_of_mem (by omega) (by rw [hE]; omega), wordB, bitB]
    rw [show minContent ω.E + ω.period - 1 = minContent ω.E + (ω.period - 1) by ring]
    change ω.hi (ω.period - 1) - ω.hi ω.period = 0
    rw [hhi, sub_self]
  have hd := Int.mul_ediv_add_emod k ω.period
  rcases hseam with h | h
  · have hy' : Yw (nativeRowProbe ω m) k = 0 := by simpa only [h, ite_true] using hy
    have hstep : k - 1 = ω.period - 1 + (k / ω.period - 1) * ω.period := by
      rw [h, add_zero] at hd
      linear_combination -hd
    have hmod : (k - 1) % ω.period = ω.period - 1 := by
      rw [hstep, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h, ite_eq_right (by omega : (0 : ℤ) ≠ ω.widthZ), hmod,
      show 1 + (ω.period - 1) = ω.period by ring, hHi] at hx
    exact ⟨hx, hy'⟩
  · have hx' : Xw (nativeRowProbe ω m) k = 0 := by simpa only [h, ite_true] using hx
    have hstep : k - 1 = 0 + (k / ω.period) * ω.period := by
      rw [h, hw₁] at hd
      linear_combination -hd
    have hmod : (k - 1) % ω.period = 0 := by
      rw [hstep, Int.add_mul_emod_self_right, Int.zero_emod]
    rw [h, ite_eq_right (by omega : ω.widthZ ≠ 0), hmod, add_zero, hLo] at hy
    exact ⟨hx', hy⟩

/-- A longer row probe agrees with the shorter probe at its strictly interior
proper positions and has neither proper flag at the shorter terminal span. -/
theorem native_row_probe_prefix_words {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m M : ℕ} (hm : 0 < m) (hmM : m < M) :
    let K := (m : ℤ) * ω.period + ω.widthZ
    (∀ k : ℤ, 0 < k → k < K →
      Xw (nativeRowProbe ω m) k = Xw (nativeRowProbe ω M) k ∧
      Yw (nativeRowProbe ω m) k = Yw (nativeRowProbe ω M) k) ∧
    Xw (nativeRowProbe ω M) K = 0 ∧ Yw (nativeRowProbe ω M) K = 0 := by
  let K := (m : ℤ) * ω.period + ω.widthZ
  have hmM' : (m : ℤ) < (M : ℤ) := by exact_mod_cast hmM
  have hp₀ := hω.period_pos
  have hlt : K < (M : ℤ) * ω.period + ω.widthZ := by
    have hh := mul_lt_mul_of_pos_right hmM' hp₀
    dsimp [K]
    omega
  have hM : 0 < M := hm.trans hmM
  refine ⟨fun k hk hkK =>
    native_row_probe_word_shift hω ha hw hp hm hM hk hk hkK (hkK.trans hlt) (q := 0)
      (by rw [zero_mul, add_zero]), ?_⟩
  have hwidth : 0 ≤ ω.widthZ ∧ ω.widthZ < ω.period := hω.2.2.1
  have hK₀ : 0 < K := by
    have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    exact (mul_pos hm' hp₀).trans_le (le_add_of_nonneg_right hwidth.1)
  have hphase : K % ω.period = ω.widthZ := by
    dsimp [K]
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hwidth.1 hwidth.2]
  exact native_row_probe_no_seam_flags hω ha hw hp hM hK₀ hlt (Or.inr hphase)

/-- The actual row probe supplies the fixed rows of a native receipt; its
fixed columns are exactly all columns of the receipt off the variable grid.
The assertion concerns literal flag words, not equality of the wholes. -/
theorem native_row_probe_fixed_flags_of_receipt {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m : ℕ} (hm : 0 < m) {F : Diagram}
    (hF : NativeForwardWordReceipt ω F m ω.widthZ 0)
    {k : ℤ} (hk : 0 < k) (hK : k < (m : ℤ) * ω.period + ω.widthZ) :
    (Xw (nativeRowProbe ω m) k = 1 → Xw F k = 1) ∧
    (Yw F k = 1 ↔ Yw (nativeRowProbe ω m) k = 1 ∨
      (k % ω.period = 0 ∧ Yw F k = 1)) := by
  have hK' : k ≤ (span F : ℤ) := by rw [hF.1]; exact hK.le
  obtain ⟨hFx, hFy⟩ := hF.2 k hk.le hK'
  rw [ha, native_position_interior hω hw m hk hK] at hFx hFy
  obtain ⟨hRx, hRy⟩ := native_row_probe_interior_word hω ha hw hp hm hk hK
  constructor
  · intro h
    by_cases he : k % ω.period = ω.widthZ
    · rw [he, ite_eq_left rfl] at hRx
      omega
    · rw [ite_eq_right he] at hRx
      exact (hFx (by simpa only [holesB, Finset.mem_singleton] using he)).trans (hRx.symm.trans h)
  · by_cases he : k % ω.period = 0
    · rw [he, ite_eq_left rfl] at hRy
      simp only [he, hRy, zero_ne_one, true_and, false_or]
    · rw [ite_eq_right he] at hRy
      have hh := hFy (by simpa only [holesA, Finset.mem_singleton] using he)
      simp only [hh, hRy, he, false_and, or_false]

/-- A retained probe row shifted backward by a nonnegative number of
periods, without crossing the starting coordinate, remains a retained row. -/
theorem native_row_probe_fixed_row_shift {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m : ℕ} (hm : 0 < m) {k q : ℤ} (hk : 0 < k)
    (hK : k < (m : ℤ) * ω.period + ω.widthZ)
    (hq : 0 ≤ q) (hbound : 0 ≤ k - q * ω.period)
    (hflag : Xw (nativeRowProbe ω m) k = 1) :
    Xw (nativeRowProbe ω m) (k - q * ω.period) = 1 := by
  have hl₀ : 0 < k - q * ω.period := by
    by_contra! h
    have he : k = 0 + q * ω.period := by omega
    have hphase : k % ω.period = 0 := by
      rw [he, Int.add_mul_emod_self_right, Int.zero_emod]
    have hz := (native_row_probe_no_seam_flags hω ha hw hp hm hk hK (Or.inl hphase)).1
    omega
  have hmul := mul_nonneg hq hω.period_pos.le
  have hlK : k - q * ω.period < (m : ℤ) * ω.period + ω.widthZ := by omega
  have hh := native_row_probe_word_shift hω ha hw hp hm hm hk hl₀ hK hlK (q := -q) (by ring)
  exact hh.1.symm.trans hflag

/-- A retained probe column shifted forward by a nonnegative number of
periods, on the same closed window, remains a retained column. In particular
it cannot land on the true terminal coordinate. -/
theorem native_row_probe_fixed_column_shift {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m : ℕ} (hm : 0 < m) {k q : ℤ} (hk : 0 < k)
    (hK : k < (m : ℤ) * ω.period + ω.widthZ)
    (hq : 0 ≤ q) (hbound : k + q * ω.period ≤ (m : ℤ) * ω.period + ω.widthZ)
    (hflag : Yw (nativeRowProbe ω m) k = 1) :
    Yw (nativeRowProbe ω m) (k + q * ω.period) = 1 := by
  have hlK : k + q * ω.period < (m : ℤ) * ω.period + ω.widthZ := by
    by_contra! h
    have he : k = ω.widthZ + ((m : ℤ) - q) * ω.period := by
      rw [sub_mul]
      omega
    have hwidth : 0 ≤ ω.widthZ ∧ ω.widthZ < ω.period := hω.2.2.1
    have hphase : k % ω.period = ω.widthZ := by
      rw [he, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hwidth.1 hwidth.2]
    have hz := (native_row_probe_no_seam_flags hω ha hw hp hm hk hK (Or.inr hphase)).2
    omega
  have hmul := mul_nonneg hq hω.period_pos.le
  have hl₀ : 0 < k + q * ω.period := by omega
  have hh := native_row_probe_word_shift hω ha hw hp hm hm hk hl₀ hK hlK (q := q) rfl
  exact hh.2.symm.trans hflag

/-- For a normalized original profile, at a strict interior coordinate the
two literal proper flag ranges are exactly the two closed word bits. The
exterior top row and the fixed starting column are not included. -/
theorem original_profile_proper_flag_words {n : ℕ} (P : CornerGluing.Profile n)
    {k : ℤ} (hk : 0 < k) (hK : k < (span P.cells : ℤ)) :
    (k ∈ Set.range (fun i : Fin n => P.xi i.succ) ↔ Xw P.cells k = 1) ∧
    (k ∈ Set.range (fun i : Fin n => P.zeta i.castSucc) ↔ Yw P.cells k = 1) := by
  let Q : SkewGluing.Profile n := ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩
  have hQ : Q.cells = P.cells := rfl
  have hb := SkewAreaInduction.native_beta_words Q.isConnectedSkew_cells
    hk.le (show k ≤ (span Q.cells : ℤ) from hK.le)
  unfold SkewRibbonPeriod.betaX SkewRibbonPeriod.betaY at hb
  rw [SkewGluing.cellProfile_cells Q, hQ] at hb
  change (k ∈ Finset.univ.image P.xi ↔ Xw P.cells k = 1) ∧
    (k ∈ Finset.univ.image P.zeta ↔ Yw P.cells k = 1) at hb
  constructor
  · rw [← hb.1]
    constructor
    · rintro ⟨i, hi⟩
      exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, hi⟩
    · intro hi
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hi
      by_cases hz : i = 0
      · subst i
        have ht : (span P.cells : ℤ) = P.xi 0 := by
          change (CornerGluing.span P.cells : ℤ) = _
          rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
        omega
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hz
        exact ⟨j, he⟩
  · rw [← hb.2]
    constructor
    · rintro ⟨i, hi⟩
      exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, hi⟩
    · intro hi
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hi
      revert he
      refine Fin.lastCases ?_ (fun j hj => ⟨j, hj⟩) i
      intro he
      rw [P.zeta_last] at he
      omega

private theorem original_profile_proper_flag_bounds {n : ℕ} (P : CornerGluing.Profile n)
    (i : Fin n) :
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

/-- On the original literal profile lists, the same-length row probe gives a
subset of the actual rows and exactly the fixed columns. Its fixed flags are
shift-closed at the actual window bounds required by the inverse solve. -/
theorem original_native_probe_flag_partition {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m n r : ℕ} (hm : 0 < m) (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : NativeForwardWordReceipt ω P.cells m ω.widthZ 0)
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω m)) :
    let K := (m : ℤ) * ω.period + ω.widthZ
    let R₀ := Set.range (fun i : Fin r => Q.xi i.succ)
    let C₀ := Set.range (fun i : Fin r => Q.zeta i.castSucc)
    let R := Set.range (fun i : Fin n => P.xi i.succ)
    let C := Set.range (fun i : Fin n => P.zeta i.castSucc)
    R₀ ⊆ R ∧ C = C₀ ∪ {k ∈ C | k % ω.period = 0} ∧
      (∀ k ∈ C₀, k % ω.period ≠ 0) ∧
      (∀ k ∈ R₀, ∀ q : ℤ, 0 ≤ q → 0 ≤ k - q * ω.period →
        k - q * ω.period ∈ R₀) ∧
      ∀ k ∈ C₀, ∀ q : ℤ, 0 ≤ q → k + q * ω.period ≤ K →
        k + q * ω.period ∈ C₀ := by
  let K := (m : ℤ) * ω.period + ω.widthZ
  let D := rowCells 0 (m : ℤ)
  let B := nativeRowProbe ω m
  let R₀ := Set.range (fun i : Fin r => Q.xi i.succ)
  let C₀ := Set.range (fun i : Fin r => Q.zeta i.castSucc)
  let R := Set.range (fun i : Fin n => P.xi i.succ)
  let C := Set.range (fun i : Fin n => P.zeta i.castSucc)
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hB : IsConnectedSkew B := hω.isConnectedSkew_compose hD
  have hBs : (span B : ℤ) = K := by
    change (span (ω.compose D) : ℤ) = _
    have hs : span D = m := by dsimp [D]; rw [span_rowCells, sub_zero, Int.toNat_natCast]
    rw [MarkedInner.span_compose hD hω, hs]
    rfl
  obtain ⟨u, hu⟩ := hQ
  change Q.cells = translate u B at hu
  have hQs : (span Q.cells : ℤ) = K := by rw [hu, span_translate, hBs]
  have hwords {k : ℤ} (hk : 0 < k) (ht : k < K) :
      (k ∈ R₀ ↔ Xw B k = 1) ∧ (k ∈ C₀ ↔ Yw B k = 1) := by
    have hh := original_profile_proper_flag_words Q hk (by rwa [hQs])
    have hlt : k < (span B : ℤ) := by rwa [hBs]
    have hlt' : k < (span (translate u B) : ℤ) := by rwa [span_translate]
    have hb : Xw (translate u B) k = Xw B k ∧ Yw (translate u B) k = Yw B k := by
      rw [Xw_of_mem (by omega) hlt', Xw_of_mem (by omega) hlt,
        Yw_of_mem (by omega) hlt', Yw_of_mem (by omega) hlt,
        wordB_translate hB u (by omega) hlt, wordA_translate hB u (by omega) hlt]
      exact ⟨rfl, rfl⟩
    simpa only [hu, hb.1, hb.2] using hh
  have hBrow {k : ℤ} (hk : k ∈ R₀) : 0 < k ∧ k < K := by
    obtain ⟨i, rfl⟩ := hk
    simpa only [hQs] using (original_profile_proper_flag_bounds Q i).1
  have hBcol {k : ℤ} (hk : k ∈ C₀) : 0 < k ∧ k < K := by
    obtain ⟨i, rfl⟩ := hk
    simpa only [hQs] using (original_profile_proper_flag_bounds Q i).2
  have hPcol {k : ℤ} (hk : k ∈ C) : 0 < k ∧ k < K := by
    obtain ⟨i, rfl⟩ := hk
    simpa only [hP.1] using (original_profile_proper_flag_bounds P i).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨h₀, h₁⟩ := hBrow hk
    exact (original_profile_proper_flag_words P h₀ (by rwa [hP.1])).1.mpr
      ((native_row_probe_fixed_flags_of_receipt hω ha hw hp hm hP h₀ h₁).1
        ((hwords h₀ h₁).1.mp hk))
  · ext k
    constructor
    · intro hk
      obtain ⟨h₀, h₁⟩ := hPcol hk
      have hh := (original_profile_proper_flag_words P h₀ (by rwa [hP.1])).2.mp hk
      rcases (native_row_probe_fixed_flags_of_receipt hω ha hw hp hm hP h₀ h₁).2.mp hh with h | h
      · exact Or.inl ((hwords h₀ h₁).2.mpr h)
      · exact Or.inr ⟨hk, h.1⟩
    · rintro (hk | hk)
      · obtain ⟨h₀, h₁⟩ := hBcol hk
        exact (original_profile_proper_flag_words P h₀ (by rwa [hP.1])).2.mpr
          ((native_row_probe_fixed_flags_of_receipt hω ha hw hp hm hP h₀ h₁).2.mpr
            (Or.inl ((hwords h₀ h₁).2.mp hk)))
      · exact hk.1
  · intro k hk he
    obtain ⟨h₀, h₁⟩ := hBcol hk
    have hp₁ := (hwords h₀ h₁).2.mp hk
    have hz : Yw B k = 0 := (native_row_probe_no_seam_flags hω ha hw hp hm h₀ h₁ (Or.inl he)).2
    exact zero_ne_one (hz.symm.trans hp₁)
  · intro k hk q hq hbound
    obtain ⟨h₀, h₁⟩ := hBrow hk
    have hp₁ := native_row_probe_fixed_row_shift hω ha hw hp hm h₀ h₁ hq hbound
      ((hwords h₀ h₁).1.mp hk)
    have hl₀ : 0 < k - q * ω.period := by
      by_contra! hh
      rw [show k - q * ω.period = 0 by omega, Xw_zero] at hp₁
      omega
    have hlK : k - q * ω.period < K := by
      have := mul_nonneg hq hω.period_pos.le
      omega
    exact (hwords hl₀ hlK).1.mpr hp₁
  · intro k hk q hq hbound
    obtain ⟨h₀, h₁⟩ := hBcol hk
    have hp₁ := native_row_probe_fixed_column_shift hω ha hw hp hm h₀ h₁ hq hbound
      ((hwords h₀ h₁).2.mp hk)
    have hlK : k + q * ω.period < K := by
      by_contra! hh
      have he : k + q * ω.period = (span B : ℤ) := by omega
      rw [he, Yw_span (span_pos hB)] at hp₁
      omega
    have hl₀ : 0 < k + q * ω.period := by
      have := mul_nonneg hq hω.period_pos.le
      omega
    exact (hwords hl₀ hlK).2.mpr hp₁

end SkewRestorationBash
