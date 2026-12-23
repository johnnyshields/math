/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.NativeProbeWords
import SkewRestorationBash.NativeProbeFlags

/-!
# A longer native row probe agrees with a shorter one below the shorter span

For a legal mark of any width and any attachment case, the closed words of the `M`-block row probe
and of the `m`-block row probe, `m < M`, agree at every coordinate `0 < k < m p + w` off the variable
slots.  Below `m p` the two composites read the same position of the native word; between `m p` and
the span of the shorter probe, each composite repeats its own word with period `p` off the slots.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

theorem natPos_eq_of_le {f : ℤ} (hf : 0 < f) {m M k : ℤ} (_hm : 1 ≤ m) (hmM : m ≤ M)
    (hk : k ≤ m * f) : natPos f m k = natPos f M k := by
  unfold natPos
  by_cases h0 : k ≤ 0
  · simp [h0]
  · simp only [h0, ite_false]
    have h1 : (k - 1) / f < m := by
      rw [Int.ediv_lt_iff_lt_mul hf]; nlinarith
    have h2 : min ((k - 1) / f) (m - 1) = (k - 1) / f := min_eq_left (by omega)
    have h3 : min ((k - 1) / f) (M - 1) = (k - 1) / f := min_eq_left (by omega)
    rw [h2, h3]

/-- **Prefix agreement of native row probes.** -/
theorem native_probe_words_agree {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {m M : ℕ} (hm : 0 < m) (hmM : m < M) :
    ∀ k : ℤ, 0 < k → k < (m : ℤ) * ω.period + ω.widthZ →
      (k % ω.period ∉ holesB ω.case s t →
        Xw (nativeRowProbe ω M) k = Xw (nativeRowProbe ω m) k) ∧
      (k % ω.period ∉ holesA ω.case s t →
        Yw (nativeRowProbe ω M) k = Yw (nativeRowProbe ω m) k) := by
  have hM : 0 < M := hm.trans hmM
  have hpos := hω.period_pos
  have hwn : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hDm : IsConnectedSkew (rowCells 0 (m : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hDM : IsConnectedSkew (rowCells 0 (M : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast hM)
  have hspm : (span (nativeRowProbe ω m) : ℤ) = (m : ℤ) * ω.period + ω.widthZ := by
    have h : span (rowCells 0 (m : ℤ)) = m := by rw [span_rowCells, sub_zero, Int.toNat_natCast]
    unfold nativeRowProbe
    rw [MarkedInner.span_compose hDm hω, h]; rfl
  have hspM : (span (nativeRowProbe ω M) : ℤ) = (M : ℤ) * ω.period + ω.widthZ := by
    have h : span (rowCells 0 (M : ℤ)) = M := by rw [span_rowCells, sub_zero, Int.toNat_natCast]
    unfold nativeRowProbe
    rw [MarkedInner.span_compose hDM hω, h]; rfl
  have hmM' : (m : ℤ) < M := by exact_mod_cast hmM
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  simp only [nativeRowProbe] at hspm hspM ⊢
  obtain ⟨hnatm, -⟩ := native_row_probe_words hω hph hp hm
  obtain ⟨hnatM, -⟩ := native_row_probe_words hω hph hp hM
  obtain ⟨hAm, hBm⟩ := hω.periodExcept_both hph hDm
  obtain ⟨hAM, hBM⟩ := hω.periodExcept_both hph hDM
  intro k
  induction' hn : k.toNat using Nat.strong_induction_on with n ih generalizing k
  intro hk0 hkS
  have hkn : k = (n : ℤ) := by omega
  by_cases hbase : k ≤ (m : ℤ) * ω.period
  · -- below the shorter grid: the same native position
    have hkm : k ≤ (span (MarkedInner.compose (rowCells 0 (m : ℤ)) ω) : ℤ) := by omega
    have hkM : k ≤ (span (MarkedInner.compose (rowCells 0 (M : ℤ)) ω) : ℤ) := by
      have := mul_le_mul_of_nonneg_right hmM'.le hpos.le
      omega
    have hnp : natPos ω.period m k = natPos ω.period M k :=
      natPos_eq_of_le hpos hm1 hmM'.le hbase
    constructor
    · intro hs
      rw [(hnatM k hk0.le hkM).1 hs, (hnatm k hk0.le hkm).1 hs, hnp]
    · intro hs
      rw [(hnatM k hk0.le hkM).2 hs, (hnatm k hk0.le hkm).2 hs, hnp]
  · -- above: both composites repeat their words with period `p`
    rw [not_le] at hbase
    have hkp : 1 ≤ k - ω.period := by nlinarith
    have hkp' : k - ω.period < (m : ℤ) * ω.period := by omega
    have hmod : (k - ω.period) % ω.period = k % ω.period := by
      rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]
    have hrec := ih (k - ω.period).toNat (by omega) (k - ω.period) rfl (by omega) (by omega)
    rw [hmod] at hrec
    have hMp : 0 < (M : ℤ) * ω.period := mul_pos (by exact_mod_cast hM) hpos
    have hmp : 0 < (m : ℤ) * ω.period := mul_pos (by exact_mod_cast hm) hpos
    have hsM1 : 1 ≤ span (MarkedInner.compose (rowCells 0 (M : ℤ)) ω) := by omega
    have hsm1 : 1 ≤ span (MarkedInner.compose (rowCells 0 (m : ℤ)) ω) := by omega
    constructor
    · intro hs
      have e1 := hBM (k - ω.period) (by
        simp only [Finset.mem_Icc]
        refine ⟨hkp, ?_⟩
        rw [hpcast]; push_cast [Nat.cast_sub hsM1]
        have := mul_le_mul_of_nonneg_right hmM'.le hpos.le
        omega) (by rw [hpcast, hmod]; exact hs)
      have e2 := hBm (k - ω.period) (by
        simp only [Finset.mem_Icc]
        refine ⟨hkp, ?_⟩
        rw [hpcast]; push_cast [Nat.cast_sub hsm1]; omega) (by rw [hpcast, hmod]; exact hs)
      rw [hpcast, sub_add_cancel] at e1 e2
      have hkM : k < (span (MarkedInner.compose (rowCells 0 (M : ℤ)) ω) : ℤ) := by
        have := mul_le_mul_of_nonneg_right hmM'.le hpos.le
        omega
      rw [Xw_of_mem (by omega) hkM, Xw_of_mem (by omega) (by omega), ← e1, ← e2,
        ← Xw_of_mem hkp (by omega), ← Xw_of_mem hkp (by omega)]
      exact (hrec.1 hs)
    · intro hs
      have e1 := hAM (k - ω.period) (by
        simp only [Finset.mem_Icc]
        refine ⟨hkp, ?_⟩
        rw [hpcast]; push_cast [Nat.cast_sub hsM1]
        have := mul_le_mul_of_nonneg_right hmM'.le hpos.le
        omega) (by rw [hpcast, hmod]; exact hs)
      have e2 := hAm (k - ω.period) (by
        simp only [Finset.mem_Icc]
        refine ⟨hkp, ?_⟩
        rw [hpcast]; push_cast [Nat.cast_sub hsm1]; omega) (by rw [hpcast, hmod]; exact hs)
      rw [hpcast, sub_add_cancel] at e1 e2
      have hkM : k < (span (MarkedInner.compose (rowCells 0 (M : ℤ)) ω) : ℤ) := by
        have := mul_le_mul_of_nonneg_right hmM'.le hpos.le
        omega
      rw [Yw_of_mem (by omega) hkM, Yw_of_mem (by omega) (by omega), ← e1, ← e2,
        ← Yw_of_mem hkp (by omega), ← Yw_of_mem hkp (by omega)]
      exact (hrec.2 hs)

end SkewRestorationBash
