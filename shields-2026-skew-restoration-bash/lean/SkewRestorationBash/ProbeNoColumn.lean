/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.NativeProbeWords
import SkewRestorationBash.NativeProbeFlags

/-!
# Columns of a native row probe at the positive grids

A proper column of the probe profile at the position `k`, `0 < k < span`, is present exactly when the
closed word `Yw` of the probe is `1` there.  At a residue that is not a variable slot the word
repeats the native word of the inner; at the column slot of the cases (a) and (d) the interior
value is `y_j = 0`.  So the probe retains no column at `m p + r` for `1 ≤ m < M` when the native
word is `0` at the residue, or `r` is the column slot.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- The proper columns of a profile at an interior position are the closed word. -/
theorem profile_col_at_iff {n d : ℕ} (P : CornerGluing.Profile n) (cols : Fin n ↪ Fin (d + 1))
    (hcols : ∀ i, ((cols i).val : ℤ) = P.zeta i.castSucc) {k : ℕ}
    (hk0 : 0 < k) (hk : (k : ℤ) < (span P.cells : ℤ)) :
    (∃ c, (cols c).val = k) ↔ Yw P.cells (k : ℤ) = 1 := by
  have h := (original_profile_proper_flag_words P (by exact_mod_cast hk0 : (0 : ℤ) < k) hk).2
  constructor
  · rintro ⟨c, hc⟩
    exact h.mp ⟨c, by have := hcols c; rw [hc] at this; exact this.symm⟩
  · intro hy
    obtain ⟨i, hi⟩ := h.mpr hy
    refine ⟨i, ?_⟩
    have := hcols i
    exact_mod_cast this.trans hi

/-- **The probe retains no column at `m p + r` for `1 ≤ m < M`** when `r` is the column slot of the
case (a) or (d), or when the native word of the inner is `0` at the residue and `r` is not a slot. -/
theorem probe_no_column_at {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t)
    (hp : 2 ≤ ω.period) {M n d : ℕ} (hM : 0 < M)
    (Q : CornerGluing.Profile n) (hQ : ∃ v, Q.cells = translate v (ω.compose (rowCells 0 (M : ℤ))))
    (cols : Fin n ↪ Fin (d + 1)) (hcols : ∀ i, ((cols i).val : ℤ) = Q.zeta i.castSucc)
    {m r : ℕ} (hm1 : 1 ≤ m) (hmM : m < M) (hr : r < ω.period.toNat)
    (habs : ((r : ℤ) = t ∧ (ω.case = .a ∨ ω.case = .d)) ∨ ((r : ℤ) ∉ holesA ω.case s t ∧
      Yw ω.E (natPos ω.period (M : ℤ) ((m * ω.period.toNat + r : ℕ) : ℤ)) = 0)) :
    ¬ ∃ c, (cols c).val = m * ω.period.toNat + r := by
  obtain ⟨v, hv⟩ := hQ
  have hsd : span (ω.compose (rowCells 0 (M : ℤ))) = span Q.cells := by rw [hv, span_translate]
  have hpos := hω.period_pos
  have hwn : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hD : IsConnectedSkew (rowCells 0 (M : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast hM)
  have hDs : span (rowCells 0 (M : ℤ)) = M := by rw [span_rowCells, sub_zero, Int.toNat_natCast]
  have hspanD : (span (ω.compose (rowCells 0 (M : ℤ))) : ℤ) = (M : ℤ) * ω.period + ω.widthZ := by
    rw [MarkedInner.span_compose hD hω, hDs]; rfl
  have hspan : (span Q.cells : ℤ) = (M : ℤ) * ω.period + ω.widthZ := by
    rw [hv, span_translate, hspanD]
  have hk0 : 0 < m * ω.period.toNat + r := by
    have := Nat.mul_pos hm1 (by omega : 0 < ω.period.toNat); omega
  have hkcast : (((m * ω.period.toNat + r : ℕ)) : ℤ) = (m : ℤ) * ω.period + r := by
    push_cast; rw [hpcast]
  have hk : (((m * ω.period.toNat + r : ℕ)) : ℤ) < (span Q.cells : ℤ) := by
    rw [hkcast, hspan]
    have hrp : (r : ℤ) < ω.period := by rw [← hpcast]; exact_mod_cast hr
    have hmM' : (m : ℤ) + 1 ≤ M := by exact_mod_cast hmM
    nlinarith
  rw [profile_col_at_iff Q cols hcols hk0 hk, hv]
  have hYt : Yw (translate v (ω.compose (rowCells 0 (M : ℤ)))) (((m * ω.period.toNat + r : ℕ)) : ℤ) =
      Yw (ω.compose (rowCells 0 (M : ℤ))) (((m * ω.period.toNat + r : ℕ)) : ℤ) := by
    have hkD : (((m * ω.period.toNat + r : ℕ)) : ℤ) <
        (span (ω.compose (rowCells 0 (M : ℤ))) : ℤ) := by
      have : (span Q.cells : ℤ) = (span (ω.compose (rowCells 0 (M : ℤ))) : ℤ) := by
        rw [hv, span_translate]
      omega
    have hDc : IsConnectedSkew (ω.compose (rowCells 0 (M : ℤ))) := hω.isConnectedSkew_compose hD
    have hne : (((m * ω.period.toNat + r : ℕ)) : ℤ) ≠ 0 := by omega
    have hne2 : (((m * ω.period.toNat + r : ℕ)) : ℤ) ≠ (span (ω.compose (rowCells 0 (M : ℤ))) : ℤ) :=
      hkD.ne
    have hsT : (span (translate v (ω.compose (rowCells 0 (M : ℤ)))) : ℤ) =
        (span (ω.compose (rowCells 0 (M : ℤ))) : ℤ) := by rw [span_translate]
    unfold Yw
    rw [hsT]
    simp only [hne, hne2, if_false]
    exact wordA_translate hDc v (by omega) hkD
  rw [hYt]
  intro hY
  have hkM : (m * ω.period.toNat + r : ℤ) ≤ (span (ω.compose (rowCells 0 (M : ℤ))) : ℤ) := by
    rw [hsd]; push_cast at hk ⊢; rw [hpcast] at hk ⊢; omega
  obtain ⟨hnat, hport⟩ := native_row_probe_words hω hph hp hM
  rw [hkcast] at hY
  have hrp : (r : ℤ) < ω.period := by rw [← hpcast]; exact_mod_cast hr
  rcases habs with ⟨hrt, hcase⟩ | ⟨hns, hyE⟩
  · have hm0 : (0 : ℤ) ≤ m := by positivity
    have hmM' : (m : ℤ) ≤ M := by exact_mod_cast hmM.le
    have h := hport (m : ℤ) hm0 hmM'
    have h1 : ¬ ((m : ℤ) = M) := by omega
    have h2 : ¬ ((m : ℤ) = 0) := by omega
    simp only [h1, h2, if_false] at h
    rw [hrt] at hY
    rcases hcase with hc | hc
    · simp only [hc, portDecode, if_false, Prod.mk.injEq] at h
      omega
    · simp only [hc, portDecode, if_false, Prod.mk.injEq] at h
      omega
  · have hmod : (((m * ω.period.toNat + r : ℕ)) : ℤ) % ω.period = r := by
      rw [hkcast, show (m : ℤ) * ω.period + r = r + (m : ℤ) * ω.period by ring,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) hrp]
    have hkM2 : (((m * ω.period.toNat + r : ℕ)) : ℤ) ≤
        (span (ω.compose (rowCells 0 (M : ℤ))) : ℤ) := by
      rw [hsd]; exact hk.le
    have := (hnat _ (by positivity) hkM2).2 (by rw [hmod]; exact hns)
    have hyE' : Yw (ω.compose (rowCells 0 (M : ℤ))) ((m : ℤ) * ω.period + r) = 0 := by
      rw [← hkcast, this]; exact hyE
    rw [hyE'] at hY
    exact absurd hY (by norm_num)

end SkewRestorationBash
