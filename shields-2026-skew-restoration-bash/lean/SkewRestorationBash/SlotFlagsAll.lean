/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotWordsAll

/-!
# Flag relations of a long and a short native row probe at a row slot, attachments (a) and (c)

The row slot `s` of attachments (a) and (c) reads the row's own first bit `x_j`.  For a long and a
short native row probe the proper rows of the long one below the span of the short one are proper
rows of the short one, the proper columns of the short one are proper columns of the long one, the
long one retains no row at `m p + s`, and the short one retains it.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- The row slot of attachments (a), (c) reads the row's own first bit. -/
theorem probe_slot_x_ac {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t)
    (hp : 2 ≤ ω.period) (hac : ω.case = .a ∨ ω.case = .c) {M : ℕ} (hM : 0 < M) {j : ℤ}
    (hj0 : 0 ≤ j) (hjM : j ≤ (M : ℤ)) :
    Xw (nativeRowProbe ω M) (j * ω.period + s) = if j = (M : ℤ) then 1 else 0 := by
  have h := probe_ports hω hph hp hM hj0 hjM
  rcases hac with hc | hc <;> simp only [portDecode, hc, Prod.mk.injEq] at h <;> exact h.1

/-- **Flag relations of a long and a short native row probe, row slot.** -/
theorem native_probe_flag_relations_ac {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (hac : ω.case = .a ∨ ω.case = .c) {m M n r d : ℕ}
    (hm : 0 < m) (hmM : m < M) (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m))
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω M))
    (R C : Fin (n + 1) ↪ Fin (d + 1)) (R' C' : Fin (r + 1) ↪ Fin (d + 1))
    (hR : ∀ i, ((R i).val : ℤ) = P.xi i) (hC : ∀ i, ((C i).val : ℤ) = P.zeta i)
    (hR' : ∀ i, ((R' i).val : ℤ) = Q.xi i) (hC' : ∀ i, ((C' i).val : ℤ) = Q.zeta i) :
    (∀ i : Fin r, ((R' i.succ).val : ℤ) < (m : ℤ) * ω.period + ω.widthZ →
      ∃ j : Fin n, R j.succ = R' i.succ) ∧
    (∀ j : Fin n, ∃ i : Fin r, C' i.castSucc = C j.castSucc) ∧
    (∀ j : Fin n, ((C j.castSucc).val : ℤ) < (m : ℤ) * ω.period + ω.widthZ) ∧
    (∀ i : Fin r, ((R' i.succ).val : ℤ) ≠ (m : ℤ) * ω.period + s) := by
  have hM0 : 0 < M := hm.trans hmM
  have hpos := hω.period_pos
  have hmM' : (m : ℤ) < M := by exact_mod_cast hmM
  have hmle : (m : ℤ) ≤ M := hmM'.le
  obtain ⟨hSP, hwP⟩ := native_probe_profile_words hω hm P hP
  obtain ⟨hSQ, hwQ⟩ := native_probe_profile_words hω hM0 Q hQ
  have hslot := probe_slot_x_ac hω hph hp hac hM0 (j := (m : ℤ)) (by positivity) hmle
  rw [ite_eq_right (by omega)] at hslot
  refine ⟨fun i hi => ?_, fun j => ?_, fun j => ?_, fun i hi => ?_⟩
  · have hr := (profile_beta_range' Q i).1
    have hk : ((R' i.succ).val : ℤ) = Q.xi i.succ := hR' i.succ
    rw [hSQ] at hr
    have hk0 : (0 : ℤ) < ((R' i.succ).val : ℤ) := by rw [hk]; exact hr.1
    have hkM : ((R' i.succ).val : ℤ) < (M : ℤ) * ω.period + ω.widthZ := by rw [hk]; exact hr.2
    have hX : Xw (nativeRowProbe ω M) ((R' i.succ).val : ℤ) = 1 :=
      ((hwQ _ hk0 hkM).1).mp ⟨i, hk.symm⟩
    have hne : ((R' i.succ).val : ℤ) ≠ (m : ℤ) * ω.period + s := by
      intro h
      rw [h, hslot] at hX
      exact absurd hX (by norm_num)
    have hXm : Xw (nativeRowProbe ω m) ((R' i.succ).val : ℤ) = 1 := by
      rw [← native_probe_X_agree hω hph hp hm hmM hk0 hi (Or.inr (Or.inr hne))]; exact hX
    obtain ⟨j, hj⟩ := ((hwP _ hk0 hi).1).mpr hXm
    refine ⟨j, Fin.ext ?_⟩
    have hj' : P.xi j.succ = ((R' i.succ).val : ℤ) := hj
    have h1 := hR j.succ
    rw [hj'] at h1
    exact_mod_cast h1
  · have hr := (profile_beta_range' P j).2
    have hk : ((C j.castSucc).val : ℤ) = P.zeta j.castSucc := hC j.castSucc
    rw [hSP] at hr
    have hk0 : (0 : ℤ) < ((C j.castSucc).val : ℤ) := by rw [hk]; exact hr.1
    have hkS : ((C j.castSucc).val : ℤ) < (m : ℤ) * ω.period + ω.widthZ := by rw [hk]; exact hr.2
    have hY : Yw (nativeRowProbe ω m) ((C j.castSucc).val : ℤ) = 1 :=
      ((hwP _ hk0 hkS).2).mp ⟨j, hk.symm⟩
    have hkM : ((C j.castSucc).val : ℤ) < (M : ℤ) * ω.period + ω.widthZ := by
      have := mul_le_mul_of_nonneg_right hmM'.le hpos.le
      omega
    have hYM : Yw (nativeRowProbe ω M) ((C j.castSucc).val : ℤ) = 1 := by
      rw [native_probe_Y_agree hω hph hp hm hmM hk0 hkS
        (hac.elim Or.inl (fun h => Or.inr (Or.inl h)))]; exact hY
    obtain ⟨i, hi⟩ := ((hwQ _ hk0 hkM).2).mpr hYM
    refine ⟨i, Fin.ext ?_⟩
    have hi' : Q.zeta i.castSucc = ((C j.castSucc).val : ℤ) := hi
    have h1 := hC' i.castSucc
    rw [hi'] at h1
    exact_mod_cast h1
  · have hr := (profile_beta_range' P j).2
    rw [hSP] at hr
    have hk : ((C j.castSucc).val : ℤ) = P.zeta j.castSucc := hC j.castSucc
    rw [hk]; exact hr.2
  · have hr := (profile_beta_range' Q i).1
    have hk : ((R' i.succ).val : ℤ) = Q.xi i.succ := hR' i.succ
    rw [hSQ] at hr
    have hk0 : (0 : ℤ) < ((R' i.succ).val : ℤ) := by rw [hk]; exact hr.1
    have hkM : ((R' i.succ).val : ℤ) < (M : ℤ) * ω.period + ω.widthZ := by rw [hk]; exact hr.2
    have hX : Xw (nativeRowProbe ω M) ((R' i.succ).val : ℤ) = 1 :=
      ((hwQ _ hk0 hkM).1).mp ⟨i, hk.symm⟩
    rw [hi, hslot] at hX
    exact absurd hX (by norm_num)

/-- **Flag relations at the terminal row slot, attachments (a) and (c).** -/
theorem native_probe_flag_relations_terminal_ac {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (hac : ω.case = .a ∨ ω.case = .c)
    (hsw : s = ω.widthZ) {m M n r d : ℕ} (hm : 0 < m) (hmM : m < M) (P : CornerGluing.Profile n)
    (Q : CornerGluing.Profile r)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m))
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω M))
    (R C : Fin (n + 1) ↪ Fin (d + 1)) (R' C' : Fin (r + 1) ↪ Fin (d + 1))
    (hR : ∀ i, ((R i).val : ℤ) = P.xi i) (hC : ∀ i, ((C i).val : ℤ) = P.zeta i)
    (hR' : ∀ i, ((R' i).val : ℤ) = Q.xi i) (hC' : ∀ i, ((C' i).val : ℤ) = Q.zeta i) :
    (∀ j : Fin n, ∃ i : Fin r, R' i.succ = R j.succ) ∧
    (∀ i : Fin r, ((C' i.castSucc).val : ℤ) < (m : ℤ) * ω.period + ω.widthZ →
      ∃ j : Fin n, C j.castSucc = C' i.castSucc) := by
  have hM0 : 0 < M := hm.trans hmM
  have hpos := hω.period_pos
  have hmM' : (m : ℤ) < M := by exact_mod_cast hmM
  obtain ⟨hSP, hwP⟩ := native_probe_profile_words hω hm P hP
  obtain ⟨hSQ, hwQ⟩ := native_probe_profile_words hω hM0 Q hQ
  refine ⟨fun j => ?_, fun i hi => ?_⟩
  · have hr := (profile_beta_range' P j).1
    have hk : ((R j.succ).val : ℤ) = P.xi j.succ := hR j.succ
    rw [hSP] at hr
    have hk0 : (0 : ℤ) < ((R j.succ).val : ℤ) := by rw [hk]; exact hr.1
    have hkS : ((R j.succ).val : ℤ) < (m : ℤ) * ω.period + ω.widthZ := by rw [hk]; exact hr.2
    have hX : Xw (nativeRowProbe ω m) ((R j.succ).val : ℤ) = 1 :=
      ((hwP _ hk0 hkS).1).mp ⟨j, hk.symm⟩
    have hkM : ((R j.succ).val : ℤ) < (M : ℤ) * ω.period + ω.widthZ := by
      have := mul_le_mul_of_nonneg_right hmM'.le hpos.le
      omega
    have hne : ((R j.succ).val : ℤ) ≠ (m : ℤ) * ω.period + s := by
      intro h; rw [hsw] at h; omega
    have hXM : Xw (nativeRowProbe ω M) ((R j.succ).val : ℤ) = 1 := by
      rw [native_probe_X_agree hω hph hp hm hmM hk0 hkS (Or.inr (Or.inr hne))]; exact hX
    obtain ⟨i, hi⟩ := ((hwQ _ hk0 hkM).1).mpr hXM
    refine ⟨i, Fin.ext ?_⟩
    have hi' : Q.xi i.succ = ((R j.succ).val : ℤ) := hi
    have h1 := hR' i.succ
    rw [hi'] at h1
    exact_mod_cast h1
  · have hr := (profile_beta_range' Q i).2
    have hk : ((C' i.castSucc).val : ℤ) = Q.zeta i.castSucc := hC' i.castSucc
    rw [hSQ] at hr
    have hk0 : (0 : ℤ) < ((C' i.castSucc).val : ℤ) := by rw [hk]; exact hr.1
    have hkM : ((C' i.castSucc).val : ℤ) < (M : ℤ) * ω.period + ω.widthZ := by rw [hk]; exact hr.2
    have hY : Yw (nativeRowProbe ω M) ((C' i.castSucc).val : ℤ) = 1 :=
      ((hwQ _ hk0 hkM).2).mp ⟨i, hk.symm⟩
    have hYm : Yw (nativeRowProbe ω m) ((C' i.castSucc).val : ℤ) = 1 := by
      rw [← native_probe_Y_agree hω hph hp hm hmM hk0 hi
        (hac.elim Or.inl (fun h => Or.inr (Or.inl h)))]; exact hY
    obtain ⟨j, hj⟩ := ((hwP _ hk0 hi).2).mpr hYm
    refine ⟨j, Fin.ext ?_⟩
    have hj' : P.zeta j.castSucc = ((C' i.castSucc).val : ℤ) := hj
    have h1 := hC j.castSucc
    rw [hj'] at h1
    exact_mod_cast h1

end SkewRestorationBash
