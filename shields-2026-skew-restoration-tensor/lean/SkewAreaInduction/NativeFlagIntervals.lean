-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/NativeFlagIntervals.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/NativeFlagIntervals.lean (dependency closure of the cell admission)
import SkewGluing.Decoder

/-!
# Native coordinates in a shorter terminal interval

The final partial period is retained on restricting a marked word to a terminal interval.
The initial seam is a separate case: position zero has true closed caps, while a positive
period-grid seam reads the native position equal to the period.
-/

namespace SkewAreaInduction

open SkewGluing

/-- Removing `a` whole periods before a positive position preserves its native position,
including when the final partial block limits the quotient. -/
theorem natPos_suffix_of_pos {f a b k : ℤ} (hf : 0 < f) (ha : 0 ≤ a) (hk : 0 < k) :
    natPos f (a + b) (k + a * f) = natPos f b k := by
  let j := (k - 1) / f
  have hj₀ : j * f ≤ k - 1 := (Int.le_ediv_iff_mul_le hf).mp le_rfl
  have hj₁ : k - 1 < (j + 1) * f :=
    (Int.ediv_lt_iff_lt_mul hf).mp (show (k - 1) / f < j + 1 by omega)
  have hd : (k + a * f - 1) / f = j + a := by
    apply ediv_eq_of_bounds hf
    · rw [add_mul]
      omega
    · rw [show j + a + 1 = (j + 1) + a by omega, add_mul]
      omega
  have hk' : 0 < k + a * f := add_pos_of_pos_of_nonneg hk (mul_nonneg ha hf.le)
  simp only [natPos, ite_eq_right (not_le.mpr hk), ite_eq_right (not_le.mpr hk'), hd]
  change k + a * f - f * min (j + a) (a + b - 1) = k - f * min j (b - 1)
  rcases le_total j (b - 1) with h | h
  · rw [min_eq_left h, min_eq_left (show j + a ≤ a + b - 1 by omega)]
    ring
  · rw [min_eq_right h, min_eq_right (show a + b - 1 ≤ j + a by omega)]
    ring

/-- A positive period-grid seam is the last native position of its preceding period.
This is not a statement identifying its two flags with the initial caps. -/
theorem natPos_suffix_seam {f a b : ℤ} (hf : 0 < f) (ha : 0 < a) (hb : 0 ≤ b) :
    natPos f (a + b) (a * f) = f := by
  have hp := mul_pos ha hf
  have hn : (a * f - 1) / f = a - 1 := by
    apply ediv_eq_of_bounds hf
    · rw [sub_mul, one_mul]
      omega
    · rw [sub_add_cancel]
      omega
  rw [natPos, ite_eq_right (not_le.mpr hp), hn, min_eq_left (by omega)]
  ring

/-- Every nonvariable position strictly after the new initial seam is a literal shifted
flag of the shorter actual composition. Width and the whole terminal partial block agree. -/
theorem native_words_suffix_of_pos {ω : MarkedInner} (hω : ω.IsLegal)
    {s t : ℤ} (hph : ω.HasPhases s t) (hf : 2 ≤ ω.period) {D E : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) {a k : ℤ}
    (ha : 0 ≤ a) (hm : (span D : ℤ) = a + span E) (hk : 0 < k)
    (hN : k ≤ (span (ω.compose E) : ℤ)) :
    (k % ω.period ∉ holesB ω.case s t → Xw (ω.compose D) (k + a * ω.period) =
      Xw (ω.compose E) k) ∧
    (k % ω.period ∉ holesA ω.case s t → Yw (ω.compose D) (k + a * ω.period) =
      Yw (ω.compose E) k) := by
  have hp := hω.period_pos
  have hd := MarkedInner.span_compose hD hω
  have he := MarkedInner.span_compose hE hω
  rw [hm, add_mul] at hd
  have hk₀ := (add_nonneg hk.le (mul_nonneg ha hp.le))
  have hk₁ : k + a * ω.period ≤ (span (ω.compose D) : ℤ) := by omega
  have hres : (k + a * ω.period) % ω.period = k % ω.period := Int.add_mul_emod_self_right ..
  have hpos : natPos ω.period (span D) (k + a * ω.period) =
      natPos ω.period (span E) k := by
    rw [hm]
    exact natPos_suffix_of_pos hp ha hk
  obtain ⟨hX, hY⟩ := hω.compose_native hph hf hD _ hk₀ hk₁
  obtain ⟨gX, gY⟩ := hω.compose_native hph hf hE _ hk.le hN
  rw [hres, hpos] at hX hY
  exact ⟨fun h => (hX h).trans (gX h).symm, fun h => (hY h).trans (gY h).symm⟩

/-- The composite with the origin cell is the literal marked inner. -/
theorem compose_zero_cell (ω : MarkedInner) :
    ω.compose ({(0, 0)} : Diagram) = ω.E := by
  rw [ω.compose_singleton']
  have hlo : diagLo ({(0, 0)} : Diagram) 0 = 0 := by decide
  have hhi : diagHi ({(0, 0)} : Diagram) 0 = 0 := by decide
  have h : ω.origin ({(0, 0)} : Diagram) (0, 0) = 0 := by
    cases hc : ω.case <;> simp [MarkedInner.origin, hc, content, hlo, hhi]
  rw [h, SkewGluing.translate_zero]

/-- At a period-grid seam, each nonvariable word agrees with its true initial cap.
A zero-tail slot on the other word is read as a variable port, not hidden in the generic basis. -/
theorem native_period_seam_nonvariable {ω : MarkedInner} (hω : ω.IsLegal)
    {s t : ℤ} (hph : ω.HasPhases s t) :
    (0 ∉ holesB ω.case s t → Xw ω.E ω.period = 0) ∧
    (0 ∉ holesA ω.case s t → Yw ω.E ω.period = 1) := by
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hph⟩
  · have hc := (show ω.IsLegalEmpty from ⟨hω, hW⟩).case_a
    simp [hc, holesA, holesB]
  · let h : ω.IsLegalNonempty := ⟨hω, hW⟩
    have hE := hω.1.1
    have hf := hω.period_pos
    have hw := h.width_pos
    have hspan : (span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
    have hNs : ω.period ≤ (span ω.E : ℤ) := by omega
    have hprev : hwd ω.E (ω.period - 1) = 1 := by
      rw [hwd_eq_height hE (by omega) (by omega), height]
      have hc := h.lo_pred_period_eq_hi
      unfold MarkedInner.lo MarkedInner.hi at hc
      omega
    have hstep : hwd ω.E ω.period = 1 + (Yw ω.E ω.period - Xw ω.E ω.period) := by
      have e := hwd_succ ω.E (k := ω.period - 1) (by omega)
      simpa only [sub_add_cancel, hprev] using e
    have hcur : hwd ω.E ω.period = 1 + ω.dHi 0 - ω.dLo 0 := by
      rw [hwd_eq_height hE hf.le (by omega), height]
      have he := h.lo_zero
      unfold MarkedInner.dHi MarkedInner.dLo MarkedInner.lo MarkedInner.hi at *
      simp only [zero_add] at *
      omega
    have hside := h.dLo_zero_le
    have htail : ω.TailUpper 0 ↔ 0 < t := hph.2.2.2.2.2 0 le_rfl (by omega)
    have hX := Xw_bit hE hf.le hNs
    have hY := Yw_bit hE hf.le hNs
    by_cases ht : 0 < t
    · have htail' := htail.mpr ht
      unfold MarkedInner.TailUpper at htail'
      have hpos : 0 < ω.dHi 0 - ω.dLo 0 := by rcases htail' with h | h <;> omega
      obtain h₀ | h₁ := hX
      · obtain hY₀ | hY₁ := hY
        · omega
        · exact ⟨fun _ => h₀, fun _ => hY₁⟩
      · rcases hY with h | h <;> omega
    · have ht₀ : t = 0 := le_antisymm (not_lt.mp ht) hph.2.2.1
      subst t
      have hn : ¬ ω.TailUpper 0 := fun h => (lt_irrefl _ (htail.mp h))
      unfold MarkedInner.TailUpper at hn
      have hXY : Xw ω.E ω.period = Yw ω.E ω.period := by omega
      let O : Diagram := {(0, 0)}
      have hrow : rowCells 0 1 = O := by decide
      have hO : IsConnectedSkew O := hrow ▸ isConnectedSkew_rowCells (by norm_num : (0 : ℤ) < 1)
      have hOspan : span O = 1 := by decide
      have hcap : Yw O 1 = 0 := by
        have h := Yw_span (span_pos hO)
        simpa only [hOspan, Nat.cast_one] using h
      have hp := hω.compose_ports (Or.inr ⟨hW, hph⟩) hO 1 (by norm_num)
        (by rw [hOspan]; norm_num)
      have hco : ω.compose O = ω.E := compose_zero_cell ω
      rw [hco] at hp
      have hy := congrArg Prod.snd hp
      cases hc : ω.case
      · have he : Yw ω.E ω.period = 0 := by simpa [portDecode, hc, hcap] using hy
        exact ⟨fun _ => hXY.trans he, fun hh => (hh (by simp [holesA])).elim⟩
      · have he : Xw ω.E ω.period = 1 := by
          simp only [portDecode, hc, one_mul, add_zero, hcap] at hy
          omega
        exact ⟨fun hh => (hh (by simp [holesB])).elim, fun _ => hXY.symm.trans he⟩
      · have he : Xw ω.E ω.period = 1 := by
          simp only [portDecode, hc, one_mul, add_zero, hcap] at hy
          omega
        exact ⟨fun hh => (hh (by simp [holesB])).elim, fun _ => hXY.symm.trans he⟩
      · have he : Yw ω.E ω.period = 0 := by simpa [portDecode, hc, hcap] using hy
        exact ⟨fun _ => hXY.trans he, fun hh => (hh (by simp [holesA])).elim⟩

/-- The complete generic flags on any actual terminal interval are the translated generic
flags of the shorter composition, including the first seam and the partial last period. -/
theorem native_words_suffix {ω : MarkedInner} (hω : ω.IsLegal)
    {s t : ℤ} (hph : ω.HasPhases s t) (hf : 2 ≤ ω.period) {D E : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) {a k : ℤ}
    (ha : 0 ≤ a) (hm : (span D : ℤ) = a + span E) (hk : 0 ≤ k)
    (hN : k ≤ (span (ω.compose E) : ℤ)) :
    (k % ω.period ∉ holesB ω.case s t → Xw (ω.compose D) (k + a * ω.period) =
      Xw (ω.compose E) k) ∧
    (k % ω.period ∉ holesA ω.case s t → Yw (ω.compose D) (k + a * ω.period) =
      Yw (ω.compose E) k) := by
  rcases lt_or_eq_of_le hk with hk | rfl
  · exact native_words_suffix_of_pos hω hph hf hD hE ha hm hk hN
  simp only [zero_add, Int.zero_emod, Xw_zero, Yw_zero]
  rcases lt_or_eq_of_le ha with ha | rfl
  · have hp := hω.period_pos
    have hF := MarkedInner.span_compose hD hω
    have hF' := MarkedInner.span_compose hE hω
    rw [hm, add_mul] at hF
    have hle : a * ω.period ≤ (span (ω.compose D) : ℤ) := by omega
    obtain ⟨hX, hY⟩ := hω.compose_native hph hf hD _ (mul_nonneg ha.le hp.le) hle
    have hnat : natPos ω.period (span D) (a * ω.period) = ω.period := by
      rw [hm]
      exact natPos_suffix_seam hp ha (by positivity)
    rw [Int.mul_emod_left, hnat] at hX hY
    obtain ⟨hX₀, hY₀⟩ := native_period_seam_nonvariable hω hph
    exact ⟨fun hx => (hX hx).trans (hX₀ hx), fun hy => (hY hy).trans (hY₀ hy)⟩
  · simp [Xw_zero, Yw_zero]

/-- The generic first full period does not depend on the number of later copies. -/
theorem native_words_first_period {ω : MarkedInner} (hω : ω.IsLegal)
    {s t : ℤ} (hph : ω.HasPhases s t) (hf : 2 ≤ ω.period) {D E : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) {k : ℤ}
    (hk : 0 ≤ k) (hkp : k < ω.period) :
    (k % ω.period ∉ holesB ω.case s t → Xw (ω.compose D) k = Xw (ω.compose E) k) ∧
    (k % ω.period ∉ holesA ω.case s t → Yw (ω.compose D) k = Yw (ω.compose E) k) := by
  have hp := hω.period_pos
  have hw : 0 ≤ (ω.width : ℤ) := by positivity
  have bound {O : Diagram} (hO : IsConnectedSkew O) : k ≤ (span (ω.compose O) : ℤ) := by
    have ho := span_pos hO
    have hm := mul_le_mul_of_nonneg_right ho hp.le
    rw [one_mul] at hm
    rw [MarkedInner.span_compose hO hω]
    omega
  have npos {m : ℤ} (hm : 1 ≤ m) : natPos ω.period m k = k := by
    by_cases hz : k = 0
    · simp [hz, natPos]
    have hq : (k - 1) / ω.period = 0 := by
      apply ediv_eq_of_bounds hp <;> simp <;> omega
    rw [natPos, ite_eq_right (by omega : ¬ k ≤ 0), hq, min_eq_left (by omega), mul_zero, sub_zero]
  obtain ⟨hX, hY⟩ := hω.compose_native hph hf hD k hk (bound hD)
  obtain ⟨gX, gY⟩ := hω.compose_native hph hf hE k hk (bound hE)
  rw [npos (span_pos hD)] at hX hY
  rw [npos (span_pos hE)] at gX gY
  exact ⟨fun h => (hX h).trans (gX h).symm, fun h => (hY h).trans (gY h).symm⟩

private theorem closedWords_rotate {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ}
    (hk₀ : 0 ≤ k) (hkN : k ≤ (span D : ℤ)) :
    Xw (rotate D) ((span D : ℤ) - k) = Yw D k ∧
    Yw (rotate D) ((span D : ℤ) - k) = Xw D k := by
  have hp := span_pos hD
  have hr : span (rotate D) = span D := span_rotate
  rcases eq_or_lt_of_le hk₀ with he | hl
  · subst k
    rw [sub_zero, ← hr]
    exact ⟨(Xw_span (span_pos (isConnectedSkew_rotate hD))).trans (Yw_zero D).symm,
      (Yw_span (span_pos (isConnectedSkew_rotate hD))).trans (Xw_zero D).symm⟩
  rcases eq_or_lt_of_le hkN with he | hu
  · subst k
    rw [sub_self]
    exact ⟨(Xw_zero _).trans (Yw_span hp).symm, (Yw_zero _).trans (Xw_span hp).symm⟩
  rw [Xw_of_mem (P := rotate D) (by omega) (by omega),
    Yw_of_mem (P := rotate D) (by omega) (by omega),
    Xw_of_mem (P := D) (by omega) (by omega),
    Yw_of_mem (P := D) (by omega) (by omega),
    wordB_rotate hD, wordA_rotate hD, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

/-- A shorter actual composition has the same closed prefix at nonvariable slots.
The cutoff includes the final partial-period seam, by reflecting the exact suffix
transport with the reflected Mark and its reflected phases. -/
theorem native_words_prefix {ω : MarkedInner} (hω : ω.IsLegal)
    {s t : ℤ} (hph : ω.HasPhases s t) (hf : 2 ≤ ω.period) {D E : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) {a k : ℤ}
    (ha : 0 ≤ a) (hm : (span D : ℤ) = a + span E) (hk₀ : 0 ≤ k)
    (hkN : k ≤ (span (ω.compose E) : ℤ)) :
    (k % ω.period ∉ holesB ω.case s t → Xw (ω.compose D) k = Xw (ω.compose E) k) ∧
    (k % ω.period ∉ holesA ω.case s t → Yw (ω.compose D) k = Yw (ω.compose E) k) := by
  let w := (ω.width : ℤ)
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  have hw : w < ω.period := hω.2.2.1.2
  have hphase : ω.rotate.HasPhases (w - t) (w - s) := by
    rcases hph with ⟨he, rfl, rfl⟩ | ⟨he, hp⟩
    · have hwz : w = 0 := by
        change (span ω.W : ℤ) = 0
        rw [he]
        rfl
      refine Or.inl ⟨?_, by omega, by omega⟩
      · change SkewGluing.rotate (SkewGluing.translate ω.v ω.W) = ∅
        rw [he]
        rfl
    · refine Or.inr ⟨?_, ?_⟩
      · change (rotate ω.upper).Nonempty
        exact (he.image _).image _
      · exact (show ω.IsLegalNonempty from ⟨hω, he⟩).isPhases_rotate hp
  have hbounds : 0 ≤ s ∧ s ≤ w ∧ 0 ≤ t ∧ t ≤ w := by
    rcases hph with ⟨_, rfl, rfl⟩ | ⟨_, hp⟩
    · exact ⟨le_rfl, hw₀, le_rfl, hw₀⟩
    · change 0 ≤ s ∧ s ≤ ω.widthZ ∧ 0 ≤ t ∧ t ≤ ω.widthZ
      exact ⟨by have := hp.1; omega, hp.2.1, hp.2.2.1, by have := hp.2.2.2.1; omega⟩
  have hspanE := MarkedInner.span_compose hE hω
  have hspanD := MarkedInner.span_compose hD hω
  rw [hm, add_mul] at hspanD
  let j := (span (ω.compose E) : ℤ) - k
  have hj₀ : 0 ≤ j := by dsimp only [j]; omega
  have hjN : j ≤ (span (ω.rotate.compose (rotate E)) : ℤ) := by
    rw [MarkedInner.rotate_compose hE.2.1, span_rotate]
    dsimp only [j]
    omega
  have hmatch : j + a * ω.rotate.period = (span (ω.compose D) : ℤ) - k := by
    rw [MarkedInner.period_rotate]
    dsimp only [j]
    omega
  have hkD : k ≤ (span (ω.compose D) : ℤ) :=
    le_trans hkN (by have := mul_nonneg ha hω.period_pos.le; omega)
  have hmod : j % ω.rotate.period = (w - k) % ω.period := by
    rw [MarkedInner.period_rotate]
    change ((span (ω.compose E) : ℤ) - k) % ω.period = _
    rw [hspanE, show (span E : ℤ) * ω.period + (ω.width : ℤ) - k =
      (w - k) + (span E : ℤ) * ω.period by dsimp [w]; ring, Int.add_mul_emod_self_right]
  have refl {c : ℤ} (hc₀ : 0 ≤ c) (hcw : c ≤ w)
      (he : (w - k) % ω.period = w - c) : k % ω.period = c :=
    emod_reflect hc₀ (lt_of_le_of_lt hcw hw) (sub_nonneg.mpr hcw) (by omega) he
  have hrow (h : k % ω.period ∉ holesB ω.case s t) :
      j % ω.rotate.period ∉ holesA ω.rotate.case (w - t) (w - s) := by
    rw [hmod, MarkedInner.rotate_case]
    cases hc : ω.case <;>
      simp only [hc, AttachCase.rotate, holesA, holesB, Finset.mem_singleton,
        Finset.mem_insert, Finset.notMem_empty, not_false_eq_true] at h ⊢
    · exact fun he => h (refl hbounds.1 hbounds.2.1 he)
    · exact fun he => h (refl hbounds.2.2.1 hbounds.2.2.2 he)
    · exact fun he => he.elim
        (fun e => h (Or.inr (refl hbounds.1 hbounds.2.1 e)))
        (fun e => h (Or.inl (refl hbounds.2.2.1 hbounds.2.2.2 e)))
  have hcol (h : k % ω.period ∉ holesA ω.case s t) :
      j % ω.rotate.period ∉ holesB ω.rotate.case (w - t) (w - s) := by
    rw [hmod, MarkedInner.rotate_case]
    cases hc : ω.case <;>
      simp only [hc, AttachCase.rotate, holesA, holesB, Finset.mem_singleton,
        Finset.mem_insert, Finset.notMem_empty, not_false_eq_true] at h ⊢
    · exact fun he => h (refl hbounds.2.2.1 hbounds.2.2.2 he)
    · exact fun he => h (refl hbounds.1 hbounds.2.1 he)
    · exact fun he => he.elim
        (fun e => h (Or.inr (refl hbounds.1 hbounds.2.1 e)))
        (fun e => h (Or.inl (refl hbounds.2.2.1 hbounds.2.2.2 e)))
  obtain ⟨hx, hy⟩ := native_words_suffix (MarkedInner.isLegal_rotate hω) hphase
    (by rwa [MarkedInner.period_rotate]) (isConnectedSkew_rotate hD)
    (isConnectedSkew_rotate hE) ha (by simpa only [span_rotate] using hm) hj₀ hjN
  rw [hmatch, MarkedInner.rotate_compose hD.2.1, MarkedInner.rotate_compose hE.2.1]
    at hx hy
  have hD' := closedWords_rotate (hω.isConnectedSkew_compose hD) hk₀ hkD
  have hE' := closedWords_rotate (hω.isConnectedSkew_compose hE) hk₀ hkN
  exact ⟨fun h => hD'.2.symm.trans ((hy (hrow h)).trans hE'.2),
    fun h => hD'.1.symm.trans ((hx (hcol h)).trans hE'.1)⟩

private theorem upper_mark_flags_extrema {ω : MarkedInner} (h : ω.IsLegalNonempty)
    {s t : ℤ} (hph : ω.IsPhases s t) {k : ℤ} (hk₀ : 0 ≤ k) (hk : k < ω.widthZ) :
    let V := ω.case = .b ∨ ω.case = .c
    diagLo ω.W (minContent ω.E + k) =
      ω.lo (k + ω.period) - ω.rowShift + (if ¬ V ∧ k < t then 1 else 0) ∧
    diagHi ω.W (minContent ω.E + k) =
      ω.hi (k + ω.period) - ω.rowShift - (if V ∧ k < t then 1 else 0) := by
  intro V
  have hlt : k ≤ ω.widthZ - 1 := by omega
  rw [h.diagLo_W hk₀ hlt, h.diagHi_W hk₀ hlt]
  have htail := hph.2.2.2.2.2 k hk₀ hlt
  have ht := h.thin_upper hk₀ hlt
  by_cases hv : V
  · have hV : ω.UpperV := by
      rcases hv with hcase | hcase
      · exact (h.attach.2.1 hcase).2
      · exact (h.attach.2.2.1 hcase).2
    have hlo := h.upperV_dLo hV hk₀ hlt
    rw [ite_eq_right (fun H => H.1 hv), add_zero]
    unfold MarkedInner.TailUpper at htail
    unfold MarkedInner.dLo MarkedInner.dHi at *
    rw [max_eq_right (by omega)]
    constructor
    · rfl
    · by_cases hkt : k < t
      · have hp := htail.mpr hkt
        rw [ite_eq_left ⟨hv, hkt⟩, min_eq_left (by omega)]
        omega
      · have hp : ¬ (ω.lo (k + ω.period) - ω.rowShift - ω.lo k < 0 ∨
            0 < ω.hi (k + ω.period) - ω.rowShift - ω.hi k) := fun H => hkt (htail.mp H)
        push Not at hp
        rw [ite_eq_right (fun H => hkt H.2), sub_zero, min_eq_right (by omega)]
  · have hH : ω.UpperH := by
      cases hc : ω.case
      · exact (h.attach.1 hc).2
      · exact (hv (Or.inl hc)).elim
      · exact (hv (Or.inr hc)).elim
      · exact (h.attach.2.2.2 hc).2
    have hhi := h.upperH_dHi hH hk₀ hlt
    have hn : ¬ (V ∧ k < t) := fun H => hv H.1
    rw [ite_eq_right hn, sub_zero]
    unfold MarkedInner.TailUpper at htail
    unfold MarkedInner.dLo MarkedInner.dHi at *
    rw [min_eq_right (by omega)]
    constructor
    · by_cases hkt : k < t
      · have hp := htail.mpr hkt
        rw [ite_eq_left ⟨hv, hkt⟩, max_eq_left (by omega)]
        omega
      · have hp : ¬ (ω.lo (k + ω.period) - ω.rowShift - ω.lo k < 0 ∨
            0 < ω.hi (k + ω.period) - ω.rowShift - ω.hi k) := fun H => hkt (htail.mp H)
        push Not at hp
        rw [ite_eq_right (fun H => hkt H.2), add_zero, max_eq_right (by omega)]
    · rfl

/-- At zero coarse separation the final partial period, with its two local port
operations, reads the actual lower copy. A vertical upper attachment erases the row at
`t`; a horizontal upper attachment inserts the column at `t`. -/
theorem native_upper_mark_words {ω : MarkedInner} (h : ω.IsLegalNonempty)
    {s t : ℤ} (hph : ω.IsPhases s t) {k : ℤ} (hk₀ : 0 ≤ k) (hkN : k ≤ ω.widthZ) :
    let V := ω.case = .b ∨ ω.case = .c
    Xw ω.W k = Xw ω.E (ω.period + k) - (if V ∧ k = t then 1 else 0) ∧
    Yw ω.W k = Yw ω.E (ω.period + k) + (if ¬ V ∧ k = t then 1 else 0) := by
  intro V
  have hE := h.isConnectedSkew_E
  have hW := h.nonemptyMark.2.1
  have hf := h.1.period_pos
  have hw := h.width_pos
  have ht₀ := hph.2.2.1
  have htN := hph.2.2.2.1
  have hspan : (span ω.E : ℤ) = ω.period + ω.widthZ := h.1.1.span_eq
  rcases eq_or_lt_of_le hk₀ with hz | hk
  · subst k
    rw [add_zero, Xw_zero, Yw_zero]
    have hseam := native_period_seam_nonvariable h.1 (Or.inr ⟨h.2, hph⟩)
    by_cases ht : t = 0
    · subst t
      let O : Diagram := {(0, 0)}
      have hrow : rowCells 0 1 = O := by decide
      have hO : IsConnectedSkew O := hrow ▸ isConnectedSkew_rowCells (by norm_num : (0 : ℤ) < 1)
      have hOspan : span O = 1 := by decide
      have hcap : Yw O 1 = 0 := by
        simpa only [hOspan, Nat.cast_one] using Yw_span (span_pos hO)
      have hp := congrArg Prod.snd
        (h.1.compose_ports (Or.inr ⟨h.2, hph⟩) hO 1 (by norm_num)
          (by rw [hOspan]; norm_num))
      change (portDecode ω.case s 0 ω.period (ω.compose O) 1).2 = Yw O 1 at hp
      rw [show ω.compose O = ω.E from compose_zero_cell ω, hcap] at hp
      dsimp only [V]
      have hs : (0 : ℤ) ≠ s := by have := hph.1; omega
      have hcase : ω.case = .a ∨ ω.case = .b ∨ ω.case = .c ∨ ω.case = .d := by
        cases ω.case <;> simp
      rcases hcase with hc | hc | hc | hc <;>
        simp only [hc, reduceCtorEq, or_self, or_true, or_false, true_and, false_and,
          not_false_eq_true, not_true_eq_false, ite_true, ite_false, portDecode, one_mul, add_zero]
          at hp ⊢
      · have hx := hseam.1 (by simp [hc, holesB, hs])
        omega
      · have hy := hseam.2 (by simp [hc, holesA, hs])
        omega
      · have hy := hseam.2 (by simp [hc, holesA])
        omega
      · have hx := hseam.1 (by simp [hc, holesB])
        omega
    · have hs : s ≠ 0 := by have := hph.1; omega
      have hx := hseam.1 (by cases ω.case <;> simp [holesB, Ne.symm hs, Ne.symm ht])
      have hy := hseam.2 (by cases ω.case <;> simp [holesA, Ne.symm hs, Ne.symm ht])
      simp [hx, hy, Ne.symm ht]
  rcases eq_or_lt_of_le hkN with hz | hkn
  · subst k
    have hne : ω.widthZ ≠ t := by omega
    have hx : Xw ω.W ω.widthZ = 1 := Xw_span (span_pos hW)
    have hy : Yw ω.W ω.widthZ = 0 := Yw_span (span_pos hW)
    rw [← hspan]
    simp [hx, hy, Xw_span (span_pos hE), Yw_span (span_pos hE), hne]
  have hkn' : k < (span ω.W : ℤ) := hkn
  rw [Xw_of_mem (P := ω.W) (by omega) hkn',
    Yw_of_mem (P := ω.W) (by omega) hkn',
    Xw_of_mem (P := ω.E) (by omega) (by omega),
    Yw_of_mem (P := ω.E) (by omega) (by omega)]
  have hk' := upper_mark_flags_extrema h hph hk.le hkn
  have hp' := upper_mark_flags_extrema h hph (k := k - 1) (by omega) (by omega)
  change _ = _ + (if ¬ V ∧ k < t then 1 else 0) ∧ _ = _ - (if V ∧ k < t then 1 else 0)
    at hk'
  change _ = _ + (if ¬ V ∧ k - 1 < t then 1 else 0) ∧
    _ = _ - (if V ∧ k - 1 < t then 1 else 0) at hp'
  unfold wordA wordB bitA bitB
  rw [h.minContent_W]
  rw [show minContent ω.E + k - 1 = minContent ω.E + (k - 1) by ring,
    hk'.1, hk'.2, hp'.1, hp'.2]
  unfold MarkedInner.lo MarkedInner.hi
  rw [show minContent ω.E + (k + ω.period) = minContent ω.E + (ω.period + k) by ring,
    show minContent ω.E + (k - 1 + ω.period) = minContent ω.E + (ω.period + k) - 1 by ring]
  have hi (p : Prop) [Decidable p] :
      (if p ∧ k - 1 < t then (1 : ℤ) else 0) - (if p ∧ k < t then 1 else 0) =
        (if p ∧ k = t then 1 else 0) := by
    by_cases hh : p
    · rcases lt_trichotomy k t with hlt | rfl | hgt
      · simp [hh, hlt, hlt.ne, show k - 1 < t by omega]
      · simp [hh]
      · simp [hh, hgt.ne', not_lt.mpr hgt.le, show ¬ k - 1 < t by omega]
    · simp [hh]
  constructor
  · linarith only [hi V]
  · linarith only [hi (¬ V)]

end SkewAreaInduction
