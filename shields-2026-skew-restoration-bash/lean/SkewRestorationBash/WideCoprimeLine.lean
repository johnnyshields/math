/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.Lines.InnerLine
import SkewRestorationBash.WideWordRead

/-!
# The lower line at coprime periods

One contact-free upper word suffices for an ordinary or EMPTY lower mark.
The actual native return then gives a line. A mixed lower mark has a fixed
word with two different actual native bits, contradicting the weak cycle
bound at gcd one (`a26wide:coprime-large`, `a26admit:large-band`).
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner
open scoped BigOperators

private theorem bit_eq_of_full_rank {f : ℤ → ℤ} {I : Finset ℤ} {lam : ℤ}
    (hf : ∀ x ∈ I, f x = 0 ∨ f x = 1) (hlam : lam = 0 ∨ lam = 1)
    (hs : ∑ x ∈ I, f x = ∑ _x ∈ I, lam) : ∀ x ∈ I, f x = lam := by
  have key (F : ℤ → ℤ) (hF : ∀ x ∈ I, 0 ≤ F x) (hS : ∑ x ∈ I, F x = 0)
      (x : ℤ) (hx : x ∈ I) : F x = 0 := by
    have hle := Finset.single_le_sum (f := F) hF hx
    rw [hS] at hle
    exact le_antisymm hle (hF x hx)
  intro x hx
  rcases hlam with hz | ho
  · rw [hz] at hs ⊢
    exact key f (fun y hy => by rcases hf y hy with h | h <;> omega) (by simpa using hs) x hx
  · rw [ho] at hs ⊢
    have hz := key (fun k => 1 - f k) (fun y hy => by rcases hf y hy with h | h <;> omega)
      (by rw [Finset.sum_sub_distrib, hs, sub_self]) x hx
    omega

private theorem one_full_flag_list_line {E : Diagram} (hE : IsConnectedSkew E) {lam : ℤ}
    (hlam : lam = 0 ∨ lam = 1)
    (hflags : (∀ k ∈ Finset.Icc (1 : ℤ) ((SkewGluing.span E : ℤ) - 1), wordA E k = lam) ∨
      (∀ k ∈ Finset.Icc (1 : ℤ) ((SkewGluing.span E : ℤ) - 1), wordB E k = lam)) :
    (lam = 0 → IsRowDiagram E) ∧ (lam = 1 → IsColumnDiagram E) := by
  let I := Finset.Icc (1 : ℤ) ((SkewGluing.span E : ℤ) - 1)
  have hrank := Lines.sum_wordA_eq_sum_wordB hE
  change (∑ k ∈ I, wordA E k) = ∑ k ∈ I, wordB E k at hrank
  have hA (k : ℤ) (hk : k ∈ I) : wordA E k = 0 ∨ wordA E k = 1 := by
    obtain ⟨h₀, h₁⟩ := Finset.mem_Icc.mp hk
    exact Lines.wordA_bit hE h₀ (by omega)
  have hB (k : ℤ) (hk : k ∈ I) : wordB E k = 0 ∨ wordB E k = 1 := by
    obtain ⟨h₀, h₁⟩ := Finset.mem_Icc.mp hk
    exact Lines.wordB_bit hE h₀ (by omega)
  have both : ∀ k ∈ I, wordA E k = lam ∧ wordB E k = lam := by
    rcases hflags with h | h
    · rw [Finset.sum_congr rfl h] at hrank
      exact fun k hk => ⟨h k hk, bit_eq_of_full_rank hB hlam hrank.symm k hk⟩
    · rw [Finset.sum_congr rfl h] at hrank
      exact fun k hk => ⟨bit_eq_of_full_rank hA hlam hrank k hk, h k hk⟩
  have hwindow (x : ℤ × ℤ) (hx : x ∈ E) :
      content x ≤ minContent E + (SkewGluing.span E : ℤ) - 1 := by
    have := le_maxContent (content_mem_contents hx)
    have := span_eq_of_isConnectedSkew hE
    omega
  constructor
  · intro h0
    refine ⟨diagLo E (minContent E), fun x hx => ?_⟩
    exact Lines.first_window_row (q := SkewGluing.span E) hE
      (by simpa only [h0] using both) x hx (hwindow x hx)
  · intro h1
    refine ⟨diagLo E (minContent E) + minContent E, fun x hx => ?_⟩
    exact Lines.first_window_column (q := SkewGluing.span E) hE
      (by simpa only [h1] using both) x hx (hwindow x hx)

private theorem join_class_const {p q w a x y : ℤ} {full native : ℤ → ℤ} {J : Finset ℤ}
    (h : WideWordRead p q w full native {a} J) (hp : 0 ≤ p) (hq : 0 < q)
    (hw : 2 * q - 1 ≤ w) (hJ : J.card ≤ 1) (hg : Int.gcd p q = 1)
    (hx : 0 ≤ x ∧ x < q) (hy : 0 ≤ y ∧ y < q) (hxa : x ≠ a) (hya : y ≠ a) :
    native x = native y := by
  refine native_cycle_const_off_at_most_one_port native (p := p) (H := {a}) hq hx hy
    (by simp [hg]) (by simpa only [Finset.mem_singleton] using hxa)
    (by simpa only [Finset.mem_singleton] using hya) ?_ ?_
  · intro b c _ _ hb hc _ _
    exact (Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hc).symm
  · intro z hz₀ hz₁ hz hz'
    exact h.edge_strong hp hq (r := 1) hJ (by exact_mod_cast hw) ⟨hz₀, hz₁⟩ hz hz'

private theorem one_upper_word_strong (cs : AttachCase) (S T : ℤ) :
    (holesB cs S T).card ≤ 1 ∨ (holesA cs S T).card ≤ 1 := by
  cases cs <;> simp [holesA, holesB]

private theorem ordinary_coprime_lower_row {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hη : η.IsLegalNonempty) (ha : η.case = .a)
    {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    (hw : 2 * η.period - 1 ≤ ω.widthZ) (hg : Int.gcd ω.period η.period = 1) :
    IsRowDiagram η.E := by
  have hq₀ : 0 < η.period := by omega
  have hp := hω.1.period_pos
  have hK := hη.isConnectedSkew_E
  have hN : (SkewGluing.span η.E : ℤ) = η.period + η.widthZ := hη.span_eq
  have hqp := hη.width_lt_period
  have hu := hη.width_pos
  obtain ⟨s, t, hst⟩ := hη.exists_phases
  obtain ⟨S, T, hST⟩ := hω.exists_phases
  obtain ⟨R, C⟩ := actual_wide_word_reads hω hη.1 hA hq hE (Or.inr ⟨hη.2, hst⟩) hST
  rw [ha] at R C
  change WideWordRead ω.period η.period ω.widthZ (Xw ω.E) (Xw η.E) {s} (holesB ω.case S T) at R
  change WideWordRead ω.period η.period ω.widthZ (Yw ω.E) (Yw η.E) {t} (holesA ω.case S T) at C
  have hs₀ := hst.1
  have hs₁ := hst.2.1
  have ht₀ := hst.2.2.1
  have ht₁ := hst.2.2.2.1
  have hread (a : ℤ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ η.widthZ) :
      Xw η.E (η.period + a) - Xw η.E a = seat s a ∧
      Yw η.E (η.period + a) - Yw η.E a = -seat t a := by
    simpa only [ha, upperRowChange, upperColChange] using actual_mark_comparison hη hst ha₀ ha₁
  apply (one_full_flag_list_line hK (lam := 0) (Or.inl rfl) ?_).1 rfl
  rcases one_upper_word_strong ω.case S T with hcard | hcard
  · right
    have hs : Xw η.E s = 0 := by
      have h := (hread s (by omega) hs₁).1
      have hh := Xw_bit hK (k := η.period + s) (by omega) (by omega)
      have hl := Xw_bit hK (k := s) (by omega) (by omega)
      rw [seat, ite_eq_left rfl] at h
      omega
    have hall (k : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < η.period) : Xw η.E k = 0 := by
      by_cases h : k = s
      · simpa only [h] using hs
      have he := join_class_const R hp.le hq₀ hw hcard hg ⟨hk₀, hk₁⟩
        (y := 0) ⟨le_refl _, hq₀⟩ h (by omega)
      rw [Xw_zero] at he
      exact he
    have hsU : s = η.widthZ := by
      have h := (hread η.widthZ (by omega) (le_refl _)).1
      rw [← hN, Xw_span (span_pos hK), hall _ (by omega) hqp, sub_zero] at h
      by_contra! hne
      simp [seat, hne.symm] at h
    intro k hk
    obtain ⟨hk₀, hk₁⟩ := Finset.mem_Icc.mp hk
    have hk' : k < (SkewGluing.span η.E : ℤ) := by omega
    rw [← Xw_of_mem hk₀ hk']
    by_cases hsmall : k < η.period
    · exact hall k (by omega) hsmall
    have ha₀ : 0 ≤ k - η.period := by omega
    have ha₁ : k - η.period < η.widthZ := by omega
    have hz := hall (k - η.period) ha₀ (ha₁.trans hqp)
    have h := (hread (k - η.period) ha₀ ha₁.le).1
    rw [show η.period + (k - η.period) = k by omega, hz, hsU, seat,
      ite_eq_right ha₁.ne, sub_zero] at h
    exact h
  · left
    have huY : Yw η.E η.widthZ = 0 := by
      have h := (hread η.widthZ (by omega) (le_refl _)).2
      rw [← hN, Yw_span (span_pos hK), seat, ite_eq_right (by omega)] at h
      omega
    have hall (k : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < η.period) (hne : k ≠ t) : Yw η.E k = 0 := by
      have he := join_class_const C hp.le hq₀ hw hcard hg ⟨hk₀, hk₁⟩
        (y := η.widthZ) ⟨by omega, hqp⟩ hne (by omega)
      exact he.trans huY
    have ht : t = 0 := by
      by_contra hne
      have h := hall 0 (le_refl _) hq₀ (Ne.symm hne)
      rw [Yw_zero] at h
      omega
    intro k hk
    obtain ⟨hk₀, hk₁⟩ := Finset.mem_Icc.mp hk
    have hk' : k < (SkewGluing.span η.E : ℤ) := by omega
    rw [← Yw_of_mem hk₀ hk']
    by_cases hsmall : k < η.period
    · exact hall k (by omega) hsmall (by omega)
    have ha₀ : 0 ≤ k - η.period := by omega
    have ha₁ : k - η.period < η.widthZ := by omega
    have h := (hread (k - η.period) ha₀ ha₁.le).2
    rw [show η.period + (k - η.period) = k by omega, ht, seat] at h
    by_cases he : k - η.period = 0
    · rw [he, Yw_zero, ite_eq_left rfl] at h
      omega
    · have hz := hall (k - η.period) ha₀ (ha₁.trans hqp) (by rwa [ht])
      rw [hz, ite_eq_right he, sub_zero, neg_zero] at h
      exact h

private theorem mixed_coprime_lower_impossible {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hη : η.IsLegalNonempty) (hd : η.case = .d)
    {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    (hw : 2 * η.period - 1 ≤ ω.widthZ) (hg : Int.gcd ω.period η.period = 1) : False := by
  obtain ⟨s, t, hst⟩ := hη.exists_phases
  obtain ⟨S, T, hST⟩ := hω.exists_phases
  have R := (actual_wide_word_reads hω hη.1 hA hq hE (Or.inr ⟨hη.2, hst⟩) hST).1
  rw [hd] at R
  change WideWordRead ω.period η.period ω.widthZ (Xw ω.E) (Xw η.E) ∅ (holesB ω.case S T) at R
  have hu := hη.width_pos
  have hqu := hη.width_lt_period
  have hN : (SkewGluing.span η.E : ℤ) = η.period + η.widthZ := hη.span_eq
  have h := R.const_weak (x := 0) (y := η.widthZ) hω.1.period_pos.le (by omega)
    (Or.inr ⟨(upper_contact_card_le_two ω.case S T).1, hw⟩) ⟨by omega, by omega⟩
    ⟨by omega, hqu⟩ (by simp [hg]) (by simp)
  rw [Xw_zero, Xw_of_mem hu (by omega)] at h
  have hhi := (d_caps hη hd).1.2.1
  unfold wordB bitB at h
  unfold hi at hhi
  rw [show minContent η.E + η.widthZ - 1 = minContent η.E + (η.widthZ - 1) by ring] at h
  omega

private theorem empty_coprime_lower_line {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hη : η.IsLegalEmpty) {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    (hw : 2 * η.period - 1 ≤ ω.widthZ) (hg : Int.gcd ω.period η.period = 1) :
    IsRowDiagram η.E ∨ IsColumnDiagram η.E := by
  have hq₀ : 0 < η.period := by omega
  have hp := hω.1.period_pos
  have hK := hη.1.1.1
  have hN : (SkewGluing.span η.E : ℤ) = η.period := by
    have hN := hη.1.1.span_eq
    change (SkewGluing.span η.E : ℤ) = η.period + η.widthZ at hN
    rwa [hη.width_zero, add_zero] at hN
  obtain ⟨S, T, hST⟩ := hω.exists_phases
  obtain ⟨R, C⟩ := actual_wide_word_reads hω hη.1 hA hq hE
    (show η.HasPhases 0 0 from Or.inl ⟨hη.2, rfl, rfl⟩) hST
  rw [hη.case_a] at R C
  change WideWordRead ω.period η.period ω.widthZ (Xw ω.E) (Xw η.E) {0} (holesB ω.case S T) at R
  change WideWordRead ω.period η.period ω.widthZ (Yw ω.E) (Yw η.E) {0} (holesA ω.case S T) at C
  have hbX := Xw_bit hK (k := 1) (by omega) (by omega)
  have hbY := Yw_bit hK (k := 1) (by omega) (by omega)
  obtain ⟨lam, hb, hflag⟩ : ∃ lam : ℤ, (lam = 0 ∨ lam = 1) ∧
      ((∀ k ∈ Finset.Icc (1 : ℤ) ((SkewGluing.span η.E : ℤ) - 1), wordA η.E k = lam) ∨
      (∀ k ∈ Finset.Icc (1 : ℤ) ((SkewGluing.span η.E : ℤ) - 1), wordB η.E k = lam)) := by
    rcases one_upper_word_strong ω.case S T with hc | hc
    · refine ⟨Xw η.E 1, hbX, Or.inr ?_⟩
      intro k hk
      obtain ⟨hk₀, hk₁⟩ := Finset.mem_Icc.mp hk
      rw [← Xw_of_mem hk₀ (by omega)]
      exact join_class_const R hp.le hq₀ hw hc hg ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by omega) (by omega)
    · refine ⟨Yw η.E 1, hbY, Or.inl ?_⟩
      intro k hk
      obtain ⟨hk₀, hk₁⟩ := Finset.mem_Icc.mp hk
      rw [← Yw_of_mem hk₀ (by omega)]
      exact join_class_const C hp.le hq₀ hw hc hg ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by omega) (by omega)
  have line := one_full_flag_list_line hK hb hflag
  exact hb.elim (fun he => Or.inl (line.1 he)) (fun he => Or.inr (line.2 he))

/-- At the actual large-band coprime entrance, the lower inner is a row or
column; the mixed lower cases are impossible. Both upper mixed cases are
included, using the one original word with a strong bound. -/
theorem actual_coprime_wide_line {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hη : η.IsLegal) {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    (hw : 2 * η.period - 1 ≤ ω.widthZ) (hg : Int.gcd ω.period η.period = 1) :
    IsRowDiagram η.E ∨ IsColumnDiagram η.E := by
  by_cases he : η.W = ∅
  · exact empty_coprime_lower_line hω ⟨hη, he⟩ hA hq hE hw hg
  have hη' : η.IsLegalNonempty := ⟨hη, Finset.nonempty_iff_ne_empty.mpr he⟩
  have hωa : ω.anti.IsLegalNonempty :=
    ⟨isLegal_anti hω.1 hω.2, antitranspose_nonempty_iff.mpr hω.2⟩
  have hηa : η.anti.IsLegalNonempty :=
    ⟨isLegal_anti hη hη'.2, antitranspose_nonempty_iff.mpr hη'.2⟩
  have hEa : ω.anti.E = SkewGluing.translate (atVec v) (η.anti.compose A) := by
    rw [anti_E, hE, antitranspose_translate, antitranspose_compose_of_isLegal hη hA]
  have hqa : 2 ≤ η.anti.period := by rw [period_anti]; exact hq
  have hwa : 2 * η.anti.period - 1 ≤ ω.anti.widthZ := by
    rw [period_anti, widthZ_anti]
    exact hw
  have hga : Int.gcd ω.anti.period η.anti.period = 1 := by
    rw [period_anti ω, period_anti η]
    exact hg
  cases hh : η.case with
  | a => exact Or.inl (ordinary_coprime_lower_row hω hη' hh hA hq hE hw hg)
  | b =>
    have hb : η.anti.case = .a := by simp [MarkedInner.anti, AttachCase.anti, hh]
    obtain ⟨r, hr⟩ := ordinary_coprime_lower_row hωa hηa hb hA hqa hEa hwa hga
    refine Or.inr ⟨-r, fun x hx => ?_⟩
    have hx' : atVec x ∈ η.anti.E := by
      rw [anti_E, mem_antitranspose', atVec_atVec]
      exact hx
    have h := hr (atVec x) hx'
    simp only [atVec] at h
    omega
  | c =>
    have hc : η.anti.case = .d := by simp [MarkedInner.anti, AttachCase.anti, hh]
    exact (mixed_coprime_lower_impossible hωa hηa hc hA hqa hEa hwa hga).elim
  | d => exact (mixed_coprime_lower_impossible hω hη' hh hA hq hE hw hg).elim

end SkewRestorationBash
