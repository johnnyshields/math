/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.FoldSupplied.HypAnti
import SkewGluing.FoldSupplied.MixedChart
import SkewGluing.FoldSupplied.Ordinary
import SkewRestorationBash.WideWordRead

/-!
# Actual nonempty wide-band residue folds

The weak bound supplies exactly the completed classes needed for the
ordinary and mixed folds. The fold is first constructed on the actual
lower inner; the two aligned lifts then apply to the original source.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

private theorem fill_native_class {S : Finset ℕ} (f : ℕ → ℤ) {g q ρ : ℕ}
    (hqg : g ∣ q) (hρ : ρ < g)
    (hmem : ∀ x, x < q → x % g = ρ → (x ∈ S ↔ f x = 1))
    (hconst : ∀ x y, x < q → y < q → x % g = ρ → y % g = ρ → f x = f y) :
    (∀ j, j < q / g → j * g + ρ ∈ S) ∨ (∀ j, j < q / g → j * g + ρ ∉ S) := by
  have hbound (j : ℕ) (hj : j < q / g) : j * g + ρ < q := by
    have H := Nat.mul_le_mul_right g (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul, Nat.div_mul_cancel hqg] at H
    omega
  have hmod (j : ℕ) : (j * g + ρ) % g = ρ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hρ]
  by_cases hy : ∃ j, j < q / g ∧ j * g + ρ ∈ S
  · obtain ⟨j, hj, hej⟩ := hy
    left
    intro k hk
    rw [hmem _ (hbound k hk) (hmod k), ← hconst _ _ (hbound j hj) (hbound k hk) (hmod j) (hmod k)]
    exact (hmem _ (hbound j hj) (hmod j)).mp hej
  · exact Or.inr fun j hj hmem => hy ⟨j, hj, hmem⟩

private theorem nat_phase_mod_cast {g : ℕ} {x : ℤ} (hx : 0 ≤ x) :
    ((x.toNat % g : ℕ) : ℤ) = x % (g : ℤ) := by
  rw [Int.natCast_mod, Int.toNat_of_nonneg hx]

private theorem nonempty_wide_fold_a_or_d {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hη : η.IsLegalNonempty) (hcase : η.case = .a ∨ η.case = .d)
    {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    (hband : (¬ ω.case.IsMixed ∧ η.period - 1 ≤ ω.widthZ) ∨ 2 * η.period - 1 ≤ ω.widthZ)
    (hg₂ : 2 ≤ Int.gcd ω.period η.period) (hglt : Int.gcd ω.period η.period < η.period.toNat) :
    ∃ κ : Chart, κ.IsProperLegal ∧ κ.IsChartOf η.E ∧
      κ.period = Int.gcd ω.period η.period := by
  let g := Int.gcd ω.period η.period
  let q := η.period.toNat
  have hp := hω.1.period_pos
  have hq₀ : 0 < η.period := by omega
  have hqZ : (q : ℤ) = η.period := Int.toNat_of_nonneg hq₀.le
  have hgq : g ∣ q := Int.natCast_dvd_natCast.mp (hqZ.symm ▸ Int.gcd_dvd_right _ _)
  have hN : (SkewGluing.span η.E : ℤ) = η.period + η.widthZ := hη.span_eq
  have hu : 0 ≤ η.widthZ := Int.natCast_nonneg _
  obtain ⟨s, t, hph⟩ := hη.exists_phases
  obtain ⟨S, T, hPH⟩ := hω.exists_phases
  have hs₀ : 0 ≤ s := by have hh := hph.1; omega
  have ht₀ : 0 ≤ t := hph.2.2.1
  obtain ⟨R, C⟩ := actual_wide_word_reads hω hη.1 hA hq hE (Or.inr ⟨hη.2, hph⟩) hPH
  have ranks :
      ((holesB ω.case S T).card ≤ 1 ∧ η.period - 1 ≤ ω.widthZ ∨
        (holesB ω.case S T).card ≤ 2 ∧ 2 * η.period - 1 ≤ ω.widthZ) ∧
      ((holesA ω.case S T).card ≤ 1 ∧ η.period - 1 ≤ ω.widthZ ∨
        (holesA ω.case S T).card ≤ 2 ∧ 2 * η.period - 1 ≤ ω.widthZ) := by
    rcases hband with ⟨hord, hw⟩ | hw
    · exact ⟨Or.inl ⟨(upper_contact_card_le_one hord S T).1, hw⟩,
        Or.inl ⟨(upper_contact_card_le_one hord S T).2, hw⟩⟩
    · exact ⟨Or.inr ⟨(upper_contact_card_le_two ω.case S T).1, hw⟩,
        Or.inr ⟨(upper_contact_card_le_two ω.case S T).2, hw⟩⟩
  have bounds (k : ℕ) (hk : k < q) : 0 ≤ (k : ℤ) ∧ (k : ℤ) < η.period := by
    refine ⟨Int.natCast_nonneg _, ?_⟩
    rw [← hqZ]
    exact_mod_cast hk
  have modZ {k ρ : ℕ} (hk : k % g = ρ) : (k : ℤ) % (g : ℤ) = (ρ : ℤ) := by
    rw [← Int.natCast_mod, hk]
  have right_const (ρ x y : ℕ) (hx : x < q) (hy : y < q) (hxρ : x % g = ρ) (hyρ : y % g = ρ)
      (hoff : ∀ z ∈ holesB η.case s t, z % (g : ℤ) ≠ (ρ : ℤ)) :
      Xw η.E (x : ℤ) = Xw η.E (y : ℤ) := by
    refine R.const_weak hp.le hq₀ ranks.1 (bounds x hx) (bounds y hy)
      ((modZ hxρ).trans (modZ hyρ).symm) ?_
    intro z hz
    change z % (g : ℤ) ≠ (x : ℤ) % (g : ℤ)
    rw [modZ hxρ]
    exact hoff z hz
  have left_const (ρ x y : ℕ) (hx : x < q) (hy : y < q) (hxρ : x % g = ρ) (hyρ : y % g = ρ)
      (hoff : ∀ z ∈ holesA η.case s t, z % (g : ℤ) ≠ (ρ : ℤ)) :
      Yw η.E (x : ℤ) = Yw η.E (y : ℤ) := by
    refine C.const_weak hp.le hq₀ ranks.2 (bounds x hx) (bounds y hy)
      ((modZ hxρ).trans (modZ hyρ).symm) ?_
    intro z hz
    change z % (g : ℤ) ≠ (x : ℤ) % (g : ℤ)
    rw [modZ hxρ]
    exact hoff z hz
  have row_mem (k : ℕ) (hk : k < q) :
      k ∈ FoldSupplied.mixRowSet η.E q ↔ Xw η.E (k : ℤ) = 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · simp [FoldSupplied.mixRowSet, Xw_zero]
    · have hqk := (bounds k hk).2
      rw [Xw_of_mem (by omega) (by omega)]
      simp [FoldSupplied.mixRowSet, hk, Nat.one_le_iff_ne_zero.mpr hk₀.ne']
  have col_mem (k : ℕ) (hk : k < q) :
      k ∈ FoldSupplied.nativeColSet η.E q ↔ Yw η.E (k : ℤ) = 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · simp [FoldSupplied.nativeColSet, Yw_zero]
    · have hqk := (bounds k hk).2
      rw [Yw_of_mem (by omega) (by omega)]
      simp [FoldSupplied.nativeColSet, hk, hk₀.ne', Nat.one_le_iff_ne_zero.mpr hk₀.ne']
  have phase_off {a : ℤ} (ha : 0 ≤ a) {ρ : ℕ} (hρ : ρ ≠ a.toNat % g) :
      a % (g : ℤ) ≠ (ρ : ℤ) := by
    intro he
    apply hρ
    have hh := (nat_phase_mod_cast ha (g := g)).trans he
    exact_mod_cast hh.symm
  rcases hcase with ha | hd
  · have hB :
        FoldSupplied.FullOrEmptyOff (FoldSupplied.nativeRowSet η.E q s.toNat) g q s.toNat := by
      intro ρ hρ hρs
      have hoff := phase_off hs₀ hρs
      refine fill_native_class (fun k => Xw η.E (k : ℤ)) hgq hρ ?_ ?_
      · intro x hx hxρ
        have hxs : x ≠ s.toNat := by
          intro h
          exact hρs (hxρ.symm.trans (congrArg (fun n : ℕ => n % g) h))
        have hm : x ∈ FoldSupplied.nativeRowSet η.E q s.toNat ↔
            x ∈ FoldSupplied.mixRowSet η.E q := by
          simp [FoldSupplied.nativeRowSet, FoldSupplied.mixRowSet, hxs]
        exact hm.trans (row_mem x hx)
      · intro x y hx hy hxρ hyρ
        exact right_const ρ x y hx hy hxρ hyρ (by simpa [holesB, ha] using hoff)
    have hC : FoldSupplied.FullOrEmptyOff (FoldSupplied.nativeColSet η.E q) g q t.toNat := by
      intro ρ hρ hρt
      have hoff := phase_off ht₀ hρt
      refine fill_native_class (fun k => Yw η.E (k : ℤ)) hgq hρ (fun x hx _ => col_mem x hx) ?_
      intro x y hx hy hxρ hyρ
      exact left_const ρ x y hx hy hxρ hyρ (by simpa [holesA, ha] using hoff)
    obtain ⟨κ, hκ, hκE, hper, _, _⟩ :=
      FoldSupplied.ordinary_fold hη.1 hη.2 ha hph hg₂ hgq hglt hB hC
    exact ⟨κ, hκ, hκE, hper⟩
  · have hB : FoldSupplied.FullOrEmptyAll (FoldSupplied.mixRowSet η.E q) g q := by
      intro ρ hρ
      refine fill_native_class (fun k => Xw η.E (k : ℤ)) hgq hρ (fun x hx _ => row_mem x hx) ?_
      intro x y hx hy hxρ hyρ
      apply right_const ρ x y hx hy hxρ hyρ
      simp [holesB, hd]
    have hC :
        FoldSupplied.FullOrEmptyOff2 (FoldSupplied.mixColSet η.E q t.toNat) g q t.toNat s.toNat := by
      intro ρ hρ hρt hρs
      have hofft := phase_off ht₀ hρt
      have hoffs := phase_off hs₀ hρs
      refine fill_native_class (fun k => Yw η.E (k : ℤ)) hgq hρ ?_ ?_
      · intro x hx hxρ
        have hxt : x ≠ t.toNat := by
          intro h
          exact hρt (hxρ.symm.trans (congrArg (fun n : ℕ => n % g) h))
        rw [FoldSupplied.mixColSet, Finset.mem_erase, and_iff_right hxt]
        exact col_mem x hx
      · intro x y hx hy hxρ hyρ
        exact left_const ρ x y hx hy hxρ hyρ (by simp [holesA, hd, hofft, hoffs])
    obtain ⟨κ, hκ, hκE, hper, _, _, _, _, _, _⟩ :=
      FoldSupplied.mixed_fold hη.1 hη.2 hd hph hg₂ hgq hglt hB hC
    exact ⟨κ, hκ, hκE, hper⟩

/-- Both ordinary gauges and both mixed attachment cases give an actual
gcd-period fold of the actual lower inner (`a26wide:source-exits`, nonempty).
A zero-width ordinary fold is reflected in its legal horizontal gauge. -/
theorem actual_nonempty_wide_fold {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hη : η.IsLegalNonempty) {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    (hband : (¬ ω.case.IsMixed ∧ η.period - 1 ≤ ω.widthZ) ∨ 2 * η.period - 1 ≤ ω.widthZ)
    (hg₂ : 2 ≤ Int.gcd ω.period η.period) (hglt : Int.gcd ω.period η.period < η.period.toNat) :
    ∃ κ : Chart, κ.IsProperLegal ∧ κ.IsChartOf η.E ∧ κ.period = Int.gcd ω.period η.period := by
  by_cases h : η.case = .a ∨ η.case = .d
  · exact nonempty_wide_fold_a_or_d hω hη h hA hq hE hband hg₂ hglt
  have hc : η.anti.case = .a ∨ η.anti.case = .d := by
    cases hcase : η.case <;> simp_all [MarkedInner.anti, AttachCase.anti]
  have hωa : ω.anti.IsLegalNonempty :=
    ⟨isLegal_anti hω.1 hω.2, antitranspose_nonempty_iff.mpr hω.2⟩
  have hηa : η.anti.IsLegalNonempty :=
    ⟨isLegal_anti hη.1 hη.2, antitranspose_nonempty_iff.mpr hη.2⟩
  have hEa : ω.anti.E = SkewGluing.translate (atVec v) (η.anti.compose A) := by
    rw [anti_E, hE, antitranspose_translate, antitranspose_compose_of_isLegal hη.1 hA]
  have hband' : (¬ ω.anti.case.IsMixed ∧ η.anti.period - 1 ≤ ω.anti.widthZ) ∨
      2 * η.anti.period - 1 ≤ ω.anti.widthZ := by
    rw [period_anti, widthZ_anti]
    rcases hband with ⟨hord, hw⟩ | hw
    · refine Or.inl ⟨?_, hw⟩
      cases hcase : ω.case <;> simp_all [MarkedInner.anti, AttachCase.anti, AttachCase.IsMixed]
    · exact Or.inr hw
  obtain ⟨κ, hκ, hκE, hper⟩ := nonempty_wide_fold_a_or_d hωa hηa hc hA
    (by simpa only [period_anti] using hq) hEa hband' (by simpa only [period_anti] using hg₂)
    (by simpa only [period_anti] using hglt)
  change κ.IsChartOf (antitranspose η.E) at hκE
  rw [period_anti ω, period_anti η] at hper
  by_cases hempty : κ.ω.W = ∅
  · obtain ⟨hκ', hE', hp'⟩ := FoldSupplied.emptyAt_spec hκ hempty hκE
    exact ⟨FoldSupplied.emptyAt κ, hκ', hE', hp'.trans hper⟩
  · have hW := Finset.nonempty_iff_ne_empty.mpr hempty
    have hκa := FoldSupplied.at_chartOf hκ hκE
    rw [antitranspose_antitranspose] at hκa
    exact ⟨κ.at, hκ.at hW, hκa, (Chart.at_period κ).trans hper⟩

/-- The actual nonempty gcd fold contradicts the supplied original source
minimum only after it has been reassociated through both original levels. -/
theorem actual_nonempty_wide_source_exit {F : Diagram} {χ ψ : Chart}
    (hχ : χ.IsSourceMinimal F) (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf χ.ω.E)
    (hq : 2 ≤ ψ.period) (hW : ψ.ω.W.Nonempty)
    (hband : (¬ χ.ω.case.IsMixed ∧ ψ.period - 1 ≤ χ.ω.widthZ) ∨ 2 * ψ.period - 1 ≤ χ.ω.widthZ)
    (hnd : ¬ ψ.period.toNat ∣ χ.period.toNat) (hg₂ : 2 ≤ Int.gcd χ.period ψ.period) : False := by
  have hwp : 0 < χ.ω.widthZ := by rcases hband with ⟨_, h⟩ | h <;> omega
  have hω := hχ.1.2.2.2
  have hω' : χ.ω.IsLegalNonempty := by
    refine ⟨hω, Finset.nonempty_iff_ne_empty.mpr ?_⟩
    intro he
    exact (ne_of_gt hwp) ((show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero)
  let g := Int.gcd χ.period ψ.period
  have hqZ := hψ.period_toNat
  have hpZ := hχ.1.period_toNat
  have hgq : (g : ℤ) ∣ ψ.period := Int.gcd_dvd_right _ _
  have hgp : (g : ℤ) ∣ χ.period := Int.gcd_dvd_left _ _
  have hqDiv : g ∣ ψ.period.toNat := Int.natCast_dvd_natCast.mp (hqZ.symm ▸ hgq)
  have hpDiv : g ∣ χ.period.toNat := Int.natCast_dvd_natCast.mp (hpZ.symm ▸ hgp)
  have hglt : g < ψ.period.toNat := by
    apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqDiv)
    intro he
    exact hnd (he ▸ hpDiv)
  obtain ⟨v, hv⟩ := hψE
  have hv' : χ.ω.E = SkewGluing.translate v (ψ.ω.compose ψ.D) := hv
  obtain ⟨κ, hκ, hκE, hper⟩ := actual_nonempty_wide_fold hω' ⟨hψ.2.2.2, hW⟩ hψ.1
    hq hv' hband hg₂ hglt
  exact common_divisor_fold_contradicts_source_minimum hχ hψ ⟨v, hv⟩ hκ hκE
    (by rw [hper]; exact hgq) (by rw [hper]; exact hgp)

end SkewRestorationBash
