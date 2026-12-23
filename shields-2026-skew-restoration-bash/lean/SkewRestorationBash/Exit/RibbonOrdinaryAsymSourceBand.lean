/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBits
import SkewRestorationBash.TerminalNativeDictionary

/-!
# Source pins with the same bit have the same band

The forward source's window words at an interior pin depend on the pin only through its coarse
step bit, so two pins with the same bit have the same band.
-/

namespace SkewRestorationBash

open SkewGluing

/-- Forward source pins with equal coarse-step bits have equal window words. -/
theorem source_pin_words_eq {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {j j' : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hj' : 0 < j') (hj'M : j' < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit χ.D j') :
    ∀ k : ℕ, k ≤ χ.ω.width →
      Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw F ((j' * χ.ω.period.toNat + k : ℕ) : ℤ) ∧
      Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw F ((j' * χ.ω.period.toNat + k : ℕ) : ℤ) := by
  intro k hk
  have hc : (k : ℤ) ≤ χ.ω.widthZ := by change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk
  have h := ordinary_source_interior_driver_words hχ hW hHH hI hph
    (j := (j : ℤ)) (c := (k : ℤ)) (by exact_mod_cast hj) (by exact_mod_cast hjM)
    (by positivity) hc
  have h' := ordinary_source_interior_driver_words hχ hW hHH hI hph
    (j := (j' : ℤ)) (c := (k : ℤ)) (by exact_mod_cast hj') (by exact_mod_cast hj'M)
    (by positivity) hc
  have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  have hx : Xw χ.D (j : ℤ) = Xw χ.D (j' : ℤ) := by
    have hd := hχ.1.1
    have a := Xw_bit hd (by positivity : (0 : ℤ) ≤ j) (by exact_mod_cast hjM.le)
    have b := Xw_bit hd (by positivity : (0 : ℤ) ≤ j') (by exact_mod_cast hj'M.le)
    unfold ordinarySourceLiveBit at hbit
    rcases a with a | a <;> rcases b with b | b <;> simp [a, b] at hbit ⊢
  simp only [Nat.cast_add, Nat.cast_mul, hp]
  rw [h.1, h'.1, h.2, h'.2, hx]
  exact ⟨rfl, rfl⟩

/-- Forward source pins with equal coarse-step bits have equal bands. -/
theorem source_band_eq_of_bits {F : Diagram} {χ : Chart} {N : ℕ} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j j' : ℕ} (hj : 0 < j) (hjM : j < span χ.D) (hj' : 0 < j') (hj'M : j' < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit χ.D j') :
    oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width j =
      oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width j' := by
  have hd : (oneTailOriginalRead F hF hNF false).diagram = F := by simp [oneTailOriginalRead]
  have hp0 : 0 < χ.ω.period.toNat := by
    have h2 : 2 ≤ χ.ω.period.toNat := hχ.1.two_le_period
    omega
  apply oneTailBand_eq_of_words (oneTailOriginalRead F hF hNF false) (by rw [hd]; exact hF)
    (by rw [hd]; exact cF) hj hj' hjM hj'M
  · intro c hc
    rw [hd]
    exact source_pin_words_eq hχ hW hHH hI hph hj hjM hj' hj'M hbit c hc
  · intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  · exact hp0

/-- The turned bit at `j` is the forward bit at `M - j`. -/
theorem turned_bit_eq_forward {D : Diagram} (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {j : ℕ} (hj : 0 < j) (hjM : j < span D) :
    ordinarySourceLiveBit (rotate D) j = ordinarySourceLiveBit D ((span D - j : ℕ) : ℤ) := by
  have hb : 0 < span D - j := by omega
  have hbM : span D - j < span D := by omega
  have hbZ : ((span D - j : ℕ) : ℤ) = (span D : ℤ) - j := Nat.cast_sub hjM.le
  have hT := terminal_closed_words_rotate hD (x := ((span D - j : ℕ) : ℤ)) (by positivity)
    (by exact_mod_cast hbM.le)
  have he : (span D : ℤ) - ((span D - j : ℕ) : ℤ) = (j : ℤ) := by rw [hbZ]; ring
  rw [he] at hT
  have h1 : (1 : ℤ) ≤ ((span D - j : ℕ) : ℤ) := by exact_mod_cast hb
  have h2 : ((span D - j : ℕ) : ℤ) < span D := by exact_mod_cast hbM
  have hr : Yw D ((span D - j : ℕ) : ℤ) = Xw D ((span D - j : ℕ) : ℤ) := by
    rw [Yw_of_mem h1 h2, Xw_of_mem h1 h2]
    exact SkewRibbonPeriod.words_eq_of_ribbon hD hI h1 h2
  unfold ordinarySourceLiveBit
  rw [hT.1, hr]

/-- The asymmetry of the source bits at `j` is the asymmetry at the mirror pin `span D - j`. -/
theorem asymmetric_mirror {D : Diagram} (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hAs : ordinarySourceLiveBit D j ≠ ordinarySourceLiveBit (rotate D) j) :
    ordinarySourceLiveBit D ((span D - j : ℕ) : ℤ) ≠
      ordinarySourceLiveBit (rotate D) ((span D - j : ℕ) : ℤ) := by
  have h1 := turned_bit_eq_forward hD hI hj hjM
  have h2 := turned_bit_eq_forward hD hI (j := span D - j) (by omega) (by omega)
  have e : span D - (span D - j) = j := by omega
  rw [e] at h2
  rw [h2]
  intro h
  exact hAs (h.symm.trans h1.symm)

/-- Turned source pins with equal coarse-step bits have equal window words. -/
theorem source_turned_pin_words_eq {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (hSpan : span F = span χ.D * χ.ω.period.toNat + χ.ω.width)
    {j j' : ℕ} (hj : 0 < j) (hjM : j < span χ.D) (hj' : 0 < j') (hj'M : j' < span χ.D)
    (hbit : ordinarySourceLiveBit (rotate χ.D) j = ordinarySourceLiveBit (rotate χ.D) j') :
    ∀ k : ℕ, k ≤ χ.ω.width →
      Xw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Xw (rotate F) ((j' * χ.ω.period.toNat + k : ℕ) : ℤ) ∧
      Yw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Yw (rotate F) ((j' * χ.ω.period.toNat + k : ℕ) : ℤ) := by
  intro k hk
  have hD := hχ.1.1
  rw [turned_bit_eq_forward hD hI hj hjM, turned_bit_eq_forward hD hI hj' hj'M] at hbit
  have hF := SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ
  have hfw := source_pin_words_eq hχ hW hHH hI hph (j := span χ.D - j) (j' := span χ.D - j')
    (by omega) (by omega) (by omega) (by omega) hbit (χ.ω.width - k) (Nat.sub_le _ _)
  have key : ∀ i : ℕ, i < span χ.D →
      (span F : ℤ) - ((((span χ.D - i) * χ.ω.period.toNat + (χ.ω.width - k)) : ℕ) : ℤ) =
        ((i * χ.ω.period.toNat + k : ℕ) : ℤ) := by
    intro i hiM
    have e1 : ((span χ.D - i : ℕ) : ℤ) = (span χ.D : ℤ) - i := Nat.cast_sub hiM.le
    have e2 : ((χ.ω.width - k : ℕ) : ℤ) = (χ.ω.width : ℤ) - k := Nat.cast_sub hk
    rw [hSpan]
    push_cast
    rw [e1, e2]
    ring
  have hle : ∀ i : ℕ, i < span χ.D →
      ((((span χ.D - i) * χ.ω.period.toNat + (χ.ω.width - k)) : ℕ) : ℤ) ≤ (span F : ℤ) := by
    intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (Nat.sub_le (span χ.D) i)
    have : (span χ.D - i) * χ.ω.period.toNat + (χ.ω.width - k) ≤ span F := by omega
    exact_mod_cast this
  have t1 := terminal_closed_words_rotate hF
    (x := ((((span χ.D - j) * χ.ω.period.toNat + (χ.ω.width - k)) : ℕ) : ℤ))
    (by positivity) (hle j hjM)
  have t2 := terminal_closed_words_rotate hF
    (x := ((((span χ.D - j') * χ.ω.period.toNat + (χ.ω.width - k)) : ℕ) : ℤ))
    (by positivity) (hle j' hj'M)
  rw [key j hjM] at t1
  rw [key j' hj'M] at t2
  exact ⟨t1.1.trans (hfw.2.trans t2.1.symm), t1.2.trans (hfw.1.trans t2.2.symm)⟩

/-- Turned source pins with equal coarse-step bits have equal bands. -/
theorem source_turned_band_eq_of_bits {F : Diagram} {χ : Chart} {N : ℕ} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j j' : ℕ} (hj : 0 < j) (hjM : j < span χ.D) (hj' : 0 < j') (hj'M : j' < span χ.D)
    (hbit : ordinarySourceLiveBit (rotate χ.D) j = ordinarySourceLiveBit (rotate χ.D) j') :
    oneTailBand (oneTailOriginalRead F hF hNF true) χ.ω.period.toNat χ.ω.width j =
      oneTailBand (oneTailOriginalRead F hF hNF true) χ.ω.period.toNat χ.ω.width j' := by
  have hd : (oneTailOriginalRead F hF hNF true).diagram = rotate F := by
    simp [oneTailOriginalRead]
  have hp0 : 0 < χ.ω.period.toNat := by
    have h2 : 2 ≤ χ.ω.period.toNat := hχ.1.two_le_period
    omega
  apply oneTailBand_eq_of_words (oneTailOriginalRead F hF hNF true)
    (by rw [hd]; exact isConnectedSkew_rotate hF) (by rw [hd]; exact cFr) hj hj' hjM hj'M
  · intro c hc
    rw [hd]
    exact source_turned_pin_words_eq hχ hW hHH hI hph (by omega) hj hjM hj' hj'M hbit c hc
  · intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  · exact hp0

end SkewRestorationBash
