/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleNativeRef

/-!
# The native reference positions from the gap positions

`gapPositions_of_reference` turns agreement of the mate's window flags at grid `j` with those of a
native reference diagram at grid `k` into `GapPositions`.  Here is the converse: `GapPositions` at a
grid `j` gives the agreement of the mate's flag positions with the reference's, on every residue of
the gap.  The proof reads both sides through their closed words, which are the native word of the
inner (`central_source_compiler_words` for the source, the word receipt for the reference).  It is
what carries the induction hypothesis of the sweep to the zero end of the next run.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

section Back

/-- **The agreement with a native reference, from the gap positions.** -/
theorem reference_positions_of_gapPositions {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {D H : Diagram} (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hspanH : span H = span D * η.period.toNat + η.width)
    {G : Diagram} (hG : IsConnectedSkew G) {m k : ℕ}
    (hrec : NativeForwardWordReceipt η G m s t) (hk : k < m) {j : ℕ} (hj : j < span D) {d : ℕ}
    (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    (hGP : GapPositions η D H j) :
    (∀ r : ℕ, η.width < r → r < η.period.toNat →
      (((j * η.period.toNat + r : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ) ↔
        ((k * η.period.toNat + r : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile G).1 => (cellProfile G).2.xi x.succ))) ∧
    (∀ r : ℕ, η.width < r → r < η.period.toNat →
      (((j * η.period.toNat + r : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc) ↔
        ((k * η.period.toNat + r : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile G).1 => (cellProfile G).2.zeta x.castSucc))) := by
  have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hp0 : 0 < η.period.toNat := by omega
  have hwp : η.width < η.period.toNat := by
    have : (η.width : ℤ) < η.period := hη.2.2.1.2
    omega
  have hspos : 0 < span D := by omega
  have hFspan : (span (η.compose D) : ℤ) = span D * η.period + η.widthZ :=
    MarkedInner.span_compose_Z hη hD
  have hFc := hη.isConnectedSkew_compose hD
  have hspanG : span G = m * η.period.toNat + η.width := by
    have := hrec.1
    have h2 : (span G : ℤ) = ((m * η.period.toNat + η.width : ℕ) : ℤ) := by
      push_cast; rw [hpz]; exact this
    exact_mod_cast h2
  have hjp : (j + 1) * η.period.toNat ≤ span D * η.period.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  have hkp : (k + 1) * η.period.toNat ≤ m * η.period.toNat := Nat.mul_le_mul_right _ (by omega)
  have hkp' : (k + 1) * η.period.toNat = k * η.period.toNat + η.period.toNat := by ring
  have hdp' : η.period.toNat ≤ span D * η.period.toNat := Nat.le_mul_of_pos_left _ hspos
  have hSF : span (η.compose D) = span D * η.period.toNat + η.width := by
    have h2 : (span (η.compose D) : ℤ) = ((span D * η.period.toNat + η.width : ℕ) : ℤ) := by
      push_cast; rw [hpz]; exact hFspan
    exact_mod_cast h2
  have hnat (r : ℕ) (hr : η.width < r) (hr1 : r < η.period.toNat) (a : ℕ) (ha : a < m) :
      natPos η.period m ((a * η.period.toNat + r : ℕ) : ℤ) = r := by
    have h0 : (0 : ℤ) < ((a * η.period.toNat + r : ℕ) : ℤ) := by
      have : 0 < a * η.period.toNat + r := by omega
      exact_mod_cast this
    have hle : ((a * η.period.toNat + r : ℕ) : ℤ) ≤ m * η.period := by
      have : a * η.period.toNat + r ≤ m * η.period.toNat := by
        have : (a + 1) * η.period.toNat = a * η.period.toNat + η.period.toNat := by ring
        have := Nat.mul_le_mul_right η.period.toNat (show a + 1 ≤ m by omega)
        omega
      have h3 : ((a * η.period.toNat + r : ℕ) : ℤ) ≤ ((m * η.period.toNat : ℕ) : ℤ) := by
        exact_mod_cast this
      push_cast at h3 ⊢; rw [hpz] at h3 ⊢; exact h3
    rw [natPos_of_le hη.period_pos h0 hle]
    have hmod : (((a * η.period.toNat + r : ℕ) : ℤ) - 1) % η.period = (r : ℤ) - 1 := by
      have : ((a * η.period.toNat + r : ℕ) : ℤ) - 1 = ((r : ℤ) - 1) + η.period * a := by
        push_cast; rw [hpz]; ring
      rw [this, Int.add_mul_emod_self_left]
      apply Int.emod_eq_of_lt
      · have : (1 : ℤ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
        omega
      · have : (r : ℤ) < η.period := by rw [← hpz]; exact_mod_cast hr1
        omega
    rw [hmod]; ring
  have hresid (r : ℕ) (hr : η.width < r) (hr1 : r < η.period.toNat) (a : ℕ) :
      (((a * η.period.toNat + r : ℕ) : ℤ) % η.period) = r := by
    have : ((a * η.period.toNat + r : ℕ) : ℤ) = (r : ℤ) + η.period * a := by
      push_cast; rw [hpz]; ring
    rw [this, Int.add_mul_emod_self_left]
    apply Int.emod_eq_of_lt (by positivity)
    rw [← hpz]; exact_mod_cast hr1
  have hnotholeA (r : ℕ) (hr : η.width < r) : (r : ℤ) ∉ holesA η.case s t := by
    intro hmem
    have := SkewRibbonPeriod.holesA_bounds hph hmem
    have hwZ : η.widthZ = (η.width : ℤ) := rfl
    omega
  have hnotholeB (r : ℕ) (hr : η.width < r) : (r : ℤ) ∉ holesB η.case s t := by
    intro hmem
    have := SkewRibbonPeriod.holesB_bounds hph hmem
    have hwZ : η.widthZ = (η.width : ℤ) := rfl
    omega
  -- native bits of the source and the reference
  have hsrc (r : ℕ) (hr : η.width < r) (hr1 : r < η.period.toNat) :
      Xw (η.compose D) (r : ℤ) = Xw η.E (r : ℤ) ∧ Yw (η.compose D) (r : ℤ) = Yw η.E (r : ℤ) := by
    have := central_source_compiler_words hη hq hD (j := 0) (r := (r : ℤ)) le_rfl
      (by exact_mod_cast hspos) (by change (η.width : ℤ) < r; exact_mod_cast hr)
      (by rw [← hpz]; exact_mod_cast hr1)
    simpa using this
  have hrefX (r : ℕ) (hr : η.width < r) (hr1 : r < η.period.toNat) :
      Xw G ((k * η.period.toNat + r : ℕ) : ℤ) = Xw η.E (r : ℤ) := by
    have hle : ((k * η.period.toNat + r : ℕ) : ℤ) ≤ span G := by
      have : k * η.period.toNat + r ≤ span G := by rw [hspanG]; omega
      exact_mod_cast this
    have := (hrec.2 _ (by positivity) hle).1
      (by rw [hresid r hr hr1 k]; exact hnotholeB r hr)
    rw [this, hnat r hr hr1 k hk]
  have hrefY (r : ℕ) (hr : η.width < r) (hr1 : r < η.period.toNat) :
      Yw G ((k * η.period.toNat + r : ℕ) : ℤ) = Yw η.E (r : ℤ) := by
    have hle : ((k * η.period.toNat + r : ℕ) : ℤ) ≤ span G := by
      have : k * η.period.toNat + r ≤ span G := by rw [hspanG]; omega
      exact_mod_cast this
    have := (hrec.2 _ (by positivity) hle).2
      (by rw [hresid r hr hr1 k]; exact hnotholeA r hr)
    rw [this, hnat r hr hr1 k hk]
  -- the central statement of the gap positions at the numbers of H
  have hHs : 0 < span H := by
    have : 0 < span D * η.period.toNat := Nat.mul_pos hspos hp0
    omega
  have hHT : (cellProfile H).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) := by
    have := SkewRibbonPeriod.span_eq_xi_zero hH
    rw [← this]; push_cast [Nat.sub_add_cancel hHs]; rfl
  have hFT : (cellProfile (η.compose D)).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) := by
    have := SkewRibbonPeriod.span_eq_xi_zero hFc
    have e : span (η.compose D) = span H := by rw [hSF, hspanH]
    rw [← this, e]; push_cast [Nat.sub_add_cancel hHs]; rfl
  have hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ (span H - 1) + 1 := by
    have h1 : (j + 1) * η.period.toNat ≤ span D * η.period.toNat := hjp
    have h2 : (j + 1) * η.period.toNat = j * η.period.toNat + η.period.toNat := by ring
    omega
  have hB : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ (span H - 1) + 1 := by
    have := hdp'
    omega
  obtain ⟨hRows, hCols⟩ := hGP.2 hdp hA hB hHT hFT
  constructor
  · intro r hr hr1
    have hi : r - (η.width + 1) < d + 1 := by omega
    have := hRows ⟨r - (η.width + 1), hi⟩
    have e1 : ((j * η.period.toNat + (η.width + 1)) + (r - (η.width + 1)) : ℕ) =
        j * η.period.toNat + r := by omega
    have e2 : ((0 * η.period.toNat + (η.width + 1)) + (r - (η.width + 1)) : ℕ) = r := by omega
    simp only [e1, e2] at this
    rw [this, rows_mem_iff_word hFc (by omega) (by rw [hSF]; omega),
      rows_mem_iff_word hG (by omega) (by rw [hspanG]; omega), hrefX r hr hr1, (hsrc r hr hr1).1]
  · intro r hr hr1
    have hi : r - (η.width + 1) < d + 1 := by omega
    have := hCols ⟨r - (η.width + 1), hi⟩
    have e1 : ((j * η.period.toNat + (η.width + 1)) + (r - (η.width + 1)) : ℕ) =
        j * η.period.toNat + r := by omega
    have e2 : ((0 * η.period.toNat + (η.width + 1)) + (r - (η.width + 1)) : ℕ) = r := by omega
    simp only [e1, e2] at this
    rw [this, cols_mem_iff_word hFc (by omega) (by rw [hSF]; omega),
      cols_mem_iff_word hG (by omega) (by rw [hspanG]; omega), hrefY r hr hr1, (hsrc r hr hr1).2]

end Back


section NativeWords

/-- **The words of a native reference diagram at a grid `k` are the native words of the inner.** -/
theorem native_reference_words {η : MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) {G : Diagram} {m k : ℕ}
    (hrec : NativeForwardWordReceipt η G m s t) (hk : k < m) :
    ∀ r : ℕ, η.width < r → r < η.period.toNat →
      Xw G ((k * η.period.toNat + r : ℕ) : ℤ) = Xw η.E (r : ℤ) ∧
        Yw G ((k * η.period.toNat + r : ℕ) : ℤ) = Yw η.E (r : ℤ) := by
  have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hp0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hspanG : span G = m * η.period.toNat + η.width := by
    have := hrec.1
    have h2 : (span G : ℤ) = ((m * η.period.toNat + η.width : ℕ) : ℤ) := by
      push_cast; rw [hpz]; exact this
    exact_mod_cast h2
  have hkp : (k + 1) * η.period.toNat ≤ m * η.period.toNat := Nat.mul_le_mul_right _ (by omega)
  have hkp' : (k + 1) * η.period.toNat = k * η.period.toNat + η.period.toNat := by ring
  have hnat (r : ℕ) (hr : η.width < r) (hr1 : r < η.period.toNat) (a : ℕ) (ha : a < m) :
      natPos η.period m ((a * η.period.toNat + r : ℕ) : ℤ) = r := by
    have h0 : (0 : ℤ) < ((a * η.period.toNat + r : ℕ) : ℤ) := by
      have : 0 < a * η.period.toNat + r := by omega
      exact_mod_cast this
    have hle : ((a * η.period.toNat + r : ℕ) : ℤ) ≤ m * η.period := by
      have : a * η.period.toNat + r ≤ m * η.period.toNat := by
        have : (a + 1) * η.period.toNat = a * η.period.toNat + η.period.toNat := by ring
        have := Nat.mul_le_mul_right η.period.toNat (show a + 1 ≤ m by omega)
        omega
      have h3 : ((a * η.period.toNat + r : ℕ) : ℤ) ≤ ((m * η.period.toNat : ℕ) : ℤ) := by
        exact_mod_cast this
      push_cast at h3 ⊢; rw [hpz] at h3 ⊢; exact h3
    rw [natPos_of_le hη.period_pos h0 hle]
    have hmod : (((a * η.period.toNat + r : ℕ) : ℤ) - 1) % η.period = (r : ℤ) - 1 := by
      have : ((a * η.period.toNat + r : ℕ) : ℤ) - 1 = ((r : ℤ) - 1) + η.period * a := by
        push_cast; rw [hpz]; ring
      rw [this, Int.add_mul_emod_self_left]
      apply Int.emod_eq_of_lt
      · have : (1 : ℤ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
        omega
      · have : (r : ℤ) < η.period := by rw [← hpz]; exact_mod_cast hr1
        omega
    rw [hmod]; ring
  have hresid (r : ℕ) (hr : η.width < r) (hr1 : r < η.period.toNat) (a : ℕ) :
      (((a * η.period.toNat + r : ℕ) : ℤ) % η.period) = r := by
    have : ((a * η.period.toNat + r : ℕ) : ℤ) = (r : ℤ) + η.period * a := by
      push_cast; rw [hpz]; ring
    rw [this, Int.add_mul_emod_self_left]
    apply Int.emod_eq_of_lt (by positivity)
    rw [← hpz]; exact_mod_cast hr1
  have hnotholeA (r : ℕ) (hr : η.width < r) : (r : ℤ) ∉ holesA η.case s t := by
    intro hmem
    have := SkewRibbonPeriod.holesA_bounds hph hmem
    have hwZ : η.widthZ = (η.width : ℤ) := rfl
    omega
  have hnotholeB (r : ℕ) (hr : η.width < r) : (r : ℤ) ∉ holesB η.case s t := by
    intro hmem
    have := SkewRibbonPeriod.holesB_bounds hph hmem
    have hwZ : η.widthZ = (η.width : ℤ) := rfl
    omega
  have hrefX (r : ℕ) (hr : η.width < r) (hr1 : r < η.period.toNat) :
      Xw G ((k * η.period.toNat + r : ℕ) : ℤ) = Xw η.E (r : ℤ) := by
    have hle : ((k * η.period.toNat + r : ℕ) : ℤ) ≤ span G := by
      have : k * η.period.toNat + r ≤ span G := by rw [hspanG]; omega
      exact_mod_cast this
    have := (hrec.2 _ (by positivity) hle).1
      (by rw [hresid r hr hr1 k]; exact hnotholeB r hr)
    rw [this, hnat r hr hr1 k hk]
  have hrefY (r : ℕ) (hr : η.width < r) (hr1 : r < η.period.toNat) :
      Yw G ((k * η.period.toNat + r : ℕ) : ℤ) = Yw η.E (r : ℤ) := by
    have hle : ((k * η.period.toNat + r : ℕ) : ℤ) ≤ span G := by
      have : k * η.period.toNat + r ≤ span G := by rw [hspanG]; omega
      exact_mod_cast this
    have := (hrec.2 _ (by positivity) hle).2
      (by rw [hresid r hr hr1 k]; exact hnotholeA r hr)
    rw [this, hnat r hr hr1 k hk]

  intro r hr hr1
  exact ⟨hrefX r hr hr1, hrefY r hr hr1⟩

end NativeWords

end SkewRestorationBash
