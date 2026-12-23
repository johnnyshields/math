/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleSweep
import SkewRestorationBash.Exit.MultipleSourceBoard
import SkewRestorationBash.GeneralMarkSolution
import SkewRestorationBash.CentralSourceDiagonals

/-!
# The native reference side of the gap positions

Membership of an interior position in the proper row (column) list of a diagram's profile is the
statement that its closed word `Xw` (`Yw`) is one.  So the position sets of the source's first
window and those of a native reference diagram (one with the native word receipt of the mark) on
the same window residue both read the native word of the inner, and the position-set half of
`GapPositions` follows from one statement: the mate's window flags equal the reference diagram's
window flags.  That statement is the output of the chain (band recognition and the flag
identification of the numerator).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

section Words

/-- A proper row position of a connected diagram is exactly a position whose word `Xw` is one. -/
theorem rows_mem_iff_word {D : Diagram} (hD : IsConnectedSkew D) {x : ℕ} (h0 : 0 < x)
    (hx : x < span D) :
    (x : ℤ) ∈ Set.range (fun k : Fin (cellProfile D).1 => (cellProfile D).2.xi k.succ) ↔
      Xw D (x : ℤ) = 1 := by
  have hW := (native_beta_words hD (by positivity : (0 : ℤ) ≤ x) (by exact_mod_cast hx.le)).1
  have htop : (span D : ℤ) = (cellProfile D).2.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hD
  rw [← hW]
  unfold SkewRibbonPeriod.betaX
  constructor
  · rintro ⟨k, hk⟩
    exact Finset.mem_image.mpr ⟨k.succ, Finset.mem_univ _, hk⟩
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    by_cases hz : i = 0
    · subst hz
      exfalso
      rw [← htop] at hi
      have : (x : ℤ) < span D := by exact_mod_cast hx
      omega
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hz
      exact ⟨k, hi⟩

/-- A proper column position of a connected diagram is exactly a position whose word `Yw` is one. -/
theorem cols_mem_iff_word {D : Diagram} (hD : IsConnectedSkew D) {x : ℕ} (h0 : 0 < x)
    (hx : x < span D) :
    (x : ℤ) ∈ Set.range (fun k : Fin (cellProfile D).1 => (cellProfile D).2.zeta k.castSucc) ↔
      Yw D (x : ℤ) = 1 := by
  have hW := (native_beta_words hD (by positivity : (0 : ℤ) ≤ x) (by exact_mod_cast hx.le)).2
  rw [← hW]
  unfold SkewRibbonPeriod.betaY
  constructor
  · rintro ⟨k, hk⟩
    exact Finset.mem_image.mpr ⟨k.castSucc, Finset.mem_univ _, hk⟩
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    revert hi
    refine Fin.lastCases ?_ (fun k hk => ⟨k, hk⟩) i
    intro hi
    rw [(cellProfile D).2.zeta_last] at hi
    omega

end Words

section Reference

/-- **The gap positions from agreement with a native reference diagram.**  If the mate's window flags
at grid `j` equal those of a diagram `G` carrying the native word receipt of the mark, on the same
window residues at its period `k`, then they equal the source's first-window flags. -/
theorem gapPositions_of_reference {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {D H : Diagram} (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hspanH : span H = span D * η.period.toNat + η.width)
    {G : Diagram} (hG : IsConnectedSkew G) {m k : ℕ}
    (hrec : NativeForwardWordReceipt η G m s t) (hk : k < m) {j : ℕ} (hj : j < span D)
    (hagR : ∀ r : ℕ, η.width < r → r < η.period.toNat →
      (((j * η.period.toNat + r : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ) ↔
        ((k * η.period.toNat + r : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile G).1 => (cellProfile G).2.xi x.succ)))
    (hagC : ∀ r : ℕ, η.width < r → r < η.period.toNat →
      (((j * η.period.toNat + r : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc) ↔
        ((k * η.period.toNat + r : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile G).1 => (cellProfile G).2.zeta x.castSucc))) :
    GapPositions η D H j := by
  have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hp0 : 0 < η.period.toNat := by omega
  have hwp : η.width < η.period.toNat := by
    have : (η.width : ℤ) < η.period := hη.2.2.1.2
    omega
  have hspos : 0 < span D := by omega
  have hFspan : (span (η.compose D) : ℤ) = span D * η.period + η.widthZ :=
    MarkedInner.span_compose_Z hη hD
  have hFc := hη.isConnectedSkew_compose hD
  refine gapPositions_of_positions hη hq hD ?_
  intro n d hp hA hB hHT hFT
  have hdp : η.width + 1 + (d + 1) = η.period.toNat := hp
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
  constructor
  · intro i
    have hr : η.width < η.width + 1 + i.val := by omega
    have hr1 : η.width + 1 + i.val < η.period.toNat := by have := i.isLt; omega
    have e1 : ((j * η.period.toNat + (η.width + 1)) + i.val : ℕ) = j * η.period.toNat + (η.width + 1 + i.val) := by ring
    have e2 : ((0 * η.period.toNat + (η.width + 1)) + i.val : ℕ) = η.width + 1 + i.val := by ring
    rw [e1, e2, hagR _ hr hr1,
      rows_mem_iff_word hG (by omega) (by rw [hspanG]; omega),
      rows_mem_iff_word hFc (by omega) (by rw [hSF]; omega),
      hrefX _ hr hr1, (hsrc _ hr hr1).1]
  · intro i
    have hr : η.width < η.width + 1 + i.val := by omega
    have hr1 : η.width + 1 + i.val < η.period.toNat := by have := i.isLt; omega
    have e1 : ((j * η.period.toNat + (η.width + 1)) + i.val : ℕ) = j * η.period.toNat + (η.width + 1 + i.val) := by ring
    have e2 : ((0 * η.period.toNat + (η.width + 1)) + i.val : ℕ) = η.width + 1 + i.val := by ring
    rw [e1, e2, hagC _ hr hr1,
      cols_mem_iff_word hG (by omega) (by rw [hspanG]; omega),
      cols_mem_iff_word hFc (by omega) (by rw [hSF]; omega),
      hrefY _ hr hr1, (hsrc _ hr hr1).2]

end Reference

end SkewRestorationBash
