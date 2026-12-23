/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GeneralMarkTranslated

/-!
# The retained columns and rows of a composite profile at every legal mark

The two shape statements that `profile_isSolution` and the child stencil take as inputs: below
`span D · p` the retained columns of the profile of a translate of `ω ∘ D` lie on the grid or at a
residue of the first period, and every retained row of the first period recurs in each complete period.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing

private theorem profile_flag_bounds'' {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n) :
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

private theorem composite_span'' {ω : MarkedInner} {D : Diagram} (hω : ω.IsLegal)
    (hD : IsConnectedSkew D) :
    (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ := by
  rw [MarkedInner.span_compose hD hω]
  rfl

/-- **The shape of a composite profile's retained flags.** -/
theorem general_mark_flags_t {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {n d : ℕ} (P : CornerGluing.Profile n) (hXw : ∀ k : ℤ, 0 ≤ k → k ≤ (span P.cells : ℤ) → Xw P.cells k = Xw (ω.compose D) k)
    (hYw : ∀ k : ℤ, 0 ≤ k → k ≤ (span P.cells : ℤ) → Yw P.cells k = Yw (ω.compose D) k)
    (hsp : span P.cells = span (ω.compose D))
    (hd : (d : ℤ) = (span P.cells : ℤ))
    (rows cols : Fin n ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = P.xi i.succ)
    (hcols : ∀ i, ((cols i).val : ℤ) = P.zeta i.castSucc)
    :
    (∀ k : Fin (d + 1), k ∈ Set.range cols → k.val < span D * ω.period.toNat →
      k.val % ω.period.toNat = 0 ∨ k.val % ω.period.toNat ∈
        ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Yw (ω.compose D) (i : ℤ) = 1)) ∧
    (∀ j, j < span D → ∀ i ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Xw (ω.compose D) (i : ℤ) = 1), ∃ r, (rows r).val = j * ω.period.toNat + i) := by
  have hpos := hω.period_pos
  have hwn : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hp0 : 0 < ω.period.toNat := by omega
  have hspan : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ :=
    composite_span'' hω hD
  have hd' : (d : ℤ) = (span (ω.compose D) : ℤ) := by rw [hd, hsp]
  have hspP : (span P.cells : ℤ) = (span (ω.compose D) : ℤ) := by rw [hsp]
  obtain ⟨hslotX, hslotY⟩ := slot_values_initial hω hph hp hD
  have hdm : (d : ℤ) = (span D : ℤ) * ω.period + ω.widthZ := by rw [hd', hspan]

  refine ⟨?_, ?_⟩
  · intro k hk hkM
    obtain ⟨i, hi⟩ := hk
    have hkz : (k.val : ℤ) = P.zeta i.castSucc := by rw [← hi]; exact hcols i
    have hbd := (profile_flag_bounds'' P i).2
    rw [← hkz] at hbd
    have hk0 : (0 : ℤ) < (k.val : ℤ) := hbd.1
    have hflag := (original_profile_proper_flag_words P hk0 hbd.2).2.mp ⟨i, hkz.symm⟩
    rw [hYw _ hk0.le hbd.2.le] at hflag
    have hkm : (k.val : ℤ) ≤ (span D : ℤ) * ω.period := by
      have : ((k.val : ℕ) : ℤ) < ((span D * ω.period.toNat : ℕ) : ℤ) := by exact_mod_cast hkM
      push_cast at this; rw [hpcast] at this; omega
    by_cases h0 : k.val % ω.period.toNat = 0
    · exact Or.inl h0
    · right
      have hmod : (((k.val % ω.period.toNat : ℕ)) : ℤ) = (k.val : ℤ) % ω.period := by
        rw [Int.natCast_mod, hpcast]
      have hr : 0 < (k.val : ℤ) % ω.period := by
        rw [← hmod]; exact_mod_cast Nat.pos_of_ne_zero h0
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp0),
        Nat.pos_of_ne_zero h0, ?_⟩
      rw [hmod]
      by_cases hs : (k.val : ℤ) % ω.period ∈ holesA ω.case s t
      · exact hslotY _ hs
      · rw [← Yw_residue hω hph hp hD hk0 hkm hr hs]; exact hflag
  · intro j hj i hi
    obtain ⟨hi1, hi2, hiX⟩ := (by simpa [Finset.mem_filter, Finset.mem_range] using hi :
      i < ω.period.toNat ∧ 1 ≤ i ∧ Xw (ω.compose D) (i : ℤ) = 1)
    have hkk : (((j * ω.period.toNat + i : ℕ)) : ℤ) = (j : ℤ) * ω.period + i := by
      push_cast; rw [hpcast]
    have hk0 : (0 : ℤ) < (((j * ω.period.toNat + i : ℕ)) : ℤ) := by
      rw [hkk]; have : (0 : ℤ) ≤ (j : ℤ) * ω.period := by positivity
      omega
    have hjm : (j : ℤ) + 1 ≤ span D := by exact_mod_cast hj
    have hip : (i : ℤ) < ω.period := by rw [← hpcast]; exact_mod_cast hi1
    have hkm : (((j * ω.period.toNat + i : ℕ)) : ℤ) < (span D : ℤ) * ω.period := by
      rw [hkk]; nlinarith
    have hmod : (((j * ω.period.toNat + i : ℕ)) : ℤ) % ω.period = (i : ℤ) := by
      rw [hkk, show (j : ℤ) * ω.period + i = (i : ℤ) + (j : ℤ) * ω.period by ring,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hip]
    have hnot : ((i : ℕ) : ℤ) ∉ holesB ω.case s t := fun h => by
      have := hslotX _ h; omega
    have hX : Xw (ω.compose D) (((j * ω.period.toNat + i : ℕ)) : ℤ) = 1 := by
      have := Xw_residue hω hph hp hD hk0 hkm.le (by rw [hmod]; exact_mod_cast hi2)
        (by rw [hmod]; exact hnot)
      rw [this, hmod]; exact hiX
    have hk1 : (((j * ω.period.toNat + i : ℕ)) : ℤ) < (span P.cells : ℤ) := by
      rw [← hd, hdm]; omega
    obtain ⟨i', hi'⟩ := (original_profile_proper_flag_words P hk0 hk1).1.mpr
      ((hXw _ hk0.le hk1.le).trans hX)
    refine ⟨i', ?_⟩
    have := hrows i'
    have hi'' : P.xi i'.succ = (((j * ω.period.toNat + i : ℕ)) : ℤ) := hi'
    rw [hi''] at this
    exact_mod_cast this




end SkewRestorationBash
