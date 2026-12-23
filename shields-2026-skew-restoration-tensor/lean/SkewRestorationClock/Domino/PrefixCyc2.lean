/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrefixCyc2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrefixCyc1
import SkewRestorationClock.Domino.PrefixAlg

/-!
# The prefix padded inverse of a cyclic padded inverse (seat at the origin)

Formalizes `shields-2026-skew-restoration-clock.tex`, `sec:private-period` (the neutral reading of
a strip as a one-sided projection).  Let `L` be the cyclic padded inverse of `phaseMat p H` on
the phase masks `C, I` with `0 ∉ C`.  For a balanced prefix `[0, m]` (equal numbers of positions
`k ≠ 0` with `k mod p ∈ C` and `k mod p ∈ I`) the restriction `prefL` of the positional entries
`posEntry L` to the selected positions is the padded inverse of `M_H` on the prefix, and the
entries `posEntry L a b` vanish for `a ≤ m < b`.

* `zero_notMem_I`: `0 ∉ C` and the right identity give `0 ∉ I`.
* `sumQ`: the right identity restricted to a prefix.
* `prefix_paddedInverse`: the padded inverse and the vanishing above the prefix, from the right
  identity and the finite square argument `sq_left_of_right`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The selected input positions of the prefix `[0, m]`. -/
def selC (p : ℕ) (C : Finset (Fin p)) (m : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ C.image Fin.val

/-- The prohibited output positions of the prefix `[0, m]`. -/
def selI (p : ℕ) (I : Finset (Fin p)) (m : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ I.image Fin.val

theorem mem_image_val_iff (hp : 0 < p) (C : Finset (Fin p)) (k : ℕ) :
    k % p ∈ C.image Fin.val ↔ (⟨k % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ C := by
  constructor
  · intro h
    obtain ⟨c, hc, hck⟩ := Finset.mem_image.mp h
    have : c = ⟨k % p, Nat.mod_lt _ hp⟩ := Fin.ext hck
    rwa [← this]
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, rfl⟩

theorem mem_selC (hp : 0 < p) {C : Finset (Fin p)} (h0 : (⟨0, hp⟩ : Fin p) ∉ C) {m : ℕ} (k : Fin (m + 1)) :
    k ∈ selC p C m ↔ (⟨(k : ℕ) % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ C := by
  unfold selC
  rw [Finset.mem_filter, mem_image_val_iff hp]
  constructor
  · exact fun h => h.2.2
  · intro h
    refine ⟨Finset.mem_univ _, fun hk => ?_, h⟩
    apply h0
    have : (k : ℕ) = 0 := by simp [hk]
    simpa [this] using h

theorem mem_selI (hp : 0 < p) {I : Finset (Fin p)} (h0 : (⟨0, hp⟩ : Fin p) ∉ I) {m : ℕ} (k : Fin (m + 1)) :
    k ∈ selI p I m ↔ (⟨(k : ℕ) % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ I := by
  unfold selI
  rw [Finset.mem_filter, mem_image_val_iff hp]
  constructor
  · exact fun h => h.2.2
  · intro h
    refine ⟨Finset.mem_univ _, fun hk => ?_, h⟩
    apply h0
    have : (k : ℕ) = 0 := by simp [hk]
    simpa [this] using h

/-- `0 ∉ C` and the right identity at the origin give `0 ∉ I`. -/
theorem zero_notMem_I (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p jtSeries) L C I)
    (h0 : (⟨0, hp⟩ : Fin p) ∉ C) : (⟨0, hp⟩ : Fin p) ∉ I := by
  intro hI
  have := right_pos hp hL 0 0 (by simpa using hI) (by simpa using hI)
  rw [Finset.sum_range_one, posEntry_row_zero hp hL 0 0 (by simpa using h0)] at this
  simp at this

/-- The positional entries as a matrix on the prefix, supported on the selected positions. -/
noncomputable def prefL (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (C I : Finset (Fin p))
    (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField :=
  Matrix.of fun a b => if a ∈ selC p C m ∧ b ∈ selI p I m then posEntry L a b else 0

/-- The right identity restricted to a prefix: for a prohibited output `i ≤ m` and any input
position `i'` of phase in `I`. -/
theorem sumQ (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) (h0 : (⟨0, hp⟩ : Fin p) ∉ C) {m : ℕ}
    (i : Fin (m + 1)) (hi : i ∈ selI p I m) (i' : ℕ)
    (hi' : (⟨i' % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ I) :
    ∑ c ∈ selC p C m, mulMat m (jtSeries : LambdaField⟦X⟧) i c * posEntry L c i' =
      if (i : ℕ) = i' then 1 else 0 := by
  have hI0 := zero_notMem_I hp hL h0
  have hiI := (mem_selI hp hI0 i).mp hi
  rw [← right_pos hp hL i i' hiI hi']
  have h1 : ∑ c ∈ selC p C m, mulMat m (jtSeries : LambdaField⟦X⟧) i c * posEntry L c i' =
      ∑ c : Fin (m + 1), mulMat m (jtSeries : LambdaField⟦X⟧) i c * posEntry L c i' := by
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    rw [posEntry_row_zero hp hL c i' (fun h => hc ((mem_selC hp h0 c).mpr h)), mul_zero]
  rw [h1]
  simp only [mulMat_apply]
  rw [Fin.sum_univ_eq_sum_range (fun c => (if c ≤ (i : ℕ) then
    coeff ((i : ℕ) - c) (jtSeries : LambdaField⟦X⟧) else 0) * posEntry L c i') (m + 1)]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ (Nat.lt_succ_iff.mp i.2)))
    (f := fun c => (if c ≤ (i : ℕ) then coeff ((i : ℕ) - c) (jtSeries : LambdaField⟦X⟧) else 0) *
      posEntry L c i')]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [if_pos (by omega)]
  · intro a _ ha
    rw [Finset.mem_range] at ha
    rw [if_neg (by omega), zero_mul]

/-- **The padded inverse of a balanced prefix** is the restriction of the cyclic one, and the
positional entries vanish from the inputs above the prefix to the outputs inside it. -/
theorem prefix_paddedInverse (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p jtSeries) L C I)
    (h0 : (⟨0, hp⟩ : Fin p) ∉ C) {m : ℕ}
    (hbal : (selC p C m).card = (selI p I m).card) :
    IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) (prefL L C I m) (selC p C m)
      (selI p I m) ∧ ∀ a b : ℕ, a ≤ m → m < b → posEntry L a b = 0 := by
  have hI0 := zero_notMem_I hp hL h0
  have hR : ∀ i ∈ selI p I m, ∀ i' ∈ selI p I m,
      ∑ c ∈ selC p C m, mulMat m (jtSeries : LambdaField⟦X⟧) i c * prefL L C I m c i' =
        if i = i' then 1 else 0 := by
    intro i hi i' hi'
    have := sumQ hp hL h0 i hi (i' : ℕ) ((mem_selI hp hI0 i').mp hi')
    rw [show (if i = i' then (1 : LambdaField) else 0) = if (i : ℕ) = (i' : ℕ) then 1 else 0 by
      simp [Fin.val_inj]]
    rw [← this]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp [prefL, hc, hi']
  have sq := sq_left_of_right (selC p C m) (selI p I m) hbal
    (fun i c => mulMat m (jtSeries : LambdaField⟦X⟧) i c) (prefL L C I m) hR
  refine ⟨⟨fun c hc i => by simp [prefL, hc], fun c i hi => by simp [prefL, hi], sq.1, hR⟩, ?_⟩
  intro a b ha hb
  by_cases hbI : (⟨b % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ I
  · have ha' : a < m + 1 := by omega
    by_cases hCa : (⟨a % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ C
    · have hmem : (⟨a, ha'⟩ : Fin (m + 1)) ∈ selC p C m := (mem_selC hp h0 _).mpr hCa
      have := sq.2 (fun c : Fin (m + 1) => posEntry L c b) (fun i hi => by
        rw [sumQ hp hL h0 i hi b hbI, if_neg (by have := i.2; omega)]) _ hmem
      simpa using this
    · exact posEntry_row_zero hp hL a b hCa
  · exact posEntry_col_zero hp hL a b hbI

end SkewRestorationClock.Domino
