/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionNativeWords.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionGriddedS
import SkewRestorationClock.Grid.FreeActionNeutralPair
import SkewRestorationClock.Grid.FreeActionLowEnds
import SkewRestorationClock.Probes.NonribbonHeads

/-!
# A free head whose lists are a neutral choice is native for the mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence): the free head `t` of the mate has the words of a composite
`ω ∘ A` over an outer `A` of span `M` with equal bits at `t`.

`exists_outer_bits`: for `0 < t < M` and `b ∈ {0, 1}` there is a connected outer of span `M` with
`X_t = Y_t = b` (a row for `b = 0`, a two-row ribbon with overlap one for `b = 1`).
`freeNative_of_headLists`: a profile whose end windows agree with the inner of a legal mark `ω`, whose
end head lists and head list at `t` are the cap and a neutral list `slotHead cs s t R C` of one cap
table, and which is cut at `t p + w + 1`, satisfies `FreeNative P ω p M t`.  The cap table of the
statement is arbitrary; the two cap tables with the same end heads have the same pair of neutral
lists (`neutral_pair_eq`), so the neutral list is read against the table of the composites of `ω`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino PowerSeries

/-- The two-row ribbon with row lengths `M - t`, `t` and overlap one. -/
def bitOuterProf (M t : ℕ) (ht : 0 < t) (htM : t < M) : Profile 1 where
  r := ![M - t, t]
  g := ![0]
  r_pos := fun i => by fin_cases i <;> simp <;> omega
  g_lt_castSucc := fun j => by fin_cases j; simp; omega
  g_lt_succ := fun j => by fin_cases j; simpa using ht

theorem bitOuterProf_zeta0 (M t : ℕ) (ht : 0 < t) (htM : t < M) :
    (bitOuterProf M t ht htM).zeta 0 = t := by
  simp [Profile.zeta, bitOuterProf]

theorem bitOuterProf_xi1 (M t : ℕ) (ht : 0 < t) (htM : t < M) :
    (bitOuterProf M t ht htM).xi 1 = t := by
  simp [Profile.xi, Profile.zeta, bitOuterProf]

theorem bitOuterProf_xi0 (M t : ℕ) (ht : 0 < t) (htM : t < M) :
    (bitOuterProf M t ht htM).xi 0 = M := by
  simp [Profile.xi, Profile.zeta, bitOuterProf]
  omega

/-- **Outers with equal bits at an interior position.** -/
theorem exists_outer_bits {M t : ℕ} (ht : 0 < t) (htM : t < M) (b : ℤ) (hb : b = 0 ∨ b = 1) :
    ∃ A : Diagram, IsConnectedSkew A ∧ span A = M ∧ wordX A t = b ∧ wordY A t = b := by
  rcases hb with rfl | rfl
  · have hM : 0 < M := by omega
    refine ⟨rowOuter M hM, rowOuter_connected M hM, span_rowOuter M hM, ?_, ?_⟩
    · exact wordX_rowOuter M hM t htM
    · exact wordY_rowOuter M hM t ht
  · set Q := bitOuterProf M t ht htM
    refine ⟨Q.cells, Q.isConnectedSkew_cells, ?_, ?_, ?_⟩
    · rw [Prof.span_cells, bitOuterProf_xi0]; simp
    · rw [Prof.wordX_cells_eq_one_iff]; exact ⟨1, by simpa using bitOuterProf_xi1 M t ht htM⟩
    · rw [Prof.wordY_cells_eq_one_iff]; exact ⟨0, by simpa using bitOuterProf_zeta0 M t ht htM⟩


theorem slotNF_swap {I T N0 N1 : Finset ℕ × Finset ℕ}
    (h : SlotNFab I T N0 N1 ∨ SlotNFc I T N0 N1 ∨ SlotNFd I T N0 N1) :
    SlotNFab I T N1 N0 ∨ SlotNFc I T N1 N0 ∨ SlotNFd I T N1 N0 := by
  rcases h with ⟨u, v, a, b, c, d, h | h⟩ | ⟨x, y, a, b, c, d, e, h | h⟩ |
    ⟨x, y, a, b, c, d, e, h | h⟩
  · exact Or.inl ⟨u, v, a, b, c, d, Or.inr ⟨h.2, h.1⟩⟩
  · exact Or.inl ⟨u, v, a, b, c, d, Or.inl ⟨h.2, h.1⟩⟩
  · exact Or.inr (Or.inl ⟨x, y, a, b, c, d, e, Or.inr ⟨h.2, h.1⟩⟩)
  · exact Or.inr (Or.inl ⟨x, y, a, b, c, d, e, Or.inl ⟨h.2, h.1⟩⟩)
  · exact Or.inr (Or.inr ⟨x, y, a, b, c, d, e, Or.inr ⟨h.2, h.1⟩⟩)
  · exact Or.inr (Or.inr ⟨x, y, a, b, c, d, e, Or.inl ⟨h.2, h.1⟩⟩)

/-- **Two cap tables with the same end heads have the same pair of neutral lists.** -/
theorem slot_pair_sub {cs cs' : AttachCase} {s t s' t' : ℕ} {R C R' C' : Finset ℕ}
    (hst : s ≠ t ∨ ¬ cs.IsMixed) (hst' : s' ≠ t' ∨ ¬ cs'.IsMixed)
    (h01 : slotHead cs s t R C 0 1 = slotHead cs' s' t' R' C' 0 1)
    (h10 : slotHead cs s t R C 1 0 = slotHead cs' s' t' R' C' 1 0) :
    (slotHead cs s t R C 0 0 = slotHead cs' s' t' R' C' 0 0 ∨
        slotHead cs s t R C 0 0 = slotHead cs' s' t' R' C' 1 1) ∧
      (slotHead cs s t R C 1 1 = slotHead cs' s' t' R' C' 0 0 ∨
        slotHead cs s t R C 1 1 = slotHead cs' s' t' R' C' 1 1) := by
  have f := slotNF_of_slot hst R C
  have f' := slotNF_of_slot hst' R' C'
  rw [← h01, ← h10] at f'
  exact ⟨slotNF_unique f' f, slotNF_unique f' (slotNF_swap f)⟩

theorem eq_of_iff_binary {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (h : a = 1 ↔ b = 1) :
    a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

theorem isBase_hst {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C) :
    s ≠ t ∨ ¬ cs.IsMixed := by
  cases cs
  · exact Or.inr (by simp [AttachCase.IsMixed])
  · exact Or.inr (by simp [AttachCase.IsMixed])
  · exact Or.inl (fun h => hb.2 (h ▸ hb.1))
  · exact Or.inl (fun h => hb.2 (h ▸ hb.1))

/-- **`FreeNative` from the head lists.**  Let the end windows of `P` agree with the inner of the
legal mark `ω`, let the head lists of `P` at `0`, `M` be the caps of a cap table and the head list at
`t` one of its two neutral lists, and let the board be cut at `t p + w + 1`.  Then the words of `P` on
the head `t` are those of `ω ∘ A` for an outer `A` of span `M` with equal bits at `t`. -/
theorem freeNative_of_headLists {n : ℕ} {P : Profile n} {ω : MarkedInner} {p M t : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf2 : 2 ≤ p)
    (hsp : Prof.span P = M * p + ω.width) (hwin : WindowsAgree p ω.E P.cells)
    (ht1 : 1 ≤ t) (htM : t < M)
    (hcut : IsCut (Prof.properPaddedInverse P) (t * p + ω.width + 1))
    (hnat : ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R C : Finset ℕ), IsBase cs s₀ t₀ R C ∧
      headLists (wordX P.cells) (wordY P.cells) p ω.width 0 = slotHead cs s₀ t₀ R C 0 1 ∧
      headLists (wordX P.cells) (wordY P.cells) p ω.width M = slotHead cs s₀ t₀ R C 1 0 ∧
      (headLists (wordX P.cells) (wordY P.cells) p ω.width t = slotHead cs s₀ t₀ R C 0 0 ∨
        headLists (wordX P.cells) (wordY P.cells) p ω.width t = slotHead cs s₀ t₀ R C 1 1)) :
    FreeNative P ω p M t := by
  have hw := width_lt_of_legal hω hper
  have hp0 : 0 < p := by omega
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨τ, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨-, -, hst⟩ := phases_le hω hph
  have hR₀ := rowOuter_connected 2 (by norm_num)
  have hspR₀ := span_rowOuter 2 (by norm_num)
  set R₀ := rowOuter 2 (by norm_num) with hR₀def
  set H0 := headLists (wordX (ω.compose R₀)) (wordY (ω.compose R₀)) p ω.width 0 with hH0
  have key : ∀ B : Diagram, IsConnectedSkew B → ∀ j ≤ span B,
      headLists (wordX (ω.compose B)) (wordY (ω.compose B)) p ω.width j =
        slotHead ω.case s τ H0.1 H0.2 (wordX B j) (wordY B j) := by
    intro B hB j hj
    rw [compose_head_eq hω hper hf2 hph hB hj, headLists_zero_compose_eq hω hper hf2 hph hB hR₀]
  obtain ⟨e0, eM⟩ := headLists_ends_compose_of_windowsAgree hω hper hf2 P (K := M) (by omega) hsp
    hwin hR₀
  have h0' : headLists (wordX P.cells) (wordY P.cells) p ω.width 0 =
      slotHead ω.case s τ H0.1 H0.2 0 1 := by
    rw [e0, key R₀ hR₀ 0 (Nat.zero_le _), wordX_zero, wordY_zero]
  have hM' : headLists (wordX P.cells) (wordY P.cells) p ω.width M =
      slotHead ω.case s τ H0.1 H0.2 1 0 := by
    rw [eM, key R₀ hR₀ _ le_rfl, wordX_span hR₀, wordY_span hR₀]
  obtain ⟨cs, s₀, t₀, R, C, hb, hI, hT, hZ⟩ := hnat
  obtain ⟨hpair0, hpair1⟩ := slot_pair_sub (isBase_hst hb) hst (hI.symm.trans h0') (hT.symm.trans hM')
  have hZ' : headLists (wordX P.cells) (wordY P.cells) p ω.width t =
      slotHead ω.case s τ H0.1 H0.2 0 0 ∨
      headLists (wordX P.cells) (wordY P.cells) p ω.width t =
        slotHead ω.case s τ H0.1 H0.2 1 1 := by
    rcases hZ with h | h
    · rcases hpair0 with h' | h' <;> [exact Or.inl (h.trans h'); exact Or.inr (h.trans h')]
    · rcases hpair1 with h' | h' <;> [exact Or.inl (h.trans h'); exact Or.inr (h.trans h')]
  have hPc : IsConnectedSkew P.cells := P.isConnectedSkew_cells
  have hmain : ∃ A : Diagram, IsConnectedSkew A ∧ span A = M ∧ wordX A t = wordY A t ∧
      headLists (wordX P.cells) (wordY P.cells) p ω.width t =
        headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width t := by
    rcases hZ' with h | h
    · obtain ⟨A, hA, hsA, hx, hy⟩ := exists_outer_bits (M := M) (t := t) ht1 htM 0 (Or.inl rfl)
      refine ⟨A, hA, hsA, by rw [hx, hy], ?_⟩
      rw [key A hA t (by omega), hx, hy]; exact h
    · obtain ⟨A, hA, hsA, hx, hy⟩ := exists_outer_bits (M := M) (t := t) ht1 htM 1 (Or.inr rfl)
      refine ⟨A, hA, hsA, by rw [hx, hy], ?_⟩
      rw [key A hA t (by omega), hx, hy]; exact h
  obtain ⟨A, hA, hsA, hbit, hlist⟩ := hmain
  have hAc := hω.isConnectedSkew_compose hA
  have hmul : t * p < M * p := Nat.mul_lt_mul_of_pos_right htM hp0
  refine ⟨A, hA, hsA, by omega, htM, by omega, hcut, ?_, ?_⟩
  · rw [hbit]
  · intro j hj
    have h1 := Finset.ext_iff.mp (congrArg Prod.fst hlist) j
    have h2 := Finset.ext_iff.mp (congrArg Prod.snd hlist) j
    simp only [headLists, Finset.mem_filter, Finset.mem_range] at h1 h2
    have hj' : j < ω.width + 1 := by omega
    exact ⟨eq_of_iff_binary (word_binary hPc _).1 (word_binary hAc _).1
        ⟨fun h => (h1.mp ⟨hj', h⟩).2, fun h => (h1.mpr ⟨hj', h⟩).2⟩,
      eq_of_iff_binary (word_binary hPc _).2 (word_binary hAc _).2
        ⟨fun h => (h2.mp ⟨hj', h⟩).2, fun h => (h2.mpr ⟨hj', h⟩).2⟩⟩

end SkewRestorationClock.Grid
