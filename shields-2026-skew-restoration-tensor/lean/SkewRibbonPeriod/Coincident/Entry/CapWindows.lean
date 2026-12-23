-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/CapWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/CapWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/CapWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.CapFrame
import SkewRibbonPeriod.Coincident.Entry.Defs
import SkewRibbonPeriod.Empty.SeamWords
import SkewRibbonPeriod.Reduction.CoreChartCases

/-!
# The cap windows of the coincident source

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "`φ = s_{B_*}`, where `B_*` is the actual mark with
its common beta `τ` deleted from both lists.  Put `B_0 = B_L = B_*`."

For a source `S` with the data of the reader, of beta lists `X_S`, `Y_S` (`cellProfile`), put
`τ = phaseS ω`.  On the windows `[0, u]`, `[A g, A g + u]`, `[(L - A) g, (L - A) g + u]` and
`[L g, L g + u]` (`reader_cap_lists`):

* the bottom window carries the lists of band `A`, with `τ` added to the column list, and `τ` is
  not a column beta of band `A`;
* the top window carries the lists of band `L - A`, with `τ` added to the row list, and `τ` is not
  a row beta of band `L - A`.

So once the end column `τ` and the end row `L g + τ` are taken as borders, the two cap blocks are
the blocks of bands `A` and `L - A`, which are internal bands since `A < L`.  This is
`CapFrame.cap_frame` read on the source through `IsChartOf`; the first band `A` and the last band
`L - A` are the seams at `j = 1` and `j = m - 1` of the row outer of `m` cells.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

namespace CapFrame

/-- The closed words are unchanged by translating a connected diagram. -/
theorem words_translate {F : Diagram} (hF : IsConnectedSkew F) (t : ℤ × ℤ) {k : ℤ} (h0 : 0 ≤ k)
    (hN : k ≤ (span F : ℤ)) :
    Xw (translate t F) k = Xw F k ∧ Yw (translate t F) k = Yw F k := by
  have hsp : span (translate t F) = span F := span_translate t
  have hpos := span_pos hF
  by_cases hk0 : k = 0
  · subst hk0; simp [Xw_zero, Yw_zero]
  by_cases hkN : k = (span F : ℤ)
  · subst hkN
    simp [Xw, Yw, hsp]
  · have h1 : 1 ≤ k := by omega
    have h2 : k < (span F : ℤ) := by omega
    rw [Xw_of_mem h1 h2, Yw_of_mem h1 h2, Xw_of_mem h1 (by rw [hsp]; exact h2),
      Yw_of_mem h1 (by rw [hsp]; exact h2)]
    exact ⟨wordB_translate hF t h1 h2, wordA_translate hF t h1 h2⟩

/-- **A row beta is a position of the closed upper word.** -/
theorem mem_xi_iff_Xw {S : Diagram} (hS : IsConnectedSkew S) (x : ℤ) :
    x ∈ Finset.univ.image (cellProfile S).2.xi ↔
      0 ≤ x ∧ x ≤ (span S : ℤ) ∧ Xw S x = 1 := by
  rw [mem_xi_iff_word hS]
  have hpos := span_pos hS
  constructor
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨by omega, le_rfl, Xw_span (by omega)⟩
    · exact ⟨by omega, h2.le, by rw [Xw_of_mem h1 h2]; exact h3⟩
  · rintro ⟨h0, h1, h2⟩
    by_cases hx : x = (span S : ℤ)
    · exact Or.inl hx
    · by_cases hx0 : x = 0
      · subst hx0; rw [Xw_zero] at h2; omega
      · exact Or.inr ⟨by omega, by omega, by rw [← Xw_of_mem (by omega) (by omega)]; exact h2⟩

/-- **A column beta is a position of the closed lower word.** -/
theorem mem_zeta_iff_Yw {S : Diagram} (hS : IsConnectedSkew S) (y : ℤ) :
    y ∈ Finset.univ.image (cellProfile S).2.zeta ↔
      0 ≤ y ∧ y ≤ (span S : ℤ) ∧ Yw S y = 1 := by
  rw [mem_zeta_iff_word hS]
  have hpos := span_pos hS
  constructor
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨le_rfl, by omega, Yw_zero S⟩
    · exact ⟨by omega, h2.le, by rw [Yw_of_mem h1 h2]; exact h3⟩
  · rintro ⟨h0, h1, h2⟩
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · by_cases hy : y = (span S : ℤ)
      · subst hy; rw [Yw_span (by omega)] at h2; omega
      · exact Or.inr ⟨by omega, by omega, by rw [← Yw_of_mem (by omega) (by omega)]; exact h2⟩

end CapFrame

open CapFrame

/-- **The cap windows of the reader source.**  With `X`, `Y` the beta lists of `S` and
`τ = phaseS ω`, the bottom window `[0, u]` carries the lists of band `A` with `τ` added to the
columns, and the top window `[L g, L g + u]` the lists of band `L - A` with `τ` added to the rows;
`τ` is a column beta of neither band `A` nor (by the mirror statement) a row beta of band
`L - A`. -/
theorem reader_cap_lists {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}
    (hR : ReaderData S χ A B g u m j k L r) :
    ∃ τ : ℕ, 0 < τ ∧ τ < u ∧ phaseS χ.ω = τ ∧ ∀ d : ℕ, d ≤ u →
      ((d : ℤ) ∈ Finset.univ.image (cellProfile S).2.xi ↔
          ((A * g + d : ℕ) : ℤ) ∈ Finset.univ.image (cellProfile S).2.xi) ∧
      ((d : ℤ) ∈ Finset.univ.image (cellProfile S).2.zeta ↔
          ((A * g + d : ℕ) : ℤ) ∈ Finset.univ.image (cellProfile S).2.zeta ∨ d = τ) ∧
      (((L * g + d : ℕ) : ℤ) ∈ Finset.univ.image (cellProfile S).2.zeta ↔
          (((L - A) * g + d : ℕ) : ℤ) ∈ Finset.univ.image (cellProfile S).2.zeta) ∧
      (((L * g + d : ℕ) : ℤ) ∈ Finset.univ.image (cellProfile S).2.xi ↔
          (((L - A) * g + d : ℕ) : ℤ) ∈ Finset.univ.image (cellProfile S).2.xi ∨ d = τ) ∧
      ((A * g + τ : ℕ) : ℤ) ∉ Finset.univ.image (cellProfile S).2.zeta ∧
      (((L - A) * g + τ : ℕ) : ℤ) ∉ Finset.univ.image (cellProfile S).2.xi := by
  obtain ⟨hχ, ⟨t, hSt⟩, -⟩ := hR.minimal
  have hwpos : 0 < χ.ω.width := by rw [hR.width]; have := hR.width_two; omega
  have hW : χ.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : χ.ω.width = 0 := by simp [width, span, contents, h]
    omega
  have hl : χ.ω.IsLegalNonempty := ⟨hχ.2.2.2, hW⟩
  obtain ⟨s, t', hph⟩ := hl.exists_phases
  obtain ⟨e1, e2⟩ := phase_eq hl hph
  have hst : s = t' := by rw [← e1, ← e2]; exact hR.coincident.1
  subst hst
  have hτ0 : 0 < s := by rw [← e1]; exact hR.coincident.2.1
  have hτu : s < u := by rw [← e1]; exact_mod_cast hR.coincident.2.2
  obtain ⟨τ, rfl⟩ : ∃ τ : ℕ, s = τ := ⟨s.toNat, by omega⟩
  refine ⟨τ, by exact_mod_cast hτ0, by exact_mod_cast hτu, e1, fun d hd => ?_⟩
  have hD := hχ.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hχ.2.2.2.isConnectedSkew_compose hD
  have hS : IsConnectedSkew S := by rw [hSt]; exact isConnectedSkew_translate t hF
  have hNF := span_compose hD hχ.2.2.2
  have hspS : (span S : ℤ) = (span (χ.ω.compose χ.D) : ℤ) := by rw [hSt, span_translate]; rfl
  have hper := hR.period
  have hwz : χ.ω.widthZ = (u : ℤ) := by
    have : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
    rw [this, hR.width]
  have hm := hR.outer_span
  have hL := hR.L_eq
  have hm2 := hR.outer_two
  have hA2 := hR.A_two
  have hNS : (span S : ℤ) = ((L * g + u : ℕ) : ℤ) := by rw [hR.span_eq]
  have hNF' : (span (χ.ω.compose χ.D) : ℤ) = (m : ℤ) * ((A * g : ℕ) : ℤ) + u := by
    rw [hNF, hper, hm, ← hwz]; rfl
  -- the words of `S` are those of the composite on `[0, N]`
  have hw : ∀ x : ℤ, 0 ≤ x → x ≤ (span (χ.ω.compose χ.D) : ℤ) →
      Xw S x = Xw (χ.ω.compose χ.D) x ∧ Yw S x = Yw (χ.ω.compose χ.D) x := fun x h0 h1 => by
    rw [hSt]; exact words_translate hF t h0 h1
  have hph' : χ.ω.IsPhases (τ : ℤ) (τ : ℤ) := hph
  have hca := hR.case_a
  have hr := hR.outer_row
  have hmD : (span χ.D : ℤ) = m := by exact_mod_cast hm
  have hdw : (d : ℤ) ≤ χ.ω.widthZ := by rw [hwz]; exact_mod_cast hd
  have cf1 := cap_frame hl hca hph' (by exact_mod_cast hτ0) hD hr (j := 1) le_rfl
    (by rw [hmD]; exact_mod_cast hm2) (d := d) (by positivity) hdw
  have cfm := cap_frame hl hca hph' (by exact_mod_cast hτ0) hD hr (j := (m : ℤ) - 1)
    (by omega) (by rw [hmD]; omega) (d := d) (by positivity) hdw
  rw [hmD, hper] at cf1 cfm
  -- the positions, as integers
  have hLg : ((L * g : ℕ) : ℤ) = (m : ℤ) * ((A * g : ℕ) : ℤ) := by rw [hL]; push_cast; ring
  have hLA : (((L - A) * g : ℕ) : ℤ) = ((m : ℤ) - 1) * ((A * g : ℕ) : ℤ) := by
    rw [hL, show m * A - A = (m - 1) * A by rw [Nat.sub_mul, one_mul]]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
  have p1 : ((A * g + d : ℕ) : ℤ) = 1 * ((A * g : ℕ) : ℤ) + d := by push_cast; ring
  have pm : (((L - A) * g + d : ℕ) : ℤ) = ((m : ℤ) - 1) * ((A * g : ℕ) : ℤ) + d := by
    rw [Nat.cast_add, hLA]
  have pL : ((L * g + d : ℕ) : ℤ) = (m : ℤ) * ((A * g : ℕ) : ℤ) + d := by
    rw [Nat.cast_add, hLg]
  have hAg : (u : ℤ) < ((A * g : ℕ) : ℤ) := by
    have := hR.width_lt; push_cast; nlinarith
  have hmA : (2 : ℤ) * ((A * g : ℕ) : ℤ) ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) (by positivity)
  have hAg' : (u : ℤ) ≤ ((A * g : ℕ) : ℤ) := hAg.le
  have hdu : (d : ℤ) ≤ u := by exact_mod_cast hd
  have hu0 : (0 : ℤ) ≤ u := by positivity
  have b0 : ∀ x : ℤ, 0 ≤ x → x ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) + u →
      Xw S x = Xw (χ.ω.compose χ.D) x ∧ Yw S x = Yw (χ.ω.compose χ.D) x :=
    fun x h0 h1 => hw x h0 (by rw [hNF']; exact h1)
  have hbitX := fun x (h0 : 0 ≤ x) (h1 : x ≤ (span (χ.ω.compose χ.D) : ℤ)) => Xw_bit hF h0 h1
  have hbitY := fun x (h0 : 0 ≤ x) (h1 : x ≤ (span (χ.ω.compose χ.D) : ℤ)) => Yw_bit hF h0 h1
  have mX : ∀ x : ℤ, 0 ≤ x → x ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) + u →
      (x ∈ Finset.univ.image (cellProfile S).2.xi ↔ Xw (χ.ω.compose χ.D) x = 1) :=
    fun x h0 h1 => by
      rw [mem_xi_iff_Xw hS, hspS, hNF', (b0 x h0 h1).1]
      exact ⟨fun h => h.2.2, fun h => ⟨h0, h1, h⟩⟩
  have mY : ∀ x : ℤ, 0 ≤ x → x ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) + u →
      (x ∈ Finset.univ.image (cellProfile S).2.zeta ↔ Yw (χ.ω.compose χ.D) x = 1) :=
    fun x h0 h1 => by
      rw [mem_zeta_iff_Yw hS, hspS, hNF', (b0 x h0 h1).2]
      exact ⟨fun h => h.2.2, fun h => ⟨h0, h1, h⟩⟩
  have hG0 : (0 : ℤ) ≤ ((A * g : ℕ) : ℤ) := by positivity
  have eG : ((m : ℤ) - 1) * ((A * g : ℕ) : ℤ) =
      (m : ℤ) * ((A * g : ℕ) : ℤ) - ((A * g : ℕ) : ℤ) := by ring
  have hd0 : (0 : ℤ) ≤ d := by positivity
  have r0 : 0 ≤ (d : ℤ) := hd0
  have r1 : 0 ≤ 1 * ((A * g : ℕ) : ℤ) + d := by linarith
  have rm : 0 ≤ ((m : ℤ) - 1) * ((A * g : ℕ) : ℤ) + d := by linarith
  have rL : 0 ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) + d := by linarith
  have s1 : 1 * ((A * g : ℕ) : ℤ) + d ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) + u := by linarith
  have sm : ((m : ℤ) - 1) * ((A * g : ℕ) : ℤ) + d ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) + u := by
    linarith
  have sL : (m : ℤ) * ((A * g : ℕ) : ℤ) + d ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) + u := by linarith
  have s0 : (d : ℤ) ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) + u := by linarith
  have hN0 : (span (χ.ω.compose χ.D) : ℤ) = (m : ℤ) * ((A * g : ℕ) : ℤ) + u := hNF'
  obtain ⟨c1, c2, -, -⟩ := cf1
  obtain ⟨-, -, c3, c4⟩ := cfm
  have bx1 := hbitX _ r1 (by rw [hN0]; exact s1)
  have by1 := hbitY _ r1 (by rw [hN0]; exact s1)
  have bxm := hbitX _ rm (by rw [hN0]; exact sm)
  have bym := hbitY _ rm (by rw [hN0]; exact sm)
  have bx0 := hbitX _ r0 (by rw [hN0]; exact s0)
  have by0 := hbitY _ r0 (by rw [hN0]; exact s0)
  have bxL := hbitX _ rL (by rw [hN0]; exact sL)
  have byL := hbitY _ rL (by rw [hN0]; exact sL)
  rw [p1, pm, pL, mX _ r0 s0, mX _ r1 s1, mY _ r0 s0, mY _ r1 s1, mY _ rL sL, mY _ rm sm,
    mX _ rL sL, mX _ rm sm]
  refine ⟨by rw [c1], ?_, by rw [c3], ?_, ?_, ?_⟩
  · rw [c2]; split_ifs with h <;> constructor <;> intro h' <;> omega
  · rw [c4]; split_ifs with h <;> constructor <;> intro h' <;> omega
  · -- `τ` is not a column beta of band `A`
    have q := cap_frame hl hca hph' (by exact_mod_cast hτ0) hD hr (j := 1) le_rfl
      (by rw [hmD]; exact_mod_cast hm2) (d := τ) (by positivity)
      (by rw [hwz]; exact_mod_cast hτu.le)
    rw [hmD, hper, ite_eq_left rfl] at q
    have hτu' : (τ : ℤ) ≤ u := by exact_mod_cast hτu.le
    have hτ0' : (0 : ℤ) ≤ τ := by positivity
    have r1' : 0 ≤ 1 * ((A * g : ℕ) : ℤ) + τ := by linarith
    have s1' : 1 * ((A * g : ℕ) : ℤ) + τ ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) + u := by linarith
    have bt := hbitY _ hτ0' (by rw [hN0]; linarith : (τ : ℤ) ≤ _)
    have bs := hbitY _ r1' (by rw [hN0]; exact s1')
    rw [show ((A * g + τ : ℕ) : ℤ) = 1 * ((A * g : ℕ) : ℤ) + τ by push_cast; ring,
      mY _ r1' s1']
    omega
  · -- `τ` is not a row beta of band `L - A`
    have q := cap_frame hl hca hph' (by exact_mod_cast hτ0) hD hr (j := (m : ℤ) - 1)
      (by omega) (by rw [hmD]; omega) (d := τ) (by positivity)
      (by rw [hwz]; exact_mod_cast hτu.le)
    rw [hmD, hper, ite_eq_left rfl] at q
    have hτu' : (τ : ℤ) ≤ u := by exact_mod_cast hτu.le
    have hτ0' : (0 : ℤ) ≤ τ := by positivity
    have rm' : 0 ≤ ((m : ℤ) - 1) * ((A * g : ℕ) : ℤ) + τ := by linarith
    have sm' : ((m : ℤ) - 1) * ((A * g : ℕ) : ℤ) + τ ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) + u := by
      linarith
    have rL' : 0 ≤ (m : ℤ) * ((A * g : ℕ) : ℤ) + τ := by linarith
    have bt := hbitX _ rL' (by rw [hN0]; linarith)
    have bs := hbitX _ rm' (by rw [hN0]; exact sm')
    rw [show (((L - A) * g + τ : ℕ) : ℤ) = ((m : ℤ) - 1) * ((A * g : ℕ) : ℤ) + τ by
      rw [Nat.cast_add, hLA], mX _ rm' sm']
    omega

end SkewRibbonPeriod
