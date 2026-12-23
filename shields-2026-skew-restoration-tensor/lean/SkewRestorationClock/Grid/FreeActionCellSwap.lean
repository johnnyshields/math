/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCellSwap.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionSwap
import SkewRestorationClock.Grid.FreeActionCellNesting
import SkewRestorationClock.Grid.FreeActionNestWords

/-!
# The words of a one-cell composite and of the row strip, for the cases `HH` and `HV`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary words»
(`eq:ports`, `eq:cap-table`) and «Compensated inputs and the last column» (`lem:free-action`,
`a = t = 1`).

For a legal mark `ω` of case `HH` or `HV` (`ω.case = .a` or `.c`), a one-cell outer `A` and a row strip
`R` of span `N ≥ 2`, the port reads `X_s = x`: the head of block `1` of the cell has the row `p + s`
that the strip lacks.  The words agree on `[1, p + w]` except for the row `p + s`
(`cell_word_facts_ac`).  When `s < w` the strip has the top row `p + w` and the selection of the strip
below `p + w` is that of the cell with the row `p + s` exchanged for `p + w`; when `s = w` the two
selections agree (`swap_of_words`, `eq_of_words`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Strip SkewRestorationClock.Windows PowerSeries Matrix

variable {ω : MarkedInner}

/-- The head lists of the strip at the bits `(0, 0)` against those of the cell at `(1, 0)`: the
columns agree, the rows differ by the phase `s`, for `HH` and `HV`. -/
theorem slotHead_cell_strip_ac (cs : AttachCase) (s t : ℕ) (hcs : cs = .a ∨ cs = .c)
    (R C : Finset ℕ) :
    (∀ r, r ∈ (slotHead cs s t R C 0 0).1 ↔ (r ≠ s ∧ r ∈ (slotHead cs s t R C 1 0).1)) ∧
    (slotHead cs s t R C 0 0).2 = (slotHead cs s t R C 1 0).2 ∧
    s ∈ (slotHead cs s t R C 1 0).1 := by
  rcases hcs with rfl | rfl
  · refine ⟨fun r => ?_, ?_, ?_⟩
    · simp only [slotHead, rowSlots, rowSlotVal, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton]
      by_cases hr : r = s <;> simp [hr]
    · ext r; simp [slotHead, colSlots, colSlotVal]
    · simp [slotHead, rowSlots, rowSlotVal]
  · refine ⟨fun r => ?_, ?_, ?_⟩
    · simp only [slotHead, rowSlots, rowSlotVal, Finset.mem_union, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hr : r = s <;> by_cases hrt : r = t <;> simp [hr, hrt]
    · ext r; simp [slotHead, colSlots, colSlotVal]
    · simp [slotHead, rowSlots, rowSlotVal]

set_option maxHeartbeats 1000000 in
/-- **The word facts of the exchange for a one-cell outer and a row strip.** -/
theorem cell_word_facts_ac {p s t N : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hcase : ω.case = .a ∨ ω.case = .c) {A R : Diagram}
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = 1) (hspR : span R = N)
    (hN : 2 ≤ N) (hRY1 : wordY R 1 = 0) (hRX1 : wordX R 1 = 0) :
    (∀ k, 1 ≤ k → k ≤ p + ω.width → (wordY (ω.compose R) k = 1 ↔ wordY (ω.compose A) k = 1)) ∧
    (∀ k, 1 ≤ k → k ≤ p + ω.width →
      ((k < N * p + ω.width ∧ wordX (ω.compose R) k = 1) ↔
        ((k = p + ω.width ∧ s ≠ ω.width) ∨
          (k < p + ω.width ∧ wordX (ω.compose A) k = 1 ∧ k ≠ p + s)))) ∧
    wordX (ω.compose A) (p + s) = 1 := by
  obtain ⟨hs, ht, hst⟩ := phases_le hω hph
  have hw := width_lt_of_legal hω hp
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  rw [hspA] at hsA
  rw [hspR] at hsR
  have hCA := hω.isConnectedSkew_compose hA
  have hCR := hω.isConnectedSkew_compose hR
  have hHA := compose_head_eq hω hp hf hph hA (j := 1) (by omega)
  have hHR := compose_head_eq hω hp hf hph hR (j := 1) (by omega)
  have hzero := headLists_zero_compose_eq hω hp hf hph hA hR
  rw [← hzero] at hHR
  have hbA : wordX A 1 = 1 := by rw [← hspA]; exact wordX_span hA
  have hbY : wordY A 1 = 0 := by rw [← hspA]; exact wordY_span hA
  rw [hbA, hbY] at hHA
  rw [hRX1, hRY1] at hHR
  obtain ⟨hrows, hcols, hsn⟩ := slotHead_cell_strip_ac ω.case s t hcase
    (headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width 0).1
    (headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width 0).2
  have memX : ∀ (B : Diagram) (r : ℕ), r ≤ ω.width →
      (r ∈ (headLists (wordX B) (wordY B) p ω.width 1).1 ↔ wordX B (1 * p + r) = 1) := by
    intro B r hr; simp [headLists, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_of_le hr]
  have memY : ∀ (B : Diagram) (r : ℕ), r ≤ ω.width →
      (r ∈ (headLists (wordX B) (wordY B) p ω.width 1).2 ↔ wordY B (1 * p + r) = 1) := by
    intro B r hr; simp [headLists, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_of_le hr]
  have hXeq : ∀ r, r ≤ ω.width →
      (wordX (ω.compose R) (1 * p + r) = 1 ↔
        (wordX (ω.compose A) (1 * p + r) = 1 ∧ r ≠ s)) := by
    intro r hr
    rw [← memX _ r hr, ← memX _ r hr, hHA, hHR, hrows]
    tauto
  have hYeq : ∀ r, r ≤ ω.width →
      (wordY (ω.compose R) (1 * p + r) = 1 ↔ wordY (ω.compose A) (1 * p + r) = 1) := by
    intro r hr
    rw [← memY _ r hr, ← memY _ r hr, hHA, hHR, hcols]
  refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_, ?_⟩
  · by_cases hkp : k < p
    · have h1 := compose_first_words hω hp hA hk1 hkp
      have h2 := compose_first_words hω hp hR hk1 hkp
      rw [h1.2, h2.2]
    · obtain ⟨r, rfl⟩ : ∃ r, k = 1 * p + r := ⟨k - p, by omega⟩
      exact hYeq r (by omega)
  · have hk3 : k < N * p + ω.width := by
      have : 2 * p ≤ N * p := Nat.mul_le_mul_right p hN
      by_cases hkp : k < p
      · omega
      · omega
    by_cases hkp : k < p
    · have h1 := compose_first_words hω hp hA hk1 hkp
      have h2 := compose_first_words hω hp hR hk1 hkp
      rw [h1.1, h2.1]
      constructor
      · rintro ⟨-, h⟩; exact Or.inr ⟨by omega, h, by omega⟩
      · rintro (⟨h, -⟩ | ⟨-, h, -⟩)
        · omega
        · exact ⟨hk3, h⟩
    · obtain ⟨r, rfl⟩ : ∃ r, k = 1 * p + r := ⟨k - p, by omega⟩
      have hr : r ≤ ω.width := by omega
      rw [one_mul] at hk3 ⊢
      have hX := hXeq r hr
      rw [one_mul] at hX
      by_cases hrw : r = ω.width
      · subst hrw
        have htop : wordX (ω.compose A) (p + ω.width) = 1 := by
          have := wordX_span hCA
          rw [hsA, one_mul] at this
          exact this
        constructor
        · rintro ⟨-, h⟩
          have := hX.1 h
          exact Or.inl ⟨rfl, fun h' => this.2 h'.symm⟩
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact ⟨hk3, hX.2 ⟨htop, fun h' => h h'.symm⟩⟩
          · omega
      · constructor
        · rintro ⟨-, h⟩
          have := hX.1 h
          exact Or.inr ⟨by omega, this.1, fun h' => this.2 (by omega)⟩
        · rintro (⟨h, -⟩ | ⟨-, h, h'⟩)
          · omega
          · exact ⟨hk3, hX.2 ⟨h, fun h'' => h' (by omega)⟩⟩
  · have h1 : wordX (ω.compose A) (1 * p + s) = 1 := by
      have hmem := (memX (ω.compose A) s hs).1
      rw [hHA] at hmem
      exact hmem hsn
    rwa [one_mul] at h1

section Exchange

variable {K : Type*} [Field K]

/-- **The units of two boards with equal selections below `S` agree below `S`.** -/
theorem eq_unit_diff {m S : ℕ} (hS : S ≤ m) {g : K⟦X⟧}
    {Lc : Matrix (Fin (S + 1)) (Fin (S + 1)) K} {Cc Ic : Finset (Fin (S + 1))}
    (hLc : IsPaddedInverse (mulMat S g) Lc Cc Ic)
    {Ls : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {Cs Is : Finset (Fin (m + 1))}
    (hLs : IsPaddedInverse (mulMat m g) Ls Cs Is) (hcut : IsCut Ls (S + 1))
    {r : Fin (m + 1)} (hr : r ∉ Ic.map (castE hS)) (hrS : r.val = S)
    (hC : Cs.filter (fun c => c.val ≤ S) = Cc.map (castE hS))
    (hI : Is.filter (fun i => i.val ≤ S) = Ic.map (castE hS))
    (k : Fin (m + 1)) (hk : k.val ≤ S) :
    coeff (k : ℕ) (unitU m Ls g) - coeff (k : ℕ) (unitU S Lc g) =
      -(coeff S (valueV S Lc g) * Ls k r) := by
  have hLe := extM_padded hS hLc
  have hLt := truncM_padded S hLs hcut
  rw [hC, hI] at hLt
  have heq : extM hS Lc = truncM S Ls := hLe.unique hLt
  have hr0 : ∀ c, truncM S Ls c r = 0 := fun c => by
    rw [← heq]; exact hLe.col_eq_zero c r hr
  have hLsr : Ls k r = 0 := by
    have h := hr0 k
    simpa [truncM, hk, hrS] using h
  rw [hLsr, mul_zero, neg_zero]
  have := unit_diff_of_rel hS hLc hcut hrS (fun c i => by rw [hr0 c, zero_mul, add_zero, heq]) k hk
  rw [hLsr, mul_zero, neg_zero] at this
  exact this

end Exchange

set_option maxHeartbeats 1000000 in
/-- **The exchange of the selections from the words.** -/
theorem swap_of_words {BA BR : Diagram} (hCA : IsConnectedSkew BA) (hCR : IsConnectedSkew BR)
    (hSm : Prof.span (cellProfile BA).2 ≤ Prof.span (cellProfile BR).2)
    (u r : Fin (Prof.span (cellProfile BR).2 + 1)) (hu1 : 1 ≤ u.val)
    (huS : u.val < Prof.span (cellProfile BA).2) (hrS : r.val = Prof.span (cellProfile BA).2)
    (hXu : wordX BA u.val = 1)
    (hY : ∀ k, 1 ≤ k → k ≤ Prof.span (cellProfile BA).2 →
      (wordY BR k = 1 ↔ wordY BA k = 1))
    (hX : ∀ k, 1 ≤ k → k ≤ Prof.span (cellProfile BA).2 →
      ((k < Prof.span (cellProfile BR).2 ∧ wordX BR k = 1) ↔
        (k = Prof.span (cellProfile BA).2 ∨
          (k < Prof.span (cellProfile BA).2 ∧ wordX BA k = 1 ∧ k ≠ u.val)))) :
    u ∈ (Finset.univ.image (Prof.properRow (cellProfile BA).2)).map (castE hSm) ∧
    r ∉ (Finset.univ.image (Prof.properRow (cellProfile BA).2)).map (castE hSm) ∧
    (Finset.univ.image (Prof.properCol (cellProfile BR).2)).filter
        (fun c => c.val ≤ Prof.span (cellProfile BA).2) =
      (Finset.univ.image (Prof.properCol (cellProfile BA).2)).map (castE hSm) ∧
    (Finset.univ.image (Prof.properRow (cellProfile BR).2)).filter
        (fun i => i.val ≤ Prof.span (cellProfile BA).2) =
      insert r (((Finset.univ.image (Prof.properRow (cellProfile BA).2)).map (castE hSm)).erase u) := by
  set S := Prof.span (cellProfile BA).2 with hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Finset.mem_map.2 ⟨⟨u.val, by omega⟩, ?_, Fin.ext rfl⟩
    rw [mem_image_properRow_word hCA]
    exact ⟨hu1, huS, hXu⟩
  · intro h
    obtain ⟨y, hy, hyc⟩ := Finset.mem_map.1 h
    have h1 := (mem_image_properRow_word hCA y).1 hy
    have : y.val = r.val := by simpa [castE_val] using congrArg Fin.val hyc
    omega
  · ext x
    simp only [Finset.mem_filter, Finset.mem_map, mem_image_properCol_word hCR,
      mem_image_properCol_word hCA]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨x.val, by omega⟩, ⟨h1, (hY x.val h1 h3).1 h2⟩, Fin.ext rfl⟩
    · rintro ⟨y, ⟨h1, h2⟩, hyx⟩
      have hv : y.val = x.val := by simpa [castE_val] using congrArg Fin.val hyx
      have hxS : x.val ≤ S := by have := y.2; omega
      exact ⟨⟨by omega, (hY x.val (by omega) hxS).2 (by rw [← hv]; exact h2)⟩, hxS⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, Finset.mem_map,
      mem_image_properRow_word hCR, mem_image_properRow_word hCA]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      rcases (hX x.val h1 h4).1 ⟨h2, h3⟩ with h | ⟨h, h', h''⟩
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr ⟨fun h0 => h'' (by rw [h0]), ⟨x.val, by omega⟩, ⟨h1, h, h'⟩, Fin.ext rfl⟩
    · rintro (hx | ⟨hxu, y, ⟨h1, h2, h3⟩, hyx⟩)
      · subst hx
        have := (hX x.val (by omega) (by omega)).2 (Or.inl hrS)
        exact ⟨⟨by omega, this.1, this.2⟩, by omega⟩
      · have hv : y.val = x.val := by simpa [castE_val] using congrArg Fin.val hyx
        have hxS : x.val ≤ S := by have := y.2; omega
        have hne : x.val ≠ u.val := fun h0 => hxu (Fin.ext h0)
        have := (hX x.val (by omega) hxS).2 (Or.inr ⟨by omega, by rw [← hv]; exact h3, hne⟩)
        exact ⟨⟨by omega, this.1, this.2⟩, hxS⟩

set_option maxHeartbeats 1000000 in
/-- **Equal selections from the words.** -/
theorem eq_of_words {BA BR : Diagram} (hCA : IsConnectedSkew BA) (hCR : IsConnectedSkew BR)
    (hSm : Prof.span (cellProfile BA).2 ≤ Prof.span (cellProfile BR).2)
    (r : Fin (Prof.span (cellProfile BR).2 + 1)) (hrS : r.val = Prof.span (cellProfile BA).2)
    (hY : ∀ k, 1 ≤ k → k ≤ Prof.span (cellProfile BA).2 →
      (wordY BR k = 1 ↔ wordY BA k = 1))
    (hX : ∀ k, 1 ≤ k → k ≤ Prof.span (cellProfile BA).2 →
      ((k < Prof.span (cellProfile BR).2 ∧ wordX BR k = 1) ↔
        (k < Prof.span (cellProfile BA).2 ∧ wordX BA k = 1))) :
    r ∉ (Finset.univ.image (Prof.properRow (cellProfile BA).2)).map (castE hSm) ∧
    (Finset.univ.image (Prof.properCol (cellProfile BR).2)).filter
        (fun c => c.val ≤ Prof.span (cellProfile BA).2) =
      (Finset.univ.image (Prof.properCol (cellProfile BA).2)).map (castE hSm) ∧
    (Finset.univ.image (Prof.properRow (cellProfile BR).2)).filter
        (fun i => i.val ≤ Prof.span (cellProfile BA).2) =
      (Finset.univ.image (Prof.properRow (cellProfile BA).2)).map (castE hSm) := by
  set S := Prof.span (cellProfile BA).2 with hS
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨y, hy, hyc⟩ := Finset.mem_map.1 h
    have h1 := (mem_image_properRow_word hCA y).1 hy
    have : y.val = r.val := by simpa [castE_val] using congrArg Fin.val hyc
    omega
  · ext x
    simp only [Finset.mem_filter, Finset.mem_map, mem_image_properCol_word hCR,
      mem_image_properCol_word hCA]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨x.val, by omega⟩, ⟨h1, (hY x.val h1 h3).1 h2⟩, Fin.ext rfl⟩
    · rintro ⟨y, ⟨h1, h2⟩, hyx⟩
      have hv : y.val = x.val := by simpa [castE_val] using congrArg Fin.val hyx
      have hxS : x.val ≤ S := by have := y.2; omega
      exact ⟨⟨by omega, (hY x.val (by omega) hxS).2 (by rw [← hv]; exact h2)⟩, hxS⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_map, mem_image_properRow_word hCR,
      mem_image_properRow_word hCA]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have := (hX x.val h1 h4).1 ⟨h2, h3⟩
      exact ⟨⟨x.val, by omega⟩, ⟨h1, this.1, this.2⟩, Fin.ext rfl⟩
    · rintro ⟨y, ⟨h1, h2, h3⟩, hyx⟩
      have hv : y.val = x.val := by simpa [castE_val] using congrArg Fin.val hyx
      have hxS : x.val ≤ S := by have := y.2; omega
      have := (hX x.val (by omega) hxS).2 ⟨by omega, by rw [← hv]; exact h3⟩
      exact ⟨⟨by omega, this.1, this.2⟩, hxS⟩

set_option maxHeartbeats 2000000 in
/-- **The units of the cell and of the strip differ by the terminal value, for every legal mark.**
The selection of the strip below the span of the cell is that of the cell with one row and one column
added (`VV`, `VH`), with one row exchanged (`HH`, `HV` with `s < w`), or equal to it (`s = w`). -/
theorem cell_unit_rel {p s t N : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = 1) (hspR : span R = N) (hN : 2 ≤ N) (hRY1 : wordY R 1 = 0)
    (hRX1 : wordX R 1 = 0)
    (hcut : IsCut (bdL (ω.compose R)) (Prof.span (cellProfile (ω.compose A)).2 + 1)) :
    ∃ (hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2)
      (r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)),
      r.val ≤ Prof.span (cellProfile (ω.compose A)).2 ∧
      ∀ k : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1),
        k.val ≤ Prof.span (cellProfile (ω.compose A)).2 →
        coeff (k : ℕ) (unitU _ (bdL (ω.compose R)) jtSeries) -
          coeff (k : ℕ) (unitU _ (bdL (ω.compose A)) jtSeries) =
        -(coeff (Prof.span (cellProfile (ω.compose A)).2)
          (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) *
            bdL (ω.compose R) k r) := by
  obtain ⟨hs, ht, hst⟩ := phases_le hω hph
  obtain ⟨hLs, h0s, hlasts⟩ := bdL_facts (ω.compose R)
  obtain ⟨hLc, h0c, hlastc⟩ := bdL_facts (ω.compose A)
  have hCA := hω.isConnectedSkew_compose hA
  have hCR := hω.isConnectedSkew_compose hR
  have h5 : Prof.span (cellProfile (ω.compose A)).2 = p + ω.width := by
    rw [span_bd hCA, span_compose_nat hω hp hA, hspA, one_mul]
  have h8 : Prof.span (cellProfile (ω.compose R)).2 = N * p + ω.width := by
    rw [span_bd hCR, span_compose_nat hω hp hR, hspR]
  have hNp : 2 * p ≤ N * p := Nat.mul_le_mul_right p hN
  have hw := width_lt_of_legal hω hp
  have hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2 := by
    omega
  by_cases hbd : ω.case = .b ∨ (ω.case = .d ∧ s ≠ t)
  · obtain ⟨hSm', cs, r, hrS, hcs, hr, hC, hI⟩ := cell_nesting hω hp hf hph hbd hA hR hspA hspR hN
      hRY1 hRX1
    exact ⟨hSm', r, hrS.le, fun k hk => nested_unit_diff hSm' hLc hLs hcut hcs hr hrS hC hI k hk⟩
  · have hac : ω.case = .a ∨ ω.case = .c := by
      have hmix : ω.case = .d → s ≠ t := fun hd => by
        rcases hst with h | h
        · exact h
        · exact absurd (Or.inr hd) h
      rcases hc : ω.case with _ | _ | _ | _
      · exact Or.inl rfl
      · exact absurd (Or.inl hc) hbd
      · exact Or.inr rfl
      · exact absurd (Or.inr ⟨hc, hmix hc⟩) hbd
    obtain ⟨hY, hX, hXu⟩ := cell_word_facts_ac hω hp hf hph hac hA hR hspA hspR hN hRY1 hRX1
    have hrlt : p + ω.width < Prof.span (cellProfile (ω.compose R)).2 + 1 := by omega
    set r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1) := ⟨p + ω.width, hrlt⟩ with hrdef
    have hrS : r.val = Prof.span (cellProfile (ω.compose A)).2 := by rw [h5]
    have hY' : ∀ k, 1 ≤ k → k ≤ Prof.span (cellProfile (ω.compose A)).2 →
        (wordY (ω.compose R) k = 1 ↔ wordY (ω.compose A) k = 1) := fun k h1 h2 =>
      hY k h1 (by omega)
    by_cases hsw : s = ω.width
    · have hX' : ∀ k, 1 ≤ k → k ≤ Prof.span (cellProfile (ω.compose A)).2 →
          ((k < Prof.span (cellProfile (ω.compose R)).2 ∧ wordX (ω.compose R) k = 1) ↔
            (k < Prof.span (cellProfile (ω.compose A)).2 ∧ wordX (ω.compose A) k = 1)) := by
        intro k h1 h2
        have := hX k h1 (by omega)
        have eS : k < Prof.span (cellProfile (ω.compose R)).2 ↔ k < N * p + ω.width := by rw [h8]
        rw [h5, eS]
        constructor
        · intro h
          rcases this.1 h with ⟨-, h'⟩ | ⟨h', h'', -⟩
          · exact absurd hsw h'
          · exact ⟨h', h''⟩
        · rintro ⟨h', h''⟩
          exact this.2 (Or.inr ⟨h', h'', by omega⟩)
      obtain ⟨hr, hC, hI⟩ := eq_of_words hCA hCR hSm r hrS hY' hX'
      exact ⟨hSm, r, hrS.le, fun k hk => eq_unit_diff hSm hLc hLs hcut hr hrS hC hI k hk⟩
    · have hsw' : s < ω.width := by omega
      obtain ⟨u, hu⟩ : ∃ u : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1), u.val = p + s :=
        ⟨⟨p + s, by omega⟩, rfl⟩
      have hX' : ∀ k, 1 ≤ k → k ≤ Prof.span (cellProfile (ω.compose A)).2 →
          ((k < Prof.span (cellProfile (ω.compose R)).2 ∧ wordX (ω.compose R) k = 1) ↔
            (k = Prof.span (cellProfile (ω.compose A)).2 ∨
              (k < Prof.span (cellProfile (ω.compose A)).2 ∧ wordX (ω.compose A) k = 1 ∧
                k ≠ u.val))) := by
        intro k h1 h2
        have := hX k h1 (by omega)
        have eS : k < Prof.span (cellProfile (ω.compose R)).2 ↔ k < N * p + ω.width := by rw [h8]
        rw [hu, h5, eS]
        simpa [hsw] using this
      obtain ⟨hu', hr, hC, hI⟩ := swap_of_words hCA hCR hSm u r (by omega) (by omega) hrS
        (by rw [hu]; exact hXu) hY' hX'
      exact ⟨hSm, r, hrS.le, fun k hk => swap_unit_diff hSm hLc hLs hcut hu' hr hrS hC hI k hk⟩

end SkewRestorationClock.Grid
