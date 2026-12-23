-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryFoldLt.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryFoldLt.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryFoldLt.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NativeClosuresLt
import SkewRibbonRecognition.Cofaces.OrdinaryFold

/-!
# The ordinary fold at a zero matrix from the readers below `r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`: the readers of the
zero first matrix at targets below `r` (`OrdinaryRowReaderLt`, `OrdinaryColReaderLt`) with the open
upper mates give the two native shift closures.

* `ordinary_closures_of_zero_matrix_lt`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- The row reader of `ph:ordinary-zero` at targets below `r`. -/
def OrdinaryRowReaderLt (J : Diagram) (v r δ : ℤ) : Prop :=
  ∀ i : ℤ, v < i → i < (span J : ℤ) → 0 < i - δ → i - δ < r → i ∉ betaX J → i - δ ∉ betaX J

/-- The column reader of `ph:ordinary-zero` at targets below `r`. -/
def OrdinaryColReaderLt (J : Diagram) (r v t δ : ℤ) : Prop :=
  ∀ j ∈ betaY J, v < j → j < (span J : ℤ) → j ≠ r + t + δ → 0 ≤ j - δ → j - δ < r →
    j - δ ∈ betaY J

variable {μ : MarkedInner} {s t : ℤ} {D : Diagram} {w : ℕ}

/-- **`ph:ordinary-zero` on the actual inner.** -/
theorem ordinary_closures_of_zero_matrix_lt (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hca : μ.case = .a) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    (hrowR : OrdinaryRowReaderLt μ.E μ.width μ.period ((μ.width : ℤ) - w))
    (hcolR : OrdinaryColReaderLt μ.E μ.period μ.width t ((μ.width : ℤ) - w)) :
    ShiftClosedOn (nativeRowSet μ.E μ.period.toNat s.toNat) μ.period.toNat ((μ.width : ℤ) - w)
        (fun x => x ≠ s.toNat) ∧
      ShiftClosedOn (nativeColSet μ.E μ.period.toNat) μ.period.toNat (-((μ.width : ℤ) - w))
        (fun x => x ≠ t.toNat) := by
  have h : μ.IsLegalNonempty := ⟨hμ, hW⟩
  have OW := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords h hca hph
  have hJ := h.isConnectedSkew_E
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  set E := μ.compose D with hEdef
  set M := span D with hMdef
  have hrz : (r : ℤ) = μ.period := Int.toNat_of_nonneg (by have := hμ.period_pos; omega)
  have hspanJ : (span μ.E : ℤ) = r + v := by rw [h.span_eq, hrz]; rfl
  have hEconn : IsConnectedSkew E := hμ.isConnectedSkew_compose hD
  have hspanE : (span E : ℤ) = M * r + v := by
    rw [hEdef, h.span_compose_eq hD, ← span_eq_of_isConnectedSkew hD, hrz]; rfl
  have hv1 := OW.v_pos
  have hvr := OW.v_lt
  have hs1 := OW.s_pos
  have hsv := OW.s_le
  have htv := OW.t_lt
  have hwr : w < r := by omega
  have hXJ : ∀ x : ℤ, 1 ≤ x → x < r + v → (x ∈ betaX μ.E ↔ wordB μ.E x = 1) := fun x h1 h2 =>
    mem_betaX_iff_wordB hJ h1 (by omega)
  have hYJ : ∀ y : ℤ, 1 ≤ y → y < r + v → (y ∈ betaY μ.E ↔ wordA μ.E y = 1) := fun y h1 h2 =>
    mem_betaY_iff_wordA hJ h1 (by omega)
  have hXE : ∀ x : ℤ, 1 ≤ x → x < M * r + v → (x ∈ betaX E ↔ wordB E x = 1) := fun x h1 h2 =>
    mem_betaX_iff_wordB hEconn h1 (by omega)
  have hYE : ∀ y : ℤ, 1 ≤ y → y < M * r + v → (y ∈ betaY E ↔ wordA E y = 1) := fun y h1 h2 =>
    mem_betaY_iff_wordA hEconn h1 (by omega)
  have hMr : ((M - 1) * r : ℕ) = ((M : ℤ) - 1) * r := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hMr' : ((M * r : ℕ) : ℤ) = (M : ℤ) * r := by push_cast; ring
  have hM1r : 0 ≤ ((M : ℤ) - 1) * r := by
    have : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    exact mul_nonneg (by omega) (by omega)
  have hrM : (r : ℤ) ≤ (M : ℤ) * r := by
    have : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    nlinarith
  have hlast : ∀ x : ℤ, (v : ℤ) < x → x < r + v →
      wordA E (((M : ℤ) - 1) * r + x) = wordA μ.E x ∧
        wordB E (((M : ℤ) - 1) * r + x) = wordB μ.E x := by
    intro x h1 h2
    have hk1 : ((span D : ℤ) - 1) * μ.period + μ.width + 1 ≤ ((M : ℤ) - 1) * r + x := by
      rw [← hrz]; change ((M : ℤ) - 1) * r + v + 1 ≤ ((M : ℤ) - 1) * r + x; omega
    have hk2 : ((M : ℤ) - 1) * r + x ≤ (span (μ.compose D) : ℤ) - 1 := by
      rw [← hEdef, hspanE]; linarith
    have := hμ.words_compose_last hD hk1 hk2
    rwa [show ((M : ℤ) - 1) * r + x - ((span D : ℤ) - 1) * μ.period = x by rw [← hrz]; ring]
      at this
  have hfirst : ∀ x : ℤ, 1 ≤ x → x < r →
      wordA E x = wordA μ.E x ∧ wordB E x = wordB μ.E x := fun x h1 h2 =>
    ⟨hμ.wordA_compose_first hD h1 (by omega), hμ.wordB_compose_first hD h1 (by omega)⟩
  -- the word facts at natural positions
  have wA : ∀ k : ℕ, wordA μ.E (k : ℤ) = (fun k : ℕ => wordA μ.E k) k := fun _ => rfl
  have hBs : wordB μ.E (s.toNat : ℤ) = 0 := OW.capB
  have hrows := ordinary_rows_shiftClosed_lt (XJ := betaX μ.E) (XE := betaX E) (M := M)
    (𝓑 := nativeRowSet μ.E r s.toNat) (w := w) (s := s.toNat) (δ := (v : ℤ) - w)
    hvr hv1 hwr hwv rfl hM
    (by
      intro x
      unfold nativeRowSet
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨hx, hx1, hb⟩)
        · exact ⟨by omega, by omega, Or.inr rfl⟩
        · exact ⟨by omega, hx, Or.inl ((hXJ x (by exact_mod_cast hx1) (by omega)).mpr hb)⟩
      · rintro ⟨hx0, hx, hb | hb⟩
        · exact Or.inr ⟨hx, hx0, (hXJ x (by exact_mod_cast hx0) (by omega)).mp hb⟩
        · exact Or.inl hb)
    (by
      rw [hXJ _ (by omega) (by omega)]
      have := OW.B_r; omega)
    (by have := span_mem_betaX hJ; rw [hspanJ] at this; exact_mod_cast this)
    (by
      intro x hx0 hxv
      rcases eq_or_lt_of_le hxv with rfl | hxv
      · refine ⟨fun _ => ?_, fun _ => by
          have := span_mem_betaX hJ; rwa [hspanJ] at this⟩
        have hBv := OW.B_v
        by_cases hsv' : s.toNat < v
        · rw [ite_eq_left hsv'] at hBv
          exact Or.inl ((hXJ _ (by omega) (by omega)).mpr hBv)
        · exact Or.inr (by omega)
      · obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le hx0.le
        have hcp := OW.copyB x' (by omega) (by omega)
        have hb := (OW.words.bits x' (by omega) (by omega)).2
        rw [hXJ _ (by omega) (by omega), hXJ _ (by omega) (by omega)]
        have e : ((r + x' : ℕ) : ℤ) = (r : ℤ) + x' := by push_cast; ring
        rw [e] at hcp
        rw [hcp]
        by_cases hxs : x' = s.toNat
        · subst hxs
          rw [ite_eq_left rfl]
          have := hBs
          constructor
          · intro _; exact Or.inr rfl
          · intro _; omega
        · rw [ite_eq_right hxs]
          constructor
          · intro h; exact Or.inl (by omega)
          · rintro (h | h)
            · omega
            · exact absurd (by exact_mod_cast h) hxs)
    (by
      intro x h1 h2
      rw [hMr, hXE _ (by linarith) (by push_cast at h2; linarith),
        hXJ _ (by omega) (by push_cast at h2; omega), (hlast x h1 (by push_cast at h2; omega)).2])
    (by
      intro x hx h0 hxw
      have := hmates.1 x hx h0 hxw
      rw [hspanE] at this
      rw [hMr']
      convert this using 1
      ring)
    (by
      intro x h1 h2
      rw [hXE _ (by omega) (by omega), hXJ _ (by omega) (by omega), (hfirst x h1 h2).2])
    (by
      rw [hXJ _ (by omega) (by omega), hBs]; omega)
    (by
      intro i h1 h2 h3 h4 hi
      exact hrowR i h1 (by rw [hspanJ]; push_cast at h2; exact h2) h3
        (by rw [← hrz]; exact h4) hi)
  have hcols := ordinary_cols_shiftClosed_lt (YJ := betaY μ.E) (YE := betaY E) (M := M)
    (𝓒 := nativeColSet μ.E r) (w := w) (t := t.toNat) (δ := (v : ℤ) - w)
    hvr hv1 hwr hwv rfl hM htv
    (by
      intro x
      unfold nativeColSet
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨hx, hx1, ha⟩)
        · exact ⟨by omega, zero_mem_betaY _⟩
        · exact ⟨hx, (hYJ x (by exact_mod_cast hx1) (by omega)).mpr ha⟩
      · rintro ⟨hx, hy⟩
        rcases Nat.eq_zero_or_pos x with rfl | hx0
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hx0, (hYJ x (by exact_mod_cast hx0) (by omega)).mp hy⟩)
    (zero_mem_betaY _)
    (by
      rcases Nat.eq_zero_or_pos t.toNat with ht0 | ht0
      · rw [ht0]; exact_mod_cast zero_mem_betaY _
      · rw [hYJ _ (by omega) (by omega)]; exact OW.capA ht0)
    (by rw [hYJ _ (by omega) (by omega)]; have := OW.A_v; omega)
    (by
      intro c hc0 hcv
      rcases eq_or_lt_of_le hc0 with rfl | hc0
      · rw [add_zero, hYJ _ (by omega) (by omega)]
        have hAr := OW.A_r
        rw [hAr]
        constructor
        · intro ht
          split_ifs at ht with h1
          · exact ⟨zero_mem_betaY _, by omega⟩
          · omega
        · rintro ⟨-, h0t⟩
          rw [ite_eq_left (by omega)]
      · obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le hc0.le
        have hcp := OW.copyA c' (by omega) (by omega)
        have hb := (OW.words.bits c' (by omega) (by omega)).1
        have e : ((r + c' : ℕ) : ℤ) = (r : ℤ) + c' := by push_cast; ring
        rw [e] at hcp
        rw [hYJ _ (by omega) (by omega), hYJ _ (by omega) (by omega), hcp]
        by_cases hct : c' = t.toNat
        · subst hct
          have hA := OW.capA (by omega)
          rw [ite_eq_left rfl, hA]
          constructor
          · intro h; omega
          · rintro ⟨-, h⟩; exact absurd rfl h
        · rw [ite_eq_right hct]
          constructor
          · intro h; exact ⟨by omega, by exact_mod_cast hct⟩
          · rintro ⟨h, -⟩; omega)
    (by
      intro y h1 h2
      rw [hYE _ (by omega) (by omega), hYJ _ (by omega) (by omega), (hfirst y h1 h2).1])
    (by
      intro y h1 h2
      rw [hMr, hYE _ (by linarith) (by push_cast at h2; linarith),
        hYJ _ (by omega) (by push_cast at h2; omega), (hlast y h1 (by push_cast at h2; omega)).1])
    (by
      intro y hy h1 h2
      have := hmates.2 y hy (by rw [hspanE]; rw [hMr'] at h1; linarith)
        (by rw [hspanE]; rw [hMr'] at h2; linarith)
      rw [hspanE] at this
      rw [hMr']
      convert this using 1
      ring)
    (by
      intro j hj h1 h2 h3 h4 h5
      exact hcolR j hj h1 (by rw [hspanJ]; push_cast at h2; exact h2) (fun h => h3 (by rw [h, hrz, Int.toNat_of_nonneg (by have := hph.2.2.1; omega)])) h4
        (by rw [← hrz]; exact h5))
  exact ⟨hrows, hcols⟩

end SkewRibbonRecognition
