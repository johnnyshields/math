/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPhaseTransfer
import SkewRibbonRecognition.Comparison.ActualSupport

/-!
# The end windows fix the head words

Two southwest-normalized diagrams with the same cells on the contents `[0, w]` have the same closed
row and column words `Xw`, `Yw` on `[0, w]`, the endpoint caps included.  Hence the original cells
and the carried child have the same initial head flags, including the port position.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

private theorem diag_eq_of_cells {E Y : Diagram} {k : ℤ}
    (h : ∀ x : ℤ × ℤ, content x = k → (x ∈ E ↔ x ∈ Y)) :
    diagLo E k = diagLo Y k ∧ diagHi E k = diagHi Y k := by
  have he : diagRows E k = diagRows Y k := by
    ext i
    simp only [diagRows, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hk⟩, hi⟩
      exact ⟨x, ⟨(h x hk).mp hx, hk⟩, hi⟩
    · rintro ⟨x, ⟨hx, hk⟩, hi⟩
      exact ⟨x, ⟨(h x hk).mpr hx, hk⟩, hi⟩
  exact ⟨congrArg (fun S : Finset ℤ => if hn : S.Nonempty then S.min' hn else 0) he,
    congrArg (fun S : Finset ℤ => if hn : S.Nonempty then S.max' hn else 0) he⟩

/-- Equal initial windows give equal closed words on `[0, w]`. -/
theorem words_eq_of_windows {E E' : Diagram} {τ : ℤ × ℤ} {N w : ℕ}
    (M : MarkWindows E E' τ N w) {k : ℤ} (h0 : 0 ≤ k) (hk : k ≤ w) :
    Xw E k = Xw E' k ∧ Yw E k = Yw E' k := by
  have hm := minContent_of_sw M.conn M.sw_eq
  have hm' := minContent_of_sw M.conn' M.sw_eq'
  have hl := M.two_mul_lt
  by_cases hk0 : k = 0
  · subst hk0
    simp [Xw_zero, Yw_zero]
  have hs : (k : ℤ) < span E := by rw [M.span_eq]; omega
  have hs' : (k : ℤ) < span E' := by rw [M.span_eq']; omega
  rw [Xw_of_mem (by omega) hs, Xw_of_mem (by omega) hs', Yw_of_mem (by omega) hs,
    Yw_of_mem (by omega) hs']
  unfold wordA wordB bitA bitB
  rw [hm, hm']
  have a := diag_eq_of_cells (E := E) (Y := E') (k := 0 + k)
    (fun x hx => M.lower x (by omega) (by omega))
  have b := diag_eq_of_cells (E := E) (Y := E') (k := 0 + k - 1)
    (fun x hx => M.lower x (by omega) (by omega))
  rw [a.1, a.2, b.1, b.2]
  exact ⟨rfl, rfl⟩

/-- The closed words of a southwest normalization agree with those of the diagram on `[0, span]`. -/
theorem words_normalize {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (h0 : 0 ≤ k)
    (hk : k ≤ span D) :
    Xw (SkewGluing.normalize D) k = Xw D k ∧ Yw (SkewGluing.normalize D) k = Yw D k := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [Xw_zero, Yw_zero]
  exact ⟨SkewRibbonRecognition.Comparison.Xw_translate hD _ (by omega) hk, SkewRibbonRecognition.Comparison.Yw_translate hD _
    (by omega) hk⟩

/-- Equal terminal windows give equal closed words on `[N - w, N]`. -/
theorem terminal_words_eq_of_windows {E E' : Diagram} {N w : ℕ}
    (M : MarkWindows E E' 0 N w) {j : ℤ} (h0 : 0 ≤ j) (hj : j ≤ w) :
    Xw E ((N : ℤ) - j) = Xw E' ((N : ℤ) - j) ∧ Yw E ((N : ℤ) - j) = Yw E' ((N : ℤ) - j) := by
  have hm := minContent_of_sw M.conn M.sw_eq
  have hm' := minContent_of_sw M.conn' M.sw_eq'
  have hl := M.two_mul_lt
  have e1 : (span E : ℤ) = N := by rw [M.span_eq]
  have e2 : (span E' : ℤ) = N := by rw [M.span_eq']
  by_cases hj0 : j = 0
  · subst hj0
    have h1 : (1 : ℤ) ≤ span E := span_pos M.conn
    have h2 : (1 : ℤ) ≤ span E' := span_pos M.conn'
    rw [sub_zero, ← e1, Xw_span h1, Yw_span h1, e1, ← e2, Xw_span h2, Yw_span h2]
    exact ⟨rfl, rfl⟩
  rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega),
    Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega)]
  unfold wordA wordB bitA bitB
  rw [hm, hm']
  have a := diag_eq_of_cells (E := E) (Y := E') (k := 0 + ((N : ℤ) - j))
    (fun x hx => by
      have := M.upper x (by omega) (by omega)
      rw [SkewGluing.translate_zero] at this
      exact this.symm)
  have b := diag_eq_of_cells (E := E) (Y := E') (k := 0 + ((N : ℤ) - j) - 1)
    (fun x hx => by
      have := M.upper x (by omega) (by omega)
      rw [SkewGluing.translate_zero] at this
      exact this.symm)
  rw [a.1, a.2, b.1, b.2]
  exact ⟨rfl, rfl⟩

/-- The carried child has the same initial and terminal head words as the original cells, as
closed words of the diagrams themselves. -/
theorem carried_head_words {E Z : Diagram} {N w : ℕ} (hE : IsConnectedSkew E)
    (hZ : IsConnectedSkew Z) (M : MarkWindows (SkewGluing.normalize E) (SkewGluing.normalize Z) 0
      N w) {k : ℤ} (h0 : 0 ≤ k) (hk : k ≤ w) :
    (Xw Z k = Xw E k ∧ Yw Z k = Yw E k) ∧
      (Xw Z ((N : ℤ) - k) = Xw E ((N : ℤ) - k) ∧ Yw Z ((N : ℤ) - k) = Yw E ((N : ℤ) - k)) := by
  have hl := M.two_mul_lt
  have sE : span (SkewGluing.normalize E) = span E := span_normalize _
  have sZ : span (SkewGluing.normalize Z) = span Z := span_normalize _
  have hNE : (N : ℤ) = span E := by rw [← M.span_eq, sE]
  have hNZ : (N : ℤ) = span Z := by rw [← M.span_eq', sZ]
  have a := words_eq_of_windows M h0 hk
  have b := terminal_words_eq_of_windows M h0 hk
  have a1 := words_normalize hE h0 (by omega)
  have a2 := words_normalize hZ h0 (by omega)
  have b1 := words_normalize hE (k := (N : ℤ) - k) (by omega) (by omega)
  have b2 := words_normalize hZ (k := (N : ℤ) - k) (by omega) (by omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← a2.1, ← a1.1]; exact a.1.symm
  · rw [← a2.2, ← a1.2]; exact a.2.symm
  · rw [← b2.1, ← b1.1]; exact b.1.symm
  · rw [← b2.2, ← b1.2]; exact b.2.symm

/-- `a27geometry:shared-heads`: in the carried orientation the child has the same initial and
terminal head flags as the original cells, port positions included. -/
theorem shared_head_words {n : ℕ}
    (hJ : SkewAreaInduction.JointPackage n) {F Y : Diagram}
    {χ : Chart} (hχ : χ.IsSourceMinimal F) (hF : F.card = n + 1)
    (hY : IsConnectedSkew Y) (hSchur : cellSchur χ.ω.E = cellSchur Y) :
    ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧ IsConnectedSkew Z ∧
      (1 ≤ χ.ω.width → ∀ k : ℤ, 0 ≤ k → k ≤ χ.ω.width →
        (Xw Z k = Xw χ.ω.E k ∧ Yw Z k = Yw χ.ω.E k) ∧
        (Xw Z ((span χ.ω.E : ℤ) - k) = Xw χ.ω.E ((span χ.ω.E : ℤ) - k) ∧
          Yw Z ((span χ.ω.E : ℤ) - k) = Yw χ.ω.E ((span χ.ω.E : ℤ) - k))) := by
  obtain ⟨Z, hr, hM, -⟩ := uniform_original_mark_admission_windows hJ hχ hF hY hSchur
  have hZ : IsConnectedSkew Z := by
    rcases hr with rfl | rfl
    · exact hY
    · exact isConnectedSkew_rotate hY
  exact ⟨Z, hr, hZ, fun hw k h0 hk =>
    carried_head_words hχ.1.2.2.2.1.1 hZ (hM hw) h0 hk⟩

end SkewRestorationBash
