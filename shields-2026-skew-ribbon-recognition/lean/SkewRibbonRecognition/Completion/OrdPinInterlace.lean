/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.OrdPinBlockCount
import SkewRibbonRecognition.Cofaces.TwoCopyMatrix

/-!
# Interlacing of the neutral fixed systems

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: for a connected ribbon with
height `hwd ≥ 1` on `[0, N)`, the rows `X ∖ {N}` and the columns `Y ∖ {d}` (`d ∈ Y`) satisfy the
threshold count `#{y ≥ θ} ≤ #{x ≥ θ}` for every `θ`, hence interlace.

* `neutral_threshold_count`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem neutral_threshold_count {E : Diagram} (hE : IsConnectedSkew E)
    (hh : ∀ z : ℤ, 0 ≤ z → z < (span E : ℤ) → 1 ≤ hwd E z) {d : ℤ} (hd : d ∈ betaY E) (θ : ℤ) :
    (((betaY E).erase d).filter (θ ≤ ·)).card ≤
      (((betaX E).erase (span E : ℤ)).filter (θ ≤ ·)).card := by
  classical
  have hcard : (betaX E).card = (betaY E).card := by rw [card_betaX_succ, card_betaY_succ]
  have hN : (span E : ℤ) ∈ betaX E := by
    rw [mem_betaX_iff_Xw hE]
    exact ⟨span_pos hE, le_rfl, Xw_span (span_pos hE)⟩
  have hYb : ∀ y ∈ betaY E, 0 ≤ y ∧ y < (span E : ℤ) := fun y hy =>
    ⟨((mem_betaY_iff_Yw hE y).1 hy).1, ((mem_betaY_iff_Yw hE y).1 hy).2.1⟩
  have hXb : ∀ x ∈ betaX E, 1 ≤ x ∧ x ≤ (span E : ℤ) := fun x hx =>
    ⟨((mem_betaX_iff_Xw hE x).1 hx).1, ((mem_betaX_iff_Xw hE x).1 hx).2.1⟩
  by_cases h1 : θ ≤ 0
  · rw [Finset.filter_true_of_mem (fun y hy => by have := hYb y (Finset.mem_of_mem_erase hy); omega),
      Finset.filter_true_of_mem (fun x hx => by have := hXb x (Finset.mem_of_mem_erase hx); omega),
      Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hN, hcard]
  by_cases h2 : (span E : ℤ) < θ
  · rw [Finset.filter_false_of_mem (fun y hy => by have := hYb y (Finset.mem_of_mem_erase hy); omega)]
    simp
  push_neg at h1 h2
  have e := hwd_eq_card hE (k := θ - 1) (by omega) (by omega)
  have hk := hh (θ - 1) (by omega) (by omega)
  have hY := Finset.card_filter_add_card_filter_not (s := betaY E) (fun y => y ≤ θ - 1)
  have hX := Finset.card_filter_add_card_filter_not (s := betaX E) (fun y => y ≤ θ - 1)
  have hnot : ∀ S : Finset ℤ, (S.filter (fun y => ¬ y ≤ θ - 1)) = S.filter (θ ≤ ·) := fun S => by
    ext y; simp only [Finset.mem_filter]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
  rw [hnot] at hY hX
  have hC : (((betaY E).erase d).filter (θ ≤ ·)).card ≤ ((betaY E).filter (θ ≤ ·)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
  have hR : (((betaX E).erase (span E : ℤ)).filter (θ ≤ ·)).card + 1 =
      ((betaX E).filter (θ ≤ ·)).card := by
    have : (betaX E).filter (θ ≤ ·) =
        insert (span E : ℤ) (((betaX E).erase (span E : ℤ)).filter (θ ≤ ·)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hx2⟩
        by_cases hxN : x = (span E : ℤ)
        · exact Or.inl hxN
        · exact Or.inr ⟨⟨hxN, hx⟩, hx2⟩
      · rintro (rfl | ⟨⟨_, hx⟩, hx2⟩)
        · exact ⟨hN, h2⟩
        · exact ⟨hx, hx2⟩
    rw [this, Finset.card_insert_of_notMem]
    simp
  omega

theorem neutral_card_eq {E : Diagram} (hE : IsConnectedSkew E) {d : ℤ} (hd : d ∈ betaY E) :
    ((betaY E).erase d).card = ((betaX E).erase (span E : ℤ)).card := by
  have hN : (span E : ℤ) ∈ betaX E := by
    rw [mem_betaX_iff_Xw hE]
    exact ⟨span_pos hE, le_rfl, Xw_span (span_pos hE)⟩
  rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hN, card_betaX_succ, card_betaY_succ]

/-- **The neutral fixed system interlaces**: in decreasing order, the columns `Y ∖ {d}` lie below
the rows `X ∖ {N}`. -/
theorem neutral_interlace {E : Diagram} (hE : IsConnectedSkew E)
    (hh : ∀ z : ℤ, 0 ≤ z → z < (span E : ℤ) → 1 ≤ hwd E z) {d : ℤ} (hd : d ∈ betaY E) {m : ℕ}
    (hR : ((betaX E).erase (span E : ℤ)).card = m) (hC : ((betaY E).erase d).card = m)
    (i : Fin m) :
    decEnum ((betaY E).erase d) hC i ≤ decEnum ((betaX E).erase (span E : ℤ)) hR i :=
  decEnum_le_of_count hR hC (fun θ => neutral_threshold_count hE hh hd θ) i

end SkewRibbonRecognition
