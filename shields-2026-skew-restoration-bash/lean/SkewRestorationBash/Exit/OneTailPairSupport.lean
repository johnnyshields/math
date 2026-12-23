/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailReaderColumn
import SkewRestorationBash.Exit.OneTailPoleNonvanishing

/-!
# Pole entries of the last column are nonzero

At output \(a\) the entry of the normalized last column of a cap whose last block starts at \(a\)
is \(-(h_{w-a}-\alpha)^{-1}\) with \(\alpha\) in the field of the other letters.  A sum of one or two
such entries is nonzero, since the raw \(h_{w-a}\) is transcendental over that field.
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewGluing SkewAreaInduction

local notation "Kphys" => PhysicalCoframeField

namespace BlockCorner

variable {w : ℕ}

/-- The pole entry at output \(a\). -/
noncomputable def poleEntry (w : ℕ) (a : ℕ) (α : markedCapLowerField w) : Kphys :=
  -(algebraMap (markedCapLowerField w) Kphys (markedCapLowerRaw w ((w : ℤ) - a)) -
    algebraMap (markedCapLowerField w) Kphys α)⁻¹

theorem raw_eq_letter {a : ℕ} (ha0 : 0 < a) (haw : a < w) :
    algebraMap (markedCapLowerField w) Kphys (markedCapLowerRaw w ((w : ℤ) - a)) =
      physicalCoframeLetters (w - a) := by
  rw [lowerRaw_mid (by omega) (by omega)]
  have : (((w : ℤ) - a).toNat) = w - a := by omega
  simp only [this]
  rfl

theorem poleEntry_ne_zero {a : ℕ} (ha0 : 0 < a) (haw : a < w) {α : markedCapLowerField w}
    (hα : α ∈ othersSubfield w (((w : ℤ) - a).toNat)) : poleEntry w a α ≠ 0 := by
  have hv : (((w : ℤ) - a).toNat) = w - a := by omega
  rw [hv] at hα
  let F := lettersBelowExcept w (w - a)
  have hαF : algebraMap (markedCapLowerField w) Kphys α ∈ F := hα
  have ht := transcendental_letter_over_others (w := w) (v := w - a) (by omega)
  have key := LogDeriv.sum_neg_inv_ne_zero_of_transcendental (F := ↥F) (E := Kphys) ht
    ({⟨_, hαF⟩} : Multiset ↥F) (by simp)
  simpa [poleEntry, raw_eq_letter ha0 haw] using key

theorem poleEntry_add_ne_zero {a : ℕ} (ha0 : 0 < a) (haw : a < w) {α β : markedCapLowerField w}
    (hα : α ∈ othersSubfield w (((w : ℤ) - a).toNat))
    (hβ : β ∈ othersSubfield w (((w : ℤ) - a).toNat)) :
    poleEntry w a α + poleEntry w a β ≠ 0 := by
  have hv : (((w : ℤ) - a).toNat) = w - a := by omega
  rw [hv] at hα hβ
  let F := lettersBelowExcept w (w - a)
  have hαF : algebraMap (markedCapLowerField w) Kphys α ∈ F := hα
  have hβF : algebraMap (markedCapLowerField w) Kphys β ∈ F := hβ
  have ht := transcendental_letter_over_others (w := w) (v := w - a) (by omega)
  have key := LogDeriv.sum_neg_inv_ne_zero_of_transcendental (F := ↥F) (E := Kphys) ht
    ({⟨_, hαF⟩, ⟨_, hβF⟩} : Multiset ↥F) (by simp)
  simpa [poleEntry, raw_eq_letter ha0 haw, add_comm] using key

/-- The data of a last square component of a cap starting at \(c\). -/
structure ReaderStart {D : Diagram} (A : OneTailActualCap D w) (c : Fin (w + 1)) : Prop where
  pos : 0 < c.val
  lt : c.val < w
  col : c ∈ A.cols
  row : Fin.last w ∈ A.rows
  bal0 : LastComponent.bal (A.rows.map Fin.valEmbedding) (A.cols.map Fin.valEmbedding) c.val = 0
  balpos : ∀ k, c.val < k → k ≤ w →
    0 < LastComponent.bal (A.rows.map Fin.valEmbedding) (A.cols.map Fin.valEmbedding) k

theorem ReaderStart.column {D : Diagram} {A : OneTailActualCap D w} {c : Fin (w + 1)}
    (h : ReaderStart A c) (hw : 0 < w) :
    (∀ a : Fin (w + 1), a.val < c.val →
        liveCapNormalized A.physicalBoard.inverse A.no_zero a (Fin.last w) = 0) ∧
      ∃ α ∈ othersSubfield w (((w : ℤ) - c.val).toNat),
        liveCapNormalized A.physicalBoard.inverse A.no_zero c (Fin.last w) = poleEntry w c.val α :=
  reader_column A hw c h.pos h.lt h.col h.row h.bal0 h.balpos

/-- **The paired support.**  If the source forward cap has its last component at \(c\) and the
turned source cap has no row at \(w\), then no mate cap has its last component start below \(c\):
the last column of the normalized pair has no earlier output. -/
theorem pair_support (hw : 0 < w) {DF₁ DF₂ DH₁ DH₂ : Diagram}
    (F₁ : OneTailActualCap DF₁ w) (F₂ : OneTailActualCap DF₂ w)
    (H₁ : OneTailActualCap DH₁ w) (H₂ : OneTailActualCap DH₂ w)
    (hPair : liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero +
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero =
      liveCapNormalized F₁.physicalBoard.inverse F₁.no_zero +
        liveCapNormalized F₂.physicalBoard.inverse F₂.no_zero)
    {c c₁ c₂ : Fin (w + 1)} (hF₁ : ReaderStart F₁ c) (hF₂ : Fin.last w ∉ F₂.rows)
    (hH₁ : Fin.last w ∉ H₁.rows ∨ ReaderStart H₁ c₁)
    (hH₂ : Fin.last w ∉ H₂.rows ∨ ReaderStart H₂ c₂) :
    (Fin.last w ∈ H₁.rows → c.val ≤ c₁.val) ∧ (Fin.last w ∈ H₂.rows → c.val ≤ c₂.val) := by
  classical
  -- the pair identity at the last column
  have hid : ∀ a : Fin (w + 1), a.val < c.val →
      liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero a (Fin.last w) +
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero a (Fin.last w) = 0 := by
    intro a ha
    have := congrFun (congrFun hPair a) (Fin.last w)
    simp only [Matrix.add_apply] at this
    rw [this, (hF₁.column hw).1 a ha, normalized_last_column_of_no_row F₂ hF₂ a, add_zero]
  have zero₁ : Fin.last w ∉ H₁.rows → ∀ a, liveCapNormalized H₁.physicalBoard.inverse
      H₁.no_zero a (Fin.last w) = 0 := fun h a => normalized_last_column_of_no_row H₁ h a
  have zero₂ : Fin.last w ∉ H₂.rows → ∀ a, liveCapNormalized H₂.physicalBoard.inverse
      H₂.no_zero a (Fin.last w) = 0 := fun h a => normalized_last_column_of_no_row H₂ h a
  constructor
  · intro hr₁
    have hs₁ : ReaderStart H₁ c₁ := hH₁.resolve_left (not_not.mpr hr₁)
    by_contra hlt
    have hlt : c₁.val < c.val := by omega
    obtain ⟨hz₁, α₁, hα₁, he₁⟩ := hs₁.column hw
    have hi := hid c₁ hlt
    rcases hH₂ with hn₂ | hs₂
    · rw [zero₂ hn₂ c₁, add_zero, he₁] at hi
      exact poleEntry_ne_zero hs₁.pos hs₁.lt hα₁ hi
    · obtain ⟨hz₂, α₂, hα₂, he₂⟩ := hs₂.column hw
      rcases lt_trichotomy c₁.val c₂.val with h | h | h
      · rw [hz₂ c₁ h, add_zero, he₁] at hi
        exact poleEntry_ne_zero hs₁.pos hs₁.lt hα₁ hi
      · have hc : c₂ = c₁ := Fin.ext h.symm
        subst hc
        rw [he₁, he₂] at hi
        exact poleEntry_add_ne_zero hs₁.pos hs₁.lt hα₁ hα₂ hi
      · have hi2 := hid c₂ (by omega)
        rw [hz₁ c₂ h, zero_add, he₂] at hi2
        exact poleEntry_ne_zero hs₂.pos hs₂.lt hα₂ hi2
  · intro hr₂
    have hs₂ : ReaderStart H₂ c₂ := hH₂.resolve_left (not_not.mpr hr₂)
    by_contra hlt
    have hlt : c₂.val < c.val := by omega
    obtain ⟨hz₂, α₂, hα₂, he₂⟩ := hs₂.column hw
    have hi := hid c₂ hlt
    rcases hH₁ with hn₁ | hs₁
    · rw [zero₁ hn₁ c₂, zero_add, he₂] at hi
      exact poleEntry_ne_zero hs₂.pos hs₂.lt hα₂ hi
    · obtain ⟨hz₁, α₁, hα₁, he₁⟩ := hs₁.column hw
      rcases lt_trichotomy c₂.val c₁.val with h | h | h
      · rw [hz₁ c₂ h, zero_add, he₂] at hi
        exact poleEntry_ne_zero hs₂.pos hs₂.lt hα₂ hi
      · have hc : c₁ = c₂ := Fin.ext h.symm
        subst hc
        rw [he₁, he₂] at hi
        exact poleEntry_add_ne_zero hs₂.pos hs₂.lt hα₁ hα₂ hi
      · have hi2 := hid c₁ (by omega)
        rw [hz₂ c₁ h, add_zero, he₁] at hi2
        exact poleEntry_ne_zero hs₁.pos hs₁.lt hα₁ hi2

end BlockCorner

end SkewRestorationBash
