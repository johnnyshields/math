/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeActualNative

/-!
# The native band labels of the overlap pair

At the two ends of an overlap of width `w < p` with full lists `X`, `Y` (the grid flags `w ∈ X`,
`0 ∈ Y`), the reflected lists `X^* = w - Y`, `Y^* = w - X`, the prescribed contacts `σ ∈ X`, `τ ∈ Y`,
and the local baseline boards of `hi:local-lists`, the boards of the native labels are
the lists of `Φ` and of `M`: in the ordinary type (a)
`M_- = L_τ`, `Φ_- = H_σ`, `M_+ = L_{w-σ}`, `Φ_+ = H_{w-τ}`, and in the mixed type (d)
`M_- = L_τ`, `Φ_- = L_σ`, `M_+ = H_{w-σ}`, `Φ_+ = H_{w-τ}`.  Here `L_0` is absence and `H_0` the
genuine unit (`nativeL`, `Band.add`).

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

/-- The label `L_q`: absence for `q = 0`, the deleted column `q` otherwise. -/
def nativeL (q : ℕ) : Band := if q = 0 then Band.absent else Band.del q

/-- Reflection of a list of positions of width `w`. -/
def refl (w : ℕ) (S : Finset ℕ) : Finset ℕ := S.image fun y => w - y

theorem mem_refl {w : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range (w + 1)) {x : ℕ} :
    x ∈ refl w S ↔ x ≤ w ∧ w - x ∈ S := by
  unfold refl
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := Finset.mem_range.mp (hS hy)
    exact ⟨by omega, by rwa [show w - (w - y) = y by omega]⟩
  · rintro ⟨hx, hmem⟩
    exact ⟨w - x, hmem, by omega⟩

theorem refl_subset {w : ℕ} (S : Finset ℕ) : refl w S ⊆ Finset.range (w + 1) := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_range.mpr (by omega)

theorem refl_erase {w : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range (w + 1)) {t : ℕ} (ht : t ≤ w) :
    refl w (S.erase t) = (refl w S).erase (w - t) := by
  ext x
  have hS' : S.erase t ⊆ Finset.range (w + 1) := fun y hy => hS (Finset.mem_of_mem_erase hy)
  rw [mem_refl hS']
  simp only [Finset.mem_erase]
  rw [mem_refl hS]
  constructor
  · rintro ⟨hx, h1, h2⟩; exact ⟨by omega, hx, h2⟩
  · rintro ⟨h1, hx, h2⟩; exact ⟨hx, by omega, h2⟩

theorem refl_insert {w : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range (w + 1)) {t : ℕ} (ht : t ≤ w) :
    refl w (insert t S) = insert (w - t) (refl w S) := by
  unfold refl
  rw [Finset.image_insert]

theorem refl_refl {w : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range (w + 1)) :
    refl w (refl w S) = S := by
  ext x
  rw [mem_refl (refl_subset S), mem_refl hS]
  constructor
  · rintro ⟨hx, h1, h2⟩
    have := (Finset.mem_range.mp (hS h2)); rwa [show w - (w - x) = x by omega] at h2
  · intro hx
    have := Finset.mem_range.mp (hS hx)
    exact ⟨by omega, by omega, by rwa [show w - (w - x) = x by omega]⟩

theorem nativeL_rows (q : ℕ) (I : Finset ℕ) : (nativeL q).rows I = I := by
  unfold nativeL; split_ifs <;> simp [Band.rows]

/-- The columns of the label `L_q` over the baseline `S ∖ {0}`, `0 ∈ S`: `S ∖ {q}`. -/
theorem nativeL_cols (S : Finset ℕ) (h0 : 0 ∈ S) (q : ℕ) :
    (nativeL q).cols (S.erase 0) = S.erase q := by
  unfold nativeL
  split_ifs with h
  · subst h; simp [Band.cols]
  · simp only [Band.cols]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨fun e => h e.symm, h0⟩
      · exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨h1, hx0, h2⟩

variable {w σ τ : ℕ} {X Y : Finset ℕ}

/-- **The native labels of the ordinary type (a).** -/
theorem native_labels_a (hX : X ⊆ Finset.range (w + 1)) (hY : Y ⊆ Finset.range (w + 1))
    (hY0 : 0 ∈ Y) (hXw : w ∈ X) (hσ : σ ∈ X) (hτ : τ ∈ Y) :
    (nativeL τ).rows (X.erase σ) = X.erase σ ∧
    (nativeL τ).cols (Y.erase 0) = Y.erase τ ∧
    (Band.add σ).rows (X.erase σ) = X ∧ (Band.add σ).cols (Y.erase 0) = Y ∧
    (nativeL (w - σ)).rows ((refl w Y).erase (w - τ)) = refl w (Y.erase τ) ∧
    (nativeL (w - σ)).cols ((refl w X).erase 0) = refl w (X.erase σ) ∧
    (Band.add (w - τ)).rows ((refl w Y).erase (w - τ)) = refl w Y ∧
    (Band.add (w - τ)).cols ((refl w X).erase 0) = refl w X := by
  have hσw : σ ≤ w := by have := Finset.mem_range.mp (hX hσ); omega
  have hτw : τ ≤ w := by have := Finset.mem_range.mp (hY hτ); omega
  have h0X : 0 ∈ refl w X := (mem_refl hX).mpr ⟨Nat.zero_le _, by simpa using hXw⟩
  have hwτ : w - τ ∈ refl w Y := (mem_refl hY).mpr ⟨by omega, by rwa [show w - (w - τ) = τ by omega]⟩
  refine ⟨nativeL_rows _ _, nativeL_cols _ hY0 _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Band.rows]; exact Finset.insert_erase hσ
  · simp only [Band.cols]; exact Finset.insert_erase hY0
  · rw [nativeL_rows, refl_erase hY hτw]
  · rw [nativeL_cols _ h0X, refl_erase hX hσw]
  · simp only [Band.rows]; exact Finset.insert_erase hwτ
  · simp only [Band.cols]; exact Finset.insert_erase h0X

/-- **The native labels of the mixed type (d).** -/
theorem native_labels_d (hX : X ⊆ Finset.range (w + 1)) (hY : Y ⊆ Finset.range (w + 1))
    (hY0 : 0 ∈ Y) (hXw : w ∈ X) (hσw : σ ≤ w) (hσ1 : 1 ≤ σ) (hσY : σ ∉ Y) (hτ : τ ∈ Y) :
    (nativeL τ).rows X = X ∧
    (nativeL τ).cols (insert σ (Y.erase 0)) = insert σ (Y.erase τ) ∧
    (nativeL σ).rows X = X ∧ (nativeL σ).cols (insert σ (Y.erase 0)) = Y ∧
    (Band.add (w - σ)).rows ((refl w Y).erase (w - τ)) =
      refl w (insert σ (Y.erase τ)) ∧
    (Band.add (w - σ)).cols ((refl w X).erase 0) = refl w X ∧
    (Band.add (w - τ)).rows ((refl w Y).erase (w - τ)) = refl w Y ∧
    (Band.add (w - τ)).cols ((refl w X).erase 0) = refl w X := by
  have hτw : τ ≤ w := by have := Finset.mem_range.mp (hY hτ); omega
  have h0X : 0 ∈ refl w X := (mem_refl hX).mpr ⟨Nat.zero_le _, by simpa using hXw⟩
  have hwτ : w - τ ∈ refl w Y := (mem_refl hY).mpr ⟨by omega, by rwa [show w - (w - τ) = τ by omega]⟩
  have hστ : σ ≠ τ := fun e => hσY (e ▸ hτ)
  have hσ0 : σ ∉ Y.erase 0 := fun h => hσY (Finset.mem_of_mem_erase h)
  refine ⟨nativeL_rows _ _, ?_, nativeL_rows _ _, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nativeL
    split_ifs with h
    · subst h; simp [Band.cols]
    · simp only [Band.cols]
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (hx | ⟨hxτ, hxσ | ⟨hx0, hxY⟩⟩)
        · exact Or.inr ⟨fun e => h (hx ▸ e).symm, hx ▸ hY0⟩
        · exact Or.inl hxσ
        · exact Or.inr ⟨hxτ, hxY⟩
      · rintro (hx | ⟨hxτ, hxY⟩)
        · exact Or.inr ⟨fun e => hστ (hx ▸ e), Or.inl hx⟩
        · by_cases hx0 : x = 0
          · exact Or.inl hx0
          · exact Or.inr ⟨hxτ, Or.inr ⟨hx0, hxY⟩⟩
  · unfold nativeL
    rw [if_neg (by omega)]
    simp only [Band.cols]
    rw [Finset.erase_insert hσ0]
    exact Finset.insert_erase hY0
  · have : refl w (insert σ (Y.erase τ)) = insert (w - σ) ((refl w Y).erase (w - τ)) := by
      rw [refl_insert (fun y hy => hY (Finset.mem_of_mem_erase hy)) hσw,
        refl_erase hY hτw]
    rw [this]; simp only [Band.rows]
  · simp only [Band.cols]; exact Finset.insert_erase h0X
  · simp only [Band.rows]; exact Finset.insert_erase hwτ
  · simp only [Band.cols]; exact Finset.insert_erase h0X

theorem nativeL_valid {p : ℕ} {I C : Finset ℕ} {q : ℕ} (h : q = 0 ∨ q ∈ C) :
    (nativeL q).Valid p I C := by
  unfold nativeL
  split_ifs with h0
  · trivial
  · exact h.resolve_left h0

variable {p : ℕ}

/-- **The native labels of type (a) are valid over the local baselines.** -/
theorem native_labels_a_valid (hX : X ⊆ Finset.range (w + 1)) (hY : Y ⊆ Finset.range (w + 1))
    (hwp : w < p) (hσ : σ ∈ X) (hτ : τ ∈ Y) :
    (nativeL τ).Valid p (X.erase σ) (Y.erase 0) ∧ (Band.add σ).Valid p (X.erase σ) (Y.erase 0) ∧
    (nativeL (w - σ)).Valid p ((refl w Y).erase (w - τ)) ((refl w X).erase 0) ∧
    (Band.add (w - τ)).Valid p ((refl w Y).erase (w - τ)) ((refl w X).erase 0) := by
  have hσw : σ ≤ w := by have := Finset.mem_range.mp (hX hσ); omega
  have hτw : τ ≤ w := by have := Finset.mem_range.mp (hY hτ); omega
  refine ⟨nativeL_valid ?_, ⟨by omega, by simp⟩, nativeL_valid ?_, ⟨by omega, by simp⟩⟩
  · by_cases h0 : τ = 0
    · exact Or.inl h0
    · exact Or.inr (Finset.mem_erase.mpr ⟨h0, hτ⟩)
  · by_cases h0 : w - σ = 0
    · exact Or.inl h0
    · exact Or.inr (Finset.mem_erase.mpr ⟨h0, (mem_refl hX).mpr ⟨by omega,
        by rwa [show w - (w - σ) = σ by omega]⟩⟩)

/-- **The native labels of type (d) are valid over the local baselines.** -/
theorem native_labels_d_valid (hX : X ⊆ Finset.range (w + 1)) (hY : Y ⊆ Finset.range (w + 1))
    (hwp : w < p) (hσw : σ ≤ w) (hσ1 : 1 ≤ σ) (hσY : σ ∉ Y) (hτ : τ ∈ Y) :
    (nativeL τ).Valid p X (insert σ (Y.erase 0)) ∧ (nativeL σ).Valid p X (insert σ (Y.erase 0)) ∧
    (Band.add (w - σ)).Valid p ((refl w Y).erase (w - τ)) ((refl w X).erase 0) ∧
    (Band.add (w - τ)).Valid p ((refl w Y).erase (w - τ)) ((refl w X).erase 0) := by
  have hτw : τ ≤ w := by have := Finset.mem_range.mp (hY hτ); omega
  refine ⟨nativeL_valid ?_, nativeL_valid (Or.inr (Finset.mem_insert_self _ _)), ⟨by omega, ?_⟩,
    ⟨by omega, by simp⟩⟩
  · by_cases h0 : τ = 0
    · exact Or.inl h0
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h0, hτ⟩))
  · intro hmem
    have h2 := ((mem_refl hY).mp (Finset.mem_of_mem_erase hmem)).2
    rw [show w - (w - σ) = σ by omega] at h2
    exact hσY h2

end Recurrence

end SkewRestorationBash
