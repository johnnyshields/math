/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Schur

/-!
# The converse of the dictionary: every skew diagram is some `s_{X,Y}`

Formalizes `shields-2026-skew-parity-word.tex`, «Introduction» (`sec:intro`), the sentence
«Conversely, subtract row indices from partition parts, reverse both lists and translate them
together».  `FlagPair.ofFun` builds a weak flag pair from two strictly increasing functions.  For a
pair of Young diagrams `μ ≤ λ` with no row of `λ` beyond the `r`-th, `FlagPair.ofSkew` has row ends
`x_i = λ_{r-1-i} - s + i + p` and row starts `y_i = μ_{r-1-i} - s + i + p`, where `s` is at most
every `μ_u` with `u < r` and `p` is the left padding.  Its outer and inner partitions are `λ` and
`μ` with every row lengthened by one constant (`FlagPair.rowLen_outer_ofSkew`), and
`FlagPair.alphabetEval_s_of_rows` shows that two pairs of diagrams whose rows differ by constants
have the same skew Schur function, because the Jacobi–Trudi entries read only differences.  The
two combine to `exists_flagPair_of_skew` and `FlagPair.alphabetEval_s_ofSkew`.

Sorry-free.
-/

namespace SkewParityWord

open Finset Shields

variable {N r : ℕ}

/-! ## A flag pair from two increasing functions -/

/-- The `i`-th smallest element of the image of a strictly increasing function is its `i`-th
value. -/
theorem orderEmbOfFin_image_apply {f : Fin r → ℕ} (hf : StrictMono f)
    (h : (univ.image f).card = r) (i : Fin r) : (univ.image f).orderEmbOfFin h i = f i := by
  have := Finset.orderEmbOfFin_unique (s := univ.image f) h (f := f)
    (fun i ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) hf
  exact (congrFun this i).symm

/-- The weak flag pair with row ends `f` and row starts `g`, given as strictly increasing
functions. -/
noncomputable def FlagPair.ofFun (N : ℕ) {r : ℕ} (f g : Fin r → ℕ) (hf : StrictMono f)
    (hg : StrictMono g) (hfN : ∀ i, f i ≤ N) (hgN : ∀ i, g i ≤ N) (hgf : ∀ i, g i ≤ f i) :
    FlagPair N r where
  X := univ.image f
  Y := univ.image g
  hXI := fun a ha ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hfN i))
  hYI := fun a ha ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hgN i))
  hX := by rw [Finset.card_image_of_injective _ hf.injective]; simp
  hY := by rw [Finset.card_image_of_injective _ hg.injective]; simp
  weak := fun i ↦ by
    rw [orderEmbOfFin_image_apply hg, orderEmbOfFin_image_apply hf]
    exact hgf i

theorem FlagPair.ofFun_x (N : ℕ) {r : ℕ} (f g : Fin r → ℕ) (hf : StrictMono f)
    (hg : StrictMono g) (hfN : ∀ i, f i ≤ N) (hgN : ∀ i, g i ≤ N) (hgf : ∀ i, g i ≤ f i)
    (i : Fin r) : (FlagPair.ofFun N f g hf hg hfN hgN hgf).x i = f i :=
  orderEmbOfFin_image_apply hf _ i

theorem FlagPair.ofFun_y (N : ℕ) {r : ℕ} (f g : Fin r → ℕ) (hf : StrictMono f)
    (hg : StrictMono g) (hfN : ∀ i, f i ≤ N) (hgN : ∀ i, g i ≤ N) (hgf : ∀ i, g i ≤ f i)
    (i : Fin r) : (FlagPair.ofFun N f g hf hg hfN hgN hgf).y i = g i :=
  orderEmbOfFin_image_apply hg _ i

/-! ## The flag pair of a skew diagram -/

section OfSkew

variable {lam mu : YoungDiagram}

/-- The flag coordinate of a diagram: `i ↦ λ_{r-1-i} - s + i + p`. -/
def skewFlag (lam : YoungDiagram) (r s p : ℕ) (i : Fin r) : ℕ :=
  lam.rowLen i.rev - s + i + p

theorem strictMono_skewFlag (lam : YoungDiagram) (r s p : ℕ) :
    StrictMono (skewFlag lam r s p) := by
  intro i j hij
  have h1 : lam.rowLen i.rev ≤ lam.rowLen j.rev :=
    lam.rowLen_anti _ _ (by simp only [Fin.val_rev]; have := Fin.lt_def.mp hij; omega)
  unfold skewFlag
  have := Fin.lt_def.mp hij
  omega

/-- Containment of Young diagrams gives the inequality of row lengths. -/
theorem rowLen_le_of_le (h : mu ≤ lam) (u : ℕ) : mu.rowLen u ≤ lam.rowLen u := by
  by_contra hc
  have hmem : (u, lam.rowLen u) ∈ mu := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have := YoungDiagram.mem_iff_lt_rowLen.mp (h hmem)
  omega

/-- The weak flag pair of `λ / μ`: row ends `λ_{r-1-i} - s + i + p` and row starts
`μ_{r-1-i} - s + i + p`, in the frame `[0, λ_0 - s + r - 1 + p]`.  Here `s` is at most every
`μ_u` with `u < r` (needed only for the row-length identities below, so that no subtraction is
truncated) and `p` is the padding to the left. -/
noncomputable def FlagPair.ofSkew (lam mu : YoungDiagram) (hmu : mu ≤ lam) (r s p : ℕ) :
    FlagPair (lam.rowLen 0 - s + (r - 1) + p) r :=
  FlagPair.ofFun _ (skewFlag lam r s p) (skewFlag mu r s p) (strictMono_skewFlag lam r s p)
    (strictMono_skewFlag mu r s p)
    (fun i ↦ by
      have h1 := lam.rowLen_anti 0 i.rev (Nat.zero_le _)
      have := i.2
      unfold skewFlag
      omega)
    (fun i ↦ by
      have h1 := lam.rowLen_anti 0 i.rev (Nat.zero_le _)
      have h2 := rowLen_le_of_le hmu i.rev
      have := i.2
      unfold skewFlag
      omega)
    (fun i ↦ by
      have h2 := rowLen_le_of_le hmu i.rev
      unfold skewFlag
      omega)

theorem FlagPair.x_ofSkew (hmu : mu ≤ lam) (r s p : ℕ) (i : Fin r) :
    (FlagPair.ofSkew lam mu hmu r s p).x i = lam.rowLen i.rev - s + i + p :=
  FlagPair.ofFun_x _ _ _ _ _ _ _ _ i

theorem FlagPair.y_ofSkew (hmu : mu ≤ lam) (r s p : ℕ) (i : Fin r) :
    (FlagPair.ofSkew lam mu hmu r s p).y i = mu.rowLen i.rev - s + i + p :=
  FlagPair.ofFun_y _ _ _ _ _ _ _ _ i

/-- The outer partition of `ofSkew` is `λ` with every row of the first `r` lengthened by the
constant `r - 1 + p`, after removing `s` from each. -/
theorem FlagPair.rowLen_outer_ofSkew (hmu : mu ≤ lam) (r s p : ℕ)
    (hs : ∀ u, u < r → s ≤ mu.rowLen u) (u : Fin r) :
    (FlagPair.ofSkew lam mu hmu r s p).outer.rowLen u + s = lam.rowLen u + (r - 1) + p := by
  rw [FlagPair.rowLen_outer, FlagPair.x_ofSkew, Fin.rev_rev]
  have := hs u u.2
  have := rowLen_le_of_le hmu u
  have := u.2
  simp only [Fin.val_rev]
  omega

theorem FlagPair.rowLen_inner_ofSkew (hmu : mu ≤ lam) (r s p : ℕ)
    (hs : ∀ u, u < r → s ≤ mu.rowLen u) (u : Fin r) :
    (FlagPair.ofSkew lam mu hmu r s p).inner.rowLen u + s = mu.rowLen u + (r - 1) + p := by
  rw [FlagPair.rowLen_inner, FlagPair.y_ofSkew, Fin.rev_rev]
  have := hs u u.2
  have := u.2
  simp only [Fin.val_rev]
  omega

end OfSkew

/-! ## Skew Schur functions are unchanged by a constant shift of the rows -/

section Shift

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- If the rows of `F.outer` and `F.inner` differ from those of `λ` and `μ` by the same constant
(after adding `k` and `l` respectively), then `s_{X,Y}` is the skew Schur function of `λ / μ`: the
Jacobi–Trudi entries read only the differences of the row indices. -/
theorem FlagPair.alphabetEval_s_of_rows (F : FlagPair N r) (lam mu : YoungDiagram) (hmu : mu ≤ lam)
    (hrow : ∀ i, r ≤ i → lam.rowLen i = 0) (k l : ℕ)
    (hout : ∀ u : Fin r, F.outer.rowLen u + k = lam.rowLen u + l)
    (hin : ∀ u : Fin r, F.inner.rowLen u + k = mu.rowLen u + l) (n : ℕ) (β : ℕ → R) :
    alphabetEval n β F.s = skewSchur lam mu n β := by
  rw [F.alphabetEval_s, ← jacobiTrudiDet_eq_skewSchur β lam mu hmu hrow]
  unfold jacobiTrudiDet
  congr 1
  ext u v
  simp only [Matrix.of_apply]
  have h1 := hout u
  have h2 := hin v
  rw [← jtCoeff_add_right _ _ _ k, ← jtCoeff_add_right (fun m ↦ completeHom n m β)
    (lam.rowLen u + v) (mu.rowLen v + u) l]
  congr 1 <;> omega

end Shift

/-! ## The converse of the dictionary -/

section Converse

variable {R : Type*} [CommRing R] [Algebra ℚ R] {lam mu : YoungDiagram}

/-- **The converse of the dictionary.**  The skew Schur function of `λ / μ`, a diagram with no row
beyond the `r`-th, is `s_{X,Y}` for the weak flag pair `ofSkew` of `r` rows in a finite frame.  Its
outer and inner partitions are `λ` and `μ` with every row lengthened by `r - 1 + p` and shortened
by `s`, where `s` is at most every `μ_u` with `u < r`. -/
theorem FlagPair.alphabetEval_s_ofSkew (hmu : mu ≤ lam) {r : ℕ}
    (hrow : ∀ i, r ≤ i → lam.rowLen i = 0) (s p : ℕ) (hs : ∀ u, u < r → s ≤ mu.rowLen u)
    (n : ℕ) (β : ℕ → R) :
    alphabetEval n β (FlagPair.ofSkew lam mu hmu r s p).s = skewSchur lam mu n β :=
  (FlagPair.ofSkew lam mu hmu r s p).alphabetEval_s_of_rows lam mu hmu hrow s ((r - 1) + p)
    (fun u ↦ by have := FlagPair.rowLen_outer_ofSkew hmu r s p hs u; omega)
    (fun u ↦ by have := FlagPair.rowLen_inner_ofSkew hmu r s p hs u; omega) n β

/-- **Existence form of the converse.**  For every pair of Young diagrams `μ ≤ λ` with no row of
`λ` beyond the `r`-th, and every column shift `c` with `r ≤ c + 1`, there are a frame `[0, N]` and a
weak flag pair `F` of `r` rows whose outer and inner partitions have rows `λ_u + c` and `μ_u + c`
for `u < r`, and whose `s_{X,Y}` specializes to the skew Schur function of `λ / μ` at every
alphabet. -/
theorem exists_flagPair_of_skew (hmu : mu ≤ lam) {r : ℕ} (hrow : ∀ i, r ≤ i → lam.rowLen i = 0)
    (c : ℕ) (hc : r ≤ c + 1) :
    ∃ (N : ℕ) (F : FlagPair N r),
      (∀ u : Fin r, F.outer.rowLen u = lam.rowLen u + c ∧ F.inner.rowLen u = mu.rowLen u + c) ∧
        ∀ (n : ℕ) (β : ℕ → R), alphabetEval n β F.s = skewSchur lam mu n β := by
  refine ⟨_, FlagPair.ofSkew lam mu hmu r 0 (c + 1 - r), ?_, fun n β ↦ ?_⟩
  · intro u
    have h1 := FlagPair.rowLen_outer_ofSkew hmu r 0 (c + 1 - r) (fun _ _ ↦ Nat.zero_le _) u
    have h2 := FlagPair.rowLen_inner_ofSkew hmu r 0 (c + 1 - r) (fun _ _ ↦ Nat.zero_le _) u
    have := u.2
    exact ⟨by omega, by omega⟩
  · exact FlagPair.alphabetEval_s_ofSkew hmu hrow 0 _ (fun _ _ ↦ Nat.zero_le _) n β

end Converse

/-! ## Non-vacuity -/

/-- Smallest instance of the converse: the one-cell diagram `(1) / ∅` is `s_{X,Y}` for a flag
pair of one row whose outer partition is `(1)` and whose inner partition is empty. -/
example :
    let lam := rowsDiagram (fun _ : Fin 1 ↦ 1) (fun _ _ _ ↦ le_rfl)
    ∃ (N : ℕ) (F : FlagPair N 1), F.outer.rowLen 0 = 1 ∧ F.inner.rowLen 0 = 0 ∧
      ∀ (n : ℕ) (β : ℕ → ℚ), alphabetEval n β F.s = skewSchur lam ⊥ n β := by
  intro lam
  obtain ⟨N, F, h1, h2⟩ := exists_flagPair_of_skew (R := ℚ) (lam := lam) (mu := ⊥) (r := 1) bot_le
    (fun i hi ↦ rowLen_rowsDiagram_of_le hi) 0 le_rfl
  have hl : lam.rowLen 0 = 1 := rowLen_rowsDiagram (0 : Fin 1)
  refine ⟨N, F, ?_, ?_, h2⟩
  · simpa [hl] using (h1 0).1
  · have h3 : (⊥ : YoungDiagram).rowLen 0 = 0 := by
      simp [YoungDiagram.rowLen]
    simpa [h3] using (h1 0).2

end SkewParityWord
