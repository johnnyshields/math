/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionStripMinor.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.CoarseDet
import SkewRestorationClock.Domino.WordCut
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Strip.Band
import SkewRestorationClock.Compensation.Comp2NormalLift
import SkewRestorationClock.Domino.HHStrip
import SkewRestorationClock.Strip.Bounds

/-!
# A Jacobi--Trudi determinant with balanced grid cuts involves only the letters below `p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "the
row strip has only low proper blocks".

`det_jtMatrix_mem_range_of_cuts`: let `ξ`, `ζ` be the rows and columns of a square Jacobi--Trudi
matrix `(h_{ξ_i - ζ_j})`, all in `[0, N p + w]`, with `w < p`, such that for every `k < N` the
position `k p + w` splits them in the same way (`ξ_i ≤ k p + w ↔ ζ_i ≤ k p + w`).  Then the matrix
is block triangular for the block of `ζ_i` between consecutive cuts, and each diagonal block has
indices below `p`: the determinant is a polynomial in `h_1, …, h_{p-1}`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words MvPolynomial

/-- The block of a position: the number of cuts `k p + w` strictly below it. -/
def blockOf (p w : ℕ) (x : ℤ) : ℤ := (x + ((p : ℤ) - 1 - w)) / p

theorem blockOf_bounds {p w : ℕ} (hp : 0 < p) (x : ℤ) :
    (p : ℤ) * blockOf p w x ≤ x + ((p : ℤ) - 1 - w) ∧
      x + ((p : ℤ) - 1 - w) < (p : ℤ) * blockOf p w x + p :=
  ⟨Int.mul_ediv_self_le (by exact_mod_cast hp.ne'), Int.lt_mul_ediv_self_add (by exact_mod_cast hp)⟩

theorem det_jtMatrix_mem_range_of_cuts {n p w N : ℕ} (hw : w < p) (ξ ζ : Fin n → ℤ)
    (hξ : ∀ i, 0 ≤ ξ i ∧ ξ i ≤ ((N * p + w : ℕ) : ℤ))
    (hζ : ∀ i, 0 ≤ ζ i ∧ ζ i ≤ ((N * p + w : ℕ) : ℤ))
    (hbal : ∀ k < N, ∀ i, ξ i ≤ ((k * p + w : ℕ) : ℤ) ↔ ζ i ≤ ((k * p + w : ℕ) : ℤ)) :
    (jtMatrix ξ ζ).det ∈ (lowLetters (p - 1)).range := by
  classical
  have hp : 0 < p := by omega
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  -- a cut between two positions in different blocks
  have hcut : ∀ x y : ℤ, 0 ≤ x → x ≤ ((N * p + w : ℕ) : ℤ) → 0 ≤ y → y ≤ ((N * p + w : ℕ) : ℤ) →
      blockOf p w x < blockOf p w y → ∃ k < N, x ≤ ((k * p + w : ℕ) : ℤ) ∧
        ((k * p + w : ℕ) : ℤ) < y := by
    intro x y hx0 hx1 hy0 hy1 hlt
    obtain ⟨bx1, bx2⟩ := blockOf_bounds (w := w) hp x
    obtain ⟨by1, by2⟩ := blockOf_bounds (w := w) hp y
    have hbx0 : 0 ≤ blockOf p w x := Int.ediv_nonneg (by omega) hpZ.le
    have hbyN : blockOf p w y ≤ N := by
      by_contra h
      have h' : (N : ℤ) + 1 ≤ blockOf p w y := by omega
      have := mul_le_mul_of_nonneg_left h' hpZ.le
      push_cast at hy1
      nlinarith
    refine ⟨(blockOf p w x).toNat, ?_, ?_, ?_⟩
    · omega
    · rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hbx0]; push_cast; nlinarith
    · have h' : blockOf p w x + 1 ≤ blockOf p w y := by omega
      have := mul_le_mul_of_nonneg_left h' hpZ.le
      rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hbx0]; push_cast; nlinarith
  have hsame : ∀ i, blockOf p w (ξ i) = blockOf p w (ζ i) := by
    intro i
    obtain ⟨hx0, hx1⟩ := hξ i
    obtain ⟨hz0, hz1⟩ := hζ i
    rcases lt_trichotomy (blockOf p w (ξ i)) (blockOf p w (ζ i)) with h | h | h
    · obtain ⟨k, hk, h1, h2⟩ := hcut _ _ hx0 hx1 hz0 hz1 h
      have := (hbal k hk i).1 h1
      omega
    · exact h
    · obtain ⟨k, hk, h1, h2⟩ := hcut _ _ hz0 hz1 hx0 hx1 h
      have := (hbal k hk i).2 h1
      omega
  set M := jtMatrix ξ ζ with hM
  set b : Fin n → ℤ := fun i => -blockOf p w (ζ i) with hb
  have hMentry : ∀ i j, M i j = hh (ξ i - ζ j) := fun i j => rfl
  have htri : M.BlockTriangular b := by
    intro i j hij
    rw [hMentry]
    apply hh_of_neg
    by_contra hge
    have hle : ζ j ≤ ξ i := by omega
    have h1 : blockOf p w (ζ j) ≤ blockOf p w (ξ i) := Int.ediv_le_ediv hpZ (by omega)
    rw [hsame i] at h1
    simp only [hb] at hij
    omega
  rw [htri.det]
  refine Subalgebra.prod_mem _ fun a _ => ?_
  let Mr : Matrix {i // b i = a} {i // b i = a} (lowLetters (p - 1)).range :=
    Matrix.of fun i j => ⟨hh (ξ i.1 - ζ j.1), hh_mem_range (p - 1) (by
      obtain ⟨h1, h2⟩ := blockOf_bounds (w := w) hp (ξ i.1)
      obtain ⟨h3, h4⟩ := blockOf_bounds (w := w) hp (ζ j.1)
      have hi : b i.1 = a := i.2
      have hj : b j.1 = a := j.2
      simp only [hb] at hi hj
      have e1 := hsame i.1
      have e2 : blockOf p w (ζ i.1) = blockOf p w (ζ j.1) := by omega
      rw [e1, e2] at h2
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      nlinarith)⟩
  have e : M.toSquareBlock b a = ((lowLetters (p - 1)).range.val.toRingHom).mapMatrix Mr := by
    ext i j; rfl
  rw [e, ← RingHom.map_det]
  exact (Mr.det).2

/-- Two strictly decreasing sequences with equally many terms `≤ q` have the same terms `≤ q`. -/
theorem le_iff_of_card_eq {n : ℕ} {f g : Fin n → ℤ} (hf : StrictAnti f) (hg : StrictAnti g) {q : ℤ}
    (h : (Finset.univ.filter fun i => f i ≤ q).card = (Finset.univ.filter fun i => g i ≤ q).card) :
    ∀ i, f i ≤ q ↔ g i ≤ q := by
  classical
  have key : ∀ {f g : Fin n → ℤ}, StrictAnti f → StrictAnti g →
      (Finset.univ.filter fun i => f i ≤ q).card = (Finset.univ.filter fun i => g i ≤ q).card →
      ∀ i, f i ≤ q → g i ≤ q := by
    intro f g hf hg h i hfi
    by_contra hgi
    have hsub : (Finset.univ.filter fun i' => g i' ≤ q) ⊂ (Finset.univ.filter fun i' => f i' ≤ q) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, by simpa using hfi, by simpa using hgi⟩
      · intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        have : i < i' := by
          by_contra hle
          have hle' : i' ≤ i := not_lt.1 hle
          have := hg.antitone hle'
          omega
        have := hf.antitone this.le
        omega
    exact absurd h (Finset.card_lt_card hsub).ne'
  exact fun i => ⟨key hf hg h i, key hg hf h.symm i⟩

/-- **The strip is balanced at a position of height one.** -/
theorem balance_of_height {n : ℕ} (P : Profile n) {q : ℕ} (hq : q < Prof.span P)
    (hh : heightB P.cells q = 1) (i : Fin n) :
    P.xi i.succ ≤ (q : ℤ) ↔ P.zeta i.castSucc ≤ (q : ℤ) := by
  classical
  have hc := (Domino.cut_iff_heightB P hq).2 hh
  have hr : ((Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) =>
      (i : ℕ) ≤ q).card = (Finset.univ.filter fun j : Fin n => P.xi j.succ ≤ (q : ℤ)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (Prof.properRow_injective P)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    change (P.xi j.succ).toNat ≤ q ↔ P.xi j.succ ≤ (q : ℤ)
    have := P.xi_pos j.succ
    omega
  have hcl : ((Finset.univ.image (Prof.properCol P)).filter fun i : Fin (Prof.span P + 1) =>
      (i : ℕ) ≤ q).card = (Finset.univ.filter fun j : Fin n => P.zeta j.castSucc ≤ (q : ℤ)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (Prof.properCol_injective P)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    change (P.zeta j.castSucc).toNat ≤ q ↔ P.zeta j.castSucc ≤ (q : ℤ)
    have := P.zeta_nonneg j.castSucc
    omega
  rw [hr, hcl] at hc
  exact le_iff_of_card_eq (f := fun i : Fin n => P.xi i.succ) (g := fun i : Fin n => P.zeta i.castSucc)
    (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
    (P.zeta_strictAnti.comp_strictMono (Fin.strictMono_castSucc)) hc i

/-- The letters of an element of the image of `lowLetters m` are at most `m`. -/
theorem lowLetters_vars_le (m : ℕ) (q : MvPolynomial (Fin m) ℚ) :
    ∀ u ∈ (lowLetters m q).vars, (u : ℕ) ≤ m := by
  classical
  let φ : Fin m → ℕ+ := fun i => ⟨(i : ℕ) + 1, Nat.succ_pos _⟩
  have hφ : ∀ i : Fin m, hPos ((i : ℕ) + 1) = (MvPolynomial.X (φ i) : Lambda) := fun i =>
    hPos_pnat (φ i)
  have e : lowLetters m q = MvPolynomial.rename φ q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp]; simp [lowLetters, hφ]
  intro u hu
  rw [e] at hu
  have := MvPolynomial.vars_rename _ q hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 this
  have := i.2
  change (i : ℕ) + 1 ≤ m
  omega

end SkewRestorationClock.Strip

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Compensation MvPolynomial

/-- **The proper minor of a row strip is prime to every prime of the form `c h_S + r` with
`p ≤ S`.**  The proper square of the strip is block triangular at the cuts `k p + w`, with diagonal
blocks in the letters `h_1, …, h_{p-1}` (`det_jtMatrix_mem_range_of_cuts`); the minor is nonzero and
free of `h_S`, so not divisible by `c h_S + r`. -/
theorem stripMinor_not_mem {ω : MarkedInner} {R : Diagram} {p N : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf2 : 2 ≤ p) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {f c r : Lambda} {S : ℕ+}
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hpS : p ≤ (S : ℕ)) :
    (jtMatrix ((cellProfile (ω.compose R)).2.xi ∘ Fin.succ)
      ((cellProfile (ω.compose R)).2.zeta ∘ Fin.castSucc)).det ∉ Ideal.span {f} := by
  set P := (cellProfile (ω.compose R)).2 with hP
  have hC := hω.isConnectedSkew_compose hR
  have hw : ω.width < p := width_lt_of_legal hω hp
  have hsp : Prof.span P = N * p + ω.width := by
    have := strip_span hω hp hR
    rw [hspR] at this; exact this
  have hmem := det_jtMatrix_mem_range_of_cuts (N := N) hw (P.xi ∘ Fin.succ)
    (P.zeta ∘ Fin.castSucc)
    (fun i => ⟨(P.xi_pos i.succ).le, by
      have := Prof.xi_le_span P i.succ
      simp only [Function.comp_apply]; omega⟩)
    (fun i => ⟨P.zeta_nonneg i.castSucc, by
      have := Prof.xi_le_span P i.succ
      have := P.zeta_le_xi_succ i
      simp only [Function.comp_apply]; omega⟩)
    (fun k hk i => by
      have hq : k * p + ω.width < Prof.span P := by
        rw [hsp]; have : (k + 1) * p ≤ N * p := Nat.mul_le_mul_right p hk
        nlinarith
      have hh : heightB P.cells (k * p + ω.width) = 1 := by
        rw [hP, Domino.heightB_cellProfile hC (by rw [span_compose_nat hω hp hR, hspR]; omega),
          heightB_compose_head hω hp hf2 hR (by omega), heightB_row hR hspR hRrow hk]
      exact balance_of_height P hq hh i)
  obtain ⟨q, hq⟩ := hmem
  have hne := det_jtMatrix_ne_zero (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
    (P.zeta_strictAnti.comp_strictMono (Fin.strictMono_castSucc))
    (fun i => P.zeta_le_xi_succ i)
  intro hmemf
  refine hne (eq_zero_of_mem_span_of_free_gen hc hcS hr ?_ (hfe ▸ hmemf))
  intro hS
  rw [← hq] at hS
  have := lowLetters_vars_le (p - 1) q S hS
  have h2 : (S : ℕ) ≤ p - 1 := this
  omega

end SkewRestorationClock.Grid
