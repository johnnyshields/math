-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/Blocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/Blocks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/Blocks.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.NumeratorProfile

/-!
# The blocks of a proper matrix that a prime divides

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "Fix one
high component prime and retain every one of its `e` actual occurrences `G_1, …, G_e`, in their
original order."

The proper matrix of a profile `P` is block upper triangular along its separated cuts
(`win_split`).  A prime dividing the proper corner therefore divides the determinant of some
connected block (`exists_blockList`), and the connected blocks whose determinant it divides, listed
in order, form a `BlockList` of disjoint occurrences that is complete: every block of the proper
matrix divisible by the prime occurs.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

namespace Chain

variable {R : Type*} [CommRing R]

/-- **A window with a zero lower-left corner splits.** -/
theorem win_split (f : ℕ → ℕ → R) (r c t d : ℕ)
    (h : ∀ i j, t ≤ i → i < t + d → j < t → f (r + i) (c + j) = 0) :
    win f r c (t + d) = win f r c t * win f (r + t) (c + t) d := by
  unfold win
  set M : Matrix (Fin (t + d)) (Fin (t + d)) R := Matrix.of fun i j => f (r + i) (c + j) with hM
  set M' := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M with hM'
  have h21 : M'.toBlocks₂₁ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₂₁, hM', hM, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.zero_apply]
    simp only [Equiv.symm_symm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd]
    exact h _ _ (by omega) (by omega) j.2
  have h11 : M'.toBlocks₁₁ = Matrix.of fun i j : Fin t => f (r + i) (c + j) := by
    ext i j
    simp only [Matrix.toBlocks₁₁, hM', hM, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, finSumFinEquiv_apply_left, Fin.val_castAdd]
  have h22 : M'.toBlocks₂₂ = Matrix.of fun i j : Fin d => f (r + t + i) (c + t + j) := by
    ext i j
    simp only [Matrix.toBlocks₂₂, hM', hM, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, finSumFinEquiv_apply_right, Fin.val_natAdd]
    ring_nf
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm M, ← hM',
    ← Matrix.fromBlocks_toBlocks M', h21, Matrix.det_fromBlocks_zero₂₁, h11, h22]

end Chain

section Blocks

variable {n : ℕ} (P : Profile n)

/-- The proper-matrix lists of a profile. -/
abbrev properI : Fin n → ℤ := P.xi ∘ Fin.succ

/-- The proper-matrix lists of a profile. -/
abbrev properC : Fin n → ℤ := P.zeta ∘ Fin.castSucc

theorem properI_anti : StrictAnti (properI P) := fun _ _ h =>
  P.xi_strictAnti (Fin.succ_lt_succ_iff.2 h)

theorem properC_anti : StrictAnti (properC P) := fun _ _ h =>
  P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h)

/-- A separated interior cut cannot lie inside a block. -/
theorem not_separated_in_block {s e : Fin n} (hb : IsBlock (properI P) (properC P) s e) {k : ℕ}
    (h1 : (s : ℕ) < k) (h2 : k ≤ e) : ¬ SeparatedAt (properI P) (properC P) k := by
  intro hsep
  have hk : k < n := lt_of_le_of_lt h2 e.2
  have := hsep ⟨k, hk⟩ ⟨k - 1, by omega⟩ (by simp; omega) (by simp)
  have hl := hb.linked (k - 1) (by omega) (by omega) (by omega)
  have e1 : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (by simp; omega)
  rw [e1] at hl
  omega

/-- No separated cut inside a window makes it a block. -/
theorem isBlock_of_no_cut {s0 m : ℕ} (hm : 1 ≤ m) (hn : s0 + m ≤ n)
    (htop : SeparatedAt (properI P) (properC P) s0)
    (hbot : SeparatedAt (properI P) (properC P) (s0 + m))
    (hcut : ∀ k, s0 < k → k < s0 + m → ¬ SeparatedAt (properI P) (properC P) k) :
    IsBlock (properI P) (properC P) ⟨s0, by omega⟩ ⟨s0 + m - 1, by omega⟩ := by
  refine ⟨by simp; omega, htop, ?_, ?_⟩
  · simp only
    have : s0 + m - 1 + 1 = s0 + m := by omega
    rw [this]; exact hbot
  · intro k hk h1 h2
    simp only at h1 h2
    by_contra hlt
    push Not at hlt
    apply hcut (k + 1) (by omega) (by omega)
    intro i j hj hi
    have hI := (properI_anti P).antitone (show (⟨k + 1, hk⟩ : Fin n) ≤ i from hi)
    have hC := (properC_anti P).antitone (show j ≤ (⟨k, by omega⟩ : Fin n) from by
      simp only [Fin.le_def]; omega)
    omega

/-- The window of the proper matrix on rows `s0 + 1, …` and columns `s0, …` of size `m`. -/
noncomputable def properWin (s0 m : ℕ) : Lambda := Chain.win (jtFun P) (s0 + 1) s0 m

/-- **A window of the proper matrix splits at a separated cut.** -/
theorem properWin_split {s0 m k : ℕ} (h1 : s0 < k) (h2 : k < s0 + m)
    (hsep : SeparatedAt (properI P) (properC P) k) :
    properWin P s0 m = properWin P s0 (k - s0) * properWin P k (s0 + m - k) := by
  unfold properWin
  obtain ⟨d, hd⟩ : ∃ d, s0 + m - k = d := ⟨_, rfl⟩
  have key := Chain.win_split (jtFun P) (s0 + 1) s0 (k - s0) d fun i j hi hid hj =>
    jtFun_zero_of_sep P hsep (by omega) (by omega)
  rw [show s0 + 1 + (k - s0) = k + 1 by omega, show s0 + (k - s0) = k by omega] at key
  rw [hd, show m = (k - s0) + d by omega]
  exact key

/-- **Existence of the occurrences.**  In a window of the proper matrix between two separated
cuts, the blocks whose determinant the prime `Q` divides, in order, form a complete list of
disjoint occurrences, nonempty when `Q` divides the window. -/
theorem exists_blockList_window {Q : Lambda} (hQ : Prime Q) :
    ∀ (m s0 : ℕ), s0 + m ≤ n → SeparatedAt (properI P) (properC P) s0 →
      SeparatedAt (properI P) (properC P) (s0 + m) →
      ∃ L : List (ℕ × ℕ),
        (∀ x ∈ L, ∃ s e : Fin n, IsBlock (properI P) (properC P) s e ∧
          x = ((s : ℕ) + 1, (e : ℕ) - s + 1) ∧ s0 ≤ (s : ℕ) ∧ (e : ℕ) < s0 + m ∧
          Q ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2) ∧
        Chain.Disjoint L ∧ L.Pairwise (fun x y => x.1 < y.1) ∧
        (Q ∣ properWin P s0 m → L ≠ []) ∧
        (∀ s e : Fin n, IsBlock (properI P) (properC P) s e → s0 ≤ (s : ℕ) → (e : ℕ) < s0 + m →
          Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
          ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s0 hn htop hbot
    by_cases hcut : ∃ k, s0 < k ∧ k < s0 + m ∧ SeparatedAt (properI P) (properC P) k
    · obtain ⟨k, hk1, hk2, hksep⟩ := hcut
      obtain ⟨L1, hL1b, hL1d, hL1o, hL1ne, hL1c⟩ :=
        ih (k - s0) (by omega) s0 (by omega) htop
          (by rw [show s0 + (k - s0) = k by omega]; exact hksep)
      obtain ⟨L2, hL2b, hL2d, hL2o, hL2ne, hL2c⟩ :=
        ih (s0 + m - k) (by omega) k (by omega) hksep
          (by rw [show k + (s0 + m - k) = s0 + m by omega]; exact hbot)
      refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨s, e, hb, hx, h1, h2, h3⟩ := hL1b x hx
          exact ⟨s, e, hb, hx, h1, by omega, h3⟩
        · obtain ⟨s, e, hb, hx, h1, h2, h3⟩ := hL2b x hx
          exact ⟨s, e, hb, hx, by omega, by omega, h3⟩
      · refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hL1d.1 x hx
          · exact hL2d.1 x hx
        · rw [List.pairwise_append]
          refine ⟨hL1d.2, hL2d.2, fun x hx y hy => Or.inl ?_⟩
          obtain ⟨s, e, hb, hx, h1, h2, h3⟩ := hL1b x hx
          obtain ⟨s', e', hb', hy, h1', h2', h3'⟩ := hL2b y hy
          have := hb.le
          have := hb'.le
          subst hx; subst hy
          simp only
          omega
      · rw [List.pairwise_append]
        refine ⟨hL1o, hL2o, fun x hx y hy => ?_⟩
        obtain ⟨s, e, hb, hx, h1, h2, h3⟩ := hL1b x hx
        obtain ⟨s', e', hb', hy, h1', h2', h3'⟩ := hL2b y hy
        have := hb.le
        have := hb'.le
        subst hx; subst hy
        simp only
        omega
      · intro hdiv
        rw [properWin_split P hk1 hk2 hksep] at hdiv
        rcases hQ.dvd_or_dvd hdiv with h | h
        · exact fun h0 => hL1ne h (List.append_eq_nil_iff.mp h0).1
        · exact fun h0 => hL2ne h (List.append_eq_nil_iff.mp h0).2
      · intro s e hb h1 h2 h3
        by_cases hlt : (e : ℕ) < k
        · exact List.mem_append_left _ (hL1c s e hb h1 (by omega) h3)
        · have hsk : k ≤ (s : ℕ) := by
            by_contra hs
            exact not_separated_in_block P hb (by omega) (by omega) hksep
          exact List.mem_append_right _ (hL2c s e hb hsk (by omega) h3)
    · push Not at hcut
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · refine ⟨[], by simp, ⟨by simp, by simp⟩, by simp, ?_, ?_⟩
        · intro h
          exfalso
          have : properWin P s0 0 = 1 := by simp [properWin, Chain.win]
          rw [this] at h
          exact hQ.not_dvd_one h
        · intro s e hb h1 h2
          have := hb.le
          omega
      · have hblk := isBlock_of_no_cut P hm hn htop hbot (fun k h1 h2 => hcut k h1 h2)
        by_cases hdiv : Q ∣ properWin P s0 m
        · refine ⟨[(s0 + 1, m)], ?_, ⟨?_, by simp⟩, by simp, fun _ => by simp, ?_⟩
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            refine ⟨⟨s0, by omega⟩, ⟨s0 + m - 1, by omega⟩, hblk, ?_, le_rfl, by simp; omega, ?_⟩
            · simp only; congr 1; omega
            · simpa [properWin] using hdiv
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            simp only
            omega
          · intro s e hb h1 h2 h3
            have hle := hb.le
            have hs : (s : ℕ) = s0 := by
              by_contra hne
              exact hcut s (by omega) (by omega) hb.top
            have he : (e : ℕ) + 1 = s0 + m := by
              by_contra hne
              exact hcut (e + 1) (by omega) (by omega) hb.bot
            simp only [List.mem_singleton, Prod.mk.injEq]
            omega
        · refine ⟨[], by simp, ⟨by simp, by simp⟩, by simp, fun h => absurd h hdiv, ?_⟩
          intro s e hb h1 h2 h3
          exfalso
          have hle := hb.le
          have hs : (s : ℕ) = s0 := by
            by_contra hne
            exact hcut s (by omega) (by omega) hb.top
          have he : (e : ℕ) + 1 = s0 + m := by
            by_contra hne
            exact hcut (e + 1) (by omega) (by omega) hb.bot
          apply hdiv
          have e1 : (e : ℕ) - s + 1 = m := by omega
          rw [e1, hs] at h3
          simpa [properWin] using h3

/-- **The occurrences of a prime in the proper corner.**  A prime dividing the proper corner of a
profile divides the determinant of some connected block, and the blocks it divides form an ordered
complete `BlockList` of disjoint occurrences. -/
theorem exists_blockList {Q : Lambda} (hQ : Prime Q) (hdiv : Q ∣ properWin P 0 n) :
    ∃ L : List (ℕ × ℕ), BlockList P L ∧ Chain.Disjoint L ∧ L.Pairwise (fun x y => x.1 < y.1) ∧
      (∀ x ∈ L, Q ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2) ∧ L ≠ [] ∧
      (∀ s e : Fin n, IsBlock (properI P) (properC P) s e →
        Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
        ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L) := by
  obtain ⟨L, hb, hd, ho, hne, hc⟩ := exists_blockList_window P hQ n 0 (by omega)
    (fun i j hj _ => absurd hj (by omega)) (fun i j _ hi => absurd hi (by have := i.2; omega))
  exact ⟨L, fun x hx => by
      obtain ⟨s, e, hb', hx', -, -, -⟩ := hb x hx
      exact ⟨s, e, hb', hx'⟩, hd, ho, fun x hx => (hb x hx).choose_spec.choose_spec.2.2.2.2,
    hne hdiv, fun s e hb' hq => hc s e hb' (by omega) (by have := e.2; omega) hq⟩

end Blocks

end SkewRibbonPeriod
