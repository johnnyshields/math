/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Transport

/-!
# Doubling a coequal pair

A coequal pair `D → E` of span `m` with divisor `d > 1` gives a nonrotation pair of span `2 m` and
divisor `2 d`, a common template of which at `2 d` restricts to a common template of `(D, E)` at
`d`.  The new words place the labeled positions of the old ones on some tracks and are periodic on
the others (`placement`); the two placements are the alternate positions with neutral pairs
between them, and, when `d = 2` and `m` is odd, the placement of two old positions on four new
ones.

**Differs from the paper's route.**  The colors on the neutral track are chosen on one residue
class, and nothing uses that `E` is the turn of `D`.
-/

open private exists_coord sig_eq_zero from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {D E A B : Diagram}

theorem bit_zero (D : Diagram) (l : Label) : bit D l 0 = 1 := by
  cases l <;> simp [bit, SkewRestorationClock.Words.support, wordX_zero, wordY_zero]

theorem bit_span (hD : IsConnectedSkew D) (l : Label) : bit D l (span D) = 0 := by
  cases l <;> simp [bit, SkewRestorationClock.Words.support, wordX_span hD, wordY_span hD]

theorem bit_rotate (hA : IsConnectedSkew A) {k : ℕ} (hk : k ≤ span A) (l : Label) :
    bit (rotate A) l k = 1 - bit A l.swap (span A - k) := by
  have r := support_rotate hA hk
  cases l
  exacts [r.2, r.1]

theorem bit_eq_of_isTranslate (hA : IsConnectedSkew A) (h : IsTranslate A B) (l : Label) {k : ℕ}
    (hk : k ≤ span A) : bit B l k = bit A l k := by
  obtain ⟨v, rfl⟩ := h
  cases l <;> simp only [bit, SkewRestorationClock.Words.support]
  · rw [wordX_translate hA v hk]
  · rw [wordY_translate hA v hk]

/-- **Placement.**  Let `D → E` be coequal of span `m` with ratio on the `d`-grid, and `f0 ∣ d`.
Let `A'`, `B'` of span `2 m` carry the labeled position `(l, f0 t + r)` of `D`, `E` at
`(lab l r, 2 f0 t + o l r)` and be equal and `2 d`-periodic on the unplaced tracks.  Then `A'`,
`B'` are coequal, their ratio is `R (z ^ 2)` where `R` has the zeros of the ratio of `D → E`, and a
common template of `(A', B')` at `2 d` gives one of `(D, E)` at `d`. -/
theorem placement (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) {d f0 : ℕ} (_d0 : 0 < d) (hf0 : 0 < f0) (hfd : f0 ∣ d)
    (hgrid : ∀ j ≤ span D, ¬d ∣ j → coeff j (ratio hD hE) = 0)
    (lab : Label → ℕ → Label) (o : Label → ℕ → ℕ) (ho : ∀ l r, r < f0 → o l r < 2 * f0)
    (inj : ∀ l r l' r', r < f0 → r' < f0 → lab l r = lab l' r' → o l r = o l' r' →
      l = l' ∧ r = r')
    (ozero : ∀ l r, r < f0 → o l r = 0 → r = 0)
    (hrange : ∀ l r t, r < f0 → (2 * f0 * t + o l r ≤ 2 * span D ↔ f0 * t + r ≤ span D))
    (rangeLt : ∀ l r t, r < f0 → f0 * t + r < span D → 2 * f0 * t + o l r < 2 * span D)
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (sA : span A = 2 * span D)
    (sB : span B = 2 * span D)
    (placedA : ∀ l r t, r < f0 → f0 * t + r ≤ span D →
      bit A (lab l r) (2 * f0 * t + o l r) = bit D l (f0 * t + r))
    (placedB : ∀ l r t, r < f0 → f0 * t + r ≤ span D →
      bit B (lab l r) (2 * f0 * t + o l r) = bit E l (f0 * t + r))
    (rest : ∀ l k k', k ≤ 2 * span D → k' ≤ 2 * span D →
      (∀ l0 r, r < f0 → ¬(lab l0 r = l ∧ o l0 r = k % (2 * f0))) →
      k % (2 * d) = k' % (2 * d) → bit B l k = bit A l k') :
    ∃ R : PowerSeries HField,
      (∀ j ≤ span D, coeff j R = 0 ↔ coeff j (ratio hD hE) = 0) ∧
      cellSchur A = cellSchur B ∧
      (∀ k ≤ 2 * span D, coeff k (ratio hA hB) = coeff k (expand 2 two_ne_zero R)) ∧
      (CommonTemplate (2 * d) A B → CommonTemplate d D E) := by
  classical
  set m := span D with hm
  have m0 : 0 < m := span_pos hD
  have sE : span E = m := (coequal_invariants hD hE co).1.symm
  have f20 : 0 < 2 * f0 := by omega
  -- positions
  have decomp : ∀ t s, s < 2 * f0 → (2 * f0 * t + s) % (2 * f0) = s ∧
      (2 * f0 * t + s) / (2 * f0) = t := fun t s hs =>
    ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs],
      by rw [Nat.mul_add_div f20, Nat.div_eq_of_lt hs, add_zero]⟩
  -- the heads of the tracks
  set γ : Label → ℕ → HField := fun l r => if r = 0 then sig hA (lab l 0) (o l 0) else 1 with hγ
  have o0 : ∀ l, o l 0 ≤ 2 * m ∧ o l 0 < 2 * m ∧ bit A (lab l 0) (o l 0) = 1 := by
    intro l
    have h1 := (hrange l 0 0 hf0).2 (by omega)
    have h2 := rangeLt l 0 0 hf0 (by omega)
    have h3 := placedA l 0 0 hf0 (by omega)
    simp only [mul_zero, zero_add] at h1 h2 h3
    exact ⟨h1, h2, h3.trans (bit_zero D l)⟩
  have sig0 : ∀ l, sig hA l 0 = 1 := fun l => by
    cases l
    exacts [vA_zero hA, uA_zero hA]
  have γ0 : ∀ l r, γ l r ≠ 0 := by
    intro l r
    simp only [hγ]
    split_ifs
    swap
    · exact one_ne_zero
    rcases Nat.eq_zero_or_pos (o l 0) with h | h
    · rw [h, sig0]
      exact one_ne_zero
    obtain ⟨c, hc, -⟩ := exists_coord hA (l := lab l 0) h (sA ▸ (o0 l).2.1) (o0 l).2.2
    exact hc ▸ (coords_algebraicIndependent hA).ne_zero c
  -- the data on the positions of `D`
  set pos : Label → ℕ → Label × ℕ := fun l j => (lab l (j % f0), 2 * f0 * (j / f0) + o l (j % f0))
    with hpos
  set a : Label → ℕ → HField := fun l j =>
    if j < m then sig hA (pos l j).1 (pos l j).2 / γ l (j % f0) else 0 with ha
  have rm : ∀ j, j % f0 < f0 := fun j => Nat.mod_lt _ hf0
  have hj : ∀ j, f0 * (j / f0) + j % f0 = j := fun j => Nat.div_add_mod _ _
  have posbit : ∀ l j, j ≤ m → bit A (pos l j).1 (pos l j).2 = bit D l j := by
    intro l j h
    have := placedA l (j % f0) (j / f0) (rm j) (by rw [hj]; exact h)
    rwa [hj] at this
  have poslt : ∀ l j, j < m → (pos l j).2 < 2 * m := fun l j h =>
    rangeLt l _ _ (rm j) (by rw [hj]; exact h)
  have head : ∀ l, a l 0 = 1 := by
    intro l
    have e : (pos l 0) = (lab l 0, o l 0) := by simp [hpos]
    have eγ : γ l 0 = sig hA (lab l 0) (o l 0) := by simp [hγ]
    simp only [ha, ite_eq_left m0, e, Nat.zero_mod]
    rw [eγ]
    exact div_self (eγ ▸ γ0 l 0)
  have top : ∀ l, ∀ j, m ≤ j → a l j = 0 := fun l j h => by
    simp only [ha, ite_eq_right (not_lt.2 h)]
  have sup : ∀ l, ∀ j < m, bit D l j = 0 → a l j = 0 := by
    intro l j h h0
    simp only [ha, ite_eq_left h]
    rw [sig_eq_zero hA (by rw [sA]; exact poslt l j h) ((posbit l j h.le).trans h0), zero_div]
  -- their independence
  have ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1)) := by
    set K := ({.X, .Y} : Finset Label).filter (fun l => 0 < o l 0) with hK
    let q : (inPos D ⊕ outPos D) ⊕ K → Label × ℕ :=
      Sum.elim (Sum.elim (fun j => pos .Y j.1) (fun j => pos .X j.1))
        (fun l => (lab l.1 0, o l.1 0))
    have inD : ∀ j ∈ inPos D, 0 < j ∧ j < m ∧ bit D .Y j = 1 := by
      intro j hj'
      obtain ⟨h0, hm'⟩ := mem_erase.mp hj'
      obtain ⟨hr, h1⟩ := mem_filter.mp hm'
      obtain ⟨T⟩ := nonempty_seats hD
      obtain ⟨i, hi⟩ := T.mem_boundaryY.mp hm'
      have := T.y_lt i
      exact ⟨by omega, by omega, h1⟩
    have outD : ∀ j ∈ outPos D, 0 < j ∧ j < m ∧ bit D .X j = 1 := by
      intro j hj'
      obtain ⟨hm', hn⟩ := mem_sdiff.mp hj'
      rw [mem_Ioo, ← hm] at hm'
      refine ⟨hm'.1, hm'.2, ?_⟩
      have := (closedWord_wordX_wordY hD).binary_le (k := j) (by omega)
      rcases this.1 with h | h
      · simp only [bit, SkewRestorationClock.Words.support]; omega
      exact absurd (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩) hn
    have good : ∀ i, 0 < (q i).2 ∧ (q i).2 < 2 * m ∧ bit A (q i).1 (q i).2 = 1 := by
      have main : ∀ l j, 0 < j → j < m → bit D l j = 1 → 0 < (pos l j).2 ∧
          (pos l j).2 < 2 * m ∧ bit A (pos l j).1 (pos l j).2 = 1 := by
        intro l j j0 jm h1
        refine ⟨Nat.pos_of_ne_zero fun c => ?_, poslt l j jm, (posbit l j jm.le).trans h1⟩
        have hq : j / f0 = 0 := by
          have : 2 * f0 * (j / f0) = 0 := by simp only [hpos] at c; omega
          exact (mul_eq_zero.1 this).resolve_left f20.ne'
        have hr : j % f0 = j := by
          have := hj j
          rwa [hq, mul_zero, zero_add] at this
        have c' : o l j = 0 := by
          simp only [hpos, hq, mul_zero, zero_add, hr] at c
          exact c
        have := ozero l j (hr ▸ rm j) c'
        omega
      rintro ((j | j) | l)
      · obtain ⟨j0, jm, h1⟩ := inD j.1 j.2
        exact main .Y j.1 j0 jm h1
      · obtain ⟨j0, jm, h1⟩ := outD j.1 j.2
        exact main .X j.1 j0 jm h1
      · obtain ⟨-, h0⟩ := mem_filter.mp l.2
        exact ⟨h0, (o0 l.1).2.1, (o0 l.1).2.2⟩
    have ex := fun i => exists_coord hA (good i).1 (sA.symm ▸ (good i).2.1) (good i).2.2
    choose g hg hgp using ex
    have split : ∀ l j l' j', pos l j = pos l' j' → l = l' ∧ j = j' := by
      intro l j l' j' e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have h1 := decomp (j / f0) _ (ho l _ (rm j))
      have h2 := decomp (j' / f0) _ (ho l' _ (rm j'))
      have eo : o l (j % f0) = o l' (j' % f0) := by rw [← h1.1, ← h2.1, e2]
      have et : j / f0 = j' / f0 := by rw [← h1.2, ← h2.2, e2]
      obtain ⟨el, er⟩ := inj _ _ _ _ (rm j) (rm j') e1 eo
      exact ⟨el, by rw [← hj j, ← hj j', et, er]⟩
    have headpos : ∀ l, (lab l 0, o l 0) = pos l 0 := fun l => by simp [hpos]
    have qinj : Function.Injective q := by
      rintro ((j | j) | l) ((j' | j') | l') e <;> simp only [q, Sum.elim_inl, Sum.elim_inr] at e
      · rw [Subtype.ext (split _ _ _ _ e).2]
      · exact absurd (split _ _ _ _ e).1 (by decide)
      · rw [headpos] at e
        have := (split _ _ _ _ e).2
        have := (inD j.1 j.2).1
        omega
      · exact absurd (split _ _ _ _ e).1 (by decide)
      · rw [Subtype.ext (split _ _ _ _ e).2]
      · rw [headpos] at e
        have := (split _ _ _ _ e).2
        have := (outD j.1 j.2).1
        omega
      · rw [headpos] at e
        have := (split _ _ _ _ e).2
        have := (inD j'.1 j'.2).1
        omega
      · rw [headpos] at e
        have := (split _ _ _ _ e).2
        have := (outD j'.1 j'.2).1
        omega
      · rw [headpos, headpos] at e
        rw [Subtype.ext (split _ _ _ _ e).1]
    have ginj : Function.Injective g := fun i j e =>
      qinj ((hgp i).symm.trans ((congrArg _ e).trans (hgp j)))
    have zind : AlgebraicIndependent ℚ fun i => sig hA (q i).1 (q i).2 := by
      have := (coords_algebraicIndependent hA).comp g ginj
      convert this using 1
      exact funext fun i => (hg i).symm
    set y : (inPos D ⊕ outPos D) ⊕ K → HField :=
      Sum.elim (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1))
        (fun l => sig hA (lab l.1 0) (o l.1 0)) with hy
    have yind : AlgebraicIndependent ℚ y := by
      refine algebraicIndependent_of_mem_adjoin y _ zind (fun i => ?_) le_rfl
      have gen : ∀ i, y i ∈ Algebra.adjoin ℚ (Set.range y) := fun i =>
        Algebra.subset_adjoin ⟨i, rfl⟩
      have γmem : ∀ l r, γ l r ∈ Algebra.adjoin ℚ (Set.range y) := by
        intro l r
        simp only [hγ]
        split_ifs
        swap
        · exact one_mem _
        rcases Nat.eq_zero_or_pos (o l 0) with h | h
        · rw [h, sig0]; exact one_mem _
        have : l ∈ K := mem_filter.mpr ⟨by cases l <;> simp, h⟩
        exact gen (Sum.inr ⟨l, this⟩)
      have val : ∀ l j, j < m → sig hA (pos l j).1 (pos l j).2 = a l j * γ l (j % f0) := by
        intro l j h
        simp only [ha, ite_eq_left h]
        rw [div_mul_cancel₀ _ (γ0 _ _)]
      rcases i with (j | j) | l
      · change sig hA (pos .Y j.1).1 (pos .Y j.1).2 ∈ _
        rw [val _ _ (inD j.1 j.2).2.1]
        exact mul_mem (gen (Sum.inl (Sum.inl j))) (γmem _ _)
      · change sig hA (pos .X j.1).1 (pos .X j.1).2 ∈ _
        rw [val _ _ (outD j.1 j.2).2.1]
        exact mul_mem (gen (Sum.inl (Sum.inr j))) (γmem _ _)
      · exact gen (Sum.inr l)
    exact yind.comp Sum.inl Sum.inl_injective
  obtain ⟨R, R0, Rz, Rsup⟩ := exists_specialized_ratio hD hE co a head (hm ▸ top) (hm ▸ sup) ind
  rw [← hm] at Rz Rsup
  have Rgrid : ∀ j ≤ m, coeff j R ≠ 0 → d ∣ j := fun j hj' h => by
    by_contra c
    exact h ((Rz j hj').2 (hgrid j hj' c))
  set S := expand 2 two_ne_zero R with hS
  have S0 : constantCoeff S = 1 := by rw [hS, constantCoeff_expand, R0]
  -- the product of `S` with a signal of `A`
  have val : ∀ l k, coeff k (S * mk (sig hA l))
      = ∑ j ∈ range (k / 2 + 1), coeff j R * sig hA l (k - j * 2) := fun l k => by
    rw [hS, coeff_expand_mul_sum]
    simp only [coeff_mk]
  have r00 : coeff 0 R = 1 := by rw [coeff_zero_eq_constantCoeff_apply, R0]
  -- on a placed track
  have onPlaced : ∀ l0 r t, r < f0 → f0 * t + r ≤ m →
      coeff (2 * f0 * t + o l0 r) (S * mk (sig hA (lab l0 r)))
        = γ l0 r * coeff (f0 * t + r) (R * mk (a l0))
          + if f0 * t + r = m then sig hA (lab l0 r) (2 * f0 * t + o l0 r) else 0 := by
    intro l0 r t hr hi
    set k := 2 * f0 * t + o l0 r with hk
    set i := f0 * t + r with hi'
    have km : k ≤ 2 * m := (hrange l0 r t hr).2 hi
    set N := max (k / 2) i with hN
    have grid : ∀ j ≤ N, coeff j R ≠ 0 → j ≤ k / 2 ∧ j ≤ i ∧ d ∣ j := by
      intro j hjN h
      have jm : j ≤ m := hjN.trans (max_le (by omega) hi)
      obtain ⟨n, hn⟩ := hfd.trans (Rgrid j jm h)
      have key : n ≤ t → j ≤ k / 2 ∧ j ≤ i := fun c => by
        have h1 : j ≤ f0 * t := by rw [hn]; exact Nat.mul_le_mul_left _ c
        have e : 2 * f0 * t = 2 * (f0 * t) := by ring
        omega
      have nt : n ≤ t := by
        by_contra c
        have h1 : f0 * (t + 1) ≤ j := by rw [hn]; exact Nat.mul_le_mul_left _ (by omega)
        rw [mul_add, mul_one] at h1
        have h2 := ho l0 r hr
        have e : 2 * f0 * t = 2 * (f0 * t) := by ring
        rcases le_max_iff.1 hjN with c' | c' <;> omega
      exact ⟨(key nt).1, (key nt).2, Rgrid j jm h⟩
    have ext : ∀ (n : ℕ) (f : ℕ → HField), n ≤ N → (∀ j ≤ N, coeff j R ≠ 0 → j ≤ n) →
        ∑ j ∈ range (n + 1), coeff j R * f j = ∑ j ∈ range (N + 1), coeff j R * f j := by
      intro n f hn h
      refine sum_subset (range_mono (by omega)) fun j h1 h2 => ?_
      rw [mem_range] at h1 h2
      by_cases c : coeff j R = 0
      · rw [c, zero_mul]
      · exact absurd (h j (by omega) c) (by omega)
    have e2 : coeff i (R * mk (a l0)) = ∑ j ∈ range (i + 1), coeff j R * a l0 (i - j) := by
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [coeff_mk]
    rw [val, ext (k / 2) _ (le_max_left _ _) (fun j h c => (grid j h c).1), e2,
      ext i _ (le_max_right _ _) (fun j h c => (grid j h c).2.1), mul_sum]
    have term : ∀ j ∈ range (N + 1), coeff j R * sig hA (lab l0 r) (k - j * 2)
        = γ l0 r * (coeff j R * a l0 (i - j))
          + if j = 0 then (if i = m then sig hA (lab l0 r) k else 0) else 0 := by
      intro j hjN
      rw [mem_range] at hjN
      by_cases c : coeff j R = 0
      · have j0 : j ≠ 0 := fun e => one_ne_zero (r00.symm.trans (e ▸ c))
        rw [c, ite_eq_right j0]
        ring
      obtain ⟨jk, ji, jd⟩ := grid j (by omega) c
      obtain ⟨n, hn⟩ := hfd.trans jd
      have nt : n ≤ t := by
        by_contra c'
        have h1 : f0 * (t + 1) ≤ j := by rw [hn]; exact Nat.mul_le_mul_left _ (by omega)
        rw [mul_add, mul_one] at h1
        omega
      have eij : i - j = f0 * (t - n) + r := by
        have h1 : f0 * (t - n) + f0 * n = f0 * t := by rw [← mul_add, Nat.sub_add_cancel nt]
        omega
      have ek : k - j * 2 = 2 * f0 * (t - n) + o l0 r := by
        have h1 : 2 * f0 * (t - n) + 2 * f0 * n = 2 * f0 * t := by
          rw [← mul_add, Nat.sub_add_cancel nt]
        have h2 : j * 2 = 2 * f0 * n := by rw [hn]; ring
        omega
      have ep : pos l0 (i - j) = (lab l0 r, k - j * 2) := by
        have h1 : (i - j) % f0 = r := by rw [eij, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        have h2 : (i - j) / f0 = t - n := by
          rw [eij, Nat.mul_add_div hf0, Nat.div_eq_of_lt hr, add_zero]
        simp only [hpos, h1, h2, ek]
      have er : (i - j) % f0 = r := by rw [eij, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      by_cases hlast : j = 0 ∧ i = m
      · obtain ⟨j0, im⟩ := hlast
        subst j0
        rw [ite_eq_left rfl, ite_eq_left im, Nat.zero_mul, Nat.sub_zero, Nat.sub_zero,
          top l0 i (by omega), r00]
        ring
      have ijm : i - j < m := by
        rcases Nat.eq_zero_or_pos j with j0 | j0
        · have : i ≠ m := fun c' => hlast ⟨j0, c'⟩
          omega
        · omega
      have z : (if j = 0 then (if i = m then sig hA (lab l0 r) k else 0) else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hlast
        all_goals rfl
      rw [z, add_zero]
      have ev : a l0 (i - j) = sig hA (lab l0 r) (k - j * 2) / γ l0 r := by
        simp only [ha, ite_eq_left ijm, ep, er]
      rw [ev]
      have := γ0 l0 r
      field_simp
    rw [sum_congr rfl term, sum_add_distrib, sum_ite_eq' (range (N + 1)) 0,
      ite_eq_left (mem_range.2 (Nat.succ_pos _))]
  -- on an unplaced track
  have onRest : ∀ l k, k ≤ 2 * m →
      (∀ l0 r, r < f0 → ¬(lab l0 r = l ∧ o l0 r = k % (2 * f0))) →
      ∀ j ≤ k / 2, coeff j R ≠ 0 → bit A l (k - j * 2) = bit B l k := by
    intro l k hk hu j hj' c
    obtain ⟨n, hn⟩ := Rgrid j (by omega) c
    refine (rest l k (k - j * 2) hk (by omega) hu ?_).symm
    have e : k = k - j * 2 + 2 * d * n := by
      have : j * 2 = 2 * d * n := by rw [hn]; ring
      omega
    conv_lhs => rw [e]
    rw [Nat.add_mul_mod_self_left]
  have dichotomy : ∀ l k, k ≤ 2 * m →
      (∃ l0 r t, r < f0 ∧ f0 * t + r ≤ m ∧ lab l0 r = l ∧ 2 * f0 * t + o l0 r = k) ∨
      (∀ l0 r, r < f0 → ¬(lab l0 r = l ∧ o l0 r = k % (2 * f0))) := by
    intro l k hk
    by_cases h : ∃ l0 r, r < f0 ∧ lab l0 r = l ∧ o l0 r = k % (2 * f0)
    · obtain ⟨l0, r, hr, h1, h2⟩ := h
      have e : 2 * f0 * (k / (2 * f0)) + o l0 r = k := by rw [h2]; exact Nat.div_add_mod _ _
      exact Or.inl ⟨l0, r, k / (2 * f0), hr, (hrange l0 r _ hr).1 (by omega), h1, e⟩
    · exact Or.inr fun l0 r hr c => h ⟨l0, r, hr, c⟩
  have low : ∀ l, ∀ k < span A, bit B l k = 0 → coeff k (S * mk (sig hA l)) = 0 := by
    intro l k hk h0
    rw [sA] at hk
    rcases dichotomy l k hk.le with ⟨l0, r, t, hr, hi, rfl, rfl⟩ | hu
    · rw [onPlaced l0 r t hr hi]
      have hE0 : bit E l0 (f0 * t + r) = 0 := (placedB l0 r t hr hi).symm.trans h0
      rw [Rsup l0 _ hi hE0, mul_zero, zero_add]
      split_ifs with him
      swap
      · rfl
      refine sig_eq_zero hA (sA.symm ▸ hk) (show bit A _ _ = 0 from ?_)
      rw [placedA l0 r t hr hi, him, hm, bit_span hD]
    · rw [val]
      refine sum_eq_zero fun j hj' => ?_
      rw [mem_range] at hj'
      by_cases c : coeff j R = 0
      · rw [c, zero_mul]
      rw [sig_eq_zero hA (by omega) ((onRest l k hk.le hu j (by omega) c).trans h0), mul_zero]
  have topS : ∀ l, coeff (span A) (S * mk (sig hA l)) = sig hA l (span A) := by
    intro l
    rw [sA]
    rcases dichotomy l (2 * m) le_rfl with ⟨l0, r, t, hr, hi, rfl, e⟩ | hu
    · have him : f0 * t + r = m := by
        refine le_antisymm hi (not_lt.1 fun c => ?_)
        have := rangeLt l0 r t hr c
        omega
      rw [← e, onPlaced l0 r t hr hi, ite_eq_left him]
      have hE0 : bit E l0 (f0 * t + r) = 0 := by rw [him, ← sE, bit_span hE]
      rw [Rsup l0 _ hi hE0, mul_zero, zero_add]
    · rw [val, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)), r00, one_mul,
        Nat.zero_mul, Nat.sub_zero]
      intro j hj' j0
      rw [mem_range] at hj'
      by_cases c : coeff j R = 0
      · rw [c, zero_mul]
      have hb : bit B l (2 * m) = 0 := by rw [← sB, bit_span hB]
      rw [sig_eq_zero hA (by omega) ((onRest l _ le_rfl hu j (by omega) c).trans hb), mul_zero]
  obtain ⟨coAB, hratio⟩ := coequal_of_signals hA hB (sA.trans sB.symm) S S0 low topS
  refine ⟨R, Rz, coAB, fun k hk => hratio k (by omega), fun ht => ?_⟩
  -- the restriction of a template
  obtain ⟨-, T, hT, hc⟩ := ht
  let g : Label × ℕ → Label × ℕ := fun v =>
    (lab v.1 (v.2 % f0), 2 * f0 * (v.2 / f0) + o v.1 (v.2 % f0))
  have glt : ∀ r < d, 2 * f0 * (r / f0) + o .X (r % f0) < 2 * d ∧
      2 * f0 * (r / f0) + o .Y (r % f0) < 2 * d := by
    intro r hr
    obtain ⟨e, he⟩ := hfd
    have h1 : r / f0 < e := Nat.div_lt_of_lt_mul (he ▸ hr)
    have h2 : 2 * f0 * (r / f0 + 1) ≤ 2 * f0 * e := Nat.mul_le_mul_left _ h1
    have h3 : 2 * f0 * e = 2 * d := by rw [he]; ring
    rw [mul_add, mul_one] at h2
    have := ho .X _ (rm r)
    have := ho .Y _ (rm r)
    omega
  classical
  set T' := (({.X, .Y} : Finset Label) ×ˢ range d).filter fun v => g v ∈ T with hT'
  have gin : Set.InjOn g (T' : Set (Label × ℕ)) := by
    rintro ⟨l, r⟩ - ⟨l', r'⟩ - e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have h1 := decomp (r / f0) _ (ho l _ (rm r))
    have h2 := decomp (r' / f0) _ (ho l' _ (rm r'))
    have eo : o l (r % f0) = o l' (r' % f0) := by rw [← h1.1, ← h2.1, e2]
    have et : r / f0 = r' / f0 := by rw [← h1.2, ← h2.2, e2]
    obtain ⟨el, er⟩ := inj _ _ _ _ (rm r) (rm r') e1 eo
    refine Prod.ext el ?_
    change r = r'
    rw [← hj r, ← hj r', et, er]
  have cardT : T'.card ≤ 2 :=
    (card_le_card_of_injOn g (fun v hv => (mem_filter.1 hv).2) gin).trans hT
  refine ⟨(hm.symm.trans sE.symm), T', cardT, fun l r hr hv => ?_⟩
  have hgT : g (l, r) ∉ T := fun c =>
    hv (mem_filter.2 ⟨mem_product.2 ⟨by cases l <;> simp, mem_range.2 hr⟩, c⟩)
  have hlt : (g (l, r)).2 < 2 * d := by
    cases l
    exacts [(glt r hr).1, (glt r hr).2]
  obtain ⟨c, hc⟩ := hc (g (l, r)).1 (g (l, r)).2 hlt hgT
  -- the value of the placed slot read on `D` and `E`
  have key : ∀ i ≤ m, i % d = r →
      word (wordX A) (wordY A) (g (l, r)).1 (2 * f0 * (i / f0) + o l (i % f0)) = c ∧
      word (wordX B) (wordY B) (g (l, r)).1 (2 * f0 * (i / f0) + o l (i % f0)) = c := by
    intro i hi hir
    have er : i % f0 = r % f0 := by rw [← hir, Nat.mod_mod_of_dvd _ hfd]
    have hpi : 2 * f0 * (i / f0) + o l (i % f0) ≤ span A := by
      rw [sA]
      exact (hrange l _ _ (rm i)).2 (by rw [hj]; exact hi)
    refine hc _ hpi ?_
    obtain ⟨e, he⟩ := hfd
    have edm : i / f0 = r / f0 + e * (i / d) := by
      have h1 : i = r + d * (i / d) := by rw [← hir]; exact (Nat.mod_add_div _ _).symm
      conv_lhs => rw [h1, he, mul_assoc]
      rw [Nat.add_mul_div_left _ _ hf0, ← he]
    have e3 : 2 * f0 * (i / f0) + o l (i % f0)
        = (g (l, r)).2 + 2 * d * (i / d) := by
      change _ = 2 * f0 * (r / f0) + o l (r % f0) + 2 * d * (i / d)
      rw [er, edm, he]
      ring
    rw [e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have conv : ∀ (C C' : Diagram) (l1 l2 : Label) (i i' : ℕ), bit C' l2 i' = bit C l1 i →
      word (wordX C') (wordY C') l2 i' = c →
      word (wordX C) (wordY C) l1 i = if l1 = l2 then c else 1 - c := by
    intro C C' l1 l2 i i' hb hw
    cases l1 <;> cases l2 <;>
      simp only [bit, SkewRestorationClock.Words.support, word, ite_true, reduceCtorEq,
        ite_false] at hb hw ⊢ <;> omega
  have hl : (g (l, r)).1 = lab l (r % f0) := rfl
  refine ⟨if l = lab l (r % f0) then c else 1 - c, fun i hi hir => ?_⟩
  rw [← hm] at hi
  have er : i % f0 = r % f0 := by rw [← hir, Nat.mod_mod_of_dvd _ hfd]
  obtain ⟨kA, kB⟩ := key i hi hir
  have ei : f0 * (i / f0) + r % f0 = i := by rw [← er]; exact hj i
  have pA := placedA l (r % f0) (i / f0) (rm r) (by rw [ei]; exact hi)
  have pB := placedB l (r % f0) (i / f0) (rm r) (by rw [ei]; exact hi)
  rw [ei] at pA pB
  rw [hl, er] at kA kB
  exact ⟨conv D A _ _ _ _ pA kA, conv E B _ _ _ _ pB kB⟩

end SkewExistenceAyb.Grids
