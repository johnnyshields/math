/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.DecoderCore

/-!
# The head decoder for weak coframes

If the lower coframes of two weak forests agree in every degree below `q`, the forests agree on a
complete lower part: a cut after which the next block of either forest starts at a column at
least `q`.  Every complete canonical block starting below `q`, including one that ends beyond `q`,
is literal in its absolute position, and a first coframe difference at degree `q` starts a new
block above that common complete forest.
-/

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing

/-- The lower parts of two lists, from the cuts `k` and `k'` on, are literally equal. -/
def LowerEq {n n' : ℕ} (I C : Fin n → ℤ) (I' C' : Fin n' → ℤ) (k k' : ℕ) : Prop :=
  n - k = n' - k' ∧ ∀ (j : ℕ) (hj : k + j < n) (hj' : k' + j < n'),
    I ⟨k + j, hj⟩ = I' ⟨k' + j, hj'⟩ ∧ C ⟨k + j, hj⟩ = C' ⟨k' + j, hj'⟩

/-- **The step of the head decoder, on lists.**  If the lowest block above a common complete lower
part of one forest starts below `q`, then so does that of the other, at the same column, and the
two blocks are literally equal, so the common complete part extends past them. -/
theorem decoder_step {n n' : ℕ} {I C : Fin n → ℤ} {I' C' : Fin n' → ℤ}
    (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
    (hI' : StrictAnti I') (hC' : StrictAnti C') (hle' : ∀ i, C' i ≤ I' i) (hpos' : ∀ j, 0 < C' j)
    {q : ℕ} (hT : TruncEq q (srcR I C) (srcR I' C')) {k k' : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hkn' : k' ≤ n') (cut : SeparatedAt I C k) (cut' : SeparatedAt I' C' k')
    (hl : LowerEq I C I' C' k k') (hq : C ⟨k - 1, by omega⟩ < q) :
    ∃ s s', s < k ∧ s' < k' ∧ SeparatedAt I C s ∧ SeparatedAt I' C' s' ∧
      LowerEq I C I' C' s s' := by
  set c := C ⟨k - 1, by omega⟩ with hcdef
  have hc0 : 0 < c := hpos _
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = c := ⟨c.toNat, by omega⟩
  have hu0 : 0 < u := by omega
  have huq : u < q := by omega
  -- the column `c` of `F` has coefficient, hence `F'` has a column `c`
  have h1 : (srcR I C).coeff u ≠ 0 :=
    (srcR_coeff_ne_zero_iff hI hC hle hpos hu0).mpr ⟨⟨k - 1, by omega⟩, by rw [hu]⟩
  have h2 : (srcR I' C').coeff u ≠ 0 := by rw [← hT u huq]; exact h1
  obtain ⟨j', hj'⟩ := (srcR_coeff_ne_zero_iff hI' hC' hle' hpos' hu0).mp h2
  have hcl : ∀ t : ℕ, ∀ (h1 : k + t < n) (h2 : k' + t < n'),
      C ⟨k + t, h1⟩ = C' ⟨k' + t, h2⟩ := fun t h1 h2 => (hl.2 t h1 h2).2
  have hlow_lt : ∀ t : ℕ, ∀ h1 : k + t < n, C ⟨k + t, h1⟩ < c := fun t h1 => by
    have := cut ⟨k + t, h1⟩ ⟨k - 1, by omega⟩ (by change k - 1 < k; omega) (by change k ≤ k + t; omega)
    have := hle ⟨k + t, h1⟩
    omega
  have hj'k : j'.val < k' := by
    by_contra hnot
    obtain ⟨t, ht⟩ : ∃ t, j'.val = k' + t := ⟨j'.val - k', by omega⟩
    have h1' : k + t < n := by have := hl.1; have := j'.isLt; omega
    have e : j' = ⟨k' + t, by omega⟩ := Fin.ext ht
    rw [e] at hj'
    have := hcl t h1' (by omega)
    have := hlow_lt t h1'
    omega
  have hk'0 : 0 < k' := by omega
  -- the lowest column of `F'` above the cut is `c`
  have hc'le : C' ⟨k' - 1, by omega⟩ ≤ c := by
    have := hC'.antitone (show j' ≤ ⟨k' - 1, by omega⟩ from Fin.mk_le_mk.mpr (by
      have := j'.isLt; change j'.val ≤ k' - 1; omega))
    rw [hj'] at this
    simp only [hu] at this
    exact this
  have hceq : C' ⟨k' - 1, by omega⟩ = c := by
    by_contra hne
    have hlt : C' ⟨k' - 1, by omega⟩ < c := lt_of_le_of_ne hc'le hne
    have hp0 := hpos' ⟨k' - 1, by omega⟩
    obtain ⟨u2, hu2⟩ : ∃ u2 : ℕ, (u2 : ℤ) = C' ⟨k' - 1, by omega⟩ := ⟨_, (Int.toNat_of_nonneg hp0.le)⟩
    have hu20 : 0 < u2 := by omega
    have hu2q : u2 < q := by omega
    have h3 : (srcR I' C').coeff u2 ≠ 0 :=
      (srcR_coeff_ne_zero_iff hI' hC' hle' hpos' hu20).mpr ⟨⟨k' - 1, by omega⟩, hu2.symm⟩
    have h4 : (srcR I C).coeff u2 ≠ 0 := by rw [hT u2 hu2q]; exact h3
    obtain ⟨j2, hj2⟩ := (srcR_coeff_ne_zero_iff hI hC hle hpos hu20).mp h4
    by_cases hj2k : j2.val < k
    · have := hC.antitone (show j2 ≤ ⟨k - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      rw [hj2] at this
      omega
    · obtain ⟨t, ht⟩ : ∃ t, j2.val = k + t := ⟨j2.val - k, by omega⟩
      have h1' : k + t < n := by have := j2.isLt; omega
      have h2' : k' + t < n' := by have := hl.1; have := j2.isLt; omega
      have e : j2 = ⟨k + t, h1'⟩ := Fin.ext ht
      rw [e] at hj2
      have h5 := hcl t h1' h2'
      have h6 : C' ⟨k' + t, h2'⟩ = C' ⟨k' - 1, by omega⟩ := by rw [← h5, hj2, hu2]
      have h7 := hC'.injective h6
      have := congrArg Fin.val h7
      simp only at this
      omega
  obtain ⟨p, hp⟩ := exists_block hI hC hk hkn cut
  obtain ⟨p', hp'⟩ := exists_block hI' hC' hk'0 hkn' cut'
  have hcoef0 : (srcR I C).coeff u = (srcR I' C').coeff u := hT u huq
  have hlcl := hl
  clear_value c
  obtain ⟨b, hb⟩ : ∃ b, k = p + (b + 1) := ⟨k - p - 1, by have := hp.lt; omega⟩
  obtain ⟨b', hb'⟩ : ∃ b', k' = p' + (b' + 1) := ⟨k' - p' - 1, by have := hp'.lt; omega⟩
  obtain ⟨m, hm⟩ : ∃ m, n = p + (m + (b + 1)) := ⟨n - k, by omega⟩
  have hm' : n' = p' + (m + (b' + 1)) := by have := hl.1; omega
  subst hb hb' hm hm'
  have hcc : C ⟨p + b, by omega⟩ = c := by
    rw [hcdef]; exact congrArg C (Fin.ext (by simp only; omega))
  have hcc' : C' ⟨p' + b', by omega⟩ = c := by
    rw [← hceq]; exact congrArg C' (Fin.ext (by simp only; omega))
  obtain ⟨hbb, hent⟩ := step_core hI hC hle hpos hp hI' hC' hle' hpos' hp'
    (fun t => hl.2 t.val (by have := t.isLt; omega) (by have := t.isLt; omega))
    (hcc.trans hcc'.symm)
    (by rw [hcc, hcc', ← hu, Int.toNat_natCast]; exact hcoef0)
  subst hbb
  refine ⟨p, p', by omega, by omega, hp.sep_top, hp'.sep_top, by omega, fun j hj hj' => ?_⟩
  by_cases hjb : j < b + 1
  · exact hent j hjb hjb
  · obtain ⟨t, ht⟩ : ∃ t, j = (b + 1) + t := ⟨j - (b + 1), by omega⟩
    have ht' : t < m := by omega
    have := hl.2 t (by omega) (by omega)
    have e : (⟨p + j, hj⟩ : Fin (p + (m + (b + 1)))) = ⟨p + (b + 1) + t, by omega⟩ :=
      Fin.ext (by simp only; omega)
    have e' : (⟨p' + j, hj'⟩ : Fin (p' + (m + (b + 1)))) = ⟨p' + (b + 1) + t, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [e, e']
    exact this

theorem LowerEq.symm {n n' : ℕ} {I C : Fin n → ℤ} {I' C' : Fin n' → ℤ} {k k' : ℕ}
    (h : LowerEq I C I' C' k k') : LowerEq I' C' I C k' k :=
  ⟨h.1.symm, fun j hj' hj => ⟨(h.2 j hj hj').1.symm, (h.2 j hj hj').2.symm⟩⟩

/-- **The head decoder for weak coframes.**  If the lower coframes of two weak forests agree in
every degree below `q`, there are cuts after which the two forests agree literally on the whole
lower part, and the next block above the cut starts at a column at least `q`, in both. -/
theorem head_decoder_lists {n n' : ℕ} {I C : Fin n → ℤ} {I' C' : Fin n' → ℤ}
    (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
    (hI' : StrictAnti I') (hC' : StrictAnti C') (hle' : ∀ i, C' i ≤ I' i) (hpos' : ∀ j, 0 < C' j)
    {q : ℕ} (hT : TruncEq q (srcR I C) (srcR I' C')) :
    ∃ (k k' : ℕ) (hkn : k ≤ n) (hkn' : k' ≤ n'), SeparatedAt I C k ∧ SeparatedAt I' C' k' ∧
      LowerEq I C I' C' k k' ∧ (∀ hk : 0 < k, (q : ℤ) ≤ C ⟨k - 1, by omega⟩) ∧
        (∀ hk' : 0 < k', (q : ℤ) ≤ C' ⟨k' - 1, by omega⟩) := by
  have key : ∀ N : ℕ, ∀ k k' : ℕ, k + k' ≤ N → k ≤ n → k' ≤ n' → SeparatedAt I C k →
      SeparatedAt I' C' k' → LowerEq I C I' C' k k' →
      ∃ (k k' : ℕ) (hkn : k ≤ n) (hkn' : k' ≤ n'), SeparatedAt I C k ∧ SeparatedAt I' C' k' ∧
        LowerEq I C I' C' k k' ∧ (∀ hk : 0 < k, (q : ℤ) ≤ C ⟨k - 1, by omega⟩) ∧
          (∀ hk' : 0 < k', (q : ℤ) ≤ C' ⟨k' - 1, by omega⟩) := by
    intro N
    induction N with
    | zero =>
      intro k k' hN hk hk' cut cut' hl
      exact ⟨k, k', hk, hk', cut, cut', hl, fun h => by omega, fun h => by omega⟩
    | succ N ih =>
      intro k k' hN hk hk' cut cut' hl
      by_cases hA : ∃ hk0 : 0 < k, C ⟨k - 1, by omega⟩ < q
      · obtain ⟨hk0, hq⟩ := hA
        obtain ⟨s, s', hs, hs', hsep, hsep', hl'⟩ :=
          decoder_step hI hC hle hpos hI' hC' hle' hpos' hT hk0 hk hk' cut cut' hl hq
        exact ih s s' (by omega) (by omega) (by omega) hsep hsep' hl'
      · by_cases hB : ∃ hk0 : 0 < k', C' ⟨k' - 1, by omega⟩ < q
        · obtain ⟨hk0, hq⟩ := hB
          obtain ⟨s', s, hs', hs, hsep', hsep, hl'⟩ :=
            decoder_step hI' hC' hle' hpos' hI hC hle hpos (fun t ht => (hT t ht).symm) hk0 hk'
              hk cut' cut hl.symm hq
          exact ih s s' (by omega) (by omega) (by omega) hsep hsep' hl'.symm
        · refine ⟨k, k', hk, hk', cut, cut', hl, fun h => ?_, fun h => ?_⟩
          · by_contra hlt
            exact hA ⟨h, by omega⟩
          · by_contra hlt
            exact hB ⟨h, by omega⟩
  refine key (n + n') n n' (by omega) le_rfl le_rfl ?_ ?_ ⟨by omega, fun j hj => by omega⟩
  · intro i j _ hi; exact absurd i.isLt (by omega)
  · intro i j _ hi; exact absurd i.isLt (by omega)

/-- Literally equal lower parts have the same lower coframe below the lowest column above. -/
theorem srcR_tail_eq {n n' : ℕ} {I C : Fin n → ℤ} {I' C' : Fin n' → ℤ} {k k' : ℕ} (hk : k ≤ n)
    (hk' : k' ≤ n') (hl : LowerEq I C I' C' k k') :
    srcR (I ∘ tailIdx n k hk) (C ∘ tailIdx n k hk) =
      srcR (I' ∘ tailIdx n' k' hk') (C' ∘ tailIdx n' k' hk') := by
  have hl1 := hl.1
  refine srcR_congr_fin hl.1 (fun i => ?_) (fun i => ?_)
  · have := (hl.2 i.val (by have := i.isLt; omega) (by have := i.isLt; omega)).1
    simp only [Function.comp_apply, tailIdx, Fin.val_cast]
    rw [show (⟨(i : ℕ) + k, _⟩ : Fin n) = ⟨k + i, by have := i.isLt; omega⟩ from Fin.ext (by simp only; omega),
      show (⟨(i : ℕ) + k', _⟩ : Fin n') = ⟨k' + i, by have := i.isLt; omega⟩ from
        Fin.ext (by simp only; omega)]
    exact this
  · have := (hl.2 i.val (by have := i.isLt; omega) (by have := i.isLt; omega)).2
    simp only [Function.comp_apply, tailIdx, Fin.val_cast]
    rw [show (⟨(i : ℕ) + k, _⟩ : Fin n) = ⟨k + i, by have := i.isLt; omega⟩ from Fin.ext (by simp only; omega),
      show (⟨(i : ℕ) + k', _⟩ : Fin n') = ⟨k' + i, by have := i.isLt; omega⟩ from
        Fin.ext (by simp only; omega)]
    exact this

/-- **`hi:head-decoder`.**  Two weak forests whose lower coframes agree in every degree below
`q > 0` agree literally on a complete lower part: cuts `k`, `k'` with the lower parts equal and
the next block above each cut starting at a column at least `q`.  Every complete canonical block
starting below `q`, including one that ends beyond `q`, lies in the common lower part.  A first
difference of the coframes at degree `q` is a block starting at `q` just above the common complete
forest, in one of the two. -/
theorem head_decoder {n n' : ℕ} {I C : Fin n → ℤ} {I' C' : Fin n' → ℤ}
    (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
    (hI' : StrictAnti I') (hC' : StrictAnti C') (hle' : ∀ i, C' i ≤ I' i) (hpos' : ∀ j, 0 < C' j)
    {q : ℕ} (hq : 0 < q) (hT : TruncEq q (srcR I C) (srcR I' C')) :
    ∃ (k k' : ℕ) (hkn : k ≤ n) (hkn' : k' ≤ n'), SeparatedAt I C k ∧ SeparatedAt I' C' k' ∧
      LowerEq I C I' C' k k' ∧ (∀ hk : 0 < k, (q : ℤ) ≤ C ⟨k - 1, by omega⟩) ∧
        (∀ hk' : 0 < k', (q : ℤ) ≤ C' ⟨k' - 1, by omega⟩) ∧
        ((srcR I C).coeff q ≠ (srcR I' C').coeff q →
          (∃ hk : 0 < k, C ⟨k - 1, by omega⟩ = q) ∨ ∃ hk' : 0 < k', C' ⟨k' - 1, by omega⟩ = q) := by
  obtain ⟨k, k', hkn, hkn', cut, cut', hl, hge, hge'⟩ :=
    head_decoder_lists hI hC hle hpos hI' hC' hle' hpos' hT
  refine ⟨k, k', hkn, hkn', cut, cut', hl, hge, hge', fun hne => ?_⟩
  by_contra hnot
  push_neg at hnot
  obtain ⟨hnotF, hnotF'⟩ := hnot
  apply hne
  have hcutF : ∀ j : Fin n, C j ≤ (q : ℤ) → k ≤ (j : ℕ) := by
    intro j hj
    by_contra hjk
    have hk0 : 0 < k := by have := j.isLt; omega
    have h1 := hC.antitone (show j ≤ ⟨k - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    have h2 := hge hk0
    exact hnotF hk0 (by omega)
  have hcutF' : ∀ j : Fin n', C' j ≤ (q : ℤ) → k' ≤ (j : ℕ) := by
    intro j hj
    by_contra hjk
    have hk0 : 0 < k' := by have := j.isLt; omega
    have h1 := hC'.antitone (show j ≤ ⟨k' - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    have h2 := hge' hk0
    exact hnotF' hk0 (by omega)
  rw [srcR_coeff_tail hI hC hle hpos hkn cut hcutF (le_refl _),
    srcR_coeff_tail hI' hC' hle' hpos' hkn' cut' hcutF' (le_refl _), srcR_tail_eq hkn hkn' hl]

/-- **Every complete canonical block starting below `q` is literal in its absolute position**, 
including a block that ends beyond `q`: a block `[s, e]` of one forest with lowest column below
`q` is the same block, at the same positions, in the other forest. -/
theorem head_decoder_block {n n' : ℕ} {I C : Fin n → ℤ} {I' C' : Fin n' → ℤ}
    (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
    (hI' : StrictAnti I') (hC' : StrictAnti C') (hle' : ∀ i, C' i ≤ I' i) (hpos' : ∀ j, 0 < C' j)
    {q : ℕ} (hq : 0 < q) (hT : TruncEq q (srcR I C) (srcR I' C')) {s e : Fin n}
    (hb : IsBlock I C s e) (hCe : C e < q) :
    ∃ s' e' : Fin n', IsBlock I' C' s' e' ∧ (e' : ℕ) - s' = (e : ℕ) - s ∧
      ∀ (j : ℕ) (hj : (s : ℕ) + j < n) (hj' : (s' : ℕ) + j < n'), j ≤ (e : ℕ) - s →
        I ⟨s + j, hj⟩ = I' ⟨s' + j, hj'⟩ ∧ C ⟨s + j, hj⟩ = C' ⟨s' + j, hj'⟩ := by
  obtain ⟨k, k', hkn, hkn', cut, cut', hl, hge, hge', -⟩ := head_decoder hI hC hle hpos hI' hC'
    hle' hpos' hq hT
  have hl1 := hl.1
  have hek : k ≤ (e : ℕ) := by
    by_contra hlt
    have hk0 : 0 < k := by omega
    have h1 := hC.antitone (show e ≤ ⟨k - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    have := hge hk0
    omega
  have hsk : k ≤ (s : ℕ) := by
    by_contra hlt
    have := hb.linked (k - 1) (by omega) (by omega) (by omega)
    have h2 := cut ⟨k, by omega⟩ ⟨k - 1, by omega⟩ (by change k - 1 < k; omega) (by change k ≤ k; omega)
    have e1 : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by simp only; omega)
    rw [e1] at this
    omega
  -- the translated indices
  have hs'n : (s : ℕ) - k + k' < n' := by have := s.isLt; omega
  have he'n : (e : ℕ) - k + k' < n' := by have := e.isLt; omega
  refine ⟨⟨(s : ℕ) - k + k', hs'n⟩, ⟨(e : ℕ) - k + k', he'n⟩, ?_, ?_, ?_⟩
  · -- the block structure transfers
    have hb' : ∀ (j : ℕ) (hj : j < n'), k' ≤ j → ∃ hj1 : j - k' + k < n,
        I' ⟨j, hj⟩ = I ⟨j - k' + k, hj1⟩ ∧ C' ⟨j, hj⟩ = C ⟨j - k' + k, hj1⟩ := by
      intro j hj hjk
      have hj1 : j - k' + k < n := by omega
      refine ⟨hj1, ?_⟩
      have := hl.2 (j - k') (by omega) (by omega)
      have e1 : (⟨k' + (j - k'), by omega⟩ : Fin n') = ⟨j, hj⟩ := Fin.ext (by simp only; omega)
      have e2 : (⟨k + (j - k'), by omega⟩ : Fin n) = ⟨j - k' + k, hj1⟩ :=
        Fin.ext (by simp only; omega)
      rw [e1, e2] at this
      exact ⟨this.1.symm, this.2.symm⟩
    refine ⟨by have := hb.le; change (s : ℕ) - k + k' ≤ (e : ℕ) - k + k'; omega, ?_, ?_, ?_⟩
    · intro i j hj hi
      change (j : ℕ) < (s : ℕ) - k + k' at hj
      change (s : ℕ) - k + k' ≤ (i : ℕ) at hi
      by_cases hjk : (j : ℕ) < k'
      · exact cut' i j hjk (by omega)
      · obtain ⟨hj1, ej1, ej2⟩ := hb' j j.isLt (by omega)
        obtain ⟨hi1, ei1, ei2⟩ := hb' i i.isLt (by omega)
        rw [ei1, ej2]
        exact hb.top ⟨i - k' + k, hi1⟩ ⟨j - k' + k, hj1⟩ (by change (j : ℕ) - k' + k < s; omega)
          (by change (s : ℕ) ≤ (i : ℕ) - k' + k; omega)
    · intro i j hj hi
      change (j : ℕ) < (e : ℕ) - k + k' + 1 at hj
      change (e : ℕ) - k + k' + 1 ≤ (i : ℕ) at hi
      by_cases hjk : (j : ℕ) < k'
      · exact cut' i j hjk (by omega)
      · obtain ⟨hj1, ej1, ej2⟩ := hb' j j.isLt (by omega)
        obtain ⟨hi1, ei1, ei2⟩ := hb' i i.isLt (by omega)
        rw [ei1, ej2]
        exact hb.bot ⟨i - k' + k, hi1⟩ ⟨j - k' + k, hj1⟩
          (by change (j : ℕ) - k' + k < (e : ℕ) + 1; omega)
          (by change (e : ℕ) + 1 ≤ (i : ℕ) - k' + k; omega)
    · intro k0 hk0 hsk0 hke0
      change (s : ℕ) - k + k' ≤ k0 at hsk0
      change k0 < (e : ℕ) - k + k' at hke0
      obtain ⟨hj1, ej1, ej2⟩ := hb' k0 (by omega) (by omega)
      obtain ⟨hi1, ei1, ei2⟩ := hb' (k0 + 1) hk0 (by omega)
      have := hb.linked (k0 - k' + k) (by omega) (by omega) (by omega)
      have e3 : (⟨k0 - k' + k + 1, by omega⟩ : Fin n) = ⟨k0 + 1 - k' + k, hi1⟩ :=
        Fin.ext (by simp only; omega)
      rw [e3] at this
      rw [ei1, ej2]
      exact this
  · change (e : ℕ) - k + k' - ((s : ℕ) - k + k') = (e : ℕ) - s
    omega
  · intro j hj hj' hje
    have := hl.2 ((s : ℕ) - k + j) (by omega) (by omega)
    have e1 : (⟨k + ((s : ℕ) - k + j), by omega⟩ : Fin n) = ⟨s + j, hj⟩ := Fin.ext (by simp only; omega)
    have e2 : (⟨k' + ((s : ℕ) - k + j), by omega⟩ : Fin n') = ⟨(s : ℕ) - k + k' + j, hj'⟩ :=
      Fin.ext (by simp only; omega)
    rw [e1, e2] at this
    exact this

end SkewRestorationBash
