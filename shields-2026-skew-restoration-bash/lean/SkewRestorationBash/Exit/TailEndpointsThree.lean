/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TailThreeMain
import SkewRestorationBash.Exit.SingleFaithfulDiagram
import SkewRestorationBash.SelfRotation

/-!
# `hi:tail-endpoints` at `a = C + 3`

Under the tail-block form at `a = C + 3`, equal wholes, a literal common tail, equal row counts
and equal weights, if a prime `g` divides the determinant of the tail but divides neither prefix
determinant, then the parents are literal.

The prefix coframes agree below `s = a - 2`, so the flags agree below `s`.  The rank and the weight
fix the flags at `s` and `s + 1` (`prefix_flags`) unless one scalar unit is shifted between the two
positions; the shifted unit contradicts the prime (`shift_contradiction`).
-/

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing Polynomial

/-- The sum over a list splits into its first `m` entries and the tail entries. -/
theorem sum_split_tail {r m : ℕ} (f : Fin r → ℤ) (hm : m ≤ r) :
    ∑ i, f i = ∑ i : Fin m, f ⟨i, lt_of_lt_of_le i.isLt hm⟩ + ∑ k : Fin (r - m), f (tailIdx r m hm k) := by
  let F : ℕ → ℤ := fun n => if h : n < r then f ⟨n, h⟩ else 0
  have h1 : ∑ i, f i = ∑ n ∈ Finset.range r, F n := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [F]
  have h2 : ∑ i : Fin m, f ⟨i, lt_of_lt_of_le i.isLt hm⟩ = ∑ n ∈ Finset.range m, F n := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [F, lt_of_lt_of_le i.isLt hm]
  have h3 : ∑ k : Fin (r - m), f (tailIdx r m hm k) = ∑ n ∈ Finset.range (r - m), F (m + n) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : m + k.val < r := by have := k.isLt; omega
    simp only [F, dif_pos this, tailIdx]
    congr 1
    ext; simp [add_comm]
  rw [h1, h2, h3, ← Finset.sum_range_add F m (r - m), Nat.add_sub_cancel' hm]

/-- The labels of two prefix forests whose lower coframes agree below `T` agree below `T`, as
integers. -/
theorem prefix_labels_below {p p' : ℕ} {Ip Cp : Fin p → ℤ} {Ip' Cp' : Fin p' → ℤ}
    (hIa : StrictAnti Ip) (hCa : StrictAnti Cp) (hlea : ∀ i, Cp i ≤ Ip i) (hposa : ∀ j, 0 < Cp j)
    (hIb : StrictAnti Ip') (hCb : StrictAnti Cp') (hleb : ∀ i, Cp' i ≤ Ip' i)
    (hposb : ∀ j, 0 < Cp' j) {T : ℕ} (hT : TruncEq T (srcR Ip Cp) (srcR Ip' Cp')) (u : ℤ)
    (hu : u < T) :
    ((∃ i, Ip i = u) ↔ ∃ i, Ip' i = u) ∧ ((∃ j, Cp j = u) ↔ ∃ j, Cp' j = u) := by
  by_cases hu0 : 0 < u
  · obtain ⟨u', rfl⟩ : ∃ u' : ℕ, (u' : ℤ) = u := ⟨u.toNat, by omega⟩
    have := labels_eq_of_truncEq hIa hCa hlea hposa hIb hCb hleb hposb hT (u := u')
      (by exact_mod_cast hu0) (by exact_mod_cast hu)
    exact ⟨this.2, this.1⟩
  · constructor
    · constructor
      · rintro ⟨i, hi⟩; have := hposa i; have := hlea i; omega
      · rintro ⟨i, hi⟩; have := hposb i; have := hleb i; omega
    · constructor
      · rintro ⟨i, hi⟩; have := hposa i; omega
      · rintro ⟨i, hi⟩; have := hposb i; omega


/-- The first prefix entry of a decreasing list is the greatest prefix entry. -/
theorem top_prefix_eq {r m : ℕ} {f : Fin r → ℤ} (hf : StrictAnti f) (hle : m ≤ r) (hm : m < r)
    {v : ℤ} (hmem : ∃ i : Fin (r - m), f (tailIdx r m hle i) = v)
    (hbound : ∀ i : Fin (r - m), f (tailIdx r m hle i) ≤ v) : f ⟨m, hm⟩ = v := by
  obtain ⟨i, hi⟩ := hmem
  have h1 : f (tailIdx r m hle i) ≤ f ⟨m, hm⟩ :=
    hf.antitone (by simp only [tailIdx, Fin.mk_le_mk]; omega)
  have h2 := hbound ⟨0, by omega⟩
  have h3 : f (tailIdx r m hle ⟨0, by omega⟩) = f ⟨m, hm⟩ := by
    congr 1
    exact Fin.ext (by simp only [tailIdx]; omega)
  omega

/-- Every index from `m` on is a tail-index of the prefix. -/
theorem exists_tailIdx {r m : ℕ} (hle : m ≤ r) (i : Fin r) (hi : m ≤ (i : ℕ)) :
    ∃ k : Fin (r - m), tailIdx r m hle k = i :=
  ⟨⟨i - m, by have := i.isLt; omega⟩, Fin.ext (by simp only [tailIdx]; omega)⟩

/-- **The shifted unit is impossible, in terms of the flags.** -/
theorem shift_of_flags {r m Cc : ℕ} {N : ℤ} {a : ℕ} {IA CA IB CB : Fin r → ℤ} {g : Lambda}
    (hA : TailBlock N a IA CA m) (hB : TailBlock N a IB CB m)
    (hsame : SameTail m IA CA IB CB) (hCa : (a : ℤ) + Cc = N) (ha : a = Cc + 3)
    (hF : srcF IA CA N = srcF IB CB N) (hg : Prime g)
    (hgT : g ∣ (jtMatrix (fun i : Fin m => IA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩)
      (fun i : Fin m => CA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩)).det)
    (hgP : ¬ g ∣ (jtMatrix (IA ∘ tailIdx r m hA.m_le) (CA ∘ tailIdx r m hA.m_le)).det)
    (e1 : ∃ i, (IA ∘ tailIdx r m hA.m_le) i = (Cc : ℤ) + 1)
    (e2 : ∃ i, (CA ∘ tailIdx r m hA.m_le) i = (Cc : ℤ) + 1)
    (e3 : ¬ ∃ i, (IA ∘ tailIdx r m hA.m_le) i = (Cc : ℤ) + 1 + 1)
    (e4 : ¬ ∃ i, (CA ∘ tailIdx r m hA.m_le) i = (Cc : ℤ) + 1 + 1)
    (e5 : ¬ ∃ i, (IB ∘ tailIdx r m hA.m_le) i = (Cc : ℤ) + 1)
    (e6 : ¬ ∃ i, (CB ∘ tailIdx r m hA.m_le) i = (Cc : ℤ) + 1)
    (e7 : ∃ i, (IB ∘ tailIdx r m hA.m_le) i = (Cc : ℤ) + 1 + 1)
    (e8 : ∃ i, (CB ∘ tailIdx r m hA.m_le) i = (Cc : ℤ) + 1 + 1) : False := by
  have haZ : (a : ℤ) = Cc + 3 := by exact_mod_cast ha
  have hm : m < r := by
    obtain ⟨i0, -⟩ := e1
    have := i0.isLt
    omega
  have hAI : IA ⟨m, hm⟩ = (Cc : ℤ) + 1 := by
    refine top_prefix_eq hA.anti_I hA.m_le hm e1 (fun i => ?_)
    have h1 := hA.pre_rows (tailIdx r m hA.m_le i) (by simp [tailIdx])
    have h2 : (IA ∘ tailIdx r m hA.m_le) i ≠ (Cc : ℤ) + 1 + 1 := fun h => e3 ⟨i, h⟩
    simp only [Function.comp_apply] at h2 ⊢
    omega
  have hAC : CA ⟨m, hm⟩ = (Cc : ℤ) + 1 := by
    refine top_prefix_eq hA.anti_C hA.m_le hm e2 (fun i => ?_)
    have h1 := hA.pre_cols (tailIdx r m hA.m_le i) (by simp [tailIdx])
    have h2 : (CA ∘ tailIdx r m hA.m_le) i ≠ (Cc : ℤ) + 1 + 1 := fun h => e4 ⟨i, h⟩
    simp only [Function.comp_apply] at h2 ⊢
    omega
  have hBI : IB ⟨m, hm⟩ = (Cc : ℤ) + 1 + 1 := by
    refine top_prefix_eq hB.anti_I hB.m_le hm e7 (fun i => ?_)
    have h1 := hB.pre_rows (tailIdx r m hB.m_le i) (by simp [tailIdx])
    change IB (tailIdx r m hB.m_le i) ≤ _
    omega
  have hBC : CB ⟨m, hm⟩ = (Cc : ℤ) + 1 + 1 := by
    refine top_prefix_eq hB.anti_C hB.m_le hm e8 (fun i => ?_)
    have h1 := hB.pre_cols (tailIdx r m hB.m_le i) (by simp [tailIdx])
    change CB (tailIdx r m hB.m_le i) ≤ _
    omega
  refine shift_contradiction hA hB hsame hCa ha hF hm hAI hAC ?_ ?_ (by rw [hBI]; ring)
    (by rw [hBC]; ring) hg hgT hgP
  · intro i hi
    by_cases him : (i : ℕ) < m
    · have := hA.tail_rows i him
      omega
    · obtain ⟨k, hk⟩ := exists_tailIdx hA.m_le i (by omega)
      exfalso
      apply e3
      refine ⟨k, ?_⟩
      change IA (tailIdx r m hA.m_le k) = _
      rw [hk]
      omega
  · intro j hj
    by_cases him : (j : ℕ) < m
    · have := hB.tail_cols j him
      omega
    · obtain ⟨k, hk⟩ := exists_tailIdx hA.m_le j (by omega)
      apply e6
      refine ⟨k, ?_⟩
      change CB (tailIdx r m hA.m_le k) = _
      rw [hk]
      exact hj


/-- **`hi:tail-endpoints`, the case `a = C + 3`.**  Under the tail-block form with equal wholes, a
literal common tail, equal row counts and equal weights, if a prime `g` divides the determinant of
the tail but neither prefix determinant, the parents are literal. -/
theorem tail_endpoints_three {r m Cc : ℕ} {N : ℤ} {a : ℕ} {IA CA IB CB : Fin r → ℤ} {g : Lambda}
    (hA : TailBlock N a IA CA m) (hB : TailBlock N a IB CB m)
    (hsame : SameTail m IA CA IB CB) (hCa : (a : ℤ) + Cc = N) (ha : a = Cc + 3)
    (hF : srcF IA CA N = srcF IB CB N)
    (hw : ∑ i, IA i - ∑ i, CA i = ∑ i, IB i - ∑ i, CB i) (hg : Prime g)
    (hgT : g ∣ (jtMatrix (fun i : Fin m => IA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩)
      (fun i : Fin m => CA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩)).det)
    (hgPA : ¬ g ∣ (jtMatrix (IA ∘ tailIdx r m hA.m_le) (CA ∘ tailIdx r m hA.m_le)).det)
    (hgPB : ¬ g ∣ (jtMatrix (IB ∘ tailIdx r m hA.m_le) (CB ∘ tailIdx r m hA.m_le)).det) :
    IA = IB ∧ CA = CB := by
  have haZ : (a : ℤ) = Cc + 3 := by exact_mod_cast ha
  have ha1 : 1 ≤ a := by omega
  have hT := tail_srcR_truncEq hA hB hsame hCa hF ha1
  have hpA := tail_srcR_prefix_truncEq hA ha1
  have hpB := tail_srcR_prefix_truncEq hB ha1
  have hpre : TruncEq (Cc + 1) (srcR (IA ∘ tailIdx r m hA.m_le) (CA ∘ tailIdx r m hA.m_le))
      (srcR (IB ∘ tailIdx r m hA.m_le) (CB ∘ tailIdx r m hA.m_le)) := fun t ht =>
    ((hpA t (by omega)).symm.trans (hT t ht)).trans (hpB t (by omega))
  have hIa : StrictAnti (IA ∘ tailIdx r m hA.m_le) :=
    hA.anti_I.comp_strictMono (tailIdx_strictMono _)
  have hCa' : StrictAnti (CA ∘ tailIdx r m hA.m_le) :=
    hA.anti_C.comp_strictMono (tailIdx_strictMono _)
  have hIb : StrictAnti (IB ∘ tailIdx r m hA.m_le) :=
    hB.anti_I.comp_strictMono (tailIdx_strictMono _)
  have hCb : StrictAnti (CB ∘ tailIdx r m hA.m_le) :=
    hB.anti_C.comp_strictMono (tailIdx_strictMono _)
  have hlow := fun (u : ℤ) (hu : u < (Cc : ℤ) + 1) =>
    prefix_labels_below hIa hCa' (fun i => hA.le _) (fun j => hA.pos _) hIb hCb
      (fun i => hB.le _) (fun j => hB.pos _) hpre u (by push_cast; exact hu)
  -- bounds on the prefix labels
  have bIa : ∀ i, (IA ∘ tailIdx r m hA.m_le) i ≤ (Cc : ℤ) + 1 + 1 := fun i => by
    have := hA.pre_rows (tailIdx r m hA.m_le i) (by simp [tailIdx])
    change IA (tailIdx r m hA.m_le i) ≤ _
    omega
  have bCa : ∀ i, (CA ∘ tailIdx r m hA.m_le) i ≤ (Cc : ℤ) + 1 + 1 := fun i => by
    have := hA.pre_cols (tailIdx r m hA.m_le i) (by simp [tailIdx])
    change CA (tailIdx r m hA.m_le i) ≤ _
    omega
  have bIb : ∀ i, (IB ∘ tailIdx r m hA.m_le) i ≤ (Cc : ℤ) + 1 + 1 := fun i => by
    have := hB.pre_rows (tailIdx r m hA.m_le i) (by simp [tailIdx])
    change IB (tailIdx r m hA.m_le i) ≤ _
    omega
  have bCb : ∀ i, (CB ∘ tailIdx r m hA.m_le) i ≤ (Cc : ℤ) + 1 + 1 := fun i => by
    have := hB.pre_cols (tailIdx r m hA.m_le i) (by simp [tailIdx])
    change CB (tailIdx r m hA.m_le i) ≤ _
    omega
  -- the weights of the prefixes agree
  have htI : ∑ i : Fin m, IA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩ =
      ∑ i : Fin m, IB ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩ :=
    Finset.sum_congr rfl fun i _ => (hsame i _ _ i.isLt).1
  have htC : ∑ i : Fin m, CA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩ =
      ∑ i : Fin m, CB ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩ :=
    Finset.sum_congr rfl fun i _ => (hsame i _ _ i.isLt).2
  have sIA := sum_split_tail IA hA.m_le
  have sCA := sum_split_tail CA hA.m_le
  have sIB := sum_split_tail IB hA.m_le
  have sCB := sum_split_tail CB hA.m_le
  have hwp : ∑ i, (IA ∘ tailIdx r m hA.m_le) i - ∑ i, (CA ∘ tailIdx r m hA.m_le) i =
      ∑ i, (IB ∘ tailIdx r m hA.m_le) i - ∑ i, (CB ∘ tailIdx r m hA.m_le) i := by
    simp only [Function.comp_apply]
    linarith
  rcases prefix_flags hIa hCa' hIb hCb (fun i => hA.le _) (fun i => hB.le _) bIa bCa bIb bCb
    (fun u hu => (hlow u hu).1) (fun u hu => (hlow u hu).2) hwp with hc | hc | hc
  · obtain ⟨hr, h⟩ := literal_of_prefix_labels hA hB hsame hIa hIb hCa' hCb
      (fun u => (hc u).1) (fun u => (hc u).2)
    exact ⟨funext fun i => by simpa using (h i).1, funext fun i => by simpa using (h i).2⟩
  · exfalso
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hc
    exact shift_of_flags hA hB hsame hCa ha hF hg hgT hgPA e1 e2 e3 e4 e5 e6 e7 e8
  · exfalso
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hc
    have hgTB : g ∣ (jtMatrix (fun i : Fin m => IB ⟨i, lt_of_lt_of_le i.isLt hB.m_le⟩)
        (fun i : Fin m => CB ⟨i, lt_of_lt_of_le i.isLt hB.m_le⟩)).det := by
      have e : (fun i : Fin m => IB ⟨i, lt_of_lt_of_le i.isLt hB.m_le⟩) =
          fun i : Fin m => IA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩ :=
        funext fun i => ((hsame i _ _ i.isLt).1).symm
      have e' : (fun i : Fin m => CB ⟨i, lt_of_lt_of_le i.isLt hB.m_le⟩) =
          fun i : Fin m => CA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩ :=
        funext fun i => ((hsame i _ _ i.isLt).2).symm
      rw [e, e']
      exact hgT
    exact shift_of_flags (IA := IB) (CA := CB) (IB := IA) (CB := CA) hB hA
      (fun i hi hi' him => ⟨(hsame i hi' hi him).1.symm, (hsame i hi' hi him).2.symm⟩) hCa ha hF.symm
      hg hgTB hgPB e1 e2 e3 e4 e5 e6 e7 e8


/-- **Equal wholes have equal weights**, for strictly decreasing lists with `ζ ≤ ξ` and nonzero
determinant. -/
theorem weight_eq_of_det_eq {k k' : ℕ} {ξ ζ : Fin k → ℤ} {ξ' ζ' : Fin k' → ℤ}
    (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hle : ∀ i, ζ i ≤ ξ i)
    (hξ' : StrictAnti ξ') (hζ' : StrictAnti ζ') (hle' : ∀ i, ζ' i ≤ ξ' i)
    (h : (jtMatrix ξ ζ).det = (jtMatrix ξ' ζ').det) :
    ∑ i, ξ i - ∑ i, ζ i = ∑ i, ξ' i - ∑ i, ζ' i := by
  have h1 := det_jtMatrix_isWeightedHomogeneous_toNat ξ ζ hle
  have h2 := det_jtMatrix_isWeightedHomogeneous_toNat ξ' ζ' hle'
  rw [h] at h1
  have hne : (jtMatrix ξ' ζ').det ≠ 0 := SkewRibbonPeriod.jt_det_ne_zero hξ' hζ' hle'
  have := MvPolynomial.IsWeightedHomogeneous.inj_right hne h1 h2
  have n1 : 0 ≤ ∑ i, ξ i - ∑ i, ζ i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => by have := hle i; omega
  have n2 : 0 ≤ ∑ i, ξ' i - ∑ i, ζ' i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => by have := hle' i; omega
  omega


/-- **`hi:tail-endpoints` for actual whole-equal connected parents, `a = C + 3`.**  The profile
form of `tail_endpoints_three`: the equal row counts are the common `r`, the equal weights follow
from the equal wholes. -/
theorem tail_endpoints_profiles_three {r m Cc : ℕ} {a : ℕ} {g : Lambda} (P P' : Profile r)
    (hwhole : P.schur = P'.schur) (hN : P.xi 0 = P'.xi 0)
    (h : TailBlock (P.xi 0) a (wholeProperRowFlags P) (wholeProperColFlags P) m)
    (h' : TailBlock (P.xi 0) a (wholeProperRowFlags P') (wholeProperColFlags P') m)
    (hsame : SameTail m (wholeProperRowFlags P) (wholeProperColFlags P)
      (wholeProperRowFlags P') (wholeProperColFlags P'))
    (hCa : (a : ℤ) + Cc = P.xi 0) (ha : a = Cc + 3) (hg : Prime g)
    (hgT : g ∣ (jtMatrix (fun i : Fin m => wholeProperRowFlags P ⟨i, lt_of_lt_of_le i.isLt h.m_le⟩)
      (fun i : Fin m => wholeProperColFlags P ⟨i, lt_of_lt_of_le i.isLt h.m_le⟩)).det)
    (hgPA : ¬ g ∣ (jtMatrix (wholeProperRowFlags P ∘ tailIdx r m h.m_le)
      (wholeProperColFlags P ∘ tailIdx r m h.m_le)).det)
    (hgPB : ¬ g ∣ (jtMatrix (wholeProperRowFlags P' ∘ tailIdx r m h.m_le)
      (wholeProperColFlags P' ∘ tailIdx r m h.m_le)).det) :
    wholeProperRowFlags P = wholeProperRowFlags P' ∧
      wholeProperColFlags P = wholeProperColFlags P' := by
  have hF := profileMonicWhole_eq_of_whole P P' hwhole hN
  rw [← hN] at hF
  have hdet : (jtMatrix P.xi P.zeta).det = (jtMatrix P'.xi P'.zeta).det := hwhole
  have hwt := weight_eq_of_det_eq P.xi_strictAnti P.zeta_strictAnti
    (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega) P'.xi_strictAnti
    P'.zeta_strictAnti (fun i => by have := P'.xi_sub_zeta i; have := P'.r_pos i; omega) hdet
  have x1 := Fin.sum_univ_succ P.xi
  have x2 := Fin.sum_univ_succ P'.xi
  have z1 := Fin.sum_univ_castSucc P.zeta
  have z2 := Fin.sum_univ_castSucc P'.zeta
  rw [P.zeta_last] at z1
  rw [P'.zeta_last] at z2
  have hw : ∑ i, wholeProperRowFlags P i - ∑ i, wholeProperColFlags P i =
      ∑ i, wholeProperRowFlags P' i - ∑ i, wholeProperColFlags P' i := by
    simp only [wholeProperRowFlags, wholeProperColFlags, Function.comp_apply]
    linarith
  exact tail_endpoints_three h h' hsame hCa ha hF hw hg hgT hgPA hgPB

/-- **`hi:tail-endpoints` for whole-equal parents, `a ≤ C + 2`.**  The row counts are not assumed
equal: they come from the equal wholes. -/
theorem tail_endpoints_profiles_whole {r r' m Cc : ℕ} {a : ℕ} (P : Profile r) (P' : Profile r')
    (hwhole : P.schur = P'.schur) (hN : P.xi 0 = P'.xi 0)
    (h : TailBlock (P.xi 0) a (wholeProperRowFlags P) (wholeProperColFlags P) m)
    (h' : TailBlock (P.xi 0) a (wholeProperRowFlags P') (wholeProperColFlags P') m)
    (hsame : SameTail m (wholeProperRowFlags P) (wholeProperColFlags P)
      (wholeProperRowFlags P') (wholeProperColFlags P'))
    (hCa : (a : ℤ) + Cc = P.xi 0) (ha : 1 ≤ a) (hCle : a ≤ Cc + 2) :
    ∃ hr : r = r', ∀ i, wholeProperRowFlags P i = wholeProperRowFlags P' (Fin.cast hr i) ∧
      wholeProperColFlags P i = wholeProperColFlags P' (Fin.cast hr i) := by
  have hrr : r = r' := Bridge.profile_r_eq_of_schur_eq P P' hwhole
  refine tail_endpoints_profiles P P' hwhole hN h h' hsame hCa ha ?_
  by_cases hle : a ≤ Cc + 1
  · exact Or.inl hle
  · exact Or.inr ⟨by omega, hrr⟩

/-- **`hi:tail-endpoints` for whole-equal parents, `a = C + 3`.**  The row counts come from the
equal wholes. -/
theorem tail_endpoints_profiles_three_whole {r r' m Cc : ℕ} {a : ℕ} {g : Lambda}
    (P : Profile r) (P' : Profile r')
    (hwhole : P.schur = P'.schur) (hN : P.xi 0 = P'.xi 0)
    (h : TailBlock (P.xi 0) a (wholeProperRowFlags P) (wholeProperColFlags P) m)
    (h' : TailBlock (P.xi 0) a (wholeProperRowFlags P') (wholeProperColFlags P') m)
    (hsame : SameTail m (wholeProperRowFlags P) (wholeProperColFlags P)
      (wholeProperRowFlags P') (wholeProperColFlags P'))
    (hCa : (a : ℤ) + Cc = P.xi 0) (ha : a = Cc + 3) (hg : Prime g)
    (hgT : g ∣ (jtMatrix (fun i : Fin m => wholeProperRowFlags P ⟨i, lt_of_lt_of_le i.isLt h.m_le⟩)
      (fun i : Fin m => wholeProperColFlags P ⟨i, lt_of_lt_of_le i.isLt h.m_le⟩)).det)
    (hgPA : ¬ g ∣ (jtMatrix (wholeProperRowFlags P ∘ tailIdx r m h.m_le)
      (wholeProperColFlags P ∘ tailIdx r m h.m_le)).det)
    (hgPB : ¬ g ∣ (jtMatrix (wholeProperRowFlags P' ∘ tailIdx r' m h'.m_le)
      (wholeProperColFlags P' ∘ tailIdx r' m h'.m_le)).det) :
    ∃ hr : r = r', ∀ i, wholeProperRowFlags P i = wholeProperRowFlags P' (Fin.cast hr i) ∧
      wholeProperColFlags P i = wholeProperColFlags P' (Fin.cast hr i) := by
  have hrr : r = r' := Bridge.profile_r_eq_of_schur_eq P P' hwhole
  subst hrr
  obtain ⟨e1, e2⟩ := tail_endpoints_profiles_three P P' hwhole hN h h' hsame hCa ha hg hgT hgPA hgPB
  exact ⟨rfl, fun i => ⟨by simp [e1], by simp [e2]⟩⟩

end SkewRestorationBash
