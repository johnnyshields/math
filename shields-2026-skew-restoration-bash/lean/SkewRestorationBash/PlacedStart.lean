/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedProductNative

/-!
# A placed segment is an interior block, and its least column is a native birth start

Let `P` be a profile with a placed segment: a strictly increasing map `f` from the indices of a
component profile `PU` onto the indices whose columns lie in `[q, q + B]`, carrying the rows and
columns of `PU` onto those of `P` shifted by `q`, with square cuts before `q` and before
`q + B + 1`.  Then the segment is one interior block of `P`, whose Jacobi--Trudi determinant is the
Schur function of `PU`, and if the selected prime is that Schur function the least column `q` of the
segment is in the list of native birth starts.

Sorry-free.
-/

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

section Blocks

variable {n : ℕ} (P : CornerGluing.Profile n)

/-- Without a cut at `k`, the block label of `k` is that of its predecessor. -/
theorem interiorBlock_eq_prev_of_not_cut {k : Fin n} (hk : 0 < k.val) (hn : k ∉ interiorCuts P) :
    interiorBlock P k = interiorBlock P (previousIndex k) := by
  classical
  unfold interiorBlock
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hxk⟩
    refine ⟨hx, ?_⟩
    rcases hxk.lt_or_eq with h | h
    · change x.val ≤ k.val - 1
      have := Fin.lt_def.mp h
      omega
    · exact absurd (h ▸ hx) hn
  · rintro ⟨hx, hxk⟩
    refine ⟨hx, ?_⟩
    have := Fin.le_def.mp hxk
    change x.val ≤ k.val
    simp only [previousIndex] at this
    omega

end Blocks

/-- **A placed segment is one interior block.** -/
theorem placed_segment_block {n m : ℕ} (P : CornerGluing.Profile n) (PU : CornerGluing.Profile m)
    (q : ℕ) (f : Fin (m + 1) → Fin n) (hf : StrictMono f)
    (hxf : ∀ l, P.xi (f l).succ = q + PU.xi l) (hzf : ∀ l, P.zeta (f l).castSucc = q + PU.zeta l)
    (hT : ∀ k : Fin n, (q ≤ P.zeta k.castSucc ∧ P.zeta k.castSucc ≤ q + PU.xi 0) ↔ k ∈ Set.range f)
    (hcut1 : ∀ k : Fin n, P.xi k.succ < q ↔ P.zeta k.castSucc < q) :
    (∀ l : Fin (m + 1), (f l).val = (f 0).val + l.val) ∧
      interiorBlockFirst P (f 0) = f 0 ∧ interiorBlockLast P (f 0) = f (Fin.last m) ∧
      interiorBlockLength P (f 0) = m := by
  classical
  have hzlast : PU.zeta (Fin.last m) = 0 := PU.zeta_last
  have hzP : ∀ {a b : Fin n}, a < b → P.zeta b.castSucc < P.zeta a.castSucc :=
    fun h => P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr h)
  -- consecutive indices
  have hcons : ∀ l : Fin m, (f l.succ).val = (f l.castSucc).val + 1 := by
    intro l
    have hab : f l.castSucc < f l.succ := hf (Fin.castSucc_lt_succ)
    by_contra hne
    have hlt : (f l.castSucc).val + 1 < (f l.succ).val := by
      have := Fin.lt_def.mp hab
      omega
    let c : Fin n := ⟨(f l.castSucc).val + 1, by have := (f l.succ).isLt; omega⟩
    have hac : f l.castSucc < c := by change (f l.castSucc).val < (f l.castSucc).val + 1; omega
    have hcb : c < f l.succ := hlt
    have h1 := hzP hac
    have h2 := hzP hcb
    have hA := (hT (f l.castSucc)).mpr ⟨l.castSucc, rfl⟩
    have hB := (hT (f l.succ)).mpr ⟨l.succ, rfl⟩
    obtain ⟨l', hl'⟩ := (hT c).mp ⟨by omega, by omega⟩
    have e1 : l.castSucc < l' := hf.lt_iff_lt.mp (by rw [hl']; exact hac)
    have e2 : l' < l.succ := hf.lt_iff_lt.mp (by rw [hl']; exact hcb)
    have := Fin.lt_def.mp e1
    have := Fin.lt_def.mp e2
    simp only [Fin.val_castSucc, Fin.val_succ] at *
    omega
  have hval : ∀ l : Fin (m + 1), (f l).val = (f 0).val + l.val := by
    intro l
    obtain ⟨l, hl⟩ := l
    induction l with
    | zero => rfl
    | succ l ih =>
      have h1 : (f ⟨l + 1, hl⟩).val = (f ⟨l, by omega⟩).val + 1 := hcons ⟨l, by omega⟩
      have h2 : (f ⟨l, by omega⟩).val = (f 0).val + l := ih (by omega)
      change (f ⟨l + 1, hl⟩).val = (f 0).val + (l + 1)
      omega
  -- no cut strictly inside the segment
  have hnocut : ∀ l : Fin m, f l.succ ∉ interiorCuts P := by
    intro l hcut
    simp only [interiorCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hcut
    obtain ⟨-, hc⟩ := hcut
    have hprev : previousIndex (f l.succ) = f l.castSucc := by
      apply Fin.ext
      simp only [previousIndex]
      have := hcons l
      omega
    rw [hprev, hxf, hzf] at hc
    have := PU.zeta_le_xi_succ l
    omega
  have hlab : ∀ l : Fin (m + 1), interiorBlock P (f l) = interiorBlock P (f 0) := by
    intro l
    obtain ⟨l, hl⟩ := l
    induction l with
    | zero => rfl
    | succ l ih =>
      have h2 : interiorBlock P (f ⟨l, by omega⟩) = interiorBlock P (f 0) := ih (by omega)
      have hv := hval ⟨l + 1, hl⟩
      have hpos : 0 < (f ⟨l + 1, hl⟩).val := by
        simp only at hv
        omega
      have hnc : f ⟨l + 1, hl⟩ ∉ interiorCuts P := hnocut ⟨l, by omega⟩
      have e := interiorBlock_eq_prev_of_not_cut P hpos hnc
      have hprev : previousIndex (f ⟨l + 1, hl⟩) = f ⟨l, by omega⟩ := by
        apply Fin.ext
        simp only [previousIndex]
        have h1 : (f ⟨l + 1, hl⟩).val = (f ⟨l, by omega⟩).val + 1 := hcons ⟨l, by omega⟩
        omega
      rw [hprev] at e
      exact e.trans h2
  -- the cut before the segment
  have hcutfirst : 0 < (f 0).val → f 0 ∈ interiorCuts P := by
    intro hpos
    simp only [interiorCuts, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hpos, ?_⟩
    have hlt : previousIndex (f 0) < f 0 := by
      change (f 0).val - 1 < (f 0).val
      omega
    have hout : ¬ (q ≤ P.zeta (previousIndex (f 0)).castSucc ∧
        P.zeta (previousIndex (f 0)).castSucc ≤ q + PU.xi 0) := by
      intro h
      obtain ⟨l', hl'⟩ := (hT _).mp h
      have := hf.monotone (Fin.zero_le l')
      rw [hl'] at this
      have := Fin.le_def.mp this
      have h0 : (previousIndex (f 0)).val = (f 0).val - 1 := rfl
      omega
    have h1 := hzP hlt
    have h2 := hzf 0
    have h3 := hxf 0
    rw [h3]
    have h4 : (0 : ℤ) ≤ PU.zeta 0 := PU.zeta_nonneg 0
    have : q + PU.xi 0 < P.zeta (previousIndex (f 0)).castSucc := by
      by_contra hc
      exact hout ⟨by omega, by omega⟩
    exact this
  -- the cut after the segment
  have hcutlast : ∀ h : (f (Fin.last m)).val + 1 < n,
      (⟨(f (Fin.last m)).val + 1, h⟩ : Fin n) ∈ interiorCuts P := by
    intro h
    simp only [interiorCuts, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by omega, ?_⟩
    have hprev : previousIndex (⟨(f (Fin.last m)).val + 1, h⟩ : Fin n) = f (Fin.last m) := by
      apply Fin.ext
      simp only [previousIndex]
      omega
    rw [hprev, hzf, hzlast]
    set c : Fin n := ⟨(f (Fin.last m)).val + 1, h⟩ with hc
    have hlt : f (Fin.last m) < c := by change _ < _ + 1; omega
    have h1 := hzP hlt
    rw [hzf, hzlast] at h1
    have hout : ¬ (q ≤ P.zeta c.castSucc) := by
      intro hq
      have hup : P.zeta c.castSucc ≤ q + PU.xi 0 := by
        have := hzf (Fin.last m)
        have := PU.xi_pos 0
        omega
      obtain ⟨l', hl'⟩ := (hT c).mp ⟨hq, hup⟩
      have := hf.monotone (Fin.le_last l')
      rw [hl'] at this
      have := Fin.le_def.mp this
      change c.val ≤ (f (Fin.last m)).val at this
      simp only [hc] at this
      omega
    have : P.zeta c.castSucc < q := by omega
    have := (hcut1 c).mpr this
    omega
  -- first and last
  have hfirst : interiorBlockFirst P (f 0) = f 0 := by
    apply le_antisymm _ (by
      have := interiorBlockFirst_mem P (f 0)
      rw [mem_interiorBlockFiber] at this
      by_contra hlt
      push Not at hlt
      by_cases hp : 0 < (f 0).val
      · have := interiorBlock_lt_of_cut P (hcutfirst hp) hlt le_rfl
        omega
      · have := Fin.lt_def.mp hlt
        omega)
    exact Finset.min'_le _ _ (by simp)
  have hlast : interiorBlockLast P (f 0) = f (Fin.last m) := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have hmem := interiorBlockLast_mem P (f 0)
      rw [mem_interiorBlockFiber] at hmem
      have hn : (f (Fin.last m)).val + 1 < n := by
        have := Fin.lt_def.mp hlt
        have := (interiorBlockLast P (f 0)).isLt
        omega
      have hc := hcutlast hn
      have hjk : f (Fin.last m) < (⟨(f (Fin.last m)).val + 1, hn⟩ : Fin n) := by
        change _ < _ + 1; omega
      have hki : (⟨(f (Fin.last m)).val + 1, hn⟩ : Fin n) ≤ interiorBlockLast P (f 0) := by
        have := Fin.lt_def.mp hlt
        change _ + 1 ≤ _
        omega
      have := interiorBlock_lt_of_cut P hc hjk hki
      rw [hmem, ← hlab (Fin.last m)] at this
      omega
    · apply Finset.le_max'
      simp only [interiorBlockFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlab _
  refine ⟨hval, hfirst, hlast, ?_⟩
  unfold interiorBlockLength
  rw [hlast, hfirst]
  have := hval (Fin.last m)
  simp only [Fin.val_last] at this
  omega

/-- **A placed segment whose Schur function is the selected prime starts a native birth.** -/
theorem placed_segment_mem_starts {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    {n m : ℕ} (P : CornerGluing.Profile n) (PU : CornerGluing.Profile m)
    (q : ℕ) (f : Fin (m + 1) → Fin n) (hf : StrictMono f)
    (hxf : ∀ l, P.xi (f l).succ = q + PU.xi l) (hzf : ∀ l, P.zeta (f l).castSucc = q + PU.zeta l)
    (hT : ∀ k : Fin n, (q ≤ P.zeta k.castSucc ∧ P.zeta k.castSucc ≤ q + PU.xi 0) ↔ k ∈ Set.range f)
    (hcut1 : ∀ k : Fin n, P.xi k.succ < q ↔ P.zeta k.castSucc < q)
    (hπ : CornerGluing.cellSchur D hD.1 = PU.schur) :
    (q : ℤ) ∈ selectedNativeBirthStarts (hD := hD) P := by
  classical
  obtain ⟨hval, hfirst, hlast, hlen⟩ := placed_segment_block P PU q f hf hxf hzf hT hcut1
  -- the block determinant is the Schur function of the component
  have hdet : ((jtMatrix (fun j : Fin n => P.xi j.succ) (fun j => P.zeta j.castSucc)).toSquareBlock
      (interiorBlock P) (interiorBlock P (f 0))).det = PU.schur := by
    rw [interior_block_det_eq_interval P (f 0), schur_eq_det_jtMatrix]
    let e : Fin (m + 1) ≃ Fin (interiorBlockLength P (f 0) + 1) := finCongr (by rw [hlen])
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    refine Matrix.ext fun j j' => ?_
    have hs : ∀ a : Fin (m + 1), interiorSliceIndex (interiorBlockFirst P (f 0)).val
        (interiorBlockLength P (f 0)) (interiorBlock_interval_bound P (f 0)) (e a) = f a := by
      intro a
      apply Fin.ext
      simp only [interiorSliceIndex, hfirst, e, finCongr_apply, Fin.val_cast]
      exact (hval a).symm
    simp only [Matrix.submatrix_apply, jtMatrix, Matrix.of_apply, hs, hxf, hzf]
    rw [show ((q : ℤ) + PU.xi j - ((q : ℤ) + PU.zeta j')) = PU.xi j - PU.zeta j' by ring]
  have hsel : originalBlockSelected (hD := hD) P ⟨f 0, hfirst⟩ := by
    unfold originalBlockSelected
    rw [hdet, hπ]
  let sb : OriginalSelectedBlocks (hD := hD) P := ⟨⟨f 0, hfirst⟩, hsel⟩
  let idx := (originalSelectedEnumeration (hD := hD) P).symm sb
  unfold selectedNativeBirthStarts
  rw [List.mem_ofFn]
  refine ⟨idx.rev, ?_⟩
  change P.zeta (interiorBlockLast P
    (originalSelectedEnumeration (hD := hD) P idx.rev.rev).val.val).castSucc = q
  rw [Fin.rev_rev]
  have : originalSelectedEnumeration (hD := hD) P idx = sb :=
    (originalSelectedEnumeration (hD := hD) P).apply_symm_apply sb
  rw [this]
  change P.zeta (interiorBlockLast P (f 0)).castSucc = q
  rw [hlast, hzf, PU.zeta_last]
  simp

end SkewRestorationBash
