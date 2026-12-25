/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Retiming
import SkewExistenceAyb.Grids.Doubled

/-!
# Inserting neutral positions

The retimed words of `lem:primitive-graph`: position `i` of a word moves to the clock time `t i`
of gap lengths `g`, and the position `t i + r` inside a gap carries a neutral of color `ν r`.  If
the gap lengths are constant along the supported steps of a coequal pair, the retimed pair is
coequal and its multiplier is the retimed one.
-/

open private exists_coord sig_eq_zero from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {D E A B : Diagram} {g : ℕ → ℕ} {m : ℕ}

/-! ### The clock and its inverse -/

/-- The last position of the old word whose clock time is at most `k`. -/
def gapIndex (g : ℕ → ℕ) (m k : ℕ) : ℕ := Nat.findGreatest (fun i => clock g i ≤ k) m

/-- The offset of `k` inside its gap. -/
def gapOffset (g : ℕ → ℕ) (m k : ℕ) : ℕ := k - clock g (gapIndex g m k)

theorem clock_zero (g : ℕ → ℕ) : clock g 0 = 0 := rfl

theorem clock_succ (g : ℕ → ℕ) (i : ℕ) : clock g (i + 1) = clock g i + g i := sum_range_succ _ _

theorem clock_strictMono (gpos : ∀ i, 1 ≤ g i) : StrictMono (clock g) :=
  strictMono_nat_of_lt_succ fun i => by
    have := gpos i
    rw [clock_succ]
    omega

theorem gapIndex_le (k : ℕ) : gapIndex g m k ≤ m := Nat.findGreatest_le m

theorem clock_gapIndex_le (k : ℕ) : clock g (gapIndex g m k) ≤ k :=
  Nat.findGreatest_spec (P := fun i => clock g i ≤ k) (Nat.zero_le m)
    (by simp [clock_zero])

theorem gapIndex_add (gpos : ∀ i, 1 ≤ g i) {j r : ℕ} (hj : j ≤ m) (hr : r < g j)
    (_hm : j = m → r = 0) : gapIndex g m (clock g j + r) = j := by
  refine Nat.findGreatest_eq_iff.2 ⟨hj, fun _ => by omega, fun n hn hnm c => ?_⟩
  have h1 := (clock_strictMono gpos).monotone (show j + 1 ≤ n by omega)
  rw [clock_succ] at h1
  omega

theorem gapIndex_clock (gpos : ∀ i, 1 ≤ g i) {j : ℕ} (hj : j ≤ m) :
    gapIndex g m (clock g j) = j := by
  have := gapIndex_add (m := m) gpos (r := 0) hj (gpos j) (fun _ => rfl)
  simpa using this

theorem gapOffset_add (gpos : ∀ i, 1 ≤ g i) {j r : ℕ} (hj : j ≤ m) (hr : r < g j)
    (hm : j = m → r = 0) : gapOffset g m (clock g j + r) = r := by
  rw [gapOffset, gapIndex_add gpos hj hr hm]
  omega

/-- Every time up to the end is a retained one or lies inside a gap. -/
theorem gap_cases (gpos : ∀ i, 1 ≤ g i) {k : ℕ} (hk : k ≤ clock g m) :
    ∃ j r, k = clock g j + r ∧ j ≤ m ∧ r < g j ∧ (j = m → r = 0) := by
  have h1 := clock_gapIndex_le (g := g) (m := m) k
  have h2 := gapIndex_le (g := g) (m := m) k
  refine ⟨gapIndex g m k, k - clock g (gapIndex g m k), by omega, h2, ?_, fun e => by
    rw [e] at h1 ⊢; omega⟩
  rcases h2.lt_or_eq with h | h
  · have : ¬clock g (gapIndex g m k + 1) ≤ k := by
      intro c
      exact Nat.findGreatest_is_greatest (P := fun i => clock g i ≤ k) (n := m)
        (k := gapIndex g m k + 1) (Nat.lt_succ_self _) h c
    rw [clock_succ] at this
    omega
  · have := gpos (gapIndex g m k)
    rw [h] at h1 this ⊢
    omega

/-! ### The retimed words -/

/-- The word `w` on the retained positions, the color `ν` inside the gaps. -/
def retimedWord (g : ℕ → ℕ) (m : ℕ) (ν w : ℕ → ℤ) (k : ℕ) : ℤ :=
  if gapOffset g m k = 0 then w (gapIndex g m k) else ν (gapOffset g m k)

theorem retimedWord_clock (gpos : ∀ i, 1 ≤ g i) (ν w : ℕ → ℤ) {j : ℕ} (hj : j ≤ m) :
    retimedWord g m ν w (clock g j) = w j := by
  have h : gapOffset g m (clock g j) = 0 := by
    rw [gapOffset, gapIndex_clock gpos hj, Nat.sub_self]
  rw [retimedWord, ite_eq_left h, gapIndex_clock gpos hj]

theorem retimedWord_gap (gpos : ∀ i, 1 ≤ g i) (ν w : ℕ → ℤ) {j r : ℕ} (hj : j < m)
    (r0 : 0 < r) (hr : r < g j) : retimedWord g m ν w (clock g j + r) = ν r := by
  have h := gapOffset_add (m := m) gpos hj.le hr (fun c => absurd c hj.ne)
  rw [retimedWord, ite_eq_right (by omega), h]

/-- The retimed words of a connected diagram are those of a connected diagram. -/
theorem exists_retimed (hD : IsConnectedSkew D) (gpos : ∀ i, 1 ≤ g i) (ν : ℕ → ℤ)
    (hν : ∀ r, ν r = 0 ∨ ν r = 1) :
    ∃ A : Diagram, IsConnectedSkew A ∧ span A = clock g (span D) ∧
      ∀ k ≤ clock g (span D), wordX A k = retimedWord g (span D) ν (wordX D) k ∧
        wordY A k = retimedWord g (span D) ν (wordY D) k := by
  set m := span D with hm
  have m0 : 0 < m := span_pos hD
  have cw := closedWord_wordX_wordY hD
  rw [← hm] at cw
  set T := clock g m with hT
  have mono := clock_strictMono gpos
  have T0 : 0 < T := by
    have := mono m0
    rwa [clock_zero] at this
  have end_ : ∀ w : ℕ → ℤ, retimedWord g m ν w T = w m := fun w =>
    retimedWord_clock gpos ν w le_rfl
  have start : ∀ w : ℕ → ℤ, retimedWord g m ν w 0 = w 0 := fun w => by
    simpa [clock_zero] using retimedWord_clock (m := m) gpos ν w (Nat.zero_le _)
  have ht : ∀ k ≤ T, wordHeight (retimedWord g m ν (wordX D)) (retimedWord g m ν (wordY D)) k
      = wordHeight (wordX D) (wordY D) (gapIndex g m k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : gapIndex g m 0 = 0 := by
        simpa [clock_zero] using gapIndex_clock (m := m) gpos (Nat.zero_le _)
      rw [this, wordHeight_zero, wordHeight_zero, start, start]
    | succ k ih =>
      intro hk
      rw [wordHeight_succ, ih (by omega)]
      obtain ⟨j, r, e, hj, hr, hjm⟩ := gap_cases (m := m) gpos (show k ≤ clock g m by omega)
      have jm : j < m := by
        refine lt_of_le_of_ne hj fun c => ?_
        rw [hjm c, c, add_zero] at e
        omega
      have ik : gapIndex g m k = j := by rw [e]; exact gapIndex_add gpos hj hr hjm
      rw [ik]
      rcases (show r + 1 ≤ g j by omega).lt_or_eq with h | h
      · have e1 : k + 1 = clock g j + (r + 1) := by omega
        have i1 : gapIndex g m (k + 1) = j := by
          rw [e1]; exact gapIndex_add gpos hj h (fun c => absurd c jm.ne)
        rw [i1, e1, retimedWord_gap gpos ν _ jm (by omega) h,
          retimedWord_gap gpos ν _ jm (by omega) h, sub_self, add_zero]
      · have e1 : k + 1 = clock g (j + 1) := by rw [clock_succ]; omega
        have i1 : gapIndex g m (k + 1) = j + 1 := by rw [e1]; exact gapIndex_clock gpos jm
        rw [i1, e1, retimedWord_clock gpos ν _ jm, retimedWord_clock gpos ν _ jm,
          ← wordHeight_succ]
  have closed : ClosedWord T (retimedWord g m ν (wordX D)) (retimedWord g m ν (wordY D)) := by
    refine ⟨by omega, ?_, ?_, fun k hk hk2 => ?_, fun k hk => ?_, ?_⟩
    · rw [start, start]; exact cw.cap_zero
    · rw [end_, end_]; exact cw.cap_span
    · obtain ⟨j, r, e, hj, hr, hjm⟩ := gap_cases (m := m) gpos (show k ≤ clock g m by omega)
      have jm : j < m := by
        refine lt_of_le_of_ne hj fun c => ?_
        rw [hjm c, c, add_zero] at e
        omega
      rcases Nat.eq_zero_or_pos r with r0 | r0
      · have j0 : 0 < j := by
          refine Nat.pos_of_ne_zero fun c => ?_
          rw [r0, c, clock_zero] at e
          omega
        rw [e, r0, add_zero, retimedWord_clock gpos ν _ hj, retimedWord_clock gpos ν _ hj]
        exact cw.binary j j0 jm
      · rw [e, retimedWord_gap gpos ν _ jm r0 hr, retimedWord_gap gpos ν _ jm r0 hr]
        exact ⟨hν _, hν _⟩
    · rw [ht k hk.le]
      refine cw.height_pos _ (lt_of_le_of_ne (gapIndex_le k) fun c => ?_)
      have := clock_gapIndex_le (g := g) (m := m) k
      rw [c] at this
      omega
    · rw [ht T le_rfl, gapIndex_clock gpos le_rfl]
      exact cw.height_span
  obtain ⟨A, hA, sA, w, -⟩ := exists_connectedSkew_of_closedWord closed
  exact ⟨A, hA, sA, w⟩

/-- The retimed multiplier applied to a series: only the retimed exponents occur. -/
theorem coeff_retimed_mul (gpos : ∀ i, 1 ≤ g i) (R F : PowerSeries HField) {k : ℕ}
    (hk : k ≤ clock g m) :
    coeff k (mk (fun k => if gapOffset g m k = 0 then coeff (gapIndex g m k) R else 0) * F)
      = ∑ j ∈ range (gapIndex g m k + 1), coeff j R * coeff (k - clock g j) F := by
  have mono := clock_strictMono gpos
  have hidx := gapIndex_le (g := g) (m := m) k
  have hle := clock_gapIndex_le (g := g) (m := m) k
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  have sub : (range (gapIndex g m k + 1)).image (clock g) ⊆ range (k + 1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    rw [mem_range] at hj ⊢
    have := mono.monotone (show j ≤ gapIndex g m k by omega)
    omega
  rw [← sum_subset sub (fun x hx hn => ?_), sum_image (fun a _ b _ e => mono.injective e)]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have jm : j ≤ m := by omega
    have h0 : gapOffset g m (clock g j) = 0 := by
      rw [gapOffset, gapIndex_clock gpos jm, Nat.sub_self]
    rw [ite_eq_left h0, gapIndex_clock gpos jm]
  · rw [mem_range] at hx
    have off : gapOffset g m x ≠ 0 := by
      intro c
      obtain ⟨j, r, e, hj, hr, hjm⟩ := gap_cases (m := m) gpos (show x ≤ clock g m by omega)
      have r0 : r = 0 := by
        rw [e, gapOffset_add gpos hj hr hjm] at c
        exact c
      refine hn (mem_image.2 ⟨j, mem_range.2 ?_, by omega⟩)
      refine Nat.lt_succ_of_le (Nat.le_findGreatest hj ?_)
      omega
    rw [ite_eq_right off, zero_mul]

/-! ### The retimed pair -/

/-- **The retimed pair.**  Let `D → E` be coequal of span `m` and let the gap lengths be constant
along the supported steps below `m`.  Then the retimed words give a coequal pair, whose ratio has
the coefficients of the ratio of `D → E` at the retimed exponents and no others. -/
theorem retimed_transport (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (gpos : ∀ i, 1 ≤ g i)
    (hstep : ∀ s, s < span D → coeff s (ratio hD hE) ≠ 0 →
      ∀ i, i + s < span D → g (i + s) = g i)
    (ν : ℕ → ℤ) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (sA : span A = clock g (span D)) (sB : span B = clock g (span D))
    (wA : ∀ k ≤ clock g (span D), wordX A k = retimedWord g (span D) ν (wordX D) k ∧
      wordY A k = retimedWord g (span D) ν (wordY D) k)
    (wB : ∀ k ≤ clock g (span D), wordX B k = retimedWord g (span D) ν (wordX E) k ∧
      wordY B k = retimedWord g (span D) ν (wordY E) k) :
    cellSchur A = cellSchur B ∧
      (∀ j ≤ span D, coeff (clock g j) (ratio hA hB) = 0 ↔ coeff j (ratio hD hE) = 0) ∧
      ∀ k ≤ clock g (span D), coeff k (ratio hA hB) ≠ 0 → ∃ j ≤ span D, k = clock g j := by
  classical
  set m := span D with hm
  have m0 : 0 < m := span_pos hD
  have sE : span E = m := (coequal_invariants hD hE co).1.symm
  set T := clock g m with hT
  have mono := clock_strictMono gpos
  -- the bits of the retimed words
  have bitR : ∀ (C C' : Diagram), (∀ k ≤ T, wordX C' k = retimedWord g m ν (wordX C) k ∧
      wordY C' k = retimedWord g m ν (wordY C) k) → ∀ (l : Label), ∀ j ≤ m,
      bit C' l (clock g j) = bit C l j := by
    intro C C' w l j hj
    have h := w _ (mono.monotone hj)
    rw [retimedWord_clock gpos ν _ hj, retimedWord_clock gpos ν _ hj] at h
    cases l <;> simp only [bit, SkewRestorationClock.Words.support, h.1, h.2]
  have bitG : ∀ (l : Label), ∀ j < m, ∀ r, 0 < r → r < g j →
      bit A l (clock g j + r) = bit B l (clock g j + r) := by
    intro l j hj r r0 hr
    have le : clock g j + r ≤ T := by
      have := mono.monotone (show j + 1 ≤ m by omega)
      rw [clock_succ] at this
      omega
    have h1 := wA _ le
    have h2 := wB _ le
    rw [retimedWord_gap gpos ν _ hj r0 hr, retimedWord_gap gpos ν _ hj r0 hr] at h1 h2
    cases l <;> simp only [bit, SkewRestorationClock.Words.support, h1.1, h1.2, h2.1, h2.2]
  have bA := bitR D A wA
  have bB := bitR E B wB
  have ltT : ∀ j < m, clock g j < span A := fun j hj => sA.symm ▸ mono hj
  set a : Label → ℕ → HField := fun l j => if j < m then sig hA l (clock g j) else 0 with ha
  have sig0 : ∀ l, sig hA l 0 = 1 := fun l => by
    cases l
    exacts [vA_zero hA, uA_zero hA]
  have head : ∀ l, a l 0 = 1 := fun l => by
    simp only [ha, ite_eq_left m0, clock_zero, sig0]
  have top : ∀ l, ∀ j, m ≤ j → a l j = 0 := fun l j h => by
    simp only [ha, ite_eq_right (not_lt.2 h)]
  have sup : ∀ l, ∀ j < m, bit D l j = 0 → a l j = 0 := by
    intro l j h h0
    simp only [ha, ite_eq_left h]
    exact sig_eq_zero hA (ltT j h) ((bA l j h.le).trans h0)
  have ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1)) := by
    have inD : ∀ j ∈ inPos D, 0 < j ∧ j < m ∧ bit D .Y j = 1 := by
      intro j hj'
      obtain ⟨h0, hm'⟩ := mem_erase.mp hj'
      obtain ⟨hr, h1⟩ := mem_filter.mp hm'
      obtain ⟨S⟩ := nonempty_seats hD
      obtain ⟨i, hi⟩ := S.mem_boundaryY.mp hm'
      have := S.y_lt i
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
    let q : inPos D ⊕ outPos D → Label × ℕ :=
      Sum.elim (fun j => (.Y, j.1)) (fun j => (.X, j.1))
    have good : ∀ i, 0 < clock g (q i).2 ∧ (q i).2 < m ∧ bit D (q i).1 (q i).2 = 1 := by
      have pos : ∀ j, 0 < j → 0 < clock g j := fun j j0 => by
        have := mono j0
        rwa [clock_zero] at this
      rintro (j | j)
      · obtain ⟨j0, jm, h1⟩ := inD j.1 j.2
        exact ⟨pos _ j0, jm, h1⟩
      · obtain ⟨j0, jm, h1⟩ := outD j.1 j.2
        exact ⟨pos _ j0, jm, h1⟩
    have ex := fun i => exists_coord hA (l := (q i).1) (k := clock g (q i).2) (good i).1
      (ltT _ (good i).2.1) ((bA _ _ (good i).2.1.le).trans (good i).2.2)
    choose f hf hfp using ex
    have qinj : Function.Injective q := by
      rintro (j | j) (j' | j') e <;> simp only [q, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
        reduceCtorEq, false_and, true_and] at e
      · rw [Subtype.ext e]
      · rw [Subtype.ext e]
    have finj : Function.Injective f := by
      intro i j e
      have h := (hfp i).symm.trans ((congrArg _ e).trans (hfp j))
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact qinj (Prod.ext h1 (mono.injective h2))
    have := (coords_algebraicIndependent hA).comp f finj
    convert this using 1
    funext i
    have e : Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1) i
        = a (q i).1 (q i).2 := by
      cases i <;> rfl
    rw [e, Function.comp_apply, hf i]
    simp only [ha, ite_eq_left (good i).2.1]
  obtain ⟨R, R0, Rz, Rsup⟩ := exists_specialized_ratio hD hE co a head (hm ▸ top) (hm ▸ sup) ind
  rw [← hm] at Rz Rsup
  set S : PowerSeries HField :=
    mk (fun k => if gapOffset g m k = 0 then coeff (gapIndex g m k) R else 0) with hS
  have r00 : coeff 0 R = 1 := by rw [coeff_zero_eq_constantCoeff_apply, R0]
  have S0 : constantCoeff S = 1 := by
    have i0 : gapIndex g m 0 = 0 := by
      simpa [clock_zero] using gapIndex_clock (m := m) gpos (Nat.zero_le _)
    rw [hS, constantCoeff_mk, ite_eq_left (by rw [gapOffset, i0, clock_zero]), i0, r00]
  -- the gaps are constant along the steps of `R`
  have steps : ∀ j, 0 < j → j < m → coeff j R ≠ 0 → ∀ i ≤ m - j,
      clock g (i + j) = clock g i + clock g j := by
    intro j _ jm c i hi
    exact clock_add (hstep j jm fun z => c ((Rz j jm.le).2 z)) i (by omega)
  have shift : ∀ i ≤ m, ∀ j ≤ i, coeff j R ≠ 0 →
      clock g (i - j) + clock g j = clock g i := by
    intro i hi j hj c
    rcases Nat.eq_zero_or_pos j with j0 | j0
    · subst j0; rw [Nat.sub_zero, clock_zero, add_zero]
    rcases (hj.trans hi).lt_or_eq with jm | jm
    · have := steps j j0 jm c (i - j) (by omega)
      rwa [Nat.sub_add_cancel hj, eq_comm] at this
    · have e : i = j := by omega
      rw [e, Nat.sub_self, clock_zero, zero_add]
  have onRetained : ∀ l, ∀ i ≤ m, coeff (clock g i) (S * mk (sig hA l))
      = coeff i (R * mk (a l)) + if i = m then sig hA l (clock g i) else 0 := by
    intro l i hi
    rw [hS, coeff_retimed_mul gpos R _ (mono.monotone hi), gapIndex_clock gpos hi,
      PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    have term : ∀ j ∈ range (i + 1), coeff j R * sig hA l (clock g i - clock g j)
        = coeff j R * a l (i - j)
          + if j = 0 then (if i = m then sig hA l (clock g i) else 0) else 0 := by
      intro j hj
      rw [mem_range] at hj
      by_cases c : coeff j R = 0
      · have j0 : j ≠ 0 := fun e => one_ne_zero (r00.symm.trans (e ▸ c))
        rw [c, ite_eq_right j0]
        ring
      have e := shift i hi j (by omega) c
      have e' : clock g i - clock g j = clock g (i - j) := by omega
      by_cases hlast : j = 0 ∧ i = m
      · obtain ⟨j0, im⟩ := hlast
        subst j0
        rw [ite_eq_left rfl, ite_eq_left im, Nat.sub_zero, clock_zero, Nat.sub_zero,
          top l i (by omega), r00]
        ring
      have ijm : i - j < m := by
        rcases Nat.eq_zero_or_pos j with j0 | j0
        · have : i ≠ m := fun c' => hlast ⟨j0, c'⟩
          omega
        · omega
      have z : (if j = 0 then (if i = m then sig hA l (clock g i) else 0) else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hlast
        all_goals rfl
      rw [z, add_zero, e']
      simp only [ha, ite_eq_left ijm]
    rw [sum_congr rfl term, sum_add_distrib, sum_ite_eq' (range (i + 1)) 0,
      ite_eq_left (mem_range.2 (Nat.succ_pos _))]
  have onGap : ∀ l, ∀ i < m, ∀ r, 0 < r → r < g i → bit B l (clock g i + r) = 0 →
      coeff (clock g i + r) (S * mk (sig hA l)) = 0 := by
    intro l i hi r r0 hr h0
    have le : clock g i + r ≤ T := by
      have := mono.monotone (show i + 1 ≤ m by omega)
      rw [clock_succ] at this
      omega
    rw [hS, coeff_retimed_mul gpos R _ le,
      gapIndex_add gpos hi.le hr (fun c => absurd c hi.ne)]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    by_cases c : coeff j R = 0
    · rw [c, zero_mul]
    have e := shift i hi.le j (by omega) c
    have gg : g (i - j) = g i := by
      rcases Nat.eq_zero_or_pos j with j0 | j0
      · rw [j0, Nat.sub_zero]
      have jm : j < m := by omega
      have := hstep j jm (fun z => c ((Rz j jm.le).2 z)) (i - j) (by omega)
      rw [Nat.sub_add_cancel (by omega : j ≤ i)] at this
      exact this.symm
    have ek : clock g i + r - clock g j = clock g (i - j) + r := by omega
    have lt : clock g (i - j) + r < span A := by
      rw [sA]
      have := mono.monotone (show i - j + 1 ≤ m by omega)
      rw [clock_succ] at this
      omega
    have hb : bit A l (clock g (i - j) + r) = 0 := by
      rw [bitG l (i - j) (by omega) r r0 (by omega), ← h0]
      -- the same color
      have h1 := wB _ (show clock g (i - j) + r ≤ T by omega)
      have h2 := wB _ le
      rw [retimedWord_gap gpos ν _ (by omega : i - j < m) r0 (by omega),
        retimedWord_gap gpos ν _ (by omega : i - j < m) r0 (by omega)] at h1
      rw [retimedWord_gap gpos ν _ hi r0 hr, retimedWord_gap gpos ν _ hi r0 hr] at h2
      cases l <;> simp only [bit, SkewRestorationClock.Words.support, h1.1, h1.2, h2.1, h2.2]
    rw [coeff_mk, ek, sig_eq_zero hA lt hb, mul_zero]
  have low : ∀ l, ∀ k < span A, bit B l k = 0 → coeff k (S * mk (sig hA l)) = 0 := by
    intro l k hk h0
    rw [sA] at hk
    obtain ⟨i, r, e, hi, hr, him⟩ := gap_cases (m := m) gpos hk.le
    have im : i < m := by
      refine lt_of_le_of_ne hi fun c => ?_
      rw [him c, c, add_zero] at e
      omega
    subst e
    rcases Nat.eq_zero_or_pos r with r0 | r0
    · rw [r0, add_zero] at h0 ⊢
      rw [onRetained l i hi, ite_eq_right im.ne, add_zero]
      exact Rsup l i hi ((bB l i hi).symm.trans h0)
    · exact onGap l i im r r0 hr h0
  have topS : ∀ l, coeff (span A) (S * mk (sig hA l)) = sig hA l (span A) := by
    intro l
    rw [sA, hT, onRetained l m le_rfl, ite_eq_left rfl,
      Rsup l m le_rfl (by rw [← sE]; exact bit_span hE l), zero_add]
  obtain ⟨coAB, hratio⟩ := coequal_of_signals hA hB (sA.trans sB.symm) S S0 low topS
  refine ⟨coAB, fun j hj => ?_, fun k hk h => ?_⟩
  · rw [hratio _ (sA.symm ▸ mono.monotone hj), ← Rz j hj, hS, coeff_mk,
      ite_eq_left (by rw [gapOffset, gapIndex_clock gpos hj, Nat.sub_self]),
      gapIndex_clock gpos hj]
  · rw [hratio k (sA.symm ▸ hk), hS, coeff_mk] at h
    split_ifs at h with off
    swap
    · exact absurd rfl h
    refine ⟨gapIndex g m k, gapIndex_le k, ?_⟩
    have := clock_gapIndex_le (g := g) (m := m) k
    rw [gapOffset] at off
    omega

end SkewExistenceAyb.Grids
