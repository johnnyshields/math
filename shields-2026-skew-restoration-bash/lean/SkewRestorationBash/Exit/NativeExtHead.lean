/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeExtCuts
import SkewRestorationBash.Exit.NativeNonvanishing
import SkewRestorationBash.Exit.NativeHeadList

/-!
# A positive head at the grid seat of an exterior

For an exterior `ExtOK p I C lab k` and a grid `0 < j < k` whose label carries the grid column but
no row at `j p` (`del q`, or `add q` with `q > 0`), the coefficient of the forward coframe of the
exterior profile at `j p` is the response `Ψ_K(B)` of the lowest block `B` above the cut at `j p`
against the connected completion `K` of the entries below it (`extCoframe_head`), and it is the
series coefficient `u_j` of the labels.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response BandUnion PeriodBand HeadCoeff
  SkewCofactorIndependence SkewCoframeRigidity Bridge Hprod

/-- **The coefficient of the forward coframe of a profile at a positive head.**  If the profile has
a square cut before `L` and a column but no row at `L`, the coefficient at `L` is the response
`Ψ_K(B)` of the lowest block `B` above the cut against the completion `K` of the entries below it. -/
theorem profile_head_coeff {n : ℕ} (P : Profile n) (L : ℕ) (hL : 0 < L)
    (hcut : ∀ i : Fin n, P.xi i.succ < (L : ℤ) ↔ P.zeta i.castSucc < (L : ℤ))
    (hcol : ∃ i : Fin n, P.zeta i.castSucc = (L : ℤ)) (hrow : ∀ i : Fin n, P.xi i.succ ≠ (L : ℤ)) :
    ∃ (pr m b : ℕ) (hn : pr + (m + (b + 1)) = n)
      (hs : Split (fun i => P.xi (Fin.cast hn i).succ) (fun i => P.zeta (Fin.cast hn i).castSucc)),
      (profileForwardCoframe P).coeff L =
        -((-1) ^ m * iota (splice hs.B hs.K hs.B_norm hs.K_norm).schur /
          (iota (rawMatrix hh (fun i : Fin m => rowSeq hs.K i)
            (fun i : Fin m => colSeq hs.K (i + 1))).det * iota hs.B.schur)) := by
  classical
  have hI : StrictAnti fun i : Fin n => P.xi i.succ := P.minor_strictAnti.1
  have hC : StrictAnti fun i : Fin n => P.zeta i.castSucc := P.minor_strictAnti.2
  have hle : ∀ i : Fin n, P.zeta i.castSucc ≤ P.xi i.succ := fun i => P.zeta_le_xi_succ i
  have hpos : ∀ i : Fin n, 0 < P.zeta i.castSucc := by
    intro i
    have h1 := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    have := P.zeta_last
    omega
  obtain ⟨pr, hprn, hpI⟩ := prefix_of_anti (fun i : Fin n => P.xi i.succ) hI (L : ℤ)
  have hpC : ∀ i : Fin n, (i : ℕ) < pr ↔ (L : ℤ) ≤ P.zeta i.castSucc := fun i =>
    (hpI i).trans (by have := hcut i; omega)
  obtain ⟨i0, hi0⟩ := hcol
  have hi0pr : (i0 : ℕ) < pr := (hpC i0).mpr (by omega)
  have hprpos : 0 < pr := by omega
  have hsep : SeparatedAt (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) pr := by
    intro i j' hj' hi
    show P.xi i.succ < P.zeta j'.castSucc
    have h1 : ¬ (i : ℕ) < pr := by omega
    have h2 : ¬ (L : ℤ) ≤ P.xi i.succ := fun h => h1 ((hpI i).mpr h)
    have h3 := (hpC j').mp hj'
    omega
  have hlow : P.zeta (⟨pr - 1, by omega⟩ : Fin n).castSucc = (L : ℤ) := by
    have h1 := (hpC ⟨pr - 1, by omega⟩).mp (by show pr - 1 < pr; omega)
    have h2 : P.zeta (⟨pr - 1, by omega⟩ : Fin n).castSucc ≤ P.zeta i0.castSucc :=
      hC.antitone (show i0 ≤ (⟨pr - 1, by omega⟩ : Fin n) from
        Fin.mk_le_mk.mpr (by show (i0 : ℕ) ≤ pr - 1; omega))
    omega
  have hnu : ∀ i : Fin n, P.xi i.succ ≠ P.zeta (⟨pr - 1, by omega⟩ : Fin n).castSucc := by
    intro i hi
    rw [hlow] at hi
    exact hrow i hi
  obtain ⟨pr', m, b, hn', hkc, hs, hcoef⟩ := head_coeff_of_cut (fun i : Fin n => P.xi i.succ)
    (fun i : Fin n => P.zeta i.castSucc) hI hC hle hpos hprpos hprn hsep hnu
  refine ⟨pr', m, b, hn', hs, ?_⟩
  have hc : (P.zeta (⟨pr - 1, by omega⟩ : Fin n).castSucc).toNat = L := by
    rw [hlow]; simp
  have := hcoef
  simp only [hc] at this
  exact this

/-- **The context of the positive head is the part of the profile below the cut.**  In the split of
`profile_head_coeff` the entries of the lower part are exactly the rows (columns) of the profile
below `L`. -/
theorem profile_head_context {n : ℕ} (P : Profile n) (L : ℕ) (hL : 0 < L)
    (hcut : ∀ i : Fin n, P.xi i.succ < (L : ℤ) ↔ P.zeta i.castSucc < (L : ℤ))
    (hcol : ∃ i : Fin n, P.zeta i.castSucc = (L : ℤ)) (hrow : ∀ i : Fin n, P.xi i.succ ≠ (L : ℤ)) :
    ∃ (pr m b : ℕ) (hn : pr + (m + (b + 1)) = n)
      (hs : Split (fun i => P.xi (Fin.cast hn i).succ) (fun i => P.zeta (Fin.cast hn i).castSucc)),
      (profileForwardCoframe P).coeff L =
        -((-1) ^ m * iota (splice hs.B hs.K hs.B_norm hs.K_norm).schur /
          (iota (rawMatrix hh (fun i : Fin m => rowSeq hs.K i)
            (fun i : Fin m => colSeq hs.K (i + 1))).det * iota hs.B.schur)) ∧
      (∀ x : ℤ, (∃ t : Fin m, lowerList (fun i => P.xi (Fin.cast hn i).succ) t = x) ↔
        ((∃ i : Fin n, P.xi i.succ = x) ∧ x < (L : ℤ))) ∧
      (∀ x : ℤ, (∃ t : Fin m, lowerList (fun i => P.zeta (Fin.cast hn i).castSucc) t = x) ↔
        ((∃ i : Fin n, P.zeta i.castSucc = x) ∧ x < (L : ℤ))) := by
  classical
  have hI : StrictAnti fun i : Fin n => P.xi i.succ := P.minor_strictAnti.1
  have hC : StrictAnti fun i : Fin n => P.zeta i.castSucc := P.minor_strictAnti.2
  have hle : ∀ i : Fin n, P.zeta i.castSucc ≤ P.xi i.succ := fun i => P.zeta_le_xi_succ i
  have hpos : ∀ i : Fin n, 0 < P.zeta i.castSucc := by
    intro i
    have h1 := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    have := P.zeta_last
    omega
  obtain ⟨pr, hprn, hpI⟩ := prefix_of_anti (fun i : Fin n => P.xi i.succ) hI (L : ℤ)
  have hpC : ∀ i : Fin n, (i : ℕ) < pr ↔ (L : ℤ) ≤ P.zeta i.castSucc := fun i =>
    (hpI i).trans (by have := hcut i; omega)
  obtain ⟨i0, hi0⟩ := hcol
  have hi0pr : (i0 : ℕ) < pr := (hpC i0).mpr (by omega)
  have hprpos : 0 < pr := by omega
  have hsep : SeparatedAt (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) pr := by
    intro i j' hj' hi
    show P.xi i.succ < P.zeta j'.castSucc
    have h1 : ¬ (i : ℕ) < pr := by omega
    have h2 : ¬ (L : ℤ) ≤ P.xi i.succ := fun h => h1 ((hpI i).mpr h)
    have h3 := (hpC j').mp hj'
    omega
  have hlow : P.zeta (⟨pr - 1, by omega⟩ : Fin n).castSucc = (L : ℤ) := by
    have h1 := (hpC ⟨pr - 1, by omega⟩).mp (by show pr - 1 < pr; omega)
    have h2 : P.zeta (⟨pr - 1, by omega⟩ : Fin n).castSucc ≤ P.zeta i0.castSucc :=
      hC.antitone (show i0 ≤ (⟨pr - 1, by omega⟩ : Fin n) from
        Fin.mk_le_mk.mpr (by show (i0 : ℕ) ≤ pr - 1; omega))
    omega
  have hnu : ∀ i : Fin n, P.xi i.succ ≠ P.zeta (⟨pr - 1, by omega⟩ : Fin n).castSucc := by
    intro i hi
    rw [hlow] at hi
    exact hrow i hi
  obtain ⟨pr', m, b, hn', hkc, hs, hcoef⟩ := head_coeff_of_cut (fun i : Fin n => P.xi i.succ)
    (fun i : Fin n => P.zeta i.castSucc) hI hC hle hpos hprpos hprn hsep hnu
  refine ⟨pr', m, b, hn', hs, ?_, ?_, ?_⟩
  · have hc : (P.zeta (⟨pr - 1, by omega⟩ : Fin n).castSucc).toNat = L := by
      rw [hlow]; simp
    have := hcoef
    simp only [hc] at this
    exact this
  · intro x
    constructor
    · rintro ⟨t, ht⟩
      have hti : (Fin.cast hn' ⟨pr' + (b + 1) + t, by omega⟩ : Fin n).val = pr' + (b + 1) + t := rfl
      refine ⟨⟨Fin.cast hn' ⟨pr' + (b + 1) + t, by omega⟩, ht⟩, ?_⟩
      have h1 : ¬ (Fin.cast hn' ⟨pr' + (b + 1) + t, by omega⟩ : Fin n).val < pr := by
        show ¬ pr' + (b + 1) + t < pr; omega
      have h2 : ¬ (L : ℤ) ≤ P.xi (Fin.cast hn' ⟨pr' + (b + 1) + t, by omega⟩).succ :=
        (hpI _).not.mp h1
      rw [← ht]; exact not_le.mp h2
    · rintro ⟨⟨i, hi⟩, hxL⟩
      have h1 : ¬ (i : ℕ) < pr := fun h => by have := (hpI i).mp h; omega
      have h2 : i.val < n := i.isLt
      refine ⟨⟨i.val - pr, by omega⟩, ?_⟩
      have e : (Fin.cast hn' ⟨pr' + (b + 1) + (i.val - pr), by omega⟩ : Fin n) = i :=
        Fin.ext (by simp only [Fin.val_cast]; omega)
      show P.xi (Fin.cast hn' ⟨pr' + (b + 1) + (i.val - pr), by omega⟩).succ = x
      rw [e]; exact hi
  · intro x
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨⟨Fin.cast hn' ⟨pr' + (b + 1) + t, by omega⟩, ht⟩, ?_⟩
      have h1 : ¬ (Fin.cast hn' ⟨pr' + (b + 1) + t, by omega⟩ : Fin n).val < pr := by
        show ¬ pr' + (b + 1) + t < pr; omega
      have h2 : ¬ (L : ℤ) ≤ P.zeta (Fin.cast hn' ⟨pr' + (b + 1) + t, by omega⟩).castSucc :=
        fun h => h1 ((hpC _).mpr h)
      rw [← ht]; exact not_le.mp h2
    · rintro ⟨⟨i, hi⟩, hxL⟩
      have h1 : ¬ (i : ℕ) < pr := fun h => by have := (hpC i).mp h; omega
      have h2 : i.val < n := i.isLt
      refine ⟨⟨i.val - pr, by omega⟩, ?_⟩
      have e : (Fin.cast hn' ⟨pr' + (b + 1) + (i.val - pr), by omega⟩ : Fin n) = i :=
        Fin.ext (by simp only [Fin.val_cast]; omega)
      show P.zeta (Fin.cast hn' ⟨pr' + (b + 1) + (i.val - pr), by omega⟩).castSucc = x
      rw [e]; exact hi

variable {p k : ℕ} {I C : Finset ℕ} {lab : ℕ → Band}

/-- **The coefficient of the exterior profile at a positive head** is `Ψ_K(B)`. -/
theorem extProfile_head_coeff (h : ExtOK p I C lab k) (hk : 0 < k) {j : ℕ} (hj : 0 < j)
    (hjk : j < k) (hcol : lab j ≠ Band.absent) (hnr : lab j ≠ Band.add 0) :
    ∃ (pr m b : ℕ) (hn : pr + (m + (b + 1)) = (unionAt p k (rowsB I lab k)).card)
      (hs : Split (fun i => (extProfile h hk).xi (Fin.cast hn i).succ)
        (fun i => (extProfile h hk).zeta (Fin.cast hn i).castSucc)),
      (profileForwardCoframe (extProfile h hk)).coeff (j * p) =
        -((-1) ^ m * iota (splice hs.B hs.K hs.B_norm hs.K_norm).schur /
          (iota (rawMatrix hh (fun i : Fin m => rowSeq hs.K i)
            (fun i : Fin m => colSeq hs.K (i + 1))).det * iota hs.B.schur)) := by
  classical
  have hjp : 0 < j * p := Nat.mul_pos hj h.hp
  refine profile_head_coeff (extProfile h hk) (j * p) hjp
    (fun i => by
      have := ext_square_cut h hk hj hjk.le i
      simpa using this) ?_ ?_
  · refine (flagProfile_col_mem _ _ _ _ _ _ _ _ _ _ _ (j * p) hjp).mpr ?_
    refine mem_unionAt_iff.mpr ⟨j, hjk, 0, ?_, by simp⟩
    unfold colsB
    rw [if_pos hjk]
    simp only [bandOf, Nat.pos_iff_ne_zero.mp hj, if_false]
    revert hcol
    generalize lab j = L
    cases L <;> simp [Band.cols]
  · intro i hi
    have hrow : ∃ i : Fin (unionAt p k (rowsB I lab k)).card,
        (extProfile h hk).xi i.succ = ((j * p : ℕ) : ℤ) := ⟨i, hi⟩
    have hmem := (flagProfile_row_mem _ _ _ _ _ _ _ _ _ _ _ (j * p)).mp hrow
    obtain ⟨m, hm, z, hz, hzm⟩ := mem_unionAt_iff.mp hmem
    have hzp : z < p := Finset.mem_range.mp (rowsB_subset h m hz)
    have hmk : m < k := hm
    unfold rowsB at hz
    rw [if_pos hmk] at hz
    have hid := idx_unique (j := j) (a := m) (y := 0) (x := z) h.hp hzp (by omega)
    obtain ⟨rfl, rfl⟩ := hid
    simp only [bandOf, Nat.pos_iff_ne_zero.mp hj, if_false] at hz
    revert hz hnr
    generalize lab j = L
    cases L with
    | absent => intro _ hz; exact absurd (Finset.mem_Icc.mp (h.hI hz)).1 (by omega)
    | del q => intro _ hz; exact absurd (Finset.mem_Icc.mp (h.hI hz)).1 (by omega)
    | add q =>
      intro hq hz
      simp only [Band.rows, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact absurd rfl hq
      · exact absurd (Finset.mem_Icc.mp (h.hI hz)).1 (by omega)

theorem mem_unionAt_below_mono {p j k : ℕ} (hjk : j ≤ k) {S : ℕ → Finset ℕ} {x : ℕ}
    (hx : x ∈ unionAt p j S) : x ∈ unionAt p k S := by
  rw [mem_unionAt_iff] at hx ⊢
  obtain ⟨m, hm, z, hz, rfl⟩ := hx
  exact ⟨m, by omega, z, hz, rfl⟩

theorem mem_unionAt_below {p j k : ℕ} (hjk : j ≤ k) {S : ℕ → Finset ℕ} {x : ℕ} (hS : ∀ m, S m ⊆ Finset.range p)
    (hx : x < j * p) : x ∈ unionAt p k S ↔ x ∈ unionAt p j S := by
  rw [mem_unionAt_iff, mem_unionAt_iff]
  constructor
  · rintro ⟨m, hm, z, hz, rfl⟩
    refine ⟨m, ?_, z, hz, rfl⟩
    by_contra hmj
    have : j * p ≤ m * p := Nat.mul_le_mul_right _ (by omega)
    omega
  · rintro ⟨m, hm, z, hz, rfl⟩
    exact ⟨m, by omega, z, hz, rfl⟩

/-- **The context of a positive head at the grid `j p` of an exterior is the union of the bands
before `j`**, as sets of rows and of columns. -/
theorem extProfile_head_context (h : ExtOK p I C lab k) (hk : 0 < k) {j : ℕ} (hj : 0 < j)
    (hjk : j < k) (hcol : lab j ≠ Band.absent) (hnr : lab j ≠ Band.add 0) :
    ∃ (pr m b : ℕ) (hn : pr + (m + (b + 1)) = (unionAt p k (rowsB I lab k)).card)
      (hs : Split (fun i => (extProfile h hk).xi (Fin.cast hn i).succ)
        (fun i => (extProfile h hk).zeta (Fin.cast hn i).castSucc)),
      (profileForwardCoframe (extProfile h hk)).coeff (j * p) =
        -((-1) ^ m * iota (splice hs.B hs.K hs.B_norm hs.K_norm).schur /
          (iota (rawMatrix hh (fun i : Fin m => rowSeq hs.K i)
            (fun i : Fin m => colSeq hs.K (i + 1))).det * iota hs.B.schur)) ∧
      (∀ x : ℤ, (∃ t : Fin m, lowerList (fun i => (extProfile h hk).xi (Fin.cast hn i).succ) t = x) ↔
        ∃ y : ℕ, y ∈ unionAt p j (rowsB I lab k) ∧ (y : ℤ) = x) ∧
      (∀ x : ℤ, (∃ t : Fin m, lowerList (fun i => (extProfile h hk).zeta (Fin.cast hn i).castSucc) t = x) ↔
        ∃ y : ℕ, y ∈ unionAt p j (colsB C lab k) ∧ (y : ℤ) = x) := by
  classical
  have hjp : 0 < j * p := Nat.mul_pos hj h.hp
  have hcut : ∀ i : Fin (unionAt p k (rowsB I lab k)).card,
      (extProfile h hk).xi i.succ < ((j * p : ℕ) : ℤ) ↔
        (extProfile h hk).zeta i.castSucc < ((j * p : ℕ) : ℤ) := fun i => by
    have := ext_square_cut h hk hj hjk.le i
    simpa using this
  have hcolx : ∃ i : Fin (unionAt p k (rowsB I lab k)).card,
      (extProfile h hk).zeta i.castSucc = ((j * p : ℕ) : ℤ) := by
    refine (flagProfile_col_mem _ _ _ _ _ _ _ _ _ _ _ (j * p) hjp).mpr ?_
    refine mem_unionAt_iff.mpr ⟨j, hjk, 0, ?_, by simp⟩
    unfold colsB
    rw [if_pos hjk]
    simp only [bandOf, Nat.pos_iff_ne_zero.mp hj, if_false]
    revert hcol
    generalize lab j = L
    cases L <;> simp [Band.cols]
  have hrowx : ∀ i : Fin (unionAt p k (rowsB I lab k)).card,
      (extProfile h hk).xi i.succ ≠ ((j * p : ℕ) : ℤ) := by
    intro i hi
    have hrow : ∃ i : Fin (unionAt p k (rowsB I lab k)).card,
        (extProfile h hk).xi i.succ = ((j * p : ℕ) : ℤ) := ⟨i, hi⟩
    have hmem := (flagProfile_row_mem _ _ _ _ _ _ _ _ _ _ _ (j * p)).mp hrow
    obtain ⟨m, hm, z, hz, hzm⟩ := mem_unionAt_iff.mp hmem
    have hzp : z < p := Finset.mem_range.mp (rowsB_subset h m hz)
    have hmk : m < k := hm
    unfold rowsB at hz
    rw [if_pos hmk] at hz
    have hid := idx_unique (j := j) (a := m) (y := 0) (x := z) h.hp hzp (by omega)
    obtain ⟨rfl, rfl⟩ := hid
    simp only [bandOf, Nat.pos_iff_ne_zero.mp hj, if_false] at hz
    revert hz hnr
    generalize lab j = L
    cases L with
    | absent => intro _ hz; exact absurd (Finset.mem_Icc.mp (h.hI hz)).1 (by omega)
    | del q => intro _ hz; exact absurd (Finset.mem_Icc.mp (h.hI hz)).1 (by omega)
    | add q =>
      intro hq hz
      simp only [Band.rows, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact absurd rfl hq
      · exact absurd (Finset.mem_Icc.mp (h.hI hz)).1 (by omega)
  obtain ⟨pr, m, b, hn, hs, hcoef, hI', hC'⟩ :=
    profile_head_context (extProfile h hk) (j * p) hjp hcut hcolx hrowx
  refine ⟨pr, m, b, hn, hs, hcoef, fun x => ?_, fun x => ?_⟩
  · rw [hI']
    constructor
    · rintro ⟨hxr, hxL⟩
      have hx0 : 0 ≤ x := by
        obtain ⟨i, hi⟩ := hxr
        have := (extProfile h hk).xi_pos i.succ
        omega
      obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = (y : ℤ) := ⟨x.toNat, (Int.toNat_of_nonneg hx0).symm⟩
      refine ⟨y, ?_, rfl⟩
      have hmem := (flagProfile_row_mem _ _ _ _ _ _ _ _ _ _ _ y).mp hxr
      have hy : y < j * p := by exact_mod_cast hxL
      exact (mem_unionAt_below hjk.le (fun m => rowsB_subset h m) hy).mp hmem
    · rintro ⟨y, hy, rfl⟩
      have hyl : y < j * p := by
        obtain ⟨m', hm', z, hz, rfl⟩ := mem_unionAt_iff.mp hy
        have hzp : z < p := Finset.mem_range.mp (rowsB_subset h m' hz)
        have : (m' + 1) * p ≤ j * p := Nat.mul_le_mul_right _ hm'
        rw [Nat.add_mul] at this
        omega
      have hmem := (mem_unionAt_below hjk.le (fun m => rowsB_subset h m) hyl).mpr hy
      exact ⟨(flagProfile_row_mem _ _ _ _ _ _ _ _ _ _ _ y).mpr hmem, by exact_mod_cast hyl⟩
  · rw [hC']
    constructor
    · rintro ⟨hxr, hxL⟩
      have hx0 : 0 ≤ x := by
        obtain ⟨i, hi⟩ := hxr
        have h1 := (extProfile h hk).zeta_strictAnti (Fin.castSucc_lt_last i)
        have := (extProfile h hk).zeta_last
        omega
      obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = (y : ℤ) := ⟨x.toNat, (Int.toNat_of_nonneg hx0).symm⟩
      have hy0 : 0 < y := by
        obtain ⟨i, hi⟩ := hxr
        have h1 := (extProfile h hk).zeta_strictAnti (Fin.castSucc_lt_last i)
        have := (extProfile h hk).zeta_last
        omega
      refine ⟨y, ?_, rfl⟩
      have hmem := (flagProfile_col_mem _ _ _ _ _ _ _ _ _ _ _ y hy0).mp hxr
      have hy : y < j * p := by exact_mod_cast hxL
      exact (mem_unionAt_below hjk.le (fun m => colsB_subset h m) hy).mp hmem
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨m', hm', z, hz, hyz⟩ := mem_unionAt_iff.mp hy
      have hzp : z < p := Finset.mem_range.mp (colsB_subset h m' hz)
      have hyl : y < j * p := by
        rw [← hyz]
        have : (m' + 1) * p ≤ j * p := Nat.mul_le_mul_right _ hm'
        rw [Nat.add_mul] at this
        omega
      have hy0 : 0 < y := colsB_pos h (mem_unionAt_below_mono hjk.le hy)
      have hmem := (mem_unionAt_below hjk.le (fun m => colsB_subset h m) hyl).mpr hy
      exact ⟨(flagProfile_col_mem _ _ _ _ _ _ _ _ _ _ _ y hy0).mpr hmem, by exact_mod_cast hyl⟩

/-- **The series coefficient at a positive head is `Ψ_K(B)`.** -/
theorem gridU_head (h : ExtOK p I C lab k) (hk : 0 < k) {j : ℕ} (hj : 0 < j)
    (hjk : j < k) (hcol : lab j ≠ Band.absent) (hnr : lab j ≠ Band.add 0) :
    ∃ (pr m b : ℕ) (hn : pr + (m + (b + 1)) = (unionAt p k (rowsB I lab k)).card)
      (hs : Split (fun i => (extProfile h hk).xi (Fin.cast hn i).succ)
        (fun i => (extProfile h hk).zeta (Fin.cast hn i).castSucc)),
      gridU p iotaLetters (baseCoframe h hk) lab j =
        -((-1) ^ m * iota (splice hs.B hs.K hs.B_norm hs.K_norm).schur /
          (iota (rawMatrix hh (fun i : Fin m => rowSeq hs.K i)
            (fun i : Fin m => colSeq hs.K (i + 1))).det * iota hs.B.schur)) := by
  obtain ⟨pr, m, b, hn, hs, hcoef⟩ := extProfile_head_coeff h hk hj hjk hcol hnr
  refine ⟨pr, m, b, hn, hs, ?_⟩
  rw [← extCoframe_grid_coeff h hk (ext_nonvanishing h hk) hjk]
  exact hcoef

end Recurrence

end SkewRestorationBash
