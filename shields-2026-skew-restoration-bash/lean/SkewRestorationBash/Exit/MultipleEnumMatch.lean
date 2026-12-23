/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleWindowMatch
import SkewRestorationBash.Exit.MultipleJTCuts
import SkewRestorationBash.Exit.MultipleWindowPositions

/-!
# Periodic position sets give the index shift of two windows

For a strictly decreasing list of positions, the indices whose position lies in a window
`[a, a + len)` form an interval `[lo, hi)`, with `lo` the number of positions at or above `a + len`
and `hi` the number at or above `a`.  Two such lists whose positions in the two windows are translates
of each other (`a + x` is a position iff `a' + x` is) have windows of equal size, and the position of
the `t`-th index from the top of one window, counted from its start, equals that of the other.
-/

open Finset

namespace SkewRestorationBash

section Enum

variable {n n' : ℕ}

/-- The indices of a decreasing list whose value is at least `g` form an initial segment. -/
theorem le_iff_lt_count (f : Fin n → ℕ) (hf : Antitone f) (g : ℕ) (k : Fin n) :
    g ≤ f k ↔ k.val < (univ.filter fun i => g ≤ f i).card := by
  have := filter_le_antitone (fun i => (f i : ℤ)) (fun i j hij => Nat.cast_le.mpr (hf hij))
    (g : ℤ) k
  simpa [Nat.cast_le] using this

/-- The window of a strictly decreasing list is an interval of indices. -/
theorem window_interval (f : Fin n → ℕ) (hf : Antitone f) (a len : ℕ) (i : Fin n) :
    (a ≤ f i ∧ f i < a + len) ↔
      (univ.filter fun k => a + len ≤ f k).card ≤ i.val ∧
        i.val < (univ.filter fun k => a ≤ f k).card := by
  have h1 := le_iff_lt_count f hf a i
  have h2 := le_iff_lt_count f hf (a + len) i
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨not_lt.mp (fun h => absurd (h2.mpr h) (not_le.mpr hb)), h1.mp ha⟩
  · rintro ⟨ha, hb⟩
    exact ⟨h1.mpr hb, not_le.mp (fun h => absurd (h2.mp h) (not_lt.mpr ha))⟩

/-- The number of indices of the window is `hi - lo`. -/
theorem window_card (f : Fin n → ℕ) (hf : Antitone f) (a len : ℕ) :
    (univ.filter fun i : Fin n => a ≤ f i ∧ f i < a + len).card =
      (univ.filter fun k => a ≤ f k).card - (univ.filter fun k => a + len ≤ f k).card := by
  set lo := (univ.filter fun k => a + len ≤ f k).card with hlo
  set hi := (univ.filter fun k => a ≤ f k).card with hhi
  have hle : hi ≤ n := by
    have := card_le_univ (univ.filter fun k : Fin n => a ≤ f k)
    simpa using this
  have himg : (univ.filter fun i : Fin n => a ≤ f i ∧ f i < a + len).image Fin.val =
      Finset.Ico lo hi := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi', rfl⟩
      exact (window_interval f hf a len i).mp hi'
    · rintro ⟨h1, h2⟩
      refine ⟨⟨x, by omega⟩, (window_interval f hf a len ⟨x, by omega⟩).mpr ⟨h1, h2⟩, rfl⟩
  have := card_image_of_injective (univ.filter fun i : Fin n => a ≤ f i ∧ f i < a + len)
    Fin.val_injective
  rw [himg, Nat.card_Ico] at this
  exact this.symm

/-- The set of local positions of a window. -/
theorem localSet_card (f : Fin n → ℕ) (hf : StrictAnti f) (a len : ℕ) :
    ((range len).filter fun x => ∃ i, f i = a + x).card =
      (univ.filter fun k => a ≤ f k).card - (univ.filter fun k => a + len ≤ f k).card := by
  rw [← window_card f hf.antitone a len]
  have : ((range len).filter fun x => ∃ i, f i = a + x) =
      (univ.filter fun i : Fin n => a ≤ f i ∧ f i < a + len).image (fun i => f i - a) := by
    ext x
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hx, i, hi⟩
      exact ⟨i, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact ⟨by omega, i, by omega⟩
  rw [this]
  apply card_image_of_injOn
  intro i hi j hj hij
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hj
  exact hf.injective (by simp only at hij; omega)

set_option maxHeartbeats 800000 in
/-- **Periodic position sets give the index shift of two windows.** -/
theorem enum_forward (f : Fin n → ℕ) (hf : StrictAnti f) (f' : Fin n' → ℕ) (hf' : StrictAnti f')
    (a a' len : ℕ)
    (hset : ∀ x < len, (∃ i, f i = a + x) ↔ (∃ i', f' i' = a' + x)) :
    (univ.filter fun k => a ≤ f k).card - (univ.filter fun k => a + len ≤ f k).card =
      (univ.filter fun k => a' ≤ f' k).card - (univ.filter fun k => a' + len ≤ f' k).card ∧
    ∀ i : Fin n, a ≤ f i → f i < a + len → ∃ i' : Fin n', a' ≤ f' i' ∧ f' i' < a' + len ∧
      i'.val + (univ.filter fun k => a ≤ f k).card =
        i.val + (univ.filter fun k => a' ≤ f' k).card ∧ f' i' + a = f i + a' := by
  classical
  set hi := (univ.filter fun k => a ≤ f k).card with hhi
  set lo := (univ.filter fun k => a + len ≤ f k).card with hlo
  set hi' := (univ.filter fun k => a' ≤ f' k).card with hhi'
  set lo' := (univ.filter fun k => a' + len ≤ f' k).card with hlo'
  set s := (range len).filter (fun x => ∃ i, f i = a + x) with hs
  have hs' : s = (range len).filter (fun x => ∃ i', f' i' = a' + x) := by
    ext x
    simp only [hs, mem_filter, mem_range]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, (hset x hx).mp h⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, (hset x hx).mpr h⟩
  have hc : hi - lo = hi' - lo' := by
    rw [← localSet_card f hf a len, ← localSet_card f' hf' a' len, ← hs, hs']
  have hcs : s.card = hi - lo := localSet_card f hf a len
  have hcs' : s.card = hi' - lo' := by
    rw [hs']; exact localSet_card f' hf' a' len
  have hhin : hi ≤ n := by
    have := card_le_univ (univ.filter fun k : Fin n => a ≤ f k)
    simpa using this
  have hhin' : hi' ≤ n' := by
    have := card_le_univ (univ.filter fun k : Fin n' => a' ≤ f' k)
    simpa using this
  refine ⟨hc, fun i h1 h2 => ?_⟩
  have hw := (window_interval f hf.antitone a len i).mp ⟨h1, h2⟩
  have hlohi : lo ≤ hi := by omega
  -- the enumerations
  let E : Fin (hi - lo) → ℕ := fun t => f ⟨hi - 1 - t.val, by omega⟩ - a
  let E' : Fin (hi - lo) → ℕ := fun t => f' ⟨hi' - 1 - t.val, by omega⟩ - a'
  have hwin : ∀ t : Fin (hi - lo), a ≤ f ⟨hi - 1 - t.val, by omega⟩ ∧
      f ⟨hi - 1 - t.val, by omega⟩ < a + len := fun t =>
    (window_interval f hf.antitone a len ⟨hi - 1 - t.val, by omega⟩).mpr ⟨by simp; omega,
      by simp; omega⟩
  have hwin' : ∀ t : Fin (hi - lo), a' ≤ f' ⟨hi' - 1 - t.val, by omega⟩ ∧
      f' ⟨hi' - 1 - t.val, by omega⟩ < a' + len := fun t =>
    (window_interval f' hf'.antitone a' len ⟨hi' - 1 - t.val, by omega⟩).mpr ⟨by simp; omega,
      by simp; omega⟩
  have hEs : ∀ t, E t ∈ s := by
    intro t
    simp only [hs, mem_filter, mem_range, E]
    exact ⟨by have := hwin t; omega, ⟨⟨hi - 1 - t.val, by omega⟩, by have := hwin t; omega⟩⟩
  have hEs' : ∀ t, E' t ∈ s := by
    intro t
    rw [hs']
    simp only [mem_filter, mem_range, E']
    exact ⟨by have := hwin' t; omega, ⟨⟨hi' - 1 - t.val, by omega⟩, by have := hwin' t; omega⟩⟩
  have hmono : StrictMono E := by
    intro t t' htt
    have hlt : (⟨hi - 1 - t'.val, by omega⟩ : Fin n) < ⟨hi - 1 - t.val, by omega⟩ := by
      simp only [Fin.mk_lt_mk]; have := t'.isLt; omega
    have := hf hlt
    have h1 := hwin t
    have h2 := hwin t'
    simp only [E]; omega
  have hmono' : StrictMono E' := by
    intro t t' htt
    have hlt : (⟨hi' - 1 - t'.val, by omega⟩ : Fin n') < ⟨hi' - 1 - t.val, by omega⟩ := by
      simp only [Fin.mk_lt_mk]; have := t'.isLt; omega
    have := hf' hlt
    have h1 := hwin' t
    have h2 := hwin' t'
    simp only [E']; omega
  have e1 := Finset.orderEmbOfFin_unique hcs hEs hmono
  have e2 := Finset.orderEmbOfFin_unique hcs hEs' hmono'
  have hEE : ∀ t, E t = E' t := fun t => by rw [e1, e2]
  -- the index of i from the top
  have ht : hi - 1 - i.val < hi - lo := by omega
  let t : Fin (hi - lo) := ⟨hi - 1 - i.val, ht⟩
  have hit : (⟨hi - 1 - t.val, by omega⟩ : Fin n) = i := by
    apply Fin.ext; simp only [t]; omega
  refine ⟨⟨hi' - 1 - t.val, by omega⟩, (hwin' t).1, (hwin' t).2, ?_, ?_⟩
  · simp only [t]; omega
  · have := hEE t
    simp only [E, E', hit] at this
    have h3 := (hwin' t).1
    omega

/-- Equal cut conditions give equal counts. -/
theorem count_eq_of_cut (f g : Fin n → ℕ) (L : ℕ) (h : ∀ i, f i < L ↔ g i < L) :
    (univ.filter fun k => L ≤ f k).card = (univ.filter fun k => L ≤ g k).card := by
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  rw [← not_lt, ← not_lt, h i]

set_option maxHeartbeats 800000 in
/-- **The index shift between two windows of boards with periodic position sets.**  For rows `f`,
`g` (columns) and `f'`, `g'` of two retained boards, strictly decreasing and with the same square cuts
at the two ends of their windows, whose row and column positions in the two windows are translates,
the index shift `Δ = hi' - hi` carries each window to the other with the same local row and
column positions. -/
theorem shift_data (f g : Fin n → ℕ) (f' g' : Fin n' → ℕ) (hf : StrictAnti f) (hg : StrictAnti g)
    (hf' : StrictAnti f') (hg' : StrictAnti g') (a a' len : ℕ)
    (hcut : ∀ i, (f i < a ↔ g i < a) ∧ (f i < a + len ↔ g i < a + len))
    (hcut' : ∀ i, (f' i < a' ↔ g' i < a') ∧ (f' i < a' + len ↔ g' i < a' + len))
    (hsetf : ∀ x < len, (∃ i, f i = a + x) ↔ (∃ i', f' i' = a' + x))
    (hsetg : ∀ x < len, (∃ i, g i = a + x) ↔ (∃ i', g' i' = a' + x))
    (hhi : (univ.filter fun k => a ≤ f k).card ≤ (univ.filter fun k => a' ≤ f' k).card) :
    ∃ Δ : ℕ,
      (∀ i : Fin n, a ≤ f i → f i < a + len →
        ∃ i' : Fin n', i'.val = i.val + Δ ∧ a' ≤ f' i' ∧ f' i' < a' + len ∧
          f' i' + a = f i + a' ∧ g' i' + a = g i + a') ∧
      (∀ i' : Fin n', a' ≤ f' i' → f' i' < a' + len →
        ∃ i : Fin n, i'.val = i.val + Δ ∧ a ≤ f i ∧ f i < a + len) := by
  refine ⟨(univ.filter fun k => a' ≤ f' k).card - (univ.filter fun k => a ≤ f k).card, ?_, ?_⟩
  · intro i h1 h2
    obtain ⟨-, hr⟩ := enum_forward f hf f' hf' a a' len hsetf
    obtain ⟨i', h1', h2', h3, h4⟩ := hr i h1 h2
    have hgi : a ≤ g i ∧ g i < a + len :=
      ⟨by rw [← not_lt, ← (hcut i).1, not_lt]; exact h1,
        by rw [← (hcut i).2]; exact h2⟩
    obtain ⟨-, hc⟩ := enum_forward g hg g' hg' a a' len hsetg
    obtain ⟨i'', hg1, hg2, hg3, hg4⟩ := hc i hgi.1 hgi.2
    have hc1 : (univ.filter fun k => a ≤ g k).card = (univ.filter fun k => a ≤ f k).card :=
      (count_eq_of_cut f g a fun k => (hcut k).1).symm
    have hc2 : (univ.filter fun k => a' ≤ g' k).card = (univ.filter fun k => a' ≤ f' k).card :=
      (count_eq_of_cut f' g' a' fun k => (hcut' k).1).symm
    rw [hc1, hc2] at hg3
    have hii : i'' = i' := Fin.ext (by omega)
    subst hii
    exact ⟨i'', by omega, h1', h2', h4, hg4⟩
  · intro i' h1 h2
    obtain ⟨-, hr⟩ := enum_forward f' hf' f hf a' a len (fun x hx => (hsetf x hx).symm) 
    obtain ⟨i, h1', h2', h3, -⟩ := hr i' h1 h2
    exact ⟨i, by omega, h1', h2'⟩

end Enum

section Blocks

open SkewCornerDescent.Matrix Shields

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- **The normalized blocks of two windows with periodic position sets agree.**  The rows and the
columns of both boards are strictly decreasing in the index, the row and column positions inside
the two windows are translates, and the first board's window is not lower than the second's in
the index (`hhi`). -/
theorem periodic_window_blocks {N N' n n' d : ℕ} {J J' : Type*} [Fintype J] [Fintype J']
    [DecidableEq J] [DecidableEq J'] {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)}
    (W : ResidueChildWindow c N (d + 1) (Fin n) J r s)
    (W' : ResidueChildWindow c N' (d + 1) (Fin n') J' r' s')
    (hf : StrictAnti fun i => (W.rows i).val) (hg : StrictAnti fun i => (W.cols i).val)
    (hf' : StrictAnti fun i => (W'.rows i).val) (hg' : StrictAnti fun i => (W'.cols i).val)
    (hsetf : ∀ x < d + 1, (∃ i, (W.rows i).val = W.start + x) ↔
      (∃ i', (W'.rows i').val = W'.start + x))
    (hsetg : ∀ x < d + 1, (∃ i, (W.cols i).val = W.start + x) ↔
      (∃ i', (W'.cols i').val = W'.start + x))
    (hhi : (univ.filter fun k => W.start ≤ (W.rows k).val).card ≤
      (univ.filter fun k => W'.start ≤ (W'.rows k).val).card)
    (g : ℕ → OtherField c.top) (g0 : g 0 = 1) :
    (normalizedInverse (toeplitzGaugeUnit N g0) W.negative).submatrix
        (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse (toeplitzGaugeUnit N' g0) W'.negative).submatrix
        (strideWindow W'.fits) (strideWindow W'.fits) := by
  obtain ⟨Δ, hfwd, hbwd⟩ := shift_data (fun i => (W.rows i).val) (fun i => (W.cols i).val)
    (fun i => (W'.rows i).val) (fun i => (W'.cols i).val) hf hg hf' hg' W.start W'.start (d + 1)
    (fun i => ⟨W.first_cut i, W.last_cut i⟩) (fun i => ⟨W'.first_cut i, W'.last_cut i⟩)
    hsetf hsetg hhi
  exact window_blocks_eq_of_shift c W W' Δ
    (fun i h1 h2 => by
      obtain ⟨i', a1, a2, a3, a4, a5⟩ := hfwd i h1 h2
      exact ⟨i', a1, a2, a3, a4, a5⟩)
    (fun i' h1 h2 => hbwd i' h1 h2) g g0

end Blocks

section GapWindows

open SkewCornerDescent.Matrix Shields

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- **The gap windows of two profiles with the same flag positions have the same normalized
block.**  The windows are those `exists_gap_window` returns, with rows and columns the probe rows
and columns of the profile; the flag position sets of the two windows are translates, as in
`GapPositions`; and `hhi` orders the windows in the index. -/
theorem gap_window_blocks_eq {n n' d : ℕ} {J J' : Type*} [Fintype J] [Fintype J'] [DecidableEq J]
    [DecidableEq J'] {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)}
    (Qc : CornerGluing.Profile n) (Qc' : CornerGluing.Profile n')
    (W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n) J r s)
    (W' : ResidueChildWindow c ((Qc'.topVar : ℕ) + 1) (d + 1) (Fin n') J' r' s')
    (hWr : W.rows = (Fin.succEmb n).trans (residueProbeRows Qc))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Qc))
    (hWr' : W'.rows = (Fin.succEmb n').trans (residueProbeRows Qc'))
    (hWc' : W'.cols = Fin.castSuccEmb.trans (residueProbeCols Qc'))
    (hrows : ∀ x : Fin (d + 1), ((W.start + x.val : ℕ) : ℤ) ∈
        Set.range (fun k : Fin n => Qc.xi k.succ) ↔
      ((W'.start + x.val : ℕ) : ℤ) ∈ Set.range (fun k : Fin n' => Qc'.xi k.succ))
    (hcols : ∀ x : Fin (d + 1), ((W.start + x.val : ℕ) : ℤ) ∈
        Set.range (fun k : Fin n => Qc.zeta k.castSucc) ↔
      ((W'.start + x.val : ℕ) : ℤ) ∈ Set.range (fun k : Fin n' => Qc'.zeta k.castSucc))
    (hhi : (univ.filter fun k => W.start ≤ (W.rows k).val).card ≤
      (univ.filter fun k => W'.start ≤ (W'.rows k).val).card)
    (g : ℕ → OtherField c.top) (g0 : g 0 = 1) :
    (normalizedInverse (toeplitzGaugeUnit ((Qc.topVar : ℕ) + 1) g0) W.negative).submatrix
        (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse (toeplitzGaugeUnit ((Qc'.topVar : ℕ) + 1) g0) W'.negative).submatrix
        (strideWindow W'.fits) (strideWindow W'.fits) := by
  have hv (i : Fin n) : (((W.rows i).val : ℕ) : ℤ) = Qc.xi i.succ := by
    rw [hWr]; exact probe_rows_val Qc i.succ
  have hv' (i : Fin n') : (((W'.rows i).val : ℕ) : ℤ) = Qc'.xi i.succ := by
    rw [hWr']; exact probe_rows_val Qc' i.succ
  have hw (i : Fin n) : (((W.cols i).val : ℕ) : ℤ) = Qc.zeta i.castSucc := by
    rw [hWc]; exact probe_cols_val Qc i.castSucc
  have hw' (i : Fin n') : (((W'.cols i).val : ℕ) : ℤ) = Qc'.zeta i.castSucc := by
    rw [hWc']; exact probe_cols_val Qc' i.castSucc
  have sa : ∀ {m} (F : Fin m → ℤ) (hF : StrictAnti F) (G : Fin m → ℕ)
      (hG : ∀ i, ((G i : ℕ) : ℤ) = F i), StrictAnti G := by
    intro m F hF G hG i j hij
    have := hF hij
    rw [← hG, ← hG] at this
    exact_mod_cast this
  refine periodic_window_blocks c W W' (sa _ (fun i j hij => Qc.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hij)) _ hv)
    (sa _ (fun i j hij => Qc.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hij)) _ hw)
    (sa _ (fun i j hij => Qc'.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hij)) _ hv')
    (sa _ (fun i j hij => Qc'.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hij)) _ hw')
    ?_ ?_ hhi g g0
  · intro x hx
    have := hrows ⟨x, hx⟩
    constructor
    · rintro ⟨i, hi⟩
      have h1 := hv i
      obtain ⟨i', hi'⟩ := this.mp ⟨i, by
        show Qc.xi i.succ = ((W.start + x : ℕ) : ℤ)
        omega⟩
      have h2 := hv' i'
      have h3 : Qc'.xi i'.succ = ((W'.start + x : ℕ) : ℤ) := hi'
      exact ⟨i', by omega⟩
    · rintro ⟨i', hi'⟩
      have h1 := hv' i'
      obtain ⟨i, hi⟩ := this.mpr ⟨i', by
        show Qc'.xi i'.succ = ((W'.start + x : ℕ) : ℤ)
        omega⟩
      have h2 := hv i
      have h3 : Qc.xi i.succ = ((W.start + x : ℕ) : ℤ) := hi
      exact ⟨i, by omega⟩
  · intro x hx
    have := hcols ⟨x, hx⟩
    constructor
    · rintro ⟨i, hi⟩
      have h1 := hw i
      obtain ⟨i', hi'⟩ := this.mp ⟨i, by
        show Qc.zeta i.castSucc = ((W.start + x : ℕ) : ℤ)
        omega⟩
      have h2 := hw' i'
      have h3 : Qc'.zeta i'.castSucc = ((W'.start + x : ℕ) : ℤ) := hi'
      exact ⟨i', by omega⟩
    · rintro ⟨i', hi'⟩
      have h1 := hw' i'
      obtain ⟨i, hi⟩ := this.mpr ⟨i', by
        show Qc'.zeta i'.castSucc = ((W'.start + x : ℕ) : ℤ)
        omega⟩
      have h2 := hw i
      have h3 : Qc.zeta i.castSucc = ((W.start + x : ℕ) : ℤ) := hi
      exact ⟨i, by omega⟩

end GapWindows

section NoOrder

open SkewCornerDescent.Matrix Shields

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- **`gap_window_blocks_eq` without the order hypothesis.**  One of the two windows is not lower than
the other in the index; the statement is symmetric. -/
theorem gap_window_blocks_eq' {n n' d : ℕ} {J J' : Type*} [Fintype J] [Fintype J'] [DecidableEq J]
    [DecidableEq J'] {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)}
    (Qc : CornerGluing.Profile n) (Qc' : CornerGluing.Profile n')
    (W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n) J r s)
    (W' : ResidueChildWindow c ((Qc'.topVar : ℕ) + 1) (d + 1) (Fin n') J' r' s')
    (hWr : W.rows = (Fin.succEmb n).trans (residueProbeRows Qc))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Qc))
    (hWr' : W'.rows = (Fin.succEmb n').trans (residueProbeRows Qc'))
    (hWc' : W'.cols = Fin.castSuccEmb.trans (residueProbeCols Qc'))
    (hrows : ∀ x : Fin (d + 1), ((W.start + x.val : ℕ) : ℤ) ∈
        Set.range (fun k : Fin n => Qc.xi k.succ) ↔
      ((W'.start + x.val : ℕ) : ℤ) ∈ Set.range (fun k : Fin n' => Qc'.xi k.succ))
    (hcols : ∀ x : Fin (d + 1), ((W.start + x.val : ℕ) : ℤ) ∈
        Set.range (fun k : Fin n => Qc.zeta k.castSucc) ↔
      ((W'.start + x.val : ℕ) : ℤ) ∈ Set.range (fun k : Fin n' => Qc'.zeta k.castSucc))
    (g : ℕ → OtherField c.top) (g0 : g 0 = 1) :
    (normalizedInverse (toeplitzGaugeUnit ((Qc.topVar : ℕ) + 1) g0) W.negative).submatrix
        (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse (toeplitzGaugeUnit ((Qc'.topVar : ℕ) + 1) g0) W'.negative).submatrix
        (strideWindow W'.fits) (strideWindow W'.fits) := by
  rcases le_total (univ.filter fun k => W.start ≤ (W.rows k).val).card
      (univ.filter fun k => W'.start ≤ (W'.rows k).val).card with h | h
  · exact gap_window_blocks_eq c Qc Qc' W W' hWr hWc hWr' hWc' hrows hcols h g g0
  · exact (gap_window_blocks_eq c Qc' Qc W' W hWr' hWc' hWr hWc (fun x => (hrows x).symm)
      (fun x => (hcols x).symm) h g g0).symm

end NoOrder

end SkewRestorationBash
