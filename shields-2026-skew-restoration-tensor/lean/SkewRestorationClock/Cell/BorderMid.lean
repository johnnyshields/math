/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/BorderMid.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyBorderFirst

/-!
# An interior border as a `BorderHeads`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "The two source ends may belong to an internal link."

For a mate `D` with occurrences `0, …, r - 1` of a prime of span `s` and an interior border
`Z_{k+1}` (`k + 1 < r`), the left end is the board `L` of the child `k` (span `s`, cut at `t = s`)
and the right end is the turn `Y` of the board of the child `k + 1`.  `borderHeads_mid` gives the
`BorderHeads` of such a border from the padded inverse `Z` with the window selections of the border:
the cut of `Z` after the left child and before the right child follows from the balance of the
eliminated block at the openings and closings (`cut_of_window`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino SkewRestorationClock.Grid Matrix
  PowerSeries MvPolynomial

/-- The positions of `S` below `b` split at `a ≤ b`. -/
theorem card_below_window (S : Finset ℕ) {a b : ℕ} (hab : a ≤ b) :
    (below S b).card = (below S a).card + (window S a b).card := by
  unfold below window above
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : x < a
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨⟨h1, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, h3⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx hx'
    omega

/-- **The count of a window selection**: if the selection `S` of the board of span `m` is the
shifted window `[a₀, hi)` of `Q`, the number of its positions `≤ x₀` is the size of the window
`[a₀, a₀ + x₀ + 1)` of `Q`. -/
theorem cnt_of_window {m a₀ x₀ hi : ℕ} (hx₀ : x₀ < m + 1) (hhi : a₀ + x₀ + 1 ≤ hi)
    {S : Finset (Fin (m + 1))} {Q : Finset ℕ}
    (hS : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ S ↔ a₀ + x ∈ window Q a₀ hi) :
    cnt S x₀ = (window Q a₀ (a₀ + x₀ + 1)).card := by
  classical
  have h1 : cnt S x₀ = (((window Q a₀ (a₀ + x₀ + 1)).image (· - a₀)).filter (· ≤ x₀)).card := by
    refine cnt_eq_filter S _ (by omega) (fun c hc => ?_)
    constructor
    · rintro ⟨hc', hm⟩
      have := (hS c hc').1 hm
      simp only [window, above, Finset.mem_filter] at this
      refine Finset.mem_image.2 ⟨a₀ + c, ?_, by omega⟩
      simp only [window, above, Finset.mem_filter]
      exact ⟨⟨this.1.1, this.1.2⟩, by omega⟩
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      simp only [window, above, Finset.mem_filter] at hy
      have hc' : y - a₀ < m + 1 := by omega
      refine ⟨hc', (hS _ hc').2 ?_⟩
      simp only [window, above, Finset.mem_filter]
      refine ⟨⟨?_, by omega⟩, by omega⟩
      have : a₀ + (y - a₀) = y := by omega
      rw [this]; exact hy.1.1
  rw [h1]
  have h2 : ((window Q a₀ (a₀ + x₀ + 1)).image (· - a₀)).filter (· ≤ x₀) =
      (window Q a₀ (a₀ + x₀ + 1)).image (· - a₀) := by
    apply Finset.filter_true_of_mem
    intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    simp only [window, above, Finset.mem_filter] at hy
    omega
  rw [h2]
  refine Finset.card_image_of_injOn (fun y hy y' hy' h => ?_)
  simp only [Finset.coe_filter, Set.mem_setOf_eq, window, above, Finset.mem_filter] at hy hy'
  omega

/-- **A cut from the balance of a window selection.**  If the padded inverse `Z` of span `m` has the
selection of the shifted window `[a₀, hi)` of `Q`, and `Q` is balanced at `a₀` and at
`a₀ + x₀ + 1 ≤ hi`, then `Z` has a cut after `x₀`. -/
theorem cut_of_window {m a₀ x₀ hi : ℕ} (hx₀ : x₀ < m + 1) (hhi : a₀ + x₀ + 1 ≤ hi)
    {Z : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CZ IZ : Finset (Fin (m + 1))}
    (hZ : IsPaddedInverse (mulMat m jtSeries) Z CZ IZ) {Qr Qc : Finset ℕ}
    (hC : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ CZ ↔ a₀ + x ∈ window Qc a₀ hi)
    (hI : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ IZ ↔ a₀ + x ∈ window Qr a₀ hi)
    (hb1 : Bal Qr Qc a₀) (hb2 : Bal Qr Qc (a₀ + x₀ + 1)) (x z : Fin (m + 1))
    (hx : (x : ℕ) ≤ x₀) (hz : x₀ < (z : ℕ)) : Z x z = 0 := by
  have hcnt : cnt IZ x₀ = cnt CZ x₀ := by
    rw [cnt_of_window hx₀ hhi hI, cnt_of_window hx₀ hhi hC]
    have e1 := card_below_window Qr (show a₀ ≤ a₀ + x₀ + 1 by omega)
    have e2 := card_below_window Qc (show a₀ ≤ a₀ + x₀ + 1 by omega)
    unfold Bal at hb1 hb2
    omega
  exact L_cut_zero hZ (fun i c h => Domino.mulMat_lower jtSeries i c h) hcnt hx hz

/-- **An interior border of a mate as a `BorderHeads`.**  `Z` is the padded inverse of the border
`Z_{k+1}` of top `m` with the window selections; the left end is the board of the child `k` (cut
`t = s`), the right end the turn of the board of the child `k + 1`. -/
theorem borderHeads_mid {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∀ k, k < D.r → ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e k = ((ε : ℤ) : Lambda) * f)
    {k : ℕ} (hk : k + 1 < D.r) {m : ℕ} (hm : D.e (k + 1) - D.a (k + 1) = m)
    {Z : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CZ IZ : Finset (Fin (m + 1))}
    (hZ : IsPaddedInverse (mulMat m jtSeries) Z CZ IZ)
    (hCZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ CZ ↔
      D.a (k + 1) + x ∈ window D.Qc (D.a (k + 1)) (D.e (k + 1) + 1))
    (hIZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ IZ ↔
      D.a (k + 1) + x ∈ window D.Qr (D.a (k + 1)) (D.e (k + 1) + 1)) :
    ∃ (B : BorderHeads jtSeries m (s + 1) s s)
      (LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (CYl IYl CYr IYr : Finset (Fin (s + 1))),
      B.Z = Z ∧ B.L = LYl ∧ IsChildBoard D k LYl CYl IYl ∧
        B.Y = antiT LYr ∧ IsChildBoard D (k + 1) LYr CYr IYr := by
  classical
  have hk0 : k < D.r := by omega
  have hea := D.e_eq k hk0
  have hea1 := D.e_eq (k + 1) hk
  have hmono := D.data.a_mono (k + 1) hk
  have hsl := D.s_lt (k + 1) (by omega)
  have hopen := D.data.open_lt (k + 1) hk
  have hem := D.data.e_mono k hk0
  obtain ⟨LYl, CYl, IYl, hYl, hCYl, hIYl⟩ := child_board_sel D hs hk0 hd (hε k hk0)
  obtain ⟨LYr, CYr, IYr, hYr, hCYr, hIYr⟩ := child_board_sel D hs hk hd (hε (k + 1) hk)
  have hmgt : s + 1 ≤ m := by omega
  -- the two cuts of `Z`
  have hcutZ : ∀ x z : Fin (m + 1), (x : ℕ) ≤ s → s < (z : ℕ) → Z x z = 0 := by
    intro x z hx hz
    refine cut_of_window (by omega) (by omega) hZ hCZ hIZ
      (D.data.bal_a (k + 1) (by omega)) ?_ x z hx hz
    have := D.data.bal_e k (by omega)
    rwa [show D.a (k + 1) + s + 1 = D.e k + 1 by omega]
  have hcutR : ∀ x z : Fin (m + 1), (x : ℕ) ≤ m - s - 1 → m - s - 1 < (z : ℕ) → Z x z = 0 := by
    intro x z hx hz
    refine cut_of_window (by omega) (by omega) hZ hCZ hIZ
      (D.data.bal_a (k + 1) (by omega)) ?_ x z hx hz
    have := D.data.bal_a (k + 1 + 1) (by omega)
    rwa [show D.a (k + 1) + (m - s - 1) + 1 = D.a (k + 1 + 1) by omega]
  have hlY : Fin.last s ∉ IYr := by
    intro h
    have := (hIYr s (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    exact D.data.e_not_mem (k + 1) (by omega) (by rw [hea1]; exact this.1.1)
  have hY : IsPaddedInverse (toep (s + 1) jtSeries) (antiT LYr) (IYr.map Fin.revPerm.toEmbedding)
      (CYr.map Fin.revPerm.toEmbedding) := by
    have := isPaddedInverse_antiT hYr
    rwa [← toep_eq_mulMat_gen] at this
  refine ⟨{ Z := Z, CZ := CZ, IZ := IZ, hZ := by rwa [toep_eq_mulMat_gen]
            h0Z := ?_, hlZ := ?_, L := LYl, C := CYl, I := IYl,
            hL := by have := hYl; rwa [← toep_eq_mulMat_gen] at this
            h0 := ?_, ht := by omega, htn := by omega, hcutZ := hcutZ,
            hcutL := fun x z _ hz => absurd z.2 (by omega),
            hC := ?_, hI := ?_, Y := antiT LYr, CY := IYr.map Fin.revPerm.toEmbedding,
            IY := CYr.map Fin.revPerm.toEmbedding, hY := hY, h0Y := ?_, hs := by omega,
            hcutT := ?_, hCY := ?_, hIY := ?_ },
    LYl, LYr, CYl, IYl, CYr, IYr, rfl, rfl, ⟨hYl, hCYl, hIYl⟩, rfl, ⟨hYr, hCYr, hIYr⟩⟩
  · intro h
    have := (hCZ 0 (by omega)).1 h
    simp only [window, above, Finset.mem_filter, add_zero] at this
    exact D.data.a_not_mem (k + 1) (by omega) this.1.1
  · intro h
    have := (hIZ m (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    have e1 : D.a (k + 1) + m = D.e (k + 1) := by omega
    rw [e1] at this
    exact D.data.e_not_mem (k + 1) (by omega) this.1.1
  · intro h
    have := (hCYl 0 (by omega)).1 h
    simp only [window, above, Finset.mem_filter, add_zero] at this
    exact D.data.a_not_mem (k + 1) (by omega) this.1.1
  · intro x
    have hx := x.2
    have e : (Fin.castLE (by omega : s + 1 ≤ m + 1) x) = (⟨x, by omega⟩ : Fin (m + 1)) :=
      Fin.ext rfl
    rw [e, hCZ x (by omega), show (Fin.castLE (by omega : s + 1 ≤ s + 1) x) = x from Fin.ext rfl,
      show x = (⟨(x : ℕ), hx⟩ : Fin (s + 1)) from rfl, hCYl x hx]
    simp only [window, above, Finset.mem_filter]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, h2⟩, by omega⟩
  · intro x
    have hx := x.2
    have e : (Fin.castLE (by omega : s + 1 ≤ m + 1) x) = (⟨x, by omega⟩ : Fin (m + 1)) :=
      Fin.ext rfl
    rw [e, hIZ x (by omega), show (Fin.castLE (by omega : s + 1 ≤ s + 1) x) = x from Fin.ext rfl,
      show x = (⟨(x : ℕ), hx⟩ : Fin (s + 1)) from rfl, hIYl x hx]
    simp only [window, above, Finset.mem_filter]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, h2⟩, by omega⟩
  · intro hm'
    rw [mem_map_rev, Fin.rev_zero] at hm'
    exact hlY hm'
  · intro x z hx hz
    rw [antiT_apply]
    have := x.2; have := z.2
    apply hcutR
    · simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev]; omega
  · intro x
    have hx := x.2
    rw [mem_map_rev, mem_map_rev]
    have e1 : (Fin.castLE (by omega : s + 1 ≤ m + 1) x).rev =
        (⟨m - x, by omega⟩ : Fin (m + 1)) :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE]; omega)
    have e2 : x.rev = (⟨s - x, by omega⟩ : Fin (s + 1)) :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [e1, e2, hIZ (m - x) (by omega), hIYr (s - x) (by omega)]
    have e3 : D.a (k + 1 + 1) + (s - (x : ℕ)) = D.a (k + 1) + (m - x) := by omega
    rw [e3]
    simp only [window, above, Finset.mem_filter]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, by omega⟩, h3⟩
  · intro x
    have hx := x.2
    rw [mem_map_rev, mem_map_rev]
    have e1 : (Fin.castLE (by omega : s + 1 ≤ m + 1) x).rev =
        (⟨m - x, by omega⟩ : Fin (m + 1)) :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE]; omega)
    have e2 : x.rev = (⟨s - x, by omega⟩ : Fin (s + 1)) :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [e1, e2, hCZ (m - x) (by omega), hCYr (s - x) (by omega)]
    have e3 : D.a (k + 1 + 1) + (s - (x : ℕ)) = D.a (k + 1) + (m - x) := by omega
    rw [e3]
    simp only [window, above, Finset.mem_filter]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, by omega⟩, h3⟩

/-- **The last border of a mate as a `BorderHeads` of the turned read.**  The border `Z_{k+1}`
(`D.r = k + 1`) ends at the parent end `e_{k+1} = mH`.  Its turn is the first border of the turned
read: the left end is the turn of the parent board `LH` (cut at `e_k`) and the right end the board
`LYk` of the last child (the turn of the turned child).  `hcutH` is the cut of `LH` after the last
child; `hCH`, `hIH` identify the selection of `LH` after `e_k` with that of the eliminated block. -/
theorem borderHeads_last {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∀ k, k < D.r → ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e k = ((ε : ℤ) : Lambda) * f)
    {k : ℕ} (hrk : D.r = k + 1) {m : ℕ} (hm : D.e (k + 1) - D.a (k + 1) = m)
    {Z : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CZ IZ : Finset (Fin (m + 1))}
    (hZ : IsPaddedInverse (mulMat m jtSeries) Z CZ IZ)
    (hCZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ CZ ↔
      D.a (k + 1) + x ∈ window D.Qc (D.a (k + 1)) (D.e (k + 1) + 1))
    (hIZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ IZ ↔
      D.a (k + 1) + x ∈ window D.Qr (D.a (k + 1)) (D.e (k + 1) + 1))
    {mH : ℕ} (hmH : mH = D.e (k + 1))
    {LH : Matrix (Fin (mH + 1)) (Fin (mH + 1)) LambdaField} {CH IH : Finset (Fin (mH + 1))}
    (hH : IsPaddedInverse (mulMat mH jtSeries) LH CH IH) (hlH : Fin.last mH ∉ IH)
    (hCH : ∀ x (hx : x < mH + 1), D.e k < x → ((⟨x, hx⟩ : Fin (mH + 1)) ∈ CH ↔ x ∈ D.Qc))
    (hIH : ∀ x (hx : x < mH + 1), D.e k < x → ((⟨x, hx⟩ : Fin (mH + 1)) ∈ IH ↔ x ∈ D.Qr))
    (hcutH : ∀ x z : Fin (mH + 1), (x : ℕ) ≤ D.e k → D.e k < (z : ℕ) → LH x z = 0)
    (hgap : s + 1 ≤ m - s) :
    ∃ (B : BorderHeads jtSeries m (mH + 1) (m - s - 1) s)
      (LYk : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CYk IYk : Finset (Fin (s + 1))),
      B.Z = antiT Z ∧ B.L = antiT LH ∧ IsChildBoard D k LYk CYk IYk ∧ B.Y = LYk := by
  classical
  have hk0 : k < D.r := by omega
  have hea := D.e_eq k hk0
  have hea1 : D.e (k + 1) = D.a (k + 1) + (m) := by
    have := D.s_lt (k + 1) (by omega)
    omega
  have hsl := D.s_lt (k + 1) (by omega)
  obtain ⟨LYk, CYk, IYk, hYk, hCYk, hIYk⟩ := child_board_sel D hs hk0 hd (hε k hk0)
  have hmgt : s + 1 ≤ m := by omega
  have hcutZ0 : ∀ x z : Fin (m + 1), (x : ℕ) ≤ s → s < (z : ℕ) → Z x z = 0 := by
    intro x z hx hz
    refine cut_of_window (by omega) (by omega) hZ hCZ hIZ
      (D.data.bal_a (k + 1) (by omega)) ?_ x z hx hz
    have := D.data.bal_e k (by omega)
    rwa [show D.a (k + 1) + s + 1 = D.e k + 1 by omega]
  have hZ' : IsPaddedInverse (toep (m + 1) jtSeries) (antiT Z) (IZ.map Fin.revPerm.toEmbedding)
      (CZ.map Fin.revPerm.toEmbedding) := by
    have := isPaddedInverse_antiT hZ
    rwa [← toep_eq_mulMat_gen] at this
  have hL' : IsPaddedInverse (toep (mH + 1) jtSeries) (antiT LH) (IH.map Fin.revPerm.toEmbedding)
      (CH.map Fin.revPerm.toEmbedding) := by
    have := isPaddedInverse_antiT hH
    rwa [← toep_eq_mulMat_gen] at this
  refine ⟨{ Z := antiT Z, CZ := IZ.map Fin.revPerm.toEmbedding,
            IZ := CZ.map Fin.revPerm.toEmbedding,
            hZ := hZ', h0Z := ?_, hlZ := ?_, L := antiT LH, C := IH.map Fin.revPerm.toEmbedding,
            I := CH.map Fin.revPerm.toEmbedding, hL := hL', h0 := ?_, ht := by omega,
            htn := by omega, hcutZ := ?_, hcutL := ?_, hC := ?_, hI := ?_, Y := LYk, CY := CYk,
            IY := IYk, hY := ?_, h0Y := ?_, hs := by omega, hcutT := ?_, hCY := ?_, hIY := ?_ },
    LYk, CYk, IYk, rfl, rfl, ⟨hYk, hCYk, hIYk⟩, rfl⟩
  · intro h
    rw [mem_map_rev, Fin.rev_zero] at h
    have := (hIZ m (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    have e1 : D.a (k + 1) + m = D.e (k + 1) := by omega
    rw [e1] at this
    exact D.data.e_not_mem (k + 1) (by omega) this.1.1
  · intro h
    rw [mem_map_rev] at h
    have := (hCZ 0 (by omega)).1 (by simpa using h)
    simp only [window, above, Finset.mem_filter, add_zero] at this
    exact D.data.a_not_mem (k + 1) (by omega) this.1.1
  · intro h
    rw [mem_map_rev, Fin.rev_zero] at h
    exact hlH h
  · intro x z hx hz
    rw [antiT_apply]
    have := x.2; have := z.2
    apply hcutZ0
    · simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev]; omega
  · intro x z hx hz
    rw [antiT_apply]
    have := x.2; have := z.2
    apply hcutH
    · simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev]; omega
  · intro x
    have hx := x.2
    rw [mem_map_rev, mem_map_rev]
    have e1 : (Fin.castLE (by omega : m - s - 1 + 1 ≤ m + 1) x).rev =
        (⟨m - x, by omega⟩ : Fin (m + 1)) :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE]; omega)
    have e2 : (Fin.castLE (by omega : m - s - 1 + 1 ≤ mH + 1) x).rev =
        (⟨mH - x, by omega⟩ : Fin (mH + 1)) :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE]; omega)
    rw [e1, e2, hIZ (m - x) (by omega), hIH (mH - x) _ (by omega)]
    have e3 : D.a (k + 1) + (m - (x : ℕ)) = mH - x := by omega
    rw [e3]
    simp only [window, above, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact h1
    · intro h; exact ⟨⟨h, by omega⟩, by omega⟩
  · intro x
    have hx := x.2
    rw [mem_map_rev, mem_map_rev]
    have e1 : (Fin.castLE (by omega : m - s - 1 + 1 ≤ m + 1) x).rev =
        (⟨m - x, by omega⟩ : Fin (m + 1)) :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE]; omega)
    have e2 : (Fin.castLE (by omega : m - s - 1 + 1 ≤ mH + 1) x).rev =
        (⟨mH - x, by omega⟩ : Fin (mH + 1)) :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE]; omega)
    rw [e1, e2, hCZ (m - x) (by omega), hCH (mH - x) _ (by omega)]
    have e3 : D.a (k + 1) + (m - (x : ℕ)) = mH - x := by omega
    rw [e3]
    simp only [window, above, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact h1
    · intro h; exact ⟨⟨h, by omega⟩, by omega⟩
  · have := hYk
    rwa [← toep_eq_mulMat_gen] at this
  · intro h
    have := (hCYk 0 (by omega)).1 h
    simp only [window, above, Finset.mem_filter, add_zero] at this
    exact D.data.a_not_mem (k + 1) (by omega) this.1.1
  · intro x z hx hz
    rw [antiT_antiT]
    exact hcutZ0 x z hx hz
  · intro x
    have hx := x.2
    rw [mem_map_rev, mem_map_rev, Fin.rev_rev]
    have e : (Fin.castLE (by omega : s + 1 ≤ m + 1) x) = (⟨x, by omega⟩ : Fin (m + 1)) :=
      Fin.ext rfl
    rw [e, hCZ x (by omega), show x = (⟨(x : ℕ), hx⟩ : Fin (s + 1)) from rfl, hCYk x hx]
    simp only [window, above, Finset.mem_filter]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, h2⟩, by omega⟩
  · intro x
    have hx := x.2
    rw [mem_map_rev, mem_map_rev, Fin.rev_rev]
    have e : (Fin.castLE (by omega : s + 1 ≤ m + 1) x) = (⟨x, by omega⟩ : Fin (m + 1)) :=
      Fin.ext rfl
    rw [e, hIZ x (by omega), show x = (⟨(x : ℕ), hx⟩ : Fin (s + 1)) from rfl, hIYk x hx]
    simp only [window, above, Finset.mem_filter]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, h2⟩, by omega⟩

/-- **The last border of a profile as a `BorderHeads` of the turned read**, with the parent board
the proper padded inverse of the profile. -/
theorem borderHeads_last_profile {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}
    (O : ProfileOcc P f s) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) {k : ℕ}
    (hrk : O.r = k + 1) {m : ℕ} (hm : O.mate.e (k + 1) - O.mate.a (k + 1) = m)
    {Z : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CZ IZ : Finset (Fin (m + 1))}
    (hZ : IsPaddedInverse (mulMat m jtSeries) Z CZ IZ)
    (hCZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ CZ ↔
      O.mate.a (k + 1) + x ∈ window O.mate.Qc (O.mate.a (k + 1)) (O.mate.e (k + 1) + 1))
    (hIZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ IZ ↔
      O.mate.a (k + 1) + x ∈ window O.mate.Qr (O.mate.a (k + 1)) (O.mate.e (k + 1) + 1))
    (hgap : s + 1 ≤ m - s) :
    ∃ (B : BorderHeads jtSeries m (Prof.span P + 1) (m - s - 1) s)
      (LYk : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CYk IYk : Finset (Fin (s + 1))),
      B.Z = antiT Z ∧ B.L = antiT (Prof.properPaddedInverse P) ∧
        IsChildBoard O.mate k LYk CYk IYk ∧ B.Y = LYk := by
  classical
  have hfl := O.flags
  have hr : O.r = k + 1 := hrk
  have hek : O.mate.e (k + 1) = Prof.span P := by
    have := hfl.e_last
    rw [hr] at this
    exact this
  have hak : ∀ j, j < O.r → O.a (j + 1) ≤ O.a (k + 1) := fun j hj =>
    hfl.a_le (by omega) (by omega)
  have hH := Prof.isPaddedInverse_properPaddedInverse P
  have hQc : ∀ x, O.mate.e k < x → (x ∈ O.mate.Qc ↔ x ∈ profCols P) := by
    intro x hx
    change x ∈ OccFlags.Qc (profCols P) O.r O.a ↔ _
    unfold OccFlags.Qc
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro ⟨j, hj, hjx⟩
      have := hak j hj
      have h2 := O.e_eq k (by omega)
      change O.e k < x at hx
      omega
  have hQr : ∀ x, O.mate.e k < x → (x ∈ O.mate.Qr ↔ x ∈ profRows P) := by
    intro x hx
    change x ∈ OccFlags.Qr (profRows P) O.r O.e ↔ _
    unfold OccFlags.Qr
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro ⟨j, hj, hjx⟩
      have := hak j hj
      have h2 := O.e_eq j hj
      have h3 := O.e_eq k (by omega)
      change O.e k < x at hx
      omega
  have hCH : ∀ x (hx : x < Prof.span P + 1), O.mate.e k < x →
      ((⟨x, hx⟩ : Fin (Prof.span P + 1)) ∈ Finset.univ.image (Prof.properCol P) ↔
        x ∈ O.mate.Qc) := by
    intro x hx hxk
    rw [hQc x hxk, ← mem_posSet_properCol P x]
    exact ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩
  have hIH : ∀ x (hx : x < Prof.span P + 1), O.mate.e k < x →
      ((⟨x, hx⟩ : Fin (Prof.span P + 1)) ∈ Finset.univ.image (Prof.properRow P) ↔
        x ∈ O.mate.Qr) := by
    intro x hx hxk
    rw [hQr x hxk, ← mem_posSet_properRow P x]
    exact ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩
  have hekN : O.mate.e k < Prof.span P := by
    have h1 : O.e k = O.a (k + 1) + s := O.e_eq k (by omega)
    have h2 : O.a (k + 1) + s < O.e (k + 1) := O.mate.s_lt (k + 1) (by change k + 1 ≤ O.r; omega)
    have h3 : O.e (k + 1) = Prof.span P := hek
    change O.e k < Prof.span P
    omega
  have hbal : Bal (profRows P) (profCols P) (O.mate.e k + 1) := by
    rw [bal_iff_hAt]
    exact hfl.hAt_e (by omega)
  have hcutH : ∀ x z : Fin (Prof.span P + 1), (x : ℕ) ≤ O.mate.e k → O.mate.e k < (z : ℕ) →
      Prof.properPaddedInverse P x z = 0 := by
    intro x z hx hz
    exact cut_of_bal (a := O.mate.e k + 1) (by omega) (by omega) hH
      (fun c _ => (mem_posSet_properCol P c)) (fun c _ => (mem_posSet_properRow P c)) hbal x z
      (by simpa using hx) (by simpa using hz)
  exact borderHeads_last O.mate hs hd (fun j hj => ⟨_, (O.mate_occ_eq hj).choose_spec⟩) hrk hm hZ
    hCZ hIZ hek.symm hH (Prof.properPadded_last_notMem P) hCH hIH hcutH hgap

end SkewRestorationClock.Cell
