/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinEnds.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinSide
import SkewRestorationClock.Grid.BorderEndsG
import SkewRestorationClock.Grid.BorderMate

/-!
# The end inputs of a border, with their indices

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): the border `i` of the mate has the forward end of the parent (`i = 0`) or of the
child `i - 1`, and the turned end of the child `i` or of the parent end (`i = r`).

* `winInv_eq_of_padded`: a padded inverse of `M_H` with the selection of a window is `winInv`.
* `Setting.coeff_fwd_board`, `coeff_turn_board`: below `p`, the forward and turned inputs of the
  children in `Setting.fwd`, `Setting.turn` are those of any board `IsChildBoard`.
* `border_ends_idx`: the forward and turned ends of the border `i`, with their indices, agree with
  those of the board of the border through degree `min (mb - s) (s + 1)`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  Finset PowerSeries

/-- A padded inverse of `M_H` whose selection is that of the window `(W, W')` placed at `a` is
`winInv`. -/
theorem winInv_eq_of_padded {m a : ℕ} {W W' : Finset ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hWb : ∀ x ∈ W, a ≤ x ∧ x ≤ a + m) (hWb' : ∀ x ∈ W', a ≤ x ∧ x ≤ a + m)
    (hI : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I ↔ a + x ∈ W)
    (hC : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C ↔ a + x ∈ W') :
    winInv m a W W' = L := by
  have hIm : Finset.univ.image (selGen m a W W.card) = I := by
    ext k
    rw [mem_image_selGen W rfl hWb]
    exact (hI k.1 k.2).symm
  have hCm : Finset.univ.image (selGen m a W' W'.card) = C := by
    ext k
    rw [mem_image_selGen W' rfl hWb']
    exact (hC k.1 k.2).symm
  have hcardI : W.card = I.card := by
    rw [← hIm, Finset.card_image_of_injective _ (selGen_injective W rfl hWb), Finset.card_univ,
      Fintype.card_fin]
  have hcardC : W'.card = C.card := by
    rw [← hCm, Finset.card_image_of_injective _ (selGen_injective W' rfl hWb'), Finset.card_univ,
      Fintype.card_fin]
  have hCI : C.card = I.card := by
    have := padded_card_eq hL
    simpa using this
  have hc : W'.card = W.card := by omega
  have hu : Function.Injective (selU m a W) := by
    rw [selU_eq]; exact selGen_injective W rfl hWb
  have hv : Function.Injective (selV m a W W') := by
    rw [selV_eq]; exact selGen_injective W' hc hWb'
  have hI' : Finset.univ.image (selU m a W) = I := by rw [selU_eq]; exact hIm
  have hC' : Finset.univ.image (selV m a W W') = C := by
    rw [selV_eq]
    ext k
    rw [mem_image_selGen W' hc hWb']
    exact (hC k.1 k.2).symm
  have hP : IsPaddedInverse (mulMat m jtSeries) L
      (Finset.univ.image (selV m a W W')) (Finset.univ.image (selU m a W)) := by
    rw [hI', hC']; exact hL
  have hdet := (exists_isPaddedInverse_iff (mulMat m jtSeries)
    (selectEquiv (selU m a W) (selV m a W W') hu hv)).1 ⟨_, hP⟩
  unfold winInv
  rw [dite_cond_eq_true (eq_true ⟨hu, hv⟩)]
  exact Operators.padded_unique (isPaddedInverse_paddedInv _ _ hdet) hP

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

theorem window_bounds_Qr {i : ℕ} (hi : i < S.O₂.r) :
    ∀ x ∈ window (OccFlags.Qr (profRows P₂) S.O₂.r S.O₂.e) (S.O₂.a (i + 1)) (S.O₂.e i + 1),
      S.O₂.a (i + 1) ≤ x ∧ x ≤ S.O₂.a (i + 1) + s := by
  intro x hx
  simp only [window, above, Finset.mem_filter] at hx
  have := S.O₂.e_eq i hi
  omega

theorem window_bounds_Qc {i : ℕ} (hi : i < S.O₂.r) :
    ∀ x ∈ window (OccFlags.Qc (profCols P₂) S.O₂.r S.O₂.a) (S.O₂.a (i + 1)) (S.O₂.e i + 1),
      S.O₂.a (i + 1) ≤ x ∧ x ≤ S.O₂.a (i + 1) + s := by
  intro x hx
  simp only [window, above, Finset.mem_filter] at hx
  have := S.O₂.e_eq i hi
  omega

/-- Below `p`, the forward input of the child `k + 1` is that of any board of the occurrence `k`. -/
theorem coeff_fwd_board {k : ℕ} (hk : k < S.O₂.r) {m : ℕ} (hm : m < p)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard S.O₂.mate k LY CY IY) :
    coeff m (S.fwd (k + 1)) = coeff m (unitU s LY jtSeries) := by
  obtain ⟨hY, hCY, hIY⟩ := h
  unfold fwd
  rw [coeff_truncP, if_pos hm, if_neg (by omega : k + 1 ≠ 0), if_pos (by omega : k + 1 ≤ S.O₂.r),
    Nat.add_sub_cancel]
  unfold winFwd
  rw [winInv_eq_of_padded hY (S.window_bounds_Qr hk) (S.window_bounds_Qc hk) hIY hCY]

/-- Below `p`, the turned input of the child `k + 1` is that of any board of the occurrence `k`. -/
theorem coeff_turn_board {k : ℕ} (hk : k < S.O₂.r) {m : ℕ} (hm : m < p)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard S.O₂.mate k LY CY IY) :
    coeff m (S.turn (k + 1)) = coeff m (unitU s (antiT LY) jtSeries) := by
  obtain ⟨hY, hCY, hIY⟩ := h
  unfold turn
  rw [coeff_truncP, if_pos hm, if_neg (by omega : ¬ (k + 1 = S.O₂.r + 1)),
    if_pos (by omega : 1 ≤ k + 1 ∧ k + 1 ≤ S.O₂.r), Nat.add_sub_cancel]
  unfold winTurn
  rw [winInv_eq_of_padded hY (S.window_bounds_Qr hk) (S.window_bounds_Qc hk) hIY hCY]

end Setting

/-- **The ends of the border `i`, with their indices.**  The forward end is the input of the parent
(`i = 0`) or of the board of the occurrence `i - 1`; the turned end is the turned input of the
board of the occurrence `i` or of the parent end (`i = r`).  Each agrees with the corresponding
input of the board `Z_i` of the border through degree `min (mb - s) (s + 1)`. -/
theorem border_ends_idx {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    (hs : 0 < s) (hd : MvPolynomial.pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∀ k, k < O.r → ∃ ε : ℤˣ, occMinor O.mate.Qr O.mate.Qc O.mate.a O.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    {i : ℕ} (hi : i ≤ O.r) {mb : ℕ} (hm : O.mate.e i - O.mate.a i = mb)
    {LZ : Matrix (Fin (mb + 1)) (Fin (mb + 1)) LambdaField} {CZ IZ : Finset (Fin (mb + 1))}
    (hZ : IsPaddedInverse (mulMat mb jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < mb + 1), (⟨x, hx⟩ : Fin (mb + 1)) ∈ CZ ↔
      O.mate.a i + x ∈ window O.mate.Qc (O.mate.a i) (O.mate.e i + 1))
    (hIZ : ∀ x (hx : x < mb + 1), (⟨x, hx⟩ : Fin (mb + 1)) ∈ IZ ↔
      O.mate.a i + x ∈ window O.mate.Qr (O.mate.a i) (O.mate.e i + 1)) :
    (i = 0 → AgreeBelow (min (mb - s) (s + 1))
        (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) (unitU mb LZ jtSeries)) ∧
    (∀ k, i = k + 1 → ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CY IY : Finset (Fin (s + 1))), IsChildBoard O.mate k LY CY IY ∧
        AgreeBelow (min (mb - s) (s + 1)) (unitU s LY jtSeries) (unitU mb LZ jtSeries)) ∧
    (i = O.r → AgreeBelow (min (mb - s) (s + 1))
        (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
        (unitU mb (antiT LZ) jtSeries)) ∧
    (i < O.r → ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CY IY : Finset (Fin (s + 1))), IsChildBoard O.mate i LY CY IY ∧
        AgreeBelow (min (mb - s) (s + 1)) (unitU s (antiT LY) jtSeries)
          (unitU mb (antiT LZ) jtSeries)) := by
  classical
  have hr' : 1 ≤ O.r := O.r_pos
  have hfl := O.flags
  have hea : ∀ k, k < O.r → O.e k = O.a (k + 1) + s := fun k hk => O.e_eq k hk
  refine ⟨fun hi0 => ?_, fun k hk => ?_, fun hir => ?_, fun hlt => ?_⟩
  · subst hi0
    have hmb : mb = O.e 0 := by
      have := hfl.a_zero
      change O.a 0 = 0 at this
      change O.e 0 - O.a 0 = mb at hm
      omega
    subst hmb
    have := forward_parent_agree_profile O hs hZ hCZ hIZ
    refine this.mono ?_
    have h1 := hea 0 hr'
    have h2 : O.a 1 = O.e 0 - s := by rw [zero_add] at h1; omega
    omega
  · subst hk
    obtain ⟨LY, CY, IY, hY, hag⟩ := forward_prev_agree O.mate hs (by omega) hi hd
      (by simpa using hε k (by omega)) hm hZ hCZ hIZ
    refine ⟨LY, CY, IY, by simpa using hY, ?_⟩
    exact hag.mono (by omega)
  · subst hir
    have := turned_parent_agree_profile O hm hZ hCZ hIZ
    refine this.mono ?_
    have h1 := hea (O.r - 1) (by omega)
    have h2 : O.r - 1 + 1 = O.r := by omega
    rw [h2] at h1
    have h3 : O.e O.r = Prof.span P := hfl.e_last
    change O.e O.r - O.a O.r = mb at hm
    omega
  · obtain ⟨LY, CY, IY, hY, hag⟩ := turned_next_agree O.mate hs hlt hd (hε i hlt) hm hZ hCZ hIZ
    exact ⟨LY, CY, IY, hY, hag.mono (by omega)⟩

end SkewRestorationClock.Windows
