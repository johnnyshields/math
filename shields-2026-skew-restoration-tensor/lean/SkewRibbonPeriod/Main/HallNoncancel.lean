-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/HallNoncancel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/HallNoncancel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/HallNoncancel.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Poles.ScalarSign
import SkewRibbonPeriod.WholeSign.ShiftSignCol

/-!
# Noncancellation of the row Hall sum

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, the mixed case of the proof of `thm:scalar-synchronization`): "Use the complete
row Hall sum.  Every remaining term in the table has positive relative sign ... The zero sum has no
nonzero row shift."

For strictly decreasing feasible lists `ξ`, `ζ` with `ζ ≥ 0` and positive height on `[0, ξ₀)`, a row
replacement `ξ_r ↦ w = ξ_r - q` *survives* when `w ≥ 0` and `w` is not a label of `ξ`; otherwise it
is a duplicate row or a negative row and vanishes.  If the Hall derivative `δ_q` kills the
determinant and every surviving replacement has even relative sign exponent
`#(ξ ∩ (w, ξ_r)) + #(ζ ∩ [w, ξ_r))` (`lem:shift-sign`), then no replacement survives
(`row_hall_no_survivor`; dually `col_hall_no_survivor`): at the simultaneous specialization of
`lem:shift-sign` every summand of `eq:shifted-gradient` is of one weak sign, so each vanishes
(`row_hall_vanish`), while a survivor does not.  In the ordinary case the clocked derivation
`𝔇_q(r_* - τ)`, with every surviving summand's relative sign times weight of one sign, forces every
surviving weight to vanish (`ordinary_no_weighted_survivor`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Matrix MvPolynomial Response

variable {k : ℕ}

/-- A non-surviving row replacement vanishes: a duplicate row, or a row of negative labels. -/
theorem rowShift_eq_zero_of_not_survive (ξ ζ : Fin k → ℤ) (q : ℕ) (hζ : ∀ j, 0 ≤ ζ j) (r : Fin k)
    (h : ξ r - q < 0 ∨ ∃ i, ξ i = ξ r - q) (hq : 0 < q) : rowShift ξ ζ q r = 0 := by
  unfold rowShift
  rcases h with h | ⟨i, hi⟩
  · apply det_eq_zero_of_row_eq_zero r
    intro c
    rw [updateRow_self]
    exact hh_of_neg (by have := hζ c; omega)
  · have hir : i ≠ r := by
      rintro rfl; omega
    apply det_zero_of_row_eq hir
    ext c
    rw [updateRow_ne hir, updateRow_self]
    simp only [jtMatrix, of_apply]
    rw [hi]

/-- **The row Hall sum has no surviving shift.** -/
theorem row_hall_no_survivor (ξ ζ : Fin k → ℤ) (hX : StrictAnti ξ) (hY : StrictAnti ζ)
    (hfeas : ∀ i, ζ i ≤ ξ i) (hζ : ∀ j, 0 ≤ ζ j)
    (hH : ∀ u : ℤ, 0 ≤ u → ∀ i, u < ξ i →
      (Finset.univ.filter fun j => u < ζ j).card + 1 ≤ (Finset.univ.filter fun i => u < ξ i).card)
    {q : ℕ} (hq : 0 < q) (h0 : Response.hallDer q (jtMatrix ξ ζ).det = 0)
    (hsign : ∀ r : Fin k, 0 ≤ ξ r - q → (∀ i, ξ i ≠ ξ r - q) →
      Even ((Finset.univ.filter fun i => ξ r - q < ξ i ∧ ξ i < ξ r).card +
        (Finset.univ.filter fun j => ξ r - q ≤ ζ j ∧ ζ j < ξ r).card)) :
    ∀ r : Fin k, 0 ≤ ξ r - q → ∃ i, ξ i = ξ r - q := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨r₀, hr₀, hfresh₀⟩ := hcon
  let ι := {r : Fin k // 0 ≤ ξ r - q ∧ ∀ i, ξ i ≠ ξ r - q}
  have hrs : ∀ a : ι, RowShift ξ ζ a.1 (ξ a.1 - q) := fun a =>
    ⟨hX, hY, hfeas, by omega, a.2.2, fun u hu1 hu2 => hH u (by have := a.2.1; omega) a.1 hu2⟩
  obtain ⟨g, -, hg⟩ := rowShift_sign_simultaneous (fun _ : ι => k) (fun _ => ξ) (fun _ => ζ)
    (fun a => a.1) (fun a => ξ a.1 - q) hrs
  let ev : Lambda →+* ℝ := (aeval g).toRingHom
  have hev : ∀ f : Lambda, ev f = aeval g f := fun _ => rfl
  have hshift : ∀ r : Fin k, rowShift ξ ζ q r =
      (updateRow (jtMatrix ξ ζ) r fun c => hh (ξ r - q - ζ c)).det := fun _ => rfl
  set ε : ℝ := (-1) ^ etaSum ξ ζ with hεdef
  have hε : ε = 1 ∨ ε = -1 := by
    rcases (etaSum ξ ζ).even_or_odd with he | he
    · left; rw [hεdef, he.neg_one_pow]
    · right; rw [hεdef, he.neg_one_pow]
  have hR : ∀ r, 0 ≤ ε * ev (rowShift ξ ζ q r) := by
    intro r
    by_cases hs : 0 ≤ ξ r - q ∧ ∀ i, ξ i ≠ ξ r - q
    · obtain ⟨-, hpos⟩ := hg ⟨r, hs⟩
      obtain ⟨e, he⟩ := hsign r hs.1 hs.2
      simp only at hpos
      rw [add_assoc, pow_add, he, ← two_mul, pow_mul] at hpos
      norm_num at hpos
      rw [hev, hshift]
      exact hpos.le
    · have h : ξ r - q < 0 ∨ ∃ i, ξ i = ξ r - q := by
        by_contra hc
        push Not at hc
        exact hs ⟨by omega, hc.2⟩
      rw [rowShift_eq_zero_of_not_survive ξ ζ q hζ r h hq, map_zero, mul_zero]
  have hz := row_hall_vanish ξ ζ ev hq hε h0 hR r₀
  obtain ⟨hne, -⟩ := hg ⟨r₀, hr₀, hfresh₀⟩
  exact hne (by rw [← hshift, ← hev]; exact hz)

/-- A non-surviving column replacement vanishes: a duplicate column, or a column above every row
label. -/
theorem colShift_eq_zero_of_not_survive (ξ ζ : Fin k → ℤ) (q : ℕ) (c : Fin k)
    (h : (∀ i, ξ i < ζ c + q) ∨ ∃ j, ζ j = ζ c + q) (hq : 0 < q) : colShift ξ ζ q c = 0 := by
  unfold colShift
  rcases h with h | ⟨j, hj⟩
  · apply det_eq_zero_of_column_eq_zero c
    intro r
    rw [updateCol_self]
    exact hh_of_neg (by have := h r; omega)
  · have hjc : j ≠ c := by
      rintro rfl; omega
    apply det_zero_of_column_eq hjc
    intro r
    rw [updateCol_ne hjc, updateCol_self]
    simp only [jtMatrix, of_apply]
    rw [hj]

/-- **The column Hall sum has no surviving shift.** -/
theorem col_hall_no_survivor (ξ ζ : Fin k → ℤ) (hX : StrictAnti ξ) (hY : StrictAnti ζ)
    (hfeas : ∀ i, ζ i ≤ ξ i)
    (hH : ∀ t : ℤ, (∃ j, ζ j < t) → (∃ i, t ≤ ξ i) →
      (Finset.univ.filter fun i => ξ i < t).card + 1 ≤ (Finset.univ.filter fun j => ζ j < t).card)
    {q : ℕ} (hq : 0 < q) (h0 : Response.hallDer q (jtMatrix ξ ζ).det = 0)
    (hsign : ∀ c : Fin k, (∃ i, ζ c + q ≤ ξ i) → (∀ j, ζ j ≠ ζ c + q) →
      Even ((Finset.univ.filter fun j => ζ c < ζ j ∧ ζ j < ζ c + q).card +
        (Finset.univ.filter fun i => ζ c < ξ i ∧ ξ i ≤ ζ c + q).card)) :
    ∀ c : Fin k, (∃ i, ζ c + q ≤ ξ i) → ∃ j, ζ j = ζ c + q := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨c₀, hc₀, hfresh₀⟩ := hcon
  let ι := {c : Fin k // (∃ i, ζ c + q ≤ ξ i) ∧ ∀ j, ζ j ≠ ζ c + q}
  have hcs : ∀ a : ι, ColShift ξ ζ a.1 (ζ a.1 + q) := fun a =>
    ⟨hX, hY, hfeas, by omega, a.2.2, fun t ht1 ht2 => hH t ⟨a.1, ht1⟩
      (by obtain ⟨i, hi⟩ := a.2.1; exact ⟨i, by omega⟩)⟩
  obtain ⟨g, -, hg⟩ := colShift_sign_simultaneous (fun _ : ι => k) (fun _ => ξ) (fun _ => ζ)
    (fun a => a.1) (fun a => ζ a.1 + q) hcs
  let ev : Lambda →+* ℝ := (aeval g).toRingHom
  have hev : ∀ f : Lambda, ev f = aeval g f := fun _ => rfl
  have hshift : ∀ c : Fin k, colShift ξ ζ q c =
      (updateCol (jtMatrix ξ ζ) c fun r => hh (ξ r - (ζ c + q))).det := fun _ => rfl
  set ε : ℝ := (-1) ^ etaSum ξ ζ with hεdef
  have hε : ε = 1 ∨ ε = -1 := by
    rcases (etaSum ξ ζ).even_or_odd with he | he
    · left; rw [hεdef, he.neg_one_pow]
    · right; rw [hεdef, he.neg_one_pow]
  have hC : ∀ c, 0 ≤ ε * ev (colShift ξ ζ q c) := by
    intro c
    by_cases hs : (∃ i, ζ c + q ≤ ξ i) ∧ ∀ j, ζ j ≠ ζ c + q
    · obtain ⟨-, hpos⟩ := hg ⟨c, hs⟩
      obtain ⟨e, he⟩ := hsign c hs.1 hs.2
      simp only at hpos
      rw [add_assoc, pow_add, he, ← two_mul, pow_mul] at hpos
      norm_num at hpos
      rw [hev, hshift]
      exact hpos.le
    · have h : (∀ i, ξ i < ζ c + q) ∨ ∃ j, ζ j = ζ c + q := by
        by_contra hc
        push Not at hc
        obtain ⟨⟨i, hi⟩, hj⟩ := hc
        exact hs ⟨⟨i, hi⟩, hj⟩
      rw [colShift_eq_zero_of_not_survive ξ ζ q c h hq, map_zero, mul_zero]
  have hz := col_hall_vanish ξ ζ ev hq hε h0 hC c₀
  obtain ⟨hne, -⟩ := hg ⟨c₀, hc₀, hfresh₀⟩
  exact hne (by rw [← hshift, ← hev]; exact hz)

/-- **The weighted shift sum has no surviving shift of nonzero weight.**  If the clocked derivation
`𝔇_q(r_* - τ)` kills the determinant and every surviving row (resp. column) replacement has relative
sign times ordinary coefficient `ξ_r - q - r_*` (resp. `τ - ζ_c`) of one weak sign, then every
surviving replacement has weight zero (`eq:whole-shift`, the ordinary case of
`thm:scalar-synchronization`). -/
theorem ordinary_no_weighted_survivor (ξ ζ : Fin k → ℤ) (hX : StrictAnti ξ) (hY : StrictAnti ζ)
    (hfeas : ∀ i, ζ i ≤ ξ i) (hζ : ∀ j, 0 ≤ ζ j)
    (hHr : ∀ u : ℤ, 0 ≤ u → ∀ i, u < ξ i →
      (Finset.univ.filter fun j => u < ζ j).card + 1 ≤ (Finset.univ.filter fun i => u < ξ i).card)
    (hHc : ∀ t : ℤ, (∃ j, ζ j < t) → (∃ i, t ≤ ξ i) →
      (Finset.univ.filter fun i => ξ i < t).card + 1 ≤ (Finset.univ.filter fun j => ζ j < t).card)
    {q : ℕ} (hq : 0 < q) (rStar τ : ℤ)
    (h0 : clockDer q ((rStar - τ : ℤ) : ℚ) (jtMatrix ξ ζ).det = 0)
    (hsignR : ∀ r : Fin k, 0 ≤ ξ r - q → (∀ i, ξ i ≠ ξ r - q) →
      (-1 : ℤ) ^ ((Finset.univ.filter fun i => ξ r - q < ξ i ∧ ξ i < ξ r).card +
        (Finset.univ.filter fun j => ξ r - q ≤ ζ j ∧ ζ j < ξ r).card) * (ξ r - q - rStar) ≤ 0)
    (hsignC : ∀ c : Fin k, (∃ i, ζ c + q ≤ ξ i) → (∀ j, ζ j ≠ ζ c + q) →
      (-1 : ℤ) ^ ((Finset.univ.filter fun j => ζ c < ζ j ∧ ζ j < ζ c + q).card +
        (Finset.univ.filter fun i => ζ c < ξ i ∧ ξ i ≤ ζ c + q).card) * (τ - ζ c) ≤ 0) :
    (∀ r : Fin k, 0 ≤ ξ r - q → (∀ i, ξ i ≠ ξ r - q) → ξ r - q - rStar = 0) ∧
      ∀ c : Fin k, (∃ i, ζ c + q ≤ ξ i) → (∀ j, ζ j ≠ ζ c + q) → τ - ζ c = 0 := by
  classical
  let ιR := {r : Fin k // 0 ≤ ξ r - q ∧ ∀ i, ξ i ≠ ξ r - q}
  let ιC := {c : Fin k // (∃ i, ζ c + q ≤ ξ i) ∧ ∀ j, ζ j ≠ ζ c + q}
  have hrs : ∀ a : ιR, RowShift ξ ζ a.1 (ξ a.1 - q) := fun a =>
    ⟨hX, hY, hfeas, by omega, a.2.2, fun u hu1 hu2 => hHr u (by have := a.2.1; omega) a.1 hu2⟩
  have hcs : ∀ a : ιC, ColShift ξ ζ a.1 (ζ a.1 + q) := fun a =>
    ⟨hX, hY, hfeas, by omega, a.2.2, fun t ht1 ht2 => hHc t ⟨a.1, ht1⟩
      (by obtain ⟨i, hi⟩ := a.2.1; exact ⟨i, by omega⟩)⟩
  -- one specialization for both families: index by the sum type, row data as row shifts and
  -- column data through the dual lists
  let n : ιR ⊕ ιC → ℕ := fun _ => k
  let Xs : (a : ιR ⊕ ιC) → Fin (n a) → ℤ := fun
    | .inl _ => ξ
    | .inr _ => dualX ζ
  let Ys : (a : ιR ⊕ ιC) → Fin (n a) → ℤ := fun
    | .inl _ => ζ
    | .inr _ => dualY ξ
  let rs : (a : ιR ⊕ ιC) → Fin (n a) := fun
    | .inl a => a.1
    | .inr a => Fin.rev a.1
  let ws : ιR ⊕ ιC → ℤ := fun
    | .inl a => ξ a.1 - q
    | .inr a => -(ζ a.1 + q)
  have hall : ∀ a, RowShift (Xs a) (Ys a) (rs a) (ws a) := fun
    | .inl a => hrs a
    | .inr a => (hcs a).dual
  obtain ⟨g, -, hg⟩ := rowShift_sign_simultaneous n Xs Ys rs ws hall
  let ev : Lambda →+* ℝ := (aeval g).toRingHom
  have hev : ∀ f : Lambda, ev f = aeval g f := fun _ => rfl
  have hshiftR : ∀ r : Fin k, rowShift ξ ζ q r =
      (updateRow (jtMatrix ξ ζ) r fun c => hh (ξ r - q - ζ c)).det := fun _ => rfl
  -- the column signs, read back from the dual
  have hgC : ∀ a : ιC, aeval g (colShift ξ ζ q a.1) ≠ 0 ∧
      0 < (-1 : ℝ) ^ (etaSum ξ ζ
          + (Finset.univ.filter fun j => ζ a.1 < ζ j ∧ ζ j < ζ a.1 + q).card
          + (Finset.univ.filter fun i => ζ a.1 < ξ i ∧ ξ i ≤ ζ a.1 + q).card) *
        aeval g (colShift ξ ζ q a.1) := by
    intro a
    obtain ⟨h1, h2⟩ := hg (.inr a)
    simp only [Xs, Ys, rs, ws, n] at h1 h2
    have hcol : colShift ξ ζ q a.1 =
        (Matrix.updateCol (jtMatrix ξ ζ) a.1 (fun r => hh (ξ r - (ζ a.1 + q)))).det := rfl
    rw [hcol]
    rw [← det_updateCol_dual] at h1 h2
    rw [etaSum_dual] at h2
    have c1 : (Finset.univ.filter fun i => -(ζ a.1 + q) < dualX ζ i ∧ dualX ζ i
        < dualX ζ (Fin.rev a.1)).card
        = (Finset.univ.filter fun j => ζ a.1 < ζ j ∧ ζ j < ζ a.1 + q).card := by
      rw [← card_filter_rev (fun j => ζ a.1 < ζ j ∧ ζ j < ζ a.1 + q)]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dualX, Fin.rev_rev]
      constructor <;> rintro ⟨x1, x2⟩ <;> constructor <;> linarith
    have c2 : (Finset.univ.filter fun j => -(ζ a.1 + q) ≤ dualY ξ j ∧ dualY ξ j
        < dualX ζ (Fin.rev a.1)).card
        = (Finset.univ.filter fun i => ζ a.1 < ξ i ∧ ξ i ≤ ζ a.1 + q).card := by
      rw [← card_filter_rev (fun i => ζ a.1 < ξ i ∧ ξ i ≤ ζ a.1 + q)]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dualY, dualX, Fin.rev_rev]
      constructor <;> rintro ⟨x1, x2⟩ <;> constructor <;> linarith
    rw [c1, c2] at h2
    exact ⟨h1, h2⟩
  set ε : ℝ := (-1) ^ etaSum ξ ζ with hεdef
  have hε : ε = 1 ∨ ε = -1 := by
    rcases (etaSum ξ ζ).even_or_odd with he | he
    · left; rw [hεdef, he.neg_one_pow]
    · right; rw [hεdef, he.neg_one_pow]
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  -- `ε · ev(w R) = (sign · w) · (relative sign · ε · ev R)` with the second factor positive
  have key : ∀ (m : ℕ) (w : ℤ) (x : ℝ), 0 < (-1 : ℝ) ^ (etaSum ξ ζ + m) * x →
      (-1 : ℤ) ^ m * w ≤ 0 → ε * ((w : ℝ) * x) ≤ 0 := by
    intro m w x hx hw
    have hw' : ((-1 : ℝ) ^ m) * (w : ℝ) ≤ 0 := by exact_mod_cast hw
    have hm2 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have e : ε * ((w : ℝ) * x) = (((-1 : ℝ) ^ m) * w) * ((-1 : ℝ) ^ (etaSum ξ ζ + m) * x) := by
      rw [pow_add, hεdef]
      calc _ = ((-1 : ℝ) ^ m * (-1) ^ m) * ((-1) ^ etaSum ξ ζ * (w * x)) := by rw [hm2, one_mul]
        _ = _ := by ring
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg hw' hx.le
  have hR : ∀ r, ε * ev (((ξ r - q - rStar : ℤ) : Lambda) * rowShift ξ ζ q r) ≤ 0 := by
    intro r
    rw [map_mul, map_intCast]
    by_cases hs : 0 ≤ ξ r - q ∧ ∀ i, ξ i ≠ ξ r - q
    · obtain ⟨-, hpos⟩ := hg (.inl ⟨r, hs⟩)
      simp only [Xs, Ys, rs, ws, n] at hpos
      rw [add_assoc] at hpos
      rw [hev, hshiftR]
      exact key _ _ _ hpos (hsignR r hs.1 hs.2)
    · have h : ξ r - q < 0 ∨ ∃ i, ξ i = ξ r - q := by
        by_contra hc
        push Not at hc
        exact hs ⟨by omega, hc.2⟩
      rw [rowShift_eq_zero_of_not_survive ξ ζ q hζ r h hq, map_zero, mul_zero, mul_zero]
  have hC : ∀ c, ε * ev (((τ - ζ c : ℤ) : Lambda) * colShift ξ ζ q c) ≤ 0 := by
    intro c
    rw [map_mul, map_intCast]
    by_cases hs : (∃ i, ζ c + q ≤ ξ i) ∧ ∀ j, ζ j ≠ ζ c + q
    · obtain ⟨-, hpos⟩ := hgC ⟨c, hs⟩
      rw [add_assoc] at hpos
      rw [hev]
      exact key _ _ _ hpos (hsignC c hs.1 hs.2)
    · have h : (∀ i, ξ i < ζ c + q) ∨ ∃ j, ζ j = ζ c + q := by
        by_contra hc
        push Not at hc
        obtain ⟨⟨i, hi⟩, hj⟩ := hc
        exact hs ⟨⟨i, hi⟩, hj⟩
      rw [colShift_eq_zero_of_not_survive ξ ζ q c h hq, map_zero, mul_zero, mul_zero]
  obtain ⟨zR, zC⟩ := ordinary_shift_vanish ξ ζ ev hq rStar τ hε h0 hR hC
  refine ⟨fun r h1 h2 => ?_, fun c h1 h2 => ?_⟩
  · obtain ⟨hne, -⟩ := hg (.inl ⟨r, h1, h2⟩)
    exact weight_zero_of_ev_ne ev (zR r) (by rw [hev, hshiftR]; exact hne)
  · obtain ⟨hne, -⟩ := hgC ⟨c, h1, h2⟩
    exact weight_zero_of_ev_ne ev (zC c) (by rw [hev]; exact hne)

end SkewRibbonPeriod
