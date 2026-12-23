-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/TwoCopyComparison.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/TwoCopyComparison.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/TwoCopyComparison.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.AmplifiedCore
import SkewRibbonRecognition.Cofaces.TwoCopyFlagsOrdinary

/-!
# The two-copy comparison of `Z = Row₂ ∘_μ J`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Amplified ordinary and EMPTY comparisons"
(`ge:ordinary-amplified`): "The second comparison follows from the actual two-copy lists:
`X_Z(x + r) - X_Z(x) = [x = r + s]` and `Y_Z(x + r) - Y_Z(x) = -[x = t]` throughout `[0, r + v]`",
and "The genuine missing row is `X_Z(p) = 0`" with `p = r + s`.

* `twoCopy_closed`: the closed words of `Z` read those of `J` on the first copy and shifted by `r`
  on the second, with the returned column `r + t` of `J` removed.
* `twoCopy_comparison`: the two comparisons and the missing row.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner} {s t : ℤ}

/-- **The closed words of `Z`.** -/
theorem twoCopy_closed (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a)
    (hph : μ.IsPhases s t) {k : ℕ} (hk : k ≤ 2 * μ.period.toNat + μ.width) :
    closedX (twoCopy μ) k = closedX μ.E (if k ≤ μ.period.toNat then k else k - μ.period.toNat) ∧
      closedY (twoCopy μ) k = if k = μ.period.toNat + t.toNat ∧ 0 < t.toNat then 0 else
        closedY μ.E (if k ≤ μ.period.toNat then k else k - μ.period.toNat) := by
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := hμ.period_toNat_cast
  have ht0 := hph.2.2.1
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hr1 : 1 ≤ μ.period := by have := hμ.period_pos; omega
  obtain ⟨e1, e2⟩ := ordinary_twoCopy_words hμ hW hca hph (k := (k : ℤ)) (by positivity)
    (by rw [← hrz]; push_cast; omega)
  rw [natPos_two hr1 (by positivity)] at e1 e2
  have hc : ((if (k : ℤ) ≤ μ.period then (k : ℤ) else k - μ.period) : ℤ) =
      ((if k ≤ μ.period.toNat then k else k - μ.period.toNat : ℕ) : ℤ) := by
    split_ifs with h1 h2 h2 <;> push_cast <;> omega
  rw [hc, Xw_natCast, Xw_natCast] at e1
  rw [hc, Yw_natCast, Yw_natCast] at e2
  refine ⟨e1, ?_⟩
  rw [e2]
  congr 1
  exact propext ⟨fun ⟨a, b⟩ => ⟨by omega, by omega⟩, fun ⟨a, b⟩ => ⟨by omega, by omega⟩⟩

/-- **The two-copy comparison and the missing row.** -/
theorem twoCopy_comparison (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a)
    (hph : μ.IsPhases s t) {r v : ℕ} (hr : r = μ.period.toNat) (hv : v = μ.width) :
    span (twoCopy μ) = 2 * r + v ∧
      (∀ x ≤ r + v,
        closedX (twoCopy μ) (x + r) - closedX (twoCopy μ) x = (if x = r + s.toNat then 1 else 0) ∧
        closedY (twoCopy μ) (x + r) - closedY (twoCopy μ) x = -(if x = t.toNat then 1 else 0)) ∧
      closedX (twoCopy μ) (r + s.toNat) = 0 := by
  have hl : μ.IsLegalNonempty := ⟨hμ, hW⟩
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := hμ.period_toNat_cast
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have ht := hw.t_lt; have hs2 := hw.s_le
  have hs1 := hw.s_pos
  have hNJ : span μ.E = μ.period.toNat + μ.width := span_E_nat hl
  have two := ord_two_copy hl hca hph
  have cl := fun (k : ℕ) (hk : k ≤ 2 * μ.period.toNat + μ.width) => twoCopy_closed hμ hW hca hph hk
  rw [← hr] at hNJ two cl hvr hrz
  rw [← hv] at hNJ two cl hvr ht hs2 hv1
  have hspan : span (twoCopy μ) = 2 * r + v := by
    have := span_twoCopy hμ (μ := μ)
    rw [← hrz, ← hv] at this
    exact_mod_cast this
  -- `Y_J(t) = 1` and `Y_J(t + r) = 0`
  have hYt : closedY μ.E t.toNat = 1 := by
    rcases Nat.eq_zero_or_pos t.toNat with h0 | h0
    · rw [h0, closedY_zero]
    · rw [closedY_interior h0 (by omega)]; exact hw.capA h0
  have hYrt : closedY μ.E (t.toNat + r) = 0 := by
    have := (two t.toNat ht.le).2; rw [if_pos rfl, hYt] at this; linarith
  have hXr : closedX μ.E r = 0 := by
    have := (two 0 (by omega)).1
    rw [zero_add, if_neg (by omega), closedX_zero] at this; linarith
  refine ⟨hspan, fun x hx => ⟨?_, ?_⟩, ?_⟩
  · rw [(cl (x + r) (by omega)).1, (cl x (by omega)).1]
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rw [if_pos (by omega), if_pos (by omega), zero_add, hXr, if_neg (by omega), closedX_zero]
      ring
    rcases le_or_gt x r with hxr | hxr
    · rw [if_neg (by omega), if_pos hxr, show x + r - r = x by omega, if_neg (by omega)]; ring
    · rw [if_neg (by omega), if_neg (by omega), show x + r - r = x by omega]
      have e := (two (x - r) (by omega)).1
      rw [show x - r + r = x by omega] at e
      rw [e]
      by_cases h1 : x - r = s.toNat
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  · rw [(cl (x + r) (by omega)).2, (cl x (by omega)).2]
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rw [zero_add, if_pos (le_refl r), if_pos (Nat.zero_le r), closedY_zero]
      have e := (two 0 (by omega)).2
      rw [zero_add, closedY_zero] at e
      rw [if_neg (by omega)]
      by_cases h0 : t.toNat = 0
      · rw [if_neg (by omega), if_pos h0.symm]
        rw [if_pos h0.symm] at e
        linarith
      · rw [if_neg (by omega), if_neg (Ne.symm h0)]
        rw [if_neg (Ne.symm h0)] at e
        linarith
    have hA : ¬ (x + r ≤ r) := by omega
    rw [if_neg hA, show x + r - r = x by omega]
    rcases le_or_gt x r with hxr | hxr
    · rw [if_pos hxr]
      have hB : ¬ (x = r + t.toNat ∧ 0 < t.toNat) := fun h => by omega
      rw [if_neg hB]
      by_cases hxt : x = t.toNat
      · have hc : x + r = r + t.toNat ∧ 0 < t.toNat := ⟨by omega, by omega⟩
        rw [if_pos hc, if_pos hxt, hxt, hYt]; ring
      · have hc : ¬ (x + r = r + t.toNat ∧ 0 < t.toNat) := fun h => hxt (by omega)
        rw [if_neg hc, if_neg hxt]; ring
    · have hc : ¬ (x + r = r + t.toNat ∧ 0 < t.toNat) := fun h => by omega
      have hxt : ¬ x = t.toNat := by omega
      rw [if_neg hc, if_neg (show ¬ x ≤ r by omega), if_neg hxt]
      by_cases hB : x = r + t.toNat ∧ 0 < t.toNat
      · rw [if_pos hB, show x = t.toNat + r by omega, hYrt]; ring
      · rw [if_neg hB]
        have e := (two (x - r) (by omega)).2
        rw [show x - r + r = x by omega] at e
        by_cases h1 : x - r = t.toNat
        · exfalso
          rcases Nat.eq_zero_or_pos t.toNat with h0 | h0
          · omega
          · exact hB ⟨by omega, h0⟩
        · rw [if_neg h1] at e; linarith
  · rw [(cl (r + s.toNat) (by omega)).1, if_neg (by omega), show r + s.toNat - r = s.toNat by omega,
      closedX_interior (by omega) (by omega)]
    exact hw.capB

/-! ### The area of `Z` -/

/-- A connected diagram with no horizontal domino is a column. -/
theorem column_of_no_domino {D : Diagram} (hD : IsConnectedSkew D)
    (h : ∀ d ∈ D, d + (0, 1) ∉ D) : IsColumnDiagram D := by
  obtain ⟨x₀, hx₀⟩ := hD.2.1
  refine ⟨x₀.2, fun y hy => ?_⟩
  have hpath := hD.2.2 x₀ hx₀ y hy
  induction hpath with
  | refl => rfl
  | @tail b c _ hab ih =>
    obtain ⟨hb, hc, hadj⟩ := hab
    rw [← ih hb]
    unfold CellAdj at hadj
    by_contra hne
    have h1 : b.1 = c.1 := by
      rcases abs_cases (b.1 - c.1) with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
      rcases abs_cases (b.2 - c.2) with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;> omega
    have h2 : b.2 = c.2 + 1 ∨ c.2 = b.2 + 1 := by
      rcases abs_cases (b.1 - c.1) with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
      rcases abs_cases (b.2 - c.2) with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;> omega
    rcases h2 with h2 | h2
    · have e : c + (0, 1) = b := Prod.ext (by simp; omega) (by simp; omega)
      exact h c hc (e ▸ hb)
    · have e : b + (0, 1) = c := Prod.ext (by simp; omega) (by simp; omega)
      exact h b hb (e ▸ hc)

/-- **`|Z| ≤ |E|`.**  A horizontal domino `{d, d + (0, 1)}` of the outer `V` places a translate of
`Z = Row₂ ∘_μ J` inside `E = V ∘_μ J`: the type-(a) copy origins are affine. -/
theorem card_twoCopy_le (hca : μ.case = .a) {V : Diagram} (hV : V.Nonempty) {d : ℤ × ℤ}
    (hd : d ∈ V) (hd' : d + (0, 1) ∈ V) : (twoCopy μ).card ≤ (μ.compose V).card := by
  have hrow : row2.Nonempty := ⟨(0, 0), by simp [row2]⟩
  have orig : ∀ (D : Diagram) (x : ℤ × ℤ), μ.origin D x = content x • μ.v + x.1 • eCell := by
    intro D x; unfold MarkedInner.origin; rw [hca]
  have sub : SkewGluing.translate (content d • μ.v + d.1 • eCell) (twoCopy μ) ⊆ μ.compose V := by
    intro y hy
    rw [mem_translate] at hy
    change y - _ ∈ μ.compose row2 at hy
    rw [MarkedInner.mem_compose hrow] at hy
    rw [MarkedInner.mem_compose hV]
    rcases hy with ⟨x, hx, hxE⟩ | ⟨x, -, hS, -⟩
    · left
      refine ⟨d + x, ?_, ?_⟩
      · simp only [row2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [show d + ((0 : ℤ), (0 : ℤ)) = d from add_zero d]; exact hd
        · exact hd'
      · rw [mem_translate] at hxE ⊢
        rw [orig] at hxE ⊢
        convert hxE using 1
        rw [content_add]
        simp only [Prod.fst_add, add_smul]
        abel
    · exfalso
      unfold MarkedInner.SameRibbon at hS
      rw [hca] at hS
      exact hS.2
  calc (twoCopy μ).card = (SkewGluing.translate (content d • μ.v + d.1 • eCell) (twoCopy μ)).card :=
        (card_translate' _ _).symm
    _ ≤ _ := Finset.card_le_card sub

/-! ### Reflection of `Z` and of `J` -/

/-- **`Z = Z*` gives `J = J*`**: the last `r + v` places of `Z` carry the row word of `J` and the
first `r + v` its column word. -/
theorem rotate_of_twoCopy (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a)
    (hph : μ.IsPhases s t) {w : ℤ × ℤ}
    (hZ : SkewGluing.rotate (twoCopy μ) = SkewGluing.translate w (twoCopy μ)) :
    ∃ w', SkewGluing.rotate μ.E = SkewGluing.translate w' μ.E := by
  have hl : μ.IsLegalNonempty := ⟨hμ, hW⟩
  have hJ : IsConnectedSkew μ.E := hl.isConnectedSkew_E
  have hZc := isConnectedSkew_twoCopy hμ (μ := μ)
  have hNJ : span μ.E = μ.period.toNat + μ.width := span_E_nat hl
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hvr := hw.v_lt; have hv1 := hw.v_pos; have ht := hw.t_lt; have hs1 := hw.s_pos
  obtain ⟨hNZ, -, -⟩ :=
    twoCopy_comparison hμ hW hca hph (r := μ.period.toNat) (v := μ.width) rfl rfl
  have two := ord_two_copy hl hca hph
  have cl := fun (k : ℕ) (hk : k ≤ 2 * μ.period.toNat + μ.width) => twoCopy_closed hμ hW hca hph hk
  have hpos : 0 < span (twoCopy μ) := by omega
  have hYt : closedY μ.E t.toNat = 1 := by
    rcases Nat.eq_zero_or_pos t.toNat with h0 | h0
    · rw [h0, closedY_zero]
    · rw [closedY_interior h0 (by omega)]; exact hw.capA h0
  have hXr : closedX μ.E μ.period.toNat = 0 := by
    have := (two 0 (by omega)).1
    rw [zero_add, if_neg (by omega), closedX_zero] at this; linarith
  -- the column word of `Z` on `[0, N_J]` is that of `J`
  have hYZ : ∀ k ≤ span μ.E, closedY (twoCopy μ) k = closedY μ.E k := by
    intro k hk
    rw [(cl k (by omega)).2]
    by_cases hkr : k ≤ μ.period.toNat
    · have h1 : ¬ (k = μ.period.toNat + t.toNat ∧ 0 < t.toNat) := fun h => by omega
      rw [if_neg h1, if_pos hkr]
    · rw [if_neg hkr]
      have e := (two (k - μ.period.toNat) (by omega)).2
      rw [show k - μ.period.toNat + μ.period.toNat = k by omega] at e
      by_cases h1 : k = μ.period.toNat + t.toNat ∧ 0 < t.toNat
      · rw [if_pos h1]
        rw [if_pos (show k - μ.period.toNat = t.toNat by omega),
          show k - μ.period.toNat = t.toNat by omega, hYt] at e
        linarith
      · rw [if_neg h1]
        have h2 : ¬ k - μ.period.toNat = t.toNat := fun h => h1 ⟨by omega, by omega⟩
        rw [if_neg h2] at e
        linarith
  -- the row word of `Z` on `[r, N_Z]` is that of `J`
  have hXZ : ∀ z ≤ span μ.E, closedX (twoCopy μ) (z + μ.period.toNat) = closedX μ.E z := by
    intro z hz
    rw [(cl _ (by omega)).1]
    rcases Nat.eq_zero_or_pos z with rfl | hz0
    · rw [zero_add, if_pos le_rfl, hXr, closedX_zero]
    · rw [if_neg (by omega), show z + μ.period.toNat - μ.period.toNat = z by omega]
  -- `X_J(y) = Y_J(N_J - y)`
  have key : ∀ y ≤ span μ.E, closedX μ.E y = closedY μ.E (span μ.E - y) := by
    intro y hy
    have e := closedX_rotate hZc hpos (y := y + μ.period.toNat) (by omega)
    rw [hZ, closedX_translate hZc w (by omega)] at e
    rw [← hXZ y hy, e, show span (twoCopy μ) - (y + μ.period.toNat) = span μ.E - y by omega,
      hYZ _ (by omega)]
  have hpJ : 0 < span μ.E := by omega
  have hRJ : IsConnectedSkew (SkewGluing.rotate μ.E) := isConnectedSkew_rotate hJ
  refine eq_translate_of_bits hJ hRJ span_rotate.symm (fun k h1 h2 => ?_) (fun k h1 h2 => ?_)
  · change wordA μ.E k = wordA (SkewGluing.rotate μ.E) k
    rw [← closedY_interior (P := μ.E) (by omega) h2,
      ← closedY_interior (P := SkewGluing.rotate μ.E) (by omega) (by rw [span_rotate]; exact h2),
      closedY_rotate hJ hpJ h2.le, key (span μ.E - k) (by omega),
      show span μ.E - (span μ.E - k) = k by omega]
  · change wordB μ.E k = wordB (SkewGluing.rotate μ.E) k
    rw [← closedX_interior (P := μ.E) (by omega) h2,
      ← closedX_interior (P := SkewGluing.rotate μ.E) (by omega) (by rw [span_rotate]; exact h2),
      closedX_rotate hJ hpJ h2.le, key k h2.le]

/-! ### The EMPTY two-copy diagram -/

/-- **The EMPTY two-copy comparison**: `v = 0`, `p = r`, `q = 0`, the missing middle row
`X_Z(r) = 0`, and the two windows of `Z` reading `J`. -/
theorem twoCopy_comparison_empty (hμ : μ.IsLegal) (hW : μ.W = ∅) {r : ℕ}
    (hr : r = μ.period.toNat) :
    span (twoCopy μ) = 2 * r + 0 ∧
      (∀ x ≤ r + 0,
        closedX (twoCopy μ) (x + r) - closedX (twoCopy μ) x = (if x = r then 1 else 0) ∧
        closedY (twoCopy μ) (x + r) - closedY (twoCopy μ) x = -(if x = 0 then 1 else 0)) ∧
      closedX (twoCopy μ) r = 0 ∧
      (∀ k ≤ span μ.E, closedY (twoCopy μ) k = closedY μ.E k) ∧
      (∀ z ≤ span μ.E, closedX (twoCopy μ) (z + r) = closedX μ.E z) := by
  have he : μ.IsLegalEmpty := ⟨hμ, hW⟩
  have hca := he.case_a
  have hw0 : μ.width = 0 := width_zero_of_empty hW
  have hph : μ.HasPhases μ.width 0 := Or.inl ⟨hW, by rw [hw0]; rfl, rfl⟩
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := hμ.period_toNat_cast
  have hJ : IsConnectedSkew μ.E := hμ.1.1
  have hNJ : span μ.E = r := by have := he.span_eq; rw [hr]; omega
  have hr1 : 1 ≤ r := by have := hμ.period_pos; omega
  have hspan : span (twoCopy μ) = 2 * r + 0 := by
    have : (span (twoCopy μ) : ℤ) = 2 * μ.period + μ.width := by
      unfold twoCopy; rw [MarkedInner.span_compose row2_connected hμ, span_row2]
    rw [hw0, ← hrz, ← hr] at this
    omega
  have cX : ∀ k ≤ 2 * r, closedX (twoCopy μ) k =
      if k ≤ r then (if k = r then 0 else closedX μ.E k) else closedX μ.E (k - r) := by
    intro k hk
    have e := Comparison.Xw_twoCopy hμ hca hph (k := (k : ℤ)) (by positivity)
      (by rw [hw0, ← hrz, ← hr]; push_cast; omega)
    rw [Xw_natCast] at e
    rw [e, hw0, ← hrz, ← hr]
    push_cast
    by_cases h1 : k ≤ r
    · rw [if_pos (by exact_mod_cast h1), if_pos h1]
      by_cases h2 : k = r
      · rw [if_pos (by push_cast; omega), if_pos h2]
      · rw [if_neg (by push_cast; omega), if_neg h2, Xw_natCast]
    · rw [if_neg (by exact_mod_cast h1), if_neg h1,
        show (k : ℤ) - r = ((k - r : ℕ) : ℤ) by push_cast [Nat.cast_sub (by omega : r ≤ k)]; ring,
        Xw_natCast]
  have cY : ∀ k ≤ 2 * r, closedY (twoCopy μ) k =
      if k ≤ r then closedY μ.E k else closedY μ.E (k - r) := by
    intro k hk
    have e := Comparison.Yw_twoCopy hμ hca hph (k := (k : ℤ)) (by positivity)
      (by rw [hw0, ← hrz, ← hr]; push_cast; omega)
    rw [Yw_natCast] at e
    rw [e, ← hrz, ← hr]
    by_cases h1 : k ≤ r
    · rw [if_pos (by exact_mod_cast h1), if_pos h1, Yw_natCast]
    · rw [if_neg (by exact_mod_cast h1), if_neg h1,
        show (k : ℤ) - r = ((k - r : ℕ) : ℤ) by push_cast [Nat.cast_sub (by omega : r ≤ k)]; ring,
        Yw_natCast]
  have hpos : 0 < span μ.E := by omega
  have XN := closedX_span hpos
  have YN := closedY_span hpos
  rw [hNJ] at XN YN
  refine ⟨hspan, fun x hx => ⟨?_, ?_⟩, ?_, fun k hk => ?_, fun z hz => ?_⟩
  · rw [cX _ (by omega), cX _ (by omega)]
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rw [zero_add, if_pos le_rfl, if_pos rfl, if_pos (Nat.zero_le r), if_neg (by omega),
        closedX_zero, if_neg (by omega)]; ring
    · rw [if_neg (by omega), show x + r - r = x by omega]
      by_cases hxr : x = r
      · rw [if_pos hxr.le, if_pos hxr, if_pos hxr, hxr, XN]; ring
      · rw [if_pos (by omega), if_neg hxr, if_neg hxr]; ring
  · rw [cY _ (by omega), cY _ (by omega)]
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rw [zero_add, if_pos le_rfl, if_pos (Nat.zero_le r), YN, closedY_zero, if_pos rfl]; ring
    · rw [if_neg (by omega), show x + r - r = x by omega, if_pos (by omega), if_neg (by omega)]
      ring
  · rw [cX _ (by omega), if_pos le_rfl, if_pos rfl]
  · rw [cY _ (by omega), if_pos (by omega)]
  · rw [cX _ (by omega)]
    rcases Nat.eq_zero_or_pos z with rfl | hz0
    · rw [zero_add, if_pos le_rfl, if_pos rfl, closedX_zero]
    · rw [if_neg (by omega), show z + r - r = z by omega]

/-- **`Z = Z*` gives `J = J*`**, from the two windows of `Z` reading `J`. -/
theorem rotate_of_windows {Z J : Diagram} (hZc : IsConnectedSkew Z) (hJ : IsConnectedSkew J)
    {r : ℕ} (hN : span Z = span J + r) (hpJ : 0 < span J)
    (hYZ : ∀ k ≤ span J, closedY Z k = closedY J k)
    (hXZ : ∀ z ≤ span J, closedX Z (z + r) = closedX J z) {w : ℤ × ℤ}
    (hZ : SkewGluing.rotate Z = SkewGluing.translate w Z) :
    ∃ w', SkewGluing.rotate J = SkewGluing.translate w' J := by
  have hpos : 0 < span Z := by omega
  have key : ∀ y ≤ span J, closedX J y = closedY J (span J - y) := by
    intro y hy
    have e := closedX_rotate hZc hpos (y := y + r) (by omega)
    rw [hZ, closedX_translate hZc w (by omega)] at e
    rw [← hXZ y hy, e, show span Z - (y + r) = span J - y by omega, hYZ _ (by omega)]
  have hRJ : IsConnectedSkew (SkewGluing.rotate J) := isConnectedSkew_rotate hJ
  refine eq_translate_of_bits hJ hRJ span_rotate.symm (fun k h1 h2 => ?_) (fun k h1 h2 => ?_)
  · change wordA J k = wordA (SkewGluing.rotate J) k
    rw [← closedY_interior (P := J) (by omega) h2,
      ← closedY_interior (P := SkewGluing.rotate J) (by omega) (by rw [span_rotate]; exact h2),
      closedY_rotate hJ hpJ h2.le, key (span J - k) (by omega),
      show span J - (span J - k) = k by omega]
  · change wordB J k = wordB (SkewGluing.rotate J) k
    rw [← closedX_interior (P := J) (by omega) h2,
      ← closedX_interior (P := SkewGluing.rotate J) (by omega) (by rw [span_rotate]; exact h2),
      closedX_rotate hJ hpJ h2.le, key k h2.le]

end SkewRibbonRecognition
