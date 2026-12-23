-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/CutChildren.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/CutChildren.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/CutChildren.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SignedCuts
import SkewRibbonRecognition.Children.ChartBridge
import SkewRibbonRecognition.Boundary.TwoWindowMixed
import SkewGluing.FoldSupplied.Basics

/-!
# The actual cut children

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The signed terminal comparison"
(`app:boundary`, `ge:terminal-signed`, `ge:eq:signed-cuts`, and "the coface supply gives actual
connected whole children with `|S|, |T| < |J|`").

For a connected `J` of span `N`, the four physical cuts `ge:eq:signed-cuts` are realized as actual
diagrams from their closed words: `cutS J h j` has `X_S = X_J ∩ (0, h]`,
`Y_S = (Y_J ∩ [0, h]) \ {j}`, and `cutT J h L ℓ` has `X_T = ((X_J ∩ [L, N]) \ {ℓ}) - L`,
`Y_T = (Y_J ∩ [L, N)) - L`.

The cuts are strict block cuts of `J`, with closed heights `h_J(k) = ∑_{i ≤ k} (Y_J(i) - X_J(i))`:

* `HeadCut J h j`: `1 ≤ j ≤ h < N`, `j` is a column of `J`, `h_J(h) = 1`, and `h_J(k) ≥ 2` on
  `j ≤ k < h`;
* `TailCut J L ℓ`: `1 ≤ L ≤ ℓ < N`, `ℓ` is a row of `J`, `h_J(L - 1) = 1`, and `h_J(k) ≥ 2` on
  `L ≤ k < ℓ`.

Under these, both children are connected of span `h` (with `L + h = N`), satisfy every cut identity
of `SignedCuts` (`signedCuts_cut`), and so the comparisons `ge:eq:signed-W`, `ge:eq:signed-G`, and
are strictly smaller in area than `J` (`card_cutS_lt`, `card_cutT_lt`).  The equality `s_S = s_T`
is not part of the cut.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied Finset

/-! ### Diagrams from closed words -/

theorem closedX_fromBits {N : ℕ} {A B : ℕ → ℤ} (h : IsBitData N A B) {k : ℕ} (h1 : 1 ≤ k)
    (hk : k < N) : closedX (fromBits N A B) k = B k := by
  have hs := span_fromBits h
  rw [closedX_interior (by omega) (by omega)]
  exact bitB_fromBits h h1 hk

theorem closedY_fromBits {N : ℕ} {A B : ℕ → ℤ} (h : IsBitData N A B) {k : ℕ} (h1 : 1 ≤ k)
    (hk : k < N) : closedY (fromBits N A B) k = A k := by
  have hs := span_fromBits h
  rw [closedY_interior (by omega) (by omega)]
  exact bitA_fromBits h h1 hk

/-- The closed height is the height word of the closed words. -/
theorem heightWord_closed (P : Diagram) (k : ℕ) :
    heightWord (fun i => closedY P i) (fun i => closedX P i) k = closedHeight P k := by
  induction k with
  | zero => simp [heightWord, closedHeight, closedX_zero, closedY_zero]
  | succ k ih => rw [heightWord_succ, closedHeight_succ, ih]

theorem card_translate' (v : ℤ × ℤ) (D : Diagram) : (translate v D).card = D.card :=
  card_image_of_injective _ (add_left_injective v)

/-- The area of a connected diagram is the sum of its closed heights. -/
theorem card_eq_sum_closedHeight {P : Diagram} (hP : IsConnectedSkew P) :
    (P.card : ℤ) = ∑ k ∈ range (span P), closedHeight P k := by
  have e := normalize_eq_fromBits hP
  have hc : (normalize P).card = P.card := card_translate' _ _
  rw [← hc, e, card_fromBits (isBitData_of_isConnectedSkew hP)]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [closedHeight_eq_heightWord hk]
  rfl

theorem closedHeight_pred_span {P : Diagram} (hP : IsConnectedSkew P) :
    closedHeight P (span P - 1) = 1 := by
  have h0 := closedHeight_span hP
  have hpos := span_pos hP
  obtain ⟨n, hn⟩ : ∃ n, span P = n + 1 := ⟨span P - 1, by omega⟩
  rw [hn, closedHeight_succ, ← hn, closedY_span (by omega), closedX_span (by omega)] at h0
  rw [hn, Nat.add_sub_cancel]; linarith

/-! ### The two cuts -/

/-- The head child `S` of `ge:eq:signed-cuts`: `X_S = X_J ∩ (0, h]`,
`Y_S = (Y_J ∩ [0, h]) \ {j}`. -/
noncomputable def cutS (J : Diagram) (h j : ℕ) : Diagram :=
  fromBits h (fun k => closedY J k - if k = j then 1 else 0) (fun k => closedX J k)

/-- The tail child `T` of `ge:eq:signed-cuts`: `X_T = ((X_J ∩ [L, N]) \ {ℓ}) - L`,
`Y_T = (Y_J ∩ [L, N)) - L`. -/
noncomputable def cutT (J : Diagram) (h L ℓ : ℕ) : Diagram :=
  fromBits h (fun k => closedY J (k + L)) (fun k => closedX J (k + L) - if k + L = ℓ then 1 else 0)

/-- The head of `J` at `h` is a strict block cut through the deleted column `j`. -/
structure HeadCut (J : Diagram) (h j : ℕ) : Prop where
  one_le_j : 1 ≤ j
  j_le : j ≤ h
  lt_span : h < span J
  col : closedY J j = 1
  height_head : closedHeight J h = 1
  height_two : ∀ k, j ≤ k → k < h → 2 ≤ closedHeight J k

/-- The tail of `J` from `L` is a strict block cut through the deleted row `ℓ`. -/
structure TailCut (J : Diagram) (L ℓ : ℕ) : Prop where
  one_le_L : 1 ≤ L
  L_le : L ≤ ℓ
  lt_span : ℓ < span J
  row : closedX J ℓ = 1
  height_tail : closedHeight J (L - 1) = 1
  height_two : ∀ k, L ≤ k → k < ℓ → 2 ≤ closedHeight J k

variable {J : Diagram} {h L j ℓ : ℕ}

namespace HeadCut

theorem endpoints (hJ : IsConnectedSkew J) (hc : HeadCut J h j) :
    closedX J h = 1 ∧ closedY J h = if h = j then 1 else 0 := by
  have hb := closedX_binary hJ h hc.lt_span.le
  have hy := closedY_binary hJ h hc.lt_span.le
  have e := closedHeight_succ J (h - 1)
  rw [show h - 1 + 1 = h by have := hc.one_le_j; have := hc.j_le; omega, hc.height_head] at e
  by_cases hjh : h = j
  · subst hjh
    rw [ite_eq_left rfl]
    have hpos := closedHeight_lt hJ (k := h - 1) (by have := hc.lt_span; omega)
    rw [hc.col] at e
    rcases hb with hb | hb
    · rw [hb] at e; omega
    · exact ⟨hb, hc.col⟩
  · rw [ite_eq_right hjh]
    have h2 := hc.height_two (h - 1) (by have := hc.j_le; omega)
      (by have := hc.one_le_j; have := hc.j_le; omega)
    rcases hb with hb | hb <;> rcases hy with hy | hy <;> rw [hb, hy] at e <;>
      omega

theorem heightWord_cutS (hc : HeadCut J h j) (k : ℕ) :
    heightWord (fun k => closedY J k - if k = j then 1 else 0) (fun k => closedX J k) k =
      closedHeight J k - if j ≤ k then 1 else 0 := by
  induction k with
  | zero =>
    have := hc.one_le_j
    rw [← heightWord_closed]; simp [heightWord]; omega
  | succ k ih =>
    rw [heightWord_succ, ih, closedHeight_succ]
    by_cases h1 : j ≤ k
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    · by_cases h2 : k + 1 = j
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; ring

theorem isBitData (hJ : IsConnectedSkew J) (hc : HeadCut J h j) :
    IsBitData h (fun k => closedY J k - if k = j then 1 else 0) (fun k => closedX J k) := by
  have hj1 := hc.one_le_j
  have hjh := hc.j_le
  have hN := hc.lt_span
  refine ⟨by omega, fun k h1 hk => ⟨?_, closedX_binary hJ k (by omega)⟩, fun k hk => ?_, ?_⟩
  · dsimp only
    by_cases hkj : k = j
    · subst hkj; rw [ite_eq_left rfl, hc.col]; simp
    · rw [ite_eq_right hkj, sub_zero]; exact closedY_binary hJ k (by omega)
  · rw [heightWord_cutS hc]
    have := closedHeight_lt hJ (k := k) (by omega)
    by_cases hjk : j ≤ k
    · rw [ite_eq_left hjk]; have := hc.height_two k hjk hk; omega
    · rw [ite_eq_right hjk]; omega
  · rw [heightWord_cutS hc]
    have e := closedHeight_succ J (h - 1)
    rw [show h - 1 + 1 = h by omega, hc.height_head] at e
    obtain ⟨hx, hy⟩ := hc.endpoints hJ
    rw [hx, hy] at e
    by_cases hjj : h = j
    · rw [ite_eq_left hjj] at e; rw [ite_eq_right (by omega)]; omega
    · rw [ite_eq_right hjj] at e; rw [ite_eq_left (by omega)]; omega

end HeadCut

namespace TailCut

theorem endpoints (hJ : IsConnectedSkew J) (hc : TailCut J L ℓ) :
    closedY J L = 1 ∧ closedX J L = if L = ℓ then 1 else 0 := by
  have hL := hc.one_le_L
  have hℓ := hc.L_le
  have hN := hc.lt_span
  have hb := closedX_binary hJ L (by omega)
  have hy := closedY_binary hJ L (by omega)
  have e := closedHeight_succ J (L - 1)
  rw [show L - 1 + 1 = L by omega, hc.height_tail] at e
  by_cases hLℓ : L = ℓ
  · subst hLℓ
    rw [ite_eq_left rfl, hc.row] at *
    have := closedHeight_lt hJ (k := L) (by omega)
    rcases hy with hy | hy <;> rw [hy] at e ⊢ <;> [omega; exact ⟨rfl, rfl⟩]
  · rw [ite_eq_right hLℓ]
    have := hc.height_two L le_rfl (by omega)
    rcases hb with hb | hb <;> rcases hy with hy | hy <;> rw [hb, hy] at e <;>
      omega

theorem heightWord_cutT (hJ : IsConnectedSkew J) (hc : TailCut J L ℓ) (k : ℕ) :
    heightWord (fun k => closedY J (k + L))
        (fun k => closedX J (k + L) - if k + L = ℓ then 1 else 0) k =
      closedHeight J (k + L) - 1 + if ℓ ≤ k + L then 1 else 0 := by
  obtain ⟨hy, hx⟩ := hc.endpoints hJ
  have hL := hc.one_le_L
  induction k with
  | zero =>
    have e := closedHeight_succ J (L - 1)
    rw [show L - 1 + 1 = L by omega, hc.height_tail, hy, hx] at e
    simp only [heightWord, range_zero, sum_empty, add_zero, zero_add]
    by_cases hLℓ : L = ℓ
    · rw [ite_eq_left hLℓ] at e; rw [ite_eq_left (by omega)]; omega
    · rw [ite_eq_right hLℓ] at e; rw [ite_eq_right (by have := hc.L_le; omega)]; omega
  | succ k ih =>
    rw [heightWord_succ, ih, show k + 1 + L = k + L + 1 by omega, closedHeight_succ]
    by_cases h1 : ℓ ≤ k + L
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    · by_cases h2 : k + L + 1 = ℓ
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; ring

theorem isBitData (hJ : IsConnectedSkew J) (hc : TailCut J L ℓ) (hspan : L + h = span J) :
    IsBitData h (fun k => closedY J (k + L))
      (fun k => closedX J (k + L) - if k + L = ℓ then 1 else 0) := by
  have hL := hc.one_le_L
  have hℓ := hc.L_le
  have hN := hc.lt_span
  refine ⟨by omega, fun k h1 hk => ⟨closedY_binary hJ _ (by omega), ?_⟩, fun k hk => ?_, ?_⟩
  · dsimp only
    by_cases hkℓ : k + L = ℓ
    · rw [ite_eq_left hkℓ, hkℓ, hc.row]; simp
    · rw [ite_eq_right hkℓ, sub_zero]; exact closedX_binary hJ _ (by omega)
  · rw [heightWord_cutT hJ hc]
    have := closedHeight_lt hJ (k := k + L) (by omega)
    by_cases h1 : ℓ ≤ k + L
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]; have := hc.height_two (k + L) (by omega) (by omega); omega
  · rw [heightWord_cutT hJ hc, show h - 1 + L = span J - 1 by omega, closedHeight_pred_span hJ,
      ite_eq_left (by omega)]
    ring

end TailCut

/-! ### The cut identities and the areas -/

/-- **`ge:eq:signed-cuts`.**  The actual children satisfy the four physical cuts. -/
theorem signedCuts_cut (hJ : IsConnectedSkew J) (hS : HeadCut J h j) (hT : TailCut J L ℓ)
    (hspan : L + h = span J) : SignedCuts J h L j ℓ (cutS J h j) (cutT J h L ℓ) := by
  have bS := hS.isBitData hJ
  have bT := hT.isBitData hJ hspan
  have sS := span_fromBits bS
  have sT := span_fromBits bT
  obtain ⟨hxh, hyh⟩ := hS.endpoints hJ
  obtain ⟨hyL, hxL⟩ := hT.endpoints hJ
  have hj1 := hS.one_le_j
  have hjh := hS.j_le
  have hL := hT.one_le_L
  have hℓ := hT.L_le
  have hN := hT.lt_span
  have hpos : 0 < h := by omega
  have eXS : closedX (fromBits h _ _) h = 1 :=
    sS ▸ closedX_span (P := cutS J h j) (by rw [cutS, sS]; omega)
  have eYS : closedY (fromBits h _ _) h = 0 :=
    sS ▸ closedY_span (P := cutS J h j) (by rw [cutS, sS]; omega)
  have eXT : closedX (fromBits h _ _) h = 1 :=
    sT ▸ closedX_span (P := cutT J h L ℓ) (by rw [cutT, sT]; omega)
  have eYT : closedY (fromBits h _ _) h = 0 :=
    sT ▸ closedY_span (P := cutT J h L ℓ) (by rw [cutT, sT]; omega)
  have eJX : closedX J (h + L) = 1 := by
    rw [show h + L = span J by omega]; exact closedX_span (by omega)
  have eJY : closedY J (h + L) = 0 := by
    rw [show h + L = span J by omega]; exact closedY_span (by omega)
  refine ⟨isConnectedSkew_fromBits bS, isConnectedSkew_fromBits bT, hspan, sS, sT, ?_, ?_, ?_, ?_⟩
  · intro x hx
    unfold cutS
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · rw [closedX_zero, closedX_zero]
    rcases hx.lt_or_eq with hlt | hxe
    · exact closedX_fromBits bS h0 hlt
    · rw [hxe, eXS, hxh]
  · intro x hx
    unfold cutS
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · rw [closedY_zero, closedY_zero, ite_eq_right (by omega)]; ring
    rcases hx.lt_or_eq with hlt | hxe
    · exact closedY_fromBits bS h0 hlt
    · rw [hxe, eYS, hyh]
      by_cases hjj : h = j <;> simp [hjj]
  · intro x hx
    unfold cutT
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · rw [closedX_zero, zero_add, hxL]; simp
    rcases hx.lt_or_eq with hlt | hxe
    · exact closedX_fromBits bT h0 hlt
    · rw [hxe, eXT, eJX, ite_eq_right (by omega)]; ring
  · intro x hx
    unfold cutT
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · rw [closedY_zero, zero_add, hyL]
    rcases hx.lt_or_eq with hlt | hxe
    · exact closedY_fromBits bT h0 hlt
    · rw [hxe, eYT, eJY]

theorem cutS_connected (hJ : IsConnectedSkew J) (hS : HeadCut J h j) :
    IsConnectedSkew (cutS J h j) := isConnectedSkew_fromBits (hS.isBitData hJ)

theorem cutT_connected (hJ : IsConnectedSkew J) (hT : TailCut J L ℓ) (hspan : L + h = span J) :
    IsConnectedSkew (cutT J h L ℓ) := isConnectedSkew_fromBits (hT.isBitData hJ hspan)

/-- The head child is strictly smaller in area than `J`. -/
theorem card_cutS_lt (hJ : IsConnectedSkew J) (hS : HeadCut J h j) :
    (cutS J h j).card < J.card := by
  have bS := hS.isBitData hJ
  have hN := hS.lt_span
  have eS := card_fromBits bS
  have eJ := card_eq_sum_closedHeight hJ
  have hle : ∑ k ∈ range h, heightWord (fun k => closedY J k - if k = j then 1 else 0)
      (fun k => closedX J k) k ≤ ∑ k ∈ range h, closedHeight J k :=
    sum_le_sum fun k _ => by rw [hS.heightWord_cutS]; split_ifs <;> omega
  have hsplit := sum_range_add_sum_Ico (fun k => closedHeight J k) hN.le
  have hpos : 0 < ∑ k ∈ Ico h (span J), closedHeight J k :=
    sum_pos (fun k hk => closedHeight_lt hJ (mem_Ico.mp hk).2) ⟨h, mem_Ico.mpr ⟨le_rfl, hN⟩⟩
  unfold cutS
  have : ((fromBits h (fun k => closedY J k - if k = j then 1 else 0)
      (fun k => closedX J k)).card : ℤ) < J.card := by linarith
  exact_mod_cast this

/-- The tail child is strictly smaller in area than `J`. -/
theorem card_cutT_lt (hJ : IsConnectedSkew J) (hT : TailCut J L ℓ) (hspan : L + h = span J) :
    (cutT J h L ℓ).card < J.card := by
  have bT := hT.isBitData hJ hspan
  have hL := hT.one_le_L
  have eT := card_fromBits bT
  have eJ := card_eq_sum_closedHeight hJ
  have hle : ∑ k ∈ range h, heightWord (fun k => closedY J (k + L))
      (fun k => closedX J (k + L) - if k + L = ℓ then 1 else 0) k ≤
      ∑ k ∈ range h, closedHeight J (k + L) :=
    sum_le_sum fun k _ => by rw [hT.heightWord_cutT hJ]; split_ifs <;> omega
  have hshift : ∑ k ∈ range h, closedHeight J (k + L) = ∑ k ∈ Ico L (span J), closedHeight J k := by
    rw [← hspan, sum_Ico_eq_sum_range, show L + h - L = h by omega]
    exact sum_congr rfl fun k _ => by rw [add_comm]
  have hsplit := sum_range_add_sum_Ico (fun k => closedHeight J k) (show L ≤ span J by omega)
  have hpos : 0 < ∑ k ∈ range L, closedHeight J k :=
    sum_pos (fun k hk => closedHeight_lt hJ (by have := mem_range.mp hk; omega))
      ⟨0, mem_range.mpr (by omega)⟩
  unfold cutT
  have : ((fromBits h (fun k => closedY J (k + L))
      (fun k => closedX J (k + L) - if k + L = ℓ then 1 else 0)).card : ℤ) < J.card := by
    linarith
  exact_mod_cast this

/-- **`ge:terminal-signed`, the coface children.**  The actual cut children are connected, satisfy
the four physical cuts, and are strictly smaller than `J`, hence than any `n > |J|`. -/
theorem cut_children (hJ : IsConnectedSkew J) (hS : HeadCut J h j) (hT : TailCut J L ℓ)
    (hspan : L + h = span J) {n : ℕ} (hn : J.card < n) :
    SignedCuts J h L j ℓ (cutS J h j) (cutT J h L ℓ) ∧ (cutS J h j).card < n ∧
      (cutT J h L ℓ).card < n :=
  ⟨signedCuts_cut hJ hS hT hspan, (card_cutS_lt hJ hS).trans hn,
    (card_cutT_lt hJ hT hspan).trans hn⟩

end SkewRibbonRecognition
