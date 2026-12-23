-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/TerminalChildren.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/TerminalChildren.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/TerminalChildren.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedChildren
import SkewRibbonRecognition.Children.CutChildren
import SkewRibbonRecognition.Boundary.InnerFold

/-!
# The terminal coface children

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, `ph:active-dichotomy`) and "The signed terminal
comparison" (`ge:terminal-signed`, "the coface supply gives actual connected whole children with
`|S|, |T| < |J|`"): a `G`-pair `G*_k = c G_j` between the cofaces of a connected `J` and of
`J* = rot J` gives the cut children of `ge:eq:signed-cuts`.

* `coface_G_child`: the connected child of the coface `G_j` of a connected diagram `D`, of head
  `h` with `j ≤ h < N_D`, with closed words `X_S = X_D ∩ (0, h]`, `Y_S = (Y_D ∩ [0, h]) \ {j}`,
  strictly smaller area, and the coface as a signed quotient by a denominator of smaller spans.
* `terminal_children`: the child of `G_j` on `J` and the rotation of the child of `G*_k` on `J*`
  have a common head `h` and satisfy `SignedCuts J h (N - h) j (N - k)`, with `s_S = s_T`.
* `signedCuts_heights`: for any cut children, `1 ≤ L` and the true block cut `h_J(L - 1) = 1`.
* `coface_P_child`, `terminal_P_children`: the child of a coface `P_a` inserts the row `a`; a
  `P`-pair gives, after the whole antitranspose (`ph:transpose`), the cut children of `AT(J)`.
* `terminal_L_le`: on a positive type-(a) finer with contacts `s`, `t`, the block cut at
  `L - 1 < v` forces `L ≤ s` (the source height on `[s, v)` is at least two).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Finset Comparison

/-- **The child of `G_j` on a profile.** -/
theorem coface_G_child_of {D : Diagram} {n : ℕ} (P : Profile n)
    (hsp : (span D : ℤ) = P.xi 0) (hcard : D.card = P.cells.card)
    (hXD : ∀ x : ℕ, x ≤ span D → closedX D x = if ∃ i, P.xi i = (x : ℤ) then 1 else 0)
    (hYD : ∀ x : ℕ, x ≤ span D → closedY D x = if ∃ j, P.zeta j = (x : ℤ) then 1 else 0)
    (jk : Fin n) :
    ∃ (S A : Diagram) (e : ℕ), IsConnectedSkew S ∧ properCols P jk ≤ (span S : ℤ) ∧
      span S < span D ∧
      (∀ x ≤ span S, closedX S x = closedX D x) ∧
      (∀ x ≤ span S, closedY S x = closedY D x - if (x : ℤ) = properCols P jk then 1 else 0) ∧
      S.card < D.card ∧ IsSkew A ∧ (∀ C ∈ edgeComponents A, span C < span S) ∧
      cofaceG P jk = (-1) ^ e * algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur A) := by
  classical
  obtain ⟨c, m, S, -, hcjk, hcut, hS, hSx, hSz, hScard, hspan, hskew, hG⟩ := coface_G_lists P jk
  have hspS := Profile.span_cells S
  have hc : c < n := by have := jk.isLt; omega
  set H := S.xi 0 with hHdef
  have hrowc : properRows P ⟨c, hc⟩ ≤ H := by
    obtain ⟨i, hi⟩ := (hSx (properRows P ⟨c, hc⟩)).mpr ⟨⟨c, hc⟩, le_rfl, rfl⟩
    rw [← hi]; exact xi_le_head S i
  have hHle : H ≤ properRows P ⟨c, hc⟩ := by
    obtain ⟨i, hi, hiH⟩ := (hSx H).mp ⟨0, rfl⟩
    rw [← hiH]; exact (properRows_strictAnti P).antitone (Fin.le_def.mpr hi)
  have hHN : H < P.xi 0 := by
    have := P.xi_strictAnti (Fin.succ_pos (⟨c, hc⟩ : Fin n))
    change properRows P ⟨c, hc⟩ < P.xi 0 at this
    omega
  have hjH : properCols P jk ≤ H :=
    (properCols_le_rows P jk).trans
      (((properRows_strictAnti P).antitone (Fin.le_def.mpr hcjk)).trans hrowc)
  have hjpos := properCols_pos P jk
  refine ⟨S.cells, lowerCells P c, n - jk.val, hS, by omega, by omega, ?_, ?_, ?_, hskew,
    hspan, hG⟩
  · intro x hx
    rw [closedX_cells S (by omega), hXD x (by omega)]
    have e : (∃ i, S.xi i = (x : ℤ)) ↔ ∃ i, P.xi i = (x : ℤ) := by
      rw [hSx]
      constructor
      · rintro ⟨i, -, hi⟩; exact ⟨i.succ, hi⟩
      · rintro ⟨i, hi⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · omega
        · refine ⟨i', ?_, hi⟩
          by_contra hlt
          push Not at hlt
          have := (properRows_strictAnti P) (show i' < ⟨c, hc⟩ from Fin.lt_def.mpr hlt)
          change P.xi i'.succ > _ at this
          omega
    simp only [e]
  · intro x hx
    rw [closedY_cells S (by omega), hYD x (by omega)]
    simp only [hSz]
    by_cases hxk : (x : ℤ) = properCols P jk
    · have hex : ∃ j, P.zeta j = (x : ℤ) := ⟨jk.castSucc, hxk.symm⟩
      have hnot : ¬ ((x : ℤ) = 0 ∨ ∃ j : Fin n, c ≤ j.val ∧ j ≠ jk ∧ properCols P j = x) := by
        rintro (h0 | ⟨j, -, hj, hjx⟩)
        · omega
        · exact hj ((properCols_strictAnti P).injective (hjx.trans hxk))
      rw [if_neg hnot, if_pos hex, if_pos hxk]; ring
    · rw [if_neg hxk, sub_zero]
      have e : ((x : ℤ) = 0 ∨ ∃ j : Fin n, c ≤ j.val ∧ j ≠ jk ∧ properCols P j = x) ↔
          ∃ j, P.zeta j = (x : ℤ) := by
        constructor
        · rintro (h0 | ⟨j, -, -, hj⟩)
          · exact ⟨Fin.last n, by rw [P.zeta_last, h0]⟩
          · exact ⟨j.castSucc, hj⟩
        · rintro ⟨j, hj⟩
          by_cases hjl : j = Fin.last n
          · subst hjl; rw [P.zeta_last] at hj; exact Or.inl hj.symm
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
          refine Or.inr ⟨j', ?_, fun h => hxk (by rw [← hj, h]; rfl), hj⟩
          by_contra hlt
          push Not at hlt
          have := hcut ⟨c, hc⟩ j' hlt le_rfl
          change properRows P ⟨c, hc⟩ < P.zeta j'.castSucc at this
          omega
      simp only [e]
  · rw [hcard]; exact hScard

/-- **The child of `G_j`** of a connected diagram. -/
theorem coface_G_child {D : Diagram} (hD : IsConnectedSkew D) (jk : Fin (cellProfile D).1) :
    ∃ (S A : Diagram) (e : ℕ), IsConnectedSkew S ∧
      properCols (cellProfile D).2 jk ≤ (span S : ℤ) ∧ span S < span D ∧
      (∀ x ≤ span S, closedX S x = closedX D x) ∧
      (∀ x ≤ span S, closedY S x = closedY D x -
        if (x : ℤ) = properCols (cellProfile D).2 jk then 1 else 0) ∧
      S.card < D.card ∧ IsSkew A ∧ (∀ C ∈ edgeComponents A, span C < span S) ∧
      cofaceG (cellProfile D).2 jk = (-1) ^ e * algebraMap Lambda (FractionRing Lambda)
        (cellSchur S) / algebraMap Lambda (FractionRing Lambda) (cellSchur A) := by
  classical
  obtain ⟨u, hu⟩ := hD.exists_translate_cells
  refine coface_G_child_of (cellProfile D).2 (span_eq_xi_zero hD) ?_ (fun x hx => ?_)
    (fun x hx => ?_) jk
  · conv_lhs => rw [hu]
    exact Finset.card_image_of_injective _ (add_left_injective u)
  · rw [closedX_of_betaX hD hx]; simp [betaX]
  · rw [closedY_of_betaY hD hx]; simp [betaY]

/-- **`ph:coface-data`, a terminal `G`-pair.**  If `G*_{k} = c G_j` for the cofaces of a connected
`J` and of `J* = rot J` at columns `j` of `J` and `k` of `J*`, the child of `G_j` and the rotation
of the child of `G*_k` are the cut children `ge:eq:signed-cuts` of a common head `h`, with
`L = N - h`, the deleted column `j` and the deleted row `ℓ = N - k`, of equal functions and
strictly smaller areas. -/
theorem terminal_children {J : Diagram} (hJ : IsConnectedSkew J) (jk : Fin (cellProfile J).1)
    (jk' : Fin (cellProfile (SkewGluing.rotate J)).1) {c : ℚ}
    (heq : cofaceG (cellProfile (SkewGluing.rotate J)).2 jk' =
      (c : FractionRing Lambda) * cofaceG (cellProfile J).2 jk) :
    ∃ (h : ℕ) (S T : Diagram),
      SignedCuts J h (span J - h) (properCols (cellProfile J).2 jk).toNat
        (span J - (properCols (cellProfile (SkewGluing.rotate J)).2 jk').toNat) S T ∧
      cellSchur S = cellSchur T ∧ S.card < J.card ∧ T.card < J.card ∧
      properCols (cellProfile J).2 jk ≤ h ∧
      properCols (cellProfile (SkewGluing.rotate J)).2 jk' ≤ h ∧ h < span J := by
  have hR := isConnectedSkew_rotate hJ
  obtain ⟨S, A, e, hS, hjS, hSN, hSX, hSY, hScard, hA, hAsp, hG⟩ := coface_G_child hJ jk
  obtain ⟨S', A', e', hS', hjS', hSN', hSX', hSY', hScard', hA', hAsp', hG'⟩ :=
    coface_G_child hR jk'
  rw [hG, hG'] at heq
  obtain ⟨hst, -, -⟩ := child_equality_signed hS' hS hA' hA hAsp' hAsp e' e heq
  have hspan : span S' = span S := span_eq_of_cellSchur_eq hS' hS hst
  rw [span_rotate] at hSN'
  set h := span S with hhdef
  set N := span J with hNdef
  set j := properCols (cellProfile J).2 jk with hjdef
  set k := properCols (cellProfile (SkewGluing.rotate J)).2 jk' with hkdef
  have hj0 : 0 < j := properCols_pos _ _
  have hk0 : 0 < k := properCols_pos _ _
  have hpos : 0 < span S' := by have := span_pos hS'; omega
  have hNpos : 0 < N := by omega
  refine ⟨h, S, SkewGluing.rotate S', ⟨hS, isConnectedSkew_rotate hS', by omega, rfl,
    by rw [span_rotate, hspan], fun x hx => hSX x hx, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩, by rw [cellSchur_rotate, hst], hScard, ?_, hjS, by omega, by omega⟩
  · rw [hSY x hx]
    congr 2
    exact propext ⟨fun h1 => by omega, fun h1 => by omega⟩
  · rw [closedX_rotate hS' hpos (by omega), hspan, hSY' (h - x) (by omega),
      closedY_rotate hJ hNpos (by omega)]
    rw [show N - (h - x) = x + (N - h) by omega]
    congr 2
    exact propext ⟨fun h1 => by omega, fun h1 => by omega⟩
  · rw [closedY_rotate hS' hpos (by omega), hspan, hSX' (h - x) (by omega),
      closedX_rotate hJ hNpos (by omega)]
    rw [show N - (h - x) = x + (N - h) by omega]
  · rw [Chart.card_rotate]; rw [Chart.card_rotate] at hScard'; exact hScard'

/-- **The true block cuts of the cut children.**  Cut children of a connected `J`, with the deleted
column `j < N` and the deleted row `L ≤ ℓ ≤ N`, have `1 ≤ L` and `h_J(L - 1) = 1`. -/
theorem signedCuts_heights {J S T : Diagram} {h L j ℓ : ℕ} (hJ : IsConnectedSkew J)
    (hc : SignedCuts J h L j ℓ S T) (hjN : j < span J) (hjh : j ≤ h) (hLℓ : L ≤ ℓ)
    (hℓN : ℓ ≤ span J) :
    1 ≤ L ∧ closedHeight J (L - 1) = 1 := by
  have hN := hc.span_L
  have hS := hc.connS
  have hT := hc.connT
  have h0 : ∀ P : Diagram, closedHeight P 0 = closedY P 0 - closedX P 0 := fun P => by
    simp [closedHeight]
  -- the height of `S`, and of `T`
  have hSh : ∀ x ≤ h, closedHeight S x = closedHeight J x - if j ≤ x then 1 else 0 := by
    intro x hx
    induction x with
    | zero =>
      rw [h0, h0, hc.cutYS 0 (by omega), hc.cutXS 0 (by omega)]
      split_ifs <;> omega
    | succ x ih =>
      rw [closedHeight_succ, closedHeight_succ, ih (by omega), hc.cutYS _ hx, hc.cutXS _ hx]
      split_ifs <;> omega
  have hS0 : 0 < span S := by have := span_pos hS; omega
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exfalso
    have e := hSh (span J - 1) (by omega)
    rw [closedHeight_pred_span hJ, if_pos (by omega)] at e
    have := closedHeight_lt hS (k := span J - 1) (by rw [hc.spanS]; omega)
    omega
  have hTh : ∀ x ≤ h, closedHeight T x + closedHeight J (L - 1) =
      closedHeight J (x + L) + if ℓ ≤ x + L then 1 else 0 := by
    intro x hx
    induction x with
    | zero =>
      have e : 0 + L = (L - 1) + 1 := by omega
      rw [h0, hc.cutYT 0 (by omega), hc.cutXT 0 (by omega), e, closedHeight_succ, ← e]
      simp only [zero_add]
      split_ifs <;> omega
    | succ x ih =>
      rw [closedHeight_succ, show x + 1 + L = (x + L) + 1 by omega, closedHeight_succ,
        hc.cutYT _ hx, hc.cutXT _ hx]
      have := ih (by omega)
      rw [show x + 1 + L = (x + L) + 1 by omega]
      split_ifs <;> omega
  refine ⟨hL, ?_⟩
  have e := hTh h le_rfl
  rw [← hc.spanT, closedHeight_span hT, hc.spanT,
    show h + L = span J by omega, closedHeight_span hJ, if_pos (by omega)] at e
  omega

/-- **`ph:active-dichotomy`, `L ≤ s`.**  On a positive type-(a) finer `J = μ.E` with contacts `s`,
`t`, a block cut `h_J(L - 1) = 1` with `1 ≤ L ≤ v` has `L ≤ s`: the source height on `[s, v)` is at
least two. -/
theorem terminal_L_le {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hca : μ.case = .a) {s t : ℤ}
    (hph : μ.IsPhases s t) {L : ℕ} (hL1 : 1 ≤ L) (hLv : L ≤ μ.width)
    (hH : closedHeight μ.E (L - 1) = 1) : L ≤ s.toNat := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hNJ : span μ.E = μ.period.toNat + μ.width := span_E_nat hl
  have hvr := hw.v_lt
  by_contra hlt
  have hm := hw.mpos (L - 1) (by omega)
  rw [if_pos (by omega), ← closedHeight_eq_heightWord (by omega), hH] at hm
  omega

/-! ### `P`-pairs -/

/-- **The child of `P_a` on a profile.** -/
theorem coface_P_child_of {D : Diagram} {n : ℕ} (P : Profile n)
    (hsp : (span D : ℤ) = P.xi 0) (hcard : D.card = P.cells.card)
    (hXD : ∀ x : ℕ, x ≤ span D → closedX D x = if ∃ i, P.xi i = (x : ℤ) then 1 else 0)
    (hYD : ∀ x : ℕ, x ≤ span D → closedY D x = if ∃ j, P.zeta j = (x : ℤ) then 1 else 0)
    {a : ℤ} (ha0 : 0 < a) (hne : ∀ i, P.xi i ≠ a) (haN : a < P.xi 0) :
    ∃ (S A : Diagram) (e : ℕ), IsConnectedSkew S ∧ a ≤ (span S : ℤ) ∧ span S < span D ∧
      (∀ x ≤ span S, closedX S x = closedX D x + if (x : ℤ) = a then 1 else 0) ∧
      (∀ x ≤ span S, closedY S x = closedY D x) ∧
      S.card < D.card ∧ IsSkew A ∧ (∀ C ∈ edgeComponents A, span C < span S) ∧
      cofaceP P a = (-1) ^ e * algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur A) := by
  classical
  obtain ⟨c, t, m, S, hn, hct, htn, hcut, hcolc, hrowt, hS, hhead1, hhead2, hSx, hSz, hScard,
    hspan, hskew, hP⟩ := coface_P_lists P a ha0 hne haN
  have hspS := Profile.span_cells S
  set H := S.xi 0 with hHdef
  have haH : a ≤ H := by
    obtain ⟨i, hi⟩ := (hSx a).mpr (Or.inl rfl)
    rw [← hi]; exact xi_le_head S i
  -- every row of index below `c` lies above `H`, and every row of index at least `c` at most `H`
  have hrowlow : ∀ i : Fin n, i.val < c → H < properRows P i := by
    intro i hi
    by_cases hct' : c < t
    · have hcn : c < n := by omega
      rw [hhead1 hct' hcn]
      exact (properRows_strictAnti P) (Fin.lt_def.mpr hi)
    · have : t = c := by omega
      rw [hhead2 this]
      exact (hrowt i).mp (by omega)
  have hcollow : ∀ j : Fin n, j.val < c → H < properCols P j := by
    intro j hj
    by_cases hct' : c < t
    · have hcn : c < n := by omega
      rw [hhead1 hct' hcn]
      exact hcut ⟨c, hcn⟩ j hj le_rfl
    · have : t = c := by omega
      rw [hhead2 this]
      exact hcolc j hj
  have hHN : H < P.xi 0 := by
    by_cases hct' : c < t
    · have hcn : c < n := by omega
      rw [hhead1 hct' hcn]
      exact P.xi_strictAnti (Fin.succ_pos (⟨c, hcn⟩ : Fin n))
    · rw [hhead2 (by omega)]; exact haN
  refine ⟨S.cells, lowerCells P c, _, hS, by omega, by omega, fun x hx => ?_, fun x hx => ?_,
    by rw [hcard]; exact hScard, hskew, hspan, hP⟩
  · rw [closedX_cells S (by omega), hXD x (by omega)]
    simp only [hSx]
    by_cases hxa : (x : ℤ) = a
    · have hnot : ¬ ∃ i, P.xi i = (x : ℤ) := fun ⟨i, hi⟩ => hne i (hi.trans hxa)
      rw [if_pos (Or.inl hxa), if_neg hnot, if_pos hxa]; ring
    · rw [if_neg hxa, add_zero]
      have e : ((x : ℤ) = a ∨ ∃ i : Fin n, c ≤ i.val ∧ properRows P i = x) ↔
          ∃ i, P.xi i = (x : ℤ) := by
        constructor
        · rintro (h | ⟨i, -, hi⟩)
          · exact absurd h hxa
          · exact ⟨i.succ, hi⟩
        · rintro ⟨i, hi⟩
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · omega
          · refine Or.inr ⟨i', ?_, hi⟩
            by_contra hlt
            push Not at hlt
            have := hrowlow i' hlt
            change H < P.xi i'.succ at this
            omega
      simp only [e]
  · rw [closedY_cells S (by omega), hYD x (by omega)]
    simp only [hSz]
    have e : ((x : ℤ) = 0 ∨ ∃ j : Fin n, c ≤ j.val ∧ properCols P j = x) ↔
        ∃ j, P.zeta j = (x : ℤ) := by
      constructor
      · rintro (h0 | ⟨j, -, hj⟩)
        · exact ⟨Fin.last n, by rw [P.zeta_last, h0]⟩
        · exact ⟨j.castSucc, hj⟩
      · rintro ⟨j, hj⟩
        by_cases hjl : j = Fin.last n
        · subst hjl; rw [P.zeta_last] at hj; exact Or.inl hj.symm
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
        refine Or.inr ⟨j', ?_, hj⟩
        by_contra hlt
        push Not at hlt
        have := hcollow j' hlt
        change H < P.zeta j'.castSucc at this
        omega
    simp only [e]

/-- **The child of `P_a`** of a connected diagram. -/
theorem coface_P_child {D : Diagram} (hD : IsConnectedSkew D) {a : ℤ} (ha0 : 0 < a)
    (hne : ∀ i, (cellProfile D).2.xi i ≠ a) (haN : a < (cellProfile D).2.xi 0) :
    ∃ (S A : Diagram) (e : ℕ), IsConnectedSkew S ∧ a ≤ (span S : ℤ) ∧ span S < span D ∧
      (∀ x ≤ span S, closedX S x = closedX D x + if (x : ℤ) = a then 1 else 0) ∧
      (∀ x ≤ span S, closedY S x = closedY D x) ∧
      S.card < D.card ∧ IsSkew A ∧ (∀ C ∈ edgeComponents A, span C < span S) ∧
      cofaceP (cellProfile D).2 a = (-1) ^ e * algebraMap Lambda (FractionRing Lambda)
        (cellSchur S) / algebraMap Lambda (FractionRing Lambda) (cellSchur A) := by
  classical
  obtain ⟨u, hu⟩ := hD.exists_translate_cells
  refine coface_P_child_of (cellProfile D).2 (span_eq_xi_zero hD) ?_ (fun x hx => ?_)
    (fun x hx => ?_) ha0 hne haN
  · conv_lhs => rw [hu]
    exact Finset.card_image_of_injective _ (add_left_injective u)
  · rw [closedX_of_betaX hD hx]; simp [betaX]
  · rw [closedY_of_betaY hD hx]; simp [betaY]

/-- **`ph:transpose`, a terminal `P`-pair.**  If `P*_{a'} = c P_a` for the cofaces of a connected
`J` and of `J* = rot J` at available rows `a` of `J` and `a'` of `J*`, the antitransposes of the
child of `P_a` and of the rotated child of `P*_{a'}` are the cut children `ge:eq:signed-cuts` of
`J† = AT(J)` at a common head `h`, with `L = N - h`, the deleted column `a` and the deleted row
`ℓ = N - a'`, of equal functions and strictly smaller areas. -/
theorem terminal_P_children {J : Diagram} (hJ : IsConnectedSkew J) {a a' : ℤ} (ha0 : 0 < a)
    (hne : ∀ i, (cellProfile J).2.xi i ≠ a) (haN : a < (cellProfile J).2.xi 0) (ha0' : 0 < a')
    (hne' : ∀ i, (cellProfile (SkewGluing.rotate J)).2.xi i ≠ a')
    (haN' : a' < (cellProfile (SkewGluing.rotate J)).2.xi 0) {c : ℚ}
    (heq : cofaceP (cellProfile (SkewGluing.rotate J)).2 a' =
      (c : FractionRing Lambda) * cofaceP (cellProfile J).2 a) :
    ∃ (h : ℕ) (S T : Diagram),
      SignedCuts (antitranspose J) h (span J - h) a.toNat (span J - a'.toNat) S T ∧
      cellSchur S = cellSchur T ∧ S.card < J.card ∧ T.card < J.card ∧
      a ≤ h ∧ a' ≤ h ∧ h < span J := by
  have hR := isConnectedSkew_rotate hJ
  obtain ⟨S, A, e, hS, haS, hSN, hSX, hSY, hScard, hA, hAsp, hP⟩ := coface_P_child hJ ha0 hne haN
  obtain ⟨S', A', e', hS', haS', hSN', hSX', hSY', hScard', hA', hAsp', hP'⟩ :=
    coface_P_child hR ha0' hne' haN'
  rw [hP, hP'] at heq
  obtain ⟨hst, -, -⟩ := child_equality_signed hS' hS hA' hA hAsp' hAsp e' e heq
  have hspan : span S' = span S := span_eq_of_cellSchur_eq hS' hS hst
  rw [span_rotate] at hSN'
  set h := span S with hhdef
  set N := span J with hNdef
  have hpos : 0 < span S' := by have := span_pos hS'; omega
  have hNpos : 0 < N := by omega
  have hRS' := isConnectedSkew_rotate hS'
  refine ⟨h, antitranspose S, antitranspose (SkewGluing.rotate S'),
    ⟨isConnectedSkew_antitranspose hS, isConnectedSkew_antitranspose hRS',
      by rw [span_antitranspose]; omega,
      span_antitranspose, by rw [span_antitranspose, span_rotate, hspan],
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    by rw [cellSchur_antitranspose, cellSchur_antitranspose, cellSchur_rotate, hst],
    by rw [card_antitranspose]; exact hScard,
    by rw [card_antitranspose, Chart.card_rotate]; rw [Chart.card_rotate] at hScard'; exact hScard',
    haS, by rw [← hspan]; exact haS', hSN⟩
  · rw [closedX_antitranspose hS hx, closedX_antitranspose hJ (by omega), hSY x hx]
  · rw [closedY_antitranspose hS hx, closedY_antitranspose hJ (by omega), hSX x hx]
    have e : ((x : ℤ) = a) ↔ x = a.toNat := ⟨fun h1 => by omega, fun h1 => by omega⟩
    simp only [e]; ring
  · rw [closedX_antitranspose hRS' (by rw [span_rotate, hspan]; exact hx),
      closedX_antitranspose hJ (by omega), closedY_rotate hS' hpos (by rw [hspan]; exact hx),
      hspan, hSX' (h - x) (by omega), closedX_rotate hJ hNpos (by omega)]
    rw [show N - (h - x) = x + (N - h) by omega]
    have e : (((h - x : ℕ) : ℤ) = a') ↔ x + (N - h) = N - a'.toNat :=
      ⟨fun h1 => by omega, fun h1 => by omega⟩
    simp only [e]; ring
  · rw [closedY_antitranspose hRS' (by rw [span_rotate, hspan]; exact hx),
      closedY_antitranspose hJ (by omega), closedX_rotate hS' hpos (by rw [hspan]; exact hx),
      hspan, hSY' (h - x) (by omega), closedY_rotate hJ hNpos (by omega)]
    rw [show N - (h - x) = x + (N - h) by omega]

end SkewRibbonRecognition
