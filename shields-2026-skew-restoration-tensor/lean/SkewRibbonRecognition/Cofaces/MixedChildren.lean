-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedChildren.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedChildren.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedChildren.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedNormalizationActual
import SkewRibbonRecognition.Cofaces.MixedClearing
import SkewRibbonRecognition.Boundary.Defs
import SkewRibbonRecognition.Cofaces.CofacePlacement

/-!
# The mixed coface children

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, the mixed normalization and the mixed actual
children; `ph:CF0`), the cofaces side of the mixed active exit.

On the actual inner `J = μ.E` of a legal case-(d) mark, with `P` its profile, the active equation
`η Q_a = c G_k / g_t` of `ph:CF0` (`G_k = mixedG J k`, the coface of `P` at a column `k > v`;
`Q_a = mixedQ J a`, the numerator coface of the rotated profile at `v < a < N` with `b = N - a`
not a column; `η`, `g_t` the actual normalizers `mixedEta`, `mixedGt`) gives two actual connected
children `S`, `T` of `J` of a common head `H`, `L = N - H`, with the closed-word cuts

`X_S = X_J ∩ (0, H]`, `Y_S = (Y_J ∩ [0, H]) \ {k}`, `X_T = (X_J ∩ [L, N]) - L`,
`Y_T = ((Y_J ∩ [L, N)) ∪ {b}) - L`,

`s_S = s_T`, `|S|, |T| < |J|`, the complete component-product equality `N_W Π_G(k) = D_W Π_Q(a)`,
and the sign `c (-1)^{|Y_J ∩ (0, k]|} (-1)^{|Y_J ∩ (b, N)|} = ξ = ±1` (`mixed_children`).  The cuts
are stated exactly as the binders of `high_head`, together with `L + H = N`, `v < H < N`, `L ≤ b`,
`k ≤ H` and `b < r`; the remaining head hypotheses of `ge:high-head` (`b < H`, `L < k`, `b ≠ k`) are
not consequences of the coface data and come from the active weight.

* `closedX_of_betaX`, `closedY_of_betaY`, `closedX_cells`, `closedY_cells`: the closed words of a
  connected diagram, and of the cells of a profile, are the indicators of their beta values.
* `coface_G_lists`, `coface_P_lists`: the children of `ph:coface-data` with their beta values: the
  `G`-child has the proper rows of index at least the block start and the proper columns there
  without `k`, plus `0`; the `P`-child has those rows plus `a`, and those columns plus `0`.
* `cleared_children`: the clearing of `ph:CF0` through the mark factors on a profile, with both
  children's beta values read against the profile.

`T` is the rotation of the numerator child of the rotated profile, so `s_T` is unchanged.  The cut
row `X_J(L) = 0` and the inserted column `b ∉ Y_J ∩ [L, N)` are part of the cut identities; the first
comes out of the profile inequalities of the children rather than being assumed.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-! ### Closed words as beta indicators -/

theorem closedX_eq_Xw (P : Diagram) (k : ℕ) : closedX P k = Xw P k := by
  unfold closedX Xw
  simp only [Nat.cast_eq_zero, Nat.cast_inj]

theorem closedY_eq_Yw (P : Diagram) (k : ℕ) : closedY P k = Yw P k := by
  unfold closedY Yw
  simp only [Nat.cast_eq_zero, Nat.cast_inj]

theorem closedX_of_betaX {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ} (hk : k ≤ span D) :
    closedX D k = if (k : ℤ) ∈ betaX D then 1 else 0 := by
  classical
  rw [closedX_eq_Xw]
  have hm := mem_betaX_iff_Xw hD (k : ℤ)
  split_ifs with h
  · exact (hm.mp h).2.2
  · rw [hm] at h
    rcases Xw_bit hD (k := k) (by positivity) (by exact_mod_cast hk) with h' | h'
    · exact h'
    · rcases Nat.eq_zero_or_pos k with rfl | h0
      · simp [Xw_zero] at h'
      · exact absurd ⟨by exact_mod_cast h0, by exact_mod_cast hk, h'⟩ h

theorem closedY_of_betaY {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ} (hk : k ≤ span D) :
    closedY D k = if (k : ℤ) ∈ betaY D then 1 else 0 := by
  classical
  rw [closedY_eq_Yw]
  have hm := mem_betaY_iff_Yw hD (k : ℤ)
  split_ifs with h
  · exact (hm.mp h).2.2
  · rw [hm] at h
    rcases hk.lt_or_eq with hk | rfl
    · rcases Yw_bit hD (k := k) (by positivity) (by exact_mod_cast hk.le) with h' | h'
      · exact h'
      · exact absurd ⟨by positivity, by exact_mod_cast hk, h'⟩ h
    · exact Yw_span (by have := span_pos hD; omega)

theorem mem_betaX_cells {m : ℕ} (Q : Profile m) (x : ℤ) :
    x ∈ betaX Q.cells ↔ ∃ i, Q.xi i = x := by
  simp only [betaX, Finset.mem_image, Finset.mem_univ, true_and]
  rw [cellProfile_cells]

theorem mem_betaY_cells {m : ℕ} (Q : Profile m) (y : ℤ) :
    y ∈ betaY Q.cells ↔ ∃ j, Q.zeta j = y := by
  simp only [betaY, Finset.mem_image, Finset.mem_univ, true_and]
  rw [cellProfile_cells]

theorem span_cells_nat {m : ℕ} (Q : Profile m) : ((span Q.cells : ℕ) : ℤ) = Q.xi 0 :=
  Profile.span_cells Q

/-- Every value of a profile's row list is at most its head. -/
theorem xi_le_head {m : ℕ} (Q : Profile m) (i : Fin (m + 1)) : Q.xi i ≤ Q.xi 0 :=
  Q.xi_strictAnti.antitone (Fin.zero_le i)

/-- Every value of a profile's column list is below its head. -/
theorem zeta_lt_head {m : ℕ} (Q : Profile m) (j : Fin (m + 1)) : Q.zeta j < Q.xi 0 := by
  have h1 := Q.xi_sub_zeta j
  have h2 := Q.r_pos j
  have h3 := xi_le_head Q j
  omega

/-! ### The children with their beta values -/

variable {n : ℕ}

theorem natAdd_lt_natAdd {c m : ℕ} {i j : Fin m} (h : i < j) :
    (Fin.natAdd c i : Fin (c + m)) < Fin.natAdd c j :=
  Fin.lt_def.mpr (by have := Fin.lt_def.mp h; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)

theorem exists_natAdd {c m : ℕ} (i : Fin (c + m)) (hi : c ≤ i.val) :
    ∃ j : Fin m, Fin.natAdd c j = i :=
  ⟨⟨i.val - c, by omega⟩, Fin.ext (by simp; omega)⟩

private theorem translate_ssubset_of_card_lt {D E : Diagram} {u : ℤ × ℤ}
    (h : translate u D ⊆ E) (hcard : D.card < E.card) : translate u D ⊂ E := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨h, fun he => ?_⟩
  have heq := congrArg Finset.card he
  change (D.image (· + u)).card = E.card at heq
  rw [Finset.card_image_of_injective _ (add_left_injective u)] at heq
  omega

/-- The denominator coface child, its exact beta values, and its placement in the parent. -/
theorem coface_G_lists_placed (P : Profile n) (jk : Fin n) :
    ∃ (c m : ℕ) (S : Profile m), n = c + (m + 1) ∧ c ≤ jk.val ∧
      IsCut (properRows P) (properCols P) c ∧ IsConnectedSkew S.cells ∧
      (∀ x, (∃ i, S.xi i = x) ↔ ∃ i : Fin n, c ≤ i.val ∧ properRows P i = x) ∧
      (∀ y, (∃ j, S.zeta j = y) ↔ y = 0 ∨ ∃ j : Fin n, c ≤ j.val ∧ j ≠ jk ∧ properCols P j = y) ∧
      S.cells.card < P.cells.card ∧
      translate ((c : ℤ) + 1, (c : ℤ) + 1) S.cells ⊂ P.cells ∧
      (∀ C ∈ edgeComponents (lowerCells P c), span C < span S.cells) ∧
      IsSkew (lowerCells P c) ∧
      cofaceG P jk = (-1) ^ (n - jk.val) * algebraMap Lambda (FractionRing Lambda)
        (cellSchur S.cells) / algebraMap Lambda (FractionRing Lambda)
          (cellSchur (lowerCells P c)) := by
  obtain ⟨c, hcjk, hcut, hin⟩ := exists_block_start (properRows_strictAnti P)
    (properCols_strictAnti P) jk
  have hjk := jk.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = c + (m + 1) := ⟨n - c - 1, by omega⟩
  set k : Fin (m + 1) := ⟨jk.val - c, by omega⟩ with hk
  have hjkk : Fin.natAdd c k = jk := Fin.ext (by simp [hk]; omega)
  obtain ⟨S, hS, hSx, hSz, hG⟩ := coface_G (ξ := properRows P) (ζ := properCols P)
    (properRows_strictAnti P) (properCols_strictAnti P) (properCols_le_rows P)
    (properCols_pos P) (P.xi_pos _)
    (fun i j => hcut _ _ (by simp) (by simp)) k (fun j hj => by
      have hj' := Fin.lt_def.mp hj
      simp only [hk, Fin.val_castSucc] at hj'
      have := hin (Fin.natAdd c j.castSucc) (by simp) (by simp; omega) (by simp; omega)
      have e : (⟨(Fin.natAdd c j.castSucc).val + 1, by simp; omega⟩ : Fin (c + (m + 1))) =
          Fin.natAdd c j.succ := Fin.ext (by simp; omega)
      simpa only [e] using this)
  have hcard := card_numerator_lt P S k hSx hSz
  refine ⟨c, m, S, rfl, hcjk, hcut, hS, fun x => ?_, fun y => ?_, hcard,
    translate_ssubset_of_card_lt (cofaceG_placed P S k hSx hSz) hcard, ?_, ?_, ?_⟩
  · rw [hSx]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, by simp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, rfl⟩ := exists_natAdd i hi
      exact ⟨j, rfl⟩
  · rw [hSz, dropAppendZero_range]
    constructor
    · rintro (h | ⟨x, hx, rfl⟩)
      · exact Or.inl h
      · refine Or.inr ⟨_, by simp, fun h => hx ?_, rfl⟩
        rw [← hjkk] at h
        exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    · rintro (h | ⟨j, hj, hjne, rfl⟩)
      · exact Or.inl h
      · obtain ⟨x, rfl⟩ := exists_natAdd j hj
        exact Or.inr ⟨x, fun h => hjne (by rw [h, hjkk]), rfl⟩
  · rw [lowerCells_eq, betaCellsG_eq_betaCells]
    intro C hC
    have h1 := span_component_betaCells_lt (ξ := fun i => properRows P (Fin.natAdd c i))
      (ζ := fun j => properCols P (Fin.natAdd c j))
      (fun i j hij => properRows_strictAnti P (natAdd_lt_natAdd hij))
      (fun j => properCols_pos P _) (fun j => properCols_le_rows P _) hC
    have h2 := Profile.span_cells S
    rw [hSx] at h2
    have : (span C : ℤ) < span S.cells := by rw [h2]; exact h1
    exact_mod_cast this
  · rw [lowerCells_eq, betaCellsG_eq_betaCells]
    exact isSkew_betaCells (fun i j hij => properRows_strictAnti P (natAdd_lt_natAdd hij))
      (fun i j hij => properCols_strictAnti P (natAdd_lt_natAdd hij))
      fun j => (properCols_pos P _).le
  · have he : c + (m + 1) - jk.val = m + 1 - k.val := by simp [hk]; omega
    rw [lowerCells_eq, betaCellsG_eq_betaCells, cofaceG, he]
    rw [hjkk] at hG
    exact hG

/-- The beta values and factorization of the denominator coface. -/
theorem coface_G_lists (P : Profile n) (jk : Fin n) :
    ∃ (c m : ℕ) (S : Profile m), n = c + (m + 1) ∧ c ≤ jk.val ∧
      IsCut (properRows P) (properCols P) c ∧ IsConnectedSkew S.cells ∧
      (∀ x, (∃ i, S.xi i = x) ↔ ∃ i : Fin n, c ≤ i.val ∧ properRows P i = x) ∧
      (∀ y, (∃ j, S.zeta j = y) ↔ y = 0 ∨ ∃ j : Fin n, c ≤ j.val ∧ j ≠ jk ∧ properCols P j = y) ∧
      S.cells.card < P.cells.card ∧
      (∀ C ∈ edgeComponents (lowerCells P c), span C < span S.cells) ∧
      IsSkew (lowerCells P c) ∧
      cofaceG P jk = (-1) ^ (n - jk.val) * algebraMap Lambda (FractionRing Lambda)
        (cellSchur S.cells) / algebraMap Lambda (FractionRing Lambda)
          (cellSchur (lowerCells P c)) := by
  obtain ⟨c, m, S, hn, hjk, hcut, hS, hx, hy, hcard, _, hspan, hsk, hG⟩ := coface_G_lists_placed P jk
  exact ⟨c, m, S, hn, hjk, hcut, hS, hx, hy, hcard, hspan, hsk, hG⟩

/-- The values of the sorted bordered rows: the rows and `a`. -/
theorem sortedRows_range {m : ℕ} (ξ : Fin m → ℤ) (a : ℤ) (p : Fin (m + 1)) (x : ℤ) :
    (∃ i, sortedRows ξ a p i = x) ↔ x = a ∨ ∃ i, ξ i = x := by
  unfold sortedRows
  constructor
  · rintro ⟨i, rfl⟩
    simp only [Function.comp_apply, borderedRows_apply]
    split_ifs with h
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨i, rfl⟩)
    · obtain ⟨i, hi⟩ := (moveLast p).surjective (Fin.last m)
      exact ⟨i, by simp [Function.comp_apply, hi, borderedRows_apply]⟩
    · obtain ⟨j, hj⟩ := (moveLast p).surjective i.castSucc
      exact ⟨j, by simp [Function.comp_apply, hj, borderedRows_apply]⟩

theorem borderedCols_range {m : ℕ} (ζ : Fin m → ℤ) (y : ℤ) :
    (∃ j, borderedCols ζ j = y) ↔ y = 0 ∨ ∃ j, ζ j = y := by
  unfold borderedCols
  constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.lastCases with
    | last => exact Or.inl (by simp)
    | cast j => exact Or.inr ⟨j, by simp⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last m, by simp⟩
    · exact ⟨j.castSucc, by simp⟩

/-- The numerator coface child, its exact beta values, and its placement in the parent. -/
theorem coface_P_lists_placed (P : Profile n) (a : ℤ) (ha0 : 0 < a) (hne : ∀ i, P.xi i ≠ a)
    (haN : a < P.xi 0) :
    ∃ (c t m : ℕ) (S : Profile m), n = c + m ∧ c ≤ t ∧ t ≤ n ∧
      IsCut (properRows P) (properCols P) c ∧
      (∀ j : Fin n, j.val < c → a < properCols P j) ∧
      (∀ i : Fin n, i.val < t ↔ a < properRows P i) ∧ IsConnectedSkew S.cells ∧
      (∀ (_ : c < t) (hcn : c < n), S.xi 0 = properRows P ⟨c, hcn⟩) ∧ (t = c → S.xi 0 = a) ∧
      (∀ x, (∃ i, S.xi i = x) ↔ x = a ∨ ∃ i : Fin n, c ≤ i.val ∧ properRows P i = x) ∧
      (∀ y, (∃ j, S.zeta j = y) ↔ y = 0 ∨ ∃ j : Fin n, c ≤ j.val ∧ properCols P j = y) ∧
      S.cells.card < P.cells.card ∧
      translate ((c : ℤ), (c : ℤ)) S.cells ⊂ P.cells ∧
      (∀ C ∈ edgeComponents (lowerCells P c), span C < span S.cells) ∧
      IsSkew (lowerCells P c) ∧
      cofaceP P a = (-1) ^ (Finset.univ.filter fun i : Fin n => properRows P i < a).card *
        algebraMap Lambda (FractionRing Lambda) (cellSchur S.cells) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur (lowerCells P c)) := by
  obtain ⟨c, t, hct, htn, hcut, hr, hrow, E1, E2⟩ := exists_insertion_block
    (properRows_strictAnti P) (properCols_strictAnti P) (properCols_le_rows P) a
    (fun i => hne i.succ)
  refine ⟨c, t, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = c + m := ⟨n - c, by omega⟩
  have hpm : t - c ≤ m := by omega
  set p : Fin (m + 1) := ⟨t - c, by omega⟩ with hpdef
  have hv : ∀ i : Fin m, (Fin.natAdd c i).val = c + i.val := fun i => by simp
  obtain ⟨S, hS, hSx, hSz, hEq⟩ := coface_P (ξ := properRows P) (ζ := properCols P)
    (properRows_strictAnti P) (properCols_strictAnti P) (properCols_le_rows P)
    (properCols_pos P) (fun i => P.xi_pos _)
    (fun i j => hcut _ _ (by simp) (by simp)) a ha0
    (fun j => hr _ (by simp)) p
    (fun i => by rw [← hrow]; simp only [hpdef, hv]; omega)
    (fun i => hne _)
    (fun j hj => E1 _ (by simp) (by simp only [hpdef] at hj; simp; omega))
    (fun j hj hjp => by
      have := E2 (Fin.natAdd c j) (by simp; omega) (by simp)
        (by simp only [hpdef] at hjp; simp; omega)
      have e : (⟨(Fin.natAdd c j).val + 1, by simp; omega⟩ : Fin (c + m)) =
          Fin.natAdd c ⟨j.val + 1, hj⟩ := Fin.ext (by simp; omega)
      simpa only [e] using this)
  rw [lowerCells_eq]
  have hcard := card_numeratorA_lt P S a p haN hSx hSz
  have hplace := cofaceP_placed P S a p hSx hSz haN hr
    (fun i => by rw [← hrow]; simp only [hpdef, hv]; omega)
  refine ⟨m, S, rfl, hct, htn, hcut, hr, hrow, hS, fun hct hcn => ?_, fun htc => ?_, fun x => ?_,
    fun y => ?_, hcard, translate_ssubset_of_card_lt hplace hcard, ?_, ?_, ?_⟩
  · have h0p : (0 : Fin (m + 1)).val < p.val := by rw [hpdef]; simp; omega
    rw [hSx, sortedRows_of_lt _ a p 0 h0p (by omega)]
    congr 1
  · have hp0 : (0 : Fin (m + 1)) = p := Fin.ext (by simp only [hpdef]; simp; omega)
    rw [hSx, hp0, sortedRows_self]
  · rw [hSx, sortedRows_range]
    constructor
    · rintro (h | ⟨i, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, by simp, rfl⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inl h
      · obtain ⟨j, rfl⟩ := exists_natAdd i hi
        exact Or.inr ⟨j, rfl⟩
  · rw [hSz, borderedCols_range]
    constructor
    · rintro (h | ⟨j, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, by simp, rfl⟩
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact Or.inl h
      · obtain ⟨x, rfl⟩ := exists_natAdd j hj
        exact Or.inr ⟨x, rfl⟩
  · intro C hC
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · subst hm0
      have : betaCellsG (fun i : Fin 0 => properRows P (Fin.natAdd c i))
          (fun j : Fin 0 => properCols P (Fin.natAdd c j)) = ∅ := by simp [betaCellsG]
      rw [this] at hC
      simp [edgeComponents_empty] at hC
    · have hlt : ∀ (i j : Fin m), i < j → Fin.natAdd c i < Fin.natAdd c j := fun i j hij =>
        Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
      have h1 := span_component_betaCellsG_lt
        (ξ := fun i => properRows P (Fin.natAdd c i)) (ζ := fun j => properCols P (Fin.natAdd c j))
        (fun i j hij => properRows_strictAnti P (hlt i j hij)) (fun j => properCols_pos P _)
        (fun j => properCols_le_rows P _) hC hm
      have h2 := Profile.span_cells S
      have h3 : (properRows P (Fin.natAdd c ⟨0, hm⟩) : ℤ) ≤ S.xi 0 := by
        rw [hSx]
        by_cases hp0 : 0 < p.val
        · rw [sortedRows_of_lt _ a p 0 (by simpa using hp0) hm]; exact le_rfl
        · have hp0' : (0 : Fin (m + 1)) = p := Fin.ext (by simp only [hpdef] at hp0 ⊢; simp; omega)
          rw [hp0', sortedRows_self]
          have hnot : ¬ a < properRows P (Fin.natAdd c ⟨0, hm⟩) := by
            rw [← hrow]; simp only [hpdef] at hp0; simp; omega
          omega
      have : (span C : ℤ) < span S.cells := by rw [h2]; omega
      exact_mod_cast this
  · rcases Nat.eq_zero_or_pos m with hm0 | hm
    · subst hm0
      have : betaCellsG (fun i : Fin 0 => properRows P (Fin.natAdd c i))
          (fun j : Fin 0 => properCols P (Fin.natAdd c j)) = ∅ := by simp [betaCellsG]
      rw [this]
      intro x hx; simp at hx
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hlt : ∀ (i j : Fin (m' + 1)), i < j → Fin.natAdd c i < Fin.natAdd c j := fun i j hij =>
        Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
      exact isSkew_betaCells (fun i j hij => properRows_strictAnti P (hlt i j hij))
        (fun i j hij => properCols_strictAnti P (hlt i j hij)) fun j => (properCols_pos P _).le
  · have hcard : (Finset.univ.filter fun i : Fin (c + m) => properRows P i < a).card =
        m - p.val := by
      have h1 : (Finset.univ.filter fun i : Fin (c + m) => properRows P i < a) =
          Finset.univ.filter fun i : Fin (c + m) => ¬ (i.val < t) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hrow i]
        have h2 : properRows P i ≠ a := hne i.succ
        constructor
        · intro h; omega
        · intro h; exact lt_of_le_of_ne (not_lt.mp h) h2
      have h3 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (c + m)))) (fun i : Fin (c + m) => i.val < t)
      have h4 : (Finset.univ.filter fun i : Fin (c + m) => i.val < t).card = t := by
        have := Fin.card_filter_val_lt (n := c + m) (m := t)
        rw [this]; omega
      rw [h1]
      simp only [Finset.card_univ, Fintype.card_fin] at h3
      simp only [hpdef]
      omega
    rw [hcard]
    exact hEq

/-- The beta values and factorization of the numerator coface. -/
theorem coface_P_lists (P : Profile n) (a : ℤ) (ha0 : 0 < a) (hne : ∀ i, P.xi i ≠ a)
    (haN : a < P.xi 0) :
    ∃ (c t m : ℕ) (S : Profile m), n = c + m ∧ c ≤ t ∧ t ≤ n ∧
      IsCut (properRows P) (properCols P) c ∧
      (∀ j : Fin n, j.val < c → a < properCols P j) ∧
      (∀ i : Fin n, i.val < t ↔ a < properRows P i) ∧ IsConnectedSkew S.cells ∧
      (∀ (_ : c < t) (hcn : c < n), S.xi 0 = properRows P ⟨c, hcn⟩) ∧ (t = c → S.xi 0 = a) ∧
      (∀ x, (∃ i, S.xi i = x) ↔ x = a ∨ ∃ i : Fin n, c ≤ i.val ∧ properRows P i = x) ∧
      (∀ y, (∃ j, S.zeta j = y) ↔ y = 0 ∨ ∃ j : Fin n, c ≤ j.val ∧ properCols P j = y) ∧
      S.cells.card < P.cells.card ∧
      (∀ C ∈ edgeComponents (lowerCells P c), span C < span S.cells) ∧
      IsSkew (lowerCells P c) ∧
      cofaceP P a = (-1) ^ (Finset.univ.filter fun i : Fin n => properRows P i < a).card *
        algebraMap Lambda (FractionRing Lambda) (cellSchur S.cells) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur (lowerCells P c)) := by
  obtain ⟨c, t, m, S, hn, hct, htn, hcut, hcols, hrows, hS, hhead, hin, hx, hy, hcard, _,
    hspan, hsk, hP⟩ := coface_P_lists_placed P a ha0 hne haN
  exact ⟨c, t, m, S, hn, hct, htn, hcut, hcols, hrows, hS, hhead, hin, hx, hy, hcard, hspan, hsk, hP⟩

/-! ### Rotation of a profile -/

theorem cellSchur_rotate_cells {m : ℕ} (Q : Profile m) :
    cellSchur Q.rotate.cells = cellSchur Q.cells := by
  rw [Profile.cells_rotate, cellSchur_translate, cellSchur_rotate]

theorem card_rotate_cells {m : ℕ} (Q : Profile m) : Q.rotate.cells.card = Q.cells.card := by
  rw [Profile.cells_rotate, SkewGluing.translate,
    Finset.card_image_of_injective _ (add_left_injective _), Chart.card_rotate]

theorem rotate_xi_zero {m : ℕ} (Q : Profile m) : Q.rotate.xi 0 = Q.xi 0 := by
  rw [Profile.xi_rotate, Fin.rev_zero, Q.zeta_last, sub_zero]

/-- The proper columns of the rotation are the head minus the proper rows, reversed. -/
theorem properCols_rotate_mc {m : ℕ} (Q : Profile m) (j : Fin m) :
    properCols Q.rotate j = Q.xi 0 - properRows Q j.rev := by
  simp only [properCols, properRows, Profile.zeta_rotate, Fin.rev_castSucc]

/-- The proper rows of the rotation are the head minus the proper columns, reversed. -/
theorem properRows_rotate_mc {m : ℕ} (Q : Profile m) (i : Fin m) :
    properRows Q.rotate i = Q.xi 0 - properCols Q i.rev := by
  simp only [properCols, properRows, Profile.xi_rotate, Fin.rev_succ]

/-! ### The cleared children at the profile level -/

/-- **`ph:CF0` on a profile, with the childrens beta values.**  Let `P` be a profile of head `N`,
`k` the proper column `jk`, `a` an available numerator (`0 < a < N` with `N - a` not a column),
and `N_W`, `D_W` skew with every component of span below `v < k, a`.  If
`Q_a · ξ s_{N_W} / s_{D_W} = c G_k`, with `Q_a` the numerator coface of the rotation, there are
connected `S` (head `H`) and `T` (head `H`), `L = N - H`, `b = N - a`, with
`X_S = X_P ∩ (0, H]`, `Y_S = (Y_P ∩ [0, H]) \ {k}`, `X_T = (X_P ∩ [L, N]) - L`,
`Y_T = ((Y_P ∩ [L, N)) ∪ {b}) - L`, `s_S = s_T`, smaller areas, the component-product equality
and the sign. -/
theorem cleared_children (P : Profile n) (jk : Fin n) (a : ℤ) (ha0 : 0 < a) (haN : a < P.xi 0)
    (hb : ∀ j, P.zeta j ≠ P.xi 0 - a) {NW DW : Diagram} (hNW : IsSkew NW) (hDW : IsSkew DW)
    {v : ℤ} (hNWs : ∀ C ∈ edgeComponents NW, (span C : ℤ) < v)
    (hDWs : ∀ C ∈ edgeComponents DW, (span C : ℤ) < v) (hk : v < properCols P jk) (ha : v < a)
    {ξ c : ℚ} (hξ : ξ ≠ 0)
    (h : cofaceP P.rotate a * ((ξ : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda) (cellSchur NW) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur DW)) =
      (c : FractionRing Lambda) * cofaceG P jk) :
    ∃ (mS mT cG cQ : ℕ) (S : Profile mS) (T : Profile mT),
      S.xi 0 = T.xi 0 ∧ S.xi 0 < P.xi 0 ∧ properCols P jk ≤ S.xi 0 ∧ a ≤ T.xi 0 ∧
      (∀ x, (∃ i, S.xi i = x) ↔ 0 < x ∧ x ≤ S.xi 0 ∧ ∃ i, P.xi i = x) ∧
      (∀ y, (∃ j, S.zeta j = y) ↔
        0 ≤ y ∧ y ≤ S.xi 0 ∧ y ≠ properCols P jk ∧ ∃ j, P.zeta j = y) ∧
      (∀ x, (∃ i, T.xi i = x) ↔ 0 ≤ x ∧ x ≤ T.xi 0 ∧ ∃ i, P.xi i = x + (P.xi 0 - T.xi 0)) ∧
      (∀ y, (∃ j, T.zeta j = y) ↔ 0 ≤ y ∧ y < T.xi 0 ∧
        (y + (P.xi 0 - T.xi 0) = P.xi 0 - a ∨ ∃ j, P.zeta j = y + (P.xi 0 - T.xi 0))) ∧
      IsConnectedSkew S.cells ∧ IsConnectedSkew T.cells ∧
      cellSchur S.cells = cellSchur T.cells ∧
      S.cells.card < P.cells.card ∧ T.cells.card < P.cells.card ∧
      IsSkew (lowerCells P cG) ∧ IsSkew (lowerCells P.rotate cQ) ∧
      cellSchur (lowerCells P cG) * cellSchur NW =
        cellSchur (lowerCells P.rotate cQ) * cellSchur DW ∧
      c * (-1) ^ (n - jk.val) * (-1) ^ (Finset.univ.filter fun i : Fin n =>
        properRows P.rotate i < a).card = ξ := by
  set N := P.xi 0 with hNdef
  set R := P.rotate with hRdef
  have hR0 : R.xi 0 = N := rotate_xi_zero P
  have hRne : ∀ i, R.xi i ≠ a := fun i he => by
    rw [hRdef, Profile.xi_rotate] at he
    exact hb i.rev (by omega)
  -- the `G`-child
  obtain ⟨cG, m, S, hn, hcjk, hcut, hS, hSx, hSz, hScard, hBs, hB, hG⟩ := coface_G_lists P jk
  -- the `P`-child of the rotation
  obtain ⟨cQ, tQ, m', T', hn, hct, htn, hcut', hr', hrow', hT', hT0a, hT0b, hT'x, hT'z, hT'card,
    hAs, hA, hQ⟩ := coface_P_lists R a ha0 hRne (by rw [hR0]; exact haN)
  set HS := S.xi 0 with hHS
  set HT := T'.xi 0 with hHT
  have hk0 := properCols_pos P jk
  -- the head of `S`
  have hcn : cG < n := by omega
  have hHSc : HS = properRows P ⟨cG, hcn⟩ := by
    obtain ⟨i, hi, hi'⟩ := (hSx HS).mp ⟨0, rfl⟩
    obtain ⟨i', hi''⟩ := (hSx (properRows P ⟨cG, hcn⟩)).mpr ⟨_, le_rfl, rfl⟩
    have h1 := xi_le_head S i'
    have h2 : properRows P i ≤ properRows P ⟨cG, hcn⟩ :=
      (properRows_strictAnti P).antitone (Fin.le_def.mpr hi)
    rw [← hHS] at h1
    omega
  have hRowS : ∀ i : Fin n, i.val < cG → HS < properRows P i := fun i hi => by
    rw [hHSc]; exact properRows_strictAnti P (Fin.lt_def.mpr hi)
  have hColS : ∀ j : Fin n, j.val < cG → HS < properCols P j := fun j hj => by
    rw [hHSc]; exact hcut _ _ hj le_rfl
  have hkS : properCols P jk ≤ HS := by
    rw [hHSc]
    exact (properCols_le_rows P jk).trans
      ((properRows_strictAnti P).antitone (Fin.le_def.mpr hcjk))
  have hHSN : HS < N := by
    rw [hHSc]; exact P.xi_strictAnti (Fin.succ_pos _)
  -- the head of `T'`
  have haT : a ≤ HT := by
    obtain ⟨i, hi⟩ := (hT'x a).mpr (Or.inl rfl)
    rw [← hi]; exact xi_le_head T' i
  have hRowT : ∀ i : Fin n, i.val < cQ → HT < properRows R i := by
    intro i hi
    have hai : a < properRows R i := (hrow' i).mp (by omega)
    rcases Nat.lt_or_ge cQ tQ with hlt | hge
    · have hcnQ : cQ < n := by omega
      have e := hT0a hlt hcnQ
      have := properRows_strictAnti R (Fin.lt_def.mpr hi : i < ⟨cQ, hcnQ⟩)
      omega
    · have e := hT0b (by omega); omega
  have hColT : ∀ j : Fin n, j.val < cQ → HT < properCols R j := by
    intro j hj
    rcases Nat.lt_or_ge cQ tQ with hlt | hge
    · have hcnQ : cQ < n := by omega
      have e := hT0a hlt hcnQ
      have := hcut' ⟨cQ, hcnQ⟩ j hj le_rfl
      omega
    · have e := hT0b (by omega); have := hr' j hj; omega
  have hHTN : HT < N := by
    rcases Nat.lt_or_ge cQ tQ with hlt | hge
    · have hcnQ : cQ < n := by omega
      have e := hT0a hlt hcnQ
      have := R.xi_strictAnti (Fin.succ_pos (⟨cQ, hcnQ⟩ : Fin n))
      change T'.xi 0 = R.xi (Fin.succ ⟨cQ, hcnQ⟩) at e
      omega
    · have e := hT0b (by omega); omega
  -- the cleared identity
  set φ := algebraMap Lambda (FractionRing Lambda)
  have hinj : Function.Injective φ := IsFractionRing.injective Lambda (FractionRing Lambda)
  have hne0 : ∀ {D : Diagram}, IsSkew D → φ (cellSchur D) ≠ 0 := fun hD =>
    (map_ne_zero_iff _ hinj).mpr (Plan.MarkFacts.cellSchur_ne_zero hD)
  have hφq : ∀ q : ℚ, (q : FractionRing Lambda) = φ (MvPolynomial.C q) := fun q => by
    rw [show (q : FractionRing Lambda) = algebraMap ℚ (FractionRing Lambda) q from
      (eq_ratCast _ q).symm, IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda)]
    rfl
  set e := n - jk.val
  set f := (Finset.univ.filter fun i : Fin n => properRows R i < a).card
  set c' : ℚ := c * (-1) ^ e * (-1) ^ f / ξ with hc'
  have hcross : cellSchur T'.cells * (cellSchur (lowerCells P cG) * cellSchur NW) =
      MvPolynomial.C c' * cellSchur S.cells * (cellSchur (lowerCells R cQ) * cellSchur DW) := by
    apply hinj
    simp only [map_mul, ← hφq]
    rw [hQ, hG] at h
    have hA0 := hne0 hA
    have hB0 := hne0 hB
    have hD0 := hne0 hDW
    have hξ' : (ξ : FractionRing Lambda) ≠ 0 := by exact_mod_cast hξ
    have hf : ((-1 : FractionRing Lambda) ^ f) * (-1) ^ f = 1 := by rw [← mul_pow]; simp
    rw [hc']
    push_cast
    field_simp at h ⊢
    linear_combination (-1) ^ f * h -
      (φ (cellSchur T'.cells) * φ (cellSchur (lowerCells P cG)) * φ (cellSchur NW) * ξ) * hf
  have hspS := Profile.span_cells S
  have hspT := Profile.span_cells T'
  obtain ⟨h1, h2, h3⟩ := child_equality_marked hT' hS hA hB hNW hDW
    (fun C hC => by have := hAs C hC; exact this)
    (fun C hC => by have := hDWs C hC; have : (span C : ℤ) < span T'.cells := by omega
                    exact_mod_cast this)
    hBs
    (fun C hC => by have := hNWs C hC; have : (span C : ℤ) < span S.cells := by omega
                    exact_mod_cast this)
    hcross
  have hHST : HS = HT := by
    have := span_eq_of_cellSchur_eq hS hT' h1.symm
    have e1 : (span S.cells : ℤ) = span T'.cells := by exact_mod_cast this
    omega
  refine ⟨m, m', cG, cQ, S, T'.rotate, by rw [rotate_xi_zero]; exact hHST, hHSN, hkS,
    by rw [rotate_xi_zero]; exact haT, ?_, ?_, ?_, ?_, hS, Profile.isConnectedSkew_cells _,
    by rw [cellSchur_rotate_cells]; exact h1.symm, hScard,
    by rw [card_rotate_cells]; have := card_rotate_cells P; rw [← hRdef] at this; omega, hB, hA,
    h2, ?_⟩
  · -- rows of `S`
    intro x
    rw [hSx]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨P.xi_pos _, ?_, _, rfl⟩
      have := (properRows_strictAnti P).antitone (Fin.le_def.mpr hi : (⟨cG, hcn⟩ : Fin n) ≤ i)
      omega
    · rintro ⟨hx0, hxH, i', rfl⟩
      have hi0 : i' ≠ 0 := by rintro rfl; omega
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hi0
      refine ⟨i, ?_, rfl⟩
      by_contra hlt
      have := hRowS i (by omega)
      exact absurd hxH (not_le.mpr this)
  · -- columns of `S`
    intro y
    rw [hSz]
    constructor
    · rintro (rfl | ⟨j, hj, hjne, rfl⟩)
      · exact ⟨le_rfl, (S.xi_pos 0).le, by omega, Fin.last _, P.zeta_last⟩
      · refine ⟨(properCols_pos P j).le, ?_,
          fun he => hjne ((properCols_strictAnti P).injective he), _, rfl⟩
        have := (properCols_le_rows P j).trans
          ((properRows_strictAnti P).antitone (Fin.le_def.mpr hj : (⟨cG, hcn⟩ : Fin n) ≤ j))
        omega
    · rintro ⟨hy0, hyH, hyk, j', rfl⟩
      by_cases hjl : j' = Fin.last n
      · exact Or.inl (by rw [hjl, P.zeta_last])
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
      refine Or.inr ⟨j, ?_, fun he => hyk (by rw [he]; rfl), rfl⟩
      by_contra hlt
      have := hColS j (by omega)
      exact absurd hyH (not_le.mpr this)
  · -- rows of `T`
    intro x
    rw [rotate_xi_zero]
    constructor
    · rintro ⟨i, rfl⟩
      rw [Profile.xi_rotate]
      rcases (hT'z (T'.zeta i.rev)).mp ⟨_, rfl⟩ with h0 | ⟨j, hj, hj'⟩
      · refine ⟨by rw [h0]; omega, by rw [h0]; omega, 0, ?_⟩
        rw [h0, ← hHT]; ring
      · have hlt := zeta_lt_head T' i.rev
        have hpos : 0 < properCols R j := properCols_pos R j
        rw [← hHT] at hlt ⊢
        refine ⟨by omega, by omega, j.rev.succ, ?_⟩
        rw [properCols_rotate_mc] at hj'
        change properRows P j.rev = _
        omega
    · rintro ⟨hx0, hxH, i', hi'⟩
      have hmem : HT - x ∈ Set.range T'.zeta := by
        by_cases hi0 : i' = 0
        · rw [hi0] at hi'
          exact (hT'z _).mpr (Or.inl (by rw [← hNdef] at hi'; omega))
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        refine (hT'z _).mpr (Or.inr ⟨i.rev, ?_, ?_⟩)
        · by_contra hlt
          have h' := hColT i.rev (by omega)
          rw [properCols_rotate_mc, Fin.rev_rev] at h'
          have e : properRows P i = P.xi i.succ := rfl
          omega
        · rw [properCols_rotate_mc, Fin.rev_rev]
          change N - P.xi i.succ = HT - x
          omega
      obtain ⟨j, hj⟩ := hmem
      refine ⟨j.rev, ?_⟩
      rw [Profile.xi_rotate, Fin.rev_rev, hj]
      ring
  · -- columns of `T`
    intro y
    rw [rotate_xi_zero]
    have hL : 1 ≤ N - HT := by omega
    constructor
    · rintro ⟨j, rfl⟩
      rw [Profile.zeta_rotate]
      rcases (hT'x (T'.xi j.rev)).mp ⟨_, rfl⟩ with ha' | ⟨i, hi, hi'⟩
      · rw [ha', ← hHT]
        exact ⟨by omega, by omega, Or.inl (by ring)⟩
      · have hle := xi_le_head T' j.rev
        have hpos : 0 < properRows R i := by
          simp only [properRows]; exact R.xi_pos _
        rw [← hHT] at hle ⊢
        refine ⟨by omega, by omega, Or.inr ⟨i.rev.castSucc, ?_⟩⟩
        rw [properRows_rotate_mc] at hi'
        change properCols P i.rev = _
        omega
    · rintro ⟨hy0, hyH, hyb | ⟨j', hj'⟩⟩
      · obtain ⟨i, hi⟩ := (hT'x (HT - y)).mpr (Or.inl (by omega))
        refine ⟨i.rev, ?_⟩
        rw [Profile.zeta_rotate, Fin.rev_rev, hi]
        ring
      · have hjl : j' ≠ Fin.last n := by
          rintro rfl; rw [P.zeta_last] at hj'; omega
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
        have hc1 : cQ ≤ j.rev.val := by
          by_contra hlt
          have h' := hRowT j.rev (by omega)
          rw [properRows_rotate_mc, Fin.rev_rev] at h'
          have e : properCols P j = P.zeta j.castSucc := rfl
          omega
        have hc2 : properRows R j.rev = HT - y := by
          rw [properRows_rotate_mc, Fin.rev_rev]
          have e : properCols P j = P.zeta j.castSucc := rfl
          omega
        obtain ⟨i, hi⟩ := (hT'x (HT - y)).mpr (Or.inr ⟨j.rev, hc1, hc2⟩)
        refine ⟨i.rev, ?_⟩
        rw [Profile.zeta_rotate, Fin.rev_rev, hi]
        ring
  · rw [hc', div_eq_one_iff_eq hξ] at h3
    exact h3

/-! ### On the actual finer -/

/-- The coface `G_k` of `J` at the column `k`, and `0` off the proper columns. -/
noncomputable def mixedG (J : Diagram) (k : ℤ) : FractionRing Lambda := by
  classical
  exact if h : ∃ j, properCols (cellProfile J).2 j = k then cofaceG (cellProfile J).2 h.choose
    else 0

/-- The numerator coface `Q_a` of `J`: the numerator coefficient of the rotated profile. -/
noncomputable def mixedQ (J : Diagram) (a : ℤ) : FractionRing Lambda :=
  cofaceP (cellProfile J).2.rotate a

/-- The closed row word of the cells of a profile is the indicator of its rows. -/
theorem closedX_cells {m : ℕ} (Q : Profile m) {x : ℕ} (hx : (x : ℤ) ≤ Q.xi 0) :
    closedX Q.cells x = if ∃ i, Q.xi i = x then 1 else 0 := by
  classical
  have hs := Profile.span_cells Q
  rw [closedX_of_betaX (Profile.isConnectedSkew_cells Q) (by omega)]
  simp only [mem_betaX_cells]

theorem closedY_cells {m : ℕ} (Q : Profile m) {x : ℕ} (hx : (x : ℤ) ≤ Q.xi 0) :
    closedY Q.cells x = if ∃ j, Q.zeta j = x then 1 else 0 := by
  classical
  have hs := Profile.span_cells Q
  rw [closedY_of_betaY (Profile.isConnectedSkew_cells Q) (by omega)]
  simp only [mem_betaY_cells]

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- **`ph:coface-data` and `ph:CF0`, the mixed actual children.**  At an active mixed pair of the
actual finer `J = μ.E` (`v < k` a column of `J`, `v < a < N` with `b = N - a` not a column), the
equation `η Q_a = c G_k / g_t` gives connected `S`, `T` of a common head `H`, `L = N - H`, with the
four cuts of `ge:high-head` (`X_S = X_J ∩ (0, H]`, `Y_S = (Y_J ∩ [0, H]) \ {k}`,
`X_T = (X_J ∩ [L, N]) - L`, `Y_T = ((Y_J ∩ [L, N)) ∪ {b}) - L`), `s_S = s_T`, `|S|, |T| < |J|`, the
complete product equality `N_W Π_G(k) = D_W Π_Q(a)`, and the sign
`c (-1)^{|Y_J ∩ (0, k]|} (-1)^{|Y_J ∩ (b, N)|} = ξ = ±1`. -/
theorem mixed_children {k a : ℤ} (hk : k ∈ betaY μ.E) (hvk : (μ.width : ℤ) < k)
    (hva : (μ.width : ℤ) < a) (haN : a < span μ.E) (hb : (span μ.E : ℤ) - a ∉ betaY μ.E) {c : ℚ}
    (heq : mixedEta μ s t * mixedQ μ.E a = (c : FractionRing Lambda) * mixedG μ.E k /
      mixedGt μ.E t) :
    ∃ (S T NW DW PiG PiQ : Diagram) (H L bN kN : ℕ) (ξ : ℚ),
      (bN : ℤ) = span μ.E - a ∧ (kN : ℤ) = k ∧ L + H = span μ.E ∧ μ.width < H ∧
      H < span μ.E ∧ L ≤ bN ∧ kN ≤ H ∧ (bN : ℤ) < μ.period ∧
      IsConnectedSkew S ∧ IsConnectedSkew T ∧ span S = H ∧ span T = H ∧
      (∀ x ≤ H, closedX S x = closedX μ.E x) ∧
      (∀ x ≤ H, closedY S x = closedY μ.E x - if x = kN then 1 else 0) ∧
      (∀ x ≤ H, closedX T x = closedX μ.E (x + L)) ∧
      (∀ x ≤ H, closedY T x = closedY μ.E (x + L) + if x + L = bN then 1 else 0) ∧
      cellSchur S = cellSchur T ∧ S.card < μ.E.card ∧ T.card < μ.E.card ∧
      IsSkew NW ∧ IsSkew DW ∧ IsSkew PiG ∧ IsSkew PiQ ∧
      (∀ C ∈ edgeComponents NW, (span C : ℤ) < μ.width) ∧
      (∀ C ∈ edgeComponents DW, (span C : ℤ) < μ.width) ∧
      cellSchur PiG * cellSchur NW = cellSchur PiQ * cellSchur DW ∧ (ξ = 1 ∨ ξ = -1) ∧
      c * (-1) ^ ((betaY μ.E).filter fun y => 0 < y ∧ y ≤ k).card *
        (-1) ^ ((betaY μ.E).filter fun y => (span μ.E : ℤ) - a < y).card = ξ := by
  classical
  obtain ⟨ξ, NW, DW, hξ, hNWs, hDWs, hNWc, hDWc, hgt0, hηg⟩ := mixed_eta_gt hl hc hph
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hsp := span_eq_xi_zero hJ
  obtain ⟨u, hu⟩ := hJ.exists_translate_cells
  have hcardJ : μ.E.card = (cellProfile μ.E).2.cells.card := by
    conv_lhs => rw [hu]
    exact Finset.card_image_of_injective _ (add_left_injective u)
  have hXJ : ∀ x : ℕ, x ≤ span μ.E →
      closedX μ.E x = if ∃ i, (cellProfile μ.E).2.xi i = x then 1 else 0 := fun x hx => by
    rw [closedX_of_betaX hJ hx]; simp [betaX]
  have hYJ : ∀ x : ℕ, x ≤ span μ.E →
      closedY μ.E x = if ∃ j, (cellProfile μ.E).2.zeta j = x then 1 else 0 := fun x hx => by
    rw [closedY_of_betaY hJ hx]; simp [betaY]
  have hmY : ∀ y, y ∈ betaY μ.E ↔ ∃ j, (cellProfile μ.E).2.zeta j = y := fun y => by
    simp [betaY]
  unfold mixedQ mixedG at heq
  rw [hmY] at hk hb
  generalize cellProfile μ.E = σ at hsp hcardJ hXJ hYJ hmY hk hb heq
  obtain ⟨n, P⟩ := σ
  dsimp only at hsp hcardJ hXJ hYJ hmY hk hb heq
  set N := P.xi 0 with hNdef
  -- the column `k` is a proper column
  obtain ⟨j₀, hj₀⟩ := hk
  have hj₀l : j₀ ≠ Fin.last n := by rintro rfl; rw [P.zeta_last] at hj₀; omega
  obtain ⟨jk, rfl⟩ := Fin.exists_castSucc_eq.mpr hj₀l
  have hex : ∃ j, properCols P j = k := ⟨jk, hj₀⟩
  have hch : hex.choose = jk := (properCols_strictAnti P).injective (hex.choose_spec.trans hj₀.symm)
  rw [dite_eq_left hex, hch] at heq
  have hk' : properCols P jk = k := hj₀
  -- `η g_t Q_a = c G_k`
  have h' : cofaceP P.rotate a * ((ξ : FractionRing Lambda) *
      algebraMap Lambda (FractionRing Lambda) (cellSchur NW) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur DW)) =
      (c : FractionRing Lambda) * cofaceG P jk := by
    rw [← hηg]
    field_simp at heq
    linear_combination heq
  have hξ0 : ξ ≠ 0 := by rcases hξ with rfl | rfl <;> norm_num
  obtain ⟨mS, mT, cG, cQ, S, T, hHST, hHN, hkH, haH, hSx, hSz, hTx, hTz, hS, hT, hST, hScard,
    hTcard, hPiG, hPiQ, hprod, hsign⟩ := cleared_children P jk a (by omega) (by omega)
    (fun j he => hb ⟨j, by omega⟩) hNWs hDWs hNWc hDWc (by omega) hva hξ0 h'
  set H := S.xi 0 with hHdef
  have hH0 : 0 < H := S.xi_pos 0
  have hspS := Profile.span_cells S
  have hspT := Profile.span_cells T
  have hrv := period_span hl
  have hTH : T.xi 0 = H := hHST.symm
  have hxP : ∀ i, 0 < P.xi i := P.xi_pos
  have hzN : ∀ j, P.zeta j < N := zeta_lt_head P
  refine ⟨S.cells, T.cells, NW, DW, _, _, H.toNat, (N - H).toNat, (N - a).toNat, k.toNat, ξ,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hS, hT,
    by omega, by omega, ?_, ?_, ?_, ?_, hST, by omega, by omega, hNWs, hDWs, hPiG, hPiQ, hNWc,
    hDWc, hprod, hξ, ?_⟩
  · -- `X_S`
    intro x hx
    rw [closedX_cells S (by omega), hXJ x (by omega)]
    have e : (∃ i, S.xi i = (x : ℤ)) ↔ ∃ i, P.xi i = x := by
      rw [hSx]
      constructor
      · exact fun h => h.2.2
      · rintro ⟨i, hi⟩
        exact ⟨by rw [← hi]; exact hxP i, by omega, i, hi⟩
    simp only [e]
  · -- `Y_S`
    intro x hx
    rw [closedY_cells S (by omega), hYJ x (by omega)]
    have e : (∃ j, S.zeta j = (x : ℤ)) ↔ (x : ℤ) ≠ k ∧ ∃ j, P.zeta j = x := by
      rw [hSz, hk']
      constructor
      · exact fun h => ⟨h.2.2.1, h.2.2.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by positivity, by omega, h1, h2⟩
    simp only [e]
    by_cases hxk : x = k.toNat
    · have : (x : ℤ) = k := by omega
      have hex' : ∃ j, P.zeta j = (x : ℤ) := ⟨jk.castSucc, by rw [this]; exact hj₀⟩
      have hnot : ¬ ((x : ℤ) ≠ k ∧ ∃ j, P.zeta j = (x : ℤ)) := fun h => h.1 this
      rw [ite_eq_right hnot, ite_eq_left hex', ite_eq_left hxk]
      ring
    · have : (x : ℤ) ≠ k := by omega
      simp [this, hxk]
  · -- `X_T`
    intro x hx
    rw [closedX_cells T (by omega), hXJ (x + (N - H).toNat) (by omega)]
    have e : (∃ i, T.xi i = (x : ℤ)) ↔ ∃ i, P.xi i = ((x + (N - H).toNat : ℕ) : ℤ) := by
      rw [hTx, hTH]
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      constructor
      · exact fun h => h.2.2
      · exact fun h => ⟨by positivity, by omega, h⟩
    simp only [e]
  · -- `Y_T`
    intro x hx
    rw [closedY_cells T (by omega), hYJ (x + (N - H).toNat) (by omega)]
    have e : (∃ j, T.zeta j = (x : ℤ)) ↔ (x : ℤ) < H ∧ ((x : ℤ) + (N - H) = N - a ∨
        ∃ j, P.zeta j = (x : ℤ) + (N - H)) := by
      rw [hTz, hTH]
      constructor
      · exact fun h => ⟨h.2.1, h.2.2⟩
      · exact fun h => ⟨by positivity, h⟩
    simp only [e]
    have cast1 : ((x + (N - H).toNat : ℕ) : ℤ) = (x : ℤ) + (N - H) := by
      push_cast; rw [Int.toNat_of_nonneg (by omega)]
    have cast2 : (x + (N - H).toNat = (N - a).toNat) ↔ (x : ℤ) + (N - H) = N - a := by omega
    rw [cast1]
    by_cases hxH : (x : ℤ) < H
    · by_cases hA : (x : ℤ) + (N - H) = N - a
      · have hB' : ∀ j, ¬ P.zeta j = N - a := fun j hj => hb ⟨j, by rw [hj]; omega⟩
        simp [hxH, hA, hB', cast2.mpr hA]
      · have : ¬ (x + (N - H).toNat = (N - a).toNat) := fun h => hA (cast2.mp h)
        simp [hxH, hA, this]
    · have hA : ¬ (x : ℤ) + (N - H) = N - a := by omega
      have : ¬ (x + (N - H).toNat = (N - a).toNat) := fun h => hA (cast2.mp h)
      have hB : ¬ ∃ j, P.zeta j = (x : ℤ) + (N - H) := fun ⟨j, hj⟩ => by
        have := hzN j; omega
      simp [hxH, this, hB]
  · -- the sign
    have e1 : ((betaY μ.E).filter fun y => 0 < y ∧ y ≤ k) =
        (Finset.Ici jk).image (properCols P) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ici, hmY]
      constructor
      · rintro ⟨⟨j', rfl⟩, h0, hle⟩
        have hjl : j' ≠ Fin.last n := by rintro rfl; rw [P.zeta_last] at h0; omega
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
        refine ⟨j, ?_, rfl⟩
        rw [← hk'] at hle
        exact (properCols_strictAnti P).le_iff_ge.mp hle
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨j.castSucc, rfl⟩, properCols_pos P j, ?_⟩
        rw [← hk']
        exact (properCols_strictAnti P).antitone hj
    have e2 : ((betaY μ.E).filter fun y => N - a < y) =
        (Finset.univ.filter fun j : Fin n => N - a < properCols P j).image (properCols P) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hmY]
      constructor
      · rintro ⟨⟨j', rfl⟩, h0⟩
        have hjl : j' ≠ Fin.last n := by rintro rfl; rw [P.zeta_last] at h0; omega
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
        exact ⟨j, h0, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j.castSucc, rfl⟩, hj⟩
    have e3 : (Finset.univ.filter fun i : Fin n => properRows P.rotate i < a).card =
        (Finset.univ.filter fun j : Fin n => N - a < properCols P j).card := by
      refine Finset.card_nbij' (fun i => i.rev) (fun j => j.rev) ?_ ?_ (fun i _ => Fin.rev_rev i)
        (fun j _ => Fin.rev_rev j)
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          properRows_rotate_mc] at hi ⊢
        omega
      · intro j hj
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          properRows_rotate_mc, Fin.rev_rev] at hj ⊢
        omega
    have hspN : (span μ.E : ℤ) = N := hsp
    rw [hspN, e1, e2, Finset.card_image_of_injective _ (properCols_strictAnti P).injective,
      Finset.card_image_of_injective _ (properCols_strictAnti P).injective, Fin.card_Ici, ← e3]
    exact hsign

end Actual

end SkewRibbonRecognition
