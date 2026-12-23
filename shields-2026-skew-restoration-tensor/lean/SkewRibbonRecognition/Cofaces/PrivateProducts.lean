-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/PrivateProducts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/PrivateProducts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/PrivateProducts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofacePairs

/-!
# Component products and ranks of paired cofaces

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:private-products` and the rank identities after it).

The denominator of a coface coordinate is the function of the retained blocks of the proper
corner: for `G_k` the blocks from the start `c` of the block containing `k` on (`coface_G_block`),
for `P_a` the blocks from the largest cut whose earlier columns all exceed `a`
(`coface_P_block`).  Both are the cells `lowerCells P c` of the proper rows and columns of index at
least `c`, so the rank `Σ q_d` of the retained blocks, units included, is `n - c`.

A rational relation between two coface coordinates of the same kind then gives equal complete
component products (`ph:private-products`) and equal ranks: the connected numerators are equal, so
they have equal row counts, and a `G`-numerator has `n - c` rows, a `P`-numerator `n - c + 1`.
The cut conditions in the conclusions determine `c`: for `G_k` it is the largest cut at most `k`,
for `P_a` the largest cut at most the number of columns above `a`.  Instantiated on `J` and on its
rotation, whose low blocks are the high blocks of `J`, these are the two identities
`∏_{d ≤ k} s_{E_d} = ∏_{d ≥ l} s_{E_d}`, `∏_{d ≤ α} s_{E_d} = ∏_{d ≥ β} s_{E_d}` and their rank
sums.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

variable {n n' : ℕ}

/-- The cells of the proper rows and columns of index at least `c`: row `i` occupies the columns
`[ζ_i + (i - c), ξ_i + (i - c))` of row `i - c`. -/
def lowerCells (P : Profile n) (c : ℕ) : Diagram :=
  (Finset.univ.filter fun i : Fin n => c ≤ i.val).biUnion fun i =>
    (Finset.Ico (properCols P i + ((i.val : ℤ) - c)) (properRows P i + ((i.val : ℤ) - c))).image
      fun j => ((i.val : ℤ) - c, j)

theorem lowerCells_eq {c m : ℕ} (P : Profile (c + m)) :
    lowerCells P c = betaCellsG (fun i : Fin m => properRows P (Fin.natAdd c i))
      fun j => properCols P (Fin.natAdd c j) := by
  ext ⟨x, y⟩
  simp only [lowerCells, betaCellsG, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hci, j, ⟨h1, h2⟩, rfl, rfl⟩
    have hi : i.val - c < m := by have := i.isLt; omega
    have e : Fin.natAdd c (⟨i.val - c, hi⟩ : Fin m) = i := Fin.ext (by simp; omega)
    refine ⟨⟨i.val - c, hi⟩, j, ⟨?_, ?_⟩, by push_cast [Nat.cast_sub hci]; ring, rfl⟩ <;>
      rw [e] <;> push_cast [Nat.cast_sub hci] <;> linarith
  · rintro ⟨i, j, ⟨h1, h2⟩, rfl, rfl⟩
    refine ⟨Fin.natAdd c i, by simp, j, ⟨?_, ?_⟩, by simp, rfl⟩ <;> simp <;> linarith

theorem betaCellsG_eq_betaCells {m : ℕ} (ξ ζ : Fin (m + 1) → ℤ) :
    betaCellsG ξ ζ = CornerGluing.betaCells ξ ζ := rfl

theorem numRows_cells {m : ℕ} (S : Profile m) : numRows S.cells = m + 1 := by
  have := numRows_translate_cells S 0
  rwa [translate_zero] at this

/-- **`ph:coface-data`, the coordinate `G_k` with its retained blocks.**  The block containing `k`
starts at the cut `c`; `G_k` is `(-1)^{n - k}` times the function of a connected `S` of `n - c`
rows over the function of `lowerCells P c`. -/
theorem coface_G_block (P : Profile n) (jk : Fin n) :
    ∃ c : ℕ, c ≤ jk.val ∧ IsCut (properRows P) (properCols P) c ∧
      (∀ j : Fin n, c ≤ j.val → ∀ hj : j.val + 1 < n, j.val < jk.val →
        properCols P j ≤ properRows P ⟨j.val + 1, hj⟩) ∧
      ∃ (m : ℕ) (S : Profile m), n = c + (m + 1) ∧ IsConnectedSkew S.cells ∧
        (∀ hc : c < n, S.xi 0 = properRows P ⟨c, hc⟩) ∧ S.cells.card < P.cells.card ∧
        (∀ C ∈ edgeComponents (lowerCells P c), span C < span S.cells) ∧
        IsSkew (lowerCells P c) ∧
        cofaceG P jk = (-1) ^ (n - jk.val) * algebraMap Lambda (FractionRing Lambda)
          (cellSchur S.cells) / algebraMap Lambda (FractionRing Lambda)
            (cellSchur (lowerCells P c)) := by
  obtain ⟨c, hcjk, hcut, hin⟩ := exists_block_start (properRows_strictAnti P)
    (properCols_strictAnti P) jk
  refine ⟨c, hcjk, hcut, hin, ?_⟩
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
  rw [lowerCells_eq, betaCellsG_eq_betaCells]
  refine ⟨m, S, rfl, hS, fun hc => by rw [hSx]; rfl, card_numerator_lt P S k hSx hSz, ?_, ?_, ?_⟩
  · intro C hC
    have h1 := span_component_betaCells_lt (ξ := fun i => properRows P (Fin.natAdd c i))
      (ζ := fun j => properCols P (Fin.natAdd c j))
      (fun i j hij => properRows_strictAnti P (by
        have := Fin.lt_def.mp hij
        exact Fin.lt_def.mpr (by rw [Fin.val_natAdd, Fin.val_natAdd]; omega)))
      (fun j => properCols_pos P _) (fun j => properCols_le_rows P _) hC
    have h2 := Profile.span_cells S
    rw [hSx] at h2
    have : (span C : ℤ) < span S.cells := by rw [h2]; exact h1
    exact_mod_cast this
  · have hlt : ∀ (i j : Fin (m + 1)), i < j → Fin.natAdd c i < Fin.natAdd c j := fun i j hij =>
      Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
    exact isSkew_betaCells (fun i j hij => properRows_strictAnti P (hlt i j hij))
      (fun i j hij => properCols_strictAnti P (hlt i j hij)) fun j => (properCols_pos P _).le
  · have he : c + (m + 1) - jk.val = m + 1 - k.val := by simp [hk]; omega
    rw [cofaceG, he]
    rw [hjkk] at hG
    exact hG

/-- **`ph:coface-data`, the coefficient `P_a` with its retained blocks.**  The retained blocks
start at the cut `c`, every earlier column exceeds `a`, `t` rows exceed `a`, and no cut lies in
`(c, t)`; `P_a` is `(-1)^e` times the function of a connected `S` of `n - c + 1` rows over the
function of `lowerCells P c`. -/
theorem coface_P_block (P : Profile n) (a : ℤ) (ha0 : 0 < a) (hne : ∀ i, P.xi i ≠ a)
    (haN : a < P.xi 0) :
    ∃ c t : ℕ, c ≤ t ∧ t ≤ n ∧ IsCut (properRows P) (properCols P) c ∧
      (∀ j : Fin n, j.val < c → a < properCols P j) ∧
      (∀ i : Fin n, i.val < t ↔ a < properRows P i) ∧
      (∀ j : Fin n, c ≤ j.val → j.val + 1 = t → properCols P j ≤ a) ∧
      (∀ j : Fin n, ∀ hj : j.val + 1 < n, c ≤ j.val → j.val + 1 < t →
        properCols P j ≤ properRows P ⟨j.val + 1, hj⟩) ∧
      ∃ (m : ℕ) (S : Profile m), n = c + m ∧ IsConnectedSkew S.cells ∧
        (∀ (_ : c < t) (hcn : c < n), S.xi 0 = properRows P ⟨c, hcn⟩) ∧ (t = c → S.xi 0 = a) ∧
        S.cells.card < P.cells.card ∧
        (∀ C ∈ edgeComponents (lowerCells P c), span C < span S.cells) ∧
        IsSkew (lowerCells P c) ∧
        cofaceP P a = (-1) ^ (Finset.univ.filter fun i : Fin n => properRows P i < a).card *
          algebraMap Lambda (FractionRing Lambda) (cellSchur S.cells) /
            algebraMap Lambda (FractionRing Lambda) (cellSchur (lowerCells P c)) := by
  obtain ⟨c, t, hct, htn, hcut, hr, hrow, E1, E2⟩ := exists_insertion_block
    (properRows_strictAnti P) (properCols_strictAnti P) (properCols_le_rows P) a
    (fun i => hne i.succ)
  refine ⟨c, t, hct, htn, hcut, hr, hrow, E1, E2, ?_⟩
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
  refine ⟨m, S, rfl, hS, fun hct hcn => ?_, fun htc => ?_, card_numeratorA_lt P S a p haN hSx hSz,
    ?_, ?_, ?_⟩
  · have h0p : (0 : Fin (m + 1)).val < p.val := by rw [hpdef]; simp; omega
    rw [hSx, sortedRows_of_lt _ a p 0 h0p (by omega)]
    congr 1
  · have hp0 : (0 : Fin (m + 1)) = p := Fin.ext (by simp only [hpdef]; simp; omega)
    rw [hSx, hp0, sortedRows_self]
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

/-! ### The paired identities -/

/-- **`ph:private-products`, the `G`-pair.**  If `G'_{k'} = c G_k` with `c ∈ ℚ`, the retained
block products agree, `∏_{d ≤ k} s_{E_d} = ∏_{d ≤ k'} s_{E'_d}`, with equal ranks, the numerators
agree, and `c` is the product of the two sorting signs. -/
theorem private_products_G (P : Profile n) (P' : Profile n') (jk : Fin n) (jk' : Fin n')
    {c : ℚ} (h : cofaceG P' jk' = (c : FractionRing Lambda) * cofaceG P jk) :
    ∃ b b' : ℕ, b ≤ jk.val ∧ IsCut (properRows P) (properCols P) b ∧
      (∀ j : Fin n, b ≤ j.val → ∀ hj : j.val + 1 < n, j.val < jk.val →
        properCols P j ≤ properRows P ⟨j.val + 1, hj⟩) ∧
      b' ≤ jk'.val ∧ IsCut (properRows P') (properCols P') b' ∧
      (∀ j : Fin n', b' ≤ j.val → ∀ hj : j.val + 1 < n', j.val < jk'.val →
        properCols P' j ≤ properRows P' ⟨j.val + 1, hj⟩) ∧
      cellSchur (lowerCells P' b') = cellSchur (lowerCells P b) ∧ n' - b' = n - b ∧
      c = (-1) ^ ((n' - jk'.val) + (n - jk.val)) := by
  obtain ⟨b, hb1, hb2, hb3, m, S, hn, hS, -, -, hSp, hSk, hG⟩ := coface_G_block P jk
  obtain ⟨b', hb1', hb2', hb3', m', S', hn', hS', -, -, hSp', hSk', hG'⟩ :=
    coface_G_block P' jk'
  rw [hG, hG'] at h
  obtain ⟨h1, h2, h3⟩ := child_equality_signed hS' hS hSk' hSk hSp' hSp _ _ h
  have hr := numRows_eq_of_cellSchur_eq hS' hS h1
  rw [numRows_cells, numRows_cells] at hr
  exact ⟨b, b', hb1, hb2, hb3, hb1', hb2', hb3', h2, by omega, h3⟩

/-- **`ph:private-products`, the `P`-pair.**  If `P'_{a'} = c P_a` with `c ∈ ℚ`, the retained
block products agree, `∏_{d ≤ α} s_{E_d} = ∏_{d ≤ α'} s_{E'_d}`, with equal ranks, and the
numerators agree. -/
theorem private_products_P (P : Profile n) (P' : Profile n') {a a' : ℤ} (ha0 : 0 < a)
    (hne : ∀ i, P.xi i ≠ a) (haN : a < P.xi 0) (ha0' : 0 < a') (hne' : ∀ i, P'.xi i ≠ a')
    (haN' : a' < P'.xi 0) {c : ℚ}
    (h : cofaceP P' a' = (c : FractionRing Lambda) * cofaceP P a) :
    ∃ b b' : ℕ, IsCut (properRows P) (properCols P) b ∧
      (∀ j : Fin n, j.val < b → a < properCols P j) ∧
      (∃ t, b ≤ t ∧ t ≤ n ∧ (∀ i : Fin n, i.val < t ↔ a < properRows P i) ∧
        (∀ j : Fin n, b ≤ j.val → j.val + 1 = t → properCols P j ≤ a) ∧
        ∀ j : Fin n, ∀ hj : j.val + 1 < n, b ≤ j.val → j.val + 1 < t →
          properCols P j ≤ properRows P ⟨j.val + 1, hj⟩) ∧
      IsCut (properRows P') (properCols P') b' ∧
      (∀ j : Fin n', j.val < b' → a' < properCols P' j) ∧
      (∃ t', b' ≤ t' ∧ t' ≤ n' ∧ (∀ i : Fin n', i.val < t' ↔ a' < properRows P' i) ∧
        (∀ j : Fin n', b' ≤ j.val → j.val + 1 = t' → properCols P' j ≤ a') ∧
        ∀ j : Fin n', ∀ hj : j.val + 1 < n', b' ≤ j.val → j.val + 1 < t' →
          properCols P' j ≤ properRows P' ⟨j.val + 1, hj⟩) ∧
      cellSchur (lowerCells P' b') = cellSchur (lowerCells P b) ∧ n' - b' = n - b := by
  obtain ⟨b, t, hbt, htn, hb2, hb3, hb4, hb5, hb6, m, S, hn, hS, -, -, -, hSp, hSk, hG⟩ :=
    coface_P_block P a ha0 hne haN
  obtain ⟨b', t', hbt', htn', hb2', hb3', hb4', hb5', hb6', m', S', hn', hS', -, -, -, hSp', hSk',
    hG'⟩ := coface_P_block P' a' ha0' hne' haN'
  rw [hG, hG'] at h
  obtain ⟨h1, h2, -⟩ := child_equality_signed hS' hS hSk' hSk hSp' hSp _ _ h
  have hr := numRows_eq_of_cellSchur_eq hS' hS h1
  rw [numRows_cells, numRows_cells] at hr
  exact ⟨b, b', hb2, hb3, ⟨t, hbt, htn, hb4, hb5, hb6⟩, hb2', hb3', ⟨t', hbt', htn', hb4', hb5',
    hb6'⟩, h2, by omega⟩

end SkewRibbonRecognition
