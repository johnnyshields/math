/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleDodgsonGeneral
import SkewRestorationBash.Exit.SingleLocalCentral

/-!
# Actual condensation

For a corner matrix whose rows are read off a sequence `ρ` and columns off a sequence `γ`, the
Desnanot--Jacobi identity at rows `x_b, N` and columns `0, y_a` reads `s_P s_Q = κ_Y s_H + f s_Z`
once the five minors are split along a positive proper block.  Minors are written as determinants
of index selections `S`, `T` of the two sequences, so a block of a minor is again such a
determinant, and the blocks of different minors are compared by comparing selections.
-/

namespace SkewRestorationBash

namespace PeriodBand

open Matrix

section Condensation

variable {R : Type*} [CommRing R]

theorem succAbove_val' {n : ℕ} (i : Fin (n + 1)) (p : Fin n) :
    (i.succAbove p).val = if p.val < i.val then p.val else p.val + 1 := by
  by_cases h : Fin.castSucc p < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    have := Fin.lt_def.mp h
    simp at this ⊢
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
    have := not_lt.mp h
    have h2 := Fin.le_def.mp this
    simp at h2 ⊢
    omega

/-- The determinant of the minor of the matrix `h(ρ_s - γ_t)` on the index selections `S`, `T`. -/
def DD (h : ℤ → R) (ρ γ : ℕ → ℤ) (S T : ℕ → ℕ) (n : ℕ) : R :=
  (rawMatrix h (fun k : Fin n => ρ (S k)) (fun k : Fin n => γ (T k))).det

theorem DD_congr (h : ℤ → R) (ρ γ : ℕ → ℤ) {S S' T T' : ℕ → ℕ} {n : ℕ}
    (hS : ∀ k < n, S k = S' k) (hT : ∀ k < n, T k = T' k) :
    DD h ρ γ S T n = DD h ρ γ S' T' n := by
  unfold DD
  have e1 : (fun k : Fin n => ρ (S k)) = fun k : Fin n => ρ (S' k) :=
    funext fun k => by rw [hS k k.isLt]
  have e2 : (fun k : Fin n => γ (T k)) = fun k : Fin n => γ (T' k) :=
    funext fun k => by rw [hT k k.isLt]
  rw [e1, e2]

theorem DD_split (h : ℤ → R) (ρ γ : ℕ → ℤ) (S T : ℕ → ℕ) (p q : ℕ)
    (hz : ∀ i j : ℕ, i < p → p ≤ j → j < p + q → h (ρ (S i) - γ (T j)) = 0) :
    DD h ρ γ S T (p + q) =
      DD h ρ γ S T p * DD h ρ γ (fun k => S (p + k)) (fun k => T (p + k)) q := by
  unfold DD
  have e1 : (fun k : Fin (p + q) => ρ (S k)) =
      Fin.append (fun i : Fin p => ρ (S i)) (fun i : Fin q => ρ (S (p + i))) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp
  have e2 : (fun k : Fin (p + q) => γ (T k)) =
      Fin.append (fun i : Fin p => γ (T i)) (fun i : Fin q => γ (T (p + i))) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp
  rw [e1, e2]
  exact det_rawMatrix_append h _ _ _ _
    (fun i j => hz i (p + j) i.isLt (by omega) (by have := j.isLt; omega))

theorem minor_eq (h : ℤ → R) (ρ γ : ℕ → ℤ) {K p : ℕ} (f g : Fin p → Fin K) (S T : ℕ → ℕ)
    (hf : ∀ k : Fin p, (f k).val = S k.val) (hg : ∀ k : Fin p, (g k).val = T k.val) :
    ((rawMatrix h (fun k : Fin K => ρ k) (fun k : Fin K => γ k)).submatrix f g).det =
      DD h ρ γ S T p := by
  unfold DD
  congr 1
  ext a b
  simp [rawMatrix, hf, hg]

/-- Actual condensation.  The corner matrix has `u + q + w + 2` rows read from `ρ` and columns
read from `γ`; the positive proper block occupies the `q + 1` rows `x_a, ..., x_b` and the columns
`y_a, ..., y_b`, with `u` rows before it and `w` after it. -/
theorem condensation_core [IsDomain R] (h : ℤ → R) (ρ γ : ℕ → ℤ) (u q w : ℕ)
    (hz1 : ∀ i j, i < u → u + 1 ≤ j → j < u + q + w + 2 → h (ρ i - γ j) = 0)
    (hz2 : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + w + 2 → h (ρ i - γ j) = 0)
    (hL : DD h ρ γ (fun k => k) (fun k => k + 1) u *
      DD h ρ γ (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) w ≠ 0) :
    DD h ρ γ (fun k => k) (fun k => k) (u + q + w + 2) *
        DD h ρ γ (fun k => k + u) (fun k => k + (u + 2)) q =
      DD h ρ γ (fun k => k) (fun k => if k < u + 1 then k else k + 1) (u + q + 1) *
          DD h ρ γ (fun k => if k < q then k + u else k + u + 1) (fun k => k + u + 1)
            (q + w + 1) -
        DD h ρ γ (fun k => k + u) (fun k => k + (u + 1)) (q + 1) *
          DD h ρ γ (fun k => if k < u + q then k else k + 1)
            (fun k => if k < u + 1 then k else k + 1) (u + q + w + 1) := by
  set A := rawMatrix h (fun k : Fin (u + q + w + 2) => ρ k) (fun k : Fin (u + q + w + 2) => γ k)
    with hA
  have hiv : u + q < u + q + w + 1 + 1 := by omega
  have hlv : u + 1 < u + q + w + 1 + 1 := by omega
  set i : Fin (u + q + w + 2) := ⟨u + q, by omega⟩ with hi_def
  set l : Fin (u + q + w + 2) := ⟨u + 1, by omega⟩ with hl_def
  have hi : i ≠ Fin.last (u + q + w + 1) := by
    intro e; have := congrArg Fin.val e; simp [hi_def] at this; omega
  have hl : l ≠ 0 := by
    intro e; have := congrArg Fin.val e; simp [hl_def] at this
  have hlp : ((l.pred hl : Fin (u + q + w + 1)) : ℕ) = u := by
    simp [hl_def]
  have key := dodgson_general A i hi l hl
  -- the five minors
  have n0 : A.det = DD h ρ γ (fun k => k) (fun k => k) (u + q + w + 2) := rfl
  have n1 : (A.submatrix (fun a : Fin (u + q + w) => i.succAbove a.castSucc)
        (fun b : Fin (u + q + w) => ((l.pred hl).succAbove b).succ)).det =
      DD h ρ γ (fun k => if k < u + q then k else k + 1)
        (fun k => if k < u then k + 1 else k + 2) (u + q + w) := by
    refine minor_eq h ρ γ _ _ _ _ (fun k => ?_) (fun k => ?_)
    · rw [succAbove_val']; simp [hi_def]
    · rw [Fin.val_succ, succAbove_val', hlp]; split_ifs <;> omega
  have n2 : (A.submatrix (fun a : Fin (u + q + w + 1) => i.succAbove a) Fin.succ).det =
      DD h ρ γ (fun k => if k < u + q then k else k + 1) (fun k => k + 1) (u + q + w + 1) := by
    refine minor_eq h ρ γ _ _ _ _ (fun k => ?_) (fun k => ?_)
    · rw [succAbove_val']
    · simp
  have n3 : (A.submatrix Fin.castSucc (fun b : Fin (u + q + w + 1) => l.succAbove b)).det =
      DD h ρ γ (fun k => k) (fun k => if k < u + 1 then k else k + 1) (u + q + w + 1) := by
    refine minor_eq h ρ γ _ _ _ _ (fun k => ?_) (fun k => ?_)
    · simp
    · rw [succAbove_val']
  have n4 : (A.submatrix (fun a : Fin (u + q + w + 1) => i.succAbove a)
        (fun b : Fin (u + q + w + 1) => l.succAbove b)).det =
      DD h ρ γ (fun k => if k < u + q then k else k + 1)
        (fun k => if k < u + 1 then k else k + 1) (u + q + w + 1) := by
    refine minor_eq h ρ γ _ _ _ _ (fun k => ?_) (fun k => ?_)
    · rw [succAbove_val']
    · rw [succAbove_val']
  have n5 : (A.submatrix Fin.castSucc Fin.succ).det =
      DD h ρ γ (fun k => k) (fun k => k + 1) (u + q + w + 1) := by
    refine minor_eq h ρ γ _ _ _ _ (fun k => ?_) (fun k => ?_)
    · simp
    · simp
  rw [n0, n1, n2, n3, n4, n5] at key
  have hd : DD h ρ γ (fun k => if k < u + q then k else k + 1)
        (fun k => if k < u then k + 1 else k + 2) (u + q + w) =
      DD h ρ γ (fun k => k) (fun k => k + 1) u *
        DD h ρ γ (fun k => k + u) (fun k => k + (u + 2)) q *
        DD h ρ γ (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) w := by
    rw [show u + q + w = u + (q + w) by omega, DD_split _ _ _ _ _ u (q + w) (by
      intro a b ha hb hb'
      beta_reduce
      have hh := hz1 a (b + 2) ha (by omega) (by omega)
      (try split_ifs) <;> first | omega | exact hh),
      DD_split _ _ _ _ _ q w (by
      intro a b ha hb hb'
      beta_reduce
      have hh := hz2 (u + a) (u + b + 2) (by omega) (by omega) (by omega)
      (try split_ifs) <;> first | omega | exact hh), mul_assoc]
    congr 1
    · exact DD_congr _ _ _ (fun k hk => by (try split_ifs) <;> omega)
        (fun k hk => by (try split_ifs) <;> omega)
    · congr 1
      · exact DD_congr _ _ _ (fun k hk => by (try split_ifs) <;> omega)
          (fun k hk => by (try split_ifs) <;> omega)
      · exact DD_congr _ _ _ (fun k hk => by (try split_ifs) <;> omega)
          (fun k hk => by (try split_ifs) <;> omega)
  have h2 : DD h ρ γ (fun k => if k < u + q then k else k + 1) (fun k => k + 1)
        (u + q + w + 1) =
      DD h ρ γ (fun k => k) (fun k => k + 1) u *
        DD h ρ γ (fun k => if k < q then k + u else k + u + 1) (fun k => k + u + 1)
          (q + w + 1) := by
    rw [show u + q + w + 1 = u + (q + w + 1) by omega, DD_split _ _ _ _ _ u (q + w + 1) (by
      intro a b ha hb hb'
      beta_reduce
      have hh := hz1 a (b + 1) ha (by omega) (by omega)
      (try split_ifs) <;> first | omega | exact hh)]
    congr 1
    · exact DD_congr _ _ _ (fun k hk => by (try split_ifs) <;> omega)
        (fun k hk => rfl)
    · exact DD_congr _ _ _ (fun k hk => by (try split_ifs) <;> omega)
        (fun k hk => by omega)
  have h3 : DD h ρ γ (fun k => k) (fun k => if k < u + 1 then k else k + 1) (u + q + w + 1) =
      DD h ρ γ (fun k => k) (fun k => if k < u + 1 then k else k + 1) (u + q + 1) *
        DD h ρ γ (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) w := by
    rw [show u + q + w + 1 = (u + q + 1) + w by omega, DD_split _ _ _ _ _ (u + q + 1) w (by
      intro a b ha hb hb'
      beta_reduce
      have hh := hz2 a (b + 1) ha (by omega) (by omega)
      (try split_ifs) <;> first | omega | exact hh)]
    congr 1
    exact DD_congr _ _ _ (fun k hk => by omega)
      (fun k hk => by (try split_ifs) <;> omega)
  have h5 : DD h ρ γ (fun k => k) (fun k => k + 1) (u + q + w + 1) =
      DD h ρ γ (fun k => k) (fun k => k + 1) u *
        DD h ρ γ (fun k => k + u) (fun k => k + (u + 1)) (q + 1) *
        DD h ρ γ (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) w := by
    rw [show u + q + w + 1 = u + ((q + 1) + w) by omega, DD_split _ _ _ _ _ u ((q + 1) + w) (by
      intro a b ha hb hb'
      exact hz1 a (b + 1) ha (by omega) (by omega)),
      DD_split _ _ _ _ _ (q + 1) w (by
      intro a b ha hb hb'
      exact hz2 (u + a) (u + b + 1) (by omega) (by omega) (by omega)), mul_assoc]
    congr 1
    congr 1
    · exact DD_congr _ _ _ (fun k hk => by omega) (fun k hk => by omega)
    · exact DD_congr _ _ _ (fun k hk => by omega) (fun k hk => by omega)
  rw [hd, h2, h3, h5] at key
  refine mul_left_cancel₀ hL ?_
  linear_combination key

/-- Extension of a finite list to a sequence on `ℕ`, by `0` past the end. -/
def extList {n : ℕ} (r : Fin n → ℤ) : ℕ → ℤ := fun k => if hk : k < n then r ⟨k, hk⟩ else 0

theorem DD_extList (h : ℤ → R) {n : ℕ} (r c : Fin n → ℤ) :
    DD h (extList r) (extList c) (fun k => k) (fun k => k) n = (rawMatrix h r c).det := by
  unfold DD
  congr 2 <;> funext k <;> simp [extList, k.isLt]

/-- Actual condensation from the boundary inequalities of the paper: the rows before the block lie
strictly below the columns after the block, and the rows through the block lie strictly below the
columns after it. -/
theorem condensation_board [IsDomain R] (h : ℤ → R) (hneg : ∀ d < 0, h d = 0) (ρ γ : ℕ → ℤ)
    (u q w : ℕ)
    (hb1 : ∀ i j, i < u → u + 1 ≤ j → j < u + q + w + 2 → ρ i < γ j)
    (hb2 : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + w + 2 → ρ i < γ j)
    (hL : DD h ρ γ (fun k => k) (fun k => k + 1) u *
      DD h ρ γ (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) w ≠ 0) :
    DD h ρ γ (fun k => k) (fun k => k) (u + q + w + 2) *
        DD h ρ γ (fun k => k + u) (fun k => k + (u + 2)) q =
      DD h ρ γ (fun k => k) (fun k => if k < u + 1 then k else k + 1) (u + q + 1) *
          DD h ρ γ (fun k => if k < q then k + u else k + u + 1) (fun k => k + u + 1)
            (q + w + 1) -
        DD h ρ γ (fun k => k + u) (fun k => k + (u + 1)) (q + 1) *
          DD h ρ γ (fun k => if k < u + q then k else k + 1)
            (fun k => if k < u + 1 then k else k + 1) (u + q + w + 1) :=
  condensation_core h ρ γ u q w
    (fun i j hi hj hj' => hneg _ (by have := hb1 i j hi hj hj'; omega))
    (fun i j hi hj hj' => hneg _ (by have := hb2 i j hi hj hj'; omega)) hL

/-- The corner determinant is the product of the blocks before, through and after the block. -/
theorem corner_three_blocks (h : ℤ → R) (ρ γ : ℕ → ℤ) (u q w : ℕ)
    (hz1 : ∀ i j, i < u → u + 1 ≤ j → j < u + q + w + 2 → h (ρ i - γ j) = 0)
    (hz2 : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + w + 2 → h (ρ i - γ j) = 0) :
    DD h ρ γ (fun k => k) (fun k => k + 1) (u + q + w + 1) =
      DD h ρ γ (fun k => k) (fun k => k + 1) u *
        DD h ρ γ (fun k => k + u) (fun k => k + (u + 1)) (q + 1) *
        DD h ρ γ (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) w := by
  rw [show u + q + w + 1 = u + ((q + 1) + w) by omega, DD_split _ _ _ _ _ u ((q + 1) + w) (by
    intro a b ha hb hb'
    exact hz1 a (b + 1) ha (by omega) (by omega)),
    DD_split _ _ _ _ _ (q + 1) w (by
    intro a b ha hb hb'
    exact hz2 (u + a) (u + b + 1) (by omega) (by omega) (by omega)), mul_assoc]
  congr 1
  congr 1
  · exact DD_congr _ _ _ (fun k hk => by omega) (fun k hk => by omega)
  · exact DD_congr _ _ _ (fun k hk => by omega) (fun k hk => by omega)

/-- The cleared residue of the response in the context `K = U ⋆ Y ⋆ W`: the cleared response is
`ε s_{K⋆B} / (u κ_W s_B)`, and complete condensation at the block `Y` of whole `g` gives
`κ_Y s_{K⋆B} ≡ s_P s_{Q⋆B}` modulo `g`.  The residue is then the prefactor times
`s̄_{Q⋆B} / s̄_B`. -/
theorem cleared_residue_formula {F : Type*} [Field F] (bar : R →+* F) {g : R}
    (hker : ∀ x, bar x = 0 ↔ g ∣ x) (ε : F) {sH sB sP sQB κY u κW sZ : R}
    (hDJ : κY * sH = sP * sQB - g * sZ)
    (hκY : ¬ g ∣ κY) (hu : ¬ g ∣ u) (hκW : ¬ g ∣ κW) (hB : ¬ g ∣ sB) :
    ε * bar sH / (bar (u * κW) * bar sB) =
      ε * bar sP / bar (κY * u * κW) * (bar sQB / bar sB) := by
  have h1 : bar κY ≠ 0 := fun e => hκY ((hker _).mp e)
  have h2 : bar u ≠ 0 := fun e => hu ((hker _).mp e)
  have h3 : bar κW ≠ 0 := fun e => hκW ((hker _).mp e)
  have h4 : bar sB ≠ 0 := fun e => hB ((hker _).mp e)
  have hg : bar (g * sZ) = 0 := (hker _).mpr (dvd_mul_right _ _)
  have e := congrArg bar hDJ
  rw [map_sub, hg, sub_zero, map_mul, map_mul] at e
  simp only [map_mul]
  field_simp
  linear_combination ε * e

/-- The pole order of the cleared response: `g^m Ψ = ε s_{K⋆B} / (u κ_W s_B)` when
`κ_K = g^{m-1} u · g · κ_W`. -/
theorem cleared_response_eq {L : Type*} [Field L] {g κU κK u κW a b : L} (ε : L) (m : ℕ)
    (hg : g ≠ 0) (hκU : κU = g ^ m * u) (hκK : κK = κU * g * κW)
    (hu : u ≠ 0) (hκW : κW ≠ 0) (hb : b ≠ 0) :
    g ^ (m + 1) * (ε * a / (κK * b)) = ε * a / (u * κW * b) := by
  rw [hκK, hκU]
  field_simp
  ring

end Condensation

end PeriodBand

end SkewRestorationBash
