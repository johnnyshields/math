/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapColumns

/-!
# The rank-one relation of the terminal spectrum (`a12terminal:spectrum`, converse half)

`IsBoardInverse H P I C` says that `P` is the embedded negative inverse of the board `(I, C)` of the
raw matrix `H`: `P` is supported on `C × I`, `H P = -1` on the inputs `I`, and `P H = -1` on the
outputs `C`.  For a baseline `T = (I, C)` with `w ∉ I` and the terminal row
`r = e_w^t + e_w^t H P_T`, every row replacement `D_i(T)` and every addition `A_c(T)` that is a
board satisfies `P_L = P_T + a r` with `a = P_L e_w` (`rowReplace_rank_one`,
`addition_rank_one`).  This is the Sherman-Morrison and Schur-complement computation and holds for
every raw matrix `H`.

The existence of the displayed boards (the invertibility of the weak minors) is a hypothesis.
With it, the baseline and boards give the simplex basis of `terminal_simplex_basis` with no further
condition (`terminal_simplex_basis_of_boards`).
-/

open scoped Matrix

namespace SkewRestorationBash

open Finset
open scoped Classical

variable {K : Type*} [Field K] {w : ℕ}

/-- `P` is the embedded negative inverse of the board `(I, C)` of the raw matrix `H`. -/
structure IsBoardInverse (H P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (I C : Finset (Fin (w + 1)))
    : Prop where
  supp : ∀ x y, P x y ≠ 0 → x ∈ C ∧ y ∈ I
  hp : ∀ i ∈ I, ∀ y ∈ I, ∑ c, H i c * P c y = -(if i = y then 1 else 0)
  ph : ∀ c ∈ C, ∀ c' ∈ C, ∑ y, P c y * H y c' = -(if c = c' then 1 else 0)

variable {H P : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {I C : Finset (Fin (w + 1))}

theorem IsBoardInverse.inFlags_eq (h : IsBoardInverse H P I C) : inFlags P = I := by
  ext y
  rw [mem_inFlags]
  constructor
  · rintro ⟨x, hx⟩; exact (h.supp x y hx).2
  · intro hy
    by_contra hn
    push Not at hn
    have := h.hp y hy y hy
    rw [Finset.sum_eq_zero fun c _ => by rw [hn c, mul_zero]] at this
    simp at this

theorem IsBoardInverse.outFlags_eq (h : IsBoardInverse H P I C) : outFlags P = C := by
  ext x
  rw [mem_outFlags]
  constructor
  · rintro ⟨y, hy⟩; exact (h.supp x y hy).1
  · intro hx
    by_contra hn
    push Not at hn
    have := h.ph x hx x hx
    rw [Finset.sum_eq_zero fun y _ => by rw [hn y, zero_mul]] at this
    simp at this

/-- A vector supported on the outputs is recovered from `H z` on the inputs: `z = -P (H z)`. -/
theorem IsBoardInverse.solve (h : IsBoardInverse H P I C) (z : Fin (w + 1) → K)
    (hz : ∀ x, z x ≠ 0 → x ∈ C) (x : Fin (w + 1)) :
    z x = -∑ i, P x i * (H *ᵥ z) i := by
  have hPI : ∀ i, i ∉ I → ∀ x, P x i = 0 := fun i hi x => by
    by_contra hne; exact hi (h.supp x i hne).2
  have hPC : x ∉ C → ∀ i, P x i = 0 := fun hx i => by
    by_contra hne; exact hx (h.supp x i hne).1
  by_cases hx : x ∈ C
  · have e1 : ∑ i, P x i * (H *ᵥ z) i = ∑ c, (∑ i, P x i * H i c) * z c := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have e2 : ∀ c, (∑ i, P x i * H i c) * z c = -(if x = c then z c else 0) := by
      intro c
      by_cases hc : c ∈ C
      · rw [h.ph x hx c hc]; split_ifs <;> simp
      · have : z c = 0 := by by_contra hne; exact hc (hz c hne)
        simp [this]
    rw [e1, Finset.sum_congr rfl fun c _ => e2 c]
    simp
  · have : z x = 0 := by by_contra hne; exact hx (hz x hne)
    rw [this, Finset.sum_eq_zero fun i _ => by rw [hPC hx i, zero_mul]]
    simp

/-- The terminal row `r = e_w^t + e_w^t H P_T`. -/
def terminalRow (H P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (y : Fin (w + 1)) : K :=
  (if y = Fin.last w then 1 else 0) + ∑ x, H (Fin.last w) x * P x y

theorem terminalRow_last (hP : IsBoardInverse H P I C) (hlast : Fin.last w ∉ I) :
    terminalRow H P (Fin.last w) = 1 := by
  unfold terminalRow
  have : ∀ x, P x (Fin.last w) = 0 := fun x => by
    by_contra hne; exact hlast (hP.supp x _ hne).2
  simp [this]

/-- **The row replacement satisfies the rank-one relation.** -/
theorem rowReplace_rank_one (hP : IsBoardInverse H P I C) (hlast : Fin.last w ∉ I)
    {i₀ : Fin (w + 1)} (hi₀ : i₀ ∈ I) {L : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hL : IsBoardInverse H L (insert (Fin.last w) (I.erase i₀)) C) (x y : Fin (w + 1)) :
    L x y = P x y + L x (Fin.last w) * terminalRow H P y := by
  set lw := Fin.last w with hlw
  have hne : lw ≠ i₀ := fun h => hlast (h ▸ hi₀)
  have hPcol : ∀ x, P x lw = 0 := fun x => by
    by_contra h; exact hlast (hP.supp x _ h).2
  have hPI : ∀ x i, P x i ≠ 0 → i ∈ I := fun x i h => (hP.supp x i h).2
  -- the input equations of `L` hold in every column
  have hLeq : ∀ y, ∀ i ∈ insert lw (I.erase i₀),
      (H *ᵥ fun x => L x y) i = -(if i = y then 1 else 0) := by
    intro y i hi
    by_cases hy : y ∈ insert lw (I.erase i₀)
    · exact hL.hp i hi y hy
    · have h0 : ∀ c, L c y = 0 := fun c => by
        by_contra h; exact hy (hL.supp c y h).2
      have hiy : i ≠ y := fun h => hy (h ▸ hi)
      simp only [Matrix.mulVec, dotProduct, h0, mul_zero, Finset.sum_const_zero, if_neg hiy,
        neg_zero]
  set μ : Fin (w + 1) → K := fun y => (H *ᵥ fun x => L x y) i₀ with hμ
  -- the shape of every column of `L`
  have hkey : ∀ x y, L x y = (if y ≠ i₀ then P x y else 0) - μ y * P x i₀ := by
    intro x y
    have hs := hP.solve (fun x => L x y) (fun x hx => (hL.supp x y hx).1) x
    rw [hs]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, P x i * (H *ᵥ fun x => L x y) i =
        ∑ i ∈ Finset.univ.erase i₀, P x i * (-(if i = y then (1 : K) else 0)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hP0 : P x i = 0
      · rw [hP0, zero_mul, zero_mul]
      · have hiI := hPI x i hP0
        have hi' : i ∈ insert lw (I.erase i₀) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hi, hiI⟩)
        rw [hLeq y i hi']
    rw [hrest]
    simp only [mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hy : y = i₀
    · subst hy; simp [hμ]; ring
    · simp [hy, hμ]; ring
  -- the terminal row equation fixes the multipliers
  set ρ : Fin (w + 1) → K := fun y => ∑ c, H lw c * P c y with hρ
  have hrow : ∀ y, (if y ≠ i₀ then ρ y else 0) - μ y * ρ i₀ = -(if lw = y then 1 else 0) := by
    intro y
    have h1 := hLeq y lw (Finset.mem_insert_self _ _)
    simp only [Matrix.mulVec, dotProduct] at h1
    have h2 : ∑ c, H lw c * L c y =
        (if y ≠ i₀ then ρ y else 0) - μ y * ρ i₀ := by
      simp only [hkey, mul_sub, Finset.sum_sub_distrib, hρ]
      congr 1
      · split_ifs <;> simp
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    rw [← h2, h1]
  have hρw : ρ lw = 0 := by simp [hρ, hPcol]
  have hmuw : μ lw * ρ i₀ = 1 := by
    have := hrow lw
    rw [if_pos hne, hρw, if_pos rfl] at this
    linear_combination -this
  have hρ0 : ρ i₀ ≠ 0 := fun h => by rw [h, mul_zero] at hmuw; exact zero_ne_one hmuw
  have hr : ∀ y, y ≠ i₀ → μ y * ρ i₀ = terminalRow H P y := by
    intro y hy
    have := hrow y
    rw [if_pos hy] at this
    unfold terminalRow
    have e : (if lw = y then (1 : K) else 0) = (if y = lw then 1 else 0) := by
      by_cases h : y = lw
      · simp [h]
      · simp [h, Ne.symm h]
    rw [e] at this
    linear_combination -this
  have hLw : ∀ x, L x lw = -(P x i₀ / ρ i₀) := by
    intro x
    rw [hkey x lw, if_pos hne, hPcol, mul_comm]
    have : μ lw = (ρ i₀)⁻¹ := eq_inv_of_mul_eq_one_left hmuw
    rw [this]; field_simp; ring
  by_cases hy : y = i₀
  · subst hy
    have h0 : L x y = 0 := by
      by_contra h
      have := (hL.supp x y h).2
      rcases Finset.mem_insert.mp this with h' | h'
      · exact hne h'.symm
      · exact (Finset.notMem_erase _ _) h'
    rw [h0, hLw]
    have : terminalRow H P y = ρ y := by
      unfold terminalRow; rw [if_neg hne.symm, zero_add]
    rw [this]
    field_simp
    ring
  · rw [hkey x y, if_pos hy, hLw, ← hr y hy]
    field_simp
    ring

/-- **The addition satisfies the rank-one relation.** -/
theorem addition_rank_one (hP : IsBoardInverse H P I C) (hlast : Fin.last w ∉ I)
    {c : Fin (w + 1)} {L : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hL : IsBoardInverse H L (insert (Fin.last w) I) (insert c C)) (x y : Fin (w + 1)) :
    L x y = P x y + L x (Fin.last w) * terminalRow H P y := by
  set lw := Fin.last w with hlw
  have hPcol : ∀ x, P x lw = 0 := fun x => by
    by_contra h; exact hlast (hP.supp x _ h).2
  have hLeq : ∀ y, ∀ i ∈ insert lw I, (H *ᵥ fun x => L x y) i = -(if i = y then 1 else 0) := by
    intro y i hi
    by_cases hy : y ∈ insert lw I
    · exact hL.hp i hi y hy
    · have h0 : ∀ c, L c y = 0 := fun c => by
        by_contra h; exact hy (hL.supp c y h).2
      have hiy : i ≠ y := fun h => hy (h ▸ hi)
      simp only [Matrix.mulVec, dotProduct, h0, mul_zero, Finset.sum_const_zero, if_neg hiy,
        neg_zero]
  set ν : Fin (w + 1) → K := fun y => L c y with hν
  set g : Fin (w + 1) → K := fun x => ∑ i, P x i * H i c with hg
  have hkey : ∀ x y, L x y = P x y + ν y * (g x + (if x = c then 1 else 0)) := by
    intro x y
    set z' : Fin (w + 1) → K := fun x => L x y - (if x = c then L c y else 0) with hz'
    have hz'C : ∀ x, z' x ≠ 0 → x ∈ C := by
      intro x hx
      by_cases hxc : x = c
      · exfalso; apply hx; simp [hz', hxc]
      · have : L x y ≠ 0 := fun h => hx (by simp [hz', hxc, h])
        have := (hL.supp x y this).1
        rcases Finset.mem_insert.mp this with h | h
        · exact absurd h hxc
        · exact h
    have hs := hP.solve z' hz'C x
    have hH : ∀ i, (H *ᵥ z') i = (H *ᵥ fun x => L x y) i - ν y * H i c := by
      intro i
      simp only [Matrix.mulVec, dotProduct, hz', mul_sub, Finset.sum_sub_distrib]
      congr 1
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hν]
      ring
    have hsum : ∑ i, P x i * (H *ᵥ z') i = -P x y - ν y * g x := by
      have : ∀ i, P x i * (H *ᵥ z') i =
          P x i * (-(if i = y then 1 else 0)) - ν y * (P x i * H i c) := by
        intro i
        by_cases hP0 : P x i = 0
        · rw [hP0]; ring
        · have hiI := (hP.supp x i hP0).2
          rw [hH, hLeq y i (Finset.mem_insert_of_mem hiI)]
          ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hg]
    rw [hsum] at hs
    have e : z' x = L x y - (if x = c then ν y else 0) := rfl
    have : L x y = z' x + (if x = c then ν y else 0) := by rw [e]; ring
    rw [this, hs]
    split_ifs <;> ring
  set ρ : Fin (w + 1) → K := fun y => ∑ c', H lw c' * P c' y with hρ
  set s : K := (∑ x, H lw x * g x) + H lw c with hs
  have hrow : ∀ y, ρ y + ν y * s = -(if lw = y then 1 else 0) := by
    intro y
    have h1 := hLeq y lw (Finset.mem_insert_self _ _)
    simp only [Matrix.mulVec, dotProduct] at h1
    have h2 : ∑ c', H lw c' * L c' y = ρ y + ν y * s := by
      have hx : ∀ x', H lw x' * L x' y = H lw x' * P x' y + ν y * (H lw x' * g x') +
          ν y * (H lw x' * (if x' = c then 1 else 0)) := fun x' => by rw [hkey x' y]; ring
      rw [Finset.sum_congr rfl fun x' _ => hx x', Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [hρ, hs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      ring
    rw [← h2, h1]
  have hρw : ρ lw = 0 := by simp [hρ, hPcol]
  have hνw : ν lw * s = -1 := by
    have := hrow lw
    rw [hρw, if_pos rfl] at this
    linear_combination this
  have hs0 : s ≠ 0 := fun h => by rw [h, mul_zero] at hνw; exact absurd hνw (by simp)
  have hνy : ∀ y, ν y * s = -terminalRow H P y := by
    intro y
    have := hrow y
    unfold terminalRow
    have e : (if lw = y then (1 : K) else 0) = (if y = lw then 1 else 0) := by
      by_cases h : y = lw
      · simp [h]
      · simp [h, Ne.symm h]
    rw [e] at this
    linear_combination this
  have hLw : ∀ x, L x lw = ν lw * (g x + (if x = c then 1 else 0)) := by
    intro x; rw [hkey x lw, hPcol, zero_add]
  rw [hkey x y, hLw x]
  have hνlw : ν lw = -1 / s := by field_simp; linear_combination hνw
  have hνy' : ν y = -terminalRow H P y / s := by field_simp; linear_combination hνy y
  rw [hνlw, hνy']
  field_simp

/-- The nonzero columns of a board inverse are linearly independent. -/
theorem IsBoardInverse.columns_independent (h : IsBoardInverse H P I C) :
    LinearIndependent K (fun i : ↥(inFlags P) => fun x => P x i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i'
  have hx : ∀ x, ∑ i : ↥(inFlags P), g i * P x i.1 = 0 := fun x => by
    simpa [Finset.sum_apply] using congrFun hg x
  have hI : ∀ i : ↥(inFlags P), i.1 ∈ I := fun i => h.inFlags_eq ▸ i.2
  have e : ∑ x, H i'.1 x * (∑ i : ↥(inFlags P), g i * P x i.1) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hx x, mul_zero]
  have e2 : ∑ x, H i'.1 x * (∑ i : ↥(inFlags P), g i * P x i.1) =
      ∑ i : ↥(inFlags P), g i * ∑ x, H i'.1 x * P x i.1 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  rw [e2] at e
  have e3 : ∀ i : ↥(inFlags P), ∑ x, H i'.1 x * P x i.1 = -(if i' = i then 1 else 0) := by
    intro i
    have := h.hp i'.1 (hI i') i.1 (hI i)
    rw [this]
    by_cases hii : i' = i
    · simp [hii]
    · have : ¬ i'.1 = i.1 := fun h' => hii (Subtype.ext h')
      simp [hii, this]
  rw [Finset.sum_congr rfl fun i _ => by rw [e3 i]] at e
  simpa using e

/-- **The simplex basis from the boards** (`a14renewal:simplex`).  For a baseline `T = (I, C)` of a
raw matrix `H` with `w ∉ I` and `|I| = |C|`, and any boards `D_i(T)`, `A_c(T)` of the terminal
spectrum, the columns `a_L = P_L e_w` of the row replacements and additions form a basis of
`K^{w+1}`.  The rank-one relation and the linear independence of the baseline columns are
derived, not assumed. -/
theorem terminal_simplex_basis_of_boards (H P : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hP : IsBoardInverse H P (inFlags P) (outFlags P)) (hlast : Fin.last w ∉ inFlags P)
    (hTsq : (inFlags P).card = (outFlags P).card)
    (LD : ↥(inFlags P) → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hLD : ∀ i, IsBoardInverse H (LD i) (insert (Fin.last w) ((inFlags P).erase i.1))
      (outFlags P))
    (LA : ↥(outFlags P)ᶜ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hLA : ∀ c, IsBoardInverse H (LA c) (insert (Fin.last w) (inFlags P))
      (insert c.1 (outFlags P))) :
    LinearIndependent K
        (Sum.elim (fun i x => LD i x (Fin.last w)) (fun c x => LA c x (Fin.last w))) ∧
      Fintype.card (↥(inFlags P) ⊕ ↥(outFlags P)ᶜ) = w + 1 ∧
      Submodule.span K (Set.range
        (Sum.elim (fun i x => LD i x (Fin.last w)) (fun c x => LA c x (Fin.last w)))) = ⊤ :=
  terminal_simplex_basis P (terminalRow H P) (terminalRow_last hP hlast) hlast hTsq
    hP.columns_independent (fun i x => LD i x (Fin.last w)) LD
    (fun i x y => rowReplace_rank_one hP hlast (by simpa using i.2) (hLD i) x y)
    (fun i => (hLD i).inFlags_eq) (fun i => (hLD i).outFlags_eq)
    (fun c x => LA c x (Fin.last w)) LA
    (fun c x y => addition_rank_one hP hlast (hLA c) x y)
    (fun c => (hLA c).outFlags_eq)

end SkewRestorationBash
