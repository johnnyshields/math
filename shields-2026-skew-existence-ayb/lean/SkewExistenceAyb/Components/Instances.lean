/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Formulas
import SkewExistenceAyb.Components.HallPairing

/-!
# The determinant identity, a repeated constituent and the hooks

The determinant identity of the two diagrams of `subsec:coarse-descent`; the multiplicity two of
`S^{(3,2,1)}` in `S^{(4,3,2)/(2,1)}` (`sec:modules-descents`); and the hooks `(a+1,1^a)` with `a`
a power of two, whose number of standard tableaux is even but not divisible by four.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing MvPolynomial

/-! ### The determinant identity -/

/-- The profile of `(9,3,3,3,2)/(2,2,1)`. -/
def profileC : Profile 4 where
  r := ![7, 1, 2, 3, 2]
  g := ![0, 0, 1, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The profile of `(9,3,3,2,2)/(2,1,1)`. -/
def profileD : Profile 4 where
  r := ![7, 2, 2, 2, 2]
  g := ![0, 1, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem cellSchur_cellsC : cellSchur cellsC.toFinset = profileC.schur := by
  have : cellsC.toFinset = SkewGluing.translate (0, -4) profileC.cells := by decide
  rw [this, cellSchur_translate, cellSchur_cells]

theorem cellSchur_cellsD : cellSchur cellsD.toFinset = profileD.schur := by
  have : cellsD.toFinset = SkewGluing.translate (0, -4) profileD.cells := by decide
  rw [this, cellSchur_translate, cellSchur_cells]

/-- The matrix of binomial coefficients of the skew shape `λ/μ` with five rows. -/
def binomialMatrix (lam mu : Fin 5 → ℤ) (m : ℕ) : Matrix (Fin 5) (Fin 5) ℚ :=
  .of fun i j =>
    let k : ℤ := lam i - mu j - (i : ℕ) + (j : ℕ)
    if k < 0 then 0 else ((m + k.toNat - 1).choose k.toNat : ℚ)

theorem aeval_profile_schur (P : Profile 4) (lam mu : Fin 5 → ℤ) (m : ℕ)
    (h : ∀ i j : Fin 5, P.xi i - P.zeta j = lam i - mu j - (i : ℕ) + (j : ℕ)) :
    aeval (fun k : ℕ+ => (m.multichoose k : ℚ)) P.schur = (binomialMatrix lam mu m).det := by
  rw [Profile.schur, AlgHom.map_det]
  congr 1
  ext i j
  change aeval (fun k : ℕ+ => (m.multichoose k : ℚ)) (hh (P.xi i - P.zeta j)) = _
  unfold binomialMatrix
  rw [Matrix.of_apply, h]
  set k : ℤ := lam i - mu j - (i : ℕ) + (j : ℕ) with hk
  unfold hh
  change _ = if k < 0 then 0 else ((m + k.toNat - 1).choose k.toNat : ℚ)
  split_ifs with hneg
  · rw [map_zero]
  · rw [← Nat.multichoose_eq]
    unfold hPos
    split_ifs with hpos
    · exact (aeval_X _ _).trans rfl
    · rw [map_one, show k.toNat = 0 by omega, Nat.multichoose_zero_right, Nat.cast_one]

/-- The sum over the descent numbers of the two diagrams. -/
theorem sum_multichoose_descents {D : Diagram} {R : List Cell} (hD : IsSkew D) (hn : D.card = 15)
    (nd : R.Nodup) (hR : R.toFinset = D)
    (hdist : distribution numberWeight R = [0, 0, 0, 1680, 42420, 215460, 346794, 189504, 28812])
    (m : ℕ) :
    Nat.card (SSYT D m)
      = ∑ i ∈ range 9, [0, 0, 0, 1680, 42420, 215460, 346794, 189504, 28812].getD i 0
          * (m + 14 - i).choose 15 := by
  classical
  rw [card_SSYT_eq_sum_descents hD hn (by omega)]
  have bound : ∀ T : SYT D, (desSet T.1).card ∈ range 9 := by
    intro T
    by_contra h
    have pos : 0 < descentNumberCount D (desSet T.1).card := by
      unfold descentNumberCount
      have : Nonempty {T' : SYT D // (desSet T'.1).card = (desSet T.1).card} := ⟨⟨T, rfl⟩⟩
      exact Nat.card_pos
    rw [descentNumberCount_eq nd hR, hdist, List.getD_eq_default _ _ (by simpa using h)] at pos
    exact lt_irrefl _ pos
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range 9)
    (g := fun T : SYT D => (desSet T.1).card) fun T _ => bound T]
  refine sum_congr rfl fun i hi => ?_
  have cnt : #(univ.filter fun T : SYT D => (desSet T.1).card = i)
      = [0, 0, 0, 1680, 42420, 215460, 346794, 189504, 28812].getD i 0 := by
    rw [← hdist, ← descentNumberCount_eq nd hR, descentNumberCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [sum_congr rfl (g := fun _ => (m - i).multichoose 15) fun T hT => by
    rw [(mem_filter.1 hT).2], sum_const, cnt, smul_eq_mul]
  congr 1
  rw [Nat.multichoose_eq]
  rcases le_or_gt i m with h | h
  · rw [show m - i + 15 - 1 = m + 14 - i by omega]
  · have : i < 9 := mem_range.1 hi
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

/-- **The determinant identity** for `C = (9,3,3,3,2)/(2,2,1)` and `D = (9,3,3,2,2)/(2,1,1)`:
both determinants equal `∑_{i=3}^{8} a_i binom(m+14-i, 15)`. -/
theorem determinant_identity (m : ℕ) :
    (binomialMatrix ![9, 3, 3, 3, 2] ![2, 2, 1, 0, 0] m).det
        = ∑ i ∈ range 9, (([0, 0, 0, 1680, 42420, 215460, 346794, 189504, 28812].getD i 0 : ℕ) : ℚ)
            * ((m + 14 - i).choose 15 : ℚ)
      ∧ (binomialMatrix ![9, 3, 3, 2, 2] ![2, 1, 1, 0, 0] m).det
        = ∑ i ∈ range 9, (([0, 0, 0, 1680, 42420, 215460, 346794, 189504, 28812].getD i 0 : ℕ) : ℚ)
            * ((m + 14 - i).choose 15 : ℚ) := by
  have one : ∀ (P : Profile 4) (R : List Cell) (lam mu : Fin 5 → ℤ), R.Nodup →
      IsSkew R.toFinset → R.toFinset.card = 15 → cellSchur R.toFinset = P.schur →
      distribution numberWeight R = [0, 0, 0, 1680, 42420, 215460, 346794, 189504, 28812] →
      (∀ i j : Fin 5, P.xi i - P.zeta j = lam i - mu j - (i : ℕ) + (j : ℕ)) →
      (binomialMatrix lam mu m).det
        = ∑ i ∈ range 9,
          (([0, 0, 0, 1680, 42420, 215460, 346794, 189504, 28812].getD i 0 : ℕ) : ℚ)
            * ((m + 14 - i).choose 15 : ℚ) := by
    intro P R lam mu nd hs hn hschur hdist hxi
    rw [← aeval_profile_schur P lam mu m hxi, ← hschur, aeval_cellSchur_ones hs,
      sum_multichoose_descents hs hn nd rfl hdist, Nat.cast_sum]
    exact sum_congr rfl fun i _ => Nat.cast_mul _ _
  exact ⟨one profileC cellsC _ _ (by decide) (by decide) (by decide) cellSchur_cellsC
      second_example.1 (by decide),
    one profileD cellsD _ _ (by decide) (by decide) (by decide) cellSchur_cellsD
      second_example.2.1 (by decide)⟩

/-! ### A repeated constituent -/

/-- The content count as a count of tableaux whose descents are cuts. -/
theorem kostka_eq_distribution {D : Diagram} {R : List Cell} {m : ℕ} {γ : Fin m → ℕ}
    (hD : IsSkew D) (nd : R.Nodup) (hR : R.toFinset = D) (hγ : ∑ j, γ j = D.card)
    {S : Finset ℕ} (hc : cutSet γ = S) :
    kostka D γ = (distribution (fun i b => if b ∧ i ∉ S then 1 else 0) R).getD 0 0 := by
  classical
  rw [← card_syt_stat nd hR, kostka, Nat.card_congr (standardizationEquiv hD hγ), hc]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun T => ?_)
  rw [sum_eq_zero_iff]
  constructor
  · intro h i _
    refine ite_eq_right fun c => c.2 (h (by simpa using c.1))
  · intro h i hi
    have := h i (desSet_subset _ hi)
    by_contra hiS
    rw [ite_eq_left ⟨by simpa using hi, hiS⟩] at this
    exact one_ne_zero this

/-- The profile of the staircase `(3,2,1)`. -/
def profile321s : Profile 2 where
  r := ![3, 2, 1]
  g := ![1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- `(4,3,2)/(2,1)`. -/
def cells432 : List Cell := cellList [4, 3, 2] [2, 1]

/-- `s_{321} = h_{321} - h_{33} - h_{411} + h_{51}`. -/
theorem schur_staircase :
    profile321s.schur = hPos 3 * hPos 2 * hPos 1 - hPos 3 * hPos 3
      - hPos 4 * hPos 1 * hPos 1 + hPos 5 * hPos 1 := by
  have x0 : profile321s.xi 0 = 5 := by decide
  have x1 : profile321s.xi 1 = 3 := by decide
  have x2 : profile321s.xi 2 = 1 := by decide
  have z0 : profile321s.zeta 0 = 2 := by decide
  have z1 : profile321s.zeta 1 = 1 := by decide
  have z2 : profile321s.zeta 2 = 0 := by decide
  have e : ∀ k : ℕ, hh k = hPos k := hh_natCast
  have e1 : hh 1 = hPos 1 := e 1
  have e2 : hh 2 = hPos 2 := e 2
  have e3 : hh 3 = hPos 3 := e 3
  have e4 : hh 4 = hPos 4 := e 4
  have e5 : hh 5 = hPos 5 := e 5
  have m1 : hh (-1) = 0 := hh_of_neg (by decide)
  rw [Profile.schur, Matrix.det_fin_three]
  simp [x0, x1, x2, z0, z1, z2, e1, e2, e3, e4, e5, m1]

theorem cellSchur_line_three (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (n : ℕ)
    (hn : p + q + r = n) :
    cellSchur (lineDiagram n {p, p + q}) = hPos p * hPos q * hPos r := by
  subst hn
  have rk0 : ∀ l : ℕ, rk {p, p + q} l = if l < p then 0 else if l < p + q then 1 else 2 := by
    intro l
    unfold rk
    by_cases h1 : l < p
    · rw [ite_eq_left h1, card_eq_zero, filter_eq_empty_iff]
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · omega
      · rw [mem_singleton.1 hx]
        omega
    rw [ite_eq_right h1]
    by_cases h2 : l < p + q
    · rw [ite_eq_left h2]
      refine card_eq_one.2 ⟨p, ?_⟩
      ext x
      simp only [mem_filter, mem_insert, mem_singleton]
      omega
    · rw [ite_eq_right h2]
      refine card_eq_two.2 ⟨p, p + q, by omega, ?_⟩
      ext x
      simp only [mem_filter, mem_insert, mem_singleton]
      omega
  rw [cellSchur_lineDiagram]
  have val : ∀ k, #{l : Fin (p + q + r) | rk {p, p + q} l = k}
      = if k = 0 then p else if k = 1 then q else if k = 2 then r else 0 := by
    intro k
    have card : ∀ a b : ℕ, b ≤ p + q + r →
        (∀ l : Fin (p + q + r), rk {p, p + q} l = k ↔ a ≤ (l : ℕ) ∧ (l : ℕ) < b) →
        #{l : Fin (p + q + r) | rk {p, p + q} l = k} = b - a := by
      intro a b hb h
      rw [← Nat.card_Ico]
      refine card_bij (fun l _ => (l : ℕ)) (fun l hl => ?_) (fun a _ b _ e => Fin.ext e)
        fun j hj => ?_
      · rw [mem_filter, h] at hl
        exact mem_Ico.2 hl.2
      · rw [mem_Ico] at hj
        exact ⟨⟨j, by omega⟩, mem_filter.2 ⟨mem_univ _, (h _).2 hj⟩, rfl⟩
    split_ifs with h0 h1 h2
    · rw [card 0 p (by omega) fun l => by rw [rk0]; split_ifs <;> omega, Nat.sub_zero]
    · rw [card p (p + q) (by omega) fun l => by rw [rk0]; split_ifs <;> omega]
      omega
    · rw [card (p + q) (p + q + r) le_rfl fun l => by
        rw [rk0]
        have := l.2
        split_ifs <;> omega]
      omega
    · rw [card 0 0 (by omega) fun l => by rw [rk0]; split_ifs <;> omega]
  have len : ({p, p + q} : Finset ℕ).card = 2 := card_pair (by omega)
  simp only [val, len]
  rw [show p + q + r + 2 + 1 = 3 + (p + q + r) by omega, prod_range_add]
  simp [prod_range_succ, show ∀ x, 3 + x ≠ 0 from fun x => by omega,
    show ∀ x, 3 + x ≠ 1 from fun x => by omega, show ∀ x, 3 + x ≠ 2 from fun x => by omega,
    hPos_zero]

theorem cellSchur_line_two (p q n : ℕ) (hp : 0 < p) (hq : 0 < q) (hn : p + q = n) :
    cellSchur (lineDiagram n {p}) = hPos p * hPos q := by
  subst hn
  have rk0 : ∀ l : ℕ, rk {p} l = if l < p then 0 else 1 := by
    intro l
    unfold rk
    by_cases h : l < p
    · rw [ite_eq_left h, card_eq_zero, filter_eq_empty_iff]
      intro x hx
      rw [mem_singleton.1 hx]
      omega
    · rw [ite_eq_right h]
      refine card_eq_one.2 ⟨p, ?_⟩
      ext x
      simp only [mem_filter, mem_singleton]
      omega
  rw [cellSchur_lineDiagram]
  have val : ∀ k, #{l : Fin (p + q) | rk {p} l = k}
      = if k = 0 then p else if k = 1 then q else 0 := by
    intro k
    have card : ∀ a b : ℕ, b ≤ p + q →
        (∀ l : Fin (p + q), rk {p} l = k ↔ a ≤ (l : ℕ) ∧ (l : ℕ) < b) →
        #{l : Fin (p + q) | rk {p} l = k} = b - a := by
      intro a b hb h
      rw [← Nat.card_Ico]
      refine card_bij (fun l _ => (l : ℕ)) (fun l hl => ?_) (fun a _ b _ e => Fin.ext e)
        fun j hj => ?_
      · rw [mem_filter, h] at hl
        exact mem_Ico.2 hl.2
      · rw [mem_Ico] at hj
        exact ⟨⟨j, by omega⟩, mem_filter.2 ⟨mem_univ _, (h _).2 hj⟩, rfl⟩
    split_ifs with h0 h1
    · rw [card 0 p (by omega) fun l => by rw [rk0]; split_ifs <;> omega, Nat.sub_zero]
    · rw [card p (p + q) le_rfl fun l => by
        rw [rk0]
        have := l.2
        split_ifs <;> omega]
      omega
    · rw [card 0 0 (by omega) fun l => by rw [rk0]; split_ifs <;> omega]
  simp only [val, card_singleton]
  rw [show p + q + 1 + 1 = 2 + (p + q) by omega, prod_range_add]
  simp [prod_range_succ, show ∀ x, 2 + x ≠ 0 from fun x => by omega,
    show ∀ x, 2 + x ≠ 1 from fun x => by omega, hPos_zero]

/-- **The repeated constituent**: `S^{(3,2,1)}` has multiplicity two in `S^{(4,3,2)/(2,1)}`. -/
theorem lrCoeff_repeated :
    ∃ ν : (6 : ℕ).Partition, straight ν = SkewGluing.translate (0, -2) profile321s.cells
      ∧ lrCoeff cells432.toFinset 6 ν = 2 := by
  have anti : Antitone (![3, 2, 1, 0, 0, 0] : Fin 6 → ℕ) := by
    have h : ∀ i j : Fin 6, i ≤ j →
        (![3, 2, 1, 0, 0, 0] : Fin 6 → ℕ) j ≤ (![3, 2, 1, 0, 0, 0] : Fin 6 → ℕ) i := by decide
    exact fun i j hij => h i j hij
  obtain ⟨ν, hν⟩ := exists_partition_of_antitone (n := 6) anti (by decide)
  have h0 : part ν 0 = 3 := hν 0
  have h1 : part ν 1 = 2 := hν 1
  have h2 : part ν 2 = 1 := hν 2
  have h3 : ∀ i, 3 ≤ i → part ν i = 0 := by
    intro i hi
    have := part_antitone ν hi
    have e : part ν 3 = 0 := hν 3
    omega
  have shp : straight ν = SkewGluing.translate (0, -2) profile321s.cells := by
    have : straight ν = shape [3, 2, 1] [] := by
      unfold straight
      have : (range 6 ×ˢ range 6).filter (fun c => c.2 < part ν c.1)
          = (range 6 ×ˢ range 6).filter (fun c => c.2 < [3, 2, 1].getD c.1 0) := by
        refine filter_congr fun c _ => ?_
        have : part ν c.1 = [3, 2, 1].getD c.1 0 := by
          match h : c.1 with
          | 0 => exact h0
          | 1 => exact h1
          | 2 => exact h2
          | k + 3 => exact h3 _ (by omega)
        rw [this]
      rw [this]
      decide
    rw [this]
    decide
  refine ⟨ν, shp, ?_⟩
  have hs : cellSchur (straight ν) = profile321s.schur := by
    rw [shp, cellSchur_translate, cellSchur_cells]
  set D := cells432.toFinset with hD
  have Ds : IsSkew D := by decide
  have Dn : D.card = 6 := by decide
  -- the expansion of the staircase in disjoint rows
  have S321 : ({3, 5} : Finset ℕ) ⊆ Ico 1 6 := by decide
  have S33 : ({3} : Finset ℕ) ⊆ Ico 1 6 := by decide
  have S411 : ({4, 5} : Finset ℕ) ⊆ Ico 1 6 := by decide
  have S51 : ({5} : Finset ℕ) ⊆ Ico 1 6 := by decide
  have expand : cellSchur (straight ν) = cellSchur (lineDiagram 6 {3, 5})
      - cellSchur (lineDiagram 6 {3}) - cellSchur (lineDiagram 6 {4, 5})
      + cellSchur (lineDiagram 6 {5}) := by
    rw [hs, schur_staircase,
      show ({3, 5} : Finset ℕ) = {3, 3 + 2} from rfl,
      show ({4, 5} : Finset ℕ) = {4, 4 + 1} from rfl,
      cellSchur_line_three 3 2 1 (by omega) (by omega) (by omega) 6 rfl,
      cellSchur_line_two 3 3 6 (by omega) (by omega) rfl,
      cellSchur_line_three 4 1 1 (by omega) (by omega) (by omega) 6 rfl,
      cellSchur_line_two 5 1 6 (by omega) (by omega) rfl]
  have coeffs : ∀ μ, (lrCoeff (straight ν) 6 μ : ℚ)
      = lrCoeff (lineDiagram 6 {3, 5}) 6 μ - lrCoeff (lineDiagram 6 {3}) 6 μ
        - lrCoeff (lineDiagram 6 {4, 5}) 6 μ + lrCoeff (lineDiagram 6 {5}) 6 μ := by
    have li := Fintype.linearIndependent_iff.1 (linearIndependent_straight (n := 6))
      (fun μ => (lrCoeff (straight ν) 6 μ : ℚ)
        - (lrCoeff (lineDiagram 6 {3, 5}) 6 μ - lrCoeff (lineDiagram 6 {3}) 6 μ
          - lrCoeff (lineDiagram 6 {4, 5}) 6 μ + lrCoeff (lineDiagram 6 {5}) 6 μ))
      (by
        simp only [sub_smul, add_smul, sum_sub_distrib, sum_add_distrib]
        rw [← cellSchur_eq_sum_lrCoeff (isSkew_straight ν) (card_straight ν),
          ← cellSchur_eq_sum_lrCoeff (isSkew_lineDiagram _) (card_lineDiagram _),
          ← cellSchur_eq_sum_lrCoeff (isSkew_lineDiagram _) (card_lineDiagram _),
          ← cellSchur_eq_sum_lrCoeff (isSkew_lineDiagram _) (card_lineDiagram _),
          ← cellSchur_eq_sum_lrCoeff (isSkew_lineDiagram _) (card_lineDiagram _), expand,
          sub_self])
    exact fun μ => sub_eq_zero.1 (li μ)
  have self : ∀ μ, lrCoeff (straight ν) 6 μ = if ν = μ then 1 else 0 := by
    intro μ
    have h : Matrix.vecMul (Pi.single ν 1) (kostkaMatrix 6)
        = fun β => (kostka (straight ν) (comp β) : ℤ) := by
      rw [Matrix.single_one_vecMul]
      rfl
    have h' : lrCoeff (straight ν) 6 = Pi.single ν 1 := by
      unfold lrCoeff
      rw [← h, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv _ (by rw [det_kostkaMatrix]; exact isUnit_one), Matrix.vecMul_one]
    rw [h', Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have value : lrCoeff D 6 ν = hall 6 (lineDiagram 6 {3, 5}) D - hall 6 (lineDiagram 6 {3}) D
      - hall 6 (lineDiagram 6 {4, 5}) D + hall 6 (lineDiagram 6 {5}) D := by
    have e : lrCoeff D 6 ν = ∑ μ, lrCoeff (straight ν) 6 μ * lrCoeff D 6 μ := by
      simp only [self, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq univ ν, ite_eq_left (mem_univ _)]
    have z : ∀ μ, lrCoeff (straight ν) 6 μ
        = lrCoeff (lineDiagram 6 {3, 5}) 6 μ - lrCoeff (lineDiagram 6 {3}) 6 μ
          - lrCoeff (lineDiagram 6 {4, 5}) 6 μ + lrCoeff (lineDiagram 6 {5}) 6 μ := fun μ => by
      exact_mod_cast coeffs μ
    rw [e]
    unfold hall
    simp only [z, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  have K : ∀ (S : Finset ℕ), S ⊆ Ico 1 6 → ∀ {m : ℕ} (γ : Fin m → ℕ), ∑ j, γ j = 6 →
      cutSet γ = S → hall 6 (lineDiagram 6 S) D
        = (distribution (fun i b => if b ∧ i ∉ S then 1 else 0) cells432).getD 0 0 := by
    intro S hS m γ hγ hc
    rw [hall_line Ds Dn hS hγ hc,
      kostka_eq_distribution (R := cells432) Ds (by decide) hD.symm (hγ.trans Dn.symm) hc]
  rw [value, K _ S321 ![3, 2, 1] (by decide) (by decide), K _ S33 ![3, 3] (by decide) (by decide),
    K _ S411 ![4, 1, 1] (by decide) (by decide), K _ S51 ![5, 1] (by decide) (by decide)]
  decide +kernel

/-! ### The hooks -/

/-- The arm and the leg of a hook beyond its corner. -/
def twoChains (a b p q : ℕ) : List Cell :=
  (List.range' a p).map (fun j : ℕ => ((0 : ℤ), (j : ℤ)))
    ++ (List.range' b q).map (fun i : ℕ => ((i : ℤ), (0 : ℤ)))

theorem twoChains_nodup {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b) : (twoChains a b p q).Nodup := by
  refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
  · exact (List.nodup_range' (s := a) (n := p)).map fun x y h => by simpa using h
  · exact (List.nodup_range' (s := b) (n := q)).map fun x y h => by simpa using h
  · intro x hx y hy e
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_range'_1] at hj
    have := (Prod.ext_iff.1 e).2
    simp only at this
    omega

theorem length_twoChains (a b p q : ℕ) : (twoChains a b p q).length = p + q := by
  simp [twoChains]

theorem mem_twoChains {a b p q : ℕ} {x : Cell} :
    x ∈ twoChains a b p q ↔ (x.1 = 0 ∧ (a : ℤ) ≤ x.2 ∧ x.2 < a + p)
      ∨ (x.2 = 0 ∧ (b : ℤ) ≤ x.1 ∧ x.1 < b + q) := by
  unfold twoChains
  rw [List.mem_append, List.mem_map, List.mem_map]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range'_1] at hj
    exact ⟨rfl, by simp only; omega, by simp only; omega⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨x.2.toNat, List.mem_range'_1.2 (by omega), Prod.ext h0.symm (by simp only; omega)⟩
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range'_1] at hi
    exact ⟨rfl, by simp only; omega, by simp only; omega⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨x.1.toNat, List.mem_range'_1.2 (by omega), Prod.ext (by simp only; omega) h0.symm⟩

/-- The extensions of two incomparable chains are the shuffles. -/
theorem length_extensions_twoChains : ∀ (p q a b : ℕ), 0 < a → 0 < b →
    (extensions (p + q) (twoChains a b p q)).length = (p + q).choose p := by
  suffices H : ∀ k p q a b, p + q = k → 0 < a → 0 < b →
      (extensions k (twoChains a b p q)).length = k.choose p from
    fun p q a b => H _ p q a b rfl
  intro k
  induction k with
  | zero =>
    intro p q a b h _ _
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rfl
  | succ k ih =>
    intro p q a b h ha hb
    -- the minimal cells are the heads of the chains
    have arm : ∀ p', p = p' + 1 → ((0 : ℤ), (a : ℤ)) ∈ minimalCells (twoChains a b p q) := by
      intro p' hp
      refine mem_minimalCells.2 ⟨mem_twoChains.2 (.inl ⟨rfl, le_rfl, by simp only; omega⟩),
        fun y hy h1 h2 => ?_⟩
      rcases mem_twoChains.1 hy with ⟨y0, y1, -⟩ | ⟨y0, y1, -⟩
      · exact Prod.ext y0 (le_antisymm h2 y1)
      · simp only at h1
        omega
    have leg : ∀ q', q = q' + 1 → ((b : ℤ), (0 : ℤ)) ∈ minimalCells (twoChains a b p q) := by
      intro q' hq
      refine mem_minimalCells.2 ⟨mem_twoChains.2 (.inr ⟨rfl, le_rfl, by simp only; omega⟩),
        fun y hy h1 h2 => ?_⟩
      rcases mem_twoChains.1 hy with ⟨y0, y1, -⟩ | ⟨y0, y1, -⟩
      · simp only at h2
        omega
      · exact Prod.ext (le_antisymm h1 y1) y0
    have eraseArm : ∀ p', p = p' + 1 →
        (twoChains a b p q).erase ((0 : ℤ), (a : ℤ)) = twoChains (a + 1) b p' q := by
      intro p' hp
      subst hp
      unfold twoChains
      rw [List.range'_succ, List.map_cons, List.cons_append, List.erase_cons_head]
    have eraseLeg : ∀ q', q = q' + 1 →
        (twoChains a b p q).erase ((b : ℤ), (0 : ℤ)) = twoChains a (b + 1) p q' := by
      intro q' hq
      subst hq
      unfold twoChains
      rw [List.erase_append_right, List.range'_succ, List.map_cons, List.erase_cons_head]
      intro hmem
      obtain ⟨j, -, e⟩ := List.mem_map.1 hmem
      have := (Prod.ext_iff.1 e).1
      simp only at this
      omega
    have mins : ∀ x ∈ minimalCells (twoChains a b p q),
        (x = ((0 : ℤ), (a : ℤ)) ∧ 0 < p) ∨ (x = ((b : ℤ), (0 : ℤ)) ∧ 0 < q) := by
      intro x hx
      obtain ⟨m, least⟩ := mem_minimalCells.1 hx
      rcases mem_twoChains.1 m with ⟨x0, x1, x2⟩ | ⟨x0, x1, x2⟩
      · have hp : 0 < p := by omega
        refine .inl ⟨?_, hp⟩
        exact (least _ (mem_minimalCells.1 (arm (p - 1) (by omega))).1 (by simp only; omega)
          x1).symm
      · have hq : 0 < q := by omega
        refine .inr ⟨?_, hq⟩
        exact (least _ (mem_minimalCells.1 (leg (q - 1) (by omega))).1 x1
          (by simp only; omega)).symm
    have ndm : (minimalCells (twoChains a b p q)).Nodup := (twoChains_nodup ha hb).filter _
    rw [extensions, List.length_flatMap]
    simp only [List.length_map]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · have : (minimalCells (twoChains a b p q)).Perm [((b : ℤ), (0 : ℤ))] := by
        refine (List.perm_ext_iff_of_nodup ndm (List.nodup_singleton _)).2 fun x => ?_
        rw [List.mem_singleton]
        constructor
        · intro hx
          rcases mins x hx with ⟨-, h⟩ | ⟨h, -⟩
          · omega
          · exact h
        · rintro rfl
          exact leg (q - 1) (by omega)
      rw [(this.map _).sum_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        eraseLeg (q - 1) (by omega), ih p (q - 1) a (b + 1) (by omega) ha (by omega), hp,
        Nat.choose_zero_right, Nat.choose_zero_right]
    rcases Nat.eq_zero_or_pos q with hq | hq
    · have : (minimalCells (twoChains a b p q)).Perm [((0 : ℤ), (a : ℤ))] := by
        refine (List.perm_ext_iff_of_nodup ndm (List.nodup_singleton _)).2 fun x => ?_
        rw [List.mem_singleton]
        constructor
        · intro hx
          rcases mins x hx with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · omega
        · rintro rfl
          exact arm (p - 1) (by omega)
      rw [(this.map _).sum_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        eraseArm (p - 1) (by omega), ih (p - 1) q (a + 1) b (by omega) (by omega) hb,
        show k = p - 1 by omega, show p - 1 + 1 = p by omega, Nat.choose_self, Nat.choose_self]
    have two : (minimalCells (twoChains a b p q)).Perm
        [((0 : ℤ), (a : ℤ)), ((b : ℤ), (0 : ℤ))] := by
      refine (List.perm_ext_iff_of_nodup ndm ?_).2 fun x => ?_
      · refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
        rw [List.mem_singleton, Prod.ext_iff]
        rintro ⟨c, -⟩
        simp only at c
        omega
      rw [List.mem_cons, List.mem_singleton]
      constructor
      · intro hx
        rcases mins x hx with ⟨h, -⟩ | ⟨h, -⟩
        · exact .inl h
        · exact .inr h
      · rintro (rfl | rfl)
        · exact arm (p - 1) (by omega)
        · exact leg (q - 1) (by omega)
    rw [(two.map _).sum_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [eraseArm (p - 1) (by omega), eraseLeg (q - 1) (by omega),
      ih (p - 1) q (a + 1) b (by omega) (by omega) hb,
      ih p (q - 1) a (b + 1) (by omega) ha (by omega)]
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.choose_succ_succ]

/-- The hook `(a+1, 1^a)`. -/
def hookCells (a : ℕ) : List Cell := (0, 0) :: twoChains 1 1 a a

theorem hookCells_nodup (a : ℕ) : (hookCells a).Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, twoChains_nodup one_pos one_pos⟩
  rcases mem_twoChains.1 h with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp at h

/-- The hook has `binom(2a, a)` standard tableaux. -/
theorem card_SYT_hook (a : ℕ) : Nat.card (SYT (hookCells a).toFinset) = (2 * a).choose a := by
  have nd := hookCells_nodup a
  have h : Nat.card (SYT (hookCells a).toFinset)
      = (extensions (hookCells a).length (hookCells a)).length := by
    have := card_syt_eq_countP (D := (hookCells a).toFinset) nd rfl fun _ => true
    rw [List.countP_true] at this
    rw [← this]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl).symm
  have len : (hookCells a).length = (a + a) + 1 := by
    rw [hookCells, List.length_cons, length_twoChains]
  have corner : (minimalCells (hookCells a)).Perm [((0 : ℤ), (0 : ℤ))] := by
    refine (List.perm_ext_iff_of_nodup (nd.filter _) (List.nodup_singleton _)).2 fun x => ?_
    rw [List.mem_singleton]
    have nonneg : ∀ y ∈ hookCells a, 0 ≤ y.1 ∧ 0 ≤ y.2 := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨le_rfl, le_rfl⟩
      rcases mem_twoChains.1 hy with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;> omega
    constructor
    · intro hx
      obtain ⟨m, least⟩ := mem_minimalCells.1 hx
      have := nonneg x m
      exact (least (0, 0) List.mem_cons_self this.1 this.2).symm
    · rintro rfl
      refine mem_minimalCells.2 ⟨List.mem_cons_self, fun y hy h1 h2 => ?_⟩
      have := nonneg y hy
      exact Prod.ext (le_antisymm h1 this.1) (le_antisymm h2 this.2)
  rw [h, len, extensions, List.length_flatMap]
  simp only [List.length_map]
  rw [(corner.map _).sum_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  conv_lhs => rw [hookCells, List.erase_cons_head]
  rw [length_extensions_twoChains a a 1 1 one_pos one_pos, two_mul]

theorem transpose_hook (a : ℕ) :
    SkewGluing.transpose (hookCells a).toFinset = (hookCells a).toFinset := by
  have mem : ∀ x : Cell, x.swap ∈ hookCells a ↔ x ∈ hookCells a := by
    intro x
    simp only [hookCells, List.mem_cons, mem_twoChains, Prod.ext_iff, Prod.fst_swap,
      Prod.snd_swap]
    tauto
  ext x
  rw [transpose_mem_iff, List.mem_toFinset, List.mem_toFinset, mem]

/-- **The sign-invariant hooks**: for `a` a power of two the hook `(a+1, 1^a)` is sign-invariant
and its number of standard tableaux is divisible by two but not by four. -/
theorem sign_invariant_hook (j : ℕ) :
    cellSchur (hookCells (2 ^ j)).toFinset
        = cellSchur (SkewGluing.transpose (hookCells (2 ^ j)).toFinset)
      ∧ 2 ∣ Nat.card (SYT (hookCells (2 ^ j)).toFinset)
      ∧ ¬ 4 ∣ Nat.card (SYT (hookCells (2 ^ j)).toFinset) := by
  refine ⟨by rw [transpose_hook], ?_⟩
  rw [card_SYT_hook]
  set a := 2 ^ j with ha
  have digits : ∀ k : ℕ, (Nat.digits 2 (2 ^ k)).sum = 1 := by
    intro k
    have h := Nat.digits_base_pow_mul (b := 2) (k := k) (m := 1) one_lt_two one_pos
    rw [mul_one] at h
    rw [h]
    simp
  have v : padicValNat 2 ((2 * a).choose a) = 1 := by
    have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (k := a) (n := 2 * a)
      (by omega)
    rw [show 2 * a - a = a by omega, show 2 * a = 2 ^ (j + 1) by rw [ha, pow_succ]; ring,
      digits (j + 1), ha, digits j] at h
    rw [show 2 * a = 2 ^ (j + 1) by rw [ha, pow_succ]; ring, ha]
    simpa using h
  have pos : (2 * a).choose a ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨dvd_of_one_le_padicValNat (by omega), fun h => ?_⟩
  have := (padicValNat_dvd_iff_le (p := 2) (n := 2) pos).1 (by simpa using h)
  omega

end SkewExistenceAyb.Components
