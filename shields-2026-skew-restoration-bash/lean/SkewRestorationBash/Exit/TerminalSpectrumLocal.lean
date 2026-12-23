/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalConverse
import SkewRestorationBash.Exit.TerminalSpectrumExtraction
import SkewRestorationBash.Exit.TerminalLocalInput

/-!
# The local algebra of the terminal spectrum (`a12terminal:spectrum`)

For a board inverse `P` of the raw matrix `H` on inputs `I` and outputs `C`, a vector `y` vanishing
off `C` that solves the retained row equations `V_i + Σ_j H_{ij} y_j = 0` on `I` is `y = P V`, over
any commutative ring receiving the scalars.  With the effective input `V` unit lower triangular in
the selected raws, a divisibility `F ∣ y_L - y_T` by a nonzero scalar multiple `F` of the terminal
residual `r V` gives `P_L = P_T + a r` (`a12terminal:rank-one`), and conversely every board whose
inverse is a rank-one update of `P_T` by `r` solves the retained rows with a solution congruent
to `y_T` modulo `F`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open MvPolynomial Finset

section Local

variable {K : Type*} [Field K] {w : ℕ}

/-- **The block solve over any ring receiving the scalars.** -/
theorem IsBoardInverse.solve_ring {S : Type*} [CommRing S] (c : K →+* S)
    {H P : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {I C : Finset (Fin (w + 1))}
    (h : IsBoardInverse H P I C) (V y : Fin (w + 1) → S) (hy : ∀ x, x ∉ C → y x = 0)
    (hrow : ∀ i ∈ I, V i + ∑ j, c (H i j) * y j = 0) (x : Fin (w + 1)) :
    y x = ∑ j, c (P x j) * V j := by
  classical
  have hPI : ∀ i, i ∉ I → ∀ x, P x i = 0 := fun i hi x => by
    by_contra hne; exact hi (h.supp x i hne).2
  have hPC : x ∉ C → ∀ i, P x i = 0 := fun hx i => by
    by_contra hne; exact hx (h.supp x i hne).1
  by_cases hx : x ∈ C
  · have e1 : ∑ i, c (P x i) * ∑ j, c (H i j) * y j = ∑ j, c (∑ i, P x i * H i j) * y j := by
      simp only [Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have e2 : ∀ j, c (∑ i, P x i * H i j) * y j = -(if x = j then y j else 0) := by
      intro j
      by_cases hj : j ∈ C
      · rw [h.ph x hx j hj]
        split_ifs <;> simp
      · rw [hy j hj]; simp
    have e3 : ∑ i, c (P x i) * ∑ j, c (H i j) * y j = -y x := by
      rw [e1, Finset.sum_congr rfl fun j _ => e2 j]
      simp
    have e4 : ∑ i, c (P x i) * ∑ j, c (H i j) * y j = -∑ i, c (P x i) * V i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I
      · have := hrow i hi
        have h2 : ∑ j, c (H i j) * y j = -V i := by linear_combination this
        rw [h2]; ring
      · rw [hPI i hi x]; simp
    rw [e4] at e3
    linear_combination e3
  · rw [hy x hx, Finset.sum_eq_zero fun i _ => by rw [hPC hx i, map_zero, zero_mul]]

/-- **`a12terminal:rank-one` in the local algebra.**  If the retained-row solutions `yT`, `yL` of
the boards `T` and `L` differ by multiples of `F`, a scalar multiple of the terminal residual
`r V`, in the polynomial ring of the selected raws, then `P_L = P_T + a r` with `a = P_L e_w`. -/
theorem terminal_local_rank_one {H PT PL : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {I C IL CL : Finset (Fin (w + 1))} (hPT : IsBoardInverse H PT I C)
    (hPL : IsBoardInverse H PL IL CL) (hlast : Fin.last w ∉ I)
    (V : Fin (w + 1) → MvPolynomial (Fin (w + 1))ᵒᵈ K)
    (hV : ∀ i, ∃ qi : MvPolynomial (Fin (w + 1))ᵒᵈ K,
      (∀ m ∈ qi.vars, OrderDual.toDual i < m) ∧ V i = X (OrderDual.toDual i) + qi)
    (yT yL : Fin (w + 1) → MvPolynomial (Fin (w + 1))ᵒᵈ K)
    (hyT : ∀ x, x ∉ C → yT x = 0) (hrowT : ∀ i ∈ I, V i + ∑ j, MvPolynomial.C (H i j) * yT j = 0)
    (hyL : ∀ x, x ∉ CL → yL x = 0)
    (hrowL : ∀ i ∈ IL, V i + ∑ j, MvPolynomial.C (H i j) * yL j = 0)
    (c : K) (F : MvPolynomial (Fin (w + 1))ᵒᵈ K)
    (hF : F = MvPolynomial.C c * ∑ j, MvPolynomial.C (terminalRow H PT j) * V j)
    (hdiv : ∀ k, F ∣ yL k - yT k) (x y : Fin (w + 1)) :
    PL x y = PT x y + PL x (Fin.last w) * terminalRow H PT y := by
  classical
  choose qq hqq1 hqq2 using hV
  have hT := fun k => IsBoardInverse.solve_ring (MvPolynomial.C : K →+* _) hPT V yT hyT hrowT k
  have hL := fun k => IsBoardInverse.solve_ring (MvPolynomial.C : K →+* _) hPL V yL hyL hrowL k
  have hr : (fun j : (Fin (w + 1))ᵒᵈ => terminalRow H PT (OrderDual.ofDual j)) ≠ 0 := by
    intro h
    have := congrFun h (OrderDual.toDual (Fin.last w))
    simp only [OrderDual.ofDual_toDual, Pi.zero_apply] at this
    rw [terminalRow_last hPT hlast] at this
    exact one_ne_zero this
  have hmod : TerminalModularDivisible (fun _ : (Fin (w + 1))ᵒᵈ => (1 : K))
      (fun j => qq (OrderDual.ofDual j))
      (fun x y => PL (OrderDual.ofDual x) (OrderDual.ofDual y) -
        PT (OrderDual.ofDual x) (OrderDual.ofDual y))
      (fun j => terminalRow H PT (OrderDual.ofDual j)) := by
    intro k
    obtain ⟨p0, hp0⟩ := hdiv (OrderDual.ofDual k)
    refine ⟨MvPolynomial.C c * p0, ?_⟩
    have hVj : ∀ j : (Fin (w + 1))ᵒᵈ, MvPolynomial.C (1 : K) * X j + qq (OrderDual.ofDual j) =
        V (OrderDual.ofDual j) := by
      intro j
      rw [hqq2, map_one, one_mul]
      rfl
    simp only [hVj]
    have e1 : ∑ j : (Fin (w + 1))ᵒᵈ, MvPolynomial.C (PL (OrderDual.ofDual k) (OrderDual.ofDual j) -
        PT (OrderDual.ofDual k) (OrderDual.ofDual j)) * V (OrderDual.ofDual j) =
        ∑ j : Fin (w + 1), MvPolynomial.C (PL (OrderDual.ofDual k) j - PT (OrderDual.ofDual k) j) *
          V j :=
      Equiv.sum_comp OrderDual.ofDual (fun j => MvPolynomial.C
        (PL (OrderDual.ofDual k) j - PT (OrderDual.ofDual k) j) * V j)
    have e2 : ∑ j : (Fin (w + 1))ᵒᵈ, MvPolynomial.C (terminalRow H PT (OrderDual.ofDual j)) *
        V (OrderDual.ofDual j) =
        ∑ j : Fin (w + 1), MvPolynomial.C (terminalRow H PT j) * V j :=
      Equiv.sum_comp OrderDual.ofDual (fun j => MvPolynomial.C (terminalRow H PT j) * V j)
    rw [e1, e2]
    have e3 : ∑ j : Fin (w + 1), MvPolynomial.C (PL (OrderDual.ofDual k) j -
        PT (OrderDual.ofDual k) j) * V j = yL (OrderDual.ofDual k) - yT (OrderDual.ofDual k) := by
      rw [hL, hT]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub]; ring
    rw [e3]
    rw [hF] at hp0
    linear_combination hp0
  obtain ⟨a, ha⟩ := terminal_matrix_rank_one (fun _ : (Fin (w + 1))ᵒᵈ => (1 : K))
    (fun _ => one_ne_zero) (fun j => qq (OrderDual.ofDual j))
    (fun n m hm => by
      have := hqq1 (OrderDual.ofDual n) m hm
      rwa [OrderDual.toDual_ofDual] at this)
    (fun x y => PT (OrderDual.ofDual x) (OrderDual.ofDual y))
    (fun x y => PL (OrderDual.ofDual x) (OrderDual.ofDual y))
    (fun j => terminalRow H PT (OrderDual.ofDual j)) hr hmod
  have hxy := ha (OrderDual.toDual x) (OrderDual.toDual y)
  simp only [OrderDual.ofDual_toDual] at hxy
  have hxl := ha (OrderDual.toDual x) (OrderDual.toDual (Fin.last w))
  simp only [OrderDual.ofDual_toDual] at hxl
  have hPTl : PT x (Fin.last w) = 0 := by
    by_contra hne; exact hlast (hPT.supp x _ hne).2
  rw [terminalRow_last hPT hlast, mul_one, hPTl, zero_add] at hxl
  rw [hxy, ← hxl]

/-- **A board whose inverse is a rank-one update of `P_T` by `r` satisfies the modular
observation.**  Its retained-row solution `y = P' V` vanishes off its outputs, solves its retained
rows, and differs from the anchor's solution `P_T V` by a multiple of `F = c · r V`, `c ≠ 0`. -/
theorem terminal_local_candidate {H PT P' : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {J D : Finset (Fin (w + 1))} (hP' : IsBoardInverse H P' J D)
    (hrank : ∀ x y, P' x y = PT x y + P' x (Fin.last w) * terminalRow H PT y)
    (V : Fin (w + 1) → MvPolynomial (Fin (w + 1))ᵒᵈ K) (c : K) (hc : c ≠ 0)
    (F : MvPolynomial (Fin (w + 1))ᵒᵈ K)
    (hF : F = MvPolynomial.C c * ∑ j, MvPolynomial.C (terminalRow H PT j) * V j) :
    ∃ y : Fin (w + 1) → MvPolynomial (Fin (w + 1))ᵒᵈ K, (∀ x, x ∉ D → y x = 0) ∧
      (∀ i ∈ J, V i + ∑ j, MvPolynomial.C (H i j) * y j = 0) ∧
      ∀ k, F ∣ y k - ∑ j, MvPolynomial.C (PT k j) * V j := by
  classical
  refine ⟨fun x => ∑ j, MvPolynomial.C (P' x j) * V j, ?_, ?_, ?_⟩
  · intro x hx
    refine Finset.sum_eq_zero fun j _ => ?_
    have : P' x j = 0 := by by_contra hne; exact hx (hP'.supp x j hne).1
    rw [this, map_zero, zero_mul]
  · intro i hi
    have e1 : ∑ j, MvPolynomial.C (H i j) * ∑ l, MvPolynomial.C (P' j l) * V l =
        ∑ l, MvPolynomial.C (∑ j, H i j * P' j l) * V l := by
      simp only [Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have e2 : ∀ l, MvPolynomial.C (∑ j, H i j * P' j l) * V l =
        -(if i = l then V l else 0) := by
      intro l
      by_cases hl : l ∈ J
      · have := hP'.hp i hi l hl
        have h2 : ∑ j, H i j * P' j l = -(if i = l then 1 else 0) := this
        rw [h2]
        split_ifs <;> simp
      · have h0 : ∀ j, P' j l = 0 := fun j => by
          by_contra hne; exact hl (hP'.supp j l hne).2
        have hil : i ≠ l := fun h => hl (h ▸ hi)
        simp [h0, hil]
    show V i + ∑ j, MvPolynomial.C (H i j) * ∑ l, MvPolynomial.C (P' j l) * V l = 0
    rw [e1, Finset.sum_congr rfl fun l _ => e2 l]
    simp
  · intro k
    have e : ∑ j, MvPolynomial.C (P' k j) * V j - ∑ j, MvPolynomial.C (PT k j) * V j =
        MvPolynomial.C (P' k (Fin.last w)) * ∑ j, MvPolynomial.C (terminalRow H PT j) * V j := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hrank k j]
      simp only [map_add, map_mul]
      ring
    show F ∣ ∑ j, MvPolynomial.C (P' k j) * V j - ∑ j, MvPolynomial.C (PT k j) * V j
    rw [e]
    refine ⟨MvPolynomial.C (P' k (Fin.last w) * c⁻¹), ?_⟩
    rw [hF, map_mul, ← mul_assoc]
    have : MvPolynomial.C (c⁻¹ : K) * MvPolynomial.C c = (1 : MvPolynomial (Fin (w + 1))ᵒᵈ K) := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    calc MvPolynomial.C (P' k (Fin.last w)) * ∑ j, MvPolynomial.C (terminalRow H PT j) * V j
        = MvPolynomial.C (P' k (Fin.last w)) * (MvPolynomial.C (c⁻¹ : K) * MvPolynomial.C c) *
          ∑ j, MvPolynomial.C (terminalRow H PT j) * V j := by rw [this]; ring
      _ = _ := by ring

/-- **The addition at `c = w` retains a genuine terminal unit.**  The board `(I ∪ {w}, C ∪ {w})`
of a raw matrix with `h_{iw} = 0` for `i < w` and `h_{ww} = 1` has the column `-e_w` at `w`. -/
theorem terminal_unit_column {H PT PA : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {I C : Finset (Fin (w + 1))} (hPT : IsBoardInverse H PT I C) (hlast : Fin.last w ∉ I)
    (hPA : IsBoardInverse H PA (insert (Fin.last w) I) (insert (Fin.last w) C))
    (h0 : ∀ i, i ≠ Fin.last w → H i (Fin.last w) = 0) (h1 : H (Fin.last w) (Fin.last w) = 1)
    (x : Fin (w + 1)) : PA x (Fin.last w) = -(if x = Fin.last w then 1 else 0) := by
  classical
  set lw := Fin.last w with hlw
  set u : Fin (w + 1) → K := fun x => PA x lw with hu
  have hrowsU : ∀ i ∈ insert lw I, ∑ x, H i x * u x = -(if i = lw then 1 else 0) := by
    intro i hi
    exact hPA.hp i hi lw (Finset.mem_insert_self _ _)
  set z : Fin (w + 1) → K := fun x => if x = lw then 0 else u x with hz
  have hzC : ∀ x, z x ≠ 0 → x ∈ C := by
    intro x hx
    have hxl : x ≠ lw := fun h => hx (by simp [hz, h])
    have hux : u x ≠ 0 := fun h => hx (by simp [hz, hxl, h])
    have := (hPA.supp x lw hux).1
    rcases Finset.mem_insert.mp this with h | h
    · exact absurd h hxl
    · exact h
  have hHz : ∀ i ∈ I, ∑ x, H i x * z x = 0 := by
    intro i hi
    have hil : i ≠ lw := fun h => hlast (h ▸ hi)
    have e := hrowsU i (Finset.mem_insert_of_mem hi)
    rw [if_neg hil, neg_zero] at e
    have e2 : ∑ x, H i x * z x = ∑ x, H i x * u x - H i lw * u lw := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lw),
        ← Finset.add_sum_erase (Finset.univ) (fun x => H i x * u x) (Finset.mem_univ lw)]
      have : ∑ x ∈ Finset.univ.erase lw, H i x * z x = ∑ x ∈ Finset.univ.erase lw, H i x * u x :=
        Finset.sum_congr rfl fun x hx => by
          rw [hz]; simp [Finset.ne_of_mem_erase hx]
      rw [this]; simp [hz]
    rw [e2, e, h0 i hil]; ring
  have hzx : ∀ x, z x = 0 := by
    intro x
    have hs := hPT.solve z hzC x
    have : ∀ i, PT x i * (H *ᵥ z) i = 0 := by
      intro i
      by_cases hi : i ∈ I
      · simp only [Matrix.mulVec, dotProduct]
        rw [hHz i hi, mul_zero]
      · have : PT x i = 0 := by by_contra hne; exact hi (hPT.supp x i hne).2
        rw [this, zero_mul]
    rw [hs, Finset.sum_eq_zero fun i _ => this i, neg_zero]
  have hux : ∀ x, x ≠ lw → u x = 0 := fun x hx => by
    have := hzx x
    simpa [hz, hx] using this
  by_cases hxl : x = lw
  · rw [hxl, if_pos rfl]
    have e := hrowsU lw (Finset.mem_insert_self _ _)
    rw [if_pos rfl] at e
    have e2 : ∑ y, H lw y * u y = H lw lw * u lw := by
      rw [Finset.sum_eq_single lw]
      · intro y _ hy; rw [hux y hy, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [e2, h1, one_mul] at e
    exact e
  · rw [if_neg hxl, neg_zero]
    exact hux x hxl

end Local

end SkewRestorationBash
