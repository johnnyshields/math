-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/HallUnitRun.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/HallUnitRun.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewMarkedFactor/HallUnitRun.lean (spanning ribbon head inclusions)
import SkewMarkedFactor.DiscreteNegative
import SkewMarkedFactor.HallActivity
import SkewGluing.RowInvariants
import SkewGluing.OlsonHarris.Plan.Defs

/-!
# Hall activity of a run of unit gaps

«Discrete interiors at a common period» (`lem:hall-activity`, `lem:discrete-profile`).

A run is a connected diagram all of whose gaps are one.  Its interval expansion is
`hallUnitRun`, an `intervalFold` of `hPos` over the rows with every gap equal to one.  The
degree-preserving part of the lowering derivation `δ_k` is `hallTopDeriv k`; the theorem
`hall_unit_run_active` shows that `δ₂` or `δ₃` of a run with at least two rows, rows of length
at least two, and every internal row of length at least three is nonzero.

The proof evaluates at `h₁ = 0` and every other `h_j = 1` (`hurEval0`).  A row of length at
least four makes `δ₂` visible there.  When all rows are at most three, `δ₃` is invisible there,
and the coefficient of `h₁` is read off with `∂/∂h₁` (`hurV`); it counts the joined pairs of
rows of length three.  The remaining runs `(2,2)`, `(2,3)`, `(3,2)`, `(2,3,2)` are evaluated at
`h_j = 1` for all `j` (`hurEval1`).
-/

namespace SkewMarkedFactor

open SkewGluing SkewGluing.Plan MvPolynomial

noncomputable section

/-- The interval fold over the rows `r :: rs` with every gap equal to one. -/
def hallUnitRun (r : ℕ) (rs : List ℕ) : Lambda :=
  intervalFold hPos r (rs.map fun u => (1, u))

/-! ### Unfolding -/

theorem hur_hallTopDeriv_apply (k : ℕ+) (f : Lambda) :
    hallTopDeriv k f = pDeriv (k : ℕ) f - MvPolynomial.pderiv k f := rfl

theorem hur_run_nil (r : ℕ) : hallUnitRun r [] = hPos r := rfl

theorem hur_run_cons (r u : ℕ) (l : List ℕ) :
    hallUnitRun r (u :: l) =
      hPos r * hallUnitRun u l - hPos 1 * hallUnitRun (r + u - 1) l := rfl

/-- Any derivation applied to a run with a first row split off. -/
theorem hur_run_cons_deriv (D : Derivation ℚ Lambda Lambda) (r u : ℕ) (l : List ℕ) :
    D (hallUnitRun r (u :: l)) =
      hPos r * D (hallUnitRun u l) + hallUnitRun u l * D (hPos r) -
        (hPos 1 * D (hallUnitRun (r + u - 1) l) +
          hallUnitRun (r + u - 1) l * D (hPos 1)) := by
  rw [hur_run_cons, map_sub, Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul]

/-! ### The derivation `hallTopDeriv` on a generator -/

theorem hur_d_hPos_of_pos (k : ℕ+) {n : ℕ} (hp : 0 < n) :
    hallTopDeriv k (hPos n) =
      hh ((n : ℤ) - ((k : ℕ) : ℤ)) - (if (n : ℤ) = ((k : ℕ) : ℤ) then 1 else 0) := by
  have h : hPos n = (X (⟨n, hp⟩ : ℕ+) : Lambda) := hPos_pnat ⟨n, hp⟩
  have h2 : pDeriv (k : ℕ) (hPos n) = hh ((n : ℤ) - ((k : ℕ) : ℤ)) := by
    rw [h]
    exact pDeriv_X (k : ℕ) (⟨n, hp⟩ : ℕ+)
  have h3 : MvPolynomial.pderiv k (hPos n) =
      (if (n : ℤ) = ((k : ℕ) : ℤ) then 1 else 0) := by
    rw [← hh_natCast n, pderiv_hh]
  rw [hur_hallTopDeriv_apply, h2, h3]

/-- `δ_k^0 h_n = h_{n-k}` for `n > k`, and `0` otherwise. -/
theorem hur_d_hPos (k : ℕ+) (m : ℕ) (hk : (k : ℕ) = m) (n : ℕ) :
    hallTopDeriv k (hPos n) = if m < n then hPos (n - m) else 0 := by
  subst hk
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · rw [hPos_zero, Derivation.map_one_eq_zero, ite_eq_right (Nat.not_lt_zero _)]
  · rw [hur_d_hPos_of_pos k hp]
    rcases lt_trichotomy n (k : ℕ) with hlt | heq | hgt
    · have h1 : (n : ℤ) - ((k : ℕ) : ℤ) < 0 := by omega
      rw [hh_of_neg h1, ite_eq_right (show ¬ ((n : ℤ) = ((k : ℕ) : ℤ)) by omega),
        ite_eq_right (show ¬ ((k : ℕ) < n) by omega)]
      simp
    · have h1 : (n : ℤ) - ((k : ℕ) : ℤ) = 0 := by omega
      rw [h1, hh_zero, ite_eq_left (show (n : ℤ) = ((k : ℕ) : ℤ) by omega),
        ite_eq_right (show ¬ ((k : ℕ) < n) by omega)]
      simp
    · have h1 : (n : ℤ) - ((k : ℕ) : ℤ) = ((n - (k : ℕ) : ℕ) : ℤ) := by omega
      rw [h1, hh_natCast, ite_eq_right (show ¬ ((n : ℤ) = ((k : ℕ) : ℤ)) by omega),
        ite_eq_left hgt]
      simp

theorem hur_d3_hPos_le {n : ℕ} (hn : n ≤ 3) : hallTopDeriv 3 (hPos n) = 0 := by
  rw [hur_d_hPos 3 3 rfl n, ite_eq_right (show ¬ (3 < n) by omega)]

/-- `∂/∂h₁` as a derivation of `Λ`. -/
abbrev hurP : Derivation ℚ Lambda Lambda := MvPolynomial.pderiv 1

theorem hur_pderiv_hPos_of_ne {n : ℕ} (hn : n ≠ 1) : hurP (hPos n) = 0 := by
  rw [← hh_natCast n]
  exact pderiv_hh_of_ne (by
    have h1 : ((1 : ℕ+) : ℕ) = 1 := rfl
    rw [h1]
    omega)

theorem hur_pderiv_hPos_one : hurP (hPos 1) = 1 := by
  rw [← hh_natCast 1, pderiv_hh]
  exact ite_eq_left rfl

/-! ### Evaluation at `h₁ = 0`, `h_j = 1` for `j ≥ 2` -/

/-- Evaluation with `h₁ ↦ 0` and `h_j ↦ 1` for `j ≥ 2`. -/
def hurEval0 : Lambda →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun k : ℕ+ => if k = 1 then (0 : ℚ) else 1

theorem hur_eval0_X (k : ℕ+) : hurEval0 (X k) = if k = 1 then 0 else 1 := by
  simp only [hurEval0, MvPolynomial.aeval_X]

theorem hur_eval0_hPos {n : ℕ} (hn : n ≠ 1) : hurEval0 (hPos n) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · rw [hPos_zero, map_one]
  · have h : hPos n = (X (⟨n, hp⟩ : ℕ+) : Lambda) := hPos_pnat ⟨n, hp⟩
    have hj : (⟨n, hp⟩ : ℕ+) ≠ 1 := by
      intro h'
      apply hn
      have h'' := congrArg PNat.val h'
      exact h''
    rw [h]
    exact (hur_eval0_X (⟨n, hp⟩ : ℕ+)).trans (ite_eq_right hj)

theorem hur_eval0_hPos_one : hurEval0 (hPos 1) = 0 := by
  rw [hPos_one, hur_eval0_X, ite_eq_left rfl]

/-- `δ_k^0 h_n` evaluates to `1` when `n ≥ k + 2`, and to `0` otherwise. -/
theorem hur_eval0_d_hPos (k : ℕ+) (m : ℕ) (hk : (k : ℕ) = m) (n : ℕ) :
    hurEval0 (hallTopDeriv k (hPos n)) = if m + 1 < n then 1 else 0 := by
  rw [hur_d_hPos k m hk n]
  by_cases h1 : m < n
  · rw [ite_eq_left h1]
    by_cases h2 : m + 1 < n
    · rw [ite_eq_left h2]
      exact hur_eval0_hPos (show n - m ≠ 1 by omega)
    · rw [ite_eq_right h2, show n - m = 1 by omega]
      exact hur_eval0_hPos_one
  · rw [ite_eq_right h1, ite_eq_right (show ¬ (m + 1 < n) by omega)]
    exact map_zero _

theorem hur_eval0_run (rs : List ℕ) :
    ∀ r : ℕ, 2 ≤ r → (∀ u ∈ rs, 2 ≤ u) → hurEval0 (hallUnitRun r rs) = 1 := by
  induction rs with
  | nil =>
    intro r hr _
    rw [hur_run_nil]
    exact hur_eval0_hPos (by omega)
  | cons u l ih =>
    intro r hr hrows
    have hu : 2 ≤ u := hrows u (by simp)
    have hl : ∀ v ∈ l, 2 ≤ v := fun v hv => hrows v (by simp [hv])
    have hG := ih u hu hl
    rw [hur_run_cons, map_sub, map_mul, map_mul, hur_eval0_hPos (show r ≠ 1 by omega),
      hur_eval0_hPos_one, hG]
    ring

/-- Peeling the first row of a run: only the unjoined term survives the evaluation. -/
theorem hur_eval0_d_run_cons (k : ℕ+) (m : ℕ) (hk : (k : ℕ) = m) {r u : ℕ} {l : List ℕ}
    (hr : 2 ≤ r) (hu : 2 ≤ u) (hl : ∀ v ∈ l, 2 ≤ v) :
    hurEval0 (hallTopDeriv k (hallUnitRun r (u :: l))) =
      (if m + 1 < r then 1 else 0) + hurEval0 (hallTopDeriv k (hallUnitRun u l)) := by
  have hG : hurEval0 (hallUnitRun u l) = 1 := hur_eval0_run l u hu hl
  have h1 : hurEval0 (hPos r) = 1 := hur_eval0_hPos (show r ≠ 1 by omega)
  have h3 : hurEval0 (hallTopDeriv k (hPos 1)) = 0 := by
    rw [hur_eval0_d_hPos k m hk 1, ite_eq_right (show ¬ (m + 1 < 1) by omega)]
  have h4 := hur_eval0_d_hPos k m hk r
  rw [hur_run_cons_deriv (hallTopDeriv k)]
  simp only [map_sub, map_add, map_mul, h1, hur_eval0_hPos_one, h3, hG, h4]
  ring

theorem hur_eval0_d_run_pos (k : ℕ+) (m : ℕ) (hk : (k : ℕ) = m) (rs : List ℕ) :
    ∀ r : ℕ, 2 ≤ r → (∀ u ∈ rs, 2 ≤ u) →
      0 ≤ hurEval0 (hallTopDeriv k (hallUnitRun r rs)) ∧
      ((m + 1 < r ∨ ∃ u ∈ rs, m + 1 < u) →
        1 ≤ hurEval0 (hallTopDeriv k (hallUnitRun r rs))) := by
  induction rs with
  | nil =>
    intro r hr _
    rw [hur_run_nil, hur_eval0_d_hPos k m hk]
    by_cases h : m + 1 < r
    · rw [ite_eq_left h]
      exact ⟨zero_le_one, fun _ => le_rfl⟩
    · rw [ite_eq_right h]
      refine ⟨le_rfl, ?_⟩
      rintro (h' | ⟨u, hu, _⟩)
      · exact absurd h' h
      · simp at hu
  | cons u l ih =>
    intro r hr hrows
    have hu : 2 ≤ u := hrows u (by simp)
    have hl : ∀ v ∈ l, 2 ≤ v := fun v hv => hrows v (by simp [hv])
    obtain ⟨ih1, ih2⟩ := ih u hu hl
    rw [hur_eval0_d_run_cons k m hk hr hu hl]
    by_cases h : m + 1 < r
    · rw [ite_eq_left h]
      exact ⟨by linarith, fun _ => by linarith⟩
    · rw [ite_eq_right h]
      refine ⟨by linarith, ?_⟩
      rintro (h' | ⟨v, hv, hkv⟩)
      · exact absurd h' h
      · rcases List.mem_cons.mp hv with hvu | hv'
        · have := ih2 (Or.inl (show m + 1 < u by omega))
          linarith
        · have := ih2 (Or.inr ⟨v, hv', hkv⟩)
          linarith

theorem hur_eval0_d_run_small (k : ℕ+) (m : ℕ) (hk : (k : ℕ) = m) (rs : List ℕ) :
    ∀ r : ℕ, 2 ≤ r → (∀ u ∈ rs, 2 ≤ u) → (∀ u ∈ rs, u ≤ m + 1) →
      hurEval0 (hallTopDeriv k (hallUnitRun r rs)) = if m + 1 < r then 1 else 0 := by
  induction rs with
  | nil =>
    intro r _ _ _
    rw [hur_run_nil, hur_eval0_d_hPos k m hk]
  | cons u l ih =>
    intro r hr hrows hsmall
    have hu : 2 ≤ u := hrows u (by simp)
    have hl : ∀ v ∈ l, 2 ≤ v := fun v hv => hrows v (by simp [hv])
    have hus : u ≤ m + 1 := hsmall u (by simp)
    have hls : ∀ v ∈ l, v ≤ m + 1 := fun v hv => hsmall v (by simp [hv])
    rw [hur_eval0_d_run_cons k m hk hr hu hl, ih u hu hl hls,
      ite_eq_right (show ¬ (m + 1 < u) by omega), add_zero]

/-! ### The `h₁`-coefficient of `δ₃` on a run of rows of length two and three -/

/-- The coefficient of `h₁` in `δ₃ s`, read at `h_j = 1` for `j ≥ 2`. -/
def hurV (r : ℕ) (rs : List ℕ) : ℚ :=
  hurEval0 (hurP (hallTopDeriv 3 (hallUnitRun r rs)))

/-- Two adjacent rows of length three. -/
def HurAdj33 : ℕ → List ℕ → Prop
  | _, [] => False
  | r, u :: l => (r = 3 ∧ u = 3) ∨ HurAdj33 u l

theorem hur_adj_cons {r u : ℕ} {l : List ℕ} :
    HurAdj33 r (u :: l) ↔ (r = 3 ∧ u = 3) ∨ HurAdj33 u l := Iff.rfl

theorem hur_V_cons {r u : ℕ} {l : List ℕ} (hr : 2 ≤ r) (hr3 : r ≤ 3) (hu : 2 ≤ u)
    (hu3 : u ≤ 3) (hl : ∀ v ∈ l, 2 ≤ v) (hl3 : ∀ v ∈ l, v ≤ 3) :
    hurV r (u :: l) = hurV u l - (if 3 + 1 < r + u - 1 then 1 else 0) := by
  have hDr : hallTopDeriv 3 (hPos r) = 0 := hur_d3_hPos_le hr3
  have hD1 : hallTopDeriv 3 (hPos 1) = 0 := hur_d3_hPos_le (by norm_num)
  have hPr : hurP (hPos r) = 0 := hur_pderiv_hPos_of_ne (by omega)
  have hP1 : hurP (hPos 1) = 1 := hur_pderiv_hPos_one
  have hG2 : hurEval0 (hallTopDeriv 3 (hallUnitRun (r + u - 1) l)) =
      if 3 + 1 < r + u - 1 then 1 else 0 :=
    hur_eval0_d_run_small 3 3 rfl l (r + u - 1) (by omega) hl
      (fun v hv => by have := hl3 v hv; omega)
  have hr1 : hurEval0 (hPos r) = 1 := hur_eval0_hPos (show r ≠ 1 by omega)
  unfold hurV
  rw [hur_run_cons_deriv (hallTopDeriv 3)]
  simp only [hDr, hD1, mul_zero, add_zero, map_sub, Derivation.leibniz, smul_eq_mul, hPr, hP1,
    mul_one, map_add, map_mul, hr1, hur_eval0_hPos_one, hG2]
  ring

theorem hur_V_adj (rs : List ℕ) :
    ∀ r : ℕ, 2 ≤ r → r ≤ 3 → (∀ u ∈ rs, 2 ≤ u) → (∀ u ∈ rs, u ≤ 3) →
      hurV r rs ≤ 0 ∧ (HurAdj33 r rs → hurV r rs ≤ -1) := by
  induction rs with
  | nil =>
    intro r hr hr3 _ _
    have h0 : hurV r [] = 0 := by
      unfold hurV
      rw [hur_run_nil, hur_d3_hPos_le hr3]
      simp
    rw [h0]
    exact ⟨le_rfl, fun h => by simp [HurAdj33] at h⟩
  | cons u l ih =>
    intro r hr hr3 hrows hs3
    have hu : 2 ≤ u := hrows u (by simp)
    have hu3 : u ≤ 3 := hs3 u (by simp)
    have hl : ∀ v ∈ l, 2 ≤ v := fun v hv => hrows v (by simp [hv])
    have hl3 : ∀ v ∈ l, v ≤ 3 := fun v hv => hs3 v (by simp [hv])
    obtain ⟨ih1, ih2⟩ := ih u hu hu3 hl hl3
    rw [hur_V_cons hr hr3 hu hu3 hl hl3]
    constructor
    · split_ifs <;> linarith
    · intro hadj
      rcases hur_adj_cons.mp hadj with ⟨h1, h2⟩ | hadj'
      · rw [ite_eq_left (show 3 + 1 < r + u - 1 by omega)]
        linarith
      · have := ih2 hadj'
        split_ifs <;> linarith

/-- With two adjacent rows of length three, `δ₃` of a run of rows of length two or three is
nonzero. -/
theorem hur_d3_ne_of_adj (r : ℕ) (rs : List ℕ) (hr : 2 ≤ r) (hr3 : r ≤ 3)
    (hrows : ∀ u ∈ rs, 2 ≤ u) (hs3 : ∀ u ∈ rs, u ≤ 3) (hadj : HurAdj33 r rs) :
    hallTopDeriv 3 (hallUnitRun r rs) ≠ 0 := by
  intro h
  have h1 := (hur_V_adj rs r hr hr3 hrows hs3).2 hadj
  have h0 : hurV r rs = 0 := by
    unfold hurV
    rw [h]
    simp
  linarith

/-! ### The four small runs -/

/-- Evaluation with every `h_j ↦ 1`. -/
def hurEval1 : Lambda →ₐ[ℚ] ℚ := MvPolynomial.aeval fun _ : ℕ+ => (1 : ℚ)

theorem hur_eval1_hPos (n : ℕ) : hurEval1 (hPos n) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · rw [hPos_zero, map_one]
  · have h : hPos n = (X (⟨n, hp⟩ : ℕ+) : Lambda) := hPos_pnat ⟨n, hp⟩
    rw [h]
    exact MvPolynomial.aeval_X _ (⟨n, hp⟩ : ℕ+)

theorem hur_eval1_d_hPos (k : ℕ+) (m : ℕ) (hk : (k : ℕ) = m) (n : ℕ) :
    hurEval1 (hallTopDeriv k (hPos n)) = if m < n then 1 else 0 := by
  rw [hur_d_hPos k m hk n]
  by_cases h : m < n
  · rw [ite_eq_left h, ite_eq_left h, hur_eval1_hPos]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

theorem hur_eval1_d_mul (k : ℕ+) (f g : Lambda) :
    hurEval1 (hallTopDeriv k (f * g)) =
      hurEval1 f * hurEval1 (hallTopDeriv k g) + hurEval1 g * hurEval1 (hallTopDeriv k f) := by
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]

/-- `s_{(2,2;1)} = h₂² - h₁h₃` and `δ₂ s = -h₁²`. -/
theorem hur_run_22 : hallTopDeriv 2 (hallUnitRun 2 [2]) ≠ 0 := by
  intro h
  have e : hallUnitRun 2 [2] = hPos 2 * hPos 2 - hPos 1 * hPos 3 := rfl
  have h1 := congrArg hurEval1 h
  rw [e] at h1
  simp only [map_sub, map_zero, hur_eval1_d_mul, hur_eval1_hPos,
    hur_eval1_d_hPos 2 2 rfl] at h1
  norm_num at h1

/-- `s_{(2,3;1)} = h₂h₃ - h₁h₄` and `δ₃ s = -h₁²`. -/
theorem hur_run_23 : hallTopDeriv 3 (hallUnitRun 2 [3]) ≠ 0 := by
  intro h
  have e : hallUnitRun 2 [3] = hPos 2 * hPos 3 - hPos 1 * hPos 4 := rfl
  have h1 := congrArg hurEval1 h
  rw [e] at h1
  simp only [map_sub, map_zero, hur_eval1_d_mul, hur_eval1_hPos,
    hur_eval1_d_hPos 3 3 rfl] at h1
  norm_num at h1

/-- `s_{(3,2;1)} = h₃h₂ - h₁h₄` and `δ₃ s = -h₁²`. -/
theorem hur_run_32 : hallTopDeriv 3 (hallUnitRun 3 [2]) ≠ 0 := by
  intro h
  have e : hallUnitRun 3 [2] = hPos 3 * hPos 2 - hPos 1 * hPos 4 := rfl
  have h1 := congrArg hurEval1 h
  rw [e] at h1
  simp only [map_sub, map_zero, hur_eval1_d_mul, hur_eval1_hPos,
    hur_eval1_d_hPos 3 3 rfl] at h1
  norm_num at h1

/-- `s_{(2,3,2;1,1)} = h₂²h₃ - 2h₁h₂h₄ + h₁²h₅` and `δ₃ s = -h₁²h₂`. -/
theorem hur_run_232 : hallTopDeriv 3 (hallUnitRun 2 [3, 2]) ≠ 0 := by
  intro h
  have e : hallUnitRun 2 [3, 2] =
      hPos 2 * (hPos 3 * hPos 2 - hPos 1 * hPos 4) -
        hPos 1 * (hPos 4 * hPos 2 - hPos 1 * hPos 5) := rfl
  have h1 := congrArg hurEval1 h
  rw [e] at h1
  simp only [map_sub, map_zero, hur_eval1_d_mul, hur_eval1_hPos,
    hur_eval1_d_hPos 3 3 rfl] at h1
  norm_num at h1

/-! ### The theorem -/

/-- A run of unit gaps, with rows of length at least two and every internal row of length at
least three, is killed by neither `δ₂` nor `δ₃` simultaneously.  Here `rs` lists the rows after
the first, `r`. -/
theorem hall_unit_run_active (r : ℕ) (rs : List ℕ) (hr : 2 ≤ r) (hrows : ∀ u ∈ rs, 2 ≤ u)
    (hmid : ∀ i : Nat, ∀ hi : i + 1 < rs.length, 3 ≤ rs[i]'(by omega)) (hne : rs ≠ []) :
    hallTopDeriv 2 (hallUnitRun r rs) ≠ 0 ∨ hallTopDeriv 3 (hallUnitRun r rs) ≠ 0 := by
  by_cases hbig : 3 < r ∨ ∃ u ∈ rs, 3 < u
  · -- a row of length at least four: `δ₂` is visible at `h₁ = 0`
    left
    intro h0
    have hbig' : 2 + 1 < r ∨ ∃ u ∈ rs, 2 + 1 < u := by
      rcases hbig with h | ⟨u, hu, h⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨u, hu, by omega⟩
    have h1 := (hur_eval0_d_run_pos 2 2 rfl rs r hr hrows).2 hbig'
    rw [h0, map_zero] at h1
    norm_num at h1
  · have hr3 : r ≤ 3 := by
      by_contra h
      exact hbig (Or.inl (by omega))
    have hs3 : ∀ u ∈ rs, u ≤ 3 := by
      intro u hu
      by_contra h
      exact hbig (Or.inr ⟨u, hu, by omega⟩)
    obtain ⟨u, l, rfl⟩ : ∃ u l, rs = u :: l := by
      cases rs with
      | nil => exact absurd rfl hne
      | cons u l => exact ⟨u, l, rfl⟩
    have hu2 : 2 ≤ u := hrows u (by simp)
    have hu3 : u ≤ 3 := hs3 u (by simp)
    rcases l with _ | ⟨v, l'⟩
    · -- two rows
      have hcases : (r = 2 ∧ u = 2) ∨ (r = 2 ∧ u = 3) ∨ (r = 3 ∧ u = 2) ∨ (r = 3 ∧ u = 3) := by
        omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1
        subst h2
        exact Or.inl hur_run_22
      · subst h1
        subst h2
        exact Or.inr hur_run_23
      · subst h1
        subst h2
        exact Or.inr hur_run_32
      · exact Or.inr (hur_d3_ne_of_adj r _ hr hr3 hrows hs3
          (hur_adj_cons.mpr (Or.inl ⟨h1, h2⟩)))
    · have hv2 : 2 ≤ v := hrows v (by simp)
      have hv3 : v ≤ 3 := hs3 v (by simp)
      have hu_eq : u = 3 := by
        have h' : 3 ≤ u := hmid 0 (by simp only [List.length_cons]; omega)
        omega
      rcases l' with _ | ⟨w, l''⟩
      · -- three rows
        by_cases hr_eq : r = 3
        · exact Or.inr (hur_d3_ne_of_adj r _ hr hr3 hrows hs3
            (hur_adj_cons.mpr (Or.inl ⟨hr_eq, hu_eq⟩)))
        · have hr2 : r = 2 := by omega
          by_cases hv_eq : v = 3
          · exact Or.inr (hur_d3_ne_of_adj r _ hr hr3 hrows hs3
              (hur_adj_cons.mpr (Or.inr (hur_adj_cons.mpr (Or.inl ⟨hu_eq, hv_eq⟩)))))
          · have hv_eq2 : v = 2 := by omega
            subst hr2
            subst hu_eq
            subst hv_eq2
            exact Or.inr hur_run_232
      · -- at least four rows: the internal rows `u`, `v` both have length three
        have hv_eq : v = 3 := by
          have h' : 3 ≤ v := hmid 1 (by simp only [List.length_cons]; omega)
          omega
        exact Or.inr (hur_d3_ne_of_adj r _ hr hr3 hrows hs3
          (hur_adj_cons.mpr (Or.inr (hur_adj_cons.mpr (Or.inl ⟨hu_eq, hv_eq⟩)))))

end

end SkewMarkedFactor
