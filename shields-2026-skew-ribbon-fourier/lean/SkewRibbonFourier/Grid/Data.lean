/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Grid.MarkedSeries
import SkewRibbonFourier.OrientationFinal

/-!
# The grid data of two Schur-equal ribbons

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:columns` (`prop:orientation`
as consumed by `lem:column-comparison`, the neutral and active columns, the choice of `v`, the
set `S` of supported rows).

`gridData_of_G_eq` turns equal inventories into `GridData` (`eq:pairs`, `eq:marked`, the
orientation of `prop:orientation` after at most one turn of the second ribbon).  The columns of
`F, H, H*, F*` at a residue `0 < u < d` satisfy `column_classes`: an active column is constant,
and at a neutral residue the four columns agree and the column at `d - u` is the row reversal of
the one at `u`.  `exists_partner` is the choice of `v` for a neutral `u`.  The rows
`Sset = {i : a_{d i} ≠ 0}` are closed under `i ↦ m - i` without fixed point, have `R_i ≠ 0`, and
`p = gcd(m, S)` satisfies `3 p ≤ m`.  Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open SkewRibbonCoarsenings Finset

/-! ### The choice of `v` -/

section Partner

/-- The combinatorial core of the choice of `v` (paragraph after `lem:column-comparison`): for a
function `G` on `ℤ` of period `d`, odd, with `G u = 0` for `0 < u < d`, such that translation by
`u` does not preserve `G`, there is an active `v` with `G (v + u) ≠ G v` and `u + v < d`, or the
same for `d - u`. -/
theorem partner_aux {d : ℕ} (G : ℤ → ℤ) (hper : Function.Periodic G (d : ℤ))
    (hodd : ∀ k, G (-k) = -G k) {u : ℕ} (hu0 : 0 < u) (hud : u < d) (hGu : G u = 0)
    (hex : ∃ x : ℤ, G (x + u) ≠ G x) :
    (∃ v : ℕ, 0 < v ∧ v < d ∧ G v ≠ 0 ∧ u + v < d ∧ G ((u + v : ℕ) : ℤ) ≠ G v) ∨
    (∃ v : ℕ, 0 < v ∧ v < d ∧ G v ≠ 0 ∧ (d - u) + v < d ∧ G ((((d - u) + v : ℕ)) : ℤ) ≠ G v) := by
  have hd : (0 : ℤ) < d := by omega
  have hG0 : G 0 = 0 := by have := hodd 0; simp at this; omega
  have hred : ∀ (k n : ℤ), G (k + n * d) = G k := fun k n => (hper.int_mul n) k
  -- reduction modulo d
  have hmod : ∀ y c : ℤ, G (y % d + c) = G (y + c) := fun y c => by
    have := hred (y + c) (-(y / d))
    rw [← this]; congr 1; rw [Int.emod_def]; ring
  obtain ⟨x, hx⟩ := hex
  have e1 : G (x % d) = G x := by simpa using hmod x 0
  have e2 : G (x % d + u) = G (x + u) := hmod x u
  have hx0 : 0 ≤ x % d := Int.emod_nonneg _ hd.ne'
  have hx1 : x % d < d := Int.emod_lt_of_pos _ hd
  set v₀ := x % d with hv₀
  have hv₀ne : G (v₀ + u) ≠ G v₀ := by rw [e1, e2]; exact hx
  -- an active `v`
  have hact : ∃ v : ℤ, 0 < v ∧ v < d ∧ G v ≠ 0 ∧ G (v + u) ≠ G v := by
    by_cases h0 : G v₀ = 0
    · obtain ⟨w, hw⟩ : ∃ w : ℤ, w = (-(v₀ + u)) % d := ⟨_, rfl⟩
      have hw0 : 0 ≤ w := hw ▸ Int.emod_nonneg _ hd.ne'
      have hw1 : w < d := hw ▸ Int.emod_lt_of_pos _ hd
      have hGw : G w = G (-(v₀ + u)) := by
        have := hmod (-(v₀ + u)) 0
        rw [add_zero, add_zero] at this
        rw [hw]; exact this
      have hGw' : G w ≠ 0 := by
        rw [hGw, hodd]
        intro h; apply hv₀ne; omega
      have hGwu : G (w + u) = G (-v₀) := by
        rw [hw, hmod]; congr 1; ring
      refine ⟨w, ?_, hw1, hGw', ?_⟩
      · rcases hw0.lt_or_eq with h | h
        · exact h
        · exfalso; apply hGw'; rw [← h, hG0]
      · rw [hGwu, hodd, h0]; simpa using hGw'.symm
    · refine ⟨v₀, ?_, hx1, h0, hv₀ne⟩
      rcases hx0.lt_or_eq with h | h
      · exact h
      · exfalso; apply h0; rw [← h, hG0]
  obtain ⟨v, hv0, hvd, hGv, hGvu⟩ := hact
  lift v to ℕ using hv0.le
  have hv0' : 0 < v := by exact_mod_cast hv0
  have hvd' : v < d := by exact_mod_cast hvd
  have hGvu' : G ((u + v : ℕ) : ℤ) ≠ G v := by
    push_cast; rwa [add_comm]
  rcases lt_trichotomy (u + v) d with h | h | h
  · exact Or.inl ⟨v, hv0', hvd', hGv, h, hGvu'⟩
  · exfalso
    apply hGv
    have : (v : ℤ) = -(u : ℤ) + 1 * d := by
      have : ((u + v : ℕ) : ℤ) = d := by exact_mod_cast h
      push_cast at this; linarith
    rw [this, hred, hodd, hGu, neg_zero]
  · right
    have hv' : 0 < d - v := by omega
    refine ⟨d - v, hv', by omega, ?_, by omega, ?_⟩
    · have : ((d - v : ℕ) : ℤ) = -(v : ℤ) + 1 * d := by
        rw [Nat.cast_sub hvd'.le]; ring
      rw [this, hred, hodd]; exact neg_ne_zero.mpr hGv
    · have e3 : (((d - u) + (d - v) : ℕ) : ℤ) = -((u + v : ℕ) : ℤ) + 2 * d := by
        rw [Nat.cast_add, Nat.cast_sub hud.le, Nat.cast_sub hvd'.le]; push_cast; ring
      have e4 : ((d - v : ℕ) : ℤ) = -(v : ℤ) + 1 * d := by
        rw [Nat.cast_sub hvd'.le]; ring
      rw [e3, e4, hred, hred, hodd, hodd]
      intro h'
      apply hGvu'
      linarith

end Partner

/-! ### Cut indicators of reversals and the columns -/

section Columns

theorem cutInd_revCuts {N : ℕ} [NeZero N] {S : Finset ℕ} (hS : IsCutSet N S) (x : ZMod N) :
    cutInd N (revCuts N S) x = cutInd N S (-x) := by
  unfold cutInd
  by_cases hx : x = 0
  · subst hx
    have h0 : (0 : ℕ) ∉ S := fun h => by have := Finset.mem_Ioo.mp (hS h); omega
    have h1 : (0 : ℕ) ∉ revCuts N S := fun h => by
      obtain ⟨y, hy, hy0⟩ := revCuts_mem.mp h
      have := Finset.mem_Ioo.mp (hS hy); omega
    simp [h0, h1]
  · have hv : (-x).val = N - x.val := by have : NeZero x := ⟨hx⟩; exact ZMod.val_neg_of_ne_zero x
    have hxlt : x.val < N := ZMod.val_lt x
    have hxpos : 0 < x.val := ZMod.val_pos.mpr hx
    rw [hv]
    have : x.val ∈ revCuts N S ↔ N - x.val ∈ S := by
      rw [revCuts_mem]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have := Finset.mem_Ioo.mp (hS hy)
        have e : y = N - x.val := by omega
        rwa [← e]
      · intro h
        have := Finset.mem_Ioo.mp (hS h)
        exact ⟨N - x.val, h, by omega⟩
    simp only [this]

variable {N d m : ℕ} {F H : Finset ℕ} {bt : ZMod N → ℤ}

theorem colBit_eq_zero_or_one (S : Finset ℕ) (u j : ℕ) :
    colBit d S u j = 0 ∨ colBit d S u j = 1 := by
  unfold colBit; split_ifs <;> simp

theorem col_lt (hg : GridData N d m F H bt) {u j : ℕ} (hud : u < d) (hj : j < m) :
    u + d * j < N := by
  have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at this
  have h := hg.N_eq
  omega

theorem neZero_of_gridData (hg : GridData N d m F H bt) : NeZero N :=
  ⟨by have := hg.three_d; have := hg.three_m; rw [hg.N_eq]; positivity⟩

theorem colBit_eq_cutInd (hg : GridData N d m F H bt) {S : Finset ℕ} {u j : ℕ} (hud : u < d)
    (hj : j < m) : colBit d S u j = cutInd N S ((u + d * j : ℕ) : ZMod N) := by
  unfold colBit
  rw [cutInd_natCast (col_lt hg hud hj)]

/-- `b̃` is constant along a column. -/
theorem bt_col (hg : GridData N d m F H bt) (u j : ℕ) :
    bt ((u + d * j : ℕ) : ZMod N) = bt (u : ZMod N) := by
  have hper : IsPeriod bt d := hg.bt_least.1.2
  induction j with
  | zero => simp
  | succ j ih =>
    have : ((u + d * (j + 1) : ℕ) : ZMod N) = ((u + d * j : ℕ) : ZMod N) + (d : ZMod N) := by
      push_cast; ring
    rw [this, hper, ih]

theorem not_dvd_val_col (hg : GridData N d m F H bt) {u j : ℕ} (hu0 : 0 < u) (hud : u < d)
    (hj : j < m) : ¬ d ∣ ((u + d * j : ℕ) : ZMod N).val := by
  rw [ZMod.val_natCast_of_lt (col_lt hg hud hj)]
  intro h
  have h1 : d ∣ u := (Nat.dvd_add_left (dvd_mul_right d j)).mp h
  have := Nat.le_of_dvd hu0 h1
  omega

theorem not_dvd_val_neg_col (hg : GridData N d m F H bt) {u j : ℕ} (hu0 : 0 < u) (hud : u < d)
    (hj : j < m) : ¬ d ∣ (-((u + d * j : ℕ) : ZMod N)).val := by
  have := neZero_of_gridData hg
  have hx : ((u + d * j : ℕ) : ZMod N) ≠ 0 := by
    intro h0
    have := ZMod.val_zero (n := N) ▸ congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (col_lt hg hud hj)] at this
    have : 0 < u + d * j := by omega
    omega
  have hv : (-((u + d * j : ℕ) : ZMod N)).val = N - (u + d * j) := by
    have : NeZero ((u + d * j : ℕ) : ZMod N) := ⟨hx⟩
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt (col_lt hg hud hj)]
  rw [hv]
  intro h
  have hN : d ∣ N := ⟨m, hg.N_eq⟩
  have h2 : d ∣ u + d * j := by
    have := Nat.dvd_sub hN h
    have hle := col_lt hg hud hj
    rwa [show N - (N - (u + d * j)) = u + d * j by omega] at this
  have h1 : d ∣ u := (Nat.dvd_add_left (dvd_mul_right d j)).mp h2
  have := Nat.le_of_dvd hu0 h1
  omega

/-- The common facts about a column at a nonzero residue `u`, in terms of cut indicators at
`x = u + d j`: the first two words agree at `x` and at `-x`, and `c_x - c_{-x} = b̃(u)`. -/
theorem col_facts (hg : GridData N d m F H bt) {u j : ℕ} (hu0 : 0 < u) (hud : u < d)
    (hj : j < m) :
    cutInd N H ((u + d * j : ℕ) : ZMod N) = cutInd N F ((u + d * j : ℕ) : ZMod N) ∧
    cutInd N H (-((u + d * j : ℕ) : ZMod N)) = cutInd N F (-((u + d * j : ℕ) : ZMod N)) ∧
    cutInd N F ((u + d * j : ℕ) : ZMod N) - cutInd N F (-((u + d * j : ℕ) : ZMod N)) =
      bt (u : ZMod N) := by
  have ha := hg.a_off _ (not_dvd_val_col hg hu0 hud hj)
  have ha' := hg.a_off _ (not_dvd_val_neg_col hg hu0 hud hj)
  have hb := hg.b_off _ (not_dvd_val_col hg hu0 hud hj)
  unfold vFun at ha ha'
  unfold uFun at hb
  rw [bt_col hg] at hb
  refine ⟨by omega, by omega, by omega⟩

theorem col_H (hg : GridData N d m F H bt) {u j : ℕ} (hu0 : 0 < u) (hud : u < d) (hj : j < m) :
    colBit d H u j = colBit d F u j := by
  rw [colBit_eq_cutInd hg hud hj, colBit_eq_cutInd hg hud hj]
  exact (col_facts hg hu0 hud hj).1

theorem col_revH (hg : GridData N d m F H bt) {u j : ℕ} (hu0 : 0 < u) (hud : u < d)
    (hj : j < m) : colBit d (revCuts N H) u j = colBit d (revCuts N F) u j := by
  have := neZero_of_gridData hg
  rw [colBit_eq_cutInd hg hud hj, colBit_eq_cutInd hg hud hj, cutInd_revCuts hg.hH,
    cutInd_revCuts hg.hF]
  exact (col_facts hg hu0 hud hj).2.1

theorem col_diff (hg : GridData N d m F H bt) {u j : ℕ} (hu0 : 0 < u) (hud : u < d)
    (hj : j < m) :
    colBit d F u j - colBit d (revCuts N F) u j = bt (u : ZMod N) := by
  have := neZero_of_gridData hg
  rw [colBit_eq_cutInd hg hud hj, colBit_eq_cutInd hg hud hj, cutInd_revCuts hg.hF]
  exact (col_facts hg hu0 hud hj).2.2

/-- The column of the reversed word at `u` is the row reversal of the column at `d - u`. -/
theorem colBit_rev {S : Finset ℕ} (hS : IsCutSet N S) (hN : N = d * m) {u j : ℕ}
    (hud : u < d) (hj : j < m) : colBit d (revCuts N S) u j = colBit d S (d - u) (m - 1 - j) := by
  unfold colBit
  obtain ⟨k, rfl⟩ : ∃ k, m = j + 1 + k := ⟨m - 1 - j, by omega⟩
  have e1 : d * (j + 1 + k) = d * j + d + d * k := by ring
  have e3 : j + 1 + k - 1 - j = k := by omega
  rw [e3]
  have key : (u + d * j ∈ revCuts N S) ↔ ((d - u) + d * k ∈ S) := by
    rw [revCuts_mem]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have := Finset.mem_Ioo.mp (hS hy)
      have : y = (d - u) + d * k := by omega
      rwa [← this]
    · intro h
      have := Finset.mem_Ioo.mp (hS h)
      exact ⟨(d - u) + d * k, h, by omega⟩
  by_cases h : u + d * j ∈ revCuts N S
  · simp only [h, key.mp h, ite_true]
  · have h' : ¬ ((d - u) + d * k ∈ S) := fun h' => h (key.mpr h')
    simp only [h, h', ite_false]

/-- The columns of the four words at a residue `0 < u < d` (`sec:columns`): an active column
(`b̃ u ≠ 0`) of `F` is constant, and at a neutral residue (`b̃ u = 0`) the columns of the four words
`α, β, β*, α*` coincide and the column of `F` at `d - u` is the row reversal of the one at `u`. -/
theorem column_classes (hg : GridData N d m F H bt) {u : ℕ} (hu0 : 0 < u) (hud : u < d) :
    (bt (u : ZMod N) ≠ 0 → ∀ j j', j < m → j' < m → colBit d F u j = colBit d F u j') ∧
    (bt (u : ZMod N) = 0 → ∀ j, j < m →
      colBit d H u j = colBit d F u j ∧ colBit d (revCuts N H) u j = colBit d F u j ∧
        colBit d (revCuts N F) u j = colBit d F u j ∧
        colBit d F (d - u) (m - 1 - j) = colBit d F u j) := by
  constructor
  · intro hb j j' hj hj'
    have c1 := col_diff hg hu0 hud hj
    have c2 := col_diff hg hu0 hud hj'
    rcases colBit_eq_zero_or_one (d := d) F u j with h1 | h1 <;>
    rcases colBit_eq_zero_or_one (d := d) F u j' with h2 | h2 <;>
    rcases colBit_eq_zero_or_one (d := d) (revCuts N F) u j with h3 | h3 <;>
    rcases colBit_eq_zero_or_one (d := d) (revCuts N F) u j' with h4 | h4 <;> omega
  · intro hb j hj
    have c1 := col_diff hg hu0 hud hj
    have hrev : colBit d (revCuts N F) u j = colBit d F u j := by omega
    refine ⟨col_H hg hu0 hud hj, ?_, hrev, ?_⟩
    · rw [col_revH hg hu0 hud hj, hrev]
    · rw [← colBit_rev hg.hF hg.N_eq hud hj, hrev]

end Columns

/-! ### The choice of `v` -/

section ExistsPartner

variable {N d m : ℕ} {F H : Finset ℕ} {bt : ZMod N → ℤ}

/-- The choice of `v` (paragraph after `lem:column-comparison`): for a neutral residue `u`, there
is an active `v` with `r = u + v < d` and `b̃(r) ≠ b̃(v)`, or the same for `d - u`. -/
theorem exists_partner (hg : GridData N d m F H bt) {u : ℕ} (hu0 : 0 < u) (hud : u < d)
    (hbu : bt (u : ZMod N) = 0) :
    (∃ v : ℕ, 0 < v ∧ v < d ∧ bt (v : ZMod N) ≠ 0 ∧ u + v < d ∧
        bt ((u + v : ℕ) : ZMod N) ≠ bt (v : ZMod N)) ∨
    (∃ v : ℕ, 0 < v ∧ v < d ∧ bt (v : ZMod N) ≠ 0 ∧ (d - u) + v < d ∧
        bt (((d - u) + v : ℕ) : ZMod N) ≠ bt (v : ZMod N)) := by
  have := neZero_of_gridData hg
  have hper : IsPeriod bt d := hg.bt_least.1.2
  set G : ℤ → ℤ := fun k => bt (k : ZMod N) with hG
  have hGper : Function.Periodic G (d : ℤ) := by
    intro k; simp only [hG]; push_cast; exact hper _
  have hGodd : ∀ k, G (-k) = - G k := by
    intro k; simp only [hG]; push_cast; exact hg.bt_odd _
  have hex : ∃ x : ℤ, G (x + u) ≠ G x := by
    have hnp : ¬ IsPeriod bt u := by
      intro hp
      have := hg.bt_least.2 ⟨hu0, hp⟩
      omega
    simp only [IsPeriod, not_forall] at hnp
    obtain ⟨x, hx⟩ := hnp
    refine ⟨(x.val : ℤ), ?_⟩
    simp only [hG]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx
  have hGu : G u = 0 := by simp only [hG]; push_cast; exact hbu
  have key := partner_aux G hGper hGodd hu0 hud hGu hex
  simp only [hG] at key
  push_cast at key ⊢
  exact key

end ExistsPartner

/-! ### From `prop:orientation` to the grid data -/

section GridDataOfGEq

variable {N : ℕ} {F H : Finset ℕ}

theorem gridData_of_oriented [NeZero N] (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hG : G N F = G N H) (hor : OrientedBy N (vFun N F H) (uFun N F H)) :
    ∃ d m bt, GridData N d m F H bt := by
  obtain ⟨d, m, hN, hd, hm, bt, hodd, hne, hleast, hoff⟩ := hor
  exact ⟨d, m, bt,
    { N_eq := hN, three_d := hd, three_m := hm, hF := hF, hH := hH
      marked := marked_of_G_eq (Nat.pos_of_ne_zero (NeZero.ne N)) hF hH hG
      pairs := pairs_of_G_eq hF hH hG
      bt_odd := hodd, bt_ne := hne, bt_least := hleast
      a_off := fun i hi => (hoff i hi).1
      b_off := fun i hi => (hoff i hi).2 }⟩

theorem vFun_revCuts [NeZero N] (hH : IsCutSet N H) :
    vFun N F (revCuts N H) = uFun N F H := by
  funext x
  unfold vFun uFun
  rw [cutInd_revCuts hH]

theorem uFun_revCuts [NeZero N] (hH : IsCutSet N H) :
    uFun N F (revCuts N H) = vFun N F H := by
  funext x
  unfold vFun uFun
  rw [cutInd_revCuts hH, neg_neg]

/-- `prop:orientation` and `eq:pairs` and `eq:marked` for ribbons of equal inventory: after at most
one turn of the second ribbon, the grid data of `sec:columns`. -/
theorem gridData_of_G_eq [NeZero N] (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hG : G N F = G N H) (hne : H ≠ F) (hrev : H ≠ revCuts N F) :
    ∃ H', (H' = H ∨ H' = revCuts N H) ∧ ∃ d m bt, GridData N d m F H' bt := by
  rcases orientation_of_G_eq hF hH hG hne hrev with h | h
  · exact ⟨H, Or.inl rfl, gridData_of_oriented hF hH hG h⟩
  · have hH' := revCuts_isCutSet hH
    have hG' : G N F = G N (revCuts N H) := hG.trans (G_revCuts N H hH).symm
    refine ⟨revCuts N H, Or.inr rfl, gridData_of_oriented hF hH' hG' ?_⟩
    rw [vFun_revCuts hH, uFun_revCuts hH]
    exact h

end GridDataOfGEq

/-! ### The supported rows `S` -/

section SupportedRows

variable {N d m : ℕ} {F H : Finset ℕ} {bt : ZMod N → ℤ}

theorem mem_Sset {i : ℕ} :
    i ∈ Sset N d m F H ↔ 0 < i ∧ i < m ∧ vFun N F H ((d * i : ℕ) : ZMod N) ≠ 0 := by
  unfold Sset
  simp [Finset.mem_filter, Finset.mem_Ioo, and_assoc]

/-- The cut difference `a = c - f` is odd (`eq:pairs`). -/
theorem vFun_neg (hg : GridData N d m F H bt) (x : ZMod N) :
    vFun N F H (-x) = - vFun N F H x := by
  have := hg.pairs x
  unfold vFun
  omega

theorem natCast_mul_sub_eq_neg (hg : GridData N d m F H bt) {i : ℕ} (him : i ≤ m) :
    ((d * (m - i) : ℕ) : ZMod N) = -((d * i : ℕ) : ZMod N) := by
  have : ((d * (m - i) : ℕ) : ZMod N) + ((d * i : ℕ) : ZMod N) = 0 := by
    rw [← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel him, ← hg.N_eq]
    exact ZMod.natCast_self N
  exact eq_neg_of_add_eq_zero_left this

/-- `S` is closed under `i ↦ m - i`. -/
theorem Sset_symm (hg : GridData N d m F H bt) {i : ℕ} (hi : i ∈ Sset N d m F H) :
    m - i ∈ Sset N d m F H := by
  rw [mem_Sset] at hi ⊢
  obtain ⟨h0, h1, h2⟩ := hi
  refine ⟨by omega, by omega, ?_⟩
  rw [natCast_mul_sub_eq_neg hg h1.le, vFun_neg hg]
  exact neg_ne_zero.mpr h2

/-- `S` has no fixed point of `i ↦ m - i`. -/
theorem Sset_no_fixed (hg : GridData N d m F H bt) {i : ℕ} (hi : i ∈ Sset N d m F H) :
    2 * i ≠ m := by
  rw [mem_Sset] at hi
  obtain ⟨h0, h1, h2⟩ := hi
  intro h
  have e : ((d * (m - i) : ℕ) : ZMod N) = ((d * i : ℕ) : ZMod N) := by
    congr 2; omega
  have := natCast_mul_sub_eq_neg hg h1.le
  rw [e] at this
  have h3 := vFun_neg hg ((d * i : ℕ) : ZMod N)
  rw [← this] at h3
  apply h2
  omega

/-- `S` is nonempty when the two ribbons differ. -/
theorem Sset_nonempty (hg : GridData N d m F H bt) (hne : H ≠ F) :
    (Sset N d m F H).Nonempty := by
  have := neZero_of_gridData hg
  have hv : vFun N F H ≠ 0 := (vFun_ne_zero_iff hg.hF hg.hH).mpr hne
  obtain ⟨x, hx⟩ : ∃ x, vFun N F H x ≠ 0 := by
    by_contra hcon
    apply hv
    funext y
    by_contra h'
    exact hcon ⟨y, h'⟩
  have hdx : d ∣ x.val := by
    by_contra h
    exact hx (hg.a_off x h)
  obtain ⟨i, hi⟩ := hdx
  have hxlt : x.val < N := ZMod.val_lt x
  have hd : 0 < d := by have := hg.three_d; omega
  have hxe : x = ((d * i : ℕ) : ZMod N) := by
    rw [← hi, ZMod.natCast_zmod_val]
  refine ⟨i, mem_Sset.mpr ⟨?_, ?_, hxe ▸ hx⟩⟩
  · rcases Nat.eq_zero_or_pos i with rfl | h
    · exfalso; apply hx
      have : x = 0 := by rw [hxe]; simp
      subst this
      unfold vFun; rw [cutInd_zero hg.hF, cutInd_zero hg.hH]; rfl
    · exact h
  · have : d * i < d * m := by rw [← hi, ← hg.N_eq]; exact hxlt
    exact Nat.lt_of_mul_lt_mul_left this

/-- The gcd `p = gcd(m, S)` of `sec:columns`. -/
noncomputable def Sgcd (N d m : ℕ) (F H : Finset ℕ) : ℕ :=
  Nat.gcd m ((Sset N d m F H).gcd id)

theorem Sgcd_dvd_m : Sgcd N d m F H ∣ m := Nat.gcd_dvd_left _ _

theorem Sgcd_dvd {i : ℕ} (hi : i ∈ Sset N d m F H) : Sgcd N d m F H ∣ i :=
  (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hi)

theorem Sgcd_pos (hm : 0 < m) : 0 < Sgcd N d m F H := Nat.gcd_pos_of_pos_left _ hm

/-- `m / p ≥ 3` (`sec:columns`, after the definition of `S`). -/
theorem three_mul_Sgcd_le (hg : GridData N d m F H bt) (hne : H ≠ F) :
    3 * Sgcd N d m F H ≤ m := by
  obtain ⟨i, hi⟩ := Sset_nonempty hg hne
  have hi' := Sset_symm hg hi
  have hno := Sset_no_fixed hg hi
  have hm := mem_Sset.mp hi
  obtain ⟨a, ha⟩ := Sgcd_dvd hi
  obtain ⟨b, hb⟩ := Sgcd_dvd hi'
  have hp : 0 < Sgcd N d m F H := Sgcd_pos (by have := hg.three_m; omega)
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha; omega
    · exact h
  have hm1 := mem_Sset.mp hi'
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · simp at hb; omega
    · exact h
  have hab : a ≠ b := by
    intro h; subst h; apply hno; omega
  have hab3 : 3 ≤ a + b := by omega
  have : m = Sgcd N d m F H * (a + b) := by
    have := Nat.mul_add (Sgcd N d m F H) a b
    omega
  calc 3 * Sgcd N d m F H ≤ (a + b) * Sgcd N d m F H := Nat.mul_le_mul_right _ hab3
    _ = Sgcd N d m F H * (a + b) := mul_comm _ _
    _ = m := this.symm

theorem three_le_div_Sgcd (hg : GridData N d m F H bt) (hne : H ≠ F) :
    3 ≤ m / Sgcd N d m F H := by
  have hp : 0 < Sgcd N d m F H := Sgcd_pos (by have := hg.three_m; omega)
  exact (Nat.le_div_iff_mul_le hp).mpr (three_mul_Sgcd_le hg hne)

/-- Every supported row of `S` has `R_i ≠ 0` (`sec:columns`, after the definition of `S`). -/
theorem Sset_supported (hg : GridData N d m F H bt) {i : ℕ} (hi : i ∈ Sset N d m F H) :
    Rcoef d F H i ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := mem_Sset.mp hi
  exact S_supported hg h0 h1 h2

end SupportedRows

/-! ### Non-vacuity -/

/-- `GridData` is inhabited: the ribbons `(1, 2) ∘ (1, 2)` and `(2, 1) ∘ (1, 2)` of weight `9`
have equal inventories, so `gridData_of_G_eq` applies. -/
theorem gridData_nonempty :
    ∃ (N d m : ℕ) (F H : Finset ℕ) (bt : ZMod N → ℤ), GridData N d m F H bt := by
  obtain ⟨hF, hH, hG, hne, hrev⟩ := converse_inventory (d := 3) (m := 3) le_rfl le_rfl
  have : NeZero (3 * 3) := ⟨by norm_num⟩
  obtain ⟨H', -, d, m, bt, hg⟩ := gridData_of_G_eq hF hH hG hne hrev
  exact ⟨3 * 3, d, m, _, H', bt, hg⟩

end Grid

end SkewRibbonFourier
