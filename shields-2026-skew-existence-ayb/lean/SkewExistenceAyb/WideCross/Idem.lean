/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Ends
import SkewExistenceAyb.Placements.CellDiag

/-!
# Compensated idempotence on a cell

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, at `H = 0`.

* `diag_identity`: the diagonal of compensated idempotence off the grid.
* `idem_cells`: a phase at which two cells have different diagonal entries has `Φ₀ = 0`.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- **Compensated idempotence at a diagonal position**: the two triple sums of the individual and
difference entries. -/
theorem diag_identity {F G : Diagram} {l : ℕ} (h : Coequal F G l) (B : Board HField)
    (Bl : B.l = l) (Bc : B.C = SkewExistenceAyb.ent (cM h.left h.span_left))
    (reach : ∀ i j, i + j < l → SkewExistenceAyb.ent h.xM i j = 0)
    (μ0 : coeff 0 (wS h.left * hS) = 1) {x : ℕ} (xl : x < l) :
    -(∑ j ∈ range (l + 1), ∑ s ∈ range (l + 1), if x ≤ s ∧ s ≤ j ∧ j ≤ l then
          B.ent x j * coeff (j - s) (wS h.left * hS) * SkewExistenceAyb.ent h.xM s (l - x)
        else 0)
      - ∑ j ∈ range (l + 1), ∑ s ∈ range (l + 1), (if s ≤ j ∧ j ≤ x then
          SkewExistenceAyb.ent h.xM x (l - j) * coeff (j - s) (wS h.left * hS) * B.ent s x
        else 0)
      = SkewExistenceAyb.ent h.xM x (l - x)
        + SkewExistenceAyb.ent h.xM x (l - x) * SkewExistenceAyb.ent h.xM x (l - x) := by
  set Y : ℕ → ℕ → HField := SkewExistenceAyb.ent h.xM with hY
  set μ : ℕ → HField := fun d => coeff d (wS h.left * hS) with hμ
  change -(∑ j ∈ range (l + 1), ∑ s ∈ range (l + 1), if x ≤ s ∧ s ≤ j ∧ j ≤ l then
        B.ent x j * μ (j - s) * Y s (l - x) else 0)
    - ∑ j ∈ range (l + 1), ∑ s ∈ range (l + 1), (if s ≤ j ∧ j ≤ x then
        Y x (l - j) * μ (j - s) * B.ent s x else 0)
    = Y x (l - x) + Y x (l - x) * Y x (l - x)
  replace μ0 : μ 0 = 1 := μ0
  have cval : ∀ x j : ℕ, j ≤ l →
      B.ent x j = SkewExistenceAyb.ent (cM h.left h.span_left) x (l - j) := by
    intro x j jl
    change cint B.C (x : ℤ) ((B.l : ℤ) - j) = _
    unfold cint
    rw [Bl, Bc, ite_eq_left (by omega), Int.toNat_natCast,
      show ((l : ℤ) - j).toNat = l - j by omega]
  have H := congrFun (congrFun h.xM_idempotence ⟨x, by omega⟩) ⟨l - x, by omega⟩
  have three : ∀ (P Q : Matrix (Fin (l + 1)) (Fin (l + 1)) HField) (a b : Fin (l + 1)),
      (P * h.compensator * Q) a b
        = ∑ j ∈ range (l + 1), ∑ s ∈ range (l + 1), if s ≤ j then
            SkewExistenceAyb.ent P a.val (l - j) * μ (j - s)
              * SkewExistenceAyb.ent Q s b.val else 0 := by
    intro P Q a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, sum_mul]
    rw [sum_comm]
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ s ∈ range (l + 1), if s ≤ j then
      SkewExistenceAyb.ent P a.val (l - j) * μ (j - s) * SkewExistenceAyb.ent Q s b.val else 0),
      ← Equiv.sum_comp Fin.revPerm (fun p => ∑ s, P a p * h.compensator p s * Q s b)]
    refine sum_congr rfl fun j _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun s => if s ≤ j.val then
      SkewExistenceAyb.ent P a.val (l - j.val) * μ (j.val - s)
        * SkewExistenceAyb.ent Q s b.val else 0)]
    refine sum_congr rfl fun s _ => ?_
    have hj := j.isLt
    have v : (Fin.revPerm j).val = l - j.val := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [compensator_apply, v]
    have hs := s.isLt
    by_cases c : s.val ≤ j.val
    · rw [ite_eq_left (by omega), ite_eq_left c, show l - (l - j.val) - s.val = j.val - s.val
        by omega, ent_of_lt P a.isLt (by omega), ent_of_lt Q hs b.isLt]
      congr 2
      congr 1
      exact Fin.ext v
    · rw [ite_eq_right (by omega), ite_eq_right c, mul_zero, zero_mul]
  rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, three, three, three] at H
  have eX : h.xM ⟨x, by omega⟩ ⟨l - x, by omega⟩ = Y x (l - x) := by
    rw [hY, ent_of_lt _ (by omega) (by omega)]
  rw [eX] at H
  have t1 : ∑ j ∈ range (l + 1), ∑ s ∈ range (l + 1), (if s ≤ j then
        SkewExistenceAyb.ent (cM h.left h.span_left) x (l - j) * μ (j - s)
          * Y s (l - x) else 0)
      = ∑ j ∈ range (l + 1), ∑ s ∈ range (l + 1), if x ≤ s ∧ s ≤ j ∧ j ≤ l then
          B.ent x j * μ (j - s) * Y s (l - x) else 0 := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun s _ => ?_
    have jl : j ≤ l := by have := mem_range.1 hj; omega
    by_cases c1 : x ≤ s
    · by_cases c2 : s ≤ j
      · rw [ite_eq_left c2, ite_eq_left ⟨c1, c2, jl⟩, cval _ _ jl]
      · rw [ite_eq_right c2, ite_eq_right fun d => c2 d.2.1]
    · rw [show Y s (l - x) = 0 from reach s (l - x) (by omega), mul_zero, ite_self,
        ite_eq_right fun d => c1 d.1]
  have t2 : ∑ j ∈ range (l + 1), ∑ s ∈ range (l + 1), (if s ≤ j then
        Y x (l - j) * μ (j - s)
          * SkewExistenceAyb.ent (cM h.left h.span_left) s (l - x) else 0)
      = ∑ j ∈ range (l + 1), ∑ s ∈ range (l + 1), if s ≤ j ∧ j ≤ x then
          Y x (l - j) * μ (j - s) * B.ent s x else 0 := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun s _ => ?_
    have jl : j ≤ l := by have := mem_range.1 hj; omega
    by_cases c1 : j ≤ x
    · by_cases c2 : s ≤ j
      · rw [ite_eq_left c2, ite_eq_left ⟨c2, c1⟩, cval _ _ (show x ≤ l by omega)]
      · rw [ite_eq_right c2, ite_eq_right fun d => c2 d.1]
    · rw [show Y x (l - j) = 0 from reach x (l - j) (by omega), zero_mul, zero_mul, ite_self,
        ite_eq_right fun d => c1 d.2]
  have t3 : ∑ j ∈ range (l + 1), ∑ s ∈ range (l + 1), (if s ≤ j then
        Y x (l - j) * μ (j - s) * Y s (l - x) else 0)
      = Y x (l - x) * Y x (l - x) := by
    rw [sum_eq_single x, sum_eq_single x]
    · rw [ite_eq_left le_rfl, Nat.sub_self, μ0, mul_one]
    · intro s _ ne
      split_ifs with c
      · rw [show Y s (l - x) = 0 from reach s (l - x) (by omega), mul_zero]
      · rfl
    · exact fun c => absurd (mem_range.2 (by omega)) c
    · intro j hj ne
      have jl : j ≤ l := by have := mem_range.1 hj; omega
      refine sum_eq_zero fun s _ => ?_
      split_ifs with c
      · by_cases c1 : j < x
        · rw [show Y s (l - x) = 0 from reach s (l - x) (by omega), mul_zero]
        · rw [show Y x (l - j) = 0 from reach x (l - j) (by omega), zero_mul, zero_mul]
      · rfl
    · exact fun c => absurd (mem_range.2 (by omega)) c
  rw [t1, t2, t3] at H
  exact H

/-- Series with the same inverses below `n` agree below `n`. -/
private theorem coeff_congr_of_inv {f f' : PowerSeries HField} (c : PowerSeries.constantCoeff f ≠ 0)
    (c' : PowerSeries.constantCoeff f' ≠ 0) {n : ℕ} (e : ∀ m < n, coeff m f⁻¹ = coeff m f'⁻¹) :
    ∀ m < n, coeff m f = coeff m f' := by
  have d : (PowerSeries.X : PowerSeries HField) ^ n ∣ f'⁻¹ - f⁻¹ :=
    PowerSeries.X_pow_dvd_iff.2 fun m hm => by rw [map_sub, e m hm, sub_self]
  have id : f - f' = f * f' * (f'⁻¹ - f⁻¹) := by
    rw [mul_sub, mul_assoc, PowerSeries.mul_inv_cancel _ c', mul_one, mul_comm f, mul_assoc,
      PowerSeries.mul_inv_cancel _ c, mul_one]
  have := PowerSeries.X_pow_dvd_iff.1 (id ▸ d.mul_left (f * f'))
  intro m hm
  exact sub_eq_zero.1 (by rw [← map_sub]; exact this m hm)

omit [NeZero g] in
/-- The weights of the compensator of a domain are those of the word below `g`. -/
private theorem domain_weights {a l : ℕ} {D D' : Diagram} (S : Domain h 0 g Φ a l D D') {m : ℕ}
    (mg : m < g) : coeff m (wS S.pair.left * hS) = coeff m (wS h.left * hS) := by
  have w := coeff_congr_of_inv (constantCoeff_wS S.pair.left) (constantCoeff_wS h.left) S.weights
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun ab hab => ?_
  have := mem_antidiagonal.1 hab
  rw [w ab.1 (by omega)]

private theorem compensator_constant {F : Diagram} (hF : IsConnectedSkew F) :
    coeff 0 (wS hF * hS) = (1 : HField) := by
  have w0 : coeff 0 (wS hF) = 1 := by
    rw [coeff_wS, pairedW]
    simp [uA_zero]
  have h0 : coeff 0 (hS : PowerSeries HField) = 1 := by
    rw [hS, PowerSeries.coeff_mk, hK, hPos_zero, map_one]
  simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton, w0, h0, mul_one]

/-- The two triangular sums of compensated idempotence in the private cell. -/
noncomputable def cellTrace (U : PowerSeries HField) (Φ : ℕ → ZMod g → HField)
    (C : ℕ → ℕ → HField) (r : ℕ) : HField :=
  -(∑ v ∈ range g, ∑ u ∈ range (v + 1),
      if r + v < g then C r (r + v) * coeff (v - u) U * Φ u ((r : ZMod g) + u) else 0)
    - ∑ v ∈ range g, ∑ u ∈ range (v + 1),
      if v < r then Φ u r * coeff (v - u) U * C (r - v) r else 0

omit [NeZero g] in
/-- The diagonal identity read in an actual walled cell of a domain, in the root's two units. -/
theorem cell_line_of_walls {a l κ r : ℕ} {D D' : Diagram} (S : Domain h 0 g Φ a l D D')
    (fit : κ * g + g ≤ l) (LW : LeftWall (domBoard S) g κ) (RW : RightWall (domBoard S) g κ)
    (C : ℕ → ℕ → HField) (ent : ∀ x y, 0 < x → x < g → 0 < y → y < g →
      (domBoard S).ent (κ * g + x : ℕ) (κ * g + y : ℕ) = C x y)
    (r0 : 0 < r) (rg : r < g) :
    cellTrace (wS h.left * hS) Φ C r = Φ 0 r + Φ 0 r * Φ 0 r := by
  unfold cellTrace
  have g0 : 0 < g := by omega
  have mu0 := compensator_constant h.left
  set Bd := domBoard S with hBd
  set x := κ * g + r with hx
  have xl : x < l := by omega
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have cx : (x : ZMod g) = r := by
    rw [hx, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left g κ), zero_add]
  have offx : ∀ i, (i : ZMod g) = r → (i : ZMod g) ≠ 0 := fun i ei c => by
    rw [ei, ZMod.natCast_eq_zero_iff] at c
    have := Nat.le_of_dvd r0 c
    omega
  have muD : ∀ m < g, coeff m (wS S.pair.left * hS) = coeff m (wS h.left * hS) :=
    fun m mg => domain_weights S mg
  have Yarm : ∀ u i, i ≤ l → u ≤ i →
      SkewExistenceAyb.ent S.pair.xM i (l + u - i) = Bd.arm u i := by
    intro u i il ui
    change _ = armF (SkewExistenceAyb.ent S.pair.xM) l 0 u i
    unfold armF
    rw [ite_eq_left (by omega), Nat.sub_zero]
  have arms : ∀ u < g, ∀ i ≤ l, u ≤ i → (i : ZMod g) = (r : ZMod g) + u ∨ (u = 0 ∧ i = x) →
      Bd.arm u i = Φ u i := by
    intro u ug i il ui c
    refine S.lists.board_arms lz u ug i (by omega) il ?_
    rcases c with c | ⟨u0, ix⟩
    · by_cases u0 : u = 0
      · refine Or.inl (offx i ?_)
        rw [c, u0, Nat.cast_zero, add_zero]
      · exact Or.inr u0
    · exact Or.inl (offx i (by rw [ix, cx]))
  have diag : SkewExistenceAyb.ent S.pair.xM x (l - x) = Φ 0 r := by
    have a := Yarm 0 x xl.le (Nat.zero_le _)
    rw [Nat.add_zero] at a
    rw [a, arms 0 g0 x xl.le (Nat.zero_le _) (Or.inr ⟨rfl, rfl⟩), cx]
  have id := diag_identity S.pair Bd rfl rfl (fun i j c => S.lists.reach i j (by omega))
    (by rw [muD 0 g0, mu0]) xl
  rw [diag] at id
  rw [← id]
  congr 1
  · congr 1
    rw [sum_triangle_up (x := x) (g := g) _ fun j s ne => ?_]
    swap
    · simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at ne
      obtain ⟨⟨c1, c2, c3⟩, ne⟩ := ne
      refine ⟨c1, c2, ?_, by omega⟩
      by_contra big
      refine ne ?_
      rw [show Bd.ent (x : ℕ) (j : ℕ) = 0 from
        RW _ _ (by omega) (by omega) (by omega), zero_mul, zero_mul]
    refine sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_
    have vg := mem_range.1 hv
    have uv := mem_range.1 hu
    by_cases c : r + v < g
    swap
    · rw [ite_eq_right c]
      split_ifs with c'
      · rw [show Bd.ent (x : ℕ) ((x + v : ℕ) : ℤ) = 0 from
          RW _ _ (by omega) (by omega) (by omega), zero_mul, zero_mul]
      · rfl
    have xv : x + v ≤ l := by omega
    rw [ite_eq_left c, ite_eq_left ⟨by omega, by omega, xv⟩,
      show x + v - (x + u) = v - u by omega, muD _ (by omega)]
    have c1 : Bd.ent (x : ℕ) ((x + v : ℕ) : ℤ) = C r (r + v) := by
      rw [show x + v = κ * g + (r + v) by omega]
      exact ent r (r + v) r0 rg (by omega) c
    have a := Yarm u (x + u) (by omega) (by omega)
    rw [show l + u - (x + u) = l - x by omega] at a
    rw [c1, a, arms u (by omega) (x + u) (by omega) (by omega)
      (Or.inl (by rw [Nat.cast_add, cx])), Nat.cast_add, cx]
  · rw [sum_triangle_down (x := x) (g := g) (by omega) _ fun j s ne => ?_]
    swap
    · simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at ne
      obtain ⟨⟨c1, c2⟩, ne⟩ := ne
      have low : κ * g < s := by
        by_contra low
        refine ne ?_
        rw [show Bd.ent (s : ℕ) (x : ℕ) = 0 from
          LW _ _ (by omega) (by omega) (by omega), mul_zero]
      exact ⟨c1, c2, by omega, by omega⟩
    refine sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_
    have vg := mem_range.1 hv
    have uv := mem_range.1 hu
    by_cases c : v < r
    swap
    · rw [ite_eq_right c]
      split_ifs with c'
      · rw [show Bd.ent ((x - v : ℕ) : ℤ) (x : ℕ) = 0 from
          LW _ _ (by omega) (by omega) (by omega), mul_zero]
      · rfl
    rw [ite_eq_left c, ite_eq_left ⟨by omega, by omega⟩,
      show x - u - (x - v) = v - u by omega, muD _ (by omega)]
    have c1 : Bd.ent ((x - v : ℕ) : ℤ) (x : ℕ) = C (r - v) r := by
      rw [show x - v = κ * g + (r - v) by omega]
      exact ent (r - v) r (by omega) (by omega) r0 rg
    have a := Yarm u x xl.le (by omega)
    rw [show l + u - x = l - (x - u) by omega] at a
    rw [c1, a]
    have av : Bd.arm u x = Φ u x :=
      S.lists.board_arms lz u (by omega) x (by omega) xl.le (Or.inl (offx x cx))
    rw [av, cx]

private theorem cell_line (E : Setting h 0 g q M d Φ B₀) {k r : ℕ} (hk : k < M) (r0 : 0 < r)
    (rg : r < g) :
    cellTrace (wS h.left * hS) Φ (sq E k) r = Φ 0 r + Φ 0 r * Φ 0 r := by
  have g0 := E.g0
  have kN := E.cell_le hk
  obtain ⟨a, l, D, D', S, ak, kl, words, small⟩ :=
    exists_cell_domain E.lists E.chain E.dvdN E.two_le (I := k * g) (J := k * g + g) kN (by omega)
  obtain ⟨α, hα⟩ := S.dvd_offset
  have αk : α ≤ k := by
    have : α * g ≤ k * g := by rw [mul_comm α, ← hα]; exact ak
    exact le_of_mul_le_mul_right this g0
  have e : (k - α) * g + a = k * g := by
    rw [hα, mul_comm g α, ← add_mul, Nat.sub_add_cancel αk]
  have fit : (k - α) * g + g ≤ l := by omega
  obtain ⟨LW, RW, ent⟩ := dom_sq_free E hk S words e fit
    fun a' l' It lt gl c => small a' l' It lt gl ⟨by omega, by omega⟩
  exact cell_line_of_walls S fit LW RW (sq E k) ent r0 rg

omit [NeZero g] in
/-- In two equal diagonal traces with identical strict entries, the difference of
the diagonal entries is annihilated by the leading profile. -/
theorem idem_of_cell_traces {r : ℕ} (r0 : 0 < r) (rg : r < g) (C C' : ℕ → ℕ → HField)
    (strict : ∀ x y, 0 < x → x < y → y < g → C x y = C' x y)
    (line : cellTrace (wS h.left * hS) Φ C r = cellTrace (wS h.left * hS) Φ C' r) :
    Φ 0 r * (C r r - C' r r) = 0 := by
  have g0 : 0 < g := by omega
  have mu0 := compensator_constant h.left
  unfold cellTrace at line
  -- only the diagonal terms depend on the cell
  set c : HField := Φ 0 r * (C r r - C' r r) with hc
  have one : ∀ (f f' : ℕ → ℕ → HField), (∀ v < g, ∀ u < v + 1, v ≠ 0 → f v u = f' v u) →
      f 0 0 - f' 0 0 = c → ∑ v ∈ range g, ∑ u ∈ range (v + 1), f v u
        - ∑ v ∈ range g, ∑ u ∈ range (v + 1), f' v u = c := by
    intro f f' same base
    rw [← sum_sub_distrib, sum_eq_single 0]
    · rwa [sum_range_one, sum_range_one]
    · intro v hv v0
      rw [sub_eq_zero]
      exact sum_congr rfl fun u hu => same v (mem_range.1 hv) u (mem_range.1 hu) v0
    · exact fun n => absurd (mem_range.2 g0) n
  have up := one
    (fun v u => if r + v < g then C r (r + v) * coeff (v - u) (wS h.left * hS)
      * Φ u ((r : ZMod g) + u) else 0)
    (fun v u => if r + v < g then C' r (r + v) * coeff (v - u) (wS h.left * hS)
      * Φ u ((r : ZMod g) + u) else 0)
    (fun v _ u _ v0 => by
      split_ifs with c'
      · rw [strict _ _ r0 (by omega) c']
      · rfl)
    (by
      rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_zero, Nat.sub_zero, mu0,
        Nat.cast_zero, add_zero, hc]
      ring)
  have dn := one
    (fun v u => if v < r then Φ u r * coeff (v - u) (wS h.left * hS) * C (r - v) r else 0)
    (fun v u => if v < r then Φ u r * coeff (v - u) (wS h.left * hS) * C' (r - v) r else 0)
    (fun v _ u _ v0 => by
      split_ifs with c'
      · rw [strict _ _ (show 0 < r - v by omega) (by omega) rg]
      · rfl)
    (by
      rw [ite_eq_left r0, ite_eq_left r0, Nat.sub_zero, Nat.sub_zero, mu0, hc]
      ring)
  have two : c + c = 0 := by linear_combination -line - up - dn
  rwa [← two_mul, mul_eq_zero, or_iff_right (two_ne_zero)] at two

/-- **Compensated idempotence on two cells**: at a phase where the diagonal entries of two cells
differ, the leading list vanishes. -/
theorem idem_cells (E : Setting h 0 g q M d Φ B₀) {k k' r : ℕ} (hk : k < M) (hk' : k' < M)
    (r0 : 0 < r) (rg : r < g) : Φ 0 r * (sq E k r r - sq E k' r r) = 0 :=
  idem_of_cell_traces (h := h) r0 rg (sq E k) (sq E k') (fun _ _ => sq_strict E hk hk')
    ((cell_line E hk r0 rg).trans (cell_line E hk' r0 rg).symm)

end SkewExistenceAyb.WideCross
