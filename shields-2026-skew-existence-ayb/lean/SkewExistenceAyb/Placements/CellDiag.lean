/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellRowWords

/-!
# Compensated idempotence on the diagonal, and the diagonal entries

`subsec:empty-colors`, `n = 0`: `2 B_x (c(x,x) - c(x',x')) = 0` for translates `x'` of a position
`x` off the grid (`Coequal.xM_idempotence`).  `diag_of_crossing` puts the steps together.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Top SkewGluing SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

/-- A sum over the triangle `x ≤ q ≤ j < x + g`. -/
theorem sum_triangle_up {K : Type*} [AddCommMonoid K] {x g L : ℕ} (f : ℕ → ℕ → K)
    (supp : ∀ j q, f j q ≠ 0 → x ≤ q ∧ q ≤ j ∧ j < x + g ∧ j < L) :
    ∑ j ∈ range L, ∑ q ∈ range L, f j q
      = ∑ v ∈ range g, ∑ u ∈ range (v + 1), f (x + v) (x + u) := by
  classical
  rw [← sum_product', sum_sigma']
  refine (sum_bij_ne_zero (fun p _ _ => (x + p.1, x + p.2)) (fun p hp hne => ?_)
    (fun p hp _ p' hp' _ e => ?_) (fun y hy hne => ?_) fun p hp hne => rfl).symm
  · obtain ⟨-, h2, -, h4⟩ := supp _ _ hne
    simp only [mem_product, mem_range]
    omega
  · obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := p'
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    rfl
  · obtain ⟨j, q⟩ := y
    obtain ⟨h1, h2, h3, h4⟩ := supp j q hne
    have e1 : x + (j - x) = j := by omega
    have e2 : x + (q - x) = q := by omega
    refine ⟨⟨j - x, q - x⟩, ?_, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]
      omega
    · change f (x + (j - x)) (x + (q - x)) ≠ 0
      rwa [e1, e2]
    · change (x + (j - x), x + (q - x)) = (j, q)
      rw [e1, e2]

/-- A sum over the triangle `x - g < q ≤ j ≤ x`, with vanishing at index `0`. -/
theorem sum_triangle_down {K : Type*} [AddCommMonoid K] {x g L : ℕ} (xL : x < L) (f : ℕ → ℕ → K)
    (supp : ∀ j q, f j q ≠ 0 → q ≤ j ∧ j ≤ x ∧ x < q + g ∧ 0 < q) :
    ∑ j ∈ range L, ∑ q ∈ range L, f j q
      = ∑ v ∈ range g, ∑ u ∈ range (v + 1), f (x - u) (x - v) := by
  classical
  rw [← sum_product', sum_sigma']
  refine (sum_bij_ne_zero (fun p _ _ => (x - p.2, x - p.1)) (fun p hp hne => ?_)
    (fun p hp hne p' hp' hne' e => ?_) (fun y hy hne => ?_) fun p hp hne => rfl).symm
  · simp only [mem_product, mem_range]
    omega
  · have s1 := supp _ _ hne
    have s2 := supp _ _ hne'
    simp only [mem_sigma, mem_range] at hp hp'
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := p'
    simp only [Prod.mk.injEq] at e s1 s2 hp hp'
    obtain ⟨e1, e2⟩ := e
    obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    rfl
  · obtain ⟨j, q⟩ := y
    obtain ⟨h1, h2, h3, h4⟩ := supp j q hne
    have e1 : x - (x - j) = j := by omega
    have e2 : x - (x - q) = q := by omega
    refine ⟨⟨x - q, x - j⟩, ?_, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]
      omega
    · change f (x - (x - j)) (x - (x - q)) ≠ 0
      rwa [e1, e2]
    · change (x - (x - j), x - (x - q)) = (j, q)
      rw [e1, e2]

variable {N g q M : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.turn.xM i j = 0} {φ : PowerSeries HField}

theorem compensator_apply {F G : Diagram} (h : Coequal F G N) (p s : Fin (N + 1)) :
    h.compensator p s = if s.val + p.val ≤ N then
      coeff (N - p.val - s.val) (wS h.left * hS) else 0 := by
  have e : h.compensator p s = (toep N (wS h.left) * toep N hS) p.rev s := rfl
  rw [e, toep_mul]
  simp only [toep, of_apply]
  have hp := p.isLt
  have v : p.rev.val = N - p.val := by simp only [Fin.val_rev]; omega
  by_cases c : s.val + p.val ≤ N
  · rw [ite_eq_left c, ite_eq_left (show s ≤ p.rev by rw [Fin.le_def, v]; omega), v]
  · rw [ite_eq_right c, ite_eq_right fun d => c (by rw [Fin.le_def, v] at d; omega)]

/-- **Compensated idempotence on the diagonal**: `2 B_x (c(x,x) - c(x',x')) = 0` for `x` off the
grid and `x'` its translate, `B_x` the leading list. -/
theorem idem_diag [NeZero g] (S : AtStable g 0 q M h hr) (T : Stable N g 0 h hr φ) {m r : ℕ}
    (r0 : 0 < r) (rg : r < g) (mM : m < M) :
    let B₀ := h.turn.board 0 hr
    2 * wordList g h hr 0 r
      * (B₀.ent ((m * g + r : ℕ) : ℤ) (m * g + r : ℕ) - B₀.ent (r : ℕ) (r : ℕ)) = 0 := by
  intro B₀
  have C := cellBoard S T
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have h5 := T.five
  have gdvd : g ∣ N := T.dvd
  have Bl : B₀.l = N := rfl
  set c : ℕ → ℕ → HField := fun x j => B₀.ent x j with hc
  set Y : ℕ → ℕ → HField := SkewExistenceAyb.ent h.turn.xM with hY
  set μ : ℕ → HField := fun d => coeff d (wS h.turn.left * hS) with hμ
  have μ0 : μ 0 = 1 := by
    have w0 : coeff 0 (wS h.turn.left) = 1 := by
      rw [coeff_wS, pairedW]
      simp [uA_zero]
    have h0 : coeff 0 hS = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [hS, PowerSeries.constantCoeff_mk, hK]
      simp [hPos]
    simp only [hμ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton, w0, h0,
      mul_one]
  have cval : ∀ x j : ℕ, c x j
      = if j ≤ N then SkewExistenceAyb.ent (cM h.turn.left h.turn.span_left) x (N - j)
        else 0 := by
    intro x j
    change cint _ (x : ℤ) ((N : ℤ) - j) = _
    unfold cint
    by_cases hj : j ≤ N
    · rw [ite_eq_left (by omega), ite_eq_left hj, Int.toNat_natCast,
        show ((N : ℤ) - j).toNat = N - j by omega]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right hj]
  have row0 : ∀ j, c 0 j = 0 := fun j => by
    rw [cval]
    split_ifs
    exacts [ent_cM_row_zero _ _ _, rfl]
  have col0 : ∀ x, c x N = 0 := fun x => by
    rw [cval, ite_eq_left le_rfl, Nat.sub_self]
    exact ent_cM_col_zero _ _ _
  have Ylow : ∀ i j, i + j < N → Y i j = 0 := fun i j hij => hr i j (by omega)
  have Yarm : ∀ u i, i ≤ N → u ≤ i → Y i (N + u - i) = B₀.arm u i := by
    intro u i hi ui
    change _ = armF (SkewExistenceAyb.ent h.turn.xM) N 0 u i
    unfold armF
    rw [ite_eq_left (by omega), Nat.sub_zero]
  have zeroc : ∀ x j : ℕ, x + g ≤ j → ¬g ∣ x → c x j = 0 := by
    intro x j hj off
    obtain ⟨R, hR⟩ : ∃ R : ℕ, j = x + R := ⟨j - x, by omega⟩
    subst hR
    change B₀.ent (x : ℤ) ((x + R : ℕ) : ℤ) = 0
    rw [Nat.cast_add]
    rcases (show g ≤ R by omega).lt_or_eq with big | eq
    · exact C.large _ _ big
    refine C.meet _ _ (by omega) ⟨(x / g + 1 : ℕ), ?_, ?_⟩ (Or.inl fun d =>
      off (Int.natCast_dvd_natCast.1 d))
    all_goals
      have h1 := Nat.div_add_mod x g
      have h2 := Nat.mod_lt x g0
      have e : (x / g + 1) * g = g * (x / g) + g := by ring
      exact_mod_cast (by omega)
  -- the identity at the diagonal position
  set up : ℕ → ℕ → ℕ → HField := fun x j s =>
    if x ≤ s ∧ s ≤ j ∧ j ≤ N then c x j * μ (j - s) * Y s (N - x) else 0 with hup
  set dn : ℕ → ℕ → ℕ → HField := fun x j s =>
    if s ≤ j ∧ j ≤ x then Y x (N - j) * μ (j - s) * c s x else 0 with hdn
  have identity : ∀ x, x < N → ¬g ∣ x →
      -(∑ j ∈ range (N + 1), ∑ s ∈ range (N + 1), up x j s)
        - ∑ j ∈ range (N + 1), ∑ s ∈ range (N + 1), dn x j s
      = Y x (N - x) + Y x (N - x) * Y x (N - x) := by
    intro x xN off
    have H := congrFun (congrFun h.turn.xM_idempotence ⟨x, by omega⟩) ⟨N - x, by omega⟩
    have three : ∀ (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (a b : Fin (N + 1)),
        (P * h.turn.compensator * Q) a b
          = ∑ j ∈ range (N + 1), ∑ s ∈ range (N + 1), if s ≤ j then
              SkewExistenceAyb.ent P a.val (N - j) * μ (j - s)
                * SkewExistenceAyb.ent Q s b.val else 0 := by
      intro P Q a b
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, sum_mul]
      rw [sum_comm]
      rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ s ∈ range (N + 1), if s ≤ j then
        SkewExistenceAyb.ent P a.val (N - j) * μ (j - s) * SkewExistenceAyb.ent Q s b.val else 0),
        ← Equiv.sum_comp Fin.revPerm (fun p => ∑ s, P a p * h.turn.compensator p s * Q s b)]
      refine sum_congr rfl fun j _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun s => if s ≤ j.val then
        SkewExistenceAyb.ent P a.val (N - j.val) * μ (j.val - s)
          * SkewExistenceAyb.ent Q s b.val else 0)]
      refine sum_congr rfl fun s _ => ?_
      have hj := j.isLt
      have v : (Fin.revPerm j).val = N - j.val := by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
      rw [compensator_apply, v]
      have hs := s.isLt
      by_cases c : s.val ≤ j.val
      · rw [ite_eq_left (by omega), ite_eq_left c, show N - (N - j.val) - s.val = j.val - s.val
          by omega, ent_of_lt P a.isLt (by omega), ent_of_lt Q hs b.isLt]
        congr 2
        congr 1
        exact Fin.ext v
      · rw [ite_eq_right (by omega), ite_eq_right c, mul_zero, zero_mul]
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, three, three, three] at H
    have eX : h.turn.xM ⟨x, by omega⟩ ⟨N - x, by omega⟩ = Y x (N - x) := by
      rw [hY, ent_of_lt _ (by omega) (by omega)]
    rw [eX] at H
    have t1 : ∑ j ∈ range (N + 1), ∑ s ∈ range (N + 1), (if s ≤ j then
          SkewExistenceAyb.ent (cM h.turn.left h.turn.span_left) x (N - j) * μ (j - s)
            * Y s (N - x) else 0)
        = ∑ j ∈ range (N + 1), ∑ s ∈ range (N + 1), up x j s := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun s _ => ?_
      have jN : j ≤ N := by have := mem_range.1 hj; omega
      simp only [hup]
      by_cases c1 : x ≤ s
      · by_cases c2 : s ≤ j
        · rw [ite_eq_left c2, ite_eq_left ⟨c1, c2, jN⟩, cval, ite_eq_left jN]
        · rw [ite_eq_right c2, ite_eq_right fun d => c2 d.2.1]
      · rw [Ylow s (N - x) (by omega), mul_zero, ite_self, ite_eq_right fun d => c1 d.1]
    have t2 : ∑ j ∈ range (N + 1), ∑ s ∈ range (N + 1), (if s ≤ j then
          Y x (N - j) * μ (j - s)
            * SkewExistenceAyb.ent (cM h.turn.left h.turn.span_left) s (N - x) else 0)
        = ∑ j ∈ range (N + 1), ∑ s ∈ range (N + 1), dn x j s := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun s _ => ?_
      have jN : j ≤ N := by have := mem_range.1 hj; omega
      simp only [hdn]
      by_cases c1 : j ≤ x
      · by_cases c2 : s ≤ j
        · rw [ite_eq_left c2, ite_eq_left ⟨c2, c1⟩, cval, ite_eq_left (show x ≤ N by omega)]
        · rw [ite_eq_right c2, ite_eq_right fun d => c2 d.1]
      · rw [Ylow x (N - j) (by omega), zero_mul, zero_mul, ite_self,
          ite_eq_right fun d => c1 d.2]
    have t3 : ∑ j ∈ range (N + 1), ∑ s ∈ range (N + 1), (if s ≤ j then
          Y x (N - j) * μ (j - s) * Y s (N - x) else 0)
        = Y x (N - x) * Y x (N - x) := by
      rw [sum_eq_single x, sum_eq_single x]
      · rw [ite_eq_left le_rfl, Nat.sub_self, μ0, mul_one]
      · intro s _ ne
        split_ifs with c
        · rw [Ylow s (N - x) (by omega), mul_zero]
        · rfl
      · exact fun c => absurd (mem_range.2 (by omega)) c
      · intro j hj ne
        have jN : j ≤ N := by have := mem_range.1 hj; omega
        refine sum_eq_zero fun s _ => ?_
        split_ifs with c
        · by_cases c1 : j < x
          · by_cases c2 : s < x
            · rw [Ylow s (N - x) (by omega), mul_zero]
            · omega
          · rw [Ylow x (N - j) (by omega), zero_mul, zero_mul]
        · rfl
      · exact fun c => absurd (mem_range.2 (by omega)) c
    rw [t1, t2, t3] at H
    exact H
  -- the two sums by grades
  have upval : ∀ x, x < N → ¬g ∣ x → ∑ j ∈ range (N + 1), ∑ s ∈ range (N + 1), up x j s
      = ∑ v ∈ range g, ∑ u ∈ range (v + 1), up x (x + v) (x + u) := by
    intro x xN off
    refine sum_triangle_up _ fun j s ne => ?_
    simp only [hup, ne_eq, ite_eq_right_iff, Classical.not_imp] at ne
    obtain ⟨⟨c1, c2, c3⟩, ne⟩ := ne
    refine ⟨c1, c2, ?_, by omega⟩
    by_contra big
    exact ne (by rw [zeroc x j (by omega) off, zero_mul, zero_mul])
  have dnval : ∀ x, x < N → ¬g ∣ x → ∑ j ∈ range (N + 1), ∑ s ∈ range (N + 1), dn x j s
      = ∑ v ∈ range g, ∑ u ∈ range (v + 1), dn x (x - u) (x - v) := by
    intro x xN off
    refine sum_triangle_down (by omega) _ fun j s ne => ?_
    simp only [hdn, ne_eq, ite_eq_right_iff, Classical.not_imp] at ne
    obtain ⟨⟨c1, c2⟩, ne⟩ := ne
    have s0 : 0 < s := by
      refine Nat.pos_of_ne_zero fun e => ne ?_
      rw [e, row0, mul_zero]
    refine ⟨c1, c2, ?_, s0⟩
    by_contra big
    -- an entry of reach at least `g` closing off the grid
    have z : c s x = 0 := by
      obtain ⟨R, hR⟩ : ∃ R : ℕ, x = s + R := ⟨x - s, by omega⟩
      change B₀.ent (s : ℤ) (x : ℤ) = 0
      rw [hR, Nat.cast_add]
      rcases (show g ≤ R by omega).lt_or_eq with big | eq
      · exact C.large _ _ big
      refine C.meet _ _ (by omega) ⟨(s / g + 1 : ℕ), ?_, ?_⟩ (Or.inr fun d => off ?_)
      iterate 2
        have h1 := Nat.div_add_mod s g
        have h2 := Nat.mod_lt s g0
        have e : (s / g + 1) * g = g * (s / g) + g := by ring
        exact_mod_cast (by omega)
      rw [hR]
      exact_mod_cast d
    exact ne (by rw [z, mul_zero])
  -- the position and its translate
  set x := m * g + r with hx
  have xM : (m + 1) * g ≤ N := by
    rw [S.span]
    exact Nat.mul_le_mul_right _ mM
  have xx : (m + 1) * g = m * g + g := by ring
  have xN : x < N := by omega
  have rN : r < N := by omega
  have offr : ¬g ∣ r := fun d => by
    have := Nat.le_of_dvd r0 d
    omega
  have offx : ¬g ∣ x := fun d => offr ((Nat.dvd_add_right (dvd_mul_left g m)).1 d)
  have cx : (x : ZMod g) = r := by
    rw [hx, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left g m), zero_add]
  -- the lists
  have listA : ∀ y : ℕ, y < N → ¬g ∣ y → ∀ u < g, u ≤ y →
      B₀.arm u y = wordList g h hr u ((y : ZMod g) - u) := fun y yN off u ug uy => by
    have := C.arms u ug y (by rw [Bl]; omega) (le_trans uy (Nat.le_add_right _ _))
      (fun _ => off) fun _ c => off (by
        rw [show B₀.e = 0 from rfl, Nat.add_zero] at c
        rw [c])
    rwa [show B₀.e = 0 from rfl, Nat.cast_zero, add_zero] at this
  have bx : ∀ y : ℕ, y < N → ¬g ∣ y → (y : ZMod g) = r → Y y (N - y) = wordList g h hr 0 r := by
    intro y yN off e
    have a := Yarm 0 y (by omega) (Nat.zero_le _)
    rw [Nat.add_zero] at a
    rw [a, listA y yN off 0 g0 (Nat.zero_le _), e, Nat.cast_zero, sub_zero]
  -- translation of the off-diagonal entries
  have upper : ∀ v, 0 < v → v < g → c x (x + v) = c r (r + v) := by
    intro v v0 vg
    have := C.upper_eq (x := (r : ℤ)) (T := v) (m := m) (m' := 0) v0
      (Or.inl fun d => offr (Int.natCast_dvd_natCast.1 d)) fun nomeet => by
        have short : r + v < g := by
          by_contra big
          exact nomeet ⟨1, by omega, by omega⟩
        have : (m : ℤ) * g + g ≤ N := by exact_mod_cast (show m * g + g ≤ N by omega)
        have : (g : ℤ) ≤ N := by exact_mod_cast (show g ≤ N by omega)
        rw [Bl]
        exact ⟨by positivity, by omega, by omega⟩
    simp only [hc, hx]
    push_cast at this ⊢
    rwa [zero_mul, zero_add] at this
  have lower : ∀ v, 0 < v → v < g → c (x - v) x = c (r - v) r := by
    intro v v0 vg
    by_cases far : r < v ∧ m = 0
    · obtain ⟨h1, h2⟩ := far
      rw [show x - v = 0 by rw [hx, h2]; omega, show r - v = 0 by omega, row0, row0]
    have vx : v ≤ x := by
      rw [hx]
      by_cases m0 : m = 0
      · omega
      have := Nat.le_mul_of_pos_left g (Nat.pos_of_ne_zero m0)
      omega
    have key := C.upper_eq (x := (r : ℤ) - v) (T := v) (m := m) (m' := 0) v0
      (Or.inr fun d => offr (Int.natCast_dvd_natCast.1 (by rwa [sub_add_cancel] at d)))
      fun nomeet => by
        have short : v < r := by
          by_contra big
          exact nomeet ⟨0, by omega, by omega⟩
        have : (m : ℤ) * g + g ≤ N := by exact_mod_cast (show m * g + g ≤ N by omega)
        have : (g : ℤ) ≤ N := by exact_mod_cast (show g ≤ N by omega)
        rw [Bl]
        exact ⟨by omega, by omega, by omega⟩
    have e1 : (m : ℤ) * g + ((r : ℤ) - v) = ((x - v : ℕ) : ℤ) := by
      rw [Nat.cast_sub vx, hx]
      push_cast
      ring
    have e2 : ((x - v : ℕ) : ℤ) + v = x := by omega
    rw [e1, e2, Nat.cast_zero, zero_mul, zero_add, sub_add_cancel] at key
    change B₀.ent ((x - v : ℕ) : ℤ) (x : ℤ) = B₀.ent ((r - v : ℕ) : ℤ) (r : ℤ)
    rw [key]
    by_cases vr : v ≤ r
    · rw [Nat.cast_sub vr]
    have z : B₀.ent ((r : ℤ) - v) r = 0 := by
      change cint _ ((r : ℤ) - v) _ = 0
      unfold cint
      exact ite_eq_right (by omega)
    rw [z, show r - v = 0 by omega]
    exact (row0 r).symm
  set b := wordList g h hr 0 r with hb
  have bX : Y x (N - x) = b := bx x xN offx cx
  have bR : Y r (N - r) = b := bx r rN offr rfl
  have cz : ∀ y j : ℕ, c y j ≠ 0 → j ≤ N := fun y j ne => by
    by_contra big
    exact ne (by rw [cval, ite_eq_right big])
  have Uterm : ∀ v u, 0 < v → v < g → u ≤ v → up x (x + v) (x + u) = up r (r + v) (r + u) := by
    intro v u v0 vg uv
    have form : ∀ y : ℕ, up y (y + v) (y + u) = c y (y + v) * μ (v - u) * Y (y + u) (N - y) := by
      intro y
      simp only [hup]
      by_cases jN : y + v ≤ N
      · rw [ite_eq_left ⟨by omega, by omega, jN⟩, show y + v - (y + u) = v - u by omega]
      · rw [ite_eq_right fun d => jN d.2.2, cval, ite_eq_right jN, zero_mul, zero_mul]
    rw [form, form, upper v v0 vg]
    by_cases z : c r (r + v) = 0
    · simp [z]
    have rv := cz _ _ z
    have xv := cz _ _ (show c x (x + v) ≠ 0 by rwa [upper v v0 vg])
    have arm : ∀ y : ℕ, y + v ≤ N → ¬g ∣ y → (y : ZMod g) = r →
        Y (y + u) (N - y) = wordList g h hr u r := by
      intro y yv off e
      have a := Yarm u (y + u) (by omega) (by omega)
      rw [show N + u - (y + u) = N - y by omega] at a
      have B0e : B₀.e = 0 := rfl
      rw [a, C.arms u (by omega) (y + u) (by rw [Bl]; omega) (by omega) (fun u0 => by
        rw [B0e, or_self] at u0
        rwa [u0, Nat.add_zero]) (fun u0 c => off (by
          rw [B0e, Nat.add_zero, u0, Nat.add_zero] at c
          rw [c])), B0e, Nat.cast_zero, add_zero]
      congr 1
      rw [Nat.cast_add, e, add_sub_cancel_right]
    rw [arm x xv offx cx, arm r rv offr rfl]
  have Dterm : ∀ v u, 0 < v → v < g → u ≤ v → dn x (x - u) (x - v) = dn r (r - u) (r - v) := by
    intro v u v0 vg uv
    have form : ∀ y : ℕ, dn y (y - u) (y - v)
        = Y y (N - (y - u)) * μ ((y - u) - (y - v)) * c (y - v) y := by
      intro y
      simp only [hdn]
      rw [ite_eq_left ⟨by omega, by omega⟩]
    rw [form, form, lower v v0 vg]
    by_cases z : c (r - v) r = 0
    · rw [z, mul_zero, mul_zero]
    have vr : v < r := by
      by_contra big
      exact z (by rw [show r - v = 0 by omega, row0])
    have vx : v < x := by rw [hx]; omega
    have arm : ∀ y : ℕ, v < y → y < N → ¬g ∣ y → (y : ZMod g) = r →
        Y y (N - (y - u)) = wordList g h hr u ((r : ZMod g) - u) := by
      intro y vy yN off e
      have a := Yarm u y (by omega) (by omega)
      rw [show N + u - y = N - (y - u) by omega] at a
      rw [a, listA y yN off u (by omega) (by omega), e]
    rw [arm x vx xN offx cx, arm r vr rN offr rfl,
      show x - u - (x - v) = r - u - (r - v) by omega]
  have split : ∀ y, y < N → ¬g ∣ y → Y y (N - y) = b →
      ∑ v ∈ range g, ∑ u ∈ range (v + 1), up y (y + v) (y + u)
        = b * c y y
          + ∑ v ∈ range (g - 1), ∑ u ∈ range (v + 1 + 1), up y (y + (v + 1)) (y + u) ∧
      ∑ v ∈ range g, ∑ u ∈ range (v + 1), dn y (y - u) (y - v)
        = b * c y y
          + ∑ v ∈ range (g - 1), ∑ u ∈ range (v + 1 + 1), dn y (y - u) (y - (v + 1)) := by
    intro y yN off e
    have gs : g = g - 1 + 1 := by omega
    constructor
    · conv_lhs => rw [gs, sum_range_succ']
      rw [add_comm]
      congr 1
      rw [zero_add, sum_range_one]
      simp only [hup, Nat.add_zero]
      rw [ite_eq_left ⟨le_rfl, le_rfl, by omega⟩, Nat.sub_self, μ0, mul_one, e, mul_comm]
    · conv_lhs => rw [gs, sum_range_succ']
      rw [add_comm]
      congr 1
      rw [zero_add, sum_range_one]
      simp only [hdn, Nat.sub_zero]
      rw [ite_eq_left ⟨le_rfl, le_rfl⟩, Nat.sub_self, μ0, mul_one, e]
  have Ix := identity x xN offx
  have Ir := identity r rN offr
  rw [upval x xN offx, dnval x xN offx, (split x xN offx bX).1, (split x xN offx bX).2, bX] at Ix
  rw [upval r rN offr, dnval r rN offr, (split r rN offr bR).1, (split r rN offr bR).2, bR] at Ir
  have U : ∑ v ∈ range (g - 1), ∑ u ∈ range (v + 1 + 1), up x (x + (v + 1)) (x + u)
      = ∑ v ∈ range (g - 1), ∑ u ∈ range (v + 1 + 1), up r (r + (v + 1)) (r + u) :=
    sum_congr rfl fun v hv => sum_congr rfl fun u hu => by
      have := mem_range.1 hv
      have := mem_range.1 hu
      exact Uterm (v + 1) u (by omega) (by omega) (by omega)
  have D : ∑ v ∈ range (g - 1), ∑ u ∈ range (v + 1 + 1), dn x (x - u) (x - (v + 1))
      = ∑ v ∈ range (g - 1), ∑ u ∈ range (v + 1 + 1), dn r (r - u) (r - (v + 1)) :=
    sum_congr rfl fun v hv => sum_congr rfl fun u hu => by
      have := mem_range.1 hv
      have := mem_range.1 hu
      exact Dterm (v + 1) u (by omega) (by omega) (by omega)
  rw [U, D] at Ix
  change 2 * b * (c x x - c r r) = 0
  linear_combination Ir - Ix

end SkewExistenceAyb.Placements
