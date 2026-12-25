/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.RowData
import SkewExistenceAyb.Slab.RowFromLists

/-!
# The subtracted rows of the short slab from two domains

`lem:short-slab` for `e ≤ c`: the hypothesis `SubtractedRows` of `short_slab_of_rows`, the row
`eq:positioned-row` at every step, obtained from the domains of the two compared words.

* `ent_high_eq`: entries of reach larger than `c` agree between the two domains (a crossing of a
  head cut, or two complete slabs).
* `quadPart_eq_of_arms`: the quadratic part of `eq:ordered` is determined by the arms.
* `SlabDomains`: what is asked of the two domains of one orientation.
* `row_at`: `eq:positioned-row` at one residue.
* `subtractedRows_of_domains`, `short_slab_of_domains`: the turned heading carries the lists
  `-Q`.

**Differs from the paper's route**: the differences of the second family and of the first beyond
`k` vanish by the agreement of entries of reach larger than `c`.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' n e b c d D : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-! ## Entries of reach larger than `c` -/

/-- An entry of reach `r > c` which is not inside one slab crosses a head cut. -/
theorem ent_cross (H : HeadCuts F l b c) (hc : c < b) {x r : ℤ} (hr : c < r) (h0 : 0 ≤ x + r)
    (cross : x % b ≤ c ∨ (b : ℤ) ≤ x % b + r) : (h.board e hreach).ent x (x + r) = 0 := by
  by_cases neg : x < 0
  · exact board_ent_outside (Or.inl neg)
  by_cases out : (l : ℤ) < x + r
  · exact board_ent_outside (Or.inr out)
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y := ⟨x.toNat, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s := ⟨r.toNat, by omega⟩
  have hdm := Nat.div_add_mod' y b
  have hmod := Nat.mod_lt y (show 0 < b by omega)
  set q := y / b
  set ρ := y % b with hρ
  have hy : q * b + ρ = y := hdm
  have cross' : ρ ≤ c ∨ b ≤ ρ + s := by
    rcases cross with a | a
    · left
      rw [← Int.natCast_emod] at a
      omega
    · right
      rw [← Int.natCast_emod] at a
      omega
  have e1 : (y : ℤ) + s = ((y + s : ℕ) : ℤ) := by push_cast; ring
  rw [e1]
  by_cases hρc : ρ ≤ c
  · exact board_ent_cut (H.after q (by omega)) (by omega) (by omega) (by omega)
  have hb' : b ≤ ρ + s := by omega
  have e2 : (q + 1) * b = q * b + b := by rw [Nat.succ_mul]
  have le : (q + 1) * b + c ≤ l := by
    obtain ⟨m, hm⟩ := H.form
    have h1 : (q + 1) * b < (m + 1) * b := by
      rw [show (m + 1) * b = m * b + b by rw [Nat.succ_mul]]
      omega
    have h2 : q + 1 < m + 1 := Nat.lt_of_mul_lt_mul_right h1
    have h3 := Nat.mul_le_mul_right b (show q + 1 ≤ m by omega)
    exact (Nat.add_le_add_right h3 c).trans hm.ge
  have cut := H.before (q + 1) (Nat.le_add_left 1 q) le
  have p1 : y ≤ (q + 1) * b - 1 := by
    rw [Nat.succ_mul]
    omega
  have p2 : (q + 1) * b - 1 < y + s := by
    rw [Nat.succ_mul]
    omega
  exact board_ent_cut cut p1 p2 (by omega)

/-- The entries of reach larger than `c` of complete slabs agree between the two domains. -/
def SlabsAgree (B B' : Board HField) (b c : ℕ) : Prop :=
  ∀ j j' x y : ℕ, (j + 1) * b + c ≤ B.l → (j' + 1) * b + c ≤ B'.l → c < x → y < b →
    x + c < y → B.ent (j * b + x : ℕ) (j * b + y : ℕ) = B'.ent (j' * b + x : ℕ) (j' * b + y : ℕ)

/-- **Entries of reach larger than `c` agree**, at starts congruent modulo `b` and before the
last slab: they cross a cut in both domains or lie in a slab in both. -/
theorem ent_high_eq (H : HeadCuts F l b c) (H' : HeadCuts F' l' b c) (hc : c < b)
    (slabs : SlabsAgree (h.board e hreach) (h'.board e hreach') b c) {x x' r : ℤ}
    (res : (x : ZMod b) = x') (hr : c < r) (h0 : 0 ≤ x + r) (h0' : 0 ≤ x' + r)
    (room : x + b ≤ l) (room' : x' + b ≤ l') :
    (h.board e hreach).ent x (x + r) = (h'.board e hreach').ent x' (x' + r) := by
  have hmod : x % (b : ℤ) = x' % b := (ZMod.intCast_eq_intCast_iff' _ _ _).1 res
  have hb : (0 : ℤ) < b := by omega
  by_cases cross : x % b ≤ c ∨ (b : ℤ) ≤ x % b + r
  · rw [ent_cross H hc hr h0 cross, ent_cross H' hc hr h0' (hmod ▸ cross)]
  have slab : ∀ {l : ℕ} {F : Diagram} (H : HeadCuts F l b c) (y : ℤ), y % b = x % b →
      0 ≤ y + r → y + b ≤ l → ∃ j : ℕ, y = j * b + x % b ∧ (j + 1) * b + c ≤ l := by
    intro l F H y hy y0 yroom
    have hd := Int.mul_ediv_add_emod y b
    rw [hy] at hd
    have q0 : 0 ≤ y / (b : ℤ) := by
      by_contra neg
      have : (b : ℤ) * (y / b) ≤ b * (-1) := mul_le_mul_of_nonneg_left (by omega) hb.le
      omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, y / (b : ℤ) = j := ⟨_, (Int.toNat_of_nonneg q0).symm⟩
    rw [hj, mul_comm] at hd
    refine ⟨j, hd.symm, ?_⟩
    obtain ⟨m, hm⟩ := H.form
    have h1 : ((j + 1 : ℕ) : ℤ) * b < (m : ℤ) * b := by
      have : (l : ℤ) = m * b + c := by exact_mod_cast hm
      push_cast
      rw [add_mul, one_mul]
      omega
    have h2 : j + 1 < m := by exact_mod_cast lt_of_mul_lt_mul_right h1 hb.le
    have h3 := Nat.mul_le_mul_right b h2.le
    omega
  obtain ⟨j, hj, le⟩ := slab H x rfl h0 room
  obtain ⟨j', hj', le'⟩ := slab H' x' hmod.symm h0' room'
  have m0 := Int.emod_nonneg x hb.ne'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, x % (b : ℤ) = ρ := ⟨_, (Int.toNat_of_nonneg m0).symm⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s := ⟨r.toNat, by omega⟩
  have H1 := slabs j j' ρ (ρ + s) le le' (by omega) (by omega) (by omega)
  have a1 : x = ((j * b + ρ : ℕ) : ℤ) := by rw [hj, hρ]; push_cast; ring
  have a2 : x' = ((j' * b + ρ : ℕ) : ℤ) := by rw [hj', hρ]; push_cast; ring
  have a3 : x + s = ((j * b + (ρ + s) : ℕ) : ℤ) := by rw [a1]; push_cast; ring
  have a4 : x' + s = ((j' * b + (ρ + s) : ℕ) : ℤ) := by rw [a2]; push_cast; ring
  rw [a3, a4, a1, a2]
  exact H1

/-! ## The quadratic part -/

/-- A convolution of two rows of `Y` is a convolution of arms. -/
lemma conv_arms (B : Board HField) {a a' k N : ℕ} (hN : a + a' + k + 2 * B.e = N + 2 * B.l) :
    ∑ p ∈ range (k + 1), B.X a p * B.X a' (k - p)
      = ∑ u ∈ range (N + 1), B.arm u a * B.arm (N - u) a' := by
  have z : ∀ i j i' j', B.X i j * B.X i' j' ≠ 0 → B.l ≤ i + j + B.e ∧ B.l ≤ i' + j' + B.e := by
    intro i j i' j' ne
    constructor
    · by_contra c'
      exact ne (by rw [B.reach i j (by omega), zero_mul])
    · by_contra c'
      exact ne (by rw [B.reach i' j' (by omega), mul_zero])
  refine sum_bij_ne_zero (fun p _ _ => a + p + B.e - B.l) (fun p hp ne => ?_)
    (fun p hp ne q hq ne' eq => ?_) (fun u hu ne => ?_) (fun p hp ne => ?_)
  · have := z _ _ _ _ ne
    have := mem_range.1 hp
    exact mem_range.2 (by omega)
  · have := z _ _ _ _ ne
    have := z _ _ _ _ ne'
    omega
  · have hu' := mem_range.1 hu
    have c1 : a + B.e ≤ B.l + u := by
      by_contra c'
      exact ne (by rw [Board.arm, armF, ite_eq_right c', zero_mul])
    have c2 : a' + B.e ≤ B.l + (N - u) := by
      by_contra c'
      exact ne (by rw [Board.arm, Board.arm, armF, armF, ite_eq_right c', mul_zero])
    have e1 : B.arm u a = B.X a (B.l + u - B.e - a) := by rw [Board.arm, armF, ite_eq_left c1]
    have e2 : B.arm (N - u) a' = B.X a' (k - (B.l + u - B.e - a)) := by
      rw [Board.arm, armF, ite_eq_left c2]
      congr 1
      omega
    refine ⟨B.l + u - B.e - a, mem_range.2 (by omega), by rwa [← e1, ← e2], by omega⟩
  · have := z _ _ _ _ ne
    have := mem_range.1 hp
    have e1 : B.arm (a + p + B.e - B.l) a = B.X a p := by
      rw [Board.arm, armF, ite_eq_left (by omega)]
      congr 1
      omega
    have e2 : B.arm (N - (a + p + B.e - B.l)) a' = B.X a' (k - p) := by
      rw [Board.arm, armF, ite_eq_left (by omega)]
      congr 1
      omega
    rw [e1, e2]

/-- **The quadratic part is a convolution of the arms** at the three positions. -/
theorem quadPart_arms (B : Board HField) {a a' k N : ℕ}
    (hN : a + a' + k + 2 * B.e = N + 2 * B.l) :
    quadPart B.X a a' k
      = -∑ u ∈ range (N + 1), (B.arm u a * B.arm (N - u) a' + B.arm u a * B.arm (N - u) k
        + B.arm u a' * B.arm (N - u) k) := by
  have e1 : ∑ p ∈ range (k + 1), B.X a p * B.X (k - p) a'
      = -∑ p ∈ range (k + 1), B.X a p * B.X a' (k - p) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun p _ => by rw [B.skew (k - p) a', mul_neg]
  have e2 : ∑ p ∈ range (a' + 1), B.X a p * B.X (a' - p) k
      = -∑ p ∈ range (a' + 1), B.X a p * B.X k (a' - p) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun p _ => by rw [B.skew (a' - p) k, mul_neg]
  have e3 : ∑ p ∈ range (a + 1), B.X (a - p) k * B.X p a'
      = ∑ p ∈ range (a + 1), B.X a' p * B.X k (a - p) :=
    sum_congr rfl fun p _ => by rw [B.skew (a - p) k, B.skew p a', neg_mul_neg, mul_comm]
  unfold quadPart
  rw [e1, e2, e3, conv_arms B (a := a) (a' := a') (k := k) (N := N) hN,
    conv_arms B (a := a) (a' := k) (k := a') (N := N) (by omega),
    conv_arms B (a := a') (a' := k) (k := a) (N := N) (by omega), sum_add_distrib,
    sum_add_distrib]
  ring

/-- Two domains with the same arms at three positions have the same quadratic part. -/
theorem quadPart_eq_of_arms (B B' : Board HField) {a a' k p p' q N : ℕ}
    (hN : a + a' + k + 2 * B.e = N + 2 * B.l) (hN' : p + p' + q + 2 * B'.e = N + 2 * B'.l)
    (ha : ∀ u ≤ N, B.arm u a = B'.arm u p) (ha' : ∀ u ≤ N, B.arm u a' = B'.arm u p')
    (hk : ∀ u ≤ N, B.arm u k = B'.arm u q) :
    quadPart B.X a a' k = quadPart B'.X p p' q := by
  rw [quadPart_arms B hN, quadPart_arms B' hN']
  refine congrArg Neg.neg (sum_congr rfl fun u hu => ?_)
  have := mem_range.1 hu
  rw [ha u (by omega), ha' u (by omega), ha' (N - u) (by omega), hk (N - u) (by omega)]

/-! ## The ordered identity at a test of either sign -/

/-- `eq:ordered` at `(I, l-J, l-t)` with `J = x + T`, `T` an integer. -/
theorem ordered_arms_int (B : Board HField) {x T : ℤ} {t I J U : ℕ}
    (hI : (I : ℤ) = x + t - B.e) (hJ : (J : ℤ) = x + T) (hIl : I ≤ B.l) (hJl : J ≤ B.l)
    (ht : 0 < t) (htl : t ≤ B.l) (hU : B.e + B.l < U) :
    B.deriv I (B.l - J) (B.l - t)
      = ∑ u ∈ range U,
          ((B.arm u I + B.arm u (B.l - t)) * B.ent (x - u) J
            - (B.arm u (B.l - J) + B.arm u (B.l - t)) * B.ent I ((J : ℤ) + t - B.e + u)
            + B.arm u (B.l - J) * B.ent ((t : ℤ) - T - u) t
            - B.arm u I * B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u))
        + quadPart B.X I (B.l - J) (B.l - t) := by
  rw [B.ordered _ _ _ hIl (Nat.sub_le _ _) (by omega),
    padded_arms B.C B.X B.skew B.reach hIl (Nat.sub_le _ _) (Nat.sub_le _ _)]
  congr 1
  set Gf : ℕ → HField := fun u =>
    (B.arm u I + B.arm u (B.l - t)) * B.ent (x - u) J
      - (B.arm u (B.l - J) + B.arm u (B.l - t)) * B.ent I ((J : ℤ) + t - B.e + u)
      + B.arm u (B.l - J) * B.ent ((t : ℤ) - T - u) t
      - B.arm u I * B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u) with hG
  have cJ : ((B.l - J : ℕ) : ℤ) = (B.l : ℤ) - J := by omega
  have ct : ((B.l - t : ℕ) : ℤ) = (B.l : ℤ) - t := by omega
  have term : ∀ u : ℕ,
      (armF B.X B.l B.e u I + armF B.X B.l B.e u (B.l - t))
          * cint B.C ((I : ℤ) + (B.l - t : ℕ) + B.e - B.l - u) (B.l - J : ℕ)
        - (armF B.X B.l B.e u (B.l - J) + armF B.X B.l B.e u (B.l - t))
          * cint B.C I (((B.l - J : ℕ) : ℤ) + (B.l - t : ℕ) + B.e - B.l - u)
        + armF B.X B.l B.e u (B.l - J)
          * cint B.C ((I : ℤ) + (B.l - J : ℕ) + B.e - B.l - u) (B.l - t : ℕ)
        - armF B.X B.l B.e u I
          * cint B.C (B.l - t : ℕ) ((I : ℤ) + (B.l - J : ℕ) + B.e - B.l - u)
      = Gf u := by
    intro u
    have e1 : (I : ℤ) + (B.l - t : ℕ) + B.e - B.l - u = x - u := by omega
    have e2 : ((B.l - J : ℕ) : ℤ) + (B.l - t : ℕ) + B.e - B.l - u
        = (B.l : ℤ) - ((J : ℤ) + t - B.e + u) := by omega
    have e3 : (I : ℤ) + (B.l - J : ℕ) + B.e - B.l - u = (t : ℤ) - T - u := by omega
    have e4 : (t : ℤ) - T - u = (B.l : ℤ) - ((B.l : ℤ) - t + T + u) := by omega
    rw [e1, e2, e3]
    simp only [hG, Board.arm, Board.ent]
    rw [cJ, ct, ← e4]
  rw [sum_congr rfl fun u _ => term u]
  have zero : ∀ u, B.e + B.l < u → Gf u = 0 := by
    intro u hu
    have z : ∀ i, i ≤ B.l → B.arm u i = 0 := fun i hi => B.arm_eq_zero (by omega)
    simp only [hG, z I hIl, z _ (Nat.sub_le B.l J), z _ (Nat.sub_le B.l t), add_zero,
      zero_mul, sub_zero]
  have cut : ∀ m, B.e + B.l < m →
      ∑ u ∈ range m, Gf u = ∑ u ∈ range (B.e + B.l + 1), Gf u := by
    intro m hm
    refine (sum_subset (range_mono (by omega)) fun u _ hu => ?_).symm
    exact zero u (by simp only [mem_range] at hu; omega)
  rw [cut U hU, cut (2 * B.l + B.e + 1) (by omega)]

/-! ## Cuts at a residue -/

/-- A cut at every proper position congruent to `c`. -/
theorem HeadCuts.at_residue (H : HeadCuts F l b c) (hc : c < b) {q : ℕ} (hq : (q : ZMod b) = c)
    (ql : q < l) : IsCut F q := by
  have h1 : q % b = c := by
    rw [CharP.natCast_eq_natCast (ZMod b) b] at hq
    exact Eq.trans hq (Nat.mod_eq_of_lt hc)
  have h2 := Nat.div_add_mod' q b
  rw [h1] at h2
  have := H.after (q / b) (by omega)
  rwa [h2] at this

/-! ## The row at one residue -/

/-- What is asked of the two domains of one orientation, the compared windows starting at the
positions `p + 1` and `p' + 1`. -/
structure SlabDomains (h : Coequal F G l) (h' : Coequal F' G' l')
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0)
    (b c D n p p' : ℕ) (Q : ℕ → ZMod b → HField) : Prop where
  /-- Separated heads. -/
  cuts : HeadCuts F l b c
  cuts' : HeadCuts F' l' b c
  /-- Common low units. -/
  units : CommonUnits h.left h'.left (2 * b)
  /-- The lists `eq:slab-period`, with the exceptional class left free. -/
  reads : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q
  reads' : ReadsOff (h'.board e hreach') b (((c : ℤ) - e : ℤ) : ZMod b) Q
  /-- Complete slabs have the same entries of reach larger than `c`. -/
  slabs : SlabsAgree (h.board e hreach) (h'.board e hreach') b c
  /-- No entry of reach at least `b + c + 1 - D` survives. -/
  long : ∀ x r : ℤ, (b : ℤ) + c + 1 - D ≤ r →
    (h.board e hreach).ent x (x + r) = 0 ∧ (h'.board e hreach').ent x (x + r) = 0
  /-- The end strips agree. -/
  strips : ∀ t : ℕ, 0 < t → t < b → ∀ x : ℤ, x < b →
    (h.board e hreach).ent x t = (h'.board e hreach').ent x t ∧
      (h.board e hreach).ent ((l : ℤ) - t) ((l : ℤ) - x)
        = (h'.board e hreach').ent ((l' : ℤ) - t) ((l' : ℤ) - x)
  /-- The windows are away from both ends. -/
  low : 2 * b + c ≤ p + 1
  low' : 2 * b + c ≤ p' + 1
  room : p + n + 2 * b + c ≤ l
  room' : p' + n + 2 * b + c ≤ l'

/-- **`eq:positioned-row` at one residue.**  The corner is at the index `x` of the compared
windows, `X` is its residue, and `s` is off the lost arc.  The adjusted test `t ≡ s + e` is
returned with the equation. -/
theorem row_at [NeZero b] {p p' : ℕ} {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (S : SlabDomains h h' hreach hreach' b c D n p p' Q) (c0 : 0 < c) (hcb : c < b)
    (hec : e ≤ c) (hDb : D ≤ b)
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    {x k : ℕ} (hx : x + c < n) (hk : k < D) {X s : ZMod b}
    (hX : ((p + 1 + x : ℕ) : ZMod b) = X) (hX' : ((p' + 1 + x : ℕ) : ZMod b) = X)
    {X₀ : ℕ} (hX₀ : (X₀ : ZMod b) = X) (eX : e < X₀) (Xk : X₀ + k < b) (kc : k + c < b + e)
    (hI : s + X + k ≠ 0)
    (arc : ∀ j : ℕ, j + max 1 (c - e) ≤ k → s ≠ (((c : ℤ) - e - k + j : ℤ) : ZMod b)) :
    ∃ t : ℕ, (t : ZMod b) = s + e ∧ t + k < b + c ∧ e ≤ t ∧
      0 = ∑ u ∈ range (k + 1),
        (((h.board e hreach).ent ((p : ℤ) + 1 + (x + k - u)) ((p : ℤ) + 1 + (x + c))
            - (h'.board e hreach').ent ((p' : ℤ) + 1 + (x + k - u)) ((p' : ℤ) + 1 + (x + c)))
              * (Q u (s + (X + k - u)) - Q u s)
          + ((h.board e hreach).ent ((p : ℤ) + 1 + (x + k + t - e))
                ((p : ℤ) + 1 + (x + k + t - e + c - k + u))
              - (h'.board e hreach').ent ((p' : ℤ) + 1 + (x + k + t - e))
                ((p' : ℤ) + 1 + (x + k + t - e + c - k + u)))
              * (Q u (X + c - e) + Q u s)) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have low := S.low
  have low' := S.low'
  have room := S.room
  have room' := S.room'
  set B := h.board e hreach with hB
  set B' := h'.board e hreach' with hB'
  -- the representative of the test
  set w : ZMod b := s + e - c + k with hw
  have wlt := w.val_lt
  have wv := ZMod.natCast_zmod_val w
  have tlow : min c (e + 1) + k ≤ c + w.val := by
    by_contra bad
    refine arc w.val (by omega) ?_
    push_cast
    rw [wv, hw]
    ring
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t + k = c + w.val := ⟨c + w.val - k, by omega⟩
  have tres : (t : ZMod b) = s + e := by
    have := congrArg (Nat.cast : ℕ → ZMod b) ht
    push_cast at this
    rw [wv, hw] at this
    linear_combination this
  refine ⟨t, tres, by omega, by omega, ?_⟩
  have t0 : 0 < t := by omega
  have et : e ≤ t := by omega
  have tb : t + k < b + c := by omega
  set U := b + e + l + l' + 1 with hU
  set I₁ := p + 1 + x + k + t - e with hI₁
  set I₂ := p' + 1 + x + k + t - e with hI₂
  set J₁ := p + 1 + x + c with hJ₁
  set J₂ := p' + 1 + x + c with hJ₂
  set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
  have rr : r = (c : ZMod b) - e := by rw [hr]; push_cast; ring
  have lres : ∀ {m : ℕ} {E : Diagram}, HeadCuts E m b c → (m : ZMod b) = c := by
    intro m E H
    obtain ⟨q, hq⟩ := H.form
    rw [hq]
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
  have rI₁ : (I₁ : ZMod b) = s + X + k := by
    rw [hI₁, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, hX, tres]
    ring
  have rI₂ : (I₂ : ZMod b) = s + X + k := by
    rw [hI₂, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, hX', tres]
    ring
  have rJ₁ : (J₁ : ZMod b) = X + c := by rw [hJ₁, Nat.cast_add, hX]
  have rJ₂ : (J₂ : ZMod b) = X + c := by rw [hJ₂, Nat.cast_add, hX']
  have vT₁ : ((l - t : ℕ) : ZMod b) = r - s := by
    rw [Nat.cast_sub (by omega), lres S.cuts, tres, rr]
    ring
  have vT₂ : ((l' - t : ℕ) : ZMod b) = r - s := by
    rw [Nat.cast_sub (by omega), lres S.cuts', tres, rr]
    ring
  have vJ₁ : ((l - J₁ : ℕ) : ZMod b) = r - (X + c - e) := by
    rw [Nat.cast_sub (by omega), lres S.cuts, rJ₁, rr]
    ring
  have vJ₂ : ((l' - J₂ : ℕ) : ZMod b) = r - (X + c - e) := by
    rw [Nat.cast_sub (by omega), lres S.cuts', rJ₂, rr]
    ring
  -- every position used fits, below the grade `b`
  have rd : ∀ {m : ℕ} {D₀ : Board HField}, ReadsOff D₀ b r Q → D₀.l = m → D₀.e = e →
      ∀ i ≤ m, ∀ v : ZMod b, (i : ZMod b) = v → ∀ u < b, u ≤ i + e → i + e ≤ m + u →
      ¬(0 < u ∧ r + u = 0 ∧ v = 0) → D₀.arm u i = Q u (v - u) := by
    intro m D₀ R hl he i im v hv u hu f1 f2 ex
    rw [R u hu i (by omega) (by omega) (by omega) (by rwa [hv]), hv]
  have X0 : X ≠ 0 := fun z => by
    rw [← hX₀, ZMod.natCast_eq_zero_iff] at z
    have := Nat.le_of_dvd (by omega) z
    omega
  -- the exceptional grades, at the residue `r` of the row
  set ex : ℕ → Prop := fun u => 0 < u ∧ r + (u : ZMod b) = 0 ∧ r - s = 0 with hex
  have aI₁ : ∀ u < b, B.arm u I₁ = Q u (s + X + k - u) := fun u hu =>
    rd (m := l) S.reads rfl rfl I₁ (by omega) _ rI₁ u hu (by omega) (by omega) fun c' => hI c'.2.2
  have aI₂ : ∀ u < b, B'.arm u I₂ = Q u (s + X + k - u) := fun u hu =>
    rd (m := l') S.reads' rfl rfl I₂ (by omega) _ rI₂ u hu (by omega) (by omega) fun c' => hI c'.2.2
  have aT₁ : ∀ u < b, ¬ex u → B.arm u (l - t) = Q u (r - s - u) := fun u hu ne =>
    rd (m := l) S.reads rfl rfl _ (by omega) _ vT₁ u hu (by omega) (by omega) ne
  have aT₂ : ∀ u < b, ¬ex u → B'.arm u (l' - t) = Q u (r - s - u) := fun u hu ne =>
    rd (m := l') S.reads' rfl rfl _ (by omega) _ vT₂ u hu (by omega) (by omega) ne
  have nJ : r - (X + c - e) ≠ 0 := fun z => X0 (by
    rw [rr] at z
    linear_combination -z)
  have aJ₁ : ∀ u < b, B.arm u (l - J₁) = Q u (r - (X + c - e) - u) := fun u hu =>
    rd (m := l) S.reads rfl rfl _ (by omega) _ vJ₁ u hu (by omega) (by omega) fun c' => nJ c'.2.2
  have aJ₂ : ∀ u < b, B'.arm u (l' - J₂) = Q u (r - (X + c - e) - u) := fun u hu =>
    rd (m := l') S.reads' rfl rfl _ (by omega) _ vJ₂ u hu (by omega) (by omega) fun c' => nJ c'.2.2
  have notex : ∀ u ≤ k, ¬ex u := by
    rintro u hu ⟨u0, z, -⟩
    have e1 : ((c + u : ℕ) : ZMod b) = ((e : ℕ) : ZMod b) := by
      rw [rr] at z
      push_cast
      linear_combination z
    rw [CharP.natCast_eq_natCast (ZMod b) b] at e1
    have e2 : c + u = e + b := by
      have h1 : (c + u) % b = e := Eq.trans e1 (Nat.mod_eq_of_lt (by omega))
      have h2 := Nat.div_add_mod (c + u) b
      have h3 : (c + u) / b < 2 := Nat.div_lt_of_lt_mul (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h4 | h4
      · rw [Nat.lt_one_iff.1 h4] at h2
        omega
      · rw [h4] at h2
        omega
    omega
  -- the skew reflection off the exceptional point
  have refl : ∀ u < b, ∀ v : ZMod b, ¬(r + (u : ZMod b) = 0 ∧ v = r ∧ 0 < u) →
      Q u (r - v - u) = -Q u v := by
    intro u hu v ne
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · rw [Nat.cast_zero, sub_zero]
      exact hQ.lead_skew v
    rw [show r - v - u = r - u - v by ring]
    refine hQ.skew u v u0 hu fun c' => ne ⟨?_, c'.2, u0⟩
    have := c'.1
    rwa [Int.cast_add, ← hr, Int.cast_natCast] at this
  -- the differentiated entry
  have val : SkewExistenceAyb.ent h.xM I₁ (l - J₁) = SkewExistenceAyb.ent h'.xM I₂ (l' - J₂) ∧
      ∃ L ≤ 2 * b, L ≤ l ∧ L ≤ l' ∧
        ∀ m : ℕ, L ≤ m → dh m.toPNat' (SkewExistenceAyb.ent h.xM I₁ (l - J₁)) = 0 := by
    by_cases neg : t + k < c
    · have z : SkewExistenceAyb.ent h.xM I₁ (l - J₁) = 0 := hreach _ _ (by omega)
      refine ⟨by rw [z, hreach' _ _ (by omega)], 0, by omega, by omega, by omega, fun m _ => ?_⟩
      rw [z]
      exact map_zero (dhHom _)
    obtain ⟨v, hv⟩ : ∃ v : ℕ, v + c = t + k := ⟨t + k - c, by omega⟩
    have e1 : B.arm v I₁ = SkewExistenceAyb.ent h.xM I₁ (l - J₁) := by
      change armF (SkewExistenceAyb.ent h.xM) l e v I₁ = _
      rw [armF, ite_eq_left (by omega), show l + v - e - I₁ = l - J₁ by omega]
    have e2 : B'.arm v I₂ = SkewExistenceAyb.ent h'.xM I₂ (l' - J₂) := by
      change armF (SkewExistenceAyb.ent h'.xM) l' e v I₂ = _
      rw [armF, ite_eq_left (by omega), show l' + v - e - I₂ = l' - J₂ by omega]
    refine ⟨by rw [← e1, ← e2, aI₁ v (by omega), aI₂ v (by omega)], b + v + 1, by omega,
      by omega, by omega, fun m hm => ?_⟩
    rw [← e1, aI₁ v (by omega)]
    exact letters v (by omega) _ m (by omega)
  obtain ⟨val, L, L2, Ll, Ll', hV⟩ := val
  have deriv : B.deriv I₁ (l - J₁) (l - t) = B'.deriv I₂ (l' - J₂) (l' - t) :=
    deriv_eq_deriv h h' hreach hreach' (by omega) (by omega) Ll Ll' val hV fun m hm =>
      weights_of_units (h := h) (h' := h') S.units (by omega)
  have quad : quadPart B.X I₁ (l - J₁) (l - t) = quadPart B'.X I₂ (l' - J₂) (l' - t) := by
    by_cases neg : k + e < c
    · have z₁ : quadPart B.X I₁ (l - J₁) (l - t) = 0 := by
        refine B.quadPart_eq_zero ?_
        change I₁ + (l - J₁) + (l - t) + 2 * e < 2 * l
        omega
      have z₂ : quadPart B'.X I₂ (l' - J₂) (l' - t) = 0 := by
        refine B'.quadPart_eq_zero ?_
        change I₂ + (l' - J₂) + (l' - t) + 2 * e < 2 * l'
        omega
      rw [z₁, z₂]
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N + c = k + e := ⟨k + e - c, by omega⟩
    refine quadPart_eq_of_arms B B' (N := N) ?_ ?_ (fun u hu => ?_) (fun u hu => ?_)
      (fun u hu => ?_)
    · change I₁ + (l - J₁) + (l - t) + 2 * e = N + 2 * l
      omega
    · change I₂ + (l' - J₂) + (l' - t) + 2 * e = N + 2 * l'
      omega
    · rw [aI₁ u (by omega), aI₂ u (by omega)]
    · rw [aJ₁ u (by omega), aJ₂ u (by omega)]
    · rw [aT₁ u (by omega) (notex u (by omega)), aT₂ u (by omega) (notex u (by omega))]
  -- the two ordered identities
  set T : ℤ := (c : ℤ) - k with hT
  set x₁ : ℤ := (p : ℤ) + 1 + (x + k) with hx₁
  set x₂ : ℤ := (p' : ℤ) + 1 + (x + k) with hx₂
  have h1 := ordered_arms_int B (x := x₁) (T := T) (t := t) (I := I₁) (J := J₁) (U := U)
    (by change (I₁ : ℤ) = x₁ + t - e; omega) (by omega) (by change I₁ ≤ l; omega)
    (by change J₁ ≤ l; omega) t0 (by change t ≤ l; omega) (by change e + l < U; omega)
  have h2 := ordered_arms_int B' (x := x₂) (T := T) (t := t) (I := I₂) (J := J₂) (U := U)
    (by change (I₂ : ℤ) = x₂ + t - e; omega) (by omega) (by change I₂ ≤ l'; omega)
    (by change J₂ ≤ l'; omega) t0 (by change t ≤ l'; omega) (by change e + l' < U; omega)
  change B.deriv I₁ (l - J₁) (l - t) = _ + quadPart B.X I₁ (l - J₁) (l - t) at h1
  change B'.deriv I₂ (l' - J₂) (l' - t) = _ + quadPart B'.X I₂ (l' - J₂) (l' - t) at h2
  rw [← deriv, h1, ← quad] at h2
  replace h2 := add_right_cancel h2
  change ∑ u ∈ range U,
      ((B.arm u I₁ + B.arm u (l - t)) * B.ent (x₁ - u) J₁
        - (B.arm u (l - J₁) + B.arm u (l - t)) * B.ent I₁ ((J₁ : ℤ) + t - e + u)
        + B.arm u (l - J₁) * B.ent ((t : ℤ) - T - u) t
        - B.arm u I₁ * B.ent ((l : ℤ) - t) ((l : ℤ) - t + T + u))
    = ∑ u ∈ range U,
      ((B'.arm u I₂ + B'.arm u (l' - t)) * B'.ent (x₂ - u) J₂
        - (B'.arm u (l' - J₂) + B'.arm u (l' - t)) * B'.ent I₂ ((J₂ : ℤ) + t - e + u)
        + B'.arm u (l' - J₂) * B'.ent ((t : ℤ) - T - u) t
        - B'.arm u I₂ * B'.ent ((l' : ℤ) - t) ((l' : ℤ) - t + T + u)) at h2
  -- the four entries of a grade
  have i1 : ∀ u : ℕ, (J₁ : ℤ) + t - e + u = (I₁ : ℤ) + (T + u) := fun u => by omega
  have i2 : ∀ u : ℕ, (J₂ : ℤ) + t - e + u = (I₂ : ℤ) + (T + u) := fun u => by omega
  have f1 : ∀ u : ℕ, (J₁ : ℤ) = (x₁ - u) + (T + u) := fun u => by omega
  have f2 : ∀ u : ℕ, (J₂ : ℤ) = (x₂ - u) + (T + u) := fun u => by omega
  have o : ∀ u : ℕ, (t : ℤ) = ((t : ℤ) - T - u) + (T + u) := fun u => by ring
  have cl : ∀ (m : ℤ) (u : ℕ), m - t + T + u = (m - t) + (T + u) := fun m u => by ring
  -- from the grade `b` on they vanish
  have big : ∀ u, b ≤ u → ∀ y : ℤ, B.ent y (y + (T + u)) = 0 ∧ B'.ent y (y + (T + u)) = 0 :=
    fun u hu y => S.long y _ (by omega)
  have short : ∀ f : ℕ → HField, (∀ u, b ≤ u → f u = 0) →
      ∑ u ∈ range U, f u = ∑ u ∈ range b, f u := fun f hf =>
    (sum_subset (range_mono (by omega)) fun u _ hu =>
      hf u (not_lt.1 fun c' => hu (mem_range.2 c'))).symm
  rw [short _ fun u hu => by
      have a := (big u hu (x₁ - u)).1
      rw [← f1] at a
      have c' := (big u hu I₁).1
      rw [← i1] at c'
      have d' := (big u hu ((t : ℤ) - T - u)).1
      rw [← o] at d'
      have e' := (big u hu ((l : ℤ) - t)).1
      rw [← cl] at e'
      rw [a, c', d', e']
      ring,
    short _ fun u hu => by
      have a := (big u hu (x₂ - u)).2
      rw [← f2] at a
      have c' := (big u hu I₂).2
      rw [← i2] at c'
      have d' := (big u hu ((t : ℤ) - T - u)).2
      rw [← o] at d'
      have e' := (big u hu ((l' : ℤ) - t)).2
      rw [← cl] at e'
      rw [a, c', d', e']
      ring] at h2
  -- the fixed entries agree below the grade `b`
  have fixed : ∀ u < b,
      B.ent ((t : ℤ) - T - u) t = B'.ent ((t : ℤ) - T - u) t ∧
      B.ent ((l : ℤ) - t) ((l : ℤ) - t + T + u)
        = B'.ent ((l' : ℤ) - t) ((l' : ℤ) - t + T + u) := by
    intro u hu
    have xb : (t : ℤ) - T - u < b := by omega
    by_cases tlt : t < b
    · have H := S.strips t t0 tlt _ xb
      refine ⟨H.1, ?_⟩
      rw [show (l : ℤ) - t + T + u = (l : ℤ) - ((t : ℤ) - T - u) by ring,
        show (l' : ℤ) - t + T + u = (l' : ℤ) - ((t : ℤ) - T - u) by ring]
      exact H.2
    have opening : ∀ {m : ℕ} {E E₀ : Diagram} {g : Coequal E E₀ m}
        {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0},
        HeadCuts E m b c → b + c ≤ m → t ≤ m →
        (g.board e gr).ent ((t : ℤ) - T - u) t = 0 := by
      intro m E E₀ g gr H hm htm
      by_cases neg : (t : ℤ) - T - u < 0
      · exact board_ent_outside (Or.inl neg)
      obtain ⟨y, hy⟩ : ∃ y : ℕ, (t : ℤ) - T - u = y := ⟨((t : ℤ) - T - u).toNat, by omega⟩
      rw [hy]
      exact board_ent_cut (H.fixed hb hm).1 (by omega) (by omega) htm
    have closing : ∀ {m : ℕ} {E E₀ : Diagram} {g : Coequal E E₀ m}
        {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0},
        HeadCuts E m b c → 2 * b + c ≤ m →
        (g.board e gr).ent ((m : ℤ) - t) ((m : ℤ) - t + T + u) = 0 := by
      intro m E E₀ g gr H hm
      by_cases neg : (t : ℤ) - T - u < 0
      · exact board_ent_outside (Or.inr (by omega))
      obtain ⟨y, hy⟩ : ∃ y : ℕ, (m : ℤ) - t + T + u = y :=
        ⟨((m : ℤ) - t + T + u).toNat, by omega⟩
      rw [hy, show (m : ℤ) - t = ((m - t : ℕ) : ℤ) by omega]
      exact board_ent_cut (H.fixed hb (by omega)).2 (by omega) (by omega) (by omega)
    exact ⟨(opening S.cuts (by omega) (by omega)).trans
        (opening S.cuts' (by omega) (by omega)).symm,
      (closing S.cuts (by omega)).trans (closing S.cuts' (by omega)).symm⟩
  -- at an exceptional grade all four entries cross a cut, in each domain
  have exc : ∀ u < b, ex u → ∀ {m : ℕ} {E E₀ : Diagram} {g : Coequal E E₀ m}
      {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0} {q : ℕ},
      HeadCuts E m b c → 2 * b + c ≤ q + 1 → q + n + 2 * b + c ≤ m →
      ((q + 1 + x : ℕ) : ZMod b) = X →
      (g.board e gr).ent ((q : ℤ) + 1 + (x + k) - u) (q + 1 + x + c : ℕ) = 0 ∧
      (g.board e gr).ent (q + 1 + x + k + t - e : ℕ) (((q + 1 + x + c : ℕ) : ℤ) + t - e + u) = 0 ∧
      (g.board e gr).ent ((t : ℤ) - T - u) t = 0 ∧
      (g.board e gr).ent ((m : ℤ) - t) ((m : ℤ) - t + T + u) = 0 := by
    rintro u hu ⟨u0, zu, zs⟩ m E E₀ g gr q H qlow qroom qX
    have es : s = r := (sub_eq_zero.1 zs).symm
    have eu : c + u = e + b := by
      have e1 : ((c + u : ℕ) : ZMod b) = ((e : ℕ) : ZMod b) := by
        rw [rr] at zu
        push_cast
        linear_combination zu
      rw [CharP.natCast_eq_natCast (ZMod b) b] at e1
      have h1 : (c + u) % b = e := Eq.trans e1 (Nat.mod_eq_of_lt (by omega))
      have h2 := Nat.div_add_mod (c + u) b
      have h3 : (c + u) / b < 2 := Nat.div_lt_of_lt_mul (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h4 | h4
      · rw [Nat.lt_one_iff.1 h4] at h2
        omega
      · rw [h4] at h2
        omega
    have tc : t = c := by
      have hwk : w = (k : ZMod b) := by
        rw [hw, es, rr]
        ring
      have : w.val = k := by rw [hwk, ZMod.val_natCast_of_lt (by omega)]
      omega
    have cutat : ∀ y : ℕ, (y : ZMod b) = c → y < m → IsCut E y := fun y hy ym =>
      H.at_residue hcb hy ym
    have qX' : (q : ZMod b) + 1 + x = X := by
      rw [← qX]
      push_cast
      ring
    have first : (g.board e gr).ent ((q : ℤ) + 1 + (x + k) - u) (q + 1 + x + c : ℕ) = 0 := by
      have cut := cutat (q + 1 + x + c - X₀) (by
        rw [Nat.cast_sub (by omega), hX₀, ← qX']
        push_cast
        ring) (by omega)
      rw [show (q : ℤ) + 1 + (x + k) - u = ((q + 1 + x + k - u : ℕ) : ℤ) by omega]
      exact board_ent_cut cut (by omega) (by omega) (by omega)
    have second : (g.board e gr).ent (q + 1 + x + k + t - e : ℕ)
        (((q + 1 + x + c : ℕ) : ℤ) + t - e + u) = 0 := by
      have cut := cutat (q + 1 + x + k + t - e + (b + e - X₀ - k)) (by
        have e0 : q + 1 + x + k + t - e + (b + e - X₀ - k) + X₀ = q + 1 + x + t + b := by omega
        have := congrArg (Nat.cast : ℕ → ZMod b) e0
        rw [Nat.cast_add _ X₀, hX₀, Nat.cast_add _ b, ZMod.natCast_self, add_zero,
          Nat.cast_add _ t, qX, tc] at this
        rw [tc]
        linear_combination this) (by omega)
      rw [show ((q + 1 + x + c : ℕ) : ℤ) + t - e + u
        = ((q + 1 + x + c + t + u - e : ℕ) : ℤ) by omega]
      exact board_ent_cut cut (by omega) (by omega) (by omega)
    exact ⟨first, second, board_ent_outside (Or.inl (by omega)),
      board_ent_outside (Or.inr (by omega))⟩
  -- the difference, grade by grade
  set z : ℕ → HField := fun u => B.ent (x₁ - u) J₁ - B'.ent (x₂ - u) J₂ with hz
  set m : ℕ → HField := fun u =>
    B.ent I₁ ((I₁ : ℤ) + (T + u)) - B'.ent I₂ ((I₂ : ℤ) + (T + u)) with hm
  have key : ∑ u ∈ range b,
      ((B.arm u I₁ + B.arm u (l - t)) * z u - (B.arm u (l - J₁) + B.arm u (l - t)) * m u) = 0 := by
    rw [← sub_eq_zero.2 h2, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    by_cases hx' : ex u
    · have A := exc u hu' hx' (gr := hreach) (q := p) S.cuts low room hX
      have A' := exc u hu' hx' (gr := hreach') (q := p') S.cuts' low' room' hX'
      obtain ⟨a1, a2, a3, a4⟩ := A
      obtain ⟨b1, b2, b3, b4⟩ := A'
      change B.ent (x₁ - u) J₁ = 0 at a1
      change B.ent I₁ ((J₁ : ℤ) + t - e + u) = 0 at a2
      change B'.ent (x₂ - u) J₂ = 0 at b1
      change B'.ent I₂ ((J₂ : ℤ) + t - e + u) = 0 at b2
      change B.ent _ _ = 0 at a3 a4
      change B'.ent _ _ = 0 at b3 b4
      simp only [hz, hm]
      rw [← i1, ← i2, a1, a2, a3, a4, b1, b2, b3, b4]
      ring
    rw [(fixed u hu').1, (fixed u hu').2, i1, i2, aI₁ u hu', aI₂ u hu', aT₁ u hu' hx',
      aT₂ u hu' hx', aJ₁ u hu', aJ₂ u hu']
    simp only [hz, hm]
    ring
  -- beyond `k` both differences vanish
  have XX : ((p + 1 + x : ℕ) : ZMod b) = ((p' + 1 + x : ℕ) : ZMod b) := hX.trans hX'.symm
  have II : (I₁ : ZMod b) = (I₂ : ZMod b) := rI₁.trans rI₂.symm
  have beyond : ∀ u < b, k < u → z u = 0 ∧ m u = 0 := by
    intro u hu ku
    have cr : (c : ℤ) < T + u := by omega
    constructor
    · have H := ent_high_eq (h := h) (h' := h') (hreach := hreach) (hreach' := hreach')
        S.cuts S.cuts' hcb S.slabs (x := x₁ - u) (x' := x₂ - u) (r := T + u) (by
          rw [hx₁, hx₂]
          push_cast at XX ⊢
          linear_combination XX) cr (by omega) (by omega) (by omega) (by omega)
      rw [← f1, ← f2] at H
      exact sub_eq_zero.2 H
    · exact sub_eq_zero.2 (ent_high_eq (h := h) (h' := h') (hreach := hreach)
        (hreach' := hreach') S.cuts S.cuts' hcb S.slabs (x := I₁) (x' := I₂) (r := T + u)
        (by exact_mod_cast II) cr (by omega) (by omega) (by omega) (by omega))
  have cut : ∑ u ∈ range (k + 1),
      ((B.arm u I₁ + B.arm u (l - t)) * z u - (B.arm u (l - J₁) + B.arm u (l - t)) * m u) = 0 := by
    rw [sum_subset (range_mono (show k + 1 ≤ b by omega)) fun u hu hu' => ?_]
    · exact key
    have := beyond u (mem_range.1 hu) (by simp only [mem_range] at hu'; omega)
    rw [this.1, this.2, mul_zero, mul_zero, sub_zero]
  refine (cut.symm.trans (sum_congr rfl fun u hu => ?_))
  have hu' : u < b := by have := mem_range.1 hu; omega
  have uk : u ≤ k := by have := mem_range.1 hu; omega
  have a1 : B.ent ((p : ℤ) + 1 + (x + k - u)) ((p : ℤ) + 1 + (x + c))
      - B'.ent ((p' : ℤ) + 1 + (x + k - u)) ((p' : ℤ) + 1 + (x + c)) = z u := by
    simp only [hz]
    rw [show (p : ℤ) + 1 + (x + k - u) = x₁ - u by omega,
      show (p' : ℤ) + 1 + (x + k - u) = x₂ - u by omega,
      show (p : ℤ) + 1 + (x + c) = J₁ by omega, show (p' : ℤ) + 1 + (x + c) = J₂ by omega]
  have a2 : B.ent ((p : ℤ) + 1 + (x + k + t - e)) ((p : ℤ) + 1 + (x + k + t - e + c - k + u))
      - B'.ent ((p' : ℤ) + 1 + (x + k + t - e))
        ((p' : ℤ) + 1 + (x + k + t - e + c - k + u)) = m u := by
    simp only [hm]
    rw [show (p : ℤ) + 1 + (x + k + t - e) = I₁ by omega,
      show (p' : ℤ) + 1 + (x + k + t - e) = I₂ by omega,
      show (p : ℤ) + 1 + (x + k + t - e + c - k + u) = I₁ + (T + u) by omega,
      show (p' : ℤ) + 1 + (x + k + t - e + c - k + u) = I₂ + (T + u) by omega]
  have nX : Q u (r - (X + c - e) - u) = -Q u (X + c - e) := refl u hu' _ fun c' => X0 (by
    have h1 := c'.2.1
    rw [rr] at h1
    linear_combination h1)
  have ns : Q u (r - s - u) = -Q u s := refl u hu' s fun c' =>
    notex u uk ⟨c'.2.2, c'.1, by rw [c'.2.1, sub_self]⟩
  rw [a1, a2, aI₁ u hu', aT₁ u hu' (notex u uk), aJ₁ u hu', ns, nX,
    show s + (X + k - u) = s + X + k - u by ring]
  ring

/-! ## The subtracted rows -/

/-- The turned heading carries the negated lists. -/
theorem SlabLists.neg {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q) :
    SlabLists b d c e fun u s => -Q u s where
  b_pos := hQ.b_pos
  d_dvd := hQ.d_dvd
  e_lt := hQ.e_lt
  lead_skew s := by rw [hQ.lead_skew]
  skew u s h1 h2 h3 := by rw [hQ.skew u s h1 h2 h3]
  lead_period s := by rw [hQ.lead_period]
  lead_least l h := hQ.lead_least l fun s => neg_injective (h s)
  blank_low i h1 h2 := by rw [hQ.blank_low i h1 h2, neg_zero]
  blank_high i h1 h2 := by rw [hQ.blank_high i h1 h2, neg_zero]

variable {s φ d D' p p' : ℕ}

/-- **`SubtractedRows` from the two domains** (`lem:short-slab`, `e ≤ c`).  `S` and `T` are the
two orientations; the compared windows start at `p + 1`, `p' + 1`, congruent to `φ`; outside the
windows the two domains agree at adjusted length below `D` (the passage through a head and the
crossings). -/
theorem subtractedRows_of_domains [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) (w : Window h.left h.span_left p n)
    (w' : Window h'.left h'.span_left p' n)
    (S : SlabDomains h h' hreach hreach' b c D n p p' Q)
    (T : SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c D n
      (l - (p + n + 1)) (l' - (p' + n + 1)) fun u s => -Q u s)
    (c0 : 0 < c) (hcb : c < b) (hec : e ≤ c) (hcD : c < D) (hDb : D ∣ b)
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    (phase : ((p + 1 : ℕ) : ZMod b) = φ) (phase' : ((p' + 1 : ℕ) : ZMod b) = φ)
    (hrange : ∀ x : Corner n c d φ, 0 < φ + x.1.val ∧ φ + x.1.val < b)
    (outside : ∀ i j : ℤ, -(2 * b : ℤ) ≤ i → i < n + 2 * b → (c : ℤ) - D < j - i → j - i ≤ c →
      ¬(0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n) →
      (h.board e hreach).ent ((p : ℤ) + 1 + i) ((p : ℤ) + 1 + j)
        = (h'.board e hreach').ent ((p' : ℤ) + 1 + i) ((p' : ℤ) + 1 + j)) :
    SubtractedRows e D' Q w w' d c φ D := by
  classical
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hDb' : D ≤ b := Nat.le_of_dvd hb hDb
  have hcD' : c % D = c := Nat.mod_eq_of_lt hcD
  set B := h.board e hreach with hB
  set B' := h'.board e hreach' with hB'
  -- the window difference at integer indices
  set Z : ℤ → ℤ → HField := fun i j =>
    if 0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n then diffAt w w' i.toNat j.toNat else 0 with hZ
  have ident : ∀ i j : ℤ, -(2 * b : ℤ) ≤ i → i < n + 2 * b → (c : ℤ) - D < j - i → j - i ≤ c →
      B.ent ((p : ℤ) + 1 + i) ((p : ℤ) + 1 + j)
        - B'.ent ((p' : ℤ) + 1 + i) ((p' : ℤ) + 1 + j) = Z i j := by
    intro i j i0 i1 ilo hij
    by_cases inw : 0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n
    swap
    · simp only [hZ, ite_eq_right inw]
      exact sub_eq_zero.2 (outside i j i0 i1 ilo hij inw)
    obtain ⟨i', rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    have hi : i' < n := by omega
    have hj : j' < n := by omega
    have := w.le
    have := w'.le
    have := h.span_left
    have := h'.span_left
    have val : ∀ {m q : ℕ} {E E₀ : Diagram} {g : Coequal E E₀ m}
        {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0}
        (v : Window g.left g.span_left q n), q + n ≤ m →
        (g.board e gr).ent ((q : ℤ) + 1 + i') ((q : ℤ) + 1 + j') = wK v ⟨i', hi⟩ ⟨j', hj⟩ := by
      intro m q E E₀ g gr v hq
      change cint (SkewExistenceAyb.ent (cM g.left g.span_left)) _ ((m : ℤ) - _)
        = SkewExistenceAyb.ent (cM g.left g.span_left) (q + 1 + i') (m - (q + 1 + j'))
      unfold cint
      rw [ite_eq_left (by omega), show ((q : ℤ) + 1 + i').toNat = q + 1 + i' by omega,
        show ((m : ℤ) - ((q : ℤ) + 1 + j')).toNat = m - (q + 1 + j') by omega]
    simp only [hZ, ite_eq_left inw, Int.toNat_natCast]
    rw [val w (by omega), val w' (by omega)]
    exact (diffAt_val w w' ⟨i', hi⟩ ⟨j', hj⟩).symm
  have diff_out : ∀ i j : ℕ, ¬(i < n ∧ j < n) → diffAt w w' i j = 0 := fun i j c' =>
    dite_eq_right c'
  have Znat : ∀ i j : ℕ, Z i j = diffAt w w' i j := by
    intro i j
    simp only [hZ, Int.toNat_natCast]
    split_ifs with c'
    · rfl
    · exact (diff_out i j fun d' => c' ⟨by omega, by omega, by omega, by omega⟩).symm
  have Zne : ∀ i j : ℤ, Z i j ≠ 0 → ∃ I J : Fin n, (I : ℤ) = i ∧ (J : ℤ) = j ∧
      Z i j = (wK w - wK w') I J := by
    intro i j ne
    have inw : 0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n := by
      by_contra c'
      exact ne (ite_eq_right c')
    refine ⟨⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩, by simp only; omega, by simp only; omega,
      ?_⟩
    simp only [hZ, ite_eq_left inw]
    exact diffAt_val w w' ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩
  set π : ZMod b →+* ZMod D := ZMod.castHom hDb (ZMod D) with hπ
  have hπv : ∀ v : ZMod b, ((v.val : ℕ) : ZMod D) = π v := fun v => by
    rw [hπ, ZMod.castHom_apply, ZMod.natCast_val]
  have lc : (l : ZMod b) = c := by
    obtain ⟨q, hq⟩ := S.cuts.form
    rw [hq]
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
  intro i hi k hk0 hkD
  have corner : ∀ x : Corner n c d φ, (i = Sum.inl x ∨ i = Sum.inr x) → D ∣ φ + x.1.val := by
    rintro x (e' | e') <;> rw [e'] at hi
    · exact hi
    · have h1 := hrange x
      have h2 : D ∣ b - (φ + x.1.val) := hi
      have := Nat.dvd_sub hDb h2
      rwa [show b - (b - (φ + x.1.val)) = φ + x.1.val by omega] at this
  set z : ℕ → HField := fun u => if u ≤ k then famResp w w' i (k - u) else 0 with hz
  -- the rows at the allowed residues, with their second coefficients
  have main : ∃ m : ℕ → ZMod b → HField,
      (∀ u ≤ k, ∀ s : ZMod b, m u s ≠ 0 → ∃ I J : Fin n, m u s = (wK w - wK w') I J ∧
        J.val + (k - u) = I.val + c ∧
        Placed φ c D (((s + (k : ZMod b)).val : ℕ) : ZMod D) i I J) ∧
      ∀ s : ZMod b, s + (famCol b i : ZMod b) + k ≠ 0 →
        (∀ j, j + max 1 (c - e) ≤ k → s ≠ (((c : ℤ) - e - k + j : ℤ) : ZMod b)) →
        0 = ∑ u ∈ range (k + 1), (z u * (Q u (s + ((famCol b i : ZMod b) + k - u)) - Q u s)
          + m u s * (Q u ((famCol b i : ZMod b) + c - e) + Q u s)) := by
    set arc : ZMod b → Prop := fun s => s + (famCol b i : ZMod b) + k ≠ 0 ∧
      ∀ j, j + max 1 (c - e) ≤ k → s ≠ (((c : ℤ) - e - k + j : ℤ) : ZMod b) with harc
    have bounds : ∀ X₀ : ℕ, 0 < X₀ → X₀ < b → D ∣ X₀ → e < X₀ ∧ X₀ + k < b ∧ k + c < b + e := by
      intro X₀ h0 h1 dv
      have h2 : D ≤ X₀ := Nat.le_of_dvd h0 dv
      have h3 : D ≤ b - X₀ := Nat.le_of_dvd (by omega) (Nat.dvd_sub hDb dv)
      omega
    rcases i with x | x
    · have hx := hrange x
      have dx := corner x (Or.inl rfl)
      obtain ⟨b1, b2, b3⟩ := bounds _ hx.1 hx.2 dx
      have row : ∀ s, arc s → _ := fun s hs =>
        row_at (x := x.1.val) (k := k) (X := ((φ + x.1.val : ℕ) : ZMod b)) (s := s) hQ S c0 hcb
          hec hDb' letters x.2.2 hkD
          (by rw [Nat.cast_add, phase, Nat.cast_add])
          (by rw [Nat.cast_add, phase', Nat.cast_add]) (X₀ := φ + x.1.val) rfl b1 b2 b3 hs.1
          hs.2
      set τ : (s : ZMod b) → arc s → ℕ := fun s hs => (row s hs).choose with hτ
      set m : ℕ → ZMod b → HField := fun u s => if hs : arc s then
          Z ((x.1.val : ℤ) + k + τ s hs - e) ((x.1.val : ℤ) + k + τ s hs - e + c - k + u)
        else 0 with hm
      refine ⟨m, fun u hu s ne => ?_, fun s hs0 hs1 => ?_⟩
      · by_cases hs : arc s
        swap
        · exact absurd (dite_eq_right hs) ne
        have em : m u s = Z ((x.1.val : ℤ) + k + τ s hs - e)
            ((x.1.val : ℤ) + k + τ s hs - e + c - k + u) := dite_eq_left hs
        rw [em] at ne ⊢
        obtain ⟨I, J, hI, hJ, hZI⟩ := Zne _ _ ne
        refine ⟨I, J, hZI, by omega, ?_⟩
        change ((I.val + φ : ℕ) : ZMod D) = _
        rw [hπv]
        have tres : (τ s hs : ZMod b) = s + e := (row s hs).choose_spec.1
        have e1 : ((I.val + φ : ℕ) : ZMod b)
            = s + k + ((φ + x.1.val : ℕ) : ZMod b) := by
          have e0 : ((I.val + φ : ℕ) : ℤ) = (x.1.val : ℤ) + k + τ s hs - e + φ := by
            push_cast
            omega
          have := congrArg (Int.cast : ℤ → ZMod b) e0
          push_cast at this ⊢
          rw [this, tres]
          ring
        have := congrArg π e1
        rw [map_natCast, map_add, map_natCast] at this
        rw [this, (ZMod.natCast_eq_zero_iff _ _).2 dx, add_zero]
      · have hs : arc s := ⟨hs0, hs1⟩
        have H := (row s hs).choose_spec.2.2.2
        refine H.trans (sum_congr rfl fun u hu => ?_)
        have uk : u ≤ k := by have := mem_range.1 hu; omega
        have em : m u s = Z ((x.1.val : ℤ) + k + τ s hs - e)
            ((x.1.val : ℤ) + k + τ s hs - e + c - k + u) := dite_eq_left hs
        have ez : z u = Z ((x.1.val : ℤ) + k - u) ((x.1.val : ℤ) + c) := by
          have e1 : (x.1.val : ℤ) + k - u = ((x.1.val + (k - u) : ℕ) : ℤ) := by omega
          have e2 : (x.1.val : ℤ) + c = ((x.1.val + c : ℕ) : ℤ) := by omega
          rw [e1, e2, Znat]
          exact ite_eq_left uk
        have tb : τ s hs + k < b + c := (row s hs).choose_spec.2.1
        have te : e ≤ τ s hs := (row s hs).choose_spec.2.2.1
        have xc := x.2.2
        have h1 := ident ((x.1.val : ℤ) + k - u) ((x.1.val : ℤ) + c) (by omega) (by omega)
          (by omega) (by omega)
        have h2 := ident ((x.1.val : ℤ) + k + τ s hs - e)
          ((x.1.val : ℤ) + k + τ s hs - e + c - k + u) (by omega) (by omega) (by omega)
          (by omega)
        rw [← ez] at h1
        rw [← em] at h2
        rw [h1, h2]
        rfl
    · have hx := hrange x
      have dx := corner x (Or.inr rfl)
      have hxc := x.2.2
      set x' := n - 1 - x.1.val - c with hx'
      have wle := w.le
      have wle' := w'.le
      have hsl := h.span_left
      have hsl' := h'.span_left
      have low := S.room
      have low' := S.room'
      have rotX : ∀ {m q : ℕ}, (m : ZMod b) = c → ((q + 1 : ℕ) : ZMod b) = φ → q + n + 1 ≤ m →
          ((m - (q + n + 1) + 1 + x' : ℕ) : ZMod b) = ((b - (φ + x.1.val) : ℕ) : ZMod b) := by
        intro m q hm hq le
        have e0 : m - (q + n + 1) + 1 + x' + (q + 1) + x.1.val + c = m := by omega
        have := congrArg (Nat.cast : ℕ → ZMod b) e0
        rw [Nat.cast_add _ c, Nat.cast_add _ x.1.val, Nat.cast_add _ (q + 1), hq, hm] at this
        rw [Nat.cast_sub hx.2.le, ZMod.natCast_self, Nat.cast_add φ]
        linear_combination this
      have lc' : (l' : ZMod b) = c := by
        obtain ⟨q, hq⟩ := S.cuts'.form
        rw [hq]
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      obtain ⟨b1, b2, b3⟩ := bounds (b - (φ + x.1.val)) (by omega) (by omega)
        (Nat.dvd_sub hDb dx)
      have row : ∀ s, arc s → _ := fun s hs =>
        row_at (x := x') (k := k) (X := ((b - (φ + x.1.val) : ℕ) : ZMod b)) (s := s) hQ.neg T
          c0 hcb hec hDb' (fun v hv z m hm => by rw [dh_neg, letters v hv z m hm, neg_zero])
          (by omega) hkD (rotX lc phase (by omega))
          (rotX lc' phase' (by omega)) (X₀ := b - (φ + x.1.val)) rfl b1 b2 b3 hs.1 hs.2
      set τ : (s : ZMod b) → arc s → ℕ := fun s hs => (row s hs).choose with hτ
      set m : ℕ → ZMod b → HField := fun u s => if hs : arc s then
          Z ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e + c - k + u))
            ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e))
        else 0 with hm
      -- the turned entries are window differences
      have turn : ∀ i j : ℤ, 0 ≤ j → j < n + 2 * b → (c : ℤ) - D < j - i → j - i ≤ c →
          (h.rot.board e (reach_rot hreach)).ent (((l - (p + n + 1) : ℕ) : ℤ) + 1 + i)
              (((l - (p + n + 1) : ℕ) : ℤ) + 1 + j)
            - (h'.rot.board e (reach_rot hreach')).ent (((l' - (p' + n + 1) : ℕ) : ℤ) + 1 + i)
              (((l' - (p' + n + 1) : ℕ) : ℤ) + 1 + j)
          = Z ((n : ℤ) - 1 - j) ((n : ℤ) - 1 - i) := by
        intro i j j0 j1 ilo hij
        have a : ∀ {m q : ℕ} (i : ℤ), q + n + 1 ≤ m →
            (m : ℤ) - (((m - (q + n + 1) : ℕ) : ℤ) + 1 + i) = (q : ℤ) + 1 + ((n : ℤ) - 1 - i) :=
          fun i le => by omega
        rw [ent_board_rot, ent_board_rot, ← ident ((n : ℤ) - 1 - j) ((n : ℤ) - 1 - i) (by omega)
          (by omega) (by omega)
          (by omega)]
        rw [a i (by omega), a j (by omega), a i (by omega), a j (by omega)]
      refine ⟨m, fun u hu s ne => ?_, fun s hs0 hs1 => ?_⟩
      · by_cases hs : arc s
        swap
        · exact absurd (dite_eq_right hs) ne
        have em : m u s = Z ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e + c - k + u))
            ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e)) := dite_eq_left hs
        rw [em] at ne ⊢
        obtain ⟨I, J, hI, hJ, hZI⟩ := Zne _ _ ne
        refine ⟨I, J, hZI, by omega, ?_⟩
        change ((J.val + φ : ℕ) : ZMod D) + _ = (c : ZMod D)
        rw [hπv]
        have tres : (τ s hs : ZMod b) = s + e := (row s hs).choose_spec.1
        have e1 : ((J.val + φ : ℕ) : ZMod b) + (s + k)
            = c + ((φ + x.1.val : ℕ) : ZMod b) := by
          have e0 : ((J.val + φ : ℕ) : ℤ) = (x.1.val : ℤ) + c - k - τ s hs + e + φ := by
            push_cast
            omega
          have := congrArg (Int.cast : ℤ → ZMod b) e0
          push_cast at this ⊢
          rw [this, tres]
          ring
        have := congrArg π e1
        rw [map_add, map_add π (c : ZMod b), map_natCast, map_natCast, map_natCast] at this
        rw [this, (ZMod.natCast_eq_zero_iff _ _).2 dx, add_zero]
      · have hs : arc s := ⟨hs0, hs1⟩
        have H := (row s hs).choose_spec.2.2.2
        refine (neg_eq_zero.2 H.symm).symm.trans
          ((sum_neg_distrib _).symm.trans (sum_congr rfl fun u hu => ?_))
        have uk : u ≤ k := by have := mem_range.1 hu; omega
        have em : m u s = Z ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e + c - k + u))
            ((n : ℤ) - 1 - ((x' : ℤ) + k + τ s hs - e)) := dite_eq_left hs
        have ez : z u = Z ((n : ℤ) - 1 - ((x' : ℤ) + c)) ((n : ℤ) - 1 - ((x' : ℤ) + k - u)) := by
          have ezu : z u = famResp w w' (Sum.inr x) (k - u) := ite_eq_left uk
          have e1 : (n : ℤ) - 1 - ((x' : ℤ) + c) = (x.1.val : ℤ) := by omega
          rw [ezu, e1]
          change (if k - u ≤ x.1.val + c then
            diffAt w w' x.1.val (x.1.val + c - (k - u)) else 0) = _
          split_ifs with le
          · rw [show (n : ℤ) - 1 - ((x' : ℤ) + k - u) = ((x.1.val + c - (k - u) : ℕ) : ℤ) by
              omega, Znat]
          · exact (ite_eq_right (by omega)).symm
        have tb : τ s hs + k < b + c := (row s hs).choose_spec.2.1
        have te : e ≤ τ s hs := (row s hs).choose_spec.2.2.1
        have h1 := turn ((x' : ℤ) + k - u) ((x' : ℤ) + c) (by omega) (by omega) (by omega)
          (by omega)
        have h2 := turn ((x' : ℤ) + k + τ s hs - e)
          ((x' : ℤ) + k + τ s hs - e + c - k + u) (by omega) (by omega) (by omega) (by omega)
        rw [← ez] at h1
        rw [← em] at h2
        rw [h1, h2]
        change _ = z u * (Q u (s + (((b - (φ + x.1.val) : ℕ) : ZMod b) + k - u)) - Q u s)
          + m u s * (Q u (((b - (φ + x.1.val) : ℕ) : ZMod b) + c - e) + Q u s)
        ring
  obtain ⟨m, hm, hrow⟩ := main
  refine ⟨max 1 (c - e), z, m, by rw [hcD']; omega, fun u hu => ite_eq_left hu,
    fun u _ hu ne => absurd (ite_eq_right (not_le.2 hu)) ne, hm, fun s hsH hs => ?_⟩
  rw [hcD'] at hs ⊢
  have hs0 : s + (famCol b i : ZMod b) + k ≠ 0 := fun z => by
    refine hsH ?_
    have dX : D ∣ famCol b i := hi
    have XH : (famCol b i : ZMod b) ∈ H b D := by
      have := (mem_H (b := b) hDb (famCol b i : ℤ)).2 (by exact_mod_cast dX)
      rwa [Int.cast_natCast] at this
    have e : s + (k : ZMod b) = -(famCol b i : ZMod b) := by linear_combination z
    rw [e]
    exact neg_mem XH
  rw [hrow s hs0 hs, sum_add_distrib]
  congr 1
  unfold firstSum
  refine sum_subset (range_mono (show k + 1 ≤ b by omega)) fun u _ hu => ?_
  rw [mem_range] at hu
  have z0 : z u = 0 := ite_eq_right (by omega)
  rw [z0, zero_mul]

/-- **`lem:short-slab` from the domains** (`e ≤ c`): the two compared windows have equal kernels
and equal masks.  The domains and the agreement outside the windows are asked for at the steps
`D < b` of the growth; at `D = b` no corner is left. -/
theorem short_slab_of_domains [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) (w : Window h.left h.span_left p n)
    (w' : Window h'.left h'.span_left p' n) (hU : CommonUnits h.left h'.left n)
    (c0 : 0 < c) (hcd : c < d) (hcb : c < b) (hec : e ≤ c)
    (vis : CornersOnly w w' c d φ)
    (hrange : ∀ x : Corner n c d φ, 0 < φ + x.1.val ∧ φ + x.1.val < b)
    (hgrowth : SlabStep b d c e Q b)
    (S : ∀ D < b, SlabStep b d c e Q D →
      (∀ x y : Fin n, y.val = x.val + c → (wK w - wK w') x y ≠ 0 → D ∣ φ + x.val) →
      SlabDomains h h' hreach hreach' b c D n p p' Q ∧
        SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c D n
          (l - (p + n + 1)) (l' - (p' + n + 1)) fun u s => -Q u s)
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    (phase : ((p + 1 : ℕ) : ZMod b) = φ) (phase' : ((p' + 1 : ℕ) : ZMod b) = φ)
    (outside : ∀ D < b, ∀ i j : ℤ, -(2 * b : ℤ) ≤ i → i < n + 2 * b → (c : ℤ) - D < j - i →
      j - i ≤ c → ¬(0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n) →
      (h.board e hreach).ent ((p : ℤ) + 1 + i) ((p : ℤ) + 1 + j)
        = (h'.board e hreach').ent ((p' : ℤ) + 1 + i) ((p' : ℤ) + 1 + j)) :
    wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' := by
  refine short_slab_of_rows hQ w w' hU hcd vis hrange hgrowth fun D D' hD _ conf => ?_
  obtain ⟨hdD, hDb⟩ := hD.dvd hQ.d_dvd
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hcD : c < D := lt_of_lt_of_le hcd
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hDb hb) hdD)
  rcases lt_or_eq_of_le (Nat.le_of_dvd hb hDb) with lt | rfl
  · obtain ⟨S1, S2⟩ := S D lt hD conf
    exact subtractedRows_of_domains hQ w w' S1 S2 c0 hcb hec hcD hDb letters phase phase'
      hrange (outside D lt)
  -- at `D = b` no corner is left
  intro i hi
  refine absurd hi fun dv => ?_
  have inside : 0 < famCol D i ∧ famCol D i < D := by
    rcases i with x | x
    · exact hrange x
    · have := hrange x
      change 0 < D - (φ + x.1.val) ∧ D - (φ + x.1.val) < D
      omega
  have := Nat.le_of_dvd inside.1 dv
  omega

end SkewExistenceAyb.Slab
