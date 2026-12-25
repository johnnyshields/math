/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.ActiveGuard

/-!
# The negative ages at unequal totals (`subsec:negative-ages`)

With `C^s_x = Y'_{n-x,x+s}` and `Z^u_j = X'_{m+r-j,j+u}`, `eq:negative-shift`:
`∑_{s ≤ w} C^s_x (Z^{w-s}_j - Z^{w-s}_{j+x+s}) = 0` at the positions `j` off the two residues
`r`, `-w` modulo the modulus `l` of `eq:negative-gcd`, for `w < q₀`.
-/

namespace SkewExistenceAyb.Induction

open Finset

/-- **The modulus `l` of `eq:negative-gcd`**: it divides `p` and `q`, and both indices of `Y` at
the costs below `q` are its multiples.  The modulus of the paper is the largest such `l`
(`exists_negativeGcd`). -/
structure NegativeGcd (Y : ℕ → ℕ → HField) (n p q l : ℕ) : Prop where
  dvd_q : l ∣ q
  dvd_p : l ∣ p
  dvd_n : l ∣ n
  grid : ∀ t < q, ∀ I J, I + J = n + t → Y I J ≠ 0 → l ∣ I ∧ l ∣ J

/-- **`eq:negative-gcd`**: the largest modulus exists, and every `k ∣ q`, `k ∣ p` on whose grid
`Y` stays divides it (`h ∣ l ∣ q`). -/
theorem exists_negativeGcd (Y : ℕ → ℕ → HField) (n p q : ℕ) (qn : q ∣ n) :
    ∃ l, NegativeGcd Y n p q l ∧ ∀ k, NegativeGcd Y n p q k → k ∣ l := by
  set S : Set ℤ := {z | z = p ∨ z = q ∨ ∃ t < q, ∃ I J, I + J = n + t ∧ Y I J ≠ 0 ∧
    (z = I ∨ z = J)} with hS
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic (AddSubgroup.closure S)
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hg
  have mem : ∀ x : ℕ, (x : ℤ) ∈ S → g.natAbs ∣ x := fun x hx => by
    have : (x : ℤ) ∈ AddSubgroup.zmultiples (g.natAbs : ℤ) := hg ▸ AddSubgroup.subset_closure hx
    exact_mod_cast Int.mem_zmultiples_iff.1 this
  refine ⟨g.natAbs, ⟨mem q (Or.inr (Or.inl rfl)), mem p (Or.inl rfl),
    (mem q (Or.inr (Or.inl rfl))).trans qn, fun t tq I J ij ne => ?_⟩, fun k G => ?_⟩
  · exact ⟨mem I (Or.inr (Or.inr ⟨t, tq, I, J, ij, ne, Or.inl rfl⟩)),
      mem J (Or.inr (Or.inr ⟨t, tq, I, J, ij, ne, Or.inr rfl⟩))⟩
  · have le : AddSubgroup.closure S ≤ AddSubgroup.zmultiples (k : ℤ) := by
      rw [AddSubgroup.closure_le]
      intro z hz
      rw [SetLike.mem_coe, Int.mem_zmultiples_iff]
      rcases hz with rfl | rfl | ⟨t, tq, I, J, ij, ne, rfl | rfl⟩
      · exact_mod_cast G.dvd_p
      · exact_mod_cast G.dvd_q
      · exact_mod_cast (G.grid t tq I J ij ne).1
      · exact_mod_cast (G.grid t tq I J ij ne).2
    rw [hg] at le
    have := le (AddSubgroup.mem_zmultiples (g.natAbs : ℤ))
    exact_mod_cast Int.mem_zmultiples_iff.1 this

/-- One half of a cyclic coefficient of `eq:polarized` at total `m + n + s`, by layers, for sites
of any size. -/
theorem Guard.half_all {X Y : ℕ → ℕ → HField} {m n v p : ℕ} (G : Guard X Y m n v p)
    {a b c s : ℕ} (sum : a + b + c = m + n + s) :
    ∑ q ∈ range (b + 1), X a q * Y (b - q) c + ∑ q ∈ range (a + 1), X q b * Y c (a - q)
      = ∑ u ∈ range (s + 1),
          (X (m + u - b) b - X a (m + u - a)) * Guard.layer Y n (s - u) c := by
  have row0 : ∀ i, X i 0 = 0 := fun i => by rw [G.skX, G.rowX, neg_zero]
  -- one convolution, read by the layers of `X`
  have key : ∀ (a b : ℕ) (Z : ℕ → HField), Z 0 = 0 → a + b + c = m + n + s →
      (∀ q, a + q < m → Z q = 0) → ∀ g : ℕ → HField,
      (∀ q ≤ b, m ≤ a + q → a + q ≤ m + s → g q = Guard.layer Y n (m + s - a - q) c) →
      (∀ q ≤ b, m + s < a + q → g q = 0) →
      (∀ q, b < q → m ≤ a + q → a + q ≤ m + s → Guard.layer Y n (m + s - a - q) c = 0) →
      ∑ q ∈ range (b + 1), Z q * g q
        = ∑ u ∈ range (s + 1), Z (m + u - a) * Guard.layer Y n (s - u) c := by
    intro a b Z Z0 _ low g val high out
    refine sum_bij_ne_zero (fun q _ _ => a + q - m) (fun q hq ne => ?_) (fun q hq ne q' hq' ne'
      e => ?_)
      (fun u hu ne => ?_) (fun q hq ne => ?_)
    · rw [mem_range] at hq ⊢
      by_contra h
      exact ne (by rw [high q (by omega) (by omega), mul_zero])
    · have : m ≤ a + q := not_lt.1 fun h => ne (by rw [low q h, zero_mul])
      have : m ≤ a + q' := not_lt.1 fun h => ne' (by rw [low q' h, zero_mul])
      omega
    · rw [mem_range] at hu
      have pos : m + u - a ≠ 0 := fun h => ne (by rw [h, Z0, zero_mul])
      have le : m + u - a ≤ b := by
        by_contra h
        have z := out (m + u - a) (by omega) (by omega) (by omega)
        rw [show m + s - a - (m + u - a) = s - u by omega] at z
        exact ne (by rw [z, mul_zero])
      have gv := val (m + u - a) le (by omega) (by omega)
      rw [show m + s - a - (m + u - a) = s - u by omega] at gv
      exact ⟨m + u - a, mem_range.2 (by omega), by rwa [gv], by omega⟩
    · rw [mem_range] at hq
      have h1 : m ≤ a + q := not_lt.1 fun h => ne (by rw [low q h, zero_mul])
      have h2 : a + q ≤ m + s := not_lt.1 fun h => ne (by rw [high q (by omega) h, mul_zero])
      rw [val q (by omega) h1 h2, show m + (a + q - m) - a = q by omega,
        show s - (a + q - m) = m + s - a - q by omega]
  have zeroLayer : ∀ t, n + t < c → Guard.layer Y n t c = 0 := fun t h => ite_eq_right (by omega)
  have first : ∑ q ∈ range (b + 1), X a q * Y (b - q) c
      = ∑ u ∈ range (s + 1), -(X a (m + u - a) * Guard.layer Y n (s - u) c) := by
    have := key a b (fun q => X a q) (row0 _) sum (fun q h => G.belowX _ _ h)
      (fun q => -Y (b - q) c)
      (fun q qb h1 h2 => by
        unfold Guard.layer
        rw [ite_eq_left (by omega), G.skY, neg_neg,
          show n + (m + s - a - q) - c = b - q by omega])
      (fun q qb h => by rw [G.belowY _ _ (by omega), neg_zero])
      (fun q bq h1 h2 => zeroLayer _ (by omega))
    simp only [mul_neg, sum_neg_distrib] at this ⊢
    rw [← this, neg_neg]
  have second : ∑ q ∈ range (a + 1), X q b * Y c (a - q)
      = ∑ u ∈ range (s + 1), X (m + u - b) b * Guard.layer Y n (s - u) c := by
    refine key b a (fun q => X q b) (G.rowX _) (by omega) (fun q h => G.belowX _ _ (by omega))
      (fun q => Y c (a - q)) (fun q qa h1 h2 => ?_) (fun q qa h => G.belowY _ _ (by omega))
      (fun q aq h1 h2 => zeroLayer _ (by omega))
    unfold Guard.layer
    rw [ite_eq_left (by omega), show n + (m + s - b - q) - c = a - q by omega]
  rw [first, second, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

/-- **`eq:negative-shift`**, on the box of side `M`.  With `Z^u_j = X_{m+r-j,j+u}` and the layer
`V_s(a)` of `Y` at the first index `a`: `X` vanishes on the totals strictly between `m` and `m + r`,
`w < q ≤ m - n`, `l ∣ a`, and `l` divides neither `j - r` nor `j + w`. -/
theorem Guard.negative_shift {X Y : ℕ → ℕ → HField} {m n p q l r w a j M : ℕ}
    (G : Guard X Y m n 1 p) (L : NegativeGcd Y n p q l)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (mM : m + r ≤ M)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0)
    (qH : q ≤ m - n) (wq : w < q) (la : l ∣ a) (am : a ≤ m) (aj : a ≤ n + j) (_rj : r ≤ j)
    (fit : j + n + w - a ≤ m + r) (jm : j ≤ m + r)
    (hj : ¬(l : ℤ) ∣ (j : ℤ) - r) (hw : ¬l ∣ j + w) :
    ∑ s ∈ range (w + 1), Guard.layer Y n s a
      * (X (m + r - j) (j + (w - s)) - X (m + r - (j + n + s - a)) (j + n + w - a)) = 0 := by
  by_cases zero : ∀ s ≤ w, Guard.layer Y n s a = 0
  · exact sum_eq_zero fun s hs => by rw [zero s (by rw [mem_range] at hs; omega), zero_mul]
  push Not at zero
  obtain ⟨s₀, sw, ne⟩ := zero
  have nm := G.nm
  set b := m + r - j with hb
  set c := j + n + w - a with hc
  have sum : a + b + c = m + n + (r + w) := by omega
  have ln : (l : ℤ) ∣ (n : ℤ) := by exact_mod_cast L.dvd_n
  have lb : ¬l ∣ b := by
    intro d
    have d' : (l : ℤ) ∣ (b : ℤ) := by exact_mod_cast d
    have lm : (l : ℤ) ∣ (m : ℤ) := by exact_mod_cast L.dvd_p.trans G.p_dvd
    have := dvd_sub lm d'
    rw [show (m : ℤ) - b = (j : ℤ) - r by omega] at this
    exact hj this
  have lc : ¬l ∣ c := by
    intro d
    refine hw ?_
    have d' : (l : ℤ) ∣ (c : ℤ) := by exact_mod_cast d
    have a' : (l : ℤ) ∣ (a : ℤ) := by exact_mod_cast la
    have := dvd_sub (dvd_add d' a') ln
    rw [show (c : ℤ) + a - n = ((j + w : ℕ) : ℤ) by push_cast; omega] at this
    exact_mod_cast this
  -- the three sites carry no leading coefficient
  have aa : X a (m - a) = 0 := by
    by_contra h
    exact ne ((G.active_guard s₀ (by omega) a am).1 h)
  have row0 : ∀ i, X i 0 = 0 := fun i => by rw [G.skX, G.rowX, neg_zero]
  have off : ∀ d, ¬l ∣ d → X d (m - d) = 0 := fun d nd => by
    rcases le_or_gt d m with dm | dm
    · by_contra h
      exact nd (L.dvd_p.trans (G.supp d dm h))
    · rw [Nat.sub_eq_zero_of_le dm.le]
      exact row0 _
  have ab := off b lb
  have ac := off c lc
  have priv : ∀ d, ¬l ∣ d → ∀ t < q, Guard.layer Y n t d = 0 := by
    intro d nd t tq
    unfold Guard.layer
    split_ifs with h
    swap
    · rfl
    by_contra h'
    exact nd (L.grid t tq d (n + t - d) (by omega) h').1
  -- the two halves whose layer sits at a private site
  have dead : ∀ a' b' c' : ℕ, a' + b' + c' = m + n + (r + w) → ¬l ∣ c' →
      X a' (m - a') = 0 → X b' (m - b') = 0 →
      ∑ i ∈ range (b' + 1), X a' i * Y (b' - i) c' + ∑ i ∈ range (a' + 1), X i b' * Y c' (a' - i)
        = 0 := by
    intro a' b' c' sum' nc za zb
    rw [G.half_all sum']
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · have : X (m - b') b' = 0 := by
        rcases le_or_gt b' m with h | h
        · rw [G.skX, zb, neg_zero]
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact G.rowX _
      rw [Nat.add_zero, this, za, sub_zero, zero_mul]
    rcases lt_or_ge u r with c1 | c1
    · have h1 : X (m + u - b') b' = 0 := by
        rcases le_or_gt b' (m + u) with h | h
        · exact lower _ _ (by omega) (by omega)
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact G.rowX _
      have h2 : X a' (m + u - a') = 0 := by
        rcases le_or_gt a' (m + u) with h | h
        · exact lower _ _ (by omega) (by omega)
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact row0 _
      rw [h1, h2, sub_zero, zero_mul]
    rw [priv c' nc _ (by omega), mul_zero]
  have am' : a ≤ M := by omega
  have pol' := pol a am' b (by omega) c (by omega)
  rw [dead a b c sum lc aa ab, dead c a b (by omega) lb ac aa, zero_add, add_zero] at pol'
  -- the half with the layer at `a`
  rw [G.half_all (show b + c + a = m + n + (r + w) by omega)] at pol'
  have split : r + w + 1 = r + (w + 1) := by omega
  rw [split, sum_range_add] at pol'
  have low : ∑ u ∈ range r, (X (m + u - c) c - X b (m + u - b)) * Guard.layer Y n (r + w - u) a
      = 0 := by
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · have : X (m - c) c = 0 := by
        rcases le_or_gt c m with h | h
        · rw [G.skX, ac, neg_zero]
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact G.rowX _
      rw [Nat.add_zero, this, ab, sub_zero, zero_mul]
    · have h1 : X (m + u - c) c = 0 := by
        rcases le_or_gt c (m + u) with h | h
        · exact lower _ _ (by omega) (by omega)
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact G.rowX _
      have h2 : X b (m + u - b) = 0 := by
        rcases le_or_gt b (m + u) with h | h
        · exact lower _ _ (by omega) (by omega)
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact row0 _
      rw [h1, h2, sub_zero, zero_mul]
  rw [low, zero_add, ← sum_range_reflect] at pol'
  rw [← neg_eq_zero, ← sum_neg_distrib, ← pol']
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  have e : w + 1 - 1 - s = w - s := by omega
  rw [e, show r + w - (r + (w - s)) = s by omega, show m + (r + (w - s)) - b = j + (w - s) by omega]
  by_cases h : a ≤ n + s
  · rw [show m + (r + (w - s)) - c = m + r - (j + n + s - a) by omega]
    ring
  · have : Guard.layer Y n s a = 0 := ite_eq_right h
    rw [this]
    ring

/-- **`eq:negative-square`**, on the box of side `M`.  With `a = n - x`, `b = n - y`,
`c = m - n + r + w + x + y` and `T^u(y) = X_{n-y, m-n+r+u+y}`: when `a` and `b` carry no leading
coefficient and `l` does not divide `r + w`, the layers at `a` and `b` satisfy the square
identity.  Indices with a negative exponent are zero by the zero rows. -/
theorem Guard.negative_square {X Y : ℕ → ℕ → HField} {m n p q l r w M a b c : ℕ}
    (G : Guard X Y m n 1 p) (L : NegativeGcd Y n p q l)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0)
    (wq : w < q) (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a + b + c = m + n + (r + w))
    (lc : ¬l ∣ c)
    (safe : (X a (m - a) = 0 ∧ X b (m - b) = 0) ∨ ∀ d, Guard.layer Y n (r + w) d = 0) :
    ∑ s ∈ range (w + 1),
      (Guard.layer Y n s a
          * (X b (m + r + (w - s) - b) - X (m + r + (w - s) - c) c)
        + Guard.layer Y n s b
          * (X a (m + r + (w - s) - a) - X (m + r + (w - s) - c) c)) = 0 := by
  have nm := G.nm
  have row0 : ∀ i, X i 0 = 0 := fun i => by rw [G.skX, G.rowX, neg_zero]
  have ac : X c (m - c) = 0 := by
    rcases le_or_gt c m with h | h
    · by_contra ne
      exact lc (L.dvd_p.trans (G.supp c h ne))
    · rw [Nat.sub_eq_zero_of_le h.le]
      exact row0 _
  have priv : ∀ t < q, Guard.layer Y n t c = 0 := by
    intro t tq
    unfold Guard.layer
    split_ifs with h
    swap
    · rfl
    by_contra h'
    exact lc (L.grid t tq c (n + t - c) (by omega) h').1
  -- the leading entries at the three sites, on either side of the diagonal
  have lead : ∀ d, X d (m - d) = 0 → X (m - d) d = 0 := fun d z => by
    rw [G.skX, z, neg_zero]
  -- the layers of `X` strictly between `0` and `r`
  have mid : ∀ u d, 0 < u → u < r → X (m + u - d) d = 0 ∧ X d (m + u - d) = 0 := by
    intro u d u0 ur
    rcases le_or_gt d (m + u) with h | h
    · exact ⟨lower _ _ (by omega) (by omega), lower _ _ (by omega) (by omega)⟩
    · rw [Nat.sub_eq_zero_of_le h.le]
      exact ⟨G.rowX _, row0 _⟩
  -- the half whose layer sits at the private site
  have dead : ∑ i ∈ range (b + 1), X a i * Y (b - i) c
      + ∑ i ∈ range (a + 1), X i b * Y c (a - i) = 0 := by
    rw [G.half_all sum]
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · rcases safe with ⟨safea, safeb⟩ | gone
      · rw [Nat.add_zero, lead b safeb, safea, sub_zero, zero_mul]
      · rw [Nat.sub_zero, gone c, mul_zero]
    rcases lt_or_ge u r with c1 | c1
    · rw [(mid u b u0 c1).1, (mid u a u0 c1).2, sub_zero, zero_mul]
    rw [priv _ (by omega), mul_zero]
  have half : ∀ a' b' c' : ℕ, a' + b' + c' = m + n + (r + w) →
      ((X a' (m - a') = 0 ∧ X b' (m - b') = 0) ∨ ∀ d, Guard.layer Y n (r + w) d = 0) →
      ∑ i ∈ range (b' + 1), X a' i * Y (b' - i) c' + ∑ i ∈ range (a' + 1), X i b' * Y c' (a' - i)
        = ∑ s ∈ range (w + 1),
          (X (m + r + (w - s) - b') b' - X a' (m + r + (w - s) - a'))
            * Guard.layer Y n s c' := by
    intro a' b' c' sum' z
    rw [G.half_all sum', show r + w + 1 = r + (w + 1) by omega, sum_range_add]
    have low : ∑ u ∈ range r, (X (m + u - b') b' - X a' (m + u - a'))
        * Guard.layer Y n (r + w - u) c' = 0 := by
      refine sum_eq_zero fun u hu => ?_
      rw [mem_range] at hu
      rcases Nat.eq_zero_or_pos u with rfl | u0
      · rcases z with ⟨za, zb⟩ | gone
        · rw [Nat.add_zero, lead b' zb, za, sub_zero, zero_mul]
        · rw [Nat.sub_zero, gone c', mul_zero]
      · rw [(mid u b' u0 hu).1, (mid u a' u0 hu).2, sub_zero, zero_mul]
    rw [low, zero_add, ← sum_range_reflect]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    have e : w + 1 - 1 - s = w - s := by omega
    rw [e, show r + w - (r + (w - s)) = s by omega,
      show m + (r + (w - s)) = m + r + (w - s) by omega]
  have pol' := pol a aM b bM c cM
  rw [dead, zero_add, half b c a (by omega) (safe.imp (fun h => ⟨h.2, ac⟩) id),
    half c a b (by omega) (safe.imp (fun h => ⟨ac, h.1⟩) id),
    ← sum_add_distrib] at pol'
  rw [← neg_eq_zero, ← sum_neg_distrib, ← pol']
  refine sum_congr rfl fun s _ => ?_
  rw [G.skX a (m + r + (w - s) - a), G.skX c (m + r + (w - s) - c)]
  ring

end SkewExistenceAyb.Induction
