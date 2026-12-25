/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.NegativeSteps
import SkewExistenceAyb.Cases.SafeSites
import SkewExistenceAyb.Coefficient.AffineLift

/-!
# `eq:affine-lift` and its change of variables

At a grade `w` whose layer of `Y` of cost `r + w` does not vanish, `T^w` is constant on the safe
sites (`safe_constant`); the layers of cost `r + w` at the positions `t + k p` are then affine in
`k` (`affine_lift`), and one change of variables of order `r + w` makes `T^w` constant on all of
`q ℤ`.  It changes nothing below the totals `m + r + w` and `n + r + w`, so the data and the lower
grades persist.  `Data.exists_good` runs the induction of `subsec:negative-ages` through all the
grades.
-/

namespace SkewExistenceAyb.Induction

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- **`eq:negative-square` at a leading site.**  With `a = n - x`, `b = n - y`,
`c = m - n + r + w + x + y` and `0 < r`: when `b` carries no leading coefficient of `X` and `l`
does not divide `c`, the layer sum of `eq:negative-square` equals minus the leading entry at `a`
times the two layers of cost `r + w` at `b` and `c`. -/
theorem Guard.unsafe_square {X Y : ℕ → ℕ → HField} {m n p q l r w M a b c : ℕ}
    (G : Guard X Y m n 1 p) (L : NegativeGcd Y n p q l)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0) (r0 : 0 < r)
    (wq : w < q) (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a + b + c = m + n + (r + w))
    (lc : ¬l ∣ c) (ab : X b (m - b) = 0) :
    ∑ s ∈ range (w + 1),
      (Guard.layer Y n s a
          * (X b (m + r + (w - s) - b) - X (m + r + (w - s) - c) c)
        + Guard.layer Y n s b
          * (X a (m + r + (w - s) - a) - X (m + r + (w - s) - c) c))
      = -(X a (m - a) * (Guard.layer Y n (r + w) b + Guard.layer Y n (r + w) c)) := by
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
  have mid : ∀ u d, 0 < u → u < r → X (m + u - d) d = 0 ∧ X d (m + u - d) = 0 := by
    intro u d u0 ur
    rcases le_or_gt d (m + u) with h | h
    · exact ⟨lower _ _ (by omega) (by omega), lower _ _ (by omega) (by omega)⟩
    · rw [Nat.sub_eq_zero_of_le h.le]
      exact ⟨G.rowX _, row0 _⟩
  have half : ∀ a' b' c' : ℕ, a' + b' + c' = m + n + (r + w) →
      ∑ i ∈ range (b' + 1), X a' i * Y (b' - i) c' + ∑ i ∈ range (a' + 1), X i b' * Y c' (a' - i)
        = (X (m - b') b' - X a' (m - a')) * Guard.layer Y n (r + w) c'
          + ∑ s ∈ range (w + 1),
            (X (m + r + (w - s) - b') b' - X a' (m + r + (w - s) - a'))
              * Guard.layer Y n s c' := by
    intro a' b' c' sum'
    rw [G.half_all sum', show r + w + 1 = r + (w + 1) by omega, sum_range_add]
    have low : ∑ u ∈ range r, (X (m + u - b') b' - X a' (m + u - a'))
        * Guard.layer Y n (r + w - u) c'
        = (X (m - b') b' - X a' (m - a')) * Guard.layer Y n (r + w) c' := by
      rw [sum_eq_single_of_mem 0 (mem_range.2 r0)]
      · simp only [Nat.add_zero, Nat.sub_zero]
      · intro u hu u0
        rw [mem_range] at hu
        rw [(mid u b' (by omega) hu).1, (mid u a' (by omega) hu).2, sub_zero, zero_mul]
    rw [low, ← sum_range_reflect]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    have e : w + 1 - 1 - s = w - s := by omega
    rw [e, show r + w - (r + (w - s)) = s by omega,
      show m + (r + (w - s)) = m + r + (w - s) by omega]
  have pol' := pol a aM b bM c cM
  rw [half a b c sum, half b c a (by omega), half c a b (by omega)] at pol'
  have S1 : ∑ s ∈ range (w + 1),
      (X (m + r + (w - s) - b) b - X a (m + r + (w - s) - a)) * Guard.layer Y n s c = 0 :=
    sum_eq_zero fun s hs => by
      rw [mem_range] at hs
      rw [priv s (by omega), mul_zero]
  have e1 : X (m - b) b = 0 := by rw [G.skX, ab, neg_zero]
  have e2 : X (m - c) c = 0 := by rw [G.skX, ac, neg_zero]
  have e3 : X (m - a) a = -X a (m - a) := G.skX _ _
  have S23 : ∑ s ∈ range (w + 1),
        (X (m + r + (w - s) - c) c - X b (m + r + (w - s) - b)) * Guard.layer Y n s a
      + ∑ s ∈ range (w + 1),
        (X (m + r + (w - s) - a) a - X c (m + r + (w - s) - c)) * Guard.layer Y n s b
      = -∑ s ∈ range (w + 1),
      (Guard.layer Y n s a
          * (X b (m + r + (w - s) - b) - X (m + r + (w - s) - c) c)
        + Guard.layer Y n s b
          * (X a (m + r + (w - s) - a) - X (m + r + (w - s) - c) c)) := by
    rw [← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [G.skX (m + r + (w - s) - a) a, G.skX c (m + r + (w - s) - c)]
    ring
  rw [e1, e2, e3, S1, ab, ac] at pol'
  linear_combination -pol' + S23

/-- The leading diagonal of `Y` as the profile `W` of `lem:lowest`: of period `p` and least period
`d`, odd about `n`, blank on `[n, m]` and below the first support site `t`. -/
structure Profile (Y : ℕ → ℕ → HField) (m n p q t d : ℕ) (W : ℤ → HField) : Prop where
  per : Periodic W p
  odd : ∀ i, W (n - i) = -W i
  blank : ∀ i : ℤ, (n : ℤ) ≤ i → i ≤ m → W i = 0
  diag : ∀ j : ℕ, 0 < j → j < n → Y j (n - j) = W j
  perd : Periodic W d
  least : ∀ z : ℤ, Periodic W z → (d : ℤ) ∣ z
  qd : q ∣ d
  dp : d ∣ p
  d0 : 0 < d
  bound : m - n + 2 * t + q ≤ d
  low : ∀ j : ℤ, 0 < j → j < t → W j = 0

namespace Data

variable {X Y : ℕ → ℕ → HField} {m n p q l r t M d : ℕ} {W : ℤ → HField}

/-- The profile vanishes off `q ℤ`. -/
theorem profile_off (D : Data X Y m n p q l r t M) (P : Profile Y m n p q t d W) {j : ℤ}
    (qj : ¬(q : ℤ) ∣ j) : W j = 0 := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  have bound := D.bound
  have qp' : (q : ℤ) ∣ p := by exact_mod_cast D.qp
  set j' := j % (p : ℤ) with hj'
  have j0 := Int.emod_nonneg j (by omega : (p : ℤ) ≠ 0)
  have j1 := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < p)
  have jj : j = j' + (j / p) * p := by
    have := Int.emod_add_mul_ediv j p
    linarith
  have e : W j = W j' := by
    have := P.per.int_mul (j / p) j'
    rw [← this]
    congr 1
  have qj' : ¬(q : ℤ) ∣ j' := fun h => qj (by
    have := dvd_add h (qp'.mul_left (j / p))
    rwa [← jj] at this)
  have jpos : 0 < j' := lt_of_le_of_ne j0 fun h => qj' (h ▸ dvd_zero _)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j' from j0)
  rw [e, hk]
  have k0 : 0 < k := by omega
  have kn : k < n := by omega
  rw [← P.diag k k0 kn]
  by_contra h
  exact qj' (hk ▸ by exact_mod_cast D.leadq k h)

/-- The layer of cost zero at the site `q i` is the profile. -/
theorem V0_profile (D : Data X Y m n p q l r t M) (P : Profile Y m n p q t d W) {i : ℤ}
    (lo : -((m - n : ℕ) : ℤ) ≤ q * i) (hi : (q : ℤ) * i ≤ n) :
    V Y n 0 ((n : ℤ) - q * i).toNat = W (n - q * i) := by
  have nm := D.guard.nm
  set x : ℤ := q * i with hx
  set a := ((n : ℤ) - x).toNat with ha
  have az : (a : ℤ) = n - x := Int.toNat_of_nonneg (by omega)
  rw [← az]
  rcases lt_trichotomy a n with c | c | c
  · rcases Nat.eq_zero_or_pos a with a0 | a0
    · rw [a0, D.V_zero_row, Nat.cast_zero]
      have h1 := P.odd 0
      rw [sub_zero] at h1
      have h2 := P.blank n le_rfl (by exact_mod_cast nm)
      rw [h2] at h1
      exact (neg_eq_zero.1 h1.symm).symm
    · unfold V Guard.layer
      rw [ite_eq_left (by omega), Nat.add_zero, P.diag a a0 c]
  · rw [c, P.blank n le_rfl (by exact_mod_cast nm)]
    unfold V Guard.layer
    rw [ite_eq_left (by omega), Nat.add_zero, Nat.sub_self, D.guard.skY,
      D.guard.rows 0 one_pos, neg_zero]
  · rw [V_far (by omega), P.blank a (by omega) (by omega)]

/-- **The safe-site constancy**: `T^w` is constant on the sites `q i` whose mirror carries no
leading coefficient of `X`. -/
theorem safe_sites (D : Data X Y m n p q l r t M) (P : Profile Y m n p q t d W) {w : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w) {x : ℤ} (qx : (q : ℤ) ∣ x)
    (xH : -((m - n : ℕ) : ℤ) ≤ x) (xn : x ≤ (n : ℤ) - q)
    (safe : X ((n : ℤ) - x).toNat (m - ((n : ℤ) - x).toNat) = 0) :
    T X m n r w x = T X m n r w 0 := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  obtain ⟨V0, -, qt⟩ := D.V0_lift
  have nm := D.guard.nm
  have mM := D.mM
  have bound := D.bound
  have qtle := D.qt
  have tn := D.tn
  have pbound := P.bound
  have lq' := Nat.le_of_dvd q0 lq
  have big : 2 * p + q ≤ n := by omega
  have lq'' : (l : ℤ) ∣ q := by exact_mod_cast lq
  have dp := P.dp
  have dle : d ≤ p := Nat.le_of_dvd p0 dp
  set N := p / q with hN
  set h := (m - n) / q with hh
  set τ := t / q with hτ
  set e := d / q with he
  set Mm := m / p with hMm
  have qqp : q ∣ p := D.qp
  have qN : q * N = p := Nat.mul_div_cancel' qqp
  have qH' : q ∣ m - n := Nat.dvd_sub (qqp.trans D.guard.p_dvd) D.qn
  have qh : q * h = m - n := Nat.mul_div_cancel' qH'
  have qτ : q * τ = t := Nat.mul_div_cancel' qt
  have qe : q * e = d := Nat.mul_div_cancel' P.qd
  have pM : p * Mm = m := Nat.mul_div_cancel' D.guard.p_dvd
  have eN : e ∣ N := by
    have : q * e ∣ q * N := by rw [qe, qN]; exact dp
    exact Nat.dvd_of_mul_dvd_mul_left q0 this
  have N0 : 0 < N := Nat.div_pos (Nat.le_of_dvd p0 qqp) q0
  have : NeZero N := ⟨N0.ne'⟩
  have qN' : (q : ℤ) * N = p := by exact_mod_cast qN
  have qh' : (q : ℤ) * h = ((m - n : ℕ) : ℤ) := by exact_mod_cast qh
  have qτ' : (q : ℤ) * τ = t := by exact_mod_cast qτ
  have Mm3 : 3 ≤ Mm := (Nat.le_div_iff_mul_le p0).2 three
  have top : (q : ℤ) * ((Mm : ℤ) * N - h) = n := by
    have pM' : (p : ℤ) * Mm = m := by exact_mod_cast pM
    have : (q : ℤ) * ((Mm : ℤ) * N - h) = (q * N) * Mm - q * h := by ring
    rw [this, qN', qh', pM']
    omega
  have q0' : (0 : ℤ) < q := by exact_mod_cast q0
  set c : ZMod N → HField := fun g => W (n - q * g.val) with hc
  have cint : ∀ i : ℤ, c (i : ZMod N) = W (n - q * i) := by
    intro i
    have v : (((i : ZMod N).val : ℕ) : ℤ) = i % N := ZMod.val_intCast i
    have := P.per.int_mul (i / N) (n - q * i)
    simp only [hc, v]
    rw [← this]
    congr 1
    rw [Int.cast_id, Int.emod_def, ← qN']
    ring
  have hh0 : 0 < h := Nat.div_pos (Nat.le_of_dvd (by omega) qH') q0
  have τ0 : 0 < τ := Nat.div_pos D.qt q0
  have bnd : h + 2 * τ + 1 ≤ e := by
    refine Nat.le_of_mul_le_mul_left ?_ q0
    rw [mul_add, mul_add, mul_one, qh, qe, show q * (2 * τ) = 2 * (q * τ) by ring, qτ]
    exact pbound
  -- the data of the profile on the cycle
  have per : ∀ g z, ZMod.castHom eN (ZMod e) z = 0 → c (g + z) = c g := by
    intro g z hz
    have ez : (e : ℤ) ∣ (z.val : ℤ) := by
      have : ((z.val : ℕ) : ZMod e) = 0 := by
        rwa [ZMod.castHom_apply, ← ZMod.natCast_val] at hz
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).1 this
    obtain ⟨k, hk⟩ := ez
    have eg : (((g.val : ℤ) + (z.val : ℤ) : ℤ) : ZMod N) = g + z := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    have eg' : ((g.val : ℤ) : ZMod N) = g := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have h1 := cint ((g.val : ℤ) + (z.val : ℤ))
    have h2 := cint (g.val : ℤ)
    rw [eg] at h1
    rw [eg'] at h2
    rw [h1, h2]
    have := P.perd.int_mul (-k) (n - q * (g.val : ℤ))
    rw [← this]
    congr 1
    have qe' : (q : ℤ) * e = d := by exact_mod_cast qe
    rw [Int.cast_id, hk, ← qe']
    ring
  have least : ∀ z : ZMod N, (∀ g, c (g + z) = c g) → ZMod.castHom eN (ZMod e) z = 0 := by
    intro z hz
    have perW : Periodic W ((q : ℤ) * z.val) := by
      intro x
      by_cases qx : (q : ℤ) ∣ x
      swap
      · rw [D.profile_off P qx, D.profile_off P fun c' => qx (by
          have := dvd_sub c' (dvd_mul_right (q : ℤ) z.val)
          rwa [add_sub_cancel_right] at this)]
      have qn : (q : ℤ) ∣ n := by exact_mod_cast D.qn
      obtain ⟨k, hk⟩ := dvd_sub qn qx
      have ex : x = n - q * k := by omega
      have h1 := cint (k - z.val)
      have h2 := cint k
      have zc : ((k - (z.val : ℤ) : ℤ) : ZMod N) + z = (k : ZMod N) := by
        rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_add_cancel]
      have h3 := hz ((k - (z.val : ℤ) : ℤ) : ZMod N)
      rw [zc, h1, h2] at h3
      rw [ex, h3]
      congr 1
      ring
    have dz := P.least _ perW
    rw [← qe, Nat.cast_mul] at dz
    have ez := Int.dvd_of_mul_dvd_mul_left q0'.ne' dz
    have : ((z.val : ℕ) : ZMod e) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (by exact_mod_cast ez)
    rwa [ZMod.castHom_apply, ← ZMod.natCast_val]
  have odd : ∀ g, c (-(h : ZMod N) - g) = -c g := by
    intro g
    have eg : ((g.val : ℤ) : ZMod N) = g := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have h1 := cint (-(h : ℤ) - (g.val : ℤ))
    have h2 := cint (g.val : ℤ)
    rw [eg] at h2
    rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast (R := ZMod N) h, eg] at h1
    rw [h1, h2]
    have a := P.odd ((n : ℤ) - q * g.val)
    rw [sub_sub_cancel] at a
    rw [← a]
    have := P.per.int_mul (Mm : ℤ) ((q : ℤ) * (g.val : ℤ))
    rw [← this]
    congr 1
    have pM' : (p : ℤ) * Mm = m := by exact_mod_cast pM
    have qh2 : (q : ℤ) * h = (m : ℤ) - n := by rw [qh']; omega
    linear_combination qh2 - pM'
  have blank : ∀ i : ℤ, -(h : ℤ) ≤ i → i < τ → c (i : ZMod N) = 0 := by
    intro i i1 i2
    rw [cint]
    rcases le_or_gt i 0 with c' | c'
    · have h1 : -((q : ℤ) * h) ≤ q * i := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left i1 q0'.le
      have h2 : (q : ℤ) * i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos q0'.le c'
      exact P.blank _ (by omega) (by omega)
    · rw [P.odd, neg_eq_zero]
      refine P.low _ (mul_pos q0' c') ?_
      rw [← qτ']
      exact mul_lt_mul_of_pos_left i2 q0'
  have first : c (τ : ZMod N) ≠ 0 := by
    have := cint (τ : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, qτ', P.odd, neg_ne_zero]
    have h1 := D.lead
    have h2 := P.diag (n - t) (by omega) (by omega)
    rw [show n - (n - t) = t by omega] at h2
    rw [h2, show (((n - t : ℕ)) : ℤ) = (n : ℤ) - t by omega, P.odd, neg_ne_zero] at h1
    exact h1
  have gen : AddSubgroup.closure {g : ZMod N | c g ≠ 0} = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨v, rfl⟩ := ZMod.intCast_surjective z
    have sub : ∀ x : ℤ, x ∈ AddSubgroup.closure
        {x : ℤ | ∃ j : ℕ, j ≤ n ∧ Y j (n - j) ≠ 0 ∧ (j : ℤ) = x} →
        ∃ u : ℤ, x = q * u ∧ (u : ZMod N) ∈ AddSubgroup.closure {g : ZMod N | c g ≠ 0} := by
      intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨j, jn, ne, rfl⟩ := hx
        have j0 : 0 < j := Nat.pos_of_ne_zero fun z => ne (by
          rw [z]
          exact D.guard.rows 0 one_pos _)
        have jlt : j < n := lt_of_le_of_ne jn fun e' => ne (by
          rw [e', Nat.sub_self, D.guard.skY, D.guard.rows 0 one_pos, neg_zero])
        obtain ⟨i, hi⟩ := D.leadq j ne
        refine ⟨i, by rw [hi, Nat.cast_mul], AddSubgroup.subset_closure ?_⟩
        change c ((i : ℤ) : ZMod N) ≠ 0
        rw [cint, P.odd, neg_ne_zero, ← Nat.cast_mul, ← hi, ← P.diag j j0 jlt]
        exact ne
      | zero => exact ⟨0, by simp, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, rfl, pa⟩ := hx
        obtain ⟨b, rfl, pb⟩ := hy
        refine ⟨a + b, by ring, ?_⟩
        rw [Int.cast_add]
        exact add_mem pa pb
      | neg x _ hx =>
        obtain ⟨a, rfl, pa⟩ := hx
        refine ⟨-a, by ring, ?_⟩
        rw [Int.cast_neg]
        exact neg_mem pa
    have mem : (q : ℤ) * v ∈ AddSubgroup.closure
        {x : ℤ | ∃ j : ℕ, j ≤ n ∧ Y j (n - j) ≠ 0 ∧ (j : ℤ) = x} := by
      have := AddSubgroup.zsmul_mem _ D.base v
      rwa [smul_eq_mul, mul_comm] at this
    obtain ⟨u, e', h'⟩ := sub _ mem
    have : v = u := mul_left_cancel₀ q0'.ne' e'
    rwa [this]
  -- the two-leg equation on safe legs
  set TT : ℤ → HField := fun i => T X m n r w (q * i) with hTT
  set S : ℤ → Prop := fun i => X ((n : ℤ) - q * i).toNat (m - ((n : ℤ) - q * i).toNat) = 0 with hS
  have safeS : ∀ i : ℤ, -(h : ℤ) ≤ i → (i : ZMod N) ≠ -(h : ZMod N) → S i := by
    intro i _ ni
    simp only [hS]
    rcases le_or_gt ((n : ℤ) - q * i) 0 with c' | c'
    · rw [Int.toNat_of_nonpos c', Nat.sub_zero, D.guard.rowX]
    refine D.off fun dp' => ni ?_
    have d1 : (p : ℤ) ∣ (n : ℤ) - q * i := by
      have : (p : ℤ) ∣ ((((n : ℤ) - q * i).toNat : ℕ) : ℤ) := by exact_mod_cast dp'
      rwa [Int.toNat_of_nonneg c'.le] at this
    have pm : (p : ℤ) ∣ m := by exact_mod_cast D.guard.p_dvd
    have d2 := dvd_sub pm d1
    rw [show (m : ℤ) - (n - q * i) = q * (i + h) by rw [mul_add, qh']; omega, ← qN'] at d2
    have d3 := Int.dvd_of_mul_dvd_mul_left q0'.ne' d2
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d3
    rw [Int.cast_add, Int.cast_natCast] at this
    exact eq_neg_of_add_eq_zero_left this
  have rows : ∀ b ≤ m, l ∣ b → RowZero X Y m n q l r w b :=
    fun b bm lb => D.row_all wq hw IH bm lb
  have lower : ∀ x y : ℤ, (q : ℤ) ∣ x → (q : ℤ) ∣ y → -((m - n : ℕ) : ℤ) ≤ x →
      x ≤ (n : ℤ) → ∀ s, 1 ≤ s → s ≤ w → V Y n s ((n : ℤ) - x).toNat
        * (F X m n q l r (w - s) ((y / l : ℤ) : ZMod (q / l))
          - F X m n q l r (w - s) (((x / l : ℤ) : ZMod (q / l)) + ((y / l : ℤ) : ZMod (q / l))
            + ((s / l : ℕ) : ZMod (q / l)))) = 0 := by
    intro x y qx qy xH xn s s1 sw
    have lx := lq''.trans qx
    have lc : l ∣ ((n : ℤ) - x).toNat := by
      have : (l : ℤ) ∣ (((n : ℤ) - x).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega)]
        exact dvd_sub (by exact_mod_cast ln) lx
      exact_mod_cast this
    have h' := D.row_term (x := y) wq lx xn xH (rows _ (by omega) lc) s1 sw
    rw [D.cast_qmul qx, D.cast_qmul qy] at *
    simpa using h'
  have square : ∀ i j : ℤ, -(h : ℤ) ≤ i → -(h : ℤ) ≤ j → -(h : ℤ) ≤ i + j →
      i + j < (Mm : ℤ) * N - h → i < (Mm : ℤ) * N - h → j < (Mm : ℤ) * N - h → S i → S j →
      c (i : ZMod N) * (TT j - TT (i + j)) + c (j : ZMod N) * (TT i - TT (i + j)) = 0 := by
    intro i j hi hj hij ht iK jK Si Sj
    have scale : ∀ z : ℤ, -(h : ℤ) ≤ z → -((m - n : ℕ) : ℤ) ≤ q * z := fun z hz => by
      rw [← qh', ← mul_neg]
      exact mul_le_mul_of_nonneg_left hz q0'.le
    have upper : ∀ z : ℤ, z < (Mm : ℤ) * N - h → (q : ℤ) * z ≤ n - q := fun z hz => by
      have := mul_le_mul_of_nonneg_left (show z ≤ (Mm : ℤ) * N - h - 1 by omega) q0'.le
      rwa [mul_sub, mul_one, top] at this
    have xH := scale i hi
    have yH := scale j hj
    have sum := scale (i + j) hij
    have xy := upper (i + j) ht
    rw [mul_add] at sum xy
    have xn : (q : ℤ) * i ≤ n - q := upper i iK
    have yn : (q : ℤ) * j ≤ n - q := upper j jK
    have qx : (q : ℤ) ∣ q * i := dvd_mul_right _ _
    have qy : (q : ℤ) ∣ q * j := dvd_mul_right _ _
    have key := D.csquare (x := q * i) (y := q * j) wq hw IH (lq''.trans qx) (lq''.trans qy)
      (by omega) (by omega) xH yH sum (by omega) (fun _ _ _ _ => by omega)
      (fun _ _ _ _ => by omega) (Or.inl ⟨Si, Sj⟩)
    rw [sum_eq_zero fun s hs => ?_, add_zero, D.V0_profile P xH (by omega),
      D.V0_profile P yH (by omega), ← mul_add] at key
    · rw [cint, cint]
      simp only [hTT, mul_add]
      rw [mul_add] at key
      exact key
    rw [mem_Ico] at hs
    have h1 := lower (q * i) (q * j) qx qy xH (by omega) s hs.1 (by omega)
    have h2 := lower (q * j) (q * i) qy qx yH (by omega) s hs.1 (by omega)
    rw [add_comm ((((q : ℤ) * j / l : ℤ)) : ZMod (q / l))] at h2
    rw [h1, h2, add_zero]
  have main := safe_constant eN c TT S Mm3 hh0 τ0 bnd per least odd blank first gen safeS square
  obtain ⟨i, rfl⟩ := qx
  have i1 : -(h : ℤ) ≤ i := by
    refine le_of_mul_le_mul_left ?_ q0'
    rwa [mul_neg, qh']
  have i2 : i < (Mm : ℤ) * N - h := by
    refine lt_of_mul_lt_mul_left ?_ q0'.le
    rw [top]
    omega
  have := main i i1 i2 safe
  simpa only [hTT, mul_zero] using this

/-- **The square at an unsafe site.**  With `x = jp - (m - n)` and `y = t + kp`, the leading entry
`A` of `X` at `m - jp` sees the layers of cost `r + w` at `n - t - kp` and at
`n - t - (kp + jp)`; the row at `n - y` is settled, so the lower costs drop out. -/
theorem unsafe_square (D : Data X Y m n p q l r t M) (r0 : 0 < r) {w : ℕ} (wq : w < q)
    (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w) {jp kp : ℕ} (hj : p ∣ jp) (hk : p ∣ kp)
    (jp0 : 0 < jp) (fit : jp + kp + p ≤ m) (ne : X (m - jp) (m - (m - jp)) ≠ 0) :
    X (m - jp) (m - (m - jp))
        * (V Y n (r + w) (n - t - (kp + jp)) - V Y n (r + w) (n - t - kp))
      = V Y n 0 (n - t - kp) * (T X m n r w ((jp : ℤ) - (m - n : ℕ))
          - T X m n r w ((jp : ℤ) - (m - n : ℕ) + ((t + kp : ℕ) : ℤ))) := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  obtain ⟨V0, -, qt⟩ := D.V0_lift
  have nm := D.guard.nm
  have mM := D.mM
  have bound := D.bound
  have qtle := D.qt
  have tn := D.tn
  have lq' := Nat.le_of_dvd q0 lq
  have lq'' : (l : ℤ) ∣ q := by exact_mod_cast lq
  have qp' : (q : ℤ) ∣ p := by exact_mod_cast D.qp
  have pp : p ∣ jp + kp := Nat.dvd_add hj hk
  have lj : l ∣ jp := lp.trans hj
  have lk : l ∣ kp := lp.trans hk
  have qj : q ∣ jp := D.qp.trans hj
  have qk : q ∣ kp := D.qp.trans hk
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = (jp : ℤ) - (m - n : ℕ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = ((t + kp : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hx, ← hy]
  have qH' : q ∣ m - n := Nat.dvd_sub (D.qp.trans D.guard.p_dvd) D.qn
  have lH : (l : ℤ) ∣ ((m - n : ℕ) : ℤ) := by exact_mod_cast Nat.dvd_sub lm ln
  have qx : (q : ℤ) ∣ x := by
    rw [hx]
    exact dvd_sub (by exact_mod_cast qj) (by exact_mod_cast qH')
  have qy : (q : ℤ) ∣ y := by rw [hy]; exact_mod_cast Nat.dvd_add qt qk
  have lx := lq''.trans qx
  have ly := lq''.trans qy
  have ea : ((n : ℤ) - x).toNat = m - jp := by omega
  have eb : ((n : ℤ) - y).toNat = n - t - kp := by omega
  have ec : (((m - n : ℕ) : ℤ) + r + w + x + y).toNat = r + w + jp + t + kp := by omega
  have lb : l ∣ n - t - kp := Nat.dvd_sub (Nat.dvd_sub ln lt) lk
  have lc : ¬l ∣ r + w + jp + t + kp := by
    intro dc
    refine hw ?_
    have h1 : l ∣ jp + t + kp := Nat.dvd_add (Nat.dvd_add lj lt) lk
    rw [show r + w + jp + t + kp = r + w + (jp + t + kp) by omega] at dc
    exact (Nat.dvd_add_left h1).1 dc
  have oa : ∀ s < q, V Y n s (m - jp) = 0 := fun s sq => by
    by_contra z
    exact ne (D.old sq z)
  have jpp : p ≤ jp := Nat.le_of_dvd jp0 hj
  have ljp : l ≤ jp := Nat.le_of_dvd jp0 lj
  have rows : RowZero X Y m n q l r w (n - t - kp) := D.row_all wq hw IH (by omega) lb
  have ab : X (n - t - kp) (m - (n - t - kp)) = 0 := by
    refine D.off fun dp => ?_
    have h1 : p ∣ m - (n - t - kp) := Nat.dvd_sub D.guard.p_dvd dp
    rw [show m - (n - t - kp) = (m - n + t) + kp by omega] at h1
    have h2 := (Nat.dvd_add_left hk).1 h1
    have := Nat.le_of_dvd (by omega) h2
    omega
  have key := Guard.unsafe_square (a := m - jp) (b := n - t - kp) (c := r + w + jp + t + kp)
    (M := M) D.guard D.gcd D.pol D.lower r0 wq (by omega) (by omega) (by omega) (by omega) lc ab
  have conv := D.csquare_eq wq hw IH lx ly (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega)
  rw [ea, eb, ec] at conv
  have eq := key.symm.trans conv
  have z2 : ∑ s ∈ Ico 1 (w + 1),
      (V Y n s (m - jp) * (F X m n q l r (w - s) ((y / l : ℤ) : ZMod (q / l))
          - F X m n q l r (w - s)
            (((x / l : ℤ) : ZMod (q / l)) + ((y / l : ℤ) : ZMod (q / l))
              + ((s / l : ℕ) : ZMod (q / l))))
        + V Y n s (n - t - kp) * (F X m n q l r (w - s) ((x / l : ℤ) : ZMod (q / l))
          - F X m n q l r (w - s)
            (((x / l : ℤ) : ZMod (q / l)) + ((y / l : ℤ) : ZMod (q / l))
              + ((s / l : ℕ) : ZMod (q / l))))) = 0 := by
    refine sum_eq_zero fun s hs => ?_
    rw [mem_Ico] at hs
    have rt := D.row_term (y := y) (x := x) wq ly (by omega) (by omega) (by rw [eb]; exact rows)
      hs.1 (by omega)
    rw [eb] at rt
    rw [oa s (by omega), zero_mul, zero_add]
    exact rt
  rw [z2, oa 0 q0, zero_mul, zero_add, add_zero] at eq
  have skew : Guard.layer Y n (r + w) (r + w + jp + t + kp)
      = -Guard.layer Y n (r + w) (n - t - (kp + jp)) := by
    have h := D.V_skew (s := r + w) (b := r + w + jp + t + kp) (by omega)
    rw [show n + (r + w) - (r + w + jp + t + kp) = n - t - (kp + jp) by omega] at h
    exact h
  rw [skew] at eq
  linear_combination eq

end Data

end SkewExistenceAyb.Induction
