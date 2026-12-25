/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Words

/-!
# The positioned row, one slab from the ends

`eq:positioned-row` as in `Slab.Signed.Row`, asking only `b + c` positions before and after the
compared windows, so that a slab next to the first or the last head is admitted.
-/

namespace SkewExistenceAyb.Slab.Three

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' n e b c d D : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-! ## Letters -/

/-- A cut at `b - 1` leaves the units below `b` free of the letters from `b` on. -/
theorem dh_uA_low {A : Diagram} (hA : IsConnectedSkew A) (cut : IsCut A (b - 1)) (hb : 0 < b)
    {m : ℕ+} (hm : b ≤ (m : ℕ)) {k : ℕ} (hk : k < b) : dh m (uA hA k) = 0 := by
  obtain ⟨P, hP, hs, -, hu⟩ := exists_prefix hA cut
  rw [← hu k (by omega)]
  exact dh_uA hP (by omega) k

/-- The low weights of a word with separated heads. -/
theorem dh_wS_low {A : Diagram} (hA : IsConnectedSkew A) {L : ℕ} {H : HeadCuts A L b c}
    (hL : span A = L) (hb : 0 < b) (bl : b + c ≤ L) (hc : c < b) {m : ℕ+} (hm : b ≤ (m : ℕ))
    {k : ℕ} (hk : k < b) : dh m (coeff k (SkewExistenceAyb.wS hA)) = 0 := by
  have cut := (H.fixed hb bl).1
  have rcut := ((H.rotate hA hL hc).fixed hb bl).1
  rw [SkewExistenceAyb.wS, PowerSeries.coeff_mul]
  change dhHom m _ = 0
  rw [map_sum]
  refine sum_eq_zero fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  change dh m (coeff p.1 (uS hA) * coeff p.2 (uS (isConnectedSkew_rotate hA))) = 0
  rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, dh_mul,
    dh_uA_low hA cut hb hm (by omega),
    dh_uA_low (isConnectedSkew_rotate hA) rcut hb hm (by omega), zero_mul, mul_zero, add_zero]

/-- **The letters of a difference entry**: `∂_{h_m} [X]_{i,a₀} = 0` for `m > i + e`, when the
weights which meet it do not involve `h_m`. -/
theorem dh_ent_xM {N : ℕ} {F G : Diagram} (h : Coequal F G N)
    (hreach : ∀ i j, i + j + e < N → SkewExistenceAyb.ent h.xM i j = 0) (m : ℕ+) {i a₀ : ℕ}
    (hi : i ≤ N) (ha : a₀ < N) (hm : i + e < (m : ℕ))
    (weights : ∀ k, N + k ≤ i + e + a₀ → dh m (coeff k (SkewExistenceAyb.wS h.left)) = 0) :
    dh m (SkewExistenceAyb.ent h.xM i a₀) = 0 := by
  -- the log derivative of the letter `m` agrees below the reach
  have low : coeff i (qS h.right m) - coeff i (qS h.left m) = 0 := by
    by_cases mN : (m : ℕ) ≤ N
    · rw [h.log_row m mN hi]
      refine sum_eq_zero fun a ha' => ?_
      have := mem_range.1 ha'
      rw [hreach i a (by omega), zero_mul]
    have z : ∀ {A : Diagram} (hA : IsConnectedSkew A), span A = N → qS hA m = 0 := by
      intro A hA hs
      have : dS m (uS hA) = 0 := dS_uS_eq_zero hA (by omega)
      rw [qS, this, zero_mul]
    rw [z h.right h.span_right, z h.left h.span_left, sub_self]
  -- mixed derivatives commute
  have closed : ∀ {A : Diagram} (hA : IsConnectedSkew A) (a : ℕ+),
      dS m (qS hA a) = dS a (qS hA m) := by
    intro A hA a
    have u0 := constantCoeff_uS hA
    have inv : ∀ x : ℕ+, dS x (uS hA)⁻¹ = -((uS hA)⁻¹ * (uS hA)⁻¹ * dS x (uS hA)) := by
      intro x
      have d0 : dS x (1 : PowerSeries HField) = 0 := by
        ext j
        simp only [dS, PowerSeries.coeff_mk, map_zero, PowerSeries.coeff_one]
        split_ifs
        · exact dh_one x
        · exact map_zero (dhHom x)
      have z := congrArg (dS x) (PowerSeries.inv_mul_cancel _ u0)
      rw [dS_mul, d0] at z
      have h1 := PowerSeries.inv_mul_cancel _ u0
      linear_combination (uS hA)⁻¹ * z - dS x (uS hA)⁻¹ * h1
    have comm : dS m (dS a (uS hA)) = dS a (dS m (uS hA)) := by
      ext j
      simp only [dS, PowerSeries.coeff_mk]
      exact dh_comm _ _ _
    unfold qS
    rw [dS_mul, dS_mul, inv, inv, comm]
    ring
  have key : ∀ a ≤ a₀, dh m (SkewExistenceAyb.ent h.xM i a) = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro aa
      by_cases small : i + a + e < N
      · rw [hreach i a small]
        exact map_zero (dhHom m)
      obtain ⟨q, hq⟩ : ∃ q : ℕ+, (q : ℕ) = N - a :=
        ⟨⟨N - a, by omega⟩, rfl⟩
      have row := h.log_row q (by omega) hi
      rw [show N - (q : ℕ) + 1 = a + 1 by omega] at row
      have lhs : dh m (coeff i (qS h.right q) - coeff i (qS h.left q)) = 0 := by
        have e1 : ∀ {A : Diagram} (hA : IsConnectedSkew A),
            dh m (coeff i (qS hA q)) = dh q (coeff i (qS hA m)) := by
          intro A hA
          have := congrArg (coeff i) (closed hA q)
          simpa only [dS, PowerSeries.coeff_mk] using this
        rw [dh_sub, e1, e1, ← dh_sub, low]
        exact map_zero (dhHom q)
      rw [row] at lhs
      change dhHom m _ = 0 at lhs
      rw [map_sum, sum_range_succ, sum_eq_zero, zero_add] at lhs
      · have w0 : coeff 0 (SkewExistenceAyb.wS h.left) = 1 := by
          rw [coeff_wS, pairedW]
          simp [uA_zero]
        rw [show N - (q : ℕ) - a = 0 by omega, w0, mul_one] at lhs
        exact lhs
      intro a' ha'
      have a'a := mem_range.1 ha'
      change dh m (SkewExistenceAyb.ent h.xM i a'
        * coeff (N - (q : ℕ) - a') (SkewExistenceAyb.wS h.left)) = 0
      rw [dh_mul, ih a' a'a (by omega), zero_mul, zero_add]
      by_cases s' : i + a' + e < N
      · rw [hreach i a' s', zero_mul]
      rw [weights _ (by omega), mul_zero]
  exact key a₀ le_rfl

/-! ## The quadratic part -/

/-- Two domains have the same quadratic part when their arms agree at two positions, and at the
third wherever its coefficient does not vanish. -/
theorem quadPart_eq_of_coef (B B' : Board HField) {a a' k p p' q N : ℕ}
    (hN : a + a' + k + 2 * B.e = N + 2 * B.l) (hN' : p + p' + q + 2 * B'.e = N + 2 * B'.l)
    (ha : ∀ u ≤ N, B.arm u a = B'.arm u p) (ha' : ∀ u ≤ N, B.arm u a' = B'.arm u p')
    (hk : ∀ u ≤ N, B.arm (N - u) k = B'.arm (N - u) q ∨ B.arm u a + B.arm u a' = 0) :
    quadPart B.X a a' k = quadPart B'.X p p' q := by
  rw [quadPart_arms B hN, quadPart_arms B' hN']
  refine congrArg Neg.neg (sum_congr rfl fun u hu => ?_)
  have : u ≤ N := by have := mem_range.1 hu; omega
  rw [← ha u this, ← ha' u this, ← ha' (N - u) (by omega)]
  rcases hk u this with z | z
  · rw [z]
  · linear_combination (B.arm (N - u) k - B'.arm (N - u) q) * z

/-! ## Entries of reach larger than `c`, up to the closing -/

/-- As `ent_high_eq`, for starts before the closing position. -/
theorem ent_high_eq_lt (H : HeadCuts F l b c) (H' : HeadCuts F' l' b c) (hc : c < b)
    (slabs : SlabsAgree (h.board e hreach) (h'.board e hreach') b c) {x x' r : ℤ}
    (res : (x : ZMod b) = x') (hr : c < r) (h0 : 0 ≤ x + r) (h0' : 0 ≤ x' + r)
    (room : x < l) (room' : x' < l') :
    (h.board e hreach).ent x (x + r) = (h'.board e hreach').ent x' (x' + r) := by
  have hmod : x % (b : ℤ) = x' % b := (ZMod.intCast_eq_intCast_iff' _ _ _).1 res
  have hb : (0 : ℤ) < b := by omega
  by_cases cross : x % b ≤ c ∨ (b : ℤ) ≤ x % b + r
  · rw [ent_cross H hc hr h0 cross, ent_cross H' hc hr h0' (hmod ▸ cross)]
  have m0 := Int.emod_nonneg x hb.ne'
  have high : (c : ℤ) < x % b := not_le.1 fun z => cross (Or.inl z)
  have slab : ∀ {l : ℕ} {F : Diagram} (H : HeadCuts F l b c) (y : ℤ), y % b = x % b →
      0 ≤ y + r → y < l → ∃ j : ℕ, y = j * b + x % b ∧ (j + 1) * b + c ≤ l := by
    intro l F H y hy y0 yroom
    have hd := Int.mul_ediv_add_emod y b
    rw [hy] at hd
    have q0 : 0 ≤ y / (b : ℤ) := by
      by_contra neg
      have : (b : ℤ) * (y / b) ≤ b * (-1) := mul_le_mul_of_nonneg_left (by omega) hb.le
      have := Int.emod_lt_of_pos x hb
      have e2 : (y : ℤ) < 0 := by omega
      have : x % (b : ℤ) = y % b := hy.symm
      have : ¬((b : ℤ) ≤ x % b + r) := fun z => cross (Or.inr z)
      omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, y / (b : ℤ) = j := ⟨_, (Int.toNat_of_nonneg q0).symm⟩
    rw [hj, mul_comm] at hd
    refine ⟨j, hd.symm, ?_⟩
    obtain ⟨m, hm⟩ := H.form
    have h1 : (j : ℤ) * b < (m : ℤ) * b := by
      have : (l : ℤ) = m * b + c := by exact_mod_cast hm
      omega
    have h2 : j < m := by exact_mod_cast lt_of_mul_lt_mul_right h1 hb.le
    have h3 := Nat.mul_le_mul_right b (show j + 1 ≤ m by omega)
    omega
  obtain ⟨j, hj, le⟩ := slab H x rfl h0 room
  obtain ⟨j', hj', le'⟩ := slab H' x' hmod.symm h0' room'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, x % (b : ℤ) = ρ := ⟨_, (Int.toNat_of_nonneg m0).symm⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s := ⟨r.toNat, by omega⟩
  have lt : x % (b : ℤ) + s < b := not_le.1 fun z => cross (Or.inr z)
  have H1 := slabs j j' ρ (ρ + s) le le' (by omega) (by omega) (by omega)
  have a1 : x = ((j * b + ρ : ℕ) : ℤ) := by rw [hj, hρ]; push_cast; ring
  have a2 : x' = ((j' * b + ρ : ℕ) : ℤ) := by rw [hj', hρ]; push_cast; ring
  have a3 : x + s = ((j * b + (ρ + s) : ℕ) : ℤ) := by rw [a1]; push_cast; ring
  have a4 : x' + s = ((j' * b + (ρ + s) : ℕ) : ℤ) := by rw [a2]; push_cast; ring
  rw [a3, a4, a1, a2]
  exact H1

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
  /-- Common low units, through `b - 1`. -/
  units : CommonUnits h.left h'.left b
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
  low : b + c ≤ p + 1
  low' : b + c ≤ p' + 1
  room : p + n + b + c ≤ l
  room' : p' + n + b + c ≤ l'

/-- **`eq:positioned-row` at one residue.**  The corner is at the index `x` of the compared
windows, `X` is its residue, and `s` is off the lost arc.  The adjusted test `t ≡ s + e` is
returned with the equation. -/
theorem row_at [NeZero b] {p p' : ℕ} {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (S : SlabDomains h h' hreach hreach' b c D n p p' Q) (c0 : 0 < c) (hcb : c < b)
    (heD : e < D) (hDb : D ≤ b)
    (blank : ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0)
    {x k : ℕ} (hx : x + c < n) (hk : k < D) {X s : ZMod b}
    (hX : ((p + 1 + x : ℕ) : ZMod b) = X) (hX' : ((p' + 1 + x : ℕ) : ZMod b) = X)
    {X₀ : ℕ} (hX₀ : (X₀ : ZMod b) = X) (eX : e < X₀) (Xk : X₀ + k < b) (kc : k + c < b + e)
    (hI : s + X + k ≠ 0)
    (arc : ∀ j : ℕ, j + max 1 (c - e) ≤ k → s ≠ (((c : ℤ) - e - k + j : ℤ) : ZMod b)) :
    ∃ t : ℕ, (t : ZMod b) = s + e ∧ t + k < b + c ∧ min c e ≤ t ∧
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
  have eb : e < b := lt_of_lt_of_le heD hDb
  have t0 : 0 < t := by omega
  have et : e ≤ p + 1 + x + k + t := by omega
  have et' : e ≤ p' + 1 + x + k + t := by omega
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
  -- the column of the test may be missing: the arm and the list both vanish there
  have gone : ∀ u < b, t + u < e → Q u (r - s - u) = 0 := by
    intro u hu tu
    obtain ⟨v, hv⟩ : ∃ v : ℕ, v + t = e := ⟨e - t, by omega⟩
    have es : s = -(v : ZMod b) := by
      have := congrArg (Nat.cast : ℕ → ZMod b) hv
      rw [Nat.cast_add, tres] at this
      linear_combination this
    have ct : c ≤ t := by
      by_contra c'
      have ec : e ≤ c := by omega
      have := tlow
      omega
    have z := blank u hu v (by omega) (by omega)
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · rw [Nat.cast_zero, sub_zero, es]
      exact (hQ.lead_skew _).trans (by rw [z, neg_zero])
    rw [show r - s - (u : ZMod b) = r - u - s by ring, es]
    rw [show Q u (r - (u : ZMod b) - -(v : ZMod b)) = -Q u (-(v : ZMod b)) from
      hQ.skew u _ u0 hu fun c' => ?_, z, neg_zero]
    have e1 : ((c + v : ℕ) : ZMod b) = ((e : ℕ) : ZMod b) := by
      have z2 := c'.2
      change -(v : ZMod b) = r at z2
      rw [rr] at z2
      rw [Nat.cast_add]
      linear_combination -z2
    have z1 := c'.1
    rw [Int.cast_add, ← hr, rr, Int.cast_natCast] at z1
    have e2 : ((u : ℕ) : ZMod b) = ((v : ℕ) : ZMod b) := by
      have := e1
      rw [Nat.cast_add] at this
      linear_combination z1 - this
    rw [CharP.natCast_eq_natCast (ZMod b) b] at e2
    have h2 : u % b = v % b := e2
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (by omega : v < b)] at h2
    omega
  have aT₁ : ∀ u < b, ¬ex u → B.arm u (l - t) = Q u (r - s - u) := by
    intro u hu ne
    by_cases fit : e ≤ t + u
    · exact rd (m := l) S.reads rfl rfl _ (by omega) _ vT₁ u hu (by omega) (by omega) ne
    rw [gone u hu (by omega)]
    change armF _ l e u (l - t) = 0
    exact ite_eq_right (by omega)
  have aT₂ : ∀ u < b, ¬ex u → B'.arm u (l' - t) = Q u (r - s - u) := by
    intro u hu ne
    by_cases fit : e ≤ t + u
    · exact rd (m := l') S.reads' rfl rfl _ (by omega) _ vT₂ u hu (by omega) (by omega) ne
    rw [gone u hu (by omega)]
    change armF _ l' e u (l' - t) = 0
    exact ite_eq_right (by omega)
  have nJ : r - (X + c - e) ≠ 0 := fun z => X0 (by
    rw [rr] at z
    linear_combination -z)
  have aJ₁ : ∀ u < b, B.arm u (l - J₁) = Q u (r - (X + c - e) - u) := fun u hu =>
    rd (m := l) S.reads rfl rfl _ (by omega) _ vJ₁ u hu (by omega) (by omega) fun c' => nJ c'.2.2
  have aJ₂ : ∀ u < b, B'.arm u (l' - J₂) = Q u (r - (X + c - e) - u) := fun u hu =>
    rd (m := l') S.reads' rfl rfl _ (by omega) _ vJ₂ u hu (by omega) (by omega) fun c' => nJ c'.2.2
  have notex' : e ≤ c → ∀ u ≤ k, ¬ex u := by
    rintro hec u hu ⟨u0, z, -⟩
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
  -- the differentiated entry, read at its earliest representative
  have val : SkewExistenceAyb.ent h.xM I₁ (l - J₁) = SkewExistenceAyb.ent h'.xM I₂ (l' - J₂) ∧
      ∃ L ≤ t + b, L ≤ l ∧ L ≤ l' ∧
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
    obtain ⟨i', hi'⟩ : ∃ i' : ℕ, i' + e = X₀ + k + t := ⟨X₀ + k + t - e, by omega⟩
    have ri' : (i' : ZMod b) = s + X + k := by
      have := congrArg (Nat.cast : ℕ → ZMod b) hi'
      rw [Nat.cast_add, Nat.cast_add _ t, Nat.cast_add X₀, hX₀, tres] at this
      linear_combination this
    have e3 : B.arm v i' = SkewExistenceAyb.ent h.xM i' (l - (X₀ + c)) := by
      change armF (SkewExistenceAyb.ent h.xM) l e v i' = _
      rw [armF, ite_eq_left (by omega), show l + v - e - i' = l - (X₀ + c) by omega]
    have rep : SkewExistenceAyb.ent h.xM I₁ (l - J₁)
        = SkewExistenceAyb.ent h.xM i' (l - (X₀ + c)) := by
      rw [← e1, ← e3, aI₁ v (by omega),
        rd (m := l) S.reads rfl rfl i' (by omega) _ ri' v (by omega) (by omega) (by omega)
          fun c' => hI c'.2.2]
    refine ⟨by rw [← e1, ← e2, aI₁ v (by omega), aI₂ v (by omega)], t + b, le_rfl,
      by omega, by omega, fun m hm => ?_⟩
    have mv : (m.toPNat' : ℕ) = m := by rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
    rw [rep]
    refine dh_ent_xM h hreach _ (by omega) (by omega) (by omega) fun q hq => ?_
    have c1 : X₀ + c ≤ l := by omega
    have c2 : q < b := by omega
    have c3 : b + c ≤ l := by omega
    have c4 : b ≤ (m.toPNat' : ℕ) := by omega
    exact dh_wS_low h.left (H := S.cuts) h.span_left hb c3 hcb c4 c2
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
    have NB : N < b := by omega
    refine quadPart_eq_of_coef B B' (N := N) ?_ ?_ (fun u hu => ?_) (fun u hu => ?_)
      (fun u hu => ?_)
    · change I₁ + (l - J₁) + (l - t) + 2 * e = N + 2 * l
      omega
    · change I₂ + (l' - J₂) + (l' - t) + 2 * e = N + 2 * l'
      omega
    · rw [aI₁ u (by omega), aI₂ u (by omega)]
    · rw [aJ₁ u (by omega), aJ₂ u (by omega)]
    by_cases hx' : ex (N - u)
    swap
    · exact Or.inl (by rw [aT₁ _ (by omega) hx', aT₂ _ (by omega) hx'])
    -- the unknown arm has a vanishing coefficient
    obtain ⟨u0, zu, zs⟩ := hx'
    have es : s = r := (sub_eq_zero.1 zs).symm
    have ce : c < e := by
      by_contra c'
      exact notex' (by omega) (N - u) (by omega) ⟨u0, zu, zs⟩
    have eu : c + (N - u) = e := by
      have e1 : ((c + (N - u) : ℕ) : ZMod b) = ((e : ℕ) : ZMod b) := by
        rw [rr] at zu
        rw [Nat.cast_add]
        linear_combination zu
      rw [CharP.natCast_eq_natCast (ZMod b) b] at e1
      have h1 : (c + (N - u)) % b = e := Eq.trans e1 (Nat.mod_eq_of_lt eb)
      have h2 := Nat.div_add_mod (c + (N - u)) b
      have h3 : (c + (N - u)) / b < 2 := Nat.div_lt_of_lt_mul (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h4 | h4
      · rw [Nat.lt_one_iff.1 h4] at h2
        omega
      · rw [h4] at h2
        omega
    have uk : u = k := by omega
    refine Or.inr ?_
    rw [aI₁ u (by omega), aJ₁ u (by omega), refl u (by omega) _ fun c' => X0 (by
      have h1 := c'.2.1
      rw [rr] at h1
      linear_combination h1), uk, es, rr,
      show (c : ZMod b) - e + X + k - k = X + c - e by ring, add_neg_cancel]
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
  have exc : e ≤ c → ∀ u < b, ex u → ∀ {m : ℕ} {E E₀ : Diagram} {g : Coequal E E₀ m}
      {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0} {q : ℕ},
      HeadCuts E m b c → b + c ≤ q + 1 → q + n + b + c ≤ m →
      ((q + 1 + x : ℕ) : ZMod b) = X →
      (g.board e gr).ent ((q : ℤ) + 1 + (x + k) - u) (q + 1 + x + c : ℕ) = 0 ∧
      (g.board e gr).ent (q + 1 + x + k + t - e : ℕ) (((q + 1 + x + c : ℕ) : ℤ) + t - e + u) = 0 ∧
      (g.board e gr).ent ((t : ℤ) - T - u) t = 0 ∧
      (g.board e gr).ent ((m : ℤ) - t) ((m : ℤ) - t + T + u) = 0 := by
    rintro hec u hu ⟨u0, zu, zs⟩ m E E₀ g gr q H qlow qroom qX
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
  have coincide : ∀ u < b, c < e → r + (u : ZMod b) = 0 → s = r → u + c = e ∧ t = c := by
    intro u hu ce zu es
    have eu : c + u = e := by
      have e1 : ((c + u : ℕ) : ZMod b) = ((e : ℕ) : ZMod b) := by
        rw [rr] at zu
        rw [Nat.cast_add]
        linear_combination zu
      rw [CharP.natCast_eq_natCast (ZMod b) b] at e1
      have h1 : (c + u) % b = e := Eq.trans e1 (Nat.mod_eq_of_lt eb)
      have h2 := Nat.div_add_mod (c + u) b
      have h3 : (c + u) / b < 2 := Nat.div_lt_of_lt_mul (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h4 | h4
      · rw [Nat.lt_one_iff.1 h4] at h2
        omega
      · rw [h4] at h2
        omega
    refine ⟨by omega, ?_⟩
    have hwk : w = (k : ZMod b) := by
      rw [hw, es, rr]
      ring
    have : w.val = k := by rw [hwk, ZMod.val_natCast_of_lt (by omega)]
    omega
  -- the difference, grade by grade
  set z : ℕ → HField := fun u => B.ent (x₁ - u) J₁ - B'.ent (x₂ - u) J₂ with hz
  set m : ℕ → HField := fun u =>
    B.ent I₁ ((I₁ : ℤ) + (T + u)) - B'.ent I₂ ((I₂ : ℤ) + (T + u)) with hm
  have coin : ∀ u < b, c < e → ex u → m u = z u ∧
      ((J₁ : ℤ) + t - e + u = J₁ ∧ (I₁ : ℤ) = x₁ - u) ∧
      ((J₂ : ℤ) + t - e + u = J₂ ∧ (I₂ : ℤ) = x₂ - u) := by
    rintro u hu ce ⟨u0, zu, zs⟩
    have es : s = r := (sub_eq_zero.1 zs).symm
    obtain ⟨eu, tc⟩ := coincide u hu ce zu es
    have m1 : (J₁ : ℤ) + t - e + u = J₁ ∧ (I₁ : ℤ) = x₁ - u := by omega
    have m2 : (J₂ : ℤ) + t - e + u = J₂ ∧ (I₂ : ℤ) = x₂ - u := by omega
    refine ⟨?_, m1, m2⟩
    simp only [hz, hm]
    rw [← i1, ← i2, m1.1, m2.1, m1.2, m2.2]
  have key : ∑ u ∈ range b,
      ((B.arm u I₁ + B.arm u (l - t)) * z u - (B.arm u (l - J₁) + B.arm u (l - t)) * m u) = 0 := by
    rw [← sub_eq_zero.2 h2, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    by_cases hx' : ex u
    swap
    · rw [(fixed u hu').1, (fixed u hu').2, i1, i2, aI₁ u hu', aI₂ u hu', aT₁ u hu' hx',
        aT₂ u hu' hx', aJ₁ u hu', aJ₂ u hu']
      simp only [hz, hm]
      ring
    by_cases ce : c < e
    · -- the two moving entries coincide
      obtain ⟨mz, m1, m2⟩ := coin u hu' ce hx'
      rw [(fixed u hu').1, (fixed u hu').2, m1.1, m2.1, aI₁ u hu', aI₂ u hu', aJ₁ u hu',
        aJ₂ u hu', mz]
      have Z1 : B.ent I₁ J₁ = B.ent (x₁ - u) J₁ := by rw [m1.2]
      have Z2 : B'.ent I₂ J₂ = B'.ent (x₂ - u) J₂ := by rw [m2.2]
      rw [Z1, Z2]
      simp only [hz]
      ring
    · have A := exc (by omega) u hu' hx' (gr := hreach) (q := p) S.cuts low room hX
      have A' := exc (by omega) u hu' hx' (gr := hreach') (q := p') S.cuts' low' room' hX'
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
    · exact sub_eq_zero.2 (ent_high_eq_lt (h := h) (h' := h') (hreach := hreach)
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
  by_cases hx' : ex u
  · have ce : c < e := by
      by_contra c'
      exact notex' (by omega) u uk hx'
    rw [a1, a2, aI₁ u hu', aJ₁ u hu', (coin u hu' ce hx').1, nX,
      show s + (X + k - u) = s + X + k - u by ring]
    ring
  have ns : Q u (r - s - u) = -Q u s := refl u hu' s fun c' =>
    hx' ⟨c'.2.2, c'.1, by rw [c'.2.1, sub_self]⟩
  rw [a1, a2, aI₁ u hu', aT₁ u hu' hx', aJ₁ u hu', ns, nX,
    show s + (X + k - u) = s + X + k - u by ring]
  ring

end SkewExistenceAyb.Slab.Three
