/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.RetainedSlabs
import SkewExistenceAyb.Boxes.CutRanks

/-!
# The diagonal level argument with the last direction omitted

At reach zero in `lem:two-offsets` the zero shift is available, but physical direction `t=b`
need not be measured. The reduced level argument uses only shifts other than `-h`.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.Placements Finset

variable {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d]

/-- Diagonal differences with both ends private cannot survive the reduced ordered tests.
The input for a shift is its actual difference, and a nonzero shifted operand at a private
landing produces a new discrepancy. No equation is used at the omitted direction `-h`. -/
theorem diagonal_levels {B : ZMod d → K} {c h : ZMod d} {S : ZMod d → Prop}
    (h0 : h ≠ 0) (odd : ∀ q, B (c - h - q) = -B q)
    (blank0 : B 0 = 0) (blankc : B c = 0) (blankShift : B (-h) = 0)
    (least : ∀ x, (∀ q, B (x + q) = B q) → x = 0)
    (private_ : ∀ x, S x → x ≠ 0 ∧ x ≠ c)
    (zero : ∀ x, S x → B (x - h) = -B x)
    (step : ∀ x q, S x → x + q ≠ 0 → q ≠ -h →
      ∃ a z : K, a ≠ 0 ∧ (z ≠ 0 → x + q ≠ c → S (x + q)) ∧
      (B (x + q) - B q) * a + (B q - B x) * z = 0) :
    ∀ x, ¬ S x := by
  have level : ∀ x, S x → ∀ q, q = 0 ∨ B q = B x →
      x + q = 0 ∨ B (x + q) = B x := by
    intro x sx q hq
    rcases hq with rfl | eq
    · exact Or.inr (by rw [add_zero])
    by_cases bad : x + q = 0
    · exact Or.inl bad
    by_cases qh : q = -h
    · have bx : B x = 0 := eq.symm.trans (qh ▸ blankShift)
      exact Or.inr (by rw [qh, ← sub_eq_add_neg, zero x sx, bx, neg_zero])
    obtain ⟨a, z, an, -, e⟩ := step x q sx bad qh
    rw [eq, sub_self, zero_mul, add_zero] at e
    exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right an))
  have orbit : ∀ x, S x → ∀ n : ℕ, ∀ q,
      q = 0 ∨ B q = B x → n • x + q = 0 ∨ B (n • x + q) = B x := by
    intro x sx n
    induction n with
    | zero => intro q hq; simpa only [zero_nsmul, zero_add] using hq
    | succ n ih =>
      intro q hq
      rw [succ_nsmul', add_assoc]
      exact level x sx _ (ih q hq)
  have back : ∀ x, S x → ∀ q,
      x + q = 0 ∨ B (x + q) = B x → q = 0 ∨ B q = B x := by
    intro x sx q hp
    have e : (d - 1) • x + (x + q) = q := by
      rw [← add_assoc, ← succ_nsmul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))]
      simp
    simpa only [e] using orbit x sx (d - 1) (x + q) hp
  have active_unique : ∀ x y, S x → S y → B x ≠ 0 → B y ≠ 0 → B x = B y := by
    intro x y sx sy bx by'
    by_contra ne
    have support : ∀ {v}, S v → ∀ q ∈ AddSubgroup.zmultiples v,
        q = 0 ∨ B q = B v := by
      intro v sv q hq
      obtain ⟨n, rfl⟩ := AddSubmonoid.mem_multiples_iff q v |>.1
        ((isOfFinAddOrder_of_finite v).mem_multiples_iff_mem_zmultiples.2 hq)
      simpa only [add_zero] using orbit v sv n 0 (Or.inl rfl)
    have cop : (addOrderOf x).Coprime (addOrderOf y) := by
      refine coprime_addOrderOf_of_disjoint _ _ fun q qx qy => ?_
      by_contra hn
      exact ne (((support sx q qx).resolve_left hn).symm.trans ((support sy q qy).resolve_left hn))
    have xy : x + y ≠ 0 := by
      intro e
      have my : y ∈ AddSubgroup.zmultiples x := by
        rw [eq_neg_of_add_eq_zero_right e]
        exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples x)
      exact ne ((support sx y my).resolve_left (private_ y sy).1).symm
    have xyc : x + y ≠ c := by
      intro e
      have yy : y = c - x := by linear_combination e
      have v : B y = B x := by
        rw [yy, show c - x = c - h - (x - h) by ring, odd, zero x sx, neg_neg]
      exact ne v.symm
    have n₁ : B (x + y) ≠ B y := fun e => ne ((back y sy x
      (Or.inr (by rwa [add_comm]))).resolve_left (private_ x sx).1)
    have n₂ : B (x + y) ≠ B x := fun e => ne ((back x sx y (Or.inr e)).resolve_left
      (private_ y sy).1).symm
    have yn : y ≠ -h := fun e => by' (e ▸ blankShift)
    obtain ⟨a, z, an, force, eq⟩ := step x y sx xy yn
    have zz : z ≠ 0 := by
      intro z0
      rw [z0, mul_zero, add_zero] at eq
      exact n₁ (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right an))
    have sxy := force zz xyc
    have gen : x ∈ AddSubgroup.zmultiples (x + y) := by
      obtain ⟨j, hj⟩ := exists_nsmul_eq_self_of_coprime (x := x) (n := addOrderOf y) cop.symm
      have e : addOrderOf y • x = addOrderOf y • (x + y) := by
        rw [nsmul_add, addOrderOf_nsmul_eq_zero, add_zero]
      have m := AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_mem _
        (AddSubgroup.mem_zmultiples (x + y)) (addOrderOf y)) j
      rwa [← e, hj] at m
    exact n₂ ((support sxy x gen).resolve_left (private_ x sx).1).symm
  have active_vanish : ∀ x, S x → B x = 0 := by
    intro x sx
    by_contra active
    have negLevel : B (-x) = B x := (back x sx (-x) (Or.inl (add_neg_cancel x))).resolve_left
      (neg_ne_zero.mpr (private_ x sx).1)
    let a := c - h
    have blankA : B a = 0 := by simpa [a, blank0] using odd 0
    by_cases az : a = 0
    · have eq := odd x
      rw [show c - h - x = -x by rw [← show a = c - h from rfl, az, zero_sub], negLevel] at eq
      exact active (by linear_combination (1 / 2 : K) * eq)
    have qa : B (a - x) = -B x := odd x
    have qh : a - x ≠ -h := fun eq => active (by
      have e : x = c := by dsimp [a] at eq; linear_combination -eq
      rw [e, blankc])
    have la : x + (a - x) = a := by ring
    obtain ⟨p, z, pn, force, id⟩ := step x (a - x) sx (by rwa [la]) qh
    have sa : S a := by
      have za : z ≠ 0 := by
        intro zz
        rw [zz, mul_zero, add_zero, la, blankA, qa, sub_neg_eq_add, zero_add] at id
        exact active ((mul_eq_zero.mp id).resolve_right pn)
      have ac : a ≠ c := fun eq => h0 (by dsimp [a] at eq; linear_combination -eq)
      simpa only [la] using force za (by rwa [la])
    have land : B (a + x) = -B x := by
      rw [show a + x = c - h - (-x) by dsimp [a]; ring, odd, negLevel]
    have nv : B (a + x) ≠ 0 := by rwa [land, neg_ne_zero]
    obtain ⟨p', z', pn', force', id'⟩ := step a x sa (fun e => nv (e ▸ blank0))
      (fun e => active (e ▸ blankShift))
    have sz : S (a + x) := by
      apply force' _ (fun e => nv (e ▸ blankc))
      intro zz
      rw [zz, mul_zero, add_zero, land] at id'
      have eq := (mul_eq_zero.mp id').resolve_right pn'
      exact active (by linear_combination (-1 / 2 : K) * eq)
    have eq := active_unique x (a + x) sx sz active nv
    rw [land] at eq
    exact active (by linear_combination (1 / 2 : K) * eq)
  intro x sx
  have bx := active_vanish x sx
  have increment : ∀ q, B (x + q) ≠ 0 → B (x + q) = B q := by
    intro q dest
    have qh : q ≠ -h := fun e => dest (by rw [e, ← sub_eq_add_neg, zero x sx, bx, neg_zero])
    obtain ⟨p, z, pn, force, id⟩ := step x q sx (fun e => dest (e ▸ blank0)) qh
    by_contra he
    have zz : z ≠ 0 := by
      intro zz
      rw [zz, mul_zero, add_zero] at id
      exact he (sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_right pn))
    exact dest (active_vanish _ (force zz (fun e => dest (e ▸ blankc))))
  have repeatBack : ∀ n : ℕ, ∀ q, B (n • x + q) ≠ 0 → B (n • x + q) = B q := by
    intro n
    induction n with
    | zero => simp only [zero_nsmul, zero_add, implies_true]
    | succ n ih =>
      intro q hn
      rw [succ_nsmul', add_assoc] at hn ⊢
      have eq := increment (n • x + q) hn
      exact eq.trans (ih q fun z => hn (eq.trans z))
  refine (private_ x sx).1 (least x fun q => ?_)
  by_cases hq : B (x + q) = 0
  · have eq : (d - 1) • x + (x + q) = q := by
      rw [← add_assoc, ← succ_nsmul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))]
      simp
    by_contra he
    have nz : B q ≠ 0 := fun bz => he (hq.trans bz.symm)
    have e := repeatBack (d - 1) (x + q) (by rwa [eq])
    exact he (by rw [eq] at e; exact e.symm)
  · exact increment q hq

section Physical

open SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Induction SkewExistenceAyb.LeafArms SkewGluing
  SkewRestorationClock.Words

variable {b N c H Q : ℕ} [NeZero b] {F G : Diagram}

/-- On a free diagonal, the exceptional column arm is kept in its product with the
reference difference. The direction bound is strict, so the differentiated value is measured. -/
private theorem diagonal_ordered (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {y y' : ℕ} (wy : InWindow N b 0 y) (wy' : InWindow N b 0 y')
    (yy : (y : ZMod b) = y')
    (fy : ClosesNoLeaf b c (entryAt h.left h.span_left) 0 y)
    (fy' : ClosesNoLeaf b c (entryAt h.left h.span_left) 0 y')
    (r : ZMod b) (priv : (y : ZMod b) + r ≠ 0)
    (tb : (H + c : ℤ) + shift (H + c) r < b)
    (t_ne : (y : ZMod b) = c → ((H + c : ℕ) : ZMod b) + r ≠ c)
    (grid : (y : ZMod b) = c → ∀ v : ℕ, v = y ∨ v = y' →
      entryAt h.left h.span_left H ((v : ℤ) + shift (H + c) r).toNat =
        gridFix (entryAt h.left h.span_left) 0 H (((H + c : ℕ) : ℤ) + shift (H + c) r).toNat) :
    let s := shift (H + c) r
    let C := entryAt h.left h.span_left
    ∑ u ∈ range b,
      ((Fu u ((y : ZMod b) + r) - Fu u (r + u)) * (C u (y - u) - C u (y' - u))
        + (Fu u ((y : ZMod b) - (H + c : ℕ) + u) + Fu u (r + u))
          * (C u ((y : ℤ) + s).toNat - C u ((y' : ℤ) + s).toNat)) = 0 := by
  let e := H + c
  let B := h.turn.board e S.reach
  let C := entryAt h.left h.span_left
  obtain ⟨D, -⟩ := natural_domains h S
  have Bl : B.l = N := rfl
  have Be : B.e = e := rfl
  have ec := S.step
  have cp := S.width
  have hdb := S.dvd
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) hdb
  have eb : e < b := by dsimp [e]; omega
  have e0 : 0 < e := by dsimp [e]; omega
  let s := shift e r
  let t := ((e : ℤ) + s).toNat
  have slow : -(e : ℤ) < s := by dsimp [s, shift]; omega
  have tc : (t : ℤ) = e + s := by dsimp [t]; omega
  have t0 : 0 < t := by omega
  have tb' : t < b := by change (e : ℤ) + s < b at tb; omega
  have at_t : (t : ZMod b) = e + r := by
    have eq := congrArg (Int.cast : ℤ → ZMod b) tc
    push_cast at eq
    rwa [cast_shift e0] at eq
  have y1 := wy.1
  have y2 := wy.2
  have y1' := wy'.1
  have y2' := wy'.2
  let P := fun u => Fu u ((y : ZMod b) + r)
  let R := fun u => Fu u ((y : ZMod b) - (e : ℕ) + u)
  let F₀ := fun u => Fu u (r + u)
  let I := fun v : ℕ => ((v : ℤ) + s).toNat
  have at_I : ∀ v, b ≤ v → (I v : ℤ) = v + s := fun v hv => by dsimp [I]; omega
  have ic : ∀ v, b ≤ v → (v : ZMod b) = y → (I v : ZMod b) = (y : ZMod b) + r := by
    intro v hv vy
    have eq := congrArg (Int.cast : ℤ → ZMod b) (at_I v hv)
    push_cast at eq
    rwa [cast_shift e0, vy] at eq
  have armI : ∀ v, InWindow N b 0 v → (v : ZMod b) = y → ∀ u < b, B.arm u (I v) = P u := by
    intro v wv vy u ub
    have w1 := wv.1
    have w2 := wv.2
    have ii := at_I v w1
    rw [show P u = Fu u ((y : ZMod b) + r) from rfl, ← ic v w1 vy]
    exact D.arm_open u ub _ (by omega) (by omega) (fun _ dv =>
      priv (by rw [← ic v w1 vy, (ZMod.natCast_eq_zero_iff _ _).2 dv]))
  have eh : e - c = H := by dsimp [e]; omega
  have armV : ∀ v, InWindow N b 0 v → (v : ZMod b) = y → ∀ u < b,
      ¬(u = H ∧ (y : ZMod b) = c) → B.arm u (B.l - v) = -R u := by
    intro v wv vy u ub off
    have w1 := wv.1
    have w2 := wv.2
    rw [Bl, show R u = Fu u ((y : ZMod b) - (e : ℕ) + u) from rfl, ← vy]
    refine D.arm_close u ub _ (by omega) (by omega) (by omega) fun uH vc => off ⟨?_, vy ▸ vc⟩
    exact uH.trans eh
  have gridArms : ∀ v, InWindow N b 0 v → (v : ZMod b) = y → (v = y ∨ v = y') →
      GridArms B (b - 1) v 0 t (I v) v P F₀ R := by
    intro v wv vy hv
    have w1 := wv.1
    have w2 := wv.2
    have ii := at_I v w1
    refine ⟨by rw [Be]; omega, by omega, by rw [Bl]; omega, by rw [Bl]; omega,
      fun u ub => armI v wv vy u (by omega), ?_, ?_⟩
    · intro u ub
      by_cases ex : t + u = e
      · rw [show (I v : ℤ) = v - u by omega,
          show (v : ℤ) + t - B.e + u = v by rw [Be]; omega, sub_self, mul_zero]
      have tz : u = e - c → (t : ZMod b) ≠ c := by
        intro hu hz
        have tv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt tb', ZMod.val_natCast_of_lt (by dsimp [e] at eb; omega)] at tv
        exact ex (by dsimp [e] at hu ⊢; omega)
      rw [Bl, D.arm_close u (by omega) t t0 (by omega) ex tz, show F₀ u = Fu u (r + u) from rfl,
        at_t, show (e : ZMod b) + r - (e : ℕ) + u = r + u by ring, neg_add_cancel, zero_mul]
    · intro u ub
      by_cases exc : u = H ∧ (y : ZMod b) = c
      swap
      · rw [armV v wv vy u (by omega) exc, neg_add_cancel, zero_mul]
      obtain ⟨uH, yc⟩ := exc
      subst u
      apply mul_eq_zero_of_right
      have g := grid yc v hv
      change C H (I v) = gridFix C 0 H t at g
      rw [show (v : ℤ) + t - B.e + H = ((I v + H : ℕ) : ℤ) by rw [Be]; omega, D.ent]
      change _ - C H (I v) = 0
      rw [g]
      unfold gridFix
      rw [sub_eq_zero]
      split_ifs with fit
      · simp only [Nat.zero_add, Nat.sub_zero, Nat.cast_zero, sub_zero] at fit ⊢
        rw [show C H (t - H) = _ from (D.ent H (t - H)).symm]
        congr 1 <;> push_cast <;> omega
      · simpa only [Nat.cast_zero, sub_zero, sub_add_cancel] using
          D.neg ((t : ℤ) - H) H (by omega)
  have val : ∀ v, InWindow N b 0 v → B.X (I v) (B.l - v) = B.arm t (I v) := by
    intro v wv
    have w1 := wv.1
    have w2 := wv.2
    have ii := at_I v w1
    unfold Board.arm armF
    rw [Bl, Be, ite_eq_left (by omega), show N + t - e - I v = N - v by omega]
  have deriv := D.deriv (I y) (I y') (B.l - y) (B.l - y') (B.l - t)
    (by rw [val y wy, val y' wy', armI y wy rfl _ tb', armI y' wy' yy.symm _ tb'])
  have iy := at_I y y1
  have iy' := at_I y' y1'
  have quad : quadPart B.X (I y) (B.l - y) (B.l - t) =
      quadPart B.X (I y') (B.l - y') (B.l - t) := by
    rw [B.quadPart_eq_arms (m := e) (by rw [Bl, Be]; omega),
        B.quadPart_eq_arms (m := e) (by rw [Bl, Be]; omega)]
    apply congrArg Neg.neg
    by_cases yc : (y : ZMod b) = c
    swap
    · refine sum_congr rfl fun u hu => ?_
      have um := mem_range.mp hu
      rw [armI y wy rfl _ (by omega), armI y' wy' yy.symm _ (by omega),
        armV y wy rfl _ (by omega) (fun p => yc p.2),
        armV y' wy' yy.symm _ (by omega) (fun p => yc p.2),
        armV y wy rfl _ (by omega) (fun p => yc p.2),
        armV y' wy' yy.symm _ (by omega) (fun p => yc p.2)]
    let J := B.l - y
    let J' := B.l - y'
    let K := B.l - t
    let Δ := B.arm H J - B.arm H J'
    have sameV : ∀ u < b, u ≠ H → B.arm u J = B.arm u J' := by
      intro u ub une
      exact (armV y wy rfl u ub (fun ex => une ex.1)).trans
        (armV y' wy' yy.symm u ub (fun ex => une ex.1)).symm
    have pair_c : B.arm c (I y) + B.arm c K = 0 := by
      have tcomb : t + c ≠ e := by
        intro htc
        have e' := congrArg (Nat.cast : ℕ → ZMod b) htc
        rw [Nat.cast_add, at_t] at e'
        exact priv (by linear_combination e' + yc)
      rw [armI y wy rfl c (by omega), show K = N - t from rfl,
        D.arm_close c (by omega) t t0 (by omega) tcomb
          (fun _ et => t_ne yc (at_t.symm.trans et))]
      have ar : (t : ZMod b) - (e : ℕ) + c = (y : ZMod b) + r := by
        rw [at_t]
        linear_combination -yc
      rw [ar, show P c = Fu c ((y : ZMod b) + r) from rfl, add_neg_cancel]
    have terms : ∀ u ∈ range (e + 1),
        (B.arm u (I y) * B.arm (e - u) J + B.arm u (I y) * B.arm (e - u) K
          + B.arm u J * B.arm (e - u) K) -
        (B.arm u (I y') * B.arm (e - u) J' + B.arm u (I y') * B.arm (e - u) K
          + B.arm u J' * B.arm (e - u) K) =
        (if u = c then B.arm c (I y) * Δ else 0) + (if u = H then Δ * B.arm c K else 0) := by
      intro u hu
      have um := mem_range.mp hu
      have a : B.arm u (I y) = B.arm u (I y') :=
        (armI y wy rfl _ (by omega)).trans (armI y' wy' yy.symm _ (by omega)).symm
      have left : B.arm u (I y) * B.arm (e - u) J - B.arm u (I y') * B.arm (e - u) J' =
          if u = c then B.arm c (I y) * Δ else 0 := by
        rw [← a]
        split_ifs with huc
        · rw [huc, eh]
          dsimp [Δ]
          ring
        · rw [sameV _ (by omega) (by dsimp [e]; omega), sub_self]
      have right : B.arm u J * B.arm (e - u) K - B.arm u J' * B.arm (e - u) K =
          if u = H then Δ * B.arm c K else 0 := by
        split_ifs with huH
        · rw [huH, show e - H = c by dsimp [e]; omega]
          dsimp [Δ]
          ring
        · rw [sameV _ (by omega) huH, sub_self]
      rw [← left, ← right, ← a]
      ring
    change (∑ u ∈ range (e + 1), _) = ∑ u ∈ range (e + 1), _
    rw [← sub_eq_zero, ← sum_sub_distrib, sum_congr rfl terms, sum_add_distrib,
      sum_ite_eq', sum_ite_eq', ite_eq_left (mem_range.2 (by dsimp [e]; omega)),
      ite_eq_left (mem_range.2 (by dsimp [e]; omega)), mul_comm Δ, ← add_mul, pair_c, zero_mul]
  have large := large_of_shortItems h.left h.span_left short
  have aligned : ∀ u z, b ≤ u → z + c < N →
      ((z : ZMod b) ≠ 0 ∨ (z : ZMod b) + u ≠ c) → C u z = 0 :=
    fun u z bu zN off => (natural_vanishing h S head head' bQ dvd room short growth bu zN off).1
  have tail : ∀ v, InWindow N b 0 v → (v : ZMod b) = y → (v = y ∨ v = y') → ∀ u, b ≤ u →
      B.arms (v : ℤ) 0 t (I v) v u = 0 := by
    intro v wv vy vv u bu
    have w1 := wv.1
    have w2 := wv.2
    have ii := at_I v w1
    have first : B.ent ((v : ℤ) - u) v = 0 := by
      by_cases fit : u ≤ v
      swap
      · simpa only [sub_add_cancel] using D.neg ((v : ℤ) - u) u (by omega)
      rw [show (v : ℤ) - u = ((v - u : ℕ) : ℤ) by omega,
        show (v : ℤ) = ((v - u + u : ℕ) : ℤ) by omega, D.ent]
      by_cases close : (v : ZMod b) = c
      swap
      · exact aligned u (v - u) bu (by omega) (Or.inr fun eq => close (by
          rwa [Nat.cast_sub fit, sub_add_cancel] at eq))
      by_cases op : ((v - u : ℕ) : ZMod b) ≠ 0
      · exact aligned u (v - u) bu (by omega) (Or.inl op)
      by_cases largeu : b + c < u
      · exact large _ _ largeu
      have eq : ((u - b : ℕ) : ZMod b) = c := by
        have a : ((v - u : ℕ) : ZMod b) + u = c := by
          rwa [Nat.cast_sub fit, sub_add_cancel]
        rw [not_not.mp op, zero_add] at a
        rwa [Nat.cast_sub bu, ZMod.natCast_self, sub_zero]
      have uv := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt (by omega),
        ZMod.val_natCast_of_lt (by dsimp [e] at eb; omega)] at uv
      have free : ClosesNoLeaf b c C 0 v := by
        rcases vv with rfl | rfl
        · exact fy
        · exact fy'
      have ne := free (by rw [Nat.cast_zero, add_zero]; exact close)
      simpa only [Nat.sub_zero, show u = b + c by omega] using ne
    have second : B.ent (I v : ℤ) ((v : ℤ) + t - B.e + u) = 0 := by
      rw [show (v : ℤ) + t - B.e + u = ((I v + u : ℕ) : ℤ) by rw [Be]; omega, D.ent]
      exact aligned u (I v) bu (by omega) (Or.inl (by rw [ic v w1 vy]; exact priv))
    have fixed : B.ent ((t : ℤ) - ((0 : ℕ) : ℤ) - u) t = 0 := by
      convert D.neg ((t : ℤ) - u) u (by omega) using 2 <;> push_cast <;> ring
    have fixed' : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + ((0 : ℕ) : ℤ) + u) = 0 := by
      unfold Board.ent cint
      rw [ite_eq_right (by omega)]
    unfold Board.arms
    rw [first, second, fixed, fixed']
    ring
  have result := root_identity_tail B (g := b - 1)
    (fun u ub => by
      rw [tail y wy rfl (Or.inl rfl) u (by omega), tail y' wy' yy.symm (Or.inr rfl) u (by omega)])
    t0 (by rw [Bl]; omega) (gridArms y wy rfl (Or.inl rfl))
      (gridArms y' wy' yy.symm (Or.inr rfl)) deriv quad
  rw [show b - 1 + 1 = b by omega] at result
  refine (sum_congr rfl fun u hu => ?_).trans result
  have ub := mem_range.mp hu
  have moving : ∀ v, b ≤ v → B.ent ((v : ℤ) - u) v = C u (v - u) := by
    intro v hv
    rw [show (v : ℤ) - u = ((v - u : ℕ) : ℤ) by omega,
      show (v : ℤ) = ((v - u + u : ℕ) : ℤ) by omega, D.ent]
  have swinging : ∀ v, b ≤ v → B.ent (I v : ℤ) ((v : ℤ) + t - B.e + u) = C u (I v) := by
    intro v hv
    have ii := at_I v hv
    rw [show (v : ℤ) + t - B.e + u = ((I v + u : ℕ) : ℤ) by rw [Be]; omega, D.ent]
  rw [moving y y1, moving y' y1', swinging y y1, swinging y' y1']

/-- The physical ordered test at reach zero with private closing phase uses `t<b`. -/
theorem diagonal_ordered_private (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {y y' : ℕ} (wy : InWindow N b 0 y) (wy' : InWindow N b 0 y')
    (yy : (y : ZMod b) = y') (yc : (y : ZMod b) ≠ c)
    (r : ZMod b) (priv : (y : ZMod b) + r ≠ 0)
    (tb : (H + c : ℤ) + shift (H + c) r < b) :
    let s := shift (H + c) r
    let C := entryAt h.left h.span_left
    ∑ u ∈ range b,
      ((Fu u ((y : ZMod b) + r) - Fu u (r + u)) * (C u (y - u) - C u (y' - u))
        + (Fu u ((y : ZMod b) - (H + c : ℕ) + u) + Fu u (r + u))
          * (C u ((y : ℤ) + s).toNat - C u ((y' : ℤ) + s).toNat)) = 0 :=
  diagonal_ordered h S head head' bQ dvd room short growth wy wy' yy
    (fun e => (yc (by simpa only [Nat.cast_zero, add_zero] using e)).elim)
    (fun e => (yc (by simpa only [Nat.cast_zero, add_zero, yy] using e)).elim)
    r priv tb (fun e => (yc e).elim) (fun e => (yc e).elim)

private theorem private_positive_any (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {T y y' : ℕ} (T0 : 0 < T) (yn : y + c < N) (yn' : y' + c < N)
    (same : (y : ZMod b) = y') (op : (y : ZMod b) ≠ 0) (cl : (y : ZMod b) + T ≠ c)
    (off : T ≤ c → OffGrid c T (y : ZMod d)) :
    entryAt h.left h.span_left T y = entryAt h.left h.span_left T y' := by
  exact natural_retained_private_any h S head head' bQ dvd room short growth T0 yn yn' same op
    (fun t => ⟨off t, fun e => (cl e).elim, fun e => (cl (by rwa [same])).elim⟩)

omit [NeZero b] in
private theorem diagonal_reloc_private {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (head : NaturalHead A N Q c b) (head' : NaturalHead (rotate A) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (cb : c < b) (room : 2 * Q + 3 * b + c ≤ N)
    {y : ℕ} (yn : y < N) (op : (y : ZMod b) ≠ 0) :
    ∃ z, InWindow N b 0 z ∧ (z : ZMod b) = y ∧ entryAt hA hN 0 z = entryAt hA hN 0 y := by
  have Q0 : (Q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dvd
  have y0 : 0 < y := Nat.pos_of_ne_zero fun e => op (by simp [e])
  by_cases yb : y < b
  · refine ⟨Q + y, ⟨by omega, by omega⟩, by rw [Nat.cast_add, Q0, zero_add], ?_⟩
    rw [entryAt_eq hA hN (by omega), entryAt_eq hA hN (by omega)]
    exact (relocate_open_all hA hN head bQ cb (by omega) y0 yb (by omega)).symm
  by_cases w : y + b ≤ N
  · exact ⟨y, ⟨by omega, by omega⟩, rfl, rfl⟩
  refine ⟨y - Q, ⟨by omega, by omega⟩, by rw [Nat.cast_sub (by omega), Q0, sub_zero], ?_⟩
  rw [entryAt_eq hA hN (by omega), entryAt_eq hA hN (by omega)]
  exact (relocate_close_all hA hN head' bQ cb (T := 0) (by omega) (by omega) (by omega)
    (by omega)).symm

/-- For two private diagonal endpoints the actual ordered equation reduces to its leading term.
Positive reaches are removed by the retained comparisons, not by equality of leaf borders. -/
private theorem diagonal_reduced (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {B : ZMod d → HField} (L : Lists S.dvd B Fu c (H + c))
    {y y' : ℕ} (wy : InWindow N b 0 y) (wy' : InWindow N b 0 y')
    (yy : (y : ZMod b) = y') (yc : (y : ZMod d) ≠ c)
    (r : ZMod b) (priv : (y : ZMod d) + ZMod.castHom S.dvd (ZMod d) r ≠ 0)
    (tb : ((H + c : ℕ) : ℤ) + shift (H + c) r < b) :
    let q := ZMod.castHom S.dvd (ZMod d) r
    let s := shift (H + c) r
    let C := entryAt h.left h.span_left
    (B ((y : ZMod d) + q) - B q) * (C 0 y - C 0 y')
      + (B ((y : ZMod d) - (H + c : ℕ)) + B q) *
        (C 0 ((y : ℤ) + s).toNat - C 0 ((y' : ℤ) + s).toNat) = 0 := by
  let π := ZMod.castHom S.dvd (ZMod d)
  let q := π r
  let s := shift (H + c) r
  let C := entryAt h.left h.span_left
  have phase : (y : ZMod b) ≠ c := fun e => yc (by
    simpa only [map_natCast] using congrArg π e)
  have good : (y : ZMod b) + r ≠ 0 := fun e => priv (by
    simpa only [map_add, map_natCast, map_zero] using congrArg π e)
  have raw := diagonal_ordered_private h S head head' bQ dvd room short growth
    wy wy' yy phase r good (by push_cast at tb; exact tb)
  change (∑ u ∈ range b,
    ((Fu u ((y : ZMod b) + r) - Fu u (r + u)) * (C u (y - u) - C u (y' - u))
      + (Fu u ((y : ZMod b) - (H + c : ℕ) + u) + Fu u (r + u))
        * (C u ((y : ℤ) + s).toNat - C u ((y' : ℤ) + s).toNat))) = 0 at raw
  have y1 := wy.1
  have y2 := wy.2
  have y1' := wy'.1
  have y2' := wy'.2
  have step := S.step
  have d_le := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have e0 : 0 < H + c := by have := S.width; omega
  have slo : -((H + c : ℕ) : ℤ) < s := by dsimp [s, shift]; omega
  have shi : ((H + c : ℕ) : ℤ) + s ≤ b := le_of_lt tb
  have castI : ∀ v : ℕ, b ≤ v → (((v : ℤ) + s).toNat : ZMod b) = (v : ZMod b) + r := by
    intro v hv
    have eq := congrArg (Int.cast : ℤ → ZMod b) (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ v+s))
    push_cast at eq
    rwa [cast_shift e0] at eq
  rw [sum_eq_single 0] at raw
  · simpa only [Nat.cast_zero, add_zero, Nat.sub_zero, L.leading, map_add, map_sub,
      map_natCast] using raw
  · intro u hu u0
    have ub := mem_range.mp hu
    have u_pos : 0 < u := Nat.pos_of_ne_zero u0
    have first : (Fu u ((y : ZMod b) + r) - Fu u (r + u)) * (C u (y - u) - C u (y' - u))
        = 0 := by
      by_cases eq : (y : ZMod b) = u
      · rw [eq, add_comm (u : ZMod b), sub_self, zero_mul]
      have arm : ((y - u : ℕ) : ZMod b) + u = y := by rw [Nat.cast_sub (by omega), sub_add_cancel]
      have arm' : ((y - u : ℕ) : ZMod d) + u = y := by
        rw [Nat.cast_sub (by omega), sub_add_cancel]
      have cmp := private_positive_any h S head head' bQ dvd room short growth u_pos
        (y := y - u) (y' := y' - u) (by omega) (by omega)
        (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), yy])
        (by rwa [Nat.cast_sub (by omega), sub_ne_zero]) (by rwa [arm])
        (fun _ => Or.inr (by rwa [arm']))
      rw [show C u (y - u) = C u (y' - u) from cmp, sub_self, mul_zero]
    have second : (Fu u ((y : ZMod b) - (H + c : ℕ) + u) + Fu u (r + u))
        * (C u ((y : ℤ) + s).toNat - C u ((y' : ℤ) + s).toNat) = 0 := by
      by_cases landing : (y : ZMod b) + r + u = c
      · have eq : (y : ZMod b) - (H + c : ℕ) + u = (u : ZMod b) - H - (r + u) := by
          push_cast
          linear_combination landing
        rw [eq, S.reflect u ub, neg_add_cancel, zero_mul]
      have dc : (((y : ℤ) + s).toNat : ZMod d) = (y : ZMod d) + q := by
        simpa only [map_add, map_natCast] using congrArg π (castI y y1)
      have cmp := private_positive_any h S head head' bQ dvd room short growth u_pos
        (y := ((y : ℤ) + s).toNat) (y' := ((y' : ℤ) + s).toNat) (by omega) (by omega)
        (by rw [castI y y1, castI y' y1', yy]) (by rwa [castI y y1]) (by rwa [castI y y1])
        (fun _ => Or.inl (by rwa [dc]))
      rw [show C u ((y : ℤ) + s).toNat = C u ((y' : ℤ) + s).toNat from cmp, sub_self, mul_zero]
    rw [first, second, zero_add]
  · simp [Nat.pos_of_ne_zero (NeZero.ne b)]

/-- For natural heads the diagonals of two private placements agree; the direction `t=b`
is not assumed. The comparison is on the actual word, not on a filled-in matrix. -/
theorem natural_diagonal_two_private (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {y y' : ℕ} (yn : y < N) (yn' : y' < N) (eq : (y : ZMod b) = y')
    (op : (y : ZMod d) ≠ 0) (cl : (y : ZMod d) ≠ c) :
    entryAt h.left h.span_left 0 y = entryAt h.left h.span_left 0 y' := by
  let C := entryAt h.left h.span_left
  let π := ZMod.castHom S.dvd (ZMod d)
  let Bad := fun x : ZMod d => x ≠ 0 ∧ x ≠ c ∧
    ∃ z z' : ℕ, z < N ∧ z' < N ∧ (z : ZMod b) = z' ∧ (z : ZMod d) = x ∧ C 0 z ≠ C 0 z'
  obtain ⟨B, L, B0⟩ := shorter_lists S
  have step := S.step
  have cp := S.width
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have e0 : 0 < H + c := by omega
  have eb : H + c < b := by omega
  have ec : ((H + c : ℕ) : ZMod d) ≠ 0 := by
    intro eq
    have := Nat.le_of_dvd e0 ((ZMod.natCast_eq_zero_iff _ _).1 eq)
    omega
  have Bc := L.blank
  have Bshift : B (-((H + c : ℕ) : ZMod d)) = 0 := by
    have eq := L.refl (c : ZMod d)
    rwa [show (c : ZMod d) - (H + c : ℕ) - c = -((H + c : ℕ) : ZMod d) by ring, Bc, neg_zero] at eq
  have locate : ∀ z z' : ℕ, z < N → z' < N → (z : ZMod b) = z' → (z : ZMod d) ≠ 0 →
      ∃ w w', InWindow N b 0 w ∧ InWindow N b 0 w' ∧ (w : ZMod b) = w' ∧
        (w : ZMod d) = z ∧ C 0 w = C 0 z ∧ C 0 w' = C 0 z' := by
    intro z z' fit fit' same off
    have oz : (z : ZMod b) ≠ 0 := fun e => off (by
      simpa only [map_natCast, map_zero] using congrArg π e)
    obtain ⟨w, ww, wz, val⟩ :=
      diagonal_reloc_private h.left h.span_left head head' bQ dvd (by omega) room fit oz
    obtain ⟨w', ww', wz', val'⟩ :=
      diagonal_reloc_private h.left h.span_left head head' bQ dvd (by omega) room fit'
        (by rwa [← same])
    exact ⟨w, w', ww, ww', wz.trans (same.trans wz'.symm),
      by simpa only [map_natCast] using congrArg π wz, val, val'⟩
  have zero : ∀ x, Bad x → B (x - (H + c : ℕ)) = -B x := by
    rintro x ⟨xp, xc, z, z', zN, z'N, same, zx, ne⟩
    obtain ⟨w, w', ww, ww', eq, wx, v, v'⟩ := locate z z' zN z'N same (by rwa [zx])
    rw [zx] at wx
    have sh : shift (H + c) (0 : ZMod b) = 0 := by
      simpa using shift_natCast (b := b) (s := 0) e0 (by omega)
    have id := diagonal_reduced h S head head' bQ dvd room short growth L ww ww' eq (by rwa [wx]) 0
      (by rwa [map_zero, add_zero, wx]) (by rw [sh]; omega)
    dsimp only at id
    rw [map_zero, add_zero, sh, add_zero, add_zero, Int.toNat_natCast, Int.toNat_natCast] at id
    change (B (w : ZMod d) - B 0) * (C 0 w - C 0 w') +
      (B ((w : ZMod d) - (H + c : ℕ)) + B 0) * (C 0 w - C 0 w') = 0 at id
    rw [v, v', wx, B0, sub_zero, add_zero, ← add_mul] at id
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp id).resolve_right (sub_ne_zero.mpr ne))
  have spread : ∀ x q, Bad x → x + q ≠ 0 → q ≠ -((H + c : ℕ) : ZMod d) →
      ∃ a v : HField, a ≠ 0 ∧ (v ≠ 0 → x + q ≠ c → Bad (x + q)) ∧
      (B (x + q) - B q) * a + (B q - B x) * v = 0 := by
    rintro x q ⟨op', cl', z, z', zn, zn', eq, zx, ne⟩ pq qh
    have bad : Bad x := ⟨op', cl', z, z', zn, zn', eq, zx, ne⟩
    obtain ⟨w, w', ww, ww', we, wx, e, e'⟩ := locate z z' zn zn' eq (by rwa [zx])
    rw [zx] at wx
    obtain ⟨r, rq⟩ := ZMod.castHom_surjective S.dvd q
    have Bbound : ((H + c : ℕ) : ℤ) + shift (H + c) r ≤ b := by
      have := ZMod.val_lt (r + ((H + c - 1 : ℕ) : ZMod b))
      unfold shift
      omega
    have strict : ((H + c : ℕ) : ℤ) + shift (H + c) r < b := by
      by_contra! n
      have a := congrArg (Int.cast : ℤ → ZMod b) (le_antisymm Bbound n)
      push_cast at a
      rw [cast_shift e0, ZMod.natCast_self] at a
      have f := congrArg π a
      simp only [map_add, map_natCast, map_zero] at f
      rw [show π r = q from rq, ← Nat.cast_add] at f
      exact qh (eq_neg_of_add_eq_zero_right f)
    have id := diagonal_reduced h S head head' bQ dvd room short growth L ww ww' we
      (by rwa [wx]) r (by rwa [wx, rq]) strict
    dsimp only at id
    let s := shift (H + c) r
    let j := ((w : ℤ) + s).toNat
    let j' := ((w' : ℤ) + s).toNat
    change (B ((w : ZMod d) + π r) - B (π r)) * (C 0 w - C 0 w') +
      (B ((w : ZMod d) - (H + c : ℕ)) + B (π r)) * (C 0 j - C 0 j') = 0 at id
    rw [wx, show π r = q from rq, e, e', zero x bad, add_comm (-B x), ← sub_eq_add_neg] at id
    refine ⟨C 0 z - C 0 z', C 0 j - C 0 j', sub_ne_zero.mpr ne, ?_, id⟩
    intro nz nc
    have lower : -((H + c : ℕ) : ℤ) < s := by dsimp [s, shift]; omega
    have w1 := ww.1
    have w2 := ww.2
    have w1' := ww'.1
    have w2' := ww'.2
    have castJ : ∀ v : ℕ, b ≤ v →
        (((v : ℤ) + s).toNat : ZMod b) = (v : ZMod b) + r := by
      intro v hv
      have q' := congrArg (Int.cast : ℤ → ZMod b)
        (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ v + s))
      push_cast at q'
      rwa [cast_shift e0] at q'
    have jc := congrArg π (castJ w w1)
    simp only [map_natCast, map_add, wx] at jc
    rw [show π r = q from rq] at jc
    exact ⟨pq, nc, j, j', by dsimp [j]; omega, by dsimp [j']; omega,
      by dsimp [j, j']; rw [castJ w w1, castJ w' w1', we], jc, sub_ne_zero.mp nz⟩
  exact not_not.mp (fun ne =>
    diagonal_levels ec L.refl B0 Bc Bshift L.least (fun _ hx => ⟨hx.1, hx.2.1⟩) zero spread
      (y : ZMod d) ⟨op, cl, y, y', yn, yn', eq, rfl, ne⟩)

omit [NeZero b] in
/-- At a mixed closing on the diagonal there is a moving residue class with private landing.
All its lifts avoid both `t=b` and `t=c`, because the omitted increments are individually zero. -/
theorem mixed_diagonal_direction (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    {B : ZMod d → HField} (L : Lists S.dvd B Fu c (H + c)) :
    ∃ q : ZMod d, q ≠ -(c : ZMod d) ∧ q ≠ -((H + c : ℕ) : ZMod d) ∧
      q ≠ -(H : ZMod d) ∧ B ((c : ZMod d) + q) ≠ B q := by
  have cp := S.width
  have st := S.step
  have cne : (c : ZMod d) ≠ 0 := fun e => by
    have := Nat.le_of_dvd cp ((ZMod.natCast_eq_zero_iff _ _).1 e)
    omega
  have B0 : B 0 = 0 := by
    have b0 := S.lead_blank (0 : ℤ) (by omega) (by omega)
    simpa only [Int.cast_zero, L.leading, map_zero] using b0
  have Bc := L.blank
  have Ba : B (-(H : ZMod d)) = 0 := by
    have eq := L.refl 0
    rw [B0, neg_zero] at eq
    simpa only [Nat.cast_add, sub_zero, sub_add_eq_sub_sub, sub_sub_cancel_left] using eq
  have Br : B ((c : ZMod d) - H) = 0 := by
    have eq := S.lead_blank ((c : ℤ) - H) (by push_cast; omega) (by omega)
    simpa only [Int.cast_sub, Int.cast_natCast, L.leading, map_sub, map_natCast] using eq
  have Bnc : B (-(c : ZMod d)) = 0 := by
    have eq := L.refl (-(c : ZMod d))
    rwa [show (c : ZMod d) - (H + c : ℕ) - -(c : ZMod d) = c - H by push_cast; ring,
      Br, zero_eq_neg] at eq
  have Bnh : B (-((H + c : ℕ) : ZMod d)) = 0 := by
    have eq := L.refl (c : ZMod d)
    rwa [show (c : ZMod d) - (H + c : ℕ) - c = -((H + c : ℕ) : ZMod d) by ring,
      Bc, neg_zero] at eq
  by_contra! none
  apply cne
  apply L.least
  intro q
  by_cases qc : q = -(c : ZMod d)
  · rw [qc, add_neg_cancel, Bnc, B0]
  by_cases qh : q = -((H + c : ℕ) : ZMod d)
  · rw [qh, Bnh, show (c : ZMod d) + -((H + c : ℕ) : ZMod d) = -H by push_cast; ring, Ba]
  by_cases qH : q = -(H : ZMod d)
  · rw [qH, Ba, ← sub_eq_add_neg, Br]
  exact none q qc qh qH

/-- The mixed diagonal test at a free closing. An admitted full class cancels the higher
first-family terms on the smaller grid, without reading the diagonal of any leaf closing. -/
theorem natural_diagonal_free_mixed (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {y y' : ℕ} (yn : y < N) (yn' : y' < N) (eq : (y : ZMod b) = y')
    (mix : (y : ZMod d) = c)
    (fy : ClosesNoLeaf b c (entryAt h.left h.span_left) 0 y)
    (fy' : ClosesNoLeaf b c (entryAt h.left h.span_left) 0 y') :
    entryAt h.left h.span_left 0 y = entryAt h.left h.span_left 0 y' := by
  classical
  let π := ZMod.castHom S.dvd (ZMod d)
  let C := entryAt h.left h.span_left
  have bn := Nat.pos_of_ne_zero (NeZero.ne b)
  have hd := Nat.le_of_dvd bn S.dvd
  have cp := S.width
  have hs := S.step
  have cb : c < b := by omega
  have e0 : 0 < H + c := by omega
  have cn : (c : ZMod d) ≠ 0 := fun e => by
    have := Nat.le_of_dvd cp ((ZMod.natCast_eq_zero_iff _ _).1 e)
    omega
  have yon : (y : ZMod b) ≠ 0 := fun e => cn (by
    have pp := congrArg π e
    simpa only [map_natCast, map_zero, mix] using pp)
  have phase : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  have relocate : ∀ w : ℕ, w < N → (w : ZMod b) ≠ 0 → ClosesNoLeaf b c C 0 w →
      ∃ z, InWindow N b 0 z ∧ (z : ZMod b) = w ∧ C 0 z = C 0 w ∧ ClosesNoLeaf b c C 0 z := by
    intro w wn wo wf
    by_cases wc : (w : ZMod b) = c
    swap
    · obtain ⟨z, wz, zw, zv⟩ :=
        diagonal_reloc_private h.left h.span_left head head' bQ dvd cb room wn wo
      exact ⟨z, wz, zw, zv, fun e => (wc (by rwa [Nat.cast_zero, add_zero, zw] at e)).elim⟩
    by_cases small : w < b
    · have we := congrArg ZMod.val wc
      rw [ZMod.val_natCast_of_lt small, ZMod.val_natCast_of_lt cb] at we
      subst w
      refine ⟨Q + c, ⟨by omega, by omega⟩, ?_, ?_,
        natural_reference_free h.left h.span_left head (by omega) (by omega) (by omega)
          (by omega)⟩
      · rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 dvd, zero_add]
      · have e := relocate_open_all h.left h.span_left head bQ cb (T := 0)
          (by omega) cp cb (by omega)
        rw [show C 0 (Q + c) = _ from entryAt_eq h.left h.span_left (by omega),
          show C 0 c = _ from entryAt_eq h.left h.span_left (by omega)]
        exact e.symm
    have n0 : ((N - w : ℕ) : ZMod b) = 0 := by rw [Nat.cast_sub wn.le, phase, wc, sub_self]
    have dist := Nat.le_of_dvd (by omega : 0 < N - w) ((ZMod.natCast_eq_zero_iff _ _).1 n0)
    exact ⟨w, ⟨by omega, by omega⟩, rfl, rfl, wf⟩
  obtain ⟨z, wz, zy, vz, fz⟩ := relocate y yn yon fy
  obtain ⟨z', wz', zy', vz', fz'⟩ := relocate y' yn' (by rwa [← eq]) fy'
  have same := zy.trans (eq.trans zy'.symm)
  have zz : (z : ZMod d) = c := by
    simpa only [map_natCast, mix] using congrArg π zy
  change C 0 y = C 0 y'
  refine vz.symm.trans (.trans ?_ vz')
  obtain ⟨B, L, B0⟩ := shorter_lists S
  obtain ⟨q, qx, qh, qH, move⟩ := mixed_diagonal_direction h S L
  have q0 : q ≠ 0 := fun e => move (by rw [e, add_zero, B0, L.blank])
  have landing : (c : ZMod d) + q ≠ 0 := fun e => qx (eq_neg_of_add_eq_zero_right e)
  let J : Finset (ZMod b) := univ.filter (fun r => π r = q)
  have mem : ∀ r, r ∈ J ↔ π r = q := fun r => by simp [J]
  have nonempty : J.Nonempty := by
    obtain ⟨r, hr⟩ := ZMod.castHom_surjective S.dvd q
    exact ⟨r, (mem r).2 hr⟩
  have z1 := wz.1
  have z2 := wz.2
  have z1' := wz'.1
  have z2' := wz'.2
  have bounds : ∀ r ∈ J, -(H + c : ℤ) < shift (H + c) r ∧ (H + c : ℤ) + shift (H + c) r < b := by
    intro r hr
    have hv := ZMod.val_lt (r + ((H + c - 1 : ℕ) : ZMod b))
    refine ⟨by unfold shift; omega, ?_⟩
    by_contra! no
    have et : (H + c : ℤ) + shift (H + c) r = b := by unfold shift at no ⊢; omega
    have e := congrArg (Int.cast : ℤ → ZMod b) et
    push_cast at e
    rw [cast_shift e0, ZMod.natCast_self] at e
    have ep := congrArg π e
    simp only [map_add, map_natCast, map_zero] at ep
    rw [(mem r).1 hr, ← Nat.cast_add] at ep
    exact qh (eq_neg_of_add_eq_zero_right ep)
  have castI : ∀ r ∈ J, ∀ v : ℕ, b ≤ v →
      (((v : ℤ) + shift (H + c) r).toNat : ZMod b) = (v : ZMod b) + r := by
    intro r hr v hv
    have rr := (bounds r hr).1
    have e := congrArg (Int.cast : ℤ → ZMod b)
      (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ v + shift (H + c) r))
    push_cast at e
    rwa [cast_shift e0] at e
  have landing_b : ∀ r ∈ J, (z : ZMod b) + r ≠ 0 := by
    intro r hr e
    exact landing (by
      have f := congrArg π e
      simpa only [map_add, map_natCast, map_zero, zz, (mem r).1 hr] using f)
  have moving : ∀ r ∈ J, ∀ u < b,
      (Fu u ((z : ZMod b) - (H + c : ℕ) + u) + Fu u (r + u)) *
        (C u ((z : ℤ) + shift (H + c) r).toNat - C u ((z' : ℤ) + shift (H + c) r).toNat) = 0 := by
    intro r hr u ub
    obtain ⟨lo, hi⟩ := bounds r hr
    let i := ((z : ℤ) + shift (H + c) r).toNat
    let i' := ((z' : ℤ) + shift (H + c) r).toNat
    have ei : (i : ZMod b) = (z : ZMod b) + r := castI r hr z z1
    have ei' : (i' : ZMod b) = (z' : ZMod b) + r := castI r hr z' z1'
    have ide : (i : ZMod d) = (c : ZMod d) + q := by
      have f := congrArg π ei
      simpa only [map_natCast, map_add, zz, (mem r).1 hr] using f
    change _ * (C u i - C u i') = 0
    by_cases u0 : u = 0
    · subst u
      have cmp := natural_diagonal_two_private h S head head' bQ dvd room short growth
        (y := i) (y' := i') (by dsimp [i]; omega) (by dsimp [i']; omega) (by rw [ei, ei', same])
        (by rwa [ide]) (by rw [ide]; intro e; exact q0 (by linear_combination e))
      rw [show C 0 i = C 0 i' from cmp, sub_self, mul_zero]
    · by_cases face : (z : ZMod b) + r + u = c
      · have e : (z : ZMod b) - (H + c : ℕ) + u = (u : ZMod b) - H - (r + u) := by
          push_cast
          linear_combination face
        rw [e, S.reflect u ub, neg_add_cancel, zero_mul]
      · have cmp := private_positive_any h S head head' bQ dvd room short growth
          (Nat.pos_of_ne_zero u0) (y := i) (y' := i') (by dsimp [i]; omega) (by dsimp [i']; omega)
          (by rw [ei, ei', same]) (by rw [ei]; exact landing_b r hr) (by rwa [ei])
          (fun _ => Or.inl (by rwa [ide]))
        rw [show C u i = C u i' from cmp, sub_self, mul_zero]
  have t_ne : ∀ r ∈ J, ((H + c : ℕ) : ZMod b) + r ≠ c := by
    intro r hr e
    have ep := congrArg π e
    simp only [map_add, map_natCast, (mem r).1 hr, Nat.cast_add] at ep
    apply qH
    linear_combination ep
  have grid : ∀ r ∈ J, (z : ZMod b) = c → ∀ v : ℕ, v = z ∨ v = z' →
      C H ((v : ℤ) + shift (H + c) r).toNat =
        gridFix C 0 H (((H + c : ℕ) : ℤ) + shift (H + c) r).toNat := by
    intro r hr zc v hv
    have vc : (v : ZMod b) = c := by
      rcases hv with rfl | rfl
      · exact zc
      · exact same.symm.trans zc
    have wv : InWindow N b 0 v := by rcases hv with rfl | rfl <;> assumption
    have v1 := wv.1
    have v2 := wv.2
    obtain ⟨lo, hi⟩ := bounds r hr
    let s := shift (H + c) r
    let i := ((v : ℤ) + s).toNat
    let t := (((H + c : ℕ) : ℤ) + s).toNat
    have id : (i : ZMod b) = (c : ZMod b) + r := (castI r hr v v1).trans (by rw [vc])
    have id' : (i : ZMod d) = (c : ZMod d) + q := by
      simpa only [map_natCast, map_add, (mem r).1 hr] using congrArg π id
    have tc : (t : ℤ) = (H + c : ℕ) + s := by dsimp [t, s]; omega
    have t0 : 0 < t := by omega
    have tb : t < b := by dsimp [s] at tc; omega
    have tz : (t : ZMod b) = ((H + c : ℕ) : ZMod b) + r := by
      have eq := congrArg (Int.cast : ℤ → ZMod b) tc
      push_cast at eq
      rw [cast_shift e0] at eq
      simpa only [Nat.cast_add] using eq
    have op : (i : ZMod b) ≠ 0 := fun e => landing_b r hr (by rw [zc, ← id, e])
    have t_eq : (t : ZMod b) = (i : ZMod b) + H := by
      rw [tz, id, Nat.cast_add]
      ring
    have cl : (i : ZMod b) + H ≠ c := fun e => t_ne r hr (tz.symm.trans (t_eq.trans e))
    have tphase : (t : ZMod b) - H = i := by rw [tz, id]; push_cast; ring
    change C H i = gridFix C 0 H t
    unfold gridFix
    simp only [zero_add, Nat.sub_zero]
    split_ifs with fit
    · have samei : (i : ZMod b) = (t - H : ℕ) := by
        rw [Nat.cast_sub fit, tphase]
      by_cases H0 : H = 0
      · subst H
        have cmp := natural_diagonal_two_private h S head head' bQ dvd room short growth
          (y := i) (y' := t - 0) (by dsimp [i, s]; omega) (by omega) samei
          (by rwa [id']) (by rw [id']; intro e; exact q0 (by linear_combination e))
        exact cmp
      · exact private_positive_any h S head head' bQ dvd room short growth
          (Nat.pos_of_ne_zero H0) (by dsimp [i, s]; omega) (by omega) samei op cl
          (fun _ => Or.inl (by rwa [id']))
    · have zero := pairZero_of_head h.left h.span_left head bQ dvd room
        (large_of_shortItems h.left h.span_left short)
      obtain ⟨w, wn, rw', zw⟩ := zero H t t0 (by omega) (by omega)
      exact (private_positive_any h S head head' bQ dvd room short growth
        (by omega) (by dsimp [i, s]; omega) wn (by rw [rw', tphase]) op cl
        (fun _ => Or.inl (by rwa [id']))).trans zw
  have identity : ∀ r ∈ J, ∑ u ∈ range b,
      (Fu u ((z : ZMod b) + r) - Fu u (r + u)) * (C u (z - u) - C u (z' - u)) = 0 := by
    intro r hr
    have row := diagonal_ordered h S head head' bQ dvd room short growth wz wz' same fz fz'
      r (landing_b r hr) (bounds r hr).2 (fun _ => t_ne r hr) (grid r hr)
    dsimp only at row
    refine (sum_congr rfl fun u hu => ?_).trans row
    rw [show (Fu u ((z : ZMod b) - (H + c : ℕ) + u) + Fu u (r + u)) *
      (C u ((z : ℤ) + shift (H + c) r).toNat - C u ((z' : ℤ) + shift (H + c) r).toNat) = 0
      from moving r hr u (mem_range.mp hu), add_zero]
  have total := sum_eq_zero (s := J) identity
  rw [sum_comm, sum_eq_single 0] at total
  rotate_left
  · intro u ub u0
    have ul := mem_range.mp ub
    by_cases gu : (z : ZMod d) - u = 0
    · let v := (z : ZMod b) - u
      have vπ : π v = 0 := by simpa only [v, map_sub, map_natCast] using gu
      have swap_sum : ∑ r ∈ J, Fu u ((z : ZMod b) + r) = ∑ r ∈ J, Fu u (r + u) := by
        refine sum_equiv (Equiv.addRight v) (fun r => ?_) (fun r _ => ?_)
        · rw [mem, mem, Equiv.coe_addRight, map_add, vπ, add_zero]
        · rw [Equiv.coe_addRight]
          congr 1
          dsimp [v]
          ring
      rw [← sum_mul, sum_sub_distrib, swap_sum, sub_self, zero_mul]
    · have hd' : ((z - u : ℕ) : ZMod d) ≠ 0 := by rwa [Nat.cast_sub (by omega)]
      have hb' : ((z - u : ℕ) : ZMod b) ≠ 0 := fun e => hd' (by
        simpa only [map_natCast, map_zero] using congrArg π e)
      have free : ∀ v : ℕ, b ≤ v → ClosesNoLeaf b c C 0 v → u ≤ c → ClosesNoLeaf b c C u (v - u) :=
        fun v bv fv uc e => by
          rw [show v - u - (b + c - u) = v - (b + c - 0) by omega]
          apply fv
          rw [Nat.cast_zero, add_zero]
          rwa [Nat.cast_sub (by omega), sub_add_cancel] at e
      have cmp := natural_retained_private_any h S head head' bQ dvd room short growth
        (Nat.pos_of_ne_zero u0) (y := z - u) (y' := z' - u) (by omega) (by omega)
        (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), same]) hb'
        (fun r => ⟨Or.inl hd', free z z1 fz r, free z' z1' fz' r⟩)
      rw [show C u (z - u) = C u (z' - u) from cmp]
      simp only [sub_self, mul_zero, sum_const_zero]
  · simp [bn]
  have lead : ∀ r ∈ J,
      (Fu 0 ((z : ZMod b) + r) - Fu 0 (r + (0 : ℕ))) * (C (0 : ℕ) (z - 0) - C 0 (z' - 0)) =
      (B ((c : ZMod d) + q) - B q) * (C 0 z - C 0 z') := by
    intro r hr
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero, L.leading, map_add, map_natCast, zz,
      show ZMod.castHom S.dvd (ZMod d) r = q from (mem r).1 hr]
  rw [sum_congr rfl lead, sum_const, nsmul_eq_mul] at total
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp total).resolve_left
    (Nat.cast_ne_zero.mpr nonempty.card_pos.ne'))).resolve_left (sub_ne_zero.mpr move))

/-- The free-closing comparison on a strictly interior phase of a slab. -/
theorem natural_diagonal_regular_mixed (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {y y' : ℕ} (yn : y < N) (yn' : y' < N) (eq : (y : ZMod b) = y')
    (mix : (y : ZMod d) = c) (regular : (y : ZMod b) ≠ c) :
    entryAt h.left h.span_left 0 y = entryAt h.left h.span_left 0 y' :=
  natural_diagonal_free_mixed h S head head' bQ dvd room short growth yn yn' eq mix
    (fun e => (regular (by simpa only [Nat.cast_zero, add_zero] using e)).elim)
    (fun e => (regular (by simpa only [Nat.cast_zero, add_zero, eq] using e)).elim)

omit [NeZero d] [NeZero b] in
/-- On turning the pair, the fitted shorter lists are negated. -/
theorem shorter_lists_rot (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu) :
    ShorterLists h.rot H b c d (fun u r => -Fu u r) := by
  have turn : ∀ i j, ent h.rot.turn.xM i j = -ent h.turn.xM i j := h.turn.ent_rot
  exact {
    width := S.width
    step := S.step
    dvd := S.dvd
    span := S.span
    reach := fun i j lt => by rw [turn, S.reach i j lt, neg_zero]
    lists := fun u ub i i0 ui iN off le => by rw [turn, S.lists u ub i i0 ui iN off le]
    reflect := fun u ub z => congrArg Neg.neg (S.reflect u ub z)
    lead_period := fun z => congrArg Neg.neg (S.lead_period z)
    lead_least := fun p period => S.lead_least p (fun z => neg_inj.mp (period z))
    lead_blank := fun z lo hi => by rw [S.lead_blank z lo hi, neg_zero]
    lower_blank := fun u uh z blank off => by rw [S.lower_blank u uh z blank off, neg_zero] }

omit [NeZero d] [NeZero b] in
/-- Negating all the lists leaves the growth steps unchanged. -/
theorem offsetGrowth_neg {Fu : ℕ → ZMod b → HField} {E : ℕ}
    (g : OffsetGrowth Fu H d E) : OffsetGrowth (fun u r => -Fu u r) H d E := by
  induction g with
  | base => exact .base
  | step _ DE Eb keeps least ih =>
    exact .step ih DE Eb (fun u u0 uD r off => congrArg Neg.neg (keeps u u0 uD r off))
      (fun t Dt tb per => least t Dt tb fun u u0 uD r off => neg_inj.mp (per u u0 uD r off))

/-- The proper-item width bound holds on turning the actual word. -/
theorem shortItems_turn (h : Coequal F G N) {v : ℕ}
    (short : ShortItems F v) : ShortItems (rotate F) v := by
  intro a j item proper
  have jl : j < N := h.span_leftT ▸ proper
  have lt := item.lt
  have len : a + (j - a) ≤ N := by omega
  obtain ⟨E, I⟩ := exists_itemOf h.rot.left item proper
  by_contra! big
  have nz := I.extreme_ne_zero h.rot.left h.span_leftT
  apply nz
  rw [← entryAt_eq h.rot.left h.span_leftT len,
    entryAt_turn h.left h.span_left h.rot.left h.span_leftT len]
  exact large_of_shortItems h.left h.span_left short _ _ big

/-- At every `b`-private position the diagonal agrees between translates, including the
nonzero smaller closing phase and its turned opening phase. -/
theorem natural_diagonal_private_phases (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {y y' : ℕ} (yn : y < N) (yn' : y' < N) (eq : (y : ZMod b) = y')
    (op : (y : ZMod b) ≠ 0) (cl : (y : ZMod b) ≠ c) :
    entryAt h.left h.span_left 0 y = entryAt h.left h.span_left 0 y' := by
  by_cases yd : (y : ZMod d) = 0
  swap
  · by_cases closing : (y : ZMod d) = c
    · exact natural_diagonal_regular_mixed h S head head' bQ dvd room short growth yn yn' eq
        closing cl
    · exact natural_diagonal_two_private h S head head' bQ dvd room short growth
        yn yn' eq yd closing
  have phase : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  have phase' := congrArg (ZMod.castHom S.dvd (ZMod d)) phase
  simp only [map_natCast] at phase'
  have yy : ((N - y : ℕ) : ZMod b) = (N - y' : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), eq]
  have closing : ((N - y : ℕ) : ZMod d) = c := by
    rw [Nat.cast_sub (by omega), phase', yd, sub_zero]
  have reg : ((N - y : ℕ) : ZMod b) ≠ c := by
    rw [Nat.cast_sub (by omega), phase]
    exact fun eq => op (sub_eq_self.mp eq)
  have head'' : NaturalHead (rotate (rotate F)) N Q c b := by rwa [rotate_rotate]
  have y0 : 0 < y := Nat.pos_of_ne_zero (fun e => op (by simp [e]))
  have y0' : 0 < y' := Nat.pos_of_ne_zero (fun e => op (by simp [eq, e]))
  have comp := natural_diagonal_regular_mixed h.rot (shorter_lists_rot h S) head' head'' bQ dvd
    room (shortItems_turn h short) (offsetGrowth_neg growth) (by omega : N - y < N)
    (by omega : N - y' < N) yy closing reg
  rw [entryAt_turn h.left h.span_left h.rot.left h.rot.span_left (by omega),
    entryAt_turn h.left h.span_left h.rot.left h.rot.span_left (by omega),
    show N - (N - y) - 0 = y by omega, show N - (N - y') - 0 = y' by omega] at comp
  exact comp

/-- The diagonal at a retained opening is the free closing diagonal of the turned word. -/
theorem natural_diagonal_free_opening (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {y y' : ℕ} (y0 : 0 < y) (y0' : 0 < y') (yn : y ≤ N) (yn' : y' ≤ N)
    (eq : (y : ZMod b) = y') (op : (y : ZMod d) = 0)
    (fy : ClosesNoLeaf b c (entryAt h.rot.left h.rot.span_left) 0 (N - y))
    (fy' : ClosesNoLeaf b c (entryAt h.rot.left h.rot.span_left) 0 (N - y')) :
    entryAt h.left h.span_left 0 y = entryAt h.left h.span_left 0 y' := by
  have phase : ((N - c : ℕ) : ZMod d) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (S.dvd.trans S.span.2)
  rw [Nat.cast_sub S.span.1, sub_eq_zero] at phase
  have head'' : NaturalHead (rotate (rotate F)) N Q c b := by rwa [rotate_rotate]
  have comp := natural_diagonal_free_mixed h.rot (shorter_lists_rot h S) head' head'' bQ dvd room
    (shortItems_turn h short) (offsetGrowth_neg growth) (by omega : N - y < N)
    (by omega : N - y' < N)
    (by rw [Nat.cast_sub yn, Nat.cast_sub yn', eq]) (by rw [Nat.cast_sub yn, phase, op, sub_zero])
    fy fy'
  rw [entryAt_turn h.left h.span_left h.rot.left h.rot.span_left (by omega),
    entryAt_turn h.left h.span_left h.rot.left h.rot.span_left (by omega),
    show N - (N - y) - 0 = y by omega, show N - (N - y') - 0 = y' by omega] at comp
  exact comp

private theorem small_straddle_private {m k x T : ℕ} [NeZero m] (cm : c < m)
    (at_boundary : (k : ZMod m) = c ∨ ((k + 1 : ℕ) : ZMod m) = 0)
    (left : x ≤ k) (right : k < x + T) (small : T ≤ c) :
    (x : ZMod m) ≠ 0 ∧ (x : ZMod m) + T ≠ c := by
  rcases at_boundary with after | before
  · constructor
    · intro x0
      have eq : ((k - x : ℕ) : ZMod m) = c := by rw [Nat.cast_sub left, after, x0, sub_zero]
      have v := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt cm] at v
      omega
    · intro endc
      have eq : ((x + T - k : ℕ) : ZMod m) = 0 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, endc, after, sub_self]
      have := Nat.le_of_dvd (by omega : 0 < x + T - k) ((ZMod.natCast_eq_zero_iff _ _).1 eq)
      omega
  · constructor
    · intro x0
      have eq : ((k + 1 - x : ℕ) : ZMod m) = 0 := by
        rw [Nat.cast_sub (by omega), before, x0, sub_zero]
      have := Nat.le_of_dvd (by omega : 0 < k + 1 - x) ((ZMod.natCast_eq_zero_iff _ _).1 eq)
      omega
    · intro endc
      have eq : ((x + T - (k + 1) : ℕ) : ZMod m) = c := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, endc, before, sub_zero]
      have v := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt cm] at v
      omega

/-- The flag criterion gives a genuine separation at a head boundary outside spanning leaves.
The reference is a true cut of the same phase, with room for every possible crossing. -/
theorem natural_cut_of_free_boundary (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {k R : ℕ} (fit : k + c < N) (rcut : IsCut F R)
    (rleft : b + c ≤ R + 1) (rright : R + (b + c) ≤ N) (rc : R + c < N)
    (same : (k : ZMod b) = R)
    (boundary : (k : ZMod b) = c ∨ ((k + 1 : ℕ) : ZMod b) = 0)
    (free : ∀ a, a + (b + c) < N → a ≤ k → k < a + (b + c) →
      ¬ IsPositiveItem (wordX F) (wordY F) a (a + (b + c))) : IsCut F k := by
  have kn : k < span F := by rw [h.span_left]; omega
  refine ⟨kn, Boxes.cut_of_zero h.left h.span_left (by omega) ?_⟩
  intro x j xk kj jN
  rcases Nat.eq_zero_or_pos x with rfl | x0
  · exact ent_cM_row_zero h.left h.span_left _
  rcases jN.eq_or_lt with terminal | jproper
  · simpa only [Boxes.kap, terminal, Nat.sub_self] using ent_cM_col_zero h.left h.span_left x
  let T := j - x
  have T0 : 0 < T := by dsimp [T]; omega
  have join : x + T = j := by dsimp [T]; omega
  change ent (cM h.left h.span_left) x (N - j) = 0
  rw [← join, ← entryAt_eq h.left h.span_left (by omega)]
  have large := large_of_shortItems h.left h.span_left short
  by_cases big : b + c < T
  · exact large T x big
  let z := R - (k - x)
  have zT : z + T ≤ N := by dsimp [z]; omega
  have zz : (z : ZMod b) = x := by
    dsimp [z]
    rw [Nat.cast_sub (by omega), Nat.cast_sub xk, ← same, sub_sub_cancel]
  have zero : entryAt h.left h.span_left T z = 0 := by
    rw [entryAt_eq h.left h.span_left zT]
    exact cM_eq_zero_of_cut h.left h.span_left rcut (by dsimp [z]; omega)
      (by dsimp [z]; omega) zT
  have cb : c < b := by
    have := S.step
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  by_cases ht : c < T
  · by_cases off : OffGrid c T (x : ZMod b)
    · have rel := pairReloc_of_heads h.left h.span_left head head' bQ dvd cb room
      have high := (natural_compared_growth h S head head' bQ dvd room large growth dvd_rfl T ht).1
      exact (compared_any (dvd_refl b) rel large ht (OffGrid c T) high
        (by omega) (by dsimp [z]; omega) zz.symm off).trans zero
    · obtain ⟨op, cl⟩ := not_or.mp off
      have op0 := not_not.mp op
      have pos := not_not.mp cl
      have tc : (T : ZMod b) = c := by rwa [op0, zero_add] at pos
      have Tb : b ≤ T := by
        by_contra! little
        have e := congrArg ZMod.val tc
        rw [ZMod.val_natCast_of_lt little, ZMod.val_natCast_of_lt cb] at e
        omega
      have equ : T = b + c := by
        have e : ((T - b : ℕ) : ZMod b) = c := by
          rw [Nat.cast_sub Tb, ZMod.natCast_self, sub_zero, tc]
        have v := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt cb] at v
        omega
      rw [entryAt_eq h.left h.span_left (by omega)]
      by_contra nz
      obtain ⟨a, t, ax, jt, item, tN⟩ :=
        exists_item_of_cM_ne_zero h.left h.span_left x0 (by omega : x < x + T) (by omega) nz
      have bound := short a t item tN
      have aa : a = x := by omega
      have tt : t = x + (b + c) := by omega
      rw [aa, tt] at item
      exact free x (by rw [h.span_left] at tN; omega) xk (by omega) item
  have cbd : c < d := by have := S.step; omega
  have dp : (k : ZMod d) = c ∨ ((k + 1 : ℕ) : ZMod d) = 0 := by
    rcases boundary with a | a
    · exact Or.inl (by simpa only [map_natCast] using congrArg (ZMod.castHom S.dvd (ZMod d)) a)
    · exact Or.inr (by
        simpa only [map_natCast, map_zero] using congrArg (ZMod.castHom S.dvd (ZMod d)) a)
  have p := small_straddle_private cb boundary xk (by omega : k < x + T) (by omega)
  have p' := small_straddle_private cbd dp xk (by omega : k < x + T) (by omega)
  exact (private_positive_any h S head head' bQ dvd room short growth T0 (by omega)
    (by dsimp [z]; omega) zz.symm p.1 p.2 (fun _ => Or.inl p'.1)).trans zero

/-- A slab outside spanning leaves has the actual cuts at both ends. Its closing-side reference
is the natural after-cut; the opening-side reference is the turn of the opposite after-cut. -/
theorem natural_free_slab_cuts (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {s : ℕ} (phase : (s : ZMod b) = c) (fit : s + (b - c - 1) + c < N)
    (free : ∀ k, k = s ∨ k = s + (b - c - 1) → ∀ a, a + (b + c) < N → a ≤ k → k < a + (b + c) →
      ¬ IsPositiveItem (wordX F) (wordY F) a (a + (b + c))) :
    IsCut F s ∧ IsCut F (s + (b - c - 1)) := by
  have Q0 : (Q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dvd
  have step := S.step
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have sp := h.span_left
  have Nphase : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  let R := N - 1 - (Q + c)
  have Rcut : IsCut F R := by
    refine ⟨by rw [sp]; dsimp [R]; omega, ?_⟩
    have ht := head'.cut_after
    rwa [Induction.heightB_rotate h.left (by rw [sp]; omega), sp] at ht
  have Rphase : ((R + 1 : ℕ) : ZMod b) = 0 := by
    rw [show R + 1 = N - (Q + c) by dsimp [R]; omega, Nat.cast_sub (by omega),
      Nphase, Nat.cast_add, Q0, zero_add, sub_self]
  have endPhase : ((s + (b - c - 1) + 1 : ℕ) : ZMod b) = 0 := by
    rw [show s + (b - c - 1) + 1 = s + (b - c) by omega, Nat.cast_add,
      Nat.cast_sub (by omega), phase, ZMod.natCast_self, zero_sub, add_neg_cancel]
  have same : ((s + (b - c - 1) : ℕ) : ZMod b) = R := by
    rw [Nat.cast_add, Nat.cast_one] at Rphase endPhase
    exact add_right_cancel (endPhase.trans Rphase.symm)
  exact ⟨natural_cut_of_free_boundary h S head head' bQ dvd room short growth (by omega)
      ⟨by rw [sp]; omega, head.cut_after⟩ (by omega) (by omega) (by omega)
      (by rw [phase, Nat.cast_add, Q0, zero_add]) (Or.inl phase) (free s (Or.inl rfl)),
    natural_cut_of_free_boundary h S head head' bQ dvd room short growth fit Rcut
      (by dsimp [R]; omega) (by dsimp [R]; omega) (by dsimp [R]; omega) same
      (Or.inr endPhase) (free _ (Or.inr rfl))⟩

/-- Two free whole slabs have genuine cuts and agree on their inclusive upper triangles off the
corners of `eq:shifted-isolated`. The diagonals agree also on the smaller-grid phases. -/
theorem natural_free_slab_corners (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {s s' : ℕ} (ph : (s : ZMod b) = c) (ph' : (s' : ZMod b) = c)
    (fit : s + (b - c - 1) + c < N) (fit' : s' + (b - c - 1) + c < N)
    (free : ∀ k, k = s ∨ k = s + (b - c - 1) ∨ k = s' ∨ k = s' + (b - c - 1) →
      ∀ a, a + (b + c) < N → a ≤ k → k < a + (b + c) →
        ¬ IsPositiveItem (wordX F) (wordY F) a (a + (b + c))) :
    ∃ (w : Slab.Window h.left h.span_left s (b - c - 1))
      (w' : Slab.Window h.left h.span_left s' (b - c - 1)),
      Slab.CornersOnly w w' c d (c + 1) := by
  let n := b - c - 1
  obtain ⟨c₁, c₂⟩ := natural_free_slab_cuts h S head head' bQ dvd room short growth ph fit
    (fun k e => free k (e.imp id Or.inl))
  obtain ⟨c₁', c₂'⟩ := natural_free_slab_cuts h S head head' bQ dvd room short growth ph' fit'
    (fun k e => free k (Or.inr (Or.inr e)))
  let w : Slab.Window h.left h.span_left s n :=
    ⟨by dsimp [n]; omega, Slab.sep_of_isCut _ _ c₁, Slab.sep_of_isCut _ _ c₂⟩
  let w' : Slab.Window h.left h.span_left s' n :=
    ⟨by dsimp [n]; omega, Slab.sep_of_isCut _ _ c₁', Slab.sep_of_isCut _ _ c₂'⟩
  have upper : ∀ i j : Fin n, i ≤ j → ¬ (j.val = i.val + c ∧ d ∣ c + 1 + i.val) →
      Slab.wK w i j = Slab.wK w' i j := by
    intro i j hij offCorner
    let x := s + 1 + i.val
    let y := s + 1 + j.val
    let x' := s' + 1 + i.val
    let y' := s' + 1 + j.val
    have ij : i.val ≤ j.val := hij
    have hi := i.isLt
    have hj := j.isLt
    let T := j.val - i.val
    have e : x + T = y := by dsimp [T, x, y]; omega
    have e' : x' + T = y' := by dsimp [T, x', y']; omega
    have same : (x : ZMod b) = x' := by
      dsimp [x, x']; rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, ph, ph']
    have op : (x : ZMod b) ≠ 0 := by
      intro z
      have a : ((c + 1 + i.val : ℕ) : ZMod b) = 0 := by
        simpa only [x, Nat.cast_add, ph, Nat.cast_one] using z
      have bound := Nat.le_of_dvd (by omega : 0 < c + 1 + i.val)
        ((ZMod.natCast_eq_zero_iff _ _).1 a)
      dsimp [n] at hi
      omega
    have cl : (x : ZMod b) + T ≠ c := by
      intro endc
      rw [← Nat.cast_add, e] at endc
      have a : ((c + 1 + j.val : ℕ) : ZMod b) = c := by
        simpa only [y, Nat.cast_add, ph, Nat.cast_one] using endc
      have cb : c < b := by dsimp [n] at hj; omega
      have v := congrArg ZMod.val a
      rw [ZMod.val_natCast_of_lt (by dsimp [n] at hj; omega), ZMod.val_natCast_of_lt cb] at v
      omega
    have fitx : x + c < N := by dsimp [x]; omega
    have fitx' : x' + c < N := by dsimp [x']; omega
    have comp : entryAt h.left h.span_left T x = entryAt h.left h.span_left T x' := by
      by_cases T0 : T = 0
      · exact T0 ▸ natural_diagonal_private_phases h S head head' bQ dvd room short growth
          (by omega) (by omega) same op (by simpa only [T0, Nat.cast_zero, add_zero] using cl)
      · apply private_positive_any h S head head' bQ dvd room short growth
          (Nat.pos_of_ne_zero T0) fitx fitx' same op cl
        intro tc
        by_contra axes
        obtain ⟨ax, ay⟩ := not_or.mp axes
        have xd := not_not.mp ax
        have td := not_not.mp ay
        have cd : c < d := by have := S.step; omega
        rw [xd, zero_add] at td
        have eqt := congrArg ZMod.val td
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt cd] at eqt
        have sd := congrArg (ZMod.castHom S.dvd (ZMod d)) ph
        simp only [map_natCast] at sd
        have cast : ((c + 1 + i.val : ℕ) : ZMod d) = 0 := by
          simpa only [x, Nat.cast_add, sd] using xd
        exact offCorner ⟨by dsimp [T] at eqt; omega, (ZMod.natCast_eq_zero_iff _ _).1 cast⟩
    rw [entryAt_eq h.left h.span_left (by rw [e]; dsimp [y]; omega),
      entryAt_eq h.left h.span_left (by rw [e']; dsimp [y']; omega), e, e'] at comp
    exact comp
  refine ⟨w, w', fun i j hij hn => ?_⟩
  by_contra off
  exact hn (by rw [Matrix.sub_apply, upper i j hij off, sub_self])

/-- At `d=b` the free slab corners are all inaccessible, so the rank flags give identical
ordered masks on two actual free slabs. -/
theorem least_step_free_slab_masks (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H b b)
    {s s' : ℕ} (ph : (s : ZMod b) = c) (ph' : (s' : ZMod b) = c)
    (fit : s + (b - c - 1) + c < N) (fit' : s' + (b - c - 1) + c < N)
    (free : ∀ k, k = s ∨ k = s + (b - c - 1) ∨ k = s' ∨ k = s' + (b - c - 1) →
      ∀ a, a + (b + c) < N → a ≤ k → k < a + (b + c) →
        ¬ IsPositiveItem (wordX F) (wordY F) a (a + (b + c))) :
    ∃ (w : Slab.Window h.left h.span_left s (b - c - 1))
      (w' : Slab.Window h.left h.span_left s' (b - c - 1)),
      Slab.wS w = Slab.wS w' ∧ Slab.wP w = Slab.wP w' := by
  obtain ⟨w, w', vis⟩ := natural_free_slab_corners h S head head' bQ dvd room short growth
    ph ph' fit fit' free
  let U : Slab.CommonUnits h.left h.left (b - c - 1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨w, w', Slab.masks_eq_of_wK_eq w w' U (Slab.wK_eq_of_corners w w' U vis ?_)⟩
  intro i j _ grid
  have := i.isLt
  have := Nat.le_of_dvd (by omega : 0 < c + 1 + i.val) grid
  omega

end Physical

end SkewExistenceAyb.Offsets
