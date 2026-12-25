/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowShortOlder
import SkewExistenceAyb.History.WindowHighChoiceData

/-!
# `subsec:lag-row`: the joint term in the all-argument choice

1. At a grade `w` with `n + w < R s` and no post, the full mixed lists, with the terminal score,
   make the table `U` constant; `U_R` is a negative pad, so `U = 0` on the grid.
2. Hence the posts of the grid legs multiply zero and `A_y J_y = 0` at two protected arguments.
3. The high protected arguments `R - h` and `R - h - L` carry the same nonzero `J`.  Their regular
   rows give `W (i + L) = W i`, and the `h`-step extends it to the bottom.
4. Every other joint distance reduces modulo `L` to a high protected argument.  So the term `J_y ΔW`
   vanishes at **every** argument, with or without earlier direct incidences.
-/

namespace SkewExistenceAyb.History

open Finset

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- **The early mixed values vanish.**  No post lies below the cost `κ`, and `n + w < R s ≤ n + κ`:
all the scores, the terminal one included, give the current mixed table the period one. -/
theorem mixed_table_zero (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e w κ : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (NR : N = R * s + γ) (nN : n + e = N)
    (early : n + w < R * s) (regular : ¬s ∣ n + w)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') →
      g = 1)
    (nopost : ∀ I J, R * s + γ < I + J → I + J < R * s + κ → X I J = 0) (δκ : R * s ≤ n + κ) :
    ∀ z, 0 < z → z ≤ R → cycleY Y n w ((z * s : ℕ) : ℤ) = 0 := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  have P0 := (leadScore_facts data LD pQ lowm mN s0 sp).1
  have sm : s ∣ m := sp.trans LD.p_dvd
  have as : m / s * s = m := Nat.div_mul_cancel sm
  have ws : w < s := by omega
  set a := m / s with ha
  set W := R - a with hW
  have aW : a + W = R := by omega
  set σ := (n + w) % s with hσ
  set l' := (n + w) / s with hl'
  have split : n + w = l' * s + σ := (Nat.div_add_mod' _ _).symm
  have σs : σ < s := Nat.mod_lt _ s0
  have σ0 : 0 < σ := Nat.pos_of_ne_zero fun c => regular (Nat.dvd_of_mod_eq_zero c)
  have total : n + e = (a + W) * s + γ := by rw [aW]; omega
  have through : ∀ u u', u + u' ≤ (a + W) * s + w → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' := by
    intro u u' le ne
    rw [aW] at le
    by_cases low : u + u' ≤ R * s + γ
    · exact grid u u' low ne
    exact absurd (nopost u u' (by omega) (by omega)) ne
  have lists := mixed_lists_of_arrays data LD pQ lowm mN pre s0 sp ws es γs nN total split σ0 σs
    RP through
  have bounds := mixed_bounds ws es γs total split σ0 σs (Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_eq aR aW.symm))
  rw [nN] at bounds
  set H₀ := l' - (N - σ) / s with hH
  set V := table Y n w s 0 with hV
  set E := mixedExt V H₀ (p / s) 0 with hE
  have H1 : H₀ ≤ 1 := by omega
  -- every score, the terminal one included, gives a period
  set S := (range R).filter fun y => ∃ c ≤ R, y ≤ c ∧ X (y * s) ((c - y) * s) ≠ 0 with hS
  have per : ∀ y ∈ S, Function.Periodic E (y : ℤ) := by
    intro y hy
    obtain ⟨_, c, cR, yc, ne⟩ := mem_filter.1 hy
    have y0 : 0 < y := Nat.pos_of_ne_zero fun k => ne (by rw [k, zero_mul, H.X_row])
    have ylt : y < c := by
      refine lt_of_le_of_ne yc fun k => ne ?_
      rw [k, Nat.sub_self, zero_mul, H.X_skew, H.X_row, neg_zero]
    have ac : a ≤ c := by
      by_contra small
      refine ne (H.X_below _ _ ?_)
      rw [← add_mul, Nat.add_sub_cancel' yc, ← as]
      exact Nat.mul_lt_mul_of_pos_right (by omega) s0
    have jc : a + (c - a) = c := by omega
    have mate : score X a s (c - a) (c - y) ≠ 0 := by
      unfold score
      rw [jc, ite_eq_left (show c - y < c by omega), Nat.sub_sub_self yc, H.X_skew]
      exact neg_ne_zero.2 ne
    intro x
    have eq := (lists (c - a) (by omega)).2 (c - a) le_rfl (c - y) (x + y)
    rw [Nat.sub_self] at eq
    have shift : x + (y : ℤ) + ((c - y : ℕ) : ℤ) - (a : ℤ) - ((c - a : ℕ) : ℤ) = x := by
      rw [Nat.cast_sub yc, Nat.cast_sub ac]
      ring
    rw [shift] at eq
    exact sub_eq_zero.1 ((mul_eq_zero.1 eq).resolve_left mate)
  have gcd := periodic_gcd (mixedExt_periodic V H₀ (p / s) 0) S per
  have one : (S.gcd id).gcd (p / s) = 1 := by
    refine scores_generate data pre (P := p / s) γs grid coarsest _ ?_ fun y y0 yR ne => ?_
    · refine Nat.dvd_gcd (Finset.dvd_gcd fun y hy => ?_) (Nat.gcd_dvd_right _ _)
      obtain ⟨yR, c, cR, yc, ne⟩ := mem_filter.1 hy
      exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (mem_filter.2
        ⟨yR, c, cR.le, yc, ne⟩))
    · exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (mem_filter.2
        ⟨mem_range.2 yR, R, le_rfl, yR.le, ne⟩))
  rw [one] at gcd
  have const : ∀ i : ℕ, E i = E 0 := fun i => by
    have := gcd.nat_mul i 0
    simpa using this
  have U : ∀ i : ℕ, 0 < i → i ≤ R → cycleY Y n w ((i * s : ℕ) : ℤ) = E 0 := by
    intro i i0 iR
    have agree := (lists 0 (Nat.zero_le _)).1 i (by omega) (by omega)
    rw [← const i]
    change _ = mixedExt V H₀ (p / s) 0 i
    rw [agree, hV]
    unfold table cycleY
    push_cast
    congr 1
    ring
  have last : cycleY Y n w ((R * s : ℕ) : ℤ) = 0 := by
    unfold cycleY atZ
    rw [ite_eq_right (by omega)]
  intro z z0 zR
  rw [U z z0 zR, ← U R (by omega) le_rfl, last]

/-- **`A_y J_y = 0`** at two protected arguments, without a pivot. -/
theorem disjoint_of_nopost (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e κ y : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') →
      g = 1)
    (nopost : ∀ I J, R * s + γ < I + J → I + J < R * s + κ → X I J = 0) (δκ : R * s ≤ n + κ)
    (y0 : 0 < y) (yR : y < R)
    (py : ¬earlierGcd X R s (p / s) ∣ y ∨ R - earlierGcd X R s (p / s) < y)
    (py' : ¬earlierGcd X R s (p / s) ∣ R - y ∨ R - earlierGcd X R s (p / s) < R - y) :
    gridA X R s y * gridJ Y R s y = 0 := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have L0 : 0 < earlierGcd X R s (p / s) := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) P0
  have RN : R * s ≤ N := by omega
  have vanish : ∀ x b z : ℕ, 0 < z → z ≤ R → x * s + b + z * s = 2 * (R * s) →
      ∀ q ≤ b, R * s + γ < x * s + q → Y (b - q) (z * s) = 0 := by
    intro x b z z0 zR tot q qb post
    by_cases low : b - q + z * s < n
    · exact H.Y_below _ _ low
    set v := b - q + z * s - n with hv
    have early : n + v < R * s := by omega
    have regular : ¬s ∣ n + v := by
      intro d
      have d' : s ∣ R * s - (n + v) := Nat.dvd_sub (dvd_mul_left s R) d
      have := Nat.le_of_dvd (by omega) d'
      omega
    have U := mixed_table_zero data LD pQ lowm mN pre (w := v) sp aR RP γs es NR nN early regular
      grid coarsest nopost δκ z z0 zR
    unfold cycleY atZ at U
    have mate : (n : ℤ) + v - ((z * s : ℕ) : ℤ) = ((b - q : ℕ) : ℤ) := by omega
    rw [mate, ite_eq_left (show 0 ≤ ((z * s : ℕ) : ℤ) ∧ 0 ≤ ((b - q : ℕ) : ℤ) by omega),
      Int.toNat_natCast, Int.toNat_natCast] at U
    rw [H.Y_skew, U, neg_zero]
  have mul : ∀ k k' : ℕ, k ≤ k' → k * s ≤ k' * s := fun k k' le => Nat.mul_le_mul_right s le
  have leg : ∀ x y z : ℕ, x ≤ R →
      (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) → 0 < y → y ≤ R →
      0 < z → z ≤ R → R - x ≤ y → R - x ≤ z → x + y + z = 2 * R →
      legTerm X Y (x * s) (y * s) (z * s)
        = gridA X R s x * (Y (y * s - (R - x) * s) (z * s) + Y (z * s - (R - x) * s) (y * s)) := by
    intro x y z xR px y0 yR z0 zR ry rz sum
    have tot : x * s + y * s + z * s = 2 * (R * s) := by
      rw [← add_mul, ← add_mul, sum, mul_assoc]
    exact legTerm_dead γs xR grid (protected_clean H (earlierGcd_dvd X) px) (mul _ _ ry)
      (mul _ _ rz) (vanish x (y * s) z z0 zR tot)
      (vanish x (z * s) y y0 yR (by omega))
  set i := R - y with hi
  have Ri : R - i = y := by omega
  have Ry : R - (R - i) = i := by omega
  have d := grid_triple_of_legs H (X := X) (Y := Y) (R := R) (s := s) (i := i) (j := R - i)
    (by omega) RN
    (leg (R - i) (R - (R - i)) (i + (R - i)) (by omega) (by rwa [Ri]) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega))
    (leg (R - (R - i)) (i + (R - i)) (R - i) (by omega) (by rwa [Ry]) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega))
    (leg (i + (R - i)) (R - i) (R - (R - i)) (by omega) (Or.inr (by omega)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  dsimp only at d
  rw [show R - (i + (R - i)) = 0 by omega, Ry, Ri] at d
  have a0 : gridA X R s 0 = 0 := by
    unfold gridA
    rw [Nat.zero_mul, H.X_row]
  have skewA : gridA X R s i = -gridA X R s y := by
    unfold gridA
    rw [hi, show R - (R - y) = y by omega]
    exact H.X_skew _ _
  have skewJ : gridJ Y R s i = -gridJ Y R s y := by
    unfold gridJ
    rw [hi, show R - (R - y) = y by omega]
    exact H.Y_skew _ _
  rw [a0, skewA, skewJ] at d
  have two : (2 : HField) * (gridA X R s y * gridJ Y R s y) = 0 := by
    linear_combination d
  exact (mul_eq_zero.1 two).resolve_left two_ne_zero

/-- The joint term on a short split: a single cost `τ + σ` reads the list. -/
theorem jointTerm_short {R s γ v y τ σ : ℕ} (split : n + v = R * s + τ + σ) (b : ℤ) :
    jointTerm X Y n R s γ v y b = if τ + σ ∈ Ioc γ v then
      Y (y * s) ((R - y) * s) *
        (cycleY X (R * s) (τ + σ) b - cycleY X (R * s) (τ + σ) (b - ((R - y) * s : ℕ)))
      else 0 := by
  have only : (Ioc γ v).filter (fun u => n + (v - u) = R * s)
      = (Ioc γ v).filter (fun u => u = τ + σ) := by
    refine filter_congr fun u hu => ?_
    have := mem_Ioc.1 hu
    omega
  unfold jointTerm
  rw [only, filter_eq']
  split_ifs
  · rw [sum_singleton]
  · rw [sum_empty]

/-- **The joint term vanishes in the all-argument choice**, at every argument and start.  `choice`
is the negation of "`L ∣ R` and `J` zero off `L`". -/
theorem joint_quiet (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v τ σ κ y i : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s) (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') →
      g = 1)
    (nopost : ∀ I J, R * s + γ < I + J → I + J < R * s + κ → X I J = 0) (δκ : R * s ≤ n + κ)
    (choice : ¬(earlierGcd X R s (p / s) ∣ R ∧
      ∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0))
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (high_paid : ∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
      (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
      ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0)
    (private_paid : ∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0)
    (yR : y < R) (start : R - y + 1 ≤ i) (finish : i ≤ R - 1) :
    jointTerm X Y n R s γ v y ((i * s + τ : ℕ) : ℤ) = 0 := by
  rw [jointTerm_short split]
  split_ifs with acting
  swap
  · rfl
  by_cases J0 : Y (y * s) ((R - y) * s) = 0
  · rw [J0, zero_mul]
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have as : m / s * s = m := Nat.div_mul_cancel sm
  have ps : p / s * s = p := Nat.div_mul_cancel sp
  set L := earlierGcd X R s (p / s) with hL
  have LP : L ∣ p / s := Nat.gcd_dvd_right _ _
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos LP P0
  have : NeZero L := ⟨L0.ne'⟩
  have large : 3 * L + 1 ≤ R := by
    have h1 : L ≤ p / s := Nat.le_of_dvd P0 LP
    have h2 : p / s ≤ Q / s := Nat.le_of_dvd q0 Pq
    omega
  have RN : R * s ≤ N := by omega
  have Rm : R * s < m + p := by
    have := Nat.mul_lt_mul_of_pos_right (show R < m / s + p / s by omega) s0
    rwa [add_mul, as, ps] at this
  -- a nonzero `J` puts `n` at most at `R s`
  have nR : n ≤ R * s := by
    by_contra c
    refine J0 (H.Y_below _ _ ?_)
    have : y * s + (R - y) * s = R * s := by
      rw [← add_mul, Nat.add_sub_cancel' yR.le]
    omega
  -- the repetition of `J`
  have rep : ∀ i, 0 < i → i + L < R → (L ∣ R → ¬L ∣ i) →
      gridJ Y R s (R - (i + L)) = gridJ Y R s (R - i) := by
    intro i i0 iR off
    have key := SkewExistenceAyb.Wrapped.J_rep data LD pQ lowm mN pre mn (s := s) (R := R)
      (γ := γ) (e := e) (L := L) s0 sp NR γs nN es nR Rm
      (fun u u' lt => grid u u' (by omega)) L0 LP
      (fun y z lt ne => earlierGcd_dvd X (y + z) lt y (Nat.le_add_right _ _)
        (by rwa [Nat.add_sub_cancel_left]))
      (fun g gP all => by
        refine Nat.dvd_gcd (Finset.dvd_gcd fun y hy => ?_) gP
        obtain ⟨_, c, cR, yc, ne⟩ := mem_filter.1 hy
        exact all y (c - y) (by omega) ne)
      i i0 iR off
    unfold gridJ
    rwa [show R - (R - (i + L)) = i + L by omega, show R - (R - i) = i by omega]
  have reps : ∀ k i, 0 < i → (L ∣ R → ¬L ∣ i) → i + L * k < R →
      gridJ Y R s (R - (i + L * k)) = gridJ Y R s (R - i) := by
    intro k
    induction k with
    | zero => intro i _ _ _; rw [mul_zero, add_zero]
    | succ k ih =>
      intro i i0 off lt
      rw [Nat.mul_succ, ← add_assoc] at lt ⊢
      rw [rep (i + L * k) (by omega) lt (fun LR d => off LR
        ((Nat.dvd_add_left (dvd_mul_right L k)).1 d)), ih i i0 off (by omega)]
  have skew : ∀ d, d ≤ R → gridJ Y R s (R - d) = -gridJ Y R s d := by
    intro d dR
    unfold gridJ
    rw [H.Y_skew, Nat.sub_sub_self dR]
  set τσ := τ + σ with hτσ
  set W : ℕ → HField := fun i => cycleY X (R * s) τσ ((i * s + τ : ℕ) : ℤ) with hW
  -- the current table has the step `L` on `[1, R - 1]`
  have regsplit : RegularSplit s n ((N : ℤ) - n) v R τ σ R γ :=
    { s_pos := by exact_mod_cast s0
      v0 := by omega
      vs := by exact_mod_cast vs
      e0 := by omega
      es := by omega
      γ0 := by omega
      γs := by exact_mod_cast γs
      total := by
        have c : (N : ℤ) = (R : ℤ) * s + γ := by exact_mod_cast NR
        omega
      split := by exact_mod_cast split
      τ0 := by exact_mod_cast τ0
      τs := by exact_mod_cast τs
      σ0 := by exact_mod_cast σ0
      σs := by exact_mod_cast σs }
  have linked := current_lists_of_arrays data LD pQ lowm mN pre s0 sp aR regsplit
    (fun u u' le => grid u u' (le.trans (by
      have : (R - 1) * s + s = R * s := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      omega)))
  have sites : ∀ w ∈ earlierSites X R s, ∃ j ≤ R - 1 - m / s,
      (fun j y => if j ≤ R - 1 - m / s then score X (m / s) s j y else 0) j (m / s + j - w)
        ≠ 0 := by
    intro w hw
    obtain ⟨_, c, cR, wc, ne⟩ := mem_filter.1 hw
    have w0 : 0 < w := Nat.pos_of_ne_zero fun k => ne (by rw [k, zero_mul, H.X_row])
    have wlt : w < c := by
      refine lt_of_le_of_ne wc fun k => ne ?_
      rw [k, Nat.sub_self, zero_mul, H.X_skew, H.X_row, neg_zero]
    have ac : m / s ≤ c := by
      by_contra small
      refine ne (H.X_below _ _ ?_)
      rw [← add_mul, Nat.add_sub_cancel' wc, ← as]
      exact Nat.mul_lt_mul_of_pos_right (by omega) s0
    refine ⟨c - m / s, by omega, ?_⟩
    have jc : m / s + (c - m / s) = c := by omega
    have jW : c - m / s ≤ R - 1 - m / s := by omega
    simp only [ite_eq_left jW, score, jc]
    rw [ite_eq_left (show c - w < c by omega), Nat.sub_sub_self wc, H.X_skew]
    exact neg_ne_zero.2 ne
  -- the regular row at a high protected argument with `J ≠ 0` is the step of `W`
  have row : ∀ d, 0 < d → d + L < R → (¬L ∣ R - d ∨ d < L) → gridJ Y R s (R - d) ≠ 0 →
      ∀ i, d < i → i ≤ R - 1 → W i = W (i - d) := by
    intro d d0 dR prot Jd i di iR
    set x := R - d with hx
    have xR : x ≤ R := Nat.sub_le _ _
    have Rx : R - x = d := by omega
    have px : ¬L ∣ x ∨ R - L < x := prot.imp id fun _ => by omega
    have Lx : L < x := by omega
    obtain ⟨total, bn, cn, pb, pc, _, _, res⟩ :=
      grid_short_physical_triple (γ := γ) (y := x) (i := i) τ0 τs σ0 σs split xR (by omega) iR
    set b := i * s + τ with hb
    set c := (R + (R - x) - i) * s + σ with hc
    have bN : b ≤ N := NR ▸ bn
    have cN : c ≤ N := NR ▸ cn
    have xN : x * s ≤ N := by
      have := Nat.mul_le_mul_right s xR
      omega
    have e := grid_joint_row H γs xR NR nN total grid pb pc xN bN cN
      (protected_clean H (earlierGcd_dvd X) px) f read zero
    rw [res, high_paid x Lx xR px, private_paid b pb bN, private_paid c pc cN, add_zero,
      add_zero, add_zero] at e
    have lead : X (x * s) ((R - x) * s) *
        (cycleY Y n v (b : ℤ) - cycleY Y n v ((b : ℤ) - ((R - x) * s : ℕ))) = 0 := by
      by_cases Ld : L ∣ d
      swap
      · have A : gridA X R s x * gridJ Y R s x = 0 :=
          disjoint_of_nopost data LD pQ lowm mN pre sp aR RP γs es NR nN grid coarsest nopost δκ
            (by omega) (by omega) px (by rw [Rx]; exact Or.inl Ld)
        have : gridA X R s x = 0 := (mul_eq_zero.1 A).resolve_right Jd
        unfold gridA at this
        rw [this, zero_mul]
      have r := grid_current_short_L_reads (L₀ := L) (y := x) (i := i) (R := R) linked
        (earlierSites X R s) sites hL xR (by omega) iR
      dsimp only at r
      rw [← hb] at r
      rw [r.1, r.2, Rx, (ZMod.natCast_eq_zero_iff d L).2 Ld, sub_zero, sub_self, mul_zero]
    rw [lead, zero_add, jointTerm_short split, ite_eq_left acting] at e
    have shifted : (b : ℤ) - ((R - x) * s : ℕ) = (((i - d) * s + τ : ℕ) : ℤ) := by
      rw [hb, Rx]
      push_cast [Nat.cast_sub di.le]
      ring
    rw [shifted] at e
    change gridJ Y R s x * (W i - W (i - d)) = 0 at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left Jd)
  -- the two high protected lifts
  obtain ⟨k, k0, kL, koff, Jk⟩ : ∃ k, 0 < k ∧ k ≤ L ∧ ¬L ∣ R - k ∧ gridJ Y R s (R - k) ≠ 0 := by
    have reduce : ∀ d, 0 < d → d < R → (L ∣ R → ¬L ∣ d) →
        ∃ r, 0 < r ∧ r ≤ L ∧ L ∣ d - r ∧ r ≤ d ∧ (L ∣ R → ¬L ∣ r) ∧
          gridJ Y R s (R - r) = gridJ Y R s (R - d) := by
      intro d d0 dR off
      set r := (d - 1) % L + 1 with hr
      have split' : r + L * ((d - 1) / L) = d := by
        have := Nat.mod_add_div (d - 1) L
        omega
      have rL : r ≤ L := Nat.mod_lt _ L0
      have diff : L ∣ d - r := ⟨(d - 1) / L, by omega⟩
      have off' : L ∣ R → ¬L ∣ r := fun LR c => off LR (by
        rw [← split']
        exact dvd_add c (dvd_mul_right L _))
      refine ⟨r, by omega, rL, diff, by omega, off', ?_⟩
      have := reps ((d - 1) / L) r (by omega) off' (by omega)
      rwa [split', eq_comm] at this
    by_cases LR : L ∣ R
    · have ex : ∃ z, 0 < z ∧ z < R ∧ ¬L ∣ z ∧ gridJ Y R s z ≠ 0 := by
        by_contra c
        exact choice ⟨LR, fun z z0 zR nz => by_contra fun ne => c ⟨z, z0, zR, nz, ne⟩⟩
      obtain ⟨z, z0, zR, nz, Jz⟩ := ex
      have nd : ¬L ∣ R - z := fun d => nz (by
        have := Nat.dvd_sub LR d
        rwa [Nat.sub_sub_self zR.le] at this)
      obtain ⟨r, r0, rL, _, _, off, Jr⟩ := reduce (R - z) (by omega) (by omega) (fun _ => nd)
      rw [Nat.sub_sub_self zR.le] at Jr
      refine ⟨r, r0, rL, fun d => off LR ?_, Jr ▸ Jz⟩
      have := Nat.dvd_sub LR d
      rwa [Nat.sub_sub_self (show r ≤ R by omega)] at this
    have y0 : 0 < y := by omega
    have Jy : gridJ Y R s (R - (R - y)) ≠ 0 := by
      rw [Nat.sub_sub_self yR.le]
      exact J0
    obtain ⟨r, r0, rL, _, _, _, Jr⟩ := reduce (R - y) (by omega) (by omega)
      (fun c => absurd c LR)
    by_cases nr : L ∣ R - r
    swap
    · exact ⟨r, r0, rL, nr, Jr ▸ Jy⟩
    -- the end levels at the distances `R mod L` and `L` are opposite
    have nRL : ¬L ∣ R - L := fun c => LR (by
      have := dvd_add c (dvd_refl L)
      rwa [Nat.sub_add_cancel (by omega : L ≤ R)] at this)
    refine ⟨L, L0, le_rfl, nRL, ?_⟩
    have mult : L ∣ R - r - L := Nat.dvd_sub nr (dvd_refl L)
    have rlt : r < L := lt_of_le_of_ne rL fun c => nRL (c ▸ nr)
    obtain ⟨j, hj⟩ := mult
    have far := reps j L L0 (fun c => absurd c LR) (by omega)
    rw [show L + L * j = R - r by omega, skew (R - r) (by omega)] at far
    rw [← far, Ne, neg_eq_zero, Jr]
    exact Jy
  have Jk' : gridJ Y R s (R - (k + L)) ≠ 0 := by
    rw [rep k k0 (by omega) (fun LR c => koff (Nat.dvd_sub LR c))]
    exact Jk
  have klt : k < L ∨ ¬L ∣ R - k := Or.inr koff
  have one : ∀ i, k < i → i ≤ R - 1 → W i = W (i - k) :=
    row k k0 (by omega) (Or.inl koff) Jk
  have two : ∀ i, k + L < i → i ≤ R - 1 → W i = W (i - (k + L)) := by
    refine row (k + L) (by omega) (by omega) (Or.inl fun c => koff ?_) Jk'
    have := dvd_add c (dvd_refl L)
    rwa [show R - (k + L) + L = R - k by omega] at this
  have mid : ∀ i, k < i → i + L ≤ R - 1 → W (i + L) = W i := by
    intro i ki iR
    rw [two (i + L) (by omega) iR, show i + L - (k + L) = i - k by omega,
      ← one i ki (by omega)]
  have period : ∀ i, 0 < i → i + L ≤ R - 1 → W (i + L) = W i := by
    intro i i0 iR
    by_cases ki : k < i
    · exact mid i ki iR
    have a := one (i + k) (by omega) (by omega)
    have b := mid (i + k) (by omega) (by omega)
    have c := one (i + L + k) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at a c
    rw [← c, show i + L + k = i + k + L by omega, b, a]
  have periods : ∀ j i, 0 < i → i + L * j ≤ R - 1 → W (i + L * j) = W i := by
    intro j
    induction j with
    | zero => intro i _ _; rw [mul_zero, add_zero]
    | succ j ih =>
      intro i i0 le
      rw [Nat.mul_succ, ← add_assoc] at le ⊢
      rw [period (i + L * j) (by omega) le, ih i i0 (by omega)]
  -- every distance reduces to a high protected argument
  set d := R - y with hd
  have main : W i = W (i - d) := by
    by_cases Ld : L ∣ d
    · obtain ⟨j, hj⟩ := Ld
      have := periods j (i - d) (by omega) (by omega)
      rwa [← hj, Nat.sub_add_cancel (by omega : d ≤ i)] at this
    set r := d % L with hr
    have split' : r + L * (d / L) = d := Nat.mod_add_div d L
    have r0 : 0 < r := Nat.pos_of_ne_zero fun c => Ld (Nat.dvd_of_mod_eq_zero c)
    have rL : r < L := Nat.mod_lt _ L0
    have off : L ∣ R → ¬L ∣ r := fun _ c => absurd (Nat.le_of_dvd r0 c) (by omega)
    have Jr : gridJ Y R s (R - r) ≠ 0 := by
      have := reps (d / L) r r0 off (by omega)
      rw [split'] at this
      rw [← this, hd, Nat.sub_sub_self yR.le]
      exact J0
    rw [row r r0 (by omega) (Or.inr rL) Jr i (by omega) finish]
    have := periods (d / L) (i - d) (by omega) (by omega)
    rwa [show i - d + L * (d / L) = i - r by omega] at this
  have shifted : (((i * s + τ : ℕ) : ℤ)) - ((R - y) * s : ℕ) = (((i - d) * s + τ : ℕ) : ℤ) := by
    rw [← hd]
    push_cast [Nat.cast_sub (show d ≤ i by omega)]
    ring
  rw [shifted]
  change _ * (W i - W (i - d)) = 0
  rw [main, sub_self, mul_zero]

/-- **`eq:short-older` in the all-argument choice**, with no hypothesis on the joint term. -/
theorem short_older_all (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v τ σ κ y i : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s) (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') →
      g = 1)
    (nopost : ∀ I J, R * s + γ < I + J → I + J < R * s + κ → X I J = 0) (δκ : R * s ≤ n + κ)
    (choice : ¬(earlierGcd X R s (p / s) ∣ R ∧
      ∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0))
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (high_paid : ∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
      (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
      ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0)
    (private_paid : ∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0)
    (yR : y < R) (start : R - y + 1 ≤ i) (finish : i ≤ R - 1) :
    olderTerm X Y n v s τ (m / s) R y i
      + X (y * s) ((R - y) * s)
        * (table Y n v s τ 0 i - table Y n v s τ 0 ((i : ℤ) + y - R))
      + cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s) = 0 := by
  have sm : s ∣ m := sp.trans LD.p_dvd
  exact short_older (arrayFacts data pre) γs (Nat.div_mul_cancel sm) aR.le yR NR nN τ0 τs σ0 σs
    split start finish grid f read zero
    (joint_quiet data LD pQ lowm mN pre mn sp aR RP γs es vs NR nN τ0 τs σ0 σs split grid
      coarsest nopost δκ choice f read zero high_paid private_paid yR start finish) private_paid

/-- **The same with the charges paid by the high protected window**, at the grades it reaches.
`D ≠ s` gives its prepared rows. -/
theorem short_older_all_window (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N)
    (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v τ σ κ κH y i : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (large : 5 ≤ R) (γs : γ < s) (es : e < s) (γκ : γ < κH)
    (κs : κH < s) (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s) (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') →
      g = 1)
    (nopost : ∀ I J, R * s + γ < I + J → I + J < R * s + κ → X I J = 0) (δκ : R * s ≤ n + κ)
    (Ds : D ≠ s)
    (choice : ¬(earlierGcd X R s (p / s) ∣ R ∧
      ∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0))
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κH)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κH).Nonempty)
    (f : ℕ → ZMod s → HField)
    (read : OffJoint Y N n R e
      (max v (κH + countedGcd X N R s (earlierGcd X R s (p / s)) κH - 1)) f)
    (zero : ZeroCompleted n R f)
    (vg : v < κH + countedGcd X N R s (earlierGcd X R s (p / s)) κH)
    (yR : y < R) (start : R - y + 1 ≤ i) (finish : i ≤ R - 1) :
    olderTerm X Y n v s τ (m / s) R y i
      + X (y * s) ((R - y) * s)
        * (table Y n v s τ 0 i - table Y n v s τ 0 ((i : ℤ) + y - R))
      + cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s) = 0 := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have two := two_le_lag pair data pre (s := s) (fun u u' le => grid u u' (NR ▸ le)) Ds
  obtain ⟨_, _, _, sum_le, _⟩ := counted_gcd_facts (arrayFacts data pre) κs ne
  have rows : ∀ I J, ¬s ∣ I → I < s + κH → R * s + γ < I + J →
      I + J < R * s + (κH + countedGcd X N R s (earlierGcd X R s (p / s)) κH) → X I J = 0 :=
    fun I J _ Il _ _ => rows_below_lag pair data pre I (by omega) J
  have paid := window_high_all data LD pQ lowm mN pre sp aR large γs es γκ κs NR nN grid first ne
    rows f (fun j jv => read j (lt_of_lt_of_le jv (le_max_right _ _))) zero v vg
  exact short_older_all data LD pQ lowm mN pre mn sp aR RP γs es (by omega) NR nN τ0 τs σ0 σs
    split grid coarsest nopost δκ choice f (fun j jv => read j (lt_of_lt_of_le jv (le_max_left _ _)))
    zero paid.1 paid.2 yR start finish

end SkewExistenceAyb.History
