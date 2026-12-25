/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowMixedReference
import SkewExistenceAyb.Wrapped.JList

/-!
# `app:cutoffs`: the hypotheses of the high protected cycle from the genuine list

`J_y = Y_{ys,(R-y)s}`.  In the triple `eq:short-group` at total `2 R s`, a direct post of a grid leg
at cost `u > γ` multiplies an entry of `Y` at total `R s - u`, which is a mixed value `U` at an
earlier grade.  That value is zero on the whole grid: `U` is constant there and `U_R` is a negative
pad.  So the posts need not vanish.  With the first distance `w < L` at which `J` acts, the pivot on
the first grid row and the repetition of `J`, this gives `ShortGroup` and then the constancy of `U`.
-/

namespace SkewExistenceAyb.History

open Finset

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- A grid leg without earlier direct terms is its term at the score `R`, if every direct post
multiplies zero. -/
theorem legTerm_dead {R s γ x b c : ℕ} (γs : γ < s) (xR : x ≤ R)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (lower : ∀ l < R, x ≤ l → X (x * s) ((l - x) * s) = 0)
    (bR : (R - x) * s ≤ b) (cR : (R - x) * s ≤ c)
    (dead_b : ∀ q ≤ b, R * s + γ < x * s + q → Y (b - q) c = 0)
    (dead_c : ∀ q ≤ c, R * s + γ < x * s + q → Y (c - q) b = 0) :
    legTerm X Y (x * s) b c
      = gridA X R s x * (Y (b - (R - x) * s) c + Y (c - (R - x) * s) b) := by
  have part : ∀ (g : ℕ → HField) (d : ℕ), (R - x) * s ≤ d →
      (∀ q ≤ d, R * s + γ < x * s + q → g q = 0) →
      ∑ q ∈ range (d + 1), X (x * s) q * g q = gridA X R s x * g ((R - x) * s) := by
    intro g d Rd dead
    have e : ∑ q ∈ range (d + 1), X (x * s) q * g q
        = ∑ q ∈ range (d + 1), (if x * s + q ≤ R * s + γ then X (x * s) q * g q else 0) := by
      refine sum_congr rfl fun q hq => ?_
      have qd := mem_range.1 hq
      split_ifs with le
      · rfl
      · rw [dead q (by omega) (by omega), mul_zero]
    rw [e, direct_single γs xR grid lower g d, ite_eq_left Rd, gridA]
  unfold legTerm
  rw [part (fun q => Y (b - q) c) b bR dead_b, part (fun q => Y (c - q) b) c cR dead_c, mul_add]

/-- **`eq:short-group`** from the three legs collapsed to the score `R`. -/
theorem grid_triple_of_legs (H : ArrayFacts N m n (ent h.xM) X Y) {R s i j : ℕ}
    (ij : i + j ≤ R) (RN : R * s ≤ N)
    (c₁ : legTerm X Y ((R - i) * s) ((R - j) * s) ((i + j) * s)
      = gridA X R s (R - i) * (Y ((R - j) * s - (R - (R - i)) * s) ((i + j) * s)
          + Y ((i + j) * s - (R - (R - i)) * s) ((R - j) * s)))
    (c₂ : legTerm X Y ((R - j) * s) ((i + j) * s) ((R - i) * s)
      = gridA X R s (R - j) * (Y ((i + j) * s - (R - (R - j)) * s) ((R - i) * s)
          + Y ((R - i) * s - (R - (R - j)) * s) ((i + j) * s)))
    (c₃ : legTerm X Y ((i + j) * s) ((R - i) * s) ((R - j) * s)
      = gridA X R s (i + j) * (Y ((R - i) * s - (R - (i + j)) * s) ((R - j) * s)
          + Y ((R - j) * s - (R - (i + j)) * s) ((R - i) * s))) :
    let a := fun k => gridA X R s (R - k)
    let b := fun k => gridJ Y R s (R - k)
    (a i + a j) * b (i + j) + (b i + b j) * a (i + j) = a i * b j + a j * b i := by
  intro a b
  have le : ∀ k, k ≤ R → k * s ≤ N := fun k kR => (Nat.mul_le_mul_right s kR).trans RN
  have sub : ∀ p q : ℕ, q ≤ p → p * s - q * s = (p - q) * s := fun p q _ =>
    (Nat.sub_mul p q s).symm
  have e := legTerm_sum H (a := (R - i) * s) (b := (R - j) * s) (c := (i + j) * s)
    (le _ (by omega)) (le _ (by omega)) (le _ ij)
  have r₁ : R - (R - i) = i := by omega
  have r₂ : R - (R - j) = j := by omega
  have r₃ : R - (i + j) = R - i - j := by omega
  rw [c₁, c₂, c₃,
    r₁, r₂, r₃, sub _ _ (show i ≤ R - j by omega), sub _ _ (show i ≤ i + j by omega),
    sub _ _ (show j ≤ i + j by omega), sub _ _ (show j ≤ R - i by omega),
    sub _ _ (show R - i - j ≤ R - i by omega), sub _ _ (show R - i - j ≤ R - j by omega),
    show i + j - i = j by omega, show i + j - j = i by omega,
    show R - i - (R - i - j) = j by omega, show R - j - (R - i - j) = i by omega,
    show R - j - i = R - i - j by omega] at e
  have skewJ : ∀ k, k ≤ R → Y (k * s) ((R - k) * s) = -b k := fun k kR => by
    change _ = -gridJ Y R s (R - k)
    rw [H.Y_skew, gridJ, show R - (R - k) = k by omega]
  have e1 : Y ((R - i - j) * s) ((i + j) * s) = b (i + j) := by
    change _ = gridJ Y R s (R - (i + j))
    rw [gridJ, r₃, show R - (R - i - j) = i + j by omega]
  have e2 : Y (j * s) ((R - j) * s) = -b j := skewJ j (by omega)
  have e3 : Y (i * s) ((R - i) * s) = -b i := skewJ i (by omega)
  have A3 : gridA X R s (i + j) = -a (i + j) := by
    change _ = -gridA X R s (R - (i + j))
    unfold gridA
    rw [H.X_skew, show R - (R - (i + j)) = i + j by omega]
  have A1 : gridA X R s (R - i) = a i := rfl
  have A2 : gridA X R s (R - j) = a j := rfl
  rw [A1, A2, A3] at e
  simp only [e1, e2, e3] at e
  linear_combination e

/-- **The earlier mixed values vanish on the grid.**  At a grade `v` with `n + v < R s` and paid
charges, `U` is constant on `[1, R]` by the pivot, and `U_R` is a negative pad. -/
theorem current_table_zero (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e v : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (WP : R - 1 - m / s < p / s)
    (large : 3 * earlierGcd X R s (p / s) + 1 ≤ R)
    (γs : γ < s) (es : e < s) (NR : N = R * s + γ) (nN : n + e = N)
    (early : n + v < R * s) (regular : ¬s ∣ n + v)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pivot : gridA X R s (R - 1) ≠ 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (grid_paid : ∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
      (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
      ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0)
    (private_paid : ∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0) :
    ∀ y, 0 < y → y ≤ R → cycleY Y n v ((y * s : ℕ) : ℤ) = 0 := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  have P0 := (leadScore_facts data LD pQ lowm mN s0 sp).1
  set L := earlierGcd X R s (p / s) with hL
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) P0
  have RN : R * s ≤ N := by omega
  have vs : v < s := by omega
  have W0 : ∀ y, y * s ≤ n + v → cycleY X n v ((y * s : ℕ) : ℤ) = 0 := by
    intro y le
    unfold cycleY atZ
    rw [ite_eq_left (show 0 ≤ ((y * s : ℕ) : ℤ) ∧ 0 ≤ (n : ℤ) + v - ((y * s : ℕ) : ℤ) by omega),
      Int.toNat_natCast, show ((n : ℤ) + v - ((y * s : ℕ) : ℤ)).toNat = n + v - y * s by omega]
    by_contra ne
    obtain ⟨_, d⟩ := grid _ _ (by omega) ne
    exact regular (by
      have := dvd_add (dvd_mul_left s y) d
      rwa [Nat.add_sub_cancel' le] at this)
  have W : ∀ y, cycleY X n v ((y * s : ℕ) : ℤ) = 0 := by
    intro y
    by_cases le : y * s ≤ n + v
    · exact W0 y le
    unfold cycleY atZ
    rw [ite_eq_right (by omega)]
  have UR : cycleY Y n v ((R * s : ℕ) : ℤ) = 0 := by
    unfold cycleY atZ
    rw [ite_eq_right (by omega)]
  have generate : AddSubgroup.closure {d : ZMod L | ∃ y, L < y ∧ y < R ∧ (¬L ∣ y ∨ R - L < y) ∧
      gridA X R s y ≠ 0 ∧ d = ((R - y : ℕ) : ZMod L)} = ⊤ := by
    rcases eq_or_ne L 1 with one | ne1
    · have : Subsingleton (ZMod L) := by rw [one]; infer_instance
      exact Subsingleton.elim _ _
    refine top_le_iff.1 fun z _ => ?_
    have mem : (1 : ZMod L) ∈ AddSubgroup.closure {d : ZMod L | ∃ y, L < y ∧ y < R ∧
        (¬L ∣ y ∨ R - L < y) ∧ gridA X R s y ≠ 0 ∧ d = ((R - y : ℕ) : ZMod L)} :=
      AddSubgroup.subset_closure ⟨R - 1, by omega, by omega, Or.inr (by omega), pivot, by
        rw [show R - (R - 1) = 1 by omega, Nat.cast_one]⟩
    have : NeZero L := ⟨L0.ne'⟩
    have := AddSubgroup.nsmul_mem _ mem z.val
    rwa [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at this
  have const := high_choice_alone L0 large (A := gridA X R s) (J := 0)
    (U := fun y => cycleY Y n v ((y * s : ℕ) : ℤ)) (W := 0)
    (fun x y z Lx xR Ly yR z0 zR sum px py => by
      have x0 : 0 < x := by omega
      have y0 : 0 < y := by omega
      have zs : z * s + s ≤ R * s := by
        have := Nat.mul_le_mul_right s (show z + 1 ≤ R by omega)
        rwa [Nat.succ_mul] at this
      have z1 : s ≤ z * s := Nat.le_mul_of_pos_left s z0
      have zk : z * s ≤ n + v := by
        have : 2 * s ≤ R * s := Nat.mul_le_mul_right s (by omega)
        by_contra c
        have h1 : R * s < z * s + s := by omega
        omega
      have priv : ¬s ∣ n + v - z * s := fun d => regular (by
        have := dvd_add d (dvd_mul_left s z)
        rwa [Nat.sub_add_cancel zk] at this)
      have key := mixed_short (v := v) H γs es vs NR nN regular grid xR yR z0 zR sum
        (protected_clean H (earlierGcd_dvd X) px) (protected_clean H (earlierGcd_dvd X) py)
        f read zero (grid_paid x Lx xR px 0) (grid_paid y Ly yR py _)
        (private_paid _ priv (by omega) 0)
      dsimp only at key
      rw [W x, W y, W z] at key
      simp only [sub_self, mul_zero, add_zero] at key
      simpa only [gridA, Pi.zero_apply, zero_mul, add_zero] using key)
    (fun _ _ _ _ _ => rfl)
    (current_mixed_step data LD pQ lowm mN pre sp aR WP es vs NR nN regular grid)
    generate
  intro y y0 yR
  exact (const y y0 yR).trans UR

/-- **`ShortGroup` from the genuine list**, at the first distance `w < L` where `J` acts. -/
theorem shortGroup_of_first (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pivot : gridA X R s (R - 1) ≠ 0)
    (acting : ∃ j, 0 < j ∧ j < earlierGcd X R s (p / s) ∧ gridJ Y R s (R - j) ≠ 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e (R * s - n) f)
    (zero : ZeroCompleted n R f)
    (paid : ∀ v, n + v < R * s →
      (∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
        (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
        ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0) ∧
      (∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0)) :
    ∃ w, ShortGroup (earlierGcd X R s (p / s)) R w
      (fun k => gridA X R s (R - k)) (fun k => gridJ Y R s (R - k)) := by
  classical
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have as : m / s * s = m := Nat.div_mul_cancel sm
  have ps : p / s * s = p := Nat.div_mul_cancel sp
  set L := earlierGcd X R s (p / s) with hL
  have LP : L ∣ p / s := Nat.gcd_dvd_right _ _
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos LP P0
  have large : 3 * L + 1 ≤ R := by
    have h1 : L ≤ p / s := Nat.le_of_dvd P0 LP
    have h2 : p / s ≤ Q / s := Nat.le_of_dvd q0 Pq
    omega
  have RN : R * s ≤ N := by omega
  have Rm : R * s < m + p := by
    have := Nat.mul_lt_mul_of_pos_right (show R < m / s + p / s by omega) s0
    rwa [add_mul, as, ps] at this
  -- the first acting distance
  have ex : ∃ j, 0 < j ∧ gridJ Y R s (R - j) ≠ 0 :=
    let ⟨j, j0, _, ne⟩ := acting
    ⟨j, j0, ne⟩
  set w := Nat.find ex with hw
  have wspec := Nat.find_spec ex
  rw [← hw] at wspec
  have wL : w < L := by
    obtain ⟨j, j0, jL, ne⟩ := acting
    exact (Nat.find_min' ex ⟨j0, ne⟩).trans_lt jL
  have first : ∀ i, 0 < i → i < w → gridJ Y R s (R - i) = 0 := by
    intro i i0 iw
    by_contra ne
    exact Nat.find_min ex iw ⟨i0, ne⟩
  -- a nonzero `J` sits on or above the diagonal of `Y`
  have nR : n ≤ R * s := by
    by_contra c
    refine wspec.2 ?_
    unfold gridJ
    refine H.Y_below _ _ ?_
    have : (R - w) * s + (R - (R - w)) * s = R * s := by
      rw [← add_mul]
      congr 1
      omega
    omega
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
  -- the direct posts of the grid legs multiply zero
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
    have pay := paid v early
    have U := current_table_zero data LD pQ lowm mN pre (v := v) sp aR (by omega) large γs es NR nN
      early regular grid pivot f (fun j jv => read j (by omega)) zero pay.1 pay.2 z z0 zR
    unfold cycleY atZ at U
    have mate : (n : ℤ) + v - ((z * s : ℕ) : ℤ) = ((b - q : ℕ) : ℤ) := by omega
    rw [mate, ite_eq_left (show 0 ≤ ((z * s : ℕ) : ℤ) ∧ 0 ≤ ((b - q : ℕ) : ℤ) by omega),
      Int.toNat_natCast, Int.toNat_natCast] at U
    rw [H.Y_skew, U, neg_zero]
  have mul : ∀ k k' : ℕ, k ≤ k' → k * s ≤ k' * s := fun k k' le => Nat.mul_le_mul_right s le
  have leg : ∀ x y z : ℕ, x ≤ R → (¬L ∣ x ∨ R - L < x) → 0 < y → y ≤ R → 0 < z → z ≤ R →
      R - x ≤ y → R - x ≤ z → x + y + z = 2 * R →
      legTerm X Y (x * s) (y * s) (z * s)
        = gridA X R s x * (Y (y * s - (R - x) * s) (z * s) + Y (z * s - (R - x) * s) (y * s)) := by
    intro x y z xR px y0 yR z0 zR ry rz sum
    have tot : x * s + y * s + z * s = 2 * (R * s) := by
      rw [← add_mul, ← add_mul, sum, mul_assoc]
    exact legTerm_dead γs xR grid (protected_clean H (earlierGcd_dvd X) px) (mul _ _ ry)
      (mul _ _ rz) (vanish x (y * s) z z0 zR tot)
      (vanish x (z * s) y y0 yR (by omega))
  have triple : ∀ i j, 0 < i → 0 < j → i + j ≤ R →
      (¬L ∣ R - i ∨ R - L < R - i) → (¬L ∣ R - j ∨ R - L < R - j) →
      (¬L ∣ i + j ∨ R - L < i + j) →
      let a := fun k => gridA X R s (R - k)
      let b := fun k => gridJ Y R s (R - k)
      (a i + a j) * b (i + j) + (b i + b j) * a (i + j) = a i * b j + a j * b i := by
    intro i j i0 j0 ij p₁ p₂ p₃
    exact grid_triple_of_legs H ij RN
      (leg (R - i) (R - j) (i + j) (by omega) p₁ (by omega) (by omega) (by omega) ij (by omega)
        (by omega) (by omega))
      (leg (R - j) (i + j) (R - i) (by omega) p₂ (by omega) ij (by omega) (by omega) (by omega)
        (by omega) (by omega))
      (leg (i + j) (R - i) (R - j) ij p₃ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
  have prot : ∀ i, 0 < i → i < R → (¬L ∣ R - i ∨ i < L) → ¬L ∣ R - i ∨ R - L < R - i := by
    intro i i0 iR hi
    exact hi.imp id fun _ => by omega
  refine ⟨w,
    { large := large, w_pos := wspec.1, w_lt := wL, b_w := wspec.2, first := first
      a_one := pivot
      group := fun i j i0 j0 ij hi hj hij =>
        triple i j i0 j0 ij.le (prot i i0 (by omega) hi) (prot j j0 (by omega) hj) hij
      disjoint := fun i i0 iR hi hi' => ?_
      skew := fun i i0 iR => ?_
      rep := rep }⟩
  · have d := triple i (R - i) i0 (by omega) (by omega) (prot i i0 iR hi)
      (by rwa [show R - (R - i) = i by omega])
      (by rw [show i + (R - i) = R by omega]; exact Or.inr (by omega))
    dsimp only at d
    simp only [show i + (R - i) = R by omega, Nat.sub_self] at d
    have a0 : gridA X R s 0 = 0 := by
      unfold gridA
      rw [Nat.zero_mul, H.X_row]
    have skewA : gridA X R s (R - (R - i)) = -gridA X R s (R - i) := by
      unfold gridA
      rw [Nat.sub_sub_self iR.le]
      exact H.X_skew _ _
    have skewJ : gridJ Y R s (R - (R - i)) = -gridJ Y R s (R - i) := by
      unfold gridJ
      rw [Nat.sub_sub_self iR.le]
      exact H.Y_skew _ _
    rw [a0, skewA, skewJ] at d
    have two : (2 : HField) * (gridA X R s (R - i) * gridJ Y R s (R - i)) = 0 := by
      linear_combination d
    exact (mul_eq_zero.1 two).resolve_left two_ne_zero
  · change gridJ Y R s (R - (R - i)) = -gridJ Y R s (R - i)
    unfold gridJ
    rw [Nat.sub_sub_self iR.le]
    exact H.Y_skew _ _

/-- **The reference level of `U` in the acting case**, with `ShortGroup` derived. -/
theorem current_table_constant_acting (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N)
    (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (regular : ¬s ∣ n + v)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pivot : gridA X R s (R - 1) ≠ 0)
    (acting : ∃ j, 0 < j ∧ j < earlierGcd X R s (p / s) ∧ gridJ Y R s (R - j) ≠ 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e (max v (R * s - n)) f)
    (zero : ZeroCompleted n R f)
    (paid : ∀ v, n + v < R * s →
      (∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
        (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
        ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0) ∧
      (∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0))
    (grid_paid : ∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
      (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
      ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0)
    (private_paid : ∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0) :
    ∀ y, 0 < y → y ≤ R →
      cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ) := by
  obtain ⟨w, group⟩ := shortGroup_of_first data LD pQ lowm mN pre mn sp aR RP γs es NR nN grid
    pivot acting f (fun j jv => read j (lt_of_lt_of_le jv (le_max_right _ _))) zero paid
  exact current_table_constant_joint data LD pQ lowm mN pre sp aR (by omega) γs es vs NR nN
    regular grid group f (fun j jv => read j (lt_of_lt_of_le jv (le_max_left _ _))) zero
    grid_paid private_paid

end SkewExistenceAyb.History
