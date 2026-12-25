/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowMixedBelow
import SkewExistenceAyb.History.MixedArrays
import SkewExistenceAyb.History.GroupTriple

/-!
# `subsec:lag-row`: `eq:short-mixed` at general arguments, with the simultaneous list

`U_i = Y_{is,k-is}` and `W_i = X_{is,k-is}` are actual array entries at the total `k = n + v`,
`s ∤ k`, zero on the pads.  At two arguments with no earlier direct incidence whose three
completed charges are paid, the terminal test is

`A_x (U_y - U_z) + A_y (U_x - U_z) + J_x (W_y - W_z) + J_y (W_x - W_z) = 0`,  `z = x + y - R`.

The joint entries `J` are read on the arrays; no cycle value is given to a simultaneous site.
-/

namespace SkewExistenceAyb.History

open Finset

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- **`eq:short-mixed` on the arrays.** -/
theorem mixed_short (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e v x y z : ℕ} [NeZero s] (γs : γ < s) (es : e < s) (vs : v < s)
    (NR : N = R * s + γ) (nN : n + e = N) (regular : ¬s ∣ n + v)
    (grid : ∀ a a', a + a' ≤ R * s + γ → X a a' ≠ 0 → s ∣ a ∧ s ∣ a')
    (xR : x ≤ R) (yR : y ≤ R) (z0 : 0 < z) (zR : z < R) (sum : x + y = R + z)
    (lowerx : ∀ l < R, x ≤ l → X (x * s) ((l - x) * s) = 0)
    (lowery : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (paid_x : cycleCharge (postCoeff X R s) f γ v (x * s) 0 = 0)
    (paid_y : cycleCharge (postCoeff X R s) f γ v (y * s) ((n : ZMod s) + v) = 0)
    (paid_z : cycleCharge (postCoeff X R s) f γ v (n + v - z * s) 0 = 0) :
    let A := fun i => X (i * s) ((R - i) * s)
    let J := fun i => Y (i * s) ((R - i) * s)
    let U := fun i => cycleY Y n v ((i * s : ℕ) : ℤ)
    let W := fun i => cycleY X n v ((i * s : ℕ) : ℤ)
    A x * (U y - U z) + A y * (U x - U z) + J x * (W y - W z) + J y * (W x - W z) = 0 := by
  intro A J U W
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have RN : R * s ≤ N := by omega
  have x0 : 0 < x := by omega
  have y0 : 0 < y := by omega
  have xs : s ≤ x * s := Nat.le_mul_of_pos_left s x0
  have ys : s ≤ y * s := Nat.le_mul_of_pos_left s y0
  have zs : s ≤ z * s := Nat.le_mul_of_pos_left s z0
  have xN : x * s ≤ N := (Nat.mul_le_mul_right s xR).trans RN
  have yN : y * s ≤ N := (Nat.mul_le_mul_right s yR).trans RN
  have zN : z * s + s ≤ R * s := by
    have := Nat.mul_le_mul_right s (show z + 1 ≤ R by omega)
    rwa [Nat.succ_mul] at this
  -- the third exponent
  set c := n + v - z * s with hc
  have total : z * s + c = n + v := by omega
  have cN : c ≤ N := by omega
  have priv : ¬s ∣ c := fun d => regular (total ▸ dvd_add (dvd_mul_left s z) d)
  have key := mixed_terminal (v := v) (c := c) H γs xR yR sum total grid priv xN yN cN
    lowerx lowery
  dsimp only at key
  have whole : x * s + y * s = R * s + z * s := by rw [← add_mul, ← add_mul, sum]
  have res : ∀ i : ℕ, (((i * s : ℕ) : ℤ) : ZMod s) = 0 := fun i => by simp
  have cres : ((c : ℤ) : ZMod s) = (n : ZMod s) + v := by
    have t := congrArg (Nat.cast : ℕ → ZMod s) total
    push_cast [ZMod.natCast_self] at t ⊢
    linear_combination t
  have cz : (c : ℤ) = (n : ℤ) + v - ((z * s : ℕ) : ℤ) := by omega
  have whole' := congrArg (Nat.cast : ℕ → ℤ) whole
  rw [Nat.cast_add, Nat.cast_add] at whole'
  -- the three shifted readings
  have shift_x : ∀ w : ℕ, ((y * s : ℕ) : ℤ) + (x * s : ℕ) - R * s - w
      = ((z * s : ℕ) : ℤ) - w := fun w => by
    push_cast at whole' ⊢
    linear_combination whole'
  have shift_y : ∀ w : ℕ, (c : ℤ) + (y * s : ℕ) - R * s - w
      = (n : ℤ) + v - (x * s : ℕ) - w := fun w => by
    push_cast at whole' cz ⊢
    linear_combination cz + whole'
  have shift_z : ∀ w : ℕ, ((x * s : ℕ) : ℤ) + (c : ℕ) - R * s - w
      = (n : ℤ) + v - (y * s : ℕ) - w := fun w => by
    push_cast at whole' cz ⊢
    linear_combination cz + whole'
  by_cases acting : ∃ u ∈ Ioc γ v, n + (v - u) = R * s
  swap
  · -- no cost reads the simultaneous grade
    have plain : ∀ I b : ℕ, b ≤ N → (∀ w ∈ Ioc γ v,
          min 0 (((v - w : ℕ) : ℤ) - e) ≤ (b : ℤ) + I - R * s - w ∧
            (b : ℤ) + I - R * s - w ≤ max (N : ℤ) (n + (v - w : ℕ))) →
        charge X Y n R s γ v I b = cycleCharge (postCoeff X R s) f γ v I ((b : ℤ) : ZMod s) := by
      intro I b bN bounds
      refine grid_charge_of_paired_reads (X := X) f (b : ℤ) fun w hw => ?_
      have wm := mem_Ioc.1 hw
      have nj : n + (v - w) ≠ R * s := fun j => acting ⟨w, hw, j⟩
      have first := read (v - w) (by omega) (b : ℤ) (by omega) (by omega) (Or.inr nj)
      have other := read (v - w) (by omega) _ (bounds w hw).1 (bounds w hw).2 (Or.inr nj)
      have cast : (((b : ℤ) + I - R * s - w : ℤ) : ZMod s) = ((b : ℤ) : ZMod s) + I - w := by simp
      rw [first, other, cast, sub_self, sub_self]
    have e₁ := plain (x * s) (y * s) yN fun w hw => by
      have := mem_Ioc.1 hw
      rw [shift_x]; omega
    have e₂ := plain (y * s) c cN fun w hw => by
      have := mem_Ioc.1 hw
      rw [shift_y]; omega
    have e₃ := plain c (x * s) xN fun w hw => by
      have := mem_Ioc.1 hw
      rw [shift_z]; omega
    rw [res, paid_x] at e₁
    rw [cres, paid_y] at e₂
    rw [res, paid_z] at e₃
    rw [e₁, e₂, e₃, add_zero, add_zero, add_zero] at key
    -- the joint term is zero: either `J` or `W` vanishes
    have silent : ∀ i j : ℕ, i ≤ R → j ≤ R → J i * W j = 0 := by
      intro i j iR jR
      by_cases big : R * s < n
      · have : J i = 0 := H.Y_below _ _ (by
          have : i * s + (R - i) * s = R * s := by rw [← add_mul, Nat.add_sub_cancel' iR]
          omega)
        rw [this, zero_mul]
      have low : n + v ≤ R * s + γ := by
        by_contra hi
        exact acting ⟨n + v - R * s, mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
      have : W j = 0 := by
        change cycleY X n v ((j * s : ℕ) : ℤ) = 0
        unfold cycleY atZ
        split_ifs with pad
        swap
        · rfl
        rw [Int.toNat_natCast]
        have jle : j * s ≤ n + v := by omega
        have m : ((n : ℤ) + v - ((j * s : ℕ) : ℤ)).toNat = n + v - j * s := by omega
        rw [m]
        by_contra ne
        obtain ⟨_, d⟩ := grid _ _ (by omega) ne
        exact regular (by
          have := dvd_add (dvd_mul_left s j) d
          rwa [Nat.add_sub_cancel' jle] at this)
      rw [this, mul_zero]
    rw [mul_sub (J x), mul_sub (J y), silent x y xR yR, silent x z xR zR.le, silent y x yR xR,
      silent y z yR zR.le, sub_self, add_zero, add_zero]
    exact key
  · -- one cost `u = k - R s` reads the simultaneous list
    obtain ⟨u, cost, joint⟩ := acting
    have um := mem_Ioc.1 cost
    have us : u < s := by omega
    have u0 : ((u : ℕ) : ZMod s) ≠ 0 := fun z => by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff u s).1 z)
      omega
    have tot : n + v = R * s + u := by omega
    have others : ∀ w ∈ Ioc γ v, w ≠ u → n + (v - w) ≠ R * s := by
      intro w hw ne
      have := mem_Ioc.1 hw
      omega
    have one : ∀ I b : ℕ, b ≤ N → (∀ w ∈ Ioc γ v,
          min 0 (((v - w : ℕ) : ℤ) - e) ≤ (b : ℤ) + I - R * s - w ∧
            (b : ℤ) + I - R * s - w ≤ max (N : ℤ) (n + (v - w : ℕ))) →
        charge X Y n R s γ v I b = cycleCharge (postCoeff X R s) f γ v I ((b : ℤ) : ZMod s) +
          postCoeff X R s u I *
            ((cycleY Y n (v - u) b - f (v - u) ((b : ℤ) : ZMod s)) -
              (cycleY Y n (v - u) ((b : ℤ) + I - R * s - u)
                - f (v - u) (((b : ℤ) : ZMod s) + I - u))) := by
      intro I b bN bounds
      refine charge_single_cost f (b : ℤ) cost fun w hw ne => ?_
      have wm := mem_Ioc.1 hw
      have nj := others w hw ne
      have other := read (v - w) (by omega) _ (bounds w hw).1 (bounds w hw).2 (Or.inr nj)
      have cast : (((b : ℤ) + I - R * s - w : ℤ) : ZMod s) = ((b : ℤ) : ZMod s) + I - w := by simp
      exact ⟨read (v - w) (by omega) (b : ℤ) (by omega) (by omega) (Or.inr nj),
        other.trans (by rw [cast])⟩
    have e₁ := one (x * s) (y * s) yN fun w hw => by
      have := mem_Ioc.1 hw
      rw [shift_x]; omega
    have e₂ := one (y * s) c cN fun w hw => by
      have := mem_Ioc.1 hw
      rw [shift_y]; omega
    have e₃ := one c (x * s) xN fun w hw => by
      have := mem_Ioc.1 hw
      rw [shift_z]; omega
    -- the joint readings
    have jread : ∀ i ≤ R, cycleY Y n (v - u) ((i * s : ℕ) : ℤ) = J i := fun i iR =>
      cycleY_joint_read joint iR
    have mirror : ∀ i ≤ R, cycleY Y n (v - u) (((R - i) * s : ℕ) : ℤ) = -J i := by
      intro i iR
      rw [jread _ (Nat.sub_le _ _)]
      change Y ((R - i) * s) ((R - (R - i)) * s) = -Y (i * s) ((R - i) * s)
      rw [Nat.sub_sub_self iR, H.Y_skew]
    have fzero : f (v - u) 0 = 0 := zero _ joint
    have fit : ∀ t : ℤ, min 0 (((v - u : ℕ) : ℤ) - e) ≤ t → t ≤ N → (t : ZMod s) ≠ 0 →
        cycleY Y n (v - u) t = f (v - u) t := fun t lo hi ne =>
      read (v - u) (by omega) t lo (le_max_of_le_left hi) (Or.inl ne)
    -- leg `x s` against `y s`
    have f₁ : cycleY Y n (v - u) (((y * s : ℕ) : ℤ) + (x * s : ℕ) - R * s - u)
        = f (v - u) ((((y * s : ℕ) : ℤ) : ZMod s) + (x * s : ℕ) - u) := by
      have cast : (((((y * s : ℕ) : ℤ) + (x * s : ℕ) - R * s - u : ℤ)) : ZMod s)
          = (((y * s : ℕ) : ℤ) : ZMod s) + (x * s : ℕ) - u := by simp
      rw [← cast]
      refine fit _ (by rw [shift_x]; omega) (by rw [shift_x]; omega) ?_
      rw [shift_x, Int.cast_sub, res, zero_sub, Int.cast_natCast]
      exact neg_ne_zero.2 u0
    -- leg `y s` against `c`
    have f₂ : cycleY Y n (v - u) (c : ℤ) = f (v - u) (((c : ℕ) : ℤ) : ZMod s) := by
      refine fit _ (by omega) (by omega) ?_
      rw [Int.cast_natCast]
      exact fun z => priv ((ZMod.natCast_eq_zero_iff _ _).1 z)
    have j₂ : cycleY Y n (v - u) ((c : ℤ) + (y * s : ℕ) - R * s - u) = -J x := by
      have d : x * s + (R - x) * s = R * s := by rw [← add_mul, Nat.add_sub_cancel' xR]
      have t : (c : ℤ) + (y * s : ℕ) - R * s - u = (((R - x) * s : ℕ) : ℤ) := by
        rw [shift_y]; omega
      rw [t, mirror x xR]
    have g₂ : f (v - u) ((((c : ℕ) : ℤ) : ZMod s) + (y * s : ℕ) - u) = 0 := by
      rw [cres]
      have t := congrArg (Nat.cast : ℕ → ZMod s) tot
      push_cast [ZMod.natCast_self] at t ⊢
      rw [show (n : ZMod s) + v + y * 0 - u = 0 by linear_combination t]
      exact fzero
    -- leg `c` against `x s`
    have j₃ : cycleY Y n (v - u) (((x * s : ℕ) : ℤ) + (c : ℕ) - R * s - u) = -J y := by
      have d : y * s + (R - y) * s = R * s := by rw [← add_mul, Nat.add_sub_cancel' yR]
      have t : ((x * s : ℕ) : ℤ) + (c : ℕ) - R * s - u = (((R - y) * s : ℕ) : ℤ) := by
        rw [shift_z]; omega
      rw [t, mirror y yR]
    have g₃ : f (v - u) ((((x * s : ℕ) : ℤ) : ZMod s) + (c : ℕ) - u) = 0 := by
      have t := congrArg (Nat.cast : ℕ → ZMod s) tot
      have cc : (c : ZMod s) = (n : ZMod s) + v := by simpa using cres
      push_cast [ZMod.natCast_self] at t
      rw [res, cc, zero_add, show (n : ZMod s) + v - u = 0 by linear_combination t]
      exact fzero
    have i₁ : f (v - u) (((y * s : ℕ) : ℤ) : ZMod s) = 0 := by rw [res]; exact fzero
    have i₃ : f (v - u) (((x * s : ℕ) : ℤ) : ZMod s) = 0 := by rw [res]; exact fzero
    rw [res, paid_x, zero_add, jread y yR, ← res y, i₁, sub_zero, f₁, sub_self, sub_zero] at e₁
    rw [cres, paid_y, zero_add, ← cres, f₂, sub_self, j₂, g₂, sub_zero, zero_sub, neg_neg] at e₂
    rw [res, paid_z, zero_add, jread x xR, ← res x, i₃, sub_zero, j₃, g₃, sub_zero,
      sub_neg_eq_add] at e₃
    -- `W` is the post coefficient at cost `u`
    have Wpost : ∀ i : ℕ, i ≤ R → postCoeff X R s u (i * s) = W i := by
      intro i iR
      have := Nat.mul_le_mul_right s iR
      change _ = cycleY X n v _
      rw [postCoeff_eq_cycle]
      unfold cycleY
      congr 1
      omega
    have Wc : postCoeff X R s u c = -W z := by
      have d : z * s ≤ R * s := Nat.mul_le_mul_right s zR.le
      rw [← Wpost z zR.le]
      unfold postCoeff
      rw [ite_eq_left (show c ≤ R * s + u by omega), ite_eq_left (show z * s ≤ R * s + u by omega),
        show R * s + u - c = z * s by omega, show R * s + u - z * s = c by omega, H.X_skew]
    rw [Wpost x xR] at e₁
    rw [Wpost y yR] at e₂
    rw [Wc] at e₃
    rw [e₁, e₂, e₃] at key
    change A x * (U y - U z) + A y * (U x - U z)
      + (W x * J y + W y * J x + -W z * (J x + J y)) = 0 at key
    linear_combination key

/-- **The mixed lists through the score `R - 1`**, on the true sites `[1, R - 1]`. -/
theorem current_mixed_lists (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v R l' σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s) (nN : n ≤ N)
    (aR : m / s < R) (WP : R - 1 - m / s < p / s) (Rl : R ≤ l' + 2)
    (split : n + v = l' * s + σ) (σ0 : 0 < σ) (σs : σ < s)
    (grid : ∀ u u', u + u' ≤ (R - 1) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (RN : R * s ≤ N) :
    MixedLists (m / s) (Q / s) (p / s) (R - 1) (R - 1 - m / s) 1 l'
      (fun j y => if j ≤ R - 1 - m / s then score X (m / s) s j y else 0)
      (table Y n v s 0) := by
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, Pa, large, sites, _, anchor, generate, gdiv⟩ :=
    leadScore_facts data LD pQ low mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have sQ : s ∣ Q := sp.trans pQ
  set a := m / s with ha
  have as : a * s = m := Nat.div_mul_cancel sm
  have p0 := LD.p_pos
  have Qm : Q < m := by omega
  set W := R - 1 - a with hW
  have aW : a + W = R - 1 := by omega
  set A : ℕ → ℕ → HField := fun j y => if j ≤ W then score X a s j y else 0 with hA
  have lead : ∀ y, A 0 y = leadScore h m s y := by
    intro y
    simp only [hA, ite_eq_left (Nat.zero_le W)]
    rcases Nat.eq_zero_or_pos y with rfl | y0
    · have z : leadScore h m s 0 = 0 := ite_eq_right (by omega)
      rw [z]
      unfold score
      split_ifs
      · rw [Nat.zero_mul, H.X_row]
      · rfl
    · exact (leadScore_eq_score H sm y0).symm
  have inA : ∀ j y, A j y ≠ 0 → j ≤ W ∧ y < a + j ∧ score X a s j y ≠ 0 := by
    intro j y ne
    simp only [hA] at ne
    split_ifs at ne with c
    · refine ⟨c, ?_, ne⟩
      by_contra big
      exact ne (ite_eq_right big)
    · exact absurd rfl ne
  have pos : ∀ j y, score X a s j y ≠ 0 → 0 < y := by
    intro j y ne
    refine Nat.pos_of_ne_zero fun c => ne ?_
    subst c
    unfold score
    split_ifs
    · rw [Nat.zero_mul, H.X_row]
    · rfl
  have RN' : (R - 1) * s ≤ N := (Nat.mul_le_mul_right s (by omega)).trans RN
  refine
    { P_pos := P0, q_pos := q0, P_dvd := Pq, P_dvd_a := Pa, large := large, total := aW
      W_lt := WP, H_le := le_rfl, l_ge := by omega
      sites := fun j y ne => ⟨pos j y (inA j y ne).2.2, (inA j y ne).2.1⟩
      skew := fun j y y0 yj => ?_
      lead_dvd := fun y ne => (sites y (by rwa [← lead])).2.2
      anchor := by rw [lead]; exact anchor
      anchor_only := fun j j0 jP => ?_
      repeats := fun y _ yq ne => absurd (by
        rw [lead]
        exact leadScore_eq_zero_below data s0 sQ yq) ne
      generate := fun f fq act => generate (fun y _ yq ne => absurd
        (leadScore_eq_zero_below data s0 sQ yq) ne) f fq fun y qy ne =>
          act y qy (by rwa [lead])
      generate_div := by simpa only [lead] using gdiv
      equation := fun w wW i y i1 iR y1 yR lo hi => ?_ }
  · simp only [hA]
    split_ifs
    · exact score_skew H y0 yj
    · rw [neg_zero]
  · simp only [hA]
    split_ifs with jW
    · refine score_anchor_eq_zero s0 sp LD.p_dvd pQ Qm pre.2 j0
        (fun d => absurd (Nat.le_of_dvd j0 d) (by omega)) ?_
      have := Nat.mul_le_mul_right s (show a + j ≤ a + W by omega)
      have top : (a + W) * s ≤ N := aW ▸ RN'
      rw [add_mul, as] at this
      omega
    · rfl
  · have nn : y + i ≤ a + w + l' := by omega
    set g : ℕ := (a + w + l' - y - i) * s + σ with hg
    have gtot : y * s + i * s + g = n + v + (a + w) * s := by
      have : y * s + i * s + (a + w + l' - y - i) * s = (a + w + l') * s := by
        rw [← add_mul, ← add_mul]
        congr 1
        omega
      rw [add_mul (a + w)] at this
      omega
    have gσ : ¬s ∣ g := by
      intro d
      have := Nat.le_of_dvd σ0 ((Nat.dvd_add_right (dvd_mul_left _ _)).1 d)
      omega
    have yN : y * s ≤ N := (Nat.mul_le_mul_right s yR).trans RN'
    have iN : i * s ≤ N := (Nat.mul_le_mul_right s iR).trans RN'
    have gN : g ≤ N := by
      have more : (a + w + 1) * s ≤ y * s + i * s := by
        rw [← add_mul]
        exact Nat.mul_le_mul_right s (by omega)
      rw [Nat.succ_mul] at more
      omega
    have e := cutoff_sum_mixed (a := a) (w := w) (v := v) (s := s) (y := y) (i := i) (γ := g)
      H as s0 vs (by omega) (by omega) (fun u u' le => grid u u' (le.trans (by
        have := Nat.mul_le_mul_right s (show a + w ≤ R - 1 by omega)
        omega))) gtot gσ yN iN gN
    have gz : (g : ℤ) = n + v + (a + w) * s - y * s - i * s := by
      have := congrArg (Nat.cast : ℕ → ℤ) gtot
      push_cast at this
      linear_combination this
    have conv : ∀ (y i : ℕ), (g : ℤ) = n + v + (a + w) * s - y * s - i * s →
        ∀ j ∈ range (w + 1),
        atZ Y (((i * s : ℕ) : ℤ) - ((a : ℤ) + j - y) * s) g
            = table Y n v s 0 (w - j) ((i : ℤ) + y - a - j) ∧
          atZ Y ((i * s : ℕ) : ℤ) ((g : ℤ) - ((a : ℤ) + j - y) * s)
            = table Y n v s 0 (w - j) i := by
      intro y i gz j hj
      have jw : j ≤ w := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have c : ((w - j : ℕ) : ℤ) = w - j := Nat.cast_sub jw
      unfold table
      rw [c, gz]
      push_cast
      simp only [add_zero]
      constructor
      · congr 1
        · ring
        · ring
      · congr 1
        ring
    have one := conv y i gz
    have two := conv i y (by rw [gz]; ring)
    rw [sum_add_distrib, ← neg_eq_zero, neg_add, ← sum_neg_distrib, ← sum_neg_distrib]
    refine Eq.trans (congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_)
      (sum_congr rfl fun j hj => ?_)) e
    · have jW : j ≤ W := (Nat.lt_succ_iff.1 (mem_range.1 hj)).trans wW
      rw [(one j hj).1, (one j hj).2]
      simp only [hA, ite_eq_left jW]
      ring
    · have jW : j ≤ W := (Nat.lt_succ_iff.1 (mem_range.1 hj)).trans wW
      rw [(two j hj).1, (two j hj).2]
      simp only [hA, ite_eq_left jW]
      ring

/-- **The `L`-step of the current table `U` on `[1, R]`**, the endpoint `R` included.  On
`[1, R - 1]` it is the gcd of the mixed lists; `U_R = U_{R-q}` is the anchor equation at the
argument `R s`, which has no direct term below the score `R`. -/
theorem current_mixed_step (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e v : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (WP : R - 1 - m / s < p / s)
    (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (regular : ¬s ∣ n + v)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') :
    ∀ y, 0 < y → y + earlierGcd X R s (p / s) ≤ R →
      cycleY Y n v (((y + earlierGcd X R s (p / s)) * s : ℕ) : ℤ)
        = cycleY Y n v ((y * s : ℕ) : ℤ) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, Pa, large, sites, _, anchor, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have as : m / s * s = m := Nat.div_mul_cancel sm
  set L := earlierGcd X R s (p / s) with hL
  have LP : L ∣ p / s := Nat.gcd_dvd_right _ _
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos LP P0
  have Lq : L ∣ Q / s := LP.trans Pq
  have Lle : L ≤ p / s := Nat.le_of_dvd P0 LP
  have Pq' : p / s ≤ Q / s := Nat.le_of_dvd q0 Pq
  have RN : R * s ≤ N := by omega
  set σ := (n + v) % s with hσ
  set k := (n + v) / s with hk
  have split : n + v = k * s + σ := (Nat.div_add_mod' _ _).symm
  have σs : σ < s := Nat.mod_lt _ s0
  have σ0 : 0 < σ := Nat.pos_of_ne_zero fun c => regular (Nat.dvd_of_mod_eq_zero c)
  have Rk : R ≤ k + 2 := by
    by_contra c
    have := Nat.mul_le_mul_right s (show k + 3 ≤ R by omega)
    rw [add_mul] at this
    omega
  have grid' : ∀ u u', u + u' ≤ (R - 1) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' := by
    intro u u' le
    refine grid u u' (le.trans ?_)
    have : (R - 1) * s + s = R * s := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    omega
  have lists := current_mixed_lists data LD pQ lowm mN pre s0 sp vs (by omega) aR WP Rk split σ0 σs
    grid' RN
  have gcdSites : ∀ w ∈ earlierSites X R s, ∃ j ≤ R - 1 - m / s,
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
  have per := mixed_V0_period_gcd lists (earlierSites X R s) gcdSites
  change Function.Periodic _ (L : ℤ) at per
  -- `U` on `[1, R - 1]` is the periodic table
  have agree := (mixed_lists lists 0 (by omega)).1
  have U : ∀ i : ℕ, 0 < i → i ≤ R - 1 →
      cycleY Y n v ((i * s : ℕ) : ℤ) = mixedExt (table Y n v s 0) 1 (p / s) 0 i := by
    intro i i0 iR
    rw [agree i (by omega) iR]
    unfold table cycleY
    push_cast
    congr 1
    ring
  have inner : ∀ y, 0 < y → y + L ≤ R - 1 →
      cycleY Y n v (((y + L) * s : ℕ) : ℤ) = cycleY Y n v ((y * s : ℕ) : ℤ) := by
    intro y y0 yL
    rw [U _ (by omega) yL, U y y0 (by omega), Nat.cast_add]
    exact per y
  intro y y0 yR
  rcases lt_or_eq_of_le yR with lt | eq
  · exact inner y y0 (by omega)
  -- the endpoint, by the anchor
  have qa : Q / s < m / s := by omega
  have anchorEq : cycleY Y n v ((R * s : ℕ) : ℤ) = cycleY Y n v (((R - Q / s) * s : ℕ) : ℤ) := by
    set a := m / s with ha
    set q := Q / s with hq
    set g := (R + (k - R) - (a - q)) with hgdef
    -- third exponent at the total `a s + n + v`
    have big : (a - q) * s + R * s ≤ n + v + a * s := by
      have h1 : (a - q) * s + q * s = a * s := by
        rw [← add_mul, Nat.sub_add_cancel qa.le]
      have h2 : (R - 1) * s + s = R * s := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      have h3 : s ≤ q * s := Nat.le_mul_of_pos_left s q0
      have h4 : 2 * s ≤ q * s + s := by omega
      have h5 : s ≤ q * s := h3
      have q2 : 2 ≤ q + 1 := by omega
      omega
    set c := n + v + a * s - (a - q) * s - R * s with hc
    have total : (a - q) * s + R * s + c = n + v + (a + 0) * s := by
      rw [Nat.add_zero]
      omega
    have h1 : (a - q) * s + q * s = a * s := by rw [← add_mul, Nat.sub_add_cancel qa.le]
    have h2 : (R - q) * s + q * s = R * s := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have cq : c + (R - q) * s = n + v := by omega
    have cpriv : ¬s ∣ c := fun d => regular (cq ▸ dvd_add d (dvd_mul_left s _))
    have yN : (a - q) * s ≤ N := (Nat.mul_le_mul_right s (by omega)).trans RN
    have cN : c ≤ N := by
      have : s ≤ (R - q) * s := Nat.le_mul_of_pos_left s (by omega)
      omega
    have e := cutoff_sum_mixed (a := a) (w := 0) (v := v) (s := s) (y := a - q) (i := R) (γ := c)
      H as s0 vs (by omega) (by omega) (fun u u' le => grid' u u' (le.trans (by
        have := Nat.mul_le_mul_right s (show a + 0 ≤ R - 1 by omega)
        omega))) total cpriv yN RN cN
    simp only [zero_add, sum_range_one, Nat.cast_zero, add_zero] at e
    have corner : score X a s 0 R = 0 := ite_eq_right (by omega)
    have anch : score X a s 0 (a - q) ≠ 0 := by
      rw [← leadScore_eq_score H sm (by omega : 0 < a - q)]
      exact anchor
    rw [corner, zero_mul, add_zero] at e
    have diff := (mul_eq_zero.1 e).resolve_left anch
    have aq : (((a - q : ℕ)) : ℤ) = a - q := Nat.cast_sub qa.le
    have cz : (c : ℤ) = n + v - ((R - q : ℕ) : ℤ) * s := by
      have := congrArg (Nat.cast : ℕ → ℤ) cq
      push_cast at this ⊢
      omega
    have Rq : ((R - q : ℕ) : ℤ) = R - q := Nat.cast_sub (by omega)
    have first : atZ Y (((R * s : ℕ) : ℤ) - ((a : ℤ) - ((a - q : ℕ) : ℤ)) * s) c
        = cycleY Y n v (((R - q) * s : ℕ) : ℤ) := by
      unfold cycleY
      congr 1
      rw [aq]
      push_cast [Rq]
      ring
    have second : atZ Y ((R * s : ℕ) : ℤ) ((c : ℤ) - ((a : ℤ) - ((a - q : ℕ) : ℤ)) * s)
        = cycleY Y n v ((R * s : ℕ) : ℤ) := by
      unfold cycleY
      congr 1
      rw [cz, aq, Rq]
      push_cast
      ring
    rw [first, second, sub_eq_zero] at diff
    exact diff.symm
  -- `R - q` and `R - L` differ by a multiple of `L`
  have steps : ∀ j i : ℕ, 0 < i → i + L * j ≤ R - 1 →
      cycleY Y n v (((i + L * j) * s : ℕ) : ℤ) = cycleY Y n v ((i * s : ℕ) : ℤ) := by
    intro j
    induction j with
    | zero => intro i _ _; rw [mul_zero, add_zero]
    | succ j ih =>
      intro i i0 le
      rw [Nat.mul_succ, ← add_assoc] at le ⊢
      rw [inner _ (by omega) le, ih i i0 (by omega)]
  have yL : y = R - L := by omega
  obtain ⟨d, hd⟩ := Lq
  have d1 : 1 ≤ d := Nat.pos_of_ne_zero fun c => by rw [c, mul_zero] at hd; omega
  have back : R - Q / s + L * (d - 1) = R - L := by
    have : L * (d - 1) + L = L * d := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega
  rw [eq, anchorEq, yL, ← back, steps (d - 1) (R - Q / s) (by omega) (by omega)]

/-- **The reference level of `U` with the simultaneous list.**  Once the grid charges at the high
protected arguments and the private charges are paid at the regular grade `v`, the current table
`U` is constant on `[1, R]`, whichever arguments were chosen for counting. -/
theorem current_table_constant_joint (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e v w : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (WP : R - 1 - m / s < p / s)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (regular : ¬s ∣ n + v)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (group : ShortGroup (earlierGcd X R s (p / s)) R w
      (fun k => gridA X R s (R - k)) (fun k => gridJ Y R s (R - k)))
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (grid_paid : ∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
      (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
      ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0)
    (private_paid : ∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0) :
    ∀ y, 0 < y → y ≤ R →
      cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  have RN : R * s ≤ N := by omega
  refine high_choice_joint group (U := fun y => cycleY Y n v ((y * s : ℕ) : ℤ))
    (W := fun y => cycleY X n v ((y * s : ℕ) : ℤ)) (fun x y z Lx xR Ly yR z0 zR sum px py => ?_)
    (current_mixed_step data LD pQ lowm mN pre sp aR WP es vs NR nN regular grid)
  have zs : z * s + s ≤ R * s := by
    have := Nat.mul_le_mul_right s (show z + 1 ≤ R by omega)
    rwa [Nat.succ_mul] at this
  have z1 : s ≤ z * s := Nat.le_mul_of_pos_left s z0
  have zk : z * s ≤ n + v := by omega
  have cN : n + v - z * s ≤ N := by omega
  have priv : ¬s ∣ n + v - z * s := fun d => regular (by
    have := dvd_add d (dvd_mul_left s z)
    rwa [Nat.sub_add_cancel zk] at this)
  have key := mixed_short (v := v) H γs es vs NR nN regular grid xR yR z0 zR sum
    (protected_clean H (earlierGcd_dvd X) px) (protected_clean H (earlierGcd_dvd X) py)
    f read zero (grid_paid x Lx xR px 0) (grid_paid y Ly yR py _) (private_paid _ priv cN 0)
  dsimp only at key
  simp only [gridA, gridJ, Nat.sub_sub_self xR, Nat.sub_sub_self yR]
  exact key

end SkewExistenceAyb.History
