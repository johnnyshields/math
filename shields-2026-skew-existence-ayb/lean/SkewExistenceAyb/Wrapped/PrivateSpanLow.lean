/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-existence-ayb/lean/SkewExistenceAyb/History/PrivateSpan.lean
-- TODO-COPIED: skew-existence-ayb/lean/SkewExistenceAyb/History/PrivateSpanArrays.lean
-- (`period` and `reflect` are asked only below the grade, to test the charges grade by grade)
import SkewExistenceAyb.History.PrivateSpanArrays

/-!
# Three private legs at `D = s`, one grade at a time

`subsec:lag-row`.  At the grade `v = κ + β` every private charge vanishes, asking the `g`-period
of the profiles only below `β` and the cycles only below `v`.
-/

namespace SkewExistenceAyb.Wrapped

open Finset SkewGluing SkewExistenceAyb.History SkewExistenceAyb.Induction SkewExistenceAyb.Boxes

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}

/-- The inputs of the three private legs at `D = s`. -/
structure PrivateSpanLow (C : ℕ → ℕ → K) (f : ℕ → ZMod s → K) (R γ e κ g β : ℕ) : Prop where
  large : 5 ≤ R
  γs : γ < s
  es : e < s
  gs : g ∣ s
  gκ : g ∣ κ
  sum_le : κ + g ≤ s
  γκ : γ < κ
  βg : β < g
  /-- skewness of the post coefficients -/
  skew : ∀ u ∈ Ioc γ (κ + β), ∀ I J, I + J = R * s + u → C u I = -C u J
  /-- the rows below the lag, and the whole rows `s + i`, `0 < i < κ` -/
  rows : ∀ u ∈ Ioc γ (κ + β), ∀ I, ¬s ∣ I → I < s + κ → C u I = 0
  /-- through cost `κ` a post at a private leg has a grid mate, or is a counted pair at `κ` -/
  low : ∀ u ∈ Ioc γ (κ + β), u ≤ κ → ∀ I, ¬s ∣ I → I ≤ R * s + γ → C u I ≠ 0 →
    (I : ZMod s) = u ∨ (u = κ ∧ g ∣ I)
  /-- the earlier charge tests: the profiles below `β` have period `g` -/
  period : ∀ j < β, ∀ x, f j (x + g) = f j x
  /-- reflection of the profiles -/
  reflect : ∀ j < κ + β, ∀ x, f j ((γ : ZMod s) - e + j - x) = -f j x
  /-- the three private legs -/
  triple : ∀ I₁ I₂ I₃ : ℕ, ¬s ∣ I₁ → ¬s ∣ I₂ → ¬s ∣ I₃ → I₁ ≤ R * s + γ → I₂ ≤ R * s + γ →
    I₃ ≤ R * s + γ → I₁ + I₂ + I₃ + e = 2 * (R * s) + γ + (κ + β) →
    cycleCharge C f γ (κ + β) I₁ I₂ + cycleCharge C f γ (κ + β) I₂ I₃
      + cycleCharge C f γ (κ + β) I₃ I₁ = 0

namespace PrivateSpanLow

variable {C : ℕ → ℕ → K} {f : ℕ → ZMod s → K} {R γ e κ g β : ℕ}

omit [CharZero K] in
private theorem facts (P : PrivateSpanLow C f R γ e κ g β) :
    0 < g ∧ g ≤ κ ∧ 2 * g ≤ s ∧ κ + β < s ∧ 0 < s ∧ 5 * s ≤ R * s := by
  have g0 : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) P.βg
  have gκ : g ≤ κ := Nat.le_of_dvd (Nat.lt_of_le_of_lt (Nat.zero_le _) P.γκ) P.gκ
  have h1 := P.sum_le
  have h2 := P.βg
  exact ⟨g0, gκ, by omega, by omega, by omega, Nat.mul_le_mul_right s P.large⟩

omit [CharZero K] in
/-- The charge has mean zero. -/
private theorem mean [NeZero s] (v I : ℕ) : ∑ x, cycleCharge C f γ v I x = 0 := by
  unfold cycleCharge
  rw [sum_comm]
  refine sum_eq_zero fun u _ => ?_
  rw [← mul_sum, sum_sub_distrib, sub_eq_zero.2, mul_zero]
  exact (Fintype.sum_equiv (Equiv.addRight ((I : ZMod s) - u)) _ (f (v - u))
    (fun x => by simp [add_sub_assoc])).symm

omit [CharZero K] in
/-- The reflection `x ↦ t - I - x` preserves the charge. -/
private theorem charge_reflect (P : PrivateSpanLow C f R γ e κ g β) (I : ℕ) (x : ZMod s) :
    cycleCharge C f γ (κ + β) I (((κ + β : ℕ) : ZMod s) + γ - e - I - x)
      = cycleCharge C f γ (κ + β) I x := by
  refine sum_congr rfl fun u hu => ?_
  have um := mem_Ioc.1 hu
  have c : ((κ + β - u : ℕ) : ZMod s) = ((κ + β : ℕ) : ZMod s) - u := Nat.cast_sub um.2
  have j : κ + β - u < κ + β := by omega
  have a := P.reflect _ j (x + I - u)
  have b := P.reflect _ j x
  rw [show (γ : ZMod s) - e + (κ + β - u : ℕ) - (x + I - u)
      = ((κ + β : ℕ) : ZMod s) + γ - e - I - x by rw [c]; ring] at a
  rw [show (γ : ZMod s) - e + (κ + β - u : ℕ) - x
      = ((κ + β : ℕ) : ZMod s) + γ - e - I - x + I - u by rw [c]; ring] at b
  rw [a, b]
  ring

omit [CharZero K] in
/-- A private leg off `g`, or on the residue `κ`, has a charge of period `g`. -/
private theorem charge_period (P : PrivateSpanLow C f R γ e κ g β) {I : ℕ} (priv : ¬s ∣ I)
    (IN : I ≤ R * s + γ) (kind : ¬g ∣ I ∨ (I : ZMod s) = κ) (x : ZMod s) :
    cycleCharge C f γ (κ + β) I (x + g) = cycleCharge C f γ (κ + β) I x := by
  refine sum_congr rfl fun u hu => ?_
  have um := mem_Ioc.1 hu
  by_cases uκ : u ≤ κ
  · by_cases z : C u I = 0
    · rw [z, zero_mul, zero_mul]
    have shift : (I : ZMod s) = u := by
      rcases P.low u hu uκ I priv IN z with h | ⟨h, gI⟩
      · exact h
      · rcases kind with k | k
        · exact absurd gI k
        · rw [k, h]
    simp only [shift, add_sub_cancel_right, sub_self, mul_zero]
  · have j : κ + β - u < β := by omega
    rw [P.period _ j, show x + (g : ZMod s) + I - u = x + I - u + g by ring, P.period _ j]

omit [CharZero K] in
private theorem charge_zero_of_rows (P : PrivateSpanLow C f R γ e κ g β) {I : ℕ} (priv : ¬s ∣ I)
    (low : I < s + κ) (x : ZMod s) : cycleCharge C f γ (κ + β) I x = 0 :=
  sum_eq_zero fun u hu => by rw [P.rows u hu I priv low, zero_mul]

omit [CharZero K] in
/-- **The top zero**: the mate `s + u - a` is below the lag, gives a zero shift, or lies in a whole
vanishing row. -/
private theorem top (P : PrivateSpanLow C f R γ e κ g β) {a : ℕ} (βa : β < a) (as : a < s)
    (x : ZMod s) : cycleCharge C f γ (κ + β) ((R - 1) * s + a) x = 0 := by
  obtain ⟨g0, gκ, g2, vs, s0, R5⟩ := P.facts
  refine sum_eq_zero fun u hu => ?_
  have um := mem_Ioc.1 hu
  obtain ⟨M, rfl⟩ : ∃ M, R = M + 1 := ⟨R - 1, by have := P.large; omega⟩
  rw [Nat.add_sub_cancel]
  have total : M * s + a + (s + u - a) = (M + 1) * s + u := by rw [add_mul, one_mul]; omega
  rcases eq_or_ne (s + u - a) s with J | J
  · have shift : ((M * s + a : ℕ) : ZMod s) = u := by
      rw [show a = u by omega]
      simp
    rw [shift, add_sub_cancel_right, sub_self, mul_zero]
  · have Jpriv : ¬s ∣ s + u - a := by
      rintro ⟨q, hq⟩
      rcases q with _ | _ | q
      · omega
      · omega
      · have : s * 2 ≤ s * (q + 2) := Nat.mul_le_mul_left s (by omega)
        have big : s * 2 ≤ s + u - a := hq ▸ this
        omega
    rw [P.skew u hu _ _ total, P.rows u hu _ Jpriv (by omega), neg_zero, zero_mul]

omit [CharZero K] in
/-- Exponents of a private leg by residue and lift. -/
private theorem priv_of {a j : ℕ} (a0 : 0 < a) (as : a < s) : ¬s ∣ a + j * s := fun d =>
  Nat.not_dvd_of_pos_of_lt a0 as ((Nat.dvd_add_left (dvd_mul_left s j)).1 d)

omit [CharZero K] in
private theorem cast_leg (a j : ℕ) : ((a + j * s : ℕ) : ZMod s) = a := by simp

/-- **Restoring the two missing classes** by reflection and zero mean. -/
private theorem restore [NeZero s] {m : ℕ} (ms : m ∣ s) (Λ : ZMod s → K) (c : ZMod s)
    (period : ∀ x y : ZMod s, ZMod.castHom ms (ZMod m) x = ZMod.castHom ms (ZMod m) y →
      Λ x = Λ y)
    (refl : ∀ x, Λ (c - x) = Λ x) (mean : ∑ x, Λ x = 0)
    (off : ∀ x, ZMod.castHom ms (ZMod m) x ≠ 0 →
      ZMod.castHom ms (ZMod m) x ≠ ZMod.castHom ms (ZMod m) c → Λ x = 0)
    (x : ZMod s) : Λ x = 0 := by
  set π := ZMod.castHom ms (ZMod m) with hπ
  have c0 : Λ c = Λ 0 := by rw [← refl 0, sub_zero]
  have same : ∀ y, π y = 0 ∨ π y = π c → Λ y = Λ 0 := by
    rintro y (h | h)
    · exact period _ _ (by rw [h, map_zero])
    · exact (period _ _ h).trans c0
  have zero : Λ 0 = 0 := by
    set S := univ.filter fun y : ZMod s => π y = 0 ∨ π y = π c with hS
    have e : ∑ y, Λ y = ∑ y ∈ S, Λ 0 := by
      have out : ∑ y ∈ univ.filter (fun y : ZMod s => ¬(π y = 0 ∨ π y = π c)), Λ y = 0 := by
        refine sum_eq_zero fun y hy => ?_
        have := (mem_filter.1 hy).2
        rw [not_or] at this
        exact off y this.1 this.2
      rw [← sum_filter_add_sum_filter_not univ (fun y : ZMod s => π y = 0 ∨ π y = π c), out,
        add_zero]
      exact sum_congr rfl (fun y hy => same y (mem_filter.1 hy).2)
    rw [mean, sum_const, nsmul_eq_mul] at e
    have S0 : S.card ≠ 0 := card_ne_zero.2 ⟨0, mem_filter.2 ⟨mem_univ _, Or.inl (map_zero π)⟩⟩
    exact (mul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 S0)
  by_cases h : π x = 0 ∨ π x = π c
  · rw [same x h, zero]
  · rw [not_or] at h
    exact off x h.1 h.2

/-- Constancy from a sum of three functions of cyclic arguments with prescribed sum. -/
private theorem constant_of_slice {h : ℕ} [NeZero h] (G₁ G₂ : ZMod h → K) (G₃ : ZMod h → K)
    (m : ZMod h) (A : K) (eq : ∀ x y, G₁ x + G₂ y + G₃ (m - x - y) = A) (x x' : ZMod h) :
    G₁ x = G₁ x' := by
  have step : ∀ x y : ZMod h, G₁ (x + 1) - G₁ x = G₂ (y + 1) - G₂ y := fun x y => by
    have a := eq (x + 1) y
    have b := eq x (y + 1)
    rw [show m - (x + 1) - y = m - x - (y + 1) by ring] at a
    linear_combination a - b
  have zero : G₂ (0 + 1) - G₂ 0 = 0 := by
    have total : ∑ x : ZMod h, (G₁ (x + 1) - G₁ x) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
    rw [sum_congr rfl (fun x _ => step x 0), sum_const, nsmul_eq_mul, card_univ,
      ZMod.card] at total
    exact (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne h))
  have inv : ∀ k : ℕ, G₁ (k : ZMod h) = G₁ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← ih, ← sub_eq_zero, step (k : ZMod h) 0, zero]
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val x', inv, inv]

/-- Lifts of a private residue through `N = R s + γ`. -/
private theorem lift_bounds {a R γ : ℕ} (s0 : 0 < s) (as : a < s) (γs : γ < s) (R1 : 1 ≤ R) :
    (R - 1 ≤ (R * s + γ - a) / s ∧ (R * s + γ - a) / s ≤ R) ∧
      (R * s + γ - a) < ((R * s + γ - a) / s + 1) * s ∧
      ∀ j ≤ (R * s + γ - a) / s, a + j * s ≤ R * s + γ := by
  have le : s ≤ R * s := Nat.le_mul_of_pos_left s R1
  refine ⟨⟨?_, ?_⟩, ?_, fun j hj => ?_⟩
  · rw [Nat.le_div_iff_mul_le s0, Nat.sub_mul, one_mul]
    omega
  · have : (R * s + γ - a) / s < R + 1 := by
      rw [Nat.div_lt_iff_lt_mul s0, add_mul, one_mul]
      omega
    omega
  · have := Nat.lt_div_mul_add (a := R * s + γ - a) s0
    rw [add_mul, one_mul]
    exact this
  · have := (Nat.le_div_iff_mul_le s0).1 hj
    omega

/-- The projections of the slice start by two. -/
private theorem start_le {R γ e κ β a₁ a₂ a₃ : ℕ} {Ks : ℤ} (s0 : 0 < s) (R1 : 1 ≤ R)
    (γs : γ < s) (vs : κ + β < s) (l2 : a₂ < s) (l3 : a₃ < s) (p1 : 0 < a₁)
    (eq : (s : ℤ) * Ks = 2 * (R * s) + (((κ + β : ℕ) : ℤ) + γ - e) - (a₁ + a₂ + a₃ : ℕ)) :
    Ks - ((R * s + γ - a₂) / s : ℕ) - ((R * s + γ - a₃) / s : ℕ) ≤ 2 := by
  have A := (lift_bounds (R := R) (γ := γ) s0 l2 γs R1).2.1
  have B := (lift_bounds (R := R) (γ := γ) s0 l3 γs R1).2.1
  set y := (R * s + γ - a₂) / s
  set z := (R * s + γ - a₃) / s
  have Rs : s ≤ R * s := Nat.le_mul_of_pos_left s R1
  have A' : (R : ℤ) * s + γ - a₂ < y * s + s := by
    have := (Int.ofNat_lt.2 A)
    rw [Nat.cast_sub (by omega), add_mul, one_mul] at this
    push_cast at this
    exact this
  have B' : (R : ℤ) * s + γ - a₃ < z * s + s := by
    have := (Int.ofNat_lt.2 B)
    rw [Nat.cast_sub (by omega), add_mul, one_mul] at this
    push_cast at this
    exact this
  have : (s : ℤ) * (Ks - y - z) < s * 3 := by
    have split : (s : ℤ) * (Ks - y - z) = s * Ks - y * s - z * s := by ring
    push_cast at eq
    omega
  have := lt_of_mul_lt_mul_left this (Int.natCast_nonneg s)
  omega

/-- **Residues off `g` at lifts at least two**, at argument classes completing a triple off `g`. -/
private theorem off_triple [NeZero s] (P : PrivateSpanLow C f R γ e κ g β) {b₁ b₂ b₃ : ZMod g}
    (n1 : b₁ ≠ 0) (n2 : b₂ ≠ 0) (n3 : b₃ ≠ 0)
    (sumb : b₁ + b₂ + b₃ = ((κ + β : ℕ) : ZMod g) + γ - e)
    {a x j : ℕ} (as : a < s) (ab : (a : ZMod g) = b₁) (xb : (x : ZMod g) = b₂) (j2 : 2 ≤ j)
    (jX : j ≤ (R * s + γ - a) / s) :
    cycleCharge C f γ (κ + β) (a + j * s) (x : ZMod s) = 0 := by
  obtain ⟨g0, gκ, g2, vs, s0, R5⟩ := P.facts
  have gs := P.gs
  have γs := P.γs
  have es := P.es
  have R5' := P.large
  have : NeZero g := ⟨by omega⟩
  obtain ⟨h, sh⟩ := gs
  have h2 : 2 ≤ h := by
    by_contra c
    have := Nat.mul_le_mul_left g (show h ≤ 1 by omega)
    omega
  have : NeZero h := ⟨by omega⟩
  have gs := P.gs
  -- representatives
  set rep : ZMod g → ZMod h → ℕ := fun b u => b.val + u.val * g with hrep
  have rep_lt : ∀ b u, rep b u < s := fun b u => by
    have v1 := ZMod.val_lt b
    have v2 := ZMod.val_lt u
    have : (u.val + 1) * g ≤ h * g := Nat.mul_le_mul_right g v2
    rw [add_mul, one_mul, mul_comm h, ← sh] at this
    simp only [hrep]
    omega
  have rep_cls : ∀ b u, (rep b u : ZMod g) = b := fun b u => by
    simp [hrep]
  have rep_pos : ∀ b u, b ≠ 0 → 0 < rep b u := fun b u nb => by
    have : b.val ≠ 0 := fun c => nb ((ZMod.val_eq_zero b).1 c)
    simp only [hrep]
    omega
  have off_g : ∀ b u (j : ℕ), b ≠ 0 → ¬g ∣ rep b u + j * s := fun b u j nb d => by
    rw [← ZMod.natCast_eq_zero_iff] at d
    have z : (s : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 gs
    rw [Nat.cast_add, Nat.cast_mul, z, mul_zero, add_zero, rep_cls] at d
    exact nb d
  -- the legs
  set X : ZMod g → ZMod h → ℕ := fun b u => (R * s + γ - rep b u) / s with hX
  set F : ZMod g → ZMod g → ZMod h → ℤ → K := fun b b' u i =>
    cycleCharge C f γ (κ + β) (rep b u + i.toNat * s) (rep b' 0 : ZMod s) with hF
  have argument : ∀ b u (i : ℕ) b' (y : ℕ), b ≠ 0 → (y : ZMod g) = b' → i ≤ X b u →
      cycleCharge C f γ (κ + β) (rep b u + i * s) (y : ZMod s) = F b b' u i := by
    intro b u i b' y nb yb iX
    have priv := priv_of (s := s) (j := i) (rep_pos b u nb) (rep_lt b u)
    have IN := (lift_bounds s0 (rep_lt b u) γs (by omega : 1 ≤ R)).2.2 i iX
    have per : Function.Periodic (cycleCharge C f γ (κ + β) (rep b u + i * s) : ZMod s → K)
        (g : ZMod s) := fun z => P.charge_period priv IN (Or.inl (off_g b u i nb)) z
    have shift : ∀ y z : ℕ, (y : ZMod g) = z → y ≤ z →
        cycleCharge C f γ (κ + β) (rep b u + i * s) (z : ZMod s)
          = cycleCharge C f γ (κ + β) (rep b u + i * s) (y : ZMod s) := by
      intro y z yz le
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' le).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 yz)
      have : z = y + k * g := by rw [mul_comm]; omega
      rw [this, Nat.cast_add, Nat.cast_mul]
      exact per.nat_mul k _
    change _ = cycleCharge C f γ (κ + β) (rep b u + (i : ℤ).toNat * s) _
    rw [Int.toNat_natCast]
    have c : (y : ZMod g) = (rep b' 0 : ℕ) := by rw [yb, rep_cls]
    rcases le_total y (rep b' 0) with le | le
    · exact (shift _ _ c le).symm
    · exact shift _ _ c.symm le
  -- the identity on the slice
  obtain ⟨m, hm⟩ : (g : ℤ) ∣ ((κ + β : ℕ) : ℤ) + γ - e - (b₁.val + b₂.val + b₃.val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [sumb]
    push_cast
    ring
  have slice : ∀ u₁ u₂ : ZMod h, ∃ Kst : ℤ,
      (s : ℤ) * Kst = 2 * (R * s) + (((κ + β : ℕ) : ℤ) + γ - e)
          - (rep b₁ u₁ + rep b₂ u₂ + rep b₃ ((m : ZMod h) - u₁ - u₂) : ℕ) ∧
        2 * (R : ℤ) - 3 ≤ Kst ∧ Kst ≤ 2 * R + 1 := by
    intro u₁ u₂
    set u₃ := (m : ZMod h) - u₁ - u₂ with h3
    have dv : (h : ℤ) ∣ m - (u₁.val + u₂.val + u₃.val) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, h3]
      ring
    obtain ⟨q, hq⟩ := dv
    have sZ : (s : ℤ) = g * h := by exact_mod_cast sh
    have eqn : (s : ℤ) * (2 * R + q) = 2 * (R * s) + (((κ + β : ℕ) : ℤ) + γ - e)
        - (rep b₁ u₁ + rep b₂ u₂ + rep b₃ u₃ : ℕ) := by
      simp only [hrep]
      push_cast at hm hq ⊢
      linear_combination (-1 : ℤ) * hm - (g : ℤ) * hq + q * sZ
    refine ⟨2 * R + q, eqn, ?_⟩
    have l1 := rep_lt b₁ u₁
    have l2 := rep_lt b₂ u₂
    have l3 := rep_lt b₃ u₃
    have p1 := rep_pos b₁ u₁ n1
    have p2 := rep_pos b₂ u₂ n2
    have p3 := rep_pos b₃ u₃ n3
    have lo : (s : ℤ) * (-4) < s * q := by
      have : (s : ℤ) * q = (((κ + β : ℕ) : ℤ) + γ - e)
          - (rep b₁ u₁ + rep b₂ u₂ + rep b₃ u₃ : ℕ) := by linear_combination eqn
      rw [this]
      omega
    have hi : (s : ℤ) * q < s * 2 := by
      have : (s : ℤ) * q = (((κ + β : ℕ) : ℤ) + γ - e)
          - (rep b₁ u₁ + rep b₂ u₂ + rep b₃ u₃ : ℕ) := by linear_combination eqn
      rw [this]
      omega
    have sZ0 : (0 : ℤ) ≤ s := Int.natCast_nonneg _
    have := lt_of_mul_lt_mul_left lo sZ0
    have := lt_of_mul_lt_mul_left hi sZ0
    omega
  -- common slope
  have affine : ∀ u₁ u₂ : ZMod h,
      let u₃ := (m : ZMod h) - u₁ - u₂
      ∃ ξ : K, (∀ i : ℤ, 2 ≤ i → i < X b₁ u₁ → F b₁ b₂ u₁ (i + 1) - F b₁ b₂ u₁ i = ξ) ∧
        (∀ i : ℤ, 2 ≤ i → i < X b₂ u₂ → F b₂ b₃ u₂ (i + 1) - F b₂ b₃ u₂ i = ξ) ∧
        (∀ i : ℤ, 2 ≤ i → i < X b₃ u₃ → F b₃ b₁ u₃ (i + 1) - F b₃ b₁ u₃ i = ξ) := by
    intro u₁ u₂ u₃
    obtain ⟨Ks, eqK, lo, hi⟩ := slice u₁ u₂
    have B1 := lift_bounds (R := R) (γ := γ) s0 (rep_lt b₁ u₁) γs (by omega)
    have B2 := lift_bounds (R := R) (γ := γ) s0 (rep_lt b₂ u₂) γs (by omega)
    have B3 := lift_bounds (R := R) (γ := γ) s0 (rep_lt b₃ u₃) γs (by omega)
    have x1 : R - 1 ≤ X b₁ u₁ ∧ X b₁ u₁ ≤ R := B1.1
    have x2 : R - 1 ≤ X b₂ u₂ ∧ X b₂ u₂ ≤ R := B2.1
    have x3 : R - 1 ≤ X b₃ u₃ ∧ X b₃ u₃ ≤ R := B3.1
    -- the projections start by two
    have start : ∀ (a₁ a₂ a₃ : ℕ), a₁ < s → a₂ < s → a₃ < s → 0 < a₁ →
        (s : ℤ) * Ks = 2 * (R * s) + (((κ + β : ℕ) : ℤ) + γ - e) - (a₁ + a₂ + a₃ : ℕ) →
        Ks - ((R * s + γ - a₂) / s : ℕ) - ((R * s + γ - a₃) / s : ℕ) ≤ 2 :=
      fun a₁ a₂ a₃ _ l2 l3 p1 eq => start_le s0 (by omega) γs vs l2 l3 p1 eq
    have s1 := start _ _ _ (rep_lt b₁ u₁) (rep_lt b₂ u₂) (rep_lt b₃ u₃) (rep_pos b₁ u₁ n1) eqK
    have s2 := start _ _ _ (rep_lt b₂ u₂) (rep_lt b₁ u₁) (rep_lt b₃ u₃) (rep_pos b₂ u₂ n2)
      (by rw [eqK]; push_cast; ring)
    have s3 := start _ _ _ (rep_lt b₃ u₃) (rep_lt b₁ u₁) (rep_lt b₂ u₂) (rep_pos b₃ u₃ n3)
      (by rw [eqK]; push_cast; ring)
    change Ks - (X b₂ u₂ : ℕ) - (X b₃ u₃ : ℕ) ≤ 2 at s1
    change Ks - (X b₁ u₁ : ℕ) - (X b₃ u₃ : ℕ) ≤ 2 at s2
    change Ks - (X b₁ u₁ : ℕ) - (X b₂ u₂ : ℕ) ≤ 2 at s3
    obtain ⟨ξ, d1, d2, d3⟩ := common_slope (f := F b₁ b₂ u₁) (g := F b₂ b₃ u₂)
      (h := F b₃ b₁ u₃) (X := X b₁ u₁) (Y := X b₂ u₂) (Z := X b₃ u₃) (T := Ks)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by
        intro i j k i0 iX j0 jY k0 kZ sumT
        obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le i0
        obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le j0
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le k0
        have i' : i ≤ X b₁ u₁ := by omega
        have j' : j ≤ X b₂ u₂ := by omega
        have k' : k ≤ X b₃ u₃ := by omega
        rw [← argument b₁ u₁ i b₂ (rep b₂ u₂ + j * s) n1 (by
              have z : (s : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 gs
              rw [Nat.cast_add, Nat.cast_mul, z, mul_zero, add_zero, rep_cls]) i',
          ← argument b₂ u₂ j b₃ (rep b₃ u₃ + k * s) n2 (by
              have z : (s : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 gs
              rw [Nat.cast_add, Nat.cast_mul, z, mul_zero, add_zero, rep_cls]) j',
          ← argument b₃ u₃ k b₁ (rep b₁ u₁ + i * s) n3 (by
              have z : (s : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 gs
              rw [Nat.cast_add, Nat.cast_mul, z, mul_zero, add_zero, rep_cls]) k']
        refine P.triple _ _ _ (priv_of (rep_pos b₁ u₁ n1) (rep_lt b₁ u₁))
          (priv_of (rep_pos b₂ u₂ n2) (rep_lt b₂ u₂)) (priv_of (rep_pos b₃ u₃ n3) (rep_lt b₃ u₃))
          (B1.2.2 i i') (B2.2.2 j j') (B3.2.2 k k') ?_
        have : (((rep b₁ u₁ + i * s) + (rep b₂ u₂ + j * s) + (rep b₃ u₃ + k * s) + e : ℕ) : ℤ)
            = ((2 * (R * s) + γ + (κ + β) : ℕ) : ℤ) := by
          push_cast at eqK sumT ⊢
          linear_combination (s : ℤ) * sumT + eqK
        exact_mod_cast this)
    exact ⟨ξ, fun i i2 iX => d1 i (by omega) (by omega) iX,
      fun i i2 iX => d2 i (by omega) (by omega) iX, fun i i2 iX => d3 i (by omega) (by omega) iX⟩
  -- one slope for every lift of every class
  have R4 : 4 ≤ R - 1 := by omega
  have three : ∀ b u, (2 : ℤ) < (X b u : ℕ) := fun b u => by
    have B : R - 1 ≤ X b u :=
      (lift_bounds (R := R) (γ := γ) s0 (rep_lt b u) γs (by omega)).1.1
    omega
  set ξ := F b₁ b₂ 0 (2 + 1) - F b₁ b₂ 0 2 with hξ
  have at2 : ∀ u₁ u₂ : ZMod h,
      let u₃ := (m : ZMod h) - u₁ - u₂
      F b₁ b₂ u₁ (2 + 1) - F b₁ b₂ u₁ 2 = F b₂ b₃ u₂ (2 + 1) - F b₂ b₃ u₂ 2 ∧
        F b₁ b₂ u₁ (2 + 1) - F b₁ b₂ u₁ 2 = F b₃ b₁ u₃ (2 + 1) - F b₃ b₁ u₃ 2 := by
    intro u₁ u₂ u₃
    obtain ⟨η, d1, d2, d3⟩ := affine u₁ u₂
    rw [d1 2 le_rfl (three _ _), d2 2 le_rfl (three _ _), d3 2 le_rfl (three _ _)]
    exact ⟨rfl, rfl⟩
  have S2 : ∀ u₂, F b₂ b₃ u₂ (2 + 1) - F b₂ b₃ u₂ 2 = ξ := fun u₂ => ((at2 0 u₂).1).symm
  have S1 : ∀ u₁, F b₁ b₂ u₁ (2 + 1) - F b₁ b₂ u₁ 2 = ξ := fun u₁ => (at2 u₁ 0).1.trans (S2 0)
  have S3 : ∀ u₃, F b₃ b₁ u₃ (2 + 1) - F b₃ b₁ u₃ 2 = ξ := fun u₃ => by
    have e := (at2 ((m : ZMod h) - u₃) 0).2
    rw [show (m : ZMod h) - ((m : ZMod h) - u₃) - 0 = u₃ by ring] at e
    exact e.symm.trans (S1 _)
  -- affine lifts
  have line : ∀ (b b' : ZMod g) (u : ZMod h),
      (∀ i : ℤ, 2 ≤ i → i < X b u → F b b' u (i + 1) - F b b' u i = ξ) →
      ∀ i : ℤ, 2 ≤ i → i ≤ X b u →
        F b b' u i = F b b' u (R - 1 : ℕ) + ((i : K) - ((R - 1 : ℕ) : K)) * ξ := by
    intro b b' u d i i2 iX
    have B : R - 1 ≤ X b u :=
      (lift_bounds (R := R) (γ := γ) s0 (rep_lt b u) γs (by omega)).1.1
    have := affine_of_diff (f := F b b' u) (a := 2) (b := X b u) d (x := ((R - 1 : ℕ) : ℤ))
      (y := i) (by omega) (by omega) i2 iX
    rw [zsmul_eq_mul, Int.cast_sub, Int.cast_natCast] at this
    rw [← this]
    ring
  have L1 : ∀ u i, 2 ≤ i → i ≤ (X b₁ u : ℤ) →
      F b₁ b₂ u i = F b₁ b₂ u (R - 1 : ℕ) + ((i : K) - ((R - 1 : ℕ) : K)) * ξ := by
    intro u i i2 iX
    obtain ⟨η, d1, -, -⟩ := affine u 0
    have : η = ξ := (d1 2 le_rfl (three _ _)).symm.trans (S1 u)
    exact line _ _ _ (fun k k2 kX => (d1 k k2 kX).trans this) i i2 iX
  have L2 : ∀ u i, 2 ≤ i → i ≤ (X b₂ u : ℤ) →
      F b₂ b₃ u i = F b₂ b₃ u (R - 1 : ℕ) + ((i : K) - ((R - 1 : ℕ) : K)) * ξ := by
    intro u i i2 iX
    obtain ⟨η, -, d2, -⟩ := affine 0 u
    have : η = ξ := (d2 2 le_rfl (three _ _)).symm.trans (S2 u)
    exact line _ _ _ (fun k k2 kX => (d2 k k2 kX).trans this) i i2 iX
  have L3 : ∀ u i, 2 ≤ i → i ≤ (X b₃ u : ℤ) →
      F b₃ b₁ u i = F b₃ b₁ u (R - 1 : ℕ) + ((i : K) - ((R - 1 : ℕ) : K)) * ξ := by
    intro u i i2 iX
    obtain ⟨η, -, -, d3⟩ := affine ((m : ZMod h) - u) 0
    rw [show (m : ZMod h) - ((m : ZMod h) - u) - 0 = u by ring] at d3
    have : η = ξ := (d3 2 le_rfl (three _ _)).symm.trans (S3 u)
    exact line _ _ _ (fun k k2 kX => (d3 k k2 kX).trans this) i i2 iX
  -- the intercepts
  set G : ZMod g → ZMod g → ZMod h → K := fun b b' u =>
    F b b' u (R - 1 : ℕ) - ((R - 1 : ℕ) : K) * ξ - ξ * (u.val : K) / h with hG
  set c : ℤ := 2 * (R * s) + (((κ + β : ℕ) : ℤ) + γ - e) - (b₁.val + b₂.val + b₃.val : ℕ) with hc
  have sK : (s : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hK : (h : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have gK : (g : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have shK : (s : K) = g * h := by exact_mod_cast sh
  have total : ∀ u₁ u₂ : ZMod h,
      G b₁ b₂ u₁ + G b₂ b₃ u₂ + G b₃ b₁ ((m : ZMod h) - u₁ - u₂) = -(ξ * (c : K) / s) := by
    intro u₁ u₂
    set u₃ := (m : ZMod h) - u₁ - u₂ with h3
    obtain ⟨Ks, eqK, lo, hi⟩ := slice u₁ u₂
    rw [← h3] at eqK
    have x1 : R - 1 ≤ X b₁ u₁ ∧ X b₁ u₁ ≤ R :=
      (lift_bounds (R := R) (γ := γ) s0 (rep_lt b₁ u₁) γs (by omega)).1
    have x2 : R - 1 ≤ X b₂ u₂ ∧ X b₂ u₂ ≤ R :=
      (lift_bounds (R := R) (γ := γ) s0 (rep_lt b₂ u₂) γs (by omega)).1
    have x3 : R - 1 ≤ X b₃ u₃ ∧ X b₃ u₃ ≤ R :=
      (lift_bounds (R := R) (γ := γ) s0 (rep_lt b₃ u₃) γs (by omega)).1
    -- one triple of lifts on the slice
    set i : ℤ := min (R - 1 : ℕ) (Ks - 4) with hi'
    set j : ℤ := min (R - 1 : ℕ) (Ks - i - 2) with hj'
    set k : ℤ := Ks - i - j with hk'
    have i2 : 2 ≤ i := by omega
    have j2 : 2 ≤ j := by omega
    have k2 : 2 ≤ k := by omega
    have iX : i ≤ (X b₁ u₁ : ℤ) := by omega
    have jX : j ≤ (X b₂ u₂ : ℤ) := by omega
    have kX : k ≤ (X b₃ u₃ : ℤ) := by omega
    have z : F b₁ b₂ u₁ i + F b₂ b₃ u₂ j + F b₃ b₁ u₃ k = 0 := by
      obtain ⟨i', ei⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
      obtain ⟨j', ej⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
      obtain ⟨k', ek⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
      have ii : i' ≤ X b₁ u₁ := by omega
      have jj : j' ≤ X b₂ u₂ := by omega
      have kk : k' ≤ X b₃ u₃ := by omega
      have zs : (s : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 gs
      rw [ei, ej, ek,
        ← argument b₁ u₁ i' b₂ (rep b₂ u₂ + j' * s) n1
          (by rw [Nat.cast_add, Nat.cast_mul, zs, mul_zero, add_zero, rep_cls]) ii,
        ← argument b₂ u₂ j' b₃ (rep b₃ u₃ + k' * s) n2
          (by rw [Nat.cast_add, Nat.cast_mul, zs, mul_zero, add_zero, rep_cls]) jj,
        ← argument b₃ u₃ k' b₁ (rep b₁ u₁ + i' * s) n3
          (by rw [Nat.cast_add, Nat.cast_mul, zs, mul_zero, add_zero, rep_cls]) kk]
      refine P.triple _ _ _ (priv_of (rep_pos b₁ u₁ n1) (rep_lt b₁ u₁))
        (priv_of (rep_pos b₂ u₂ n2) (rep_lt b₂ u₂)) (priv_of (rep_pos b₃ u₃ n3) (rep_lt b₃ u₃))
        ((lift_bounds s0 (rep_lt b₁ u₁) γs (by omega : 1 ≤ R)).2.2 i' ii)
        ((lift_bounds s0 (rep_lt b₂ u₂) γs (by omega : 1 ≤ R)).2.2 j' jj)
        ((lift_bounds s0 (rep_lt b₃ u₃) γs (by omega : 1 ≤ R)).2.2 k' kk) ?_
      have sumT : (i' : ℤ) + j' + k' = Ks := by omega
      have : (((rep b₁ u₁ + i' * s) + (rep b₂ u₂ + j' * s) + (rep b₃ u₃ + k' * s) + e : ℕ) : ℤ)
          = ((2 * (R * s) + γ + (κ + β) : ℕ) : ℤ) := by
        push_cast at eqK sumT ⊢
        linear_combination (s : ℤ) * sumT + eqK
      exact_mod_cast this
    rw [L1 u₁ i i2 iX, L2 u₂ j j2 jX, L3 u₃ k k2 kX] at z
    have sumK : (i : K) + j + k = (Ks : K) := by
      have : i + j + k = Ks := by omega
      exact_mod_cast this
    have key : (s : K) * Ks = c - g * (u₁.val + u₂.val + u₃.val : K) := by
      have : (s : ℤ) * Ks = c - g * (u₁.val + u₂.val + u₃.val : ℕ) := by
        rw [eqK, hc]
        simp only [hrep]
        push_cast
        ring
      exact_mod_cast this
    have scaled : (Ks : K) * ξ = ξ * c / s - ξ * (u₁.val + u₂.val + u₃.val : K) / h := by
      rw [shK] at key ⊢
      field_simp
      linear_combination ξ * key
    simp only [hG]
    linear_combination z - ξ * sumK - scaled
  -- constancy and the top zero
  have C1 : ∀ x, G b₁ b₂ x = G b₁ b₂ (-1) := fun x =>
    constant_of_slice (G b₁ b₂) (G b₂ b₃) (G b₃ b₁) m _ total x (-1)
  have C2 : ∀ x, G b₂ b₃ x = G b₂ b₃ (-1) := fun x =>
    constant_of_slice (G b₂ b₃) (G b₁ b₂) (G b₃ b₁) m (-(ξ * (c : K) / s)) (fun x y => by
      have := total y x
      rw [show (m : ZMod h) - y - x = m - x - y by ring] at this
      linear_combination this) x (-1)
  have C3 : ∀ x, G b₃ b₁ x = G b₃ b₁ (-1) := fun x =>
    constant_of_slice (G b₃ b₁) (G b₁ b₂) (G b₂ b₃) m (-(ξ * (c : K) / s)) (fun x y => by
      have := total y ((m : ZMod h) - x - y)
      rw [show (m : ZMod h) - y - (m - x - y) = x by ring] at this
      linear_combination this) x (-1)
  have last : (-1 : ZMod h).val = h - 1 := by
    obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    subst hk
    rw [ZMod.val_neg_one, Nat.add_sub_cancel]
  have topG : ∀ b b' : ZMod g, b ≠ 0 → G b b' (-1) = -(ξ * (R - 1 / h)) := by
    intro b b' nb
    have big : β < rep b (-1) := by
      have : g * 2 ≤ g * h := Nat.mul_le_mul_left g h2
      have pos : b.val ≠ 0 := fun c => nb ((ZMod.val_eq_zero b).1 c)
      have l : 1 * g ≤ (h - 1) * g := Nat.mul_le_mul_right g (by omega)
      have := P.βg
      simp only [hrep, last]
      omega
    have zero : F b b' (-1) (R - 1 : ℕ) = 0 := by
      simp only [hF, Int.toNat_natCast]
      rw [Nat.add_comm (rep b (-1))]
      exact P.top big (rep_lt b (-1)) _
    simp only [hG]
    rw [zero, last, Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_sub (by omega : 1 ≤ h)]
    push_cast
    field_simp
    ring
  have ξ0 : ξ = 0 := by
    have e := total (-1) (-1)
    rw [C3 ((m : ZMod h) - -1 - -1), topG _ _ n1, topG _ _ n2, topG _ _ n3] at e
    have : ξ * ((c : K) - 3 * (R * s - g)) = 0 := by
      rw [shK] at e ⊢
      field_simp at e
      linear_combination e
    refine (mul_eq_zero.1 this).resolve_right ?_
    have ne : c - 3 * ((R : ℤ) * s - g) ≠ 0 := by
      have Rs : 5 * (s : ℤ) ≤ R * s := by exact_mod_cast R5
      have p1 := rep_pos b₁ 0 n1
      simp only [hc]
      omega
    exact_mod_cast ne
  -- conclusion
  have zeroG : ∀ u, G b₁ b₂ u = 0 := fun u => by rw [C1, topG _ _ n1, ξ0, zero_mul, neg_zero]
  set u : ZMod h := ((a / g : ℕ) : ZMod h) with hu
  have uval : u.val = a / g := by
    rw [hu, ZMod.val_natCast, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul g0, mul_comm, ← sh]
    exact as
  have arep : rep b₁ u = a := by
    have : b₁.val = a % g := by rw [← ab, ZMod.val_natCast]
    simp only [hrep, uval, this]
    exact Nat.mod_add_div' a g
  have jX' : j ≤ X b₁ u := by
    change j ≤ (R * s + γ - rep b₁ u) / s
    rw [arep]
    exact jX
  have e := argument b₁ u j b₂ x n1 xb jX'
  rw [arep] at e
  rw [e, L1 u j (by omega) (by omega)]
  have := zeroG u
  simp only [hG, ξ0, mul_zero, zero_mul, zero_div, sub_zero] at this
  rw [this, ξ0, mul_zero, add_zero]

/-- **Residues off `g` at lifts at least two**: all argument classes, by reflection and mean. -/
private theorem off_lifts [NeZero s] (P : PrivateSpanLow C f R γ e κ g β) {a j : ℕ} (as : a < s)
    (ag : ¬g ∣ a) (j2 : 2 ≤ j) (jX : j ≤ (R * s + γ - a) / s) (x : ZMod s) :
    cycleCharge C f γ (κ + β) (a + j * s) x = 0 := by
  obtain ⟨g0, gκ, g2, vs, s0, R5⟩ := P.facts
  have gs := P.gs
  have : NeZero g := ⟨by omega⟩
  have a0 : 0 < a := Nat.pos_of_ne_zero fun c => ag (c ▸ dvd_zero g)
  have priv := priv_of (s := s) (j := j) a0 as
  have IN := (lift_bounds s0 as P.γs (by have := P.large; omega : 1 ≤ R)).2.2 j jX
  have offg : ¬g ∣ a + j * s := fun d => ag ((Nat.dvd_add_left (dvd_mul_of_dvd_right gs j)).1 d)
  refine restore gs (cycleCharge C f γ (κ + β) (a + j * s))
    (((κ + β : ℕ) : ZMod s) + γ - e - (a + j * s : ℕ)) (fun y z yz => ?_)
    (P.charge_reflect _) (mean _ _) (fun y y0 yc => ?_) x
  · have per : Function.Periodic (cycleCharge C f γ (κ + β) (a + j * s) : ZMod s → K)
        (g : ZMod s) := fun w => P.charge_period priv IN (Or.inl offg) w
    have d : (g : ℕ) ∣ (z - y).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : ZMod.castHom gs (ZMod g) (z - y) = 0 := by rw [map_sub, yz, sub_self]
      rwa [ZMod.castHom_apply, ZMod.cast_eq_val] at this
    obtain ⟨k, hk⟩ := d
    have : z = y + (k : ZMod s) * g := by
      have e := ZMod.natCast_zmod_val (z - y)
      rw [hk, Nat.cast_mul] at e
      linear_combination -e
    rw [this]
    exact (per.nat_mul k y).symm
  · have yv : (y.val : ZMod g) = ZMod.castHom gs (ZMod g) y := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have cc : ZMod.castHom gs (ZMod g) (((κ + β : ℕ) : ZMod s) + γ - e - (a + j * s : ℕ))
        = ((κ + β : ℕ) : ZMod g) + γ - e - a := by
      have z : (s : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 gs
      simp only [map_sub, map_add, map_natCast]
      rw [Nat.cast_add a (j * s), Nat.cast_mul, z, mul_zero, add_zero]
    rw [cc] at yc
    have := P.off_triple (b₁ := (a : ZMod g)) (b₂ := ZMod.castHom gs (ZMod g) y)
      (b₃ := ((κ + β : ℕ) : ZMod g) + γ - e - a - ZMod.castHom gs (ZMod g) y)
      (mt (ZMod.natCast_eq_zero_iff _ _).1 ag) y0 (sub_ne_zero.2 (Ne.symm yc)) (by ring)
      (x := y.val) as rfl yv j2 jX
    rwa [ZMod.natCast_zmod_val] at this

/-- **All private residues at lifts at least two**: every top is now zero. -/
private theorem high_lifts [NeZero s] (P : PrivateSpanLow C f R γ e κ g β) {a j : ℕ} (a0 : 0 < a)
    (as : a < s) (j2 : 2 ≤ j) (jX : j ≤ (R * s + γ - a) / s) (x : ZMod s) :
    cycleCharge C f γ (κ + β) (a + j * s) x = 0 := by
  obtain ⟨g0, gκ, g2, vs, s0, R5⟩ := P.facts
  have γs := P.γs
  have es := P.es
  have R5' := P.large
  have R1 : 1 ≤ R := by omega
  refine restore (dvd_refl s) (cycleCharge C f γ (κ + β) (a + j * s))
    (((κ + β : ℕ) : ZMod s) + γ - e - (a + j * s : ℕ)) (fun y z yz => ?_)
    (P.charge_reflect _) (mean _ _) (fun y y0 yc => ?_) x
  · simp only [ZMod.castHom_self, RingHom.id_apply] at yz
    rw [yz]
  simp only [ZMod.castHom_self, RingHom.id_apply] at y0 yc
  rw [cast_leg] at yc
  set a₂ := y.val with ha₂
  set w : ZMod s := ((κ + β : ℕ) : ZMod s) + γ - e - a - y with hw
  set a₃ := w.val with ha₃
  have l2 : a₂ < s := ZMod.val_lt _
  have l3 : a₃ < s := ZMod.val_lt _
  have p2 : 0 < a₂ := Nat.pos_of_ne_zero fun c => y0 ((ZMod.val_eq_zero y).1 c)
  have p3 : 0 < a₃ := Nat.pos_of_ne_zero fun c =>
    yc (sub_eq_zero.1 ((ZMod.val_eq_zero w).1 c)).symm
  have c2 : (a₂ : ZMod s) = y := ZMod.natCast_zmod_val _
  have c3 : (a₃ : ZMod s) = w := ZMod.natCast_zmod_val _
  obtain ⟨Ks, eqK⟩ : (s : ℤ) ∣ 2 * (R * s) + (((κ + β : ℕ) : ℤ) + γ - e) - (a + a₂ + a₃ : ℕ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
      Nat.cast_add (a + a₂), Nat.cast_add a a₂, ZMod.natCast_self, mul_zero, zero_add, c2, c3, hw]
    ring
  have Kb : 2 * (R : ℤ) - 3 ≤ Ks ∧ Ks ≤ 2 * R + 1 := by
    have e1 : (s : ℤ) * (Ks - 2 * R) = (((κ + β : ℕ) : ℤ) + γ - e) - (a + a₂ + a₃ : ℕ) := by
      linear_combination -eqK
    have lo : (s : ℤ) * (-4) < s * (Ks - 2 * R) := by rw [e1]; omega
    have hi : (s : ℤ) * (Ks - 2 * R) < s * 2 := by rw [e1]; omega
    have := lt_of_mul_lt_mul_left lo (Int.natCast_nonneg s)
    have := lt_of_mul_lt_mul_left hi (Int.natCast_nonneg s)
    omega
  set X : ℕ → ℕ := fun b => (R * s + γ - b) / s with hX
  have xb : ∀ b, b < s → R - 1 ≤ X b ∧ X b ≤ R := fun b bs => (lift_bounds s0 bs γs R1).1
  have start : ∀ b₁ b₂ b₃ : ℕ, b₂ < s → b₃ < s → 0 < b₁ → b₁ + b₂ + b₃ = a + a₂ + a₃ →
      Ks - (X b₂ : ℤ) - (X b₃ : ℤ) ≤ 2 := fun b₁ b₂ b₃ h2 h3 p1 sumb =>
    start_le s0 R1 γs vs h2 h3 p1 (by rw [← eqK, sumb])
  have s1 := start a a₂ a₃ l2 l3 a0 rfl
  have s2 := start a₂ a a₃ as l3 p2 (by omega)
  have s3 := start a₃ a a₂ as l2 p3 (by omega)
  have x1 := xb a as
  have x2 := xb a₂ l2
  have x3 := xb a₃ l3
  set F : ℕ → ℕ → ℤ → K := fun b b' i =>
    cycleCharge C f γ (κ + β) (b + i.toNat * s) (b' : ZMod s) with hF
  have zeros : ∀ i j k : ℤ, 0 ≤ i → i ≤ X a → 0 ≤ j → j ≤ X a₂ → 0 ≤ k → k ≤ X a₃ →
      i + j + k = Ks → F a a₂ i + F a₂ a₃ j + F a₃ a k = 0 := by
    intro i j k i0 iX j0 jY k0 kZ sumT
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le i0
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le j0
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le k0
    simp only [hF, Int.toNat_natCast]
    have key : cycleCharge C f γ (κ + β) (a + i * s) ((a₂ + j * s : ℕ) : ZMod s)
        + cycleCharge C f γ (κ + β) (a₂ + j * s) ((a₃ + k * s : ℕ) : ZMod s)
        + cycleCharge C f γ (κ + β) (a₃ + k * s) ((a + i * s : ℕ) : ZMod s) = 0 := by
      refine P.triple _ _ _ (priv_of a0 as) (priv_of p2 l2) (priv_of p3 l3)
        ((lift_bounds s0 as γs R1).2.2 i (by change i ≤ X a; omega))
        ((lift_bounds s0 l2 γs R1).2.2 j (by change j ≤ X a₂; omega))
        ((lift_bounds s0 l3 γs R1).2.2 k (by change k ≤ X a₃; omega)) ?_
      have : (((a + i * s) + (a₂ + j * s) + (a₃ + k * s) + e : ℕ) : ℤ)
          = ((2 * (R * s) + γ + (κ + β) : ℕ) : ℤ) := by
        push_cast at eqK sumT ⊢
        linear_combination (s : ℤ) * sumT - eqK
      exact_mod_cast this
    simpa only [cast_leg] using key
  have topZero : ∀ b b' : ℕ, 0 < b → b < s → F b b' (R - 1 : ℕ) = 0 := by
    intro b b' b0 bs
    simp only [hF, Int.toNat_natCast]
    by_cases bg : g ∣ b
    · rw [Nat.add_comm b]
      have := Nat.le_of_dvd b0 bg
      exact P.top (lt_of_lt_of_le P.βg this) bs _
    · exact P.off_lifts bs bg (by omega) (by have := (xb b bs).1; exact this) _
  have van := private_legs_vanish (f := F a a₂) (g := F a₂ a₃) (h := F a₃ a) (X := X a)
    (Y := X a₂) (Z := X a₃) (T := Ks) (τ := ((R - 1 : ℕ) : ℤ)) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) zeros (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (topZero _ _ a0 as) (topZero _ _ p2 l2)
    (topZero _ _ p3 l3) (by omega)
  have := van.1 j (by omega) (by omega) (by exact_mod_cast jX)
  simpa only [hF, Int.toNat_natCast, c2] using this

/-- **Lift one.** -/
private theorem lift_one [NeZero s] (P : PrivateSpanLow C f R γ e κ g β) {a : ℕ} (a0 : 0 < a)
    (as : a < s) (x : ZMod s) : cycleCharge C f γ (κ + β) (a + 1 * s) x = 0 := by
  obtain ⟨g0, gκ, g2, vs, s0, R5⟩ := P.facts
  have γs := P.γs
  have es := P.es
  have gs := P.gs
  have γκ := P.γκ
  have βg := P.βg
  have sum_le := P.sum_le
  have R5' := P.large
  have R1 : 1 ≤ R := by omega
  have : NeZero g := ⟨by omega⟩
  have priv : ¬s ∣ a + 1 * s := priv_of a0 as
  have IN : a + 1 * s ≤ R * s + γ := by omega
  -- below `κ` the row vanishes
  rcases lt_or_ge a κ with aκ | aκ
  · exact P.charge_zero_of_rows priv (by omega) x
  have off_s : ∀ n : ℕ, ¬g ∣ n → ¬s ∣ n := fun n h d => h (gs.trans d)
  have split : ∀ n : ℕ, ¬s ∣ n → n ≤ R * s + γ → 2 * s ≤ n →
      ∀ y : ZMod s, cycleCharge C f γ (κ + β) n y = 0 := by
    intro n np nN n2 y
    have r0 : 0 < n % s := Nat.pos_of_ne_zero fun c => np (Nat.dvd_of_mod_eq_zero c)
    have rs : n % s < s := Nat.mod_lt _ s0
    have e1 : n % s + n / s * s = n := Nat.mod_add_div' n s
    have j2 : 2 ≤ n / s := (Nat.le_div_iff_mul_le s0).2 n2
    have jX : n / s ≤ (R * s + γ - n % s) / s := (Nat.le_div_iff_mul_le s0).2 (by omega)
    have := P.high_lifts r0 rs j2 jX y
    rwa [e1] at this
  by_cases kind : g ∣ a ∧ a ≠ κ
  · -- on `g` and above `κ`: every private split fits
    have av : κ + β < a := by
      obtain ⟨d, hd⟩ := Nat.dvd_sub kind.1 P.gκ
      have d0 : d ≠ 0 := by
        rintro rfl
        have := kind.2
        omega
      have := Nat.le_mul_of_pos_right g (Nat.pos_of_ne_zero d0)
      omega
    refine restore (dvd_refl s) (cycleCharge C f γ (κ + β) (a + 1 * s))
      (((κ + β : ℕ) : ZMod s) + γ - e - (a + 1 * s : ℕ)) (fun y z yz => ?_)
      (P.charge_reflect _) (mean _ _) (fun y y0 yc => ?_) x
    · simp only [ZMod.castHom_self, RingHom.id_apply] at yz
      rw [yz]
    simp only [ZMod.castHom_self, RingHom.id_apply] at y0 yc
    rw [cast_leg] at yc
    set a₂ := y.val with ha₂
    have l2 : a₂ < s := ZMod.val_lt _
    have p2 : 0 < a₂ := Nat.pos_of_ne_zero fun c => y0 ((ZMod.val_eq_zero y).1 c)
    have c2 : (a₂ : ZMod s) = y := ZMod.natCast_zmod_val _
    obtain ⟨M, hM⟩ : ∃ M, R = M + 1 := ⟨R - 1, by omega⟩
    have Rs : R * s = M * s + s := by rw [hM, add_mul, one_mul]
    have M4 : 4 * s ≤ M * s := Nat.mul_le_mul_right s (by omega)
    set I₂ := a₂ + M * s with hI₂
    set I₃ := R * s + γ + (κ + β) - e - a - a₂ with hI₃
    have I3le : I₃ ≤ R * s + γ := by omega
    have c3 : (I₃ : ZMod s) = ((κ + β : ℕ) : ZMod s) + γ - e - a - y := by
      have nat : I₃ + e + a + a₂ = R * s + γ + (κ + β) := by omega
      have := congrArg (Nat.cast : ℕ → ZMod s) nat
      push_cast [ZMod.natCast_self, c2] at this ⊢
      linear_combination this
    have p3 : ¬s ∣ I₃ := fun d => by
      rw [← ZMod.natCast_eq_zero_iff, c3] at d
      exact yc (sub_eq_zero.1 d).symm
    have key := P.triple (a + 1 * s) I₂ I₃ priv (priv_of p2 l2) p3 IN (by omega) I3le (by omega)
    have z2 := split I₂ (priv_of p2 l2) (by omega) (by omega) (I₃ : ZMod s)
    have z3 := split I₃ p3 I3le (by omega) ((a + 1 * s : ℕ) : ZMod s)
    rw [z2, z3, add_zero, add_zero, show (I₂ : ZMod s) = y by rw [hI₂, cast_leg, c2]] at key
    exact key
  · -- off `g`, or on the residue `κ`
    have kind' : ¬g ∣ a + 1 * s ∨ ((a + 1 * s : ℕ) : ZMod s) = κ := by
      rcases Classical.em (g ∣ a) with h | h
      · right
        have : a = κ := by
          by_contra c
          exact kind ⟨h, c⟩
        rw [cast_leg, this]
      · exact Or.inl fun d => h ((Nat.dvd_add_left (dvd_mul_of_dvd_right gs 1)).1 d)
    refine restore gs (cycleCharge C f γ (κ + β) (a + 1 * s))
      (((κ + β : ℕ) : ZMod s) + γ - e - (a + 1 * s : ℕ)) (fun y z yz => ?_)
      (P.charge_reflect _) (mean _ _) (fun y y0 yc => ?_) x
    · have per : Function.Periodic (cycleCharge C f γ (κ + β) (a + 1 * s) : ZMod s → K)
          (g : ZMod s) := fun w => P.charge_period priv IN kind' w
      have d : (g : ℕ) ∣ (z - y).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        have : ZMod.castHom gs (ZMod g) (z - y) = 0 := by rw [map_sub, yz, sub_self]
        rwa [ZMod.castHom_apply, ZMod.cast_eq_val] at this
      obtain ⟨k, hk⟩ := d
      have : z = y + (k : ZMod s) * g := by
        have e := ZMod.natCast_zmod_val (z - y)
        rw [hk, Nat.cast_mul] at e
        linear_combination -e
      rw [this]
      exact (per.nat_mul k y).symm
    set π := ZMod.castHom gs (ZMod g) with hπ
    have zs : (s : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 gs
    have cc : π (((κ + β : ℕ) : ZMod s) + γ - e - (a + 1 * s : ℕ))
        = ((κ + β : ℕ) : ZMod g) + γ - e - a := by
      simp only [map_sub, map_add, map_natCast]
      rw [Nat.cast_add a (1 * s), Nat.cast_mul, zs, mul_zero, add_zero]
    rw [cc] at yc
    -- the last exponent of the class below `N`
    set N := R * s + γ with hN
    set b := (π y).val with hb
    have bg : b < g := ZMod.val_lt _
    have bN : b ≤ N := by omega
    set I₂ := N - (N - b) % g with hI₂
    have low : (N - b) % g < g := Nat.mod_lt _ g0
    have low' : (N - b) % g ≤ N - b := Nat.mod_le _ _
    have c2 : (I₂ : ZMod g) = π y := by
      have : I₂ = b + g * ((N - b) / g) := by
        have := Nat.mod_add_div (N - b) g
        omega
      rw [this, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, hb,
        ZMod.natCast_zmod_val]
    set I₃ := N + (κ + β) + R * s - e - (a + 1 * s) - I₂ with hI₃
    have Rs : 5 * s ≤ R * s := R5
    have I3le : I₃ ≤ N := by omega
    have nat : I₃ + e + (a + 1 * s) + I₂ = R * s + γ + (κ + β) + R * s := by omega
    have c3 : (I₃ : ZMod g) = ((κ + β : ℕ) : ZMod g) + γ - e - a - π y := by
      have := congrArg (Nat.cast : ℕ → ZMod g) nat
      simp only [Nat.cast_add I₃, Nat.cast_add (I₃ + e), Nat.cast_add (I₃ + e + _),
        Nat.cast_add (R * s + γ + (κ + β)), Nat.cast_add (R * s + γ), Nat.cast_add (R * s),
        Nat.cast_add a, Nat.cast_mul, zs, mul_zero, zero_add, add_zero, c2] at this
      linear_combination this
    have g2' : ¬g ∣ I₂ := fun d => by
      rw [← ZMod.natCast_eq_zero_iff, c2] at d
      exact y0 d
    have g3 : ¬g ∣ I₃ := fun d => by
      rw [← ZMod.natCast_eq_zero_iff, c3] at d
      exact yc (sub_eq_zero.1 d).symm
    have key := P.triple (a + 1 * s) I₂ I₃ priv (off_s _ g2') (off_s _ g3) IN (by omega) I3le
      (by omega)
    have z2 := split I₂ (off_s _ g2') (by omega) (by omega) (I₃ : ZMod s)
    have z3 := split I₃ (off_s _ g3) I3le (by omega) ((a + 1 * s : ℕ) : ZMod s)
    rw [z2, z3, add_zero, add_zero] at key
    have per : Function.Periodic (cycleCharge C f γ (κ + β) (a + 1 * s) : ZMod s → K)
        (g : ZMod s) := fun w => P.charge_period priv IN kind' w
    have d : (g : ℕ) ∣ (y - (I₂ : ZMod s)).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : π (y - I₂) = 0 := by rw [map_sub, map_natCast, c2, sub_self]
      rwa [hπ, ZMod.castHom_apply, ZMod.cast_eq_val] at this
    obtain ⟨k, hk⟩ := d
    have : y = (I₂ : ZMod s) + (k : ZMod s) * g := by
      have e := ZMod.natCast_zmod_val (y - (I₂ : ZMod s))
      rw [hk, Nat.cast_mul] at e
      linear_combination -e
    rw [this]
    exact (per.nat_mul k _).trans key

/-- **`subsec:lag-row`, the `D = s` private legs**: every private charge vanishes. -/
theorem private_charge_zero [NeZero s] (P : PrivateSpanLow C f R γ e κ g β) {I : ℕ} (priv : ¬s ∣ I)
    (IN : I ≤ R * s + γ) (x : ZMod s) : cycleCharge C f γ (κ + β) I x = 0 := by
  obtain ⟨g0, gκ, g2, vs, s0, R5⟩ := P.facts
  have r0 : 0 < I % s := Nat.pos_of_ne_zero fun c => priv (Nat.dvd_of_mod_eq_zero c)
  have rs : I % s < s := Nat.mod_lt _ s0
  have e1 : I % s + I / s * s = I := Nat.mod_add_div' I s
  have jX : I / s ≤ (R * s + γ - I % s) / s :=
    (Nat.le_div_iff_mul_le s0).2 (Nat.le_sub_of_add_le (by linarith))
  have : I / s = 0 ∨ I / s = 1 ∨ 2 ≤ I / s := by
    generalize I / s = q
    omega
  rcases this with h | h | h
  · refine P.charge_zero_of_rows priv ?_ x
    rw [h] at e1
    omega
  · have := P.lift_one r0 rs x
    rw [h] at e1
    rwa [e1] at this
  · have := P.high_lifts r0 rs h jX x
    rwa [e1] at this

end PrivateSpanLow

/-- The hypotheses are satisfiable. -/
example : PrivateSpanLow (s := 4) (0 : ℕ → ℕ → ℚ) 0 5 0 0 2 2 0 where
  large := le_rfl
  γs := by norm_num
  es := by norm_num
  gs := by norm_num
  gκ := dvd_rfl
  sum_le := by norm_num
  γκ := by norm_num
  βg := by norm_num
  skew := by simp
  rows := by simp
  low := by simp
  period := by simp
  reflect := by simp
  triple := by simp [cycleCharge]

/-! ### On the arrays -/

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- **The private charges of the arrays vanish.**  `rows`: the rows below the lag and the whole
rows `s + i`, `0 < i < κ`.  `low`: through cost `κ` a post at a private leg has a grid mate or is
counted at `κ`.  `cycle`: `f j` is the completed `s`-cycle of grade `j` on the true positions. -/
theorem private_charges_vanish_low (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g β : ℕ} [NeZero s] (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ) (βg : β < g)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J ≤ R * s + (κ + β) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField) (period : ∀ j < β, ∀ x, f j (x + g) = f j x)
    (cycle : ∀ j < κ + β, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    {I : ℕ} (priv : ¬s ∣ I) (IN : I ≤ N) :
    (∀ x, cycleCharge (postCoeff X R s) f γ (κ + β) I x = 0) ∧
      ∀ x, x ≤ N → R * s + n + (κ + β) ≤ I + x + N → I + x ≤ R * s + n + (κ + β) →
        History.charge X Y n R s γ (κ + β) I x = 0 := by
  have g0 : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) βg
  have gκ' : g ≤ κ := Nat.le_of_dvd (by omega) gκ
  have s0 : 0 < s := by omega
  have vs : κ + β < s := by omega
  have R5 : 5 * s ≤ R * s := Nat.mul_le_mul_right s large
  -- the charge on the completed cycles
  have read : ∀ I x : ℕ, I ≤ N → x ≤ N → R * s + n + (κ + β) ≤ I + x + N →
      I + x ≤ R * s + n + (κ + β) →
      History.charge X Y n R s γ (κ + β) I x
        = cycleCharge (postCoeff X R s) f γ (κ + β) I (x : ZMod s) := by
    intro I x IN xN third total
    refine sum_congr rfl fun u hu => ?_
    have um := mem_Ioc.1 hu
    have j : κ + β - u < κ + β := by omega
    have c : ((κ + β - u : ℕ) : ℤ) = (κ + β : ℕ) - (u : ℤ) := Nat.cast_sub um.2
    have cast : ((R * s : ℕ) : ℤ) = R * s := Nat.cast_mul _ _
    have e₁ := cycle _ j (x : ℤ) (by omega) (by omega)
    have e₂ := cycle _ j ((x : ℤ) + I - R * s - u) (by omega) (by omega)
    rw [e₁, e₂]
    simp
  have P : PrivateSpanLow (postCoeff X R s) f R γ e κ g β := by
    refine
      { large := large, γs := γs, es := es, gs := gs, gκ := gκ, sum_le := sum_le, γκ := γκ
        βg := βg, period := period
        skew := fun u _ I J IJ => ?_
        rows := fun u hu I pI Il => ?_
        low := fun u hu uκ I pI Il ne => ?_
        reflect := fun j jv y => ?_
        triple := fun I₁ I₂ I₃ p1 p2 p3 n1 n2 n3 sum => ?_ }
    · unfold postCoeff
      rw [ite_eq_left (show I ≤ R * s + u by omega), ite_eq_left (show J ≤ R * s + u by omega),
        show R * s + u - I = J by omega, show R * s + u - J = I by omega, H.X_skew]
    · have um := mem_Ioc.1 hu
      unfold postCoeff
      rw [ite_eq_left (show I ≤ R * s + u by omega)]
      exact rows _ _ pI Il (by omega) (by omega)
    · have um := mem_Ioc.1 hu
      unfold postCoeff at ne
      split_ifs at ne with le
      swap
      · exact absurd rfl ne
      rcases low I (R * s + u - I) pI (by omega) (by omega) (by omega) ne with d | ⟨d, gI⟩
      · left
        have z := (ZMod.natCast_eq_zero_iff _ _).2 d
        rw [Nat.cast_sub le, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
          zero_add, sub_eq_zero] at z
        exact z.symm
      · exact Or.inr ⟨by omega, gI⟩
    · -- reflection, read at a representative in `[j, j + s)`
      set x₀ := j + (y - (j : ZMod s)).val with hx
      have lt : (y - (j : ZMod s)).val < s := ZMod.val_lt _
      have cx : (x₀ : ZMod s) = y := by
        rw [hx, Nat.cast_add, ZMod.natCast_zmod_val]
        ring
      have a := cycle j jv (x₀ : ℤ) (by omega) (by omega)
      have b := cycle j jv ((n : ℤ) + j - x₀) (by omega) (by omega)
      rw [cycleY_skew H, a] at b
      have c : (((n : ℤ) + j - x₀ : ℤ) : ZMod s) = (γ : ZMod s) - e + j - y := by
        have z : ((n + e : ℕ) : ZMod s) = ((R * s + γ : ℕ) : ZMod s) := by rw [nN, NR]
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add] at z
        push_cast [cx]
        linear_combination z
      rw [c, Int.cast_natCast, cx] at b
      exact b.symm
    · have e := charge_sum_private (γ := γ) (v := κ + β) H (R := R) (s := s) (a := I₁) (b := I₂)
        (c := I₃) (by omega) grid p1 p2 p3 (by omega) (by omega) (by omega)
      rwa [read I₁ I₂ (by omega) (by omega) (by omega) (by omega),
        read I₂ I₃ (by omega) (by omega) (by omega) (by omega),
        read I₃ I₁ (by omega) (by omega) (by omega) (by omega)] at e
  refine ⟨fun x => P.private_charge_zero priv (by omega) x, fun x xN third total => ?_⟩
  rw [read I x IN xN third total]
  exact P.private_charge_zero priv (by omega) _

end SkewExistenceAyb.Wrapped
