/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedMean2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedLift2
import SkewRestorationClock.Proper.RedMean
import SkewRestorationClock.Proper.RedMeanLists
import SkewRestorationClock.Proper.RedDisjoint

/-!
# `lem:red-supply`: the mean identity from the lift-independence of the pulses

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`, proof): "Averaging the combinations separately gives the mean identity on triples
with at most one gridded input.  The rest are permutations of one residue triple with two gridded
inputs.  The mean expression is symmetric and its total over the residue plane is zero since each
pair parametrizes the plane and each factor has zero total."

For the pulse combination `Φ(x; y, z) = f(x)(β y + β z) + Σ_a g_a(x)(F̄_a y + F̄_a z)` and the
identity `Φ i j k + Φ j i k + Φ k i j = 0` at the low triples with at most one gridded entry:
* `Phi_lift`: `Φ(x + q t; d, e) = Φ(x; d, e)` for a class triple with at most one gridded entry
  (`lift_const_cls`);
* `mean_identity_one`: the mean identity `M(i, j, l) = 0` at residue triples with at most one gridded
  entry (the means of the pulses are their values at one lift, and the low lifts are available);
* `mean_identity`: also at the residue triples with two or three gridded entries (symmetry of `M` and
  total zero over the residue plane).

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino

variable {K : Type*} [Field K]

theorem sum_zl_eq (q : ℕ) [NeZero q] (f : ℤ → K) :
    ∑ r : ZMod q, zl q f r = ∑ d ∈ Finset.range q, f d := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := NeZero.pos q; omega⟩
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => f (i : ℤ)) (n + 1)

/-- The pulse combination of cost `A`: `f(x)(β y + β z) + Σ_{a<A} g_a(x)(F̄_a y + F̄_a z)`. -/
def Phi (A : ℕ) (f β : ℤ → K) (Fb g : ℕ → ℤ → K) (x y z : ℤ) : K :=
  f x * (β y + β z) + ∑ a ∈ Finset.range A, g a x * (Fb a y + Fb a z)

/-- Two of the three entries are in the gridded class `w` modulo `q`. -/
def TwoG (q : ℕ) (w i j k : ℤ) : Prop :=
  (i ≡ w [ZMOD q] ∧ j ≡ w [ZMOD q]) ∨ (i ≡ w [ZMOD q] ∧ k ≡ w [ZMOD q]) ∨
    (j ≡ w [ZMOD q] ∧ k ≡ w [ZMOD q])

theorem TwoG.perm12 {q : ℕ} {w i j k : ℤ} : TwoG q w i j k → TwoG q w j i k := by
  unfold TwoG; tauto

theorem TwoG.perm23 {q : ℕ} {w i j k : ℤ} : TwoG q w i j k → TwoG q w i k j := by
  unfold TwoG; tauto

theorem TwoG.congr {q : ℕ} {w i j k i' j' k' : ℤ} (hi : i ≡ i' [ZMOD q]) (hj : j ≡ j' [ZMOD q])
    (hk : k ≡ k' [ZMOD q]) : TwoG q w i j k → TwoG q w i' j' k' := by
  unfold TwoG
  rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
  · exact Or.inl ⟨hi.symm.trans a, hj.symm.trans b⟩
  · exact Or.inr (Or.inl ⟨hi.symm.trans a, hk.symm.trans b⟩)
  · exact Or.inr (Or.inr ⟨hj.symm.trans a, hk.symm.trans b⟩)

theorem Phi_perm {A : ℕ} {f β : ℤ → K} {Fb g : ℕ → ℤ → K} (x y z : ℤ) :
    Phi A f β Fb g x y z = Phi A f β Fb g x z y := by
  unfold Phi
  simp only [add_comm (β y), add_comm (Fb _ y)]

/-- **Lift-independence of the pulses** at class triples with at most one gridded entry. -/
theorem Phi_lift [CharZero K] {p q A : ℕ} (hp0 : 0 < p) (hq : 0 < q) (hqp : q ∣ p) {w S : ℤ}
    {f β : ℤ → K} {Fb g : ℕ → ℤ → K} (hf : ∀ x, f (x + p) = f x) (hg : ∀ a x, g a (x + p) = g a x)
    (hβ : ∀ x, β (x + q) = β x) (hFb : ∀ a x, Fb a (x + q) = Fb a x) {Λ : ℤ}
    (hΛ : 2 * (q : ℤ) ≤ Λ + 1)
    (Hbar : ∀ i j k : ℤ, i + j + k ≡ S [ZMOD p] → ¬ TwoG q w i j k →
      (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      Phi A f β Fb g i j k + Phi A f β Fb g j i k + Phi A f β Fb g k i j = 0)
    {x d e : ℤ} (hx : ¬ TwoG q w x d e) (hs : x + d + e ≡ S [ZMOD q]) (t : ℕ) :
    Phi A f β Fb g (x + t * q) d e = Phi A f β Fb g x d e := by
  have h1 : ∀ x' : ℤ, x' ≡ x [ZMOD q] → Phi A f β Fb g (x' + q) d e = Phi A f β Fb g x' d e := by
    intro x' hx'
    have hx2 : ¬ TwoG q w x' d e := fun h => hx
      (TwoG.congr hx' (Int.ModEq.refl d) (Int.ModEq.refl e) h)
    have hs2 : x' + d + e ≡ S [ZMOD q] :=
      (((hx'.add_right d).add_right e)).trans hs
    refine lift_const_cls hp0 hq hqp (Phi A f β Fb g) (fun x y z => ?_) (fun x y z => ?_)
      (fun x y z => ?_) hΛ ?_ hs2
    · simp only [Phi, hf, hg]
    · simp only [Phi, hβ, hFb]
    · simp only [Phi, hβ, hFb]
    · intro i j k hsum hid hjx hke hlow
      refine Hbar i j k hsum (fun h => hx2 ?_) hlow
      exact (TwoG.congr hid hjx hke h).perm12
  induction t with
  | zero => simp
  | succ t ih =>
    have hcl : x + (t : ℤ) * q ≡ x [ZMOD q] := Int.modEq_iff_dvd.2 ⟨-(t : ℤ), by ring⟩
    have := h1 _ hcl
    rw [show x + ((t + 1 : ℕ) : ℤ) * q = x + (t : ℤ) * q + q by push_cast; ring, this, ih]

variable {p q : ℕ}

theorem mbar_add (u v : ℤ → K) (i : ℤ) :
    mbar p q (fun X => u X + v X) i = mbar p q u i + mbar p q v i := by
  unfold mbar
  rw [Finset.sum_add_distrib, mul_add]

theorem mbar_mul_const (u : ℤ → K) (c : K) (i : ℤ) :
    mbar p q (fun X => u X * c) i = mbar p q u i * c := by
  unfold mbar
  rw [← Finset.sum_mul]
  ring

theorem mbar_sum {ι : Type*} (s : Finset ι) (u : ι → ℤ → K) (i : ℤ) :
    mbar p q (fun X => ∑ a ∈ s, u a X) i = ∑ a ∈ s, mbar p q (u a) i := by
  unfold mbar
  rw [Finset.sum_comm, Finset.mul_sum]

theorem mbar_Phi (A : ℕ) (f β : ℤ → K) (Fb g : ℕ → ℤ → K) (i y z : ℤ) :
    mbar p q (fun X => Phi A f β Fb g X y z) i =
      mbar p q f i * (β y + β z) + ∑ a ∈ Finset.range A, mbar p q (g a) i * (Fb a y + Fb a z) := by
  unfold Phi
  rw [mbar_add, mbar_mul_const, mbar_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mbar_mul_const _ _ _

theorem zl_eq_of_modEq {u : ℤ → K} (hu : ∀ x, u (x + q) = u x) {X : ℤ} (r : ZMod q)
    (hX : X ≡ (r.val : ℤ) [ZMOD q]) : zl q u r = u X := by
  unfold zl
  exact per_eq_of_modEq hu hX.symm

theorem modEq_iff_zmod {a b : ℤ} : a ≡ b [ZMOD q] ↔ ((a : ℤ) : ZMod q) = ((b : ℤ) : ZMod q) :=
  (ZMod.intCast_eq_intCast_iff a b q).symm

/-- The mean expression `M(i, j, l)` of the induction at a residue triple. -/
noncomputable def Mean [NeZero q] (p A : ℕ) (f β : ℤ → K) (Fb g : ℕ → ℤ → K) (i j l : ZMod q) : K :=
  ysymG (zl q (mbar p q f)) (zl q β) i j l +
    ∑ a ∈ Finset.range A, ysymG (zl q (Fb a)) (zl q (mbar p q (g a))) i j l

/-- **The mean identity at residue triples with at most one gridded entry.** -/
theorem mean_identity_one [CharZero K] [NeZero q] {A : ℕ} (hp0 : 0 < p) (hqp : q ∣ p) {w S : ℤ}
    {f β : ℤ → K} {Fb g : ℕ → ℤ → K} (hf : ∀ x, f (x + p) = f x)
    (hg : ∀ a x, g a (x + p) = g a x) (hβ : ∀ x, β (x + q) = β x)
    (hFb : ∀ a x, Fb a (x + q) = Fb a x) {Λ : ℤ} (hΛ : 2 * (q : ℤ) ≤ Λ + 1)
    (Hbar : ∀ i j k : ℤ, i + j + k ≡ S [ZMOD p] → ¬ TwoG q w i j k →
      (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      Phi A f β Fb g i j k + Phi A f β Fb g j i k + Phi A f β Fb g k i j = 0)
    {i j l : ZMod q} (hs : i + j + l = (S : ZMod q))
    (h2 : ¬ ((i = (w : ZMod q) ∧ j = (w : ZMod q)) ∨ (i = (w : ZMod q) ∧ l = (w : ZMod q)) ∨
      (j = (w : ZMod q) ∧ l = (w : ZMod q)))) :
    Mean p A f β Fb g i j l = 0 := by
  have hq : 0 < q := NeZero.pos q
  set I : ℤ := (i.val : ℤ) with hIdef
  set J : ℤ := (j.val : ℤ) with hJdef
  set L : ℤ := S - I - J with hLdef
  have hI : (I : ZMod q) = i := by simp [hIdef]
  have hJ : (J : ZMod q) = j := by simp [hJdef]
  have hL : (L : ZMod q) = l := by
    simp only [hLdef, Int.cast_sub, hI, hJ]
    linear_combination -hs
  have hIm : I ≡ (i.val : ℤ) [ZMOD q] := Int.ModEq.refl _
  have hJm : J ≡ (j.val : ℤ) [ZMOD q] := Int.ModEq.refl _
  have hLm : L ≡ (l.val : ℤ) [ZMOD q] := by
    rw [modEq_iff_zmod, hL]; simp
  have hTwo : ¬ TwoG q w I J L := by
    unfold TwoG
    simp only [modEq_iff_zmod, hI, hJ, hL]
    exact h2
  have hsumIJL : I + J + L ≡ S [ZMOD p] := by
    rw [show I + J + L = S by rw [hLdef]; ring]
  have hlowI : LowRep p Λ I := ⟨I, Int.ModEq.refl _, by positivity, by
    have := ZMod.val_lt i
    have : (i.val : ℤ) < q := by exact_mod_cast this
    omega⟩
  have hH := Hbar I J L hsumIJL hTwo (Or.inl hlowI)
  -- the pulses are their means
  have hPul : ∀ x y z : ℤ, ¬ TwoG q w x y z → x + y + z ≡ S [ZMOD q] →
      mbar p q f x * (β y + β z) + ∑ a ∈ Finset.range A, mbar p q (g a) x * (Fb a y + Fb a z) =
        Phi A f β Fb g x y z := by
    intro x y z hx hs'
    rw [← mbar_Phi]
    exact mbar_eq_of_periodic hq hqp hp0 (fun t => Phi_lift hp0 hq hqp hf hg hβ hFb hΛ Hbar hx hs' t)
  have hsq : I + J + L ≡ S [ZMOD q] := hsumIJL.of_dvd (by exact_mod_cast hqp)
  have hP1 := hPul I J L hTwo hsq
  have hP2 := hPul J I L (fun h => hTwo (TwoG.perm12 h)) (by
    rw [show J + I + L = I + J + L by ring]; exact hsq)
  have hP3 := hPul L I J (fun h => hTwo (by
      unfold TwoG at h ⊢; tauto)) (by rw [show L + I + J = I + J + L by ring]; exact hsq)
  rw [← hP1, ← hP2, ← hP3] at hH
  have hmf := mbar_periodic hq hqp hf
  have hmg : ∀ a, ∀ x, mbar p q (g a) (x + q) = mbar p q (g a) x := fun a =>
    mbar_periodic hq hqp (hg a)
  have zf : ∀ (r : ZMod q) (X : ℤ), X ≡ (r.val : ℤ) [ZMOD q] → zl q (mbar p q f) r = mbar p q f X :=
    fun r X hX => zl_eq_of_modEq hmf r hX
  have zb : ∀ (r : ZMod q) (X : ℤ), X ≡ (r.val : ℤ) [ZMOD q] → zl q β r = β X :=
    fun r X hX => zl_eq_of_modEq hβ r hX
  have zF : ∀ a (r : ZMod q) (X : ℤ), X ≡ (r.val : ℤ) [ZMOD q] → zl q (Fb a) r = Fb a X :=
    fun a r X hX => zl_eq_of_modEq (hFb a) r hX
  have zg : ∀ a (r : ZMod q) (X : ℤ), X ≡ (r.val : ℤ) [ZMOD q] →
      zl q (mbar p q (g a)) r = mbar p q (g a) X :=
    fun a r X hX => zl_eq_of_modEq (hmg a) r hX
  unfold Mean
  simp only [ysymG, zf i I hIm, zf j J hJm, zf l L hLm, zb i I hIm, zb j J hJm, zb l L hLm,
    zF _ i I hIm, zF _ j J hJm, zF _ l L hLm, zg _ i I hIm, zg _ j J hJm, zg _ l L hLm]
  have hsumeq : ∑ a ∈ Finset.range A, (Fb a I * (mbar p q (g a) J + mbar p q (g a) L) +
      Fb a J * (mbar p q (g a) I + mbar p q (g a) L) +
        Fb a L * (mbar p q (g a) I + mbar p q (g a) J)) =
      ∑ a ∈ Finset.range A, mbar p q (g a) I * (Fb a J + Fb a L) +
        ∑ a ∈ Finset.range A, mbar p q (g a) J * (Fb a I + Fb a L) +
        ∑ a ∈ Finset.range A, mbar p q (g a) L * (Fb a I + Fb a J) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsumeq]
  linear_combination hH

theorem Mean_perm12 [NeZero q] (p A : ℕ) (f β : ℤ → K) (Fb g : ℕ → ℤ → K) (i j l : ZMod q) :
    Mean p A f β Fb g i j l = Mean p A f β Fb g j i l := by
  have e : ∀ (u v : ZMod q → K) (i j l : ZMod q), ysymG u v i j l = ysymG u v j i l := by
    intros; unfold ysymG; ring
  unfold Mean
  rw [e (zl q (mbar p q f)) (zl q β) i j l]
  congr 1
  exact Finset.sum_congr rfl fun a _ => e _ _ _ _ _

theorem Mean_perm23 [NeZero q] (p A : ℕ) (f β : ℤ → K) (Fb g : ℕ → ℤ → K) (i j l : ZMod q) :
    Mean p A f β Fb g i j l = Mean p A f β Fb g i l j := by
  have e : ∀ (u v : ZMod q → K) (i j l : ZMod q), ysymG u v i j l = ysymG u v i l j := by
    intros; unfold ysymG; ring
  unfold Mean
  rw [e (zl q (mbar p q f)) (zl q β) i j l]
  congr 1
  exact Finset.sum_congr rfl fun a _ => e _ _ _ _ _

theorem sum_cv_zero [NeZero q] (f g : ZMod q → K) (hf : ∑ i, f i = 0) : ∑ u, cv f g u = 0 := by
  unfold cv
  rw [Finset.sum_comm]
  have : ∀ i, ∑ u, f i * g (u - i) = f i * ∑ u, g u := fun i => by
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ => rfl)
  simp only [this, ← Finset.sum_mul, hf, zero_mul]

theorem Mean_total [CharZero K] [NeZero q] {A : ℕ} {p : ℕ} {f β : ℤ → K} {Fb g : ℕ → ℤ → K}
    (hfsum : ∑ d ∈ Finset.range q, mbar p q f d = 0)
    (hgsum : ∀ a, ∑ d ∈ Finset.range q, mbar p q (g a) d = 0)
    (hβsum : ∑ d ∈ Finset.range q, β d = 0) (hFbsum : ∀ a, ∑ d ∈ Finset.range q, Fb a d = 0)
    (κ : ZMod q) : ∑ i, ∑ j, Mean p A f β Fb g i j (κ - i - j) = 0 := by
  have hs1 : ∑ r, zl q (mbar p q f) r = 0 := by rw [sum_zl_eq]; exact hfsum
  have hs2 : ∑ r, zl q β r = 0 := by rw [sum_zl_eq]; exact hβsum
  have hs3 : ∀ a, ∑ r, zl q (Fb a) r = 0 := fun a => by rw [sum_zl_eq]; exact hFbsum a
  have hs4 : ∀ a, ∑ r, zl q (mbar p q (g a)) r = 0 := fun a => by rw [sum_zl_eq]; exact hgsum a
  have h1 : ∀ i, ∑ j, Mean p A f β Fb g i j (κ - i - j) =
      ∑ u, Mean p A f β Fb g i (u - i) (κ - u) := fun i =>
    Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun j => by
      simp only [Equiv.coe_addLeft, add_sub_cancel_left]
      congr 1; ring)
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ u, ∑ i, Mean p A f β Fb g i (u - i) (κ - u) =
      2 * (cv (zl q (mbar p q f)) (zl q β) u +
        ∑ a ∈ Finset.range A, cv (zl q (Fb a)) (zl q (mbar p q (g a))) u) := fun u => by
    unfold Mean
    rw [Finset.sum_add_distrib, sum_ysym_plane _ _ hs1 hs2, Finset.sum_comm, mul_add,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => sum_ysym_plane _ _ (hs3 a) (hs4 a) u (κ - u)
  simp only [h2]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_cv_zero _ _ hs1, Finset.sum_comm]
  have : ∀ a ∈ Finset.range A, ∑ u, cv (zl q (Fb a)) (zl q (mbar p q (g a))) u = 0 :=
    fun a _ => sum_cv_zero _ _ (hs3 a)
  rw [Finset.sum_eq_zero this]
  simp

theorem sum_sum_ite [NeZero q] (a b : ZMod q) (μ : K) :
    ∑ x : ZMod q, ∑ y : ZMod q, (if x = a then (if y = b then μ else 0) else 0) = μ := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

/-- **The mean identity at every residue triple.** -/
theorem mean_identity [CharZero K] [NeZero q] {A : ℕ} (hp0 : 0 < p) (hqp : q ∣ p) {w S : ℤ}
    {f β : ℤ → K} {Fb g : ℕ → ℤ → K} (hf : ∀ x, f (x + p) = f x)
    (hg : ∀ a x, g a (x + p) = g a x) (hβ : ∀ x, β (x + q) = β x)
    (hFb : ∀ a x, Fb a (x + q) = Fb a x) {Λ : ℤ} (hΛ : 2 * (q : ℤ) ≤ Λ + 1)
    (Hbar : ∀ i j k : ℤ, i + j + k ≡ S [ZMOD p] → ¬ TwoG q w i j k →
      (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      Phi A f β Fb g i j k + Phi A f β Fb g j i k + Phi A f β Fb g k i j = 0)
    (hfsum : ∑ d ∈ Finset.range q, mbar p q f d = 0)
    (hgsum : ∀ a, ∑ d ∈ Finset.range q, mbar p q (g a) d = 0)
    (hβsum : ∑ d ∈ Finset.range q, β d = 0) (hFbsum : ∀ a, ∑ d ∈ Finset.range q, Fb a d = 0)
    (i j l : ZMod q) (hs : i + j + l = (S : ZMod q)) : Mean p A f β Fb g i j l = 0 := by
  classical
  set wz : ZMod q := (w : ZMod q) with hwz
  set κ : ZMod q := (S : ZMod q) with hκ
  set l0 : ZMod q := κ - wz - wz with hl0
  have hM1 : ∀ i j l : ZMod q, i + j + l = κ →
      ¬ ((i = wz ∧ j = wz) ∨ (i = wz ∧ l = wz) ∨ (j = wz ∧ l = wz)) →
        Mean p A f β Fb g i j l = 0 := fun i j l hs h2 =>
    mean_identity_one hp0 hqp hf hg hβ hFb hΛ Hbar hs h2
  -- the three permutations of the doubly gridded triple
  set μ := Mean p A f β Fb g wz wz l0 with hμ
  have hμ2 : Mean p A f β Fb g wz l0 wz = μ := (Mean_perm23 p A f β Fb g wz wz l0).symm
  have hμ3 : Mean p A f β Fb g l0 wz wz = μ :=
    (Mean_perm12 p A f β Fb g l0 wz wz).trans hμ2
  have htot := Mean_total (A := A) hfsum hgsum hβsum hFbsum κ
  -- pointwise form on the residue plane
  have hpt : ∀ i j : ZMod q, Mean p A f β Fb g i j (κ - i - j) =
      if (i = wz ∧ j = wz) ∨ (i = wz ∧ j = l0) ∨ (i = l0 ∧ j = wz) then μ else 0 := by
    intro i j
    split_ifs with hc
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; rfl
      · subst h1; subst h2
        have : κ - wz - l0 = wz := by rw [hl0]; ring
        rw [this]; exact hμ2
      · subst h1; subst h2
        have : κ - l0 - wz = wz := by rw [hl0]; ring
        rw [this]; exact hμ3
    · apply hM1 i j (κ - i - j) (by ring)
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hc (Or.inl ⟨h1, h2⟩)
      · apply hc; right; left
        refine ⟨h1, ?_⟩
        rw [hl0]
        linear_combination -h2 - h1
      · apply hc; right; right
        refine ⟨?_, h1⟩
        rw [hl0]
        linear_combination -h2 - h1
  simp only [hpt] at htot
  have hμ0 : μ = 0 := by
    by_cases hl : l0 = wz
    · have hc : ∀ i j : ZMod q, ((i = wz ∧ j = wz) ∨ (i = wz ∧ j = l0) ∨ (i = l0 ∧ j = wz)) ↔
          (i = wz ∧ j = wz) := fun i j => by rw [hl]; tauto
      simp only [hc, ite_and] at htot
      rwa [sum_sum_ite] at htot
    · have hpt3 : ∀ i j : ZMod q,
          (if (i = wz ∧ j = wz) ∨ (i = wz ∧ j = l0) ∨ (i = l0 ∧ j = wz) then μ else 0) =
            (if i = wz then (if j = wz then μ else 0) else 0) +
            (if i = wz then (if j = l0 then μ else 0) else 0) +
            (if i = l0 then (if j = wz then μ else 0) else 0) := by
        intro i j
        have hne : wz ≠ l0 := fun h => hl h.symm
        by_cases h1 : i = wz <;> by_cases h2 : j = wz <;> by_cases h3 : j = l0 <;>
          by_cases h4 : i = l0 <;>
          first
          | (exfalso; exact hne (h1.symm.trans h4))
          | (exfalso; exact hne (h2.symm.trans h3))
          | simp [h1, h2, h3, h4, hne, hne.symm]
      simp only [hpt3, Finset.sum_add_distrib] at htot
      rw [sum_sum_ite, sum_sum_ite, sum_sum_ite] at htot
      have h3 : (3 : K) * μ = 0 := by linear_combination htot
      exact (mul_eq_zero.1 h3).resolve_left (by norm_num)
  by_cases h2 : (i = wz ∧ j = wz) ∨ (i = wz ∧ l = wz) ∨ (j = wz ∧ l = wz)
  · rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : l = l0 := by rw [hl0]; linear_combination hs - h1 - h2
      subst h1 h2; rw [this]; exact hμ0
    · have : j = l0 := by rw [hl0]; linear_combination hs - h1 - h2
      subst h1 h2; rw [this]; rw [hμ2]; exact hμ0
    · have : i = l0 := by rw [hl0]; linear_combination hs - h1 - h2
      subst h1 h2; rw [this]; rw [hμ3]; exact hμ0
  · exact hM1 i j l hs h2

end SkewRestorationClock.Proper
