/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Age
import SkewExistenceAyb.Periods.FirstFull

/-!
# An independent period

The first paragraph of the proof of `lem:original-stop`.  At a grade `w` with no older carrier
coefficient, the identity is pure against the leading list `a_x = X'_{m-x,x}`, and the list `C^w`
is invariant under every active shift on the regular classes, has period `p` there, and is constant
on the sampled sites `H + ip`.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K]

/-- A list on `0, …, L` which is invariant under every `x ∈ S` on the classes `R`, where `S` is
closed under `x ↦ m - x`, consists of multiples of `p` and generates `p` modulo `m`, has period
`p` on those classes. -/
theorem eq_apply_mod_of_shifts {α : Type*} {L m p : ℕ} {S : Set ℕ} {F : ℕ → α} {R : ℕ → Prop}
    (hm : 0 < m) (hpm : p ∣ m) (hL : m ≤ L + 1) (hS : S.Nonempty)
    (hmem : ∀ x ∈ S, 0 < x ∧ x < m ∧ p ∣ x ∧ m - x ∈ S)
    (hgen : (p : ZMod m) ∈ AddSubgroup.closure ((fun x : ℕ => (x : ZMod m)) '' S))
    (hR : ∀ s t : ℕ, s % p = t % p → (R s ↔ R t))
    (hshift : ∀ x ∈ S, ∀ s, R s → s + x ≤ L → F (s + x) = F s) :
    ∀ s ≤ L, R s → F s = F (s % p) := by
  have : NeZero m := ⟨hm.ne'⟩
  have modeq : ∀ s t c : ℕ, t = s + c → p ∣ c → t % p = s % p := by
    rintro s t c rfl ⟨k, rfl⟩
    exact Nat.add_mul_mod_self_left s p k
  -- the cycle `ZMod m`
  set G : ZMod m → α := fun z => F z.val with hG
  have Rz : ∀ (z : ZMod m) (k : ℕ), p ∣ k → R z.val → R (z + (k : ZMod m)).val := by
    intro z k hk hz
    refine (hR _ z.val ?_).2 hz
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, Nat.mod_mod_of_dvd _ hpm]
    obtain ⟨c, rfl⟩ := hk
    exact Nat.add_mul_mod_self_left _ p c
  let T : AddSubmonoid (ZMod m) :=
    { carrier := {t | ∀ z, R z.val → R (z + t).val ∧ G (z + t) = G z}
      zero_mem' := fun z hz => by simpa using hz
      add_mem' := by
        intro u v hu hv z hz
        obtain ⟨h1, h2⟩ := hu z hz
        obtain ⟨h3, h4⟩ := hv (z + u) h1
        rw [← add_assoc]
        exact ⟨h3, h4.trans h2⟩ }
  have ST : ∀ x ∈ S, (x : ZMod m) ∈ T := by
    intro x hx z hz
    obtain ⟨hx0, hxm, hpx, hmx⟩ := hmem x hx
    refine ⟨Rz z x hpx hz, ?_⟩
    have hz' := z.val_lt
    have hval : (z + (x : ZMod m)).val = (z.val + x) % m := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    simp only [hG, hval]
    rcases lt_or_ge (z.val + x) m with h | h
    · rw [Nat.mod_eq_of_lt h]
      exact hshift x hx _ hz (by omega)
    have e : (z.val + x) % m = z.val + x - m := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    have hR' : R (z.val + x - m) := by
      refine (hR _ z.val ?_).2 hz
      obtain ⟨c, hc⟩ : p ∣ m - x := Nat.dvd_sub hpm hpx
      exact (modeq _ _ (p * c) (by omega) (dvd_mul_right p c)).symm
    have := hshift _ hmx _ hR' (by omega)
    rw [show z.val + x - m + (m - x) = z.val by omega] at this
    rw [e, this]
  have closed : ∀ t ∈ AddSubgroup.closure ((fun x : ℕ => (x : ZMod m)) '' S), t ∈ T := by
    intro t ht
    have neg : ∀ u ∈ T, -u ∈ T := fun u hu => by
      have h : (addOrderOf u - 1) • u = -u := by
        refine eq_neg_of_add_eq_zero_left ?_
        rw [← succ_nsmul, Nat.sub_add_cancel (addOrderOf_pos u), addOrderOf_nsmul_eq_zero]
      exact h ▸ T.nsmul_mem hu _
    let T' : AddSubgroup (ZMod m) := { T with neg_mem' := fun h => neg _ h }
    refine (AddSubgroup.closure_le T').2 ?_ ht
    rintro _ ⟨x, hx, rfl⟩
    exact ST x hx
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs hRs
    rcases lt_or_ge s m with h | h
    · have hlt : s % p < m :=
        lt_of_le_of_lt (Nat.mod_le _ _) h
      have hR0 : R (s % p) := (hR _ _ (Nat.mod_mod _ _)).2 hRs
      have hz : R ((s % p : ℕ) : ZMod m).val := by rwa [ZMod.val_natCast_of_lt hlt]
      have hk := T.nsmul_mem (closed _ hgen) (s / p)
      have := (hk _ hz).2
      have e : ((s % p : ℕ) : ZMod m) + (s / p) • (p : ZMod m) = (s : ZMod m) := by
        rw [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, mul_comm, Nat.mod_add_div]
      rw [e] at this
      simpa only [hG, ZMod.val_natCast_of_lt h, ZMod.val_natCast_of_lt hlt] using this
    · obtain ⟨x, hx⟩ := hS
      obtain ⟨hx0, hxm, hpx, -⟩ := hmem x hx
      have emod : (s - x) % p = s % p := by
        obtain ⟨c, hc⟩ := hpx
        exact (modeq (s - x) s x (by omega) ⟨c, hc⟩).symm
      have hR' : R (s - x) := (hR _ _ emod).2 hRs
      have h1 := hshift x hx (s - x) hR' (by omega)
      rw [show s - x + x = s by omega] at h1
      rw [h1, ih (s - x) (by omega) (by omega) hR', emod]

/-- The data of the independent-period paragraph: the changed tables, the leading list with its
support gcd `p`, and no older carrier coefficient through the grade `w`. -/
structure PureGrade (X Y : ℕ → ℕ → K) (n e H w p M : ℕ) : Prop where
  X_skew : ∀ i j, X i j = -X j i
  Y_skew : ∀ i j, Y i j = -Y j i
  X_zero : ∀ i, X i 0 = 0
  X_low : ∀ i j, i + j < n - H → X i j = 0
  Y_low : ∀ i j, i + j < n → Y i j = 0
  /-- `eq:polarized` on the box of span `n + e`. -/
  pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
    (∑ q ∈ range (β + 1), X α q * Y (β - q) γ + ∑ q ∈ range (α + 1), X q β * Y γ (α - q))
      + (∑ q ∈ range (γ + 1), X β q * Y (γ - q) α + ∑ q ∈ range (β + 1), X q γ * Y α (β - q))
      + (∑ q ∈ range (α + 1), X γ q * Y (α - q) β
        + ∑ q ∈ range (γ + 1), X q α * Y β (γ - q)) = 0
  /-- No older carrier coefficient at the grades `1, …, w` above the leading total. -/
  pure : ∀ i j, n - H < i + j → i + j ≤ n - H + w → X i j = 0
  H_le : H ≤ n
  m_eq : n - H = M * p
  M_ge : 3 ≤ M
  e_lt : e < p
  w_lt : w < p
  /-- The grade is below the older reach, as in `w < R`. -/
  w_le : w ≤ H + e
  /-- The leading list is supported on multiples of `p`. -/
  support : ∀ x, x ≤ n - H → X (n - H - x) x ≠ 0 → p ∣ x
  /-- The support of `a` generates. -/
  generates : AddSubgroup.closure
    {z : ZMod M | ∃ i, i < M ∧ X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod M) = z} = ⊤

namespace PureGrade

variable {X Y : ℕ → ℕ → K} {n e H w p M : ℕ}

/-- The leading list in site coordinates. -/
private theorem leading (D : PureGrade X Y n e H w p M) (x : ℕ) (hx : x ≤ n - H) :
    tabX X n H 0 (H + x) = X (n - H - x) x := by
  have := D.H_le
  unfold tabX zent
  rw [ite_eq_left (by omega)]
  congr 1 <;> omega

/-- The leading list vanishes off the multiples of `p`. -/
private theorem leading_off (D : PureGrade X Y n e H w p M) (s : ℤ) (hs : ¬(p : ℤ) ∣ s - H) :
    tabX X n H 0 s = 0 := by
  unfold tabX zent
  split_ifs with c
  swap
  · rfl
  obtain ⟨c1, c2⟩ := c
  have hH := D.H_le
  simp only [Nat.cast_zero, add_zero] at c2 ⊢
  by_contra hne
  have hx : (s - H).toNat ≤ n - H := by omega
  have h := D.support (s - H).toNat hx (by
    rwa [show n - H - (s - H).toNat = ((n : ℤ) - s).toNat by omega])
  refine hs ?_
  have : ((s - H).toNat : ℤ) = s - H := by omega
  rw [← this]
  exact Int.natCast_dvd_natCast.2 h

/-- The reflection `C^w_{n-w-k} = -C^w_k`. -/
private theorem reflect (D : PureGrade X Y n e H w p M) (k : ℤ) :
    tabC Y n w (n - w - k) = -tabC Y n w k := by
  unfold tabC
  rw [zent_skew D.Y_skew]
  congr 2 <;> ring

/-- The pure equation. -/
private theorem pure_identity (D : PureGrade X Y n e H w p M) {i j l : ℤ} (hi : -(e : ℤ) ≤ i)
    (hi' : i ≤ n) (hj : -(e : ℤ) ≤ j) (hj' : j ≤ n) (hl : -(e : ℤ) ≤ l) (hl' : l ≤ n)
    (sum : i + j + l = n + H - w) :
    tabC Y n w i * (tabX X n H 0 j + tabX X n H 0 l)
      + tabC Y n w j * (tabX X n H 0 l + tabX X n H 0 i)
      + tabC Y n w l * (tabX X n H 0 i + tabX X n H 0 j) = 0 := by
  have h := graded_identity D.X_skew D.Y_skew D.X_low D.Y_low D.pol hi hi' hj hj' hl hl' sum
  have collapse : ∀ i j l : ℤ, i + j + l = n + H - w →
      (∑ z ∈ range (w + 1), tabC Y n z i
          * (tabX X n H (w - z) j - tabX X n H (w - z) (j + i + z)))
        = tabC Y n w i * (tabX X n H 0 j + tabX X n H 0 l) := by
    intro i j l hs
    rw [sum_range_succ, sum_eq_zero, zero_add, Nat.sub_self]
    · congr 1
      rw [sub_eq_add_neg]
      congr 1
      unfold tabX
      rw [zent_skew D.X_skew, neg_neg]
      congr 1 <;> push_cast <;> omega
    intro z hz
    have hz' := mem_range.1 hz
    have hH := D.H_le
    have vanish : ∀ s : ℤ, tabX X n H (w - z) s = 0 := by
      intro s
      unfold tabX zent
      split_ifs with c
      · exact D.pure _ _ (by omega) (by omega)
      · rfl
    rw [vanish, vanish, sub_zero, mul_zero]
  dsimp only at h
  rw [collapse i j l sum, collapse j l i (by omega), collapse l i j (by omega)] at h
  exact h

/-- **Active shifts preserve `C^w` on the regular classes**, on the whole interval
`[-e, n + e - w]`. -/
theorem shift_invariant (D : PureGrade X Y n e H w p M) {x : ℕ} (hx0 : 0 < x)
    (hxm : x < n - H) (ha : X (n - H - x) x ≠ 0) {j : ℤ} (hj : -(e : ℤ) ≤ j)
    (hjx : j + x ≤ n + e - w) (reg : ¬(p : ℤ) ∣ j - H) (reg' : ¬(p : ℤ) ∣ j + w) :
    tabC Y n w (j + x) = tabC Y n w j := by
  have hH := D.H_le
  have hpx : p ∣ x := D.support x hxm.le ha
  have hxp : p ≤ x := Nat.le_of_dvd hx0 hpx
  have he := D.e_lt
  have hl : ¬(p : ℤ) ∣ (n - w - x - j : ℤ) - H := by
    intro c
    refine reg' ?_
    have hm : (p : ℤ) ∣ ((n - H : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (D.m_eq ▸ dvd_mul_left p M)
    have h := dvd_sub (dvd_sub hm (Int.natCast_dvd_natCast.2 hpx)) c
    rwa [show ((n - H : ℕ) : ℤ) - x - ((n - w - x - j : ℤ) - H) = j + w by omega] at h
  have h := D.pure_identity (i := H + x) (j := j) (l := n - w - x - j) (by omega) (by omega) hj
    (by omega) (by omega) (by omega) (by omega)
  rw [D.leading x hxm.le, D.leading_off j reg, D.leading_off _ hl] at h
  have r := D.reflect (x + j)
  rw [show (n : ℤ) - w - (x + j) = n - w - x - j by ring] at r
  rw [add_zero, mul_zero, zero_add, zero_add, add_zero, ← add_mul, r] at h
  have := (mul_eq_zero.1 h).resolve_right ha
  rw [add_comm j]
  linear_combination -this

/-- **`C^w` is constant on the sampled sites** `H + ip`, `i < M`, when `p ∤ H + w`. -/
theorem sampled_constant [CharZero K] (D : PureGrade X Y n e H w p M) (off : ¬p ∣ H + w) :
    ∀ i < M, tabC Y n w (H + (i * p : ℕ)) = tabC Y n w H := by
  have hH := D.H_le
  have hm := D.m_eq
  have he := D.e_lt
  have hw := D.w_lt
  set A : ℕ → K := fun i => X (n - H - i * p) (i * p) with hA
  set W : ℕ → K := fun i => tabC Y n w (H + (i * p : ℕ)) - tabC Y n w H with hW
  have hle : ∀ i ≤ M, i * p ≤ n - H := fun i hi => hm ▸ Nat.mul_le_mul_right p hi
  have eq : ∀ i j, i + j < M → (A i + A j) * W (i + j) = A i * W j + A j * W i := by
    intro i j hij
    have hbound : (i + j) * p + p ≤ n - H := by
      have := hle (i + j + 1) (by omega)
      rwa [Nat.add_mul, one_mul] at this
    have hsum : (i + j) * p = i * p + j * p := Nat.add_mul i j p
    have hl : ¬(p : ℤ) ∣ ((n - H : ℕ) - w - ((i + j) * p : ℕ) : ℤ) - H := by
      intro c
      refine off (Int.natCast_dvd_natCast.1 ?_)
      have h1 : (p : ℤ) ∣ ((n - H : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 (hm ▸ dvd_mul_left p M)
      have h2 : (p : ℤ) ∣ (((i + j) * p : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 (dvd_mul_left p (i + j))
      have h := dvd_sub (dvd_sub h1 h2) c
      rwa [show ((n - H : ℕ) : ℤ) - (((i + j) * p : ℕ) : ℤ)
        - (((n - H : ℕ) - w - ((i + j) * p : ℕ) : ℤ) - H) = ((H + w : ℕ) : ℤ) by
        push_cast; omega] at h
    have h := D.pure_identity (i := H + (i * p : ℕ)) (j := H + (j * p : ℕ))
      (l := ((n - H : ℕ) : ℤ) - w - ((i + j) * p : ℕ)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have r := D.reflect (H + ((i + j) * p : ℕ))
    rw [show (n : ℤ) - w - (H + ((i + j) * p : ℕ))
      = ((n - H : ℕ) : ℤ) - w - ((i + j) * p : ℕ) by omega] at r
    rw [D.leading _ (hle i (by omega)), D.leading _ (hle j (by omega)), D.leading_off _ hl,
      r] at h
    simp only [hA, hW]
    linear_combination -h
  have hA0 : A 0 = 0 := by simp only [hA, zero_mul]; exact D.X_zero _
  have hW0 : W 0 = 0 := by simp [hW]
  have hsymm : ∀ i, 0 < i → i < M → A i ≠ 0 → A (M - i) ≠ 0 := by
    intro i _ hi h
    have h1 := hle i hi.le
    have e1 : (M - i) * p = n - H - i * p := by rw [Nat.sub_mul, hm]
    simp only [hA, e1]
    rw [D.X_skew, show n - H - (n - H - i * p) = i * p by omega]
    exact neg_ne_zero.2 h
  intro i hi
  exact sub_eq_zero.1 (age_eq_zero D.M_ge hA0 hW0 hsymm D.generates eq i hi)

/-- **The period `p` of `C^w` on the regular classes** of `[-e, n + e - w]`. -/
theorem period (D : PureGrade X Y n e H w p M) {s : ℕ} (hs : s + w ≤ n + 2 * e)
    (reg : ¬(p : ℤ) ∣ (s : ℤ) - e - H) (reg' : ¬(p : ℤ) ∣ (s : ℤ) - e + w) :
    tabC Y n w ((s : ℤ) - e) = tabC Y n w (((s % p : ℕ) : ℤ) - e) := by
  have hH := D.H_le
  have hm := D.m_eq
  have he := D.e_lt
  have hwle := D.w_le
  have hw := D.w_lt
  have hp : 0 < p := by omega
  have hM := D.M_ge
  have hm0 : 0 < n - H := hm ▸ Nat.mul_pos (by omega) hp
  set S : Set ℕ := {x | 0 < x ∧ x < n - H ∧ X (n - H - x) x ≠ 0} with hS
  have hSmem : ∀ i, i < M → X (n - H - i * p) (i * p) ≠ 0 → i * p ∈ S := by
    intro i hi ha
    have h0 : i ≠ 0 := by
      rintro rfl
      exact ha (by rw [zero_mul]; exact D.X_zero _)
    refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero h0) hp, ?_, ha⟩
    rw [hm]
    exact Nat.mul_lt_mul_of_pos_right hi hp
  have hne : S.Nonempty := by
    by_contra h
    have : (⊤ : AddSubgroup (ZMod M)) ≤ ⊥ := by
      rw [← D.generates, AddSubgroup.closure_le]
      rintro _ ⟨i, hi, ha, rfl⟩
      exact absurd ⟨_, hSmem i hi ha⟩ h
    have h1 : (1 : ZMod M) = 0 := AddSubgroup.mem_bot.1 (this (AddSubgroup.mem_top _))
    have : Fact (1 < M) := ⟨by omega⟩
    exact one_ne_zero h1
  have hgen : (p : ZMod (n - H)) ∈ AddSubgroup.closure
      ((fun x : ℕ => (x : ZMod (n - H))) '' S) := by
    let φ : ZMod M →+ ZMod (n - H) :=
      ZMod.lift M ⟨zmultiplesHom (ZMod (n - H)) (p : ZMod (n - H)), by
        rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← hm,
          ZMod.natCast_self]⟩
    have hφ : ∀ i : ℕ, φ (i : ZMod M) = ((i * p : ℕ) : ZMod (n - H)) := by
      intro i
      have : φ ((i : ℤ) : ZMod M) = (i : ℤ) • (p : ZMod (n - H)) := by
        simp only [φ, ZMod.lift_coe, zmultiplesHom_apply]
      rwa [Int.cast_natCast, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul] at this
    have h1 : φ 1 = (p : ZMod (n - H)) := by
      rw [← Nat.cast_one, hφ, one_mul]
    rw [← h1]
    have h2 : (1 : ZMod M) ∈ AddSubgroup.closure
        {z : ZMod M | ∃ i, i < M ∧ X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod M) = z} := by
      rw [D.generates]
      exact AddSubgroup.mem_top _
    have h3 := AddSubgroup.mem_map_of_mem φ h2
    rw [AddMonoidHom.map_closure] at h3
    refine AddSubgroup.closure_mono ?_ h3
    rintro _ ⟨_, ⟨i, hi, ha, rfl⟩, rfl⟩
    exact ⟨i * p, hSmem i hi ha, (hφ i).symm⟩
  have key := eq_apply_mod_of_shifts (L := n + 2 * e - w) (m := n - H) (p := p) (S := S)
    (F := fun s => tabC Y n w ((s : ℤ) - e))
    (R := fun s => ¬(p : ℤ) ∣ (s : ℤ) - e - H ∧ ¬(p : ℤ) ∣ (s : ℤ) - e + w)
    hm0 (hm ▸ dvd_mul_left p M) (by omega) hne ?_ hgen ?_ ?_ s (by omega) ⟨reg, reg'⟩
  · exact key
  · rintro x ⟨hx0, hxm, ha⟩
    refine ⟨hx0, hxm, D.support x hxm.le ha, by omega, by omega, ?_⟩
    rw [D.X_skew, show n - H - (n - H - x) = x by omega]
    exact neg_ne_zero.2 ha
  · intro s t hst
    have h : (p : ℤ) ∣ (t : ℤ) - s := by
      have := Nat.modEq_iff_dvd.1 (show s ≡ t [MOD p] from hst)
      simpa using this
    have cong : ∀ c : ℤ, ((p : ℤ) ∣ (s : ℤ) - c ↔ (p : ℤ) ∣ (t : ℤ) - c) := by
      intro c
      rw [show (t : ℤ) - c = ((s : ℤ) - c) + ((t : ℤ) - s) by ring]
      exact (dvd_add_left h).symm
    have e1 := cong (e + H)
    have e2 := cong (e - w)
    simp only [← sub_sub, sub_sub_eq_add_sub, add_sub_right_comm] at e1 e2
    exact and_congr (not_congr e1) (not_congr e2)
  · rintro x ⟨hx0, hxm, ha⟩ t ⟨r1, r2⟩ ht
    rw [show ((t + x : ℕ) : ℤ) - e = ((t : ℤ) - e) + x by push_cast; ring]
    exact D.shift_invariant hx0 hxm ha (by omega) (by omega) r1 r2

end PureGrade

open SkewGluing in
/-- **The data from actual words.**  The algebraic fields of `PureGrade` hold for the changed
tables of any coequal pair; the rest are the support facts of `eq:first-lower-data`. -/
theorem PureGrade.of_coequal {F G : Diagram} {n e H w p M : ℕ} (h : Coequal F G (n + e))
    {φ : PowerSeries HField} (hφ : PowerSeries.constantCoeff φ = 0)
    (X_low : ∀ i j, i + j < n - H → substXY φ (ent h.xM) i j = 0)
    (Y_low : ∀ i j, i + j < n → substXY φ (ent h.turn.xM) i j = 0)
    (pure : ∀ i j, n - H < i + j → i + j ≤ n - H + w → substXY φ (ent h.xM) i j = 0)
    (H_le : H ≤ n) (m_eq : n - H = M * p) (M_ge : 3 ≤ M) (e_lt : e < p) (w_lt : w < p)
    (w_le : w ≤ H + e)
    (support : ∀ x, x ≤ n - H → substXY φ (ent h.xM) (n - H - x) x ≠ 0 → p ∣ x)
    (generates : AddSubgroup.closure {z : ZMod M | ∃ i, i < M
      ∧ substXY φ (ent h.xM) (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod M) = z} = ⊤) :
    PureGrade (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) n e H w p M where
  X_skew := substXY_skew φ h.ent_skew
  Y_skew := substXY_skew φ h.turn.ent_skew
  X_zero i := by
    have row : ∀ q, ent h.xM 0 q = 0 := by
      intro q
      unfold ent
      split_ifs
      · exact h.xM_zero_row _
      · rfl
    refine sum_eq_zero fun a _ => sum_eq_zero fun b hb => ?_
    have : b = 0 := by have := mem_range.1 hb; omega
    rw [this, h.ent_skew, row, neg_zero, mul_zero]
  X_low := X_low
  Y_low := Y_low
  pol _ hα _ hβ _ hγ := polarized_subst hφ (ent h.xM) (ent h.turn.xM)
    (fun _ ha _ hb _ hc => h.polarized ha hb hc) hα hβ hγ
  pure := pure
  H_le := H_le
  m_eq := m_eq
  M_ge := M_ge
  e_lt := e_lt
  w_lt := w_lt
  w_le := w_le
  support := support
  generates := generates

/-- A leading list on the diagonal `12` with support gcd `4`. -/
private def smallX (i j : ℕ) : ℚ :=
  if i = 8 ∧ j = 4 then 1 else if i = 4 ∧ j = 8 then -1 else 0

/-- `PureGrade` is satisfiable with a nonzero leading list.  Here `Y = 0`, so the list `C^w`
vanishes. -/
example : PureGrade smallX (fun _ _ => 0) 14 2 2 1 4 3 where
  X_skew i j := by
    unfold smallX
    split_ifs <;> first | (exfalso; omega) | norm_num
  Y_skew _ _ := by simp
  X_zero i := by simp [smallX]
  X_low i j h := by
    unfold smallX
    split_ifs <;> first | rfl | (exfalso; omega)
  Y_low _ _ _ := rfl
  pol _ _ _ _ _ _ := by simp
  pure i j h h' := by
    unfold smallX
    split_ifs <;> first | rfl | (exfalso; omega)
  H_le := by decide
  m_eq := by decide
  M_ge := le_rfl
  e_lt := by decide
  w_lt := by decide
  w_le := by decide
  support x _ h := by
    unfold smallX at h
    split_ifs at h with h1 h2
    · omega
    · omega
    · exact absurd rfl h
  generates := by
    refine (AddSubgroup.eq_top_iff' _).2 fun z => ?_
    have h1 : (1 : ZMod 3) ∈ AddSubgroup.closure {z : ZMod 3 | ∃ i, i < 3
        ∧ smallX (14 - 2 - i * 4) (i * 4) ≠ 0 ∧ (i : ZMod 3) = z} :=
      AddSubgroup.subset_closure ⟨1, by decide, by simp [smallX], by simp⟩
    have h := AddSubgroup.nsmul_mem _ h1 z.val
    rwa [nsmul_one, ZMod.natCast_zmod_val] at h

end SkewExistenceAyb
