/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadingStrict.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.Packets
import SkewRestorationClock.Domino.Colored
import SkewRestorationClock.Cyclic.UnitWalkProof
import Mathlib.Data.Nat.ChineseRemainder

/-!
# The subgroup of order `m` in `ℤ/pℤ`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:leading`, the proof of `q < m₀`): "work in this subgroup".

For `m ∣ p`, `iota : ℤ/mℤ → ℤ/pℤ`, `c ↦ c · (p/m)`, is an injective homomorphism onto the elements
killed by `m` (`mem_range_iota`); it preserves additive orders, and sends elements of the same
gcd class to elements of the same additive order.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {p m : ℕ}

/-- The embedding `ℤ/mℤ → ℤ/pℤ`, `1 ↦ p/m`, for `m ∣ p`. -/
noncomputable def iota (hm : m ∣ p) : ZMod m →+ ZMod p :=
  ZMod.lift m ⟨zmultiplesHom (ZMod p) ((p / m : ℕ) : ZMod p), by
    simp only [zmultiplesHom_apply, zsmul_eq_mul, Int.cast_natCast]
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hm]
    exact ZMod.natCast_self p⟩

theorem iota_natCast (hm : m ∣ p) (n : ℕ) :
    iota hm (n : ZMod m) = ((n * (p / m) : ℕ) : ZMod p) := by
  unfold iota
  rw [show (n : ZMod m) = ((n : ℤ) : ZMod m) by simp, ZMod.lift_coe]
  simp [zmultiplesHom_apply]

section Props

variable [NeZero p] (hm : m ∣ p)

include hm

theorem neZero_of_dvd : NeZero m :=
  ⟨fun h => NeZero.ne p (by rw [h] at hm; exact zero_dvd_iff.mp hm)⟩

theorem iota_injective : Function.Injective (iota hm) := by
  have : NeZero m := neZero_of_dvd hm
  rw [injective_iff_map_eq_zero]
  intro c hc
  rw [← ZMod.natCast_zmod_val c, iota_natCast, ZMod.natCast_eq_zero_iff] at hc
  obtain ⟨d, hd⟩ := hm
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h => NeZero.ne p (by rw [hd, h, mul_zero]))
  rw [hd, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne m))] at hc
  rw [← ZMod.natCast_zmod_val c, ZMod.natCast_eq_zero_iff]
  have : m * d ∣ c.val * d := hc
  rw [mul_comm m d, mul_comm c.val d] at this
  exact (Nat.mul_dvd_mul_iff_left hdpos).mp this

theorem mem_range_iota {x : ZMod p} (hx : m • x = 0) : ∃ c, iota hm c = x := by
  have : NeZero m := neZero_of_dvd hm
  obtain ⟨d, hd⟩ := hm
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h => NeZero.ne p (by rw [hd, h, mul_zero]))
  have h1 : ((m * x.val : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hx
  rw [ZMod.natCast_eq_zero_iff] at h1
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h1' : m * d ∣ m * x.val := by rw [← hd]; exact h1
  have h2 : d ∣ x.val := (Nat.mul_dvd_mul_iff_left hmpos).mp h1'
  obtain ⟨k, hk⟩ := h2
  have hpd : p / m = d := by rw [hd]; exact Nat.mul_div_cancel_left d hmpos
  refine ⟨(k : ZMod m), ?_⟩
  rw [iota_natCast ⟨d, hd⟩, hpd, show k * d = x.val by rw [hk, mul_comm], ZMod.natCast_zmod_val]

theorem addOrderOf_iota (c : ZMod m) : addOrderOf (iota hm c) = addOrderOf c :=
  addOrderOf_injective (iota hm) (iota_injective hm) c

omit [NeZero p] hm in
theorem addOrderOf_zmod_val (c : ZMod m) [NeZero m] : addOrderOf c = m / Nat.gcd c.val m := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [ZMod.addOrderOf_coe _ (NeZero.ne m), Nat.gcd_comm]

theorem addOrderOf_iota_eq_of_gcdClass {c c' : ZMod m}
    (h : SkewRestorationClock.gcdClass m c = SkewRestorationClock.gcdClass m c') :
    addOrderOf (iota hm c) = addOrderOf (iota hm c') := by
  have : NeZero m := neZero_of_dvd hm
  rw [addOrderOf_iota, addOrderOf_iota, addOrderOf_zmod_val c, addOrderOf_zmod_val c']
  unfold SkewRestorationClock.gcdClass at h
  rw [h]

theorem addOrderOf_iota_unit {c : ZMod m} (hc : IsUnit c) : addOrderOf (iota hm c) = m := by
  have : NeZero m := neZero_of_dvd hm
  rw [addOrderOf_iota, addOrderOf_zmod_val c]
  have : Nat.gcd c.val m = 1 := by
    have := (ZMod.isUnit_iff_coprime c.val m).mp (by rwa [ZMod.natCast_zmod_val])
    exact this
  rw [this, Nat.div_one]

end Props

/-- **Residue avoidance.**  For every `c` in `ℤ/mℤ` there is a unit `a` with `a + 2c` also a
unit. -/
theorem exists_two_units (m : ℕ) [NeZero m] (c : ZMod m) :
    ∃ a : ZMod m, IsUnit a ∧ IsUnit (a + 2 * c) := by
  classical
  set cv := c.val with hcv
  set a₀ : ℕ → ℕ := fun l => if l ∣ 1 + 2 * cv then 2 else 1 with ha₀
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a₀ id m.primeFactors
    (fun i hi => (Nat.prime_of_mem_primeFactors hi).ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr hij)
  have hk' : ∀ l, l.Prime → l ∣ m → ¬ l ∣ k ∧ ¬ l ∣ k + 2 * cv := by
    intro l hl hlm
    have hkl : k ≡ a₀ l [MOD l] := hk l (by simp [Nat.mem_primeFactors, hl, hlm, NeZero.ne m])
    have h1 : l ∣ k ↔ l ∣ a₀ l := hkl.dvd_iff dvd_rfl
    have h2 : l ∣ k + 2 * cv ↔ l ∣ a₀ l + 2 * cv := (hkl.add_right _).dvd_iff dvd_rfl
    by_cases hd : l ∣ 1 + 2 * cv
    · have e : a₀ l = 2 := by simp [ha₀, hd]
      rw [e] at h1 h2
      constructor
      · rw [h1]
        intro h2'
        have : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2'
        subst this
        omega
      · rw [h2]
        intro h3
        have : l ∣ 1 := by
          have h4 : 2 + 2 * cv = 1 + (1 + 2 * cv) := by ring
          rw [h4] at h3
          exact (Nat.dvd_add_left hd).mp h3
        exact hl.one_lt.ne' (Nat.dvd_one.mp this)
    · have e : a₀ l = 1 := by simp [ha₀, hd]
      rw [e] at h1 h2
      constructor
      · rw [h1]; exact fun h => hl.one_lt.ne' (Nat.dvd_one.mp h)
      · rw [h2]; exact hd
  refine ⟨(k : ZMod m), ?_, ?_⟩
  · rw [ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_of_dvd (fun l hl hlm => (hk' l hl hlm).1)).symm
  · have : (k : ZMod m) + 2 * c = ((k + 2 * cv : ℕ) : ZMod m) := by
      rw [Nat.cast_add, Nat.cast_mul, hcv, ZMod.natCast_zmod_val]; norm_num
    rw [this, ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_of_dvd (fun l hl hlm => (hk' l hl hlm).2)).symm

section Character

variable [NeZero p] {L : Type*} [Field L] {ζ : L}

/-- The character `u ↦ ζ^{c u}` of `ℤ/pℤ`. -/
def eps (ζ : L) (c : ℤ) (u : ZMod p) : L := ζ ^ (c * (u.val : ℤ))

theorem eps_ne_zero (hζ : IsPrimitiveRoot ζ p) (c : ℤ) (u : ZMod p) : eps ζ c u ≠ 0 :=
  zpow_ne_zero _ (hζ.ne_zero (Nat.pos_of_ne_zero (NeZero.ne p)).ne')

omit [NeZero p] in
theorem eps_zero (c : ℤ) : eps (p := p) ζ c 0 = 1 := by simp [eps]

theorem eps_add (hζ : IsPrimitiveRoot ζ p) (c : ℤ) (u v : ZMod p) :
    eps ζ c (u + v) = eps ζ c u * eps ζ c v := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  unfold eps
  rw [← zpow_add₀ hζ0, ZMod.val_add]
  have h1 : (((u.val + v.val) % p : ℕ) : ℤ) = ((u.val + v.val : ℕ) : ℤ) -
      p * (((u.val + v.val) / p : ℕ) : ℤ) := by
    have := Nat.mod_add_div (u.val + v.val) p
    omega
  have h2 : ζ ^ (c * (((u.val + v.val) % p : ℕ) : ℤ)) = ζ ^ (c * ((u.val + v.val : ℕ) : ℤ)) := by
    have : ζ ^ (p : ℤ) = 1 := by rw [zpow_natCast]; exact hζ.pow_eq_one
    rw [h1, mul_sub, zpow_sub₀ hζ0, show c * (p * (((u.val + v.val) / p : ℕ) : ℤ)) =
      (p : ℤ) * (c * (((u.val + v.val) / p : ℕ) : ℤ)) by ring, zpow_mul ζ (p : ℤ), this,
      one_zpow, div_one]
  rw [h2]
  congr 1
  push_cast; ring

theorem eps_neg (hζ : IsPrimitiveRoot ζ p) (c : ℤ) (u : ZMod p) :
    eps ζ c (-u) * eps ζ c u = 1 := by
  rw [← eps_add hζ, neg_add_cancel, eps_zero]

theorem eps_nsmul (hζ : IsPrimitiveRoot ζ p) (c : ℤ) (u : ZMod p) (n : ℕ) :
    eps ζ c (n • u) = eps ζ c u ^ n := by
  induction n with
  | zero => simp [eps_zero]
  | succ n ih => rw [succ_nsmul, eps_add hζ, ih, pow_succ]

/-- A character trivial on a set is trivial on the subgroup it generates. -/
theorem eps_closure (hζ : IsPrimitiveRoot ζ p) (c : ℤ) {S : Set (ZMod p)}
    (hS : ∀ y ∈ S, eps ζ c y = 1) {x : ZMod p} (hx : x ∈ AddSubgroup.closure S) :
    eps ζ c x = 1 := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact hS y hy
  | zero => exact eps_zero c
  | add a b _ _ ha hb => rw [eps_add hζ, ha, hb, one_mul]
  | neg a _ ha =>
    have := eps_neg hζ c a
    rw [ha, mul_one] at this
    exact this

end Character

section Main

variable [NeZero p] {L : Type*} [Field L] {ζ : L}

/-- **`q < m₀` of `lem:leading`.**  Let `cd` be the color data, `F`, `Gf` the red and blue leading
coefficient functions (nonzero exactly on the colors), with the twists `eq:twist` and the column
laws of the two leading levels.  If `m₀` is the largest order of a colored frequency, attained in
red, and `q` the order of the subgroup generated by the blue support, then `q < m₀`. -/
theorem blueOrder_lt (hL2 : (2 : L) ≠ 0) (hζ : IsPrimitiveRoot ζ p) (cd : ColorData p)
    (F Gf : ZMod p → L) (ch cb : ℤ)
    (hF : ∀ u, F u ≠ 0 ↔ u ∈ cd.red) (hG : ∀ u, Gf u ≠ 0 ↔ u ∈ cd.blue)
    (negR : ∀ u ∈ cd.red, -u ∈ cd.red) (negB : ∀ u ∈ cd.blue, -u ∈ cd.blue)
    (twF : ∀ u, F (-u) = -(eps ζ ch u * F u)) (twG : ∀ u, Gf (-u) = -(eps ζ cb u * Gf u))
    (Rs : ∀ u v, u ∈ cd.red → v ∈ cd.blue → v - u ∈ cd.red → F u = F (u - v))
    (Bs : ∀ u v, u ∈ cd.red → v ∈ cd.blue → v - u ∈ cd.blue → Gf v = Gf (v - u))
    {m₀ : ℕ} (hm₀ : ∃ x ∈ cd.red, addOrderOf x = m₀ ∧ ∀ y ∈ cd.red ∪ cd.blue, addOrderOf y ≤ m₀) :
    blueOrder cd < m₀ := by
  obtain ⟨hq1, hqm, hmp⟩ := leading_arith cd hm₀
  have hm0 : 0 < m₀ := Nat.pos_of_dvd_of_pos hmp (Nat.pos_of_ne_zero (NeZero.ne p))
  by_contra hge
  have hq : blueOrder cd = m₀ := le_antisymm (Nat.le_of_dvd hm0 hqm) (not_lt.mp hge)
  have hmz : NeZero m₀ := ⟨hm0.ne'⟩
  obtain ⟨x₀, hx₀R, hx₀ord, -⟩ := hm₀
  set ι := iota hmp with hι
  have hinj := iota_injective hmp
  -- primitive points are red
  have prim_red : ∀ c : ZMod m₀, IsUnit c → ι c ∈ cd.red := fun c hc =>
    cd.red_packet x₀ (ι c) (hx₀ord.trans (addOrderOf_iota_unit hmp hc).symm) hx₀R
  -- the blue-generated subgroup is the range of ι
  have hbl : ∀ y ∈ cd.blue, ∃ c, ι c = y := by
    intro y hy
    have hyc : y ∈ AddSubgroup.closure cd.blue := AddSubgroup.subset_closure hy
    apply mem_range_iota hmp
    have h1 : addOrderOf (⟨y, hyc⟩ : AddSubgroup.closure cd.blue) ∣ blueOrder cd := by
      unfold blueOrder; exact addOrderOf_dvd_natCard _
    have h2 : addOrderOf y ∣ m₀ := by
      rw [← hq]; exact (AddSubgroup.addOrderOf_coe ⟨y, hyc⟩).symm ▸ h1
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp h2
  have hrange : AddSubgroup.closure cd.blue = (iota hmp).range := by
    refine AddSubgroup.eq_of_le_of_card_ge ?_ ?_
    · rw [AddSubgroup.closure_le]
      intro y hy
      obtain ⟨c, hc⟩ := hbl y hy
      exact ⟨c, hc⟩
    · have : Nat.card (iota hmp).range = Nat.card (ZMod m₀) :=
        Nat.card_congr (AddMonoidHom.ofInjective hinj).toEquiv.symm
      rw [this, Nat.card_zmod]
      have : Nat.card (AddSubgroup.closure cd.blue) = m₀ := hq
      omega
  have eps_range : ∀ (c : ℤ), eps ζ c (ι 1) = 1 → ∀ z ∈ (iota hmp).range, eps ζ c z = 1 := by
    intro c h1 z hz
    obtain ⟨a, rfl⟩ := hz
    have ha : a = a.val • (1 : ZMod m₀) := by rw [nsmul_one, ZMod.natCast_zmod_val]
    rw [ha, map_nsmul, eps_nsmul hζ, h1, one_pow]
  have fail_blue : ∀ y' ∈ cd.blue, (∀ c : ZMod m₀, IsUnit c → ι c + y' ∉ cd.red) →
      ∀ c : ZMod m₀, IsUnit c → ι c + y' ∈ cd.blue ∧ Gf (ι c + y') = Gf y' := by
    intro y' hy' hf c hc
    have hr := prim_red c hc
    have hs := cd.sum_colored _ hr _ hy'
    have hb : ι c + y' ∈ cd.blue := hs.elim (fun h => absurd h (hf c hc)) id
    refine ⟨hb, ?_⟩
    have := Bs (ι c) (ι c + y') hr hb (by simpa using hy')
    simpa using this
  have claimA : ∀ y ∈ cd.blue, ∃ c : ZMod m₀, IsUnit c ∧ ι c + y ∈ cd.red := by
    intro y hy
    by_contra hno
    push Not at hno
    have hf' : ∀ c : ZMod m₀, IsUnit c → ι c + (-y) ∉ cd.red := by
      intro c hc hred
      have := negR _ hred
      rw [show -(ι c + -y) = ι (-c) + y by rw [map_neg]; ring] at this
      exact hno (-c) hc.neg this
    have A1 := fail_blue y hy hno 1 isUnit_one
    have A2 := fail_blue (-y) (negB y hy) hf' (-1) isUnit_one.neg
    rw [map_neg, show -ι 1 + -y = -(ι 1 + y) by ring] at A2
    have t1 := twG (ι 1 + y)
    rw [A2.2, A1.2] at t1
    have t2 := twG y
    have hGy : Gf y ≠ 0 := (hG y).mpr hy
    have e1 : eps ζ cb (ι 1 + y) = eps ζ cb y := by
      apply mul_right_cancel₀ hGy
      have : -(eps ζ cb (ι 1 + y) * Gf y) = -(eps ζ cb y * Gf y) := by rw [← t1, t2]
      exact neg_inj.mp this
    rw [eps_add hζ] at e1
    have e2 : eps ζ cb (ι 1) = 1 := by
      have h0 := eps_ne_zero hζ cb y
      apply mul_right_cancel₀ h0
      rw [one_mul]; exact e1
    have e3 : eps ζ cb y = 1 := by
      obtain ⟨c, hc⟩ := hbl y hy
      exact eps_range cb e2 y ⟨c, hc⟩
    have odd : Gf (-y) = -Gf y := by rw [twG, e3, one_mul]
    obtain ⟨cc, hcc⟩ := hbl y hy
    obtain ⟨a, ha, ha2⟩ := exists_two_units m₀ cc
    have A3 := fail_blue y hy hno a ha
    have A4 := fail_blue (-y) (negB y hy) hf' (a + 2 * cc) ha2
    rw [show ι (a + 2 * cc) + -y = ι a + y by
      rw [map_add, two_mul, map_add, hcc]; ring] at A4
    have : Gf y = -Gf y := by
      have h5 := A3.2.symm.trans A4.2
      rw [odd] at h5; exact h5
    exact hGy (by
      have h2 : (2 : L) * Gf y = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2).resolve_left hL2)
  have claimB : ∀ y ∈ cd.blue, eps ζ ch y = 1 := by
    intro y hy
    obtain ⟨c, hc, hred⟩ := claimA y hy
    have hx : ι c ∈ cd.red := prim_red c hc
    have r1 := Rs (-ι c) y (negR _ hx) hy (by rw [show y - -ι c = ι c + y by ring]; exact hred)
    have r2 := Rs (ι c + y) y hred hy (by
      rw [show y - (ι c + y) = -ι c by ring]; exact negR _ hx)
    rw [add_sub_cancel_right] at r2
    have t1 := twF (ι c)
    have t2 := twF (ι c + y)
    rw [show -ι c - y = -(ι c + y) by ring, t2, r2] at r1
    rw [t1] at r1
    have hFx : F (ι c) ≠ 0 := (hF _).mpr hx
    rw [eps_add hζ] at r1
    have : eps ζ ch (ι c) * (eps ζ ch y - 1) * F (ι c) = 0 := by linear_combination r1
    have h3 := (mul_eq_zero.mp this).resolve_right hFx
    have h4 := (mul_eq_zero.mp h3).resolve_left (eps_ne_zero hζ ch _)
    linear_combination h4
  have e_h : eps ζ ch (ι 1) = 1 := by
    apply eps_closure hζ ch claimB
    rw [hrange]; exact ⟨1, rfl⟩
  -- the walk
  have hgcd : IsGcdClassUnion (ι ⁻¹' cd.blue) := fun c c' h hc =>
    cd.blue_packet (ι c) (ι c') (addOrderOf_iota_eq_of_gcdClass hmp h) hc
  have hclos : AddSubgroup.closure (ι ⁻¹' cd.blue) = ⊤ := by
    apply AddSubgroup.map_injective hinj
    rw [AddMonoidHom.map_closure, ← AddMonoidHom.range_eq_map, ← hrange]
    rw [Set.image_preimage_eq_of_subset (fun y hy => by obtain ⟨c, hc⟩ := hbl y hy; exact ⟨c, hc⟩)]
  have hnu : ∀ s ∈ ι ⁻¹' cd.blue, ¬ IsUnit s := fun s hs hu =>
    Set.disjoint_left.mp cd.disjoint (prim_red s hu) hs
  have walk := SkewRestorationClock.unitWalkStatement m₀ (ι ⁻¹' cd.blue) hgcd hclos hnu 1 isUnit_one
  have inv : ∀ b, Relation.ReflTransGen (SkewRestorationClock.WalkStep (ι ⁻¹' cd.blue)) 1 b →
      ι b ∈ cd.red ∧ F (ι b) = F (ι 1) := by
    intro b hb
    induction hb with
    | refl => exact ⟨prim_red 1 isUnit_one, rfl⟩
    | @tail b' c' _ hstep ih =>
      obtain ⟨-, hcs, s, hs, hc⟩ := hstep
      have hs' : ι s ∈ cd.blue := hs
      have hsum := cd.sum_colored _ ih.1 _ hs'
      rw [← map_add, ← hc] at hsum
      have hred : ι c' ∈ cd.red := hsum.elim id (fun h => absurd h hcs)
      refine ⟨hred, ?_⟩
      have := Rs (ι c') (ι s) hred hs' (by
        rw [hc, map_add, show ι s - (ι b' + ι s) = -ι b' by ring]; exact negR _ ih.1)
      rw [hc, map_add, add_sub_cancel_right] at this
      rw [hc, map_add]; exact this.trans ih.2
  obtain ⟨h1, h2⟩ := inv (-1) walk
  rw [map_neg, twF, e_h, one_mul] at h2
  have hF1 : F (ι 1) ≠ 0 := (hF _).mpr (prim_red 1 isUnit_one)
  exact hF1 (by
    have h5 : (2 : L) * F (ι 1) = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp h5).resolve_left hL2)

end Main

section Coset

variable [NeZero p] {L : Type*} [Field L] {ζ : L}

/-- The blue-generated subgroup of order `m ∣ p` is the range of `iota`. -/
theorem closure_blue_eq_range (cd : ColorData p) {m : ℕ} (hmp : m ∣ p)
    (hq : blueOrder cd = m) :
    AddSubgroup.closure cd.blue = (iota hmp).range ∧ ∀ y ∈ cd.blue, ∃ c, iota hmp c = y := by
  have : NeZero m := neZero_of_dvd hmp
  have hinj := iota_injective hmp
  have hbl : ∀ y ∈ cd.blue, ∃ c, iota hmp c = y := by
    intro y hy
    have hyc : y ∈ AddSubgroup.closure cd.blue := AddSubgroup.subset_closure hy
    apply mem_range_iota hmp
    have h1 : addOrderOf (⟨y, hyc⟩ : AddSubgroup.closure cd.blue) ∣ blueOrder cd := by
      unfold blueOrder; exact addOrderOf_dvd_natCard _
    have h2 : addOrderOf y ∣ m := by
      rw [← hq]; exact (AddSubgroup.addOrderOf_coe ⟨y, hyc⟩).symm ▸ h1
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp h2
  refine ⟨?_, hbl⟩
  refine AddSubgroup.eq_of_le_of_card_ge ?_ ?_
  · rw [AddSubgroup.closure_le]
    intro y hy
    obtain ⟨c, hc⟩ := hbl y hy
    exact ⟨c, hc⟩
  · have : Nat.card (iota hmp).range = Nat.card (ZMod m) :=
      Nat.card_congr (AddMonoidHom.ofInjective hinj).toEquiv.symm
    rw [this, Nat.card_zmod]
    have : Nat.card (AddSubgroup.closure cd.blue) = m := hq
    omega

omit [Field L] in
/-- **Coset constancy.**  A red point outside the blue-generated subgroup `G` stays red on its
`G`-coset, with constant coefficient. -/
theorem coset_red (cd : ColorData p) (F : ZMod p → L)
    (negB : ∀ u ∈ cd.blue, -u ∈ cd.blue)
    (Rs : ∀ u v, u ∈ cd.red → v ∈ cd.blue → v - u ∈ cd.red → F u = F (u - v))
    (negR : ∀ u ∈ cd.red, -u ∈ cd.red) {a : ZMod p} (ha : a ∈ cd.red)
    (haG : a ∉ AddSubgroup.closure cd.blue) {g : ZMod p} (hg : g ∈ AddSubgroup.closure cd.blue) :
    a + g ∈ cd.red ∧ F (a + g) = F a := by
  have hg' : g ∈ AddSubmonoid.closure (cd.blue ∪ -cd.blue) := by
    rw [← AddSubgroup.closure_toAddSubmonoid]; exact hg
  have key : ∀ g ∈ AddSubmonoid.closure (cd.blue ∪ -cd.blue), ∀ a, a ∈ cd.red →
      a ∉ AddSubgroup.closure cd.blue → a + g ∈ cd.red ∧ F (a + g) = F a := by
    intro g hg
    induction hg using AddSubmonoid.closure_induction with
    | mem y hy =>
      intro a ha haG
      have hyb : y ∈ cd.blue := by
        rcases hy with hy | hy
        · exact hy
        · have := negB _ hy
          simpa using this
      have hs := cd.sum_colored _ ha _ hyb
      have hred : a + y ∈ cd.red := by
        refine hs.elim id (fun h => absurd ?_ haG)
        have hyG : y ∈ AddSubgroup.closure cd.blue := AddSubgroup.subset_closure hyb
        have haG' : a + y ∈ AddSubgroup.closure cd.blue := AddSubgroup.subset_closure h
        have := (AddSubgroup.closure cd.blue).sub_mem haG' hyG
        simpa using this
      refine ⟨hred, ?_⟩
      have := Rs (a + y) y hred hyb (by rw [show y - (a + y) = -a by ring]; exact negR _ ha)
      rw [add_sub_cancel_right] at this
      exact this
    | zero => intro a ha haG; rw [add_zero]; exact ⟨ha, rfl⟩
    | add x y hxm _ hx hy =>
      intro a ha haG
      obtain ⟨h1, h2⟩ := hx a ha haG
      have hxG : x ∈ AddSubgroup.closure cd.blue := by
        have hle : AddSubmonoid.closure (cd.blue ∪ -cd.blue) ≤
            (AddSubgroup.closure cd.blue).toAddSubmonoid := by
          rw [AddSubmonoid.closure_le]
          intro z hz
          rcases hz with hz | hz
          · exact AddSubgroup.subset_closure hz
          · have h1 : -z ∈ AddSubgroup.closure cd.blue := AddSubgroup.subset_closure hz
            have := (AddSubgroup.closure cd.blue).neg_mem h1
            simpa using this
        exact hle hxm
      have haG' : a + x ∉ AddSubgroup.closure cd.blue := by
        intro h
        exact haG (by simpa using (AddSubgroup.closure cd.blue).sub_mem h hxG)
      obtain ⟨h3, h4⟩ := hy (a + x) h1 haG'
      rw [← add_assoc]; exact ⟨h3, h4.trans h2⟩
  exact key g hg' a ha haG

theorem eps_trivial_G (hL2 : (2 : L) ≠ 0) (hζ : IsPrimitiveRoot ζ p) (cd : ColorData p)
    (F Gf : ZMod p → L) (ch cb : ℤ)
    (hF : ∀ u, F u ≠ 0 ↔ u ∈ cd.red) (hG : ∀ u, Gf u ≠ 0 ↔ u ∈ cd.blue)
    (negR : ∀ u ∈ cd.red, -u ∈ cd.red) (negB : ∀ u ∈ cd.blue, -u ∈ cd.blue)
    (twF : ∀ u, F (-u) = -(eps ζ ch u * F u)) (twG : ∀ u, Gf (-u) = -(eps ζ cb u * Gf u))
    (Rs : ∀ u v, u ∈ cd.red → v ∈ cd.blue → v - u ∈ cd.red → F u = F (u - v))
    (Bs : ∀ u v, u ∈ cd.red → v ∈ cd.blue → v - u ∈ cd.blue → Gf v = Gf (v - u))
    {m₀ : ℕ} (hm₀ : ∃ x ∈ cd.red, addOrderOf x = m₀ ∧ ∀ y ∈ cd.red ∪ cd.blue, addOrderOf y ≤ m₀) :
    ∀ g ∈ AddSubgroup.closure cd.blue, eps ζ ch g = 1 := by
  have hlt := blueOrder_lt hL2 hζ cd F Gf ch cb hF hG negR negB twF twG Rs Bs hm₀
  obtain ⟨hq1, hqm, hmp⟩ := leading_arith cd hm₀
  have hqp : blueOrder cd ∣ p := hqm.trans hmp
  have hq0 : 0 < blueOrder cd := by omega
  obtain ⟨hrange, -⟩ := closure_blue_eq_range cd hqp rfl
  obtain ⟨x₀, hx₀R, hx₀ord, -⟩ := hm₀
  have hx₀G : x₀ ∉ AddSubgroup.closure cd.blue := by
    intro hx
    have h1 : addOrderOf (⟨x₀, hx⟩ : AddSubgroup.closure cd.blue) ∣ blueOrder cd := by
      unfold blueOrder; exact addOrderOf_dvd_natCard _
    have h2 : addOrderOf x₀ ∣ blueOrder cd := (AddSubgroup.addOrderOf_coe ⟨x₀, hx⟩).symm ▸ h1
    rw [hx₀ord] at h2
    have := Nat.le_of_dvd hq0 h2
    omega
  have hnx₀G : -x₀ ∉ AddSubgroup.closure cd.blue := fun h => hx₀G (by
    simpa using (AddSubgroup.closure cd.blue).neg_mem h)
  have hFx : F x₀ ≠ 0 := (hF _).mpr hx₀R
  have trivG : ∀ g ∈ AddSubgroup.closure cd.blue, eps ζ ch g = 1 := by
    intro g hg
    obtain ⟨h1, h2⟩ := coset_red cd F negB Rs negR hx₀R hx₀G hg
    obtain ⟨h3, h4⟩ := coset_red cd F negB Rs negR (negR _ hx₀R) hnx₀G
      ((AddSubgroup.closure cd.blue).neg_mem hg)
    have t1 := twF (x₀ + g)
    have t2 := twF x₀
    rw [show -(x₀ + g) = -x₀ + -g by ring, h4, h2] at t1
    rw [t2, eps_add hζ] at t1
    have : eps ζ ch x₀ * (eps ζ ch g - 1) * F x₀ = 0 := by linear_combination t1
    have h5 := (mul_eq_zero.mp this).resolve_right hFx
    have h6 := (mul_eq_zero.mp h5).resolve_left (eps_ne_zero hζ ch _)
    linear_combination h6
  exact trivG

/-- **`h ≡ w (mod q)` of `lem:leading`.**  Under the hypotheses of `blueOrder_lt`, the order `q`
of the
blue-generated subgroup divides `c_h`, where `c_h = h - w` is the twist exponent of the red level.
The outside coset of the blue subgroup through a red point of order `m₀ > q` is red with constant
coefficient, and the twist forces `ζ^{c_h g} = 1` for `g` in the subgroup. -/
theorem blueOrder_dvd_twist (hL2 : (2 : L) ≠ 0) (hζ : IsPrimitiveRoot ζ p) (cd : ColorData p)
    (F Gf : ZMod p → L) (ch cb : ℤ)
    (hF : ∀ u, F u ≠ 0 ↔ u ∈ cd.red) (hG : ∀ u, Gf u ≠ 0 ↔ u ∈ cd.blue)
    (negR : ∀ u ∈ cd.red, -u ∈ cd.red) (negB : ∀ u ∈ cd.blue, -u ∈ cd.blue)
    (twF : ∀ u, F (-u) = -(eps ζ ch u * F u)) (twG : ∀ u, Gf (-u) = -(eps ζ cb u * Gf u))
    (Rs : ∀ u v, u ∈ cd.red → v ∈ cd.blue → v - u ∈ cd.red → F u = F (u - v))
    (Bs : ∀ u v, u ∈ cd.red → v ∈ cd.blue → v - u ∈ cd.blue → Gf v = Gf (v - u))
    {m₀ : ℕ} (hm₀ : ∃ x ∈ cd.red, addOrderOf x = m₀ ∧ ∀ y ∈ cd.red ∪ cd.blue, addOrderOf y ≤ m₀) :
    (blueOrder cd : ℤ) ∣ ch := by
  have hlt := blueOrder_lt hL2 hζ cd F Gf ch cb hF hG negR negB twF twG Rs Bs hm₀
  obtain ⟨hq1, hqm, hmp⟩ := leading_arith cd hm₀
  have hqp : blueOrder cd ∣ p := hqm.trans hmp
  have hq0 : 0 < blueOrder cd := by omega
  obtain ⟨hrange, -⟩ := closure_blue_eq_range cd hqp rfl
  obtain ⟨x₀, hx₀R, hx₀ord, -⟩ := hm₀
  have hx₀G : x₀ ∉ AddSubgroup.closure cd.blue := by
    intro hx
    have h1 : addOrderOf (⟨x₀, hx⟩ : AddSubgroup.closure cd.blue) ∣ blueOrder cd := by
      unfold blueOrder; exact addOrderOf_dvd_natCard _
    have h2 : addOrderOf x₀ ∣ blueOrder cd := (AddSubgroup.addOrderOf_coe ⟨x₀, hx⟩).symm ▸ h1
    rw [hx₀ord] at h2
    have := Nat.le_of_dvd hq0 h2
    omega
  have hnx₀G : -x₀ ∉ AddSubgroup.closure cd.blue := fun h => hx₀G (by
    simpa using (AddSubgroup.closure cd.blue).neg_mem h)
  have hFx : F x₀ ≠ 0 := (hF _).mpr hx₀R
  have trivG : ∀ g ∈ AddSubgroup.closure cd.blue, eps ζ ch g = 1 := by
    intro g hg
    obtain ⟨h1, h2⟩ := coset_red cd F negB Rs negR hx₀R hx₀G hg
    obtain ⟨h3, h4⟩ := coset_red cd F negB Rs negR (negR _ hx₀R) hnx₀G
      ((AddSubgroup.closure cd.blue).neg_mem hg)
    have t1 := twF (x₀ + g)
    have t2 := twF x₀
    rw [show -(x₀ + g) = -x₀ + -g by ring, h4, h2] at t1
    rw [t2, eps_add hζ] at t1
    have : eps ζ ch x₀ * (eps ζ ch g - 1) * F x₀ = 0 := by linear_combination t1
    have h5 := (mul_eq_zero.mp this).resolve_right hFx
    have h6 := (mul_eq_zero.mp h5).resolve_left (eps_ne_zero hζ ch _)
    linear_combination h6
  have hg0 : iota hqp (((1 : ℕ) : ZMod (blueOrder cd))) ∈ AddSubgroup.closure cd.blue := by
    rw [hrange]; exact ⟨_, rfl⟩
  have e := trivG _ hg0
  have hNZ : NeZero (blueOrder cd) := neZero_of_dvd hqp
  rw [iota_natCast hqp] at e
  obtain ⟨d, hd⟩ := hqp
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => NeZero.ne p (by rw [hd, h0, mul_zero]))
  have hpd : p / blueOrder cd = d := by
    have := Nat.mul_div_cancel_left d hq0
    rw [← hd] at this; exact this
  have hdlt : d < p := calc d < blueOrder cd * d := by nlinarith
    _ = p := hd.symm
  unfold eps at e
  rw [one_mul, hpd, ZMod.val_natCast, Nat.mod_eq_of_lt hdlt] at e
  have e2 := (hζ.zpow_eq_one_iff_dvd _).mp e
  rw [hd] at e2
  have e3 : ((blueOrder cd : ℤ) * d) ∣ ch * d := by
    have : ((blueOrder cd * d : ℕ) : ℤ) = (blueOrder cd : ℤ) * d := by push_cast; ring
    rw [← this]; exact e2
  exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hdpos.ne') e3

end Coset

end SkewRestorationClock.Domino
