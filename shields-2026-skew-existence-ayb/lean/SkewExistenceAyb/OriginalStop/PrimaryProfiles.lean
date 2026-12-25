/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.PrimaryColumn

/-!
# The older cycle of the positive primary

The leading cycle of `eq:first-lower-data` on the quotient by `d`, from the stage
`Boxes.Stage` of the older spacing `L`: `d ∣ q₀ ∣ L ∣ l ∣ p` and `e < L`; the cycle `c` with
its values at the positions of the box off the simultaneous `L`-pairs, its oddness about `h` and
its least period.  The earlier support `old_on_L` is the grid before the pulse total `n + a`.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset Function SkewGluing SkewExistenceAyb SkewExistenceAyb.Induction PowerSeries

/-- **The leading cycle of `eq:first-lower-data`.** The simultaneous `L`-pairs are not filled. -/
theorem primary_profiles {F G : Diagram} {n e H m Q t D q₀ p l d L : ℕ} {W : ℤ → HField}
    [NeZero d] [NeZero L] {co : Coequal F G (n + e)} (data : Entry co m n Q t D q₀)
    (LD : LeadingData co m n p l W) (Hm : m + H = n) {X Y : ℕ → ℕ → HField}
    (pre : Boxes.Prepared co m Q p X Y) {C : ZMod L → HField}
    (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (d_le : d ≤ e) (visible : ∀ u v, Y u v ≠ 0 → u + v ≤ n + e → d ∣ u ∧ d ∣ v) :
    ∃ ℓ k h : ℕ, NeZero ℓ ∧ NeZero k ∧ L = d * ℓ ∧ p = d * (ℓ * k) ∧ H = d * h ∧ e < d * ℓ ∧
      ∃ c : ZMod ℓ → HField,
        (∀ s : ℤ, -(e : ℤ) ≤ s → s < n → s ≠ 0 → (d : ℤ) ∣ s →
          (¬((d * ℓ : ℕ) : ℤ) ∣ s - H ∨ (h : ZMod ℓ) ≠ 0) →
          tabC Y n 0 s = c ((s / d : ℤ) : ZMod ℓ)) ∧
        (∀ x, c ((h : ZMod ℓ) - x) = -c x) ∧
        (∀ s : ZMod ℓ, (∀ x, c (x + s) = c x) → s = 0) := by
  have P := St.profile
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have dZ : (d : ℤ) ≠ 0 := by exact_mod_cast d0.ne'
  obtain ⟨φ, φ0, φ1, -, eY⟩ := changed_subst_both pre.1
  have rawY : ∀ i j, i + j < n → ent co.turn.xM i j = 0 := fun i j ij =>
    data.vY i j (by have := data.nN; omega) (by have := data.nN; omega) ij
  have diag : ∀ i ≤ n, Y i (n - i) = ent co.turn.xM i (n - i) := fun i hi => by
    rw [eY]
    exact substXY_diag φ0 φ1 rawY (by omega)
  have skew : ∀ u v, Y u v = -Y v u := fun u v => by
    rw [eY, eY]
    exact substXY_skew φ co.turn.ent_skew u v
  have axis : ∀ u, Y u 0 = 0 := fun u => by
    rw [eY]
    exact substXY_axis φ (fun i => (ent_axis co i).2) u
  -- `d ∣ q₀`, hence `d ∣ L`
  have dq : d ∣ q₀ := by
    have le : AddSubgroup.closure (support (intList (diagList (ent co.turn.xM) n)))
        ≤ AddSubgroup.zmultiples (d : ℤ) := by
      rw [AddSubgroup.closure_le]
      intro x hx
      rw [mem_support, intList] at hx
      split_ifs at hx with x0
      swap
      · exact absurd rfl hx
      obtain ⟨u, rfl⟩ : ∃ u : ℕ, x = u := ⟨x.toNat, by omega⟩
      rw [Int.toNat_natCast, diagList] at hx
      split_ifs at hx with un
      swap
      · exact absurd rfl hx
      rw [← diag u un] at hx
      exact Int.mem_zmultiples_iff.2
        (Int.natCast_dvd_natCast.2 (visible _ _ hx (by omega)).1)
    exact Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1
      (le (data.gcdY.symm ▸ AddSubgroup.mem_zmultiples (q₀ : ℤ))))
  have dL : d ∣ L := dq.trans St.q₀_dvd
  obtain ⟨ℓ, hℓ⟩ := dL
  have ℓ0 : NeZero ℓ := ⟨fun z => NeZero.ne L (by rw [hℓ, z, mul_zero])⟩
  obtain ⟨k, hk⟩ := St.dvd.trans LD.l_dvd
  have k0 : NeZero k := ⟨fun z => LD.p_pos.ne' (by rw [hk, z, mul_zero])⟩
  -- `e < L`
  have eL : e < L := by
    by_contra big
    have zero : ∀ y : ZMod L, C y = 0 := by
      intro y
      have vl := ZMod.val_lt (-y)
      have L0 := NeZero.pos L
      rcases Nat.eq_zero_or_pos (-y).val with z | z
      · have := P.blank L L0 (by omega)
        rwa [ZMod.natCast_self, neg_zero, show (0 : ZMod L) = y from
          (neg_eq_zero.1 ((ZMod.val_eq_zero _).1 z)).symm] at this
      · have := P.blank (-y).val z (by omega)
        rwa [ZMod.natCast_zmod_val, neg_neg] at this
    have one : (1 : ZMod L) = 0 := P.least 1 fun y => by rw [zero, zero]
    have L1 : L = 1 := Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 L).1 (by rwa [Nat.cast_one]))
    have t0 : t = 0 := by
      have := St.t_lt
      omega
    exact data.activeY (by
      rw [t0, Nat.sub_zero, co.turn.ent_skew, (ent_axis co n).2, neg_zero])
  -- `d ∣ n`
  have dn : d ∣ n := by
    have tn : t ≤ n := by
      by_contra c
      refine data.activeY ?_
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
      exact (ent_axis co t).2
    have ne : Y t (n - t) ≠ 0 := by
      rw [diag t tn]
      exact data.activeY
    have := visible _ _ ne (by omega)
    have h1 := dvd_add this.1 this.2
    rwa [Nat.add_sub_cancel' tn] at h1
  have dm : d ∣ m := (dvd_mul_right d ℓ).trans (hℓ ▸ P.dvd_m)
  have dH : d ∣ H := (Nat.dvd_add_right dm).1 (Hm.symm ▸ dn)
  obtain ⟨h, hh⟩ := dH
  -- multiplication by `d`
  set g : ℤ →+ ZMod L := (Int.castAddHom (ZMod L)).comp (AddMonoidHom.mulLeft (d : ℤ)) with hg
  have gℓ : g ℓ = 0 := by
    change (((d : ℤ) * ℓ : ℤ) : ZMod L) = 0
    rw [← Nat.cast_mul, ← hℓ, Int.cast_natCast, ZMod.natCast_self]
  set f := ZMod.lift ℓ ⟨g, gℓ⟩
  have fc : ∀ x : ℤ, f x = (((d : ℤ) * x : ℤ) : ZMod L) := fun x => ZMod.lift_coe _ _ x
  have finj : ∀ x, f x = 0 → x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
    rw [fc, ZMod.intCast_zmod_eq_zero_iff_dvd, hℓ, Nat.cast_mul, mul_dvd_mul_iff_left dZ] at hx
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have mL : (m : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff m L).2 P.dvd_m
  have fh : f (h : ZMod ℓ) = (n : ZMod L) := by
    have := fc h
    rw [Int.cast_natCast, ← Nat.cast_mul, ← hh, Int.cast_natCast] at this
    rw [this, ← Hm, Nat.cast_add, mL, zero_add]
  -- the cycle vanishes off `d`
  have off : ∀ y : ZMod L, ¬(∃ x, f x = y) → C y = 0 := by
    intro y hy
    have yv : ¬d ∣ y.val := fun ⟨z, hz⟩ => hy ⟨((z : ℤ) : ZMod ℓ), by
      rw [fc, ← Nat.cast_mul, ← hz, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
    have y0 : 0 < y.val := Nat.pos_of_ne_zero fun z => yv (z ▸ dvd_zero _)
    have yn : y.val < n := by
      have := ZMod.val_lt y
      have := P.three
      omega
    have ny : ¬L ∣ n - y.val := fun c => yv <| by
      have h1 : d ∣ n - y.val := (show d ∣ L from ⟨ℓ, hℓ⟩).trans c
      have h2 := Nat.dvd_sub dn h1
      rwa [Nat.sub_sub_self yn.le] at h2
    have val := P.value y.val y0 yn (Or.inl ny)
    rw [ZMod.natCast_zmod_val, diagList, ite_eq_left yn.le] at val
    rw [← val]
    by_contra c1
    exact yv (visible _ _ c1 (by omega)).1
  refine ⟨ℓ, k, h, ℓ0, k0, hℓ, by rw [hk, hℓ, Nat.mul_assoc], hh, hℓ ▸ eL,
    fun x => -C (f x), fun s s0 s1 sne ds safe => ?_, fun x => ?_, fun s per => finj s ?_⟩
  · have fs : f ((s / d : ℤ) : ZMod ℓ) = (s : ZMod L) := by
      rw [fc, Int.mul_ediv_cancel' ds]
    simp only [fs]
    rcases lt_or_gt_of_ne sne with neg | pos
    · -- the true blank below the axis
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, s = -(j : ℤ) := ⟨(-s).toNat, by omega⟩
      rw [Int.cast_neg, Int.cast_natCast, P.blank j (by omega) (by omega), neg_zero]
      unfold tabC zent
      rw [ite_eq_right]
      rintro ⟨-, h2⟩
      omega
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, s = u := ⟨s.toNat, by omega⟩
    have u0 : 0 < u := by omega
    have un : u < n := by omega
    have tab : tabC Y n 0 u = Y (n - u) u := by
      unfold tabC zent
      rw [ite_eq_left (by omega), show ((n : ℤ) - u).toNat = n - u by omega,
        show ((u : ℤ) + ((0 : ℕ) : ℤ)).toNat = u by omega]
    rw [tab, Int.cast_natCast]
    by_cases uL : L ∣ u
    swap
    · have val := P.value (n - u) (by omega) (by omega) (Or.inl (by
        rwa [Nat.sub_sub_self un.le]))
      rw [diagList, ite_eq_left (by omega : n - u ≤ n), Nat.sub_sub_self un.le] at val
      rw [val, Nat.cast_sub un.le, P.odd]
    -- the other exponent is off `L`
    have vL : ¬L ∣ n - u := fun c => by
      have nL : L ∣ n := by
        have := dvd_add uL c
        rwa [Nat.add_sub_cancel' un.le] at this
      have LH : L ∣ H := (Nat.dvd_add_right P.dvd_m).1 (Hm.symm ▸ nL)
      have h0 : (h : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff h ℓ).2
        (Nat.dvd_of_mul_dvd_mul_left d0 (hℓ ▸ hh ▸ LH))
      refine safe.elim (fun x => x ?_) (fun x => x h0)
      rw [← hℓ]
      exact dvd_sub (Int.natCast_dvd_natCast.2 uL) (Int.natCast_dvd_natCast.2 LH)
    have val := P.value u u0 un (Or.inl vL)
    rw [diagList, ite_eq_left un.le] at val
    rw [skew, val]
  · simp only [map_sub, fh, P.odd]
  · refine P.least _ fun y => ?_
    by_cases hy : ∃ x, f x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [← map_add]
      exact neg_inj.1 (per x)
    have shifted : ¬∃ x, f x = y + f s := fun ⟨x, hx⟩ =>
      hy ⟨x - s, by rw [map_sub, hx, add_sub_cancel_right]⟩
    rw [off y hy, off _ shifted]

/-- **`eq:original-stop` from the older stage.**  The remaining table inputs are the grid before
the pulse total, the proper `U^a`-profile and the visible `d`-grid. -/
theorem original_stop_of_stage {F G : Diagram} {n e a H m Q t D q₀ p l d L : ℕ}
    {W : ℤ → HField} [NeZero d] [NeZero L] (pair : IsNonrotationPair F G)
    {co : Coequal F G (n + e)} (data : Entry co m n Q t D q₀) (LD : LeadingData co m n p l W)
    (Hm : m + H = n) {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (H_pos : 0 < H) (a_le : a ≤ e) (e_lt : e < a + d)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    (P : ZMod d → HField) (Podd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (Pleast : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n →
      ¬((L : ℤ) ∣ (n : ℤ) - s ∧ (L : ℤ) ∣ s + a) →
      tabZ X n a 0 s = P s)
    (visible : ∀ u v, Y u v ≠ 0 → u + v ≤ n + e → d ∣ u ∧ d ∣ v)
    (d_le : d ≤ e) :
    ∃ ℓ k : ℕ, L = d * ℓ ∧ p = d * (ℓ * k) ∧
      ∃ φ : PowerSeries HField, ∃ B K U₀ j₀ J E ℓ' h' : ℕ, ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
      constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧ (∀ i j, X i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, Y i j = substXY φ (ent co.turn.xM) i j) ∧
      countedDivisor (substXY φ (ent co.turn.xM)) n e B (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
      U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e B J ∧
      d ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = d * ℓ ∧ H = E * h' ∧
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ u v, u + v ≤ n + a → substXY ψ (ent co.xM) u v = substXY φ (ent co.xM) u v) ∧
      (∀ u v, u + v ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) u v = substXY φ (ent co.turn.xM) u v) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) E ℓ' k h'
        j₀ c' ∧
      (∀ r < J, ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r → E ∣ u ∧ E ∣ v) ∧
      (∀ v < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v) → -(e : ℤ) ≤ y →
        y + E + a + v ≤ n + e → y ≠ n → y + E ≠ n → y + a + v ≠ 0 → y + E + a + v ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a v (y + E) = tabZ (substXY ψ (ent co.xM)) n a v y) := by
  obtain ⟨ℓ, k, h, ℓ0, k0, hℓ, hk, hh, eL, c, leading, odd, least⟩ :=
    primary_profiles data LD Hm pre St d_le visible
  have old_on_L : ∀ u v, X u v ≠ 0 → u + v < n + a → d * ℓ ∣ u ∧ d * ℓ ∣ v :=
    fun u v ne lt => hℓ ▸ grid u v (by omega) (by omega) lt ne
  subst hℓ
  obtain ⟨φ, rest⟩ :=
    original_stop_of_prepared (k := k) (h := h) (c := c) pair data LD Hm hk pre H_pos hh a_le
      e_lt eL (by omega) old_on_L leading odd least P Podd Pleast profile visible d_le
  exact ⟨ℓ, k, rfl, hk, φ, rest⟩

end SkewExistenceAyb.OriginalStop
