/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.GridStep

/-!
# A first failure at equal centers

`CentreStatement`, the paragraph of `subsec:component-projection` at `δ = 0`.  The completed
component and the lift average of the leading cycle are two skew lists of degree `q` with disjoint
supports and `eq:lowest` at total `2 q`.  `lem:lowest` then gives either a strictly smaller leading
cycle, or `D_X < q₀`.

**Differs from the paper's route.**  The smaller period is used by restarting from the first grade,
so the grid through total `n` at `gcd (supp F)` is not needed.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers

/-- The values on `(0, q)` of a list on the cycle, zero elsewhere. -/
private noncomputable def cut {L : ℕ} (q : ℕ) (f : ZMod L → HField) (z : ℤ) : HField :=
  if 0 < z ∧ z < q then f z else 0

private theorem cut_ne {L q : ℕ} {f : ZMod L → HField} {z : ℤ} (hz : cut q f z ≠ 0) :
    0 < z ∧ z < q := by
  unfold cut at hz
  split_ifs at hz with c
  exacts [c, absurd rfl hz]

private theorem cut_in {L q : ℕ} {f : ZMod L → HField} {z : ℤ} (z0 : 0 < z) (zq : z < q) :
    cut q f z = f z := ite_eq_left ⟨z0, zq⟩

/-- The generator and the least point of the support of a nonzero skew list. -/
private theorem support_data {a : ℤ → HField} {m : ℤ} (sk : SkewList a m) (ne : a ≠ 0) :
    ∃ (p x : ℤ), 0 < p ∧ AddSubgroup.closure (support a) = AddSubgroup.zmultiples p ∧
      a x ≠ 0 ∧ ∀ y, a y ≠ 0 → x ≤ y := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 ne
  have ex : ∃ k : ℕ, a k ≠ 0 := by
    have := sk.pos z hz
    exact ⟨z.toNat, by rwa [show (z.toNat : ℤ) = z by omega]⟩
  classical
  have xne : a (Nat.find ex) ≠ 0 := Nat.find_spec ex
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic (AddSubgroup.closure (support a))
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hg
  refine ⟨g.natAbs, Nat.find ex, ?_, hg, xne, fun y hy => ?_⟩
  · refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_)
    have mem : (Nat.find ex : ℤ) ∈ AddSubgroup.zmultiples (g.natAbs : ℤ) :=
      hg ▸ AddSubgroup.subset_closure xne
    rw [c, Int.mem_zmultiples_iff, Nat.cast_zero, zero_dvd_iff] at mem
    have := sk.pos _ xne
    omega
  · have y0 := sk.pos y hy
    have : Nat.find ex ≤ y.toNat :=
      Nat.find_min' ex (by rwa [show (y.toNat : ℤ) = y by omega])
    omega

/-- At the equal-center failure, retain the same failure component, its least
period, and the actual exterior of the chosen restart cycle. -/
def CentreWithCycleStatement : Prop :=
  ∀ (F B : Diagram) (N m n Q t D q₀ p l : ℕ) (W : ℤ → HField) (h : Coequal F B N),
    Setting h m n Q t D q₀ p l W → ∀ X Y, Prepared h m Q p X Y →
    ∀ (L : ℕ) [NeZero L] (C : ZMod L → HField), Stage N m n t q₀ l L X Y C → Grid N L n X →
    (∃ u v, u + v = n ∧ ¬L ∣ u ∧ ¬L ∣ v ∧ X u v ≠ 0) →
    D < q₀ ∨ ∃ (q : ℕ) (G : ZMod L → HField) (P : ℕ) (_ : NeZero P) (C' : ZMod P → HField),
      1 < q ∧ q < L ∧ q ∣ L ∧ q ∣ n - m ∧ G ≠ 0 ∧
      (∀ z, Periodic G z ↔ (q : ZMod L) ∣ z) ∧
      (∀ i : ℕ, 0 < i → i < n → (i : ZMod L) ≠ n → (i : ZMod L) ≠ 0 →
        G i = xw X m n i (n - m)) ∧
      P < L ∧ P ∣ q ∧ (∀ i : ℕ, ¬P ∣ i → G i = 0) ∧
      Stage N m n t q₀ l P X Y C' ∧
      (∀ j : ℕ, ¬P ∣ j → C' j = C j)

/-- The equal-center selection under exactly the stop-setting assumptions. -/
def CentreWithCycleStopStatement : Prop :=
  ∀ (F B : Diagram) (N m n Q t D q₀ p l : ℕ) (W : ℤ → HField) (h : Coequal F B N),
    StopSetting h m n Q t D q₀ p l W → ∀ X Y, Prepared h m Q p X Y →
    ∀ (L : ℕ) [NeZero L] (C : ZMod L → HField), Stage N m n t q₀ l L X Y C → Grid N L n X →
    (∃ u v, u + v = n ∧ ¬L ∣ u ∧ ¬L ∣ v ∧ X u v ≠ 0) →
    D < q₀ ∨ ∃ (q : ℕ) (G : ZMod L → HField) (P : ℕ) (_ : NeZero P) (C' : ZMod P → HField),
      1 < q ∧ q < L ∧ q ∣ L ∧ q ∣ n - m ∧ G ≠ 0 ∧
      (∀ z, Periodic G z ↔ (q : ZMod L) ∣ z) ∧
      (∀ i : ℕ, 0 < i → i < n → (i : ZMod L) ≠ n → (i : ZMod L) ≠ 0 →
        G i = xw X m n i (n - m)) ∧
      P < L ∧ P ∣ q ∧ (∀ i : ℕ, ¬P ∣ i → G i = 0) ∧
      Stage N m n t q₀ l P X Y C' ∧
      (∀ j : ℕ, ¬P ∣ j → C' j = C j)

/-- The actual equal-center selection, with its component and restart cycle. -/
theorem centre_with_cycle_stop : CentreWithCycleStopStatement := by
  intro F B N m n Q t D q₀ p l W h S X Y pre L _ C St grid off
  have data := S.entry
  have mn := S.lt
  have nN := data.nN
  have P := St.profile
  obtain ⟨u, v, uv, Lu, Lv, ne⟩ := off
  have r1 : 1 ≤ n - m := by omega
  have en : m + (n - m) = n := by omega
  obtain ⟨q, q1, qL, qd, qH, -, Dq, avg, G, pG, leastG, G0, odd, full, val, Gne, _⟩ :=
    two_box_first_failure_with_least S.pair.not_same data mn pre.1 P r1 le_rfl (en.symm ▸ grid) (u := u)
      (v := v) (by omega) Lu Lv ne
  have δ0 : n - m - (n - m) = 0 := by omega
  rw [δ0] at odd full val
  simp only [Nat.cast_zero, add_zero] at odd full
  by_cases van : ∀ y : ZMod L, ¬(q : ZMod L) ∣ y → C y = 0
  · exact Or.inl (lt_small_stop S pre St qd qH Dq van)
  push Not at van
  have Lm := P.dvd_m
  have qn : q ∣ n := by
    have := dvd_add (qd.trans Lm) qH
    rwa [Nat.add_sub_cancel' mn.le] at this
  have q0 : 0 < q := by omega
  -- off `q ℤ` the leading cycle has period `q`
  have nq : ∀ j : ℕ, ¬q ∣ j → ¬(q : ZMod L) ∣ (j : ZMod L) := fun j qj d => by
    have := map_dvd (ZMod.castHom qd (ZMod q)) d
    rw [map_natCast, map_natCast, ZMod.natCast_self, zero_dvd_iff,
      ZMod.natCast_eq_zero_iff] at this
    exact qj this
  have Cper : ∀ (y : ZMod L) (k : ZMod L), ¬(q : ZMod L) ∣ y →
      C (y + k * q) = C y := by
    intro y k hy
    have hy' : ¬(q : ZMod L) ∣ y + k * q := fun d =>
      hy ((dvd_add_left (dvd_mul_left _ _)).1 d)
    have M0 : ((L / q : ℕ) : HField) ≠ 0 := Nat.cast_ne_zero.2 (by
      have := Nat.div_pos qL.le q0
      omega)
    have sumper : Periodic (fun z => ∑ j ∈ range (L / q), C (z - j * q)) (q : ZMod L) := by
      have eq : (fun z => ∑ j ∈ range (L / q), C (z - j * q))
          = fun z => liftSum q C (z - ((L / q - 1 : ℕ) : ZMod L) * q) := by
        funext z
        rw [← sum_range_reflect]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        congr 1
        rw [Nat.cast_sub (show j ≤ L / q - 1 by omega)]
        ring
      rw [eq]
      intro z
      change liftSum q C (z + q - ((L / q - 1 : ℕ) : ZMod L) * q) = liftSum q C _
      rw [show z + (q : ZMod L) - ((L / q - 1 : ℕ) : ZMod L) * q
        = z - ((L / q - 1 : ℕ) : ZMod L) * q + q by ring]
      exact liftSum_periodic qd C _
    refine mul_left_cancel₀ M0 ?_
    rw [avg y hy, avg _ hy']
    have := sumper.nat_mul k.val y
    rwa [ZMod.natCast_zmod_val] at this
  have Gper : ∀ y k : ZMod L, G (y + k * q) = G y := fun y k => by
    have := pG.nat_mul k.val y
    rwa [ZMod.natCast_zmod_val] at this
  have cn : (n : ZMod L) = ((n / q : ℕ) : ZMod L) * q := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel qn]
  have cq : ∀ z : ZMod L, (q : ZMod L) - z = (n : ZMod L) - z + (1 - ((n / q : ℕ) : ZMod L)) * q :=
    fun z => by rw [cn]; ring
  have Gq : ∀ z : ZMod L, G ((q : ZMod L) - z) = -G z := fun z => by rw [cq, Gper, odd]
  have Cq : ∀ z : ZMod L, ¬(q : ZMod L) ∣ z → C ((q : ZMod L) - z) = -C z := by
    intro z hz
    have d : (q : ZMod L) ∣ (n : ZMod L) := by rw [cn]; exact dvd_mul_left _ _
    rw [cq, Cper _ _ (fun c => hz ((dvd_sub_right d).1 c)), P.odd]
  have zndvd : ∀ z : ℤ, 0 < z → z < q → ¬(q : ZMod L) ∣ (z : ZMod L) := by
    intro z z0 zq
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = j := ⟨z.toNat, by omega⟩
    rw [Int.cast_natCast]
    exact nq j fun d => by
      have := Nat.eq_zero_of_dvd_of_lt d (by omega)
      omega
  set f : ℤ → HField := cut q G with hf
  set g : ℤ → HField := cut q C with hg
  have skew : ∀ w : ZMod L → HField,
      (∀ z : ℤ, 0 < z → z < q → w ((q : ZMod L) - z) = -w z) → SkewList (cut q w) q := by
    intro w hw
    refine ⟨fun i hi => (cut_ne hi).1, fun i hi => (cut_ne hi).2, fun i => ?_⟩
    by_cases c : 0 < i ∧ i < q
    · rw [cut_in (by omega) (by omega), cut_in c.1 c.2, Int.cast_sub, Int.cast_natCast]
      exact hw i c.1 c.2
    · unfold cut
      rw [ite_eq_right (by omega), ite_eq_right c, neg_zero]
  have skf : SkewList f q := skew G fun z _ _ => Gq z
  have skg : SkewList g q := skew C fun z z0 zq => Cq z (zndvd z z0 zq)
  -- disjoint supports
  have disj : ∀ z : ZMod L, G z * C z = 0 := by
    intro z
    have e := full z ((n : ZMod L) - z) 0 (by ring)
    have c0 := P.odd z
    rw [G0, c0, odd] at e
    have : (2 : HField) * (G z * C z) = 0 := by linear_combination -e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have fg : ∀ z : ℤ, f z * g z = 0 := by
    intro z
    by_cases c : 0 < z ∧ z < q
    · rw [hf, hg, cut_in c.1 c.2, cut_in c.1 c.2, disj]
    · rw [hf, cut, ite_eq_right c, zero_mul]
  have E : LowestEq f g q ((q : ℤ) + q) := by
    intro i j k i0 iq j0 jq k0 kq s
    have zero : ∀ w : ZMod L → HField, ∀ z : ℤ, z = 0 ∨ z = q → cut q w z = 0 := fun w z hz => by
      unfold cut
      rw [ite_eq_right (by omega)]
    -- one index at the end
    have endc : ∀ a b : ℤ, 0 ≤ a → a ≤ q → 0 ≤ b → b ≤ q → a + b = q →
        f a * g b + f b * g a = 0 := by
      intro a b a0 aq b0 bq ab
      by_cases c : 0 < a ∧ a < q
      swap
      · have za : a = 0 ∨ a = q := by omega
        have zb : b = 0 ∨ b = q := by omega
        rw [hf, hg, zero G a za, zero G b zb, zero_mul, zero_mul, add_zero]
      have e : b = q - a := by omega
      rw [e, skf.odd, skg.odd]
      linear_combination (-2 : HField) * fg a
    have one : ∀ a : ℤ, a = 0 ∨ a = q → f a = 0 ∧ g a = 0 := fun a ha =>
      ⟨zero G a ha, zero C a ha⟩
    by_cases ci : 0 < i ∧ i < q
    swap
    · rcases (show i = 0 ∨ i = q by omega) with e | e
      · have ej := one j (Or.inr (by omega))
        have ek := one k (Or.inr (by omega))
        rw [(one i (Or.inl e)).1, ej.1, ej.2, ek.1, ek.2]
        ring
      · have ei := one i (Or.inr e)
        rw [ei.1, ei.2]
        linear_combination endc j k j0 jq k0 kq (by omega)
    by_cases cj : 0 < j ∧ j < q
    swap
    · rcases (show j = 0 ∨ j = q by omega) with e | e
      · have ek := one k (Or.inr (by omega))
        have : i = q := by omega
        omega
      · have ej := one j (Or.inr e)
        rw [ej.1, ej.2]
        linear_combination endc k i k0 kq i0 iq (by omega)
    by_cases ck : 0 < k ∧ k < q
    swap
    · rcases (show k = 0 ∨ k = q by omega) with e | e
      · have : i = q := by omega
        omega
      · have ek := one k (Or.inr e)
        rw [ek.1, ek.2]
        linear_combination endc i j i0 iq j0 jq (by omega)
    -- three interior indices
    have d : (q : ZMod L) ∣ (n : ZMod L) := by rw [cn]; exact dvd_mul_left _ _
    set c : ZMod L := (n : ZMod L) - i - j with hc
    have ec : c = (k : ZMod L) + (((n / q : ℕ) : ZMod L) - 2) * q := by
      have : (i : ZMod L) + j + k = q + q := by
        have := congrArg (fun z : ℤ => (z : ZMod L)) s
        simpa using this
      rw [hc, cn]
      linear_combination -this
    have Gc : G c = G k := by rw [ec, Gper]
    have Cc : C c = C k := by rw [ec, Cper _ _ (zndvd k ck.1 ck.2)]
    have e := full i j c (by rw [hc]; ring)
    rw [Gc, Cc] at e
    simp only [hf, hg, cut_in ci.1 ci.2, cut_in cj.1 cj.2, cut_in ck.1 ck.2]
    exact e
  -- both lists are nonzero
  have gne : g ≠ 0 := by
    obtain ⟨y, hy, Cy⟩ := van
    have yq : ¬q ∣ y.val := fun d => hy (by
      have := map_dvd (Nat.castRingHom (ZMod L)) d
      rwa [eq_natCast, eq_natCast, ZMod.natCast_zmod_val] at this)
    have r0 : 0 < y.val % q := Nat.pos_of_ne_zero fun c => yq (Nat.dvd_of_mod_eq_zero c)
    have rq := Nat.mod_lt y.val q0
    refine Function.ne_iff.2 ⟨((y.val % q : ℕ) : ℤ), ?_⟩
    rw [hg, cut_in (by omega) (by omega), Int.cast_natCast]
    have e : y = ((y.val % q : ℕ) : ZMod L) + ((y.val / q : ℕ) : ZMod L) * q := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]
    rw [e, Cper _ _ (nq _ fun d => r0.ne' (Nat.eq_zero_of_dvd_of_lt d rq))] at Cy
    exact Cy
  have val' : ∀ i : ℕ, 0 < i → i < q → G i = X (n - i) i := by
    intro i i0 iq
    have a1 : (i : ZMod L) ≠ n := fun e => nq i (fun d => by
      have := Nat.eq_zero_of_dvd_of_lt d iq
      omega) (by rw [e, cn]; exact dvd_mul_left _ _)
    have a2 : (i : ZMod L) ≠ ((0 : ℕ) : ZMod L) := fun e => nq i (fun d => by
      have := Nat.eq_zero_of_dvd_of_lt d iq
      omega) (by rw [e, Nat.cast_zero]; exact dvd_zero _)
    have qn' : q ≤ n := by
      have := P.three
      have := Nat.le_of_dvd (NeZero.pos L) qd
      omega
    rw [val i i0 (by omega) a1 a2, xw, ite_eq_left (by omega : i ≤ n ∧ n - m ≤ i + (n - m)),
      show i + (n - m) - (n - m) = i by omega]
  have fne : f ≠ 0 := by
    intro c
    refine Gne (funext fun y => ?_)
    have e : y = ((y.val % q : ℕ) : ZMod L) + ((y.val / q : ℕ) : ZMod L) * q := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]
    rw [e, Gper]
    have rq := Nat.mod_lt y.val q0
    rcases Nat.eq_zero_or_pos (y.val % q) with z | z
    · rw [z, Nat.cast_zero, G0]
      rfl
    have := congrFun c ((y.val % q : ℕ) : ℤ)
    rwa [hf, cut_in (by omega) (by omega), Int.cast_natCast] at this
  obtain ⟨pf, xf, pf0, hpf, xfne, xfmin⟩ := support_data skf fne
  obtain ⟨pg, xg, pg0, hpg, xgne, xgmin⟩ := support_data skg gne
  have minne := lowest_minima_ne skf skg E le_rfl le_rfl xfne xfmin xgne xgmin
  rcases lt_or_gt_of_ne minne with c | c
  swap
  · -- the component carries the larger minimum: a smaller leading cycle
    refine Or.inr ?_
    obtain ⟨V, l', Vne, Vp, l0, Vl, lmin, -, lp, -, -, tl, pm, room, Vodd, Vfree, Vgrid, -, -, -⟩ :=
      lowest_profile skf skg E le_rfl le_rfl pf0 pg0 hpf hpg xfne xfmin xgne xgmin c
    obtain ⟨P', rfl⟩ : ∃ k : ℕ, l' = k := ⟨l'.toNat, by omega⟩
    have P0 : 0 < P' := by exact_mod_cast l0
    have : NeZero P' := ⟨P0.ne'⟩
    obtain ⟨pn, hpn⟩ : ∃ k : ℕ, pf = k := ⟨pf.toNat, by omega⟩
    subst hpn
    have Ppn : P' ∣ pn := by exact_mod_cast lp
    have pnq : pn ∣ q := by exact_mod_cast pm
    have Pq : P' ∣ q := Ppn.trans pnq
    have Goff : ∀ i : ℕ, ¬P' ∣ i → G i = 0 := by
      intro i Pi
      have remNot : ¬P' ∣ i % q := fun h => Pi (by
        conv_rhs => rw [← Nat.mod_add_div' i q]
        exact dvd_add h (dvd_mul_of_dvd_right Pq _))
      have castEq : (i : ZMod L) = ((i % q : ℕ) : ZMod L) + ((i / q : ℕ) : ZMod L) * q := by
        rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div']
      rw [castEq, Gper]
      rcases Nat.eq_zero_or_pos (i % q) with zero | pos
      · rw [zero, Nat.cast_zero, G0]
      · by_contra nz
        have remq := Nat.mod_lt i q0
        have fne : f ((i % q : ℕ) : ℤ) ≠ 0 := by
          rw [hf, cut_in (by omega) (by omega), Int.cast_natCast]
          exact nz
        have pnmem : ((i % q : ℕ) : ℤ) ∈ AddSubgroup.zmultiples (pn : ℤ) :=
          hpf ▸ AddSubgroup.subset_closure fne
        have pndiv : pn ∣ i % q := Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 pnmem)
        exact remNot (Ppn.trans pndiv)
    have PL : P' ∣ L := Pq.trans qd
    have Pn : P' ∣ n := Pq.trans qn
    have V0 : V 0 = 0 := (Vgrid (by exact_mod_cast pnq)).2.1
    have Vper : ∀ (z : ℤ) (k : ℤ), V (z + k * P') = V z := fun z k => Vl.int_mul k z
    set C' : ZMod P' → HField := fun z => V z.val with hC'
    have CV : ∀ z : ℤ, C' (z : ZMod P') = V z := by
      intro z
      have e : z = ((z : ZMod P').val : ℤ) + (z / P') * P' := by
        rw [ZMod.val_intCast, Int.emod_add_ediv_mul]
      conv_rhs => rw [e]
      exact (Vper _ _).symm
    have CVn : ∀ j : ℕ, C' (j : ZMod P') = V j := fun j => by simpa using CV j
    have C'odd : ∀ z, C' (-z) = -C' z := by
      intro z
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
      rw [← Int.cast_neg, CV, CV]
      have e : V ((q : ℤ) - k) = V (-k) := by
        obtain ⟨s, hs⟩ := Pq
        rw [show (q : ℤ) - k = -k + (s : ℤ) * P' by rw [hs]; push_cast; ring, Vper]
      rw [← e, Vodd]
    -- the new cycle agrees with the old one off `P'`
    have agree : ∀ j : ℕ, ¬P' ∣ j → V j = C j := by
      intro j Pj
      have qj : ¬q ∣ j := fun d => Pj (Pq.trans d)
      have r0 : 0 < j % q := Nat.pos_of_ne_zero fun c => qj (Nat.dvd_of_mod_eq_zero c)
      have rq := Nat.mod_lt j q0
      have e := Nat.mod_add_div' j q
      have pr : ¬(pn : ℤ) ∣ ((j % q : ℕ) : ℤ) := fun d => by
        have d' : pn ∣ j % q := by exact_mod_cast d
        refine Pj (Ppn.trans ?_)
        rw [← e]
        exact dvd_add d' (dvd_mul_of_dvd_right pnq _)
      have v1 := (Vgrid (by exact_mod_cast pnq)).2.2.1 ((j % q : ℕ) : ℤ) (by omega) (by omega) pr
      rw [hg, cut_in (by omega) (by omega), Int.cast_natCast] at v1
      have Vj : V j = V ((j % q : ℕ) : ℤ) := by
        obtain ⟨s, hs⟩ := Pq
        have ej : (j : ℤ) = ((j % q : ℕ) : ℤ) + (((j / q : ℕ) : ℤ) * s) * P' := by
          have : ((j % q : ℕ) : ℤ) + ((j / q : ℕ) : ℤ) * q = j := by exact_mod_cast e
          rw [hs] at this ⊢
          push_cast at this ⊢
          linear_combination -this
        rw [ej, Vper]
      have Cj : C j = C ((j % q : ℕ) : ZMod L) := by
        conv_lhs => rw [← e]
        rw [Nat.cast_add, Nat.cast_mul,
          Cper _ _ (nq _ fun d => r0.ne' (Nat.eq_zero_of_dvd_of_lt d rq))]
      rw [Vj, Cj, v1]
    have value : ∀ j, 0 < j → j < n → ¬P' ∣ j → diagList Y n j = C' (j : ZMod P') := by
      intro j j0 jn Pj
      have old : ¬L ∣ n - j := fun d => by
        have := Nat.dvd_sub qn (qd.trans d)
        rw [Nat.sub_sub_self jn.le] at this
        exact Pj (Pq.trans this)
      rw [P.value j j0 jn (Or.inl old), CVn, agree j Pj]
    have blank : ∀ j : ℕ, 1 ≤ j → j ≤ N - n → C' (-(j : ZMod P')) = 0 := by
      intro j j1 je
      rw [C'odd, CVn, neg_eq_zero]
      by_cases Pj : P' ∣ j
      · obtain ⟨s, hs⟩ := Pj
        rw [show (j : ℤ) = 0 + (s : ℤ) * P' by rw [hs]; push_cast; ring, Vper, V0]
      have qj : ¬q ∣ j := fun d => Pj (Pq.trans d)
      have cz := P.blank j j1 je
      have d : ¬(q : ZMod L) ∣ (j : ZMod L) := nq j qj
      have : C (-(j : ZMod L)) = -C j := by
        have o := P.odd (j : ZMod L)
        have dn : (q : ZMod L) ∣ (n : ZMod L) := by rw [cn]; exact dvd_mul_left _ _
        rw [show (n : ZMod L) - j = -(j : ZMod L) + ((n / q : ℕ) : ZMod L) * q by
          rw [cn]; ring, Cper _ _ (fun c => d (dvd_neg.1 c))] at o
        exact o
      rw [agree j Pj]
      rw [this] at cz
      exact neg_eq_zero.1 cz
    have least : ∀ a, Periodic C' a → a = 0 := by
      intro a pa
      have per : Periodic V (a.val : ℤ) := fun z => by
        have := pa (z : ZMod P')
        rw [← CV, ← CV, ← this]
        push_cast
        rw [ZMod.natCast_zmod_val]
      have dv := Int.natCast_dvd_natCast.1 (lmin _ per)
      exact (ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt dv (ZMod.val_lt a))
    obtain ⟨z, z0, zP, Vz⟩ : ∃ z : ℕ, 0 < z ∧ z < P' ∧ V z ≠ 0 := by
      obtain ⟨y, hy⟩ := Function.ne_iff.1 Vne
      have pz : (0 : ℤ) < P' := by exact_mod_cast P0
      have a := Int.emod_nonneg y pz.ne'
      have b := Int.emod_lt_of_pos y pz
      have e : V y = V (y % P') := by
        conv_lhs => rw [← Int.emod_add_ediv_mul y P']
        rw [Vper]
      obtain ⟨z, hz⟩ : ∃ z : ℕ, y % (P' : ℤ) = z := ⟨(y % (P' : ℤ)).toNat, by omega⟩
      rw [e, hz] at hy
      refine ⟨z, Nat.pos_of_ne_zero fun c => hy ?_, by omega, hy⟩
      rw [c, Nat.cast_zero, V0]
      rfl
    have PltL : P' < L := lt_of_le_of_lt (Nat.le_of_dvd q0 Pq) qL
    have three := P.three
    have zn : z + P' < n := by omega
    have zP' : ¬P' ∣ z := fun d => z0.ne' (Nat.eq_zero_of_dvd_of_lt d zP)
    have bz : diagList (ent h.turn.xM) n z ≠ 0 ∧ diagList (ent h.turn.xM) n (z + P') ≠ 0 := by
      obtain ⟨-, -, dY⟩ := reduced_of_changed h data.vX data.vY pre.1
      have diag : ∀ j ≤ n, diagList Y n j = diagList (ent h.turn.xM) n j := by
        intro j jn
        rw [diagList, diagList, ite_eq_left jn, ite_eq_left jn,
          dY j (n - j) (by omega) (by omega) (by omega)]
      constructor
      · rw [← diag z (by omega), value z z0 (by omega) zP', CVn]
        exact Vz
      · have pz : ¬P' ∣ z + P' := fun d => zP' (Nat.dvd_add_self_right.1 d)
        rw [← diag _ zn.le, value _ (by omega) zn pz, Nat.cast_add, ZMod.natCast_self, add_zero,
          CVn]
        exact Vz
    have q₀P : q₀ ∣ P' := by
      have mem : ∀ j : ℕ, diagList (ent h.turn.xM) n j ≠ 0 → q₀ ∣ j := by
        intro j ne
        have : (j : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) :=
          data.gcdY ▸ AddSubgroup.subset_closure (by
            rwa [mem_support, intList, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast])
        exact_mod_cast Int.mem_zmultiples_iff.1 this
      exact (Nat.dvd_add_right (mem _ bz.1)).1 (mem _ bz.2)
    have tP : t < P' := by
      refine lt_of_le_of_lt (not_lt.1 fun c => bz.1 ?_) zP
      rw [diagList, ite_eq_left (by omega : z ≤ n)]
      exact data.minY z c
    refine ⟨q, G, P', this, C', q1, qL, qd, qH, Gne, leastG,
      (by simpa only [Nat.cast_zero] using val), PltL, Pq, Goff,
      ⟨?_, PL.trans St.dvd, q₀P, tP, fun _ => Nat.dvd_sub Pn (PL.trans Lm)⟩, ?_⟩
    refine
      { least := least
        odd := fun r => ?_
        dvd_m := PL.trans Lm
        three := by omega
        grid := fun u v hu hv uv ne => ?_
        value := fun j j0 jn cond => value j j0 jn fun d => ?_
        blank := blank }
    · rw [(ZMod.natCast_eq_zero_iff n P').2 Pn, zero_sub, C'odd]
    · obtain ⟨a, b⟩ := P.grid u v hu hv uv ne
      exact ⟨PL.trans a, PL.trans b⟩
    · rcases cond with c' | c'
      · exact c' (Nat.dvd_sub Pn d)
      · exact j0.ne' (Nat.eq_zero_of_dvd_of_lt d c')
    · intro j hj
      rw [CVn, agree j hj]
  · -- the leading average carries the larger minimum: `D_X < q₀`
    refine Or.inl ?_
    obtain ⟨V, l', -, -, l0, -, -, -, lp, -, -, tl, pm, -, -, -, -, -, -, -⟩ :=
      lowest_profile skg skf E.symm le_rfl le_rfl pg0 pf0 hpg hpf xgne xgmin xfne xfmin c
    obtain ⟨pn, hpn⟩ : ∃ k : ℕ, pg = k := ⟨pg.toNat, by omega⟩
    subst hpn
    have pnq : pn ∣ q := by exact_mod_cast pm
    have mem : ∀ z : ℤ, g z ≠ 0 → (pn : ℤ) ∣ z := fun z hz =>
      Int.mem_zmultiples_iff.1 (hpg ▸ AddSubgroup.subset_closure hz)
    -- every entry of the diagonal of `Y` lies on `pn ℤ`
    have pq₀ : pn ∣ q₀ := by
      have : (q₀ : ℤ) ∈ AddSubgroup.zmultiples (pn : ℤ) := by
        have le : AddSubgroup.closure (support (intList (diagList (ent h.turn.xM) n)))
            ≤ AddSubgroup.zmultiples (pn : ℤ) := by
          rw [AddSubgroup.closure_le]
          intro z hz
          rw [mem_support, intList] at hz
          split_ifs at hz with z0
          swap
          · exact absurd rfl hz
          obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = j := ⟨z.toNat, by omega⟩
          rw [Int.toNat_natCast] at hz
          rw [SetLike.mem_coe, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]
          by_contra pj
          have qj : ¬q ∣ j := fun d => pj (pnq.trans d)
          have jn : j < n := lt_of_le_of_ne (not_lt.1 fun c => hz (ite_eq_right (by omega)))
            fun e => qj (e ▸ qn)
          have j0 : 0 < j := Nat.pos_of_ne_zero fun e => qj (e ▸ dvd_zero q)
          have old : ¬L ∣ n - j := fun d => by
            have := Nat.dvd_sub qn (qd.trans d)
            rw [Nat.sub_sub_self jn.le] at this
            exact qj this
          obtain ⟨-, -, dY⟩ := reduced_of_changed h data.vX data.vY pre.1
          have e : diagList Y n j = diagList (ent h.turn.xM) n j := by
            rw [diagList, diagList, ite_eq_left jn.le, ite_eq_left jn.le,
              dY j (n - j) (by omega) (by omega) (by omega)]
          have r0 : 0 < j % q := Nat.pos_of_ne_zero fun c => qj (Nat.dvd_of_mod_eq_zero c)
          have rq := Nat.mod_lt j q0
          have em := Nat.mod_add_div' j q
          have Cj : C j = C ((j % q : ℕ) : ZMod L) := by
            conv_lhs => rw [← em]
            rw [Nat.cast_add, Nat.cast_mul,
              Cper _ _ (nq _ fun d => r0.ne' (Nat.eq_zero_of_dvd_of_lt d rq))]
          have gz : g ((j % q : ℕ) : ℤ) ≠ 0 := by
            rw [hg, cut_in (by omega) (by omega), Int.cast_natCast, ← Cj,
              ← P.value j j0 jn (Or.inl old), e]
            exact hz
          have d' : pn ∣ j % q := by exact_mod_cast mem _ gz
          refine pj ?_
          rw [← em]
          exact dvd_add d' (dvd_mul_of_dvd_right pnq _)
        refine le ?_
        rw [data.gcdY]
        exact AddSubgroup.mem_zmultiples _
      exact_mod_cast Int.mem_zmultiples_iff.1 this
    -- the component has a real entry below `pn`
    have xq := (cut_ne xfne)
    have xfl : xf < pn := by
      have : l' ≤ (pn : ℤ) := Int.le_of_dvd pg0 lp
      omega
    obtain ⟨z, rfl⟩ : ∃ z : ℕ, xf = z := ⟨xf.toNat, by omega⟩
    have zq : z < q := by exact_mod_cast xq.2
    have z0 : 0 < z := by exact_mod_cast xq.1
    have Gz : G z ≠ 0 := by
      have := xfne
      rwa [hf, cut_in xq.1 xq.2, Int.cast_natCast] at this
    rw [val' z z0 zq] at Gz
    have R := (reduced_of_changed h data.vX data.vY pre.1).1
    have Dz : D ≤ z := by
      by_contra c'
      refine Gz ?_
      rw [R.skewX, rows_of_changed S.pair.not_same data pre.1 z (by omega), neg_zero]
    have q₀0 : 0 < q₀ := Nat.pos_of_ne_zero fun e => by
      have := St.q₀_dvd
      rw [e, zero_dvd_iff] at this
      exact NeZero.ne L this
    have : z < pn := by exact_mod_cast xfl
    exact lt_of_le_of_lt Dz (lt_of_lt_of_le this (Nat.le_of_dvd q₀0 pq₀))

/-- The equal-center selection in the general two-box setting. -/
theorem centre_with_cycle : CentreWithCycleStatement := by
  intro F B N m n Q t D q₀ p l W h S X Y pre L _ C St grid off
  exact centre_with_cycle_stop F B N m n Q t D q₀ p l W h S.stopSetting X Y pre L C St grid off

/-- **`CentreStatement`** holds. -/
theorem centre : CentreStatement := by
  intro F B N m n Q t D q₀ p l W h S X Y pre L _ C St grid off
  rcases centre_with_cycle F B N m n Q t D q₀ p l W h S X Y pre L C St grid off with
    small | ⟨q, G, P, p0, C', q1, qL, qd, qH, Gne, least, val, PL, Pq, Goff, stage, exterior⟩
  · exact Or.inl small
  · exact Or.inr ⟨P, p0, C', PL, stage⟩

/-- **`prop:two-boxes` from the larger box alone.** -/
theorem twoBoxes_of_larger (T : LargerBoxStatement) : TwoBoxesStatement :=
  twoBoxes_of gridStep centre T

end SkewExistenceAyb.Boxes
