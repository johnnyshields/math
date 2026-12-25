/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Signal2.Covering
import SkewExistenceAyb.Boundary.LowerMatch
import SkewExistenceAyb.Induction.Heights

/-!
# The cuts of the exposed item

`subsec:alternating` of `shields-2026-skew-existence-ayb.tex`: every strict direct difference of
total below `N` lies over an active source; the period of the first diagonal exceeds `N - m`; and
the exposed item `[Q, Q + N - m]` has both incident cuts on both words, hence also on both words
of the reversed direct order.

**Differs from the paper's route.**  The confinement is proved for all strict entries at once, by
induction on the total through the single substitution.
-/

namespace SkewExistenceAyb.Signal2

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Signal Function
open PowerSeries (coeff X)

variable {F B : Diagram} {N m n Q t q₀ s : ℕ} {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField}
  {ε : HField} {φ : PowerSeries HField}

namespace Offsets

/-- **Confinement**: an entry of `[X]` of total below `N` which does not vanish lies over an
active source of the first diagonal. -/
theorem confined (d : Offsets h m n Q t q₀ X' Y' ε φ s) :
    ∀ i q, i ≤ N → q ≤ N → i + q < N → ent h.xM i q ≠ 0 →
      ∃ a ≤ i, a ≤ m ∧ ent h.xM a (m - a) ≠ 0 ∧ m - a ≤ q := by
  have vX : ∀ i j, i ≤ N → j ≤ N → i + j < m → ent h.xM i j = 0 :=
    fun i j hi hj c => d.data.vX i j hi hj c
  have keep := changed_low d.changed vX
  intro i q
  induction hw : i + q using Nat.strong_induction_on generalizing i q with
  | _ w ih =>
    intro hi hq lt ne
    by_contra none
    refine ne ?_
    have mN := d.mN
    have lower : ∀ p ≤ i, ∀ r ≤ q, p + r < i + q → ent h.xM p r = 0 := by
      intro p hp r hr c
      by_contra c'
      obtain ⟨a, ap, am, act, aq⟩ := ih (p + r) (by omega) p r rfl (by omega) (by omega)
        (by omega) c'
      exact none ⟨a, by omega, am, act, by omega⟩
    have corner : substXY φ (ent h.xM) i q = ent h.xM i q := by
      unfold substXY
      rw [sum_eq_single i, sum_eq_single q, powC_self d.tangent.1 d.tangent.2,
        powC_self d.tangent.1 d.tangent.2, one_mul, one_mul]
      · intro r hr rq
        have := mem_range.mp hr
        rw [lower i le_rfl r (by omega) (by omega), mul_zero]
      · exact fun c => absurd (mem_range.mpr (Nat.lt_succ_self q)) c
      · intro p hp pi
        refine sum_eq_zero fun r hr => ?_
        have := mem_range.mp hp
        have := mem_range.mp hr
        rw [lower p (by omega) r (by omega) (by omega), mul_zero]
      · exact fun c => absurd (mem_range.mpr (Nat.lt_succ_self i)) c
    rw [← corner, ← d.rep i hi q hq]
    rcases lt_trichotomy (i + q) m with c | c | c
    · rw [keep i q hi hq c.le]
      exact vX i q hi hq c
    · rw [keep i q hi hq c.le]
      by_contra c'
      have e : m - i = q := by omega
      exact none ⟨i, le_rfl, by omega, e ▸ c', e.le⟩
    · exact d.low i hi q hq c (by omega)

/-- **The period of the first diagonal exceeds `N - m`**, by `lem:lowest`. -/
theorem exists_period (d : Offsets h m n Q t q₀ X' Y' ε φ s) :
    ∃ p, N - m < p ∧ ∀ a ≤ m, ent h.xM a (m - a) ≠ 0 → p ∣ a := by
  have data := d.data
  set a := intList (diagList (ent h.xM) m) with ha
  set b := intList (diagList (ent h.turn.xM) n) with hb
  have mN : m ≤ N := data.mN
  have nN : n ≤ N := data.nN
  obtain ⟨skA, skB, hE⟩ := h.lowest_data mN nN data.vX data.vY
  rw [← ha] at skA hE
  rw [← hb] at skB hE
  have Qm : Q ≤ m := by have := data.double; omega
  have tn : t ≤ n := by
    by_contra c
    refine data.activeY ?_
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_col _, rfl]
  have cast : ∀ (f : ℕ → HField) (i : ℕ), intList f i = f i := fun f i => by
    rw [intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]
  have aQ : a (Q : ℤ) ≠ 0 := by
    rw [ha, cast, diagList, ite_eq_left Qm]
    exact data.activeX
  have bt : b (t : ℤ) ≠ 0 := by
    rw [hb, cast, diagList, ite_eq_left tn]
    exact data.activeY
  have support : ∀ (f : ℕ → HField) (x : ℤ), intList f x ≠ 0 →
      ∃ k : ℕ, (k : ℤ) = x ∧ f k ≠ 0 := by
    intro f x hx
    unfold intList at hx
    split_ifs at hx with c
    · exact ⟨x.toNat, by omega, hx⟩
    · exact absurd rfl hx
  have amin : ∀ x, a x ≠ 0 → (Q : ℤ) ≤ x := by
    intro x hx
    obtain ⟨k, rfl, hk⟩ := support _ x hx
    refine Int.ofNat_le.mpr (not_lt.1 fun c => hk ?_)
    unfold diagList
    split_ifs
    exacts [data.minX k c, rfl]
  have bmin : ∀ x, b x ≠ 0 → (t : ℤ) ≤ x := by
    intro x hx
    obtain ⟨k, rfl, hk⟩ := support _ x hx
    refine Int.ofNat_le.mpr (not_lt.1 fun c => hk ?_)
    unfold diagList
    split_ifs
    exacts [data.minY k c, rfl]
  obtain ⟨p₀, hp₀⟩ := Int.subgroup_cyclic (AddSubgroup.closure (Function.support a))
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hp₀
  have memQ : (Q : ℤ) ∈ AddSubgroup.zmultiples (p₀.natAbs : ℤ) :=
    hp₀ ▸ AddSubgroup.subset_closure aQ
  have p0 : (0 : ℤ) < p₀.natAbs := by
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_)
    obtain ⟨z, hz⟩ := Int.mem_zmultiples_iff.1 memQ
    have := skA.pos _ aQ
    rw [c, Nat.cast_zero, zero_mul] at hz
    omega
  have q0 : (0 : ℤ) < q₀ := by
    have mem : (t : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) :=
      data.gcdY ▸ AddSubgroup.subset_closure bt
    obtain ⟨z, hz⟩ := Int.mem_zmultiples_iff.1 mem
    have := skB.pos _ bt
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_)
    rw [c, Nat.cast_zero, zero_mul] at hz
    omega
  obtain ⟨W, l, -, -, l0, -, -, -, lp, -, -, -, -, -, -, -, -, -, blank, j, j0, jl, jne⟩ :=
    lowest_profile skA skB (by exact_mod_cast hE) (by exact_mod_cast mN) (by exact_mod_cast nN)
      p0 q0 hp₀ data.gcdY aQ amin bt bmin (by exact_mod_cast data.order)
  have nm := d.nm
  refine ⟨p₀.natAbs, ?_, fun x xm ne => ?_⟩
  · have far := blank j j0 jne
    have lp' := Int.le_of_dvd p0 lp
    rw [max_eq_left (by exact_mod_cast nm : (n : ℤ) ≤ m)] at far
    omega
  · have ax : a (x : ℤ) ≠ 0 := by
      rw [ha, cast, diagList, ite_eq_left xm]
      exact ne
    have mem : (x : ℤ) ∈ AddSubgroup.zmultiples (p₀.natAbs : ℤ) :=
      hp₀ ▸ AddSubgroup.subset_closure ax
    exact_mod_cast Int.mem_zmultiples_iff.mp mem

/-- A positive item `[Q, Q + N - m]` of one of the two words forces both of its cuts on the
other. -/
private theorem cuts_mate (d : Offsets h m n Q t q₀ X' Y' ε φ s) {W V : Diagram}
    (hW : IsConnectedSkew W) (hV : IsConnectedSkew V) (sW : span W = N) (sV : span V = N)
    (diff : ∀ i q, ent h.xM i q ≠ 0 ↔ ent (cM hV sV) i q ≠ ent (cM hW sW) i q)
    (item : IsPositiveItem (wordX W) (wordY W) Q (Q + (N - m))) :
    IsCut V (Q - 1) ∧ IsCut V (Q + (N - m)) := by
  have Q2 := d.two_le_Q
  have Qm : 2 * Q + 1 ≤ m := d.data.double
  have mN := d.mN
  obtain ⟨p, pc, per⟩ := d.exists_period
  have left : IsCut W (Q - 1) := ⟨by omega, item.cut⟩
  have right : IsCut W (Q + (N - m)) := ⟨by omega, item.ret⟩
  -- an item of `V` across a cut of `W` leaves an unmatched extreme
  have cross : ∀ c b e, IsCut W c → b ≤ c → c < e → IsPositiveItem (wordX V) (wordY V) b e →
      e < span V → ∃ a ≤ b, a ≤ m ∧ ent h.xM a (m - a) ≠ 0 ∧ e ≤ a + (N - m) := by
    intro c b e hc bc ce it eV
    obtain ⟨D, hD⟩ := exists_itemOf hV it eV
    have be : b + (e - b) = e := by have := it.lt; omega
    have ex := hD.extreme_ne_zero hV sV
    rw [be] at ex
    have z := cM_eq_zero_of_cut hW sW hc bc ce (by omega)
    have ne : ent h.xM b (N - e) ≠ 0 := (diff _ _).mpr (by rw [z]; exact ex)
    have := it.lt
    obtain ⟨a, ab, am, act, aq⟩ := d.confined b (N - e) (by omega) (by omega) (by omega) ne
    exact ⟨a, ab, am, act, by omega⟩
  constructor
  · by_contra no
    obtain ⟨b, e, bu, ve, it, eV⟩ := exists_covering_item hV (u := Q - 1) (v := Q) (by omega)
      (by omega) (by omega) fun c c1 c2 => by
        rwa [show c = Q - 1 by omega]
    obtain ⟨a, ab, am, act, -⟩ := cross (Q - 1) b e left bu (by omega) it eV
    rcases Nat.lt_or_ge a Q with c | c
    · exact act (d.data.minX a c)
    · omega
  · by_contra no
    obtain ⟨b, e, bu, ve, it, eV⟩ := exists_covering_item hV (u := Q + (N - m))
      (v := Q + (N - m) + 1) (by omega) (by omega) (by omega) fun c c1 c2 => by
        rwa [show c = Q + (N - m) by omega]
    obtain ⟨a, ab, am, act, ea⟩ := cross (Q + (N - m)) b e right bu (by omega) it eV
    have pa := per a am act
    have pQ := per Q (by omega) d.data.activeX
    have Qa : Q < a := by omega
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub pa pQ)
    omega

private theorem ent_xM (h : Coequal F B N) (i q : ℕ) :
    ent h.xM i q = ent (cM h.right h.span_right) i q - ent (cM h.left h.span_left) i q := by
  unfold ent Coequal.xM
  split_ifs
  · rfl
  · rw [sub_zero]

/-- **Both incident cuts of the exposed item hold on both words.** -/
theorem exposed_cuts (d : Offsets h m n Q t q₀ X' Y' ε φ s)
    (cover : h.Covers Q (N - m) Q (Q + (N - m))) :
    (IsCut F (Q - 1) ∧ IsCut F (Q + (N - m))) ∧
      (IsCut B (Q - 1) ∧ IsCut B (Q + (N - m))) := by
  have Q2 := d.two_le_Q
  have Qm : 2 * Q + 1 ≤ m := d.data.double
  have mN := d.mN
  have own : ∀ {W : Diagram}, span W = N →
      IsPositiveItem (wordX W) (wordY W) Q (Q + (N - m)) →
      IsCut W (Q - 1) ∧ IsCut W (Q + (N - m)) := fun sW it =>
    ⟨⟨by omega, it.cut⟩, ⟨by omega, it.ret⟩⟩
  rcases cover.1 with hF | hB
  · refine ⟨own h.span_left hF, d.cuts_mate h.left h.right h.span_left h.span_right
      (fun i q => ?_) hF⟩
    rw [ent_xM, sub_ne_zero]
  · refine ⟨d.cuts_mate h.right h.left h.span_right h.span_left (fun i q => ?_) hB,
      own h.span_right hB⟩
    rw [ent_xM, sub_ne_zero, ne_comm]

/-- The same interval on the reversed direct order starts at `m - Q`. -/
theorem exposed_cuts_rotate (d : Offsets h m n Q t q₀ X' Y' ε φ s)
    (cover : h.Covers Q (N - m) Q (Q + (N - m))) :
    ∀ (W : Diagram) (_ : W = F ∨ W = B),
      IsCut (rotate W) (m - Q - 1) ∧ IsCut (rotate W) (m - Q + (N - m)) := by
  intro W hW
  have Q2 := d.two_le_Q
  have Qm : 2 * Q + 1 ≤ m := d.data.double
  have mN := d.mN
  obtain ⟨cF, cB⟩ := d.exposed_cuts cover
  have conn : IsConnectedSkew W ∧ span W = N := by
    rcases hW with rfl | rfl
    exacts [⟨h.left, h.span_left⟩, ⟨h.right, h.span_right⟩]
  have cut : IsCut W (Q - 1) ∧ IsCut W (Q + (N - m)) := by
    rcases hW with rfl | rfl
    exacts [cF, cB]
  obtain ⟨hC, sW⟩ := conn
  have turn : ∀ c c', IsCut W c' → c + c' + 1 = N → IsCut (rotate W) c := by
    intro c c' hc e
    refine ⟨by rw [span_rotate]; omega, ?_⟩
    rw [Induction.heightB_rotate hC (by omega), show span W - 1 - c = c' by omega]
    exact hc.2
  exact ⟨turn _ _ cut.2 (by omega), turn _ _ cut.1 (by omega)⟩

end Offsets

end SkewExistenceAyb.Signal2
