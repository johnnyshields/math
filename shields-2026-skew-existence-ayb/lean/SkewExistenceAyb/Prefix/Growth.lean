/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Reach.FullStep

/-!
# Proper alignment along the growth of periods

Formalizes both assertions of `lem:proper-alignment` of `shields-2026-skew-existence-ayb.tex`
for `d ≤ b`, with the growth `d = D_0, D_1, …, D_n = b` of the lemma.

**Differs from the paper's route.**  In the growth step, the character of `ℤ / b` moved by an
offset is replaced by the sum over the translates by the next period: the sum kills every earlier
offset and leaves a difference of the list at the moved grade.  No roots of unity are needed, and
the separate test at `r = 0` with a nonzero leading value at `b` is not used.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N a l e b c d : ℕ}

/-! ## The growth of periods -/

/-- Translation by `t` preserves the lists `g_v`, `0 < v < u`, off the zero class modulo `u` at
the grades with `u ∣ r + v`, `r = c - e`. -/
def Preserves (g : ℕ → ZMod b → HField) (e c u t : ℕ) : Prop :=
  ∀ v, 0 < v → v < u → ∀ x : ZMod b,
    ¬ ((c : ZMod u) - e + v = 0 ∧ (x.val : ZMod u) = 0) → g v (x + t) = g v x

theorem preserves_neg {g : ℕ → ZMod b → HField} {e c u t : ℕ} :
    Preserves (-g) e c u t ↔ Preserves g e c u t := by
  simp [Preserves, Pi.neg_apply, neg_inj]

/-- **The growth of `subsec:proper-alignment`**: a chain `d = D_0 ∣ D_1 ∣ … ∣ D_n = b` in which
`D_{i+1}` preserves the lists at the grades below `D_i`, and divides every multiple of `D_i` that
does so. -/
structure Growth (g : ℕ → ZMod b → HField) (e c d n : ℕ) (D : ℕ → ℕ) : Prop where
  base : D 0 = d
  top : D n = b
  dvd_next : ∀ i < n, D i ∣ D (i + 1)
  keeps : ∀ i < n, Preserves g e c (D i) (D (i + 1))
  least : ∀ i < n, ∀ t, D i ∣ t → Preserves g e c (D i) t → D (i + 1) ∣ t

namespace Growth

variable {g : ℕ → ZMod b → HField} {n : ℕ} {D : ℕ → ℕ}

theorem neg (G : Growth g e c d n D) : Growth (-g) e c d n D where
  base := G.base
  top := G.top
  dvd_next := G.dvd_next
  keeps i hi := preserves_neg.mpr (G.keeps i hi)
  least i hi t ht h := G.least i hi t ht (preserves_neg.mp h)

theorem dvd_of_le (G : Growth g e c d n D) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : D i ∣ D j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => exact (ih (by omega)).trans (G.dvd_next j (by omega))

theorem dvd_top (G : Growth g e c d n D) {i : ℕ} (hi : i ≤ n) : D i ∣ b :=
  G.top ▸ G.dvd_of_le hi le_rfl

theorem base_dvd (G : Growth g e c d n D) {i : ℕ} (hi : i ≤ n) : d ∣ D i :=
  G.base ▸ G.dvd_of_le (Nat.zero_le i) hi

end Growth

/-! ## Sums over a class of `ℤ / b` -/

section Class

variable [NeZero b] {u : ℕ} (hu : u ∣ b)

/-- A sum over a class modulo `u` is invariant under a translation by a multiple of `u`. -/
private theorem sum_class_shift (ρ : ZMod u) (k : ZMod b) (hk : ZMod.castHom hu (ZMod u) k = 0)
    (F : ZMod b → HField) :
    ∑ z with ZMod.castHom hu (ZMod u) z = ρ, F (z + k)
      = ∑ z with ZMod.castHom hu (ZMod u) z = ρ, F z := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun z => ?_
  simp only [Equiv.coe_addRight, map_add, hk, add_zero]

omit [NeZero b] in
private theorem cast_val [NeZero b] (z : ZMod b) :
    ((z.val : ℕ) : ZMod u) = ZMod.castHom hu (ZMod u) z := by
  conv_rhs => rw [← ZMod.natCast_zmod_val z]
  rw [map_natCast]

end Class

/-- The representative of `z` in `[1, b]`. -/
private def rep (z : ZMod b) : ℕ := if z.val = 0 then b else z.val

private theorem rep_spec [NeZero b] (z : ZMod b) :
    0 < rep z ∧ rep z ≤ b ∧ (rep z : ZMod b) = z := by
  have hb := Nat.pos_of_ne_zero (NeZero.ne b)
  have lt := ZMod.val_lt z
  unfold rep
  split_ifs with h
  · refine ⟨hb, le_rfl, ?_⟩
    rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val z, h, Nat.cast_zero]
  · exact ⟨by omega, lt.le, ZMod.natCast_zmod_val z⟩

/-! ## The test on a matched item -/

namespace LeadingCycle

variable {F G E E' : Diagram} {h : Coequal F G N} {B : ZMod d → HField}
  {g : ℕ → ZMod b → HField}

/-- The difference of `eq:short-conjugation` at grade `v = w - t`, read on the lists. -/
private theorem test_term (L : FullLists h e b c g) (haN : a + l < N) {t w j : ℕ} (ht : t ≤ w)
    (hwb : w - t < b) (hj : 0 < j) (hjw : j + w + e < l)
    (hex : ∀ x : ℕ, x = a + j + w ∨ x = j + w - t →
      ¬ ((c : ZMod b) - e + (w - t : ℕ) = 0 ∧ (x : ZMod b) = 0)) :
    h.rx (a + j + w) (a + j + e + t) - h.rx (j + w - t) (j + e)
      = g (w - t) ((a + j + w : ℕ) : ZMod b) - g (w - t) ((j + w - t : ℕ) : ZMod b) := by
  have v1 := L (w - t) hwb (a + j + w) (by omega) (by omega) (by omega) (by omega)
    (hex _ (Or.inl rfl))
  have v2 := L (w - t) hwb (j + w - t) (by omega) (by omega) (by omega) (by omega)
    (hex _ (Or.inr rfl))
  rw [show a + j + w + e - (w - t) = a + j + e + t by omega] at v1
  rw [show j + w - t + e - (w - t) = j + e by omega] at v2
  rw [v1, v2]

/-- **The tests on a class.**  Let `u ≥ d` divide `a` and `b`, and let the grades `w - t` at the
offsets `t` with `ν_t ≠ 0` be positive and free of the omitted class at `x`.  Then
`∑_t ν_t (g_{w-t}(y + a) - g_{w-t}(y - (t : ZMod b))) = 0` on the whole class of `x` modulo `u`. -/
private theorem class_test (H : LeadingCycle h e b c d B) (L : FullLists h e b c g)
    (M : Matched (D := E) (D' := E') h a l) {u w : ℕ} (hub : u ∣ b) (hdu : d ≤ u)
    (hua : u ∣ a) (hwb : w < b) (hwl : ∀ j, j + e ≤ b + c → j + w + e < l) (x : ZMod b)
    (hν : ∀ t ≤ w, coeff t (M.left.nu h.left) ≠ 0 → u ∣ t ∧ t < w ∨ t = 0 ∧ 0 < w)
    (hfree : ∀ t ≤ w, coeff t (M.left.nu h.left) ≠ 0 →
      ¬ ((c : ZMod u) - e + (w - t : ℕ) = 0 ∧ (x.val : ZMod u) = 0)) :
    ∀ y : ZMod b, ZMod.castHom hub (ZMod u) y = ZMod.castHom hub (ZMod u) x →
      ∑ t ∈ Finset.range (w + 1), coeff t (M.left.nu h.left)
        * (g (w - t) (y + a) - g (w - t) (y - (t : ZMod b))) = 0 := by
  have hb := H.pos
  have : NeZero b := ⟨by omega⟩
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have hed := H.lt_step
  set φ := ZMod.castHom hub (ZMod u) with hφ
  set Hs : ZMod b → HField := fun y => ∑ t ∈ Finset.range (w + 1), coeff t (M.left.nu h.left)
    * (g (w - t) (y + a) - g (w - t) (y - (t : ZMod b))) with hHs
  have aφ : φ (a : ZMod b) = 0 := by
    rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hua
  have tu : ∀ t ≤ w, coeff t (M.left.nu h.left) ≠ 0 → u ∣ t := fun t ht h0 => by
    rcases hν t ht h0 with c' | c'
    · exact c'.1
    · exact c'.1 ▸ dvd_zero u
  -- the test at a representative
  have direct : ∀ y : ZMod b, φ y = φ x → rep (y - (w : ZMod b)) + e ≤ b + c → Hs y = 0 := by
    intro y hy hj
    obtain ⟨j0, -, jc⟩ := rep_spec (y - (w : ZMod b))
    set j := rep (y - (w : ZMod b)) with hjdef
    have yj : y = (j : ZMod b) + w := by rw [jc, sub_add_cancel]
    have conj := M.kernel_conjugation H.reach (j := j) (w := w) j0 (hwl j hj)
    rw [hHs]
    refine (Finset.sum_congr rfl fun t ht => ?_).trans conj
    have htw : t ≤ w := by have := Finset.mem_range.mp ht; omega
    by_cases h0 : coeff t (M.left.nu h.left) = 0
    · rw [h0, zero_mul, zero_mul]
    congr 1
    have htu := tu t htw h0
    have hex : ∀ z : ℕ, z = a + j + w ∨ z = j + w - t →
        ¬ ((c : ZMod b) - e + (w - t : ℕ) = 0 ∧ (z : ZMod b) = 0) := by
      rintro z hz ⟨c1, c2⟩
      have c1' := congrArg φ c1
      have c2' := congrArg φ c2
      rw [map_add, map_sub, map_natCast, map_natCast, map_natCast, map_zero] at c1'
      rw [map_natCast, map_zero] at c2'
      refine hfree t htw h0 ⟨c1', ?_⟩
      rw [cast_val hub x, ← hφ, ← hy, yj, map_add, map_natCast, map_natCast, ← c2']
      rcases hz with rfl | rfl
      · rw [Nat.cast_add, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hua, zero_add]
      · rw [Nat.cast_sub (by omega), Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr htu,
          sub_zero]
    have hwt : w - t < b := by omega
    rw [test_term L hlN htw hwt j0 (hwl j hj) hex, yj, Nat.cast_add, Nat.cast_add,
      Nat.cast_sub (show t ≤ j + w by omega), Nat.cast_add,
      show (a : ZMod b) + (j : ZMod b) + (w : ZMod b) = (j : ZMod b) + w + a by ring]
  -- the class sum vanishes
  have total : ∑ y with φ y = φ x, Hs y = 0 := by
    rw [hHs, Finset.sum_comm]
    refine Finset.sum_eq_zero fun t ht => ?_
    have htw : t ≤ w := by have := Finset.mem_range.mp ht; omega
    rw [← Finset.mul_sum]
    by_cases h0 : coeff t (M.left.nu h.left) = 0
    · rw [h0, zero_mul]
    have htu := tu t htw h0
    have k0 : φ ((a : ZMod b) + t) = 0 := by
      rw [map_add, aφ, zero_add, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr htu
    have := sum_class_shift hub (φ x) _ k0 (fun z => g (w - t) (z - (t : ZMod b)))
    have e1 : ∀ z : ZMod b, g (w - t) (z + ((a : ZMod b) + t) - (t : ZMod b)) = g (w - t) (z + a) :=
      fun z => by rw [← add_assoc, add_sub_cancel_right]
    simp only [e1] at this
    rw [Finset.sum_sub_distrib, this, sub_self, mul_zero]
  -- at most one representative is lost
  intro y hy
  change Hs y = 0
  by_cases hj : rep (y - (w : ZMod b)) + e ≤ b + c
  · exact direct y hy hj
  have others : ∀ z, φ z = φ x → z ≠ y → Hs z = 0 := by
    intro z hz hzy
    refine direct z hz ?_
    by_contra c0
    apply hzy
    obtain ⟨-, r1, c1⟩ := rep_spec (y - (w : ZMod b))
    obtain ⟨-, r2, c2⟩ := rep_spec (z - (w : ZMod b))
    have same : ((rep (y - (w : ZMod b)) : ℕ) : ZMod u) = (rep (z - (w : ZMod b)) : ℕ) := by
      have q1 := congrArg φ c1
      have q2 := congrArg φ c2
      rw [map_natCast, map_sub] at q1 q2
      rw [q1, q2, hy, hz]
    have eq : rep (y - (w : ZMod b)) = rep (z - (w : ZMod b)) := by
      rcases Nat.le_total (rep (y - (w : ZMod b))) (rep (z - (w : ZMod b))) with o | o
      · have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff
          (rep (z - (w : ZMod b)) - rep (y - (w : ZMod b))) u).mp
          (by rw [Nat.cast_sub o, same, sub_self])) (by omega)
        omega
      · have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff
          (rep (y - (w : ZMod b)) - rep (z - (w : ZMod b))) u).mp
          (by rw [Nat.cast_sub o, same, sub_self])) (by omega)
        omega
    have := congrArg (fun m : ℕ => (m : ZMod b)) eq
    simp only [c1, c2] at this
    exact (sub_left_inj.mp this).symm
  rwa [Finset.sum_eq_single y] at total
  · intro z hz hzy
    exact others z (Finset.mem_filter.mp hz).2 hzy
  · exact fun c0 => (c0 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)).elim

/-- **The first step of the growth**: the row gauge has no offset off `d` below `D`, for any
multiple `D ∣ b` of `d` dividing `a`. -/
private theorem nu_off_base (H : LeadingCycle h e b c d B) (L : FullLists h e b c g)
    (M : Matched (D := E) (D' := E') h a l) {D : ℕ} (hdD : d ∣ D) (hDa : D ∣ a)
    (hDb : D ≤ b) (hwl : ∀ w < D, ∀ j, j + e ≤ b + c → j + w + e < l) :
    ∀ s < D, ¬ d ∣ s → coeff s (M.left.nu h.left) = 0 := by
  have hed := H.lt_step
  have hb := H.pos
  have : NeZero d := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have hdb := H.step_dvd
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have hda : d ∣ a := hdD.trans hDa
  set φ := ZMod.castHom hdb (ZMod d) with hφ
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hsD hds
  have sZ : (s : ZMod d) ≠ 0 := fun c0 => hds ((ZMod.natCast_eq_zero_iff _ _).mp c0)
  have s0 : 0 < s := Nat.pos_of_ne_zero fun c0 => hds (c0 ▸ dvd_zero d)
  -- the class to be avoided
  set z₀ : ZMod d := if c = e then -(s : ZMod d) else (c : ZMod d) - e with hz₀
  obtain ⟨ρ, hρ, hBρ, hmove⟩ : ∃ ρ, ρ ≠ z₀ ∧ B ρ ≠ 0 ∧ B (ρ + s) ≠ B ρ := by
    by_contra none
    push Not at none
    exact sZ (H.least _ (periodic_of_one_exception B _ (s : ZMod d) z₀ H.odd
      fun x hx hBx => none x hx hBx))
  have B0 : c ≤ e → B 0 = 0 := by
    intro hce
    have o := H.odd 0
    rcases hce.lt_or_eq with q | q
    · rw [sub_zero] at o
      have bl := H.blank (e - c) (by omega) (by omega)
      rw [Nat.cast_sub q.le, neg_sub] at bl
      rw [bl] at o
      exact neg_eq_zero.mp o.symm
    · rw [q, sub_self, sub_zero] at o
      have h2 : (2 : HField) * B 0 = 0 := by linear_combination o
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have zc : ∀ z : ZMod b, φ z = ρ → ∀ x : ℕ, (x : ZMod b) = z → (x : ZMod d) = ρ := by
    intro z hz x hx
    rw [← hz, ← hx, map_natCast]
  -- the representatives all fit
  have fits : ∀ z : ZMod b, φ z = ρ → rep z + e ≤ b + c := by
    intro z hz
    obtain ⟨r0, rb, rc⟩ := rep_spec z
    by_contra c0
    refine hBρ ?_
    have hdZ : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdb
    have rd : ρ = -((b - rep z : ℕ) : ZMod d) := by
      rw [Nat.cast_sub rb, hdZ, zero_sub, neg_neg, zc z hz _ rc]
    rcases Nat.eq_zero_or_pos (b - rep z) with q | q
    · rw [rd, q, Nat.cast_zero, neg_zero]; exact B0 (by omega)
    · rw [rd]; exact H.blank _ q (by omega)
  -- the excluded values of the leading list
  have noex : ∀ x : ℕ, (x : ZMod d) = ρ ∨ (x : ZMod d) = ρ + s → ¬ (c = e ∧ b ∣ x) := by
    rintro x hx ⟨hce, hbx⟩
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hdb.trans hbx)] at hx
    rcases hx with hx | hx
    · exact hBρ (hx ▸ B0 hce.le)
    · refine hρ ?_
      rw [hz₀, ite_eq_left hce]
      exact eq_neg_of_add_eq_zero_left hx.symm
  set J : Finset (ZMod b) := Finset.univ.filter (fun z => φ z = ρ) with hJ
  have memJ : ∀ z ∈ J, φ z = ρ := fun z hz => (Finset.mem_filter.mp hz).2
  have Jne : J.Nonempty := by
    refine ⟨(ρ.val : ZMod b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  have total : ∑ z ∈ J, ∑ t ∈ Finset.range (s + 1), coeff t (M.left.nu h.left)
      * (h.rx (a + rep z + s) (a + rep z + e + t) - h.rx (rep z + s - t) (rep z + e)) = 0 :=
    Finset.sum_eq_zero fun z hz =>
      M.kernel_conjugation H.reach (j := rep z) (w := s) (rep_spec z).1
        (hwl s hsD _ (fits z (memJ z hz)))
  rw [Finset.sum_comm, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at total
  · have term : ∀ z ∈ J, coeff s (M.left.nu h.left)
        * (h.rx (a + rep z + s) (a + rep z + e + s) - h.rx (rep z + s - s) (rep z + e))
          = coeff s (M.left.nu h.left) * (B (ρ + s) - B ρ) := by
      intro z hz
      obtain ⟨r0, rb, rc⟩ := rep_spec z
      have r1 := zc z (memJ z hz) _ rc
      have cast1 : ((a + rep z + s : ℕ) : ZMod d) = ρ + s := by
        rw [Nat.cast_add, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hda, zero_add, r1]
      have hw := hwl s hsD _ (fits z (memJ z hz))
      congr 1
      rw [Nat.add_sub_cancel, show a + rep z + e + s = a + rep z + s + e by omega,
        H.values _ (by omega) (by omega) (noex _ (Or.inr cast1)), cast1,
        H.values _ r0 (by omega) (noex _ (Or.inl r1)), r1]
    rw [Finset.sum_congr rfl term, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, mul_eq_zero]
      at total
    rcases total with q | q | q
    · exact absurd q (Nat.cast_ne_zero.mpr Jne.card_pos.ne')
    · exact q
    · exact absurd (sub_eq_zero.mp q) hmove
  -- the earlier offsets
  · intro t ht
    have hts := Finset.mem_range.mp ht
    rw [← Finset.mul_sum]
    by_cases h0 : coeff t (M.left.nu h.left) = 0
    · rw [h0, zero_mul]
    have dt : d ∣ t := by
      by_contra c0
      exact h0 (ih t hts (by omega) c0)
    have tZ : (t : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dt
    have each : ∀ z ∈ J,
        h.rx (a + rep z + s) (a + rep z + e + t) - h.rx (rep z + s - t) (rep z + e)
          = g (s - t) (z + s + a) - g (s - t) (z + ((s - t : ℕ) : ZMod b)) := by
      intro z hz
      obtain ⟨r0, rb, rc⟩ := rep_spec z
      have r1 := zc z (memJ z hz) _ rc
      have hw := hwl s hsD _ (fits z (memJ z hz))
      have hex : ∀ x : ℕ, x = a + rep z + s ∨ x = rep z + s - t →
          ¬ ((c : ZMod b) - e + (s - t : ℕ) = 0 ∧ (x : ZMod b) = 0) := by
        rintro x hx ⟨c1, c2⟩
        have c1' := congrArg φ c1
        have c2' := congrArg φ c2
        rw [map_add, map_sub, map_natCast, map_natCast, map_natCast, map_zero,
          Nat.cast_sub hts.le, tZ, sub_zero] at c1'
        rw [map_natCast, map_zero] at c2'
        have xd : (x : ZMod d) = ρ + s := by
          rcases hx with rfl | rfl
          · rw [Nat.cast_add, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hda, zero_add, r1]
          · rw [Nat.cast_sub (by omega), Nat.cast_add, tZ, sub_zero, r1]
        rw [xd] at c2'
        have ρr : ρ = (c : ZMod d) - e := by linear_combination c2' - c1'
        by_cases hce : c = e
        · rw [hce, sub_self, zero_add] at c1'
          exact sZ c1'
        · exact hρ (by rw [hz₀, ite_eq_right hce, ρr])
      rw [test_term L hlN hts.le (by omega) r0 hw hex, Nat.cast_add, Nat.cast_add, rc,
        Nat.cast_sub (show t ≤ rep z + s by omega), Nat.cast_add, rc, Nat.cast_sub hts.le,
        show (a : ZMod b) + z + s = z + s + a by ring,
        show z + (s : ZMod b) - t = z + (s - t) by ring]
    have k0 : φ ((a : ZMod b) + t) = 0 := by
      rw [map_add, map_natCast, map_natCast, tZ, add_zero]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hda
    have shift := sum_class_shift hdb ρ _ k0
      (fun z => g (s - t) (z + ((s - t : ℕ) : ZMod b)))
    have e1 : ∀ z : ZMod b, g (s - t) (z + ((a : ZMod b) + t) + ((s - t : ℕ) : ZMod b))
        = g (s - t) (z + s + a) := fun z => by
      rw [Nat.cast_sub hts.le]; congr 1; ring
    simp only [e1] at shift
    rw [Finset.sum_congr rfl each, Finset.sum_sub_distrib, shift, sub_self, mul_zero]

omit d in
/-- Translation by a multiple of the preserving period. -/
private theorem preserves_translate {u u' : ℕ} [NeZero b] (hu : u ∣ u') (hub : u ∣ b)
    (hu'b : u' ∣ b) (P : Preserves g e c u u') {v : ℕ} (v0 : 0 < v) (vu : v < u) (x k : ZMod b)
    (hx : ¬ ((c : ZMod u) - e + v = 0 ∧ (x.val : ZMod u) = 0))
    (hk : ZMod.castHom hu'b (ZMod u') k = 0) : g v (x + k) = g v x := by
  obtain ⟨m, hm⟩ : u' ∣ k.val := by
    rw [← ZMod.natCast_eq_zero_iff, cast_val hu'b, hk]
  have ku : k = ((m * u' : ℕ) : ZMod b) := by
    rw [mul_comm, ← hm, ZMod.natCast_zmod_val]
  rw [ku]
  clear ku hm hk
  induction m with
  | zero => rw [zero_mul, Nat.cast_zero, add_zero]
  | succ m ih =>
    have step : ((m + 1) * u' : ℕ) = m * u' + u' := by ring
    rw [step, Nat.cast_add, ← add_assoc, ← ih]
    refine P v v0 vu _ fun q => hx ⟨q.1, ?_⟩
    have z : ((m * u' : ℕ) : ZMod u) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hu.mul_left m)
    rw [cast_val hub] at q ⊢
    have := q.2
    rwa [map_add, map_natCast, z, add_zero] at this

/-- **The growth of the row gauge**: along the chain, as long as `D_i ∣ a`, the offsets of `ν`
below `D = D_m ∣ a` are multiples of `D_i`. -/
private theorem nu_off_chain (H : LeadingCycle h e b c d B) (L : FullLists h e b c g) {n : ℕ}
    {D : ℕ → ℕ} (Gr : Growth g e c d n D) (M : Matched (D := E) (D' := E') h a l) {m : ℕ}
    (hm : m ≤ n) (hDa : D m ∣ a) (hwl : ∀ w < D m, ∀ j, j + e ≤ b + c → j + w + e < l) :
    ∀ i ≤ m, ∀ t < D m, coeff t (M.left.nu h.left) ≠ 0 → D i ∣ t := by
  have hed := H.lt_step
  have hb := H.pos
  have : NeZero b := ⟨by omega⟩
  have Dmb : D m ≤ b := Nat.le_of_dvd hb (Gr.dvd_top hm)
  intro i
  induction i with
  | zero =>
    intro _ t ht h0
    rw [Gr.base]
    by_contra c0
    exact h0 (H.nu_off_base L M (Gr.base_dvd hm) hDa Dmb hwl t ht c0)
  | succ i ih =>
    intro him
    have ih := ih (by omega)
    set u := D i with hu
    set u' := D (i + 1) with hu'
    have uu' : u ∣ u' := Gr.dvd_next i (by omega)
    have u'm : u' ∣ D m := Gr.dvd_of_le him hm
    have um : u ∣ D m := uu'.trans u'm
    have ub : u ∣ b := Gr.dvd_top (by omega)
    have u'b : u' ∣ b := Gr.dvd_top (by omega)
    have ua : u ∣ a := um.trans hDa
    have u'a : u' ∣ a := u'm.trans hDa
    have du : d ≤ u := Nat.le_of_dvd
      (Nat.pos_of_ne_zero fun c0 => by rw [c0] at ub; exact absurd (zero_dvd_iff.mp ub) hb.ne')
      (Gr.base_dvd (by omega))
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ihs =>
    intro hsD h0
    by_contra hus
    have us : u ∣ s := ih s hsD h0
    obtain ⟨v, v0, vu, x, hx, hmove⟩ : ∃ v, 0 < v ∧ v < u ∧ ∃ x : ZMod b,
        ¬ ((c : ZMod u) - e + v = 0 ∧ (x.val : ZMod u) = 0) ∧ g v (x + s) ≠ g v x := by
      by_contra none
      push Not at none
      exact hus (Gr.least i (by omega) s us fun v v0 vu x hx =>
        none v v0 vu x fun p q => hx ⟨p, q⟩)
    have suD : s + u ≤ D m := by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub um us)
      omega
    set w := s + v with hw
    have wD : w < D m := by omega
    set φ := ZMod.castHom ub (ZMod u) with hφ
    set φ' := ZMod.castHom u'b (ZMod u') with hφ'
    set y₀ : ZMod b := x + s with hy₀
    have y₀x : φ y₀ = φ x := by
      rw [hy₀, map_add, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr us, add_zero]
    -- an offset with `ν_t ≠ 0` is a multiple of `u` at most `s`
    have offs : ∀ t ≤ w, coeff t (M.left.nu h.left) ≠ 0 → u ∣ t ∧ t ≤ s := by
      intro t ht h0t
      have ut := ih t (by omega) h0t
      refine ⟨ut, ?_⟩
      by_contra c0
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub ut us)
      omega
    have test : ∀ y : ZMod b, φ y = φ x →
        ∑ t ∈ Finset.range (w + 1), coeff t (M.left.nu h.left)
          * (g (w - t) (y + a) - g (w - t) (y - (t : ZMod b))) = 0 := by
      refine H.class_test L M ub du ua (by omega) (hwl w wD) x ?_ ?_
      · intro t ht h0t
        have := offs t ht h0t
        exact Or.inl ⟨this.1, by omega⟩
      · intro t ht h0t q
        obtain ⟨ut, ts⟩ := offs t ht h0t
        have wt : ((w - t : ℕ) : ZMod u) = v := by
          rw [show w - t = (s - t) + v by omega, Nat.cast_add,
            (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_sub us ut), zero_add]
        rw [wt] at q
        exact hx q
    -- sum the tests over the translates by the next period
    set K : Finset (ZMod b) := Finset.univ.filter (fun z => φ' z = 0) with hK
    have Kne : K.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero _⟩⟩
    have memK : ∀ z ∈ K, φ' z = 0 := fun z hz => (Finset.mem_filter.mp hz).2
    have Kφ : ∀ z ∈ K, φ z = 0 := by
      intro z hz
      have h1 := memK z hz
      rw [hφ', ← cast_val u'b, ZMod.natCast_eq_zero_iff] at h1
      rw [hφ, ← cast_val ub, ZMod.natCast_eq_zero_iff]
      exact uu'.trans h1
    have summed : ∑ z ∈ K, ∑ t ∈ Finset.range (w + 1), coeff t (M.left.nu h.left)
        * (g (w - t) (y₀ + z + a) - g (w - t) (y₀ + z - (t : ZMod b))) = 0 :=
      Finset.sum_eq_zero fun z hz => test _ (by rw [map_add, y₀x, Kφ z hz, add_zero])
    rw [Finset.sum_comm, Finset.sum_eq_single s] at summed
    rotate_left
    · intro t ht hts
      have htw : t ≤ w := by have := Finset.mem_range.mp ht; omega
      rw [← Finset.mul_sum]
      by_cases h0t : coeff t (M.left.nu h.left) = 0
      · rw [h0t, zero_mul]
      obtain ⟨-, tle⟩ := offs t htw h0t
      have u't : u' ∣ t := ihs t (by omega) (by omega) h0t
      have k0 : φ' ((a : ZMod b) + t) = 0 := by
        rw [map_add, map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr u'a,
          (ZMod.natCast_eq_zero_iff _ _).mpr u't, add_zero]
      have shift := sum_class_shift u'b 0 _ k0 (fun z => g (w - t) (y₀ + z - (t : ZMod b)))
      have e1 : ∀ z : ZMod b, g (w - t) (y₀ + (z + ((a : ZMod b) + t)) - (t : ZMod b))
          = g (w - t) (y₀ + z + a) := fun z => by congr 1; ring
      simp only [e1] at shift
      rw [Finset.sum_sub_distrib, hK, hφ', shift, sub_self, mul_zero]
    · exact fun c0 => absurd (Finset.mem_range.mpr (by omega)) c0
    have P := Gr.keeps i (by omega)
    have aφ' : φ' (a : ZMod b) = 0 := by
      rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).mpr u'a
    have term : ∀ z ∈ K, coeff s (M.left.nu h.left)
        * (g (w - s) (y₀ + z + a) - g (w - s) (y₀ + z - s))
          = coeff s (M.left.nu h.left) * (g v (x + s) - g v x) := by
      intro z hz
      have h1 : g v (x + s + (z + a)) = g v (x + s) :=
        preserves_translate uu' ub u'b P v0 vu _ _ (fun q => hx ⟨q.1, by
            rw [cast_val ub, ← hφ, ← y₀x, hφ, ← cast_val ub]; exact q.2⟩)
          (by rw [map_add, ← hφ', memK z hz, aφ', add_zero])
      have h2 : g v (x + z) = g v x :=
        preserves_translate uu' ub u'b P v0 vu _ _ hx (memK z hz)
      rw [show w - s = v by omega, show y₀ + z + a = x + s + (z + a) by rw [hy₀]; ring,
        show y₀ + z - s = x + z by rw [hy₀]; ring, h1, h2]
    rw [Finset.sum_congr rfl term, Finset.sum_const, nsmul_eq_mul, mul_eq_zero,
      mul_eq_zero] at summed
    rcases summed with q | q | q
    · exact absurd q (Nat.cast_ne_zero.mpr Kne.card_pos.ne')
    · exact h0 q
    · exact hmove (sub_eq_zero.mp q)

/-- **The next period divides the start of the item.** -/
private theorem next_dvd (H : LeadingCycle h e b c d B) (L : FullLists h e b c g) {n : ℕ}
    {D : ℕ → ℕ} (Gr : Growth g e c d n D) (M : Matched (D := E) (D' := E') h a l) {m : ℕ}
    (hm : m < n) (hDa : D m ∣ a) (hwl : ∀ w < D m, ∀ j, j + e ≤ b + c → j + w + e < l) :
    D (m + 1) ∣ a := by
  have hed := H.lt_step
  have hb := H.pos
  have : NeZero b := ⟨by omega⟩
  have ub : D m ∣ b := Gr.dvd_top hm.le
  have Dmb : D m ≤ b := Nat.le_of_dvd hb ub
  have du : d ≤ D m := Nat.le_of_dvd
    (Nat.pos_of_ne_zero fun c0 => by rw [c0] at ub; exact absurd (zero_dvd_iff.mp ub) hb.ne')
    (Gr.base_dvd hm.le)
  refine Gr.least m hm a hDa fun v v0 vu x hx => ?_
  have nu0 : coeff 0 (M.left.nu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact (constantCoeff_nu M.left h.left).1
  have only : ∀ t ≤ v, coeff t (M.left.nu h.left) ≠ 0 → t = 0 := by
    intro t ht h0
    have := H.nu_off_chain L Gr M hm.le hDa hwl m le_rfl t (by omega) h0
    exact Nat.eq_zero_of_dvd_of_lt this (by omega)
  have test := H.class_test L M (u := D m) (w := v) ub du hDa (by omega) (hwl v vu) x
    (fun t ht h0 => Or.inr ⟨only t ht h0, v0⟩)
    (fun t ht h0 q => by
      rw [only t ht h0, Nat.sub_zero] at q
      exact hx q) x rfl
  rw [Finset.sum_eq_single 0] at test
  · rw [nu0, one_mul, Nat.sub_zero, Nat.cast_zero, sub_zero] at test
    exact sub_eq_zero.mp test
  · intro t ht ht0
    have htv : t ≤ v := by have := Finset.mem_range.mp ht; omega
    have : coeff t (M.left.nu h.left) = 0 := by
      by_contra h0
      exact ht0 (only t htv h0)
    rw [this, zero_mul]
  · exact fun c0 => absurd (Finset.mem_range.mpr (Nat.succ_pos v)) c0

/-- Along the growth every period divides both `a` and `l - c`, and at `D_n = b` the row gauge is
one through order `b - 1`. -/
private theorem nu_eq_one_growth (H : LeadingCycle h e b c d B) (L : FullLists h e b c g)
    {n : ℕ} {D : ℕ → ℕ} (Gr : Growth g e c d n D) (M : Matched (D := E) (D' := E') h a l)
    (ha : b ∣ a) (hl : 2 * b + c ≤ l) :
    ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0 := by
  intro s s0 sb
  by_contra h0
  have hwl : ∀ w < D n, ∀ j, j + e ≤ b + c → j + w + e < l := by
    intro w hw j hj
    rw [Gr.top] at hw
    omega
  have := H.nu_off_chain L Gr M le_rfl (Gr.top.symm ▸ ha) hwl n le_rfl s (by rw [Gr.top]; exact sb)
    h0
  rw [Gr.top] at this
  have := Nat.eq_zero_of_dvd_of_lt this sb
  omega

/-- **`lem:proper-alignment`**: let the periods grow from `d` to `b`.  A positive item
`[a, a+l]` with `l > b + c` has `b ∣ a`, `l ≡ c (mod b)`, `l ≥ 2 b + c`, and both gauges of
`eq:local-block` are one through order `b - 1`. -/
theorem proper_alignment_growth {A : Diagram} (H : LeadingCycle h e b c d B)
    (L : FullLists h e b c g) {n : ℕ} {D : ℕ → ℕ} (Gr : Growth g e c d n D)
    (hN : (N : ZMod b) = c) (hA : ItemOf F a l A) (hpos : IsPositiveItem (wordX F) (wordY F) a (a
      + l))
    (hl : b + c < l) :
    b ∣ a ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧
      (∀ s, 0 < s → s < b → coeff s (hA.nu h.left) = 0) ∧
      ∀ s, 0 < s → s < b → coeff s (hA.mu h.left) = 0 := by
  have hed := H.lt_step
  have hb := H.pos
  have : NeZero b := ⟨by omega⟩
  have hdb : d ≤ b := Nat.le_of_dvd hb H.step_dvd
  obtain ⟨A', M, -⟩ := h.reach_match_item H.reach hA hpos (by omega)
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  obtain ⟨da, dl⟩ := H.proper_alignment hA hpos (by omega)
  -- the two divisibilities along the chain
  have grow : ∀ i ≤ n, D i ∣ a ∧ D i ∣ N - (a + l) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Gr.base]
      refine ⟨da, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hlN.le, Nat.cast_add,
        (ZMod.natCast_eq_zero_iff _ _).mpr da, zero_add, H.span_eq, dl, sub_self]
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have ub : D i ∣ b := Gr.dvd_top (by omega)
      have Dib : D i ≤ b := Nat.le_of_dvd hb ub
      -- `l - c` is a multiple of `D i` above `b`
      have lc : b + D i ≤ l - c := by
        have l0 : ((l - c : ℕ) : ZMod (D i)) = 0 := by
          have s0 : ((N - (a + l) : ℕ) : ZMod (D i)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr h2
          rw [Nat.cast_sub hlN.le, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr h1,
            zero_add] at s0
          have Nc : (N : ZMod (D i)) = c := by
            have := congrArg (ZMod.castHom ub (ZMod (D i))) hN
            rwa [map_natCast, map_natCast] at this
          rw [Nat.cast_sub (by omega), sub_eq_zero, ← Nc]
          exact (sub_eq_zero.mp s0).symm
        have dlc := (ZMod.natCast_eq_zero_iff _ _).mp l0
        have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dlc ub)
        omega
      have hwl : ∀ w < D i, ∀ j, j + e ≤ b + c → j + w + e < l := fun w hw j hj => by omega
      refine ⟨H.next_dvd L Gr M (by omega) h1 hwl, ?_⟩
      exact H.turn.next_dvd L.turn Gr.neg M.turn (by omega) h2 hwl
  have ba : b ∣ a := Gr.top ▸ (grow n le_rfl).1
  have bt : b ∣ N - (a + l) := Gr.top ▸ (grow n le_rfl).2
  have lc : (l : ZMod b) = c := by
    have s0 : ((N - (a + l) : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr bt
    rw [Nat.cast_sub hlN.le, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr ba, zero_add,
      hN, sub_eq_zero] at s0
    exact s0.symm
  have h2 : 2 * b + c ≤ l := by
    have e1 : ((l - c : ℕ) : ZMod b) = 0 := by rw [Nat.cast_sub (by omega), lc, sub_self]
    have := Nat.le_of_dvd (by omega)
      (Nat.dvd_sub ((ZMod.natCast_eq_zero_iff _ _).mp e1) (dvd_refl b))
    omega
  exact ⟨ba, lc, h2, H.nu_eq_one_growth L Gr M ba h2,
    H.turn.nu_eq_one_growth L.turn Gr.neg M.turn bt h2⟩

end LeadingCycle

end SkewExistenceAyb
