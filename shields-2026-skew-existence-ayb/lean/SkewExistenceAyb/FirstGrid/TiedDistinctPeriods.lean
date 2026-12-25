/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.TiedPhysicalEntrance

/-!
# Distinct tied age periods (`lem:whole-layer`, `subsec:tied-first`)

The old support quotient and the least comparison quotient need not coincide.
The old quotient is nevertheless a period of the comparison samples.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset Function
open PowerSeries (coeff)

/-- The least comparison quotient divides the old support quotient. -/
theorem tied_distinct_quotient_dvd {d C P k p : ℕ} [NeZero d]
    (comp : d * C = k) (old : d * P = p) (kp : k ∣ p) : C ∣ P := by
  apply (Nat.mul_dvd_mul_iff_left (NeZero.pos d)).1
  simpa only [comp, old] using kp

/-- The comparison samples have the old quotient as a period, without asserting
that the old quotient is their least period. -/
theorem tied_distinct_comparison_samples {X Y : ℕ → ℕ → HField}
    {n d M P q t k p : ℕ} [NeZero d] {W : ℤ → HField}
    (G : Guard X Y n n 1 p) (Wdata : SkewExistenceAyb.Induction.Profile Y n n p q t k W)
    (grid : n = M * d) (old : d * P = p) (pivot : Y d (n - d) ≠ 0) :
    let B : ℤ → HField := fun i => W (-(i * d))
    (∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ)) ∧
    (∀ z, B (-z) = -B z) ∧ (∀ z, B (z + P) = B z) ∧ B 1 ≠ 0 := by
  have d0 : 0 < d := NeZero.pos d
  have e1 : 1 ≤ M := by
    by_contra hh
    have M0 : M = 0 := by omega
    have nzero : n = 0 := by rw [grid, M0, Nat.zero_mul]
    have yz := G.skY d 0
    rw [G.rows 0 (by omega), neg_zero] at yz
    apply pivot
    simpa [nzero] using yz
  have nper : Periodic W (n : ℤ) := by
    have pn : (p : ℤ) ∣ n := by exact_mod_cast G.p_dvd
    obtain ⟨m, hm⟩ := pn
    simpa [hm, mul_comm] using Wdata.per.int_mul m
  have Wneg : ∀ z : ℤ, W (-z) = -W z := by
    intro z
    have h := Wdata.odd z
    have hp := nper (-z)
    rw [show -z + (n : ℤ) = (n : ℤ) - z by ring] at hp
    rwa [hp] at h
  have W0 : W 0 = 0 := by
    have h := Wdata.blank n (by simp) (by simp)
    have p := nper 0
    simpa [h] using p.symm
  have Yaxis : Y n 0 = 0 := by
    rw [G.skY, G.rows 0 (by omega), neg_zero]
  have samp : ∀ i ≤ M, W (-((i * d : ℕ) : ℤ)) = Y (n - i * d) (i * d) := by
    intro i iM
    have idn : i * d ≤ n := by
      have v := Nat.mul_le_mul_right d iM
      rw [grid]
      omega
    by_cases iz : i = 0
    · subst i
      simp only [Nat.zero_mul, Nat.cast_zero, neg_zero, Nat.sub_zero]
      rw [W0, Yaxis]
    by_cases iM' : i = M
    · subst i
      have nval : M * d = n := grid.symm
      rw [nval, Nat.sub_self, G.rows 0 (by omega)]
      have h := nper (-(n : ℤ))
      rw [show -(n : ℤ) + n = 0 by ring, W0] at h
      exact h.symm
    have x0 : 0 < n - i * d := by
      by_contra c
      have equal : i * d = M * d := by rw [← grid]; omega
      have := Nat.eq_of_mul_eq_mul_right d0 equal
      omega
    have xn : n - i * d < n := by
      have id0 : 0 < i * d := Nat.mul_pos (by omega) d0
      omega
    have diag := Wdata.diag (n - i * d) x0 xn
    rw [show n - (n - i * d) = i * d by omega] at diag
    have hp := nper (-((i * d : ℕ) : ℤ))
    rw [show -((i * d : ℕ) : ℤ) + n = ((n - i * d : ℕ) : ℤ) by
      rw [Nat.cast_sub idn]; ring] at hp
    exact hp.symm.trans diag.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i iM
    unfold zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast, Int.toNat_natCast]
    exact samp i iM
  · intro z
    dsimp only
    have h := Wneg (-(z * d))
    convert h using 1
    congr 1
    ring
  · intro z
    change W (-((z + P) * d)) = W (-(z * d))
    have h := Wdata.per.neg (-(z * d))
    have eq : -((z + (P : ℤ)) * d) = -(z * d) + -(p : ℤ) := by
      rw [← old]
      push_cast
      ring
    rw [eq]
    exact h
  · have h := samp 1 e1
    simp only [Nat.one_mul] at h
    change W (-(1 * (d : ℤ))) ≠ 0
    rw [one_mul, h, G.skY]
    exact neg_ne_zero.2 pivot

/-- The same selected pair supplies the lower entry fields with the old
quotient, while the comparison least-period quotient remains distinct. -/
theorem tied_distinct_selected_entry_fields
    {D d : ℕ} [NeZero D] [NeZero d] {F₀ G₀ : Diagram} {N n a e M P p q t k : ℕ}
    {W : ℤ → HField} (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (S : Carrier HField D) (em : S.m = n) (tie : S.H = 0)
    (span : N = n + e) (ec : S.c = e) (a0 : 0 < a) (ae : a ≤ e) (ed : e < d)
    (grid : n = M * d) (pdiv : P ∣ M)
    (identX : S.X = substXY Ψ (ent h.turn.xM))
    (identY : S.Y = substXY Ψ (ent h.xM))
    (G : Guard S.X S.Y n n 1 p)
    (Wdata : SkewExistenceAyb.Induction.Profile S.Y n n p q t k W)
    (old_eq : d * P = p)
    (old : ∀ i j, i + j < n + a → S.X i j ≠ 0 → d ∣ i ∧ d ∣ j)
    (ygrid : ∀ i j, n < i + j → i + j ≤ n + e → S.Y i j ≠ 0 → d ∣ i ∧ d ∣ j)
    (leading : ∀ i ≤ n, S.Y i (n - i) ≠ 0 → d ∣ i)
    (pivot : S.Y d (n - d) ≠ 0) :
    ∃ B : ℤ → HField,
      SiteArrays d n a N (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)) ∧
      (∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i) ∧
      (∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0) ∧
      (∀ i ≤ M, B i = zEntry (substXY Ψ (ent h.xM)) (n - i * d : ℕ) (i * d : ℕ)) ∧
      (∀ z, B (-z) = -B z) ∧ (∀ z, B (z + P) = B z) ∧ B 1 ≠ 0 ∧
      (∀ i ≤ M, substXY Ψ (ent h.turn.xM) (n - i * d) (i * d) ≠ 0 → P ∣ i) ∧
      ∀ i j, i + j = n → substXY Ψ (ent h.turn.xM) i j ≠ 0 →
        substXY Ψ (ent h.xM) i j = 0 := by
  have dn : d ∣ n := by rw [grid]; exact dvd_mul_left d M
  have old' : ∀ i j, i + j < n + a → substXY Ψ (ent h.turn.xM) i j ≠ 0 →
      d ∣ i ∧ d ∣ j := by
    intro i j total nz
    apply old i j total
    rwa [identX]
  have sites := tied_selected_site_arrays h S em tie span ec a0 ae (by omega) dn identX identY old'
  have lead' : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i := by
    intro i j total nz
    apply leading i (by omega)
    rw [identY, show n - i = j by omega]
    exact nz
  have ygrid' : ∀ i j, n < i + j → i + j ≤ n + e →
      substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i ∧ d ∣ j := by
    intro i j lo hi nz
    apply ygrid i j lo hi
    rwa [identY]
  have band := tied_entrance_zero_band dn ed ygrid'
  have reads := tied_distinct_comparison_samples G Wdata grid old_eq pivot
  have old_support : ∀ i ≤ n, S.X i (n - i) ≠ 0 → d * P ∣ i := by
    intro i hi nz
    rw [old_eq]
    exact G.supp i hi nz
  have disjoint := tied_comparison_disjoint_from_period G Wdata
  have age := tied_entrance_old_age_inputs grid pdiv old_support disjoint
  refine ⟨fun z => W (-(z * d)), sites, lead', band, ?_, reads.2.1,
    reads.2.2.1, reads.2.2.2, ?_, ?_⟩
  · intro i hi
    rw [← identY]
    exact reads.1 i hi
  · intro i hi nz
    apply age.1 i hi
    rwa [identX]
  · intro i j total nz
    rw [← identY]
    apply age.2 i j total
    rwa [identX]

/-- The complete two-table grade-range construction with separate old and
comparison quotients. All grid and pulse inputs refer to the selected pair. -/
theorem tied_distinct_selected_to_all_grades
    {D d : ℕ} [NeZero D] [NeZero d] {F₀ G₀ : Diagram} {N n a e M P p q t k : ℕ}
    {W : ℤ → HField} (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (S : Carrier HField D) (em : S.m = n) (tie : S.H = 0)
    (span : N = n + e) (ec : S.c = e) (a0 : 0 < a) (ae : a ≤ e) (ed : e < d)
    (grid : n = M * d) (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (belowX : VanishesBelow (ent h.turn.xM) N n)
    (belowY : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (identX : S.X = substXY Ψ (ent h.turn.xM))
    (identY : S.Y = substXY Ψ (ent h.xM))
    (G : Guard S.X S.Y n n 1 p)
    (Wdata : SkewExistenceAyb.Induction.Profile S.Y n n p q t k W)
    (old_eq : d * P = p)
    (old : ∀ i j, i + j < n + a → S.X i j ≠ 0 → d ∣ i ∧ d ∣ j)
    (ygrid : ∀ i j, n < i + j → i + j ≤ n + e → S.Y i j ≠ 0 → d ∣ i ∧ d ∣ j)
    (leading : ∀ i ≤ n, S.Y i (n - i) ≠ 0 → d ∣ i)
    (pivot : S.Y d (n - d) ≠ 0)
    (dD : d ∣ D) (Q : ZMod D → HField)
    (perQ : ∀ z, Q (z + d) = Q z)
    (leastQ : ∀ r : ℕ, (∀ z, Q (z + r) = Q z) → d ∣ r)
    (oddQ : ∀ z, Q (-(a : ZMod D) - z) = -Q z)
    (blankQ : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → Q z = 0)
    (sliceQ : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → S.X u v = Q (-(u : ℤ))) :
    let profile : ℤ → HField := fun z => Q z
    let F : ZMod d → HField := tiedPulseCycle (fun z => profile (z - a)) d
    ∃ B : ℤ → HField, ∃ Φ : PowerSeries HField,
      LowerHistoryChain e Ψ (d - 1 - e) Φ ∧
      PowerSeries.constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧
      TiedData d n a e N M P (substXY Φ (ent h.turn.xM)) (substXY Φ (ent h.xM)) F B ∧
      ∃ X₁ Y₁ X₂ Y₂ : ℕ → ℕ → HField,
        IntermediatePostcomposition d a (substXY Φ (ent h.turn.xM))
          (substXY Φ (ent h.xM)) X₁ Y₁ ∧
        HigherPostcomposition d a e X₁ Y₁ X₂ Y₂ ∧
        UpperData d n a e N M P X₂ Y₂ F B ∧
        (∀ l, 0 < l → l < d → ∀ j, ent h.xM (d + l) j = 0) ∧
        (∀ x q, d < x → x < 2 * d → Y₂ x q = 0) ∧
        (∀ i j, i + j < n + (d + 1) →
          X₂ i j = substXY Φ (ent h.turn.xM) i j ∧ Y₂ i j = substXY Φ (ent h.xM) i j) ∧
        (∀ s, 0 < s → s ≤ d + e → s ≠ d → Y₂ (n - d) (d + s) = 0) ∧
        (∀ b, a ≤ b → b ≤ e → ∀ x q,
          x + q = n + (d + b) → Y₂ x q ≠ 0 → x = d ∨ q = d) ∧
        ∀ b, a ≤ b → b ≤ e → ∀ j,
          ¬d ∣ n + a - j → ¬d ∣ j + (d + b) → j + d + (d + b) ≤ n + a →
          X₂ (n + a - j) (j + (d + b)) =
            X₂ (n + a - (j + d)) (j + d + (d + b)) := by
  have four : 4 * d ≤ n := by
    have pm : 2 * P ≤ M := by
      have gap : P ∣ M - P := Nat.dvd_sub pdiv dvd_rfl
      have size := Nat.le_of_dvd (by omega : 0 < M - P) gap
      omega
    have m4 : 4 ≤ M := by omega
    have h := Nat.mul_le_mul_right d m4
    rw [grid]
    omega
  have nD : D ∣ n := by rw [← em]; exact S.hdm
  have pulse := tied_completion_descend dD nD Q perQ leastQ oddQ blankQ
    (X := S.X) sliceQ a0 ae ed four
  have fields := tied_distinct_selected_entry_fields h S em tie span ec a0 ae ed grid pdiv
    identX identY G Wdata old_eq old ygrid leading pivot
  obtain ⟨B, sites, lead, band, sampleB, oddB, perB, firstB, active, disj⟩ := fields
  have slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      substXY Ψ (ent h.turn.xM) u v = (fun z : ℤ => Q z) (-(u : ℤ)) := by
    intro u v u0 v0 total
    rw [← identX]
    simpa using sliceQ u v u0 v0 total
  have values : ∀ i, 0 < i → i < n + a →
      substXY Ψ (ent h.turn.xM) (n + a - i) i =
        tiedPulseCycle (fun z : ℤ => (fun z : ℤ => Q z) (z - a)) d i := by
    intro i i0 iA
    rw [← identX]
    exact pulse.2.2.2.2.2.2.1 i i0 iA
  refine ⟨B, ?_⟩
  exact tied_physical_all_grades h zero one sites span ae ed four grid three pdiv pM belowX belowY
    agree ne lead band sampleB oddB perB firstB active disj pulse.2.2.2.2.2.1 values
    (fun z => Q z) pulse.1 slice pulse.2.2.2.2.1

end SkewExistenceAyb.FirstGrid
