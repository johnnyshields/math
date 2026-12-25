/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.PositionedRow

/-!
# Confinement on the boundary columns

The part of `subsec:intermediate-overshoot` which removes the boundary columns: the confinement of
`lem:positioned-row` for the column `J = c`, at the start `x = 0`.  There are no lost starts, so
every positive response offset below `D` vanishes.

`boundary_confine` takes the ordered subtraction on the boundary columns (`BoundaryEquations`) as
a hypothesis.
-/

namespace SkewExistenceAyb.ClosingInternal

open Finset SkewExistenceAyb.Slab

variable {K : Type*} [Field K] [CharZero K] {b d c e D : ℕ} {Q : ℕ → ZMod b → K} {ι : Type*}
  {resp : ι → ℕ → K}

/-- The ordered subtraction on the boundary columns: `resp i j` is the response difference at
`(j, c)` from the head `i`.  For `0 < k < D` it is asked at every start off `-k mod D`. -/
structure BoundaryEquations [NeZero b] (c e D : ℕ) (Q : ℕ → ZMod b → K)
    (resp : ι → ℕ → K) : Prop where
  eqn : ∀ i k, 0 < k → k < D → ∃ (z : ℕ → K) (m : ℕ → ZMod b → K),
    (∀ u ≤ k, z u = resp i (k - u)) ∧
    (∀ u < b, k < u → z u ≠ 0 → (D : ℤ) ∣ (k : ℤ) - u) ∧
    (∀ u ≤ k, ∀ s : ZMod b, m u s ≠ 0 →
      (s + (k : ZMod b)).val % D + (-s - (u : ZMod b)).val % D = k - u ∧
      (0 < (s + (k : ZMod b)).val % D → ∃ i', resp i' ((s + (k : ZMod b)).val % D) ≠ 0) ∧
      (0 < (-s - (u : ZMod b)).val % D → ∃ i', resp i' ((-s - (u : ZMod b)).val % D) ≠ 0)) ∧
    (∀ s : ZMod b, s + (k : ZMod b) ∉ H b D →
      0 = firstSum Q z (fun u => (k : ZMod b) - u) s
        + ∑ u ∈ range (k + 1), m u s * (Q u ((c : ZMod b) - e) + Q u s))

/-- The first offset `l` off `E`, with all offsets on `U`, and a grade `v < U`: all shifts but the
`v`-th lie on `E`, and the first sum vanishes off the two exceptional classes. -/
private lemma boundary_test [NeZero b] (hQ : SlabLists b d c e Q)
    (hE : BoundaryEquations c e D Q resp) (hD : d ∣ D) (hDb : D ∣ b)
    {U E l v : ℕ} (hUE : U ∣ E) (hED : E ∣ D) (hUl : U ∣ l) (hEl : ¬E ∣ l) (hl : l < D)
    (hv : v < U) (hlD : l + v < D) (hUD : U ∣ D) {i : ι} (hil : resp i l ≠ 0)
    (conf : ∀ i' j, 0 < j → j < D → resp i' j ≠ 0 → U ∣ j)
    (least : ∀ i' j, 0 < j → j < D → resp i' j ≠ 0 → ¬E ∣ j → l ≤ j)
    (hper : 0 < v → Preserves c e U Q (E : ZMod b)) :
    ∃ z : ℕ → K, z v ≠ 0 ∧
      (∀ u < b, u ≠ v → z u ≠ 0 → ((l + v : ℕ) : ZMod b) - u ∈ H b E) ∧
      (∀ s : ZMod b, s + (l + v : ℕ) ∉ H b E →
        (0 < v → ¬((U : ℤ) ∣ (c : ℤ) - e + v ∧
            s - (((c : ℤ) - e : ℤ) : ZMod b) ∈ H b U)) →
        firstSum Q z (fun u => ((l + v : ℕ) : ZMod b) - u) s = 0) := by
  have hDpos : 0 < D := by omega
  have hEb : E ∣ b := hED.trans hDb
  have hUb : U ∣ b := hUD.trans hDb
  have hDE : H b D ≤ H b E := H_mono hED
  have hbpos : 0 < b := hQ.b_pos
  have hDleb : D ≤ b := Nat.le_of_dvd hbpos hDb
  have hl0 : 0 < l := Nat.pos_of_ne_zero fun h => hEl (h ▸ dvd_zero _)
  set k := l + v with hk
  have hk0 : 0 < k := by omega
  have hvk : v ≤ k := by omega
  have hvb : v < b := by omega
  obtain ⟨z, m, hz, hzhi, hm, heq⟩ := hE.eqn i k hk0 hlD
  have hzv : z v = resp i l := by rw [hz v hvk, show k - v = l by omega]
  have off : ∀ j ≤ k, resp i j ≠ 0 → j ≠ l → E ∣ j := by
    intro j hj hne hjl
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact dvd_zero _
    by_contra hEj
    have h1 := conf i j hj0 (by omega) hne
    have h2 := least i j hj0 (by omega) hne hEj
    have h3 : U ∣ j - l := Nat.dvd_sub h1 hUl
    have := Nat.le_of_dvd (by omega) h3
    omega
  have shifts : ∀ u < b, u ≠ v → z u ≠ 0 → (k : ZMod b) - u ∈ H b E := by
    intro u hu huv hzu
    have hcast : (k : ZMod b) - u = (((k : ℤ) - u : ℤ) : ZMod b) := by
      push_cast
      ring
    rw [hcast, mem_H hEb]
    by_cases huk : u ≤ k
    · rw [hz u huk] at hzu
      have h1 := off (k - u) (by omega) hzu (by omega)
      have h3 := Int.natCast_dvd_natCast.2 h1
      rwa [Nat.cast_sub huk] at h3
    · exact (Int.natCast_dvd_natCast.2 hED).trans (hzhi u hu (by omega) hzu)
  refine ⟨z, hzv ▸ hil, shifts, fun s hsk hadm => ?_⟩
  -- the second sum vanishes off the exceptional classes
  have second : ∑ u ∈ range (k + 1), m u s * (Q u ((c : ZMod b) - e) + Q u s) = 0 := by
    refine sum_eq_zero fun u hu => ?_
    have huk : u ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hu)
    by_cases hmu : m u s = 0
    · rw [hmu, zero_mul]
    obtain ⟨hab, ha, hb'⟩ := hm u huk s hmu
    set α := (s + (k : ZMod b)).val % D with hα
    set β := (-s - (u : ZMod b)).val % D with hβ
    have hαD : α < D := Nat.mod_lt _ hDpos
    have hβD : β < D := Nat.mod_lt _ hDpos
    have hαs : s + (k : ZMod b) - (α : ZMod b) ∈ H b D := sub_val_mod_mem D _
    have hβs : -s - (u : ZMod b) - (β : ZMod b) ∈ H b D := sub_val_mod_mem D _
    have hEα : ¬E ∣ α := by
      intro h
      refine hsk ?_
      have h1 : (α : ZMod b) ∈ H b E := (mem_H_nat hEb α).2 h
      have := add_mem (hDE hαs) h1
      rwa [sub_add_cancel] at this
    have hα0 : 0 < α := Nat.pos_of_ne_zero fun h => hEα (h ▸ dvd_zero _)
    obtain ⟨i₁, hi₁⟩ := ha hα0
    have hUα := conf i₁ α hα0 hαD hi₁
    have hlα := least i₁ α hα0 hαD hi₁ hEα
    have huv : u ≤ v := by omega
    have huv' : u = v := by
      by_contra hne
      have hUβ : ¬U ∣ β := by
        intro h
        have h1 : U ∣ α - l := Nat.dvd_sub hUα hUl
        have h2 : U ∣ v - u := by
          have h3 : v - u = (α - l) + β := by omega
          rw [h3]
          exact dvd_add h1 h
        have := Nat.le_of_dvd (by omega) h2
        omega
      have hβ0 : 0 < β := Nat.pos_of_ne_zero fun h => hUβ (h ▸ dvd_zero _)
      obtain ⟨i₂, hi₂⟩ := hb' hβ0
      exact hUβ (conf i₂ β hβ0 hβD hi₂)
    subst huv'
    have hβ0 : β = 0 := by omega
    rw [hβ0, Nat.cast_zero, sub_zero] at hβs
    have hsv : s + (u : ZMod b) ∈ H b D := by
      have := neg_mem hβs
      convert this using 1
      ring
    set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
    have hJ : (c : ZMod b) - e = r := by
      rw [hr]
      push_cast
      rfl
    have hdiff : r - (u : ZMod b) - r - s ∈ H b D := by
      have := neg_mem hsv
      convert this using 1
      ring
    have key : Q u r + Q u s = 0 := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · subst h0
        rw [Nat.cast_zero, sub_zero] at hdiff
        have h2 := hQ.lead_mem (H_mono hD hdiff) s
        rw [add_sub_cancel] at h2
        rw [← h2, hr, hQ.lead_skew, add_neg_cancel]
      · have hP := hper h0
        have hadm' := hadm h0
        have h2 : Q u (s + (r - (u : ZMod b) - r - s)) = Q u s :=
          (hP.of_mem hUE (hDE hdiff)) u hv s hadm'
        rw [add_sub_cancel] at h2
        have h3 : Q u (r - (u : ZMod b) - r) = -Q u r := by
          refine hQ.skew u r h0 hvb ?_
          rintro ⟨hb0, -⟩
          have h4 : (U : ℤ) ∣ (c : ℤ) - e + u := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hb0
            exact (Int.natCast_dvd_natCast.2 hUb).trans hb0
          refine hadm' ⟨h4, H_mono hUD ?_⟩
          have h5 : (r + (u : ZMod b)) = 0 := by
            rw [hr, ← hb0]
            push_cast
            ring
          have h6 : s - r = s + (u : ZMod b) := by
            have : r = -(u : ZMod b) := eq_neg_of_add_eq_zero_left h5
            rw [this, sub_neg_eq_add]
          rw [h6]
          exact hsv
        rw [← h2, h3, add_neg_cancel]
    rw [hJ, key, mul_zero]
  have h := heq s (fun h => hsk (hDE h))
  rw [second, add_zero] at h
  exact h.symm

/-- Every nonzero offset strictly between `0` and `D` is a multiple of every step `U ∣ D`. -/
private lemma boundary_steps [NeZero b] (hQ : SlabLists b d c e Q)
    (hE : BoundaryEquations c e D Q resp) (hdD : d ∣ D) (hDb : D ∣ b) {U : ℕ}
    (hU : SlabStep b d c e Q U) :
    U ∣ D → ∀ i j, 0 < j → j < D → resp i j ≠ 0 → U ∣ j := by
  classical
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDb hQ.b_pos
  induction hU with
  | base =>
    intro _ i j hj hjD hne
    by_contra hdj
    have hex : ∃ l, 0 < l ∧ l < D ∧ ¬d ∣ l ∧ ∃ i, resp i l ≠ 0 := ⟨j, hj, hjD, hdj, i, hne⟩
    set l := Nat.find hex with hl
    obtain ⟨hl0, hlD, hdl, i₀, hi₀⟩ := Nat.find_spec hex
    rw [← hl] at hl0 hlD hdl hi₀
    obtain ⟨z, hz, shifts, good⟩ := boundary_test (U := 1) (E := d) (l := l) (v := 0) hQ hE hdD
      hDb (one_dvd _) hdD (one_dvd _) hdl hlD one_pos (by simpa using hlD) (one_dvd _) hi₀
      (fun _ _ _ _ _ => one_dvd _)
      (fun i' j' hj' hj'D hne' hdj' => hl ▸ Nat.find_min' hex ⟨hj', hj'D, hdj', i', hne'⟩)
      (fun h => absurd h (lt_irrefl _))
    simp only [Nat.add_zero] at shifts good
    set Δ : ZMod b → K := fun s => Q 0 (s + l) - Q 0 s with hΔ
    have hper : ∀ t ∈ H b d, ∀ s, Δ (s + t) = Δ s := by
      intro t ht s
      simp only [hΔ]
      rw [add_right_comm, hQ.lead_mem ht, hQ.lead_mem ht]
    have hconst : ∀ s t, s - t ∈ H b d → Δ s = Δ t := by
      intro s t h
      have := hper _ h t
      rwa [add_sub_cancel] at this
    have hτΔ : ∀ s, Q 0 (s + ((l : ZMod b) - (0 : ℕ))) - Q 0 s = Δ s := by
      intro s
      simp only [hΔ]
      rw [Nat.cast_zero, sub_zero]
    have generic : ∀ s, s + (l : ZMod b) ∉ H b d → Δ s = 0 := by
      intro s hsl
      have hF : ∀ t, t - s ∈ H b d → firstSum Q z (fun u => (l : ZMod b) - u) t = 0 := by
        intro t ht
        refine good t (fun h => hsl ?_) (fun h => absurd h (lt_irrefl _))
        have := sub_mem h ht
        convert this using 1
        ring
      have := increment_of_class Q z (fun u => (l : ZMod b) - u) (E := d)
        (v := 0) (s₀ := s) hQ.b_pos hz shifts hF (fun t ht => by
          simp only [hτΔ]
          exact hconst t s ht)
      simpa only [hτΔ] using this
    have hzero : Δ (-(l : ZMod b)) = 0 := by
      set A := cls d (-(l : ZMod b)) with hA
      have hout : ∀ s ∈ univ, s ∉ A → Δ s = 0 := by
        intro s _ hs
        rw [hA, mem_cls, sub_neg_eq_add] at hs
        exact generic s hs
      have h0 : ∑ s, Δ s = 0 := by
        simp only [hΔ, sum_sub_distrib]
        rw [sub_eq_zero]
        exact Equiv.sum_comp (Equiv.addRight (l : ZMod b)) (Q 0)
      rw [← sum_subset (subset_univ A) hout,
        sum_congr rfl fun s hs => hconst s _ (mem_cls.1 hs), sum_const, nsmul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left (card_cls_ne_zero d _)
    refine hdl (hQ.lead_least l fun s => sub_eq_zero.1 (show Δ s = 0 from ?_))
    by_cases h1 : s + (l : ZMod b) ∈ H b d
    · rw [hconst s (-(l : ZMod b)) (by rwa [sub_neg_eq_add]), hzero]
    exact generic s h1
  | @succ U E hUstep hs ih =>
    intro hED i j hj hjD hne
    have hUE : U ∣ E := hs.dvd
    have hUD : U ∣ D := hUE.trans hED
    have conf := ih hUD
    have hdU : d ∣ U := (hUstep.dvd hQ.d_dvd).1
    have hUb : U ∣ b := hUD.trans hDb
    by_contra hEj
    have hex : ∃ l, 0 < l ∧ l < D ∧ ¬E ∣ l ∧ ∃ i, resp i l ≠ 0 := ⟨j, hj, hjD, hEj, i, hne⟩
    set l := Nat.find hex with hl
    obtain ⟨hl0, hlD, hEl, i₀, hi₀⟩ := Nat.find_spec hex
    rw [← hl] at hl0 hlD hEl hi₀
    have hUl : U ∣ l := conf i₀ l hl0 hlD hi₀
    have hlU : (l : ZMod b) ∈ H b U := (mem_H_nat hUb l).2 hUl
    refine hEl ((mem_H_nat hs.dvd_b l).1 (hs.least _ hlU fun v hv s₀ hadm => ?_))
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · exact hQ.lead_mem (H_mono hdU hlU) s₀
    have hlvD : l + v < D := by
      have h1 : U ∣ D - l := Nat.dvd_sub hUD hUl
      have := Nat.le_of_dvd (by omega) h1
      omega
    obtain ⟨z, hz, shifts, good⟩ := boundary_test (U := U) (E := E) (l := l) (v := v) hQ hE hdD
      hDb hUE hED hUl hEl hlD hv hlvD hUD hi₀ conf
      (fun i' j' hj' hj'D hne' hEj' => hl ▸ Nat.find_min' hex ⟨hj', hj'D, hEj', i', hne'⟩)
      (fun _ => hs.preserves)
    set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
    have hvb : v < b := lt_of_lt_of_le hv (Nat.le_of_dvd hQ.b_pos hUb)
    have hτv : ((l + v : ℕ) : ZMod b) - v = l := by
      push_cast
      ring
    have adm : ∀ s, s - s₀ ∈ H b U → ¬((U : ℤ) ∣ (c : ℤ) - e + v ∧ s - r ∈ H b U) := by
      rintro s hs' ⟨h1, h2⟩
      refine hadm ⟨h1, ?_⟩
      have := sub_mem h2 hs'
      convert this using 1
      rw [hr]
      ring
    have hres := increment_of_restore Q z
      (fun u => ((l + v : ℕ) : ZMod b) - u) (E := E) (v := v) (s₀ := s₀) hUE hvb hz shifts
      (by rw [hτv]; exact hlU)
      (fun s hs' h hh => (hs.preserves.of_mem hUE hh) v hv s (adm s hs'))
      (by
        intro s t hsU htU hFs hFt
        have on : ∀ y, y - s₀ ∈ H b U →
            firstSum Q z (fun u => ((l + v : ℕ) : ZMod b) - u) y ≠ 0 →
            y + ((l + v : ℕ) : ZMod b) ∈ H b E := by
          intro y hy hF
          by_contra h
          exact hF (good y h fun _ => adm y hy)
        have := sub_mem (on s hsU hFs) (on t htU hFt)
        convert this using 1
        ring)
    rw [hτv] at hres
    exact sub_eq_zero.1 hres

/-- **The boundary columns vanish.**  Every response offset `0 < j < D` is zero. -/
theorem boundary_confine [NeZero b] (hQ : SlabLists b d c e Q) (hD : SlabStep b d c e Q D)
    (hE : BoundaryEquations c e D Q resp) : ∀ i j, 0 < j → j < D → resp i j = 0 := by
  obtain ⟨hdD, hDb⟩ := hD.dvd hQ.d_dvd
  intro i j hj hjD
  by_contra hne
  have := Nat.le_of_dvd hj (boundary_steps hQ hE hdD hDb hD dvd_rfl i j hj hjD hne)
  omega

/-- The hypotheses of `boundary_confine` are satisfiable, with `c < D` and a growth which moves
from `d = 2` to `D = b = 8` (the responses being zero, as the conclusion forces). -/
theorem boundary_confine_nonvacuous :
    ∃ Q : ℕ → ZMod 8 → ℚ, SlabLists 8 2 1 0 Q ∧ SlabStep 8 2 1 0 Q 8 ∧
      BoundaryEquations 1 0 8 Q (fun (_ : Fin 1) _ => 0) := by
  obtain ⟨Q, lists, growth, -⟩ := positioned_row_corners_nonvacuous
  refine ⟨Q, lists, growth, ⟨fun _ k _ _ => ⟨0, 0, fun _ _ => rfl, fun _ _ _ h => absurd rfl h,
    fun _ _ _ h => absurd rfl h, fun s _ => ?_⟩⟩⟩
  simp [firstSum]

end SkewExistenceAyb.ClosingInternal
