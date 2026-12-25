/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.BoundaryConfine

/-!
# Confinement on the boundary columns from the cycle `1 ≤ h ≤ D`

`boundary_confine_cycle`: the boundary columns vanish when the ordered subtraction is given only
at the starts `1 ≤ h ≤ D`, as in `subsec:intermediate-overshoot`.  The least nonzero offset `j`
is a multiple of `d` and lies on a step `A` whose successor does not divide `j`.  Below `j + A`
only grades smaller than `A` contribute, and their lists have period `D`, so the cycle `1 ≤ h ≤ D`
covers every start.
-/

namespace SkewExistenceAyb.ClosingInternal

open Finset SkewExistenceAyb.Slab

variable {K : Type*} [Field K] [CharZero K] {b d c e D : ℕ} {Q : ℕ → ZMod b → K} {ι : Type*}
  {resp : ι → ℕ → K}

/-- The ordered subtraction at one boundary column. The terms of grade above `k` have upper
reach larger than `c` and are zero. -/
abbrev BoundarySite [NeZero b] (c e D : ℕ) (Q : ℕ → ZMod b → K)
    (resp : ι → ℕ → K) (i : ι) : Prop :=
  ∀ k, 0 < k → k < D → ∃ (z : ℕ → K) (m : ℕ → ℕ → K),
    (∀ u ≤ k, z u = resp i (k - u)) ∧
    (∀ u < b, k < u → z u = 0) ∧
    (∀ u ≤ k, ∀ h, 1 ≤ h → h ≤ D → m u h ≠ 0 →
      ((h : ZMod b) + (k : ZMod b)).val % D + (-(h : ZMod b) - (u : ZMod b)).val % D = k - u ∧
      (0 < ((h : ZMod b) + (k : ZMod b)).val % D →
        ∃ i', resp i' (((h : ZMod b) + (k : ZMod b)).val % D) ≠ 0) ∧
      (0 < (-(h : ZMod b) - (u : ZMod b)).val % D →
        ∃ i', resp i' ((-(h : ZMod b) - (u : ZMod b)).val % D) ≠ 0)) ∧
    (∀ h, 1 ≤ h → h ≤ D → (h : ZMod b) + (k : ZMod b) ∉ H b D →
      0 = firstSum Q z (fun u => (k : ZMod b) - u) h
        + ∑ u ∈ range (k + 1), m u h * (Q u ((c : ZMod b) - e) + Q u h))

/-- The ordered subtraction on the boundary columns at the starts `1 ≤ h ≤ D`. -/
structure BoundaryCycle [NeZero b] (c e D : ℕ) (Q : ℕ → ZMod b → K)
    (resp : ι → ℕ → K) : Prop where
  eqn : ∀ i, BoundarySite c e D Q resp i

/-- Every start has a representative `1 ≤ h ≤ D` modulo `D`. -/
private lemma cycle_rep [NeZero b] (D0 : 0 < D) (s : ZMod b) :
    ∃ h, 1 ≤ h ∧ h ≤ D ∧ (h : ZMod b) - s ∈ H b D := by
  have m : s - ((s.val % D : ℕ) : ZMod b) ∈ H b D := sub_val_mod_mem D s
  have lt := Nat.mod_lt s.val D0
  by_cases z : s.val % D = 0
  · refine ⟨D, D0, le_rfl, ?_⟩
    rw [z, Nat.cast_zero, sub_zero] at m
    exact sub_mem (AddSubgroup.mem_zmultiples _) m
  · refine ⟨s.val % D, Nat.pos_of_ne_zero z, lt.le, ?_⟩
    have := neg_mem m
    rwa [neg_sub] at this

omit [CharZero K] in
/-- At the first offset `l` off `E` below `Kc`, with all offsets below `Kc` on `U`, the first sum
at grade `v < U` vanishes off `-(l + v)` modulo `E`, on admitted starts. Only the selected site
is tested on the boundary cycle; its second arms may ask for responses at any site. -/
lemma cycle_test [NeZero b] (hQ : SlabLists b d c e Q) (hD : d ∣ D) (hDb : D ∣ b)
    {U E l v Kc : ℕ} (hUE : U ∣ E) (hED : E ∣ D) (hUl : U ∣ l) (hEl : ¬E ∣ l)
    (hv : v < U) (hlK : l + v < Kc) (KD : Kc ≤ D) (hUD : U ∣ D) {i : ι} (hil : resp i l ≠ 0)
    (eqn : BoundarySite c e D Q resp i)
    (conf : ∀ i' j, 0 < j → j < Kc → resp i' j ≠ 0 → U ∣ j)
    (least : ∀ i' j, 0 < j → j < Kc → resp i' j ≠ 0 → ¬E ∣ j → l ≤ j)
    (hper : 0 < v → Preserves c e U Q (E : ZMod b))
    (Adm : ZMod b → Prop) (inv : ∀ s t, t - s ∈ H b D → Adm s → Adm t)
    (vadm : ∀ s, Adm s → 0 < v → ¬((U : ℤ) ∣ (c : ℤ) - e + v ∧
      s - (((c : ℤ) - e : ℤ) : ZMod b) ∈ H b U))
    (period : ∀ u < l + v, resp i (l + v - u) ≠ 0 → ∀ s t : ZMod b, t - s ∈ H b D → Adm s →
      s + ((l + v : ℕ) : ZMod b) ∉ H b E →
      Q u (t + (((l + v : ℕ) : ZMod b) - u)) - Q u t
        = Q u (s + (((l + v : ℕ) : ZMod b) - u)) - Q u s) :
    ∃ z : ℕ → K, z v ≠ 0 ∧
      (∀ u < b, u ≠ v → z u ≠ 0 → ((l + v : ℕ) : ZMod b) - u ∈ H b E) ∧
      (∀ s : ZMod b, s + (l + v : ℕ) ∉ H b E → Adm s →
        firstSum Q z (fun u => ((l + v : ℕ) : ZMod b) - u) s = 0) := by
  have hlD : l + v < D := by omega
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
  obtain ⟨z, m, hz, hzhi, hm, heq⟩ := eqn k hk0 hlD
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
    · exact absurd (hzhi u hu (by omega)) hzu
  refine ⟨z, hzv ▸ hil, shifts, fun s₁ hsk₁ adm₁ => ?_⟩
  -- the representative of the start
  obtain ⟨g, g1, gD, gs⟩ := cycle_rep hDpos s₁
  have sg : s₁ - (g : ZMod b) ∈ H b D := by
    have := neg_mem gs
    rwa [neg_sub] at this
  have gs' : (g : ZMod b) - s₁ ∈ H b D := gs
  set s : ZMod b := (g : ZMod b) with hsg
  have hsk : s + (k : ZMod b) ∉ H b E := fun h => hsk₁ (by
    have := add_mem h (hDE sg)
    convert this using 1
    ring)
  have adm : Adm s := inv s₁ s gs' adm₁
  -- the second sum vanishes at the representative
  have second : ∑ u ∈ range (k + 1), m u g * (Q u ((c : ZMod b) - e) + Q u s) = 0 := by
    refine sum_eq_zero fun u hu => ?_
    have huk : u ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hu)
    by_cases hmu : m u g = 0
    · rw [hmu, zero_mul]
    obtain ⟨hab, ha, hb'⟩ := hm u huk g g1 gD hmu
    rw [← hsg] at hab ha hb'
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
    have hαK : α < Kc := by omega
    have hUα := conf i₁ α hα0 hαK hi₁
    have hlα := least i₁ α hα0 hαK hi₁ hEα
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
      exact hUβ (conf i₂ β hβ0 (by omega) hi₂)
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
        have hadm' := vadm s adm h0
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
  have h := heq g g1 gD (fun h => hsk (hDE h))
  rw [← hsg, second, add_zero] at h
  -- the first sum has period `D`
  have same : firstSum Q z (fun u => (k : ZMod b) - u) s₁
      = firstSum Q z (fun u => (k : ZMod b) - u) s := by
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    by_cases hzu : z u = 0
    · rw [hzu, zero_mul, zero_mul]
    have uk : u ≤ k := by
      by_contra c'
      exact hzu (hzhi u hu' (by omega))
    rcases uk.lt_or_eq with lt | rfl
    swap
    · simp only [sub_self, add_zero]
    rw [period u lt (hz u uk ▸ hzu) s s₁ sg adm hsk]
  rw [same]
  exact h.symm

/-- **The boundary columns vanish**, from the starts `1 ≤ h ≤ D`: every response offset
`0 < j < D` is zero. -/
theorem boundary_confine_cycle [NeZero b] (hQ : SlabLists b d c e Q) (hD : SlabStep b d c e Q D)
    (hE : BoundaryCycle c e D Q resp) : ∀ i j, 0 < j → j < D → resp i j = 0 := by
  classical
  obtain ⟨hdD, hDb⟩ := hD.dvd hQ.d_dvd
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDb hQ.b_pos
  intro i₁ j₁ hj₁ hj₁D
  by_contra hne₁
  -- the least nonzero offset
  have hex : ∃ j, 0 < j ∧ j < D ∧ ∃ i, resp i j ≠ 0 := ⟨j₁, hj₁, hj₁D, i₁, hne₁⟩
  set j := Nat.find hex with hj
  obtain ⟨j0, jD, i₀, hi₀⟩ := Nat.find_spec hex
  rw [← hj] at j0 jD hi₀
  have low : ∀ i m, 0 < m → m < D → resp i m ≠ 0 → j ≤ m := fun i m m0 mD ne =>
    hj ▸ Nat.find_min' hex ⟨m0, mD, i, ne⟩
  set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
  -- it is a multiple of `d`
  have dj : d ∣ j := by
    by_contra hdj
    obtain ⟨z, hz, shifts, good⟩ := cycle_test (U := 1) (E := d) (l := j) (v := 0)
      (Kc := j + 1) hQ hdD hDb (one_dvd _) hdD (one_dvd _) hdj one_pos (by omega)
      (by omega) (one_dvd _) hi₀ (hE.eqn i₀) (fun _ _ _ _ _ => one_dvd _)
      (fun i' m m0 mK ne _ => low i' m m0 (by omega) ne) (fun h => absurd h (lt_irrefl _))
      (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ h => absurd h (lt_irrefl _))
      (by
        intro u uk ne s t ts _ _
        have u0 : u = 0 := by
          by_contra u0
          have := low i₀ (j + 0 - u) (by omega) (by omega) ne
          omega
        subst u0
        have p : ∀ y, Q 0 (y + (t - s)) = Q 0 y := hQ.lead_mem (H_mono hdD ts)
        have a := p s
        have a' := p (s + (((j + 0 : ℕ) : ZMod b) - (0 : ℕ)))
        rw [add_sub_cancel] at a
        rw [show s + (((j + 0 : ℕ) : ZMod b) - (0 : ℕ)) + (t - s)
          = t + (((j + 0 : ℕ) : ZMod b) - (0 : ℕ)) by ring] at a'
        rw [a, a'])
    simp only [Nat.add_zero] at shifts good
    set Δ : ZMod b → K := fun s => Q 0 (s + j) - Q 0 s with hΔ
    have hper : ∀ t ∈ H b d, ∀ s, Δ (s + t) = Δ s := by
      intro t ht s
      simp only [hΔ]
      rw [add_right_comm, hQ.lead_mem ht, hQ.lead_mem ht]
    have hconst : ∀ s t, s - t ∈ H b d → Δ s = Δ t := by
      intro s t h
      have := hper _ h t
      rwa [add_sub_cancel] at this
    have hτΔ : ∀ s, Q 0 (s + ((j : ZMod b) - (0 : ℕ))) - Q 0 s = Δ s := by
      intro s
      simp only [hΔ]
      rw [Nat.cast_zero, sub_zero]
    have generic : ∀ s, s + (j : ZMod b) ∉ H b d → Δ s = 0 := by
      intro s hsl
      have hF : ∀ t, t - s ∈ H b d → firstSum Q z (fun u => (j : ZMod b) - u) t = 0 := by
        intro t ht
        refine good t (fun h => hsl ?_) trivial
        have := sub_mem h ht
        convert this using 1
        ring
      have := increment_of_class Q z (fun u => (j : ZMod b) - u) (E := d)
        (v := 0) (s₀ := s) hQ.b_pos hz shifts hF (fun t ht => by
          simp only [hτΔ]
          exact hconst t s ht)
      simpa only [hτΔ] using this
    have hzero : Δ (-(j : ZMod b)) = 0 := by
      set A := cls d (-(j : ZMod b)) with hA
      have hout : ∀ s ∈ univ, s ∉ A → Δ s = 0 := by
        intro s _ hs
        rw [hA, mem_cls, sub_neg_eq_add] at hs
        exact generic s hs
      have h0 : ∑ s, Δ s = 0 := by
        simp only [hΔ, sum_sub_distrib]
        rw [sub_eq_zero]
        exact Equiv.sum_comp (Equiv.addRight (j : ZMod b)) (Q 0)
      rw [← sum_subset (subset_univ A) hout,
        sum_congr rfl fun s hs => hconst s _ (mem_cls.1 hs), sum_const, nsmul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left (card_cls_ne_zero d _)
    refine hdj (hQ.lead_least j fun s => sub_eq_zero.1 (show Δ s = 0 from ?_))
    by_cases h1 : s + (j : ZMod b) ∈ H b d
    · rw [hconst s (-(j : ZMod b)) (by rwa [sub_neg_eq_add]), hzero]
    exact generic s h1
  -- the last step dividing it
  have last : ∀ {U}, SlabStep b d c e Q U → ¬U ∣ j →
      ∃ A A', SlabStep b d c e Q A ∧ IsSucc c e Q A A' ∧ A ∣ j ∧ ¬A' ∣ j ∧ A' ∣ U := by
    intro U hU
    induction hU with
    | base => exact fun h => absurd dj h
    | @succ U E hUstep hs ih =>
      intro hE'
      by_cases hUj : U ∣ j
      · exact ⟨U, E, hUstep, hs, hUj, hE', dvd_rfl⟩
      obtain ⟨A, A', h1, h2, h3, h4, h5⟩ := ih hUj
      exact ⟨A, A', h1, h2, h3, h4, h5.trans hs.dvd⟩
  obtain ⟨A, A', hA, hsA, Aj, A'j, A'D⟩ :=
    last hD fun h => by have := Nat.le_of_dvd j0 h; omega
  obtain ⟨hdA, -⟩ := hA.dvd hQ.d_dvd
  have AD : A ∣ D := hsA.dvd.trans A'D
  have A0 : 0 < A := Nat.pos_of_dvd_of_pos AD hDpos
  have jA : j + A ≤ D := by
    have h1 : A ∣ D - j := Nat.dvd_sub AD Aj
    have := Nat.le_of_dvd (by omega) h1
    omega
  -- the lists below `A` have period `D`
  have PD : Preserves c e A Q (D : ZMod b) :=
    hsA.preserves.of_mem hsA.dvd ((mem_H_nat (A'D.trans hDb) D).2 A'D)
  have incr : ∀ u < A, ∀ s t τ : ZMod b, t - s ∈ H b D →
      ¬((A : ℤ) ∣ (c : ℤ) - e + u ∧ s - r ∈ H b A) →
      ¬((A : ℤ) ∣ (c : ℤ) - e + u ∧ s + τ - r ∈ H b A) →
      Q u (t + τ) - Q u t = Q u (s + τ) - Q u s := by
    intro u uA s t τ ts a1 a2
    have P := Preserves.of_mem AD PD ts
    have h1 := P u uA s a1
    have h2 := P u uA (s + τ) a2
    rw [add_sub_cancel] at h1
    rw [show s + τ + (t - s) = t + τ by ring] at h2
    rw [h1, h2]
  -- one step of the growth below the cut-off `j + A`
  have step : ∀ {U E}, SlabStep b d c e Q U → IsSucc c e Q U E → U ∣ A → E ∣ D →
      (∀ i m, 0 < m → m < j + A → resp i m ≠ 0 → U ∣ m) →
      ∀ i m, 0 < m → m < j + A → resp i m ≠ 0 → E ∣ m := by
    intro U E hUstep hs UA ED conf i m m0 mK ne
    have hUE : U ∣ E := hs.dvd
    have hUD : U ∣ D := hUE.trans ED
    have hdU : d ∣ U := (hUstep.dvd hQ.d_dvd).1
    have hUb : U ∣ b := hUD.trans hDb
    have Uj : U ∣ j := UA.trans Aj
    by_contra hEm
    have hex' : ∃ l, 0 < l ∧ l < j + A ∧ ¬E ∣ l ∧ ∃ i, resp i l ≠ 0 := ⟨m, m0, mK, hEm, i, ne⟩
    set l := Nat.find hex' with hl
    obtain ⟨hl0, hlK, hEl, i₂, hi₂⟩ := Nat.find_spec hex'
    rw [← hl] at hl0 hlK hEl hi₂
    have hUl : U ∣ l := conf i₂ l hl0 hlK hi₂
    have jl : j ≤ l := low i₂ l hl0 (by omega) hi₂
    have hlU : (l : ZMod b) ∈ H b U := (mem_H_nat hUb l).2 hUl
    refine hEl ((mem_H_nat hs.dvd_b l).1 (hs.least _ hlU fun v hv s₀ hadm => ?_))
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · exact hQ.lead_mem (H_mono hdU hlU) s₀
    have hlvK : l + v < j + A := by
      have h1 : U ∣ j + A - l := Nat.dvd_sub (dvd_add Uj UA) hUl
      have := Nat.le_of_dvd (by omega) h1
      omega
    obtain ⟨z, hz, shifts, good⟩ := cycle_test (U := U) (E := E) (l := l) (v := v) (Kc := j + A)
      hQ hdD hDb hUE ED hUl hEl hv hlvK jA hUD hi₂ (hE.eqn i₂) conf
      (fun i' m' m0' mK' ne' Em' => hl ▸ Nat.find_min' hex' ⟨m0', mK', Em', i', ne'⟩)
      (fun _ => hs.preserves)
      (fun s => ¬((U : ℤ) ∣ (c : ℤ) - e + v ∧ s - r ∈ H b U))
      (fun s t ts h ⟨h1, h2⟩ => h ⟨h1, by
        have := sub_mem h2 (H_mono hUD ts)
        convert this using 1
        ring⟩)
      (fun _ h _ => h)
      (by
        intro u uk ne' s t ts adm _
        have m0'' : 0 < l + v - u := by omega
        have jm := low i₂ (l + v - u) m0'' (by omega) ne'
        have Um := conf i₂ (l + v - u) m0'' (by omega) ne'
        have uA : u < A := by omega
        have uv : (u : ZMod b) - v ∈ H b U := by
          have h1 : (((l + v - u : ℕ)) : ZMod b) ∈ H b U := (mem_H_nat hUb _).2 Um
          have := sub_mem hlU h1
          convert this using 1
          rw [Nat.cast_sub uk.le, Nat.cast_add]
          ring
        -- an exceptional class of grade `u` is excluded for `v`
        have exc : ∀ y : ZMod b, (A : ℤ) ∣ (c : ℤ) - e + u → y - r ∈ H b A → y - s ∈ H b U →
            False := by
          intro y h1 h2 h3
          refine adm ⟨?_, ?_⟩
          · have h4 : r + (u : ZMod b) ∈ H b U := by
              have := (mem_H (b := b) hUb _).2 ((Int.natCast_dvd_natCast.2 UA).trans h1)
              rw [hr]
              push_cast at this ⊢
              exact this
            refine (mem_H (b := b) hUb _).1 ?_
            have := sub_mem h4 uv
            rw [hr] at this
            push_cast at this ⊢
            convert this using 1
            ring
          · have := sub_mem (H_mono UA h2) h3
            convert this using 1
            ring
        refine incr u uA s t _ ts (fun ⟨h1, h2⟩ => exc s h1 h2 (by
          rw [sub_self]
          exact zero_mem _)) (fun ⟨h1, h2⟩ => ?_)
        refine exc (s + (((l + v : ℕ) : ZMod b) - u) - (((l + v : ℕ) : ZMod b) - u)) h1 ?_ (by
          rw [add_sub_cancel_right, sub_self]
          exact zero_mem _)
        rw [add_sub_cancel_right]
        -- `s + (l + v)` lies on `A`, so `s` is the excluded class
        have h4 : r + (u : ZMod b) ∈ H b A := by
          have := (mem_H (b := b) ((hA.dvd hQ.d_dvd).2) _).2 h1
          rw [hr]
          push_cast at this ⊢
          exact this
        have sk : s + ((l + v : ℕ) : ZMod b) ∈ H b A := by
          have := add_mem h2 h4
          convert this using 1
          ring
        have : s - r ∈ H b U := by
          have h5 : r + (v : ZMod b) ∈ H b U := by
            have := sub_mem (H_mono UA h4) uv
            convert this using 1
            ring
          have := sub_mem (sub_mem (H_mono UA sk) hlU) h5
          convert this using 1
          push_cast
          ring
        exact (adm ⟨by
          have h5 : r + (v : ZMod b) ∈ H b U := by
            have := sub_mem (H_mono UA h4) uv
            convert this using 1
            ring
          refine (mem_H (b := b) hUb _).1 ?_
          rw [hr] at h5
          push_cast at h5 ⊢
          exact h5, this⟩).elim)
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
          exact hF (good y h (adm y hy))
        have := sub_mem (on s hsU hFs) (on t htU hFt)
        convert this using 1
        ring)
    rw [hτv] at hres
    exact sub_eq_zero.1 hres
  -- all offsets below `j + A` lie on every step up to `A`
  have confA : ∀ {U}, SlabStep b d c e Q U → U ∣ A →
      ∀ i m, 0 < m → m < j + A → resp i m ≠ 0 → U ∣ m := by
    intro U hU
    induction hU with
    | @succ U E hUstep hs ih =>
      intro EA
      exact step hUstep hs (hs.dvd.trans EA) (EA.trans AD) (ih (hs.dvd.trans EA))
    | base =>
      intro _ i m m0 mK ne
      by_contra hdm
      have hex' : ∃ l, 0 < l ∧ l < j + A ∧ ¬d ∣ l ∧ ∃ i, resp i l ≠ 0 := ⟨m, m0, mK, hdm, i, ne⟩
      set l := Nat.find hex' with hl
      obtain ⟨hl0, hlK, hdl, i₂, hi₂⟩ := Nat.find_spec hex'
      rw [← hl] at hl0 hlK hdl hi₂
      have jl : j ≤ l := low i₂ l hl0 (by omega) hi₂
      obtain ⟨z, hz, shifts, good⟩ := cycle_test (U := 1) (E := d) (l := l) (v := 0)
        (Kc := j + A) hQ hdD hDb (one_dvd _) hdD (one_dvd _) hdl one_pos (by omega) jA
        (one_dvd _) hi₂ (hE.eqn i₂) (fun _ _ _ _ _ => one_dvd _)
        (fun i' m' m0' mK' ne' dm' => hl ▸ Nat.find_min' hex' ⟨m0', mK', dm', i', ne'⟩)
        (fun h => absurd h (lt_irrefl _))
        (fun s => s - r ∉ H b d)
        (fun s t ts h h' => h (by
          have := sub_mem h' (H_mono hdD ts)
          convert this using 1
          ring))
        (fun _ _ h => absurd h (lt_irrefl _))
        (by
          intro u uk ne' s t ts adm sk
          rcases Nat.eq_zero_or_pos u with rfl | u0
          · have p : ∀ y, Q 0 (y + (t - s)) = Q 0 y := hQ.lead_mem (H_mono hdD ts)
            have a := p s
            have a' := p (s + (((l + 0 : ℕ) : ZMod b) - (0 : ℕ)))
            rw [add_sub_cancel] at a
            rw [show s + (((l + 0 : ℕ) : ZMod b) - (0 : ℕ)) + (t - s)
              = t + (((l + 0 : ℕ) : ZMod b) - (0 : ℕ)) by ring] at a'
            rw [a, a']
          have m0'' : 0 < l + 0 - u := by omega
          have jm := low i₂ (l + 0 - u) m0'' (by omega) ne'
          have uA : u < A := by omega
          refine incr u uA s t _ ts (fun ⟨_, h2⟩ => adm (H_mono hdA h2)) (fun ⟨h1, h2⟩ => ?_)
          refine sk ?_
          have h4 : r + (u : ZMod b) ∈ H b A := by
            have := (mem_H (b := b) ((hA.dvd hQ.d_dvd).2) _).2 h1
            rw [hr]
            push_cast at this ⊢
            exact this
          have := add_mem h2 h4
          exact H_mono hdA (by
            convert this using 1
            ring))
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
      have generic : ∀ s, s + (l : ZMod b) ∉ H b d → s - r ∉ H b d → Δ s = 0 := by
        intro s hsl hsr
        have hF : ∀ t, t - s ∈ H b d → firstSum Q z (fun u => (l : ZMod b) - u) t = 0 := by
          intro t ht
          refine good t (fun h => hsl ?_) (fun h => hsr ?_)
          · have := sub_mem h ht
            convert this using 1
            ring
          · have := sub_mem h ht
            convert this using 1
            ring
        have := increment_of_class Q z (fun u => (l : ZMod b) - u) (E := d)
          (v := 0) (s₀ := s) hQ.b_pos hz shifts hF (fun t ht => by
            simp only [hτΔ]
            exact hconst t s ht)
        simpa only [hτΔ] using this
      have hs₂ : Δ r = Δ (-(l : ZMod b)) := by
        have h1 := hQ.lead_skew (-(l : ZMod b))
        have h2 := hQ.lead_skew 0
        rw [← hr, sub_neg_eq_add] at h1
        rw [← hr, sub_zero] at h2
        simp only [hΔ, neg_add_cancel, h1, h2]
        ring
      have hzero : Δ (-(l : ZMod b)) = 0 := by
        set T := cls d (-(l : ZMod b)) ∪ cls d r with hT
        have hTconst : ∀ s ∈ T, Δ s = Δ (-(l : ZMod b)) := by
          intro s hs
          rcases mem_union.1 hs with h | h
          · exact hconst _ _ (mem_cls.1 h)
          · rw [← hs₂]
            exact hconst _ _ (mem_cls.1 h)
        have hout : ∀ s ∈ univ, s ∉ T → Δ s = 0 := by
          intro s _ hs
          rw [hT, mem_union, not_or, mem_cls, mem_cls, sub_neg_eq_add] at hs
          exact generic s hs.1 hs.2
        have h0 : ∑ s, Δ s = 0 := by
          simp only [hΔ, sum_sub_distrib]
          rw [sub_eq_zero]
          exact Equiv.sum_comp (Equiv.addRight (l : ZMod b)) (Q 0)
        rw [← sum_subset (subset_univ T) hout, sum_congr rfl hTconst, sum_const,
          nsmul_eq_mul] at h0
        refine (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (card_pos.2 ?_).ne')
        exact (cls_nonempty d _).mono subset_union_left
      refine hdl (hQ.lead_least l fun s => sub_eq_zero.1 (show Δ s = 0 from ?_))
      by_cases h1 : s + (l : ZMod b) ∈ H b d
      · rw [hconst s (-(l : ZMod b)) (by rwa [sub_neg_eq_add]), hzero]
      by_cases h2 : s - r ∈ H b d
      · rw [hconst s r h2, hs₂, hzero]
      exact generic s h1 h2
  -- the successor of `A` contradicts the offset `j`
  exact A'j (step hA hsA dvd_rfl A'D (confA hA dvd_rfl) i₀ j j0 (by omega) hi₀)

end SkewExistenceAyb.ClosingInternal
