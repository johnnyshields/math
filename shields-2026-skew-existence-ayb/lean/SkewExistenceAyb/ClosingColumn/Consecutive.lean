/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.PositionedRow

/-!
# The order of the nonzero rows on a free closing column

The step `eq:consecutive` of `subsec:column-law`, inside `prop:closing-column`.

`w y` is the response `c_y` of the free column at row `y`, `Q u s` the list `P_u(s)` on the cycle
`ZMod b`.

* `closingSum`: `eq:column-sum`.
* `ColumnDirections`: the vanishing of `eq:column-sum` on the directions `eq:column-direction`, at
  the sums `K = x + i`, `0 ≤ i < z`.  It is a hypothesis here.
* `column_row_vanishes`: at a step `z → z'` with `z' ∤ x`, if every earlier nonzero row is a
  multiple of some `P ≠ z'` with `z' ∣ P ∣ b`, then the row `x` is zero.

**Differs from the paper's route.**  The excluded residues and the lost arc are all avoided by
moving to another `P`-class inside the same `z'`-class, so neither the identity
`eq:force-identity` nor the two restored endpoints are used.
-/

namespace SkewExistenceAyb.ClosingColumn

open Finset SkewExistenceAyb.Slab

variable {K : Type*} [Field K] [CharZero K] {b d c e z z' P x : ℕ} {Q : ℕ → ZMod b → K}
  {w : ℕ → K}

/-- **`eq:column-sum`**: `Z_K(h) = ∑_{0 < y ≤ K} c_y (P_{K-y}(h+y) - P_{K-y}(h))`. -/
def closingSum (Q : ℕ → ZMod b → K) (w : ℕ → K) (N : ℕ) (h : ZMod b) : K :=
  ∑ y ∈ Ioc 0 N, w y * (Q (N - y) (h + y) - Q (N - y) h)

/-- `Z_N(h) = 0` on the directions `eq:column-direction`:
`1 ≤ e+h ≤ b`, `0 < N+h < b+r`, `b ∤ N+h`, `e+h ≠ c`, where `r = c - e`. -/
def ColumnSumVanishes (b c e N : ℕ) (Q : ℕ → ZMod b → K) (w : ℕ → K) : Prop :=
  ∀ h : ℤ, 1 ≤ (e : ℤ) + h → (e : ℤ) + h ≤ b → 0 < (N : ℤ) + h →
    (N : ℤ) + h < b + ((c : ℤ) - e) → ¬(b : ℤ) ∣ (N : ℤ) + h →
    (e : ℤ) + h ≠ c → closingSum Q w N (h : ZMod b) = 0

/-- `ColumnSumVanishes` at the sums `N = x + i`, `0 ≤ i < z`. -/
def ColumnDirections (b c e z x : ℕ) (Q : ℕ → ZMod b → K) (w : ℕ → K) : Prop :=
  ∀ i < z, ColumnSumVanishes b c e (x + i) Q w

omit [CharZero K] in
/-- The directions, read on the cycle: every residue other than `r`, `-K` and the lost arc
`eq:lost-arc` has a representative in `eq:column-direction`. -/
lemma closingSum_eq_zero_of_directions [NeZero b] (H : ColumnDirections b c e z x Q w)
    (hex : e < x) (hxc : c = x + c % z) {i : ℕ} (hi : i < z) {s : ZMod b}
    (hsr : s ≠ (((c : ℤ) - e : ℤ) : ZMod b)) (hsK : s + ((x + i : ℕ) : ZMod b) ≠ 0)
    (harc : ∀ j, j + c % z ≤ i → s ≠ ((((c % z : ℕ) : ℤ) - e - i + j : ℤ) : ZMod b)) :
    closingSum Q w (x + i) s = 0 := by
  have hb : (0 : ℤ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  set h : ℤ := ((s.val : ℤ) + e - 1) % b + 1 - e with hh
  have h0 := Int.emod_nonneg ((s.val : ℤ) + e - 1) hb.ne'
  have h1 := Int.emod_lt_of_pos ((s.val : ℤ) + e - 1) hb
  have hcast : (h : ZMod b) = s := by
    rw [hh]
    push_cast [ZMod.intCast_mod]
    rw [ZMod.natCast_zmod_val]
    ring
  rw [← hcast]
  have hlt : ((x + i : ℕ) : ℤ) + h < b + ((c : ℤ) - e) := by
    by_contra hge
    have hc : (c : ℤ) = x + (c % z : ℕ) := by exact_mod_cast hxc
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = h - b + e + i - (c % z : ℕ) :=
      ⟨(h - b + e + i - (c % z : ℕ)).toNat, Int.toNat_of_nonneg (by push_cast at hge ⊢; omega)⟩
    refine harc j (by omega) ?_
    have : (((c % z : ℕ) : ℤ) - e - i + j : ℤ) = h - b := by rw [hj]; ring
    rw [this, Int.cast_sub, hcast, Int.cast_natCast, ZMod.natCast_self, sub_zero]
  refine H i hi h (by omega) (by omega) (by push_cast; omega) hlt (fun hdvd => hsK ?_)
    (fun hc => hsr ?_)
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).2 hdvd
    rwa [Int.cast_add, Int.cast_natCast, hcast, add_comm] at this
  · rw [← hcast]
    congr 1
    omega

/-- The terms of `eq:column-sum` at the rows `y ≥ x`. -/
private def upperSum (Q : ℕ → ZMod b → K) (w : ℕ → K) (x i : ℕ) (s : ZMod b) : K :=
  ∑ u ∈ range (i + 1), w (x + i - u) * (Q u (s + ((x + i - u : ℕ) : ZMod b)) - Q u s)

/-- The class argument: the rows `y ≥ x` of the sum vanish at every start off `-i` modulo `z`
whose lists are not at the growth omission. -/
private lemma upperSum_eq_zero [NeZero b] (H : ColumnDirections b c e z x Q w)
    (hs : IsSucc c e Q z z') (hex : e < x) (hz : z ∣ x) (hxc : c = x + c % z)
    (hxz' : ¬z' ∣ x) (hzb : z ∣ b) (hPb : P ∣ b) (hz'P : z' ∣ P) (hP : P ≠ z')
    (earlier : ∀ y, 0 < y → y < x → w y ≠ 0 → P ∣ y) {i : ℕ} (hi : i < z) {s : ZMod b}
    (hsk : s + (i : ZMod b) ∉ Slab.H b z)
    (hom : ∀ u ≤ i, w (x + i - u) ≠ 0 → (z : ℤ) ∣ (c : ℤ) - e + u →
      s - (((c : ℤ) - e : ℤ) : ZMod b) ∉ Slab.H b z) :
    upperSum Q w x i s = 0 := by
  have hzz' : z ∣ z' := hs.dvd
  have hz'b : z' ∣ b := hs.dvd_b
  have hz'pos : 0 < z' := Nat.pos_of_dvd_of_pos hz'b (Nat.pos_of_ne_zero (NeZero.ne b))
  have hzz'le : z ≤ z' := Nat.le_of_dvd hz'pos hzz'
  have hxpos : 0 < x := by omega
  set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
  have hxz_mem : (x : ZMod b) ∈ Slab.H b z := (mem_H_nat hzb x).2 hz
  -- the excluded starts, as `c % z - e - i + j`
  let good : ℕ → Prop := fun j => j + c % z ≤ i ∨ j = x + i
  let pt : ℕ → ZMod b := fun j => ((((c % z : ℕ) : ℤ) - e - i + j : ℤ) : ZMod b)
  have hrpt : r = pt (x + i) := by
    have hc : (c : ℤ) = x + (c % z : ℕ) := by exact_mod_cast hxc
    simp only [hr, pt]
    congr 1
    push_cast
    push_cast at hc
    omega
  -- a `P`-class inside `s + z'ℤ` avoiding all of them
  obtain ⟨t, hts, havoid⟩ : ∃ t : ZMod b, t - s ∈ Slab.H b z' ∧
      ∀ t', t' - t ∈ Slab.H b P → ∀ j, good j → t' ≠ pt j := by
    by_contra hno
    push Not at hno
    obtain ⟨a, ha, j, hj, haj⟩ := hno s (by rw [sub_self]; exact zero_mem _)
    have hz'mem : (z' : ZMod b) ∈ Slab.H b z' := (mem_H_nat hz'b z').2 dvd_rfl
    obtain ⟨a', ha', j', hj', haj'⟩ := hno (s + (z' : ZMod b)) (by rwa [add_sub_cancel_left])
    have hPz' : Slab.H b P ≤ Slab.H b z' := H_mono hz'P
    have hdiff : ((((j' : ℤ) - j : ℤ)) : ZMod b) - (z' : ZMod b) ∈ Slab.H b P := by
      have := sub_mem ha' ha
      convert this using 1
      rw [haj, haj']
      simp only [pt]
      push_cast
      ring
    have hdvd : (z' : ℤ) ∣ (j' : ℤ) - j := by
      rw [← mem_H hz'b]
      have := add_mem (hPz' hdiff) hz'mem
      rwa [sub_add_cancel] at this
    have same : j = j' → False := by
      intro hjj
      rw [hjj, sub_self, Int.cast_zero, zero_sub] at hdiff
      have := (mem_H_nat hPb z').1 (by simpa using neg_mem hdiff)
      exact hP (Nat.dvd_antisymm this hz'P)
    have mixed : ∀ j₁ : ℕ, j₁ + c % z ≤ i → (z' : ℤ) ∣ ((x + i : ℕ) : ℤ) - j₁ → False := by
      intro j₁ h1 h2
      have h3 : z' ∣ x + i - j₁ := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_sub (by omega)]
        exact h2
      have h4 : z ∣ i - j₁ := by
        have h5 := Nat.dvd_sub (hzz'.trans h3) hz
        rwa [show x + i - j₁ - x = i - j₁ by omega] at h5
      have h6 : i - j₁ = 0 := Nat.eq_zero_of_dvd_of_lt h4 (by omega)
      rw [show x + i - j₁ = x by omega] at h3
      exact hxz' h3
    rcases hj with hj | hj <;> rcases hj' with hj' | hj'
    · have : (j' : ℤ) - j = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
      exact same (by omega)
    · exact mixed j hj (hj' ▸ hdvd)
    · refine mixed j' hj' ?_
      have := dvd_neg.2 hdvd
      rwa [neg_sub, hj] at this
    · exact same (by omega)
  have htz : ∀ t' ∈ cls P t, t' - s ∈ Slab.H b z' := by
    intro t' ht'
    have := add_mem (H_mono (b := b) hz'P (mem_cls.1 ht')) hts
    rwa [sub_add_sub_cancel] at this
  -- the sum vanishes on this class
  have hzero : ∀ t' ∈ cls P t,
      ∑ u ∈ range (x + i), w (x + i - u) * (Q u (t' + ((x + i - u : ℕ) : ZMod b)) - Q u t')
        = 0 := by
    intro t' ht'
    have hK : closingSum Q w (x + i) t' = 0 := by
      have hPt := mem_cls.1 ht'
      refine closingSum_eq_zero_of_directions H hex hxc hi ?_ (fun h => hsk ?_)
        (fun j hj => havoid t' hPt j (Or.inl hj))
      · rw [← hr, hrpt]
        exact havoid t' hPt _ (Or.inr rfl)
      · have h1 := neg_mem (add_mem (H_mono (b := b) hzz' (htz t' ht')) hxz_mem)
        convert h1 using 1
        rw [Nat.cast_add] at h
        linear_combination h
    rw [← hK, closingSum]
    refine sum_nbij' (fun u => x + i - u) (fun y => x + i - y) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      have := mem_range.1 hu
      exact mem_Ioc.2 ⟨by omega, by omega⟩
    · intro y hy
      have := mem_Ioc.1 hy
      exact mem_range.2 (by omega)
    · intro u hu
      have := mem_range.1 hu
      omega
    · intro y hy
      have := mem_Ioc.1 hy
      omega
    · intro u hu
      have := mem_range.1 hu
      rw [show x + i - (x + i - u) = u by omega]
  have hsum := sum_eq_zero hzero
  rw [sum_comm, ← sum_range_add_sum_Ico _ (show i + 1 ≤ x + i by omega)] at hsum
  -- the earlier rows cancel by permutation
  have hhigh : ∑ u ∈ Ico (i + 1) (x + i), ∑ t' ∈ cls P t,
      w (x + i - u) * (Q u (t' + ((x + i - u : ℕ) : ZMod b)) - Q u t') = 0 := by
    refine sum_eq_zero fun u hu => ?_
    have := mem_Ico.1 hu
    rw [← mul_sum]
    by_cases hw : w (x + i - u) = 0
    · rw [hw, zero_mul]
    have hPy := earlier _ (by omega) (by omega) hw
    rw [sum_sub_distrib, sum_cls_shift ((mem_H_nat hPb _).2 hPy) (Q u), sub_self, mul_zero]
  -- the rows `y ≥ x` are constant on the class
  have hlow : ∀ u ∈ range (i + 1), ∑ t' ∈ cls P t,
      w (x + i - u) * (Q u (t' + ((x + i - u : ℕ) : ZMod b)) - Q u t')
      = (cls P t).card * (w (x + i - u) * (Q u (s + ((x + i - u : ℕ) : ZMod b)) - Q u s)) := by
    intro u hu
    have hui : u ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hu)
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun t' ht' => ?_
    by_cases hw : w (x + i - u) = 0
    · rw [hw, zero_mul, zero_mul]
    have hp := hs.preserves.of_mem hzz' (htz t' ht')
    have h1 : Q u t' = Q u s := by
      have := hp u (by omega) s (fun h => hom u hui hw h.1 h.2)
      rwa [add_sub_cancel] at this
    have h2 : Q u (t' + ((x + i - u : ℕ) : ZMod b)) = Q u (s + ((x + i - u : ℕ) : ZMod b)) := by
      have := hp u (by omega) (s + ((x + i - u : ℕ) : ZMod b)) (fun h => hsk (by
        have hru : r + (u : ZMod b) ∈ Slab.H b z := by
          have := (mem_H (b := b) hzb _).2 h.1
          rw [hr]
          push_cast at this ⊢
          exact this
        have := sub_mem (add_mem h.2 hru) hxz_mem
        convert this using 1
        rw [Nat.cast_sub (by omega), Nat.cast_add]
        ring))
      rwa [show s + ((x + i - u : ℕ) : ZMod b) + (t' - s) = t' + ((x + i - u : ℕ) : ZMod b) by
        ring] at this
    rw [h1, h2]
  rw [hhigh, add_zero, sum_congr rfl hlow, ← mul_sum] at hsum
  exact (mul_eq_zero.1 hsum).resolve_left (card_cls_ne_zero P t)

/-- A step dividing `U ∣ z` of the growth rule confines the rows `x + j`, `0 < j < z`. -/
private lemma rows_confined [NeZero b] (hQ : SlabLists b d c e Q) (hdz : d ∣ z) (hzb : z ∣ b)
    (hz : z ∣ x)
    (G : ∀ k < z, ∀ s : ZMod b, s + (k : ZMod b) ∉ Slab.H b z →
      s - (((c : ℤ) - e : ℤ) : ZMod b) ∉ Slab.H b z → upperSum Q w x k s = 0)
    {U : ℕ} (hU : SlabStep b d c e Q U) :
    U ∣ z → ∀ j, 0 < j → j < z → w (x + j) ≠ 0 → U ∣ j := by
  classical
  have hzpos : 0 < z := Nat.pos_of_dvd_of_pos hzb (Nat.pos_of_ne_zero (NeZero.ne b))
  have hzleb : z ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) hzb
  have hxz_mem : (x : ZMod b) ∈ Slab.H b z := (mem_H_nat hzb x).2 hz
  set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
  -- `upperSum` as a first sum over the whole cycle
  have hfirst : ∀ k < z, ∀ s : ZMod b,
      firstSum Q (fun u => if u ≤ k then w (x + k - u) else 0)
        (fun u => ((x + k - u : ℕ) : ZMod b)) s = upperSum Q w x k s := by
    intro k hk s
    unfold firstSum upperSum
    rw [← sum_subset (range_subset_range.2 (show k + 1 ≤ b by omega))]
    · refine sum_congr rfl fun u hu => ?_
      simp only [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hu))]
    · intro u _ hu
      simp only [ite_eq_right (show ¬u ≤ k from fun h => hu (mem_range.2 (by omega))), zero_mul]
  induction hU with
  | base =>
    intro _ j hj hjz hne
    by_contra hdj
    have hex : ∃ l, 0 < l ∧ l < z ∧ ¬d ∣ l ∧ w (x + l) ≠ 0 := ⟨j, hj, hjz, hdj, hne⟩
    set l := Nat.find hex with hl
    obtain ⟨hl0, hlz, hdl, hwl⟩ := Nat.find_spec hex
    rw [← hl] at hl0 hlz hdl hwl
    set Δ : ZMod b → K := fun s => Q 0 (s + l) - Q 0 s with hΔ
    have hper : ∀ t ∈ Slab.H b d, ∀ s, Δ (s + t) = Δ s := by
      intro t ht s
      simp only [hΔ]
      rw [add_right_comm, hQ.lead_mem ht, hQ.lead_mem ht]
    have hconst : ∀ s t, s - t ∈ Slab.H b d → Δ s = Δ t := by
      intro s t h
      have := hper _ h t
      rwa [add_sub_cancel] at this
    have hxd : (x : ZMod b) ∈ Slab.H b d := H_mono hdz hxz_mem
    have hτΔ : ∀ s, Q 0 (s + ((x + l - 0 : ℕ) : ZMod b)) - Q 0 s = Δ s := by
      intro s
      simp only [hΔ]
      rw [Nat.sub_zero, Nat.cast_add, add_comm (x : ZMod b), ← add_assoc, hQ.lead_mem hxd]
    have generic : ∀ s, s + (l : ZMod b) ∉ Slab.H b d → s - r ∉ Slab.H b d → Δ s = 0 := by
      intro s hsl hsr
      have := increment_of_class Q (fun u => if u ≤ l then w (x + l - u) else 0)
        (fun u => ((x + l - u : ℕ) : ZMod b)) (E := d) (v := 0) (s₀ := s) hQ.b_pos
        (by simpa using hwl) (by
          intro u _ hu0 hzu
          have hul : u ≤ l := by
            by_contra h
            exact hzu (ite_eq_right h)
          rw [ite_eq_left hul] at hzu
          have hd : d ∣ l - u := by
            by_contra h
            have h0 : 0 < l - u := Nat.pos_of_ne_zero fun h0 => h (h0 ▸ dvd_zero _)
            have := Nat.find_min' hex
              (show 0 < l - u ∧ l - u < z ∧ ¬d ∣ l - u ∧ w (x + (l - u)) ≠ 0 from
                ⟨h0, by omega, h, by rwa [← Nat.add_sub_assoc hul]⟩)
            omega
          rw [mem_H_nat hQ.d_dvd, Nat.add_sub_assoc hul]
          exact dvd_add (hdz.trans hz) hd)
        (fun t ht => by
          rw [hfirst l hlz]
          have htz : t - s ∈ Slab.H b d := ht
          refine G l hlz t (fun h => hsl ?_) (fun h => hsr ?_)
          · have := sub_mem (H_mono (b := b) hdz h) htz
            convert this using 1
            ring
          · have := sub_mem (H_mono (b := b) hdz h) htz
            convert this using 1
            ring)
        (fun t ht => by
          simp only [hτΔ]
          exact hconst t s ht)
      simpa only [hτΔ] using this
    -- the two exceptional classes
    have hs₂ : Δ r = Δ (-(l : ZMod b)) := by
      have h1 := hQ.lead_skew (-(l : ZMod b))
      have h2 := hQ.lead_skew 0
      rw [← hr, sub_neg_eq_add] at h1
      rw [← hr, sub_zero] at h2
      simp only [hΔ, neg_add_cancel, h1, h2]
      ring
    have hzero : Δ (-(l : ZMod b)) = 0 := by
      set A := cls d (-(l : ZMod b)) ∪ cls d r with hA
      have hAconst : ∀ s ∈ A, Δ s = Δ (-(l : ZMod b)) := by
        intro s hs
        rcases mem_union.1 hs with h | h
        · exact hconst _ _ (mem_cls.1 h)
        · rw [← hs₂]
          exact hconst _ _ (mem_cls.1 h)
      have hout : ∀ s ∈ univ, s ∉ A → Δ s = 0 := by
        intro s _ hs
        rw [hA, mem_union, not_or, mem_cls, mem_cls, sub_neg_eq_add] at hs
        exact generic s hs.1 hs.2
      have h0 : ∑ s, Δ s = 0 := by
        simp only [hΔ, sum_sub_distrib]
        rw [sub_eq_zero]
        exact Equiv.sum_comp (Equiv.addRight (l : ZMod b)) (Q 0)
      rw [← sum_subset (subset_univ A) hout, sum_congr rfl hAconst, sum_const,
        nsmul_eq_mul] at h0
      refine (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (card_pos.2 ?_).ne')
      exact (cls_nonempty d _).mono subset_union_left
    refine hdl (hQ.lead_least l fun s => sub_eq_zero.1 (show Δ s = 0 from ?_))
    by_cases h1 : s + (l : ZMod b) ∈ Slab.H b d
    · rw [hconst s (-(l : ZMod b)) (by rwa [sub_neg_eq_add]), hzero]
    by_cases h2 : s - r ∈ Slab.H b d
    · rw [hconst s r h2, hs₂, hzero]
    exact generic s h1 h2
  | @succ U E hUstep hs ih =>
    intro hEz j hj hjz hne
    have hUE : U ∣ E := hs.dvd
    have hUz : U ∣ z := hUE.trans hEz
    have conf := ih hUz
    have hdU : d ∣ U := (hUstep.dvd hQ.d_dvd).1
    have hUb : U ∣ b := hUz.trans hzb
    have hEb : E ∣ b := hEz.trans hzb
    by_contra hEj
    have hex : ∃ l, 0 < l ∧ l < z ∧ ¬E ∣ l ∧ w (x + l) ≠ 0 := ⟨j, hj, hjz, hEj, hne⟩
    set l := Nat.find hex with hl
    obtain ⟨hl0, hlz, hEl, hwl⟩ := Nat.find_spec hex
    rw [← hl] at hl0 hlz hEl hwl
    have hUl : U ∣ l := conf l hl0 hlz hwl
    have hlU : (l : ZMod b) ∈ Slab.H b U := (mem_H_nat hUb l).2 hUl
    refine hEl ((mem_H_nat hs.dvd_b l).1 (hs.least _ hlU fun v hv s₀ hadm => ?_))
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · exact hQ.lead_mem (H_mono hdU hlU) s₀
    have hlvz : l + v < z := by
      have h1 : U ∣ z - l := Nat.dvd_sub hUz hUl
      have := Nat.le_of_dvd (by omega) h1
      omega
    set k := l + v with hk
    have hvb : v < b := by omega
    have hEU : Slab.H b E ≤ Slab.H b U := H_mono hUE
    have hUd : Slab.H b U ≤ Slab.H b d := H_mono hdU
    have hxE : (x : ZMod b) ∈ Slab.H b E := H_mono hEz hxz_mem
    have hτv : ((x + k - v : ℕ) : ZMod b) = x + l := by
      rw [show x + k - v = x + l by omega, Nat.cast_add]
    have hzv : (fun u => if u ≤ k then w (x + k - u) else 0) v ≠ 0 := by
      simp only [ite_eq_left (show v ≤ k by omega), show x + k - v = x + l by omega]
      exact hwl
    have shifts : ∀ u < b, u ≠ v → (if u ≤ k then w (x + k - u) else 0) ≠ 0 →
        ((x + k - u : ℕ) : ZMod b) ∈ Slab.H b E := by
      intro u _ huv hzu
      have huk : u ≤ k := by
        by_contra h
        exact hzu (ite_eq_right h)
      rw [ite_eq_left huk, Nat.add_sub_assoc huk] at hzu
      rw [mem_H_nat hEb, Nat.add_sub_assoc huk]
      refine dvd_add (hEz.trans hz) ?_
      rcases Nat.eq_zero_or_pos (k - u) with h0 | h0
      · rw [h0]
        exact dvd_zero _
      by_contra hE'
      have h1 := conf _ h0 (by omega) hzu
      have h2 := Nat.find_min' hex (show 0 < k - u ∧ k - u < z ∧ ¬E ∣ k - u ∧ w (x + (k - u)) ≠ 0
        from ⟨h0, by omega, hE', hzu⟩)
      rw [← hl] at h2
      have h3 : U ∣ k - u - l := Nat.dvd_sub h1 hUl
      have := Nat.le_of_dvd (by omega) h3
      omega
    have adm : ∀ s, s - s₀ ∈ Slab.H b U → ¬((U : ℤ) ∣ (c : ℤ) - e + v ∧ s - r ∈ Slab.H b U) := by
      rintro s hs' ⟨h1, h2⟩
      refine hadm ⟨h1, ?_⟩
      have := sub_mem h2 hs'
      convert this using 1
      rw [hr]
      ring
    have hres := increment_of_restore Q (fun u => if u ≤ k then w (x + k - u) else 0)
      (fun u => ((x + k - u : ℕ) : ZMod b)) (E := E) (v := v) (s₀ := s₀)
      hUE hvb hzv shifts
      (by rw [hτv]; exact add_mem (hEU hxE) hlU)
      (fun s hs' h hh => (hs.preserves.of_mem hUE hh) v hv s (adm s hs'))
      (by
        intro s t hsU htU hFs hFt
        have hstU : s - t ∈ Slab.H b U := by
          have := sub_mem hsU htU
          convert this using 1
          ring
        have cases : ∀ y : ZMod b, firstSum Q (fun u => if u ≤ k then w (x + k - u) else 0)
              (fun u => ((x + k - u : ℕ) : ZMod b)) y ≠ 0 →
            y + (k : ZMod b) ∈ Slab.H b E ∨ y - r ∈ Slab.H b E := by
          intro y hF
          by_contra h
          push Not at h
          refine hF ?_
          rw [hfirst k hlvz]
          exact G k hlvz y (fun h' => h.1 (H_mono hEz h')) (fun h' => h.2 (H_mono hEz h'))
        -- the classes of `-k` and of `c - e` cannot both meet an admitted class
        have kr : ∀ p q, p - s₀ ∈ Slab.H b U → p - q ∈ Slab.H b U →
            p + (k : ZMod b) ∈ Slab.H b E → q - r ∈ Slab.H b E → False := by
          intro p q hp hpq h1 h2
          have hrk : r + (k : ZMod b) ∈ Slab.H b U := by
            have := sub_mem (sub_mem (hEU h1) hpq) (hEU h2)
            convert this using 1
            ring
          have hrv : r + (v : ZMod b) ∈ Slab.H b U := by
            have := sub_mem hrk hlU
            convert this using 1
            rw [hk]
            push_cast
            ring
          refine adm p hp ⟨(mem_H hUb _).1 ?_, ?_⟩
          · rw [hr] at hrv
            push_cast at hrv ⊢
            exact hrv
          · have := sub_mem (hEU h1) hrk
            convert this using 1
            ring
        have hts : t - s ∈ Slab.H b U := by
          have := neg_mem hstU
          rwa [neg_sub] at this
        rcases cases s hFs with h1 | h1 <;> rcases cases t hFt with h2 | h2
        · have := sub_mem h1 h2
          convert this using 1
          ring
        · exact (kr s t hsU hstU h1 h2).elim
        · exact (kr t s htU hts h2 h1).elim
        · have := sub_mem h1 h2
          convert this using 1
          ring)
    rw [hτv, add_comm (x : ZMod b), ← add_assoc,
      (hs.preserves.of_mem hUE hxE) v hv (s₀ + l) (adm _ (by rwa [add_sub_cancel_left])),
      sub_eq_zero] at hres
    exact hres

/-- **The row of `eq:consecutive`.**  Let `z → z'` be a step of the growth rule, `x = A_z` with
`z' ∤ x`, and let every earlier nonzero row be a multiple of `P`, where `z' ∣ P ∣ b` and `P ≠ z'`.
If the sum `eq:column-sum` vanishes on `eq:column-direction` at `K = x + i`, `0 ≤ i < z`, then the
rows `x + j`, `0 < j < z`, and the row `x` itself are zero. -/
theorem column_row_vanishes [NeZero b] (hQ : SlabLists b d c e Q) (hstep : SlabStep b d c e Q z)
    (hs : IsSucc c e Q z z') (hz : z ∣ x) (hx : 0 < x) (hxc : c = x + c % z)
    (hxz' : ¬z' ∣ x) (hPb : P ∣ b) (hz'P : z' ∣ P) (hP : P ≠ z')
    (earlier : ∀ y, 0 < y → y < x → w y ≠ 0 → P ∣ y) (H : ColumnDirections b c e z x Q w) :
    (∀ j, 0 < j → j < z → w (x + j) = 0) ∧ w x = 0 := by
  obtain ⟨hdz, hzb⟩ := hstep.dvd hQ.d_dvd
  have hzz' : z ∣ z' := hs.dvd
  have hex : e < x :=
    lt_of_lt_of_le hQ.e_lt (Nat.le_of_dvd hx (hdz.trans hz))
  have key := fun {i : ℕ} (hi : i < z) {s : ZMod b} =>
    upperSum_eq_zero (i := i) (s := s) H hs hex hz hxc hxz' hzb hPb hz'P hP earlier hi
  have part1 : ∀ j, 0 < j → j < z → w (x + j) = 0 := by
    intro j hj hjz
    by_contra hne
    have := Nat.le_of_dvd hj (rows_confined hQ hdz hzb hz
      (fun k hk s hsk hsr => key hk hsk fun _ _ _ _ => hsr) hstep dvd_rfl j hj hjz hne)
    omega
  refine ⟨part1, ?_⟩
  by_contra hwx
  refine hxz' ((mem_H_nat hs.dvd_b x).1 (hs.least _ ((mem_H_nat hzb x).2 hz)
    fun k hk s₀ hadm => ?_))
  set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
  have hxz_mem : (x : ZMod b) ∈ Slab.H b z := (mem_H_nat hzb x).2 hz
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact hQ.lead_mem (H_mono hdz hxz_mem) s₀
  have hkb : k < b := lt_of_lt_of_le hk (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) hzb)
  -- only the row `x` is left in the sum
  have main : ∀ s : ZMod b, s + (k : ZMod b) ∉ Slab.H b z → Q k (s + x) = Q k s := by
    intro s hsk
    have h := key hk hsk fun u hu hwu hdvd h => hsk (by
      have huk : u = k := by
        by_contra hne
        refine hwu ?_
        rw [Nat.add_sub_assoc hu]
        exact part1 _ (by omega) (by omega)
      have hru : r + (u : ZMod b) ∈ Slab.H b z := by
        have := (mem_H (b := b) hzb _).2 hdvd
        rw [hr]
        push_cast at this ⊢
        exact this
      have := add_mem h hru
      convert this using 1
      rw [huk]
      ring)
    unfold upperSum at h
    rw [sum_eq_single_of_mem k (self_mem_range_succ k) (fun u hu huk => by
      have := Nat.lt_succ_iff.1 (mem_range.1 hu)
      rw [Nat.add_sub_assoc this, part1 _ (by omega) (by omega), zero_mul]),
      Nat.add_sub_cancel] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hwx)
  by_cases hsk : s₀ + (k : ZMod b) ∈ Slab.H b z
  swap
  · exact main s₀ hsk
  have hrk : ¬(z : ℤ) ∣ (c : ℤ) - e + k := by
    intro h
    refine hadm ⟨h, ?_⟩
    have h1 : r + (k : ZMod b) ∈ Slab.H b z := by
      have := (mem_H (b := b) hzb _).2 h
      rw [hr]
      push_cast at this ⊢
      exact this
    have := sub_mem hsk h1
    convert this using 1
    ring
  set s' : ZMod b := r - k - x - s₀ with hs'
  have hs'k : s' + (k : ZMod b) ∉ Slab.H b z := by
    intro h
    refine hrk ((mem_H hzb _).1 ?_)
    have h1 := add_mem (add_mem h hxz_mem) hsk
    have h2 : (((c : ℤ) - e + k : ℤ) : ZMod b) = r + k := by
      rw [hr]
      push_cast
      ring
    rw [h2]
    convert h1 using 1
    rw [hs']
    ring
  have h := main s' hs'k
  have skew : ∀ y : ZMod b, Q k (r - k - y) = -Q k y := by
    intro y
    refine hQ.skew k y hk0 hkb fun hh => hrk ?_
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
    exact (Int.natCast_dvd_natCast.2 hzb).trans hh.1
  have e1 : s' + x = r - k - s₀ := by rw [hs']; ring
  have e2 : s' = r - k - (s₀ + x) := by rw [hs']; ring
  rw [e1, skew] at h
  conv_rhs at h => rw [e2, skew]
  exact (neg_injective h).symm

end SkewExistenceAyb.ClosingColumn
