/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.FoldSupplied.Empty
import SkewGluing.FoldSupplied.MixedPeriod
import SkewRestorationBash.WideWordRead

/-!
# The actual EMPTY residue fold

The known joining bit of one closed word determines the other by the
rank balance of the actual lower inner (`a26admit:empty-fixed`).
The zero seat is filled only after this rank argument.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner
open scoped BigOperators

private theorem block_position_lt {g m j i : ℕ} (hj : j < m) (hi : i < g) :
    j * g + i < m * g := by
  have hh := Nat.mul_le_mul_right g (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hh
  omega

private theorem sum_zeros_of_zero_sum {f : ℕ → ℤ} {n : ℕ}
    (hn : ∀ j, j < n → 0 ≤ f j) (hs : ∑ j ∈ Finset.range n, f j = 0)
    {j : ℕ} (hj : j < n) : f j = 0 := by
  have h := Finset.single_le_sum (f := f)
    (fun k hk => hn k (Finset.mem_range.mp hk)) (Finset.mem_range.mpr hj)
  rw [hs] at h
  exact le_antisymm h (hn j hj)

/-- A fixed joining bit in one word and equality of total ranks force the
same bit at all proper joining positions of the other word. -/
theorem joining_bits_of_balanced_ranks {f h : ℕ → ℤ} {g m : ℕ} (hg : 0 < g) (hm : 0 < m)
    (hf₀ : f 0 = 0) (hh₀ : h 0 = 0) {lam : ℤ} (hlam : lam = 0 ∨ lam = 1)
    (hbits : ∀ k, k < m * g → h k = 0 ∨ h k = 1)
    (hfixed : ∀ j, 1 ≤ j → j < m → f (j * g) = lam)
    (hrows : ∀ j i, j < m → 1 ≤ i → i < g → f (j * g + i) = f i)
    (hcols : ∀ j i, j < m → 1 ≤ i → i < g → h (j * g + i) = h i)
    (hsum : ∑ k ∈ Finset.range (m * g), (f k - h k) = 0) :
    ∀ j, 1 ≤ j → j < m → h (j * g) = lam := by
  let Δ := ∑ i ∈ Finset.range (g - 1), (f (i + 1) - h (i + 1))
  let L := ∑ j ∈ Finset.range (m - 1), h ((j + 1) * g)
  have eg : g - 1 + 1 = g := Nat.sub_add_cancel hg
  have em : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hrow (j : ℕ) (hj : j < m) :
      ∑ i ∈ Finset.range g, (f (j * g + i) - h (j * g + i)) =
        Δ + (f (j * g) - h (j * g)) := by
    calc
      _ = ∑ i ∈ Finset.range (g - 1 + 1), (f (j * g + i) - h (j * g + i)) := by rw [eg]
      _ = Δ + (f (j * g) - h (j * g)) := by
        rw [Finset.sum_range_succ']
        simp only [add_zero]
        congr 1
        unfold Δ
        apply Finset.sum_congr rfl
        intro i hi
        have hlt : i + 1 < g := by have := Finset.mem_range.mp hi; omega
        rw [hrows j (i + 1) hj (by omega) hlt, hcols j (i + 1) hj (by omega) hlt]
  have hRect := FoldSupplied.sum_range_mul_split (fun k => f k - h k) g m
  rw [hsum] at hRect
  have hRowsSum : 0 = ∑ j ∈ Finset.range m, (Δ + (f (j * g) - h (j * g))) :=
    hRect.trans (Finset.sum_congr rfl fun j hj => hrow j (Finset.mem_range.mp hj))
  have hZeroSeats : ∑ j ∈ Finset.range m, (f (j * g) - h (j * g)) =
      ((m - 1 : ℕ) : ℤ) * lam - L := by
    rw [← em, Finset.sum_range_succ', zero_mul, hf₀, hh₀, sub_self, add_zero]
    have he : ∑ j ∈ Finset.range (m - 1), (f ((j + 1) * g) - h ((j + 1) * g)) =
        ∑ j ∈ Finset.range (m - 1), (lam - h ((j + 1) * g)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hfixed (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)]
    rw [he, Finset.sum_sub_distrib]
    simp [L]
  rw [Finset.sum_add_distrib, hZeroSeats] at hRowsSum
  have hcharge : 0 = ((m - 1 : ℕ) : ℤ) * lam - L + (m : ℤ) * Δ := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_comm] using hRowsSum
  have hjbits (j : ℕ) (hj : j < m - 1) : h ((j + 1) * g) = 0 ∨ h ((j + 1) * g) = 1 := by
    have hh := block_position_lt (g := g) (i := 0) (show j + 1 < m by omega) hg
    simpa only [add_zero] using hbits ((j + 1) * g) (by omega)
  have hL₀ : 0 ≤ L := Finset.sum_nonneg fun j hj => by
    rcases hjbits j (Finset.mem_range.mp hj) with h | h <;> omega
  have hL₁ : L ≤ ((m - 1 : ℕ) : ℤ) := calc
    _ ≤ ∑ _j ∈ Finset.range (m - 1), (1 : ℤ) := Finset.sum_le_sum fun j hj => by
      rcases hjbits j (Finset.mem_range.mp hj) with h | h <;> omega
    _ = _ := by simp
  have htarget : 0 ≤ ((m - 1 : ℕ) : ℤ) * lam ∧ ((m - 1 : ℕ) : ℤ) * lam < (m : ℤ) := by
    rcases hlam with h | h <;> rw [h] <;> omega
  have hdiv : (m : ℤ) ∣ L - ((m - 1 : ℕ) : ℤ) * lam := ⟨Δ, by omega⟩
  have hmod := PeriodWords.emod_eq_of_dvd_sub hdiv
  rw [Int.emod_eq_of_lt hL₀ (by omega), Int.emod_eq_of_lt htarget.1 htarget.2] at hmod
  intro j hj hjm
  have hj' : j - 1 < m - 1 := by omega
  have hjs : j - 1 + 1 = j := Nat.sub_add_cancel hj
  rcases hlam with hz | ho
  · rw [hz, mul_zero] at hmod
    have he := sum_zeros_of_zero_sum (f := fun k => h ((k + 1) * g))
      (fun k hk => by rcases hjbits k hk with h | h <;> omega) hmod hj'
    simpa only [hjs, hz] using he
  · rw [ho, mul_one] at hmod
    have hz : ∑ k ∈ Finset.range (m - 1), ((1 : ℤ) - h ((k + 1) * g)) = 0 := by
      rw [Finset.sum_sub_distrib]
      change (∑ _k ∈ Finset.range (m - 1), (1 : ℤ)) - L = 0
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hmod, sub_self]
    have he := sum_zeros_of_zero_sum (f := fun k => (1 : ℤ) - h ((k + 1) * g))
      (fun k hk => by rcases hjbits k hk with h | h <;> omega) hz hj'
    rw [hjs] at he
    omega

private theorem completed_difference_total {K : Diagram} (hK : IsConnectedSkew K) :
    ∑ k ∈ Finset.range (SkewGluing.span K),
      (FoldSupplied.completedA K 0 k - FoldSupplied.completedB K 0 k) = 0 := by
  let N := SkewGluing.span K
  have hN : 0 < N := by have := span_pos hK; exact_mod_cast this
  have hS := (isBitData_of_isConnectedSkew hK).2.2.2
  change heightWord (fun k : ℕ => wordA K (k : ℤ)) (fun k : ℕ => wordB K (k : ℤ)) (N - 1) = 1 at hS
  unfold heightWord at hS
  let S := ∑ k ∈ Finset.range (N - 1),
    (wordA K ((k + 1 : ℕ) : ℤ) - wordB K ((k + 1 : ℕ) : ℤ))
  change 1 + S = 1 at hS
  have hsum : S = 0 := add_left_cancel (hS.trans (add_zero (1 : ℤ)).symm)
  change (∑ k ∈ Finset.range N,
    (FoldSupplied.completedA K 0 k - FoldSupplied.completedB K 0 k)) = 0
  rw [show N = N - 1 + 1 by omega, Finset.sum_range_succ']
  simp only [FoldSupplied.completedA, FoldSupplied.completedB, Nat.succ_ne_zero, ite_false,
    ite_true, sub_self, add_zero]
  exact hsum

private theorem period_of_completed_zero_class (f : ℕ → ℤ) {q g : ℕ} {lam : ℤ}
    (hzero : f 0 = lam)
    (hjoining : ∀ k, 0 < k → k < q → k % g = 0 → f k = lam)
    (hoff : ∀ k l, k < q → l < q → k % g = l % g → k % g ≠ 0 → f k = f l) :
    ∀ k, g ≤ k → k < q → f k = f (k - g) := by
  intro k hk hkq
  have hm : k % g = (k - g) % g := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    simp
  have van (x : ℕ) (hx : x < q) (hz : x % g = 0) : f x = lam := by
    rcases Nat.eq_zero_or_pos x with rfl | hp
    · exact hzero
    · exact hjoining x hp hx hz
  by_cases hz : k % g = 0
  · exact (van k hkq hz).trans (van (k - g) (by omega) (hm.symm.trans hz)).symm
  · exact hoff k (k - g) hkq (by omega) hm hz

/-- At the actual large-band entrance an EMPTY lower mark admits a proper
gcd-period fold, including when the supplied upper mark is mixed. -/
theorem actual_empty_wide_fold {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hη : η.IsLegalEmpty) {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    (hw : 2 * η.period - 1 ≤ ω.widthZ)
    (hg₂ : 2 ≤ Int.gcd ω.period η.period) (hglt : Int.gcd ω.period η.period < η.period.toNat) :
    ∃ κ : Chart, κ.IsProperLegal ∧ κ.IsChartOf η.E ∧ κ.period = Int.gcd ω.period η.period ∧
      κ.ω.W = ∅ := by
  let g := Int.gcd ω.period η.period
  let q := η.period.toNat
  let m := q / g
  have hg : 0 < g := by omega
  have hp := hω.1.period_pos
  have hq₀ : 0 < η.period := by omega
  have hqZ : (q : ℤ) = η.period := Int.toNat_of_nonneg hq₀.le
  have hqg : g ∣ q := Int.natCast_dvd_natCast.mp (hqZ.symm ▸ Int.gcd_dvd_right _ _)
  have hqEq : m * g = q := Nat.div_mul_cancel hqg
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro he
    have hq' : q = 0 := by rw [← hqEq, he, zero_mul]
    have h := hqZ
    rw [hq', Nat.cast_zero] at h
    omega
  have hspanZ : (SkewGluing.span η.E : ℤ) = η.period := by
    have h := hη.1.1.span_eq
    change (SkewGluing.span η.E : ℤ) = η.period + η.widthZ at h
    rw [hη.width_zero, add_zero] at h
    exact h
  have hspan : SkewGluing.span η.E = q := by exact_mod_cast (hspanZ.trans hqZ.symm)
  obtain ⟨S, T, hph⟩ := hω.exists_phases
  obtain ⟨R, C⟩ := actual_wide_word_reads hω hη.1 hA hq hE
    (show η.HasPhases 0 0 from Or.inl ⟨hη.2, rfl, rfl⟩) hph
  rw [hη.case_a] at R C
  change WideWordRead ω.period η.period ω.widthZ (Xw ω.E) (Xw η.E)
    {0} (holesB ω.case S T) at R
  change WideWordRead ω.period η.period ω.widthZ (Yw ω.E) (Yw η.E)
    {0} (holesA ω.case S T) at C
  have bounds (k : ℕ) (hk : k < q) : 0 ≤ (k : ℤ) ∧ (k : ℤ) < η.period := by
    refine ⟨Int.natCast_nonneg _, ?_⟩
    rw [← hqZ]
    exact_mod_cast hk
  have bounded (k : ℕ) (hk : k < q) : (k : ℤ) < SkewGluing.span η.E :=
    (bounds k hk).2.trans_eq hspanZ.symm
  have class_weak {full native : ℤ → ℤ} {J : Finset ℤ}
      (h : WideWordRead ω.period η.period ω.widthZ full native {0} J) (hJ : J.card ≤ 2)
      (x y : ℕ) (hx : x < q) (hy : y < q) (hxy : x % g = y % g)
      (hn : x % g ≠ 0) : native (x : ℤ) = native (y : ℤ) := by
    refine h.const_weak hp.le hq₀ (Or.inr ⟨hJ, hw⟩) (bounds x hx) (bounds y hy) ?_ ?_
    · change (x : ℤ) % (g : ℤ) = (y : ℤ) % (g : ℤ)
      rw [← Int.natCast_mod, ← Int.natCast_mod, hxy]
    · intro z hz
      obtain rfl := Finset.mem_singleton.mp hz
      change (0 : ℤ) % (g : ℤ) ≠ (x : ℤ) % (g : ℤ)
      rw [Int.zero_emod, ← Int.natCast_mod]
      exact fun he => hn (by exact_mod_cast he.symm)
  have class_strong {full native : ℤ → ℤ} {J : Finset ℤ}
      (h : WideWordRead ω.period η.period ω.widthZ full native {0} J) (hJ : J.card ≤ 1)
      (j : ℕ) (hj₀ : 1 ≤ j) (hj₁ : j < m) :
      native ((j * g : ℕ) : ℤ) = native (g : ℤ) := by
    have hx : j * g < q := by
      have hh := Nat.mul_lt_mul_of_pos_right hj₁ hg
      rwa [hqEq] at hh
    have hx₀ : 0 < j * g := Nat.mul_pos (by omega) hg
    refine native_cycle_const_off_at_most_one_port native (p := ω.period) (H := {0})
      hq₀ (bounds _ hx) (bounds _ hglt) ?_ ?_ ?_ ?_ ?_
    · change ((j * g : ℕ) : ℤ) % (g : ℤ) = (g : ℤ) % (g : ℤ)
      rw [← Int.natCast_mod, ← Int.natCast_mod]
      simp
    · simpa only [Finset.mem_singleton] using (show ((j * g : ℕ) : ℤ) ≠ 0 by exact_mod_cast hx₀.ne')
    · simpa only [Finset.mem_singleton] using (show (g : ℤ) ≠ 0 by exact_mod_cast hg.ne')
    · intro a b _ _ ha hb _ _
      exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
    · intro z hz₀ hz₁ hz ht
      exact h.edge_strong hp.le hq₀ (r := 1) hJ (by exact_mod_cast hw) ⟨hz₀, hz₁⟩ hz ht
  let X (k : ℕ) := FoldSupplied.completedB η.E 0 k
  let Y (k : ℕ) := FoldSupplied.completedA η.E 0 k
  have readX (lam : ℤ) (k : ℕ) (hk₀ : 0 < k) (hk : k < q) :
      FoldSupplied.completedB η.E lam k = Xw η.E (k : ℤ) := by
    rw [Xw_of_mem (by exact_mod_cast hk₀) (bounded k hk)]
    simp only [FoldSupplied.completedB, hk₀.ne', ite_false]
  have readY (lam : ℤ) (k : ℕ) (hk₀ : 0 < k) (hk : k < q) :
      FoldSupplied.completedA η.E lam k = Yw η.E (k : ℤ) := by
    rw [Yw_of_mem (by exact_mod_cast hk₀) (bounded k hk)]
    simp only [FoldSupplied.completedA, hk₀.ne', ite_false]
  have hcard := upper_contact_card_le_two ω.case S T
  have hX (x y : ℕ) (hx : x < q) (hy : y < q) (hxy : x % g = y % g) (hn : x % g ≠ 0) :
      ∀ lam, FoldSupplied.completedB η.E lam x = FoldSupplied.completedB η.E lam y := by
    intro lam
    have hx₀ : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hy₀ : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hxy; exact hn hxy)
    rw [readX lam x hx₀ hx, readX lam y hy₀ hy]
    exact class_weak R hcard.1 x y hx hy hxy hn
  have hY (x y : ℕ) (hx : x < q) (hy : y < q) (hxy : x % g = y % g) (hn : x % g ≠ 0) :
      ∀ lam, FoldSupplied.completedA η.E lam x = FoldSupplied.completedA η.E lam y := by
    intro lam
    have hx₀ : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hy₀ : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hxy; exact hn hxy)
    rw [readY lam x hx₀ hx, readY lam y hy₀ hy]
    exact class_weak C hcard.2 x y hx hy hxy hn
  have hXblock (j i : ℕ) (hj : j < m) (hi₀ : 1 ≤ i) (hi : i < g) :
      X (j * g + i) = X i := by
    have hlt := block_position_lt hj hi
    rw [hqEq] at hlt
    have hmod : (j * g + i) % g = i := by rw [Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hi]
    exact hX _ _ hlt (by omega) (hmod.trans (Nat.mod_eq_of_lt hi).symm)
      (by rw [hmod]; omega) 0
  have hYblock (j i : ℕ) (hj : j < m) (hi₀ : 1 ≤ i) (hi : i < g) :
      Y (j * g + i) = Y i := by
    have hlt := block_position_lt hj hi
    rw [hqEq] at hlt
    have hmod : (j * g + i) % g = i := by rw [Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hi]
    exact hY _ _ hlt (by omega) (hmod.trans (Nat.mod_eq_of_lt hi).symm)
      (by rw [hmod]; omega) 0
  have B := hη.1.1.1
  have hXbit (k : ℕ) (hk : k < m * g) : X k = 0 ∨ X k = 1 := by
    rw [hqEq] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · exact Or.inl rfl
    rw [show X k = Xw η.E (k : ℤ) from readX 0 k hk₀ hk]
    exact Xw_bit B (Int.natCast_nonneg _) (bounded k hk).le
  have hYbit (k : ℕ) (hk : k < m * g) : Y k = 0 ∨ Y k = 1 := by
    rw [hqEq] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · exact Or.inl rfl
    rw [show Y k = Yw η.E (k : ℤ) from readY 0 k hk₀ hk]
    exact Yw_bit B (Int.natCast_nonneg _) (bounded k hk).le
  have hYsum : ∑ k ∈ Finset.range (m * g), (Y k - X k) = 0 := by
    rw [hqEq, ← hspan]
    exact completed_difference_total B
  have hXsum : ∑ k ∈ Finset.range (m * g), (X k - Y k) = 0 := by
    rw [Finset.sum_sub_distrib] at hYsum ⊢
    omega
  have hcontacts : (holesB ω.case S T).card ≤ 1 ∨ (holesA ω.case S T).card ≤ 1 := by
    cases ω.case <;> simp [holesA, holesB]
  obtain ⟨lam, hlam, hXlam, hYlam⟩ : ∃ lam : ℤ, (lam = 0 ∨ lam = 1) ∧
      (∀ j, 1 ≤ j → j < m → X (j * g) = lam) ∧ (∀ j, 1 ≤ j → j < m → Y (j * g) = lam) := by
    have hgM : g < m * g := by rwa [hqEq]
    have hproper (j : ℕ) (hj : j < m) : j * g < q := by
      have hh := Nat.mul_lt_mul_of_pos_right hj hg
      rwa [hqEq] at hh
    rcases hcontacts with hR | hC
    · have hf (j : ℕ) (hj₀ : 1 ≤ j) (hj : j < m) : X (j * g) = X g := by
        change FoldSupplied.completedB η.E 0 (j * g) = FoldSupplied.completedB η.E 0 g
        rw [readX 0 _ (Nat.mul_pos (by omega) hg) (hproper j hj), readX 0 g hg hglt]
        exact class_strong R hR j hj₀ hj
      exact ⟨X g, hXbit g hgM, hf,
        joining_bits_of_balanced_ranks (f := X) (h := Y) hg hm rfl rfl (hXbit g hgM)
          hYbit hf hXblock hYblock hXsum⟩
    · have hf (j : ℕ) (hj₀ : 1 ≤ j) (hj : j < m) : Y (j * g) = Y g := by
        change FoldSupplied.completedA η.E 0 (j * g) = FoldSupplied.completedA η.E 0 g
        rw [readY 0 _ (Nat.mul_pos (by omega) hg) (hproper j hj), readY 0 g hg hglt]
        exact class_strong C hC j hj₀ hj
      exact ⟨Y g, hYbit g hgM,
        joining_bits_of_balanced_ranks (f := Y) (h := X) hg hm rfl rfl (hYbit g hgM)
          hXbit hf hYblock hXblock hYsum,
        hf⟩
  have period_data {f : ℕ → ℤ} {F : ℤ → ℕ → ℤ} (hf : F lam 0 = lam)
      (hread : ∀ k, 0 < k → k < q → F lam k = f k)
      (hjoining : ∀ j, 1 ≤ j → j < m → f (j * g) = lam)
      (hoff : ∀ x y, x < q → y < q → x % g = y % g → x % g ≠ 0 → F lam x = F lam y) :
      ∀ k, g ≤ k → k < q → F lam k = F lam (k - g) := by
    refine period_of_completed_zero_class (F lam) hf ?_ hoff
    intro k hk hkq hkmod
    have he : k / g * g = k := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hkmod)
    have hj₀ : 1 ≤ k / g := by
      by_contra! h
      have hz : k / g = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
      rw [hz, zero_mul] at he
      omega
    have hj : k / g < m := (Nat.div_lt_iff_lt_mul hg).mpr (by rwa [hqEq])
    rw [hread k hk hkq, ← he]
    exact hjoining (k / g) hj₀ hj
  have hAP := period_data (f := Y) (F := FoldSupplied.completedA η.E) rfl
    (fun k hk hkq => (readY lam k hk hkq).trans (readY 0 k hk hkq).symm) hYlam
    (fun x y hx hy hxy hn => hY x y hx hy hxy hn lam)
  have hBP := period_data (f := X) (F := FoldSupplied.completedB η.E) rfl
    (fun k hk hkq => (readX lam k hk hkq).trans (readX 0 k hk hkq).symm) hXlam
    (fun x y hx hy hxy hn => hX x y hx hy hxy hn lam)
  obtain ⟨κ, hκ, hκE, hper, _, hW, _, _, _, _⟩ :=
    FoldSupplied.empty_fold B hg₂ hglt hqg hspan hlam hAP hBP
  exact ⟨κ, hκ, hκE, hper, hW⟩

/-- The actual EMPTY gcd fold contradicts the original source minimum after
both aligned reassociations, also for a mixed original mark. -/
theorem actual_empty_wide_source_exit {F : Diagram} {χ ψ : Chart}
    (hχ : χ.IsSourceMinimal F) (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf χ.ω.E)
    (hq : 2 ≤ ψ.period) (hW : ψ.ω.W = ∅) (hw : 2 * ψ.period - 1 ≤ χ.ω.widthZ)
    (hnd : ¬ ψ.period.toNat ∣ χ.period.toNat) (hg₂ : 2 ≤ Int.gcd χ.period ψ.period) : False := by
  have hwp : 0 < χ.ω.widthZ := by omega
  have hω := hχ.1.2.2.2
  have hω' : χ.ω.IsLegalNonempty := by
    refine ⟨hω, Finset.nonempty_iff_ne_empty.mpr ?_⟩
    intro he
    exact (ne_of_gt hwp) ((show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero)
  let g := Int.gcd χ.period ψ.period
  have hgq : (g : ℤ) ∣ ψ.period := Int.gcd_dvd_right _ _
  have hgp : (g : ℤ) ∣ χ.period := Int.gcd_dvd_left _ _
  have hqDiv : g ∣ ψ.period.toNat := Int.natCast_dvd_natCast.mp (hψ.period_toNat.symm ▸ hgq)
  have hpDiv : g ∣ χ.period.toNat := Int.natCast_dvd_natCast.mp (hχ.1.period_toNat.symm ▸ hgp)
  have hglt : g < ψ.period.toNat := by
    apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqDiv)
    intro he
    exact hnd (he ▸ hpDiv)
  obtain ⟨v, hv⟩ := hψE
  have hv' : χ.ω.E = SkewGluing.translate v (ψ.ω.compose ψ.D) := hv
  obtain ⟨κ, hκ, hκE, hper, _⟩ :=
    actual_empty_wide_fold hω' ⟨hψ.2.2.2, hW⟩ hψ.1 hq hv' hw hg₂ hglt
  exact common_divisor_fold_contradicts_source_minimum hχ hψ ⟨v, hv⟩ hκ hκE
    (by rw [hper]; exact hgq) (by rw [hper]; exact hgp)

end SkewRestorationBash
