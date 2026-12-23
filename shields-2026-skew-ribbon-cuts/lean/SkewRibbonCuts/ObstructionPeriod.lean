/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.InsertionCount
import SkewRibbonCuts.ShortTest
import SkewRibbonCuts.ObstructionWord

/-!
# The differences `X_i - Y_i` vary in some column

Formalizes `shields-2026-skew-ribbon-cuts.tex`, the first part of the proof of
`prop:obstruction`.

At the first birth `t` at which the endpoint windows differ, the differences `X_i - Y_i = F_i -
F_{dt+i}` cannot be constant in every column of the window.  A nonzero constant `c` in a column
gives (i) `2 t ≥ n` (the column would change twice in one direction), (ii) with the first switch `s`
of the samples (`s < n/2 ≤ t`) and its partial period `s`, `n - t < s`; then every switch and its
complement precede `t`, so the internal words have a cyclic period dividing the gcd of the
switches; (iii) the least cyclic period `L` satisfies `n - t < L` (a full period in a window has
equal column sums), every birth `v < n - L` is a multiple of `L`, so `L ∣ D(P, Q)` by `cor:short-test` and
`L` divides both `n` and `t`, contradicting `0 < n - t < L`.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- The sum of a function with the partial period `p` over `p` consecutive points does not depend
on the start. -/
lemma sum_shift_period {g : ℕ → ℤ} {n p : ℕ} (hper : ∀ x, x + p < n → g (x + p) = g x) :
    ∀ t, t + p ≤ n → ∑ b ∈ range p, g (t + b) = ∑ b ∈ range p, g b := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have e1 : ∑ b ∈ range (p + 1), g (t + b) = ∑ b ∈ range p, g (t + b) + g (t + p) :=
      Finset.sum_range_succ _ _
    have e2 : ∑ b ∈ range (p + 1), g (t + b) = ∑ b ∈ range p, g (t + (b + 1)) + g t :=
      Finset.sum_range_succ' (fun b => g (t + b)) p
    have e3 : g (t + p) = g t := hper t (by omega)
    have e4 : ∑ b ∈ range p, g (t + 1 + b) = ∑ b ∈ range p, g (t + (b + 1)) :=
      Finset.sum_congr rfl fun b _ => by congr 1; omega
    rw [e4]
    omega

/-- `prop:obstruction`, first part: the differences `X_i - Y_i` are not constant in every column. -/
theorem not_column_const {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) {t : ℕ}
    (ht : FirstDiffBirth d n F H t)
    (hconst : ∀ i i', 0 < i → i < d * (n - t) → 0 < i' → i' < d * (n - t) → ¬ d ∣ i →
      i % d = i' % d → bit F i - bit F (d * t + i) = bit F i' - bit F (d * t + i')) : False := by
  classical
  have hd := h.hd
  have hn := h.hn
  have hpos := h.pos
  have hP := sampleCuts_isCutSet d n F
  have hQ := sampleCuts_isCutSet d n H
  obtain ⟨hmem, ⟨b0, hb0, hbne⟩, hfirst⟩ := ht
  have htb := births_subset hmem
  -- a column with a nonzero difference
  obtain ⟨r, hr0, hrd, hkne⟩ : ∃ r, 0 < r ∧ r < d ∧
      ¬ (d * b0 + r ∈ F ↔ d * (b0 + t) + r ∈ F) := by
    by_contra hcon
    push Not at hcon
    apply hbne
    refine (internalWord_eq_iff d F b0 (b0 + t)).2 fun k hk => ?_
    have := hcon (k + 1) (Nat.succ_pos k) hk
    simpa [Nat.add_assoc] using this
  have hi0 : d * b0 + r < d * (n - t) := by
    calc d * b0 + r < d * b0 + d := by omega
      _ = d * (b0 + 1) := by ring
      _ ≤ d * (n - t) := Nat.mul_le_mul_left _ hb0
  set c := bit F (d * b0 + r) - bit F (d * t + (d * b0 + r)) with hc
  have hcne : c ≠ 0 := by
    intro h0
    apply hkne
    have e : d * (b0 + t) + r = d * t + (d * b0 + r) := by ring
    rw [e]
    exact iff_of_bit_eq F (by omega)
  have hcol : ∀ i, 0 < i → i < d * (n - t) → i % d = r →
      bit F i - bit F (d * t + i) = c := by
    intro i hi him hir
    have hnd : ¬ d ∣ i := fun hd' => by
      have := Nat.mod_eq_zero_of_dvd hd'
      omega
    refine hconst i (d * b0 + r) hi him (by omega) hi0 hnd ?_
    rw [hir, Nat.mul_add_mod]
    exact (Nat.mod_eq_of_lt hrd).symm
  -- columns sums over a full period
  have hcolsum : ∀ p, 0 < p → p ≤ n - t →
      (∀ x, x + p < n → (d * (x + p) + r ∈ F ↔ d * x + r ∈ F)) → False := by
    intro p hp hpt hper
    have hg := sum_shift_period (g := fun x => bit F (d * x + r)) (n := n) (p := p)
      (fun x hx => bit_congr F (hper x hx)) t (by omega)
    have hterm : ∀ b ∈ range p, bit F (d * b + r) - bit F (d * (t + b) + r) = c := by
      intro b hb
      have hb' := Finset.mem_range.1 hb
      have := hcol (d * b + r) (by omega) (by
        calc d * b + r < d * b + d := by omega
          _ = d * (b + 1) := by ring
          _ ≤ d * (n - t) := Nat.mul_le_mul_left _ (by omega))
        (by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hrd)
      rw [← this]
      congr 2
      ring
    have hsum : ∑ b ∈ range p, (bit F (d * b + r) - bit F (d * (t + b) + r)) = p * c := by
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [Finset.sum_sub_distrib] at hsum
    rw [hg] at hsum
    have : (p : ℤ) * c = 0 := by rw [← hsum]; ring
    rcases mul_eq_zero.1 this with h0 | h0
    · omega
    · exact hcne h0
  -- (i) `2 t ≥ n`
  have h2t : n ≤ 2 * t := by
    by_contra h2
    have hlt : r + d * t < d * (n - t) := by
      calc r + d * t < d + d * t := by omega
        _ = d * (t + 1) := by ring
        _ ≤ d * (n - t) := Nat.mul_le_mul_left _ (by omega)
    have h1 := hcol r hr0 (by
      calc r < d * 1 := by omega
        _ ≤ d * (n - t) := Nat.mul_le_mul_left _ (by omega)) (Nat.mod_eq_of_lt hrd)
    have h2 := hcol (r + d * t) (by omega) hlt (by
      rw [Nat.add_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hrd)
    rw [Nat.add_comm (d * t) r] at h1
    rcases bit_cases F r with a | a <;> rcases bit_cases F (r + d * t) with b | b <;>
      rcases bit_cases F (d * t + (r + d * t)) with e | e <;> omega
  -- the switches of the samples
  have hPQ : sampleCuts d n F ≠ sampleCuts d n H := by
    intro h0
    rw [h0, births_self] at hmem
    simp at hmem
  set S : Finset ℕ := (Finset.Ioo 0 n).filter
    (fun x => ¬ (x ∈ sampleCuts d n F ↔ x ∈ sampleCuts d n H)) with hS
  have hmemS : ∀ x, x ∈ S ↔ 0 < x ∧ x < n ∧ ¬ (x ∈ sampleCuts d n F ↔ x ∈ sampleCuts d n H) := by
    intro x
    simp only [hS, Finset.mem_filter, Finset.mem_Ioo]
    tauto
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hPQ
    ext x
    by_cases hx : 0 < x ∧ x < n
    · have : x ∉ S := by rw [hemp]; simp
      rw [hmemS] at this
      push Not at this
      exact this hx.1 hx.2
    · constructor
      · intro hx'; exact absurd (Finset.mem_Ioo.1 (hP hx')) hx
      · intro hx'; exact absurd (Finset.mem_Ioo.1 (hQ hx')) hx
  have hcompl : ∀ x ∈ S, n - x ∈ S := by
    intro x hx
    obtain ⟨h0, h1, h2⟩ := (hmemS x).1 hx
    exact (hmemS _).2 ⟨by omega, by omega, switch_compl hpos.hP hpos.hQ hpos.hG h0 h1 h2⟩
  set s := S.min' hSne with hs
  have hsS : s ∈ S := Finset.min'_mem S hSne
  have hsmin : ∀ x ∈ S, s ≤ x := fun x hx => Finset.min'_le S x hx
  obtain ⟨hs0, hsn, hsw⟩ := (hmemS s).1 hsS
  have hs2 : 2 * s < n := by
    have h1 := hsmin _ (hcompl s hsS)
    by_contra hcon
    have : 2 * s = n := by omega
    exact hsw (mid_eq hpos.hP hpos.hQ hpos.hG hs0 this)
  have hst : s < t := by omega
  -- partial periods of the internal words at the switches below `t`
  have hLin : ∀ x ∈ S, x < t → LinPer (internalWord d F) n x := by
    intro x hx hxt
    obtain ⟨h0, h1, h2⟩ := (hmemS x).1 hx
    have hr' := switch_reach (P := sampleCuts d n F) (Q := sampleCuts d n H) h0 h2
    have hBs : ∀ e ∈ births (sampleCuts d n F) (sampleCuts d n H) x,
        ∀ b < n - e, internalWord d F b = internalWord d F (b + e) := by
      intro e he
      have hes := births_subset he
      exact hfirst e (births_mono (by omega) he) (by omega)
    have hw := windowFam_of_reach_lt hBs hr'
    intro y hy
    have := hw y (by omega)
    rw [Nat.zero_add] at this
    rw [Nat.add_comm y x]
    exact this.symm
  have hper_of : ∀ p, LinPer (internalWord d F) n p →
      ∀ x, x + p < n → (d * (x + p) + r ∈ F ↔ d * x + r ∈ F) := by
    intro p hp x hx
    have := (internalWord_eq_iff d F (x + p) x).1 (hp x hx) (r - 1) (by omega)
    have e1 : d * (x + p) + (r - 1) + 1 = d * (x + p) + r := by omega
    have e2 : d * x + (r - 1) + 1 = d * x + r := by omega
    rw [e1, e2] at this
    exact this
  -- (ii) `n - s < t`
  have hnst : n - s < t := by
    by_contra hcon
    exact hcolsum s hs0 (by omega) (hper_of s (hLin s hsS hst))
  -- every switch is a cyclic period
  have hcyc : ∀ x ∈ S, CycInv (internalWord d F) n x := by
    intro x hx
    obtain ⟨h0, h1, -⟩ := (hmemS x).1 hx
    have hx1 := hsmin x hx
    have hx2 := hsmin _ (hcompl x hx)
    exact wcyc_of_linPer_pair h1 (hLin x hx (by omega)) (by
      have := hLin (n - x) (hcompl x hx) (by omega)
      exact this)
  have hG := wcyc_finset_gcd hn S hcyc
  obtain ⟨L, hL0, hLn, hLc, hLmin⟩ := exists_least_cyc (Z := internalWord d F) hn
  have hLG : L ∣ S.gcd id := hLmin _ hG
  have hLs : L ∣ s := hLG.trans (Finset.gcd_dvd (f := id) hsS)
  have hLlt : L < n := lt_of_le_of_lt (Nat.le_of_dvd hs0 hLs) hsn
  have hLdvdn : L ∣ n := hLmin n wcyc_self
  -- (iii) `n - t < L`
  have hnt : n - t < L := by
    by_contra hcon
    exact hcolsum L hL0 (by omega) (hper_of L (wcyc_linPer hLc))
  -- every birth below `n - L` is a multiple of `L`
  have hbirths : ∀ v ∈ births (sampleCuts d n F) (sampleCuts d n H) (n - 1), v < n - L → L ∣ v := by
    intro v hv hvL
    refine dvd_of_linPer hL0 hLdvdn hn hLc (fun p hp hc => Nat.le_of_dvd hp (hLmin p hc)) ?_
      (by omega)
    intro y hy
    exact (hfirst v hv (by omega) y (by omega)).symm
  have hLD := dvd_D_of_dvd_births hn hpos.hP hpos.hQ hpos.hG hL0 hLdvdn hLlt hbirths
  have hLt := dvd_birth_of_dvd_D hn hpos.hP hpos.hQ hpos.hG hLD t hmem
  have hLnt : L ∣ n - t := Nat.dvd_sub hLdvdn hLt
  have := Nat.le_of_dvd (by omega) hLnt
  omega

end SkewRibbonCuts
