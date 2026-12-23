-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreDCross.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreDCross.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreDCross.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreDOrdinary
import SkewGluing.MixedPairs

/-!
# The core of a case-(d) composite, free slot bits `(1, 1)`: a case-(c) chart

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), for a starting mark of case (d) with phases `t < s` when both
generic southeast bits at the slots are one.  Core deletion then moves both free northwest bits to
the southeast boundary, complemented, so the core is coded as case (c).

* `mixFold_ht_rotate`: the heights of a rotated connected diagram are the heights read backward;
* `height_window_d`: across one period starting at a positive multiple of `p`, the height of the
  composite moves by `A_{mp+t} + A_{mp+s} - 1`;
* `core_mixFold_d11`: the rotated core carries case-(d) word data with exceptional classes
  `w - s < w - t`;
* `core_chart_d11_full`: the core has a proper legal case-(c) chart with the period and width of
  `ω`, inner the core of `E` and outer `D`, each up to translation.

**Differs from the paper's route.**  The paper reads the case-(c) coding table of the core
directly; here the rotated core is shown to carry case-(d) word data, and the chart is rotated
back.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner MarkedInnerFacts

/-- The heights of a rotated connected diagram are its heights read backward. -/
theorem mixFold_ht_rotate {X : Diagram} (hX : IsConnectedSkew X) {n : ℕ} (hn : n < span X) :
    mixFold_ht (wordA (rotate X)) (wordB (rotate X)) n =
      mixFold_ht (wordA X) (wordB X) (span X - 1 - n) := by
  have hR := isConnectedSkew_rotate hX
  rw [mixFold_ht_eq_height hR (by rw [span_rotate]; exact hn), mixFold_ht_eq_height hX (by omega)]
  have hsp := span_eq_of_isConnectedSkew hX
  unfold height
  rw [minContent_rotate hX.2.1]
  have e1 : -maxContent X + (n : ℤ) = -(maxContent X - n) := by ring
  have e2 : minContent X + ((span X - 1 - n : ℕ) : ℤ) = maxContent X - n := by
    have : n + 1 ≤ span X := hn
    push_cast [Nat.cast_sub this, Nat.cast_sub (by omega : 1 ≤ span X)]
    omega
  rw [e1, e2, diagLo_rotate, diagHi_rotate, neg_neg]
  ring

variable {ω : MarkedInner} {D : Diagram}

/-- Across one period starting at a positive multiple of `p`, the height of a case-(d) composite
moves by `A_{mp+t} + A_{mp+s} - 1`. -/
theorem height_window_d (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) {m : ℕ} (hm1 : 1 ≤ m)
    (hm2 : m < span D) :
    heightWord (ordFold_wA (ω.compose D)) (ordFold_wB (ω.compose D))
        ((m + 1) * ω.period.toNat - 1) =
      heightWord (ordFold_wA (ω.compose D)) (ordFold_wB (ω.compose D)) (m * ω.period.toNat - 1) +
        (wordA (ω.compose D) ((m * ω.period.toNat + t.toNat : ℕ) : ℤ) +
          wordA (ω.compose D) ((m * ω.period.toNat + s.toNat : ℕ) : ℤ) - 1) := by
  set F := ω.compose D with hF
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hlt := hl.phases_lt (Or.inr hcd) hph
  have hpc := hl.1.period_toNat_cast
  have hwp := hl.width_lt_period
  have hp : 0 < ω.period.toNat := by have := hl.1.period_pos; omega
  set p := ω.period.toNat with hpdef
  have hsum := sum_g_window hl hD hD2
  obtain ⟨gAt, gAs⟩ := gA_slot_d hl hD hD2 hcd hph hp
  rw [← hF] at gAt gAs hsum
  have hmp : 1 ≤ m * p := by have := Nat.mul_le_mul_right p hm1; omega
  have e : (m + 1) * p - 1 = (m * p - 1) + p := by rw [Nat.add_mul, one_mul]; omega
  rw [e]
  unfold heightWord
  rw [Finset.sum_range_add]
  have hterm : ∀ i ∈ Finset.range p,
      ordFold_wA F (m * p - 1 + i + 1) - ordFold_wB F (m * p - 1 + i + 1) =
        (gA F i - gB F i) + (if i = t.toNat then wordA F ((m * p + t.toNat : ℕ) : ℤ) - 1 else 0) +
          (if i = s.toNat then wordA F ((m * p + s.toNat : ℕ) : ℤ) - 1 else 0) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have ei : m * p - 1 + i + 1 = m * p + i := by omega
    simp only [ordFold_wA, ordFold_wB]
    rw [ei]
    obtain ⟨b1, b2, b3⟩ := slot_bounds hl hD hm1 hm2 hi'
    have hB := wordB_gen_d hl hD hD2 hcd hph b1 b2
    rw [b3] at hB
    rw [hB]
    by_cases hit : i = t.toNat
    · subst hit
      simp only [ite_true, show t.toNat ≠ s.toNat by omega, ite_false, gAt]
      ring
    · by_cases his : i = s.toNat
      · subst his
        simp only [hit, ite_true, ite_false, gAs]
        ring
      · have hA := wordA_gen_d hl hD hD2 hcd hph b1 b2 (by rw [b3]; exact hit)
          (by rw [b3]; exact his)
        rw [b3] at hA
        rw [hA]
        simp only [hit, his, ite_false]
        ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
    show t.toNat < p by omega, show s.toNat < p by omega, ite_true]
  rw [hsum]
  ring

/-- **`lem:marked-core`, case (d), free slot bits `(1, 1)`: word data.**  When both generic
southeast bits at the slots are one, the rotated core carries the word data of a case-(d) root with
exceptional classes `w - s < w - t`. -/
theorem core_mixFold_d11 (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    (hBt : gB (ω.compose D) t.toNat = 1) (hBs : gB (ω.compose D) s.toNat = 1) :
    MixFoldFold (wordA (rotate (coreDiagram (ω.compose D))))
      (wordB (rotate (coreDiagram (ω.compose D))))
      (span (rotate (coreDiagram (ω.compose D)))) ω.period.toNat (span D) ω.width
      (ω.widthZ - s) (ω.widthZ - t) := by
  set F := ω.compose D with hF
  have hP : IsConnectedSkew F := hl.1.isConnectedSkew_compose hD
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hlt := hl.phases_lt (Or.inr hcd) hph
  have hpc := hl.1.period_toNat_cast
  have hw1 := hl.width_pos
  have hwp := hl.width_lt_period
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hp : 0 < ω.period.toNat := by omega
  have hN := hl.span_compose_nat hD
  have hwd := ordFold_wordData_wA_wB hP
  have hph' := hl.parent_heights hD hD2
  obtain ⟨gAt, gAs⟩ := gA_slot_d hl hD hD2 hcd hph hp
  rw [← hF] at gAt gAs
  obtain ⟨cap1, cap2, cap3, cap4, cap5, cap6⟩ := hl.caps_d hD hcd hph
  have hBgen : ∀ x : ℕ, 1 ≤ x → x < span F → wordB F (x : ℤ) = gB F (x % ω.period.toNat) :=
    fun x h1 h2 => wordB_gen_d hl hD hD2 hcd hph h1 h2
  have hAgen : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ t.toNat →
      x % ω.period.toNat ≠ s.toNat → wordA F (x : ℤ) = gA F (x % ω.period.toNat) :=
    fun x h1 h2 h3 h4 => wordA_gen_d hl hD hD2 hcd hph h1 h2 h3 h4
  have hwin := fun m (h1 : 1 ≤ m) (h2 : m < span D) => height_window_d hl hD hD2 hcd hph h1 h2
  have hwAB : s.toNat < ω.width → wordA F (ω.width : ℤ) = 0 ∧ wordB F (ω.width : ℤ) = 1 :=
    fun h => wordAB_w_d hl hD hD2 hcd hph h
  have ht1' : 1 ≤ t := by
    by_contra hc
    have : t.toNat = 0 := by omega
    rw [this] at hBt; simp [gB] at hBt
  obtain ⟨τ, rfl⟩ : ∃ τ : ℕ, t = τ := ⟨t.toNat, by omega⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : ℕ, s = σ := ⟨s.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hBt hBs gAt gAs hAgen hwin hwAB
  have hτσ : τ < σ := by exact_mod_cast hlt
  have hτ1 : 1 ≤ τ := by exact_mod_cast ht1'
  have hσw : σ ≤ ω.width := by omega
  set p := ω.period.toNat with hpdef
  set M := span D with hMdef
  set N := span F with hNdef
  have hMp : 2 * p ≤ M * p := Nat.mul_le_mul_right _ hD2
  have hbitA : ∀ k : ℕ, 1 ≤ k → k < N → wordA F (k : ℤ) = 0 ∨ wordA F (k : ℤ) = 1 :=
    fun k h1 h2 => (hwd.bits k h1 h2).1
  have hbitB : ∀ k : ℕ, 1 ≤ k → k < N → wordB F (k : ℤ) = 0 ∨ wordB F (k : ℤ) = 1 :=
    fun k h1 h2 => (hwd.bits k h1 h2).2
  have hgAbit : ∀ a : ℕ, a < p → gA F a = 0 ∨ gA F a = 1 := by
    intro a ha
    unfold gA
    by_cases h0 : a = 0
    · simp [h0]
    · simp only [h0, if_false]; exact hbitA a (by omega) (by omega)
  have hmodlt : ∀ x : ℕ, x % p < p := fun x => Nat.mod_lt _ hp
  set X := coreDiagram F with hX
  have hXc : IsConnectedSkew X := coreDiagram_isConnectedSkew hP
  have hXsp : span X = N := span_coreDiagram hP
  -- the rotated core words
  have hRA : ∀ x : ℕ, 1 ≤ x → x < N → wordA (rotate X) (x : ℤ) = coreB F (N - x) := by
    intro x h1 h2
    rw [wordA_rotate hXc, hXsp, show (N : ℤ) - (x : ℤ) = ((N - x : ℕ) : ℤ) by omega,
      wordB_coreDiagram hP (by omega) (by omega)]
  have hRB : ∀ x : ℕ, 1 ≤ x → x < N → wordB (rotate X) (x : ℤ) = coreA F (N - x) := by
    intro x h1 h2
    rw [wordB_rotate hXc, hXsp, show (N : ℤ) - (x : ℤ) = ((N - x : ℕ) : ℤ) by omega,
      wordA_coreDiagram hP (by omega) (by omega)]
  -- the core bits by residue
  have hcA : ∀ y : ℕ, 1 ≤ y → y < N → coreA F y = max (gA F (y % p) - gB F (y % p)) 0 := by
    intro y h1 h2
    show max (wordA F (y : ℤ) - wordB F (y : ℤ)) 0 = _
    rw [hBgen y h1 h2]
    by_cases hh : y % p = τ ∨ y % p = σ
    · have hg : gB F (y % p) = 1 ∧ gA F (y % p) = 1 := by
        rcases hh with h | h <;> rw [h] <;> exact ⟨by assumption, by assumption⟩
      have ha := hbitA y h1 h2
      rw [hg.1, hg.2]; omega
    · push Not at hh
      rw [hAgen y h1 h2 hh.1 hh.2]
  have hcBs : ∀ y : ℕ, 1 ≤ y → y < N → (y % p = τ ∨ y % p = σ) → coreB F y = 1 - wordA F (y : ℤ) := by
    intro y h1 h2 hh
    show max (wordB F (y : ℤ) - wordA F (y : ℤ)) 0 = _
    rw [hBgen y h1 h2]
    have hg : gB F (y % p) = 1 := by rcases hh with h | h <;> rw [h] <;> assumption
    have ha := hbitA y h1 h2
    rw [hg]; omega
  have hcBg : ∀ y : ℕ, 1 ≤ y → y < N → y % p ≠ τ → y % p ≠ σ →
      coreB F y = max (gB F (y % p) - gA F (y % p)) 0 := by
    intro y h1 h2 h3 h4
    show max (wordB F (y : ℤ) - wordA F (y : ℤ)) 0 = _
    rw [hBgen y h1 h2, hAgen y h1 h2 h3 h4]
  have hres : ∀ y : ℕ, y < p → ∀ j : ℕ, (j * p + y) % p = y :=
    fun y hy j => by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  -- residues of complementary positions
  have hflip : ∀ x : ℕ, x ≤ N → ∀ c : ℕ, c ≤ ω.width → (N - x) % p = c → x % p = ω.width - c := by
    intro x hx c hc h
    set y := N - x with hy
    have hdm := Nat.div_add_mod y p
    have hq : y / p ≤ M := by
      have : y / p < M + 1 := by
        rw [Nat.div_lt_iff_lt_mul hp]
        rw [Nat.add_mul, one_mul]; omega
      omega
    have hsub : (M - y / p) * p = M * p - y / p * p := Nat.sub_mul _ _ _
    have hle : y / p * p ≤ M * p := Nat.mul_le_mul_right _ hq
    have hcomm : p * (y / p) = y / p * p := Nat.mul_comm _ _
    have hx' : x = (M - y / p) * p + (ω.width - c) := by omega
    rw [hx', hres _ (by omega)]
  have hRpos : ∀ x : ℕ, 1 ≤ x → x < N → 1 ≤ N - x ∧ N - x < N := fun x h1 h2 => ⟨by omega, by omega⟩
  have hspR : span (rotate X) = N := by rw [span_rotate, hXsp]
  have hHR : ∀ n : ℕ, n < N → mixFold_ht (wordA (rotate X)) (wordB (rotate X)) n =
      heightWord (ordFold_wA F) (ordFold_wB F) (N - 1 - n) := by
    intro n hn
    rw [mixFold_ht_rotate hXc (by rw [hXsp]; exact hn), hXsp]
    change heightWord _ _ _ = heightWord (fun k : ℕ => wordA F k) (fun k : ℕ => wordB F k) _
    rw [← heightWord_core F]
    unfold heightWord
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun m hm => ?_)
    have hm' := Finset.mem_range.1 hm
    show wordA X ((m + 1 : ℕ) : ℤ) - wordB X ((m + 1 : ℕ) : ℤ) = coreA F (m + 1) - coreB F (m + 1)
    rw [wordA_coreDiagram hP (by omega) (by omega), wordB_coreDiagram hP (by omega) (by omega)]
  have hcast : ∀ y : ℕ, ((M * p + y : ℕ) : ℤ) = (N : ℤ) - ω.widthZ + y := by
    intro y; rw [hwz, hN]; push_cast; ring
  have hαZ : ω.widthZ - (σ : ℤ) = ((ω.width - σ : ℕ) : ℤ) := by rw [hwz]; omega
  have hβZ : ω.widthZ - (τ : ℤ) = ((ω.width - τ : ℕ) : ℤ) := by rw [hwz]; omega
  rw [hαZ, hβZ]
  refine
    { hN := by rw [hspR, hN]
      hv0 := by omega
      hvg := by omega
      hM := hD2
      hα := by positivity
      hαβ := by exact_mod_cast (show ω.width - σ < ω.width - τ by omega)
      hβv := by exact_mod_cast (show ω.width - τ ≤ ω.width by omega)
      perB := ?_
      perA := ?_
      capα := ?_
      capβ := ?_
      termα := ?_
      termβ := ?_
      Bv := ?_
      Bg := ?_
      Hv := ?_
      Hg := ?_
      HNg := ?_
      block := ?_
      Amg := ?_
      Av := ?_ }
  · -- perB
    intro x hx _
    rw [Finset.mem_Icc, hspR] at hx
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
    have e : ((n : ℤ) + (p : ℤ)) = ((n + p : ℕ) : ℤ) := by push_cast; ring
    have hn1 : 1 ≤ n := by omega
    have hn2 : n + p < N := by omega
    rw [e, hRB n hn1 (by omega), hRB _ (by omega) hn2]
    obtain ⟨a1, a2⟩ := hRpos n hn1 (by omega)
    obtain ⟨b1, b2⟩ := hRpos (n + p) (by omega) hn2
    have hm : (N - n) % p = (N - (n + p)) % p := by
      rw [show N - n = N - (n + p) + p by omega, Nat.add_mod_right]
    rw [hcA _ a1 a2, hcA _ b1 b2, hm]
  · -- perA
    intro x hx1 hx2 hα hβ
    rw [hspR] at hx2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
    have e : ((n : ℤ) + (p : ℤ)) = ((n + p : ℕ) : ℤ) := by push_cast; ring
    have hmn : (((n : ℤ) % (p : ℤ)) = ((n % p : ℕ) : ℤ)) := (Int.natCast_mod n _).symm
    rw [hmn] at hα hβ
    have hn1 : 1 ≤ n := by omega
    have hn2 : n + p < N := by omega
    have hmp : (n + p) % p = n % p := Nat.add_mod_right _ _
    rw [e, hRA n hn1 (by omega), hRA _ (by omega) hn2]
    obtain ⟨a1, a2⟩ := hRpos n hn1 (by omega)
    obtain ⟨b1, b2⟩ := hRpos (n + p) (by omega) hn2
    have hm : (N - n) % p = (N - (n + p)) % p := by
      rw [show N - n = N - (n + p) + p by omega, Nat.add_mod_right]
    have h3 : (N - (n + p)) % p ≠ τ := by
      intro h
      have := hflip (n + p) (by omega) τ (by omega) h
      rw [hmp] at this
      exact hβ (by rw [this])
    have h4 : (N - (n + p)) % p ≠ σ := by
      intro h
      have := hflip (n + p) (by omega) σ hσw h
      rw [hmp] at this
      exact hα (by rw [this])
    rw [hcBg _ a1 a2 (by rw [hm]; exact h3) (by rw [hm]; exact h4),
      hcBg _ b1 b2 h3 h4, hm]
  · -- capα
    intro h1
    have h1' : 1 ≤ ω.width - σ := by exact_mod_cast h1
    rw [hRA _ h1' (by omega)]
    have e : N - (ω.width - σ) = M * p + σ := by rw [hN]; omega
    rw [e, hcBs _ (by omega) (by rw [hN]; omega)
      (Or.inr (hres σ (by omega) M)), hcast]
    rw [cap4 (by rw [hwz]; omega)]; norm_num
  · -- capβ
    rw [hRA _ (by omega) (by omega)]
    have e : N - (ω.width - τ) = M * p + τ := by rw [hN]; omega
    rw [e, hcBs _ (by omega) (by rw [hN]; omega)
      (Or.inl (hres τ (by omega) M)), hcast, cap3]
    norm_num
  · -- termα
    have e : ((M : ℤ) * (p : ℤ) + ((ω.width - σ : ℕ) : ℤ)) = ((M * p + (ω.width - σ) : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, hRA _ (by omega) (by rw [hN]; omega)]
    have e2 : N - (M * p + (ω.width - σ)) = σ := by rw [hN]; omega
    rw [e2, hcBs σ (by omega) (by omega) (Or.inr (Nat.mod_eq_of_lt (by omega))), cap2]
    norm_num
  · -- termβ
    intro hβ
    have e : ((M : ℤ) * (p : ℤ) + ((ω.width - τ : ℕ) : ℤ)) = ((M * p + (ω.width - τ) : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, hRA _ (by omega) (by rw [hN]; omega)]
    have e2 : N - (M * p + (ω.width - τ)) = τ := by rw [hN]; omega
    rw [e2, hcBs τ (by omega) (by omega) (Or.inl (Nat.mod_eq_of_lt (by omega))),
      cap1 (by exact_mod_cast hτ1)]
    norm_num
  · -- Bv
    rw [hRB _ (by omega) (by omega)]
    have e : N - ω.width = M * p := by rw [hN]; omega
    rw [e, hcA _ (by omega) (by omega), Nat.mul_mod_left]
    simp [gA, gB]
  · -- Bg
    rw [hRB _ hp (by omega)]
    have e : N - p = (M - 1) * p + ω.width := by
      rw [hN, Nat.sub_mul, one_mul]; omega
    rw [e, hcA _ (by omega) (by rw [← e]; omega), hres _ (by omega)]
    have hgB : gB F ω.width = 1 := by
      unfold gB; rw [if_neg (by omega)]; rw [hwz] at cap5; exact cap5
    have := hgAbit ω.width (by omega)
    rw [hgB]; omega
  · rw [hHR _ (by omega)]
    have e : N - 1 - ω.width = N - 1 - ω.width := rfl
    exact hph'.2.2.2
  · rw [hHR _ (by omega), show N - 1 - (p - 1) = N - p by omega]; exact hph'.2.2.1
  · rw [hspR, hHR _ (by omega), show N - 1 - (N - p) = p - 1 by omega]; exact hph'.2.1
  · -- block
    rw [hHR _ (by omega), hHR _ (by omega), hph'.2.2.2]
    have hM1 : 1 ≤ M - 1 := by omega
    have hw := hwin (M - 1) hM1 (by omega)
    rw [show M - 1 + 1 = M by omega] at hw
    have e1 : N - 1 - (p + ω.width) = (M - 1) * p - 1 := by
      rw [hN, Nat.sub_mul, one_mul]; omega
    have e2 : M * p - 1 = N - 1 - ω.width := by rw [hN]; omega
    rw [e2, hph'.2.2.2] at hw
    rw [e1]
    have eα : ((p : ℤ) + ((ω.width - σ : ℕ) : ℤ)) = ((p + (ω.width - σ) : ℕ) : ℤ) := by push_cast; ring
    have eβ : ((p : ℤ) + ((ω.width - τ : ℕ) : ℤ)) = ((p + (ω.width - τ) : ℕ) : ℤ) := by push_cast; ring
    rw [eα, eβ, hRA _ (by omega) (by omega), hRA _ (by omega) (by omega)]
    have f1 : N - (p + (ω.width - σ)) = (M - 1) * p + σ := by
      rw [hN, Nat.sub_mul, one_mul]; omega
    have f2 : N - (p + (ω.width - τ)) = (M - 1) * p + τ := by
      rw [hN, Nat.sub_mul, one_mul]; omega
    have hMp1 : 1 * p ≤ (M - 1) * p := Nat.mul_le_mul_right _ hM1
    have hMp2 : (M - 1) * p + p = M * p := by rw [← Nat.succ_mul, show (M - 1).succ = M by omega]
    rw [f1, f2, hcBs _ (by omega) (by rw [hN]; omega) (Or.inr (hres σ (by omega) _)),
      hcBs _ (by omega) (by rw [hN]; omega) (Or.inl (hres τ (by omega) _))]
    linarith
  · -- Amg
    intro h1
    have h1' : 1 ≤ ω.width - σ := by exact_mod_cast h1
    have e : ((M : ℤ) * (p : ℤ)) = ((M * p : ℕ) : ℤ) := by push_cast; ring
    rw [e, hRA _ (by omega) (by rw [hN]; omega)]
    have e2 : N - M * p = ω.width := by rw [hN]; omega
    obtain ⟨hAw, hBw⟩ := hwAB (by omega)
    rw [e2]
    show max (wordB F (ω.width : ℤ) - wordA F (ω.width : ℤ)) 0 = 1
    rw [hAw, hBw]; norm_num
  · -- Av
    intro hβ
    rw [hRA _ (by omega) (by omega)]
    have e : N - ω.width = M * p := by rw [hN]; omega
    have hmod : (M * p) % p = 0 := Nat.mul_mod_left _ _
    rw [e, hcBg _ (by omega) (by omega) (by rw [hmod]; omega) (by rw [hmod]; omega), hmod]
    simp [gA, gB]

/-- **`lem:marked-core`, case (d), free slot bits `(1, 1)`.**  The core of `D ∘_ω E` has a proper
legal case-(c) chart of the period and width of `ω`, whose inner is the core of `E` and whose outer
is `D`, each up to translation. -/
theorem core_chart_d11_full (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    (hBt : gB (ω.compose D) t.toNat = 1) (hBs : gB (ω.compose D) s.toNat = 1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.case = .c ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      (∃ u : ℤ × ℤ, χ.D = translate u D) := by
  set F := ω.compose D with hF
  have hP : IsConnectedSkew F := hl.1.isConnectedSkew_compose hD
  have hXc : IsConnectedSkew (coreDiagram F) := coreDiagram_isConnectedSkew hP
  have hR : IsConnectedSkew (rotate (coreDiagram F)) := isConnectedSkew_rotate hXc
  have hmf := core_mixFold_d11 hl hD hD2 hcd hph hBt hBs
  obtain ⟨χ', h1, h2, h3, h4, h5, h6⟩ := hmf.exists_chart_outer hR
  have hpc := hl.1.period_toNat_cast
  have hper : χ'.ω.period = ω.period := by
    have : χ'.ω.period.toNat = ω.period.toNat := h3
    have h0 : 0 < χ'.ω.period := h1.2.2.2.period_pos
    omega
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hlt := hl.phases_lt (Or.inr hcd) hph
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hp : 0 < ω.period.toNat := by have := hl.1.period_pos; omega
  have hN := hl.span_compose_nat hD
  have hwp := hl.width_lt_period
  have hwd := ordFold_wordData_wA_wB hP
  have hcoreBd := isBitData_of_isConnectedSkew hR
  have hbdO := hmf.isBitData_outer hcoreBd
  have hspO : span χ'.D = span D := by rw [h6]; exact span_fromBits hbdO
  have hDR : IsConnectedSkew (rotate D) := isConnectedSkew_rotate hD
  have hXsp : span (coreDiagram F) = span F := span_coreDiagram hP
  -- a slot bit of the rotated core, read through the outer
  have hslot : ∀ k : ℕ, 1 ≤ k → k < span D → ∀ y : ℕ, (y = t.toNat ∨ y = s.toNat) →
      wordA (rotate (coreDiagram F)) ((k : ℤ) * (ω.period.toNat : ℤ) + (ω.widthZ - y)) =
        1 - wordA F (((span D - k) * ω.period.toNat + y : ℕ) : ℤ) := by
    intro k h1 h2 y hy
    have hyw : y ≤ ω.width := by omega
    have hk' : (span D - k) * ω.period.toNat + k * ω.period.toNat = span D * ω.period.toNat := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h2.le]
    have hk1 : 1 * ω.period.toNat ≤ (span D - k) * ω.period.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    obtain ⟨b1, b2, b3⟩ := slot_bounds hl hD (k := span D - k) (by omega) (by omega)
      (y := y) (by omega)
    have e : (k : ℤ) * (ω.period.toNat : ℤ) + (ω.widthZ - y) =
        ((span F - ((span D - k) * ω.period.toNat + y) : ℕ) : ℤ) := by
      rw [hwz, hN]; push_cast [show (span D - k) * ω.period.toNat + y ≤
        span D * ω.period.toNat + ω.width by omega]
      have : ((span D - k : ℕ) : ℤ) = (span D : ℤ) - k := by omega
      push_cast [this]; ring
    rw [e, wordA_rotate hXc, hXsp,
      show (span F : ℤ) - ((span F - ((span D - k) * ω.period.toNat + y) : ℕ) : ℤ) =
        (((span D - k) * ω.period.toNat + y : ℕ) : ℤ) by push_cast [show
          (span F - ((span D - k) * ω.period.toNat + y)) ≤ span F by omega]; omega,
      wordB_coreDiagram hP b1 b2]
    show max (wordB F _ - wordA F _) 0 = _
    have hB := wordB_gen_d hl hD hD2 hcd hph b1 b2
    rw [b3] at hB
    have hg : gB F y = 1 := by rcases hy with h | h <;> rw [h] <;> assumption
    rw [hB, hg]
    have := (hwd.bits _ b1 b2).1
    simp only [ordFold_wA] at this
    omega
  have hout : ∃ u : ℤ × ℤ, χ'.D = translate u (rotate D) := by
    obtain ⟨v, hv⟩ := eq_translate_of_bits hDR h1.1 (by rw [hspO, span_rotate])
      (fun k hk1 hk2 => by
        rw [span_rotate] at hk2
        have e3 : bitA χ'.D (minContent χ'.D + k) = mixFoldOA (wordA (rotate (coreDiagram F)))
            ω.period.toNat (ω.widthZ - s) k := by
          rw [h6]; exact bitA_fromBits hbdO hk1 hk2
        rw [e3]
        show wordA (rotate D) (k : ℤ) = wordA (rotate (coreDiagram F))
          ((k : ℤ) * (ω.period.toNat : ℤ) + (ω.widthZ - s))
        have hs' : (ω.widthZ - s) = ω.widthZ - (s.toNat : ℕ) := by omega
        rw [hs', hslot k hk1 hk2 _ (Or.inr rfl),
          (interface_d_nat hl hD hcd hph (k := span D - k) (by omega) (by omega)).2,
          wordA_rotate hD, show (span D : ℤ) - k = ((span D - k : ℕ) : ℤ) by omega]
        ring)
      (fun k hk1 hk2 => by
        rw [span_rotate] at hk2
        have e3 : bitB χ'.D (minContent χ'.D + k) = mixFoldOB (wordA (rotate (coreDiagram F)))
            ω.period.toNat (ω.widthZ - t) k := by
          rw [h6]; exact bitB_fromBits hbdO hk1 hk2
        rw [e3]
        show wordB (rotate D) (k : ℤ) = 1 - wordA (rotate (coreDiagram F))
          ((k : ℤ) * (ω.period.toNat : ℤ) + (ω.widthZ - t))
        have ht' : (ω.widthZ - t) = ω.widthZ - (t.toNat : ℕ) := by omega
        rw [ht', hslot k hk1 hk2 _ (Or.inl rfl),
          (interface_d_nat hl hD hcd hph (k := span D - k) (by omega) (by omega)).1,
          wordB_rotate hD, show (span D : ℤ) - k = ((span D - k : ℕ) : ℤ) by omega]
        ring)
    exact ⟨v, hv⟩
  obtain ⟨u, hu⟩ := hout
  have hchart : χ'.rotate.IsChartOf (coreDiagram F) := by
    have := TwoRoots.chart_rotate h1 h2
    rwa [SkewGluing.rotate_rotate] at this
  have hproper : χ'.rotate.IsProperLegal := h1.rotate
  have hperR : χ'.rotate.ω.period = ω.period := hper
  have hwR : χ'.rotate.ω.width = ω.width := by
    change χ'.ω.rotate.width = ω.width
    rw [MarkedInner.width_rotate]; exact h5
  have houtR : χ'.rotate.D = translate (-u) D := by
    change rotate χ'.D = _
    rw [hu, rotate_translate_eq, SkewGluing.rotate_rotate]
  refine ⟨χ'.rotate, hproper, hchart, hperR, ?_, hwR, ?_, ⟨-u, houtR⟩⟩
  · change χ'.ω.case.rotate = .c
    rw [h4]; rfl
  · obtain ⟨t', ht'⟩ := hchart
    exact inner_core_eq hl.1 hproper.2.2.2 hD hproper.1 hperR hwR
      (by rw [houtR, span_translate]) ⟨t', ht'⟩

end SkewRibbonPeriod
