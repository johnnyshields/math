/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellComp.HeadFilter
import SkewExistenceAyb.CellComp.Parent
import SkewExistenceAyb.CellsSec.Composite

/-!
# The private upper rows of a narrow reference, and `lem:narrow-reference`

`private_row_shift` is `eq:head-filter` for the individual kernel: on a word whose inputs agree
below `M b` with those of a word marked at `b`, the private rows repeat along the diagonal.  With
the cuts of the initial period this gives the private upper rows with their band bounds through
all `M` periods (`private_upper_of_agree`), hence on the four readings of the parent of a narrow
reference (`parent_private`).  `narrow_reference` assembles the conclusion of
`lem:narrow-reference`.
-/

namespace SkewExistenceAyb.CellComp

open Finset PowerSeries SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Induction SkewExistenceAyb.LastColumn SkewExistenceAyb.Layers
  SkewExistenceAyb.CellsSec

variable {A P F G : Diagram} {N M t b c g ε : ℕ}

/-- **The private rows of `C_A` repeat along the diagonal** (`eq:head-filter`). -/
theorem private_row_shift (hP : IsConnectedSkew P) (b2 : 2 ≤ b) (M2 : 2 ≤ M) (cb : c < b)
    (sP : span P = M * b + c) (marked : (diagramVariesSet P b).card ≤ 2)
    (hA : IsConnectedSkew A) (hN : span A = N) (long : M * b ≤ N)
    (inputs : ∀ i < M * b, uA hA i = uA hP i) {o k : ℕ} (oM : o + b < M * b) (bo : ¬b ∣ o)
    (k1 : 1 ≤ k) (kN : k + b ≤ N) :
    kernelEntry hA hN (o + b) (k + b) = kernelEntry hA hN o k := by
  have b0 : 0 < b := by omega
  obtain ⟨vanish, shift⟩ := qEntry_private hP b2 M2 cb sP marked
  rw [kernelEntry_eq_sum hA hN (by omega) (by omega) kN,
    kernelEntry_eq_sum hA hN (by omega) k1 (by omega)]
  have oP : ∀ q, qEntry hA o q = qEntry hP o q :=
    qEntry_agree hA hP fun i hi => inputs i (by omega)
  have obP : ∀ q, qEntry hA (o + b) q = qEntry hP (o + b) q :=
    qEntry_agree hA hP fun i hi => inputs i (by omega)
  have endo : (o / b + 1) * b ≤ N - b := by
    have h1 : (o + b) / b < M := (Nat.div_lt_iff_lt_mul b0).2 oM
    rw [Nat.add_div_right o b0] at h1
    have h2 : (o / b + 1 + 1) * b ≤ M * b := Nat.mul_le_mul_right b h1
    have e : (o / b + 1 + 1) * b = (o / b + 1) * b + b := by ring
    omega
  have lhs : ∑ q ∈ Ico (k + b) (N + 1), qEntry hA (o + b) q * coeff (q - (k + b)) (wS hA)⁻¹
      = ∑ q ∈ Ico k (N + 1 - b), qEntry hA o q * coeff (q - k) (wS hA)⁻¹ := by
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
      show N + 1 - (k + b) = N + 1 - b - k by omega]
    refine sum_congr rfl fun m _ => ?_
    rw [obP, oP, show k + b + m = k + m + b by omega, shift o (k + m) oM bo (by omega),
      show k + m + b - (k + b) = k + m - k by omega]
  rw [lhs]
  refine sum_subset (Ico_subset_Ico_right (by omega)) fun q hq hn => ?_
  rw [mem_Ico] at hq hn
  rw [oP, vanish o q (by omega) bo (by omega), zero_mul]

/-- **The private upper rows of the initial strip, with their band bounds**, through all `M`
periods, on a word agreeing below `M b` with a word of span `M b + c` marked at `b`. -/
theorem private_upper_of_agree (hP : IsConnectedSkew P) (b2 : 2 ≤ b) (M2 : 2 ≤ M) (cb : c < b)
    (sP : span P = M * b + c) (marked : (diagramVariesSet P b).card ≤ 2)
    (hA : IsConnectedSkew A) (hN : span A = N) (long : M * b ≤ N)
    (words : ∀ k < M * b, wordX P k = wordX A k ∧ wordY P k = wordY A k)
    (inputs : ∀ i < M * b, uA hA i = uA hP i) : PrivateUpperRows hA hN b c M := by
  have b0 : 0 < b := by omega
  have bM : b * 2 ≤ M * b := by
    rw [Nat.mul_comm M]
    exact Nat.mul_le_mul_left b M2
  -- the cuts of the initial period
  obtain ⟨-, χ, hχ, hch, hper, hwid, -⟩ := two_positions hP b2 M2 cb sP marked
  obtain ⟨-, -, -, -, hh⟩ :=
    chart_facts hP hχ hch (p := b) (M := M) (w := c) hper hwid b2 M2 cb sP
  obtain ⟨h1, h2, -⟩ := hh 0 (by omega)
  rw [zero_mul, zero_add] at h1
  rw [zero_mul, zero_add, zero_add, one_mul] at h2
  have h0 : heightB χ.D 0 = 1 := by
    unfold heightB SkewRestorationClock.Words.wordHeight
    rw [zero_add, sum_range_one, wordY_zero, wordX_zero, sub_zero]
  have Pc : heightB P c = 1 := by rw [← h1, h0]
  have heights : ∀ k < M * b, heightB A k = heightB P k := by
    intro k hk
    unfold heightB SkewRestorationClock.Words.wordHeight
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [(words i (by omega)).1, (words i (by omega)).2]
  have Ac : heightB A c = 1 := by rw [heights c (by omega), Pc]
  have Ab : heightB A (b - 1) = 1 := by rw [heights _ (by omega), ← h2, Pc]
  -- the rows of the period `j` are those of the first
  have rows : ∀ j < M, ∀ x, 0 < x → x < b → ∀ k, 1 ≤ k → j * b + k ≤ N →
      kernelEntry hA hN (j * b + x) (j * b + k) = kernelEntry hA hN x k := by
    intro j
    induction j with
    | zero => intro _ x _ _ k _ _; simp only [zero_mul, zero_add]
    | succ j ih =>
      intro jM x x0 xb k k1 kN
      have e : (j + 1) * b = j * b + b := by ring
      have jb : (j + 1 + 1) * b ≤ M * b := Nat.mul_le_mul_right b jM
      have e2 : (j + 1 + 1) * b = j * b + b + b := by ring
      have bo : ¬ b ∣ j * b + x := fun d => by
        have := Nat.le_of_dvd x0 ((Nat.dvd_add_right (dvd_mul_left b j)).1 d)
        omega
      rw [e, Nat.add_right_comm, Nat.add_right_comm (j * b) b k,
        private_row_shift hP b2 M2 cb sP marked hA hN long inputs (by omega) bo (by omega)
          (by omega)]
      exact ih (by omega) x x0 xb k k1 (by omega)
  have shape : ∀ j x, x < b → periodBandEnd b c (j * b + x) = j * b + periodBandEnd b c x := by
    intro j x xb
    have m : (j * b + x) % b = x := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt xb]
    have d : (j * b + x) / b = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ b0, Nat.div_eq_of_lt xb, zero_add]
    have e : (j + 1) * b = j * b + b := by ring
    unfold periodBandEnd
    rw [m, d, Nat.mod_eq_of_lt xb, Nat.div_eq_of_lt xb]
    split_ifs <;> omega
  have small : ∀ x < b, 1 ≤ periodBandEnd b c x ∧ periodBandEnd b c x ≤ b := by
    intro x xb
    unfold periodBandEnd
    rw [Nat.mod_eq_of_lt xb, Nat.div_eq_of_lt xb]
    split_ifs <;> omega
  refine ⟨fun j jM x x0 xb k hk kN => ?_, fun j jM x x0 xb y xy hy => ?_⟩
  · rw [shape j x xb] at hk
    have e1 := (small x xb).1
    obtain ⟨m, rfl⟩ : ∃ m, k = j * b + m := ⟨k - j * b, by omega⟩
    rw [rows j jM x x0 xb m (by omega) kN]
    have cut0 : IsCut A (0 * b + c) := by
      rw [zero_mul, zero_add]
      exact ⟨by omega, Ac⟩
    have cut1 : IsCut A ((0 + 1) * b - 1) := by
      rw [zero_add, one_mul]
      exact ⟨by omega, Ab⟩
    have := privateUpper_bound_of_cuts hA hN (j := 0) (x := x) (k := m) cb xb cut0 cut1
      (by rw [zero_mul, zero_add]; omega) (by omega)
    rwa [zero_mul, zero_add] at this
  · rw [shape j x xb] at hy
    have e2 := (small x xb).2
    have jb : (j + 1) * b ≤ M * b := Nat.mul_le_mul_right b jM
    have e : (j + 1) * b = j * b + b := by ring
    exact rows j jM x x0 xb y (by omega) (by omega)

/-- **The private upper rows of the parent of a narrow reference**, through all `t / b` periods,
on `F`, `G` and their turns. -/
theorem parent_private {Zs : Diagram} (D : CapData F G P Zs N t c) (b2 : 2 ≤ b) (bt : b ∣ t)
    (two : 2 * b ≤ t) (cb : c < b) (temp : CommonTemplate b P (rotate Zs)) (A : Diagram)
    (side : A = F ∨ A = G ∨ A = rotate F ∨ A = rotate G) (hA : IsConnectedSkew A)
    (hN : span A = N) : PrivateUpperRows hA hN b c (t / b) := by
  have M2 : 2 ≤ t / b := (Nat.le_div_iff_mul_le (by omega)).2 two
  have tM : t / b * b = t := Nat.div_mul_cancel bt
  have room := D.room
  have via : ∀ (Q : Diagram) (hQ : IsConnectedSkew Q), (diagramVariesSet Q b).card ≤ 2 →
      Cap A Q t c → PrivateUpperRows hA hN b c (t / b) := by
    intro Q hQ marked C
    refine private_upper_of_agree hQ b2 M2 cb (by rw [C.span_P, tM]) marked hA hN
      (by omega) (fun k hk => C.agree k (by omega)) fun i hi => ?_
    exact Caps.uA_agree hA hQ C (by omega)
  have vZ : (diagramVariesSet Zs b).card ≤ 2 := by
    have := card_varies_rotate (isConnectedSkew_rotate D.right) (b := b) (by omega)
    rw [SkewGluing.rotate_rotate] at this
    exact this.trans temp.symm.card_variesSet_le
  rcases side with h | h | h | h <;> subst h
  · exact via P D.left temp.card_variesSet_le D.capF
  · exact via P D.left temp.card_variesSet_le D.capG
  · exact via Zs D.right vZ D.capFs
  · exact via Zs D.right vZ D.capGs

/-- **`lem:narrow-reference`.**  From the two natural heads at `t`, with `b ∣ t`, `2 b ≤ t`: the
end pieces have a common template at `b`, and on the parent in each of the four readings the first
two periods have the private upper rows of the initial strip, with their band bounds, and there is
a stationary transition between identical weak slabs.  `measured` carries the profiles on the
opposed reading and the two-inner form of `lem:center-reading`, `single` its single-inner form. -/
theorem narrow_reference (E : Caps.EndData F G N t c) (b2 : 2 ≤ b) (cb : c < b) (bt : b ∣ t)
    (two : 2 * b ≤ t)
    (transverse : ∀ j, 0 < j → j < b → ent E.pair.xM t (N - (t + c) + j) = 0)
    (response : ∀ i, 0 < i → i ≤ c → ent E.pair.xM (t + i) (N - (t + c)) = 0)
    (first : FirstMarkBelow N) {B : ZMod g → HField} {Φ : ℕ → ZMod b → HField}
    (grow : Growth g b c ε Φ)
    (measured : ∀ (P Zs : Diagram) (D : CapData F G P Zs N t c), ¬ IsTranslate P (rotate Zs) →
      Measured (cap_input D).1 g b c ε B Φ ∧
        ∀ f, b ∣ f → b < f → 3 * f ≤ span P → CommonTemplate f P (rotate Zs) →
          ∃ lo up : Label → ℕ → ℤ, TwoFree b lo up ∧ Obeys b lo up P ∧
            Obeys b lo up (rotate Zs))
    (single : ∀ (P Zs : Diagram) (_ : CapData F G P Zs N t c), IsTranslate P (rotate Zs) →
      (∃ (L : Diagram) (χ : Chart), IsConnectedSkew L ∧ span L = 2 * t + c ∧ χ.IsProperLegal ∧
        χ.IsChartOf L ∧ χ.period = t ∧ span χ.ω.E = t + c ∧
        ∀ k ≤ t + c, wordX χ.ω.E k = wordX P k ∧ wordY χ.ω.E k = wordY P k) →
      ∃ lo up : Label → ℕ → ℤ, TwoFree b lo up ∧ Obeys b lo up P) :
    (∃ P Zs : Diagram, ∃ _ : CapData F G P Zs N t c, CommonTemplate b P (rotate Zs)) ∧
      ∀ A, (A = F ∨ A = G ∨ A = rotate F ∨ A = rotate G) →
        ∀ (hA : IsConnectedSkew A) (hN : span A = N),
          PrivateUpperRows hA hN b c 2 ∧ StationaryTransition A b c 0 := by
  have bt' : b ≤ t := by omega
  obtain ⟨P, Zs, D, -, temp⟩ := narrow_reference_template E b2 cb bt' transverse response bt first
    grow measured single
  refine ⟨⟨P, Zs, D, temp⟩, fun A side hA hN => ?_⟩
  have all := parent_private D b2 bt two cb temp A side hA hN
  have M2 : 2 ≤ t / b := (Nat.le_div_iff_mul_le (by omega)).2 two
  refine ⟨⟨fun j hj => all.bound j (by omega), fun j hj => all.initial j (by omega)⟩, ?_⟩
  obtain ⟨sF, sG, sF', sG'⟩ := parent_stationary D b2 bt two cb temp
  rcases side with h | h | h | h <;> subst h
  exacts [sF, sG, sF', sG']

/-- The hypotheses of `private_upper_of_agree` hold on a marked composite of span `17`, with
`b = 3`, `c = 2`, `M = 5`. -/
theorem private_upper_witness : ∃ (A : Diagram) (hA : IsConnectedSkew A) (hN : span A = 17),
    PrivateUpperRows hA hN 3 2 5 := by
  have hω := SkewRestorationClock.Strip.fig_legal
  have hp := SkewRestorationClock.Strip.fig_period
  have hw := SkewRestorationClock.Strip.fig_width
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph0
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hA := hω.isConnectedSkew_compose auxOuter_connected
  have hN : span (chartFigureInner.compose auxOuter) = 17 := by
    rw [SkewRestorationClock.Strip.span_compose_nat hω hp auxOuter_connected, span_auxOuter, hw]
  have marked := SkewRestorationClock.Strip.card_diagramVariesSet_compose_le hω hp (by norm_num)
    hph0 auxOuter_connected
  exact ⟨_, hA, hN, private_upper_of_agree hA (b := 3) (c := 2) (M := 5) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hN]) marked hA hN (by norm_num) (fun _ _ => ⟨rfl, rfl⟩)
    fun _ _ => rfl⟩

end SkewExistenceAyb.CellComp
