/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Doubling
import SkewExistenceAyb.Grids.LaterCase
import SkewExistenceAyb.Grids.ExactGridWitness

/-!
# The two doublings, and the smaller grid from its earlier case

`exists_doubled`: a nonliteral coequal pair of span `m` with divisor `d > 1` yields a nonrotation
pair of span `2 m` with divisor `2 d`, whose template at `2 d` restricts.  With it, the turned
outers of the later case of `lem:smaller-grid` are handled by the induction, and the lemma follows
from its earlier case.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {D E A B : Diagram}

theorem coeff_ratio_of_isTranslate (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : IsTranslate A B) {k : ℕ} (k0 : 0 < k) : coeff k (ratio hA hB) = 0 := by
  have hu : uA hB = uA hA := by
    refine (eq_uA hB ?_).symm
    obtain ⟨v, rfl⟩ := h
    have hX : boundaryX (translate v A) = boundaryX A := by
      unfold boundaryX
      rw [span_translate]
      refine filter_congr fun k hk => ?_
      rw [mem_range] at hk
      rw [wordX_translate hA v (by omega)]
    have hY : boundaryY (translate v A) = boundaryY A := by
      unfold boundaryY
      rw [span_translate]
      refine filter_congr fun k hk => ?_
      rw [mem_range] at hk
      rw [wordY_translate hA v (by omega)]
    have base := isInput_uA hA
    exact
      { head := base.head
        support := by rw [hY]; exact base.support
        test := by rw [hX, span_translate]; exact base.test }
  rw [ratio, hu, PowerSeries.mul_inv_cancel, coeff_one, ite_eq_right k0.ne']
  rw [constantCoeff_mk, uA_zero]
  exact one_ne_zero

/-- The words of `D` on the alternate positions, the color `c` between them. -/
private def interleave (w : ℕ → ℤ) (c : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k % 2 = 0 then w (k / 2) else c (k / 2)

private theorem exists_interleave (hD : IsConnectedSkew D) (c : ℕ → ℤ)
    (hc : ∀ j, c j = 0 ∨ c j = 1) :
    ∃ A : Diagram, IsConnectedSkew A ∧ span A = 2 * span D ∧ ∀ k ≤ 2 * span D,
      wordX A k = interleave (wordX D) c k ∧ wordY A k = interleave (wordY D) c k := by
  set m := span D with hm
  have m0 : 0 < m := span_pos hD
  have cw := closedWord_wordX_wordY hD
  rw [← hm] at cw
  have ht : ∀ k, wordHeight (interleave (wordX D) c) (interleave (wordY D) c) k
      = wordHeight (wordX D) (wordY D) (k / 2) := by
    intro k
    induction k with
    | zero => simp [wordHeight_zero, interleave]
    | succ k ih =>
      rw [wordHeight_succ, ih]
      simp only [interleave]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h1 : (k + 1) % 2 = 1 := by omega
        have h2 : (k + 1) / 2 = k / 2 := by omega
        rw [ite_eq_right (by omega : ¬(k + 1) % 2 = 0),
          ite_eq_right (by omega : ¬(k + 1) % 2 = 0), h2, sub_self, add_zero]
      · have h2 : (k + 1) / 2 = k / 2 + 1 := by omega
        rw [ite_eq_left (by omega : (k + 1) % 2 = 0), ite_eq_left (by omega : (k + 1) % 2 = 0),
          h2, ← wordHeight_succ]
  have closed : ClosedWord (2 * m) (interleave (wordX D) c) (interleave (wordY D) c) := by
    refine ⟨by omega, ?_, ?_, fun k hk hk2 => ?_, fun k hk => ?_, ?_⟩
    · simpa [interleave] using cw.cap_zero
    · simp only [interleave, Nat.mul_mod_right, ite_eq_left, Nat.mul_div_cancel_left m two_pos]
      exact cw.cap_span
    · simp only [interleave]
      split_ifs with h
      · exact cw.binary (k / 2) (by omega) (by omega)
      · exact ⟨hc _, hc _⟩
    · rw [ht]
      exact cw.height_pos _ (by omega)
    · rw [ht, Nat.mul_div_cancel_left m two_pos]
      exact cw.height_span
  obtain ⟨A, hA, sA, w, -⟩ := exists_connectedSkew_of_closedWord closed
  exact ⟨A, hA, sA, w⟩

/-- A ratio on the alternate positions has twice the divisor. -/
private theorem gridDivisor_double (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (sA : span A = 2 * span D)
    (R : PowerSeries HField)
    (Rz : ∀ j ≤ span D, coeff j R = 0 ↔ coeff j (ratio hD hE) = 0)
    (hR : ∀ k ≤ 2 * span D, coeff k (ratio hA hB) = coeff k (expand 2 two_ne_zero R))
    (d0 : 0 < gridDivisor hD hE) : gridDivisor hA hB = 2 * gridDivisor hD hE := by
  set d := gridDivisor hD hE with hd
  have even : ∀ j ≤ span D, coeff (2 * j) (ratio hA hB) = coeff j R := fun j hj => by
    rw [hR _ (by omega), coeff_expand_mul]
  have h1 : 2 * d ∣ gridDivisor hA hB := by
    refine dvd_gridDivisor fun i hi h0 => ?_
    rw [sA] at hi
    rw [hR i hi] at h0
    by_cases h2 : 2 ∣ i
    swap
    · exact absurd (coeff_expand_of_not_dvd 2 two_ne_zero R h2) h0
    obtain ⟨j, rfl⟩ := h2
    rw [coeff_expand_mul] at h0
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · exact dvd_zero _
    have hj : j ≤ span D := by omega
    exact Nat.mul_dvd_mul_left 2 (gridDivisor_dvd j0 hj fun c => h0 ((Rz j hj).2 c))
  obtain ⟨k, hk⟩ := h1
  have h2 : d * k ∣ d := by
    rw [hd]
    refine dvd_gridDivisor fun j hj h0 => ?_
    rw [← hd]
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · exact dvd_zero _
    have hdvd : gridDivisor hA hB ∣ 2 * j := by
      refine gridDivisor_dvd (by omega) (by omega) ?_
      rw [even j hj]
      exact fun c => h0 ((Rz j hj).1 c)
    rw [hk, mul_assoc] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left two_pos hdvd
  have : k = 1 := by
    have : d * k ∣ d * 1 := by rwa [mul_one]
    exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left d0 this)
  rw [hk, this, mul_one]

/-- What a doubled pair gives. -/
private theorem doubled_of_placement (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (hne : ¬IsTranslate D E) (hd : 1 < gridDivisor hD hE)
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (sA : span A = 2 * span D)
    (turn : ¬IsTranslate (rotate A) B)
    (h : ∃ R : PowerSeries HField,
      (∀ j ≤ span D, coeff j R = 0 ↔ coeff j (ratio hD hE) = 0) ∧
      cellSchur A = cellSchur B ∧
      (∀ k ≤ 2 * span D, coeff k (ratio hA hB) = coeff k (expand 2 two_ne_zero R)) ∧
      (CommonTemplate (2 * gridDivisor hD hE) A B →
        CommonTemplate (gridDivisor hD hE) D E)) :
    ∃ (A B : Diagram) (h : IsNonrotationPair A B), span A = 2 * span D ∧
      gridDivisor h.left h.right = 2 * gridDivisor hD hE ∧
      (CommonTemplate (2 * gridDivisor hD hE) A B →
        CommonTemplate (gridDivisor hD hE) D E) := by
  obtain ⟨R, Rz, coAB, hR, ht⟩ := h
  have neAB : ¬IsTranslate A B := by
    intro c
    obtain ⟨j, j0, jm, hj, -⟩ := exists_first_coeff_ratio hD hE co hne
    have h0 := coeff_ratio_of_isTranslate hA hB c (k := 2 * j) (by omega)
    rw [hR _ (by omega), coeff_expand_mul] at h0
    exact hj ((Rz j jm.le).1 h0)
  exact ⟨A, B, ⟨hA, hB, coAB, neAB, turn⟩, sA,
    gridDivisor_double hD hE hA hB sA R Rz hR (by omega), ht⟩

/-- **The doubling.**  A nonliteral coequal pair of span `m` with divisor `d > 1` gives a
nonrotation pair of span `2 m` and divisor `2 d`, whose common template at `2 d` restricts to one of
the given pair at `d`. -/
theorem exists_doubled (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (hne : ¬IsTranslate D E) (hd : 1 < gridDivisor hD hE) :
    ∃ (A B : Diagram) (h : IsNonrotationPair A B), span A = 2 * span D ∧
      gridDivisor h.left h.right = 2 * gridDivisor hD hE ∧
      (CommonTemplate (2 * gridDivisor hD hE) A B →
        CommonTemplate (gridDivisor hD hE) D E) := by
  set d := gridDivisor hD hE with hdd
  set m := span D with hm
  have m0 : 0 < m := span_pos hD
  have sE : span E = m := (coequal_invariants hD hE co).1.symm
  -- the lag
  obtain ⟨D0, D00, D0m, hD0, hu0, hlt⟩ := exists_first_coeff_ratio hD hE co hne
  have h2D : 2 * D0 < m := eq_half hD hE co hne D00 (fun i hi => (hlt i hi).symm) hu0.symm
  have dD : d ∣ D0 := gridDivisor_dvd D00 D0m.le hD0
  have dle : d ≤ D0 := Nat.le_of_dvd D00 dD
  have hgrid : ∀ j ≤ span D, ¬d ∣ j → coeff j (ratio hD hE) = 0 := by
    intro j hj hdj
    by_contra c
    have j0 : 0 < j := Nat.pos_of_ne_zero fun z => hdj (z ▸ dvd_zero d)
    exact hdj (gridDivisor_dvd j0 hj c)
  have binD : ∀ (C : Diagram) (hC : IsConnectedSkew C) (l : Label) (i : ℕ), i ≤ span C →
      bit C l i = 0 ∨ bit C l i = 1 := by
    intro C hC l i hi
    have := (closedWord_wordX_wordY hC).binary_le hi
    cases l <;> simp only [bit, SkewRestorationClock.Words.support] <;> omega
  by_cases hex : d = 2 ∧ m % 2 = 1
  swap
  -- alternate positions
  · obtain ⟨r0, r0d, hr0⟩ : ∃ r0 < d, (m - 1 - r0) % d ≠ r0 := by
      by_cases h0 : (m - 1) % d = 0
      swap
      · exact ⟨0, by omega, by simpa using h0⟩
      refine ⟨1, hd, fun c => ?_⟩
      have e1 : m - 1 = d * ((m - 1) / d) := by
        have := Nat.div_add_mod (m - 1) d
        omega
      have q0 : 0 < (m - 1) / d := by
        rcases Nat.eq_zero_or_pos ((m - 1) / d) with z | z
        · rw [z, mul_zero] at e1
          omega
        · exact z
      have e2 : m - 1 - 1 = d - 1 + d * ((m - 1) / d - 1) := by
        have : d * ((m - 1) / d) = d * ((m - 1) / d - 1) + d := by
          rw [← Nat.mul_succ]
          congr 1
          omega
        omega
      rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : d - 1 < d)] at c
      have d2 : d = 2 := by omega
      apply hex
      refine ⟨d2, ?_⟩
      rw [d2] at h0
      omega
    set c : ℕ → ℤ := fun j => if j % d = r0 then 1 else 0 with hc
    have cb : ∀ j, c j = 0 ∨ c j = 1 := fun j => by
      simp only [hc]; split_ifs <;> simp
    obtain ⟨A, hA, sA, wA⟩ := exists_interleave hD c cb
    obtain ⟨B, hB, sB, wB⟩ := exists_interleave hE c cb
    rw [sE] at sB wB
    rw [← hm] at sA wA
    have bA : ∀ l k, k ≤ 2 * m → k % 2 = 0 → bit A l k = bit D l (k / 2) := by
      intro l k hk h
      cases l <;> simp only [bit, SkewRestorationClock.Words.support, (wA k hk).1, (wA k hk).2,
        interleave, ite_eq_left h]
    have bB : ∀ l k, k ≤ 2 * m → k % 2 = 0 → bit B l k = bit E l (k / 2) := by
      intro l k hk h
      cases l <;> simp only [bit, SkewRestorationClock.Words.support, (wB k hk).1, (wB k hk).2,
        interleave, ite_eq_left h]
    have bodd : ∀ l k, k ≤ 2 * m → k % 2 = 1 →
        bit A l k = (match l with | .X => 1 - c (k / 2) | .Y => c (k / 2)) ∧
        bit B l k = (match l with | .X => 1 - c (k / 2) | .Y => c (k / 2)) := by
      intro l k hk h
      have h' : ¬k % 2 = 0 := by omega
      constructor <;> cases l <;> simp only [bit, SkewRestorationClock.Words.support,
        (wA k hk).1, (wA k hk).2, (wB k hk).1, (wB k hk).2, interleave, ite_eq_right h']
    refine doubled_of_placement hD hE co hne hd hA hB sA ?_ ?_
    · -- the two words differ by a turn at an odd position
      intro hturn
      have r0m : 2 * r0 + 1 ≤ 2 * m := by omega
      have h1 := bit_eq_of_isTranslate (isConnectedSkew_rotate hA) hturn .Y
        (k := 2 * r0 + 1) (by rw [span_rotate, sA]; exact r0m)
      rw [bit_rotate hA (by omega), sA] at h1
      change bit B .Y (2 * r0 + 1) = 1 - bit A .X (2 * m - (2 * r0 + 1)) at h1
      rw [(bodd .Y _ r0m (by omega)).2, (bodd .X (2 * m - (2 * r0 + 1)) (by omega) (by omega)).1]
        at h1
      have e1 : (2 * r0 + 1) / 2 = r0 := by omega
      have e2 : (2 * m - (2 * r0 + 1)) / 2 = m - 1 - r0 := by omega
      simp only [e1, e2, hc, Nat.mod_eq_of_lt r0d, ite_true, ite_eq_right hr0] at h1
      omega
    · refine placement hD hE co (d := d) (f0 := 1) (by omega) one_pos (one_dvd _) hgrid
        (fun l _ => l) (fun _ _ => 0) (fun _ _ _ => by omega)
        (fun l r l' r' hr hr' e _ => ⟨e, by omega⟩) (fun _ r hr _ => by omega)
        (fun _ r t hr => by rw [← hm]; omega) (fun _ r t hr h => by rw [← hm] at h ⊢; omega)
        hA hB sA sB (fun l r t hr h => ?_) (fun l r t hr h => ?_) (fun l k k' hk hk' hu hkk => ?_)
      · obtain rfl : r = 0 := by omega
        rw [← hm] at h
        have e : (2 * 1 * t + 0) / 2 = 1 * t + 0 := by omega
        rw [bA l _ (by omega) (by omega), e]
      · obtain rfl : r = 0 := by omega
        rw [← hm] at h
        have e : (2 * 1 * t + 0) / 2 = 1 * t + 0 := by omega
        rw [bB l _ (by omega) (by omega), e]
      · rw [← hm] at hk hk'
        have k1 : k % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one k with h | h
          · exact absurd ⟨rfl, by rw [mul_one, h]⟩ (hu l 0 one_pos)
          · exact h
        have k1' : k' % 2 = 1 := by
          rw [← Nat.mod_mod_of_dvd k' (dvd_mul_right 2 d), ← hkk,
            Nat.mod_mod_of_dvd k (dvd_mul_right 2 d), k1]
        have ec : c (k / 2) = c (k' / 2) := by
          have e : k / 2 % d = k' / 2 % d := by
            rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, hkk]
          simp only [hc, e]
        rw [(bodd l k hk k1).2, (bodd l k' hk' k1').1, ec]
  -- two old positions on four new ones
  · obtain ⟨d2, m1⟩ := hex
    set T := m / 2 with hT
    have mT : m = 2 * T + 1 := by omega
    have D2 : 2 ≤ D0 := d2 ▸ dle
    have m4 : 4 < m := by omega
    -- position one of the two words agrees
    have agree1 : ∀ l, bit E l 1 = bit D l 1 := by
      have u1 : uA hE 1 = uA hD 1 := hlt 1 (by omega)
      have v1 : vA hE 1 = vA hD 1 := by
        unfold vA heat
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [hlt j (by omega)]
      have hY : (1 ∈ boundaryY E ↔ 1 ∈ boundaryY D) := by
        rw [← uA_ne_zero_iff hE, ← uA_ne_zero_iff hD, u1]
      have hX : (1 ∈ boundaryX E ↔ 1 ∈ boundaryX D) := by
        rw [← vA_eq_zero_iff hE (by omega), ← vA_eq_zero_iff hD (by omega), v1]
      simp only [boundaryX, boundaryY, mem_filter, mem_range, sE, ← hm] at hX hY
      have bD := (closedWord_wordX_wordY hD).binary_le (k := 1) (by omega)
      have bE := (closedWord_wordX_wordY hE).binary_le (k := 1) (by omega)
      intro l
      cases l <;> simp only [bit, SkewRestorationClock.Words.support] <;> omega
    -- the label of the old position one which is occupied
    have cw := closedWord_wordX_wordY hD
    rw [← hm] at cw
    have htD : ∀ i, wordHeight (wordX D) (wordY D) (i + 1)
        = wordHeight (wordX D) (wordY D) i + bit D .X (i + 1) + bit D .Y (i + 1) - 1 := by
      intro i
      rw [wordHeight_succ]
      simp only [bit, SkewRestorationClock.Words.support]
      ring
    have ht0 : wordHeight (wordX D) (wordY D) 0 = 1 := by
      rw [wordHeight_zero, cw.cap_zero.1, cw.cap_zero.2, sub_zero]
    obtain ⟨σ, hσ⟩ : ∃ σ : Label, bit D σ 1 = 1 := by
      have h1 := cw.height_pos 1 (by omega)
      rw [show (1 : ℕ) = 0 + 1 by rfl, htD, ht0] at h1
      rcases binD D hD .X 1 (by omega) with hx | hx
      · rcases binD D hD .Y 1 (by omega) with hy | hy
        · rw [show (0 : ℕ) + 1 = 1 by rfl, hx, hy] at h1
          omega
        · exact ⟨.Y, hy⟩
      · exact ⟨.X, hx⟩
    have σsum : ∀ i, bit D σ i + bit D σ.swap i = bit D .X i + bit D .Y i := by
      intro i
      cases σ
      exacts [rfl, add_comm _ _]
    -- the four new words
    let X4 : Diagram → ℕ → ℤ := fun C k =>
      if k % 4 = 0 then 0 else if k % 4 = 1 then 1 - bit C .Y (k / 2)
      else if k % 4 = 2 then 1 else 0
    let Y4 : Diagram → ℕ → ℤ := fun C k =>
      if k % 4 = 0 then bit C .X (k / 2) else if k % 4 = 1 then bit C σ.swap (k / 2 + 1)
      else if k % 4 = 2 then bit C σ (k / 2) else 0
    have build : ∀ (C : Diagram) (hC : IsConnectedSkew C), span C = m → bit C σ 1 = bit D σ 1 →
        ∃ A : Diagram, IsConnectedSkew A ∧ span A = 2 * m ∧
          ∀ k ≤ 2 * m, wordX A k = X4 C k ∧ wordY A k = Y4 C k := by
      intro C hC sC _
      have cwC := closedWord_wordX_wordY hC
      rw [sC] at cwC
      set h := wordHeight (wordX C) (wordY C) with hh
      have htC : ∀ i, h (i + 1) = h i + bit C .X (i + 1) + bit C .Y (i + 1) - 1 := by
        intro i
        rw [hh, wordHeight_succ]
        simp only [bit, SkewRestorationClock.Words.support]
        ring
      have h0 : h 0 = 1 := by
        rw [hh, wordHeight_zero, cwC.cap_zero.1, cwC.cap_zero.2, sub_zero]
      have sw : ∀ i, bit C σ i + bit C σ.swap i = bit C .X i + bit C .Y i := by
        intro i
        cases σ
        exacts [rfl, add_comm _ _]
      let F : ℕ → ℤ := fun k => if k % 4 = 0 then h (k / 2) - bit C .Y (k / 2) + 1
        else if k % 4 = 1 then h (k / 2) + bit C σ.swap (k / 2 + 1) else h (k / 2)
      have Fk : ∀ k, wordHeight (X4 C) (Y4 C) k = F k := by
        intro k
        induction k with
        | zero =>
          simp only [wordHeight_zero, X4, Y4, F, Nat.zero_mod, ite_true, Nat.zero_div,
            bit_zero, h0]
          ring
        | succ k ih =>
          rw [wordHeight_succ, ih]
          obtain ⟨t, r, r4, rfl⟩ : ∃ t r, r < 4 ∧ k = 4 * t + r :=
            ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ _).symm⟩
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · have a1 : (4 * t + 0) % 4 = 0 := by omega
            have a2 : (4 * t + 0 + 1) % 4 = 1 := by omega
            have b1 : (4 * t + 0) / 2 = 2 * t := by omega
            have b2 : (4 * t + 0 + 1) / 2 = 2 * t := by omega
            simp only [F, X4, Y4, a1, a2, b1, b2, ite_true, one_ne_zero, ite_false]
            ring
          · have a1 : (4 * t + 1) % 4 = 1 := by omega
            have a2 : (4 * t + 1 + 1) % 4 = 2 := by omega
            have b1 : (4 * t + 1) / 2 = 2 * t := by omega
            have b2 : (4 * t + 1 + 1) / 2 = 2 * t + 1 := by omega
            simp only [F, X4, Y4, a1, a2, b1, b2, ite_true, ite_false, one_ne_zero,
              OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
            have e1 := htC (2 * t)
            have e2 := sw (2 * t + 1)
            omega
          · have a1 : (4 * t + 2) % 4 = 2 := by omega
            have a2 : (4 * t + 2 + 1) % 4 = 3 := by omega
            have b1 : (4 * t + 2) / 2 = 2 * t + 1 := by omega
            have b2 : (4 * t + 2 + 1) / 2 = 2 * t + 1 := by omega
            simp only [F, X4, Y4, a1, a2, b1, b2, ite_false, OfNat.ofNat_ne_zero,
              OfNat.ofNat_ne_one, Nat.reduceEqDiff]
            ring
          · have a1 : (4 * t + 3) % 4 = 3 := by omega
            have a2 : (4 * t + 3 + 1) % 4 = 0 := by omega
            have b1 : (4 * t + 3) / 2 = 2 * t + 1 := by omega
            have b2 : (4 * t + 3 + 1) / 2 = 2 * t + 1 + 1 := by omega
            simp only [F, X4, Y4, a1, a2, b1, b2, ite_true, ite_false, OfNat.ofNat_ne_zero,
              OfNat.ofNat_ne_one]
            have e1 := htC (2 * t + 1)
            omega
      have bin : ∀ (l : Label) i, i ≤ m → bit C l i = 0 ∨ bit C l i = 1 := fun l i hi =>
        binD C hC l i (by omega)
      have e2m : (2 * m) % 4 = 2 := by omega
      have h2m : (2 * m) / 2 = m := by omega
      have zspan : ∀ l, bit C l m = 0 := fun l => by rw [← sC]; exact bit_span hC l
      have closed : ClosedWord (2 * m) (X4 C) (Y4 C) := by
        refine ⟨by omega, ?_, ?_, fun k hk hk2 => ?_, fun k hk => ?_, ?_⟩
        · simp only [X4, Y4, Nat.zero_mod, ite_true, Nat.zero_div, bit_zero, and_self]
        · simp only [X4, Y4, e2m, h2m, zspan, ite_false, OfNat.ofNat_ne_zero,
            OfNat.ofNat_ne_one, ite_true, and_self]
        · have i1 : k / 2 ≤ m := by omega
          simp only [X4, Y4]
          split_ifs with c1 c2 c3
          · exact ⟨Or.inl rfl, bin _ _ i1⟩
          · have i2 : k / 2 + 1 ≤ m := by omega
            have := bin .Y _ i1
            exact ⟨by omega, bin _ _ i2⟩
          · exact ⟨Or.inr rfl, bin _ _ i1⟩
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · rw [Fk]
          simp only [F]
          split_ifs with c1 c2
          · have i1 : k / 2 < m := by omega
            rcases Nat.eq_zero_or_pos k with rfl | k0
            · simp only [Nat.zero_div, h0, bit_zero]
              omega
            have e : k / 2 = (k / 2 - 1) + 1 := by omega
            have e1 := htC (k / 2 - 1)
            rw [← e] at e1
            have p1 := cwC.height_pos (k / 2 - 1) (by omega)
            rw [← hh] at p1
            have := bin .X _ i1.le
            omega
          · have i1 : k / 2 < m := by omega
            have p1 := cwC.height_pos (k / 2) i1
            rw [← hh] at p1
            have := bin σ.swap (k / 2 + 1) (by omega)
            omega
          · exact cwC.height_pos (k / 2) (by omega)
        · rw [Fk]
          simp only [F, e2m, h2m, ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
          exact cwC.height_span
      obtain ⟨A, hA, sA, w, -⟩ := exists_connectedSkew_of_closedWord closed
      exact ⟨A, hA, sA, w⟩
    obtain ⟨A, hA, sA, wA⟩ := build D hD hm.symm rfl
    obtain ⟨B, hB, sB, wB⟩ := build E hE sE (agree1 σ)
    -- the placement
    let lab : Label → ℕ → Label := fun l r => if r = 0 then l.swap else .Y
    let o : Label → ℕ → ℕ := fun l r =>
      if r = 0 then (if l = .X then 0 else 1) else (if l = σ then 2 else 1)
    have vals : ∀ (C A : Diagram), (∀ k ≤ 2 * m, wordX A k = X4 C k ∧ wordY A k = Y4 C k) →
        ∀ l r t, r < 2 → 2 * t + r ≤ m →
          bit A (lab l r) (2 * 2 * t + o l r) = bit C l (2 * t + r) := by
      intro C A w l r t hr h
      have c1 : (2 * 2 * t + 0) % 4 = 0 ∧ (2 * 2 * t + 0) / 2 = 2 * t + 0 := by omega
      have c2 : (2 * 2 * t + 1) % 4 = 1 ∧ (2 * 2 * t + 1) / 2 = 2 * t + 0 := by omega
      have c3 : (2 * 2 * t + 2) % 4 = 2 ∧ (2 * 2 * t + 2) / 2 = 2 * t + 1 := by omega
      have c4 : (2 * 2 * t + 1) / 2 + 1 = 2 * t + 1 := by omega
      have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl
      · cases l
        · have hk : 2 * 2 * t + 0 ≤ 2 * m := by omega
          have e : bit A .Y (2 * 2 * t + 0) = bit C .X (2 * t + 0) := by
            change wordY A _ = _
            rw [(w _ hk).2]
            simp only [Y4, c1.1, c1.2, ite_true]
          exact e
        · have hk : 2 * 2 * t + 1 ≤ 2 * m := by omega
          have e : bit A .X (2 * 2 * t + 1) = bit C .Y (2 * t + 0) := by
            change 1 - wordX A _ = _
            rw [(w _ hk).1]
            simp only [X4, c2.1, c2.2, one_ne_zero, ite_false, ite_true, sub_sub_cancel]
          exact e
      · have two : bit A .Y (2 * 2 * t + 2) = bit C σ (2 * t + 1) := by
          have hk : 2 * 2 * t + 2 ≤ 2 * m := by omega
          change wordY A _ = _
          rw [(w _ hk).2]
          simp only [Y4, c3.1, c3.2, ite_true, ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        have one : bit A .Y (2 * 2 * t + 1) = bit C σ.swap (2 * t + 1) := by
          have hk : 2 * 2 * t + 1 ≤ 2 * m := by omega
          change wordY A _ = _
          rw [(w _ hk).2]
          simp only [Y4, c2.1, c4, one_ne_zero, ite_false, ite_true]
        change bit A .Y (2 * 2 * t + if l = σ then 2 else 1) = _
        split_ifs with hl
        · rw [two, hl]
        · have : l = σ.swap := by
            revert hl
            cases l <;> cases σ <;> simp [Label.swap]
          rw [one, this]
    refine doubled_of_placement hD hE co hne hd hA hB sA ?_ ?_
    · intro hturn
      have h2 : (2 : ℕ) ≤ 2 * m := by omega
      have h1 := bit_eq_of_isTranslate (isConnectedSkew_rotate hA) hturn .Y (k := 2)
        (by rw [span_rotate, sA]; exact h2)
      rw [bit_rotate hA (by omega), sA] at h1
      change bit B .Y 2 = 1 - bit A .X (2 * m - 2) at h1
      have b1 : bit B .Y 2 = 1 := by
        change wordY B 2 = 1
        rw [(wB 2 h2).2]
        simp only [Y4, show (2 : ℕ) % 4 = 2 by rfl, show (2 : ℕ) / 2 = 1 by rfl, ite_true,
          ite_false,
          OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        rw [agree1 σ, hσ]
      have b2 : bit A .X (2 * m - 2) = 1 := by
        change 1 - wordX A _ = 1
        rw [(wA _ (by omega)).1]
        have : (2 * m - 2) % 4 = 0 := by omega
        simp only [X4, this, ite_true, sub_zero]
      omega
    · have key := placement hD hE co (d := d) (f0 := 2) (by omega) two_pos (d2 ▸ dvd_rfl) hgrid
        lab o (fun l r hr => by simp only [o]; split_ifs <;> omega)
        (fun l r l' r' hr hr' e1 e2 => by
          have r2 : r = 0 ∨ r = 1 := by omega
          have r2' : r' = 0 ∨ r' = 1 := by omega
          rcases r2 with rfl | rfl <;> rcases r2' with rfl | rfl <;>
            cases l <;> cases l' <;> cases hs : σ <;>
            simp [lab, o, hs, Label.swap] at e1 e2 ⊢)
        (fun l r hr h => by
          have r2 : r = 0 ∨ r = 1 := by omega
          rcases r2 with rfl | rfl
          · rfl
          · simp only [o, one_ne_zero, ite_false] at h
            split_ifs at h)
        (fun l r t hr => by
          have r2 : r = 0 ∨ r = 1 := by omega
          rw [← hm]
          rcases r2 with rfl | rfl <;> simp only [o, one_ne_zero, ite_false, ite_true] <;>
            split_ifs <;> omega)
        (fun l r t hr h => by
          have r2 : r = 0 ∨ r = 1 := by omega
          rw [← hm] at h ⊢
          rcases r2 with rfl | rfl <;> simp only [o, one_ne_zero, ite_false, ite_true] <;>
            split_ifs <;> omega)
        hA hB sA sB
        (fun l r t hr h => vals D A wA l r t hr (hm ▸ h))
        (fun l r t hr h => vals E B wB l r t hr (hm ▸ h))
        (fun l k k' hk hk' hu hkk => by
          rw [← hm] at hk hk'
          have k4 : k % 4 = k' % 4 := by rwa [d2] at hkk
          have r4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
          have no : ∀ l0 r, r < 2 → lab l0 r = l → o l0 r = k % 4 → False :=
            fun l0 r hr e1 e2 => hu l0 r hr ⟨e1, e2⟩
          cases l
          · have : k % 4 ≠ 1 := fun c => no .Y 0 two_pos (by simp [lab, Label.swap])
              (by rw [c]; simp [o])
            have : k % 4 = 0 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
            change 1 - wordX B k = 1 - wordX A k'
            rw [(wB k hk).1, (wA k' hk').1]
            simp only [X4, ← k4]
            rcases this with c | c | c <;> simp [c]
          · have n0 : k % 4 ≠ 0 := fun c => no .X 0 two_pos (by simp [lab, Label.swap])
              (by rw [c]; simp [o])
            have n1 : k % 4 ≠ 1 := fun c => no σ.swap 1 one_lt_two (by simp [lab])
              (by rw [c]; cases σ <;> simp [o, Label.swap])
            have n2 : k % 4 ≠ 2 := fun c => no σ 1 one_lt_two (by simp [lab])
              (by rw [c]; simp [o])
            have c : k % 4 = 3 := by omega
            change wordY B k = wordY A k'
            rw [(wB k hk).2, (wA k' hk').2]
            simp [Y4, ← k4, c])
      exact key

/-- The sum over `[0, 2 M]` split by parity. -/
private theorem sum_split (g : ℕ → ℤ) (M : ℕ) :
    ∑ k ∈ range (2 * M + 1), g k
      = ∑ j ∈ range (M + 1), g (2 * j) + ∑ t ∈ range M, g (2 * t + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j => g (2 * j)) (M + 1), sum_range_succ (fun t => g (2 * t + 1)) M,
      show 2 * M + 1 + 1 = 2 * (M + 1) by ring]
    ring

/-- **Turned outers in the later case.**  At `2 span D < span A` they are doubled and the induction
applies; otherwise the mark has pitch `2` and width `0`, and the composite on the turned outer is
the turn of the given word. -/
theorem turnedOuters (hP : PitchStatement) (N : ℕ) : TurnedOuters N := by
  intro _ A B h _ ih χ E f hχ hχ' hch hch' hper hf co hne hr hd1
  have hD := hχ.1
  have hE := hχ'.1
  obtain ⟨hspanA, hM, -, hwf⟩ := chart_numbers hχ hch hper
  set M := span χ.D with hMdef
  have M0 : 0 < M := span_pos hD
  have sE : span E = M := (coequal_invariants hD hE co).1.symm
  by_cases hlt : 2 * M < span A
  · obtain ⟨A', B', h', sA', hdiv, ht⟩ := exists_doubled hD hE co hne hd1
    refine ht ?_
    rw [← hdiv]
    exact ih A' B' h' (by rw [sA', ← hMdef]; exact hlt) (by rw [hdiv]; omega)
  exfalso
  obtain ⟨w, pY, pX, hw, -, -, hspanF, -, Fr, -, -⟩ := exists_frame hP hχ hch hper
  rw [← hMdef] at hspanF Fr
  have h2 : M * 2 ≤ M * f := Nat.mul_le_mul_left _ hf
  have w0 : w = 0 := by omega
  have f2 : f = 2 := by
    by_contra c
    have h3 : M * 3 ≤ M * f := Nat.mul_le_mul_left _ (by omega)
    omega
  subst w0 f2
  have sA : span A = 2 * M := by omega
  have sB : span B = 2 * M := (coequal_invariants h.left h.right h.coequal).1.symm.trans sA
  have pY0 : pY.2 = 0 := Nat.le_zero.1 Fr.leY
  have pX0 : pX.2 = 0 := Nat.le_zero.1 Fr.leX
  have labs : pY.1 ≠ pX.1 := fun c => Fr.ne (Prod.ext c (pY0.trans pX0.symm))
  have pXs : pX.1 = pY.1.swap := by
    revert labs
    cases pY.1 <;> cases pX.1 <;> simp [Label.swap]
  -- the words of the two composites
  have reads : ∀ (P Q : Diagram), IsConnectedSkew Q → span Q = M → span P = 2 * M →
      IsTranslate (χ.ω.compose Q) P →
      (∀ j ≤ M, bit P pY.1 (2 * j) = bit Q .Y j ∧ bit P pX.1 (2 * j) = bit Q .X j) ∧
      ∀ l t, t < M → bit P l (2 * t + 1) = bit A l 1 := by
    intro P Q hQ sQ sP tr
    obtain ⟨sC, hC, port, off⟩ := Fr.comp Q hQ sQ
    have e : ∀ l k, k ≤ M * 2 + 0 → bit P l k = bit (χ.ω.compose Q) l k := fun l k hk =>
      bit_eq_of_isTranslate hC tr l (by omega)
    refine ⟨fun j hj => ?_, fun l t ht => ?_⟩
    · obtain ⟨p1, p2⟩ := port j hj
      rw [pY0, add_zero, mul_comm] at p1
      rw [pX0, add_zero, mul_comm] at p2
      exact ⟨(e _ _ (by omega)).trans p1, (e _ _ (by omega)).trans p2⟩
    · have n : ∀ p : Label × ℕ, p.2 = 0 → (l, 1) ≠ p := fun p hp c => by
        rw [← c] at hp
        exact one_ne_zero hp
      have := (off l 1 one_lt_two (n pY pY0) (n pX pX0) (2 * t + 1) (by omega) (by omega)).1
      exact (e _ _ (by omega)).trans this
  have rA := reads A χ.D hD hMdef.symm sA (by
    obtain ⟨u, hu⟩ := hch
    exact ⟨u, hu⟩)
  have rB := reads B E hE sE sB (by
    obtain ⟨u, hu⟩ := hch'
    exact ⟨u, hu⟩)
  -- the constant phase is neutral
  have neutral : bit A .X 1 + bit A .Y 1 = 1 := by
    have h0 := (closedWord_wordX_wordY h.left).height_span
    have e : ∀ (C : Diagram) (n : ℕ), wordHeight (wordX C) (wordY C) n
        = ∑ k ∈ range (n + 1), (bit C pY.1 k + bit C pX.1 k - 1) := by
      intro C n
      unfold wordHeight
      refine sum_congr rfl fun k _ => ?_
      rw [pXs]
      cases pY.1 <;> simp only [Label.swap, bit, SkewRestorationClock.Words.support] <;> ring
    have eD : wordHeight (wordX χ.D) (wordY χ.D) M
        = ∑ j ∈ range (M + 1), (bit χ.D .Y j + bit χ.D .X j - 1) := by
      unfold wordHeight
      refine sum_congr rfl fun k _ => ?_
      simp only [bit, SkewRestorationClock.Words.support]
      ring
    have hD0 := (closedWord_wordX_wordY hD).height_span
    rw [← hMdef, eD] at hD0
    rw [sA, e, sum_split] at h0
    have s1 : ∑ j ∈ range (M + 1), (bit A pY.1 (2 * j) + bit A pX.1 (2 * j) - 1) = 0 := by
      rw [← hD0]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [(rA.1 j (by omega)).1, (rA.1 j (by omega)).2]
    have s2 : ∑ t ∈ range M, (bit A pY.1 (2 * t + 1) + bit A pX.1 (2 * t + 1) - 1)
        = M * (bit A .X 1 + bit A .Y 1 - 1) := by
      rw [sum_congr rfl (g := fun _ => bit A .X 1 + bit A .Y 1 - 1), sum_const, card_range,
        nsmul_eq_mul]
      intro t ht
      rw [mem_range] at ht
      rw [rA.2 _ t ht, rA.2 _ t ht, pXs]
      cases pY.1 <;> simp only [Label.swap] <;> ring
    rw [s1, s2, zero_add] at h0
    rcases mul_eq_zero.1 h0 with c | c
    · have : M = 0 := by exact_mod_cast c
      omega
    · omega
  -- so the composite on the turned outer is the turn
  refine h.not_turn (isTranslate_of_words (isConnectedSkew_rotate h.left) h.right
    (by rw [span_rotate, sA, sB]) fun k hk => ?_)
  rw [span_rotate, sA] at hk
  have eqbit : ∀ l, bit B l k = bit (rotate A) l k := by
    intro l
    rw [bit_rotate h.left (by omega), sA]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj : j ≤ M := by omega
      have e2 : 2 * M - 2 * j = 2 * (M - j) := by omega
      have turnE : ∀ l0 : Label, bit E l0 j = 1 - bit χ.D l0.swap (M - j) := by
        intro l0
        rw [bit_eq_of_isTranslate (isConnectedSkew_rotate hD) hr l0
          (by rw [span_rotate, ← hMdef]; exact hj), bit_rotate hD (by omega), ← hMdef]
      have hl : l = pY.1 ∨ l = pX.1 := by
        rw [pXs]
        cases l <;> cases pY.1 <;> simp [Label.swap]
      have s1 : pY.1.swap = pX.1 := pXs.symm
      have s2 : pX.1.swap = pY.1 := by rw [pXs]; cases pY.1 <;> rfl
      rw [e2]
      rcases hl with rfl | rfl
      · rw [(rB.1 j hj).1, s1, (rA.1 _ (by omega)).2, turnE]
        rfl
      · rw [(rB.1 j hj).2, s2, (rA.1 _ (by omega)).1, turnE]
        rfl
    · have hj : j < M := by omega
      have e2 : 2 * M - (2 * j + 1) = 2 * (M - 1 - j) + 1 := by omega
      rw [e2, rB.2 l j hj, rA.2 _ _ (by omega)]
      cases l <;> simp only [Label.swap] <;> omega
  have x := eqbit .X
  have y := eqbit .Y
  simp only [bit, SkewRestorationClock.Words.support] at x y
  exact ⟨by omega, by omega⟩

/-- **`lem:smaller-grid` from its earlier case.**  Conditional on three statements of the companion
paper. -/
theorem smallerGrid_of_earlier (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (hearly : EarlierCaseStatement N) :
    SmallerGridStatement N :=
  smallerGrid_of_earlier_of_outers hP hfix hfaith hearly (turnedOuters hP N)

/-- **The grid for a pair of less than half the bound**, turns included: the smaller grid applied
to the doubled pair. -/
theorem grid_of_two_span_lt {N : ℕ} (hsmall : SmallerGridStatement N) (hN : OrientedBelow N)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (co : cellSchur D = cellSchur E)
    (hne : ¬IsTranslate D E) (hsp : 2 * span D < N) (hd : 1 < gridDivisor hD hE) :
    CommonTemplate (gridDivisor hD hE) D E := by
  obtain ⟨A, B, h, sA, hdiv, ht⟩ := exists_doubled hD hE co hne hd
  refine ht ?_
  rw [← hdiv]
  exact hsmall hN A B h (sA ▸ hsp) (by rw [hdiv]; omega)

/-- The hypotheses of `exists_doubled` are satisfiable: the span-`9` composites double to a
nonrotation pair of span `18`.  Conditional on three statements of the companion paper, through the
divisor of the composites. -/
theorem exists_doubled_witness (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) :
    ∃ (A B : Diagram) (_ : IsNonrotationPair A B), span A = 18 := by
  obtain ⟨A, B, h, sA, -⟩ := exists_doubled Witness.isConnectedSkew_A Witness.isConnectedSkew_B
    Witness.cellSchur_eq Witness.isNonrotationPair.not_same
    (Witness.three_dvd_gridDivisor hP hfix hfaith).2
  exact ⟨A, B, h, by rw [sA, Witness.span_A]⟩

end SkewExistenceAyb.Grids
