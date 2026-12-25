/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.SlabCorner
import SkewExistenceAyb.CoreA.SignInstance

/-!
# From identical masks to a chart

The last step of `lem:short-slab`: if the interior supports of a word of span `M b + w` have
period `b` and the two heads are separated by actual cuts (after `b - 1` and at `N - b`), then
only the two descending head positions vary, so the word has a chart at `b`.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset Components

variable {F : Diagram} {N b m r n s : ℕ}

/-- The words have period `b` on the proper positions. -/
def InteriorPeriodic (F : Diagram) (b : ℕ) : Prop :=
  ∀ ℓ i, 1 ≤ i → i + b < span F →
    word (wordX F) (wordY F) ℓ (i + b) = word (wordX F) (wordY F) ℓ i

/-- **Two descending head positions give a chart.** -/
theorem chart_of_interiorPeriodic (hF : IsConnectedSkew F) (hb : 2 ≤ b) (hm : 2 ≤ m) (hr : r < b)
    (hN : span F = m * b + r) (hper : InteriorPeriodic F b) (cut1 : heightB F (b - 1) = 1)
    (cut2 : heightB F (span F - b) = 1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  have hcw := closedWord_wordX_wordY hF
  set N := span F with hNdef
  set X := wordX F with hX
  set Y := wordY F with hY
  have hbN : b + b ≤ N := by
    have := Nat.mul_le_mul_right b hm
    omega
  have hH : ∀ k, heightB F k = wordHeight X Y k := fun _ => rfl
  rw [hH] at cut1 cut2
  have step := wordHeight_succ X Y
  have perX : ∀ i, 1 ≤ i → i + b < N → X (i + b) = X i := fun i h1 h2 => hper .X i h1 h2
  have perY : ∀ i, 1 ≤ i → i + b < N → Y (i + b) = Y i := fun i h1 h2 => hper .Y i h1 h2
  -- the height difference over one period is constant
  have diff : ∀ i, i + b < N → wordHeight X Y (i + b) - wordHeight X Y i
      = wordHeight X Y b - wordHeight X Y 0 := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.zero_add]
    | succ i ih =>
      intro h
      have h1 := ih (by omega)
      rw [show i + 1 + b = (i + b) + 1 by omega, step, step i,
        show i + b + 1 = (i + 1) + b by omega, perX (i + 1) (by omega) h,
        perY (i + 1) (by omega) h]
      omega
  have H0 : wordHeight X Y 0 = 1 := by
    rw [wordHeight_zero, hcw.cap_zero.1, hcw.cap_zero.2]
    rfl
  have Hlast : wordHeight X Y (N - 1) = 1 := by
    have h1 := hcw.height_span
    have h2 := step (N - 1)
    rw [show N - 1 + 1 = N by omega, h1, hcw.cap_span.1, hcw.cap_span.2] at h2
    omega
  have Hb : wordHeight X Y b = 1 := by
    have h1 := hcw.height_pos b (by omega)
    have h2 := hcw.height_pos (N - 1 - b) (by omega)
    have h3 := diff (N - 1 - b) (by omega)
    rw [show N - 1 - b + b = N - 1 by omega, Hlast, H0] at h3
    omega
  have Hper : ∀ i, i + b < N → wordHeight X Y (i + b) = wordHeight X Y i := by
    intro i h
    have := diff i h
    rw [Hb, H0] at this
    omega
  have Hmul : ∀ q i, i + q * b < N → wordHeight X Y (i + q * b) = wordHeight X Y i := by
    intro q
    induction q with
    | zero => intro i _; rw [Nat.zero_mul, Nat.add_zero]
    | succ q ih =>
      intro i h
      rw [Nat.succ_mul] at h ⊢
      rw [← Nat.add_assoc, Hper _ (by omega), ih i (by omega)]
  -- interior values only depend on the residue
  have wmul : ∀ ℓ q i, 1 ≤ i → i + q * b < N →
      word X Y ℓ (i + q * b) = word X Y ℓ i := by
    intro ℓ q
    induction q with
    | zero => intro i _ _; rw [Nat.zero_mul, Nat.add_zero]
    | succ q ih =>
      intro i h1 h
      rw [Nat.succ_mul] at h ⊢
      rw [← Nat.add_assoc, hper ℓ _ (by omega) (by omega), ih i h1 (by omega)]
  have rep : ∀ ℓ i, 1 ≤ i → i < N →
      word X Y ℓ i = word X Y ℓ (if i % b = 0 then b else i % b) := by
    intro ℓ i h1 h2
    have hdm := Nat.mod_add_div' i b
    split_ifs with h
    · have hq : 1 ≤ i / b := by
        rcases Nat.eq_zero_or_pos (i / b) with h0 | h0
        · rw [h0, h] at hdm
          omega
        · exact h0
      have e : b + (i / b - 1) * b = i := by
        rw [Nat.sub_one_mul]
        have := Nat.le_mul_of_pos_left b hq
        omega
      have := wmul ℓ (i / b - 1) b (by omega) (by omega)
      rwa [e] at this
    · have := wmul ℓ (i / b) (i % b) (Nat.pos_of_ne_zero h) (by omega)
      rwa [hdm] at this
  -- the two head positions carry one letter each
  have bit : ∀ k, 1 ≤ k → k < N → wordHeight X Y k = wordHeight X Y (k - 1) →
      (X k = 0 ∧ Y k = 0) ∨ (X k = 1 ∧ Y k = 1) := by
    intro k h1 h2 h
    have h3 := step (k - 1)
    rw [show k - 1 + 1 = k by omega] at h3
    obtain ⟨hx, hy⟩ := hcw.binary k h1 h2
    omega
  have hb0 := bit b (by omega) (by omega) (by rw [Hb, cut1])
  have hrbit : 0 < r → (X r = 0 ∧ Y r = 0) ∨ (X r = 1 ∧ Y r = 1) := by
    intro h0
    refine bit r h0 (by omega) ?_
    have hq : N - b = r + (m - 1) * b := by
      rw [Nat.sub_one_mul]
      have := Nat.le_mul_of_pos_left b (show 0 < m by omega)
      omega
    have h1 : wordHeight X Y r = 1 := by
      rw [← cut2, hq, Hmul (m - 1) r (by omega)]
    have h2 : wordHeight X Y (r - 1) = 1 := by
      have e : r - 1 + m * b = N - 1 := by omega
      rw [← Hlast, ← e, Hmul m (r - 1) (by omega)]
    rw [h1, h2]
  -- the two slots
  set a : Label × ℕ := if r = 0 then (.X, 0) else (if X b = 1 then .X else .Y, 0) with ha
  set a' : Label × ℕ := if r = 0 then (.Y, 0) else (if X r = 0 then .X else .Y, r) with ha'
  have sub : diagramVariesSet F b ⊆ {a, a'} := by
    rintro ⟨ℓ, ρ⟩ hmem
    unfold diagramVariesSet at hmem
    rw [mem_variesSet, ← hNdef, ← hX, ← hY] at hmem
    obtain ⟨hρ, hv⟩ := hmem
    change ρ < b at hρ
    change Varies N b X Y ℓ ρ at hv
    rw [mem_insert, mem_singleton]
    by_contra hc
    rw [not_or] at hc
    refine (not_varies_iff.2 fun i j hi hj hir hjr => ?_) hv
    set i₀ := if ρ = 0 then b else ρ with hi₀
    have mid : ∀ k, 1 ≤ k → k < N → k % b = ρ → word X Y ℓ k = word X Y ℓ i₀ := by
      intro k h1 h2 h3
      rw [rep ℓ k h1 h2, h3]
    have hNmod : N % b = r := by
      rw [hN, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    suffices key : ∀ k ≤ N, k % b = ρ → word X Y ℓ k = word X Y ℓ i₀ by
      rw [key i hi hir, key j hj hjr]
    intro k hk hkr
    by_cases h0 : k = 0
    · subst h0
      rw [Nat.zero_mod] at hkr
      subst hkr
      have e : i₀ = b := by rw [hi₀, ite_eq_left rfl]
      rw [e]
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · rw [ha, ha', ite_eq_left hr0, ite_eq_left hr0] at hc
        cases ℓ
        · exact absurd rfl hc.1
        · exact absurd rfl hc.2
      · have h1 := hc.1
        rw [ha, ite_eq_right hr0.ne'] at h1
        rcases hb0 with ⟨x0, y0⟩ | ⟨x1, y1⟩
        · rw [ite_eq_right (by rw [x0]; decide)] at h1
          cases ℓ
          · change X 0 = X b
            rw [x0, hcw.cap_zero.2]
          · exact absurd rfl h1
        · rw [ite_eq_left x1] at h1
          cases ℓ
          · exact absurd rfl h1
          · change Y 0 = Y b
            rw [y1, hcw.cap_zero.1]
    by_cases hN' : k = N
    · subst hN'
      rw [hNmod] at hkr
      subst hkr
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · rw [ha, ha', ite_eq_left hr0, ite_eq_left hr0, hr0] at hc
        cases ℓ
        · exact absurd rfl hc.1
        · exact absurd rfl hc.2
      · have e : i₀ = r := by rw [hi₀, ite_eq_right hr0.ne']
        rw [e]
        have h1 := hc.2
        rw [ha', ite_eq_right hr0.ne'] at h1
        rcases hrbit hr0 with ⟨x0, y0⟩ | ⟨x1, y1⟩
        · rw [ite_eq_left x0] at h1
          cases ℓ
          · exact absurd rfl h1
          · change Y N = Y r
            rw [y0, hcw.cap_span.1]
        · rw [ite_eq_right (by rw [x1]; decide)] at h1
          cases ℓ
          · change X N = X r
            rw [x1, hcw.cap_span.2]
          · exact absurd rfl h1
    exact mid k (by omega) (by omega) hkr
  have hV : (diagramVariesSet F b).card ≤ 2 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
  obtain ⟨-, χ, h1, h2, h3, -⟩ := two_positions hF hb hm hr hN hV
  exact ⟨χ, h1, h2, h3⟩

/-- Equal window kernels at positions one period apart give periodic supports on the window. -/
lemma word_periodic_of_window {hA : IsConnectedSkew F} {hM : span F = N}
    (w : Window hA hM s n) (w' : Window hA hM (s + b) n) (h : wK w = wK w') {i : ℕ}
    (hi : s < i) (hin : i ≤ s + n) (hib : i + b < N) (ℓ : Label) :
    word (wordX F) (wordY F) ℓ (i + b) = word (wordX F) (wordY F) ℓ i := by
  classical
  have hcw := closedWord_wordX_wordY hA
  rw [hM] at hcw
  obtain ⟨hS, hP⟩ := masks_eq_of_wK_eq w w' ⟨fun _ _ => rfl, fun _ _ => rfl⟩ h
  set j : Fin n := ⟨i - s - 1, by omega⟩ with hj
  have e1 : s + 1 + j.val = i := by simp only [hj]; omega
  have e2 : s + b + 1 + j.val = i + b := by omega
  have a := Finset.ext_iff.1 hS j
  have c := Finset.ext_iff.1 hP j
  unfold wS at a
  unfold wP at c
  rw [mem_filter, mem_filter] at a c
  simp only [mem_univ, true_and, pos_val, e1, e2] at a c
  have mY : ∀ k < N, (k ∈ boundaryY F ↔ wordY F k = 1) := fun k hk => by
    rw [boundaryY, mem_filter, mem_range]
    exact and_iff_right (by omega)
  have mX : ∀ k < N, (k ∈ boundaryX F ∧ k ≠ N ↔ wordX F k = 1) := fun k hk => by
    rw [boundaryX, mem_filter, mem_range]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨by omega, h⟩, by omega⟩⟩
  rw [mY i (by omega), mY (i + b) hib] at a
  rw [mX i (by omega), mX (i + b) hib] at c
  have b1 := hcw.binary i (by omega) (by omega)
  have b2 := hcw.binary (i + b) (by omega) hib
  cases ℓ
  · change wordX F (i + b) = wordX F i
    omega
  · change wordY F (i + b) = wordY F i
    omega

/-- **The chart from the windows**: windows one period apart with equal kernels covering the proper
positions, and the two head cuts, give a chart at `b`. -/
theorem chart_of_windows (hF : IsConnectedSkew F) (hb : 2 ≤ b) (hm : 2 ≤ m) (hr : r < b)
    (hN : span F = m * b + r)
    (hcov : ∀ i, 1 ≤ i → i + b < span F → ∃ (s n : ℕ) (w : Window hF rfl s n)
      (w' : Window hF rfl (s + b) n), s < i ∧ i ≤ s + n ∧ wK w = wK w')
    (cut1 : heightB F (b - 1) = 1) (cut2 : heightB F (span F - b) = 1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  refine chart_of_interiorPeriodic hF hb hm hr hN (fun ℓ i h1 h2 => ?_) cut1 cut2
  obtain ⟨s, n, w, w', hs, hsn, h⟩ := hcov i h1 h2
  exact word_periodic_of_window w w' h hs hsn h2 ℓ

private lemma row_connected (T : Finset ℕ) (hs : IsSkew (ribbonDiagram 4 T))
    (adj : ∀ i : Fin 3, CellAdj (ribbonPos (n := 4) T i.castSucc) (ribbonPos T i.succ) ∧
      CellAdj (ribbonPos (n := 4) T i.succ) (ribbonPos T i.castSucc)) :
    IsConnectedSkew (ribbonDiagram 4 T) := by
  refine ⟨hs, ⟨⟨ribbonPos (n := 4) T 0, mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ ribbonDiagram 4 T ∧ b ∈ ribbonDiagram 4 T ∧ CellAdj a b with hR
  have m : ∀ i, ribbonPos (n := 4) T i ∈ ribbonDiagram 4 T := fun i =>
    mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin 4,
      Relation.ReflTransGen R (ribbonPos (n := 4) T 0) (ribbonPos (n := 4) T i) ∧
      Relation.ReflTransGen R (ribbonPos (n := 4) T i) (ribbonPos (n := 4) T 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih => exact ⟨ih.1.tail ⟨m _, m _, (adj i).1⟩, .head ⟨m _, m _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact (both i).2.trans (both j).1

/-- The hypotheses of `chart_of_interiorPeriodic` hold on the row of four cells at `b = 2`. -/
theorem chart_of_interiorPeriodic_nonvacuous :
    ∃ F : Diagram, IsConnectedSkew F ∧ span F = 2 * 2 + 0 ∧ InteriorPeriodic F 2 ∧
      heightB F (2 - 1) = 1 ∧ heightB F (span F - 2) = 1 := by
  have hs : span (ribbonDiagram 4 ∅) = 4 := by decide
  refine ⟨ribbonDiagram 4 ∅, row_connected _ (by decide) (by unfold CellAdj; decide),
    hs, fun ℓ i h1 h2 => ?_, ?_, ?_⟩
  · obtain rfl : i = 1 := by omega
    cases ℓ <;> decide
  · unfold heightB wordHeight
    decide
  · rw [hs]
    unfold heightB wordHeight
    decide

end SkewExistenceAyb.Slab
