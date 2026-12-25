/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropNaturalHeadEntrance
import SkewExistenceAyb.OneShort.NoDropNaturalContinuation

/-! A physical stopped union pays post-head within-word comparisons below the lag. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset
open PowerSeries (coeff X)

/-- At cutoff `b-1`, the physical stopped union pays masks and within-word letters
only through that cutoff, even when the true stop is later. -/
theorem stopped_union_within_word_below_cutoff_with_word {F B : Diagram} {N m Q H b : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q H (b - 1)) (b0 : 0 < b) (bQ : b ≤ Q) (Hb : H < b)
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H))
    (five : 5 * Q ≤ m)
    (rows : ∀ w, 0 < w → w < b → ∀ j ≤ N, ent h.xM (Q + w) j = 0) :
    ∃ e, b - 1 ≤ e ∧ H ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      (∀ k, H < k → k ≤ e →
        wordX F (Q + k) = wordX B (Q + k) ∧ wordY F (Q + k) = wordY B (Q + k)) ∧
      Caps.labels F Q H ⊆ Caps.labels F 0 H ∧ Caps.labels B Q H ⊆ Caps.labels B 0 H ∧
      (∀ k, H < k → k < b →
        (wordX F (Q + k) = wordX F k ∧ wordY F (Q + k) = wordY F k) ∧
        (wordX B (Q + k) = wordX B k ∧ wordY B (Q + k) = wordY B k)) ∧
      ∃ (W : Diagram) (hW : IsConnectedSkew W), span W = e + 1 ∧
        (∀ k < b, uA hW k = uA h.left k) ∧
        ∀ k, H < k → k ≤ e →
          (wordX W k = wordX F (Q + k) ∧ wordY W k = wordY F (Q + k)) ∧
          (wordX W k = wordX B (Q + k) ∧ wordY W k = wordY B (Q + k)) := by
  classical
  have sp := S.span
  have Q0 := S.Q0
  have HQ := S.HP
  have room := S.room
  have tQ : b - 1 < Q := by omega
  have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
  have beforeB := (cut_transfer layer S.zero S.one sp HQ dvd_rfl le_rfl
    (Or.inl rfl) (by omega) (Or.inl S.headLo)).2
  obtain ⟨θ, θ0, inv⟩ := exists_subst_inverse S.zero S.one
  have one := natural_gain layer S.zero θ0 inv sp HQ dvd_rfl Q0 (by omega)
    S.active S.headLo headF beforeB headB
  obtain ⟨e₀, He, te, eQ, stop⟩ := stop_exists S dvd_rfl headF headB (by omega)
  obtain ⟨e, He', te', ee, cutF, cutB, words⟩ :=
    literal_tail layer S.zero S.one sp dvd_rfl S.tP S.lag le_rfl headF headB He te eQ stop
  have eQ' : e < Q + H := lt_of_le_of_lt ee eQ
  have eF : Q + e < span F := cutF.1
  have eB : Q + e < span B := cutB.1
  have eN : Q + e < N := h.span_left ▸ eF
  have tail : ∀ i j, i ≤ Q + (b - 1) → j ≤ m - Q → m < i + j →
      substXY φ (ent h.xM) i j = 0 := by
    intro i j hi hj high
    exact S.vanish i j (by omega) (by omega) high (by omega)
  let ℓ : ℕ+ := ⟨Q + H, by omega⟩
  have ell : (ℓ : ℕ) = Q + (N - m) := by dsimp [ℓ]; omega
  have coeff0 : coeff 0 (θ ^ Q) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, θ0, one_pow]
  have series : ∀ i ≤ b - 1, coeff (Q + i) (qS h.right ℓ - qS h.left ℓ) =
      ent h.xM Q (m - Q) * coeff i (θ ^ Q) := by
    intro i hi
    exact natural_weight h S.zero θ0 inv S.below S.period dvd_rfl (by omega) (by omega)
      (by omega) (by omega) (fun x y hx hy hh => tail x y (by omega) hy hh) ℓ ell
  have triv : ∀ i, 0 < i → i ≤ b - 1 → coeff i (θ ^ Q) = 0 := by
    intro i i0 it
    have z : coeff (Q + i) (qS h.right ℓ - qS h.left ℓ) = 0 := by
      rw [map_sub, h.log_row ℓ (by dsimp [ℓ]; omega) (by omega)]
      apply Finset.sum_eq_zero
      intro j hj
      have jN := Finset.mem_range.mp hj
      rw [rows i i0 (by omega) j (by omega), zero_mul]
    have w := series i it
    rw [z] at w
    exact (mul_eq_zero.mp w.symm).resolve_left S.active
  have literal : ∀ i, H < i → i ≤ e →
      (Q + i ∈ boundaryY F ↔ Q + i ∈ boundaryY B) ∧
      (Q + i ∈ boundaryX F ↔ Q + i ∈ boundaryX B) := by
    intro i hi he
    have w := words i hi he
    simp [mem_boundaryY_iff, mem_boundaryX_iff, h.span_left, h.span_right, w.1, w.2]
  obtain ⟨W, hW, Wspan, stopped, inputY, testsX, Winput⟩ :=
    stopped_power_weak h.left h.right Q Q H (b - 1) e ℓ (by dsimp [ℓ])
      (ent h.xM Q (m - Q)) (θ ^ Q) S.active coeff0 tQ (fun k hk => (S.lag k hk).symm)
      (fun k hk => qS_before_cut h.left h.span_left hk S.headLo ℓ (by dsimp [ℓ]; omega)
        (by dsimp [ℓ]; omega))
      (natural_low h S.below (by omega) (by omega) ℓ ell) series te' He' eQ' eF eB
      S.headLo.2 cutF.2 one literal
  have inputEq : ∀ k ≤ b - 1, uA hW k = uA h.left k := by
    intro k hk
    rw [Winput k hk, PowerSeries.coeff_mul, sum_eq_single (0, k)]
    · rw [coeff0, one_mul, uS, PowerSeries.coeff_mk]
    · rintro ⟨a, b⟩ hab hne
      rw [HasAntidiagonal.mem_antidiagonal] at hab
      have a0 : 0 < a := by
        rcases Nat.eq_zero_or_pos a with rfl | a0
        · exact absurd (show (0, b) = (0, k) by congr 1; omega) hne
        · exact a0
      rw [triv a a0 (by omega), zero_mul]
    · exact fun bad => absurd (HasAntidiagonal.mem_antidiagonal.2 (Nat.zero_add k)) bad
  have masks := Caps.labels_eq_iff.mp
    (Caps.labels_of_uA_eq hW h.left (c := b - 1)
      (by rw [Wspan]; omega) (by rw [h.span_left]; omega) inputEq)
  have initialMasks := Caps.labels_eq_iff.mp
    (Caps.labels_of_uA_eq h.left h.right (c := b - 1)
      (by rw [h.span_left]; omega) (by rw [h.span_right]; omega)
      (fun i hi => S.lag i (by omega)))
  have contain : ∀ A, (A = F ∨ A = B) → Caps.labels A Q H ⊆ Caps.labels A 0 H := by
    intro A which v hv
    obtain ⟨i, bit⟩ := v
    have iH : i ≤ H := Caps.le_of_mem_labels hv
    have iQ : i ≤ b - 1 := by omega
    have own := masks i iQ
    have both := initialMasks i iQ
    simp only [zero_add] at own both
    have initY : i ∈ boundaryY W ↔ i ∈ boundaryY A := by
      rcases which with rfl | rfl
      · exact own.1
      · exact own.1.trans both.1
    have initX : i ∈ boundaryX W ↔ i ∈ boundaryX A := by
      rcases which with rfl | rfl
      · exact own.2
      · exact own.2.trans both.2
    cases bit
    · rw [Caps.mem_labels_false] at hv ⊢
      refine ⟨iH, ?_⟩
      have noW : i ∉ boundaryX W := by
        by_cases i0 : i = 0
        · subst i
          simp [mem_boundaryX_iff, wordX_zero]
        · intro wi
          have wb := (testsX i (by omega) (by omega)).mp wi
          rcases which with rfl | rfl
          · exact hv.2 wb.1
          · exact hv.2 wb.2
      have noA : i ∉ boundaryX A := fun ai => noW (initX.mpr ai)
      simpa only [zero_add] using noA
    · rw [Caps.mem_labels_true] at hv ⊢
      refine ⟨iH, ?_⟩
      have wy : i ∈ boundaryY W := (inputY i (by omega)).mpr (by
        rcases which with rfl | rfl
        · exact Or.inl hv.2
        · exact Or.inr hv.2)
      have ay : i ∈ boundaryY A := initY.mp wy
      simpa only [zero_add] using ay
  have Wpost : ∀ k, H < k → k ≤ e →
      (wordX W k = wordX F (Q + k) ∧ wordY W k = wordY F (Q + k)) ∧
      (wordX W k = wordX B (Q + k) ∧ wordY W k = wordY B (Q + k)) := by
    intro k Hk ke
    have lit := literal k Hk ke
    have y : k ∈ boundaryY W ↔ Q + k ∈ boundaryY F := by
      rw [inputY k ke]
      exact or_iff_left_of_imp lit.1.mpr
    have x : k ∈ boundaryX W ↔ Q + k ∈ boundaryX F := by
      rw [testsX k (by omega) ke]
      exact and_iff_left_of_imp lit.2.mp
    rw [mem_boundaryX_iff, mem_boundaryX_iff, Wspan, h.span_left] at x
    rw [mem_boundaryY_iff, mem_boundaryY_iff, Wspan, h.span_left] at y
    have w0 := (closedWord_wordX_wordY hW).binary_le (k := k) (by rw [Wspan]; omega)
    have w1 := (closedWord_wordX_wordY h.left).binary_le (k := Q + k)
      (by rw [h.span_left]; omega)
    have wx : wordX W k = wordX F (Q + k) := by omega
    have wy : wordY W k = wordY F (Q + k) := by omega
    have pair := words k Hk ke
    exact ⟨⟨wx, wy⟩, ⟨wx.trans pair.1, wy.trans pair.2⟩⟩
  refine ⟨e, te', He', eQ', cutF, cutB, words, contain F (Or.inl rfl),
    contain B (Or.inr rfl), ?_, W, hW, Wspan, (fun k kb => inputEq k (by omega)), Wpost⟩
  intro k Hk kb
  have ke : k ≤ e := by omega
  have mk := masks k (by omega)
  simp only [zero_add] at mk
  have lit := literal k Hk ke
  have wY := inputY k ke
  have wX := testsX k (by omega) ke
  have yF : k ∈ boundaryY F ↔ Q + k ∈ boundaryY F := by
    rw [← mk.1, wY]
    exact or_iff_left_of_imp lit.1.mpr
  have xF : k ∈ boundaryX F ↔ Q + k ∈ boundaryX F := by
    rw [← mk.2, wX]
    exact and_iff_left_of_imp lit.2.mp
  have w0 := (closedWord_wordX_wordY h.left).binary_le (k := k) (by rw [h.span_left]; omega)
  have w1 := (closedWord_wordX_wordY h.left).binary_le (k := Q + k) (by rw [h.span_left]; omega)
  rw [mem_boundaryX_iff, mem_boundaryX_iff, h.span_left] at xF
  rw [mem_boundaryY_iff, mem_boundaryY_iff, h.span_left] at yF
  have x : wordX F (Q + k) = wordX F k := by omega
  have y : wordY F (Q + k) = wordY F k := by omega
  have initial := initial_words_agree h Q0 (by omega) S.lag k (by omega)
  have next := words k Hk ke
  exact ⟨⟨x, y⟩, by rw [← next.1, x, initial.1], by rw [← next.2, y, initial.2]⟩

/-- The cutoff-generic output, projected from the same stopped-word construction. -/
theorem stopped_union_within_word_below_cutoff {F B : Diagram} {N m Q H b : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q H (b - 1)) (b0 : 0 < b) (bQ : b ≤ Q) (Hb : H < b)
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H))
    (five : 5 * Q ≤ m)
    (rows : ∀ w, 0 < w → w < b → ∀ j ≤ N, ent h.xM (Q + w) j = 0) :
    ∃ e, b - 1 ≤ e ∧ H ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      (∀ k, H < k → k ≤ e →
        wordX F (Q + k) = wordX B (Q + k) ∧ wordY F (Q + k) = wordY B (Q + k)) ∧
      Caps.labels F Q H ⊆ Caps.labels F 0 H ∧ Caps.labels B Q H ⊆ Caps.labels B 0 H ∧
      ∀ k, H < k → k < b →
        (wordX F (Q + k) = wordX F k ∧ wordY F (Q + k) = wordY F k) ∧
        (wordX B (Q + k) = wordX B k ∧ wordY B (Q + k) = wordY B k) := by
  obtain ⟨e, eb, he, bound, cutF, cutB, literal, maskF, maskB, compared, W, hW, spanW, low, post⟩ :=
    stopped_union_within_word_below_cutoff_with_word S b0 bQ Hb headF headB five rows
  exact ⟨e, eb, he, bound, cutF, cutB, literal, maskF, maskB, compared⟩

/-- The original full-lag conclusion, projected from the cutoff-generic proof. -/
theorem stopped_union_within_word_below_lag {F B : Diagram} {N m Q H : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q H (Q - 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H))
    (five : 5 * Q ≤ m)
    (rows : ∀ w, 0 < w → w < Q → ∀ j ≤ N, ent h.xM (Q + w) j = 0) :
    ∃ e, Q - 1 ≤ e ∧ H ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      Caps.labels F Q H ⊆ Caps.labels F 0 H ∧ Caps.labels B Q H ⊆ Caps.labels B 0 H ∧
      ∀ k, H < k → k < Q →
        (wordX F (Q + k) = wordX F k ∧ wordY F (Q + k) = wordY F k) ∧
        (wordX B (Q + k) = wordX B k ∧ wordY B (Q + k) = wordY B k) := by
  obtain ⟨e, eb, he, bound, cutF, cutB, words, maskF, maskB, compared⟩ :=
    stopped_union_within_word_below_cutoff S S.Q0 le_rfl S.HP headF headB five rows
  exact ⟨e, eb, he, bound, cutF, cutB, maskF, maskB, compared⟩

/-- On the full same-table `CaseA` entrance with the two initial cuts, the actual stopped-power
union pays every within-word post-head comparison below `Q` on both direct words. The real
initial cut at `Q-1` then gives the complete continuation field with `L=Q`. -/
theorem caseA_cut_present_continuation_below_lag
    {F B : Diagram} {N m n Q t q₀ d : ℕ}
    {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField}
    (FM : FirstMarkBelow N) (OB : OrientedBelow N) (pair : IsNonrotationPair F B)
    (mN : m < N) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n)))
    (empty : CaseA (boxX X' m φ) (m : ℤ) Q Q)
    (initialF : IsCut F (N - m)) (initialB : IsCut B (N - m)) :
    ∃ e, Q - 1 ≤ e ∧ N - m ≤ e ∧ e < Q + (N - m) ∧
      IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      ((m - n : ℕ) : ℤ) < d ∧ IsCut F (N - m) ∧ IsCut B (N - m) ∧
      NaturalHead F N Q (N - m) Q ∧ NaturalHead B N Q (N - m) Q ∧
      (∀ k, N - m < k → k < Q →
        (wordX F (Q + k) = wordX F k ∧ wordY F (Q + k) = wordY F k) ∧
        (wordX B (Q + k) = wordX B k ∧ wordY B (Q + k) = wordY B k)) ∧
      (∀ A, A = F ∨ A = B →
        ∃ L, L = Q ∧ N - m < L ∧ Q ≤ L ∧ Q + L ≤ N ∧ IsCut A (L - 1) ∧
          (∀ k, N - m < k → k < L → wordX A (Q + k) = wordX A k ∧
            wordY A (Q + k) = wordY A k) ∧
          ∀ a z, IsPositiveItem (wordX A) (wordY A) a z → a < Q → z < L) := by
  obtain ⟨Ψ, S, _, _, displacement, five, rows, cuts, _⟩ :=
    no_drop_caseA_full_entrance FM OB pair mN nm lose data interior ch low h0 h1 gcd norm T empty
  have headF := (cuts F (Or.inl rfl)).2
  have headB := (cuts B (Or.inr (Or.inl rfl))).2
  obtain ⟨e, eQ, He, bound, cutF, cutB, containedF, containedB, compared⟩ :=
    stopped_union_within_word_below_lag S headF headB five rows
  have continuations : ∀ A, A = F ∨ A = B →
      ∃ L, L = Q ∧ N - m < L ∧ Q ≤ L ∧ Q + L ≤ N ∧ IsCut A (L - 1) ∧
        (∀ k, N - m < k → k < L → wordX A (Q + k) = wordX A k ∧
          wordY A (Q + k) = wordY A k) ∧
        ∀ a z, IsPositiveItem (wordX A) (wordY A) a z → a < Q → z < L := by
    intro A which
    have before : IsCut A (Q - 1) := (cuts A (by rcases which with rfl | rfl <;> simp)).1
    have compareA : ∀ k, N - m < k → k < Q →
        wordX A (Q + k) = wordX A k ∧ wordY A (Q + k) = wordY A k := by
      intro k hk kQ
      rcases which with rfl | rfl
      · exact (compared k hk kQ).1
      · exact (compared k hk kQ).2
    refine ⟨Q, rfl, S.HP, le_rfl, by omega, before, compareA, ?_⟩
    intro a z item aQ
    by_contra bad
    have above := item.above (Q - 1) (by omega) (by omega)
    have cut := before.2
    change wordHeight (wordX A) (wordY A) (Q - 1) = 1 at cut
    omega
  have natF : NaturalHead F N Q (N - m) Q :=
    { cut_before := (cuts F (Or.inl rfl)).1.2
      cut_after := headF.2
      initial_cut := initialF.2
      contained := containedF
      continuation := by
        obtain ⟨L, _, rest⟩ := continuations F (Or.inl rfl)
        exact ⟨L, rest⟩ }
  have natB : NaturalHead B N Q (N - m) Q :=
    { cut_before := (cuts B (Or.inr (Or.inl rfl))).1.2
      cut_after := headB.2
      initial_cut := initialB.2
      contained := containedB
      continuation := by
        obtain ⟨L, _, rest⟩ := continuations B (Or.inr rfl)
        exact ⟨L, rest⟩ }
  exact ⟨e, eQ, He, bound, cutF, cutB, displacement, initialF, initialB,
    natF, natB, compared, continuations⟩

end SkewExistenceAyb.OneShort
