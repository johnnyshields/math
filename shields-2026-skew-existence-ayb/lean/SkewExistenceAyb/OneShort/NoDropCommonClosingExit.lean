/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropNaturalHeadEntrance
import SkewExistenceAyb.Induction.EditedCoequal

/-! Actual suffixes and the terminal residual at the common crossing-item closing. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- At the true common closing, the two turned suffix-prefix diagrams exist at strictly smaller
span.  Their coequality is not asserted: the terminal identity retains its full actual loss sum,
and the two-loss edit hypothesis is incompatible with the present branch. -/
theorem common_closing_suffixes_and_terminal_residual {F B : Diagram} {N m n Q t q₀ d : ℕ}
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
    (empty : CaseA (boxX X' m φ) (m : ℤ) Q Q) (notCut : ¬IsCut F (N - m)) :
    ∃ (a z : ℕ) (P U : Diagram) (hP : IsConnectedSkew P) (hU : IsConnectedSkew U),
      1 ≤ a ∧ a ≤ N - m ∧ N - m < z ∧ z < Q ∧ z < N ∧
      IsCut F z ∧ IsCut B z ∧ span P = N - z ∧ span U = N - z ∧ N - z < N ∧
      (∀ l k, k ≤ N - z - 1 → Induction.signal hP l k =
        Induction.signal (isConnectedSkew_rotate h.left) l k) ∧
      (∀ l k, k ≤ N - z - 1 → Induction.signal hU l k =
        Induction.signal (isConnectedSkew_rotate h.right) l k) ∧
      (IsTranslate P U ∨ ∃ k, 0 < k ∧ k < N - z ∧
        uA (isConnectedSkew_rotate h.left) k ≠ uA (isConnectedSkew_rotate h.right) k ∧
        ∀ i < k, uA (isConnectedSkew_rotate h.left) i =
          uA (isConnectedSkew_rotate h.right) i) ∧
      (∀ v ∈ losses F B, Q ≤ v.2) ∧ (∀ v ∈ losses B F, Q ≤ v.2) ∧
      (∀ x w : Label × ℕ, losses F B ≠ {x, w}) ∧
      (∃ v ∈ losses F B, 2 ≤ ((losses F B).erase v).card ∧
        (if v.1 = .Y then uA h.left v.2 * vA hU (N - v.2)
          else -(vA h.left v.2 * uA hU (N - v.2))) +
        (∑ w ∈ (losses F B).erase v,
          (if w.1 = .Y then uA h.left w.2 * vA hU (N - w.2)
          else -(vA h.left w.2 * uA hU (N - w.2)))) = 0) ∧
      (∑ v ∈ (losses F B).filter (fun v => z < v.2),
        (if v.1 = .Y then uA h.left v.2 * vA (isConnectedSkew_rotate h.right) (N - v.2)
        else -(vA h.left v.2 * uA (isConnectedSkew_rotate h.right) (N - v.2)))) = 0 ∧
      (∑ v ∈ losses F B,
        (if v.1 = .Y then uA h.left v.2 * vA hU (N - v.2)
        else -(vA h.left v.2 * uA hU (N - v.2)))) = 0 ∧
      (∑ v ∈ losses B F,
        (if v.1 = .Y then uA h.right v.2 * vA hP (N - v.2)
        else -(vA h.right v.2 * uA hP (N - v.2)))) = 0 := by
  obtain ⟨Ψ, S, _, _, _, _, _, _, cuts | crossing⟩ :=
    no_drop_caseA_full_entrance FM OB pair mN nm lose data interior ch low h0 h1 gcd norm T empty
  · exact (notCut cuts.1).elim
  obtain ⟨a, z, D, E, I, J, a1, aH, Hz, zQ, zN, itemF, itemB, dspan, espan, small,
    trans, nonrot, extreme, eq, notF, notB⟩ := crossing
  have Q0 := S.Q0
  have sp := S.span
  have room := S.room
  have zpos : 0 < z := by omega
  have cutF : IsCut F z := by
    have c := I.cut_right
    rwa [show a + (z - a) = z by omega] at c
  have cutB : IsCut B z := by
    have c := J.cut_right
    rwa [show a + (z - a) = z by omega] at c
  have rotF : IsCut (rotate F) (N - z - 1) := by
    refine ⟨by rw [span_rotate, h.span_left]; omega, ?_⟩
    rw [Caps.height_rotate h.left (by rw [h.span_left]; omega), h.span_left,
      show N - (N - z - 1) - 1 = z by omega]
    exact cutF.2
  have rotB : IsCut (rotate B) (N - z - 1) := by
    refine ⟨by rw [span_rotate, h.span_right]; omega, ?_⟩
    rw [Caps.height_rotate h.right (by rw [h.span_right]; omega), h.span_right,
      show N - (N - z - 1) - 1 = z by omega]
    exact cutB.2
  obtain ⟨P, hP, pspan, pSig, _, _⟩ :=
    Induction.exists_prefix (isConnectedSkew_rotate h.left) rotF.1 rotF.2
  obtain ⟨U, hU, uspan, uSig, _, _⟩ :=
    Induction.exists_prefix (isConnectedSkew_rotate h.right) rotB.1 rotB.2
  have suffixAlternative : IsTranslate P U ∨ ∃ k, 0 < k ∧ k < N - z ∧
      uA (isConnectedSkew_rotate h.left) k ≠ uA (isConnectedSkew_rotate h.right) k ∧
      ∀ i < k, uA (isConnectedSkew_rotate h.left) i =
        uA (isConnectedSkew_rotate h.right) i := by
    classical
    by_cases transSuffix : IsTranslate P U
    · exact Or.inl transSuffix
    right
    have neq : uA hP ≠ uA hU := fun e => transSuffix
      (eq_translate_of_uA_eq hP hU (by omega) e)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp neq
    have ex : ∃ k, uA hP k ≠ uA hU k := ⟨k, hk⟩
    let k := Nat.find ex
    have bad : uA hP k ≠ uA hU k := Nat.find_spec ex
    have k0 : 0 < k := by
      by_contra c
      have kz : k = 0 := by omega
      apply bad
      rw [kz, uA_zero, uA_zero]
    have klt : k < N - z := by
      by_contra c
      have p0 := uA_of_le hP (show span P ≤ k by omega)
      have u0 := uA_of_le hU (show span U ≤ k by omega)
      exact bad (p0.trans u0.symm)
    have sigP : ∀ i < N - z, uA hP i = uA (isConnectedSkew_rotate h.left) i := by
      intro i hi
      exact pSig .Y i (by omega)
    have sigU : ∀ i < N - z, uA hU i = uA (isConnectedSkew_rotate h.right) i := by
      intro i hi
      exact uSig .Y i (by omega)
    refine ⟨k, k0, klt, ?_, ?_⟩
    · rw [← sigP k klt, ← sigU k klt]
      exact bad
    · intro i ik
      rw [← sigP i (by omega), ← sigU i (by omega)]
      by_contra ne
      exact Nat.find_min ex ik ne
  have after : ∀ v ∈ losses F B, Q ≤ v.2 := by
    intro v hv
    by_contra bad
    have w := initial_words_agree h Q0 (by omega) S.lag v.2 (by omega)
    rw [losses, Finset.mem_filter] at hv
    have p := hv.2
    cases hvlabel : v.1 <;> simp only [hvlabel, support] at p <;> omega
  have afterBack : ∀ v ∈ losses B F, Q ≤ v.2 := by
    intro v hv
    by_contra bad
    have w := initial_words_agree h Q0 (by omega) S.lag v.2 (by omega)
    rw [losses, Finset.mem_filter] at hv
    have p := hv.2
    cases hvlabel : v.1 <;> simp only [hvlabel, support] at p <;> omega
  have noTwo : ∀ x w : Label × ℕ, losses F B ≠ {x, w} := by
    intro x w e
    have big := lose.1
    rw [e] at big
    have c := Finset.card_insert_le x ({w} : Finset (Label × ℕ))
    simp only [Finset.card_singleton] at c
    omega
  have filt : (losses F B).filter (fun v => z < v.2) = losses F B := by
    apply Finset.filter_eq_self.mpr
    intro v hv
    have := after v hv
    omega
  have terminal := loss_product h.left h.right pair.coequal
  rw [h.span_left] at terminal
  have terminalBack := loss_product h.right h.left pair.coequal.symm
  rw [h.span_right] at terminalBack
  have forwardSuffix : (∑ v ∈ losses F B,
      (if v.1 = .Y then uA h.left v.2 * vA hU (N - v.2)
      else -(vA h.left v.2 * uA hU (N - v.2)))) = 0 := by
    calc
      _ = ∑ v ∈ losses F B,
          (if v.1 = .Y then uA h.left v.2 * vA (isConnectedSkew_rotate h.right) (N - v.2)
          else -(vA h.left v.2 * uA (isConnectedSkew_rotate h.right) (N - v.2))) := by
        apply Finset.sum_congr rfl
        intro v hv
        have vQ := after v hv
        have ks : N - v.2 ≤ N - z - 1 := by omega
        have xx := uSig .X (N - v.2) ks
        have yy := uSig .Y (N - v.2) ks
        change vA hU _ = vA (isConnectedSkew_rotate h.right) _ at xx
        change uA hU _ = uA (isConnectedSkew_rotate h.right) _ at yy
        rw [xx, yy]
      _ = 0 := terminal
  have backwardSuffix : (∑ v ∈ losses B F,
      (if v.1 = .Y then uA h.right v.2 * vA hP (N - v.2)
      else -(vA h.right v.2 * uA hP (N - v.2)))) = 0 := by
    calc
      _ = ∑ v ∈ losses B F,
          (if v.1 = .Y then uA h.right v.2 * vA (isConnectedSkew_rotate h.left) (N - v.2)
          else -(vA h.right v.2 * uA (isConnectedSkew_rotate h.left) (N - v.2))) := by
        apply Finset.sum_congr rfl
        intro v hv
        have vQ := afterBack v hv
        have ks : N - v.2 ≤ N - z - 1 := by omega
        have xx := pSig .X (N - v.2) ks
        have yy := pSig .Y (N - v.2) ks
        change vA hP _ = vA (isConnectedSkew_rotate h.left) _ at xx
        change uA hP _ = uA (isConnectedSkew_rotate h.left) _ at yy
        rw [xx, yy]
      _ = 0 := terminalBack
  have crossTerm : ∃ v ∈ losses F B, 2 ≤ ((losses F B).erase v).card ∧
      (if v.1 = .Y then uA h.left v.2 * vA hU (N - v.2)
        else -(vA h.left v.2 * uA hU (N - v.2))) +
      (∑ w ∈ (losses F B).erase v,
        (if w.1 = .Y then uA h.left w.2 * vA hU (N - w.2)
        else -(vA h.left w.2 * uA hU (N - w.2)))) = 0 := by
    classical
    have pos : 0 < (losses F B).card := lt_trans (by decide : 0 < 2) lose.1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp pos
    refine ⟨v, hv, ?_, ?_⟩
    · have card := Finset.card_erase_add_one hv
      have big := lose.1
      omega
    · have split := Finset.add_sum_erase (losses F B)
        (fun v => if v.1 = .Y then uA h.left v.2 * vA hU (N - v.2)
          else -(vA h.left v.2 * uA hU (N - v.2))) hv
      rw [forwardSuffix] at split
      exact split
  refine ⟨a, z, P, U, hP, hU, a1, aH, Hz, by omega, zN, cutF, cutB,
    by omega, by omega, by omega, pSig, uSig, suffixAlternative, after, afterBack, noTwo,
    crossTerm, ?_, forwardSuffix, backwardSuffix⟩
  rw [filt]
  exact terminal

end SkewExistenceAyb.OneShort
