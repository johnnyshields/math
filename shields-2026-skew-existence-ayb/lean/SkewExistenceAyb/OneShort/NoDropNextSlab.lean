/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.WiderItem
import SkewExistenceAyb.Caps.Labels

/-! The first genuine continuation after the tied natural head. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- With clearance settled through one position after the head, the first subsequent actual cut
occurs before the lag bound and is shared. On the private part the two physical kernels agree,
and the initial-to-translated kernel discrepancy is the same on both headings. -/
theorem tied_first_next_slab {F B : Diagram} {N m Q H : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q H (H + 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) :
    ∃ e, H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      (∀ r, H < r → r < e → ¬ IsCut F (Q + r)) ∧
      (∀ r, H < r → r ≤ e → wordX F (Q + r) = wordX B (Q + r) ∧
        wordY F (Q + r) = wordY B (Q + r)) ∧
      (∃ gain loss : ℕ × Bool, gain.1 ≤ H ∧ loss.1 ≤ H ∧
        Caps.labels B Q e \ Caps.labels F Q e = {gain} ∧
        Caps.labels F Q e \ Caps.labels B Q e = {loss}) ∧
      (∀ r, H < r → r ≤ e → r < Q →
        ((r ∈ boundaryY F ↔ Q + r ∈ boundaryY F) ↔
          (r ∈ boundaryY B ↔ Q + r ∈ boundaryY B)) ∧
        ((r ∈ boundaryX F ↔ Q + r ∈ boundaryX F) ↔
          (r ∈ boundaryX B ↔ Q + r ∈ boundaryX B))) ∧
      (∀ r j, H < r → r < Q → Q + r ≤ j → j ≤ N →
        ent (cM h.right h.span_right) (Q + r) (N - j) =
          ent (cM h.left h.span_left) (Q + r) (N - j)) ∧
      ∀ r j, H < r → r < Q → Q + r ≤ j → j ≤ N →
        ent (cM h.right h.span_right) (Q + r) (N - j) -
          ent (cM h.right h.span_right) r (N - (j - Q)) =
        ent (cM h.left h.span_left) (Q + r) (N - j) -
          ent (cM h.left h.span_left) r (N - (j - Q)) := by
  classical
  have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
  have Q0 := S.Q0
  have room := S.room
  have sp := S.span
  have tQ := S.tP
  obtain ⟨e₀, He, te, eQ, stop⟩ := stop_exists S dvd_rfl headF headB (by omega)
  have ex : ∃ e, H + 1 ≤ e ∧ IsCut F (Q + e) := ⟨e₀, te, stop⟩
  let e := Nat.find ex
  have spec : H + 1 ≤ e ∧ IsCut F (Q + e) := Nat.find_spec ex
  have ee : e ≤ e₀ := Nat.find_min' ex ⟨te, stop⟩
  have eQ' : e < Q + H := lt_of_le_of_lt ee eQ
  obtain ⟨e', He', te', le, f, b, words⟩ :=
    literal_tail layer S.zero S.one sp dvd_rfl S.tP S.lag le_rfl headF headB
      (show H ≤ e by omega) spec.1 eQ' spec.2
  have e'e : e' = e := le_antisymm le (Nat.find_min' ex ⟨te', f⟩)
  subst e'
  have equal_at : ∀ i j, ent h.xM i j = 0 →
      ent (cM h.right h.span_right) i j = ent (cM h.left h.span_left) i j := by
    intro i j hz
    rw [h.ent_xM, sub_eq_zero] at hz
    exact hz
  have priv : ∀ r j, H < r → r < Q → Q + r ≤ j → j ≤ N →
      ent (cM h.right h.span_right) (Q + r) (N - j) =
        ent (cM h.left h.span_left) (Q + r) (N - j) := by
    intro r j hr rq rj jN
    exact equal_at _ _ (row_vanishes layer S.zero S.one sp dvd_rfl (by omega) (by omega) rj jN)
  refine ⟨e, spec.1, eQ', spec.2, b, ?_, words, ?_, ?_, priv, ?_⟩
  · intro r hr re cut
    exact Nat.find_min ex re ⟨by omega, cut⟩
  · have beforeB := (cut_transfer layer S.zero S.one sp S.HP dvd_rfl le_rfl
      (Or.inl rfl) (by omega) (Or.inl S.headLo)).2
    obtain ⟨θ, θ0, inv⟩ := exists_subst_inverse S.zero S.one
    have one := natural_gain layer S.zero θ0 inv sp S.HP dvd_rfl Q0 (by omega)
      S.active S.headLo headF beforeB headB
    have literal : ∀ i, H < i → i ≤ e →
        (Q + i ∈ boundaryY F ↔ Q + i ∈ boundaryY B) ∧
        (Q + i ∈ boundaryX F ↔ Q + i ∈ boundaryX B) := by
      intro i hi he
      have w := words i hi he
      simp [mem_boundaryY_iff, mem_boundaryX_iff, h.span_left, h.span_right, w.1, w.2]
    have one' := gain_of_literal (by omega : H ≤ e) one literal
    have gainCard : (Caps.labels B Q e \ Caps.labels F Q e).card = 1 := by
      rw [← Caps.sum_gain, one']
    have fCard := Caps.card_head h.left (p := Q) (c := e) Q0
      (by rw [h.span_left]; exact Nat.le_of_lt (h.span_left ▸ spec.2.1)) S.headLo.2 spec.2.2
    have bCard := Caps.card_head h.right (p := Q) (c := e) Q0
      (by rw [h.span_right]; exact Nat.le_of_lt (h.span_right ▸ b.1)) beforeB.2 b.2
    have lossCard : (Caps.labels F Q e \ Caps.labels B Q e).card = 1 := by
      have a := Finset.card_sdiff_add_card_inter (Caps.labels B Q e) (Caps.labels F Q e)
      have b' := Finset.card_sdiff_add_card_inter (Caps.labels F Q e) (Caps.labels B Q e)
      rw [Finset.inter_comm] at a
      omega
    obtain ⟨gain, hg⟩ := Finset.card_eq_one.mp gainCard
    obtain ⟨loss, hl⟩ := Finset.card_eq_one.mp lossCard
    have bound : ∀ v : ℕ × Bool, v ∈ Caps.labels B Q e \ Caps.labels F Q e ∨
        v ∈ Caps.labels F Q e \ Caps.labels B Q e → v.1 ≤ H := by
      rintro ⟨i, bit⟩ hv
      by_contra bad
      have ie : i ≤ e := by
        rcases hv with hv | hv
        · exact Caps.le_of_mem_labels (Finset.mem_sdiff.mp hv).1
        · exact Caps.le_of_mem_labels (Finset.mem_sdiff.mp hv).1
      have same := literal i (by omega) ie
      have eq : (i, bit) ∈ Caps.labels B Q e ↔ (i, bit) ∈ Caps.labels F Q e := by
        cases bit
        · rw [Caps.mem_labels_false, Caps.mem_labels_false, same.2]
        · rw [Caps.mem_labels_true, Caps.mem_labels_true, same.1]
      rcases hv with hv | hv
      · exact (Finset.mem_sdiff.mp hv).2 (eq.mp (Finset.mem_sdiff.mp hv).1)
      · exact (Finset.mem_sdiff.mp hv).2 (eq.mpr (Finset.mem_sdiff.mp hv).1)
    have gm : gain ∈ Caps.labels B Q e \ Caps.labels F Q e := by rw [hg]; simp
    have lm : loss ∈ Caps.labels F Q e \ Caps.labels B Q e := by rw [hl]; simp
    exact ⟨gain, loss, bound gain (Or.inl gm), bound loss (Or.inr lm), hg, hl⟩
  · intro r hr re rq
    have initial := Caps.labels_eq_iff.mp
      (Caps.labels_of_uA_eq h.left h.right (c := Q - 1)
        (by rw [h.span_left]; omega) (by rw [h.span_right]; omega)
        (fun k hk => S.lag k (by omega))) r (by omega)
    simp only [zero_add] at initial
    have w := words r hr re
    have nextY : Q + r ∈ boundaryY F ↔ Q + r ∈ boundaryY B := by
      simp [mem_boundaryY_iff, h.span_left, h.span_right, w.2]
    have nextX : Q + r ∈ boundaryX F ↔ Q + r ∈ boundaryX B := by
      simp [mem_boundaryX_iff, h.span_left, h.span_right, w.1]
    exact ⟨iff_congr initial.1 nextY, iff_congr initial.2 nextX⟩
  · intro r j hr rq rj jN
    have p := priv r j hr rq rj jN
    have z := rows_below_lag h (D := Q) (by omega) S.lag rq (N - (j - Q))
    have init := equal_at _ _ z
    rw [p, init]

/-- The next-slab stopping input comes from the actual `D = Q` entry and a principal square
settled through the first post-head offset; it is not a separately postulated stop. -/
theorem next_slab_stopData_of_entry {F B : Diagram} {N m n Q t q₀ : ℕ}
    {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    (mN : m < N) (nm : n ≤ m) (data : Entry h m n Q t Q q₀)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (small : N - m + 1 < Q)
    (square : ∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ N - m + 1 →
      (Q : ℤ) ≤ i → i + u ≤ (m : ℤ) - Q → boxX X' m φ u i = 0) :
    ∃ Ψ : PowerSeries HField, StopData h Ψ m Q Q (N - m) (N - m + 1) ∧
      IsCut F (Q + (N - m)) ∧ IsCut B (Q + (N - m)) := by
  obtain ⟨HQ, Qm, period, Ψ, Ψ0, Ψ1, -, lead, vanish⟩ :=
    drive_data mN nm data ch low h0 h1 gcd norm small square
  have double := data.double
  have Q0 := data.lag_pos
  obtain ⟨S, cov, -, cB⟩ := stopData_box (h := h) (H := N - m) Ψ0 Ψ1 (by omega)
    (by omega) HQ Qm double data.vX lead data.activeX data.minX period data.lag_eq data.lag_ne
    small vanish
  have layer : LeadingLayer h Ψ m Q := ⟨lead, period⟩
  have cF := (natural_head layer Ψ0 Ψ1 (by omega) HQ dvd_rfl Q0 (by omega)
    data.activeX cov).2.1
  exact ⟨Ψ, S, cF, cB⟩

end SkewExistenceAyb.OneShort
