/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellComp.Cap
import SkewExistenceAyb.CellComp.Literal

/-!
# The parent of a narrow reference

`lem:narrow-reference` (`sec:cells`), after the common template of the end pieces.

* `narrow_reference_template`: both cases together; the two cases of `lem:center-reading` are
  hypotheses.
* `parent_stationary`: the stationary transition across the first head on the two forward words
  and on their turns.

The private upper rows of the parent are in `CellComp.Private`.
-/

namespace SkewExistenceAyb.CellComp

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Layers SkewExistenceAyb.CellsSec

variable {F G : Diagram} {N t c g b ρ ε : ℕ}

/-- **`lem:narrow-reference`, the common template of the end pieces**, both cases.  `measured` is
used when `P ≠ Z`; `single`, the single-inner form of `lem:center-reading` on the marked inner of
`inner_of_fragments`, when `P = Z`. -/
theorem narrow_reference_template (E : Caps.EndData F G N t c) (b2 : 2 ≤ b) (cb : c < b)
    (bt : b ≤ t)
    (transverse : ∀ j, 0 < j → j < b → ent E.pair.xM t (N - (t + c) + j) = 0)
    (response : ∀ i, 0 < i → i ≤ c → ent E.pair.xM (t + i) (N - (t + c)) = 0)
    (bdt : b ∣ t) (first : FirstMarkBelow N) {B : ZMod g → HField} {Φ : ℕ → ZMod b → HField}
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
    ∃ P Zs : Diagram, ∃ _ : CapData F G P Zs N t c, Coequal P (rotate Zs) (t + c) ∧
      CommonTemplate b P (rotate Zs) := by
  obtain ⟨P, Zs, D, agree, final, -, inter, -⟩ := Caps.end_pieces E cb bt transverse
  obtain ⟨union, -⟩ := Caps.heads_union_inter E cb bt transverse response
  have coeq := (cap_input D).1
  refine ⟨P, Zs, D, coeq, ?_⟩
  by_cases lit : IsTranslate P (rotate Zs)
  · obtain ⟨lo, up, free, oP⟩ := single P Zs D lit
      (inner_of_fragments E (b2.trans bt) D.left D.capF (final.trans inter.symm) union)
    have sPZ : span P = span (rotate Zs) := coeq.span_left.trans coeq.span_right.symm
    refine commonTemplate_of_obeys sPZ free oP fun ℓ i hi => ?_
    have w := words_of_isTranslate D.left lit (k := i) (by omega)
    have e : ∀ k, i ≤ span P → k = i →
        support (wordX (rotate Zs)) (wordY (rotate Zs)) ℓ k
          = support (wordX P) (wordY P) ℓ k := by
      rintro k - rfl
      cases ℓ
      · simp only [SkewRestorationClock.Words.support, w.1]
      · exact w.2
    rw [e i (by omega) rfl]
    exact oP ℓ i (by omega)
  obtain ⟨M, center⟩ := measured P Zs D lit
  have sM : span P = t + c := D.capF.span_P
  have short : t + c < N := D.room
  exact (narrow_nonliteral coeq lit short first (fun i hi => (agree i hi).symm) M grow (by omega)
    (by
      have h1 : (g : ℤ) ∣ (t : ℤ) := Int.natCast_dvd_natCast.2 (M.dvd.trans bdt)
      rw [Nat.cast_add, add_sub_cancel_right]
      exact h1) (fun f d1 d2 d3 d4 => center f d1 d2 (sM ▸ d3) d4)).1

/-- Turning a diagram of span `M b + ρ` does not increase the number of varying labeled
positions. -/
theorem card_varies_rotate {A : Diagram} (hA : IsConnectedSkew A) {b : ℕ} (b0 : 0 < b) :
    (diagramVariesSet (rotate A) b).card ≤ (diagramVariesSet A b).card := by
  set n := span A with hn
  set σ : ℕ → ℕ := fun r => (n % b + b - r) % b with hσ
  have phase : ∀ i ≤ n, (n - i) % b = σ (i % b) := by
    intro i hi
    have r : i % b < b := Nat.mod_lt _ b0
    have s : n % b < b := Nat.mod_lt _ b0
    have d1 := Nat.div_add_mod n b
    have d2 := Nat.div_add_mod i b
    have key : n - i + b * (i / b) + b = (n % b + b - i % b) + b * (n / b) := by omega
    have := congrArg (· % b) key
    simpa only [Nat.add_mod_right, Nat.add_mul_mod_self_left, hσ] using this
  refine card_le_card_of_injOn (fun a => (a.1.swap, σ a.2)) (fun a ha => ?_) ?_
  · obtain ⟨ar, i, hi, j, hj, ir, jr, ne⟩ := mem_variesSet.mp ha
    rw [mem_range, span_rotate, ← hn] at hi hj
    refine mem_variesSet.mpr ⟨Nat.mod_lt _ b0, n - i, mem_range.2 (by omega), n - j,
      mem_range.2 (by omega), ?_, ?_, fun e => ne ?_⟩
    · rw [phase i (by omega), ir]
    · rw [phase j (by omega), jr]
    have w : ∀ k ≤ n, word (wordX (rotate A)) (wordY (rotate A)) a.1 k
        = word (wordX A) (wordY A) a.1.swap (n - k) := by
      intro k hk
      rcases a with ⟨ℓ, r⟩
      cases ℓ
      · exact wordX_rotate hA hk
      · exact wordY_rotate hA hk
    rw [w i (by omega), w j (by omega)]
    exact e
  · rintro ⟨ℓ, r⟩ hr ⟨ℓ', r'⟩ hr' e
    have rb := (mem_variesSet.mp hr).1
    have rb' := (mem_variesSet.mp hr').1
    simp only [Prod.mk.injEq] at e ⊢
    refine ⟨by cases ℓ <;> cases ℓ' <;> simp_all [Label.swap], ?_⟩
    have s : n % b < b := Nat.mod_lt _ b0
    have inv : ∀ q < b, σ (σ q) = q := by
      intro q qb
      have val : ∀ q < b, σ q = if q ≤ n % b then n % b - q else n % b + b - q := by
        intro q qb
        simp only [hσ]
        split_ifs with h
        · rw [show n % b + b - q = n % b - q + b by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [val q qb, val _ (by split_ifs <;> omega)]
      split_ifs <;> omega
    rw [← inv r rb, ← inv r' rb', e.2]

/-- A stationary transition across the first head passes to a word with the same letters below
`t ≥ 2 b`. -/
theorem stationary_of_agree {A P : Diagram} (bt : 2 * b ≤ t) (ρb : ρ < b)
    (agree : ∀ k < t, wordX P k = wordX A k ∧ wordY P k = wordY A k)
    (h : StationaryTransition P b ρ 0) : StationaryTransition A b ρ 0 := by
  have heights : ∀ k < t, heightB P k = heightB A k := by
    intro k hk
    unfold heightB SkewRestorationClock.Words.wordHeight
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [(agree i (by omega)).1, (agree i (by omega)).2]
  have weak : ∀ l r, l < r → r ≤ t → WeakOn P l r → WeakOn A l r := by
    intro l r lr rt w
    refine ⟨?_, fun k k1 k2 => ?_⟩
    · rw [← heights _ (by omega), ← heights _ (by omega)]
      exact w.1
    · rw [← heights _ (by omega), ← heights _ (by omega)]
      exact w.2 k k1 k2
  have sup : ∀ ℓ, ∀ k < t, support (wordX A) (wordY A) ℓ k
      = support (wordX P) (wordY P) ℓ k := by
    intro ℓ k hk
    cases ℓ
    · simp only [SkewRestorationClock.Words.support, (agree k hk).1]
    · exact (agree k hk).2.symm
  refine ⟨fun ℓ k k1 k2 => ?_, weak _ _ (by omega) (by omega) h.weak_left,
    weak _ _ (by omega) (by omega) h.weak_right⟩
  rw [sup ℓ _ (by omega), sup ℓ _ (by omega)]
  exact h.same ℓ k k1 k2

/-- A word of span `t + c`, `b ∣ t`, `2 b ≤ t`, varying in at most two positions modulo `b`, is
stationary across its first head. -/
private theorem stationary_end {P : Diagram} (hP : IsConnectedSkew P) (b2 : 2 ≤ b) (bt : b ∣ t)
    (two : 2 * b ≤ t) (cb : c < b) (sP : span P = t + c)
    (hV : (diagramVariesSet P b).card ≤ 2) : StationaryTransition P b c 0 := by
  have M2 : 2 ≤ t / b := (Nat.le_div_iff_mul_le (by omega)).2 two
  exact stationary_of_marked hP (M := t / b) b2 M2 cb (by rw [sP, Nat.div_mul_cancel bt]) hV
    (i := 0) (by omega)

/-- **`lem:narrow-reference`, the stationary transition on the parent** in each orientation: from
the common template of the end pieces at `b`, the slabs on the two sides of the first head are
identical and weak on `F`, `G` and their turns. -/
theorem parent_stationary {P Zs : Diagram} (D : CapData F G P Zs N t c) (b2 : 2 ≤ b) (bt : b ∣ t)
    (two : 2 * b ≤ t) (cb : c < b) (temp : CommonTemplate b P (rotate Zs)) :
    StationaryTransition F b c 0 ∧ StationaryTransition G b c 0 ∧
      StationaryTransition (rotate F) b c 0 ∧ StationaryTransition (rotate G) b c 0 := by
  have coeq := (cap_input D).1
  have sP : span P = t + c := D.capF.span_P
  have sZ : span Zs = t + c := D.capFs.span_P
  have hZ := isConnectedSkew_rotate D.right
  have stP := stationary_end D.left b2 bt two cb sP temp.card_variesSet_le
  have vZ : (diagramVariesSet Zs b).card ≤ 2 := by
    have := card_varies_rotate hZ (b := b) (by omega)
    rw [SkewGluing.rotate_rotate] at this
    exact this.trans temp.symm.card_variesSet_le
  have stZ := stationary_end D.right b2 bt two cb sZ vZ
  exact ⟨stationary_of_agree two cb D.capF.agree stP, stationary_of_agree two cb D.capG.agree stP,
    stationary_of_agree two cb D.capFs.agree stZ, stationary_of_agree two cb D.capGs.agree stZ⟩

end SkewExistenceAyb.CellComp
