/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TrialFromKids.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.ChartLayout
import SkewRestorationClock.Grid.TrialMixedK
import SkewRestorationClock.Probes.TrialWord

/-!
# The trial on the large positive components of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»: "Construct a
trial `T_K` on the mate's actual layout.  Use its actual coarse children on their disjoint closed
intervals."

If every large positive component `(a, l)` of the mate has a coarse child `D` of span `l` with
`ChildData P₂ ω p D a` (`hkids`), the large components are disjoint grid intervals and
`exists_trial_layout` lists them in increasing order as a trial layout `TrialLayout r M a D` whose
children are exactly the large components (`hchildren`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Probes

theorem posComp_end_unique' {F : Flags} {a b b' : ℕ} (h : IsPosComp F a b)
    (h' : IsPosComp F a b') : b = b' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  obtain ⟨h1', -, h3', h4'⟩ := h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h3' b (by omega) hlt
    omega
  · have := h3 b' (by omega) hlt
    omega

theorem posComp_disjoint {F : Flags} {A B A' B' : ℕ} (h : IsPosComp F A B)
    (h' : IsPosComp F A' B') (hlt : A < A') : B < A' := by
  by_contra hle
  push_neg at hle
  obtain ⟨-, -, h3, -⟩ := h
  obtain ⟨-, h0', -, -⟩ := h'
  have := h3 (A' - 1) (by omega) (by omega)
  rw [show A' - 1 + 1 = A' by omega] at this
  omega

theorem LargeComp.lt_M {n : ℕ} {P : Profile n} {p w M a l : ℕ} (hp : 0 < p)
    (hsp : Prof.span P = M * p + w) (h : LargeComp P p w a l) : a + l < M := by
  obtain ⟨A, B, hc, -, hA, hB⟩ := h
  have := rows_lt_span P (posComp_b hc).1
  by_contra hge
  push_neg at hge
  have : M * p ≤ (a + l) * p := Nat.mul_le_mul_right p hge
  omega

theorem LargeComp.unique {n : ℕ} {P : Profile n} {p w a l l' : ℕ} (hp : 0 < p)
    (h : LargeComp P p w a l) (h' : LargeComp P p w a l') : l = l' := by
  obtain ⟨A, B, hc, -, hA, hB⟩ := h
  obtain ⟨A', B', hc', -, hA', hB'⟩ := h'
  have hAA : A = A' := by rw [hA, hA']
  subst hAA
  have := posComp_end_unique' hc hc'
  have h2 : (a + l) * p = (a + l') * p := by omega
  have := Nat.eq_of_mul_eq_mul_right hp h2
  omega

theorem exists_trial_layout {n : ℕ} (P₂ : Profile n) {ω : MarkedInner} {p w M : ℕ} (hp : 0 < p)
    (hM : 0 < M) (hsp : Prof.span P₂ = M * p + w)
    (hkids : ∀ a l, LargeComp P₂ p w a l →
      ∃ D : Diagram, IsConnectedSkew D ∧ span D = l ∧ ChildData P₂ ω p D a) :
    ∃ (r : ℕ) (a : ℕ → ℕ) (D : ℕ → Diagram), TrialLayout r M a D ∧
      (∀ i, i < r → ChildData P₂ ω p (D i) (a i)) ∧
      (∀ a' l, LargeComp P₂ p w a' l → ∃ i, i < r ∧ a i = a' ∧ span (D i) = l) := by
  classical
  set Starts : Finset ℕ := (Finset.range (M + 1)).filter (fun x => ∃ l, LargeComp P₂ p w x l)
    with hStarts
  have hex : ∀ x : ℕ, ∃ D : Diagram, x ∈ Starts → ∃ l, LargeComp P₂ p w x l ∧
      IsConnectedSkew D ∧ span D = l ∧ ChildData P₂ ω p D x := by
    intro x
    by_cases hx : x ∈ Starts
    · obtain ⟨-, l, hl⟩ := Finset.mem_filter.mp hx
      obtain ⟨D, hD, hsD, hch⟩ := hkids x l hl
      exact ⟨D, fun _ => ⟨l, hl, hD, hsD, hch⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose Dfun hDfun using hex
  set r := Starts.card with hr
  let emb := Starts.orderEmbOfFin rfl
  let a : ℕ → ℕ := fun i => if h : i < r then emb ⟨i, h⟩ else 0
  have ha_mem : ∀ i, i < r → a i ∈ Starts := fun i hi => by
    simp only [a, dif_pos hi]; exact Finset.orderEmbOfFin_mem Starts rfl _
  have ha_lt : ∀ i j, i < j → j < r → a i < a j := fun i j hij hj => by
    simp only [a, dif_pos hj, dif_pos (lt_trans hij hj)]
    exact emb.strictMono (by exact_mod_cast hij)
  refine ⟨r, a, fun i => Dfun (a i), ⟨hM, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨l, hl, hD, -, -⟩ := hDfun (a i) (ha_mem i hi)
    exact hD
  · intro i hi
    obtain ⟨l, hl, -, -, -⟩ := hDfun (a i) (ha_mem i hi)
    exact hl.pos
  · intro i hi
    obtain ⟨l, hl, -, hs, -⟩ := hDfun (a i) (ha_mem i hi)
    show a i + span (Dfun (a i)) < M
    rw [hs]; exact hl.lt_M hp hsp
  · intro i j hij hj
    obtain ⟨l, hl, -, hs, -⟩ := hDfun (a i) (ha_mem i (lt_trans hij hj))
    obtain ⟨l', hl', -, hs', -⟩ := hDfun (a j) (ha_mem j hj)
    show a i + span (Dfun (a i)) < a j
    rw [hs]
    obtain ⟨A, B, hc, -, hA, hB⟩ := hl
    obtain ⟨A', B', hc', -, hA', hB'⟩ := hl'
    have hlt : a i < a j := ha_lt i j hij hj
    have h1 : A < A' := by rw [hA, hA']; exact Nat.mul_lt_mul_of_pos_right hlt hp
    have := posComp_disjoint hc hc' h1
    rw [hB, hA'] at this
    have h2 : (a i + l) * p < a j * p := by omega
    exact Nat.lt_of_mul_lt_mul_right h2
  · intro i hi
    obtain ⟨l, hl, -, -, hch⟩ := hDfun (a i) (ha_mem i hi)
    exact hch
  · intro a' l hl
    have hlt := hl.lt_M hp hsp
    have hmem : a' ∈ Starts := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), l, hl⟩
    have : a' ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨b, hb⟩ := this
    have hab : a b.val = a' := by
      change (if h : b.val < r then emb ⟨b.val, h⟩ else 0) = a'
      rw [dif_pos b.2]; exact hb
    refine ⟨b.val, b.2, hab, ?_⟩
    obtain ⟨l', hl', -, hs, -⟩ := hDfun (a b.val) (ha_mem b.val b.2)
    rw [hab] at hl'
    change span (Dfun (a b.val)) = l
    rw [hs]
    exact hl'.unique hp hl

end SkewRestorationClock.Grid
