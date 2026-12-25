/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.LateCarrier
import SkewExistenceAyb.Cases.Later
import SkewExistenceAyb.Cases.ActiveGuard

/-!
# Extension across the earlier grid at an entry

`lem:late-extension` for a coequal pair.  The first diagonals of the two coefficient matrices,
their supports and the least carrier site are those of `lem:lowest` at an entry with totals
`m < n = m + H`; only the hypotheses of the lemma itself remain.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Induction
  SkewExistenceAyb.Classification Finset

/-- The hypotheses of `lem:late-extension` on a coequal pair of span `n + e`, `n = m + H`: the
arithmetic of `subsec:earlier-grid` and the grids carried by the layers before the new one. -/
structure LateHyps (X Y : ℕ → ℕ → HField) (N m H e b l P p t Q R v : ℕ) : Prop where
  span : N = m + H + e
  hbl : b ∣ l
  hlH : l ∣ H
  hlt : l ∣ t
  hlP : l ∣ P
  hPp : P ∣ p
  ht : 0 < t
  htl : t + l ≤ P
  hbp : b ≤ p
  hv : 0 < v
  hvb : v < b
  heb : e < b
  haR : R ≤ H + e
  haR' : H + e < R + b
  hRe : e < R
  hbu : ¬ (b : ℤ) ∣ (R : ℤ) + v - H
  /-- The layers before the new one have both exponents on `Π`. -/
  X_layers : ∀ i j, m ≤ i + j → i + j < m + R → X i j ≠ 0 → P ∣ i ∧ P ∣ j
  /-- The layers of the opposite array before the lag have both exponents on `l`. -/
  Y_layers : ∀ i j, m + H ≤ i + j → i + j < m + H + t → Y i j ≠ 0 → l ∣ i ∧ l ∣ j

/-- The changed coefficient matrices of an entry satisfy the data of `subsec:earlier-grid`. -/
noncomputable def lateCarrier {F B : Diagram} {N m H e b l P p t Q R v n₀ t₀ D q₀ l₀ : ℕ}
    {h : Coequal F B N} {W : ℤ → HField} (data : Entry h m n₀ Q t₀ D q₀) (hn : n₀ = m + H)
    (lead : LeadingData h m n₀ p l₀ W) (pQ : p ∣ Q) (room : 2 * Q + p ≤ m)
    {X Y : ℕ → ℕ → HField} (ch : Changed (ent h.xM) (ent h.turn.xM) X Y)
    (A : LateHyps X Y N m H e b l P p t Q R v) (j₀ : ℕ) (β : HField) : LateCarrier HField :=
  have rows : ∀ i < 1, ∀ j ≤ N, ent h.turn.xM i j = 0 := by
    intro i hi j hj
    obtain rfl : i = 0 := by omega
    unfold ent
    split_ifs
    · exact h.turn.xM_zero_row _
    · rfl
  let facts := changed_keeps data ch rows
  have Q0 : 0 < Q := by have := data.order; omega
  { m := m
    H := H
    e := e
    b := b
    l := l
    P := P
    p := p
    t := t
    Q := Q
    R := R
    v := v
    j₀ := j₀
    β := β
    X := X
    Y := Y
    hbl := A.hbl
    hlH := A.hlH
    hlt := A.hlt
    hlP := A.hlP
    hPp := A.hPp
    hpm := lead.p_dvd
    hpQ := pQ
    ht := A.ht
    htl := A.htl
    hbp := A.hbp
    hQ := Q0
    hQm := by have := Nat.le_of_dvd Q0 pQ; omega
    hv := A.hv
    hvb := A.hvb
    heb := A.heb
    haR := A.haR
    haR' := A.haR'
    hRe := A.hRe
    hbu := A.hbu
    X_skew := facts.1
    Y_skew := facts.2.1
    X_row := facts.2.2.1
    Y_row j := facts.2.2.2.2.2.2.1 0 (by omega) j
    polarized a ha c hc d hd := by
      have := A.span
      exact facts.2.2.2.1 a (by omega) c (by omega) d (by omega)
    X_below := facts.2.2.2.2.1
    Y_below i j hij := facts.2.2.2.2.2.1 i j (by omega)
    a_supp i j hij hne := by
      rw [facts.2.2.2.2.2.2.2 _ _ hij] at hne
      have supp : ∀ a b : ℕ, a + b = m → ent h.xM a b ≠ 0 → p ∣ a ∧ Q ≤ a := by
        intro a b hab c
        have diag : diagList (ent h.xM) m a = ent h.xM a b := by
          rw [diagList, ite_eq_left (by omega), show m - a = b by omega]
        constructor
        · have mem : (a : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := by
            rw [← lead.gen]
            refine AddSubgroup.subset_closure ?_
            rw [Function.mem_support]
            unfold intList
            rw [ite_eq_left (by positivity), Int.toNat_natCast, diag]
            exact c
          exact Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 mem)
        · by_contra hlt
          have := data.minX a (by omega)
          rw [show m - a = b by omega] at this
          exact c this
      have h1 := supp i j hij hne
      have h2 := supp j i (by omega) (by
        rw [h.ent_skew]
        exact neg_ne_zero.2 hne)
      exact ⟨h1.1, h1.2, by omega⟩
    aQ := by
      rw [facts.2.2.2.2.2.2.2 _ _ (by omega)]
      exact data.activeX
    X_layers := A.X_layers
    Y_layers := A.Y_layers }

/-- **`lem:late-extension` for a coequal pair.**  In the current variables, the later change keeps
the old carrier history, the earlier opposite grades, and regular pairs at the tested grade.
The new list is constant on unsafe proper dates, and its reflection has the opposite value. -/
theorem late_extension_pair {F B : Diagram} {N m H e b l P p t Q R v n₀ t₀ D q₀ l₀ : ℕ}
    {h : Coequal F B N} {W : ℤ → HField} (data : Entry h m n₀ Q t₀ D q₀) (hn : n₀ = m + H)
    (lead : LeadingData h m n₀ p l₀ W) (pQ : p ∣ Q) (room : 2 * Q + p ≤ m)
    {X Y : ℕ → ℕ → HField} (ch : Changed (ent h.xM) (ent h.turn.xM) X Y)
    (A : LateHyps X Y N m H e b l P p t Q R v) (j₀ : ℕ) (β : HField)
    (hyps : (lateCarrier data hn lead pQ room ch A j₀ β).Inputs) :
    let S := lateCarrier data hn lead pQ room ch A j₀ β
    ∃ S' : LateCarrier HField, Changed X Y S'.X S'.Y ∧
      (S'.m = m ∧ S'.H = H ∧ S'.P = P ∧ S'.R = R ∧ S'.v = v) ∧
      (∀ w < R + v, ∀ j, S'.xx w j = S.xx w j) ∧
      (∀ z < max (R + v) (t + 1), ∀ y, S'.cC z y = S.cC z y) ∧
      S'.W 0 = S.W 0 ∧
      (∀ i j : ℕ, i + j = m + (R + v) → ¬ b ∣ i → ¬ b ∣ j → S'.X i j = X i j) ∧
      ∀ i : ℤ, 0 < i → i < (m : ℤ) + H → (P : ℤ) ∣ i - H →
        S'.W i = S'.W 0 ∧ S'.W ((m : ℤ) + H - (R + v - H) - i) = -S'.W 0 :=
  late_extension_carrier (lateCarrier data hn lead pQ room ch A j₀ β) hyps

end SkewExistenceAyb.Layers
