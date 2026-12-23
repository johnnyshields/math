/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsLists.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.Cuts
import SkewRibbonAYB.PrivatePeriodDefs

/-!
# Orders of a multiset: shifted partial-sum predicate and the position split

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(the bookkeeping of orders in `lem:excursion-coefficient`, and the statements it and
`lem:complementary-lengths` are phrased in).

`OkAt S w l` says that every proper partial sum of the list `l`, shifted by `w`, lies in `S`.
`orders Q` is the finite set of distinct orders of the multiset `Q`, and `shiftCount S w M` counts
those orders of `M` satisfying `OkAt S w`.  `sum_orders_split` splits a sum over the orders of
`z ::ₘ Q` according to whether `z` stands first, last or strictly inside.  `PrimitiveMod`,
`CommonPeriodic`, `IsLeastCommonPeriod` and `ComplementaryLengths` state the hypotheses and the
assertion of `lem:complementary-lengths`, and `PrivateData` bundles the conclusion of
`prop:private-period`.
Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-- Every proper partial sum of `l`, shifted by `w`, lies in `S`. -/
def OkAt (S : Finset ℕ) (w : ℕ) (l : List ℕ) : Prop :=
  ∀ j, 0 < j → j < l.length → w + (l.take j).sum ∈ S

lemma okAt_cons {S : Finset ℕ} {w a : ℕ} {l : List ℕ} :
    OkAt S w (a :: l) ↔ (l = [] ∨ w + a ∈ S) ∧ OkAt S (w + a) l := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases l with _ | ⟨b, l⟩
      · exact Or.inl rfl
      · right
        have := h 1 (by omega) (by simp)
        simpa using this
    · intro j hj hjl
      have := h (j + 1) (by omega) (by simp; omega)
      simpa [add_assoc] using this
  · rintro ⟨h1, h2⟩ j hj hjl
    rcases j with _ | j
    · omega
    · rcases j with _ | j
      · rcases h1 with rfl | h1
        · simp at hjl
        · simpa using h1
      · have := h2 (j + 1) (by omega) (by simp at hjl; omega)
        simpa [add_assoc] using this

lemma okAt_append_singleton {S : Finset ℕ} {w a : ℕ} {l : List ℕ} :
    OkAt S w (l ++ [a]) ↔ OkAt S w l ∧ (l = [] ∨ w + l.sum ∈ S) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj hjl
      have := h j hj (by simp; omega)
      rwa [List.take_append_of_le_length (by omega)] at this
    · rcases l.eq_nil_or_concat with rfl | ⟨L, b, rfl⟩
      · exact Or.inl rfl
      · right
        have := h (L ++ [b]).length (by simp) (by simp)
        simpa using this
  · rintro ⟨h1, h2⟩ j hj hjl
    simp only [List.length_append, List.length_singleton] at hjl
    rcases Nat.lt_or_ge j l.length with hlt | hge
    · rw [List.take_append_of_le_length hlt.le]
      exact h1 j hj hlt
    · have hj' : j = l.length := by omega
      subst hj'
      rcases h2 with rfl | h2
      · simp at hj
      · simpa using h2

/-- The distinct orders of a multiset. -/
def orders (Q : Multiset ℕ) : Finset (List ℕ) := (Multiset.lists Q).toFinset

lemma mem_orders {Q : Multiset ℕ} {l : List ℕ} : l ∈ orders Q ↔ (l : Multiset ℕ) = Q := by
  rw [orders, Multiset.mem_toFinset, Multiset.mem_lists_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma coe_cons_eq {z : ℕ} {t : List ℕ} :
    ((z :: t : List ℕ) : Multiset ℕ) = z ::ₘ (t : Multiset ℕ) :=
  rfl

lemma coe_append_singleton {z : ℕ} {t : List ℕ} :
    ((t ++ [z] : List ℕ) : Multiset ℕ) = z ::ₘ (t : Multiset ℕ) :=
  Multiset.coe_eq_coe.mpr (List.perm_append_singleton z t)

lemma partialSumsIn_eq_okAt (S : Finset ℕ) : PartialSumsIn S = OkAt S 0 := by
  funext l
  apply propext
  unfold PartialSumsIn OkAt
  simp

/-- A multiset `M` of positive integers is *primitive modulo `T`*: at least two parts, total a
multiple of `T`, and no proper nonempty submultiset has total divisible by `T`. -/
def PrimitiveMod (T : ℕ) (M : Multiset ℕ) : Prop :=
  (∀ a ∈ M, 0 < a) ∧ 2 ≤ Multiset.card M ∧ T ∣ M.sum ∧
    ∀ M' : Multiset ℕ, M' ≤ M → M' ≠ 0 → M' ≠ M → ¬ T ∣ M'.sum

open scoped Classical in
/-- `D_M(w)`: the number of distinct orders of `M` for which every proper partial sum, shifted by
`w`, lies in the cut set `S`.  No cut is required at either endpoint. -/
noncomputable def shiftCount (S : Finset ℕ) (w : ℕ) (M : Multiset ℕ) : ℕ :=
  ((orders M).filter (OkAt S w)).card

/-- The cut word of `F` off `T ℤ/N` is `P`-periodic (cyclically, with the cut bit at `0` equal to
zero). -/
def CommonPeriodic (N : ℕ) (F : Finset ℕ) (T P : ℕ) : Prop :=
  ∀ x : ZMod N, ¬ T ∣ x.val → cutInd N F (x + (P : ZMod N)) = cutInd N F x

/-- `P` is the least period of the word of `F` off `TℤN` among multiples of `T` dividing `p`.

**Differs from the paper's route.**  The paper takes `P` as the generator of the translation
stabilizer, within `TℤN`, of the word with the multiples of `T` omitted.  Here `P` is the least
element of `{P' : T ∣ P' ∣ p, the word is P'-periodic}`; the two coincide, and the minimum is what
`complementary_lengths_base` and `complementary_lengths_step` compare a smaller period against. -/
def IsLeastCommonPeriod (N : ℕ) (F : Finset ℕ) (p T P : ℕ) : Prop :=
  T ∣ P ∧ P ∣ p ∧ CommonPeriodic N F T P ∧
    ∀ P', T ∣ P' → P' ∣ p → CommonPeriodic N F T P' → P ≤ P'

/-- The assertion `𝒟(T,P)` of `lem:complementary-lengths`. -/
def ComplementaryLengths (F : Finset ℕ) (N T P : ℕ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → x ≠ y → T ∣ x → T ∣ y → ¬ P ∣ x → P ∣ x + y → x + y ≤ N →
    (∃ M : Multiset ℕ, PrimitiveMod T M ∧ M.sum = y ∧ shiftCount F x M ≠ shiftCount F 0 M) ∨
    (∃ M : Multiset ℕ, PrimitiveMod T M ∧ M.sum = x ∧ shiftCount F y M ≠ shiftCount F 0 M)

/-- The data of the conclusion of `prop:private-period` for cut words `c, d : ℤ/N → ℤ`, with
`p = gcd(N, supp a)`, `B` the odd function on `ℤ/p` and `ℓ` its least period. -/
structure PrivateData (N : ℕ) (c d : ZMod N → ℤ) (p ℓ : ℕ) (hp : p ∣ N) (B : ZMod p → ℤ) :
    Prop where
  gcd_eq : p = supportGcd (contrA c d)
  ratio : 3 ≤ N / p
  odd : IsOdd B
  ne : B ≠ 0
  contr : ∀ x : ZMod N, ¬ p ∣ x.val → contrB c d x = B (ZMod.castHom hp (ZMod p) x)
  least : IsLeastPeriod B ℓ
  three : 3 ≤ ℓ
  agree : ∀ x : ZMod N, ¬ p ∣ x.val → c x = d x
  periodic : ∀ x : ZMod N, ¬ ℓ ∣ x.val → c (x + p) = c x
  refl : ∀ x : ZMod N, ¬ ℓ ∣ x.val → c x - c (-x) = B (ZMod.castHom hp (ZMod p) x)
  refl_grid : ∀ x : ZMod N, ℓ ∣ x.val → ¬ p ∣ x.val → c x = c (-x)

namespace PrivateData

variable {N : ℕ} {c d : ZMod N → ℤ} {p ℓ : ℕ} {hp : p ∣ N} {B : ZMod p → ℤ}

/-- A position at which the contrast of the two cut words is nonzero is a multiple of `p`. -/
lemma dvd_val_of_contrA_ne (hN : 0 < N) (hd : PrivateData N c d p ℓ hp B) {x : ZMod N}
    (hx : contrA c d x ≠ 0) : p ∣ x.val := by
  rw [hd.gcd_eq]
  exact dvd_val_of_ne hN _ hx

/-- A switch `E < N`, a position below `N` at which the contrast is nonzero, is a multiple of
`p`. -/
lemma dvd_of_contrA_natCast_ne (hN : 0 < N) (hd : PrivateData N c d p ℓ hp B) {E : ℕ} (hEN : E < N)
    (hE : contrA c d (E : ZMod N) ≠ 0) : p ∣ E := by
  have := hd.dvd_val_of_contrA_ne hN hE
  rwa [ZMod.val_natCast_of_lt hEN] at this

end PrivateData

theorem privatePeriodWords_iff {N : ℕ} {c d : ZMod N → ℤ} :
    PrivatePeriodWords N c d ↔
      ∃ (p ℓ : ℕ) (hp : p ∣ N) (B : ZMod p → ℤ), PrivateData N c d p ℓ hp B := by
  constructor
  · rintro ⟨p, ℓ, hp, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨p, ℓ, hp, B, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩
  · rintro ⟨p, ℓ, hp, B, h⟩
    exact ⟨p, ℓ, hp, B, h.gcd_eq, h.ratio, h.odd, h.ne, h.contr, h.least, h.three, h.agree,
      h.periodic, h.refl, h.refl_grid⟩

/-- A sum over the orders of `z ::ₘ Q`, split by the position of `z`: first, last, or neither. -/
lemma sum_orders_split {f : List ℕ → ℤ} {z : ℕ} {Q : Multiset ℕ} (hz : z ∉ Q) (hQ : Q ≠ 0) :
    ∑ l ∈ orders (z ::ₘ Q), f l = ∑ l ∈ orders Q, f (z :: l) + ∑ l ∈ orders Q, f (l ++ [z]) +
      ∑ l ∈ (orders (z ::ₘ Q)).filter
        (fun l => ¬ l.head? = some z ∧ ¬ l.getLast? = some z), f l := by
  set L := orders (z ::ₘ Q) with hL
  have e1 : ∑ l ∈ L.filter (fun l => l.head? = some z), f l = ∑ l ∈ orders Q, f (z :: l) := by
    symm
    refine Finset.sum_nbij' (fun l => z :: l) (fun l => l.tail) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_filter, hL, mem_orders, coe_cons_eq]
      rw [mem_orders] at hl
      exact ⟨by rw [hl], by simp⟩
    · intro l hl
      rw [Finset.mem_filter, hL, mem_orders] at hl
      rw [mem_orders]
      obtain ⟨hl1, hl2⟩ := hl
      rcases l with _ | ⟨b, t⟩
      · simp at hl2
      · simp only [List.head?_cons, Option.some.injEq] at hl2
        subst hl2
        rw [coe_cons_eq] at hl1
        exact Multiset.cons_inj_right _ |>.mp hl1
    · intro l _; simp
    · intro l hl
      rw [Finset.mem_filter] at hl
      rcases l with _ | ⟨b, t⟩
      · simp at hl
      · simp only [List.head?_cons, Option.some.injEq] at hl
        simp [hl.2]
    · intro l _; rfl
  have e2 : ∑ l ∈ (L.filter (fun l => ¬ l.head? = some z)).filter
      (fun l => l.getLast? = some z), f l = ∑ l ∈ orders Q, f (l ++ [z]) := by
    symm
    refine Finset.sum_nbij' (fun l => l ++ [z]) (fun l => l.dropLast) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rw [mem_orders] at hl
      rw [Finset.mem_filter, Finset.mem_filter, hL, mem_orders, coe_append_singleton, hl]
      refine ⟨⟨rfl, ?_⟩, by simp⟩
      rcases l with _ | ⟨c, L''⟩
      · simp at hl; exact absurd hl.symm hQ
      · simp only [List.cons_append, List.head?_cons, Option.some.injEq]
        rintro rfl
        exact hz (by rw [← hl]; simp)
    · intro l hl
      rw [Finset.mem_filter, Finset.mem_filter, hL, mem_orders] at hl
      rw [mem_orders]
      obtain ⟨⟨hl1, _⟩, hl3⟩ := hl
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl3
      rw [List.dropLast_concat]
      rw [coe_append_singleton] at hl1
      exact Multiset.cons_inj_right _ |>.mp hl1
    · intro l _; simp
    · intro l hl
      rw [Finset.mem_filter, Finset.mem_filter] at hl
      obtain ⟨_, hl3⟩ := hl
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl3
      simp
    · intro l _; rfl
  rw [← Finset.sum_filter_add_sum_filter_not L (fun l => l.head? = some z), e1,
    ← Finset.sum_filter_add_sum_filter_not (L.filter (fun l => ¬ l.head? = some z))
      (fun l => l.getLast? = some z), e2, Finset.filter_filter]
  ring

end SkewRibbonAYB
