/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsCore.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.ExcursionsShift

/-!
# The four block orders of `lem:excursion-coefficient`

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`lem:excursion-coefficient`, `eq:excursion`, in the form of membership counts).

`ExcSetting` is the bundle of facts about the cut sets `F, H` that the case analysis uses: the
divisibilities among `T, P, p, N, E, x`, the primitive multiset `M` of total `y`, agreement of `F`
and `H` off `pℤ`, `P`-periodicity of `F` off the grid `Tℤ`, the reflections of `F` at `x` and `y`,
and the oddness of the switch contrast at `E`.  `excursion_core` is `eq:excursion` as an identity
between membership counts.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-- A sub-multiset of a pair is zero, one of its elements, or the whole pair. -/
lemma le_pair {R : Multiset ℕ} {a b : ℕ} (h : R ≤ ({a, b} : Multiset ℕ)) :
    R = 0 ∨ R = {a} ∨ R = {b} ∨ R = {a, b} := by
  have h' : R ∈ Multiset.powerset ({a, b} : Multiset ℕ) := Multiset.mem_powerset.mpr h
  simp [Multiset.powerset_cons] at h'
  tauto

/-- A prefix of an order of `Z ⊎ M` whose total is divisible by `T` has all its parts in `Z`, or
its complementary suffix does. -/
lemma prefix_cases {T : ℕ} {M Z : Multiset ℕ} (hM : PrimitiveMod T M) (hZ : ∀ z ∈ Z, T ∣ z)
    (hZM : ∀ z ∈ Z, z ∉ M) {l : List ℕ} (hl : (l : Multiset ℕ) = Z + M) {j : ℕ}
    (hT : T ∣ (l.take j).sum) :
    ((l.take j : List ℕ) : Multiset ℕ) ≤ Z ∨ ((l.drop j : List ℕ) : Multiset ℕ) ≤ Z := by
  have hsplit : ((l.take j : List ℕ) : Multiset ℕ) + ((l.drop j : List ℕ) : Multiset ℕ) =
      Z + M := by
    rw [← hl, Multiset.coe_add, List.take_append_drop]
  have hle : ((l.take j : List ℕ) : Multiset ℕ) ≤ Z + M := by
    rw [← hsplit]; exact Multiset.le_add_right _ _
  have hT' : T ∣ (((l.take j : List ℕ) : Multiset ℕ)).sum := by rwa [Multiset.sum_coe]
  rcases prim_split hM hZ hZM hle hT' with h | h
  · exact Or.inl h
  · right
    obtain ⟨R', hR'⟩ := Multiset.le_iff_exists_add.mp h
    rw [hR', add_assoc] at hsplit
    have : R' + ((l.drop j : List ℕ) : Multiset ℕ) = Z := by
      have h2 : M + (R' + ((l.drop j : List ℕ) : Multiset ℕ)) = M + Z := by
        rw [hsplit, add_comm]
      exact add_left_cancel h2
    rw [← this]
    exact Multiset.le_add_left _ _

lemma head_of_take_singleton {l : List ℕ} {j a : ℕ} (hj : 0 < j)
    (h : ((l.take j : List ℕ) : Multiset ℕ) = {a}) : l.head? = some a := by
  have h1 : l.take j = [a] := Multiset.coe_eq_singleton.mp h
  have h2 := List.head?_take (l := l) (i := j)
  rw [h1] at h2
  simp only [List.head?_cons, Nat.pos_iff_ne_zero.mp hj, ↓reduceIte] at h2
  rw [← h2]

lemma last_of_drop_singleton {l : List ℕ} {j a : ℕ} (hj : j < l.length)
    (h : ((l.drop j : List ℕ) : Multiset ℕ) = {a}) : l.getLast? = some a := by
  have h1 : l.drop j = [a] := Multiset.coe_eq_singleton.mp h
  have h2 := List.getLast?_drop (l := l) (i := j)
  rw [h1] at h2
  simp only [List.getLast?_singleton, Nat.not_le.mpr hj, ↓reduceIte] at h2
  rw [← h2]

/-- An order of `a ⊎ L`, with `L` primitive modulo `T` and `T ∣ a`, that neither starts nor ends
with `a` is off the grid. -/
lemma prefOff_of_head_last_ne {T a : ℕ} {L : Multiset ℕ} (hL : PrimitiveMod T L) (hTa : T ∣ a)
    (haL : a ∉ L) {l : List ℕ} (hl : (l : Multiset ℕ) = a ::ₘ L) (hh : l.head? ≠ some a)
    (hlast : l.getLast? ≠ some a) : PrefOff T l := by
  have hZ : ({a} : Multiset ℕ) + L = a ::ₘ L := by simp
  have hlZ : (l : Multiset ℕ) = {a} + L := by rw [hl, hZ]
  have hZT : ∀ z ∈ ({a} : Multiset ℕ), T ∣ z := by
    intro z hz; rw [Multiset.mem_singleton] at hz; exact hz ▸ hTa
  have hZM : ∀ z ∈ ({a} : Multiset ℕ), z ∉ L := by
    intro z hz; rw [Multiset.mem_singleton] at hz; exact hz ▸ haL
  intro j hj hjl hTd
  rcases prefix_cases hL hZT hZM hlZ hTd with hR | hS
  · rcases Multiset.le_singleton.mp hR with h0 | h0
    · rw [Multiset.coe_eq_zero] at h0
      have := congrArg List.length h0
      rw [List.length_take, List.length_nil] at this
      omega
    · exact hh (head_of_take_singleton hj h0)
  · rcases Multiset.le_singleton.mp hS with h0 | h0
    · rw [Multiset.coe_eq_zero] at h0
      have := congrArg List.length h0
      rw [List.length_drop, List.length_nil] at this
      omega
    · exact hlast (last_of_drop_singleton hjl h0)

/-- A shift of the start by a multiple of `P` does not change the count of a list off the grid
`Tℤ`, when membership in `F` off the grid is invariant under adding multiples of `P` below `N`. -/
lemma indZ_shift_of_period {N : ℕ} {F : Finset ℕ} {T P x : ℕ} (hPx : P ∣ x)
    (hper : ∀ n k, ¬ T ∣ n → n + P * k < N → (n + P * k ∈ F ↔ n ∈ F)) {l : List ℕ} {w : ℕ}
    (hl : PrefOff T l) (hpos : ∀ a ∈ l, 0 < a) (hw : T ∣ w) (hb : w + x + l.sum ≤ N) :
    indZ F (w + x) l = indZ F w l := by
  classical
  unfold indZ
  obtain ⟨k, hk⟩ := hPx
  have : OkAt F (w + x) l ↔ OkAt F w l := by
    unfold OkAt
    refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hjl => ?_
    have hnd : ¬ T ∣ w + (l.take j).sum := fun hd =>
      hl j hj hjl ((Nat.dvd_add_right hw).mp hd)
    have hlt := prefix_sum_lt hpos hjl
    have e : w + x + (l.take j).sum = w + (l.take j).sum + P * k := by rw [hk]; ring
    rw [e]
    exact hper _ k hnd (by omega)
  exact if_congr this rfl rfl

/-- The data of the case analysis of `lem:excursion-coefficient`: divisibilities `T ∣ P ∣ p ∣ N`
and `P, p ∣ E`; the switch `E` and the lengths `x, y` with `E + x + y = N`, `x, y` off `pℤ` and
`x` a positive multiple of `T`; a multiset `M` of total `y` primitive modulo `T`; agreement of the
cut sets `F, H` off `pℤ`; invariance of membership in `F` under adding multiples of `P` off the
grid `Tℤ`; the reflections of `F` at `x` and `y`; and the oddness of the contrast of `F` and `H`
at `E`. -/
structure ExcSetting (N : ℕ) (F H : Finset ℕ) (p T P E x y : ℕ) (M : Multiset ℕ) : Prop where
  hTP : T ∣ P
  hPp : P ∣ p
  hpN : p ∣ N
  hPE : P ∣ E
  hpE : p ∣ E
  hxy : E + x + y = N
  hx : 0 < x
  hTx : T ∣ x
  hpx : ¬ p ∣ x
  hpy : ¬ p ∣ y
  hM : PrimitiveMod T M
  hMy : M.sum = y
  agree : ∀ n, ¬ p ∣ n → (n ∈ F ↔ n ∈ H)
  per : ∀ n k, ¬ T ∣ n → n + P * k < N → (n + P * k ∈ F ↔ n ∈ F)
  reflx : N - x ∈ F ↔ x ∈ F
  refly : N - y ∈ F ↔ y ∈ F
  odd : bit F (N - E) - bit H (N - E) = -(bit F E - bit H E)

namespace ExcSetting

variable {N : ℕ} {F H : Finset ℕ} {p T P E x y : ℕ} {M : Multiset ℕ}

lemma hTp (h : ExcSetting N F H p T P E x y M) : T ∣ p := dvd_trans h.hTP h.hPp

lemma hTE (h : ExcSetting N F H p T P E x y M) : T ∣ E := dvd_trans h.hTP h.hPE

lemma not_p_of_not_T (h : ExcSetting N F H p T P E x y M) {n : ℕ} (hn : ¬ T ∣ n) : ¬ p ∣ n :=
  fun hp => hn (dvd_trans h.hTp hp)

lemma bit_agree (h : ExcSetting N F H p T P E x y M) {n : ℕ} (hn : ¬ p ∣ n) :
    bit H n = bit F n := by
  unfold bit
  have := h.agree n hn
  by_cases h1 : n ∈ F
  · simp [h1, this.mp h1]
  · have : n ∉ H := fun h2 => h1 (this.mpr h2)
    simp [h1, this]

/-- Off the grid, the counts in `H` and in `F` agree. -/
lemma indZ_agree (h : ExcSetting N F H p T P E x y M) {l : List ℕ} {w : ℕ} (hl : PrefOff T l)
    (hw : T ∣ w) : indZ H w l = indZ F w l := by
  classical
  unfold indZ
  have : OkAt H w l ↔ OkAt F w l := by
    unfold OkAt
    refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hjl => ?_
    have hnd : ¬ p ∣ w + (l.take j).sum := by
      apply h.not_p_of_not_T
      intro hd
      exact hl j hj hjl ((Nat.dvd_add_right hw).mp hd)
    exact (h.agree _ hnd).symm
  exact if_congr this rfl rfl

lemma bit_congr {S : Finset ℕ} {n m : ℕ} (h : n ∈ S ↔ m ∈ S) : bit S n = bit S m := by
  unfold bit
  by_cases h1 : n ∈ S
  · simp [h1, h.mp h1]
  · have h2 : m ∉ S := fun h2 => h1 (h.mpr h2)
    simp [h1, h2]

lemma hZT (h : ExcSetting N F H p T P E x y M) (z : ℕ) (hz : z ∈ ({E, x} : Multiset ℕ)) :
    T ∣ z := by
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact h.hTE
  · exact h.hTx

lemma hZM (h : ExcSetting N F H p T P E x y M) (z : ℕ) (hz : z ∈ ({E, x} : Multiset ℕ)) :
    z ∉ M :=
  fun hzM => h.hM.not_dvd_of_mem hzM (h.hZT z hz)

lemma hEx (h : ExcSetting N F H p T P E x y M) : E ∉ x ::ₘ M := by
  intro hm
  rcases Multiset.mem_cons.mp hm with hE | hE
  · exact h.hpx (hE ▸ h.hpE)
  · exact h.hM.not_dvd_of_mem hE h.hTE

lemma hxM (h : ExcSetting N F H p T P E x y M) : x ∉ M :=
  fun hm => h.hM.not_dvd_of_mem hm h.hTx

lemma hM0 (h : ExcSetting N F H p T P E x y M) : M ≠ 0 := by
  intro h0
  have := h.hM.2.1
  rw [h0] at this
  simp at this

/-- A proper prefix of an order of `{E, x} ⊎ M` that is neither headed nor tailed by `E` has total
off `pℤ`, so both cut sets give it the same indicator. -/
lemma mid_shared (h : ExcSetting N F H p T P E x y M) {l : List ℕ}
    (hl : (l : Multiset ℕ) = E ::ₘ x ::ₘ M) (hh : l.head? ≠ some E)
    (hlast : l.getLast? ≠ some E) : indZ H 0 l = indZ F 0 l := by
  classical
  have hZ : ({E, x} : Multiset ℕ) + M = E ::ₘ x ::ₘ M := by
    simp [Multiset.insert_eq_cons, Multiset.cons_add]
  have hlZ : (l : Multiset ℕ) = {E, x} + M := by rw [hl, hZ]
  have hsum : l.sum = N := by
    have := congrArg Multiset.sum hl
    rw [Multiset.sum_coe] at this
    rw [this]
    simp only [Multiset.sum_cons, h.hMy]
    have := h.hxy
    omega
  unfold indZ
  have : OkAt H 0 l ↔ OkAt F 0 l := by
    unfold OkAt
    refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hjl => ?_
    have hnd : ¬ p ∣ 0 + (l.take j).sum := by
      intro hd
      rw [zero_add] at hd
      have hTd : T ∣ (l.take j).sum := dvd_trans h.hTp hd
      have hdrop : N = (l.take j).sum + (l.drop j).sum := by
        rw [← hsum, ← List.sum_append, List.take_append_drop]
      rcases prefix_cases h.hM h.hZT h.hZM hlZ hTd with hR | hS
      · rcases le_pair hR with h0 | h0 | h0 | h0
        · rw [Multiset.coe_eq_zero] at h0
          have := congrArg List.length h0
          rw [List.length_take, List.length_nil] at this
          omega
        · exact hh (head_of_take_singleton hj h0)
        · have : (l.take j).sum = x := by rw [← Multiset.sum_coe, h0]; simp
          rw [this] at hd
          exact h.hpx hd
        · have : (l.take j).sum = E + x := by rw [← Multiset.sum_coe, h0]; simp
          rw [this] at hd
          exact h.hpx ((Nat.dvd_add_right h.hpE).mp hd)
      · have hpd : p ∣ (l.take j).sum + (l.drop j).sum := hdrop ▸ h.hpN
        have hpd' : p ∣ (l.drop j).sum := (Nat.dvd_add_right hd).mp hpd
        rcases le_pair hS with h0 | h0 | h0 | h0
        · rw [Multiset.coe_eq_zero] at h0
          have := congrArg List.length h0
          rw [List.length_drop, List.length_nil] at this
          omega
        · exact hlast (last_of_drop_singleton hjl h0)
        · have : (l.drop j).sum = x := by rw [← Multiset.sum_coe, h0]; simp
          rw [this] at hpd'
          exact h.hpx hpd'
        · have : (l.drop j).sum = E + x := by rw [← Multiset.sum_coe, h0]; simp
          rw [this] at hpd'
          exact h.hpx ((Nat.dvd_add_right h.hpE).mp hpd')
    exact (h.agree _ hnd).symm
  exact if_congr this rfl rfl

/-- Parts of an order of `x ⊎ M` are positive. -/
lemma pos_of_mem_xM (h : ExcSetting N F H p T P E x y M) {l : List ℕ}
    (hl : (l : Multiset ℕ) = x ::ₘ M) (a : ℕ) (ha : a ∈ l) : 0 < a := by
  have : a ∈ x ::ₘ M := by rw [← hl]; exact ha
  rcases Multiset.mem_cons.mp this with rfl | hm
  · exact h.hx
  · exact h.hM.1 a hm

/-- Placing `E` first or last in an order of `E ⊎ x ⊎ M` with `x` strictly inside gives opposite
contributions. -/
lemma mid_x (h : ExcSetting N F H p T P E x y M) {l : List ℕ}
    (hl : (l : Multiset ℕ) = x ::ₘ M) (hh : l.head? ≠ some x) (hlast : l.getLast? ≠ some x) :
    (indZ F 0 (E :: l) - indZ H 0 (E :: l)) + (indZ F 0 (l ++ [E]) - indZ H 0 (l ++ [E])) = 0 := by
  have hpo := prefOff_of_head_last_ne h.hM h.hTx h.hxM hl hh hlast
  have hpos := h.pos_of_mem_xM hl
  have hne : l ≠ [] := by
    rintro rfl
    simp at hl
  have hsum : l.sum = x + y := by
    have := congrArg Multiset.sum hl
    rw [Multiset.sum_coe] at this
    rw [this]
    simp [h.hMy]
  have hxy := h.hxy
  have hb : 0 + E + l.sum ≤ N := by rw [hsum]; omega
  rw [indZ_cons hne, indZ_cons hne, indZ_append_singleton hne, indZ_append_singleton hne]
  have e1 : indZ H (0 + E) l = indZ F 0 l := by
    have hE0 : T ∣ 0 + E := by simpa using h.hTE
    rw [h.indZ_agree hpo hE0]
    simpa using indZ_shift_of_period h.hPE h.per hpo hpos (dvd_zero T) hb
  have e2 : indZ F (0 + E) l = indZ F 0 l := by
    simpa using indZ_shift_of_period h.hPE h.per hpo hpos (dvd_zero T) hb
  have e3 : indZ H 0 l = indZ F 0 l := h.indZ_agree hpo (dvd_zero T)
  have e4 : bit F (0 + l.sum) - bit H (0 + l.sum) = -(bit F E - bit H E) := by
    have : N - E = 0 + l.sum := by omega
    rw [← this]; exact h.odd
  rw [e1, e2, e3]
  simp only [zero_add] at e4 ⊢
  linear_combination indZ F 0 l * e4

section OrdersOfM

variable (h : ExcSetting N F H p T P E x y M) {m : List ℕ} (hm : m ∈ orders M)
include h hm

lemma m_ne : m ≠ [] := by
  rintro rfl
  have h1 := length_of_mem_orders hm
  have h2 := h.hM.2.1
  simp at h1
  omega

lemma m_sum : m.sum = y := (sum_of_mem_orders hm).trans h.hMy

lemma m_pos (a : ℕ) (ha : a ∈ m) : 0 < a := h.hM.1 a (mem_of_mem_orders hm ha)

lemma m_pref : PrefOff T m := prefOff_of_mem_orders h.hM hm

omit hm in
lemma odd' : bit F (x + y) - bit H (x + y) = -(bit F E - bit H E) := by
  have hxy := h.hxy
  have : N - E = x + y := by omega
  rw [← this]; exact h.odd

/-- `E` then `x` then `M`. -/
lemma f1 :
    indZ F 0 (E :: x :: m) - indZ H 0 (E :: x :: m) =
      (bit F E - bit H E) * bit F (E + x) * indZ F x m := by
  have hne := h.m_ne hm
  have hpE : ¬ p ∣ E + x := fun hd => h.hpx ((Nat.dvd_add_right h.hpE).mp hd)
  have hpo := h.m_pref hm
  have hpos := h.m_pos hm
  have hsum := h.m_sum hm
  have hxy := h.hxy
  have i1 : indZ F (E + x) m = indZ F x m := by
    rw [add_comm]
    exact indZ_shift_of_period h.hPE h.per hpo hpos h.hTx (by rw [hsum]; omega)
  have i2 : indZ H (E + x) m = indZ F x m := by
    rw [h.indZ_agree hpo (Nat.dvd_add h.hTE h.hTx), i1]
  simp only [indZ_cons (List.cons_ne_nil x m), indZ_cons hne, zero_add]
  rw [h.bit_agree hpE, i1, i2]
  ring

/-- `x` then `M` then `E`. -/
lemma f2 :
    indZ F 0 ((x :: m) ++ [E]) - indZ H 0 ((x :: m) ++ [E]) =
      -((bit F E - bit H E) * bit F x * indZ F x m) := by
  have hne := h.m_ne hm
  have hpo := h.m_pref hm
  have hsum := h.m_sum hm
  have hpx := h.hpx
  have i2 : indZ H x m = indZ F x m := h.indZ_agree hpo h.hTx
  have hs : (x :: m).sum = x + y := by simp [hsum]
  simp only [indZ_append_singleton (List.cons_ne_nil x m), indZ_cons hne, zero_add, hs]
  rw [h.bit_agree hpx, i2]
  have := h.odd'
  linear_combination (bit F x * indZ F x m) * this

/-- `E` then `M` then `x`. -/
lemma f3 :
    indZ F 0 (E :: (m ++ [x])) - indZ H 0 (E :: (m ++ [x])) =
      (bit F E - bit H E) * bit F (E + y) * indZ F 0 m := by
  have hne := h.m_ne hm
  have hpE : ¬ p ∣ E + y := fun hd => h.hpy ((Nat.dvd_add_right h.hpE).mp hd)
  have hpo := h.m_pref hm
  have hpos := h.m_pos hm
  have hsum := h.m_sum hm
  have hxy := h.hxy
  have hne' : m ++ [x] ≠ [] := by simp
  have i1 : indZ F E m = indZ F 0 m := by
    simpa using indZ_shift_of_period h.hPE h.per hpo hpos (dvd_zero T) (w := 0)
      (by rw [hsum]; omega)
  have i2 : indZ H E m = indZ F 0 m := by
    rw [h.indZ_agree hpo h.hTE, i1]
  simp only [indZ_cons hne', indZ_append_singleton hne, zero_add, hsum]
  rw [h.bit_agree hpE, i1, i2]
  ring

/-- `M` then `x` then `E`. -/
lemma f4 :
    indZ F 0 ((m ++ [x]) ++ [E]) - indZ H 0 ((m ++ [x]) ++ [E]) =
      -((bit F E - bit H E) * bit F y * indZ F 0 m) := by
  have hne := h.m_ne hm
  have hpo := h.m_pref hm
  have hsum := h.m_sum hm
  have hne' : m ++ [x] ≠ [] := by simp
  have hpy := h.hpy
  have i2 : indZ H 0 m = indZ F 0 m := h.indZ_agree hpo (dvd_zero T)
  have hs : (m ++ [x]).sum = y + x := by simp [hsum]
  simp only [indZ_append_singleton hne', indZ_append_singleton hne, zero_add, hs, hsum]
  rw [h.bit_agree hpy, i2]
  have := h.odd'
  rw [add_comm y x]
  linear_combination (bit F y * indZ F 0 m) * this

end OrdersOfM

/-- `eq:excursion` as an identity between counts of orders: with `a_E = [E ∈ F] - [E ∈ H]`. -/
theorem excursion_core (h : ExcSetting N F H p T P E x y M) :
    ((orderCount F (M + {E, x}) : ℤ) - orderCount H (M + {E, x})) =
      (bit F E - bit H E) * (bit F (E + x) - bit F x) *
        ((shiftCount F x M : ℤ) - shiftCount F 0 M) := by
  classical
  have hxy := h.hxy
  have hQ : M + ({E, x} : Multiset ℕ) = E ::ₘ x ::ₘ M := by
    rw [add_comm]
    simp [Multiset.insert_eq_cons]
  have hQne : x ::ₘ M ≠ 0 := Multiset.cons_ne_zero
  rw [orderCount_eq_sum, orderCount_eq_sum, hQ, ← Finset.sum_sub_distrib]
  rw [sum_orders_split (f := fun l => indZ F 0 l - indZ H 0 l) h.hEx hQne]
  have hC : ∑ l ∈ (orders (E ::ₘ x ::ₘ M)).filter
      (fun l => ¬ l.head? = some E ∧ ¬ l.getLast? = some E), (indZ F 0 l - indZ H 0 l) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_filter, mem_orders] at hl
    rw [h.mid_shared hl.1 hl.2.1 hl.2.2]
    ring
  rw [hC, add_zero, ← Finset.sum_add_distrib]
  rw [sum_orders_split (f := fun l => (indZ F 0 (E :: l) - indZ H 0 (E :: l)) +
    (indZ F 0 (l ++ [E]) - indZ H 0 (l ++ [E]))) h.hxM h.hM0]
  have hD : ∑ l ∈ (orders (x ::ₘ M)).filter
      (fun l => ¬ l.head? = some x ∧ ¬ l.getLast? = some x),
      ((indZ F 0 (E :: l) - indZ H 0 (E :: l)) +
        (indZ F 0 (l ++ [E]) - indZ H 0 (l ++ [E]))) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_filter, mem_orders] at hl
    exact h.mid_x hl.1 hl.2.1 hl.2.2
  rw [hD, add_zero, ← Finset.sum_add_distrib]
  have hrx : bit F (E + y) = bit F x := by
    apply bit_congr
    have : E + y = N - x := by omega
    rw [this]; exact h.reflx
  have hry : bit F y = bit F (E + x) := by
    apply bit_congr
    have : E + x = N - y := by omega
    rw [this]; exact h.refly.symm
  have key : ∀ m ∈ orders M,
      (((indZ F 0 (E :: (x :: m)) - indZ H 0 (E :: (x :: m))) +
          (indZ F 0 ((x :: m) ++ [E]) - indZ H 0 ((x :: m) ++ [E]))) +
        ((indZ F 0 (E :: (m ++ [x])) - indZ H 0 (E :: (m ++ [x]))) +
          (indZ F 0 ((m ++ [x]) ++ [E]) - indZ H 0 ((m ++ [x]) ++ [E])))) =
      (bit F E - bit H E) * (bit F (E + x) - bit F x) * (indZ F x m - indZ F 0 m) := by
    intro m hm
    rw [h.f1 hm, h.f2 hm, h.f3 hm, h.f4 hm, hrx, hry]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_sub_distrib, shiftCount_eq_sum,
    shiftCount_eq_sum]

end ExcSetting

end SkewRibbonAYB
