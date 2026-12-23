-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionJTInsert.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionJTInsert.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionJTInsert.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionJTBorder

/-!
# The inserted-row determinants of a marked source

Formalizes the displayed claim of `shields-2026-skew-ribbon-recognition.tex`
(`rt:principal-star`, "The actual source blocks and endpoint records"): reinserting the row
`r x + s` and the column `r y + t` into the native lists `I_M`, `C_M` leaves the actual row
composition of length `x - y` in the middle and `M - x + y` copies of each native strip outside
it, so the sorted determinant is `G_{x-y} (B C)^{M-x+y}` for `x ≥ y`, where `G_j` is the sorted
determinant at the single coarse span `M = j`, `y = 0`.

`NativeData` records the cuts: marked sets in `[0, v]`, private sets in `(v, r-1]`, equal sizes.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {R : Type*} [CommRing R]

/-- The cuts of a marked source: marked sets lie in `[0, v]`, private sets in `(v, r - 1]`, and
rows and columns have equal sizes blockwise. -/
structure NativeData (r v : ℤ) (Bp Bm Cp Cm : Finset ℤ) : Prop where
  hv : v < r
  hv0 : 0 ≤ v
  hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v
  hm : ∀ x ∈ Bm, v < x ∧ x ≤ r - 1
  hp' : ∀ x ∈ Cp, 0 ≤ x ∧ x ≤ v
  hm' : ∀ x ∈ Cm, v < x ∧ x ≤ r - 1
  hcp : Bp.card = Cp.card
  hcm : Bm.card = Cm.card

namespace NativeData

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ}

theorem rr (d : NativeData r v Bp Bm Cp Cm) {a b : ℕ} (hab : a < b) :
    ∀ x ∈ nativeBlock r Bp Bm a, ∀ y ∈ nativeBlock r Bp Bm b, x < y :=
  nativeBlock_lt d.hv d.hp d.hm d.hp d.hm d.hv0 hab

theorem cc (d : NativeData r v Bp Bm Cp Cm) {a b : ℕ} (hab : a < b) :
    ∀ x ∈ nativeBlock r Cp Cm a, ∀ y ∈ nativeBlock r Cp Cm b, x < y :=
  nativeBlock_lt d.hv d.hp' d.hm' d.hp' d.hm' d.hv0 hab

theorem rc (d : NativeData r v Bp Bm Cp Cm) {a b : ℕ} (hab : a < b) :
    ∀ x ∈ nativeBlock r Bp Bm a, ∀ y ∈ nativeBlock r Cp Cm b, x < y :=
  nativeBlock_lt d.hv d.hp d.hm d.hp' d.hm' d.hv0 hab

theorem card_block (d : NativeData r v Bp Bm Cp Cm) (a : ℕ) :
    (nativeBlock r Bp Bm a).card = (nativeBlock r Cp Cm a).card := by
  unfold nativeBlock
  split_ifs <;> rw [card_shiftSet, card_shiftSet]
  · exact d.hcp
  · exact d.hcm

end NativeData

section generic

variable {r v : ℤ} {Sp Sm : Finset ℤ}

theorem nativeBlock_nonneg (hv : v < r) (hv0 : 0 ≤ v) (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v)
    (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1) (a : ℕ) : ∀ x ∈ nativeBlock r Sp Sm a, 0 ≤ x := by
  intro x hx
  have h1 := (nativeBlock_bounds hv hp hm a x hx).1
  have hr : 0 ≤ r := by linarith
  have : 0 ≤ r * ((a / 2 : ℕ) : ℤ) := mul_nonneg hr (Nat.cast_nonneg _)
  have h2 : (0 : ℤ) ≤ (if a % 2 = 0 then 0 else v + 1) := by split_ifs <;> linarith
  linarith

/-- Elements of the first `n` blocks lie below every element of a later block. -/
theorem chain_lt {Tp Tm : Finset ℤ} (hv : v < r) (hv0 : 0 ≤ v)
    (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1)
    (hp' : ∀ x ∈ Tp, 0 ≤ x ∧ x ≤ v) (hm' : ∀ x ∈ Tm, v < x ∧ x ≤ r - 1) {n b : ℕ} (hnb : n ≤ b) :
    ∀ x ∈ chainUnion (nativeBlock r Sp Sm) n, ∀ y ∈ nativeBlock r Tp Tm b, x < y := by
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
  exact nativeBlock_lt hv hp hm hp' hm' hv0 (lt_of_lt_of_le (Finset.mem_range.1 ha) hnb) x hxa y hy

/-- A row `r x + s`, `s ≤ v`, lies below every element of every block of index `> 2 x`. -/
theorem rho_lt_block {Tp Tm : Finset ℤ} (hv : v < r) (hv0 : 0 ≤ v)
    (hp' : ∀ x ∈ Tp, 0 ≤ x ∧ x ≤ v) (hm' : ∀ x ∈ Tm, v < x ∧ x ≤ r - 1) {s : ℤ} (hs : s ≤ v)
    {x b : ℕ} (hb : 2 * x + 1 ≤ b) : ∀ y ∈ nativeBlock r Tp Tm b, r * (x : ℤ) + s < y := by
  intro y hy
  have h1 := (nativeBlock_bounds hv hp' hm' b y hy).1
  have hr : 0 < r := by linarith
  rcases Nat.mod_two_eq_zero_or_one b with e | e
  · have hx : (x : ℤ) + 1 ≤ ((b / 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : x + 1 ≤ b / 2)
    simp only [e, if_true] at h1
    nlinarith
  · have hx : (x : ℤ) ≤ ((b / 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : x ≤ b / 2)
    simp only [e, one_ne_zero, if_false] at h1
    nlinarith

/-- A row `r x + s` with `0 ≤ s ≤ v`, `s ∉ Sp`, lies in no block. -/
theorem rho_notmem_block (hv : v < r) (hv0 : 0 ≤ v) (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v)
    (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1) {s : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Sp)
    (x a : ℕ) : r * (x : ℤ) + s ∉ nativeBlock r Sp Sm a := by
  intro hmem
  unfold nativeBlock at hmem
  have hr : 0 < r := by linarith
  by_cases he : a % 2 = 0
  · rw [if_pos he] at hmem
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hmem
    obtain ⟨hb0, hbv⟩ := hp b hb
    set j : ℤ := ((a / 2 : ℕ) : ℤ)
    have key : r * (x - j) = b - s := by linarith
    have hxj : (x : ℤ) = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (x : ℤ) - j ≤ -1 := by omega
        nlinarith
      · have : (x : ℤ) - j ≥ 1 := by omega
        nlinarith
    have : b = s := by rw [hxj] at key; linarith [key, mul_zero r, sub_self j]
    exact hsp (this ▸ hb)
  · rw [if_neg he] at hmem
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hmem
    obtain ⟨hb0, hbv⟩ := hm b hb
    set j : ℤ := ((a / 2 : ℕ) : ℤ)
    have key : r * (x - j) = b - s := by linarith
    by_cases hxj : (x : ℤ) ≤ j
    · have : r * (x - j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
      linarith
    · have : (x : ℤ) - j ≥ 1 := by omega
      nlinarith

/-! ### Translating and peeling blocks -/

theorem shiftSet_shiftSet (c c' : ℤ) (S : Finset ℤ) :
    shiftSet c (shiftSet c' S) = shiftSet (c + c') S := by
  unfold shiftSet
  rw [Finset.image_image]
  congr 1
  ext x
  simp; ring

theorem insert_shiftSet (c a : ℤ) (X : Finset ℤ) :
    insert (a + c) (shiftSet c X) = shiftSet c (insert a X) := by
  unfold shiftSet; rw [Finset.image_insert]

theorem nativeBlock_add_two (r : ℤ) (Sp Sm : Finset ℤ) (a : ℕ) :
    nativeBlock r Sp Sm (a + 2) = shiftSet r (nativeBlock r Sp Sm a) := by
  unfold nativeBlock
  have e1 : (a + 2) % 2 = a % 2 := by omega
  have e2 : (a + 2) / 2 = a / 2 + 1 := by omega
  rw [e1, e2]
  split_ifs <;> rw [shiftSet_shiftSet] <;> congr 1 <;> push_cast <;> ring

theorem chainUnion_add_two (r : ℤ) (Sp Sm : Finset ℤ) (n : ℕ) :
    chainUnion (nativeBlock r Sp Sm) (n + 2) =
      chainUnion (nativeBlock r Sp Sm) 2 ∪ shiftSet r (chainUnion (nativeBlock r Sp Sm) n) := by
  induction n with
  | zero => simp [chainUnion, shiftSet]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, chainUnion_succ (nativeBlock r Sp Sm) (n + 2), ih,
      nativeBlock_add_two, chainUnion_succ (nativeBlock r Sp Sm) n]
    unfold shiftSet
    rw [Finset.image_union]
    ac_rfl

theorem chain_nonneg (hv : v < r) (hv0 : 0 ≤ v) {Sp Sm : Finset ℤ}
    (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1) (n : ℕ) :
    ∀ x ∈ chainUnion (nativeBlock r Sp Sm) n, 0 ≤ x := by
  intro x hx
  obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.1 hx
  exact nativeBlock_nonneg hv hv0 hp hm a x hxa

theorem chain_le (hv : v < r) (hv0 : 0 ≤ v) {Sp Sm : Finset ℤ}
    (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1) :
    ∀ x ∈ chainUnion (nativeBlock r Sp Sm) 2, x ≤ r - 1 := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
  have h1 := (nativeBlock_bounds hv hp hm a x hxa).2
  have ha2 : a = 0 ∨ a = 1 := by have := Finset.mem_range.1 ha; omega
  rcases ha2 with rfl | rfl <;> simp at h1 <;> linarith

end generic

/-! ### Reinserting one row and one column -/

section insert

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)

include d hs0 hs hsp ht0 ht htp

theorem card_ins (x y n : ℕ) :
    (insert (r * x + s) (chainUnion (nativeBlock r Bp Bm) n)).card =
      (insert (r * y + t) (chainUnion (nativeBlock r Cp Cm) n)).card := by
  have n1 : r * (x : ℤ) + s ∉ chainUnion (nativeBlock r Bp Bm) n := by
    intro hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hmem
    exact rho_notmem_block d.hv d.hv0 d.hp d.hm hs0 hs hsp x a ha
  have n2 : r * (y : ℤ) + t ∉ chainUnion (nativeBlock r Cp Cm) n := by
    intro hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hmem
    exact rho_notmem_block d.hv d.hv0 d.hp' d.hm' ht0 ht htp y a ha
  rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
    chainUnion_card _ (fun a b hab => d.rr hab), chainUnion_card _ (fun a b hab => d.cc hab)]
  exact congrArg (· + 1) (Finset.sum_congr rfl fun a _ => d.card_block a)

/-- Adding the block `n` multiplies the inserted determinant by that block's determinant, once
the inserted row and column lie below it. -/
theorem peel (h : ℤ → R) (hneg : ∀ n : ℤ, n < 0 → h n = 0) {x y n : ℕ} (hxn : 2 * x + 1 ≤ n)
    (hyn : 2 * y + 1 ≤ n) :
    jtDet h (insert (r * x + s) (chainUnion (nativeBlock r Bp Bm) (n + 1)))
        (insert (r * y + t) (chainUnion (nativeBlock r Cp Cm) (n + 1))) =
      jtDet h (insert (r * x + s) (chainUnion (nativeBlock r Bp Bm) n))
          (insert (r * y + t) (chainUnion (nativeBlock r Cp Cm) n)) *
        jtDet h (nativeBlock r Bp Bm n) (nativeBlock r Cp Cm n) := by
  rw [chainUnion_succ, chainUnion_succ, ← Finset.insert_union, ← Finset.insert_union]
  refine jtDet_union h ?_ ?_ (card_ins d hs0 hs hsp ht0 ht htp x y n) (d.card_block n) ?_
  · intro a ha b hb
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact rho_lt_block d.hv d.hv0 d.hp d.hm hs hxn b hb
    · exact chain_lt d.hv d.hv0 d.hp d.hm d.hp d.hm le_rfl a ha b hb
  · intro a ha b hb
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact rho_lt_block d.hv d.hv0 d.hp' d.hm' ht hyn b hb
    · exact chain_lt d.hv d.hv0 d.hp' d.hm' d.hp' d.hm' le_rfl a ha b hb
  · intro a ha b hb
    apply hneg
    rw [sub_neg]
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact rho_lt_block d.hv d.hv0 d.hp' d.hm' hs hxn b hb
    · exact chain_lt d.hv d.hv0 d.hp d.hm d.hp' d.hm' le_rfl a ha b hb

/-- The sorted determinant of the lists `I_M ∪ {r x + s}`, `C_M ∪ {r y + t}`. -/
noncomputable def insDet (h : ℤ → R) (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (s t : ℤ) (x y M : ℕ) : R :=
  jtDet h (insert (r * x + s) (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)))
    (insert (r * y + t) (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)))

/-- Raising the coarse span by one multiplies by `B C`. -/
theorem insDet_succ (h : ℤ → R) (hneg : ∀ n : ℤ, n < 0 → h n = 0) {x y M : ℕ} (hx : x ≤ M)
    (hy : y ≤ M) :
    insDet h r Bp Bm Cp Cm s t x y (M + 1) =
      insDet h r Bp Bm Cp Cm s t x y M * (jtDet h Bp Cp * jtDet h Bm Cm) := by
  unfold insDet
  rw [show 2 * (M + 1) + 1 = (2 * M + 1 + 1) + 1 by ring,
    peel d hs0 hs hsp ht0 ht htp h hneg (n := 2 * M + 1 + 1) (by omega) (by omega),
    peel d hs0 hs hsp ht0 ht htp h hneg (n := 2 * M + 1) (by omega) (by omega),
    jtDet_nativeBlock, jtDet_nativeBlock]
  have e1 : (2 * M + 1) % 2 = 1 := by omega
  have e2 : (2 * M + 1 + 1) % 2 = 0 := by omega
  rw [e1, e2]
  simp only [one_ne_zero, if_false, if_true]
  ring

theorem insDet_top (h : ℤ → R) (hneg : ∀ n : ℤ, n < 0 → h n = 0) {x y : ℕ} (hxy : y ≤ x) (e : ℕ) :
    insDet h r Bp Bm Cp Cm s t x y (x + e) =
      insDet h r Bp Bm Cp Cm s t x y x * (jtDet h Bp Cp * jtDet h Bm Cm) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [← add_assoc, insDet_succ d hs0 hs hsp ht0 ht htp h hneg (by omega) (by omega), ih, pow_succ]
    ring

/-- Removing the two lowest blocks (marked and private) shifts everything down by one period. -/
theorem insDet_low (h : ℤ → R) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (x y : ℕ) :
    insDet h r Bp Bm Cp Cm s t (x + 1) (y + 1) (x + 1) =
      (jtDet h Bp Cp * jtDet h Bm Cm) * insDet h r Bp Bm Cp Cm s t x y x := by
  unfold insDet
  rw [show 2 * (x + 1) + 1 = (2 * x + 1) + 2 by ring,
    chainUnion_add_two r Bp Bm (2 * x + 1), chainUnion_add_two r Cp Cm (2 * x + 1),
    ← Finset.union_insert, ← Finset.union_insert]
  have hρ : r * ((x + 1 : ℕ) : ℤ) + s = (r * (x : ℤ) + s) + r := by push_cast; ring
  have hγ : r * ((y + 1 : ℕ) : ℤ) + t = (r * (y : ℤ) + t) + r := by push_cast; ring
  rw [hρ, hγ, insert_shiftSet, insert_shiftSet]
  have hxnn : 0 ≤ r * (x : ℤ) + s := by
    have : 0 ≤ r := by linarith [d.hv, d.hv0]
    have := mul_nonneg this (Nat.cast_nonneg (α := ℤ) x)
    linarith
  have hynn : 0 ≤ r * (y : ℤ) + t := by
    have : 0 ≤ r := by linarith [d.hv, d.hv0]
    have := mul_nonneg this (Nat.cast_nonneg (α := ℤ) y)
    linarith
  have lowR := chain_le d.hv d.hv0 d.hp d.hm
  have lowC := chain_le d.hv d.hv0 d.hp' d.hm'
  have highR : ∀ b ∈ shiftSet r (insert (r * (x : ℤ) + s) (chainUnion (nativeBlock r Bp Bm)
      (2 * x + 1))), r ≤ b := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    rcases Finset.mem_insert.1 hc with rfl | hc
    · linarith
    · linarith [chain_nonneg d.hv d.hv0 d.hp d.hm _ c hc]
  have highC : ∀ b ∈ shiftSet r (insert (r * (y : ℤ) + t) (chainUnion (nativeBlock r Cp Cm)
      (2 * x + 1))), r ≤ b := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    rcases Finset.mem_insert.1 hc with rfl | hc
    · linarith
    · linarith [chain_nonneg d.hv d.hv0 d.hp' d.hm' _ c hc]
  rw [jtDet_union h (fun a ha b hb => by linarith [lowR a ha, highR b hb])
    (fun a ha b hb => by linarith [lowC a ha, highC b hb]) ?_ ?_
    (fun a ha b hb => hneg _ (sub_neg.2 (by linarith [lowR a ha, highC b hb]))),
    jtDet_shiftSet]
  · have hBC : jtDet h (chainUnion (nativeBlock r Bp Bm) 2) (chainUnion (nativeBlock r Cp Cm) 2) =
        jtDet h Bp Cp * jtDet h Bm Cm := by
      rw [jtDet_chain h _ _ (fun a b hab => d.rr hab) (fun a b hab => d.cc hab) d.card_block
        (fun a b hab x hx y hy => hneg _ (sub_neg.2 (d.rc hab x hx y hy)))]
      simp [Finset.prod_range_succ, jtDet_nativeBlock]
    rw [hBC]
  · rw [chainUnion_card _ (fun a b hab => d.rr hab), chainUnion_card _ (fun a b hab => d.cc hab)]
    exact Finset.sum_congr rfl fun a _ => d.card_block a
  · rw [card_shiftSet, card_shiftSet]
    exact card_ins d hs0 hs hsp ht0 ht htp x y _

theorem insDet_low_iter (h : ℤ → R) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (y : ℕ) :
    ∀ x : ℕ, y ≤ x → insDet h r Bp Bm Cp Cm s t x y x =
      (jtDet h Bp Cp * jtDet h Bm Cm) ^ y * insDet h r Bp Bm Cp Cm s t (x - y) 0 (x - y) := by
  induction y with
  | zero => intro x _; simp
  | succ y ih =>
    intro x hx
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    rw [insDet_low d hs0 hs hsp ht0 ht htp h hneg, ih x' (by omega), pow_succ,
      show x' + 1 - (y + 1) = x' - y by omega]
    ring

/-- `G_j`: the sorted determinant at coarse span `j` with the inserted row `r j + s` and the
inserted column `t`. -/
noncomputable def insG (h : ℤ → R) (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (s t : ℤ) (j : ℕ) : R :=
  insDet h r Bp Bm Cp Cm s t j 0 j

/-- **The inserted-row determinants** (`rt:principal-star`): for `y ≤ x ≤ M` the sorted
determinant of `I_M ∪ {r x + s}`, `C_M ∪ {r y + t}` is `G_{x-y} (B C)^{M-x+y}`. -/
theorem insDet_formula (h : ℤ → R) (hneg : ∀ n : ℤ, n < 0 → h n = 0) {x y M : ℕ} (hyx : y ≤ x)
    (hxM : x ≤ M) :
    insDet h r Bp Bm Cp Cm s t x y M =
      insG h r Bp Bm Cp Cm s t (x - y) * (jtDet h Bp Cp * jtDet h Bm Cm) ^ (M - x + y) := by
  obtain ⟨e, rfl⟩ : ∃ e, M = x + e := ⟨M - x, by omega⟩
  rw [insDet_top d hs0 hs hsp ht0 ht htp h hneg hyx, insDet_low_iter d hs0 hs hsp ht0 ht htp h hneg
    y x hyx, insG, show x + e - x + y = e + y by omega, pow_add]
  ring

end insert

end SkewRibbonRecognition
