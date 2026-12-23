/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsBase.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.ExcursionsCoefficient
import SkewRibbonAYB.ExcursionsCubic
import SkewRibbonAYB.ExcursionsConst
import SkewRibbonAYB.PrivatePeriodCore

/-!
# The complementary lengths: reflection facts and the cubic identity

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`lem:complementary-lengths`, base case: the relations `K_{y-i} = C_i - B(i)`,
`C_{y-i} = K_i - B(i)`, `e_{y-i} = -e_i`, `e_i B(i) = 0`, and `eq:cubic`).

`BaseCtx` bundles what the base case uses about a cut set `F` and the complementary lengths
`x, y`.  The relations and the cubic identity are stated for the cut bits `bit F`.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-- The facts about the cut set `F`, the odd function `B` on `ℤ/p` with period `ℓ`, the period `P`
of the word off `ℓℤ`, and the complementary lengths `x, y` used by the base case. -/
structure BaseCtx (N : ℕ) (F : Finset ℕ) (p ℓ P : ℕ) (B : ZMod p → ℤ) (x y : ℕ) : Prop where
  hN : 0 < N
  hpN : p ∣ N
  hℓP : ℓ ∣ P
  hPp : P ∣ p
  hper : CommonPeriodic N F ℓ P
  hBper : IsPeriod B ℓ
  hrefl : ∀ n : ℕ, 0 < n → n < N → ¬ ℓ ∣ n → bit F n - bit F (N - n) = B (n : ZMod p)
  hx : 0 < x
  hy : 0 < y
  hlx : ℓ ∣ x
  hly : ℓ ∣ y
  hPxy : P ∣ x + y
  hxyN : x + y ≤ N

namespace BaseCtx

variable {N : ℕ} {F : Finset ℕ} {p ℓ P : ℕ} {B : ZMod p → ℤ} {x y : ℕ}

lemma swap (h : BaseCtx N F p ℓ P B x y) : BaseCtx N F p ℓ P B y x :=
  { h with
    hx := h.hy
    hy := h.hx
    hlx := h.hly
    hly := h.hlx
    hPxy := by rw [add_comm]; exact h.hPxy
    hxyN := by rw [add_comm]; exact h.hxyN }

lemma B_add (h : BaseCtx N F p ℓ P B x y) {n k : ℕ} (hk : ℓ ∣ k) :
    B ((n + k : ℕ) : ZMod p) = B (n : ZMod p) := by
  obtain ⟨t, rfl⟩ := hk
  have := period_mul h.hBper t (n : ZMod p)
  rw [Nat.cast_add, mul_comm ℓ t]
  exact this

lemma exists_gap (h : BaseCtx N F p ℓ P B x y) : ∃ k, N = x + y + P * k := by
  have h1 : P ∣ N := dvd_trans h.hPp h.hpN
  obtain ⟨k, hk⟩ := (Nat.dvd_sub h1 h.hPxy)
  exact ⟨k, by have := h.hxyN; omega⟩

/-- `K_{y-n} = C_n - B(n)`. -/
lemma R1 (h : BaseCtx N F p ℓ P B x y) {n : ℕ} (hn0 : 0 < n) (hny : n < y) (hnl : ¬ ℓ ∣ n) :
    bit F (x + (y - n)) = bit F n - B (n : ZMod p) := by
  obtain ⟨k, hk⟩ := h.exists_gap
  have hnN : n < N := by have := h.hxyN; omega
  have h1 := h.hrefl n hn0 hnN hnl
  have hq : ¬ ℓ ∣ x + (y - n) := by
    intro hd
    have : ℓ ∣ n := by
      have h2 : ℓ ∣ (x + (y - n)) + n := by
        have : (x + (y - n)) + n = x + y := by omega
        rw [this]; exact dvd_add h.hlx h.hly
      exact (Nat.dvd_add_right hd).mp h2
    exact hnl this
  have h2 : bit F (x + (y - n) + P * k) = bit F (x + (y - n)) := by
    apply bit_eq_iff.mpr
    exact mem_add_period_mul_iff h.hN h.hℓP h.hper hq k (by omega)
  have h3 : x + (y - n) + P * k = N - n := by omega
  rw [h3] at h2
  rw [← h2]
  linarith

/-- `C_{y-n} = K_n - B(n)`. -/
lemma R2 (h : BaseCtx N F p ℓ P B x y) {n : ℕ} (hn0 : 0 < n) (hny : n < y) (hnl : ¬ ℓ ∣ n) :
    bit F (y - n) = bit F (x + n) - B (n : ZMod p) := by
  obtain ⟨k, hk⟩ := h.exists_gap
  have hxnN : x + n < N := by have := h.hxyN; omega
  have hxl : ¬ ℓ ∣ x + n := fun hd => hnl ((Nat.dvd_add_right h.hlx).mp hd)
  have h1 := h.hrefl (x + n) (by omega) hxnN hxl
  rw [add_comm x n, h.B_add h.hlx] at h1
  have h1' : bit F (x + n) - bit F (N - (x + n)) = B (n : ZMod p) := by
    rw [add_comm x n]; exact h1
  have hq : ¬ ℓ ∣ y - n := by
    intro hd
    have h2 : ℓ ∣ (y - n) + n := by
      have : (y - n) + n = y := by omega
      rw [this]; exact h.hly
    exact hnl ((Nat.dvd_add_right hd).mp h2)
  have h2 : bit F (y - n + P * k) = bit F (y - n) := by
    apply bit_eq_iff.mpr
    exact mem_add_period_mul_iff h.hN h.hℓP h.hper hq k (by omega)
  have h3 : y - n + P * k = N - (x + n) := by omega
  rw [h3] at h2
  linarith

/-- The cut difference `e_n = C_n - K_n` of the window at `x`. -/
noncomputable def edif (F : Finset ℕ) (x n : ℕ) : ℤ := bit F n - bit F (x + n)

lemma bit_01 (S : Finset ℕ) (n : ℕ) : bit S n = 0 ∨ bit S n = 1 := by
  unfold bit
  by_cases h : n ∈ S <;> simp [h]

lemma edif_neg (h : BaseCtx N F p ℓ P B x y) {n : ℕ} (hn0 : 0 < n) (hny : n < y)
    (hnl : ¬ ℓ ∣ n) : edif F x (y - n) = - edif F x n := by
  unfold edif
  rw [h.R1 hn0 hny hnl, h.R2 hn0 hny hnl]
  ring

lemma edif_mul_B (h : BaseCtx N F p ℓ P B x y) {n : ℕ} (hn0 : 0 < n) (hny : n < y)
    (hnl : ¬ ℓ ∣ n) : edif F x n * B (n : ZMod p) = 0 := by
  have r1 := h.R1 hn0 hny hnl
  have r2 := h.R2 hn0 hny hnl
  have c1 := bit_01 F n
  have c2 := bit_01 F (x + n)
  have c3 := bit_01 F (x + (y - n))
  have c4 := bit_01 F (y - n)
  unfold edif
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rw [c1] at r1 ⊢ <;> rw [c2] at r2 ⊢ <;>
    rcases c3 with c3 | c3 <;> rcases c4 with c4 | c4 <;> rw [c3] at r1 <;> rw [c4] at r2 <;>
    simp <;> omega

end BaseCtx

/-- A sub-multiset of a triple. -/
lemma le_triple {R : Multiset ℕ} {a b c : ℕ} (h : R ≤ ({a, b, c} : Multiset ℕ)) :
    R = 0 ∨ R = {c} ∨ R = {b} ∨ R = {b, c} ∨ R = {a} ∨ R = {a, c} ∨ R = {a, b} ∨
      R = {a, b, c} := by
  have h' : R ∈ Multiset.powerset ({a, b, c} : Multiset ℕ) := Multiset.mem_powerset.mpr h
  simp [Multiset.powerset_cons] at h'
  tauto

/-- A triple of parts off the grid with total on the grid is primitive modulo `ℓ`. -/
lemma primitive_triple {ℓ a b c y : ℕ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (hy : a + b + c = y) (hℓy : ℓ ∣ y) (ha : ¬ ℓ ∣ a) (hb : ¬ ℓ ∣ b) (hc : ¬ ℓ ∣ c) :
    PrimitiveMod ℓ ({a, b, c} : Multiset ℕ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · simp
  · have : ({a, b, c} : Multiset ℕ).sum = y := by
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      omega
    rw [this]; exact hℓy
  · intro M' hle h0 hne hdvd
    have hy1 : y = (b + c) + a := by omega
    have hy2 : y = (a + c) + b := by omega
    have hy3 : y = (a + b) + c := by omega
    rcases le_triple hle with h | h | h | h | h | h | h | h
    · exact h0 h
    · rw [h] at hdvd; simp only [Multiset.sum_singleton] at hdvd; exact hc hdvd
    · rw [h] at hdvd; simp only [Multiset.sum_singleton] at hdvd; exact hb hdvd
    · rw [h] at hdvd
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hdvd
      exact ha ((Nat.dvd_add_right hdvd).mp (hy1 ▸ hℓy))
    · rw [h] at hdvd; simp only [Multiset.sum_singleton] at hdvd; exact ha hdvd
    · rw [h] at hdvd
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hdvd
      exact hb ((Nat.dvd_add_right hdvd).mp (hy2 ▸ hℓy))
    · rw [h] at hdvd
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hdvd
      exact hc ((Nat.dvd_add_right hdvd).mp (hy3 ▸ hℓy))
    · exact hne h

namespace BaseCtx

variable {N : ℕ} {F : Finset ℕ} {p ℓ P : ℕ} {B : ZMod p → ℤ} {x y : ℕ}

/-- `eq:cubic`: when every `ℓ`-primitive multiset of total `y` has equal shifted and unshifted
counts, the cyclic sum `∑ e_i (B(j) + B(k))` vanishes on positive triples with total `y` off the
grid. -/
lemma cubic (h : BaseCtx N F p ℓ P B x y)
    (hD : ∀ M : Multiset ℕ, PrimitiveMod ℓ M → M.sum = y → shiftCount F x M = shiftCount F 0 M)
    {a b c : ℕ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (habc : a + b + c = y)
    (ha : ¬ ℓ ∣ a) (hb : ¬ ℓ ∣ b) (hc : ¬ ℓ ∣ c) :
    edif F x a * (B (b : ZMod p) + B (c : ZMod p)) +
      edif F x b * (B (c : ZMod p) + B (a : ZMod p)) +
      edif F x c * (B (a : ZMod p) + B (b : ZMod p)) = 0 := by
  set A : Fin 3 → ℕ := ![a, b, c] with hA
  have hApos : ∀ i, 0 < A i := by
    intro i; fin_cases i <;>
      simp only [hA, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;> assumption
  have hAsum : ∑ i, A i = y := by
    rw [Fin.sum_univ_three]; simp [hA]; omega
  have hsort : sortParts A = ({a, b, c} : Multiset ℕ) := by
    rw [hA]
    unfold sortParts
    rw [Fin.univ_val_map]
    simp [List.ofFn_succ]
    rfl
  have hprim := primitive_triple ha0 hb0 hc0 habc h.hly ha hb hc
  have hsum' : ({a, b, c} : Multiset ℕ).sum = y := by
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega
  have hDM := hD _ hprim hsum'
  rw [← hsort] at hDM
  have h6 := shift_labeled_diff F x y h.hy A hApos hAsum hDM
  have h7 := perm3_sum (fun i j => bit F (x + A i) * bit F (x + (y - A j)) -
    bit F (0 + A i) * bit F (0 + (y - A j)))
  rw [h6] at h7
  have e0 : A 0 = a := rfl
  have e1 : A 1 = b := rfl
  have e2 : A 2 = c := rfl
  simp only [e0, e1, e2, zero_add] at h7
  have ra := h.R1 ha0 (by omega) ha
  have rb := h.R1 hb0 (by omega) hb
  have rc := h.R1 hc0 (by omega) hc
  have sa := h.R2 ha0 (by omega) ha
  have sb := h.R2 hb0 (by omega) hb
  have sc := h.R2 hc0 (by omega) hc
  rw [ra, rb, rc, sa, sb, sc] at h7
  unfold edif
  linear_combination -h7

/-- The odd function `B` on `ℤ/p` of period `ℓ`, read on `ℤ/ℓ`. -/
noncomputable def Bl (p ℓ : ℕ) (B : ZMod p → ℤ) (u : ZMod ℓ) : ℤ := B ((u.val : ℕ) : ZMod p)

lemma B_natCast_eq_Bl (h : BaseCtx N F p ℓ P B x y) (n : ℕ) :
    B (n : ZMod p) = Bl p ℓ B (n : ZMod ℓ) := by
  unfold Bl
  rw [ZMod.val_natCast]
  have := h.B_add (n := n % ℓ) (k := ℓ * (n / ℓ)) (dvd_mul_right _ _)
  rw [Nat.mod_add_div] at this
  exact this

lemma B_eq_Bl_castHom [NeZero p] (h : BaseCtx N F p ℓ P B x y) (hℓp : ℓ ∣ p)
    (z : ZMod p) : B z = Bl p ℓ B (ZMod.castHom hℓp (ZMod ℓ) z) := by
  have e1 : ZMod.castHom hℓp (ZMod ℓ) z = ((z.val : ℕ) : ZMod ℓ) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    exact map_natCast _ _
  rw [e1, ← h.B_natCast_eq_Bl, ZMod.natCast_zmod_val]

lemma Bl_neg [NeZero ℓ] [NeZero p] (h : BaseCtx N F p ℓ P B x y) (hℓp : ℓ ∣ p)
    (hBodd : IsOdd B) (u : ZMod ℓ) : Bl p ℓ B (-u) = - Bl p ℓ B u := by
  obtain ⟨z, hz⟩ : ∃ z : ZMod p, ZMod.castHom hℓp (ZMod ℓ) z = u :=
    ⟨(u.val : ZMod p), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  rw [← hz, ← map_neg, ← h.B_eq_Bl_castHom hℓp, ← h.B_eq_Bl_castHom hℓp, hBodd]

lemma Bl_shift_ne [NeZero ℓ] [NeZero p] (h : BaseCtx N F p ℓ P B x y) (hℓp : ℓ ∣ p)
    (hlp : IsLeastPeriod B ℓ) (r : ZMod ℓ) (hr : r ≠ 0) :
    ∃ s, Bl p ℓ B s ≠ Bl p ℓ B (r + s) := by
  have hnd : ¬ ℓ ∣ r.val := by
    intro hd
    apply hr
    rw [← ZMod.natCast_zmod_val r]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  obtain ⟨y0, hy0⟩ := exists_shift_ne hlp hnd
  refine ⟨ZMod.castHom hℓp (ZMod ℓ) y0, ?_⟩
  have e : r + ZMod.castHom hℓp (ZMod ℓ) y0 =
      ZMod.castHom hℓp (ZMod ℓ) (y0 + (r.val : ZMod p)) := by
    rw [map_add, map_natCast, ZMod.natCast_zmod_val]; ring
  rw [e, ← h.B_eq_Bl_castHom hℓp, ← h.B_eq_Bl_castHom hℓp]
  exact fun h' => hy0 h'.symm

lemma B_sub_y [NeZero ℓ] [NeZero p] (h : BaseCtx N F p ℓ P B x y) (hℓp : ℓ ∣ p)
    (hBodd : IsOdd B) {b : ℕ} (hby : b ≤ y) : B ((y - b : ℕ) : ZMod p) = - B (b : ZMod p) := by
  rw [h.B_natCast_eq_Bl, h.B_natCast_eq_Bl, Nat.cast_sub hby]
  have : ((y : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h.hly
  rw [this, zero_sub]
  exact h.Bl_neg hℓp hBodd _

/-- The cut difference `e` is constant on each private residue class modulo `ℓ`, when every
`ℓ`-primitive multiset of total `y` has equal shifted and unshifted counts. -/
lemma e_const_nat [NeZero ℓ] [NeZero p] (h : BaseCtx N F p ℓ P B x y) (hℓp : ℓ ∣ p)
    (hBodd : IsOdd B) (hlp : IsLeastPeriod B ℓ)
    (hD : ∀ M : Multiset ℕ, PrimitiveMod ℓ M → M.sum = y → shiftCount F x M = shiftCount F 0 M)
    {n n' : ℕ} (hny : n < y) (hnl : ¬ ℓ ∣ n) (hn'y : n' < y)
    (hmod : (n : ZMod ℓ) = (n' : ZMod ℓ)) : edif F x n = edif F x n' := by
  have : NeZero y := ⟨by have := h.hy; omega⟩
  have hπ : ∀ z : ZMod y, ZMod.castHom h.hly (ZMod ℓ) z = ((z.val : ℕ) : ZMod ℓ) := fun z => by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    exact map_natCast _ _
  have hpriv : ∀ z : ZMod y, ZMod.castHom h.hly (ZMod ℓ) z ≠ 0 ↔ ¬ ℓ ∣ z.val := by
    intro z
    rw [hπ]
    constructor
    · intro hz hd; exact hz ((ZMod.natCast_eq_zero_iff _ _).mpr hd)
    · intro hz hz0; exact hz ((ZMod.natCast_eq_zero_iff _ _).mp hz0)
  have hval : ∀ z : ZMod y, ¬ ℓ ∣ z.val → 0 < z.val ∧ z.val < y := by
    intro z hz
    exact ⟨Nat.pos_of_ne_zero (fun h0 => hz (h0 ▸ dvd_zero ℓ)), ZMod.val_lt z⟩
  have hBl : ∀ m : ℕ, B (m : ZMod p) = Bl p ℓ B (m : ZMod ℓ) := h.B_natCast_eq_Bl
  have heB : ∀ z : ZMod y, ZMod.castHom h.hly (ZMod ℓ) z ≠ 0 →
      edif F x z.val * Bl p ℓ B (ZMod.castHom h.hly (ZMod ℓ) z) = 0 := by
    intro z hz
    have hz' := (hpriv z).mp hz
    obtain ⟨h1, h2⟩ := hval z hz'
    rw [hπ, ← hBl]
    exact h.edif_mul_B h1 h2 hz'
  have hcub : ∀ i j k : ZMod y, ZMod.castHom h.hly (ZMod ℓ) i ≠ 0 →
      ZMod.castHom h.hly (ZMod ℓ) j ≠ 0 → ZMod.castHom h.hly (ZMod ℓ) k ≠ 0 → i + j + k = 0 →
      edif F x i.val * (Bl p ℓ B (ZMod.castHom h.hly (ZMod ℓ) j) +
          Bl p ℓ B (ZMod.castHom h.hly (ZMod ℓ) k)) +
        edif F x j.val * (Bl p ℓ B (ZMod.castHom h.hly (ZMod ℓ) k) +
          Bl p ℓ B (ZMod.castHom h.hly (ZMod ℓ) i)) +
        edif F x k.val * (Bl p ℓ B (ZMod.castHom h.hly (ZMod ℓ) i) +
          Bl p ℓ B (ZMod.castHom h.hly (ZMod ℓ) j)) = 0 := by
    intro i j k hi hj hk hz
    have hi' := (hpriv i).mp hi
    have hj' := (hpriv j).mp hj
    have hk' := (hpriv k).mp hk
    obtain ⟨ia, ib⟩ := hval i hi'
    obtain ⟨ja, jb⟩ := hval j hj'
    obtain ⟨ka, kb⟩ := hval k hk'
    rw [hπ, hπ, hπ, ← hBl, ← hBl, ← hBl]
    have hdvd : y ∣ i.val + j.val + k.val := by
      have : ((i.val + j.val + k.val : ℕ) : ZMod y) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact hz
      exact (ZMod.natCast_eq_zero_iff _ _).mp this
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · rw [Nat.mul_zero] at ht; omega
      · exact hpos
    have ht3 : t < 3 := by
      by_contra hge
      push Not at hge
      have : y * 3 ≤ y * t := Nat.mul_le_mul_left y hge
      omega
    have ht' : t = 1 ∨ t = 2 := by omega
    rcases ht' with rfl | rfl
    · exact h.cubic hD ia ja ka (by omega) hi' hj' hk'
    · have ha' : y - i.val + (y - j.val) + (y - k.val) = y := by omega
      have c := h.cubic hD (a := y - i.val) (b := y - j.val) (c := y - k.val)
        (by omega) (by omega) (by omega) ha'
        (fun hd => hi' (by
          have := Nat.dvd_sub h.hly hd
          rwa [Nat.sub_sub_self ib.le] at this))
        (fun hd => hj' (by
          have := Nat.dvd_sub h.hly hd
          rwa [Nat.sub_sub_self jb.le] at this))
        (fun hd => hk' (by
          have := Nat.dvd_sub h.hly hd
          rwa [Nat.sub_sub_self kb.le] at this))
      rw [h.edif_neg ia ib hi', h.edif_neg ja jb hj', h.edif_neg ka kb hk',
        h.B_sub_y hℓp hBodd ib.le, h.B_sub_y hℓp hBodd jb.le, h.B_sub_y hℓp hBodd kb.le] at c
      linarith
  have key := e_const_abstract h.hly (Bl p ℓ B) (h.Bl_neg hℓp hBodd) (h.Bl_shift_ne hℓp hlp)
    (fun z => edif F x z.val) heB hcub (i := (n : ZMod y)) (i' := (n' : ZMod y))
    (by
      rw [map_natCast]
      intro h0
      exact hnl ((ZMod.natCast_eq_zero_iff _ _).mp h0))
    (by rw [map_natCast, map_natCast]; exact hmod)
  simpa [ZMod.val_natCast_of_lt hny, ZMod.val_natCast_of_lt hn'y] using key

end BaseCtx

end SkewRibbonAYB
