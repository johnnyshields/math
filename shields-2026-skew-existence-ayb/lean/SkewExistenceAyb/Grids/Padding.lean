/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.SlotTransport
import SkewExistenceAyb.Grids.Doubled

/-!
# The padding construction of `subsec:sort`

A slot of a pair of pitch `p` is a support label together with a residue below `p`; the residues at
most `w = m % p` form the full family, the others the short one.  From a coequal pair `D → E` with
ratio on the `p`-grid, and any ordering of the slots which are not constant (with neutral positions
inserted anywhere), new connected words are built in which every block of each family consists of
rises, then the listed slots in the chosen order, each with a companion one, then falls.

* `exists_padded`: the words exist, the pair is coequal and nonliteral, the ratio is the old one in
  the age variable, a common template of the new pair restricts to one of the old, and the divisor
  is the new period when `p` divides the old divisor.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

/-- A block: `J` rises, then the items of values `v`, then falls, as height increments. -/
def blockInc (J n : ℕ) (v : ℕ → ℤ) (s : ℕ) : ℤ :=
  if s < J then 1 else if s < J + n then v (s - J) else -1

theorem sum_blockInc_items (J n : ℕ) (v : ℕ → ℤ) (k : ℕ) (hk : k ≤ n) :
    ∑ s ∈ range (J + k), blockInc J n v s = J + ∑ i ∈ range k, v i := by
  rw [sum_range_add]
  congr 1
  · rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun s hs => ?_]
    · simp
    · exact ite_eq_left (mem_range.1 hs)
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp only [blockInc, ite_eq_right (show ¬J + i < J by omega),
      ite_eq_left (show J + i < J + n by omega), Nat.add_sub_cancel_left]

theorem sum_blockInc_falls (J n : ℕ) (v : ℕ → ℤ) (k : ℕ) :
    ∑ s ∈ range (J + n + k), blockInc J n v s = J + ∑ i ∈ range n, v i - k := by
  have h : ∀ i ∈ range k, blockInc J n v (J + n + i) = -1 := fun i _ => by
    simp only [blockInc, ite_eq_right (show ¬J + n + i < J by omega),
      ite_eq_right (show ¬J + n + i < J + n by omega)]
  rw [sum_range_add, sum_blockInc_items J n v n le_rfl, sum_congr rfl h, sum_const, card_range]
  simp
  ring

/-- A block entered at height `a ≥ 0` and left at height `e ≥ 0` stays positive, except that it may
end at zero. -/
theorem block_pos {J n f : ℕ} {v : ℕ → ℤ} (hv : ∀ i, 0 ≤ v i) (J0 : 0 < J) {a e : ℤ}
    (a0 : 0 ≤ a) (e0 : 0 ≤ e) (he : e = a + J + ∑ i ∈ range n, v i - f) {s : ℕ}
    (hs : s < J + n + f) (h : 0 < e ∨ s + 1 < J + n + f) :
    0 < a + ∑ i ∈ range (s + 1), blockInc J n v i := by
  have nonneg : ∀ k, 0 ≤ ∑ i ∈ range k, v i := fun k => sum_nonneg fun i _ => hv i
  by_cases h1 : s < J
  · rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun i hi => ?_]
    · simp; omega
    · rw [mem_range] at hi
      exact ite_eq_left (by omega)
  by_cases h2 : s < J + n
  · obtain ⟨k, hk, kn⟩ : ∃ k, s + 1 = J + k ∧ k ≤ n := ⟨s + 1 - J, by omega, by omega⟩
    rw [hk, sum_blockInc_items J n v k kn]
    have := nonneg k
    omega
  · obtain ⟨k, hk⟩ : ∃ k, s + 1 = J + n + k := ⟨s + 1 - (J + n), by omega⟩
    rw [hk, sum_blockInc_falls J n v k]
    omega

/-- The sum over the items of a list, neutrals counting zero. -/
theorem sum_items {α : Type*} [DecidableEq α] (L : List (Option α)) (hL : L.reduceOption.Nodup)
    (g : α → ℤ) :
    ∑ i ∈ range L.length, ((L[i]?.join).elim 0 g) = ∑ x ∈ L.reduceOption.toFinset, g x := by
  have : ∀ L : List (Option α),
      ∑ i ∈ range L.length, ((L[i]?.join).elim 0 g) = (L.reduceOption.map g).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons, sum_range_succ']
      simp only [List.getElem?_cons_succ, ih]
      cases a with
      | none => simp [List.reduceOption_cons_of_none]
      | some x => simp [List.reduceOption_cons_of_some, add_comm]
  rw [this, List.sum_toFinset g hL]

/-- The support bit at offset `s` of a block of age `t` of the padded word of `C`. -/
def padBit (C : Diagram) (p J : ℕ) (L : List (Option (Label × ℕ))) (l : Label) (t s : ℕ) : ℤ :=
  if s < J then 1
  else if s < J + L.length then
    match (L[s - J]?).join with
    | none => if l = .Y then 1 else 0
    | some x => if l = .Y then bit C x.1 (p * t + x.2) else 1
  else 0

theorem padBit_binary {C : Diagram} (hC : IsConnectedSkew C) {p J : ℕ}
    {L : List (Option (Label × ℕ))} {l : Label} {t s : ℕ}
    (h : ∀ x ∈ L.reduceOption, p * t + x.2 ≤ span C) :
    padBit C p J L l t s = 0 ∨ padBit C p J L l t s = 1 := by
  by_cases h1 : s < J
  · exact Or.inr (ite_eq_left h1)
  by_cases h2 : s < J + L.length
  swap
  · exact Or.inl (by rw [padBit, ite_eq_right h1, ite_eq_right h2])
  rw [padBit, ite_eq_right h1, ite_eq_left h2]
  rcases e : (L[s - J]?).join with _ | x
  · change (if l = .Y then (1 : ℤ) else 0) = 0 ∨ (if l = .Y then (1 : ℤ) else 0) = 1
    split_ifs <;> simp
  change (if l = .Y then bit C x.1 (p * t + x.2) else 1) = 0 ∨
    (if l = .Y then bit C x.1 (p * t + x.2) else 1) = 1
  split_ifs
  swap
  · exact Or.inr rfl
  have hx : x ∈ L.reduceOption := by
    rw [List.reduceOption_mem_iff]
    exact List.mem_of_getElem? (Option.join_eq_some_iff.1 e)
  have := (closedWord_wordX_wordY hC).binary_le (h x hx)
  cases x.1 <;> simp only [bit, SkewRestorationClock.Words.support] <;> omega

theorem padBit_inc (C : Diagram) (p J : ℕ) (L : List (Option (Label × ℕ))) (t s : ℕ)
    :
    padBit C p J L .Y t s + padBit C p J L .X t s - 1
      = blockInc J L.length (fun i => (L[i]?.join).elim 0 fun x => bit C x.1 (p * t + x.2)) s := by
  unfold padBit blockInc
  dsimp only
  rcases e : (L[s - J]?).join with _ | x <;> simp only [Option.elim, reduceCtorEq, ite_true,
    ite_false] <;> split_ifs <;> omega

/-- **The padding construction.**  `D → E` is a nonliteral coequal pair of span `m` with ratio on
the `p`-grid; `w = m % p`.  `LF` and `LS` list, in any order and with neutral positions `none`
inserted anywhere, slots of residues at most `w` and above `w`; every slot which is not listed is
constant, with value `const l r`, on both words and at all ages.  Then there are connected words
`A`, `B` of period `q` and span `q (m / p) + F - 1`, whose block of age `t` consists of `2 p + 1`
rises, the listed slots of that family each with a companion one, and falls (`F` is the length of
the full block and `q - F` of the short one), such that `A → B` is a nonliteral coequal pair, its
ratio is the old ratio in the age variable, and a common template of `(A, B)` at `q` gives one of
`(D, E)` at `p`. -/
theorem exists_padded {D E : Diagram} (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (hne : ¬IsTranslate D E) {p : ℕ} (p0 : 0 < p)
    (hgrid : ∀ j ≤ span D, ¬p ∣ j → coeff j (ratio hD hE) = 0)
    (LF LS : List (Option (Label × ℕ)))
    (ndF : LF.reduceOption.Nodup) (ndS : LS.reduceOption.Nodup)
    (memF : ∀ x, some x ∈ LF → x.2 ≤ span D % p)
    (memS : ∀ x, some x ∈ LS → span D % p < x.2 ∧ x.2 < p)
    (const : Label → ℕ → ℤ)
    (hconst : ∀ l r, r < p → some (l, r) ∉ LF → some (l, r) ∉ LS →
      (const l r = 0 ∨ const l r = 1) ∧
        ∀ t, p * t + r ≤ span D →
          bit D l (p * t + r) = const l r ∧ bit E l (p * t + r) = const l r) :
    ∃ (q F : ℕ) (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
      0 < F ∧ F < q ∧ 2 * p + 1 + LF.length < F ∧ F + (2 * p + 1 + LS.length) < q ∧
      span A = q * (span D / p) + (F - 1) ∧ span B = q * (span D / p) + (F - 1) ∧
      (∀ l t s, s < F → q * t + s ≤ span A →
        bit A l (q * t + s) = padBit D p (2 * p + 1) LF l t s ∧
        bit B l (q * t + s) = padBit E p (2 * p + 1) LF l t s) ∧
      (∀ l t s, F + s < q → q * t + (F + s) ≤ span A →
        bit A l (q * t + (F + s)) = padBit D p (2 * p + 1) LS l t s ∧
        bit B l (q * t + (F + s)) = padBit E p (2 * p + 1) LS l t s) ∧
      cellSchur A = cellSchur B ∧ ¬IsTranslate A B ∧
      (∀ n ≤ span D / p,
        (coeff (q * n) (ratio hA hB) = 0 ↔ coeff (p * n) (ratio hD hE) = 0)) ∧
      (∀ k ≤ span A, ¬q ∣ k → coeff k (ratio hA hB) = 0) ∧
      (CommonTemplate q A B → CommonTemplate p D E) := by
  classical
  set m := span D with hm
  set M := m / p with hM
  set w := m % p with hw
  have m0 : 0 < m := span_pos hD
  have sE : span E = m := (coequal_invariants hD hE co).1.symm
  have wp : w < p := Nat.mod_lt _ p0
  have mdec : p * M + w = m := Nat.div_add_mod _ _
  set J := 2 * p + 1 with hJ
  have J0 : 0 < J := by omega
  set Λ : Finset Label := {.X, .Y} with hΛ
  have memΛ : ∀ l : Label, l ∈ Λ := fun l => by cases l <;> simp [hΛ]
  -- the two families of slots
  set SF : Finset (Label × ℕ) := Λ ×ˢ range (w + 1) with hSF
  set SS : Finset (Label × ℕ) := Λ ×ˢ Ico (w + 1) p with hSS
  set KF := LF.reduceOption.toFinset with hKF
  set KS := LS.reduceOption.toFinset with hKS
  have memKF : ∀ x, x ∈ KF ↔ some x ∈ LF := fun x => by
    rw [hKF, List.mem_toFinset, List.reduceOption_mem_iff]
  have memKS : ∀ x, x ∈ KS ↔ some x ∈ LS := fun x => by
    rw [hKS, List.mem_toFinset, List.reduceOption_mem_iff]
  have KFsub : KF ⊆ SF := fun x hx => by
    have := memF x ((memKF x).1 hx)
    exact mem_product.2 ⟨memΛ _, mem_range.2 (by omega)⟩
  have KSsub : KS ⊆ SS := fun x hx => by
    have := memS x ((memKS x).1 hx)
    exact mem_product.2 ⟨memΛ _, mem_Ico.2 ⟨by omega, this.2⟩⟩
  set c1F := ∑ x ∈ SF \ KF, const x.1 x.2 with hc1F
  set c1S := ∑ x ∈ SS \ KS, const x.1 x.2 with hc1S
  have cardΛ : Λ.card = 2 := by rw [hΛ]; rfl
  have constF : ∀ x ∈ SF \ KF, x.2 ≤ w ∧ (const x.1 x.2 = 0 ∨ const x.1 x.2 = 1) ∧
      ∀ t, p * t + x.2 ≤ m → bit D x.1 (p * t + x.2) = const x.1 x.2 ∧
        bit E x.1 (p * t + x.2) = const x.1 x.2 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
    have hr := mem_range.1 (mem_product.1 hx1).2
    have n1 : some x ∉ LF := fun c => hx2 ((memKF x).2 c)
    have n2 : some x ∉ LS := fun c => by have := (memS x c).1; omega
    exact ⟨by omega, hconst x.1 x.2 (by omega) n1 n2⟩
  have constS : ∀ x ∈ SS \ KS, w < x.2 ∧ x.2 < p ∧ (const x.1 x.2 = 0 ∨ const x.1 x.2 = 1) ∧
      ∀ t, p * t + x.2 ≤ m → bit D x.1 (p * t + x.2) = const x.1 x.2 ∧
        bit E x.1 (p * t + x.2) = const x.1 x.2 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
    have hr := mem_Ico.1 (mem_product.1 hx1).2
    have n1 : some x ∉ LS := fun c => hx2 ((memKS x).2 c)
    have n2 : some x ∉ LF := fun c => by have := memF x c; omega
    exact ⟨by omega, hr.2, hconst x.1 x.2 hr.2 n2 n1⟩
  have bnd : ∀ (S : Finset (Label × ℕ)),
      (∀ x ∈ S, const x.1 x.2 = 0 ∨ const x.1 x.2 = 1) →
      0 ≤ ∑ x ∈ S, const x.1 x.2 ∧ ∑ x ∈ S, const x.1 x.2 ≤ S.card := by
    intro S h
    refine ⟨sum_nonneg fun x hx => by rcases h x hx with e | e <;> omega, ?_⟩
    calc ∑ x ∈ S, const x.1 x.2 ≤ ∑ _x ∈ S, (1 : ℤ) :=
          sum_le_sum fun x hx => by rcases h x hx with e | e <;> omega
      _ = S.card := by simp
  have c1Fb : 0 ≤ c1F ∧ c1F ≤ 2 * ((w : ℤ) + 1) := by
    have h := bnd (SF \ KF) fun x hx => (constF x hx).2.1
    have h2 : (SF \ KF).card ≤ 2 * (w + 1) := by
      refine (card_le_card sdiff_subset).trans (le_of_eq ?_)
      rw [hSF, card_product, cardΛ, card_range]
    refine ⟨h.1, h.2.trans ?_⟩
    exact_mod_cast h2
  have c1Sb : 0 ≤ c1S ∧ c1S ≤ 2 * ((p : ℤ) - 1 - w) := by
    have h := bnd (SS \ KS) fun x hx => (constS x hx).2.2.1
    have h2 : (SS \ KS).card ≤ 2 * (p - (w + 1)) := by
      refine (card_le_card sdiff_subset).trans (le_of_eq ?_)
      rw [hSS, card_product, cardΛ, Nat.card_Ico]
    refine ⟨h.1, h.2.trans ?_⟩
    have : ((SS \ KS).card : ℤ) ≤ 2 * ((p - (w + 1) : ℕ) : ℤ) := by exact_mod_cast h2
    omega
  -- the two block lengths
  set fF := ((J : ℤ) + (w + 1) - c1F).toNat with hfF
  set fS := ((J : ℤ) + (p - 1 - w) - c1S).toNat with hfS
  have efF : (fF : ℤ) = J + (w + 1) - c1F := by rw [hfF, Int.toNat_of_nonneg (by omega)]
  have efS : (fS : ℤ) = J + (p - 1 - w) - c1S := by rw [hfS, Int.toNat_of_nonneg (by omega)]
  have fFge : p + 1 ≤ fF := by omega
  have fSge : p + 1 ≤ fS := by omega
  set nF := LF.length with hnF
  set nS := LS.length with hnS
  set F := J + nF + fF with hF
  set S := J + nS + fS with hS
  set q := F + S with hq
  have q0 : 0 < q := by omega
  set m' := q * M + (F - 1) with hm'
  have F0 : 0 < F := by omega
  have decomp : ∀ t s, s < q → (q * t + s) / q = t ∧ (q * t + s) % q = s := fun t s hs =>
    ⟨by rw [Nat.mul_add_div q0, Nat.div_eq_of_lt hs, add_zero],
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]⟩
  have kdec : ∀ k, q * (k / q) + k % q = k := fun k => Nat.div_add_mod _ _
  have ages : ∀ t s, s < q → q * t + s ≤ m' → t ≤ M ∧ (F ≤ s → t < M) := by
    intro t s hs h
    have h1 : t ≤ M := by
      by_contra c
      have := Nat.mul_le_mul_left q (show M + 1 ≤ t by omega)
      rw [mul_add, mul_one] at this
      omega
    refine ⟨h1, fun hFs => lt_of_le_of_ne h1 fun c => ?_⟩
    subst c
    omega
  have rangeF : ∀ x ∈ LF.reduceOption, ∀ t ≤ M, p * t + x.2 ≤ m := by
    intro x hx t ht
    have := memF x (List.reduceOption_mem_iff.1 hx)
    have := Nat.mul_le_mul_left p ht
    omega
  have rangeS : ∀ x ∈ LS.reduceOption, ∀ t < M, p * t + x.2 ≤ m := by
    intro x hx t ht
    have := (memS x (List.reduceOption_mem_iff.1 hx)).2
    have := Nat.mul_le_mul_left p (show t + 1 ≤ M by omega)
    rw [mul_add, mul_one] at this
    omega
  -- the new words
  set g : Diagram → Label → ℕ → ℤ := fun C l k =>
    if k % q < F then padBit C p J LF l (k / q) (k % q)
    else padBit C p J LS l (k / q) (k % q - F) with hg
  have gF : ∀ C l t s, s < F → g C l (q * t + s) = padBit C p J LF l t s := by
    intro C l t s hs
    have := decomp t s (by omega)
    simp only [hg, this.1, this.2, ite_eq_left hs]
  have gS : ∀ C l t s, F + s < q → g C l (q * t + (F + s)) = padBit C p J LS l t s := by
    intro C l t s hs
    have := decomp t (F + s) hs
    simp only [hg, this.1, this.2, ite_eq_right (show ¬F + s < F by omega),
      Nat.add_sub_cancel_left]
  -- they are closed words
  have word : ∀ (C : Diagram) (hC : IsConnectedSkew C), span C = m →
      (∀ x ∈ SF \ KF, ∀ t, p * t + x.2 ≤ m → bit C x.1 (p * t + x.2) = const x.1 x.2) →
      (∀ x ∈ SS \ KS, ∀ t, p * t + x.2 ≤ m → bit C x.1 (p * t + x.2) = const x.1 x.2) →
      ∃ A : Diagram, IsConnectedSkew A ∧ span A = m' ∧
        ∀ l k, k ≤ m' → bit A l k = g C l k := by
    intro C hC sC kF kS
    have cw := closedWord_wordX_wordY hC
    set inc : ℕ → ℤ := fun k => bit C .Y k + bit C .X k - 1 with hinc
    have incW : ∀ k, inc k = wordY C k - wordX C k := fun k => by
      simp only [hinc, bit, SkewRestorationClock.Words.support]; ring
    set H : ℕ → ℤ := fun n => ∑ i ∈ range n, inc i with hH
    have Hh : ∀ n, H (n + 1) = wordHeight (wordX C) (wordY C) n := fun n => by
      simp only [hH, wordHeight, incW]
    have H0 : ∀ n ≤ m, 0 ≤ H n := by
      intro n hn
      cases n with
      | zero => simp [hH]
      | succ n => rw [Hh]; exact (cw.height_pos n (by omega)).le
    have Hpos : ∀ n, 0 < n → n ≤ m → 0 < H n := by
      intro n n0 hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
      rw [Hh]
      exact cw.height_pos j (by omega)
    have Hm : H (m + 1) = 0 := by
      rw [Hh, ← sC]
      exact cw.height_span
    -- the increment of one family in one block
    have fam : ∀ (T K : Finset (Label × ℕ)) (rs : Finset ℕ), T = Λ ×ˢ rs → K ⊆ T →
        ∀ t, (∀ x ∈ T \ K, bit C x.1 (p * t + x.2) = const x.1 x.2) →
        ∑ r ∈ rs, inc (p * t + r)
          = (∑ x ∈ K, bit C x.1 (p * t + x.2)) + (∑ x ∈ T \ K, const x.1 x.2)
            - rs.card := by
      intro T K rs hT hK t hc
      have e : ∑ r ∈ rs, inc (p * t + r)
          = (∑ x ∈ T, bit C x.1 (p * t + x.2)) - rs.card := by
        rw [hT, sum_product_right]
        simp only [hinc, sum_sub_distrib, sum_const, Nat.smul_one_eq_cast]
        congr 1
        refine sum_congr rfl fun r _ => ?_
        rw [hΛ, sum_pair (by decide), add_comm]
      rw [e, ← sum_sdiff hK, sum_congr rfl hc, add_comm]
    have itemsF : ∀ t, ∑ i ∈ range nF, ((LF[i]?.join).elim 0 fun x => bit C x.1 (p * t + x.2))
        = ∑ x ∈ KF, bit C x.1 (p * t + x.2) := fun t => sum_items LF ndF _
    have itemsS : ∀ t, ∑ i ∈ range nS, ((LS[i]?.join).elim 0 fun x => bit C x.1 (p * t + x.2))
        = ∑ x ∈ KS, bit C x.1 (p * t + x.2) := fun t => sum_items LS ndS _
    have fullInc : ∀ t ≤ M, H (p * t + (w + 1))
        = H (p * t) + J + (∑ x ∈ KF, bit C x.1 (p * t + x.2)) - fF := by
      intro t ht
      have h1 := fam SF KF (range (w + 1)) rfl KFsub t fun x hx => by
        refine kF x hx t ?_
        have := (constF x hx).1
        have := Nat.mul_le_mul_left p ht
        omega
      rw [card_range] at h1
      simp only [hH]
      rw [sum_range_add, h1, ← hc1F, efF]
      push_cast
      ring
    have shortInc : ∀ t < M, H (p * (t + 1))
        = H (p * t + (w + 1)) + J + (∑ x ∈ KS, bit C x.1 (p * t + x.2)) - fS := by
      intro t ht
      have h1 := fam SS KS (Ico (w + 1) p) rfl KSsub t fun x hx => by
        refine kS x hx t ?_
        have := (constS x hx).2.1
        have := Nat.mul_le_mul_left p (show t + 1 ≤ M by omega)
        rw [mul_add, mul_one] at this
        omega
      rw [Nat.card_Ico, sum_Ico_eq_sum_range] at h1
      have e : p * (t + 1) = p * t + (w + 1) + (p - (w + 1)) := by rw [mul_add, mul_one]; omega
      simp only [hH]
      rw [e, sum_range_add, show (∑ x ∈ range (p - (w + 1)), inc (p * t + (w + 1) + x))
        = ∑ x ∈ range (p - (w + 1)), inc (p * t + (w + 1 + x)) from
          sum_congr rfl fun x _ => by rw [add_assoc], h1, ← hc1S, efS,
        Nat.cast_sub (by omega : w + 1 ≤ p)]
      push_cast
      ring
    set X' : ℕ → ℤ := fun k => 1 - g C .X k with hX'
    set Y' : ℕ → ℤ := fun k => g C .Y k with hY'
    set inc' : ℕ → ℤ := fun k => g C .Y k + g C .X k - 1 with hinc'
    have ht' : ∀ k, wordHeight X' Y' k = ∑ i ∈ range (k + 1), inc' i := fun k => by
      refine sum_congr rfl fun i _ => ?_
      simp only [hX', hY', hinc']; ring
    have blockF : ∀ t s, s < F → inc' (q * t + s)
        = blockInc J nF (fun i => (LF[i]?.join).elim 0 fun x => bit C x.1 (p * t + x.2)) s := by
      intro t s hs
      simp only [hinc', gF C _ t s hs]
      exact padBit_inc C p J LF t s
    have blockS : ∀ t s, F + s < q → inc' (q * t + (F + s))
        = blockInc J nS (fun i => (LS[i]?.join).elim 0 fun x => bit C x.1 (p * t + x.2)) s := by
      intro t s hs
      simp only [hinc', gS C _ t s hs]
      exact padBit_inc C p J LS t s
    have sumF : ∀ t ≤ M, ∑ s ∈ range F, inc' (q * t + s) = H (p * t + (w + 1)) - H (p * t) := by
      intro t ht
      rw [sum_congr rfl fun s hs => blockF t s (mem_range.1 hs), hF, sum_blockInc_falls, itemsF,
        fullInc t ht]
      ring
    have sumS : ∀ t < M, ∑ s ∈ range S, inc' (q * t + (F + s))
        = H (p * (t + 1)) - H (p * t + (w + 1)) := by
      intro t ht
      rw [sum_congr rfl fun s hs => blockS t s (by have := mem_range.1 hs; omega), hS,
        sum_blockInc_falls, itemsS, shortInc t ht]
      ring
    have prefixSum : ∀ t ≤ M, ∑ i ∈ range (q * t), inc' i = H (p * t) := by
      intro t
      induction t with
      | zero => intro _; simp [hH]
      | succ t ih =>
        intro ht
        rw [mul_add, mul_one, sum_range_add, ih (by omega)]
        conv_lhs => arg 2; rw [hq]
        rw [sum_range_add, sumF t (by omega), sumS t (by omega)]
        ring
    have nonnegv : ∀ (L : List (Option (Label × ℕ))) (t : ℕ),
        (∀ x : Label × ℕ, x ∈ L.reduceOption → p * t + x.2 ≤ m) →
        ∀ i : ℕ, (0 : ℤ) ≤ (L[i]?.join).elim 0 fun x : Label × ℕ => bit C x.1 (p * t + x.2) := by
      intro L t h i
      rcases e : L[i]?.join with _ | x
      · exact le_rfl
      have hx : x ∈ L.reduceOption := by
        rw [List.reduceOption_mem_iff]
        exact List.mem_of_getElem? (Option.join_eq_some_iff.1 e)
      have := (closedWord_wordX_wordY hC).binary_le (sC.symm ▸ h x hx)
      change 0 ≤ bit C x.1 (p * t + x.2)
      cases x.1 <;> simp only [bit, SkewRestorationClock.Words.support] <;> omega
    have heights : ∀ k < m', 0 < wordHeight X' Y' k := by
      intro k hk
      rw [ht']
      have hk' := kdec k
      have sq : k % q < q := Nat.mod_lt _ q0
      set t := k / q
      set s := k % q
      obtain ⟨tM, tM'⟩ := ages t s sq (by omega)
      rw [← hk', add_assoc, sum_range_add, prefixSum t tM]
      have pt : p * t + (w + 1) ≤ m + 1 := by
        have := Nat.mul_le_mul_left p tM
        omega
      have a0 : 0 ≤ H (p * t) := H0 _ (by omega)
      by_cases hs : s < F
      · rw [sum_congr rfl fun i hi => blockF t i (by have := mem_range.1 hi; omega)]
        refine block_pos (n := nF) (f := fF) (e := H (p * t + (w + 1)))
          (nonnegv LF t fun x hx => rangeF x hx t tM) J0 a0 ?_ ?_ (by omega) ?_
        · rcases tM.lt_or_eq with h | h
          · have := Nat.mul_le_mul_left p (show t + 1 ≤ M by omega)
            rw [mul_add, mul_one] at this
            exact H0 _ (by omega)
          · rw [h, show p * M + (w + 1) = m + 1 by omega, Hm]
        · rw [itemsF, fullInc t tM]
        · rcases tM.lt_or_eq with h | h
          · have := Nat.mul_le_mul_left p (show t + 1 ≤ M by omega)
            rw [mul_add, mul_one] at this
            exact Or.inl (Hpos _ (by omega) (by omega))
          · refine Or.inr ?_
            rw [h] at hk'
            omega
      · have tlt := tM' (by omega)
        obtain ⟨u, hu⟩ : ∃ u, s = F + u := ⟨s - F, by omega⟩
        have mt := Nat.mul_le_mul_left p (show t + 1 ≤ M by omega)
        rw [mul_add, mul_one] at mt
        have ptm : p * t + (w + 1) ≤ m := by omega
        have eq : ∑ i ∈ range (s + 1), inc' (q * t + i)
            = (H (p * t + (w + 1)) - H (p * t)) + ∑ i ∈ range (u + 1), inc' (q * t + (F + i)) := by
          rw [hu, add_assoc, sum_range_add, sumF t tM]
        rw [eq, ← add_assoc, add_sub_cancel,
          sum_congr rfl fun i hi => blockS t i (by have := mem_range.1 hi; omega)]
        have e0 : 0 < H (p * (t + 1)) := by
          refine Hpos _ (Nat.mul_pos p0 (Nat.succ_pos _)) ?_
          rw [mul_add, mul_one]
          omega
        refine block_pos (n := nS) (f := fS) (e := H (p * (t + 1)))
          (nonnegv LS t fun x hx => rangeS x hx t tlt) J0 (Hpos _ (by omega) ptm).le e0.le ?_
          (by omega) (Or.inl e0)
        rw [itemsS, shortInc t tlt]
    have binF : ∀ (l : Label) (k : ℕ), k ≤ m' → g C l k = 0 ∨ g C l k = 1 := by
      intro l k hk
      have hk' := kdec k
      have sq : k % q < q := Nat.mod_lt _ q0
      obtain ⟨tM, tM'⟩ := ages (k / q) (k % q) sq (by omega)
      simp only [hg]
      split_ifs with h
      · exact padBit_binary hC fun x hx => sC.symm ▸ rangeF x hx _ tM
      · exact padBit_binary hC fun x hx => sC.symm ▸ rangeS x hx _ (tM' (by omega))
    have g0 : ∀ l, g C l 0 = 1 := by
      intro l
      have := gF C l 0 0 F0
      rw [mul_zero, zero_add] at this
      rw [this]
      exact ite_eq_left J0
    have gm : ∀ l, g C l m' = 0 := by
      intro l
      rw [hm', gF C l M (F - 1) (by omega), padBit,
        ite_eq_right (show ¬F - 1 < J by omega),
        ite_eq_right (show ¬F - 1 < J + LF.length by omega)]
    have closed : ClosedWord m' X' Y' := by
      refine ⟨by omega, ?_, ?_, fun k hk hk2 => ?_, heights, ?_⟩
      · simp only [hX', hY', g0]; norm_num
      · simp only [hX', hY', gm]; norm_num
      · have h1 := binF .X k hk2.le
        have h2 := binF .Y k hk2.le
        simp only [hX', hY']
        omega
      · rw [ht', show m' + 1 = q * M + F by omega, sum_range_add, prefixSum M le_rfl,
          sumF M le_rfl, show p * M + (w + 1) = m + 1 by omega, Hm]
        ring
    obtain ⟨A, hA, sA, wA, -⟩ := exists_connectedSkew_of_closedWord closed
    refine ⟨A, hA, sA, fun l k hk => ?_⟩
    obtain ⟨e1, e2⟩ := wA k hk
    cases l <;> simp only [bit, SkewRestorationClock.Words.support]
    · rw [e1]; simp only [hX']; ring
    · rw [e2]
  obtain ⟨A, hA, sA, bA⟩ := word D hD rfl
    (fun x hx t ht => ((constF x hx).2.2 t ht).1)
    (fun x hx t ht => ((constS x hx).2.2.2 t ht).1)
  obtain ⟨B, hB, sB, bB⟩ := word E hE sE
    (fun x hx t ht => ((constF x hx).2.2 t ht).2)
    (fun x hx t ht => ((constS x hx).2.2.2 t ht).2)
  -- the places of the slots of `D`
  set nc : Label → ℕ → Bool := fun l r => decide (const l r = 1) with hnc
  set lab : Label → ℕ → Label := fun l r =>
    if r ≤ w then (if some (l, r) ∈ LF then .Y else l)
    else (if some (l, r) ∈ LS then .Y else l) with hlab
  set o : Label → ℕ → ℕ := fun l r =>
    if r ≤ w then
      (if some (l, r) ∈ LF then J + LF.idxOf (some (l, r))
       else if const l r = 1 then 1 + r else J + nF + r)
    else
      (if some (l, r) ∈ LS then F + (J + LS.idxOf (some (l, r)))
       else if const l r = 1 then F + (1 + r) else F + (J + nS + r)) with ho
  have idx : ∀ (L : List (Option (Label × ℕ))) x, some x ∈ L →
      L.idxOf (some x) < L.length ∧ L[L.idxOf (some x)]? = some (some x) := by
    intro L x hx
    have h := List.idxOf_lt_length_iff.2 hx
    exact ⟨h, by rw [List.getElem?_eq_getElem h, List.getElem_idxOf]⟩
  have places : ∀ l r, r < p →
      (r ≤ w ∧ some (l, r) ∈ LF ∧ lab l r = .Y ∧ o l r = J + LF.idxOf (some (l, r))) ∨
      (r ≤ w ∧ some (l, r) ∉ LF ∧ const l r = 1 ∧ lab l r = l ∧ o l r = 1 + r) ∨
      (r ≤ w ∧ some (l, r) ∉ LF ∧ const l r = 0 ∧ lab l r = l ∧ o l r = J + nF + r) ∨
      (w < r ∧ some (l, r) ∈ LS ∧ lab l r = .Y ∧ o l r = F + (J + LS.idxOf (some (l, r)))) ∨
      (w < r ∧ some (l, r) ∉ LS ∧ const l r = 1 ∧ lab l r = l ∧ o l r = F + (1 + r)) ∨
      (w < r ∧ some (l, r) ∉ LS ∧ const l r = 0 ∧ lab l r = l ∧ o l r = F + (J + nS + r)) := by
    intro l r hr
    by_cases h : r ≤ w
    · by_cases h1 : some (l, r) ∈ LF
      · exact Or.inl ⟨h, h1, by simp only [hlab, ite_eq_left h, ite_eq_left h1],
          by simp only [ho, ite_eq_left h, ite_eq_left h1]⟩
      have h2 : some (l, r) ∉ LS := fun c => by have := (memS _ c).1; simp only [] at this; omega
      rcases (hconst l r hr h1 h2).1 with c | c
      · exact Or.inr (Or.inr (Or.inl ⟨h, h1, c, by simp only [hlab, ite_eq_left h, ite_eq_right h1],
          by simp only [ho, ite_eq_left h, ite_eq_right h1,
            ite_eq_right (show ¬const l r = 1 by omega)]⟩))
      · exact Or.inr (Or.inl ⟨h, h1, c, by simp only [hlab, ite_eq_left h, ite_eq_right h1],
          by simp only [ho, ite_eq_left h, ite_eq_right h1, ite_eq_left c]⟩)
    · have h' : w < r := by omega
      by_cases h1 : some (l, r) ∈ LS
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h', h1,
          by simp only [hlab, ite_eq_right h, ite_eq_left h1],
          by simp only [ho, ite_eq_right h, ite_eq_left h1]⟩)))
      have h2 : some (l, r) ∉ LF := fun c => by have := memF _ c; simp only [] at this; omega
      rcases (hconst l r hr h2 h1).1 with c | c
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h', h1, c,
          by simp only [hlab, ite_eq_right h, ite_eq_right h1],
          by simp only [ho, ite_eq_right h, ite_eq_right h1,
            ite_eq_right (show ¬const l r = 1 by omega)]⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h', h1, c,
          by simp only [hlab, ite_eq_right h, ite_eq_right h1],
          by simp only [ho, ite_eq_right h, ite_eq_right h1, ite_eq_left c]⟩))))
  have obnd : ∀ l r, r < p → 0 < o l r ∧ o l r < q ∧ (r ≤ w → o l r < F - 1) ∧
      (w < r → F ≤ o l r) := by
    intro l r hr
    rcases places l r hr with ⟨h, h1, -, e⟩ | ⟨h, -, -, -, e⟩ | ⟨h, -, -, -, e⟩ |
      ⟨h, h1, -, e⟩ | ⟨h, -, -, -, e⟩ | ⟨h, -, -, -, e⟩
    · have := (idx LF _ h1).1
      omega
    · omega
    · omega
    · have := (idx LS _ h1).1
      omega
    · omega
    · omega
  have inj : ∀ l r l' r', r < p → r' < p → lab l r = lab l' r' → o l r = o l' r' →
      l = l' ∧ r = r' := by
    intro l r l' r' hr hr' el eo
    have side : r ≤ w ↔ r' ≤ w := by
      have a := obnd l r hr
      have b := obnd l' r' hr'
      omega
    have nodupIdx : ∀ (L : List (Option (Label × ℕ))) x y, some x ∈ L → some y ∈ L →
        L.idxOf (some x) = L.idxOf (some y) → x = y := fun L x y hx hy e => by
      have h1 := (idx L x hx).2
      rw [e, (idx L y hy).2] at h1
      exact (Option.some.inj (Option.some.inj h1)).symm
    suffices (l, r) = (l', r') from ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
    rcases places l r hr with ⟨h, h1, l1, e⟩ | ⟨h, h1, c, l1, e⟩ | ⟨h, h1, c, l1, e⟩ |
        ⟨h, h1, l1, e⟩ | ⟨h, h1, c, l1, e⟩ | ⟨h, h1, c, l1, e⟩ <;>
      rcases places l' r' hr' with ⟨h', h1', l1', e'⟩ | ⟨h', h1', c', l1', e'⟩ |
        ⟨h', h1', c', l1', e'⟩ | ⟨h', h1', l1', e'⟩ | ⟨h', h1', c', l1', e'⟩ |
        ⟨h', h1', c', l1', e'⟩ <;>
      first
      | (exfalso; omega)
      | exact nodupIdx LF _ _ h1 h1' (by omega)
      | exact nodupIdx LS _ _ h1 h1' (by omega)
      | (rw [l1, l1'] at el; exact Prod.ext el (by simp only []; omega))
      | (exfalso
         have := (idx LF _ h1).1
         omega)
      | (exfalso
         have := (idx LF _ h1').1
         omega)
      | (exfalso
         have := (idx LS _ h1).1
         omega)
      | (exfalso
         have := (idx LS _ h1').1
         omega)
  have mle : ∀ l r t, r < p → (q * t + o l r ≤ m' ↔ p * t + r ≤ m) := by
    intro l r t hr
    obtain ⟨-, oq, oF, oS⟩ := obnd l r hr
    have key : ∀ (b : ℕ), (q * t + o l r ≤ q * b + (F - 1) → r ≤ w → t ≤ b) := by
      intro b h hrw
      by_contra c
      have := Nat.mul_le_mul_left q (show b + 1 ≤ t by omega)
      rw [mul_add, mul_one] at this
      have := oF hrw
      omega
    by_cases hrw : r ≤ w
    · have := oF hrw
      constructor
      · intro h
        have := Nat.mul_le_mul_left p (key M h hrw)
        omega
      · intro h
        have tM : t ≤ M := by
          by_contra c
          have := Nat.mul_le_mul_left p (show M + 1 ≤ t by omega)
          rw [mul_add, mul_one] at this
          omega
        have := Nat.mul_le_mul_left q tM
        omega
    · have := oS (by omega)
      constructor
      · intro h
        have tM : t < M := by
          by_contra c
          have := Nat.mul_le_mul_left q (show M ≤ t by omega)
          omega
        have := Nat.mul_le_mul_left p (show t + 1 ≤ M by omega)
        rw [mul_add, mul_one] at this
        omega
      · intro h
        have tM : t < M := by
          by_contra c
          have := Nat.mul_le_mul_left p (show M ≤ t by omega)
          omega
        have := Nat.mul_le_mul_left q (show t + 1 ≤ M by omega)
        rw [mul_add, mul_one] at this
        omega
  have mlt : ∀ l r t, r < p → p * t + r < m → q * t + o l r < m' := by
    intro l r t hr h
    obtain ⟨-, oq, oF, -⟩ := obnd l r hr
    refine lt_of_le_of_ne ((mle l r t hr).2 h.le) fun c => ?_
    by_cases hrw : r ≤ w
    · have oF' := oF hrw
      have c' : q * t + o l r = q * M + (F - 1) := c
      have a := decomp t (o l r) oq
      have b := decomp M (F - 1) (by omega)
      rw [c'] at a
      omega
    · have c' : q * t + o l r = q * M + (F - 1) := c
      have a := decomp t (o l r) oq
      have b := decomp M (F - 1) (by omega)
      rw [c'] at a
      have := (obnd l r hr).2.2.2 (by omega)
      omega
  -- the placed positions
  have placed : ∀ (C : Diagram), span C = m →
      (∀ l r, r < p → some (l, r) ∉ LF → some (l, r) ∉ LS → ∀ t, p * t + r ≤ m →
        bit C l (p * t + r) = const l r) →
      ∀ l r t, r < p → p * t + r ≤ m → g C (lab l r) (q * t + o l r) = bit C l (p * t + r) := by
    intro C sC hc l r t hr ht
    have inS : w < r → some (l, r) ∉ LF := fun h c => by
      have := memF _ c; simp only [] at this; omega
    have inF : r ≤ w → some (l, r) ∉ LS := fun h c => by
      have := (memS _ c).1; simp only [] at this; omega
    rcases places l r hr with ⟨h, h1, l1, e⟩ | ⟨h, h1, c, l1, e⟩ | ⟨h, h1, c, l1, e⟩ |
      ⟨h, h1, l1, e⟩ | ⟨h, h1, c, l1, e⟩ | ⟨h, h1, c, l1, e⟩
    · obtain ⟨i1, i2⟩ := idx LF _ h1
      rw [l1, e, gF _ _ _ _ (by omega), padBit,
        ite_eq_right (show ¬J + LF.idxOf (some (l, r)) < J by omega),
        ite_eq_left (show J + LF.idxOf (some (l, r)) < J + LF.length by omega),
        Nat.add_sub_cancel_left, i2]
      rfl
    · rw [l1, e, gF _ _ _ _ (by omega), padBit, ite_eq_left (show 1 + r < J by omega),
        hc l r hr h1 (inF h) t ht, c]
    · rw [l1, e, gF _ _ _ _ (by omega), padBit,
        ite_eq_right (show ¬J + nF + r < J by omega),
        ite_eq_right (show ¬J + nF + r < J + LF.length by omega), hc l r hr h1 (inF h) t ht, c]
    · obtain ⟨i1, i2⟩ := idx LS _ h1
      rw [l1, e, gS _ _ _ _ (by omega), padBit,
        ite_eq_right (show ¬J + LS.idxOf (some (l, r)) < J by omega),
        ite_eq_left (show J + LS.idxOf (some (l, r)) < J + LS.length by omega),
        Nat.add_sub_cancel_left, i2]
      rfl
    · rw [l1, e, gS _ _ _ _ (by omega), padBit, ite_eq_left (show 1 + r < J by omega),
        hc l r hr (inS h) h1 t ht, c]
    · rw [l1, e, gS _ _ _ _ (by omega), padBit,
        ite_eq_right (show ¬J + nS + r < J by omega),
        ite_eq_right (show ¬J + nS + r < J + LS.length by omega), hc l r hr (inS h) h1 t ht, c]
  -- the other positions
  have rest : ∀ l k k', k ≤ m' → k' ≤ m' →
      (∀ l0 r, r < p → ¬(lab l0 r = l ∧ o l0 r = k % q)) →
      k % q = k' % q → g E l k = g D l k' := by
    intro l k k' _ _ hu e
    have unused : ∀ (L : List (Option (Label × ℕ))) (s t t' : ℕ),
        (∀ x, some x ∈ L → L.idxOf (some x) + J = s → l = .Y → False) →
        L.reduceOption.Nodup → padBit E p J L l t s = padBit D p J L l t' s := by
      intro L s t t' h nd
      by_cases h1 : s < J
      · rw [padBit, padBit, ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : s < J + L.length
      swap
      · rw [padBit, padBit, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
      rw [padBit, padBit, ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
      rcases e : (L[s - J]?).join with _ | x
      · rfl
      change (if l = .Y then bit E x.1 (p * t + x.2) else 1)
        = (if l = .Y then bit D x.1 (p * t' + x.2) else 1)
      by_cases hl : l = .Y
      swap
      · rw [ite_eq_right hl, ite_eq_right hl]
      rw [ite_eq_left hl, ite_eq_left hl]
      have e' := Option.join_eq_some_iff.1 e
      have hx : some x ∈ L := List.mem_of_getElem? e'
      refine (h x hx ?_ hl).elim
      obtain ⟨i1, i2⟩ := idx L x hx
      have : L.idxOf (some x) = s - J := by
        have ndget : ∀ (L : List (Option (Label × ℕ))), L.reduceOption.Nodup → ∀ i j : ℕ,
            L[i]? = some (some x) → L[j]? = some (some x) → i = j := by
          intro L
          induction L with
          | nil => intro _ i j h; simp at h
          | cons a T ih =>
            intro nd i j hi hj
            have ndT : T.reduceOption.Nodup := by
              cases a with
              | none => simpa [List.reduceOption_cons_of_none] using nd
              | some y =>
                rw [List.reduceOption_cons_of_some, List.nodup_cons] at nd
                exact nd.2
            have no : a = some x → some x ∉ T := fun ha c => by
              rw [ha, List.reduceOption_cons_of_some, List.nodup_cons] at nd
              exact nd.1 (List.reduceOption_mem_iff.2 c)
            cases i with
            | zero =>
              cases j with
              | zero => rfl
              | succ j =>
                rw [List.getElem?_cons_zero, Option.some.injEq] at hi
                rw [List.getElem?_cons_succ] at hj
                exact absurd (List.mem_of_getElem? hj) (no hi)
            | succ i =>
              cases j with
              | zero =>
                rw [List.getElem?_cons_zero, Option.some.injEq] at hj
                rw [List.getElem?_cons_succ] at hi
                exact absurd (List.mem_of_getElem? hi) (no hj)
              | succ j =>
                rw [List.getElem?_cons_succ] at hi hj
                rw [ih ndT i j hi hj]
        exact ndget L nd _ _ i2 e'
      omega
    have hk : k = q * (k / q) + k % q := (Nat.div_add_mod _ _).symm
    have hk' : k' = q * (k' / q) + k % q := by rw [e]; exact (Nat.div_add_mod _ _).symm
    have sq : k % q < q := Nat.mod_lt _ q0
    by_cases hs : k % q < F
    · rw [hk, hk', gF E l _ _ hs, gF D l _ _ hs]
      refine unused LF _ _ _ (fun x hx hi hl => ?_) ndF
      have hr := memF x hx
      refine hu x.1 x.2 (by omega) ⟨?_, ?_⟩
      · simp only [hlab, ite_eq_left hr, Prod.mk.eta, ite_eq_left hx, hl]
      · simp only [ho, ite_eq_left hr, Prod.mk.eta, ite_eq_left hx]
        omega
    · obtain ⟨u, hu'⟩ : ∃ u, k % q = F + u := ⟨k % q - F, by omega⟩
      rw [hk, hk', hu', gS E l _ _ (by omega), gS D l _ _ (by omega)]
      refine unused LS _ _ _ (fun x hx hi hl => ?_) ndS
      have hr := memS x hx
      have hrw : ¬x.2 ≤ w := by omega
      refine hu x.1 x.2 hr.2 ⟨?_, ?_⟩
      · simp only [hlab, ite_eq_right hrw, Prod.mk.eta, ite_eq_left hx, hl]
      · simp only [ho, ite_eq_right hrw, Prod.mk.eta, ite_eq_left hx]
        omega
  have pD : ∀ l r t, r < p → p * t + r ≤ span D →
      bit A (lab l r) (q * t + o l r) = bit D l (p * t + r) := fun l r t hr ht => by
    rw [bA _ _ ((mle l r t hr).2 ht)]
    exact placed D rfl (fun l r hr h1 h2 t ht => ((hconst l r hr h1 h2).2 t ht).1) l r t hr ht
  have pE : ∀ l r t, r < p → p * t + r ≤ span D →
      bit B (lab l r) (q * t + o l r) = bit E l (p * t + r) := fun l r t hr ht => by
    rw [bB _ _ ((mle l r t hr).2 ht)]
    exact placed E sE (fun l r hr h1 h2 t ht => ((hconst l r hr h1 h2).2 t ht).2) l r t hr ht
  obtain ⟨coAB, hz, hoff, htmp⟩ := slot_transport hD hE co p0 q0 hgrid lab o
    (fun l r hr => (obnd l r hr).2.1) inj
    (fun l r hr h => absurd h (obnd l r hr).1.ne') mle mlt hA hB sA sB pD pE
    (fun l k k' hk hk' hu e => by
      rw [bB l k hk, bA l k' hk']
      exact rest l k k' hk hk' hu e)
  have zeros : ∀ n ≤ M,
      (coeff (q * n) (ratio hA hB) = 0 ↔ coeff (p * n) (ratio hD hE) = 0) := by
    intro n hn
    have := Nat.mul_le_mul_left p hn
    have := Nat.mul_le_mul_left q hn
    exact hz n (by omega) (by omega)
  have neAB : ¬IsTranslate A B := by
    intro c
    obtain ⟨j, j0, jm, hj, -⟩ := exists_first_coeff_ratio hD hE co hne
    have pj : p ∣ j := by
      by_contra d
      exact hj (hgrid j (by omega) d)
    obtain ⟨n, rfl⟩ := pj
    have nM : n ≤ M := by
      rw [hM, Nat.le_div_iff_mul_le p0, mul_comm]
      omega
    have n0 : 0 < n := Nat.pos_of_mul_pos_left j0
    have := Nat.mul_le_mul_left q nM
    have h0 := coeff_ratio_of_isTranslate hA hB c (k := q * n) (Nat.mul_pos q0 n0)
    exact hj ((zeros n nM).1 h0)
  refine ⟨q, F, A, B, hA, hB, F0, by omega, by omega, by omega, sA, sB, ?_, ?_, coAB, neAB, zeros,
    fun k hk c => hoff k (sA ▸ hk) c, htmp⟩
  · intro l t s hs h
    rw [sA] at h
    exact ⟨(bA l _ h).trans (gF D l t s hs), (bB l _ h).trans (gF E l t s hs)⟩
  · intro l t s hs h
    rw [sA] at h
    exact ⟨(bA l _ h).trans (gS D l t s hs), (bB l _ h).trans (gS E l t s hs)⟩

end SkewExistenceAyb.Grids
