/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Padding
import SkewExistenceAyb.Grids.Remaining

/-!
# The minimal counterexample of `subsec:sort`

The slots of a pair at pitch `p`, the nonconstant ones, their total length, and the two quantities
of `eq:sort-order`; a counterexample to `prop:exact-grid` minimizing the number of complete blocks,
then the total length, then maximizing the two quantities.

* `padded_counterexample`: any ordering of the nonconstant slots, with neutral positions inserted,
  is realized by a counterexample with the same four parameters.
* `exists_minimal_counterexample`, `exactGridLarge_of_minimal`: `prop:exact-grid` follows if no
  minimal counterexample exists.
* `IsMinimal.padded`: balanced padding keeps a minimal counterexample minimal.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

/-! ### Slots and their lists -/

/-- The last age of the slot of residue `r`: `M = m / p` on the full phases `r ≤ m % p`, and
`M - 1` on the short ones. -/
def horizon (m p r : ℕ) : ℕ := if r ≤ m % p then m / p else m / p - 1

theorem age_le_horizon {m p r i : ℕ} (p0 : 0 < p) (hr : r < p) (hM : 0 < m / p) :
    i ≤ horizon m p r ↔ p * i + r ≤ m := by
  have dec : p * (m / p) + m % p = m := Nat.div_add_mod _ _
  have wp : m % p < p := Nat.mod_lt _ p0
  have mono : ∀ a b : ℕ, a ≤ b → p * a ≤ p * b := fun a b h => Nat.mul_le_mul_left p h
  unfold horizon
  split_ifs with h
  · refine ⟨fun hi => ?_, fun hi => ?_⟩
    · have := mono _ _ hi
      omega
    · by_contra c
      have := mono _ _ (show m / p + 1 ≤ i by omega)
      rw [mul_add, mul_one] at this
      omega
  · refine ⟨fun hi => ?_, fun hi => ?_⟩
    · have := mono _ _ (show i + 1 ≤ m / p by omega)
      rw [mul_add, mul_one] at this
      omega
    · by_contra c
      have := mono _ _ (show m / p ≤ i by omega)
      omega

/-- The labeled slots at pitch `p`. -/
def slots (p : ℕ) : Finset (Label × ℕ) := ({.X, .Y} : Finset Label) ×ˢ range p

theorem mem_slots {p : ℕ} {x : Label × ℕ} : x ∈ slots p ↔ x.2 < p := by
  obtain ⟨l, r⟩ := x
  cases l <;> simp [slots]

/-- A slot is constant if all its bits on both words are identical. -/
def SlotConstant (A B : Diagram) (p : ℕ) (x : Label × ℕ) : Prop :=
  ∃ c : ℤ, ∀ i ≤ horizon (span A) p x.2,
    bit A x.1 (p * i + x.2) = c ∧ bit B x.1 (p * i + x.2) = c

open Classical in
/-- The nonconstant slots. -/
noncomputable def varying (A B : Diagram) (p : ℕ) : Finset (Label × ℕ) :=
  (slots p).filter fun x => ¬SlotConstant A B p x

theorem mem_varying {A B : Diagram} {p : ℕ} {x : Label × ℕ} :
    x ∈ varying A B p ↔ x.2 < p ∧ ¬SlotConstant A B p x := by
  classical
  rw [varying, mem_filter, mem_slots]

/-- Whether a slot is short, and its two lists (zero beyond the horizon). -/
noncomputable def slotData (A B : Diagram) (p : ℕ) (x : Label × ℕ) : Bool × (ℕ → ℤ × ℤ) :=
  (decide (¬x.2 ≤ span A % p), fun i =>
    if i ≤ horizon (span A) p x.2 then (bit A x.1 (p * i + x.2), bit B x.1 (p * i + x.2))
    else (0, 0))

/-- The age of the last position of a list, from its shortness. -/
def lastAge (M : ℕ) (short : Bool) : ℕ := if short then M - 1 else M

theorem horizon_eq_lastAge (A B : Diagram) (p : ℕ) (x : Label × ℕ) :
    horizon (span A) p x.2 = lastAge (span A / p) (slotData A B p x).1 := by
  unfold horizon lastAge slotData
  by_cases h : x.2 ≤ span A % p <;> simp [h]

/-- The total length of the nonconstant lists. -/
noncomputable def listLength (A B : Diagram) (p : ℕ) : ℕ :=
  ∑ x ∈ varying A B p, (lastAge (span A / p) (slotData A B p x).1 + 1)

/-- The first quantity of `eq:sort-order`. -/
noncomputable def sortFirst (A B : Diagram) (p : ℕ) : ℤ :=
  ∑ x ∈ varying A B p, ∑ i ∈ range (lastAge (span A / p) (slotData A B p x).1 + 1),
    (2 * (i : ℤ) + (if (slotData A B p x).1 then 1 else 0) - (span A / p : ℕ)) *
      ((2 * ((slotData A B p x).2 i).1 - 1) + (2 * ((slotData A B p x).2 i).2 - 1))

/-- The second quantity of `eq:sort-order`. -/
noncomputable def sortSecond (A B : Diagram) (p : ℕ) : ℤ :=
  ∑ x ∈ varying A B p,
    ((∑ i ∈ range (lastAge (span A / p) (slotData A B p x).1 + 1),
        (2 * ((slotData A B p x).2 i).1 - 1)) ^ 2
      + (∑ i ∈ range (lastAge (span A / p) (slotData A B p x).1 + 1),
        (2 * ((slotData A B p x).2 i).2 - 1)) ^ 2)

/-! ### Counterexamples -/

/-- A counterexample to `prop:exact-grid` at the pitch `p`. -/
structure Counterexample (N : ℕ) (A B : Diagram) (p : ℕ) : Prop where
  left : IsConnectedSkew A
  right : IsConnectedSkew B
  coequal : cellSchur A = cellSchur B
  nonliteral : ¬IsTranslate A B
  divisor : gridDivisor left right = p
  one_lt : 1 < p
  blocks : 2 * (span A / p) ≤ N
  noTemplate : ¬CommonTemplate p A B

theorem Counterexample.spans {N p : ℕ} {A B : Diagram} (h : Counterexample N A B p) :
    span B = span A :=
  (coequal_invariants h.left h.right h.coequal).1.symm

theorem Counterexample.grid {N p : ℕ} {A B : Diagram} (h : Counterexample N A B p) :
    ∀ j ≤ span A, ¬p ∣ j → coeff j (ratio h.left h.right) = 0 := by
  intro j hj hpj
  by_contra c
  have j0 : 0 < j := Nat.pos_of_ne_zero fun z => hpj (z ▸ dvd_zero p)
  exact hpj (h.divisor ▸ gridDivisor_dvd j0 hj c)

theorem Counterexample.blocks_pos {N p : ℕ} {A B : Diagram} (h : Counterexample N A B p) :
    0 < span A / p := by
  obtain ⟨j, j0, jm, hj, -⟩ := exists_first_coeff_ratio h.left h.right h.coequal h.nonliteral
  have := Nat.le_of_dvd j0 (h.divisor ▸ gridDivisor_dvd j0 jm.le hj)
  exact Nat.div_pos (by omega) (by have := h.one_lt; omega)

/-- **The order of the minimal counterexample**: fewer complete blocks, then smaller total length of
the nonconstant lists, then the two quantities of `eq:sort-order` as large as possible. -/
structure IsMinimal (N : ℕ) (A B : Diagram) (p : ℕ) : Prop extends Counterexample N A B p where
  minBlocks : ∀ A' B' p', Counterexample N A' B' p' → span A / p ≤ span A' / p'
  minLength : ∀ A' B' p', Counterexample N A' B' p' → span A' / p' = span A / p →
    listLength A B p ≤ listLength A' B' p'
  maxFirst : ∀ A' B' p', Counterexample N A' B' p' → span A' / p' = span A / p →
    listLength A' B' p' = listLength A B p → sortFirst A' B' p' ≤ sortFirst A B p
  maxSecond : ∀ A' B' p', Counterexample N A' B' p' → span A' / p' = span A / p →
    listLength A' B' p' = listLength A B p → sortFirst A' B' p' = sortFirst A B p →
    sortSecond A' B' p' ≤ sortSecond A B p

theorem Counterexample.slotData_binary {N p : ℕ} {A B : Diagram} (h : Counterexample N A B p)
    {x : Label × ℕ} (hx : x.2 < p) (i : ℕ) :
    (-1 ≤ 2 * ((slotData A B p x).2 i).1 - 1 ∧ 2 * ((slotData A B p x).2 i).1 - 1 ≤ 1) ∧
      (-1 ≤ 2 * ((slotData A B p x).2 i).2 - 1 ∧ 2 * ((slotData A B p x).2 i).2 - 1 ≤ 1) := by
  have p0 : 0 < p := by have := h.one_lt; omega
  have bin : ∀ (C : Diagram) (hC : IsConnectedSkew C) (k : ℕ), k ≤ span C →
      bit C x.1 k = 0 ∨ bit C x.1 k = 1 := by
    intro C hC k hk
    have := (closedWord_wordX_wordY hC).binary_le hk
    cases x.1 <;> simp only [bit, SkewRestorationClock.Words.support] <;> omega
  simp only [slotData]
  split_ifs with c
  swap
  · norm_num
  have le := (age_le_horizon p0 hx h.blocks_pos).1 c
  have a := bin A h.left _ le
  have b := bin B h.right (p * i + x.2) (h.spans ▸ le)
  simp only []
  omega

theorem Counterexample.sortFirst_le {N p : ℕ} {A B : Diagram} (h : Counterexample N A B p) :
    sortFirst A B p ≤ (2 * ((span A / p : ℕ) : ℤ) + 2) * 2 * listLength A B p := by
  set M := span A / p with hM
  unfold sortFirst listLength
  rw [← hM, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hx' := (mem_varying.1 hx).1
  set n := lastAge M (slotData A B p x).1 with hn
  have nM : n ≤ M := by
    rw [hn]
    unfold lastAge
    split_ifs
    exacts [Nat.sub_le _ _, le_rfl]
  calc _ ≤ ∑ _i ∈ range (n + 1), ((2 * (M : ℤ) + 2) * 2) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := h.slotData_binary hx' i
        set u := 2 * ((slotData A B p x).2 i).1 - 1
        set v := 2 * ((slotData A B p x).2 i).2 - 1
        set e : ℤ := if (slotData A B p x).1 then 1 else 0 with he
        have e1 : 0 ≤ e ∧ e ≤ 1 := by rw [he]; split_ifs <;> omega
        set c := 2 * (i : ℤ) + e - (M : ℤ)
        have c1 : |c| ≤ 2 * (M : ℤ) + 2 := by rw [abs_le]; omega
        have c2 : |u + v| ≤ 2 := by rw [abs_le]; omega
        calc c * (u + v) ≤ |c| * |u + v| := (le_abs_self _).trans (abs_mul _ _).le
          _ ≤ (2 * (M : ℤ) + 2) * 2 := mul_le_mul c1 c2 (abs_nonneg _) (by omega)
    _ = (2 * (M : ℤ) + 2) * 2 * ((n + 1 : ℕ) : ℤ) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem Counterexample.sortSecond_le {N p : ℕ} {A B : Diagram} (h : Counterexample N A B p) :
    sortSecond A B p ≤ 2 * (listLength A B p : ℤ) ^ 2 := by
  set M := span A / p with hM
  unfold sortSecond
  rw [← hM]
  set n : Label × ℕ → ℕ := fun x => lastAge M (slotData A B p x).1 + 1 with hn
  have len : listLength A B p = ∑ x ∈ varying A B p, n x := rfl
  have one : ∀ x ∈ varying A B p, n x ≤ listLength A B p := fun x hx =>
    len ▸ single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hx
  have sumsq : ∀ (k : ℕ) (f : ℕ → ℤ), (∀ i, -1 ≤ f i ∧ f i ≤ 1) →
      (∑ i ∈ range k, f i) ^ 2 ≤ (k : ℤ) ^ 2 := by
    intro k f hf
    have h1 : ∑ i ∈ range k, f i ≤ k := by
      simpa using sum_le_sum (s := range k) fun i _ => (hf i).2
    have h2 : -(k : ℤ) ≤ ∑ i ∈ range k, f i := by
      simpa using sum_le_sum (s := range k) fun i _ => (hf i).1
    exact sq_le_sq' h2 h1
  calc _ ≤ ∑ x ∈ varying A B p, 2 * ((n x : ℤ) * listLength A B p) := by
        refine sum_le_sum fun x hx => ?_
        have hx' := (mem_varying.1 hx).1
        have a := sumsq (n x) _ fun i => (h.slotData_binary hx' i).1
        have b := sumsq (n x) _ fun i => (h.slotData_binary hx' i).2
        have c : (n x : ℤ) ^ 2 ≤ (n x : ℤ) * listLength A B p := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast one x hx) (by positivity)
        have := add_le_add a b
        simp only [hn] at this c ⊢
        omega
    _ = 2 * (listLength A B p : ℤ) ^ 2 := by
        rw [← mul_sum, ← sum_mul, sq]
        congr 2
        rw [len, Nat.cast_sum]

/-- A counterexample yields a minimal one. -/
theorem exists_minimal_counterexample {N p : ℕ} {A B : Diagram} (h : Counterexample N A B p) :
    ∃ (A B : Diagram) (p : ℕ), IsMinimal N A B p := by
  classical
  let key : {t : Diagram × Diagram × ℕ // Counterexample N t.1 t.2.1 t.2.2} →
      ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)) := fun t =>
    toLex (span t.1.1 / t.1.2.2, toLex (listLength t.1.1 t.1.2.1 t.1.2.2, toLex
      (((2 * ((span t.1.1 / t.1.2.2 : ℕ) : ℤ) + 2) * 2 * listLength t.1.1 t.1.2.1 t.1.2.2
          - sortFirst t.1.1 t.1.2.1 t.1.2.2 : ℤ).toNat,
        (2 * (listLength t.1.1 t.1.2.1 t.1.2.2 : ℤ) ^ 2
          - sortSecond t.1.1 t.1.2.1 t.1.2.2).toNat)))
  have : Nonempty {t : Diagram × Diagram × ℕ // Counterexample N t.1 t.2.1 t.2.2} :=
    ⟨⟨(A, B, p), h⟩⟩
  set t0 := Function.argmin key with ht0
  have min : ∀ (A' B' : Diagram) (p' : ℕ) (h' : Counterexample N A' B' p'),
      key t0 ≤ key ⟨(A', B', p'), h'⟩ := fun A' B' p' h' =>
    Function.argmin_le key _
  obtain ⟨⟨A0, B0, p0⟩, h0⟩ := t0
  refine ⟨A0, B0, p0, { h0 with
    minBlocks := fun A' B' p' h' => ?_
    minLength := fun A' B' p' h' e => ?_
    maxFirst := fun A' B' p' h' e1 e2 => ?_
    maxSecond := fun A' B' p' h' e1 e2 e3 => ?_ }⟩
  all_goals
    have := min A' B' p' h'
    simp only [key, Prod.Lex.toLex_le_toLex] at this
  · omega
  · rcases this with c | ⟨-, c | ⟨c, -⟩⟩ <;> omega
  · have a := h0.sortFirst_le
    have b := h'.sortFirst_le
    rw [e1, e2] at this b
    rcases this with c | ⟨-, c | ⟨-, c | ⟨c, -⟩⟩⟩
    · omega
    · omega
    all_goals
      generalize (2 * ((span A0 / p0 : ℕ) : ℤ) + 2) * 2 * (listLength A0 B0 p0 : ℤ) = K
        at a b c
      omega
  · have a := h0.sortSecond_le
    have b := h'.sortSecond_le
    rw [e1, e2, e3] at this
    rw [e2] at b
    rcases this with c | ⟨-, c | ⟨-, c | ⟨-, c⟩⟩⟩
    · omega
    · omega
    · omega
    generalize 2 * (listLength A0 B0 p0 : ℤ) ^ 2 = K at a b c
    omega

/-! ### Any order of the nonconstant lists -/

/-- **Balanced padding.**  Let `(D, E)` be a counterexample at pitch `p`, and let `LF`, `LS` list
the nonconstant slots, full and short, in any order and with neutral positions `none` inserted.
The padded words of `exists_padded` form a counterexample at their period `q`, with the same number
of complete blocks, total length and two quantities of `eq:sort-order`; the slot listed at position
`i` of a family becomes the slot `(.Y, o)` with `o = 2 p + 1 + i` (full) or
`o = F + 2 p + 1 + i` (short), with the same lists. -/
theorem padded_counterexample {N p : ℕ} {D E : Diagram} (h : Counterexample N D E p)
    (LF LS : List (Option (Label × ℕ)))
    (ndF : LF.reduceOption.Nodup) (ndS : LS.reduceOption.Nodup)
    (memF : ∀ x, some x ∈ LF ↔ x ∈ varying D E p ∧ x.2 ≤ span D % p)
    (memS : ∀ x, some x ∈ LS ↔ x ∈ varying D E p ∧ span D % p < x.2) :
    ∃ (q F : ℕ) (A B : Diagram), Counterexample N A B q ∧
      span A / q = span D / p ∧ span A % q = F - 1 ∧ 0 < F ∧ F < q ∧
      (∀ i x, LF[i]? = some (some x) →
        (Label.Y, 2 * p + 1 + i) ∈ varying A B q ∧
        slotData A B q (.Y, 2 * p + 1 + i) = slotData D E p x) ∧
      (∀ i x, LS[i]? = some (some x) →
        (Label.Y, F + (2 * p + 1 + i)) ∈ varying A B q ∧
        slotData A B q (.Y, F + (2 * p + 1 + i)) = slotData D E p x) ∧
      listLength A B q = listLength D E p ∧ sortFirst A B q = sortFirst D E p ∧
      sortSecond A B q = sortSecond D E p ∧
      2 * p + 1 + LF.length < F ∧
      (∀ t ≤ span D / p, bit A .X (q * t) = 1 ∧ bit B .X (q * t) = 1 ∧
        bit A .X (q * t + (F - 1)) = 0 ∧ bit B .X (q * t + (F - 1)) = 0) := by
  classical
  have p0 : 0 < p := by have := h.one_lt; omega
  have M0 := h.blocks_pos
  set m := span D with hm
  set M := m / p with hM
  have hconst : ∀ l r, r < p → some (l, r) ∉ LF → some (l, r) ∉ LS →
      (bit D l r = 0 ∨ bit D l r = 1) ∧
        ∀ t, p * t + r ≤ m → bit D l (p * t + r) = bit D l r ∧
          bit E l (p * t + r) = bit D l r := by
    intro l r hr h1 h2
    have con : SlotConstant D E p (l, r) := by
      by_contra c
      have v : (l, r) ∈ varying D E p := mem_varying.2 ⟨hr, c⟩
      rcases le_or_gt r (m % p) with w | w
      · exact h1 ((memF _).2 ⟨v, w⟩)
      · exact h2 ((memS _).2 ⟨v, w⟩)
    obtain ⟨c, hc⟩ := con
    have c0 := (hc 0 (Nat.zero_le _)).1
    simp only [mul_zero, zero_add] at c0
    have rm : r ≤ m := by
      have := (age_le_horizon (m := m) (i := 0) p0 hr M0).1 (Nat.zero_le _)
      simpa using this
    refine ⟨?_, fun t ht => ?_⟩
    · have := (closedWord_wordX_wordY h.left).binary_le (k := r) rm
      cases l <;> simp only [bit, SkewRestorationClock.Words.support] <;> omega
    · have := hc t ((age_le_horizon p0 hr M0).2 ht)
      rw [c0]
      exact this
  obtain ⟨q, F, A, B, hA, hB, F0, Fq, LFlt, LSlt, sA, sB, bF, bS, coAB, neAB, zeros, off, tmp⟩ :=
    exists_padded h.left h.right h.coequal h.nonliteral p0 h.grid LF LS ndF ndS
      (fun x hx => ((memF x).1 hx).2)
      (fun x hx => ⟨((memS x).1 hx).2, (mem_varying.1 ((memS x).1 hx).1).1⟩)
      (fun l r => bit D l r) hconst
  rw [← hm, ← hM] at sA sB zeros
  have q0 : 0 < q := by omega
  have dv : span A / q = M := by
    rw [sA, Nat.mul_add_div q0, Nat.div_eq_of_lt (by omega), add_zero]
  have md : span A % q = F - 1 := by
    rw [sA, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  -- the divisor of the new pair
  have hdiv : gridDivisor hA hB = q := by
    have h1 : q ∣ gridDivisor hA hB := by
      refine dvd_gridDivisor fun k hk c => ?_
      by_contra d
      exact c (off k hk d)
    obtain ⟨k, hk⟩ := h1
    have h2 : p * k ∣ p := by
      conv_rhs => rw [← h.divisor]
      refine dvd_gridDivisor fun j hj c => ?_
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · exact dvd_zero _
      have pj : p ∣ j := by
        by_contra d
        exact c (h.grid j hj d)
      obtain ⟨n, rfl⟩ := pj
      have nM : n ≤ M := by
        rw [hM, Nat.le_div_iff_mul_le p0, mul_comm]
        exact hj
      have n0 : 0 < n := Nat.pos_of_mul_pos_left j0
      have le : q * n ≤ span A := by
        have := Nat.mul_le_mul_left q nM
        omega
      have := gridDivisor_dvd (hA := hA) (hB := hB) (Nat.mul_pos q0 n0) le
        fun z => c ((zeros n nM).1 z)
      rw [hk] at this
      exact Nat.mul_dvd_mul_left p (Nat.dvd_of_mul_dvd_mul_left q0 this)
    have : p * k ∣ p * 1 := by rwa [mul_one]
    rw [hk, Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left p0 this), mul_one]
  have CE : Counterexample N A B q :=
    { left := hA, right := hB, coequal := coAB, nonliteral := neAB, divisor := hdiv
      one_lt := by omega
      blocks := dv ▸ h.blocks
      noTemplate := fun c => h.noTemplate (tmp c) }
  set J := 2 * p + 1 with hJ
  -- the positions of the new slots
  have hor : ∀ s < q, horizon (span A) q s = if s < F then M else M - 1 := by
    intro s hs
    unfold horizon
    rw [md, dv]
    by_cases c : s < F
    · rw [ite_eq_left c, ite_eq_left (by omega : s ≤ F - 1)]
    · rw [ite_eq_right c, ite_eq_right (by omega : ¬s ≤ F - 1)]
  have inside : ∀ s < q, ∀ t ≤ horizon (span A) q s, q * t + s ≤ span A := fun s hs t ht =>
    (age_le_horizon q0 hs (dv ▸ M0)).1 ht
  -- the values on the new slots
  have vals : ∀ (l : Label) (s : ℕ), s < q → ∀ t ≤ horizon (span A) q s,
      bit A l (q * t + s) =
        (if s < F then padBit D p J LF l t s else padBit D p J LS l t (s - F)) ∧
      bit B l (q * t + s) =
        (if s < F then padBit E p J LF l t s else padBit E p J LS l t (s - F)) := by
    intro l s hs t ht
    have le := inside s hs t ht
    by_cases c : s < F
    · rw [ite_eq_left c, ite_eq_left c]
      exact bF l t s c le
    · rw [ite_eq_right c, ite_eq_right c]
      obtain ⟨u, rfl⟩ : ∃ u, s = F + u := ⟨s - F, by omega⟩
      rw [Nat.add_sub_cancel_left]
      exact bS l t u hs le
  have item : ∀ (C : Diagram) (L : List (Option (Label × ℕ))) i x t, L[i]? = some (some x) →
      padBit C p J L .Y t (J + i) = bit C x.1 (p * t + x.2) := by
    intro C L i x t e
    have il : i < L.length := (List.getElem?_eq_some_iff.1 e).1
    rw [padBit, ite_eq_right (show ¬J + i < J by omega),
      ite_eq_left (show J + i < J + L.length by omega), Nat.add_sub_cancel_left, e]
    rfl
  -- a listed slot keeps its lists
  have carry : ∀ (L : List (Option (Label × ℕ))) (i : ℕ) (x : Label × ℕ) (s : ℕ),
      L[i]? = some (some x) → s < q →
      x ∈ varying D E p →
      horizon (span A) q s = horizon m p x.2 → (¬s ≤ F - 1 ↔ ¬x.2 ≤ m % p) →
      (∀ t ≤ horizon m p x.2, bit A .Y (q * t + s) = bit D x.1 (p * t + x.2) ∧
        bit B .Y (q * t + s) = bit E x.1 (p * t + x.2)) →
      (Label.Y, s) ∈ varying A B q ∧ slotData A B q (.Y, s) = slotData D E p x := by
    intro L i x s _ hs vx hh sh eq
    refine ⟨mem_varying.2 ⟨hs, fun ⟨c, hc⟩ => (mem_varying.1 vx).2 ⟨c, fun t ht => ?_⟩⟩, ?_⟩
    · have := hc t (hh ▸ ht)
      rwa [(eq t ht).1, (eq t ht).2] at this
    · simp only [slotData, md, ← hm]
      refine Prod.ext (decide_eq_decide.2 sh) (funext fun t => ?_)
      simp only [hh]
      split_ifs with c
      · rw [(eq t c).1, (eq t c).2]
      · rfl
  have wlt : ∀ i x, LF[i]? = some (some x) → J + i < F := fun i x e => by
    have il : i < LF.length := (List.getElem?_eq_some_iff.1 e).1
    omega
  have Slt : ∀ i x, LS[i]? = some (some x) → F + (J + i) < q := by
    intro i x e
    have il : i < LS.length := (List.getElem?_eq_some_iff.1 e).1
    omega
  have newF : ∀ i x, LF[i]? = some (some x) →
      (Label.Y, J + i) ∈ varying A B q ∧ slotData A B q (.Y, J + i) = slotData D E p x := by
    intro i x e
    have v := (memF x).1 (List.mem_of_getElem? e)
    have sF := wlt i x e
    have hh : horizon (span A) q (J + i) = horizon m p x.2 := by
      rw [hor _ (by omega), ite_eq_left sF, horizon, ite_eq_left v.2, hM]
    refine carry LF i x _ e (by omega) v.1 hh (by omega) fun t ht => ?_
    have := vals .Y (J + i) (by omega) t (hh ▸ ht)
    rw [ite_eq_left sF, ite_eq_left sF, item D LF i x t e, item E LF i x t e] at this
    exact this
  have newS : ∀ i x, LS[i]? = some (some x) →
      (Label.Y, F + (J + i)) ∈ varying A B q ∧
        slotData A B q (.Y, F + (J + i)) = slotData D E p x := by
    intro i x e
    have v := (memS x).1 (List.mem_of_getElem? e)
    have sq := Slt i x e
    have nF : ¬F + (J + i) < F := by omega
    have hh : horizon (span A) q (F + (J + i)) = horizon m p x.2 := by
      rw [hor _ sq, ite_eq_right nF, horizon, ite_eq_right (by omega : ¬x.2 ≤ m % p), hM]
    refine carry LS i x _ e sq v.1 hh (by omega) fun t ht => ?_
    have := vals .Y _ sq t (hh ▸ ht)
    rw [ite_eq_right nF, ite_eq_right nF, Nat.add_sub_cancel_left, item D LS i x t e,
      item E LS i x t e] at this
    exact this
  -- the bijection of the nonconstant slots
  let φ : Label × ℕ → Label × ℕ := fun x =>
    if x.2 ≤ m % p then (.Y, J + LF.idxOf (some x)) else (.Y, F + (J + LS.idxOf (some x)))
  have get : ∀ (L : List (Option (Label × ℕ))) x, some x ∈ L →
      L[L.idxOf (some x)]? = some (some x) := fun L x hx => by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hx), List.getElem_idxOf]
  have φdata : ∀ x ∈ varying D E p, φ x ∈ varying A B q ∧
      slotData A B q (φ x) = slotData D E p x := by
    intro x hx
    simp only [φ]
    split_ifs with c
    · exact newF _ x (get LF x ((memF x).2 ⟨hx, c⟩))
    · exact newS _ x (get LS x ((memS x).2 ⟨hx, by omega⟩))
  have φinj : Set.InjOn φ (varying D E p : Set (Label × ℕ)) := by
    intro x hx y hy e
    have ind : ∀ (L : List (Option (Label × ℕ))), some x ∈ L → some y ∈ L →
        L.idxOf (some x) = L.idxOf (some y) → x = y := fun L a b c => by
      have h1 := get L x a
      rw [c, get L y b] at h1
      exact (Option.some.inj (Option.some.inj h1)).symm
    have lt : ∀ z ∈ varying D E p, z.2 ≤ m % p → J + LF.idxOf (some z) < F := fun z hz c =>
      wlt _ z (get LF z ((memF z).2 ⟨hz, c⟩))
    simp only [φ] at e
    split_ifs at e with cx cy cy
    · have := (Prod.mk.inj e).2
      exact ind LF ((memF x).2 ⟨hx, cx⟩) ((memF y).2 ⟨hy, cy⟩) (by omega)
    · have := (Prod.mk.inj e).2
      have := lt x hx cx
      omega
    · have := (Prod.mk.inj e).2
      have := lt y hy cy
      omega
    · have := (Prod.mk.inj e).2
      exact ind LS ((memS x).2 ⟨hx, by omega⟩) ((memS y).2 ⟨hy, by omega⟩) (by omega)
  have φsurj : varying A B q ⊆ (varying D E p).image φ := by
    rintro ⟨l, s⟩ hv
    obtain ⟨hs, nc⟩ := mem_varying.1 hv
    by_contra un
    refine nc ?_
    have key : ∃ c : ℤ, ∀ t ≤ horizon (span A) q s,
        bit A l (q * t + s) = c ∧ bit B l (q * t + s) = c := by
      have block : ∀ (L : List (Option (Label × ℕ))) (u : ℕ),
          (∀ x, L[u - J]? = some (some x) → J ≤ u → l = .Y → SlotConstant D E p x →
            ∀ t ≤ horizon (span A) q s, t ≤ horizon m p x.2) →
          (∀ x, L[u - J]? = some (some x) → J ≤ u → l = .Y → SlotConstant D E p x) →
          ∃ c : ℤ, ∀ t ≤ horizon (span A) q s, padBit D p J L l t u = c ∧
            padBit E p J L l t u = c := by
        intro L u hle hcon
        by_cases c1 : u < J
        · exact ⟨1, fun t _ => ⟨ite_eq_left c1, ite_eq_left c1⟩⟩
        by_cases c2 : u < J + L.length
        swap
        · exact ⟨0, fun t _ => ⟨by rw [padBit, ite_eq_right c1, ite_eq_right c2],
            by rw [padBit, ite_eq_right c1, ite_eq_right c2]⟩⟩
        have red : ∀ (C : Diagram) t, padBit C p J L l t u =
            match (L[u - J]?).join with
            | none => if l = .Y then 1 else 0
            | some x => if l = .Y then bit C x.1 (p * t + x.2) else 1 := fun C t => by
          rw [padBit, ite_eq_right c1, ite_eq_left c2]
          rfl
        simp only [red]
        rcases e : (L[u - J]?).join with _ | x
        · exact ⟨_, fun t _ => ⟨rfl, rfl⟩⟩
        by_cases hl : l = .Y
        swap
        · exact ⟨1, fun t _ => ⟨ite_eq_right hl, ite_eq_right hl⟩⟩
        have e' := Option.join_eq_some_iff.1 e
        have J' : J ≤ u := by omega
        have con := hcon x e' J' hl
        have le := hle x e' J' hl con
        obtain ⟨c, hc⟩ := con
        refine ⟨c, fun t ht => ?_⟩
        change (if l = .Y then bit D x.1 (p * t + x.2) else 1) = c ∧
          (if l = .Y then bit E x.1 (p * t + x.2) else 1) = c
        rw [ite_eq_left hl, ite_eq_left hl]
        exact hc t (le t ht)
      -- a listed position which is not the image of a nonconstant slot carries none
      have none_varying : ∀ (L : List (Option (Label × ℕ))) (u : ℕ) x,
          L[u - J]? = some (some x) → J ≤ u → l = .Y →
          (some x ∈ L → x ∈ varying D E p ∧ (φ x).2 = s) → False := by
        intro L u x e _ hl hx
        obtain ⟨v, es⟩ := hx (List.mem_of_getElem? e)
        refine un (mem_image.2 ⟨x, v, Prod.ext ?_ es⟩)
        rw [hl]
        simp only [φ]
        split_ifs <;> rfl
      have uniq : ∀ (L : List (Option (Label × ℕ))), L.reduceOption.Nodup → ∀ i x,
          L[i]? = some (some x) → L.idxOf (some x) = i := by
        intro L nd i x e
        have mem := List.mem_of_getElem? e
        have e2 := get L x mem
        have key : ∀ (L : List (Option (Label × ℕ))), L.reduceOption.Nodup → ∀ i j : ℕ,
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
        exact key L nd _ _ e2 e
      by_cases cs : s < F
      · obtain ⟨c, hc⟩ := block LF s (fun x e _ _ _ t ht => by
            have xw := ((memF x).1 (List.mem_of_getElem? e)).2
            rw [hor s hs, ite_eq_left cs] at ht
            rw [horizon, ite_eq_left xw, ← hM]
            exact ht) (fun x e Js hl => by
          by_contra nc'
          have v := (memF x).1 (List.mem_of_getElem? e)
          refine none_varying LF s x e Js hl fun _ => ⟨v.1, ?_⟩
          simp only [φ, ite_eq_left v.2, uniq LF ndF _ _ e]
          omega)
        refine ⟨c, fun t ht => ?_⟩
        have := vals l s hs t ht
        rw [ite_eq_left cs, ite_eq_left cs] at this
        rw [this.1, this.2]
        exact hc t ht
      · obtain ⟨c, hc⟩ := block LS (s - F) (fun x e _ _ _ t ht => by
            have xw := ((memS x).1 (List.mem_of_getElem? e)).2
            rw [hor s hs, ite_eq_right cs] at ht
            rw [horizon, ite_eq_right (by omega : ¬x.2 ≤ m % p), ← hM]
            exact ht) (fun x e Js hl => by
          by_contra nc'
          have v := (memS x).1 (List.mem_of_getElem? e)
          refine none_varying LS (s - F) x e Js hl fun _ => ⟨v.1, ?_⟩
          simp only [φ, ite_eq_right (by omega : ¬x.2 ≤ m % p), uniq LS ndS _ _ e]
          omega)
        refine ⟨c, fun t ht => ?_⟩
        have := vals l s hs t ht
        rw [ite_eq_right cs, ite_eq_right cs] at this
        rw [this.1, this.2]
        exact hc t ht
    exact key
  have img : varying A B q = (varying D E p).image φ := by
    refine Subset.antisymm φsurj fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact (φdata x hx).1
  have transfer : ∀ {β : Type} [AddCommMonoid β] (G : Bool × (ℕ → ℤ × ℤ) → β),
      ∑ y ∈ varying A B q, G (slotData A B q y) = ∑ x ∈ varying D E p, G (slotData D E p x) := by
    intro β _ G
    rw [img, sum_image φinj]
    exact sum_congr rfl fun x hx => by rw [(φdata x hx).2]
  have ends : ∀ t ≤ M, bit A .X (q * t) = 1 ∧ bit B .X (q * t) = 1 ∧
      bit A .X (q * t + (F - 1)) = 0 ∧ bit B .X (q * t + (F - 1)) = 0 := by
    intro t ht
    have le := Nat.mul_le_mul_left q ht
    have r := bF .X t 0 F0 (by omega)
    have f := bF .X t (F - 1) (by omega) (by omega)
    have z : ∀ C : Diagram, padBit C p J LF .X t (F - 1) = 0 := fun C => by
      rw [padBit, ite_eq_right (show ¬F - 1 < J by omega),
        ite_eq_right (show ¬F - 1 < J + LF.length by omega)]
    have one : ∀ C : Diagram, padBit C p J LF .X t 0 = 1 := fun C => by
      rw [padBit, ite_eq_left (show 0 < J by omega)]
    rw [add_zero, one, one] at r
    rw [z, z] at f
    exact ⟨r.1, r.2, f.1, f.2⟩
  refine ⟨q, F, A, B, CE, dv, md, F0, Fq, newF, newS, ?_, ?_, ?_, LFlt, ends⟩
  · unfold listLength
    rw [dv, ← hm, ← hM]
    exact transfer fun d => lastAge M d.1 + 1
  · unfold sortFirst
    rw [dv, ← hm, ← hM]
    exact transfer fun d => ∑ i ∈ range (lastAge M d.1 + 1),
      (2 * (i : ℤ) + (if d.1 then 1 else 0) - (M : ℕ)) *
        ((2 * (d.2 i).1 - 1) + (2 * (d.2 i).2 - 1))
  · unfold sortSecond
    rw [dv, ← hm, ← hM]
    exact transfer fun d => (∑ i ∈ range (lastAge M d.1 + 1), (2 * (d.2 i).1 - 1)) ^ 2
      + (∑ i ∈ range (lastAge M d.1 + 1), (2 * (d.2 i).2 - 1)) ^ 2

/-- **The minimal counterexample in any order.**  Balanced padding keeps a minimal counterexample
minimal. -/
theorem IsMinimal.padded {N p q : ℕ} {D E A B : Diagram} (h : IsMinimal N D E p)
    (ce : Counterexample N A B q) (blocks : span A / q = span D / p)
    (len : listLength A B q = listLength D E p) (first : sortFirst A B q = sortFirst D E p)
    (second : sortSecond A B q = sortSecond D E p) : IsMinimal N A B q :=
  { ce with
    minBlocks := fun A' B' p' h' => blocks ▸ h.minBlocks A' B' p' h'
    minLength := fun A' B' p' h' e => len ▸ h.minLength A' B' p' h' (e.trans blocks)
    maxFirst := fun A' B' p' h' e1 e2 =>
      first ▸ h.maxFirst A' B' p' h' (e1.trans blocks) (e2.trans len)
    maxSecond := fun A' B' p' h' e1 e2 e3 =>
      second ▸ h.maxSecond A' B' p' h' (e1.trans blocks) (e2.trans len) (e3.trans first) }

/-! ### The reduction of `prop:exact-grid` -/

/-- The unproved part of `prop:exact-grid` follows if there is no minimal counterexample. -/
theorem exactGridLarge_of_minimal {N : ℕ}
    (h : OrientedBelow N → ∀ (A B : Diagram) (p : ℕ), ¬IsMinimal N A B p) :
    ExactGridLargeStatement N := by
  intro hN A B hA hB co hne hp hsize _ _
  by_contra nt
  have CE : Counterexample N A B (gridDivisor hA hB) :=
    { left := hA, right := hB, coequal := co, nonliteral := hne, divisor := rfl
      one_lt := hp, blocks := hsize, noTemplate := nt }
  obtain ⟨A', B', p', hm⟩ := exists_minimal_counterexample CE
  exact h hN A' B' p' hm

end SkewExistenceAyb.Grids
