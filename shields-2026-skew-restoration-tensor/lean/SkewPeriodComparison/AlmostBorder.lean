-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/AlmostBorder.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/AlmostBorder.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/AlmostBorder.lean (dependency closure of the cell admission)
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Almost-border rotation

Formalizes `shields-2026-skew-period-comparison.tex`, «Primitive least-common-multiple
comparison» (`sec:lcm`, `lem:almost-border`), abstractly on words of natural numbers.

A positive word `u 0, …, u (B - 1)` of total `σ` has boundary residues `S ⊆ ZMod σ`, the
prefix sums modulo `σ`.  The arithmetic core `period_of_rotation_invariant` proves that
`S - p ⊆ S` with `b p = a σ` and `gcd(a, b) = 1` forces `B = b c` and period `c` of `u`:
translation by `-p` generates translation by `σ / b` (`exists_div_eq_zsmul`), and counting the
boundaries below each multiple of `σ / b` reads off the consecutive gaps
(`period_of_add_invariant`).  The reduction `sub_mem_of_good_splices` derives `S - p ⊆ S` from
at least `R` good splices among `R + 1`, with `a > 2 b`, and `almost_border` combines the two.

The word with deleted junctions is given by its boundary positions, as hypotheses on them; only
the omitted span of a splice enters, not its atom inventory.  Not covered: the transfer of the
splice statement from diagrams, which the surrounding lemmas supply.

Sorry-free.
-/

namespace SkewPeriodComparison.AlmostBorder

open Finset

/-- The prefix sum `u 0 + ⋯ + u (j - 1)`: the position of the `j`-th boundary of the word. -/
def prefixSum (u : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, u i

theorem prefixSum_succ (u : ℕ → ℕ) (k : ℕ) : prefixSum u (k + 1) = prefixSum u k + u k := by
  unfold prefixSum; exact sum_range_succ u k

/-- A function increasing at every step below `N` is strictly increasing on `[0, N]`. -/
theorem lt_of_step_lt {f : ℕ → ℕ} {N : ℕ} (hf : ∀ k < N, f k < f (k + 1)) {j k : ℕ}
    (hjk : j < k) (hk : k ≤ N) : f j < f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h1 := hf k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h | h
    · have := ih h (by omega); omega
    · subst h; exact h1

theorem lt_iff_of_step_lt {f : ℕ → ℕ} {N : ℕ} (hf : ∀ k < N, f k < f (k + 1)) {j k : ℕ}
    (hj : j ≤ N) (hk : k ≤ N) : f j < f k ↔ j < k := by
  refine ⟨fun h => ?_, fun h => lt_of_step_lt hf h hk⟩
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h' | rfl
  · exact absurd (lt_of_step_lt hf h' hj) (not_lt.2 h.le)
  · exact lt_irrefl _ h

theorem le_iff_of_step_lt {f : ℕ → ℕ} {N : ℕ} (hf : ∀ k < N, f k < f (k + 1)) {j k : ℕ}
    (hj : j ≤ N) (hk : k ≤ N) : f j ≤ f k ↔ j ≤ k := by
  rw [← not_lt, ← not_lt, lt_iff_of_step_lt hf hk hj]

/-- The boundary residues of a word `u 0, …, u (B - 1)` of total `σ`: its `B` boundary positions
modulo `σ`. -/
def boundaryResidues (u : ℕ → ℕ) (B σ : ℕ) : Finset (ZMod σ) :=
  (range B).image fun j => ((prefixSum u j : ℕ) : ZMod σ)

/-- A finite set stable under subtracting `p` is stable under every integer multiple of `p`. -/
theorem add_zsmul_mem_of_sub_mem {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G)
    (p : G) (h : ∀ x ∈ S, x - p ∈ S) : ∀ n : ℤ, ∀ x ∈ S, x + n • p ∈ S := by
  have hadd : ∀ x ∈ S, x + p ∈ S := by
    have himg : S.image (fun x => x - p) = S :=
      eq_of_subset_of_card_le
        (fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact h x hx)
        (card_image_of_injective _ sub_left_injective).ge
    intro x hx
    rw [← himg] at hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
    rw [← hyx, sub_add_cancel]
    exact hy
  intro n
  induction n using Int.induction_on with
  | zero => intro x hx; simpa using hx
  | succ i ih =>
    intro x hx
    rw [add_zsmul, one_zsmul, ← add_assoc]
    exact hadd _ (ih x hx)
  | pred i ih =>
    intro x hx
    convert h _ (ih x hx) using 1
    rw [sub_zsmul, one_zsmul]
    abel

/-- **The rotation generates `σ / b`.**  If `b p = a σ` with `gcd(a, b) = 1`, then `σ = b d`,
and translation by `d = σ / b` is an integer multiple of translation by `p` modulo `σ`. -/
theorem exists_div_eq_zsmul {σ a b p : ℕ} [NeZero σ] (hab : Nat.Coprime a b)
    (hp : b * p = a * σ) :
    ∃ d, σ = b * d ∧ p = a * d ∧ (d : ZMod σ) = Nat.gcdA a b • (p : ZMod σ) := by
  obtain ⟨d, hd⟩ : b ∣ σ := hab.symm.dvd_of_dvd_mul_left ⟨p, hp.symm⟩
  have hσ0 : σ ≠ 0 := NeZero.ne σ
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; exact hσ0 (by simpa using hd))
  have hpd : p = a * d := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [hp, hd]; ring
  refine ⟨d, hd, hpd, ?_⟩
  have hbez : ((Nat.gcd a b : ℕ) : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at hbez
  have hz : (b : ZMod σ) * d = 0 := by
    have := ZMod.natCast_self σ
    rw [hd] at this ⊢
    exact_mod_cast this
  have hint : ((d : ℤ) : ZMod σ) =
      (((a * d : ℕ) : ℤ) * Nat.gcdA a b + ((b * d : ℕ) : ℤ) * Nat.gcdB a b : ℤ) := by
    congr 1; push_cast; linear_combination (d : ℤ) * hbez
  push_cast at hint
  rw [zsmul_eq_mul, hpd]
  push_cast
  linear_combination hint + (Nat.gcdB a b : ZMod σ) * hz

/-- **Consecutive gaps of a translation-stable boundary set.**  Let `u` be a positive word of
length `B` and total `σ = b d`.  If its boundary residues are stable under translation by `±d`
modulo `σ`, then `B = b c` and the word has period `c` (linearly; with `B = b c` this is the
cyclic period `B / b`). -/
theorem period_of_add_invariant (u : ℕ → ℕ) {B σ b d : ℕ} [NeZero σ]
    (hu : ∀ i < B, 0 < u i) (hσ : prefixSum u B = σ) (hbd : σ = b * d)
    (hadd : ∀ x ∈ boundaryResidues u B σ, x + (d : ZMod σ) ∈ boundaryResidues u B σ)
    (hsub : ∀ x ∈ boundaryResidues u B σ, x - (d : ZMod σ) ∈ boundaryResidues u B σ) :
    ∃ c, B = b * c ∧ ∀ j, j + c < B → u (j + c) = u j := by
  classical
  set P := prefixSum u with hPdef
  have hσ0 : σ ≠ 0 := NeZero.ne σ
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hσ0 (by simpa using hbd))
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; exact hσ0 (by simpa using hbd))
  have hdσ : d ≤ σ := hbd ▸ Nat.le_mul_of_pos_left d hb
  have hsucc : ∀ k, P (k + 1) = P k + u k := prefixSum_succ u
  have hP0 : P 0 = 0 := by simp [hPdef, prefixSum]
  have hstep : ∀ k < B, P k < P (k + 1) := fun k hk => by
    rw [hsucc]; have := hu k hk; omega
  have hlt : ∀ j k, j < k → k ≤ B → P j < P k := fun j k h hk => lt_of_step_lt hstep h hk
  have hle : ∀ j k, j ≤ k → k ≤ B → P j ≤ P k := fun j k h hk =>
    (le_iff_of_step_lt hstep (h.trans hk) hk).2 h
  have hB : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; exact hσ0 (by rw [← hσ, hP0]))
  set S := boundaryResidues u B σ with hSdef
  set T : Finset ℕ := (range B).image P with hTdef
  have hTlt : ∀ y ∈ T, y < σ := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    exact hσ ▸ hlt j B (mem_range.1 hj) le_rfl
  have hTS : ∀ y ∈ T, (y : ZMod σ) ∈ S := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    exact mem_image_of_mem (fun j => ((P j : ℕ) : ZMod σ)) hj
  have hmemT : ∀ y, y < σ → (y : ZMod σ) ∈ S → y ∈ T := by
    intro y hy hyS
    obtain ⟨j, hj, hjy⟩ := mem_image.1 hyS
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hjy
    rw [Nat.mod_eq_of_lt (hσ ▸ hlt j B (mem_range.1 hj) le_rfl), Nat.mod_eq_of_lt hy] at h
    exact mem_image.2 ⟨j, hj, h⟩
  have hTadd : ∀ y ∈ T, y + d < σ → y + d ∈ T := by
    intro y hy h
    apply hmemT _ h
    push_cast
    exact hadd _ (hTS y hy)
  have hTsub : ∀ y ∈ T, d ≤ y → y - d ∈ T := by
    intro y hy h
    have := hTlt y hy
    apply hmemT _ (by omega)
    rw [Nat.cast_sub h]
    exact hsub _ (hTS y hy)
  -- `N x` counts the boundaries below `x`.
  set N : ℕ → ℕ := fun x => #(T.filter (· < x)) with hNdef
  have hinj : ∀ i j, i ≤ B → j ≤ B → P i = P j → i = j := by
    intro i j hi hj hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hlt i j h hj).ne
    · exact h
    · exact absurd hij (hlt j i h hi).ne'
  have hN : ∀ k ≤ B, N (P k) = k := by
    intro k hk
    have he : T.filter (· < P k) = (range k).image P := by
      ext y
      simp only [hTdef, mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hjk⟩
        refine ⟨j, ?_, rfl⟩
        by_contra hc
        exact absurd (hle k j (by omega) hj.le) (not_le.2 hjk)
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, by omega, rfl⟩, hlt j k hj hk⟩
    simp only [hNdef]
    rw [he, card_image_of_injOn, card_range]
    intro i hi j hj hij
    exact hinj i j (by simp at hi; omega) (by simp at hj; omega) hij
  have hF3 : ∀ x, x + d ≤ σ → N (x + d) = N d + N x := by
    intro x hx
    have he : T.filter (· < x + d) = T.filter (· < d) ∪ (T.filter (· < x)).image (· + d) := by
      ext y
      simp only [mem_filter, mem_union, mem_image]
      constructor
      · rintro ⟨hy, hyx⟩
        by_cases hyd : y < d
        · exact Or.inl ⟨hy, hyd⟩
        · exact Or.inr ⟨y - d, ⟨hTsub y hy (by omega), by omega⟩, by omega⟩
      · rintro (⟨hy, hyd⟩ | ⟨z, ⟨hz, hzx⟩, rfl⟩)
        · exact ⟨hy, by omega⟩
        · exact ⟨hTadd z hz (by omega), by omega⟩
    have hdisj : Disjoint (T.filter (· < d)) ((T.filter (· < x)).image (· + d)) := by
      rw [disjoint_left]
      intro y h1 h2
      obtain ⟨z, -, rfl⟩ := mem_image.1 h2
      have := (mem_filter.1 h1).2
      omega
    simp only [hNdef]
    rw [he, card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective d)]
  have hNσ : N σ = B := by rw [← hσ]; exact hN B le_rfl
  have hmul : ∀ k ≤ b, N (k * d) = k * N d := by
    intro k hk
    induction k with
    | zero => simp [hNdef]
    | succ k ih =>
      have hle' : k * d + d ≤ σ := by
        rw [hbd, ← Nat.succ_mul]; exact Nat.mul_le_mul_right d hk
      rw [Nat.succ_mul, hF3 _ hle', ih (by omega)]
      ring
  set c := N d with hcdef
  have hBc : B = b * c := by rw [← hNσ, hbd]; exact hmul b le_rfl
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro h; rw [h] at hBc; omega)
  have h0S : (0 : ZMod σ) ∈ S := by
    have := hTS 0 (mem_image.2 ⟨0, mem_range.2 hB, hP0⟩)
    simpa using this
  have hσd : σ - d ∈ T := by
    apply hmemT _ (by omega)
    rw [Nat.cast_sub hdσ, ZMod.natCast_self]
    exact hsub 0 h0S
  have hPBc : P (B - c) = σ - d := by
    obtain ⟨k, hk, hkP⟩ := mem_image.1 hσd
    have h1 := hN k (mem_range.1 hk).le
    have h2 := hF3 (σ - d) (by omega)
    rw [Nat.sub_add_cancel hdσ, hNσ, ← hkP, h1] at h2
    rw [← hkP]
    congr 1
    omega
  have hshift : ∀ j, j + c ≤ B → P (j + c) = P j + d := by
    intro j hj
    have hPj : P j + d ≤ σ := by
      have := hle j (B - c) (by omega) (by omega)
      omega
    obtain ⟨k, hkB, hk⟩ : ∃ k ≤ B, P k = P j + d := by
      rcases hPj.lt_or_eq with h | h
      · obtain ⟨k, hk, hkP⟩ :=
          mem_image.1 (hTadd (P j) (mem_image_of_mem _ (mem_range.2 (by omega))) h)
        exact ⟨k, (mem_range.1 hk).le, hkP⟩
      · exact ⟨B, le_rfl, by rw [hσ, h]⟩
    have h1 := hN k hkB
    rw [hk, hF3 _ hPj, hN j (by omega)] at h1
    rw [← hk]
    congr 1
    omega
  refine ⟨c, hBc, fun j hj => ?_⟩
  have h1 := hshift j (by omega)
  have h2 := hshift (j + 1) (by omega)
  rw [show j + 1 + c = (j + c) + 1 by ring, hsucc, hsucc, h1] at h2
  omega

/-- **The arithmetic core of `lem:almost-border`.**  Let `u` be a positive word of length `B`
and total `σ`, and let `b p = a σ` with `gcd(a, b) = 1`.  If the boundary residues `S` satisfy
`S - p ⊆ S` (equivalently `S - p = S`), then translation by `σ / b` preserves `S`,
`B = b c`, and the word has period `c = B / b`. -/
theorem period_of_rotation_invariant (u : ℕ → ℕ) {B σ a b p : ℕ} [NeZero σ]
    (hu : ∀ i < B, 0 < u i) (hσ : prefixSum u B = σ)
    (hab : Nat.Coprime a b) (hp : b * p = a * σ)
    (hS : ∀ x ∈ boundaryResidues u B σ, x - (p : ZMod σ) ∈ boundaryResidues u B σ) :
    ∃ c, B = b * c ∧ ∀ j, j + c < B → u (j + c) = u j := by
  classical
  obtain ⟨d, hbd, -, hdp⟩ := exists_div_eq_zsmul hab hp
  have hinv := add_zsmul_mem_of_sub_mem _ _ hS
  refine period_of_add_invariant u hu hσ hbd (fun x hx => ?_) (fun x hx => ?_)
  · have := hinv (Nat.gcdA a b) x hx
    rwa [← hdp] at this
  · have := hinv (-Nat.gcdA a b) x hx
    rwa [neg_zsmul, ← hdp, ← sub_eq_add_neg] at this

/-- Among `R + 1` indices, a set of size at least `R` missing `i` contains every other index. -/
theorem mem_of_card_ge {G : Finset ℕ} {R i j : ℕ} (hG : G ⊆ range (R + 1)) (hcard : R ≤ #G)
    (hi : i ∉ G) (hiR : i ≤ R) (hj : j ≤ R) (hji : j ≠ i) : j ∈ G := by
  have hsub : G ⊆ (range (R + 1)).erase i :=
    fun x hx => mem_erase.2 ⟨fun h => hi (h ▸ hx), hG hx⟩
  have he : G = (range (R + 1)).erase i := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_erase_of_mem (mem_range.2 (by omega)), card_range]
    omega
  rw [he]
  exact mem_erase.2 ⟨hji, mem_range.2 (by omega)⟩

/-- **The three-case reduction of `lem:almost-border` to `S - p = S`.**

The word is modeled by its boundary positions `W 0 < W 1 < ⋯ < W n`, from `W 0 = 0` to
`W n = a σ`, the atoms being the gaps.  Being obtained from `a` copies of `u` by deleting some
copy-junction boundaries means: every boundary lies in a residue of `S`, and every position
`x ≤ a σ` of nonzero residue in `S` is a boundary (`hWS`, `hWall`); only residue-zero positions,
the junctions, may be missing.  The splice `i ≤ R` omits the first `i` and the last `R - i`
atoms; it is *good* when its omitted span `W i + (a σ - W (n - R + i))` is `p = a σ / b`.  The
statement fixes this reading of "one inventory of span `a σ / b`": only the omitted span is used.

**Differs from the paper's route.**  No panel words are compared.  A good splice `i` translates
the prefix boundary `W i` to the suffix boundary `W (n - R + i) = W i + (a σ - p)`.  If both end
splices are good, the prefix reaches `p > 2 σ`, so each nonzero residue occurs at two prefix
boundaries and survives one exception; if one end splice is exceptional, the other side still
covers a full period.  This replaces the fiber count of the interior case. -/
theorem sub_mem_of_good_splices (u : ℕ → ℕ) {B σ a b p n R : ℕ} [NeZero σ] (W : ℕ → ℕ)
    (hB : 2 ≤ B) (hu : ∀ i < B, 0 < u i) (hσ : prefixSum u B = σ)
    (hab2 : 2 * b < a) (hp : b * p = a * σ)
    (hW : ∀ k < n, W k < W (k + 1)) (hW0 : W 0 = 0) (hWn : W n = a * σ)
    (hWS : ∀ i ≤ n, (W i : ZMod σ) ∈ boundaryResidues u B σ)
    (hWall : ∀ x ≤ a * σ, (x : ZMod σ) ∈ boundaryResidues u B σ → (x : ZMod σ) ≠ 0 →
      ∃ i ≤ n, W i = x)
    (hR : 1 ≤ R) (hRn : R ≤ n)
    (hgood : R ≤ #((range (R + 1)).filter fun i => W i + (a * σ - W (n - R + i)) = p)) :
    ∀ x ∈ boundaryResidues u B σ, x - (p : ZMod σ) ∈ boundaryResidues u B σ := by
  classical
  set S := boundaryResidues u B σ with hSdef
  set G := (range (R + 1)).filter fun i => W i + (a * σ - W (n - R + i)) = p with hGdef
  have hσ0 : σ ≠ 0 := NeZero.ne σ
  have hσpos : 0 < σ := Nat.pos_of_ne_zero hσ0
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exfalso
      subst h
      rw [zero_mul] at hp
      rcases Nat.mul_eq_zero.1 hp.symm with h | h <;> omega
    · exact h
  have hp2 : 2 * σ < p := by
    have : b * (2 * σ) < b * p := by
      rw [hp]
      calc b * (2 * σ) = (2 * b) * σ := by ring
        _ < a * σ := Nat.mul_lt_mul_of_pos_right hab2 hσpos
    exact Nat.lt_of_mul_lt_mul_left this
  have hpa : p ≤ a * σ := by rw [← hp]; exact Nat.le_mul_of_pos_left p hb
  set q := a * σ - p with hqdef
  have hqp : (q : ZMod σ) = -(p : ZMod σ) := by
    have h1 : ((q + p : ℕ) : ZMod σ) = 0 := by
      rw [show q + p = a * σ by omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    push_cast at h1
    linear_combination h1
  have hWle : ∀ i j, i ≤ n → j ≤ n → (W i ≤ W j ↔ i ≤ j) :=
    fun i j hi hj => le_iff_of_step_lt hW hi hj
  have hWa : ∀ i ≤ n, W i ≤ a * σ := fun i hi => hWn ▸ (hWle i n hi le_rfl).2 hi
  have htrans : ∀ i ∈ G, W (n - R + i) = W i + q := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    have := hWa (n - R + i) (by have := mem_range.1 hi1; omega)
    omega
  have hPstep : ∀ k < B, prefixSum u k < prefixSum u (k + 1) := fun k hk => by
    rw [prefixSum_succ]; have := hu k hk; omega
  have hP0 : prefixSum u 0 = 0 := by simp [prefixSum]
  have hPpos : ∀ j, 1 ≤ j → j ≤ B → 0 < prefixSum u j := fun j hj hjB =>
    hP0 ▸ lt_of_step_lt hPstep (by omega) hjB
  have hPlt : ∀ j < B, prefixSum u j < σ := fun j hj => hσ ▸ lt_of_step_lt hPstep hj le_rfl
  have hmemS : ∀ j < B, ((prefixSum u j : ℕ) : ZMod σ) ∈ S := fun j hj =>
    mem_image_of_mem (fun j => ((prefixSum u j : ℕ) : ZMod σ)) (mem_range.2 hj)
  have hshiftres : ∀ k x : ℕ, ((k * σ + x : ℕ) : ZMod σ) = (x : ZMod σ) := by
    intro k x; push_cast; rw [ZMod.natCast_self]; ring
  have hne : ∀ j, 1 ≤ j → j < B → ((prefixSum u j : ℕ) : ZMod σ) ≠ 0 := by
    intro j h1 h2 h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.eq_zero_of_dvd_of_lt h (hPlt j h2)
    have := hPpos j h1 h2.le
    omega
  have hpos : ∀ k j, 1 ≤ j → j < B → k * σ + prefixSum u j ≤ a * σ →
      ∃ i ≤ n, W i = k * σ + prefixSum u j := by
    intro k j h1 h2 h3
    apply hWall _ h3 <;> rw [hshiftres]
    · exact hmemS j h2
    · exact hne j h1 h2
  have hSform : ∀ r ∈ S, r = 0 ∨ ∃ j, 1 ≤ j ∧ j < B ∧ r = ((prefixSum u j : ℕ) : ZMod σ) := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
    rcases Nat.eq_zero_or_pos j with h | h
    · left; subst h; simp [hP0]
    · right; exact ⟨j, h, mem_range.1 hj, rfl⟩
  have hGsub : G ⊆ range (R + 1) := filter_subset _ _
  have hGn : ∀ i ∈ G, i ≤ R := fun i hi => by have := mem_range.1 (hGsub hi); omega
  have hcover : (∀ r ∈ S, ∃ i ∈ G, (W i : ZMod σ) = r) ∨
      (∀ r ∈ S, ∃ i ∈ G, (W (n - R + i) : ZMod σ) = r) := by
    by_cases h0 : 0 ∈ G
    · left
      by_cases hRG : R ∈ G
      · -- both end splices good: the prefix reaches `p > 2 σ`
        have hWR : W R = p := by
          have := (mem_filter.1 hRG).2
          rw [show n - R + R = n by omega, hWn, Nat.sub_self, add_zero] at this
          exact this
        intro r hr
        rcases hSform r hr with rfl | ⟨j, hj1, hjB, rfl⟩
        · exact ⟨0, h0, by simp [hW0]⟩
        · have hPj := hPlt j hjB
          obtain ⟨i1, hi1n, hi1⟩ := hpos 0 j hj1 hjB (by omega)
          obtain ⟨i2, hi2n, hi2⟩ := hpos 1 j hj1 hjB (by omega)
          have hi1R : i1 ≤ R := (hWle i1 R hi1n hRn).1 (by rw [hi1, hWR]; omega)
          have hi2R : i2 ≤ R := (hWle i2 R hi2n hRn).1 (by rw [hi2, hWR]; omega)
          by_cases hG1 : i1 ∈ G
          · exact ⟨i1, hG1, by rw [hi1, hshiftres]⟩
          · have hne12 : i2 ≠ i1 := by rintro rfl; rw [hi1] at hi2; omega
            exact ⟨i2, mem_of_card_ge hGsub hgood hG1 hi1R hi2R hne12, by rw [hi2, hshiftres]⟩
      · -- exceptional last splice: the trimmed prefix still exceeds `σ`
        have hall : ∀ i < R, i ∈ G := fun i hi =>
          mem_of_card_ge hGsub hgood hRG le_rfl hi.le hi.ne
        have hPB := hPlt (B - 1) (by omega)
        have hPB0 := hPpos (B - 1) (by omega) (by omega)
        have hsm := Nat.sub_one_mul a σ
        obtain ⟨k, hkn, hk⟩ := hpos (a - 1) (B - 1) (by omega) (by omega) (by omega)
        have hkn' : k ≤ n - 1 := by
          rcases hkn.lt_or_eq with h | rfl
          · omega
          · rw [hWn] at hk; omega
        have hWn1 : W k ≤ W (n - 1) := (hWle k (n - 1) hkn (by omega)).2 hkn'
        have hgR1 := (mem_filter.1 (hall (R - 1) (by omega))).2
        rw [show n - R + (R - 1) = n - 1 by omega] at hgR1
        have hWa1 := hWa (n - 1) (by omega)
        intro r hr
        rcases hSform r hr with rfl | ⟨j, hj1, hjB, rfl⟩
        · exact ⟨0, h0, by simp [hW0]⟩
        · have hPj := hPlt j hjB
          obtain ⟨i, hin, hi⟩ := hpos 0 j hj1 hjB (by omega)
          have hiR : i ≤ R - 1 := (hWle i (R - 1) hin (by omega)).1 (by rw [hi]; omega)
          exact ⟨i, hall i (by omega), by rw [hi, hshiftres]⟩
    · -- exceptional first splice: the trimmed suffix still exceeds `σ`
      right
      have hall : ∀ i, 1 ≤ i → i ≤ R → i ∈ G := fun i h1 h2 =>
        mem_of_card_ge hGsub hgood h0 (by omega) h2 (by omega)
      have hP1 := hPlt 1 (by omega)
      have hP10 := hPpos 1 le_rfl (by omega)
      obtain ⟨k, hkn, hk⟩ := hpos 0 1 le_rfl (by omega) (by omega)
      have hk1 : 1 ≤ k := by
        by_contra hc
        rw [show k = 0 by omega, hW0] at hk
        omega
      have hW1 : W 1 ≤ W k := (hWle 1 k (by omega) hkn).2 hk1
      have ht1 := htrans 1 (hall 1 le_rfl hR)
      have hsm := Nat.sub_one_mul a σ
      intro r hr
      rcases hSform r hr with rfl | ⟨j, hj1, hjB, rfl⟩
      · refine ⟨R, hall R hR le_rfl, ?_⟩
        rw [show n - R + R = n by omega, hWn]
        push_cast
        rw [ZMod.natCast_self, mul_zero]
      · have hPj := hPlt j hjB
        have hPj0 := hPpos j hj1 hjB.le
        obtain ⟨i, hin, hi⟩ := hpos (a - 1) j hj1 hjB (by omega)
        have hlow : n - R + 1 ≤ i := (hWle (n - R + 1) i (by omega) hin).1 (by rw [hi]; omega)
        refine ⟨i - (n - R), hall _ (by omega) (by omega), ?_⟩
        rw [show n - R + (i - (n - R)) = i by omega, hi, hshiftres]
  rcases hcover with hc | hc
  · intro x hx
    obtain ⟨i, hiG, hix⟩ := hc x hx
    have := hWS (n - R + i) (by have := hGn i hiG; omega)
    rw [htrans i hiG] at this
    push_cast at this
    rwa [hqp, hix, ← sub_eq_add_neg] at this
  · have hadd : ∀ x ∈ S, x - (-(p : ZMod σ)) ∈ S := by
      intro x hx
      obtain ⟨i, hiG, hix⟩ := hc x hx
      have hiS := hWS i (by have := hGn i hiG; omega)
      have he : x - (-(p : ZMod σ)) = (W i : ZMod σ) := by
        rw [← hix, htrans i hiG]
        push_cast
        rw [hqp]
        ring
      rw [he]
      exact hiS
    intro x hx
    have := add_zsmul_mem_of_sub_mem S _ hadd 1 x hx
    rwa [one_zsmul, ← sub_eq_add_neg] at this

/-- **`lem:almost-border`.**  Let the word with boundaries `W 0 < ⋯ < W n` be obtained from
`a` copies of the positive word `u` of length `B ≥ 2` and total `σ` by deleting some
copy-junction boundaries (in the sense of `sub_mem_of_good_splices`), with `a > 2 b` and
`gcd(a, b) = 1`.  If at least `R` of the `R + 1` prefix/suffix splices omitting `R` atoms omit
span `p = a σ / b`, then `B = b c` and `u` has period `c = B / b`.  The hypothesis `b ≥ 2` of the
paper is not needed. -/
theorem almost_border (u : ℕ → ℕ) {B σ a b p n R : ℕ} [NeZero σ] (W : ℕ → ℕ)
    (hB : 2 ≤ B) (hu : ∀ i < B, 0 < u i) (hσ : prefixSum u B = σ)
    (hab2 : 2 * b < a) (hab : Nat.Coprime a b) (hp : b * p = a * σ)
    (hW : ∀ k < n, W k < W (k + 1)) (hW0 : W 0 = 0) (hWn : W n = a * σ)
    (hWS : ∀ i ≤ n, (W i : ZMod σ) ∈ boundaryResidues u B σ)
    (hWall : ∀ x ≤ a * σ, (x : ZMod σ) ∈ boundaryResidues u B σ → (x : ZMod σ) ≠ 0 →
      ∃ i ≤ n, W i = x)
    (hR : 1 ≤ R) (hRn : R ≤ n)
    (hgood : R ≤ #((range (R + 1)).filter fun i => W i + (a * σ - W (n - R + i)) = p)) :
    ∃ c, B = b * c ∧ ∀ j, j + c < B → u (j + c) = u j :=
  period_of_rotation_invariant u hu hσ hab hp
    (sub_mem_of_good_splices u W hB hu hσ hab2 hp hW hW0 hWn hWS hWall hR hRn hgood)

end SkewPeriodComparison.AlmostBorder
