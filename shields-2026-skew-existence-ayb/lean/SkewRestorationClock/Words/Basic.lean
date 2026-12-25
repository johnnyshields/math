/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/Basic.lean (the cited two-slot proposition)
import SkewGluing.Diagram

/-!
# Closed boundary words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`) and the definitions at the end of the first paragraph of `sec:intro`.

For a connected skew diagram `B` of span `m` the closed words are the binary sequences
`Y(k) = a_{k-1} - a_k`, `X(k) = b_{k-1} - b_k` on the internal steps `1 ≤ k < m`, completed by
`(Y, X) = (1, 0)` at `0` and `(0, 1)` at `m`; here `[a_k, b_k]` is the row interval of the
`k`-th diagonal (`lowEnd`, `highEnd`).  The height `H(k) = ∑_{i ≤ k} (Y i - X i)` equals
`b_k - a_k + 1` for `k < m` and vanishes at `m`.

* `ClosedWord N X Y` is the abstract notion: caps at `0` and `N`, binary internal bits, heights
  positive before `N` and zero at `N`.
* `closedWord_wordX_wordY`: the closed words of a connected skew diagram form one.
* `exists_connectedSkew_of_closedWord`: conversely every closed word comes from a connected
  skew diagram, unique up to translation.
* `Label`, `support`, `Varies`, `variesSet`: the two word labels, the two support labels
  `(Y, 1 - X)`, and the labeled residues modulo `p` that vary.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

/-! ## Heights of a pair of words -/

/-- The height `H(k) = ∑_{i=0}^{k} (Y(i) - X(i))` of a pair of words. -/
def wordHeight (X Y : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ Finset.range (k + 1), (Y i - X i)

theorem wordHeight_zero (X Y : ℕ → ℤ) : wordHeight X Y 0 = Y 0 - X 0 := by
  simp [wordHeight]

theorem wordHeight_succ (X Y : ℕ → ℤ) (k : ℕ) :
    wordHeight X Y (k + 1) = wordHeight X Y k + (Y (k + 1) - X (k + 1)) := by
  simp [wordHeight, Finset.sum_range_succ _ (k + 1)]

/-- The height of a pair of words with caps `(Y, X) = (1, 0)` at `0` is the height word `1 + ∑
(Y - X)` of `SkewGluing.heightWord`. -/
theorem wordHeight_eq_heightWord {X Y : ℕ → ℤ} (hY : Y 0 = 1) (hX : X 0 = 0) (k : ℕ) :
    wordHeight X Y k = heightWord Y X k := by
  induction k with
  | zero => simp [wordHeight_zero, heightWord, hY, hX]
  | succ k ih => rw [wordHeight_succ, heightWord_succ, ih]

/-- The sum of `Y - X` over the window `a + 1, …, a + L` is a difference of heights. -/
theorem sum_window (X Y : ℕ → ℤ) (a L : ℕ) :
    ∑ i ∈ Finset.range L, (Y (a + 1 + i) - X (a + 1 + i)) =
      wordHeight X Y (a + L) - wordHeight X Y a := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, show a + (L + 1) = (a + L) + 1 by ring, wordHeight_succ]
    have : a + 1 + L = a + L + 1 := by ring
    rw [this]; ring

/-! ## The abstract closed word -/

/-- A closed word of span `N`: binary words `X`, `Y` with caps `(Y, X) = (1, 0)` at `0` and
`(0, 1)` at `N`, binary internal bits, and heights positive before `N` and zero at `N`. -/
structure ClosedWord (N : ℕ) (X Y : ℕ → ℤ) : Prop where
  /-- The span is positive. -/
  pos : 0 < N
  /-- The cap at `0`. -/
  cap_zero : Y 0 = 1 ∧ X 0 = 0
  /-- The cap at the span. -/
  cap_span : Y N = 0 ∧ X N = 1
  /-- The internal bits are binary. -/
  binary : ∀ k, 1 ≤ k → k < N → (X k = 0 ∨ X k = 1) ∧ (Y k = 0 ∨ Y k = 1)
  /-- The heights are positive before the span. -/
  height_pos : ∀ k, k < N → 0 < wordHeight X Y k
  /-- The height at the span is zero. -/
  height_span : wordHeight X Y N = 0

namespace ClosedWord

variable {N : ℕ} {X Y : ℕ → ℤ}

/-- All bits at positions `0 ≤ k ≤ N` are binary (the caps included). -/
theorem binary_le (h : ClosedWord N X Y) {k : ℕ} (hk : k ≤ N) :
    (X k = 0 ∨ X k = 1) ∧ (Y k = 0 ∨ Y k = 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [h.cap_zero.1, h.cap_zero.2]; simp
  rcases hk.lt_or_eq with hlt | rfl
  · exact h.binary k hk0 hlt
  · rw [h.cap_span.1, h.cap_span.2]; simp

/-- The last height before the span is one, the first height is one. -/
theorem height_pred (h : ClosedWord N X Y) : wordHeight X Y (N - 1) = 1 := by
  have h1 := h.height_span
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := h.pos; omega⟩
  rw [wordHeight_succ, h.cap_span.1, h.cap_span.2] at h1
  simp only [Nat.add_sub_cancel]
  linarith

theorem height_first (h : ClosedWord N X Y) : wordHeight X Y 0 = 1 := by
  rw [wordHeight_zero, h.cap_zero.1, h.cap_zero.2]; norm_num

/-- A closed word is admissible bit data in the sense of `SkewGluing.IsBitData`, with
`A = Y`, `B = X`. -/
theorem isBitData (h : ClosedWord N X Y) : IsBitData N Y X := by
  refine ⟨h.pos, ?_, ?_, ?_⟩
  · intro k hk1 hk
    exact (h.binary k hk1 hk).symm
  · intro k hk
    rw [← wordHeight_eq_heightWord h.cap_zero.1 h.cap_zero.2]
    exact h.height_pos k hk
  · rw [← wordHeight_eq_heightWord h.cap_zero.1 h.cap_zero.2]
    exact h.height_pred

end ClosedWord

/-! ## The closed words of a diagram -/

/-- The first row `a_k` of the `k`-th diagonal of `B`, counted from the least content. -/
def lowEnd (B : Diagram) (k : ℕ) : ℤ := diagLo B (minContent B + k)

/-- The last row `b_k` of the `k`-th diagonal of `B`, counted from the least content. -/
def highEnd (B : Diagram) (k : ℕ) : ℤ := diagHi B (minContent B + k)

/-- The word `Y` of `B`: `Y(k) = a_{k-1} - a_k` on `1 ≤ k < m`, `Y(0) = 1`, `Y(m) = 0`
(and `0` beyond the span). -/
def wordY (B : Diagram) (k : ℕ) : ℤ :=
  if k = 0 then 1 else if k < span B then bitA B (minContent B + k) else 0

/-- The word `X` of `B`: `X(k) = b_{k-1} - b_k` on `1 ≤ k < m`, `X(0) = 0`, `X(m) = 1`
(and `0` beyond the span). -/
def wordX (B : Diagram) (k : ℕ) : ℤ :=
  if k = 0 then 0 else if k < span B then bitB B (minContent B + k) else
    if k = span B then 1 else 0

/-- The height `H_B(k)` of the closed words of `B`. -/
noncomputable def heightB (B : Diagram) (k : ℕ) : ℤ := wordHeight (wordX B) (wordY B) k

section Diagram

variable {B : Diagram}

theorem wordY_zero (B : Diagram) : wordY B 0 = 1 := by simp [wordY]
theorem wordX_zero (B : Diagram) : wordX B 0 = 0 := by simp [wordX]

theorem wordY_internal {k : ℕ} (h1 : 1 ≤ k) (h2 : k < span B) :
    wordY B k = bitA B (minContent B + k) := by
  simp [wordY, show k ≠ 0 by omega, h2]

theorem wordX_internal {k : ℕ} (h1 : 1 ≤ k) (h2 : k < span B) :
    wordX B k = bitB B (minContent B + k) := by
  simp [wordX, show k ≠ 0 by omega, h2]

theorem wordY_span (h : IsConnectedSkew B) : wordY B (span B) = 0 := by
  have : 0 < span B := by
    have := span_eq_of_isConnectedSkew h
    have h' := isConnectedSkew_iff_diagonal.mp h
    have := minContent_le (maxContent_mem h'.1)
    omega
  simp [wordY, show span B ≠ 0 by omega]

theorem wordX_span (h : IsConnectedSkew B) : wordX B (span B) = 1 := by
  have : 0 < span B := by
    have := span_eq_of_isConnectedSkew h
    have h' := isConnectedSkew_iff_diagonal.mp h
    have := minContent_le (maxContent_mem h'.1)
    omega
  simp [wordX, show span B ≠ 0 by omega]

/-- `Y(k+1) = a_k - a_{k+1}` on the internal steps. -/
theorem wordY_succ_eq {k : ℕ} (hk : k + 1 < span B) :
    wordY B (k + 1) = lowEnd B k - lowEnd B (k + 1) := by
  rw [wordY_internal (by omega) hk]
  simp only [bitA, lowEnd]
  push_cast
  ring_nf

/-- `X(k+1) = b_k - b_{k+1}` on the internal steps. -/
theorem wordX_succ_eq {k : ℕ} (hk : k + 1 < span B) :
    wordX B (k + 1) = highEnd B k - highEnd B (k + 1) := by
  rw [wordX_internal (by omega) hk]
  simp only [bitB, highEnd]
  push_cast
  ring_nf

theorem span_pos (h : IsConnectedSkew B) : 0 < span B := by
  have := span_eq_of_isConnectedSkew h
  have h' := isConnectedSkew_iff_diagonal.mp h
  have := minContent_le (maxContent_mem h'.1)
  omega

/-- The diagonal of least content is a single cell: `a_0 = b_0`. -/
theorem lowEnd_zero_eq_highEnd_zero (h : IsConnectedSkew B) : lowEnd B 0 = highEnd B 0 := by
  have h' := isConnectedSkew_iff_diagonal.mp h
  have hc0 := minContent_mem h'.1
  have := h'.2.2.2.2 _ hc0 (Or.inl (fun hm => by have := minContent_le hm; omega))
  simpa [lowEnd, highEnd] using this

/-- `H_B(k) = b_k - a_k + 1` for `0 ≤ k < m` (`eq` of `sec:words`). -/
theorem heightB_eq (h : IsConnectedSkew B) {k : ℕ} (hk : k < span B) :
    heightB B k = highEnd B k - lowEnd B k + 1 := by
  induction k with
  | zero =>
    have := lowEnd_zero_eq_highEnd_zero h
    simp [heightB, wordHeight_zero, wordY_zero, wordX_zero]
    omega
  | succ k ih =>
    have ih := ih (by omega)
    simp only [heightB] at ih ⊢
    rw [wordHeight_succ, ih, wordY_succ_eq hk, wordX_succ_eq hk]
    ring

/-- `H_B(k)` is the height of the `k`-th diagonal (`SkewGluing.height`). -/
theorem heightB_eq_height (h : IsConnectedSkew B) {k : ℕ} (hk : k < span B) :
    heightB B k = height B (minContent B + k) := by
  rw [heightB_eq h hk]; rfl

/-- The last height before the span is one. -/
theorem heightB_pred (h : IsConnectedSkew B) : heightB B (span B - 1) = 1 := by
  have h' := isConnectedSkew_iff_diagonal.mp h
  have hspan := span_eq_of_isConnectedSkew h
  have hpos := span_pos h
  rw [heightB_eq h (by omega)]
  have sing : diagLo B (maxContent B) = diagHi B (maxContent B) :=
    h'.2.2.2.2 _ (maxContent_mem h'.1)
      (Or.inr (fun hm => by have := le_maxContent hm; omega))
  have e1 : minContent B + ((span B - 1 : ℕ) : ℤ) = maxContent B := by omega
  simp only [highEnd, lowEnd, e1, sing]
  ring

/-- `H_B(m) = 0`. -/
theorem heightB_span (h : IsConnectedSkew B) : heightB B (span B) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, span B = m + 1 := ⟨span B - 1, by have := span_pos h; omega⟩
  have h1 := heightB_pred h
  simp only [hm, Nat.add_sub_cancel] at h1
  have e1 := wordY_span h
  have e2 := wordX_span h
  rw [hm] at e1 e2 ⊢
  simp only [heightB] at h1 ⊢
  rw [wordHeight_succ, h1, e1, e2]
  norm_num

/-- The closed words of a connected skew diagram form a closed word. -/
theorem closedWord_wordX_wordY (h : IsConnectedSkew B) :
    ClosedWord (span B) (wordX B) (wordY B) where
  pos := span_pos h
  cap_zero := ⟨wordY_zero B, wordX_zero B⟩
  cap_span := ⟨wordY_span h, wordX_span h⟩
  binary k hk1 hk := by
    have hb := (isBitData_of_isConnectedSkew h).2.1 k hk1 hk
    rw [wordX_internal hk1 hk, wordY_internal hk1 hk]
    exact ⟨hb.2, hb.1⟩
  height_pos k hk := by
    have := heightB_eq h hk
    have h' := isConnectedSkew_iff_diagonal.mp h
    have hmem : minContent B + k ∈ contents B :=
      h'.mem_contents_iff.mpr ⟨by omega, by
        have := span_eq_of_isConnectedSkew h
        omega⟩
    have := diagLo_le_diagHi hmem
    simp only [heightB] at *
    simp only [highEnd, lowEnd] at *
    omega
  height_span := heightB_span h

end Diagram

/-! ## Reconstruction from a closed word -/

/-- **Converse of `closedWord_wordX_wordY`.**  A closed word of span `N` is the pair of words of
a connected skew diagram of span `N`, unique up to translation.  The diagram is the one built
from the bits `(Y, X)` by `SkewGluing.fromBits`. -/
theorem exists_connectedSkew_of_closedWord {N : ℕ} {X Y : ℕ → ℤ} (h : ClosedWord N X Y) :
    ∃ B : Diagram, IsConnectedSkew B ∧ span B = N ∧
      (∀ k, k ≤ N → wordX B k = X k ∧ wordY B k = Y k) ∧
      ∀ B' : Diagram, IsConnectedSkew B' → span B' = N →
        (∀ k, k ≤ N → wordX B' k = X k ∧ wordY B' k = Y k) →
        ∃ v, B' = translate v B := by
  have hb := h.isBitData
  have hconn := isConnectedSkew_fromBits hb
  have hspan := span_fromBits hb
  have hwords : ∀ k, k ≤ N → wordX (fromBits N Y X) k = X k ∧
      wordY (fromBits N Y X) k = Y k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [wordX_zero, wordY_zero, h.cap_zero.1, h.cap_zero.2]; simp
    rcases hk.lt_or_eq with hlt | rfl
    · have hlt' : k < span (fromBits N Y X) := by rw [hspan]; exact hlt
      rw [wordX_internal hk0 hlt', wordY_internal hk0 hlt', minContent_fromBits hb]
      have e1 := bitA_fromBits hb hk0 hlt
      have e2 := bitB_fromBits hb hk0 hlt
      rw [minContent_fromBits hb] at e1 e2
      exact ⟨by simpa using e2, by simpa using e1⟩
    · have e1 := wordX_span hconn
      have e2 := wordY_span hconn
      rw [hspan] at e1 e2
      exact ⟨by rw [e1, h.cap_span.2], by rw [e2, h.cap_span.1]⟩
  refine ⟨fromBits N Y X, hconn, hspan, hwords, ?_⟩
  intro B' hB' hspan' hw
  obtain ⟨-, -, -, -, huniq⟩ := exists_unique_connectedSkew_of_bits hb
  refine huniq B' hB' hspan' ?_
  intro k hk1 hk
  have hk' : k < span B' := by rw [hspan']; exact hk
  have := hw k hk.le
  rw [wordX_internal hk1 hk', wordY_internal hk1 hk'] at this
  exact ⟨this.2, this.1⟩

/-! ## Support labels and varying labeled residues -/

/-- The two word labels. -/
inductive Label
  | X
  | Y
  deriving DecidableEq

instance : Fintype Label := ⟨{Label.X, Label.Y}, fun a => by cases a <;> simp⟩

/-- The word `X` or `Y` selected by a label. -/
def word (X Y : ℕ → ℤ) : Label → ℕ → ℤ
  | .X => X
  | .Y => Y

/-- The support labels `(Y, 1 - X)`: the support of the label `Y` is `Y`, that of `X` is `1 - X`. -/
def support (X Y : ℕ → ℤ) : Label → ℕ → ℤ
  | .X, k => 1 - X k
  | .Y, k => Y k

/-- The sum of the two support labels minus one is the height increment `Y - X`. -/
theorem support_sum_sub_one (X Y : ℕ → ℤ) (k : ℕ) :
    support X Y .X k + support X Y .Y k - 1 = Y k - X k := by
  simp [support]; ring

theorem support_sub (X Y : ℕ → ℤ) (ℓ : Label) (i j : ℕ) :
    support X Y ℓ i - support X Y ℓ j =
      (if ℓ = .X then -1 else 1) * (word X Y ℓ i - word X Y ℓ j) := by
  cases ℓ <;> simp [support, word]

/-- A labeled residue modulo `p` (the word label `ℓ`, the residue `r`) *varies* on the word
pair of span `N` if the entries of the word `ℓ` at all positions `i ∈ [0, N]` with
`i ≡ r (mod p)`, the endpoints included, are not constant. -/
def Varies (N p : ℕ) (X Y : ℕ → ℤ) (ℓ : Label) (r : ℕ) : Prop :=
  ∃ i ∈ Finset.range (N + 1), ∃ j ∈ Finset.range (N + 1),
    i % p = r ∧ j % p = r ∧ word X Y ℓ i ≠ word X Y ℓ j

instance (N p : ℕ) (X Y : ℕ → ℤ) (ℓ : Label) (r : ℕ) : Decidable (Varies N p X Y ℓ r) := by
  unfold Varies; infer_instance

/-- A labeled residue does not vary iff the word is constant on the residue class in `[0, N]`. -/
theorem not_varies_iff {N p : ℕ} {X Y : ℕ → ℤ} {ℓ : Label} {r : ℕ} :
    ¬ Varies N p X Y ℓ r ↔
      ∀ i j, i ≤ N → j ≤ N → i % p = r → j % p = r → word X Y ℓ i = word X Y ℓ j := by
  unfold Varies
  push Not
  constructor
  · intro h i j hi hj hir hjr
    exact h i (Finset.mem_range.mpr (by omega)) j (Finset.mem_range.mpr (by omega)) hir hjr
  · intro h i hi j hj hir hjr
    exact h i j (by have := Finset.mem_range.mp hi; omega)
      (by have := Finset.mem_range.mp hj; omega) hir hjr

/-- A labeled residue varies on the word `ℓ` iff its support label varies: the supports differ
from the words by a sign and a constant. -/
theorem varies_iff_support {N p : ℕ} {X Y : ℕ → ℤ} {ℓ : Label} {r : ℕ} :
    Varies N p X Y ℓ r ↔
      ∃ i ∈ Finset.range (N + 1), ∃ j ∈ Finset.range (N + 1),
        i % p = r ∧ j % p = r ∧ support X Y ℓ i ≠ support X Y ℓ j := by
  unfold Varies
  refine exists_congr fun i => and_congr_right fun _ => exists_congr fun j =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases ℓ <;> simp [support, word]

/-- The set of varying labeled residues modulo `p` (residues `0 ≤ r < p`). -/
def variesSet (N p : ℕ) (X Y : ℕ → ℤ) : Finset (Label × ℕ) :=
  (Finset.univ ×ˢ Finset.range p).filter fun a => Varies N p X Y a.1 a.2

theorem mem_variesSet {N p : ℕ} {X Y : ℕ → ℤ} {a : Label × ℕ} :
    a ∈ variesSet N p X Y ↔ a.2 < p ∧ Varies N p X Y a.1 a.2 := by
  simp [variesSet]

/-- The labeled residue `(ℓ, r)` of the closed words of the diagram `B` varies modulo `p`. -/
def DiagramVaries (B : Diagram) (p : ℕ) (ℓ : Label) (r : ℕ) : Prop :=
  Varies (span B) p (wordX B) (wordY B) ℓ r

/-- The set of varying labeled residues of the closed words of `B` modulo `p`. -/
def diagramVariesSet (B : Diagram) (p : ℕ) : Finset (Label × ℕ) :=
  variesSet (span B) p (wordX B) (wordY B)

end SkewRestorationClock.Words
