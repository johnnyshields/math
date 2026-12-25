/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Three.Blank
import SkewExistenceAyb.Boundary.Words

/-!
# The chart of the short slab

The last sentence of `lem:short-slab`: the slabs carry identical ordered masks, and the two
descending head positions give a chart.

* `chart_of_slabs`: a word with equal letters on all slabs, whose heads lie between its first and
  last heads, has exactly two varying slots modulo `b`, and hence a proper chart at `b`
  (`lem:two-positions`).
* `short_slab_chart`: `lem:short-slab` with that conclusion for both words.
* `chart_of_equal_slabs`, `short_slab_chart_of_placements`: the same for words of at least two
  slabs placed in such words.
-/

namespace SkewExistenceAyb.Slab.Three

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset Matrix

variable {F R G F' G' : Diagram} {l l' m m' n e b c d : ℕ}

/-- Equal letters of two words at two positions. -/
def Letters (A : Diagram) (i : ℕ) (B : Diagram) (j : ℕ) : Prop :=
  wordX A i = wordX B j ∧ wordY A i = wordY B j

/-- A proper chart of `F` at `b`. -/
def HasChart (F : Diagram) (b : ℕ) : Prop :=
  ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b

private lemma mem_wS {A : Diagram} {hA : IsConnectedSkew A} {N : ℕ} {hN : span A = N} {s n : ℕ}
    (w : Window hA hN s n) (i : Fin n) : i ∈ wS w ↔ s + 1 + i.val ∈ boundaryY A := by
  unfold wS
  rw [mem_filter]
  exact and_iff_right (mem_univ i)

private lemma mem_wP {A : Diagram} {hA : IsConnectedSkew A} {N : ℕ} {hN : span A = N} {s n : ℕ}
    (w : Window hA hN s n) (i : Fin n) :
    i ∈ wP w ↔ s + 1 + i.val ∈ boundaryX A ∧ s + 1 + i.val ≠ N := by
  unfold wP
  rw [mem_filter]
  exact and_iff_right (mem_univ i)

private lemma mem_Y {A : Diagram} {i : ℕ} (hi : i ≤ span A) :
    i ∈ boundaryY A ↔ wordY A i = 1 := by
  unfold boundaryY
  rw [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

private lemma mem_X {A : Diagram} {i : ℕ} (hi : i ≤ span A) :
    i ∈ boundaryX A ↔ wordX A i = 1 := by
  unfold boundaryX
  rw [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

private lemma binary {A : Diagram} (hA : IsConnectedSkew A) {i : ℕ} (hi : i ≤ span A) :
    (wordX A i = 0 ∨ wordX A i = 1) ∧ (wordY A i = 0 ∨ wordY A i = 1) := by
  have cw := closedWord_wordX_wordY hA
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact ⟨Or.inl cw.cap_zero.2, Or.inr cw.cap_zero.1⟩
  rcases lt_or_eq_of_le hi with h | rfl
  · exact cw.binary i i0 h
  · exact ⟨Or.inr cw.cap_span.2, Or.inl cw.cap_span.1⟩

/-- Membership implications give inequalities of binary letters. -/
private lemma le_of_imp {x y : ℤ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (h : x = 1 → y = 1) :
    x ≤ y := by
  rcases hx with hx | hx
  · rcases hy with hy | hy <;> omega
  · rw [hx, h hx]

/-- **Equal masks on two slabs give equal letters.** -/
theorem letters_of_masks {A B : Diagram} {hA : IsConnectedSkew A} {hB : IsConnectedSkew B}
    {L L' j j' : ℕ} {hL : span A = L} {hL' : span B = L'} (hcb : c < b)
    (v : Window hA hL (j * b + c) (b - c - 1)) (v' : Window hB hL' (j' * b + c) (b - c - 1))
    (hS : wS v = wS v') (hP : wP v = wP v') (p : j * b + b ≤ L) (p' : j' * b + b ≤ L') :
    ∀ t, c < t → t < b → Letters A (j * b + t) B (j' * b + t) := by
  intro t ct tb
  obtain ⟨i, hi⟩ : ∃ i : Fin (b - c - 1), c + 1 + i.val = t :=
    ⟨⟨t - c - 1, by omega⟩, by change c + 1 + (t - c - 1) = t; omega⟩
  have pA : j * b + t < span A := by omega
  have pB : j' * b + t < span B := by omega
  have e1 : j * b + c + 1 + i.val = j * b + t := by omega
  have e2 : j' * b + c + 1 + i.val = j' * b + t := by omega
  have S := Finset.ext_iff.1 hS i
  have P := Finset.ext_iff.1 hP i
  rw [mem_wS, mem_wS, e1, e2] at S
  rw [mem_wP, mem_wP, e1, e2] at P
  rw [mem_Y pA.le, mem_Y pB.le] at S
  rw [mem_X pA.le, mem_X pB.le] at P
  have X : wordX A (j * b + t) = 1 ↔ wordX B (j' * b + t) = 1 :=
    ⟨fun x => (P.1 ⟨x, by omega⟩).1, fun x => (P.2 ⟨x, by omega⟩).1⟩
  have bA := binary hA pA.le
  have bB := binary hB pB.le
  unfold Letters
  omega

/-- **Two descending head positions give a chart.**  The slabs of `F` carry equal letters; its
heads lie below the first head of `R` and above its last head, `R` agreeing with `F` on the first
head on both headings. -/
theorem chart_of_slabs (hF : IsConnectedSkew F) (_hR : IsConnectedSkew R) {L : ℕ}
    (hl : span F = m * b + c) (hL : span R = L) (hcb : c < b) (hb : 2 ≤ b) (m2 : 2 ≤ m)
    (cL : c < L) (cuts : HeadCuts F (m * b + c) b c)
    (bounds : HeadBounds R F (m * b + c) b c)
    (rbounds : HeadBounds (rotate R) (rotate F) (m * b + c) b c)
    (first : ∀ k ≤ c, Letters R k F k)
    (rfirst : ∀ k ≤ c, Letters (rotate R) k (rotate F) k)
    (slabs : ∀ j j' t, j < m → j' < m → c < t → t < b → Letters F (j * b + t) F (j' * b + t)) :
    HasChart F b := by
  have mb : b ≤ m * b := Nat.le_mul_of_pos_left b (by omega)
  have mb2 := Nat.mul_le_mul_right b m2
  -- the support labels of the head `g` at the offset `t`
  set σ : Label → ℕ → ℕ → ℤ := fun ℓ g t => support (wordX F) (wordY F) ℓ (g * b + t) with hσ
  have pos : ∀ g ≤ m, ∀ t ≤ c, g * b + t ≤ span F := by
    intro g gm t tc
    have := Nat.mul_le_mul_right b gm
    omega
  -- every head lies below the first one
  have upper : ∀ ℓ g t, g ≤ m → t ≤ c → σ ℓ g t ≤ σ ℓ 0 t := by
    intro ℓ g t gm tc
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · exact le_rfl
    have gl : g * b + c ≤ m * b + c := by
      have := Nat.mul_le_mul_right b gm
      omega
    have B := bounds g g0 gl t tc
    have p := pos g gm t tc
    have tF : t ≤ span F := by omega
    have tR : t ≤ span R := by omega
    have FR := first t tc
    simp only [hσ, Nat.zero_mul, Nat.zero_add]
    cases ℓ
    · change 1 - wordX F (g * b + t) ≤ 1 - wordX F t
      have h : wordX F t ≤ wordX F (g * b + t) := by
        refine le_of_imp (binary hF tF).1 (binary hF p).1 fun x => ?_
        have tX : t ∈ boundaryX R := (mem_X tR).2 (FR.1.trans x)
        exact (mem_X p).1 (B.2 tX (by omega))
      omega
    · change wordY F (g * b + t) ≤ wordY F t
      refine le_of_imp (binary hF p).2 (binary hF tF).2 fun x => ?_
      have := (mem_Y tR).1 (B.1 ((mem_Y p).2 x))
      exact FR.2.symm.trans this
  -- and above the last one
  have lower : ∀ ℓ g t, g ≤ m → t ≤ c → σ ℓ m t ≤ σ ℓ g t := by
    intro ℓ g t gm tc
    rcases lt_or_eq_of_le gm with glt | rfl
    swap
    · exact le_rfl
    obtain ⟨g', hg'⟩ : ∃ g', g' + g = m := ⟨m - g, by omega⟩
    have e1 : g' * b + g * b = m * b := by rw [← Nat.add_mul, hg']
    obtain ⟨s, hs⟩ : ∃ s, s + t = c := ⟨c - t, by omega⟩
    have gl : g' * b + c ≤ m * b + c := by omega
    have B := rbounds g' (by omega) gl s (by omega)
    have FR := rfirst s (by omega)
    have sR : s ≤ span R := by omega
    have sF : s ≤ span F := by omega
    have p := pos g gm t tc
    have pm := pos m le_rfl t tc
    have p' : g' * b + s ≤ span F := by omega
    have rF : ∀ k ≤ span F, wordX (rotate F) k = wordY F (span F - k)
        ∧ wordY (rotate F) k = wordX F (span F - k) :=
      fun k hk => ⟨wordX_rotate hF hk, wordY_rotate hF hk⟩
    have e2 : span F - (g' * b + s) = g * b + t := by omega
    have e3 : span F - s = m * b + t := by omega
    have spanR' : span (rotate R) = span R := span_rotate
    have spanF' : span (rotate F) = span F := span_rotate
    simp only [hσ]
    cases ℓ
    · change 1 - wordX F (m * b + t) ≤ 1 - wordX F (g * b + t)
      have h : wordX F (g * b + t) ≤ wordX F (m * b + t) := by
        refine le_of_imp (binary hF p).1 (binary hF pm).1 fun x => ?_
        have y1 : g' * b + s ∈ boundaryY (rotate F) := by
          rw [mem_Y (by omega), (rF _ p').2, e2]
          exact x
        have y2 := (mem_Y (A := rotate R) (by omega)).1 (B.1 y1)
        rwa [FR.2, (rF s sF).2, e3] at y2
      omega
    · change wordY F (m * b + t) ≤ wordY F (g * b + t)
      refine le_of_imp (binary hF pm).2 (binary hF p).2 fun x => ?_
      have x1 : s ∈ boundaryX (rotate R) := by
        rw [mem_X (by omega), FR.1, (rF s sF).1, e3]
        exact x
      have x2 := (mem_X (A := rotate F) (by omega)).1 (B.2 x1 (by omega))
      rwa [(rF _ p').1, e2] at x2
  -- the populations of the first and last heads differ by two
  have cut0 : heightB F c = 1 := by
    have := (cuts.after 0 (by omega)).2
    rwa [Nat.zero_mul, Nat.zero_add] at this
  have cut1 : heightB F (m * b - 1) = 1 := (cuts.before m (by omega) le_rfl).2
  have total : ∑ t ∈ range (c + 1), ∑ ℓ : Label, (σ ℓ 0 t - σ ℓ m t) = 2 := by
    have labels : ∀ g t, ∑ ℓ : Label, σ ℓ g t = wordY F (g * b + t) - wordX F (g * b + t) + 1 := by
      intro g t
      have e : (univ : Finset Label) = {Label.X, Label.Y} := by decide
      rw [e, sum_insert (by decide), sum_singleton]
      have := support_sum_sub_one (wordX F) (wordY F) (g * b + t)
      simp only [hσ]
      linarith
    have H : ∑ t ∈ range (c + 1), (wordY F t - wordX F t) = 1 := cut0
    have T : ∑ t ∈ range (c + 1), (wordY F (m * b + t) - wordX F (m * b + t)) = -1 := by
      have all : heightB F (span F) = 0 := (closedWord_wordX_wordY hF).height_span
      have split : span F + 1 = m * b + (c + 1) := by omega
      unfold heightB wordHeight at all cut1
      rw [split, sum_range_add, show m * b = m * b - 1 + 1 by omega, cut1,
        show m * b - 1 + 1 = m * b by omega] at all
      omega
    simp only [sum_sub_distrib, labels, Nat.zero_mul, Nat.zero_add]
    rw [sum_add_distrib, sum_add_distrib, H, T]
    ring
  set D : Finset (Label × ℕ) :=
    (univ ×ˢ range (c + 1)).filter fun a => σ a.1 m a.2 < σ a.1 0 a.2 with hD
  have binσ : ∀ ℓ g t, g ≤ m → t ≤ c → σ ℓ g t = 0 ∨ σ ℓ g t = 1 := by
    intro ℓ g t gm tc
    have := binary hF (pos g gm t tc)
    simp only [hσ]
    cases ℓ
    · change 1 - wordX F (g * b + t) = 0 ∨ 1 - wordX F (g * b + t) = 1
      omega
    · exact this.2
  have card : (D.card : ℤ) = 2 := by
    rw [← total, hD, card_filter, Nat.cast_sum, sum_product_right]
    refine sum_congr rfl fun t ht => sum_congr rfl fun ℓ _ => ?_
    have tc : t ≤ c := by have := mem_range.1 ht; omega
    have a := binσ ℓ 0 t (by omega) tc
    have z := binσ ℓ m t le_rfl tc
    have u := upper ℓ m t le_rfl tc
    dsimp only
    split_ifs with h
    · rw [Nat.cast_one]
      omega
    · rw [Nat.cast_zero]
      omega
  -- only those slots vary
  have sub : diagramVariesSet F b ⊆ D := by
    rintro ⟨ℓ, r⟩ h
    obtain ⟨rb, i, hi, k, hk, ir, kr, ne⟩ := mem_variesSet.1 h
    rw [mem_range] at hi hk
    have split : ∀ i < span F + 1, i % b = r → ∃ g, i = g * b + r ∧ g ≤ m ∧ (c < r → g < m) := by
      intro i hi ir
      have e := Nat.div_add_mod' i b
      rw [ir] at e
      refine ⟨i / b, e.symm, ?_, fun cr => ?_⟩
      · by_contra c'
        have := Nat.mul_le_mul_right b (show m + 1 ≤ i / b by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      · by_contra c'
        have := Nat.mul_le_mul_right b (show m ≤ i / b by omega)
        omega
    obtain ⟨g, eg, gm, gs⟩ := split i hi ir
    obtain ⟨g', eg', gm', gs'⟩ := split k hk kr
    subst eg eg'
    have rc : r ≤ c := by
      by_contra c'
      have L := slabs g g' r (gs (by omega)) (gs' (by omega)) (by omega) rb
      apply ne
      cases ℓ
      · exact L.1
      · exact L.2
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 (by omega)⟩, ?_⟩
    by_contra c'
    have eq : σ ℓ g r = σ ℓ g' r := by
      have u1 := upper ℓ g r gm rc
      have u2 := upper ℓ g' r gm' rc
      have l1 := lower ℓ g r gm rc
      have l2 := lower ℓ g' r gm' rc
      change ¬σ ℓ m r < σ ℓ 0 r at c'
      omega
    apply ne
    simp only [hσ] at eq
    cases ℓ
    · change 1 - wordX F (g * b + r) = 1 - wordX F (g' * b + r) at eq
      change wordX F (g * b + r) = wordX F (g' * b + r)
      omega
    · exact eq
  have two : (diagramVariesSet F b).card ≤ 2 := by
    have := card_le_card sub
    omega
  obtain ⟨-, χ, c1, c2, c3, -⟩ := two_positions hF hb m2 hcb hl two
  exact ⟨χ, c1, c2, c3⟩

/-! ## The lemma -/

variable {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- **`lem:short-slab`**: all slabs of the two words carry the same individual entries and the same
ordered masks, and each of the two words has a proper chart at `b`. -/
theorem short_slab_chart [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) (c0 : 0 < c) (hcd : c < d) (hcb : c < b)
    (hlm : l = m * b + c) (hlm' : l' = m' * b + c) (m3 : 3 ≤ m) (m3' : 3 ≤ m')
    (cuts : HeadCuts F l b c) (cuts' : HeadCuts F' l' b c) (cutG : IsCut G (b - 1))
    (units : CommonUnits h.left h'.left b)
    (reads : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (reads' : ReadsOff (h'.board e hreach') b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (upper : ∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)),
        CornersOnly w w' c d (c + 1))
    (hgrowth : SlabStep b d c e Q b)
    (masks : ∀ (v : Window h.left h.span_left 0 (b - 1))
      (v' : Window h'.left h'.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (rmasks : ∀ (v : Window h.rot.left h.rot.span_left 0 (b - 1))
      (v' : Window h'.rot.left h'.rot.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (bounds : HeadBounds F F l b c) (bounds' : HeadBounds F F' l' b c)
    (rbounds : HeadBounds (rotate F) (rotate F) l b c)
    (rbounds' : HeadBounds (rotate F) (rotate F') l' b c)
    (placed : ∀ j < m, ∀ w : Window h.left h.span_left (j * b + c) (b - c - 1),
      ∃ j₁, 1 ≤ j₁ ∧ j₁ + 2 ≤ m ∧
        ∀ w₁ : Window h.left h.span_left (j₁ * b + c) (b - c - 1), wK w = wK w₁)
    (placed' : ∀ j < m', ∀ w : Window h'.left h'.span_left (j * b + c) (b - c - 1),
      ∃ j₁, 1 ≤ j₁ ∧ j₁ + 2 ≤ m' ∧
        ∀ w₁ : Window h'.left h'.span_left (j₁ * b + c) (b - c - 1), wK w = wK w₁) :
    (∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)),
        wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w') ∧
      HasChart F b ∧ HasChart F' b := by
  have all : ∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)),
        wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' := fun j j' hj hj' w w' =>
    short_slab hQ c0 hcd hcb hlm hlm' m3 m3' cuts cuts' cutG units reads reads' upper hgrowth
      masks rmasks bounds bounds' rbounds rbounds' placed placed' hj hj' w w'
  refine ⟨all, ?_⟩
  have hb : 0 < b := by omega
  have hd : d ≤ b := Nat.le_of_dvd hb hQ.d_dvd
  have b2 : 2 ≤ b := by omega
  have hFl : span F = l := h.span_left
  have hF'l : span F' = l' := h'.span_left
  have mb := Nat.le_mul_of_pos_left b (show 0 < m by omega)
  have mb' := Nat.le_mul_of_pos_left b (show 0 < m' by omega)
  have slabw : ∀ j < m, Window h.left h.span_left (j * b + c) (b - c - 1) := fun j hj =>
    slabWindow cuts h.left h.span_left hcb j (by
      have := Nat.mul_le_mul_right b (show j + 1 ≤ m by omega)
      omega)
  have slabw' : ∀ j < m', Window h'.left h'.span_left (j * b + c) (b - c - 1) := fun j hj =>
    slabWindow cuts' h'.left h'.span_left hcb j (by
      have := Nat.mul_le_mul_right b (show j + 1 ≤ m' by omega)
      omega)
  -- equal masks give equal letters on the slabs
  have letters : ∀ j j', j < m → j' < m' → ∀ t, c < t → t < b →
      Letters F (j * b + t) F' (j' * b + t) := by
    intro j j' hj hj' t ct tb
    obtain ⟨-, hS, hP⟩ := all j j' hj hj' (slabw j hj) (slabw' j' hj')
    have p : j * b + b ≤ l := by
      have := Nat.mul_le_mul_right b (show j + 1 ≤ m by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    have p' : j' * b + b ≤ l' := by
      have := Nat.mul_le_mul_right b (show j' + 1 ≤ m' by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    exact letters_of_masks hcb _ _ hS hP p p' t ct tb
  -- the first heads of the two words agree on both headings
  have head0 : ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {L L' : ℕ}
      (hL : span A = L) (hL' : span B = L') (v : Window hA hL 0 (b - 1))
      (v' : Window hB hL' 0 (b - 1)), wS v = wS v' → wP v = wP v' → b - 1 < L → b - 1 < L' →
      ∀ k ≤ c, Letters A k B k := by
    intro A B hA hB L L' hL hL' v v' hS hP bl bl' k kc
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · have a := (closedWord_wordX_wordY hA).cap_zero
      have z := (closedWord_wordX_wordY hB).cap_zero
      exact ⟨a.2.trans z.2.symm, a.1.trans z.1.symm⟩
    rcases Nat.lt_or_ge k b with kb | kb
    swap
    · omega
    have kb1 : k - 1 < b - 1 := by omega
    have S := Finset.ext_iff.1 hS ⟨k - 1, kb1⟩
    have P := Finset.ext_iff.1 hP ⟨k - 1, kb1⟩
    have e : 0 + 1 + (k - 1) = k := by omega
    rw [mem_wS, mem_wS] at S
    rw [mem_wP, mem_wP] at P
    change (0 + 1 + (k - 1) ∈ boundaryY A ↔ 0 + 1 + (k - 1) ∈ boundaryY B) at S
    change (0 + 1 + (k - 1) ∈ boundaryX A ∧ 0 + 1 + (k - 1) ≠ L ↔
      0 + 1 + (k - 1) ∈ boundaryX B ∧ 0 + 1 + (k - 1) ≠ L') at P
    rw [e] at S P
    have pA : k ≤ span A := by omega
    have pB : k ≤ span B := by omega
    rw [mem_Y pA, mem_Y pB] at S
    rw [mem_X pA, mem_X pB] at P
    have X : wordX A k = 1 ↔ wordX B k = 1 :=
      ⟨fun x => (P.1 ⟨x, by omega⟩).1, fun x => (P.2 ⟨x, by omega⟩).1⟩
    have bA := binary hA pA
    have bB := binary hB pB
    unfold Letters
    omega
  have win : ∀ {E : Diagram} (hE : IsConnectedSkew E) {L M : ℕ} (hL : span E = L),
      HeadCuts E L b c → L = M * b + c → 0 < M → Window hE hL 0 (b - 1) := by
    intro E hE L M hL H hLM M0
    have := Nat.le_mul_of_pos_left b M0
    refine ⟨by omega, sep_zero _ _, ?_⟩
    rw [Nat.zero_add]
    exact sep_of_isCut _ _ (H.fixed hb (by omega)).1
  have v := win h.left h.span_left cuts hlm (by omega)
  have v' := win h'.left h'.span_left cuts' hlm' (by omega)
  have rv := win h.rot.left h.rot.span_left (cuts.rotate h.left h.span_left hcb) hlm (by omega)
  have rv' := win h'.rot.left h'.rot.span_left (cuts'.rotate h'.left h'.span_left hcb) hlm'
    (by omega)
  have first' : ∀ k ≤ c, Letters F k F' k :=
    head0 h.left h'.left h.span_left h'.span_left v v' (masks v v').1 (masks v v').2 (by omega)
      (by omega)
  have rfirst' : ∀ k ≤ c, Letters (rotate F) k (rotate F') k :=
    head0 h.rot.left h'.rot.left h.rot.span_left h'.rot.span_left rv rv' (rmasks rv rv').1
      (rmasks rv rv').2 (by omega) (by omega)
  constructor
  · have H := chart_of_slabs (F := F) (R := F) (m := m) (b := b) (c := c) h.left h.left (L := l)
      (hFl.trans hlm) hFl hcb b2 (by omega) (by omega) (hlm ▸ cuts) (hlm ▸ bounds)
      (hlm ▸ rbounds) (fun k _ => ⟨rfl, rfl⟩) (fun k _ => ⟨rfl, rfl⟩)
      (fun j j₁ t hj hj₁ ct tb => by
        have a := letters j 0 hj (by omega) t ct tb
        have z := letters j₁ 0 hj₁ (by omega) t ct tb
        exact ⟨a.1.trans z.1.symm, a.2.trans z.2.symm⟩)
    exact H
  · exact chart_of_slabs (F := F') (R := F) (m := m') (b := b) (c := c) h'.left h.left (L := l)
      (hF'l.trans hlm') hFl hcb b2 (by omega) (by omega) (hlm' ▸ cuts') (hlm' ▸ bounds')
      (hlm' ▸ rbounds') first' rfirst'
      (fun j j₁ t hj hj₁ ct tb => by
        have a := letters 0 j (by omega) hj t ct tb
        have z := letters 0 j₁ (by omega) hj₁ t ct tb
        exact ⟨a.1.symm.trans z.1, a.2.symm.trans z.2⟩)

/-! ## Words placed in longer words -/

/-- **A word with equal slabs**, separated heads and ordered head bounds has a chart at `b`, and
equal masks on all its slabs. -/
theorem chart_of_equal_slabs {E : Diagram} (hE : IsConnectedSkew E) {L k : ℕ} (hL : span E = L)
    (hLk : L = k * b + c) (k2 : 2 ≤ k) (hcb : c < b) (hb : 2 ≤ b) (cuts : HeadCuts E L b c)
    (bounds : HeadBounds E E L b c) (rbounds : HeadBounds (rotate E) (rotate E) L b c)
    (equal : ∀ j j', j < k → j' < k → ∀ (w : Window hE hL (j * b + c) (b - c - 1))
      (w' : Window hE hL (j' * b + c) (b - c - 1)), wK w = wK w') :
    HasChart E b ∧ ∀ j j', j < k → j' < k → ∀ (w : Window hE hL (j * b + c) (b - c - 1))
      (w' : Window hE hL (j' * b + c) (b - c - 1)), wS w = wS w' ∧ wP w = wP w' := by
  have U : CommonUnits hE hE (b - c - 1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have masks : ∀ j j', j < k → j' < k → ∀ (w : Window hE hL (j * b + c) (b - c - 1))
      (w' : Window hE hL (j' * b + c) (b - c - 1)), wS w = wS w' ∧ wP w = wP w' :=
    fun j j' hj hj' w w' => masks_eq_of_wK_eq w w' U (equal j j' hj hj' w w')
  refine ⟨?_, masks⟩
  have le : ∀ j < k, j * b + b ≤ k * b := fun j hj => by
    have := Nat.mul_le_mul_right b (show j + 1 ≤ k by omega)
    rwa [Nat.add_mul, one_mul] at this
  have kb := Nat.le_mul_of_pos_left b (show 0 < k by omega)
  have slab : ∀ j < k, Window hE hL (j * b + c) (b - c - 1) := fun j hj =>
    slabWindow cuts hE hL hcb j (by
      have := le j hj
      rw [Nat.add_mul, one_mul]
      omega)
  refine chart_of_slabs (F := E) (R := E) (m := k) hE hE (L := L) (hL.trans hLk) hL hcb hb k2
    (by omega) (hLk ▸ cuts) (hLk ▸ bounds) (hLk ▸ rbounds) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => ⟨rfl, rfl⟩) fun j j' t hj hj' ct tb => ?_
  obtain ⟨hS, hP⟩ := masks j j' hj hj' (slab j hj) (slab j' hj')
  have := le j hj
  have := le j' hj'
  exact letters_of_masks hcb _ _ hS hP (by omega) (by omega) t ct tb

/-- **`lem:short-slab` for words placed in longer ones.**  `long` is the conclusion of
`short_slab_chart` on the longer words; `E` and `E'`, of at least two slabs, have each slab placed
there with the same complete square. -/
theorem short_slab_chart_of_placements {E E' : Diagram} {hE : IsConnectedSkew E}
    {hE' : IsConnectedSkew E'} {L L' k k' : ℕ} {hL : span E = L} {hL' : span E' = L'}
    (hLk : L = k * b + c) (hLk' : L' = k' * b + c) (k2 : 2 ≤ k) (k2' : 2 ≤ k') (hcb : c < b)
    (hb : 2 ≤ b) (cuts : HeadCuts E L b c) (cuts' : HeadCuts E' L' b c)
    (bounds : HeadBounds E E L b c) (bounds' : HeadBounds E' E' L' b c)
    (rbounds : HeadBounds (rotate E) (rotate E) L b c)
    (rbounds' : HeadBounds (rotate E') (rotate E') L' b c)
    (units : CommonUnits hE hE' (b - c - 1))
    (long : ∀ j j', j < m → j' < m' →
      ∀ (v : Window h.left h.span_left (j * b + c) (b - c - 1))
        (v' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)), wK v = wK v')
    (m0 : 0 < m) (m0' : 0 < m') (longcuts : HeadCuts F l b c) (longcuts' : HeadCuts F' l' b c)
    (hlm : l = m * b + c) (hlm' : l' = m' * b + c)
    (place : ∀ j < k, ∀ w : Window hE hL (j * b + c) (b - c - 1),
      ∃ i < m, ∃ v : Window h.left h.span_left (i * b + c) (b - c - 1), wK w = wK v)
    (place' : ∀ j < k', ∀ w : Window hE' hL' (j * b + c) (b - c - 1),
      ∃ i < m', ∃ v : Window h'.left h'.span_left (i * b + c) (b - c - 1), wK w = wK v) :
    (∀ j j', j < k → j' < k' → ∀ (w : Window hE hL (j * b + c) (b - c - 1))
      (w' : Window hE' hL' (j' * b + c) (b - c - 1)),
        wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w') ∧
      HasChart E b ∧ HasChart E' b := by
  have all : ∀ j j', j < k → j' < k' → ∀ (w : Window hE hL (j * b + c) (b - c - 1))
      (w' : Window hE' hL' (j' * b + c) (b - c - 1)), wK w = wK w' := fun j j' hj hj' w w' =>
    short_slab_of_placements (h := h) (h' := h') (m := m) (m' := m') w w' (fun hj hj' v v' =>
        long _ _ hj hj' v v') rfl
      (place j hj w) (place' j' hj' w')
  have full : ∀ {M i : ℕ}, i < M → (i + 1) * b + c ≤ M * b + c := fun hi =>
    Nat.add_le_add_right (Nat.mul_le_mul_right b hi) c
  have v₀ := slabWindow longcuts h.left h.span_left hcb 0 (hlm ▸ full m0)
  have v₀' := slabWindow longcuts' h'.left h'.span_left hcb 0 (hlm' ▸ full m0')
  have same : ∀ j j', j < k → j' < k → ∀ (w : Window hE hL (j * b + c) (b - c - 1))
      (w' : Window hE hL (j' * b + c) (b - c - 1)), wK w = wK w' := by
    intro j j' hj hj' w w'
    have u₀ := slabWindow cuts' hE' hL' hcb 0 (hLk' ▸ full (show 0 < k' by omega))
    exact (all j 0 hj (by omega) w u₀).trans (all j' 0 hj' (by omega) w' u₀).symm
  have same' : ∀ j j', j < k' → j' < k' → ∀ (w : Window hE' hL' (j * b + c) (b - c - 1))
      (w' : Window hE' hL' (j' * b + c) (b - c - 1)), wK w = wK w' := by
    intro j j' hj hj' w w'
    have u₀ := slabWindow cuts hE hL hcb 0 (hLk ▸ full (show 0 < k by omega))
    exact (all 0 j (by omega) hj u₀ w).symm.trans (all 0 j' (by omega) hj' u₀ w')
  refine ⟨fun j j' hj hj' w w' => ?_,
    (chart_of_equal_slabs hE hL hLk k2 hcb hb cuts bounds rbounds same).1,
    (chart_of_equal_slabs hE' hL' hLk' k2' hcb hb cuts' bounds' rbounds' same').1⟩
  have eq := all j j' hj hj' w w'
  exact ⟨eq, masks_eq_of_wK_eq w w' units eq⟩

end SkewExistenceAyb.Slab.Three
