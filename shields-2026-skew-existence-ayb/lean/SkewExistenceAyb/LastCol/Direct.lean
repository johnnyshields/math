/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.LocalBlock
import SkewExistenceAyb.Boundary.Polarization
import SkewExistenceAyb.LastCol.Promotion

/-!
# `eq:direct-row` and `eq:direct-mirror` from the two words

For a coequal pair `F, G` of span `N` the direct contrast is `X = C_G - C_F` and the earlier
matrix is `Y = C_{G*} - C_F`, both on the actual words.  In physical positions
`[X]_{x,J} = X_{x,N-J}` and `P_w(h) = [Y]_{h+w,h+e}`.

* `direct_row`: `eq:direct-row`, from `eq:polarized`, when `Y` has reach at most `e`.
* `direct_tests`: the form `directSum + directSum = 0` used by the promotion step, once the
  entries of `Y` are read from the lists and the third group is gone.
* `skew_physical`, `mirror_of_translation`: `eq:direct-mirror` from skewness and the translation
  of the direct comparison to the far end of the word.
-/

namespace SkewExistenceAyb.LastCol

open Finset Matrix SkewGluing SkewRestorationClock.Words

/-- An entry at integer indices, zero outside the box. -/
noncomputable def zent {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (i j : ℤ) :
    HField :=
  if 0 ≤ i ∧ 0 ≤ j then SkewExistenceAyb.ent M i.toNat j.toNat else 0

private lemma zent_nat {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (i j : ℕ) :
    zent M i j = SkewExistenceAyb.ent M i j := by
  simp [zent]

private lemma zent_ne {N : ℕ} {M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField} {i j : ℤ}
    (h : zent M i j ≠ 0) : 0 ≤ i ∧ i ≤ N ∧ 0 ≤ j ∧ j ≤ N := by
  unfold zent at h
  split_ifs at h with hp
  · unfold SkewExistenceAyb.ent at h
    split_ifs at h with hq
    · omega
    · exact absurd rfl h
  · exact absurd rfl h

variable {F G : Diagram} {N e : ℕ}

/-- **The direct contrast** `[X]_{x,J}`. -/
noncomputable def directX (h : Coequal F G N) (x J : ℤ) : HField := zent h.xM x (N - J)

/-- **The earlier list** `P_w(s) = [Y]_{s+w,s+e}`. -/
noncomputable def earlierP (h : Coequal F G N) (e : ℕ) (w s : ℤ) : HField :=
  zent h.turn.xM (s + w) (N - s - e)

private lemma zent_skew (h : Coequal F G N) (i j : ℤ) : zent h.xM i j = -zent h.xM j i := by
  unfold zent
  by_cases hp : 0 ≤ i ∧ 0 ≤ j
  · rw [ite_eq_left hp, ite_eq_left hp.symm, h.ent_skew]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp hq.symm), neg_zero]

/-- Skewness in physical positions: `[X]_{x,J} = -[X]_{N-J,N-x}`. -/
theorem skew_physical (h : Coequal F G N) (x J : ℤ) :
    directX h x J = -directX h (N - J) (N - x) := by
  unfold directX
  rw [zent_skew, sub_sub_cancel]

/-- **Column `b` across the true cuts.**  When both words have a cut before `b`, `[X]_{x,b} = 0`
for `x < b`. -/
theorem column_cut (h : Coequal F G N) {b : ℕ} (b0 : 0 < b) (bN : b ≤ N)
    (cutF : IsCut F (b - 1)) (cutG : IsCut G (b - 1)) {x : ℤ} (xb : x < b) :
    directX h x b = 0 := by
  unfold directX zent
  split_ifs with hp
  swap
  · rfl
  have F0 := cM_eq_zero_of_cut h.left h.span_left cutF (i := x.toNat) (j := b)
    (by omega) (by omega) bN
  have G0 := cM_eq_zero_of_cut h.right h.span_right cutG (i := x.toNat) (j := b)
    (by omega) (by omega) bN
  rw [show ((N : ℤ) - b).toNat = N - b by omega]
  rw [SkewExistenceAyb.ent_of_lt _ (by omega) (by omega)] at F0 G0 ⊢
  rw [Coequal.xM, Matrix.sub_apply, F0, G0, sub_self]

/-- Reindexing a sum over grades `w` as a sum over positions `p = K - w`. -/
private lemma sum_grades {M : Type*} [AddCommMonoid M] (f : ℤ → M) (K : ℤ) (W m : ℕ)
    (supp : ∀ p, f p ≠ 0 → 0 ≤ p ∧ p ≤ m ∧ p ≤ K ∧ K - p < W) :
    ∑ w ∈ range W, f (K - w) = ∑ p ∈ range (m + 1), f p := by
  refine sum_bij_ne_zero (fun w _ _ => (K - w).toNat) (fun w _ ne => ?_) (fun a _ na b _
    nb e => ?_)
    (fun p hp ne => ?_) (fun w _ ne => ?_)
  · have := supp _ ne
    exact mem_range.2 (by omega)
  · have := supp _ na
    have := supp _ nb
    omega
  · have s := supp _ ne
    have e : K - ((K - p).toNat : ℤ) = p := by omega
    refine ⟨(K - p).toNat, mem_range.2 (by omega), by rwa [e], ?_⟩
    rw [e, Int.toNat_natCast]
  · have := supp _ ne
    rw [Int.toNat_of_nonneg this.1]

/-- **`eq:direct-row`.**  `X` is the direct contrast of the coequal pair, `Y` the matrix of the
other reading, of reach at most `e`.  With `h = t - e` and `I = J + δ + h`, the three groups sum
to zero over the grades `w`. -/
theorem direct_row (h : Coequal F G N)
    (low : ∀ i j, i + j + e < N → SkewExistenceAyb.ent h.turn.xM i j = 0)
    {J t δ : ℤ} (J0 : 0 ≤ J) (JN : J ≤ N) (t0 : 0 ≤ t) (tN : t ≤ N)
    (IN : J + δ + (t - e) ≤ N) {W : ℕ} (hW : N + e < W) :
    ∑ w ∈ range W,
      (directX h (J + δ - w) J
          * (earlierP h e w (t - e + (J + δ - w)) - earlierP h e w (t - e))
        + directX h (t + δ - w) t
          * (earlierP h e w (J - e + (t + δ - w)) - earlierP h e w (J - e))
        + directX h (J + δ + (t - e)) (J + (t - e) + w)
          * (earlierP h e w (J - e) + earlierP h e w (t - e))) = 0 := by
  obtain ⟨I, hI⟩ : ∃ I, I = J + δ + (t - e) := ⟨_, rfl⟩
  rw [← hI] at IN ⊢
  set X := zent h.xM with hX
  set Y := zent h.turn.xM with hY
  have lowY : ∀ i j : ℤ, Y i j ≠ 0 → (N : ℤ) ≤ i + j + e := by
    intro i j ne
    have b := zent_ne ne
    by_contra c
    apply ne
    rw [hY]
    unfold zent
    rw [ite_eq_left ⟨b.1, b.2.2.1⟩]
    exact low _ _ (by omega)
  have skX : ∀ i j, X i j = -X j i := zent_skew h
  have skY : ∀ i j, Y i j = -Y j i := zent_skew h.turn
  have bX : ∀ i j, X i j ≠ 0 → 0 ≤ i ∧ i ≤ N ∧ 0 ≤ j ∧ j ≤ N := fun i j => zent_ne
  have bY : ∀ i j, Y i j ≠ 0 → 0 ≤ i ∧ i ≤ N ∧ 0 ≤ j ∧ j ≤ N := fun i j => zent_ne
  set α : ℤ := N - J with hα
  set β : ℤ := N - t with hβ
  by_cases I0 : I < 0
  · refine sum_eq_zero fun w _ => ?_
    have Yr : ∀ j, Y I j = 0 := fun j => by_contra fun ne => by
      have := bY _ _ ne
      omega
    have Xr : ∀ j, X I j = 0 := fun j => by_contra fun ne => by
      have := bX _ _ ne
      omega
    have z1 : ∀ J' t' : ℤ, J' + δ + (t' - e) = I →
        directX h (J' + δ - w) J'
          * (earlierP h e w (t' - e + (J' + δ - w)) - earlierP h e w (t' - e)) = 0 := by
      intro J' t' hI'
      unfold directX earlierP
      rw [← hX, ← hY]
      by_cases ne : X (J' + δ - w) (N - J') = 0
      · rw [ne, zero_mul]
      have b := bX _ _ ne
      have a : Y (t' - e + (J' + δ - w) + w) (N - (t' - e + (J' + δ - w)) - e) = 0 := by
        rw [show t' - e + (J' + δ - w) + w = I by omega]
        exact Yr _
      have c : Y (t' - e + w) (N - (t' - e) - e) = 0 := by
        by_contra ne'
        have := lowY _ _ ne'
        have := bY _ _ ne'
        omega
      rw [a, c, sub_self, mul_zero]
    rw [z1 J t (by omega), z1 t J (by omega)]
    unfold directX
    rw [← hX, Xr, zero_mul, add_zero, add_zero]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, α = a := ⟨α.toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, β = b := ⟨β.toNat, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, I = c := ⟨I.toNat, by omega⟩
  have pol := h.polarized (a := a) (b := b) (c := c) (by omega) (by omega) (by omega)
  -- the six sums of the polarized identity
  have conv : ∀ (U V : ℕ → ℕ → HField), U = SkewExistenceAyb.ent h.xM →
      V = SkewExistenceAyb.ent h.turn.xM → ∀ i j k : ℕ,
      polTerm U V i j k = ∑ p ∈ range (j + 1), X i p * Y ((j : ℤ) - p) k
        + ∑ p ∈ range (i + 1), X p j * Y k ((i : ℤ) - p) := by
    rintro U V rfl rfl i j k
    unfold polTerm
    congr 1 <;> refine sum_congr rfl fun p hp => ?_ <;> have := mem_range.1 hp <;>
      rw [← Nat.cast_sub (by omega), hX, hY, zent_nat, zent_nat]
  rw [conv _ _ rfl rfl, conv _ _ rfl rfl, conv _ _ rfl rfl, ← ha, ← hb, ← hc] at pol
  -- each group of the row equation is two of the six
  have first : ∀ J' t' α' β' : ℤ, α' = N - J' → β' = N - t' → J' + δ + (t' - e) = I →
      0 ≤ J' → 0 ≤ t' → ∀ m n : ℕ, β' = m → I = n →
      ∑ w ∈ range W, directX h (J' + δ - w) J'
          * (earlierP h e w (t' - e + (J' + δ - w)) - earlierP h e w (t' - e))
        = ∑ p ∈ range (m + 1), X p α' * Y I (β' - p)
          + ∑ p ∈ range (n + 1), X p α' * Y β' (I - p) := by
    intro J' t' α' β' hα' hβ' hI' J0' t0' m n hm hn
    have e1 : ∀ w ∈ range W, directX h (J' + δ - w) J'
          * (earlierP h e w (t' - e + (J' + δ - w)) - earlierP h e w (t' - e))
        = (fun p => X p α' * Y I (β' - p)) (J' + δ - w)
          + (fun p => X p α' * Y β' (I - p)) (J' + δ - w) := by
      intro w _
      unfold directX earlierP
      rw [← hX, ← hY, ← hα']
      dsimp only
      rw [show t' - e + (J' + δ - w) + w = I by omega,
        show (N : ℤ) - (t' - e + (J' + δ - w)) - e = β' - (J' + δ - w) by omega,
        show (N : ℤ) - (t' - e) - e = β' by omega,
        show t' - e + (w : ℤ) = I - (J' + δ - w) by omega, skY (I - (J' + δ - w)) β']
      ring
    rw [sum_congr rfl e1, sum_add_distrib]
    congr 1
    · refine sum_grades (fun p => X p α' * Y I (β' - p)) _ W m fun p ne => ?_
      have x := bX _ _ (left_ne_zero_of_mul ne)
      have y := bY _ _ (right_ne_zero_of_mul ne)
      have l := lowY _ _ (right_ne_zero_of_mul ne)
      omega
    · refine sum_grades (fun p => X p α' * Y β' (I - p)) _ W n fun p ne => ?_
      have x := bX _ _ (left_ne_zero_of_mul ne)
      have y := bY _ _ (right_ne_zero_of_mul ne)
      have l := lowY _ _ (right_ne_zero_of_mul ne)
      omega
  have third : ∑ w ∈ range W, directX h I (J + (t - e) + w)
        * (earlierP h e w (J - e) + earlierP h e w (t - e))
      = ∑ q ∈ range (b + 1), X I q * Y (β - q) α
        + ∑ q ∈ range (a + 1), X I q * Y (α - q) β := by
    have e1 : ∀ w ∈ range W, directX h I (J + (t - e) + w)
          * (earlierP h e w (J - e) + earlierP h e w (t - e))
        = (fun q => X I q * Y (β - q) α) (N - J - t + e - w)
          + (fun q => X I q * Y (α - q) β) (N - J - t + e - w) := by
      intro w _
      unfold directX earlierP
      rw [← hX, ← hY]
      dsimp only
      rw [show (N : ℤ) - (J + (t - e) + w) = N - J - t + e - w by ring,
        show J - e + (w : ℤ) = β - (N - J - t + e - w) by omega,
        show (N : ℤ) - (J - e) - e = α by omega,
        show t - e + (w : ℤ) = α - (N - J - t + e - w) by omega,
        show (N : ℤ) - (t - e) - e = β by omega]
      ring
    rw [sum_congr rfl e1, sum_add_distrib]
    congr 1
    · refine sum_grades (fun q => X I q * Y (β - q) α) _ W b fun q ne => ?_
      have x := bX _ _ (left_ne_zero_of_mul ne)
      have y := bY _ _ (right_ne_zero_of_mul ne)
      have l := lowY _ _ (right_ne_zero_of_mul ne)
      omega
    · refine sum_grades (fun q => X I q * Y (α - q) β) _ W a fun q ne => ?_
      have x := bX _ _ (left_ne_zero_of_mul ne)
      have y := bY _ _ (right_ne_zero_of_mul ne)
      have l := lowY _ _ (right_ne_zero_of_mul ne)
      omega
  rw [sum_add_distrib, sum_add_distrib,
    first J t α β hα hβ (by omega) J0 t0 b c hb hc,
    first t J β α hβ hα (by omega) t0 J0 a c ha hc, third]
  -- skewness matches the two lists of six
  have A1 : ∑ p ∈ range (b + 1), X p α * Y I (β - p)
      = ∑ p ∈ range (b + 1), X α p * Y (β - p) I :=
    sum_congr rfl fun p _ => by rw [skX, skY]; ring
  have C2 : ∑ q ∈ range (b + 1), X I q * Y (β - q) α
      = ∑ q ∈ range (b + 1), X q I * Y α (β - q) :=
    sum_congr rfl fun p _ => by rw [skX, skY]; ring
  have B1 : ∑ p ∈ range (c + 1), X p β * Y α (I - p)
      = ∑ p ∈ range (c + 1), X β p * Y (I - p) α :=
    sum_congr rfl fun p _ => by rw [skX, skY]; ring
  rw [A1, C2]
  have B1' : ∑ p ∈ range (c + 1), X p β * Y α (I - p)
      = ∑ p ∈ range (c + 1), X β p * Y (I - p) α := B1
  rw [B1']
  linear_combination pol

/-- **The promotion form of `eq:direct-row`.**  Once the increments of `Y` are those of the lists
`Q` on the cycle, the grades `b` and above contribute nothing and the third group vanishes, the
direct sums of `DirectTests` cancel. -/
theorem direct_tests (h : Coequal F G N) {b : ℕ} {Q : ℕ → ZMod b → HField}
    (low : ∀ i j, i + j + e < N → SkewExistenceAyb.ent h.turn.xM i j = 0)
    {J t δ : ℤ} (J0 : 0 ≤ J) (JN : J ≤ N) (t0 : 0 ≤ t) (tN : t ≤ N)
    (IN : J + δ + (t - e) ≤ N) (bN : b ≤ N)
    (read : ∀ J' t' : ℤ, J' = J ∧ t' = t ∨ J' = t ∧ t' = J → ∀ w < b,
      directX h (J' + δ - w) J' ≠ 0 →
      earlierP h e w (t' - e + (J' + δ - w)) - earlierP h e w (t' - e)
        = Q w (((t' - e : ℤ) : ZMod b) + ((J' + δ - w : ℤ) : ZMod b))
          - Q w ((t' - e : ℤ) : ZMod b))
    (high : ∀ J' t' : ℤ, J' = J ∧ t' = t ∨ J' = t ∧ t' = J → ∀ w : ℕ, b ≤ w →
      directX h (J' + δ - w) J'
        * (earlierP h e w (t' - e + (J' + δ - w)) - earlierP h e w (t' - e)) = 0)
    (third : ∀ w : ℕ, directX h (J + δ + (t - e)) (J + (t - e) + w)
        * (earlierP h e w (J - e) + earlierP h e w (t - e)) = 0) :
    directSum e Q (directX h) δ J t + directSum e Q (directX h) δ t J = 0 := by
  have row := direct_row h low J0 JN t0 tN IN (W := N + e + b + 1) (by omega)
  have sum : ∀ J' t' : ℤ, J' = J ∧ t' = t ∨ J' = t ∧ t' = J →
      ∑ w ∈ range (N + e + b + 1), directX h (J' + δ - w) J'
          * (earlierP h e w (t' - e + (J' + δ - w)) - earlierP h e w (t' - e))
        = directSum e Q (directX h) δ J' t' := by
    intro J' t' hp
    rw [← sum_subset (range_subset_range.2 (show b ≤ N + e + b + 1 by omega))
      (fun w _ hw => high J' t' hp w (by simpa using hw))]
    refine sum_congr rfl fun w hw => ?_
    by_cases ne : directX h (J' + δ - w) J' = 0
    · rw [ne, zero_mul, zero_mul]
    · rw [read J' t' hp w (mem_range.1 hw) ne]
  rw [sum_add_distrib, sum_add_distrib, sum J t (.inl ⟨rfl, rfl⟩), sum t J (.inr ⟨rfl, rfl⟩),
    sum_eq_zero fun w _ => third w, add_zero] at row
  exact row

/-- **`eq:direct-mirror`.**  Skewness sends `(x, J)` to `(N-J, N-x)`; `head` and `slab` carry
that position back to the first strip and to the slab, and `cross` is the after-cut.  A nonzero
entry then has a mirrored one with the same reach and row `c - J` modulo `b`, unless its column
is already on phase. -/
theorem mirror_of_translation (h : Coequal F G N) {b c : ℕ} (cb : c < b)
    (head : ∀ x J : ℤ, 0 < x → x ≤ J → J < c →
      directX h (N - J) (N - x) = directX h (c - J) (c - x))
    (slab : ∀ x J : ℤ, c < x → x ≤ J → J < b →
      directX h (N - J) (N - x) = directX h (b + c - J) (b + c - x))
    (cross : ∀ x J : ℤ, x ≤ c → (c : ℤ) < J → J < b → directX h x J = 0)
    {x J : ℤ} (J1 : 1 ≤ J) (Jb : J < b) (ne : directX h x J ≠ 0) (reach : 0 < J - x) :
    (b : ℤ) ∣ c - J ∨ ∃ x' J' : ℤ, directX h x' J' ≠ 0 ∧ J' - x' = J - x ∧
      (b : ℤ) ∣ x' - (c - J) ∧ 1 ≤ J' ∧ J' ≤ b := by
  have x0 : 0 < x := by
    have pos := (zent_ne ne).1
    rcases pos.lt_or_eq with h0 | h0
    · exact h0
    refine absurd ?_ ne
    subst h0
    rw [directX, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl]
    by_cases hj : 0 ≤ (N : ℤ) - J
    · rw [show (N : ℤ) - J = (((N : ℤ) - J).toNat : ℤ) by omega, zent_nat]
      unfold SkewExistenceAyb.ent
      split_ifs
      exacts [h.xM_zero_row _, rfl]
    · exact ite_eq_right fun hh => hj hh.2
  have flip : directX h (N - J) (N - x) ≠ 0 := by
    intro h0
    rw [skew_physical, h0, neg_zero] at ne
    exact ne rfl
  rcases lt_trichotomy J c with hJ | rfl | hJ
  · refine .inr ⟨c - J, c - x, ?_, by ring, by simp, by omega, by omega⟩
    rwa [head x J x0 (by omega) hJ] at flip
  · exact .inl (by simp)
  · have cx : (c : ℤ) < x := by
      by_contra hx
      exact ne (cross x J (by omega) hJ Jb)
    refine .inr ⟨b + c - J, b + c - x, ?_, by ring, ?_, by omega, by omega⟩
    · rwa [slab x J cx (by omega) Jb] at flip
    · rw [show (b : ℤ) + c - J - (c - J) = b by ring]

/-- **`eq:direct-corners` for the two words.**  The inputs from the domains are the lag, the
direct visible support on `d`, the true cuts before `b` on the two words, the two
  translations of the direct
comparison and its after-cut, and the reading of the earlier increments from the
lists, and the vanishing of the grades from `b` on and of the third group of `eq:direct-row`. -/
theorem direct_corners_of_words {b : ℕ} [NeZero b] {Q : ℕ → ZMod b → HField} {t : ℕ → ℕ}
  {d c k : ℕ}
    (h : Coequal F G N)
    (low : ∀ i j, i + j + e < N → SkewExistenceAyb.ent h.turn.xM i j = 0)
    (cb : c < b) (room : 2 * b ≤ N)
    (hQ : SkewExistenceAyb.Slab.SlabLists b d c e Q) (t0 : t 0 = d) (tlast : t (k + 1) = b)
    (succ : ∀ i ≤ k, SkewExistenceAyb.Slab.IsSucc c e Q (t i) (t (i + 1)))
    (near : ∀ x J, directX h x J ≠ 0 → J - x < b)
    (base : ∀ x J : ℤ, 1 ≤ J → J < b → x ≤ J → directX h x J ≠ 0 →
      (d : ℤ) ∣ x ∧ (d : ℤ) ∣ c - J)
    (cutF : IsCut F (b - 1)) (cutG : IsCut G (b - 1))
    (head : ∀ x J : ℤ, 0 < x → x ≤ J → J < c →
      directX h (N - J) (N - x) = directX h (c - J) (c - x))
    (slab : ∀ x J : ℤ, c < x → x ≤ J → J < b →
      directX h (N - J) (N - x) = directX h (b + c - J) (b + c - x))
    (cross : ∀ x J : ℤ, x ≤ c → (c : ℤ) < J → J < b → directX h x J = 0)
    (read : ∀ i ≤ k, ∀ δ J s : ℤ, δ < -((c % t i : ℕ) : ℤ) → 1 ≤ J → J ≤ b → 1 ≤ s → s ≤ b →
      ∀ w < b, directX h (J + δ - w) J ≠ 0 →
      earlierP h e w (s - e + (J + δ - w)) - earlierP h e w (s - e)
        = Q w (((s - e : ℤ) : ZMod b) + ((J + δ - w : ℤ) : ZMod b))
          - Q w ((s - e : ℤ) : ZMod b))
    (high : ∀ i ≤ k, ∀ δ J s : ℤ, δ < -((c % t i : ℕ) : ℤ) → 1 ≤ J → J ≤ b → 1 ≤ s → s ≤ b →
      ∀ w : ℕ, b ≤ w → directX h (J + δ - w) J
        * (earlierP h e w (s - e + (J + δ - w)) - earlierP h e w (s - e)) = 0)
    (third : ∀ i ≤ k, ∀ δ J s : ℤ, δ < -((c % t i : ℕ) : ℤ) → 1 ≤ J → J ≤ b → 1 ≤ s → s ≤ b →
      (t i : ℤ) ∣ c - J → ¬(t i : ℤ) ∣ s - e + c + δ → ∀ w : ℕ,
      directX h (J + δ + (s - e)) (J + (s - e) + w)
        * (earlierP h e w (J - e) + earlierP h e w (s - e)) = 0)
    {x J : ℕ} (hx : 0 < x) (hxJ : x ≤ J) (J0 : J < b) (ne : directX h x J ≠ 0) :
    ∃ i ≤ k, J = x + c % t i ∧ t i ∣ x := by
  refine direct_corners_of_rows (miss := fun _ => (c : ℤ)) hQ t0 tlast succ near base
    (fun x hx => column_cut h hQ.b_pos (by omega) cutF cutG (by omega))
    (fun x J J1 Jb ne reach => mirror_of_translation h cb head slab cross J1 Jb ne (by omega))
    (fun i hi δ J s _ δR J1 Jb s1 sb Jz sz _ => ?_) (fun i _ => by simp) hx hxJ J0 ne
  have δ0 : δ < 0 := by omega
  refine direct_tests h low (J := J) (t := s) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun J' s' hp w wb ne => ?_) (fun J' s' hp w wb => ?_)
    (fun w => third i hi δ J s δR J1 Jb s1 sb Jz sz w)
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact read i hi δ J' s' δR J1 Jb s1 sb w wb ne
    · exact read i hi δ J' s' δR s1 sb J1 Jb w wb ne
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact high i hi δ J' s' δR J1 Jb s1 sb w wb
    · exact high i hi δ J' s' δR s1 sb J1 Jb w wb

/-- The hypothesis `low` of `direct_row` holds for every coequal pair at `e = N`. -/
example (h : Coequal F G N) :
    ∀ i j, i + j + N < N → SkewExistenceAyb.ent h.turn.xM i j = 0 :=
  fun i j hij => absurd hij (by omega)

end SkewExistenceAyb.LastCol
