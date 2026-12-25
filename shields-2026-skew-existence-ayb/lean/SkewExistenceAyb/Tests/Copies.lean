/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.ShortDescent
import SkewExistenceAyb.Tests.Strip

/-!
# `eq:nested-intervals` for a pair of words, with end strips of length `b`

* `zero_line_trunc`: the zero-shift line with the profiles compared only below the offset at which
  the longer entries vanish.
* `upper_chain_of_copies`: `eq:nested-intervals` from the end copies; above `c` they are copies of
  strips of length `b`.  The identity within `3b + c` of the closing end is a hypothesis.
* `upper_chain_of_items`: for `c < d`, the copies and the end vanishings derived from a positive
  item at each end (the first two comparisons of `prop:upper-chain`).
-/

namespace SkewExistenceAyb.Tests.Short

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {l b d c Tm q q' N x x' T n : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

/-- **The zero-shift equation, truncated**: the longer entries vanish from the offset `n` on, and
the profiles of the two placements agree below it. -/
theorem zero_line_trunc {A B : Diagram} (h : Coequal A B N)
    (hreach : ∀ i k, i + k + 0 < N → SkewExistenceAyb.ent h.xM i k = 0) (hT : 0 < T)
    (hx : x + T ≤ N) (hx' : x' + T ≤ N) (hn : 0 < n)
    (ends : ∀ u < n, yI h (x + T + u) (x + T) = yI h (x' + T + u) (x' + T))
    (starts : ∀ a < n, a ≤ x → a ≤ x' → yI h x (x - a) = yI h x' (x' - a))
    (longC : ∀ s, 0 < s → cI h x (x + T + s) = cI h x' (x' + T + s))
    (longO : ∀ s, 0 < s → cI h (x - s) (x + T) = cI h (x' - s) (x' + T))
    (farC : ∀ s, n ≤ s → cI h x (x + T + s) = 0)
    (farO : ∀ s, n ≤ s → cI h (x - s) (x + T) = 0) :
    (yI h x x + yI h (x + T) (x + T)) * (cI h x (x + T) - cI h x' (x' + T)) = 0 := by
  have h1 := idempotence_upper h hreach (x := x) (j := x + T) (by omega) hx
  have h2 := idempotence_upper h hreach (x := x') (j := x' + T) (by omega) hx'
  have row0 : ∀ z s k, z < s → cI h (z - s) k = 0 := fun z s k hz => by
    unfold cI
    rw [show z - s = 0 by omega, ent_cM_row_zero]
  have a0 : ∀ j, alphaC h 0 j = yI h j j := fun j => by
    unfold alphaC
    rw [sum_range_one, constantCoeff_heatW, one_mul, add_zero]
  have b0 : ∀ z, betaC h 0 z = yI h z z := fun z => by
    unfold betaC
    rw [sum_range_one, constantCoeff_heatW, one_mul, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
  have d0 : yI h x x = yI h x' x' := by
    simpa using starts 0 hn (Nat.zero_le _) (Nat.zero_le _)
  have e0 : yI h (x + T) (x + T) = yI h (x' + T) (x' + T) := by simpa using ends 0 hn
  have closing : ∑ s ∈ range N, cI h x (x + T + (s + 1)) * alphaC h (s + 1) (x + T)
      = ∑ s ∈ range N, cI h x' (x' + T + (s + 1)) * alphaC h (s + 1) (x' + T) := by
    refine sum_congr rfl fun s _ => ?_
    rw [← longC _ (Nat.succ_pos s)]
    by_cases hs : n ≤ s + 1
    · rw [farC _ hs, zero_mul, zero_mul]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    have := mem_range.1 hu
    rw [ends u (by omega)]
  have opening : ∑ s ∈ range N, cI h (x - (s + 1)) (x + T) * betaC h (s + 1) x
      = ∑ s ∈ range N, cI h (x' - (s + 1)) (x' + T) * betaC h (s + 1) x' := by
    refine sum_congr rfl fun s _ => ?_
    rw [← longO _ (Nat.succ_pos s)]
    by_cases hs : n ≤ s + 1
    · rw [farO _ hs, zero_mul, zero_mul]
    by_cases hc : x < s + 1 ∨ x' < s + 1
    · have z1 : cI h (x - (s + 1)) (x + T) = 0 := by
        rcases hc with hc | hc
        · exact row0 _ _ _ hc
        · rw [longO _ (Nat.succ_pos s), row0 _ _ _ hc]
      rw [z1, zero_mul, zero_mul]
    push Not at hc
    congr 1
    refine sum_congr rfl fun a ha => ?_
    have := mem_range.1 ha
    rw [ite_eq_left (show a ≤ x by omega), ite_eq_left (show a ≤ x' by omega),
      starts a (by omega) (by omega) (by omega)]
  rw [sum_range_succ', sum_range_succ' (fun s => cI h (x - s) (x + T) * betaC h s x), closing,
    opening] at h1
  rw [sum_range_succ', sum_range_succ' (fun s => cI h (x' - s) (x' + T) * betaC h s x')] at h2
  simp only [add_zero, Nat.sub_zero, a0, b0] at h1 h2
  rw [← d0, ← e0] at h2
  linear_combination h1 - h2

/-- The individual entry of the rotated word is that of the reflected interval. -/
lemma cI_rot (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0) {z T : ℕ}
    (hz : z + T ≤ l) : cI h.rot z (z + T) = cI h (l - z - T) (l - z) := by
  rw [← board_ent_eq h.rot (reach_rot hreach) (s := z) (t := (z + T : ℕ)) rfl rfl hz,
    ent_board_rot]
  exact board_ent_eq h hreach (by omega) (by omega) (by omega)

lemma diffZ_supp (h : Coequal F₀ G l) {T y : ℕ} (hne : diffZ h b T y ≠ 0) :
    Valid l b T y := by
  unfold diffZ at hne
  split_ifs at hne with c
  · exact c
  · exact absurd rfl hne

lemma diffZ_valid (h : Coequal F₀ G l) {T y : ℕ} (hv : Valid l b T y) :
    diffZ h b T y = cI h y (y + T) - cI h (y + b) (y + b + T) :=
  ite_eq_left hv

/-- The difference of the rotated pair is minus the turned difference. -/
lemma diffZ_rot (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0) (T y : ℕ) :
    diffZ h.rot b T y = -flip l b (diffZ h b) T y := by
  by_cases hv : Valid l b T y
  swap
  · have e1 : diffZ h.rot b T y = 0 := ite_eq_right hv
    have e2 : flip l b (diffZ h b) T y = 0 := ite_eq_right hv
    rw [e1, e2, neg_zero]
  have hv' := hv
  unfold Valid at hv'
  rw [diffZ_valid h.rot hv, flip_valid hv, diffZ_valid h (valid_flip hv),
    cI_rot h hreach (by omega), cI_rot h hreach (by omega),
    show l - b - T - y + T = l - (y + b) by omega,
    show l - b - T - y + b = l - y - T by omega,
    show l - y - T + T = l - y by omega,
    show l - b - T - y = l - (y + b) - T by omega]
  ring

/-- The sum of `eq:nested-upper-law` at one test. -/
noncomputable def lawSum [NeZero b] (l : ℕ) (F : ℕ → ZMod b → HField) (D : ℕ → ℕ → HField)
    (T x : ℕ) (r : ZMod b) : HField :=
  ∑ u ∈ range (l + 1),
    ((F u ((x : ZMod b) + r) - F u (r + u)) * D (T + u) (x - u)
      + (F u ((x : ZMod b) + T + u) + F u (r + u)) * D (T + u) (x + upShift r))

/-- **`eq:nested-intervals` for a pair of words, from the end copies.**  `periodic`, `stripL`,
`stripR`: the profiles at proper positions and the vanishing in the end strips, which give
`eq:nested-upper-law` away from the closing end; `near`, `nearT`: the same identity within
`3b + c` of that end, for the difference and the turned difference; `left`, `right`: the copies of
the end strips, of length `b` above `c`. -/
theorem upper_chain_of_copies [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c) (hl : 6 * b + 2 * c ≤ l)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (stripL : ∀ y R, 0 < y → y < b → b + c < R → cI h y (y + R) = 0)
    (stripR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot y (y + R) = 0)
    (near : ∀ T x (r : ZMod b), c % d < T → Id l b c T x → l ≤ x + 3 * b + c →
      lawSum l F (diffZ h b) T x r = 0)
    (nearT : ∀ T x (r : ZMod b), c % d < T → Id l b c T x → l ≤ x + 3 * b + c →
      lawSum l F (flip l b (diffZ h b)) T x r = 0)
    (long : ∀ y T : ℕ, b ≤ T → 0 < y → y + T < l → cI h y (y + T) ≠ 0 →
      (y : ZMod d) = 0 ∧ (T : ZMod d) = c)
    (hbTm : b ≤ Tm) (big : ∀ T y : ℕ, diffZ h b T y ≠ 0 → T ≤ Tm)
    (hq : b ∣ q) (hq' : b ∣ q') (hmq : b + (c - c % d) ≤ q) (hmq' : b + (c - c % d) ≤ q')
    (hlq : q + Tm + 2 * b + 2 * c ≤ l) (hlq' : q' + Tm + 2 * b + 2 * c ≤ l)
    (left : ∀ y T : ℕ, c % d < T → T ≤ Tm → 0 < y → y < b + (c - T) →
      cI h y (y + T) = cI h (y + q) (y + q + T))
    (right : ∀ y T : ℕ, c % d < T → T ≤ Tm → y + T < l → l < y + T + (b + (c - T)) →
      cI h y (y + T) = cI h (y - q') (y - q' + T))
    (cuts : 2 * (c % d) = d → ∃ A C : ℕ, IsCut F₀ A ∧ IsCut F₀ C ∧ (A : ZMod b) = 0 ∧
      (C : ZMod b) = c ∧ 2 * b ≤ A ∧ A + c < C ∧ C + 2 * b ≤ l)
    (twin : ∀ T : ℕ, c % d < T → T ≤ c → T < b → 2 * (c % d) = d → (T : ZMod d) = c →
      ∃ y k, 0 < k ∧ b + (c - T) ≤ y ∧ y + k * b + T + (b + (c - T)) ≤ l ∧ (y : ZMod d) = c ∧
        cI h y (y + T) = cI h (y + k * b) (y + k * b + T))
    {D : ℕ} (hD : Grid c d F D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l)
    (hT : c % d < T) (hne : cI h y (y + T) ≠ cI h (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have shiftb : ∀ z : ℕ, ((z + b : ℕ) : ZMod b) = z := fun z => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have bd : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdb
  set Δ := diffZ h b with hΔ
  have supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y := fun T y => diffZ_supp h
  -- the tests
  have hO : ∀ {n : ℕ} (hn : n ∣ b), Ordered (c % d) hn l c (l + 1) F Δ := by
    intro n hn T x r hT hx _ _
    change lawSum l F Δ T x r = 0
    by_cases hr : x + 3 * b + c < l
    · have hx' := hx
      unfold Id at hx'
      exact ordered_of_strips h hreach periodic stripL stripR (by omega) hx.1 hr (by omega) r
    · exact near T x r hT hx (by omega)
  have rarm : ∀ u i, (h.rot.board 0 (reach_rot hreach)).arm u i
      = -(h.board 0 hreach).arm u i := by
    intro u i
    change armF (SkewExistenceAyb.ent h.rot.xM) l 0 u i
      = -armF (SkewExistenceAyb.ent h.xM) l 0 u i
    unfold armF
    split_ifs
    · rw [h.ent_rot]
    · rw [neg_zero]
  have hO' : ∀ {n : ℕ} (hn : n ∣ b), Ordered (c % d) hn l c (l + 1) F (flip l b Δ) := by
    intro n hn T x r hT hx _ _
    change lawSum l F (flip l b Δ) T x r = 0
    by_cases hr : x + 3 * b + c < l
    swap
    · exact nearT T x r hT hx (by omega)
    have hx' := hx
    unfold Id at hx'
    have stripRR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot.rot y (y + R) = 0 := by
      intro y R h1 h2 h3
      by_cases h4 : l ≤ y + R
      · unfold cI
        rw [show l - (y + R) = 0 by omega]
        exact ent_cM_col_zero _ _ _
      have k := cI_rot h.rot (reach_rot hreach) (z := y) (T := R) (by omega)
      have k' := cI_rot h hreach (z := l - y - R) (T := R) (by omega)
      rw [show l - y - R + R = l - y by omega] at k'
      rw [k, k', show l - (l - y - R) - R = y by omega,
        show l - (l - y - R) = y + R by omega]
      exact stripL y R h1 h2 h3
    have key := ordered_of_strips (F := fun u r => -F u r) h.rot (reach_rot hreach)
      (fun u i hu hi => by rw [rarm, periodic u i hu hi]) stripR stripRR
      (T := T) (x := x) (by omega) hx.1 hr (by omega) r
    refine Eq.trans (sum_congr rfl fun u _ => ?_) key
    rw [diffZ_rot h hreach, diffZ_rot h hreach, ← hΔ]
    ring
  have row0 : ∀ p, cI h 0 p = 0 := fun p => ent_cM_row_zero _ _ _
  have col0 : ∀ x p, l ≤ p → cI h x p = 0 := fun x p hp => by
    unfold cI
    rw [show l - p = 0 by omega]
    exact ent_cM_col_zero _ _ _
  have priv : ∀ x T : ℕ, b ≤ T → (x : ZMod d) ≠ 0 → cI h x (x + T) = 0 := by
    intro x T hT hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · exact row0 _
    by_cases h1 : l ≤ x + T
    · exact col0 _ _ h1
    by_contra hc
    exact hx (long x T hT hx0 (by omega) hc).1
  have longd : ∀ T, b ≤ T → CompAt d c Δ T := by
    intro T hT z hne'
    have hz := supp _ _ hne'
    have e : ((z + b : ℕ) : ZMod d) = z := by rw [Nat.cast_add, bd, add_zero]
    rw [hΔ, diffZ_valid h hz] at hne'
    unfold Valid at hz
    by_cases h1 : cI h z (z + T) = 0
    · have h2 : cI h (z + b) (z + b + T) ≠ 0 := by
        intro h2
        exact hne' (by rw [h1, h2, sub_zero])
      obtain ⟨a1, a2⟩ := long (z + b) T hT (by omega) (by omega) h2
      exact ⟨e ▸ a1, a2⟩
    · exact long z T hT hz.1 (by omega) h1
  -- every nonzero difference is seen at an inner start
  have rep : Represented (c % d) l b c Tm Δ := by
    intro T z hT hTm hz hne'
    have qb : (q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq
    have qb' : (q' : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq'
    rw [hΔ, diffZ_valid h hz] at hne'
    unfold Valid at hz
    set m := b + (c - T) with hm
    have copy : ∀ p : ℕ, 0 < p → p + T < l → ∃ a : ℕ, m ≤ a ∧ a + T + m ≤ l ∧
        (a : ZMod b) = p ∧ cI h p (p + T) = cI h a (a + T) := by
      intro p hp hpl
      by_cases h1 : p < m
      · exact ⟨p + q, by omega, by omega, by rw [Nat.cast_add, qb, add_zero],
          left p T hT hTm hp h1⟩
      by_cases h2 : p + T + m ≤ l
      · exact ⟨p, by omega, h2, rfl, rfl⟩
      exact ⟨p - q', by omega, by omega,
        by rw [Nat.cast_sub (by omega), qb', sub_zero], right p T hT hTm hpl (by omega)⟩
    obtain ⟨a1, m1, n1, r1, e1⟩ := copy z hz.1 (by omega)
    obtain ⟨a2, m2, n2, r2, e2⟩ := copy (z + b) (by omega) (by omega)
    rw [e1, e2] at hne'
    rw [shiftb] at r2
    -- two inner starts of one residue with different entries have a nonzero step between them
    have chain : ∀ k a : ℕ, m ≤ a → a + k * b + T + m ≤ l →
        cI h a (a + T) ≠ cI h (a + k * b) (a + k * b + T) →
        ∃ w, Inner l b c T w ∧ (w : ZMod b) = a ∧ Δ T w ≠ 0 := by
      intro k
      induction k with
      | zero =>
        intro a _ _ h0
        exact absurd (by rw [Nat.zero_mul, Nat.add_zero]) h0
      | succ k ih =>
        intro a ha hak h0
        have ek : a + (k + 1) * b = a + b + k * b := by rw [Nat.succ_mul]; omega
        rw [Nat.succ_mul] at hak
        by_cases hstep : cI h a (a + T) = cI h (a + b) (a + b + T)
        · obtain ⟨w, w1, w2, w3⟩ := ih (a + b) (by omega) (by omega)
            (by rw [← hstep, ← ek]; exact h0)
          exact ⟨w, w1, by rw [w2, shiftb], w3⟩
        have hI : Inner l b c T a := by
          unfold Inner
          omega
        refine ⟨a, hI, rfl, ?_⟩
        rw [hΔ, diffZ_valid h (hI.valid hb0)]
        exact sub_ne_zero.2 hstep
    have mods : a1 % b = a2 % b := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by rw [r1, r2])
    have between : ∀ s t : ℕ, s ≤ t → s % b = t % b → ∃ k, t = s + k * b := by
      intro s t hst hm'
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hst).1 hm'
      exact ⟨k, by rw [mul_comm]; omega⟩
    rcases le_total a1 a2 with h12 | h12
    · obtain ⟨k, hk⟩ := between a1 a2 h12 mods
      obtain ⟨w, w1, w2, w3⟩ := chain k a1 m1 (by rw [← hk]; exact n2)
        (by rw [← hk]; exact sub_ne_zero.1 hne')
      exact ⟨w, w1, w2.trans r1, w3⟩
    · obtain ⟨k, hk⟩ := between a2 a1 h12 mods.symm
      obtain ⟨w, w1, w2, w3⟩ := chain k a2 m2 (by rw [← hk]; exact n1)
        (by rw [← hk]; exact (sub_ne_zero.1 hne').symm)
      exact ⟨w, w1, w2.trans r2, w3⟩
  -- the zero-shift line
  have hZ : Line (c % d) c l b B Δ := by
    intro T x hT hTb ih hxb hxl hp hend
    have yarm : ∀ p u : ℕ, p ≤ l → yI h (p + u) p = (h.board 0 hreach).arm u (p + u) := by
      intro p u hp
      change _ = armF (SkewExistenceAyb.ent h.xM) l 0 u (p + u)
      rw [armF, ite_eq_left (by omega), show l + u - 0 - (p + u) = l - p by omega]
      rfl
    have T0 : 0 < T := by omega
    have xv : Valid l b T x := by
      unfold Valid
      omega
    have ends : ∀ u < b - T, yI h (x + T + u) (x + T) = yI h (x + b + T + u) (x + b + T) := by
      intro u hu
      rw [yarm _ _ (by omega), yarm _ _ (by omega), periodic _ _ (by omega) (by omega),
        periodic _ _ (by omega) (by omega), show x + b + T + u = x + T + u + b by omega, shiftb]
    have starts : ∀ s < b - T, s ≤ x → s ≤ x + b →
        yI h x (x - s) = yI h (x + b) (x + b - s) := by
      intro s hs h1 h2
      have e1 := yarm (x - s) s (by omega)
      have e2 := yarm (x + b - s) s (by omega)
      rw [Nat.sub_add_cancel h1] at e1
      rw [Nat.sub_add_cancel h2] at e2
      rw [e1, e2, periodic _ _ (by omega) (by omega), periodic _ _ (by omega) (by omega),
        shiftb]
    have xb : ((x + b : ℕ) : ZMod d) = x := by rw [Nat.cast_add, bd, add_zero]
    have farC : ∀ s, b - T ≤ s → ∀ z : ℕ, (z : ZMod d) = x → cI h z (z + T + s) = 0 := by
      intro s hs z ez
      rw [Nat.add_assoc]
      exact priv _ _ (by omega) (by rwa [ez])
    have farO : ∀ s, b - T ≤ s → ∀ z : ℕ, ((z + T : ℕ) : ZMod d) = (x : ZMod d) + T →
        z + T < l → cI h (z - s) (z + T) = 0 := by
      intro s hs z ez hz
      by_cases hsz : s ≤ z
      swap
      · rw [show z - s = 0 by omega, row0]
      rcases Nat.eq_zero_or_pos (z - s) with e0 | e0
      · rw [e0, row0]
      by_contra hc
      rw [show z + T = z - s + (T + s) by omega] at hc
      have a := long (z - s) (T + s) (by omega) e0 (by omega) hc
      apply hend
      rw [← ez, show z + T = z - s + (T + s) by omega, Nat.cast_add, a.1, a.2, zero_add]
    have eC : ((x + T : ℕ) : ZMod d) = (x : ZMod d) + T := by rw [Nat.cast_add]
    have eO : ((x + b + T : ℕ) : ZMod d) = (x : ZMod d) + T := by rw [Nat.cast_add, xb]
    have longC : ∀ s, 0 < s → cI h x (x + T + s) = cI h (x + b) (x + b + T + s) := by
      intro s hs
      by_cases hs' : b - T ≤ s
      · rw [farC s hs' x rfl, farC s hs' (x + b) xb]
      have hv : Valid l b (T + s) x := by
        unfold Valid
        omega
      have z : Δ (T + s) x = 0 := (ih _ (by omega)).zero _ (Or.inl hp)
      rw [hΔ, diffZ_valid h hv, ← Nat.add_assoc, ← Nat.add_assoc] at z
      exact sub_eq_zero.1 z
    have longO : ∀ s, 0 < s → cI h (x - s) (x + T) = cI h (x + b - s) (x + b + T) := by
      intro s hs
      by_cases hs' : b - T ≤ s
      · rw [farO s hs' x eC (by omega), farO s hs' (x + b) eO (by omega)]
      have hv : Valid l b (T + s) (x - s) := by
        unfold Valid
        omega
      have z : Δ (T + s) (x - s) = 0 := by
        refine (ih _ (by omega)).zero _ (Or.inr ?_)
        have er : ((x - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]
          ring
        rwa [er]
      rw [hΔ, diffZ_valid h hv, show x - s + (T + s) = x + T by omega,
        show x - s + b = x + b - s by omega,
        show x + b - s + (T + s) = x + b + T by omega] at z
      exact sub_eq_zero.1 z
    have key := zero_line_trunc h hreach (x := x) (x' := x + b) (n := b - T) T0 (by omega)
      (by omega) (by omega) ends starts longC longO (fun s hs => farC s hs x rfl)
      (fun s hs => farO s hs x eC (by omega))
    have d0 : yI h x x = B x := by
      have e := yarm x 0 (by omega)
      rw [Nat.add_zero] at e
      rw [e, periodic _ _ (by omega) (by omega), L.leading, map_natCast]
    have dT : yI h (x + T) (x + T) = -B ((c : ZMod d) - T - x) := by
      have e := yarm (x + T) 0 (by omega)
      rw [Nat.add_zero] at e
      rw [e, periodic _ _ (by omega) (by omega), L.leading, map_natCast, Nat.cast_add, sub_sub,
        add_comm (T : ZMod d), L.refl, neg_neg]
    rw [d0, dT] at key
    rw [hΔ, diffZ_valid h xv]
    linear_combination key
  -- the descent at `d`
  have base : ∀ T, c % d < T → CompAt d c Δ T := by
    intro T hT
    refine compared_short (U := l + 1) L hdb' (by omega) hlc hl supp (hO hdb) (hO' hdb) hZ
      (fun T z h0 _ hz hne' => rep T z h0 (by omega) hz hne') longd
      (fun T y => cI h y (y + T)) (fun T y hv => diffZ_valid h hv)
      (fun T h1 h2 h3 h4 => ?_) T hT
    by_cases hcT : T ≤ c
    · exact twin T h1 hcT h2 h3 h4
    obtain ⟨A, C, cutA, cutC, hA, hC, hbA, hAC, hCl⟩ := cuts h3
    have hρ := Nat.mod_lt c hd0
    have ρc : ((c % d : ℕ) : ZMod d) = c := ZMod.natCast_mod c d
    have twoρ : (c : ZMod d) + c = 0 := by
      rw [← ρc, ← Nat.cast_add, ← two_mul, h3, ZMod.natCast_self]
    have hTc : c + d ≤ T := by
      have m : c ≡ T [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h4.symm
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 m)
      omega
    have hρc : c % d ≤ c := Nat.mod_le _ _
    have hdvd : b ∣ C - c - A := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hA, hC, sub_self, sub_zero]
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by
      rw [e, mul_zero] at hk
      omega
    have e1 : A - c % d + k * b = C - c - c % d := by
      rw [mul_comm]
      omega
    refine ⟨A - c % d, k, hk0, by omega, by omega, ?_, ?_⟩
    · have dA : (A : ZMod d) = 0 := by
        have := congrArg (ZMod.castHom hdb (ZMod d)) hA
        rwa [map_natCast, map_zero] at this
      rw [Nat.cast_sub (by omega), dA, ρc]
      linear_combination -twoρ
    · have z : ∀ (c' y : ℕ), IsCut F₀ c' → y ≤ c' → c' < y + T → y + T ≤ l →
          cI h y (y + T) = 0 := fun c' y hc' a1 a2 a3 =>
        cM_eq_zero_of_cut h.left h.span_left hc' a1 a2 a3
      rw [e1, z A _ cutA (by omega) (by omega) (by omega),
        z C _ cutC (by omega) (by omega) (by omega)]
  -- the growth
  have refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w := by
    intro i hi w
    set j := b + (w - (b : ZMod b)).val with hj
    have j1 : b ≤ j := Nat.le_add_right _ _
    have j2 : j < b + b := Nat.add_lt_add_left (ZMod.val_lt _) _
    have jw : (j : ZMod b) = w := by
      rw [hj, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have e := (h.board 0 hreach).arm_skew (u := i) (i := l + i - j) (j := j)
      (by change l + i - j + j + 0 = l + i; omega)
    rw [periodic _ _ (by omega) (by omega), periodic _ _ (by omega) (by omega),
      Nat.cast_sub (by omega), Nat.cast_add, hlc, jw] at e
    exact e
  have hΔne : Δ T y ≠ 0 := by
    rw [hΔ, diffZ_valid h ⟨hy, hyl⟩]
    exact sub_ne_zero.2 hne
  exact confined_short (U := l + 1) (Tm := Tm) (hdb := hdb) (by omega) hlc supp (hO _) (hO' _)
    refl base big rep hD T y hT hΔne

/-- **The first two comparisons of `prop:upper-chain` at `c < d`.**  A positive item at each end,
with offset `A`, `A'` a multiple of `b`, gauges one below `b` and items of width at most `b + c`
in its first `b` positions: the end copies and end vanishings of `upper_chain_of_copies` follow,
and no `twin` is needed. -/
theorem upper_chain_of_items [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcd : c < d)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c) (hl : 6 * b + 2 * c ≤ l)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {A A' K K' : ℕ} {E E' : Diagram} (hI : ItemOf F₀ A K E) (hn : b ≤ K)
    (hU : ∀ k < b, uA hI.connected k = uA h.left k)
    (hUt : ∀ k < b, uA (isConnectedSkew_rotate hI.connected) k
      = uA (isConnectedSkew_rotate h.left) k)
    (width : ∀ a e, IsPositiveItem (wordX E) (wordY E) a e → a < b → e < K → e - a ≤ b + c)
    (hI' : ItemOf (rotate F₀) A' K' E') (hn' : b ≤ K')
    (hU' : ∀ k < b, uA hI'.connected k = uA h.rot.left k)
    (hUt' : ∀ k < b, uA (isConnectedSkew_rotate hI'.connected) k
      = uA (isConnectedSkew_rotate h.rot.left) k)
    (width' : ∀ a e, IsPositiveItem (wordX E') (wordY E') a e → a < b → e < K' → e - a ≤ b + c)
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A')
    (hlA : A + Tm + 2 * b + 2 * c ≤ l) (hlA' : A' + Tm + 2 * b + 2 * c ≤ l)
    (near : ∀ T x (r : ZMod b), c < T → Id l b c T x → l ≤ x + 3 * b + c →
      lawSum l F (diffZ h b) T x r = 0)
    (nearT : ∀ T x (r : ZMod b), c < T → Id l b c T x → l ≤ x + 3 * b + c →
      lawSum l F (flip l b (diffZ h b)) T x r = 0)
    (long : ∀ y T : ℕ, b ≤ T → 0 < y → y + T < l → cI h y (y + T) ≠ 0 →
      (y : ZMod d) = 0 ∧ (T : ZMod d) = c)
    (hbTm : b ≤ Tm) (big : ∀ T y : ℕ, diffZ h b T y ≠ 0 → T ≤ Tm)
    (cuts : 2 * c = d → ∃ P Q : ℕ, IsCut F₀ P ∧ IsCut F₀ Q ∧ (P : ZMod b) = 0 ∧
      (Q : ZMod b) = c ∧ 2 * b ≤ P ∧ P + c < Q ∧ Q + 2 * b ≤ l)
    {D : ℕ} (hD : Grid c d F D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l)
    (hT : c < T) (hne : cI h y (y + T) ≠ cI h (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have ec : c % d = c := Nat.mod_eq_of_lt hcd
  have m0 : ∀ T, c < T → b + (c - T) = b := fun T h => by omega
  refine upper_chain_of_copies (q := A) (q' := A') (Tm := Tm) L hdb' h hreach hlc hl periodic
    (fun y R h1 h2 h3 => strip_entry_eq_zero h.left h.span_left hI hn hU width h1 h2 h3)
    (fun y R h1 h2 h3 =>
      strip_entry_eq_zero h.rot.left h.rot.span_left hI' hn' hU' width' h1 h2 h3)
    (fun T x r a => near T x r (ec ▸ a)) (fun T x r a => nearT T x r (ec ▸ a)) long hbTm big
    hA hA' (by omega) (by omega) hlA hlA' (fun y T h1 h2 h3 h4 => ?_)
    (fun y T h1 h2 h3 h4 => ?_) (fun e => cuts (ec ▸ e)) (fun T h1 h2 => by omega)
    hD y T hy hyl (by rwa [ec]) hne
  · rw [ec] at h1
    rw [m0 T h1] at h4
    have k := first_strip_copy_all h.left h.span_left hI hn hU hUt width (x := y) (T := T)
      h3 h4 (by omega) (by omega) (by omega)
    unfold cI
    rw [Nat.add_comm y A]
    exact k
  · rw [ec] at h1
    rw [m0 T h1] at h4
    have k := first_strip_copy_all h.rot.left h.rot.span_left hI' hn' hU' hUt' width'
      (x := l - y - T) (T := T) (by omega) (by omega) (by omega) (by omega) (by omega)
    change cI h.rot (l - y - T) (l - y - T + T)
      = cI h.rot (A' + (l - y - T)) (A' + (l - y - T) + T) at k
    rw [cI_rot h hreach (by omega), cI_rot h hreach (by omega),
      show l - (l - y - T) - T = y by omega, show l - (l - y - T) = y + T by omega,
      show l - (A' + (l - y - T)) - T = y - A' by omega,
      show l - (A' + (l - y - T)) = y - A' + T by omega] at k
    exact k

end SkewExistenceAyb.Tests.Short
