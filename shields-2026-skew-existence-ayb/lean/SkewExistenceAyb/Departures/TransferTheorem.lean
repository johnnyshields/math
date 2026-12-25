/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.TransferMain
import SkewExistenceAyb.Departures.VacancyTest

/-!
# `eq:complementary-test`

* `vacancyTransfer : VacancyTransfer`.
* `complementaryTest : ComplementaryTest`: the equivalence `eq:complementary-test` of
  `lem:complementary-sites`.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)
open TrivSqZeroExt (inl inr fst snd)

variable {N : ℕ}

/-- The row-replaced determinant as a Cramer expression. -/
theorem rowSub_eq_dot {n : ℕ} (f g : Fin (n + 1) → Fin (N + 1)) (hf : StrictMono f)
    (top : f (Fin.last n) = Fin.last N) (s : Fin (N + 1)) :
    rowSub (lamT N) f g (Fin.last N) s
      = (fun k => lamT N s (g k)) ⬝ᵥ
          ((Matrix.of fun i k => lamT N (f i) (g k)).adjugate *ᵥ Pi.single (Fin.last n) 1) := by
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i k => lamT N (f i) (g k) with hA
  have e : rowSub (lamT N) f g (Fin.last N) s
      = (A.updateRow (Fin.last n) fun k => lamT N s (g k)).det := by
    unfold rowSub
    congr 1
    ext i k : 1
    rw [of_apply, updateRow_apply]
    split_ifs with h
    · rw [h, top, Function.update_self]
    · rw [Function.update_of_ne fun c => h (hf.injective (c.trans top.symm))]
      rfl
  rw [e, dotProduct_mulVec, dotProduct_single, mul_one, ← cramer_transpose_apply,
    cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]

/-- The sum of the positions of a set through `m`, by counting. -/
theorem sum_add_sum_counts (s : Finset (Fin (N + 1))) (m : ℕ) :
    ∑ p ∈ s.filter (fun p => p.val ≤ m), p.val
        + ∑ k ∈ range m, (s.filter fun p => p.val ≤ k).card
      = m * (s.filter fun p => p.val ≤ m).card := by
  have swap : ∑ k ∈ range m, (s.filter fun p => p.val ≤ k).card
      = ∑ p ∈ s.filter (fun p => p.val ≤ m), (m - p.val) := by
    have e : ∀ k ∈ range m, (s.filter fun p => p.val ≤ k).card
        = ∑ p ∈ s.filter (fun p => p.val ≤ m), if p.val ≤ k then 1 else 0 := by
      intro k hk
      rw [sum_boole, filter_filter, Nat.cast_id]
      congr 1
      refine filter_congr fun p _ => ?_
      have := mem_range.1 hk
      omega
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_boole, Nat.cast_id]
    have : (range m).filter (fun k => p.val ≤ k) = Ico p.val m := by
      ext k
      simp [and_comm]
    rw [this, Nat.card_Ico]
  rw [swap, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun p hp => by
    have := (mem_filter.1 hp).2
    omega

private theorem sub_sub_add (N c d : ℕ) (hd : d < N) (hc : c < N) :
    N - 1 - d + d = N - 1 - c + c := by
  omega

set_option maxHeartbeats 4000000 in
-- one assembly of the three factors at the vacancy and the two doubled words
/-- **`VacancyTransfer` holds.** -/
theorem vacancyTransfer : VacancyTransfer := by
  intro E N S Y j h y hy test hD
  have hE := h.conn
  have N0 := h.pos
  set X0 := bX E N with hX0
  set Y0 := bY E N with hY0
  set t := j.rev with ht
  have rv : ∀ k : Fin (N + 1), k.rev.val = N - k.val := fun k => by rw [Fin.val_rev]; omega
  have tv : t.val = N - j.val := rv j
  have le : ∀ k : Fin (N + 1), k.val ≤ N := fun k => Nat.lt_succ_iff.1 k.isLt
  -- the symmetric pure word
  have XY : ∀ k : Fin (N + 1), k ∈ X0 ↔ k.rev ∈ Y0 := by
    intro k
    rw [hX0, hY0, mem_bX, mem_bY, rv]
    exact h.symm k.val (le k)
  have disj : ∀ p, p ∈ X0 → p ∉ Y0 := fun p a b =>
    disjoint_left.1 h.pure (mem_bY.1 b) (mem_bX.1 a)
  have revY : Y0.image Fin.rev = X0 := by
    ext k
    rw [mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (XY _).2 (by rwa [Fin.rev_rev])
    · exact fun hk => ⟨k.rev, (XY k).1 hk, Fin.rev_rev k⟩
  have revX : X0.image Fin.rev = Y0 := by
    rw [← revY, image_image]
    simp [Function.comp_def]
  have zY : (0 : Fin (N + 1)) ∈ Y0 := by
    rw [hY0, mem_bY, mem_boundaryY_iff]
    exact ⟨Nat.zero_le _, wordY_zero E⟩
  have lX : Fin.last N ∈ X0 := by
    rw [XY, Fin.rev_last]
    exact zY
  have zX : (0 : Fin (N + 1)) ∉ X0 := fun c => disj 0 c zY
  have lY : Fin.last N ∉ Y0 := disj _ lX
  have card0 : X0.card = Y0.card := by rw [← revY, card_image_of_injective _ Fin.rev_injective]
  -- the two sign sets
  have signed : ∀ q, Y q = 0 ∨ Y q = 1 ∨ Y q = -1 := h.signed
  have YX : ∀ p, p ∈ X0 ∨ p ∈ Y0 → Y p = 0 := by
    intro p hp
    by_contra c
    obtain ⟨a, b⟩ := (h.neutral p).1 (h.support p c)
    rcases hp with hp | hp
    exacts [b (mem_bX.1 hp), a (mem_bY.1 hp)]
  have jn : j ∉ X0 ∧ j ∉ Y0 := by
    obtain ⟨a, b⟩ := (h.neutral j).1 h.mem
    exact ⟨fun c => b (mem_bX.1 c), fun c => a (mem_bY.1 c)⟩
  have tn : t ∉ X0 ∧ t ∉ Y0 := by
    refine ⟨fun c => jn.2 ?_, fun c => jn.1 ?_⟩
    · have := (XY t).1 c
      rwa [ht, Fin.rev_rev] at this
    · exact (XY j).2 c
  have j0 : 0 < j.val := Nat.pos_of_ne_zero fun e => jn.2 (by
    rw [show j = 0 from Fin.ext e]
    exact zY)
  have jN : j.val < N := lt_of_le_of_ne (le j) fun e => jn.1 (by
    rw [show j = Fin.last N from Fin.ext e]
    exact lX)
  have Yj : Y j = 0 := h.outside
  have Yt : Y t = 0 := by rw [ht, h.odd, h.outside, neg_zero]
  have Yrev : Y ∘ Fin.rev = -Y := funext h.odd
  -- heights
  set cnt : Finset (Fin (N + 1)) → ℕ → ℕ := fun s m => (s.filter fun p => p.val ≤ m).card
    with hcnt
  set ht' : ℕ → ℤ := fun m => (cnt Y0 m : ℤ) - cnt X0 m with hht
  have countB : ∀ (s : Finset ℕ) (b : Finset (Fin (N + 1))), (∀ k ∈ s, k ≤ N) →
      (∀ k : Fin (N + 1), k ∈ b ↔ k.val ∈ s) → ∀ m, (s.filter (· ≤ m)).card = cnt b m := by
    intro s b sN mb m
    have img : (b.filter fun p => p.val ≤ m).image Fin.val = s.filter (· ≤ m) := by
      ext k
      rw [mem_image, mem_filter]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨a, c⟩ := mem_filter.1 hp
        exact ⟨(mb p).1 a, c⟩
      · rintro ⟨a, c⟩
        exact ⟨⟨k, Nat.lt_succ_of_le (sN k a)⟩, mem_filter.2 ⟨(mb _).2 a, c⟩, rfl⟩
    rw [← img, card_image_of_injective _ Fin.val_injective]
  have height : ∀ m ≤ N, heightB E m = ht' m := by
    intro m hm
    rw [heightB_eq_card hE (h.span_eq.symm ▸ hm), hht]
    dsimp only
    rw [countB (boundaryY E) Y0 (fun k hk => h.span_eq ▸ (mem_boundaryY_iff.1 hk).1)
        (fun k => mem_bY) m,
      countB (boundaryX E) X0 (fun k hk => h.span_eq ▸ (mem_boundaryX_iff.1 hk).1)
        (fun k => mem_bX) m]
  have cw := closedWord_wordX_wordY hE
  have hpos : ∀ m < N, 1 ≤ ht' m := by
    intro m hm
    rw [← height m hm.le]
    exact cw.height_pos m (h.span_eq.symm ▸ hm)
  have revcnt : ∀ (a b : Finset (Fin (N + 1))), a.image Fin.rev = b → ∀ m < N,
      cnt a (N - 1 - m) + cnt b m = b.card := by
    intro a b ab m hm
    have e : (a.filter fun p => p.val ≤ N - 1 - m).image Fin.rev
        = b.filter fun p => ¬p.val ≤ m := by
      ext k
      rw [mem_image, mem_filter, ← ab, mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨u, v⟩ := mem_filter.1 hp
        exact ⟨⟨p, u, rfl⟩, by rw [rv]; omega⟩
      · rintro ⟨⟨p, u, rfl⟩, v⟩
        refine ⟨p, mem_filter.2 ⟨u, ?_⟩, rfl⟩
        rw [rv] at v
        have := le p
        omega
    have := card_filter_add_card_filter_not (s := b) fun p => p.val ≤ m
    rw [← e, card_image_of_injective _ Fin.rev_injective] at this
    simp only [hcnt]
    omega
  have hsym : ∀ m < N, ht' (N - 1 - m) = ht' m := by
    intro m hm
    have a := revcnt Y0 X0 revY m hm
    have b := revcnt X0 Y0 revX m hm
    simp only [hht]
    omega
  have h00 : ht' 0 = 1 := by
    rw [← height 0 (Nat.zero_le _)]
    unfold heightB
    rw [wordHeight_zero, wordY_zero, wordX_zero, sub_zero]
  -- the two cuts
  obtain ⟨c, jc, cN, hc, hc2⟩ := exists_first_height_one hE h.span_eq jN
  have c1 : ht' c = 1 := by rw [← height c cN.le]; exact hc
  have c2 : ∀ k, j.val ≤ k → k < c → 2 ≤ ht' k := fun k a b => by
    rw [← height k (by omega)]
    exact hc2 k a b
  obtain ⟨d, dj, d1, d2⟩ : ∃ d, d < j.val ∧ ht' d = 1 ∧ ∀ k, d < k → k < j.val → 2 ≤ ht' k := by
    classical
    set d := Nat.findGreatest (fun k => ht' k = 1) (j.val - 1) with hd
    have s := Nat.findGreatest_spec (P := fun k => ht' k = 1) (Nat.zero_le (j.val - 1)) h00
    have l := Nat.findGreatest_le (P := fun k => ht' k = 1) (j.val - 1)
    refine ⟨d, by omega, s, fun k a b => ?_⟩
    have ne : ht' k ≠ 1 := Nat.findGreatest_is_greatest (P := fun k => ht' k = 1) a (by omega)
    have := hpos k (by omega)
    omega
  have cnt1 : ∀ m, ht' m = 1 → cnt Y0 m = cnt X0 m + 1 := fun m e => by
    simp only [hht] at e
    omega
  have dc : d < c := by omega
  set c' := N - 1 - d with hc'
  have c'N : c' < N := by omega
  have c'1 : ht' c' = 1 := by rw [hc', hsym d (by omega)]; exact d1
  have tc' : t.val ≤ c' := by omega
  have c'2 : ∀ k, t.val ≤ k → k < c' → 2 ≤ ht' k := by
    intro k a b
    rw [← hsym k (by omega)]
    exact d2 _ (by omega) (by omega)
  -- the weights
  set weight : ℕ → ℕ → ℤ := fun v e => (∑ k ∈ range e, ht' k) - e + v with hweight
  have sums : ∀ (v : Fin (N + 1)) (e : ℕ), v ∉ X0 → v.val ≤ e → ht' e = 1 →
      ((∑ p ∈ insert v (X0.filter fun p => p.val ≤ e), p.val : ℕ) : ℤ)
        = (∑ q ∈ Y0.filter (fun p => p.val ≤ e), q.val : ℕ) + weight v.val e := by
    intro v e vX _ e1
    have a := congrArg (Nat.cast : ℕ → ℤ) (sum_add_sum_counts X0 e)
    have b := congrArg (Nat.cast : ℕ → ℤ) (sum_add_sum_counts Y0 e)
    have s : (∑ k ∈ range e, ht' k)
        = ((∑ k ∈ range e, cnt Y0 k : ℕ) : ℤ) - (∑ k ∈ range e, cnt X0 k : ℕ) := by
      simp only [hht, sum_sub_distrib, Nat.cast_sum]
    have n1 := cnt1 e e1
    rw [sum_insert fun c => vX (mem_filter.1 c).1]
    simp only [hweight, s, hcnt] at n1 ⊢
    push_cast [n1] at a b ⊢
    linear_combination a - b
  have mono : ∀ (a b e e' : ℕ), a < b → e ≤ e' → e' ≤ N → weight a e < weight b e' := by
    intro a b e e' ab ee e'N
    have s : (e' : ℤ) - e ≤ ∑ k ∈ Ico e e', ht' k := by
      have : ∑ _k ∈ Ico e e', (1 : ℤ) ≤ ∑ k ∈ Ico e e', ht' k :=
        sum_le_sum fun k hk => hpos k (by
          have := (mem_Ico.1 hk).2
          omega)
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub ee] at this
      exact this
    have total := sum_range_add_sum_Ico ht' ee
    simp only [hweight]
    omega
  have ne_weight : weight j.val c ≠ weight t.val c' := by
    have jt : j.val ≠ t.val := fun e => h.distinct (Fin.ext e)
    rcases lt_or_gt_of_ne jt with lt | gt
    · have : c ≤ c' := by
        by_contra w
        have := c2 c' (by omega) (by omega)
        omega
      exact (mono _ _ _ _ lt this c'N.le).ne
    · have : c' ≤ c := by
        by_contra w
        have := c'2 c (by omega) (by omega)
        omega
      exact (mono _ _ _ _ gt this cN.le).ne'
  -- the listings of `E`
  obtain ⟨n, f, g, hf, hg, iX, iY, top, bot, eS⟩ := exists_seat_listing hE h.span_eq
  rw [← hX0] at iX
  rw [← hY0] at iY
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i k => lamT N (f i) (g k) with hA
  have fg : Fin.rev ∘ g ∘ Fin.rev = f := by
    have m := strictMono_rev_listing hg
    have i1 : univ.image (Fin.rev ∘ g ∘ Fin.rev) = X0 := by rw [image_rev_listing, iY, revY]
    have cX : X0.card = n + 1 := by
      rw [← iX, card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
    rw [orderEmbOfFin_unique cX (fun x => i1 ▸ mem_image_of_mem _ (mem_univ x)) m,
      orderEmbOfFin_unique cX (fun x => iX ▸ mem_image_of_mem _ (mem_univ x)) hf]
  have gf : Fin.rev ∘ f ∘ Fin.rev = g := by
    rw [← fg]
    funext i
    simp only [Function.comp_apply, Fin.rev_rev]
  -- the three blocks of `E`
  have block : ∀ (v : Fin (N + 1)) (e : ℕ), v ∉ X0 → v ∉ Y0 → 0 < v.val → v.val ≤ e → e < N →
      ht' e = 1 → (∀ k, v.val ≤ k → k < e → 2 ≤ ht' k) →
      ∃ Z : Diagram, IsConnectedSkew Z ∧ span Z = e
        ∧ ∀ he : 0 + e ≤ N, (bX Z e).image (shiftPos 0 e he)
              = insert v (X0.filter fun p => p.val ≤ e)
          ∧ (bY Z e).image (shiftPos 0 e he) = Y0.filter (fun p => p.val ≤ e)
          ∧ Disjoint (boundaryY Z) (boundaryX Z) := by
    intro v e vX vY v0 ve eN e1 e2
    have he : 0 + e ≤ N := by omega
    have s0 : shiftPos 0 e he 0 = 0 := Fin.ext (by simp [shiftPos])
    have sl : (shiftPos 0 e he (Fin.last e)).val = e := by simp [shiftPos]
    have eX : shiftPos 0 e he (Fin.last e) ∈ insert v (X0.filter fun p => p.val ≤ e)
        ∧ shiftPos 0 e he (Fin.last e) ∉ Y0 := by
      rcases ve.eq_or_lt with q | q
      · rw [show shiftPos 0 e he (Fin.last e) = v from Fin.ext (by rw [sl]; omega)]
        exact ⟨mem_insert_self _ _, vY⟩
      · have m : (shiftPos 0 e he (Fin.last e)) ∈ X0 := by
          have h2 := e2 (e - 1) (by omega) (by omega)
          have w := wordHeight_succ (wordX E) (wordY E) (e - 1)
          rw [show e - 1 + 1 = e by omega] at w
          have a := height e eN.le
          have b := height (e - 1) (by omega)
          unfold heightB at a b
          have bin := cw.binary e (by omega) (h.span_eq.symm ▸ eN)
          have x1 : wordX E e = 1 := by
            rcases bin.1 with x | x
            · rcases bin.2 with y | y <;> omega
            · exact x
          rw [hX0, mem_bX, mem_boundaryX_iff, sl]
          exact ⟨h.span_eq.symm ▸ eN.le, x1⟩
        exact ⟨mem_insert_of_mem (mem_filter.2 ⟨m, sl.le⟩), disj _ m⟩
    obtain ⟨Z, hZ, sZ, a, b, p⟩ := exists_block 0 e he (by omega)
      (insert v (X0.filter fun p => p.val ≤ e)) (Y0.filter fun p => p.val ≤ e)
      (fun p hp => by
        refine ⟨Nat.zero_le _, ?_⟩
        rw [Nat.zero_add]
        rcases hp with hp | hp
        · rcases mem_insert.1 hp with rfl | hp
          exacts [ve, (mem_filter.1 hp).2]
        · exact (mem_filter.1 hp).2)
      (s0.symm ▸ mem_filter.2 ⟨zY, Nat.zero_le _⟩)
      (by
        rw [s0]
        intro c0
        rcases mem_insert.1 c0 with c0 | c0
        · exact v0.ne (congrArg Fin.val c0)
        · exact zX (mem_filter.1 c0).1)
      eX.1 (fun c0 => eX.2 (mem_filter.1 c0).1)
      (fun p hp c0 => by
        rcases mem_insert.1 hp with rfl | hp
        exacts [vY (mem_filter.1 c0).1, disj _ (mem_filter.1 hp).1 (mem_filter.1 c0).1])
      (by
        have := cnt1 e e1
        rw [card_insert_of_notMem fun c => vX (mem_filter.1 c).1]
        simp only [hcnt] at this
        omega)
      (fun k hk => by
        rw [Nat.zero_add, filter_insert, filter_filter, filter_filter]
        have q : (fun p : Fin (N + 1) => p.val ≤ e ∧ p.val ≤ k) = fun p => p.val ≤ k := by
          funext p
          exact propext ⟨And.right, fun q => ⟨by omega, q⟩⟩
        simp only [q]
        have hk1 := hpos k (by omega)
        split_ifs with vk
        · have := e2 k vk hk
          rw [card_insert_of_notMem fun c => vX (mem_filter.1 c).1]
          simp only [hht, hcnt] at this
          omega
        · simp only [hht, hcnt] at hk1
          omega)
    exact ⟨Z, hZ, sZ, fun _ => ⟨a, b, p⟩⟩
  obtain ⟨ZL, hZL, sZL, bL⟩ := block j c jn.1 jn.2 j0 jc cN c1 c2
  obtain ⟨ZT, hZT, sZT, bT⟩ := block t c' tn.1 tn.2 (by omega) tc' c'N c'1 c'2
  have heL : 0 + c ≤ N := by omega
  have heT : 0 + c' ≤ N := by omega
  obtain ⟨aL, bL', pL⟩ := bL heL
  obtain ⟨aT, bT', -⟩ := bT heT
  set PL := insert j (X0.filter fun p => p.val ≤ c) with hPL
  set QL := Y0.filter (fun p => p.val ≤ c) with hQL
  set PR := X0.filter (fun p => d < p.val) with hPR
  set QR := insert j (Y0.filter fun p => d < p.val) with hQR
  set PC := X0.filter (fun p => d < p.val ∧ p.val ≤ c) with hPC
  set QC := Y0.filter (fun p => d < p.val ∧ p.val ≤ c) with hQC
  set PT := insert t (X0.filter fun p => p.val ≤ c') with hPT
  set QT := Y0.filter (fun p => p.val ≤ c') with hQT
  -- the block above the lower cut is the block of the reflected vacancy
  have RT : QR.image Fin.rev = PT ∧ PR.image Fin.rev = QT := by
    have img : ∀ (a b : Finset (Fin (N + 1))), a.image Fin.rev = b →
        (a.filter fun p => d < p.val).image Fin.rev = b.filter fun p => p.val ≤ c' := by
      intro a b ab
      ext k
      rw [mem_image, mem_filter, ← ab, mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨u, v⟩ := mem_filter.1 hp
        exact ⟨⟨p, u, rfl⟩, by rw [rv]; omega⟩
      · rintro ⟨⟨p, u, rfl⟩, v⟩
        refine ⟨p, mem_filter.2 ⟨u, ?_⟩, rfl⟩
        rw [rv] at v
        have := le p
        omega
    exact ⟨by rw [hQR, hPT, image_insert, img Y0 X0 revY], by rw [hPR, hQT, img X0 Y0 revX]⟩
  have cT : PT.card = QT.card := by
    have := cnt1 c' c'1
    rw [hPT, hQT, card_insert_of_notMem fun x => tn.1 (mem_filter.1 x).1]
    simp only [hcnt] at this
    omega
  have cR : PR.card = QR.card := by
    have := congrArg Finset.card RT.1
    have := congrArg Finset.card RT.2
    rw [card_image_of_injective _ Fin.rev_injective] at *
    omega
  have R_T : minor (lamT N) PR QR = minor (lamT N) PT QT := by
    have anti : ∀ i k : Fin (N + 1), lamT N i k = lamT N k.rev i.rev := fun i k =>
      (lamT_rev k i).symm
    rw [minor_anti (lamT N) (lamT N) anti PR QR cR, RT.1, RT.2]
  have cL : PL.card = QL.card := by
    have := cnt1 c c1
    rw [hPL, hQL, card_insert_of_notMem fun x => jn.1 (mem_filter.1 x).1]
    simp only [hcnt] at this
    omega
  -- the determinants of the factors
  have asSchur : ∀ (Z : Diagram), IsConnectedSkew Z → ∀ (e : ℕ), span Z = e →
      ∀ (P Q : Finset (Fin (N + 1))) (he : 0 + e ≤ N),
        (bX Z e).image (shiftPos 0 e he) = P → (bY Z e).image (shiftPos 0 e he) = Q →
        minor (lamT N) P Q = cellSchur Z := by
    intro Z hZ e sZ P Q he a b
    have cZ : (bX Z e).card = (bY Z e).card := by
      obtain ⟨m, f', g', hf', hg', u, v, -⟩ := exists_seat_listing hZ sZ
      rw [← u, ← v, card_image_of_injective _ hf'.injective,
        card_image_of_injective _ hg'.injective]
    rw [← a, ← b, minor_shift 0 e he (lamT N) (lamT e) (lamT_shiftPos 0 e he) _ _ cZ,
      minor_eq_cellSchur hZ sZ]
  have LZ := asSchur ZL hZL c sZL PL QL heL aL bL'
  have TZ := asSchur ZT hZT c' sZT PT QT heT aT bT'
  have irr : ∀ Z : Diagram, IsConnectedSkew Z → Irreducible (cellSchur Z) := fun Z hZ => by
    rw [cellSchur_of_isConnectedSkew hZ]
    exact irreducible_schur _ _
  have nz : ∀ Z : Diagram, IsConnectedSkew Z → cellSchur Z ≠ 0 := fun Z hZ => (irr Z hZ).ne_zero
  set L0 := minor (lamT N) PL QL with hL0
  set R0 := minor (lamT N) PR QR with hR0
  set C0 := minor (lamT N) PC QC with hC0
  have Lirr : Irreducible L0 := LZ.symm ▸ irr ZL hZL
  have Rirr : Irreducible R0 := by
    rw [R_T, TZ]
    exact irr ZT hZT
  obtain ⟨wL, wLe⟩ : ∃ w : ℕ, (w : ℤ) = weight j.val c := by
    have := sums j c jn.1 jc c1
    refine ⟨(∑ p ∈ PL, p.val) - ∑ q ∈ QL, q.val, ?_⟩
    have pos : 0 ≤ weight j.val c := by
      have : (c : ℤ) ≤ ∑ k ∈ range c, ht' k := by
        have := card_nsmul_le_sum (range c) ht' 1 fun k hk => hpos k (by
          have := mem_range.1 hk
          omega)
        rwa [card_range, nsmul_eq_mul, mul_one] at this
      simp only [hweight]
      omega
    rw [← hPL, ← hQL] at this
    omega
  obtain ⟨wR, wRe⟩ : ∃ w : ℕ, (w : ℤ) = weight t.val c' := by
    have : (c' : ℤ) ≤ ∑ k ∈ range c', ht' k := by
      have := card_nsmul_le_sum (range c') ht' 1 fun k hk => hpos k (by
        have := mem_range.1 hk
        omega)
      rwa [card_range, nsmul_eq_mul, mul_one] at this
    have pos : 0 ≤ weight t.val c' := by
      simp only [hweight]
      omega
    exact ⟨(weight t.val c').toNat, Int.toNat_of_nonneg pos⟩
  have sumL : ∑ p ∈ PL, p.val = ∑ q ∈ QL, q.val + wL := by
    have := sums j c jn.1 jc c1
    rw [← hPL, ← hQL] at this
    omega
  have sumT : ∑ p ∈ PT, p.val = ∑ q ∈ QT, q.val + wR := by
    have := sums t c' tn.1 tc' c'1
    rw [← hPT, ← hQT] at this
    omega
  have sumR : ∑ p ∈ PR, p.val = ∑ q ∈ QR, q.val + wR := by
    have revsum : ∀ s : Finset (Fin (N + 1)),
        ∑ p ∈ s.image Fin.rev, p.val + ∑ p ∈ s, p.val = N * s.card := by
      intro s
      rw [sum_image Fin.rev_injective.injOn, ← sum_add_distrib, mul_comm, ← smul_eq_mul,
        ← sum_const]
      refine sum_congr rfl fun p _ => ?_
      rw [rv]
      have := le p
      omega
    have a := revsum QR
    have b := revsum PR
    rw [RT.1] at a
    rw [RT.2] at b
    rw [cR] at b
    omega
  have Lw : MvPolynomial.IsWeightedHomogeneous lambdaWeight L0 wL := minor_weight cL sumL
  have Rw : MvPolynomial.IsWeightedHomogeneous lambdaWeight R0 wR := minor_weight cR sumR
  have LR : wL ≠ wR := fun e => ne_weight (by rw [← wLe, ← wRe, e])
  -- the owner
  have owner : c = d + 1 → PC = ∅ ∧ QC = ∅ := by
    intro e
    have ej : c = j.val := by omega
    have q : ∀ p : Fin (N + 1), d < p.val ∧ p.val ≤ c → p = j := fun p hp =>
      Fin.ext (by omega)
    exact ⟨filter_eq_empty_iff.2 fun p hp w => jn.1 (q p w ▸ hp),
      filter_eq_empty_iff.2 fun p hp w => jn.2 (q p w ▸ hp)⟩
  -- the owner block as a diagram
  have big : d + 2 ≤ c → d + 1 < j.val := by
    intro w
    by_contra q
    have ej : j.val = d + 1 := by omega
    have e1 : ht' j.val = 1 := by
      have a := height j.val jN.le
      have b := height d (by omega)
      have s := wordHeight_succ (wordX E) (wordY E) d
      rw [← ej] at s
      have x0 : wordX E j.val = 0 := (cw.binary j.val j0 (h.span_eq.symm ▸ jN)).1.resolve_right
        fun x => jn.1 (mem_bX.2 (mem_boundaryX_iff.2 ⟨h.span_eq.symm ▸ jN.le, x⟩))
      have y0 : wordY E j.val = 0 := (cw.binary j.val j0 (h.span_eq.symm ▸ jN)).2.resolve_right
        fun x => jn.2 (mem_bY.2 (mem_boundaryY_iff.2 ⟨h.span_eq.symm ▸ jN.le, x⟩))
      unfold heightB at a b
      omega
    have := c2 j.val le_rfl (by omega)
    omega
  have dN : d + 1 < N := by omega
  -- a step of height at a date
  have step : ∀ m, 0 < m → m < N → ht' (m - 1) < ht' m →
      (∀ p : Fin (N + 1), p.val = m → p ∈ Y0) := by
    intro m m0 mN up p pm
    have w := wordHeight_succ (wordX E) (wordY E) (m - 1)
    rw [show m - 1 + 1 = m by omega] at w
    have a := height m mN.le
    have b := height (m - 1) (by omega)
    unfold heightB at a b
    have bin := cw.binary m (by omega) (h.span_eq.symm ▸ mN)
    have y1 : wordY E m = 1 := by
      rcases bin.2 with q | q
      · rcases bin.1 with r | r <;> omega
      · exact q
    rw [hY0, mem_bY, mem_boundaryY_iff, pm]
    exact ⟨h.span_eq.symm ▸ mN.le, y1⟩
  have down : ∀ m, 0 < m → m < N → ht' m < ht' (m - 1) →
      (∀ p : Fin (N + 1), p.val = m → p ∈ X0) := by
    intro m m0 mN dn p pm
    have w := wordHeight_succ (wordX E) (wordY E) (m - 1)
    rw [show m - 1 + 1 = m by omega] at w
    have a := height m mN.le
    have b := height (m - 1) (by omega)
    unfold heightB at a b
    have bin := cw.binary m (by omega) (h.span_eq.symm ▸ mN)
    have x1 : wordX E m = 1 := by
      rcases bin.1 with q | q
      · rcases bin.2 with r | r <;> omega
      · exact q
    rw [hX0, mem_bX, mem_boundaryX_iff, pm]
    exact ⟨h.span_eq.symm ▸ mN.le, x1⟩
  -- the block above the lower cut as a diagram
  have heR : d + 1 + (N - d - 1) ≤ N := by omega
  have sR0 : (shiftPos (d + 1) (N - d - 1) heR 0).val = d + 1 := by simp [shiftPos]
  have sRl : shiftPos (d + 1) (N - d - 1) heR (Fin.last _) = Fin.last N :=
    Fin.ext (by simp only [shiftPos, Fin.val_last]; omega)
  have lowR : shiftPos (d + 1) (N - d - 1) heR 0 ∈ QR
      ∧ shiftPos (d + 1) (N - d - 1) heR 0 ∉ PR := by
    by_cases e : j.val = d + 1
    · rw [show shiftPos (d + 1) (N - d - 1) heR 0 = j from Fin.ext (sR0.trans e.symm)]
      exact ⟨mem_insert_self _ _, fun w => jn.1 (mem_filter.1 w).1⟩
    · have m : shiftPos (d + 1) (N - d - 1) heR 0 ∈ Y0 := by
        refine step (d + 1) (by omega) dN ?_ _ sR0
        have := d2 (d + 1) (by omega) (by omega)
        rw [Nat.add_sub_cancel, d1]
        omega
      exact ⟨mem_insert_of_mem (mem_filter.2 ⟨m, by omega⟩),
        fun w => disj _ (mem_filter.1 w).1 m⟩
  obtain ⟨ZR, hZR, sZR, aR, bR, pR⟩ := exists_block (d + 1) (N - d - 1) heR (by omega) PR QR
    (fun p hp => by
      have q : d < p.val := by
        rcases hp with hp | hp
        · exact (mem_filter.1 hp).2
        · rcases mem_insert.1 hp with rfl | hp
          exacts [dj, (mem_filter.1 hp).2]
      have := le p
      omega)
    lowR.1 lowR.2
    (by rw [sRl]; exact mem_filter.2 ⟨lX, by rw [Fin.val_last]; omega⟩)
    (by
      rw [sRl]
      intro w
      rcases mem_insert.1 w with w | w
      · have := congrArg Fin.val w
        rw [Fin.val_last] at this
        omega
      · exact lY (mem_filter.1 w).1)
    (fun p hp w => by
      rcases mem_insert.1 w with rfl | w
      exacts [jn.1 (mem_filter.1 hp).1, disj _ (mem_filter.1 hp).1 (mem_filter.1 w).1])
    cR (fun k hk => by
      have split : ∀ s : Finset (Fin (N + 1)),
          cnt s d + ((s.filter fun p => d < p.val).filter fun p => p.val ≤ d + 1 + k).card
            = cnt s (d + 1 + k) := by
        intro s
        simp only [hcnt]
        rw [← card_union_of_disjoint, filter_filter]
        · congr 1
          ext p
          simp only [mem_union, mem_filter]
          constructor
          · rintro (⟨u, v⟩ | ⟨u, -, v⟩)
            exacts [⟨u, by omega⟩, ⟨u, v⟩]
          · rintro ⟨u, v⟩
            rcases le_or_gt p.val d with w | w
            exacts [Or.inl ⟨u, w⟩, Or.inr ⟨u, w, v⟩]
        · refine disjoint_left.2 fun p a b => ?_
          have := (mem_filter.1 a).2
          have := (mem_filter.1 (mem_filter.1 b).1).2
          omega
      have a := split X0
      have b := split Y0
      have n1 := cnt1 d d1
      have m1 := hpos (d + 1 + k) (by omega)
      rw [hQR, filter_insert]
      split_ifs with w
      · rw [card_insert_of_notMem fun q => jn.2 (mem_filter.1 (mem_filter.1 q).1).1]
        simp only [hht] at m1
        rw [← hPR] at *
        omega
      · have m2 := d2 (d + 1 + k) (by omega) (by omega)
        simp only [hht] at m2
        rw [← hPR] at *
        omega)
  -- the first order of the identity
  set F := rowSub (heatDual N Y) f g (Fin.last N) j * colSub (heatDual N Y) f g 0 j with hF
  have pid := product_identity (heatDual N Y) (heatDual_low Y) f g hf hg iX iY top bot j jn.1
    jn.2 d c dj jc cN (cnt1 c c1) (cnt1 d d1)
  rw [← hF, ← hPL, ← hQL, ← hPR, ← hQR, ← hPC, ← hQC] at pid
  set s0 : ℕ := ((X0.erase (Fin.last N)).filter fun p => j < p).card
    + ((Y0.erase 0).filter fun p => p < j).card with hs0
  set K0 := minor (lamT N) (X0.erase (Fin.last N)) (Y0.erase 0) with hK0
  -- symmetry of the proper minor
  have Kder : dminor Y (X0.erase (Fin.last N)) (Y0.erase 0) = 0
      ∧ dminor Y X0 Y0 = 0 := by
    have sym : ∀ P Q : Finset (Fin (N + 1)), P.card = Q.card → Q.image Fin.rev = P →
        P.image Fin.rev = Q → dminor Y P Q = 0 := by
      intro P Q cPQ a b
      have r : dminor (Y ∘ Fin.rev) P Q = dminor Y P Q := by
        unfold dminor
        rw [minor_anti (heatDual N Y) (heatDual N (Y ∘ Fin.rev)) (heatDual_rev Y) P Q cPQ, a, b]
      rw [Yrev, dminor_neg] at r
      exact self_eq_neg_lambda r.symm
    refine ⟨sym _ _ ?_ ?_ ?_, sym _ _ card0 revY revX⟩
    · rw [card_erase_of_mem lX, card_erase_of_mem zY, card0]
    · rw [image_erase Fin.rev_injective, revY, Fin.rev_zero]
    · rw [image_erase Fin.rev_injective, revX, Fin.rev_last]
  -- the derivative of the two outputs
  set rs : Fin (N + 1) → Lambda := fun q => (fun k => lamT N q (g k)) ⬝ᵥ
    (A.adjugate *ᵥ Pi.single (Fin.last n) 1) with hrs
  set tt : Fin (N + 1) → Fin (N + 1) → Lambda := fun s q => A.det * lamT N s q
    - (fun k => lamT N s (g k)) ⬝ᵥ (A.adjugate *ᵥ fun i => lamT N (f i) q) with htt
  set ww : Fin (N + 1) → Lambda := fun s => ∑ q, (Y q : Lambda) * tt s q * rs q with hww
  have Sne : A.det ≠ 0 := by
    obtain ⟨T⟩ := nonempty_seats hE
    rw [← eS]
    exact T.cellSchur_ne_zero
  have fstHomv : ∀ a : TrivSqZeroExt Lambda Lambda,
      (TrivSqZeroExt.fstHom Lambda Lambda Lambda).toRingHom a = a.fst := fun _ => rfl
  have fstD : ∀ (Z : Fin (N + 1) → ℤ) (i k : Fin (N + 1)), (heatDual N Z i k).fst = lamT N i k :=
    fun Z i k => by
      rw [heatDual, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  have fstRow : ∀ (Z : Fin (N + 1) → ℤ) (s : Fin (N + 1)),
      (rowSub (heatDual N Z) f g (Fin.last N) s).fst = rs s := by
    intro Z s
    have e : rs s = rowSub (lamT N) f g (Fin.last N) s := (rowSub_eq_dot f g hf top s).symm
    rw [e, ← fstHomv]
    unfold rowSub
    rw [RingHom.map_det]
    congr 1
    ext i k : 1
    exact fstD _ _ _
  have col : colSub (heatDual N Y) f g 0 j = rowSub (heatDual N (-Y)) f g (Fin.last N) t := by
    have := rowSub_anti (heatDual N Y) (heatDual N (Y ∘ Fin.rev)) (heatDual_rev Y) f g t
    rw [fg, gf, ht, Fin.rev_rev, Yrev] at this
    exact this.symm
  have snds : ∀ s : Fin (N + 1),
      A.det * (rowSub (heatDual N Y) f g (Fin.last N) s).snd = -ww s
        ∧ A.det * (rowSub (heatDual N (-Y)) f g (Fin.last N) s).snd = ww s := by
    intro s
    refine ⟨snd_rowSub Y f g hf hg iX iY top Kder.2 s, ?_⟩
    have := snd_rowSub (-Y) f g hf hg iX iY top (by rw [dminor_neg, Kder.2, neg_zero]) s
    rw [this, hww]
    dsimp only
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [Pi.neg_apply, Int.cast_neg, neg_mul, neg_mul, neg_neg]
  have mulsnd : ∀ a b : TrivSqZeroExt Lambda Lambda,
      (a * b).snd = a.fst * b.snd + a.snd * b.fst := by
    intro a b
    rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, mul_comm a.snd]
  have Fsnd : A.det * F.snd = rs j * ww t - rs t * ww j := by
    rw [hF, col, mulsnd, fstRow, fstRow]
    linear_combination rs j * (snds t).2 + rs t * (snds j).1
  -- the test
  have cross : rs j * ww t = rs t * ww j := by
    set κf : Lambda →+* HField := algebraMap Lambda HField with hκf
    have κi : Function.Injective κf := IsFractionRing.injective Lambda HField
    set adj := A.adjugate 0 (Fin.last n) with hadj
    set sg : Fin (N + 1) → HField := fun q => coeff q.val (signal hE N) with hsg
    have sig : ∀ q : Fin (N + 1), q ∉ X0 → q ∉ Y0 → q.val < N →
        sg q * κf adj = κf (rs q) ∧ adj ≠ 0 := by
      intro q _ qY qN
      have := signal_mul_adjugate hE h.span_eq f g hf hg (hX0 ▸ iX) (hY0 ▸ iY) top bot q
        (fun c => qY (mem_bY.2 c)) qN
      rw [rowSub_eq_dot f g hf top] at this
      exact this
    have neut : ∀ q : Fin (N + 1), Y q ≠ 0 → q ∉ X0 ∧ q ∉ Y0 ∧ q.val < N := by
      intro q hq
      have a : q ∉ X0 := fun c => hq (YX q (Or.inl c))
      have b : q ∉ Y0 := fun c => hq (YX q (Or.inr c))
      refine ⟨a, b, lt_of_le_of_ne (le q) fun e => a ?_⟩
      rw [show q = Fin.last N from Fin.ext e]
      exact lX
    set w := y * uS hE with hw
    set AK := A.map κf with hAK
    set wa : Fin (n + 1) → HField := fun a => coeff (g a).val w with hwa
    have uS0 : ∀ q : Fin (N + 1), q ∉ Y0 → coeff q.val (uS hE) = 0 := fun q qY => by
      rw [coeff_uS]
      exact (isInput_uA hE).support _ fun c => qY (mem_bY.2 c)
    have out : ∀ q : Fin (N + 1), q ∉ Y0 → coeff q.val w = (Y q : HField) * sg q := by
      intro q qY
      have sa : signAt S Y q.val = Y q := by
        by_cases m : q ∈ S
        · exact signAt_mem m
        · have z : Y q = 0 := not_not.1 fun c => m (h.support q c)
          rw [signAt, dite_eq_left q.isLt, ite_eq_right m, z]
      rw [hw, hy.first _ (le q) fun c => qY (mem_bY.2 c), coeff_signDiag, sa, hsg]
      dsimp only
      rw [signal, map_sub, uS0 q qY, sub_zero]
    have rows : ∀ i : Fin (N + 1), coeff i.val (hS * w)
        = ∑ a, κf (lamT N i (g a)) * wa a + ∑ q, κf (lamT N i q) * ((Y q : HField) * sg q) := by
      intro i
      have full : coeff i.val (hS * w) = ∑ k : Fin (N + 1), κf (lamT N i k) * coeff k.val w := by
        have := coeff_heat_sub w i
        have one : ∑ k : Fin (N + 1), κf (lamT N i k) * coeff k.val w
            = ∑ k : Fin (N + 1), κf (strictT N i k) * coeff k.val w + coeff i.val w := by
          have e : ∀ k : Fin (N + 1), κf (lamT N i k) * coeff k.val w
              = κf (strictT N i k) * coeff k.val w + if k = i then coeff k.val w else 0 := by
            intro k
            have s : lamT N i k = strictT N i k
                + (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Lambda) i k := by
              rw [strictT, Matrix.sub_apply, sub_add_cancel]
            rw [s, map_add, add_mul, one_apply]
            congr 1
            by_cases q : k = i
            · rw [ite_eq_left q, ite_eq_left q.symm, map_one, one_mul]
            · rw [ite_eq_right q, ite_eq_right (Ne.symm q), map_zero, zero_mul]
          rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_ite_eq' univ i,
            ite_eq_left (mem_univ _)]
        rw [one, ← this, sub_add_cancel]
      have other : ∑ k ∈ univ \ Y0, κf (lamT N i k) * coeff k.val w
          = ∑ q, κf (lamT N i q) * ((Y q : HField) * sg q) := by
        rw [sum_congr rfl fun k hk => by rw [out k (mem_sdiff.1 hk).2]]
        refine sum_subset (subset_univ _) fun q _ hq => ?_
        have : q ∈ Y0 := by
          by_contra c
          exact hq (mem_sdiff.2 ⟨mem_univ _, c⟩)
        rw [YX q (Or.inr this), Int.cast_zero, zero_mul, mul_zero]
      rw [full, ← sum_sdiff (subset_univ Y0), other, add_comm, ← iY, sum_image hg.injective.injOn]
    have sys : AK *ᵥ wa + ∑ q, ((Y q : HField) * sg q) • (κf ∘ fun i => lamT N (f i) q) = 0 := by
      funext i
      have z : coeff (f i).val (hS * w) = 0 := by
        have fX : f i ∈ X0 := iX ▸ mem_image_of_mem _ (mem_univ _)
        have b := hy.second (f i).val (mem_bX.1 fX)
        have e : coeff (f i).val (strictHead hE N * y) = coeff (f i).val (hS * w) := by
          rw [show hS * w = (hS * uS hE) * y by rw [hw]; ring, PowerSeries.coeff_mul,
            PowerSeries.coeff_mul]
          refine sum_congr rfl fun x hx => ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hx
          rcases Nat.eq_zero_or_pos x.2 with c0 | c0
          · rw [c0, hy.head, mul_zero, mul_zero]
          · have := le (f i)
            rw [coeff_hS_uS hE (show x.1 < N by omega)]
        rw [← e]
        exact b
      rw [rows] at z
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        Pi.zero_apply]
      have m : (AK *ᵥ wa) i = ∑ a, κf (lamT N (f i) (g a)) * wa a := rfl
      rw [m]
      refine (congrArg _ (sum_congr rfl fun q _ => ?_)).trans z
      ring
    have Qy : ∀ s : Fin (N + 1), s ∉ Y0 → Y s = 0 →
        coeff s.val (signal hE N * y) * κf A.det * κf adj = κf (ww s) := by
      intro s sY Ys
      have ws : coeff s.val w = 0 := by
        rw [out s sY, Ys, Int.cast_zero, zero_mul]
      have e : coeff s.val (signal hE N * y) = coeff s.val (hS * w) := by
        have a : coeff s.val (signal hE N * y) = coeff s.val (hS * w) - coeff s.val w := by
          rw [show hS * w = (hS * uS hE) * y by rw [hw]; ring, hw, mul_comm y, signal, sub_mul,
            map_sub]
          congr 1
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine sum_congr rfl fun x hx => ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hx
          rcases Nat.eq_zero_or_pos x.2 with c0 | c0
          · rw [c0, hy.head, mul_zero, mul_zero]
          · have := le s
            rw [coeff_hS_uS hE (show x.1 < N by omega)]
        rw [a, ws, sub_zero]
      have solve : κf A.det • wa
          = -∑ q, ((Y q : HField) * sg q) • (AK.adjugate *ᵥ (κf ∘ fun i => lamT N (f i) q)) := by
        have d : AK.det = κf A.det := by
          rw [hAK, RingHom.map_det]
          rfl
        have := congrArg (AK.adjugate *ᵥ ·) (eq_neg_of_add_eq_zero_left sys)
        simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_neg,
          mulVec_sum, mulVec_smul] at this
        rwa [d] at this
      have adjm : (A.adjugate).map κf = AK.adjugate := by
        rw [hAK, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
      have mtt : ∀ q, κf (tt s q) = κf A.det * κf (lamT N s q)
          - (κf ∘ fun k => lamT N s (g k)) ⬝ᵥ (AK.adjugate *ᵥ (κf ∘ fun i => lamT N (f i) q)) := by
        intro q
        rw [htt]
        dsimp only
        rw [map_sub, map_mul, RingHom.map_dotProduct]
        congr 2
        funext i
        rw [Function.comp_apply, RingHom.map_mulVec, adjm]
      have main : coeff s.val (hS * w) * κf A.det
          = ∑ q, (Y q : HField) * sg q * κf (tt s q) := by
        have first : (∑ a, κf (lamT N s (g a)) * wa a) * κf A.det
            = (κf ∘ fun k => lamT N s (g k)) ⬝ᵥ (κf A.det • wa) := by
          rw [dotProduct_smul, smul_eq_mul, mul_comm]
          rfl
        rw [rows, add_mul, first, solve, dotProduct_neg, dotProduct_sum, sum_mul,
          ← sum_neg_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun q _ => ?_
        rw [dotProduct_smul, smul_eq_mul, mtt]
        ring
      rw [e, main, hww]
      dsimp only
      rw [map_sum, sum_mul]
      refine sum_congr rfl fun q _ => ?_
      rw [map_mul, map_mul, map_intCast]
      by_cases hq : Y q = 0
      · rw [hq, Int.cast_zero, zero_mul, zero_mul, zero_mul, zero_mul]
      · obtain ⟨a, b, c0⟩ := neut q hq
        rw [← (sig q a b c0).1]
        ring
    have J := sig j jn.1 jn.2 jN
    have T := sig t tn.1 tn.2 (by omega)
    have JQ := Qy j jn.2 Yj
    have TQ := Qy t tn.2 Yt
    refine κi ?_
    rw [map_mul, map_mul, ← J.1, ← T.1, ← JQ, ← TQ]
    change sg j * κf adj * (coeff j.rev.val (signal h.conn N * y) * κf A.det * κf adj)
      = sg j.rev * κf adj * (coeff j.val (signal h.conn N * y) * κf A.det * κf adj)
    linear_combination (κf adj * κf adj * κf A.det) * test
  have F0 : F.snd = 0 := by
    have : A.det * F.snd = 0 := by rw [Fsnd, cross, sub_self]
    exact (mul_eq_zero.1 this).resolve_left Sne
  -- the two orders of the identity
  have fm : ∀ P Q, (minor (heatDual N Y) P Q).fst = minor (lamT N) P Q := fst_minor_heatDual Y
  have sm : ∀ P Q, (minor (heatDual N Y) P Q).snd = dminor Y P Q := fun _ _ => rfl
  have sgn : ((-1 : TrivSqZeroExt Lambda Lambda) ^ s0)
      = inl ((-1 : Lambda) ^ s0) := by
    have : ∀ n : ℕ, ((-1 : TrivSqZeroExt Lambda Lambda) ^ n) = inl ((-1 : Lambda) ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, TrivSqZeroExt.inl_one]
      | succ n ih =>
        rw [pow_succ, pow_succ, ih, TrivSqZeroExt.inl_mul, TrivSqZeroExt.inl_neg,
          TrivSqZeroExt.inl_one]
    exact this s0
  have e0 : F.fst * C0 = (-1) ^ s0 * L0 * R0 * K0 := by
    have := congrArg TrivSqZeroExt.fst pid
    simpa only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_neg,
      TrivSqZeroExt.fst_one, fm, ← hC0, ← hL0, ← hR0, ← hK0] using this
  have e1 : F.fst * dminor Y PC QC
      = (-1) ^ s0 * (dminor Y PL QL * R0 + L0 * dminor Y PR QR) * K0 := by
    have := congrArg TrivSqZeroExt.snd pid
    rw [sgn] at this
    simp only [mulsnd, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      fm, sm, F0, Kder.1, ← hC0, ← hL0, ← hR0, ← hK0, zero_mul, add_zero, mul_zero] at this
    rw [this]
    ring
  have K00 : K0 ≠ 0 := by
    have := (vacancyValue_mul_sq hE h.span_eq f g hf hg (hX0 ▸ iX) (hY0 ▸ iY) top bot j
      (fun c => jn.2 (mem_bY.2 c)) (fun c => jn.1 (mem_bX.2 c))).2
    rwa [← hX0, ← hY0] at this
  have s10 : ((-1 : Lambda)) ^ s0 ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have key : L0 * R0 * dminor Y PC QC
      = (dminor Y PL QL * R0 + L0 * dminor Y PR QR) * C0 := by
    refine mul_left_cancel₀ (mul_ne_zero s10 K00) ?_
    linear_combination C0 * e1 - dminor Y PC QC * e0
  -- the owner
  have ownerData : (d + 2 ≤ c → ∃ Z : Diagram, IsConnectedSkew Z ∧ span Z = c - d - 1
        ∧ ∀ he : d + 1 + (c - d - 1) ≤ N, (bX Z (c - d - 1)).image (shiftPos (d + 1) _ he) = PC
          ∧ (bY Z (c - d - 1)).image (shiftPos (d + 1) _ he) = QC
          ∧ Disjoint (boundaryY Z) (boundaryX Z))
      ∧ PC.card = QC.card ∧ C0 ≠ 0 := by
    rcases (show c = d + 1 ∨ d + 2 ≤ c by omega) with q | q
    · obtain ⟨a, b⟩ := owner q
      refine ⟨fun w => absurd w (by omega), by rw [a, b], ?_⟩
      have one : C0 = 1 := by
        rw [hC0, a, b, minor_eq (lamT N) (n := 0) Fin.elim0 Fin.elim0 (fun x => x.elim0)
          (fun x => x.elim0) (by simp) (by simp), det_fin_zero]
      rw [one]
      exact one_ne_zero
    · have jd := big q
      have heC : d + 1 + (c - d - 1) ≤ N := by omega
      have sC0 : (shiftPos (d + 1) (c - d - 1) heC 0).val = d + 1 := by simp [shiftPos]
      have sCl : (shiftPos (d + 1) (c - d - 1) heC (Fin.last _)).val = c := by
        simp only [shiftPos, Fin.val_last]
        omega
      have loY : shiftPos (d + 1) (c - d - 1) heC 0 ∈ Y0 := by
        refine step (d + 1) (by omega) dN ?_ _ sC0
        have := d2 (d + 1) (by omega) (by omega)
        rw [Nat.add_sub_cancel, d1]
        omega
      have hiX : shiftPos (d + 1) (c - d - 1) heC (Fin.last _) ∈ X0 := by
        refine down c (by omega) cN ?_ _ sCl
        have : 2 ≤ ht' (c - 1) := by
          rcases le_or_gt j.val (c - 1) with w | w
          · exact c2 _ w (by omega)
          · exact d2 _ (by omega) w
        rw [c1]
        omega
      have cC : PC.card = QC.card := by
        have split : ∀ s : Finset (Fin (N + 1)),
            cnt s d + (s.filter fun p => d < p.val ∧ p.val ≤ c).card = cnt s c := by
          intro s
          simp only [hcnt]
          rw [← card_union_of_disjoint]
          · congr 1
            ext p
            simp only [mem_union, mem_filter]
            constructor
            · rintro (⟨u, v⟩ | ⟨u, -, v⟩)
              exacts [⟨u, by omega⟩, ⟨u, v⟩]
            · rintro ⟨u, v⟩
              rcases le_or_gt p.val d with w | w
              exacts [Or.inl ⟨u, w⟩, Or.inr ⟨u, w, v⟩]
          · refine disjoint_left.2 fun p a b => ?_
            have := (mem_filter.1 a).2
            have := (mem_filter.1 b).2.1
            omega
        have a := split X0
        have b := split Y0
        have n1 := cnt1 d d1
        have n2 := cnt1 c c1
        rw [← hPC] at a
        rw [← hQC] at b
        omega
      obtain ⟨Z, hZ, sZ, a, b, p⟩ := exists_block (d + 1) (c - d - 1) heC (by omega) PC QC
        (fun p hp => by
          have w : d < p.val ∧ p.val ≤ c := by
            rcases hp with hp | hp <;> exact (mem_filter.1 hp).2
          omega)
        (mem_filter.2 ⟨loY, by omega⟩) (fun w => disj _ (mem_filter.1 w).1 loY)
        (mem_filter.2 ⟨hiX, by omega⟩) (fun w => disj _ hiX (mem_filter.1 w).1)
        (fun p hp w => disj _ (mem_filter.1 hp).1 (mem_filter.1 w).1) cC (fun k hk => by
          have split : ∀ s : Finset (Fin (N + 1)),
              cnt s d + ((s.filter fun p => d < p.val ∧ p.val ≤ c).filter
                  fun p => p.val ≤ d + 1 + k).card = cnt s (d + 1 + k) := by
            intro s
            simp only [hcnt]
            rw [← card_union_of_disjoint, filter_filter]
            · congr 1
              ext p
              simp only [mem_union, mem_filter]
              constructor
              · rintro (⟨u, v⟩ | ⟨u, -, v⟩)
                exacts [⟨u, by omega⟩, ⟨u, v⟩]
              · rintro ⟨u, v⟩
                rcases le_or_gt p.val d with w | w
                exacts [Or.inl ⟨u, w⟩, Or.inr ⟨u, ⟨w, by omega⟩, v⟩]
            · refine disjoint_left.2 fun p a b => ?_
              have := (mem_filter.1 a).2
              have := (mem_filter.1 (mem_filter.1 b).1).2.1
              omega
          have a := split X0
          have b := split Y0
          have n1 := cnt1 d d1
          rw [← hPC] at a
          rw [← hQC] at b
          have m2 : 2 ≤ ht' (d + 1 + k) := by
            rcases le_or_gt j.val (d + 1 + k) with w | w
            · exact c2 _ w (by omega)
            · exact d2 _ (by omega) w
          simp only [hht] at m2
          omega)
      refine ⟨fun _ => ⟨Z, hZ, sZ, fun _ => ⟨a, b, p⟩⟩, cC, ?_⟩
      have cZ : (bX Z (c - d - 1)).card = (bY Z (c - d - 1)).card := by
        obtain ⟨m, f', g', hf', hg', u, v, -⟩ := exists_seat_listing hZ sZ
        rw [← u, ← v, card_image_of_injective _ hf'.injective,
          card_image_of_injective _ hg'.injective]
      rw [hC0, ← a, ← b, minor_shift (d + 1) _ heC (lamT N) (lamT _)
        (lamT_shiftPos _ _ heC) _ _ cZ, minor_eq_cellSchur hZ sZ]
      exact nz Z hZ
  obtain ⟨ownerZ, cC, C00⟩ := ownerData
  -- the primes
  have Cdiv : ∀ {p : Lambda} {wp : ℕ}, Irreducible p →
      MvPolynomial.IsWeightedHomogeneous lambdaWeight p wp → (wp = wL ∨ wp = wR) → ¬p ∣ C0 := by
    intro p wp ip hp which
    have sC : ∑ q ∈ QC, q.val ≤ ∑ q ∈ PC, q.val ∧
        ((∑ q ∈ PC, q.val : ℕ) : ℤ) - (∑ q ∈ QC, q.val : ℕ) < wp := by
      have split : ∀ s : Finset (Fin (N + 1)),
          ∑ p ∈ s.filter (fun p => p.val ≤ d), p.val
              + ∑ p ∈ s.filter (fun p => d < p.val ∧ p.val ≤ c), p.val
            = ∑ p ∈ s.filter (fun p => p.val ≤ c), p.val := by
        intro s
        rw [← sum_union]
        · congr 1
          ext p
          simp only [mem_union, mem_filter]
          constructor
          · rintro (⟨u, v⟩ | ⟨u, -, v⟩)
            exacts [⟨u, by omega⟩, ⟨u, v⟩]
          · rintro ⟨u, v⟩
            rcases le_or_gt p.val d with w | w
            exacts [Or.inl ⟨u, w⟩, Or.inr ⟨u, w, v⟩]
        · refine disjoint_left.2 fun p a b => ?_
          have := (mem_filter.1 a).2
          have := (mem_filter.1 b).2.1
          omega
      have low : ∀ e, ht' e = 1 →
          ((∑ p ∈ X0.filter (fun p => p.val ≤ e), p.val : ℕ) : ℤ)
            - (∑ p ∈ Y0.filter (fun p => p.val ≤ e), p.val : ℕ)
          = (∑ k ∈ range e, ht' k) - e := by
        intro e ee
        have a := congrArg (Nat.cast : ℕ → ℤ) (sum_add_sum_counts X0 e)
        have b := congrArg (Nat.cast : ℕ → ℤ) (sum_add_sum_counts Y0 e)
        have s : (∑ k ∈ range e, ht' k)
            = ((∑ k ∈ range e, cnt Y0 k : ℕ) : ℤ) - (∑ k ∈ range e, cnt X0 k : ℕ) := by
          simp only [hht, sum_sub_distrib, Nat.cast_sum]
        have n1 := cnt1 e ee
        simp only [s, hcnt] at n1 ⊢
        push_cast [n1] at a b ⊢
        linear_combination a - b
      have lc := low c c1
      have ld := low d d1
      have a := split X0
      have b := split Y0
      rw [← hPC] at a
      rw [← hQC] at b
      have mid : ((∑ q ∈ PC, q.val : ℕ) : ℤ) - (∑ q ∈ QC, q.val : ℕ)
          = (∑ k ∈ Ico d c, ht' k) - ((c : ℤ) - d) := by
        rw [sum_Ico_eq_sub _ dc.le]
        push_cast [← a, ← b] at lc ld ⊢
        linear_combination lc - ld
      have midnn : (c : ℤ) - d ≤ ∑ k ∈ Ico d c, ht' k := by
        have : ∑ _k ∈ Ico d c, (1 : ℤ) ≤ ∑ k ∈ Ico d c, ht' k :=
          sum_le_sum fun k hk => hpos k (by
            have := (mem_Ico.1 hk).2
            omega)
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub dc.le] at this
        exact this
      have pre : ∀ e : ℕ, e ≤ N → (e : ℤ) ≤ ∑ k ∈ range e, ht' k := by
        intro e eN
        have : ∑ _k ∈ range e, (1 : ℤ) ≤ ∑ k ∈ range e, ht' k :=
          sum_le_sum fun k hk => hpos k (by
            have := mem_range.1 hk
            omega)
        rwa [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      refine ⟨by omega, ?_⟩
      rw [mid]
      rcases which with q | q
      · rw [q, wLe]
        simp only [hweight]
        rw [sum_Ico_eq_sub _ dc.le]
        have := pre d (by omega)
        omega
      · -- the block is also the one below the reflected upper cut
        set d' := N - 1 - c with hd'
        have d'1 : ht' d' = 1 := by rw [hd', hsym c cN]; exact c1
        have mirror : ∑ k ∈ Ico d c, ht' k = ∑ k ∈ Ico d' c', ht' k := by
          have e1 : ∑ k ∈ Ico d c, ht' k = ∑ k ∈ Ioc d' c', ht' k := by
            refine sum_nbij' (fun k => N - 1 - k) (fun k => N - 1 - k) (fun k hk => ?_)
              (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) fun k hk => ?_
            all_goals simp only [mem_Ico, mem_Ioc]
              at hk ⊢
            · omega
            · omega
            · omega
            · omega
            · exact (hsym k (by omega)).symm
          have d'c' : d' < c' := by omega
          have h1 : ∑ k ∈ Ico d' c', ht' k + ht' c' = ∑ k ∈ Ioc d' c', ht' k + ht' d' :=
            (sum_Ico_add_eq_sum_Icc d'c'.le).trans (sum_Ioc_add_eq_sum_Icc d'c'.le).symm
          rw [e1]
          omega
        rw [q, wRe]
        simp only [hweight]
        rw [mirror, sum_Ico_eq_sub _ (by omega : d' ≤ c')]
        have h1 := pre d' (by omega)
        have h2 : (d' : ℤ) < (t.val : ℤ) := by exact_mod_cast (show d' < t.val by omega)
        have h3 : c' + d = d' + c := sub_sub_add N c d (lt_trans dc cN) cN
        have h4 := congrArg (Nat.cast : ℕ → ℤ) h3
        rw [Nat.cast_add, Nat.cast_add] at h4
        linarith
    obtain ⟨o1, o2⟩ := sC
    have Cw : MvPolynomial.IsWeightedHomogeneous lambdaWeight C0
        ((∑ q ∈ PC, q.val) - ∑ q ∈ QC, q.val) :=
      minor_weight cC (by omega)
    exact not_dvd_of_weightedDegree_lt Cw hp (by omega) C00
  have L00 : L0 ≠ 0 := Lirr.ne_zero
  have R00 : R0 ≠ 0 := Rirr.ne_zero
  have LnR : ¬L0 ∣ R0 := not_dvd_of_irreducible_weight Lirr Rirr Lw Rw LR
  have RnL : ¬R0 ∣ L0 := not_dvd_of_irreducible_weight Rirr Lirr Rw Lw LR.symm
  have Ld : L0 ∣ dminor Y PL QL := by
    have : L0 ∣ dminor Y PL QL * R0 * C0 := by
      have e : dminor Y PL QL * R0 * C0
          = L0 * (R0 * dminor Y PC QC - dminor Y PR QR * C0) := by
        linear_combination -key
      rw [e]
      exact dvd_mul_right _ _
    rcases Lirr.prime.dvd_or_dvd this with w | w
    · exact (Lirr.prime.dvd_or_dvd w).resolve_right LnR
    · exact absurd w (Cdiv Lirr Lw (Or.inl rfl))
  have Rd : R0 ∣ dminor Y PR QR := by
    have : R0 ∣ dminor Y PR QR * L0 * C0 := by
      have e : dminor Y PR QR * L0 * C0
          = R0 * (L0 * dminor Y PC QC - dminor Y PL QL * C0) := by
        linear_combination -key
      rw [e]
      exact dvd_mul_right _ _
    rcases Rirr.prime.dvd_or_dvd this with w | w
    · exact (Rirr.prime.dvd_or_dvd w).resolve_right RnL
    · exact absurd w (Cdiv Rirr Rw (Or.inr rfl))
  have const : ∀ (P Q : Finset (Fin (N + 1))) (w : ℕ), P.card = Q.card →
      ∑ p ∈ P, p.val = ∑ q ∈ Q, q.val + w → minor (lamT N) P Q ≠ 0 →
      MvPolynomial.IsWeightedHomogeneous lambdaWeight (minor (lamT N) P Q) w →
      minor (lamT N) P Q ∣ dminor Y P Q →
      ∃ r : ℚ, dminor Y P Q = MvPolynomial.C r * minor (lamT N) P Q := by
    rintro P Q w cPQ sPQ ne hw ⟨q, hq⟩
    obtain ⟨r, rfl⟩ := eq_C_of_weight ne hw (hq ▸ dminor_weight Y cPQ sPQ ne)
    exact ⟨r, by rw [hq, mul_comm]⟩
  obtain ⟨rL, eL⟩ := const PL QL wL cL sumL L00 Lw Ld
  obtain ⟨rR, eR⟩ := const PR QR wR cR sumR R00 Rw Rd
  have eC : dminor Y PC QC = MvPolynomial.C (rL + rR) * C0 := by
    refine mul_left_cancel₀ (mul_ne_zero L00 R00) ?_
    rw [key, eL, eR, ← hL0, ← hR0, map_add]
    ring
  -- the transfers
  have offL : ∀ p, p ∈ PL ∨ p ∈ QL → Y p = 0 := by
    rintro p (hp | hp)
    · rcases mem_insert.1 hp with rfl | hp
      exacts [Yj, YX p (Or.inl (mem_filter.1 hp).1)]
    · exact YX p (Or.inr (mem_filter.1 hp).1)
  have offR : ∀ p, p ∈ PR ∨ p ∈ QR → Y p = 0 := by
    rintro p (hp | hp)
    · exact YX p (Or.inl (mem_filter.1 hp).1)
    · rcases mem_insert.1 hp with rfl | hp
      exacts [Yj, YX p (Or.inr (mem_filter.1 hp).1)]
  have offC : ∀ p, p ∈ PC ∨ p ∈ QC → Y p = 0 := by
    rintro p (hp | hp)
    exacts [YX p (Or.inl (mem_filter.1 hp).1), YX p (Or.inr (mem_filter.1 hp).1)]
  have TL := block_transfer 0 c heL (by omega) PL QL ZL hZL sZL aL bL' pL Y signed offL eL
  have TR := block_transfer (d + 1) (N - d - 1) heR (by omega) PR QR ZR hZR sZR aR bR pR Y
    signed offR eR
  -- the two installed words
  set K1 := univ.filter fun q : Fin (N + 1) => Y q = 1 with hK1
  set K2 := univ.filter fun q : Fin (N + 1) => Y q = -1 with hK2
  have revK : K1.image Fin.rev = K2 := by
    ext q
    rw [mem_image, hK2, mem_filter]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨mem_univ _, by rw [h.odd, (mem_filter.1 ha).2]⟩
    · rintro ⟨-, e⟩
      exact ⟨q.rev, mem_filter.2 ⟨mem_univ _, by rw [h.odd, e, neg_neg]⟩, Fin.rev_rev q⟩
  have inB : ∀ (c0 : ℤ) (lo M : ℕ), inBlock Y c0 lo M
      = (univ.filter fun q => Y q = c0).filter fun q => lo ≤ q.val ∧ q.val ≤ lo + M := by
    intro c0 lo M
    rw [inBlock, filter_filter]
  set side : Finset (Fin (N + 1)) → Prop := fun K =>
    minor (lamT N) (insert j ((X0 ∪ K).filter fun p => p.val ≤ c))
        ((Y0 ∪ K).filter fun p => p.val ≤ c) = minor (lamT N) (PL ∪ inBlock Y 1 0 c)
          (QL ∪ inBlock Y 1 0 c) with hside
  have sets : ∀ c0 : ℤ,
      insert j ((X0 ∪ univ.filter fun q => Y q = c0).filter fun p => p.val ≤ c)
          = PL ∪ inBlock Y c0 0 c
        ∧ (Y0 ∪ univ.filter fun q => Y q = c0).filter (fun p => p.val ≤ c)
          = QL ∪ inBlock Y c0 0 c
        ∧ (X0 ∪ univ.filter fun q => Y q = c0).filter (fun p => d < p.val)
          = PR ∪ inBlock Y c0 (d + 1) (N - d - 1)
        ∧ insert j ((Y0 ∪ univ.filter fun q => Y q = c0).filter fun p => d < p.val)
          = QR ∪ inBlock Y c0 (d + 1) (N - d - 1)
        ∧ (X0 ∪ univ.filter fun q => Y q = c0).filter (fun p => d < p.val ∧ p.val ≤ c)
          = PC ∪ inBlock Y c0 (d + 1) (c - d - 1)
        ∧ (Y0 ∪ univ.filter fun q => Y q = c0).filter (fun p => d < p.val ∧ p.val ≤ c)
          = QC ∪ inBlock Y c0 (d + 1) (c - d - 1) := by
    intro c0
    have B0 : inBlock Y c0 0 c = (univ.filter fun q => Y q = c0).filter fun p => p.val ≤ c := by
      rw [inB]
      exact filter_congr fun q _ => by omega
    have B1 : inBlock Y c0 (d + 1) (N - d - 1)
        = (univ.filter fun q => Y q = c0).filter fun p => d < p.val := by
      rw [inB]
      refine filter_congr fun q _ => ?_
      have := le q
      omega
    have B2 : inBlock Y c0 (d + 1) (c - d - 1)
        = (univ.filter fun q => Y q = c0).filter fun p => d < p.val ∧ p.val ≤ c := by
      rw [inB]
      exact filter_congr fun q _ => by omega
    rw [B0, B1, B2, hPL, hQL, hPR, hQR, hPC, hQC]
    simp only [filter_union, insert_union, and_self]
  have installed_sets : bX (installed E (level S Y 1)) N = X0 ∪ K1
      ∧ bY (installed E (level S Y 1)) N = Y0 ∪ K1 := by
    have nK : Neutral E (level S Y 1) := neutral_level h.span_eq h.neutral Y 1
    have lev : ∀ q : Fin (N + 1), q.val ∈ level S Y 1 ↔ Y q = 1 := by
      intro q
      rw [mem_level]
      constructor
      · rintro ⟨a, -, u, v⟩
        rwa [← Fin.ext v]
      · exact fun u => ⟨q, h.support q (u ▸ one_ne_zero), u, rfl⟩
    constructor <;> ext q
    · rw [mem_union, mem_bX, mem_boundaryX_installed hE nK, lev, hX0, mem_bX, hK1, mem_filter]
      simp
    · rw [mem_union, mem_bY, mem_boundaryY_installed hE nK, lev, hY0, mem_bY, hK1, mem_filter]
      simp
  have sD : span (installed E (level S Y 1)) = N :=
    (span_installed hE (neutral_level h.span_eq h.neutral Y 1)).trans h.span_eq
  obtain ⟨m, fD, gD, hfD, hgD, iXD, iYD, topD, botD, -⟩ := exists_seat_listing hD sD
  have iXD' := iXD.trans installed_sets.1
  have iYD' := iYD.trans installed_sets.2
  -- the product identity on a doubled word
  have facts : ∀ (K : Finset (Fin (N + 1))) (c0 : ℤ), c0 ≠ 0 → K = univ.filter (fun q => Y q = c0)
      → Disjoint K X0 ∧ Disjoint K Y0 ∧ j ∉ K := by
    intro K c0 h0 eK
    have z : ∀ q ∈ K, Y q ≠ 0 := fun q hq => by
      rw [eK, mem_filter] at hq
      rw [hq.2]
      exact h0
    exact ⟨disjoint_left.2 fun q a b => z q a (YX q (Or.inl b)),
      disjoint_left.2 fun q a b => z q a (YX q (Or.inr b)), fun a => z j a Yj⟩
  have F1 := facts K1 1 one_ne_zero hK1
  have F2 := facts K2 (-1) (by norm_num) hK2
  have counts : ∀ K, Disjoint K X0 → Disjoint K Y0 → ∀ e, ht' e = 1 →
      cnt (Y0 ∪ K) e = cnt (X0 ∪ K) e + 1 := by
    intro K dX dY e ee
    have u : ∀ s : Finset (Fin (N + 1)), Disjoint K s → cnt (s ∪ K) e = cnt s e + cnt K e := by
      intro s ds
      simp only [hcnt]
      rw [filter_union, card_union_of_disjoint (disjoint_filter_filter ds.symm)]
    rw [u X0 dX, u Y0 dY, cnt1 e ee]
    omega
  have identity : ∀ (K : Finset (Fin (N + 1))), Disjoint K X0 → Disjoint K Y0 → j ∉ K →
      ∀ (m' : ℕ) (f' g' : Fin (m' + 1) → Fin (N + 1)), StrictMono f' → StrictMono g' →
        univ.image f' = X0 ∪ K → univ.image g' = Y0 ∪ K → f' (Fin.last m') = Fin.last N →
        g' 0 = 0 →
      rowSub (lamT N) f' g' (Fin.last N) j * colSub (lamT N) f' g' 0 j
          * minor (lamT N) ((X0 ∪ K).filter fun p => d < p.val ∧ p.val ≤ c)
            ((Y0 ∪ K).filter fun p => d < p.val ∧ p.val ≤ c)
        = (-1) ^ ((((X0 ∪ K).erase (Fin.last N)).filter fun p => j < p).card
              + (((Y0 ∪ K).erase 0).filter fun p => p < j).card)
          * minor (lamT N) (insert j ((X0 ∪ K).filter fun p => p.val ≤ c))
            ((Y0 ∪ K).filter fun p => p.val ≤ c)
          * minor (lamT N) ((X0 ∪ K).filter fun p => d < p.val)
            (insert j ((Y0 ∪ K).filter fun p => d < p.val))
          * minor (lamT N) ((X0 ∪ K).erase (Fin.last N)) ((Y0 ∪ K).erase 0) := by
    intro K dX dY jK m' f' g' hf' hg' iX' iY' top' bot'
    exact product_identity (lamT N) lamT_low f' g' hf' hg' iX' iY' top' bot' j
      (fun c => (mem_union.1 c).elim jn.1 jK) (fun c => (mem_union.1 c).elim jn.2 jK) d c dj jc cN
      (counts K dX dY c c1) (counts K dX dY d d1)
  -- the turned word
  set fS := Fin.rev ∘ gD ∘ Fin.rev with hfS
  set gS := Fin.rev ∘ fD ∘ Fin.rev with hgS
  have iXS : univ.image fS = X0 ∪ K2 := by
    rw [hfS, image_rev_listing, iYD', image_union, revY, revK]
  have iYS : univ.image gS = Y0 ∪ K2 := by
    rw [hgS, image_rev_listing, iXD', image_union, revX, revK]
  have topS : fS (Fin.last m) = Fin.last N := by
    simp only [hfS, Function.comp_apply, Fin.rev_last, botD, Fin.rev_zero]
  have botS : gS 0 = 0 := by
    simp only [hgS, Function.comp_apply, Fin.rev_zero, topD, Fin.rev_last]
  have I1 := identity K1 F1.1 F1.2.1 F1.2.2 m fD gD hfD hgD iXD' iYD' topD botD
  have I2 := identity K2 F2.1 F2.2.1 F2.2.2 m fS gS (strictMono_rev_listing hgD)
    (strictMono_rev_listing hfD) iXS iYS topS botS
  have anti : ∀ i k : Fin (N + 1), lamT N i k = lamT N k.rev i.rev := fun i k =>
    (lamT_rev k i).symm
  -- the factors agree
  have s1 := sets 1
  have s2 := sets (-1)
  rw [← hK1] at s1
  rw [← hK2] at s2
  have eqL : minor (lamT N) (insert j ((X0 ∪ K1).filter fun p => p.val ≤ c))
        ((Y0 ∪ K1).filter fun p => p.val ≤ c)
      = minor (lamT N) (insert j ((X0 ∪ K2).filter fun p => p.val ≤ c))
        ((Y0 ∪ K2).filter fun p => p.val ≤ c) := by
    rw [s1.1, s1.2.1, s2.1, s2.2.1]
    exact TL.1
  have eqR : minor (lamT N) ((X0 ∪ K1).filter fun p => d < p.val)
        (insert j ((Y0 ∪ K1).filter fun p => d < p.val))
      = minor (lamT N) ((X0 ∪ K2).filter fun p => d < p.val)
        (insert j ((Y0 ∪ K2).filter fun p => d < p.val)) := by
    rw [s1.2.2.1, s1.2.2.2.1, s2.2.2.1, s2.2.2.2.1]
    exact TR.1
  have eqC : minor (lamT N) ((X0 ∪ K1).filter fun p => d < p.val ∧ p.val ≤ c)
        ((Y0 ∪ K1).filter fun p => d < p.val ∧ p.val ≤ c)
      = minor (lamT N) ((X0 ∪ K2).filter fun p => d < p.val ∧ p.val ≤ c)
        ((Y0 ∪ K2).filter fun p => d < p.val ∧ p.val ≤ c)
      ∧ minor (lamT N) ((X0 ∪ K1).filter fun p => d < p.val ∧ p.val ≤ c)
        ((Y0 ∪ K1).filter fun p => d < p.val ∧ p.val ≤ c) ≠ 0 := by
    rw [s1.2.2.2.2.1, s1.2.2.2.2.2, s2.2.2.2.2.1, s2.2.2.2.2.2]
    rcases (show c = d + 1 ∨ d + 2 ≤ c by omega) with q | q
    · obtain ⟨a, b⟩ := owner q
      have empty : ∀ c0 : ℤ, c0 ≠ 0 → inBlock Y c0 (d + 1) (c - d - 1) = ∅ := by
        intro c0 h0
        refine filter_eq_empty_iff.2 fun p _ w => ?_
        have : p = j := Fin.ext (by omega)
        exact h0 (by rw [← w.1, this, Yj])
      rw [empty 1 one_ne_zero, empty (-1) (by norm_num), union_empty, union_empty]
      exact ⟨rfl, hC0 ▸ C00⟩
    · have heC : d + 1 + (c - d - 1) ≤ N := by omega
      obtain ⟨Z, hZ, sZ, bZ⟩ := ownerZ q
      obtain ⟨a, b, p⟩ := bZ heC
      exact block_transfer (d + 1) (c - d - 1) heC (by omega) PC QC Z hZ sZ a b p Y signed offC
        eC
  have eqK : minor (lamT N) ((X0 ∪ K2).erase (Fin.last N)) ((Y0 ∪ K2).erase 0)
      = minor (lamT N) ((X0 ∪ K1).erase (Fin.last N)) ((Y0 ∪ K1).erase 0) := by
    have a : (X0 ∪ K2).erase (Fin.last N) = ((Y0 ∪ K1).erase 0).image Fin.rev := by
      rw [image_erase Fin.rev_injective, image_union, revY, revK, Fin.rev_zero]
    have b : (Y0 ∪ K2).erase 0 = ((X0 ∪ K1).erase (Fin.last N)).image Fin.rev := by
      rw [image_erase Fin.rev_injective, image_union, revX, revK, Fin.rev_last]
    have back : ∀ s : Finset (Fin (N + 1)), (s.image Fin.rev).image Fin.rev = s := fun s => by
      rw [image_image]
      simp [Function.comp_def]
    have cD : ((X0 ∪ K1).erase (Fin.last N)).card = ((Y0 ∪ K1).erase 0).card := by
      have c1' : (X0 ∪ K1).card = (Y0 ∪ K1).card := by
        rw [← iXD', ← iYD', card_image_of_injective _ hfD.injective,
          card_image_of_injective _ hgD.injective]
      rw [card_erase_of_mem (mem_union_left _ lX), card_erase_of_mem (mem_union_left _ zY), c1']
    rw [a, b, minor_anti (lamT N) (lamT N) anti _ _ (by
      rw [card_image_of_injective _ Fin.rev_injective, card_image_of_injective _ Fin.rev_injective,
        cD]), back, back]
  have parity : (((X0 ∪ K2).erase (Fin.last N)).filter fun p => j < p).card
        + (((Y0 ∪ K2).erase 0).filter fun p => p < j).card
      = (((X0 ∪ K1).erase (Fin.last N)).filter fun p => j < p).card
        + (((Y0 ∪ K1).erase 0).filter fun p => p < j).card := by
    have one : ∀ (K : Finset (Fin (N + 1))), Disjoint K X0 → Disjoint K Y0 → j ∉ K →
        (∀ q ∈ K, q ≠ 0 ∧ q ≠ Fin.last N) →
        (((X0 ∪ K).erase (Fin.last N)).filter fun p => j < p).card
          + (((Y0 ∪ K).erase 0).filter fun p => p < j).card
        = ((X0.erase (Fin.last N)).filter fun p => j < p).card
          + ((Y0.erase 0).filter fun p => p < j).card + K.card := by
      intro K dX dY jK ends
      have u : ∀ (s : Finset (Fin (N + 1))) (a : Fin (N + 1)) (r : Fin (N + 1) → Prop)
          [DecidablePred r], Disjoint K s → a ∉ K →
          (((s ∪ K).erase a).filter r).card
            = ((s.erase a).filter r).card + (K.filter r).card := by
        intro s a r _ ds aK
        rw [erase_union_distrib, erase_eq_of_notMem aK, filter_union, card_union_of_disjoint
          (disjoint_filter_filter (ds.symm.mono_left (erase_subset _ _)))]
      rw [u X0 _ _ dX fun c => (ends _ c).2 rfl, u Y0 _ _ dY fun c => (ends _ c).1 rfl]
      have split : (K.filter fun p => j < p).card + (K.filter fun p => p < j).card = K.card := by
        have e : K.filter (fun p => p < j) = K.filter fun p => ¬j < p := by
          refine filter_congr fun q hq => ?_
          have : q ≠ j := fun c => jK (c ▸ hq)
          exact ⟨fun a b => lt_asymm a b, fun a => lt_of_le_of_ne (not_lt.1 a) this⟩
        rw [e, card_filter_add_card_filter_not]
      omega
    have ends : ∀ (K : Finset (Fin (N + 1))), Disjoint K X0 → Disjoint K Y0 →
        ∀ q ∈ K, q ≠ 0 ∧ q ≠ Fin.last N := fun K dX dY q hq =>
      ⟨fun e => disjoint_left.1 dY hq (e ▸ zY), fun e => disjoint_left.1 dX hq (e ▸ lX)⟩
    rw [one K1 F1.1 F1.2.1 F1.2.2 (ends K1 F1.1 F1.2.1),
      one K2 F2.1 F2.2.1 F2.2.2 (ends K2 F2.1 F2.2.1), ← revK,
      card_image_of_injective _ Fin.rev_injective]
  have same : rowSub (lamT N) fD gD (Fin.last N) j * colSub (lamT N) fD gD 0 j
      = rowSub (lamT N) fS gS (Fin.last N) j * colSub (lamT N) fS gS 0 j := by
    refine mul_right_cancel₀ eqC.2 ?_
    rw [I1]
    conv_rhs => rw [eqC.1]
    rw [I2, parity, eqK, eqL, eqR]
  have turned : rowSub (lamT N) fS gS (Fin.last N) j * colSub (lamT N) fS gS 0 j
      = rowSub (lamT N) fD gD (Fin.last N) t * colSub (lamT N) fD gD 0 t := by
    have a : rowSub (lamT N) fS gS (Fin.last N) j = colSub (lamT N) fD gD 0 t :=
      rowSub_anti (lamT N) (lamT N) anti fD gD j
    have b : colSub (lamT N) fS gS 0 j = rowSub (lamT N) fD gD (Fin.last N) t := by
      have := rowSub_anti (lamT N) (lamT N) anti fS gS t
      have u : Fin.rev ∘ gS ∘ Fin.rev = fD := by
        funext i
        simp only [hgS, Function.comp_apply, Fin.rev_rev]
      have v : Fin.rev ∘ fS ∘ Fin.rev = gD := by
        funext i
        simp only [hfS, Function.comp_apply, Fin.rev_rev]
      rw [u, v, ht, Fin.rev_rev] at this
      exact this.symm
    rw [a, b, mul_comm]
  -- the two quadratic values
  have value : ∀ s : Fin (N + 1), s ∉ X0 → s ∉ Y0 → Y s = 0 →
      vacancyValue hD N s * algebraMap Lambda HField
          (minor (lamT N) ((X0 ∪ K1).erase (Fin.last N)) ((Y0 ∪ K1).erase 0)) ^ 2
        = algebraMap Lambda HField (rowSub (lamT N) fD gD (Fin.last N) s
            * colSub (lamT N) fD gD 0 s)
      ∧ minor (lamT N) ((X0 ∪ K1).erase (Fin.last N)) ((Y0 ∪ K1).erase 0) ≠ 0 := by
    intro s sX sY Ys
    have sK : s ∉ K1 := fun c => by
      rw [hK1, mem_filter, Ys] at c
      exact zero_ne_one c.2
    have := vacancyValue_mul_sq hD sD fD gD hfD hgD iXD iYD topD botD s
      (fun c => by
        have : s ∈ bY (installed E (level S Y 1)) N := mem_bY.2 c
        rw [installed_sets.2] at this
        exact (mem_union.1 this).elim sY sK)
      (fun c => by
        have : s ∈ bX (installed E (level S Y 1)) N := mem_bX.2 c
        rw [installed_sets.1] at this
        exact (mem_union.1 this).elim sX sK)
    rwa [installed_sets.1, installed_sets.2] at this
  have v1 := value j jn.1 jn.2 Yj
  have v2 := value t tn.1 tn.2 Yt
  refine mul_right_cancel₀ (pow_ne_zero 2 ((map_ne_zero_iff _
    (IsFractionRing.injective Lambda HField)).2 v1.2)) ?_
  rw [v1.1, v2.1, same, turned]

/-- **`eq:complementary-test`** (`lem:complementary-sites`). -/
theorem complementaryTest : ComplementaryTest := complementaryTest_of vacancyTest vacancyTransfer

end SkewExistenceAyb
