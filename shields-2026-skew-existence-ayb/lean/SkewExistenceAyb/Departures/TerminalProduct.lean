/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.VacancyTest
import SkewExistenceAyb.Induction.Edits
import SkewExistenceAyb.Induction.EditedCoequal

/-!
# The terminal products at a vacancy

The formula `S[j] = ± s_{L_j} / K(j)` of `subsec:terminal-products` at a vacancy `j`, used in the
proof of `lem:complementary-sites`.  `L_j` makes `j` a fall and ends at the first date at or
after `j` with height one, and `K(j)` is the determinant of the proper blocks through that date.

* `terminal_output`: the output `Q[j]` of a connected diagram.
* `vacancyValue_eq_mul`: `v[j] (Mv)_j` is `Q_D[j] Q_{D*}[N - j]`.
* `vacancyValue_terminal`: the product formula for `v[j] (Mv)_j`.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {N : ℕ}

/-- The heat minor on listed rows and columns. -/
noncomputable def heatMinor {ι : Type*} [Fintype ι] [DecidableEq ι] (gr gc : ι → Fin (N + 1)) :
    Lambda :=
  (Matrix.of fun i k => lamT N (gr i) (gc k)).det

/-- Listings with the same rows and columns give the same minor up to sign. -/
theorem heatMinor_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (gr gc : ι → Fin (N + 1)) (fr fc : κ → Fin (N + 1)) (hgr : Function.Injective gr)
    (hgc : Function.Injective gc) (hfr : Function.Injective fr) (hfc : Function.Injective fc)
    (er : Set.range gr = Set.range fr) (ec : Set.range gc = Set.range fc) :
    ∃ ε : ℤˣ, heatMinor gr gc = (ε : ℤ) * heatMinor fr fc := by
  set r : κ ≃ ι := (Equiv.ofInjective fr hfr).trans
    ((Equiv.subtypeEquivRight fun x => by rw [er]).trans (Equiv.ofInjective gr hgr).symm) with hr
  set s : κ ≃ ι := (Equiv.ofInjective fc hfc).trans
    ((Equiv.subtypeEquivRight fun x => by rw [ec]).trans (Equiv.ofInjective gc hgc).symm) with hs
  have gr_r : ∀ k, gr (r k) = fr k := fun k => by
    rw [hr]
    exact Equiv.apply_ofInjective_symm hgr _
  have gc_s : ∀ k, gc (s k) = fc k := fun k => by
    rw [hs]
    exact Equiv.apply_ofInjective_symm hgc _
  set M := Matrix.of fun i k => lamT N (gr i) (gc k) with hM
  have e : (Matrix.of fun i k => lamT N (fr i) (fc k))
      = (M.submatrix r r).submatrix id (s.trans r.symm) := by
    ext i k : 1
    simp only [of_apply, submatrix_apply, id, Equiv.trans_apply, Equiv.apply_symm_apply, hM,
      gr_r, gc_s]
  refine ⟨Equiv.Perm.sign (s.trans r.symm), ?_⟩
  unfold heatMinor
  rw [e, det_permute', det_submatrix_equiv_self, ← hM, ← mul_assoc, ← Int.cast_mul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- **Factorization at a cut.**  If the first block of rows lies at or below `c` and the second
block of columns lies above `c`, the minor is the product of the two diagonal blocks. -/
theorem heatMinor_cut {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (r1 c1 : α → Fin (N + 1)) (r2 c2 : β → Fin (N + 1)) {c : ℕ} (h1 : ∀ i, (r1 i).val ≤ c)
    (h2 : ∀ k, c < (c2 k).val) :
    heatMinor (Sum.elim r1 r2) (Sum.elim c1 c2) = heatMinor r1 c1 * heatMinor r2 c2 := by
  unfold heatMinor
  have e : (Matrix.of fun i k => lamT N (Sum.elim r1 r2 i) (Sum.elim c1 c2 k))
      = fromBlocks (Matrix.of fun i k => lamT N (r1 i) (c1 k)) 0
        (Matrix.of fun i k => lamT N (r2 i) (c1 k))
        (Matrix.of fun i k => lamT N (r2 i) (c2 k)) := by
    ext i k : 1
    rcases i with i | i <;> rcases k with k | k
    · rfl
    · change lamT N (r1 i) (c2 k) = 0
      have a := h1 i
      have b := h2 k
      rw [lamT, of_apply, hh_of_neg (by omega)]
    · rfl
    · rfl
  rw [e, det_fromBlocks_zero₁₂]

/-- The positions of a finite set of naturals at most `N`, listed increasingly. -/
def listing (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) (i : Fin s.card) : Fin (N + 1) :=
  ⟨s.orderEmbOfFin rfl i, Nat.lt_succ_of_le (hs _ (orderEmbOfFin_mem _ _ _))⟩

theorem listing_injective (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) :
    Function.Injective (listing s hs) := fun _ _ h =>
  (s.orderEmbOfFin rfl).injective (Fin.mk.inj h)

theorem range_listing_val (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) :
    Set.range (fun i => (listing s hs i).val) = ↑s :=
  range_orderEmbOfFin s rfl

theorem mem_range_listing (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) (v : Fin (N + 1)) :
    v ∈ Set.range (listing s hs) ↔ v.val ∈ s := by
  rw [← mem_coe, ← range_listing_val s hs]
  exact ⟨fun ⟨i, h⟩ => ⟨i, by rw [← h]⟩, fun ⟨i, h⟩ => ⟨i, Fin.ext h⟩⟩

/-- A minor listed by any injective families factorizes at a cut into the two blocks. -/
theorem heatMinor_split {ι : Type*} [Fintype ι] [DecidableEq ι] (gr gc : ι → Fin (N + 1))
    (hgr : Function.Injective gr) (hgc : Function.Injective gc) (c : ℕ)
    (R1 C1 R2 C2 : Finset ℕ) (bR1 : ∀ k ∈ R1, k ≤ N) (bC1 : ∀ k ∈ C1, k ≤ N)
    (bR2 : ∀ k ∈ R2, k ≤ N) (bC2 : ∀ k ∈ C2, k ≤ N)
    (mr : ∀ v, v ∈ Set.range gr ↔ v.val ∈ R1 ∨ v.val ∈ R2)
    (mc : ∀ v, v ∈ Set.range gc ↔ v.val ∈ C1 ∨ v.val ∈ C2)
    (low : ∀ k ∈ R1, k ≤ c) (high : ∀ k ∈ R2, c < k) (lowC : ∀ k ∈ C1, k ≤ c)
    (highC : ∀ k ∈ C2, c < k) (h1 : R1.card = C1.card) (h2 : R2.card = C2.card) :
    ∃ ε : ℤˣ, heatMinor gr gc = (ε : ℤ) *
      (heatMinor (listing R1 bR1) (fun i => listing C1 bC1 (finCongr h1 i))
        * heatMinor (listing R2 bR2) (fun i => listing C2 bC2 (finCongr h2 i))) := by
  set r1 := listing R1 bR1 with hr1
  set r2 := listing R2 bR2 with hr2
  set c1 := fun i => listing C1 bC1 (finCongr h1 i) with hc1
  set c2 := fun i => listing C2 bC2 (finCongr h2 i) with hc2
  have rc1 : Set.range c1 = Set.range (listing C1 bC1) :=
    (finCongr h1).surjective.range_comp (listing C1 bC1)
  have rc2 : Set.range c2 = Set.range (listing C2 bC2) :=
    (finCongr h2).surjective.range_comp (listing C2 bC2)
  have inj : ∀ {α β : Type} (f : α → Fin (N + 1)) (g : β → Fin (N + 1)), Function.Injective f →
      Function.Injective g → (∀ a, (f a).val ≤ c) → (∀ b, c < (g b).val) →
      Function.Injective (Sum.elim f g) := by
    intro α β f g hf hg lf hg'
    refine Function.Injective.sumElim hf hg fun a b h => ?_
    have x := lf a
    have y := hg' b
    rw [h] at x
    omega
  have v1 : ∀ i, (r1 i).val ∈ R1 := fun i => orderEmbOfFin_mem _ _ _
  have v2 : ∀ i, (r2 i).val ∈ R2 := fun i => orderEmbOfFin_mem _ _ _
  have w1 : ∀ i, (c1 i).val ∈ C1 := fun i => orderEmbOfFin_mem _ _ _
  have w2 : ∀ i, (c2 i).val ∈ C2 := fun i => orderEmbOfFin_mem _ _ _
  obtain ⟨ε, h⟩ := heatMinor_reindex gr gc (Sum.elim r1 r2) (Sum.elim c1 c2) hgr hgc
    (inj r1 r2 (listing_injective _ _) (listing_injective _ _) (fun i => low _ (v1 i))
      fun i => high _ (v2 i))
    (inj c1 c2 ((listing_injective _ _).comp (finCongr h1).injective)
      ((listing_injective _ _).comp (finCongr h2).injective) (fun i => lowC _ (w1 i))
      fun i => highC _ (w2 i))
    (by
      ext v
      rw [mr, Set.Sum.elim_range, Set.mem_union, mem_range_listing, mem_range_listing])
    (by
      ext v
      rw [mc, Set.Sum.elim_range, Set.mem_union, rc1, rc2, mem_range_listing,
        mem_range_listing])
  exact ⟨ε, by rw [h, heatMinor_cut r1 c1 r2 c2 (c := c) (fun i => low _ (v1 i))
    fun i => highC _ (w2 i)]⟩

/-! ### The output at a vacancy -/

/-- The determinant `K(c)` of the proper blocks of `D` through the date `c`. -/
noncomputable def cutCofactor (D : Diagram) (N c : ℕ) : Lambda :=
  if h : ((boundaryX D).filter (· ≤ c)).card
      = ((boundaryY D).filter fun k => 0 < k ∧ k ≤ c).card ∧ c ≤ N then
    heatMinor (listing ((boundaryX D).filter (· ≤ c))
        (fun _ hk => (mem_filter.1 hk).2.trans h.2))
      (fun i => listing ((boundaryY D).filter fun k => 0 < k ∧ k ≤ c)
        (fun _ hk => (mem_filter.1 hk).2.2.trans h.2) (finCongr h.1 i))
  else 0

set_option maxHeartbeats 800000 in
-- one assembly of the Cramer expression and its two factorizations
/-- **The output at a vacancy.**  Let `j` be a vacancy of `D` and `c` the first date at or after
`j` with height one.  Then `L_j`, obtained by making `j` a fall in the prefix through `c`, is a
connected diagram, and `Q[j] K(c) = ± s_{L_j}`. -/
theorem terminal_output {D : Diagram} (hD : IsConnectedSkew D) (hN : span D = N)
    (j : Fin (N + 1)) (jY : j.val ∉ boundaryY D) (jX : j.val ∉ boundaryX D) {c : ℕ}
    (jc : j.val ≤ c) (cN : c < N) (h1 : heightB D c = 1)
    (high : ∀ k, j.val ≤ k → k < c → 2 ≤ heightB D k) :
    ∃ L : Diagram, IsConnectedSkew L ∧ Induction.IsRemoval D L .X j.val c ∧
      cutCofactor D N c ≠ 0 ∧ ∃ ε : ℤˣ,
        coeff j.val (signal hD N) * algebraMap Lambda HField (cutCofactor D N c)
          = (ε : ℤ) * algebraMap Lambda HField (cellSchur L) := by
  obtain ⟨T⟩ := nonempty_seats hD
  have mX : ∀ {k}, k ∈ boundaryX D ↔ ∃ i, T.x i = k := T.mem_boundaryX
  have mY : ∀ {k}, k ∈ boundaryY D ↔ ∃ i, T.y i = k := T.mem_boundaryY
  have xN : ∀ i, T.x i ≤ N := fun i => hN ▸ T.x_le i
  have yN : ∀ i, T.y i < N := fun i => hN ▸ T.y_lt i
  have Xle : ∀ k ∈ boundaryX D, k ≤ N := fun k hk => by
    obtain ⟨i, rfl⟩ := mX.1 hk
    exact xN i
  have Yle : ∀ k ∈ boundaryY D, k ≤ N := fun k hk => by
    obtain ⟨i, rfl⟩ := mY.1 hk
    exact (yN i).le
  have j0 : 0 < j.val := Nat.pos_of_ne_zero fun h => jY (mY.2 ⟨0, by rw [T.y_zero, h]⟩)
  have X0 : (0 : ℕ) ∉ boundaryX D := fun h => by
    obtain ⟨i, hi⟩ := mX.1 h
    have := T.y_lt_x i
    omega
  have NX : N ∈ boundaryX D := mX.2 ⟨Fin.last _, by rw [T.x_last, hN]⟩
  have NY : N ∉ boundaryY D := fun h => by
    obtain ⟨i, hi⟩ := mY.1 h
    exact (yN i).ne hi
  -- the diagram `L_j`
  have bit : support (wordX D) (wordY D) .X j.val = 1 := by
    have b : wordX D j.val = 0 := by
      have h01 := (closedWord_wordX_wordY hD).binary j.val j0 (by omega)
      exact h01.1.resolve_right fun h => jX (mem_boundaryX_iff.2 ⟨by omega, h⟩)
    simp [support, b]
  have closed := Induction.closedWord_remove (closedWord_wordX_wordY hD) j0 jc (hN.symm ▸ cN)
    bit h1 high
  obtain ⟨L, hL, sL, wL, -⟩ := exists_connectedSkew_of_closedWord closed
  refine ⟨L, hL, ⟨sL, wL⟩, ?_⟩
  -- the supports of `L_j` and of the proper prefix
  set A1 := (boundaryX D).filter (· ≤ c) with hA1
  set C1 := (boundaryY D).filter (· ≤ c) with hC1
  set P1 := (boundaryY D).filter fun k => 0 < k ∧ k ≤ c with hP1
  set A2 := (boundaryX D).filter fun k => c < k ∧ k < N with hA2
  set C2 := (boundaryY D).filter fun k => c < k with hC2
  have LX : boundaryX L = insert j.val A1 := by
    ext k
    rw [mem_boundaryX_iff, sL, mem_insert, hA1, mem_filter]
    constructor
    · rintro ⟨hk, h⟩
      rw [(wL k hk).1] at h
      by_cases e : k = j.val
      · exact Or.inl e
      · refine Or.inr ⟨mem_boundaryX_iff.2 ⟨by omega, ?_⟩, hk⟩
        simpa [Induction.removeX, e] using h
    · rintro (rfl | ⟨h, hk⟩)
      · exact ⟨jc, by rw [(wL _ jc).1]; simp [Induction.removeX]⟩
      · refine ⟨hk, ?_⟩
        have e : k ≠ j.val := fun e => jX (e ▸ h)
        rw [(wL k hk).1]
        simpa [Induction.removeX, e] using (mem_boundaryX_iff.1 h).2
  have LY : boundaryY L = C1 := by
    ext k
    rw [mem_boundaryY_iff, sL, hC1, mem_filter, mem_boundaryY_iff]
    constructor
    · rintro ⟨hk, h⟩
      rw [(wL k hk).2] at h
      exact ⟨⟨by omega, by simpa [Induction.removeY] using h⟩, hk⟩
    · rintro ⟨⟨-, h⟩, hk⟩
      exact ⟨hk, by rw [(wL k hk).2]; simpa [Induction.removeY] using h⟩
  have jA1 : j.val ∉ A1 := fun h => jX (mem_filter.1 h).1
  obtain ⟨TL⟩ := nonempty_seats hL
  have cardL : (insert j.val A1).card = C1.card := by
    rw [← LX, ← LY, ← TL.image_x, ← TL.image_y, card_image_of_injective _ TL.x_mono.injective,
      card_image_of_injective _ TL.y_mono.injective]
  have zeroY : (0 : ℕ) ∈ C1 := mem_filter.2 ⟨mY.2 ⟨0, T.y_zero⟩, Nat.zero_le _⟩
  have P1e : P1 = C1.erase 0 := by
    ext k
    rw [mem_erase, hP1, hC1, mem_filter, mem_filter]
    exact ⟨fun ⟨a, b, d⟩ => ⟨b.ne', a, d⟩,
      fun ⟨a, b, d⟩ => ⟨b, Nat.pos_of_ne_zero a, d⟩⟩
  have cardP : A1.card = P1.card := by
    rw [P1e, card_erase_of_mem zeroY]
    rw [card_insert_of_notMem jA1] at cardL
    omega
  have bA1 : ∀ k ∈ A1, k ≤ N := fun k hk => (mem_filter.1 hk).2.trans cN.le
  have bP1 : ∀ k ∈ P1, k ≤ N := fun k hk => (mem_filter.1 hk).2.2.trans cN.le
  have bC1 : ∀ k ∈ C1, k ≤ N := fun k hk => (mem_filter.1 hk).2.trans cN.le
  have bJ : ∀ k ∈ insert j.val A1, k ≤ N := fun k hk => by
    rcases mem_insert.1 hk with rfl | hk
    exacts [by omega, bA1 k hk]
  have bA2 : ∀ k ∈ A2, k ≤ N := fun k hk => (mem_filter.1 hk).2.2.le
  have bC2 : ∀ k ∈ C2, k ≤ N := fun k hk => Yle k (mem_filter.1 hk).1
  -- the seats of `D`
  set n := T.rows with hn
  set rB : Fin (n + 1) → Fin (N + 1) := fun i => ⟨T.x i, Nat.lt_succ_of_le (xN i)⟩ with hrB
  set cA : Fin (n + 1) → Fin (N + 1) := fun i =>
    ⟨T.y i, (yN i).trans (Nat.lt_succ_self _)⟩ with hcA
  have rBi : Function.Injective rB := fun i k h => T.x_mono.injective (Fin.mk.inj h)
  have cAi : Function.Injective cA := fun i k h => T.y_mono.injective (Fin.mk.inj h)
  set b0 : Fin (n + 1) := Fin.last n with hb0
  set a0 : Fin (n + 1) := 0 with ha0
  set f : Fin (n + 1) → Fin (N + 1) := Function.update rB b0 j with hf
  have jrB : ∀ i, rB i ≠ j := fun i h => jX (mX.2 ⟨i, congrArg Fin.val h⟩)
  have fi : Function.Injective f := by
    intro a b h
    by_cases ha : a = b0 <;> by_cases hb : b = b0
    · rw [ha, hb]
    · rw [hf, ha, Function.update_self, Function.update_of_ne hb] at h
      exact absurd h.symm (jrB b)
    · rw [hf, hb, Function.update_self, Function.update_of_ne ha] at h
      exact absurd h (jrB a)
    · rw [hf, Function.update_of_ne ha, Function.update_of_ne hb] at h
      exact rBi h
  have xb0 : T.x b0 = N := by rw [hb0, T.x_last, hN]
  have xne : ∀ i, i ≠ b0 → T.x i < N := fun i hi =>
    lt_of_le_of_ne (xN i) fun h => hi (T.x_mono.injective (h.trans xb0.symm))
  -- the ranges of the listings
  have rf : ∀ v, v ∈ Set.range f ↔ v.val ∈ insert j.val A1 ∨ v.val ∈ A2 := by
    intro v
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = b0
      · rw [hf, hi, Function.update_self]
        exact Or.inl (mem_insert_self _ _)
      · rw [hf, Function.update_of_ne hi]
        have m : T.x i ∈ boundaryX D := mX.2 ⟨i, rfl⟩
        rcases le_or_gt (T.x i) c with h | h
        · exact Or.inl (mem_insert_of_mem (mem_filter.2 ⟨m, h⟩))
        · exact Or.inr (mem_filter.2 ⟨m, h, xne i hi⟩)
    · have old : v.val ∈ boundaryX D → v.val < N → v ∈ Set.range f := by
        intro h lt
        obtain ⟨i, hi⟩ := mX.1 h
        have ne : i ≠ b0 := fun e => by rw [e, xb0] at hi; omega
        exact ⟨i, by rw [hf, Function.update_of_ne ne]; exact Fin.ext hi⟩
      rintro (h | h)
      · rcases mem_insert.1 h with h | h
        · exact ⟨b0, by rw [hf, Function.update_self]; exact (Fin.ext h).symm⟩
        · obtain ⟨h, hc⟩ := mem_filter.1 h
          exact old h (by omega)
      · obtain ⟨h, -, lt⟩ := mem_filter.1 h
        exact old h lt
  have rc : ∀ v, v ∈ Set.range cA ↔ v.val ∈ C1 ∨ v.val ∈ C2 := by
    intro v
    rw [hC1, hC2, mem_filter, mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      have m : T.y i ∈ boundaryY D := mY.2 ⟨i, rfl⟩
      rcases le_or_gt (T.y i) c with h | h
      exacts [Or.inl ⟨m, h⟩, Or.inr ⟨m, h⟩]
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> obtain ⟨i, hi⟩ := mY.1 h <;> exact ⟨i, Fin.ext hi⟩
  have rfp : ∀ v, v ∈ Set.range (fun i => rB (b0.succAbove i)) ↔ v.val ∈ A1 ∨ v.val ∈ A2 := by
    intro v
    constructor
    · rintro ⟨i, rfl⟩
      have ne : b0.succAbove i ≠ b0 := Fin.succAbove_ne _ _
      have m : T.x (b0.succAbove i) ∈ boundaryX D := mX.2 ⟨_, rfl⟩
      rcases le_or_gt (T.x (b0.succAbove i)) c with h | h
      exacts [Or.inl (mem_filter.2 ⟨m, h⟩), Or.inr (mem_filter.2 ⟨m, h, xne _ ne⟩)]
    · intro h
      have h' : v.val ∈ boundaryX D ∧ v.val < N := by
        rcases h with h | h
        · obtain ⟨a, b⟩ := mem_filter.1 h
          exact ⟨a, by omega⟩
        · obtain ⟨a, -, b⟩ := mem_filter.1 h
          exact ⟨a, b⟩
      obtain ⟨i, hi⟩ := mX.1 h'.1
      have ne : i ≠ b0 := fun e => by rw [e, xb0] at hi; omega
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq ne
      exact ⟨k, by simp only [hk]; exact Fin.ext hi⟩
  have rcp : ∀ v, v ∈ Set.range (fun i => cA (a0.succAbove i)) ↔ v.val ∈ P1 ∨ v.val ∈ C2 := by
    intro v
    constructor
    · rintro ⟨i, rfl⟩
      have pos : 0 < T.y (a0.succAbove i) := by
        rw [ha0, Fin.zero_succAbove]
        exact T.y_succ_pos i
      have m : T.y (a0.succAbove i) ∈ boundaryY D := mY.2 ⟨_, rfl⟩
      rcases le_or_gt (T.y (a0.succAbove i)) c with h | h
      exacts [Or.inl (mem_filter.2 ⟨m, pos, h⟩), Or.inr (mem_filter.2 ⟨m, h⟩)]
    · intro h
      have h' : v.val ∈ boundaryY D ∧ 0 < v.val := by
        rcases h with h | h
        · obtain ⟨a, b, -⟩ := mem_filter.1 h
          exact ⟨a, b⟩
        · obtain ⟨a, b⟩ := mem_filter.1 h
          exact ⟨a, by omega⟩
      obtain ⟨i, hi⟩ := mY.1 h'.1
      have ne : i ≠ a0 := fun e => by rw [e, ha0, T.y_zero] at hi; omega
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq ne
      exact ⟨k, by simp only [hk]; exact Fin.ext hi⟩
  -- the two factorizations
  have cardD : (boundaryX D).card = (boundaryY D).card := by
    rw [← T.image_x, ← T.image_y, card_image_of_injective _ T.x_mono.injective,
      card_image_of_injective _ T.y_mono.injective]
  have card2 : A2.card = C2.card := by
    have sx : (boundaryX D).card = A1.card + A2.card + 1 := by
      have e : boundaryX D = insert N (A1 ∪ A2) := by
        ext k
        rw [mem_insert, mem_union, hA1, hA2, mem_filter, mem_filter]
        constructor
        · intro h
          have := Xle k h
          rcases le_or_gt k c with hk | hk
          · exact Or.inr (Or.inl ⟨h, hk⟩)
          rcases this.eq_or_lt with e | e
          exacts [Or.inl e, Or.inr (Or.inr ⟨h, hk, e⟩)]
        · rintro (rfl | ⟨h, -⟩ | ⟨h, -⟩)
          exacts [NX, h, h]
      have nm : N ∉ A1 ∪ A2 := by
        rw [mem_union, hA1, hA2, mem_filter, mem_filter]
        rintro (⟨-, h⟩ | ⟨-, -, h⟩) <;> omega
      have dj : Disjoint A1 A2 := disjoint_left.2 fun k a b => by
        have h1 := (mem_filter.1 a).2
        have h2 := (mem_filter.1 b).2.1
        omega
      rw [e, card_insert_of_notMem nm, card_union_of_disjoint dj]
    have sy : (boundaryY D).card = C1.card + C2.card := by
      rw [hC1, hC2, ← card_filter_add_card_filter_not (s := boundaryY D) (· ≤ c)]
      simp only [not_le]
    rw [card_insert_of_notMem jA1] at cardL
    omega
  have lowA1 : ∀ k ∈ A1, k ≤ c := fun k hk => (mem_filter.1 hk).2
  have highA2 : ∀ k ∈ A2, c < k := fun k hk => (mem_filter.1 hk).2.1
  have highC2 : ∀ k ∈ C2, c < k := fun k hk => (mem_filter.1 hk).2
  obtain ⟨ε1, split1⟩ := heatMinor_split f cA fi cAi c (insert j.val A1) C1 A2 C2 bJ bC1 bA2 bC2
    rf rc (fun k hk => by
      rcases mem_insert.1 hk with rfl | hk
      exacts [jc, lowA1 k hk]) highA2 (fun k hk => (mem_filter.1 hk).2) highC2 cardL card2
  obtain ⟨ε2, split2⟩ := heatMinor_split (fun i => rB (b0.succAbove i))
    (fun i => cA (a0.succAbove i)) (fun a b h => Fin.succAbove_right_injective (rBi h))
    (fun a b h => Fin.succAbove_right_injective (cAi h)) c A1 P1 A2 C2 bA1 bP1 bA2 bC2 rfp rcp
    lowA1 highA2 (fun k hk => (mem_filter.1 hk).2.2) highC2 cardP card2
  -- the diagonal blocks
  have sL' : ∃ η : ℤˣ, heatMinor (listing (insert j.val A1) bJ)
      (fun i => listing C1 bC1 (finCongr cardL i)) = (η : ℤ) * cellSchur L := by
    refine cellSchur_eq_sign_det hL _ _ (listing_injective _ _)
      ((listing_injective _ _).comp (finCongr cardL).injective) ?_ ?_
    · rw [range_listing_val, LX]
    · have e : (fun i => (listing C1 bC1 (finCongr cardL i)).val)
          = (fun k => (listing C1 bC1 k).val) ∘ finCongr cardL := rfl
      rw [e, (finCongr cardL).surjective.range_comp, range_listing_val, LY]
  obtain ⟨η, hη⟩ := sL'
  have K : cutCofactor D N c = heatMinor (listing A1 bA1)
      (fun i => listing P1 bP1 (finCongr cardP i)) :=
    dite_eq_left (show A1.card = P1.card ∧ c ≤ N from ⟨cardP, cN.le⟩)
  set tail := heatMinor (listing A2 bA2) (fun i => listing C2 bC2 (finCongr card2 i)) with htail
  -- Cramer
  set κf : Lambda →+* HField := algebraMap Lambda HField with hκf
  have κi : Function.Injective κf := IsFractionRing.injective Lambda HField
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i k => lamT N (rB i) (cA k) with hA
  set AK := A.map κf with hAK
  set P : Fin (n + 1) → HField := fun k => uA hD (T.y k) with hP
  set row : Fin (n + 1) → HField := fun k => κf (lamT N j (cA k)) with hrow
  set χ : HField := coeff N (hS * uS hD) with hχ
  have entry : ∀ i k : Fin (N + 1), κf (lamT N i k)
      = if k.val ≤ i.val then hK (i.val - k.val) else 0 := by
    intro i k
    rw [lamT, of_apply]
    split_ifs with h
    · rw [← Nat.cast_sub h, hh_natCast]
      rfl
    · rw [hh_of_neg (by omega), map_zero]
  have heat : ∀ v : Fin (N + 1),
      coeff v.val (hS * uS hD) = ∑ k, κf (lamT N v (cA k)) * P k := by
    intro v
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have l : ∑ k ∈ range (v.val + 1), coeff k (uS hD) * coeff (v.val - k) hS
        = ∑ k ∈ (univ.image T.y).filter (· ≤ v.val), hK (v.val - k) * coeff k (uS hD) := by
      symm
      refine (sum_congr rfl fun k _ => ?_).trans (sum_subset (fun k hk => ?_) fun k hk hk' => ?_)
      · rw [mul_comm, hS, PowerSeries.coeff_mk]
      · exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hk).2)
      · have z : coeff k (uS hD) = 0 := by
          rw [coeff_uS]
          refine (isInput_uA hD).support k fun h => hk' (mem_filter.2 ⟨?_, ?_⟩)
          · rwa [T.image_y]
          · exact Nat.lt_succ_iff.1 (mem_range.1 hk)
        rw [z, zero_mul]
    rw [l, sum_filter, sum_image T.y_mono.injective.injOn]
    refine sum_congr rfl fun k _ => ?_
    rw [entry, hP]
    simp only [hcA, coeff_uS, ite_mul, zero_mul]
  have AP : AK *ᵥ P = χ • Pi.single b0 1 := by
    funext i
    have z : (AK *ᵥ P) i = ∑ k, κf (lamT N (rB i) (cA k)) * P k := rfl
    rw [z, ← heat, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h
    · have : (rB i).val = N := by rw [h]; exact xb0
      rw [this, mul_one]
    · rw [mul_zero, coeff_hS_mul_uS]
      exact (isInput_uA hD).test _ (mX.2 ⟨i, rfl⟩) (by rw [hN]; exact (xne i h).ne)
  have AK0 : AK.det ≠ 0 := by
    have e : A.det = cellSchur D := by
      rw [hA, T.schur_eq, jtDet]
      rfl
    rw [hAK, ← RingHom.mapMatrix_apply, ← RingHom.map_det, e]
    exact (map_ne_zero_iff κf κi).2 T.cellSchur_ne_zero
  have scaled : AK.det • P = χ • (AK.adjugate *ᵥ Pi.single b0 1) := by
    rw [← mulVec_smul, ← AP, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have atHead : AK.det = χ * AK.adjugate a0 b0 := by
    have := congrFun scaled a0
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this
    rwa [show P a0 = 1 by simp only [hP, ha0, T.y_zero, uA_zero], mul_one] at this
  have sig : coeff j.val (signal hD N) = row ⬝ᵥ P := by
    have jN : j.val < N := by omega
    have z : coeff j.val (uS hD) = 0 := by
      rw [coeff_uS]
      exact (isInput_uA hD).support _ jY
    rw [signal, map_sub, coeff_strictHead, ite_eq_left jN, ← coeff_hS_mul_uS hD, z,
      sub_zero, heat]
    rfl
  have cramer : coeff j.val (signal hD N) * AK.adjugate a0 b0 = (AK.updateRow b0 row).det := by
    have e : AK.det * (row ⬝ᵥ P) = χ * (row ⬝ᵥ (AK.adjugate *ᵥ Pi.single b0 1)) := by
      rw [← smul_eq_mul, ← dotProduct_smul, scaled, dotProduct_smul, smul_eq_mul]
    have d : row ⬝ᵥ (AK.adjugate *ᵥ Pi.single b0 1) = (AK.updateRow b0 row).det := by
      rw [dotProduct_mulVec, dotProduct_single, mul_one, ← cramer_transpose_apply,
        cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    have χ0 : χ ≠ 0 := fun h => AK0 (by rw [atHead, h, zero_mul])
    refine mul_left_cancel₀ χ0 ?_
    rw [← d, ← e, atHead, sig]
    ring
  have upd : (AK.updateRow b0 row).det = κf (heatMinor f cA) := by
    unfold heatMinor
    rw [RingHom.map_det]
    congr 1
    ext i k : 1
    rw [RingHom.mapMatrix_apply, map_apply, of_apply, updateRow_apply]
    split_ifs with h
    · rw [hf, h, Function.update_self]
    · rw [hf, Function.update_of_ne h]
      rfl
  have adj : AK.adjugate a0 b0 = (-1) ^ (b0.val + a0.val)
      * κf (heatMinor (fun i => rB (b0.succAbove i)) (fun i => cA (a0.succAbove i))) := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    unfold heatMinor
    rw [RingHom.map_det]
    rfl
  have adj0 : AK.adjugate a0 b0 ≠ 0 := fun h => AK0 (by rw [atHead, h, mul_zero])
  have tail0 : κf tail ≠ 0 := by
    intro h
    refine adj0 ?_
    rw [adj, split2, map_mul, map_mul, h, mul_zero, mul_zero, mul_zero]
  have K0 : cutCofactor D N c ≠ 0 := by
    intro h
    refine adj0 ?_
    rw [adj, split2, ← K, h, zero_mul, mul_zero, map_zero, mul_zero]
  refine ⟨K0, ?_⟩
  rw [upd, adj, split1, split2, ← K, hη] at cramer
  set σ0 : ℤ := (-1) ^ (b0.val + a0.val) with hσ0
  have σ1 : σ0 * σ0 = 1 := by
    rw [hσ0, ← mul_pow]
    norm_num
  have σc : ((-1 : HField)) ^ (b0.val + a0.val) = (σ0 : HField) := by
    rw [hσ0]
    push_cast
    rfl
  rw [σc] at cramer
  simp only [map_mul, map_intCast] at cramer
  have key : coeff j.val (signal hD N) * ((σ0 : HField) * ((ε2 : ℤ) : HField))
      * κf (cutCofactor D N c)
      = ((ε1 : ℤ) : HField) * ((η : ℤ) : HField) * κf (cellSchur L) := by
    refine mul_right_cancel₀ tail0 ?_
    linear_combination cramer
  have sq : ∀ z : ℤ, z * z = 1 → (z : HField) * (z : HField) = 1 := fun z hz => by
    rw [← Int.cast_mul, hz, Int.cast_one]
  have u : ∀ z : ℤˣ, (z : ℤ) * (z : ℤ) = 1 := fun z => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  obtain ⟨σu, hσu⟩ : ∃ u : ℤˣ, (u : ℤ) = σ0 :=
    ⟨(-1) ^ (b0.val + a0.val), by rw [hσ0, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]⟩
  refine ⟨σu * ε2 * ε1 * η, ?_⟩
  simp only [Units.val_mul, hσu, Int.cast_mul]
  linear_combination ((σ0 : HField) * ((ε2 : ℤ) : HField)) * key
    - coeff j.val (signal hD N) * κf (cutCofactor D N c)
      * (((ε2 : ℤ) : HField) * ((ε2 : ℤ) : HField) * sq σ0 σ1 + sq _ (u ε2))

/-- A first date at or after a vacancy with height one. -/
theorem exists_first_height_one {D : Diagram} (hD : IsConnectedSkew D) (hN : span D = N) {j : ℕ}
    (jN : j < N) :
    ∃ c, j ≤ c ∧ c < N ∧ heightB D c = 1 ∧ ∀ k, j ≤ k → k < c → 2 ≤ heightB D k := by
  have cw := closedWord_wordX_wordY hD
  have last : heightB D (N - 1) = 1 := by
    have e := wordHeight_succ (wordX D) (wordY D) (N - 1)
    rw [show N - 1 + 1 = span D by omega] at e
    rw [cw.height_span, cw.cap_span.1, cw.cap_span.2] at e
    unfold heightB
    omega
  have ex : ∃ c, j ≤ c ∧ heightB D c = 1 := ⟨N - 1, by omega, last⟩
  classical
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, ?_, (Nat.find_spec ex).2, fun k hk hkc => ?_⟩
  · have := Nat.find_min' ex ⟨show j ≤ N - 1 by omega, last⟩
    omega
  · have ne : heightB D k ≠ 1 := fun e => Nat.find_min ex hkc ⟨hk, e⟩
    have le := Nat.find_min' ex ⟨show j ≤ N - 1 by omega, last⟩
    have pos : 0 < heightB D k := cw.height_pos k (by omega)
    omega

/-! ### The product formula -/

/-- The turn output is the output of the turned diagram: `v[j] (Mv)_j = Q_D[j] Q_{D*}[N - j]`
at a position which is not a fall. -/
theorem vacancyValue_eq_mul {D : Diagram} (hD : IsConnectedSkew D) (hN : span D = N)
    (j : Fin (N + 1)) (j0 : 0 < j.val) (jN : j.val < N) (jX : j.val ∉ boundaryX D) :
    vacancyValue hD N j = coeff j.val (signal hD N)
      * coeff (N - j.val) (signal (isConnectedSkew_rotate hD) N) := by
  have hDr := isConnectedSkew_rotate hD
  have z1 : coeff (N - j.val) (uS hDr) = 0 := by
    rw [coeff_uS]
    refine (isInput_uA hDr).support _ fun c => jX ?_
    have := ((mem_boundaryY_rotate hD).1 c).2
    rwa [hN, Nat.sub_sub_self jN.le] at this
  have conv : (antiBoard N (reflectedRatio hD) *ᵥ fun k => coeff k.val (signal hD N)) j
      = coeff (N - j.val) (reflectedRatio hD * signal hD N) :=
    antiBoard_mulVec_series N _ _ j
  have low : ∀ k < N, coeff k (signal hD N) = coeff k (hS * uS hD - uS hD) := by
    intro k hk
    rw [signal, map_sub, map_sub, coeff_hS_uS hD hk]
  have e : reflectedRatio hD * (hS * uS hD - uS hD) = hS * uS hDr - uS hDr := by
    have r := reflectedRatio_mul hD
    rw [show reflectedRatio hD * (hS * uS hD - uS hD)
        = hS * (reflectedRatio hD * uS hD) - reflectedRatio hD * uS hD by ring, r]
  have c : coeff (N - j.val) (reflectedRatio hD * signal hD N)
      = coeff (N - j.val) (signal hDr N) := by
    have l : coeff (N - j.val) (reflectedRatio hD * signal hD N)
        = coeff (N - j.val) (hS * uS hDr - uS hDr) := by
      rw [← e, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [low p.2 (by omega)]
    have lt : N - j.val < N := by omega
    rw [l, signal, map_sub, map_sub, coeff_hS_uS hDr lt]
  rw [vacancyValue, conv, c]

/-- **The product formula at a vacancy.**  `v[j] (Mv)_j K_D(c) K_{D*}(c') = ± s_{L_j} s_{R_j}`,
with `c`, `c'` the first dates with height one from `j` in `D` and from `N - j` in `D*`; `L_j`
and the turn of `R_j` are the two removals. -/
theorem vacancyValue_terminal {D : Diagram} (hD : IsConnectedSkew D) (hN : span D = N)
    (j : Fin (N + 1)) (jY : j.val ∉ boundaryY D) (jX : j.val ∉ boundaryX D) :
    ∃ (c c' : ℕ) (L R : Diagram), IsConnectedSkew L ∧ IsConnectedSkew R ∧
      Induction.IsRemoval D L .X j.val c ∧
      Induction.IsRemoval (rotate D) R .X (N - j.val) c' ∧
      cutCofactor D N c ≠ 0 ∧ cutCofactor (rotate D) N c' ≠ 0 ∧ ∃ ε : ℤˣ,
        vacancyValue hD N j * algebraMap Lambda HField
            (cutCofactor D N c * cutCofactor (rotate D) N c')
          = (ε : ℤ) * algebraMap Lambda HField (cellSchur L * cellSchur R) := by
  have j0 : 0 < j.val := by
    refine Nat.pos_of_ne_zero fun h => jY (mem_boundaryY_iff.2 ⟨by omega, ?_⟩)
    rw [h, wordY_zero]
  have jN : j.val < N := by
    refine lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt)
      fun h => jX (mem_boundaryX_iff.2 ⟨by omega, ?_⟩)
    rw [h, ← hN, wordX_span hD]
  have hDr := isConnectedSkew_rotate hD
  have hNr : span (rotate D) = N := by rw [span_rotate, hN]
  set t : Fin (N + 1) := ⟨N - j.val, by omega⟩ with ht
  have tY : t.val ∉ boundaryY (rotate D) := fun c => jX (by
    have := ((mem_boundaryY_rotate hD).1 c).2
    rwa [hN, ht, Nat.sub_sub_self jN.le] at this)
  have tX : t.val ∉ boundaryX (rotate D) := fun c => jY (by
    have := ((mem_boundaryX_rotate hD).1 c).2
    rwa [hN, ht, Nat.sub_sub_self jN.le] at this)
  obtain ⟨c, a1, a2, a3, a4⟩ := exists_first_height_one hD hN jN
  obtain ⟨c', b1, b2, b3, b4⟩ := exists_first_height_one hDr hNr (show t.val < N by
    change N - j.val < N
    omega)
  obtain ⟨L, hL, rL, nL, ε, eL⟩ := terminal_output hD hN j jY jX a1 a2 a3 a4
  obtain ⟨R, hR, rR, nR, η, eR⟩ := terminal_output hDr hNr t tY tX b1 b2 b3 b4
  refine ⟨c, c', L, R, hL, hR, rL, rR, nL, nR, ε * η, ?_⟩
  rw [vacancyValue_eq_mul hD hN j j0 jN jX, Units.val_mul, Int.cast_mul, map_mul, map_mul]
  change coeff j.val (signal hD N) * coeff t.val (signal hDr N) * _ = _
  linear_combination
    (coeff t.val (signal hDr N) * algebraMap Lambda HField (cutCofactor (rotate D) N c')) * eL
    + (((ε : ℤ) : HField) * algebraMap Lambda HField (cellSchur L)) * eR

end SkewExistenceAyb
