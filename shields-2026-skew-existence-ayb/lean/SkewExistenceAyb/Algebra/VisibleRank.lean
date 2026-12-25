/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Visible

/-!
# The minimum completion rank of a visible staircase

`eq:visible-rank` and the parity assertion of `lem:visible`.

The visible part of a matrix is a staircase: row `i` is known on the columns `j < w i`, with `w`
antitone.  For the exponent coordinates `1, …, N - 1` with visible set `i + j ≤ N` one has
`n = N - 1` and `w i = n - i` on `Fin n`.

* `visibleRank_le_rank`, `exists_completion_rank_le`: `eq:visible-rank` is the minimum rank of a
  completion.
* `even_of_skew_completion`: for a skew array this minimum is even.
-/

namespace SkewExistenceAyb

open Finset Matrix

variable {K : Type*} [Field K] {m p : ℕ}

/-- The initial segment of length `k` of `Fin n`. -/
def initSeg (n k : ℕ) : Finset (Fin n) := univ.filter fun x => (x : ℕ) < k

theorem mem_initSeg {n k : ℕ} {x : Fin n} : x ∈ initSeg n k ↔ (x : ℕ) < k := by
  simp [initSeg]

/-- The rank of the first `a` rows and first `b` columns. -/
noncomputable def cornerRank (Z : Matrix (Fin m) (Fin p) K) (a b : ℕ) : ℕ :=
  rectRank Z (initSeg m a) (initSeg p b)

/-- The `i`th term of `eq:visible-rank`. -/
noncomputable def rankStep (Z : Matrix (Fin m) (Fin p) K) (w : Fin m → ℕ) (i : Fin m) : ℕ :=
  cornerRank Z (i + 1) (w i) - cornerRank Z i (w i)

/-- Row `k` restricted to the first `b` columns. -/
private def cut (Z : Matrix (Fin m) (Fin p) K) (b : ℕ) (k : Fin m) : initSeg p b → K :=
  fun j => Z k j

private theorem cornerRank_eq (Z : Matrix (Fin m) (Fin p) K) (a b : ℕ) :
    cornerRank Z a b = Module.finrank K (Submodule.span K (cut Z b '' initSeg m a)) := by
  unfold cornerRank rectRank
  rw [rank_eq_finrank_span_row]
  have : Set.range (Z.submatrix (Subtype.val : initSeg m a → Fin m)
      (Subtype.val : initSeg p b → Fin p)).row = cut Z b '' initSeg m a := by
    ext v
    simp only [Set.mem_range, Set.mem_image, mem_coe]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, k.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  rw [this]

private theorem coe_initSeg_succ (a : ℕ) (ha : a < m) :
    (initSeg m (a + 1) : Set (Fin m)) = insert ⟨a, ha⟩ (initSeg m a : Set (Fin m)) := by
  ext x
  simp only [mem_coe, mem_initSeg, Set.mem_insert_iff, Fin.ext_iff]
  omega

private theorem finrank_span_insert {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (s : Set V) (v : V) [Decidable (v ∈ Submodule.span K s)] :
    Module.finrank K (Submodule.span K (insert v s)) =
      Module.finrank K (Submodule.span K s) + if v ∈ Submodule.span K s then 0 else 1 := by
  split_ifs with h
  · rw [Submodule.span_insert_eq_span h, add_zero]
  have hlt : Submodule.span K s < Submodule.span K (insert v s) :=
    lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun e =>
      h (e ▸ Submodule.subset_span (Set.mem_insert _ _))
  refine le_antisymm ?_ (Submodule.finrank_lt_finrank_of_lt hlt)
  rw [Submodule.span_insert, sup_comm]
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
  exact (finrank_span_le_card (R := K) {v}).trans (by simp)

open Classical in
private theorem rankStep_eq (Z : Matrix (Fin m) (Fin p) K) (w : Fin m → ℕ) (i : Fin m) :
    rankStep Z w i =
      if cut Z (w i) i ∈ Submodule.span K (cut Z (w i) '' initSeg m i) then 0 else 1 := by
  rw [rankStep, cornerRank_eq, cornerRank_eq, coe_initSeg_succ _ i.2, Set.image_insert_eq,
    finrank_span_insert, Fin.eta, Nat.add_sub_cancel_left]

/-- Every completion of the visible staircase has rank at least `eq:visible-rank`. -/
theorem visibleRank_le_rank {Z W : Matrix (Fin m) (Fin p) K} {w : Fin m → ℕ} (hw : Antitone w)
    (h : ∀ i (j : Fin p), (j : ℕ) < w i → W i j = Z i j) : ∑ i, rankStep Z w i ≤ W.rank := by
  classical
  have key : ∀ a ≤ m, ∑ i ∈ initSeg m a, rankStep Z w i ≤
      Module.finrank K (Submodule.span K (W.row '' initSeg m a)) := by
    intro a
    induction a with
    | zero =>
      intro _
      have : initSeg m 0 = ∅ := by
        ext x
        simp [mem_initSeg]
      simp [this]
    | succ a ih =>
      intro ha
      have ha' : a < m := by omega
      set i : Fin m := ⟨a, ha'⟩ with hi
      have e : initSeg m (a + 1) = insert i (initSeg m a) := by
        have := coe_initSeg_succ a ha'
        exact_mod_cast this
      have hni : i ∉ initSeg m a := by
        rw [mem_initSeg]
        exact lt_irrefl a
      rw [e, sum_insert hni, coe_insert, Set.image_insert_eq, finrank_span_insert, add_comm]
      refine add_le_add (ih ha'.le) ?_
      rw [rankStep_eq]
      by_cases h1 : cut Z (w i) i ∈ Submodule.span K (cut Z (w i) '' initSeg m i)
      · rw [ite_eq_left h1]
        exact Nat.zero_le _
      rw [ite_eq_right h1]
      split_ifs with h2
      swap
      · exact le_rfl
      -- a dependence of the completed rows restricts to the visible columns
      refine absurd ?_ h1
      set res : (Fin p → K) →ₗ[K] (initSeg p (w i) → K) :=
        LinearMap.funLeft K K Subtype.val with hres
      have h3 := Submodule.mem_map_of_mem (f := res) h2
      rw [Submodule.map_span, ← Set.image_comp] at h3
      have e1 : res (W.row i) = cut Z (w i) i := by
        funext j
        exact h i j (mem_initSeg.1 j.2)
      have e2 : Set.EqOn (res ∘ W.row) (cut Z (w i)) (initSeg m i) := by
        intro k hk
        funext j
        have hki : k ≤ i := le_of_lt (Fin.lt_def.2 (mem_initSeg.1 hk))
        exact h k j (lt_of_lt_of_le (mem_initSeg.1 j.2) (hw hki))
      rw [e1, Set.EqOn.image_eq e2] at h3
      exact h3
  have h1 := key m le_rfl
  have e : initSeg m m = univ := by
    ext x
    simp [mem_initSeg]
  rw [e, coe_univ, Set.image_univ] at h1
  rwa [rank_eq_finrank_span_row]

/-- Some completion of the visible staircase has rank at most `eq:visible-rank`. -/
theorem exists_completion_rank_le (Z : Matrix (Fin m) (Fin p) K) {w : Fin m → ℕ}
    (hw : Antitone w) : ∃ W : Matrix (Fin m) (Fin p) K,
      (∀ i (j : Fin p), (j : ℕ) < w i → W i j = Z i j) ∧ W.rank ≤ ∑ i, rankStep Z w i := by
  classical
  have key : ∀ a ≤ m, ∃ W : Matrix (Fin m) (Fin p) K,
      (∀ i : Fin m, (i : ℕ) < a → ∀ j : Fin p, (j : ℕ) < w i → W i j = Z i j) ∧
      Module.finrank K (Submodule.span K (W.row '' initSeg m a)) ≤
        ∑ i ∈ initSeg m a, rankStep Z w i := by
    intro a
    induction a with
    | zero =>
      intro _
      have : initSeg m 0 = ∅ := by
        ext x
        simp [mem_initSeg]
      exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _), by simp [this]⟩
    | succ a ih =>
      intro ha
      have ha' : a < m := by omega
      obtain ⟨W, hW, hr⟩ := ih ha'.le
      set i : Fin m := ⟨a, ha'⟩ with hi
      have e : initSeg m (a + 1) = insert i (initSeg m a) := by
        have := coe_initSeg_succ a ha'
        exact_mod_cast this
      have hni : i ∉ initSeg m a := by
        rw [mem_initSeg]
        exact lt_irrefl a
      -- the new row
      obtain ⟨x, hx, hxs⟩ : ∃ x : Fin p → K, (∀ j : Fin p, (j : ℕ) < w i → x j = Z i j) ∧
          (rankStep Z w i = 0 → x ∈ Submodule.span K (W.row '' initSeg m a)) := by
        by_cases h1 : cut Z (w i) i ∈ Submodule.span K (cut Z (w i) '' initSeg m i)
        swap
        · refine ⟨Z i, fun _ _ => rfl, fun h0 => ?_⟩
          rw [rankStep_eq, ite_eq_right h1] at h0
          exact absurd h0 one_ne_zero
        set res : (Fin p → K) →ₗ[K] (initSeg p (w i) → K) :=
          LinearMap.funLeft K K Subtype.val with hres
        have e2 : Set.EqOn (res ∘ W.row) (cut Z (w i)) (initSeg m i) := by
          intro k hk
          funext j
          have hk' := mem_initSeg.1 hk
          have hki : k ≤ i := le_of_lt (Fin.lt_def.2 hk')
          exact hW k hk' j (lt_of_lt_of_le (mem_initSeg.1 j.2) (hw hki))
        rw [← Set.EqOn.image_eq e2, Set.image_comp, ← Submodule.map_span] at h1
        obtain ⟨x, hx, hxe⟩ := h1
        exact ⟨x, fun j hj => congrFun hxe ⟨j, mem_initSeg.2 hj⟩, fun _ => hx⟩
      set W' : Matrix (Fin m) (Fin p) K := W.updateRow i x with hW'
      have hrow : ∀ k ∈ initSeg m a, W'.row k = W.row k := fun k hk => by
        have : k ≠ i := fun c => hni (c ▸ hk)
        funext j
        exact congrFun (updateRow_ne this) j
      have hrowi : W'.row i = x := by
        funext j
        exact congrFun updateRow_self j
      refine ⟨W', fun k hk j hj => ?_, ?_⟩
      · rcases eq_or_ne k i with rfl | hne
        · rw [hW', updateRow_self]
          exact hx j hj
        · rw [hW', updateRow_ne hne]
          exact hW k (by have := Fin.val_ne_of_ne hne; simp only [hi] at this; omega) j hj
      rw [e, sum_insert hni, coe_insert, Set.image_insert_eq, hrowi,
        Set.image_congr fun k hk => hrow k hk, finrank_span_insert, add_comm]
      refine add_le_add ?_ hr
      split_ifs with h1
      · exact Nat.zero_le _
      refine Nat.one_le_iff_ne_zero.2 fun h0 => h1 (hxs h0)
  obtain ⟨W, hW, hr⟩ := key m le_rfl
  refine ⟨W, fun i j hj => hW i i.2 j hj, ?_⟩
  have e : initSeg m m = univ := by
    ext x
    simp [mem_initSeg]
  rw [e, coe_univ, Set.image_univ] at hr
  rwa [rank_eq_finrank_span_row]

/-- A skew-symmetric matrix over a field of characteristic zero has even rank. -/
theorem even_rank_of_transpose_eq_neg [CharZero K] {ι : Type*} [Fintype ι] {A : Matrix ι ι K}
    (hA : Aᵀ = -A) : Even A.rank := by
  classical
  -- columns forming a basis of the column space
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent K (Set.range A.col)
  have hsfin : s.Finite := (Set.finite_range A.col).subset hs
  have := hsfin.fintype
  have hex : ∀ v : s, ∃ j, A.col j = v := fun v => hs v.2
  choose c hc using hex
  have hcard : Fintype.card s = A.rank := by
    rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_set_eq_card hli, Set.toFinset_card]
  set B : Matrix ι s K := A.submatrix id c with hB
  set M : Matrix s s K := A.submatrix c c with hM
  have hBr : B.rank = Fintype.card s := by
    have : B.col = (Subtype.val : s → (ι → K)) := by
      funext v
      exact hc v
    rw [rank_eq_finrank_span_cols, this, Subtype.range_coe, finrank_span_set_eq_card hli,
      Set.toFinset_card]
  have hrows : ∃ D : Matrix ι s K, B = D * M := by
    have h1 : ∀ i, ∃ d : s → K, ∀ j, A i j = ∑ v, d v * A (c v) j := by
      intro i
      have hi : A.col i ∈ Submodule.span K (Set.range fun v : s => (v : ι → K)) := by
        rw [Subtype.range_coe, hspan]
        exact Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hi
      refine ⟨d, fun j => ?_⟩
      have skew : ∀ a b, A a b = -A b a := fun a b => by
        have := congrFun (congrFun hA b) a
        simpa using this
      have h2 := congrFun hd j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      have h3 : ∀ v : s, (v : ι → K) j = A j (c v) := fun v => by
        rw [← hc v]
        rfl
      simp only [h3] at h2
      rw [skew i j, show A j i = A.col i j from rfl, ← h2, ← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [skew j (c v)]
      ring
    choose D hD using h1
    refine ⟨D, ?_⟩
    ext i v
    exact hD i (c v)
  have hMr : M.rank = Fintype.card s := by
    obtain ⟨D, hD⟩ := hrows
    refine le_antisymm (rank_le_card_width M) ?_
    rw [← hBr, hD]
    exact rank_mul_le_right D M
  have hdet : M.det ≠ 0 := by
    intro h
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have htop : LinearMap.range M.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fintype_fun_eq_card]; exact hMr)
    have hinj := LinearMap.injective_iff_surjective.2 (LinearMap.range_eq_top.1 htop)
    exact hv0 (hinj (by rw [mulVecLin_apply, hv, map_zero]))
  have hMt : Mᵀ = -M := by
    rw [hM, transpose_submatrix, hA]
    rfl
  have h := congrArg det hMt
  rw [det_transpose, det_neg] at h
  rw [← hcard]
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow, neg_one_mul] at h
  have : (2 : K) * M.det = 0 := by linear_combination h
  exact hdet ((mul_eq_zero.1 this).resolve_left two_ne_zero)

/-! ### The skew case -/

private theorem cornerRank_skew {n : ℕ} {Z : Matrix (Fin n) (Fin n) K} (hZ : Zᵀ = -Z) (a b : ℕ) :
    cornerRank Z a b = cornerRank Z b a := by
  unfold cornerRank rectRank
  have : (Z.submatrix (Subtype.val : initSeg n a → Fin n) (Subtype.val : initSeg n b → Fin n))ᵀ =
      (-1 : K) • Z.submatrix (Subtype.val : initSeg n b → Fin n)
        (Subtype.val : initSeg n a → Fin n) := by
    rw [transpose_submatrix, hZ]
    ext i j
    simp
  rw [← rank_transpose, this, rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.2 one_ne_zero))]

/-- **The parity assertion of `lem:visible`.**  For a skew array in the exponent coordinates
`1, …, n` with visible set `i + j ≤ n + 1`, the sum `eq:visible-rank` is even. -/
theorem even_sum_rankStep [CharZero K] {n : ℕ} {Z : Matrix (Fin n) (Fin n) K} (hZ : Zᵀ = -Z) :
    Even (∑ i : Fin n, rankStep Z (fun i => n - i) i) := by
  set ε : ℕ → ℕ := fun i => cornerRank Z (i + 1) (n - i) - cornerRank Z i (n - i) with hε
  have hsum : ∑ i : Fin n, rankStep Z (fun i => n - i) i = ∑ i ∈ range n, ε i :=
    Fin.sum_univ_eq_sum_range ε n
  have mono : ∀ a a' b, a ≤ a' → cornerRank Z a b ≤ cornerRank Z a' b := by
    intro a a' b h
    rw [cornerRank_eq, cornerRank_eq]
    refine Submodule.finrank_mono (Submodule.span_mono (Set.image_mono fun x hx => ?_))
    rw [mem_coe, mem_initSeg] at hx ⊢
    omega
  have zero : ∀ b, cornerRank Z 0 b = 0 := fun b => by
    have : initSeg n 0 = ∅ := by
      ext x
      simp [mem_initSeg]
    rw [cornerRank_eq, this]
    simp
  have sat : ∀ a, cornerRank Z a (n + 1) = cornerRank Z a n := fun a => by
    have : initSeg n (n + 1) = initSeg n n := by
      ext x
      simp only [mem_initSeg]
      omega
    unfold cornerRank
    rw [this]
  set k := (n + 1) / 2 with hk
  -- the steps below the middle telescope against the steps above it
  have tele : ∀ t ≤ k, ∑ i ∈ range t, ε i =
      cornerRank Z t (n + 1 - t) + ∑ i ∈ Ico (n + 1 - t) n, ε i := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [sum_range_zero, zero, Ico_eq_empty (by omega), sum_empty, add_zero]
    | succ t ih =>
      intro ht
      have h1 := mono t (t + 1) (n - t) (by omega)
      have h2 : cornerRank Z t (n - t) ≤ cornerRank Z t (n + 1 - t) := by
        rw [cornerRank_skew hZ, cornerRank_skew hZ t (n + 1 - t)]
        exact mono _ _ _ (by omega)
      have e1 : ε t = cornerRank Z (t + 1) (n - t) - cornerRank Z t (n - t) := rfl
      have e2 : n + 1 - (t + 1) = n - t := by omega
      rw [sum_range_succ, ih (by omega), e2]
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0
        have e3 : Ico (n - 0) n = ∅ := Ico_eq_empty (by omega)
        have e4 : Ico (n + 1 - 0) n = ∅ := Ico_eq_empty (by omega)
        rw [e3, e4, zero] at *
        omega
      have e3 : ∑ i ∈ Ico (n - t) n, ε i = ε (n - t) + ∑ i ∈ Ico (n + 1 - t) n, ε i := by
        rw [sum_eq_sum_Ico_succ_bot (by omega : n - t < n),
          show n - t + 1 = n + 1 - t by omega]
      have e4 : ε (n - t) + cornerRank Z t (n - t) = cornerRank Z t (n + 1 - t) := by
        have e5 : n - (n - t) = t := by omega
        have e6 : n - t + 1 = n + 1 - t := by omega
        have h3 := mono (n - t) (n + 1 - t) t (by omega)
        simp only [hε, e5, e6]
        rw [cornerRank_skew hZ t (n - t), cornerRank_skew hZ t (n + 1 - t)]
        omega
      omega
  have htot := sum_range_add_sum_Ico ε (show k ≤ n by omega)
  have hmid : cornerRank Z k (n + 1 - k) + ∑ i ∈ Ico (n + 1 - k) n, ε i =
      cornerRank Z k k + ∑ i ∈ Ico k n, ε i := by
    rcases (show n + 1 - k = k ∨ (n + 1 - k = k + 1) by omega) with h | h
    · rw [h]
    · rcases lt_or_ge k n with hkn | hkn
      · have h1 : ε k + cornerRank Z k k = cornerRank Z k (k + 1) := by
          have e5 : n - k = k := by omega
          have h3 := mono k (k + 1) k (by omega)
          simp only [hε, e5]
          rw [cornerRank_skew hZ k (k + 1)]
          omega
        rw [h, sum_eq_sum_Ico_succ_bot hkn]
        omega
      · have hn : n = 0 := by omega
        have hk0 : k = 0 := by omega
        rw [h, hk0, zero, zero, Ico_eq_empty (by omega), Ico_eq_empty (by omega)]
  have heven : Even (cornerRank Z k k) := by
    refine even_rank_of_transpose_eq_neg ?_
    rw [transpose_submatrix, hZ]
    rfl
  obtain ⟨d, hd⟩ := heven
  have := tele k le_rfl
  rw [hsum]
  exact ⟨d + ∑ i ∈ Ico k n, ε i, by omega⟩

end SkewExistenceAyb
