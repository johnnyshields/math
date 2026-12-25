/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Domains

/-!
# `eq:shorter-response` from the rank of the window difference

* `later_column`: if a matrix has the least rank of all completions of its visible entries, a
  column whose visible part vanishes is a combination of the later columns.
* `shorter_of_domains`: for two domains with separated heads and common units, and visible
  differences on the step `D`, a nonzero entry at `(i, i + c mod D - a)` on a row off `D` has
  `i mod D ≤ a` and the response of length `i mod D` is nonzero.

**Differs from the paper's route**: the columns are not labelled by their pivots; only the columns
with vanishing visible part are used, one window of length `2b` for each period.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix

section LinearAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- The part of a column in the rows `≤ k`. -/
private def upto (k : Fin n) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun v i := if i ≤ k then v i else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

private theorem upto_upto {k m : Fin n} (h : k ≤ m) (v : Fin n → K) :
    upto k (upto m v) = upto k v := by
  funext i
  change (if i ≤ k then (if i ≤ m then v i else 0) else 0) = if i ≤ k then v i else 0
  split_ifs with a b <;> first | rfl | exact absurd (a.trans h) b

/-- **A dependent column is spanned by the later ones.** -/
theorem later_column (W : Matrix (Fin n) (Fin n) K)
    (minimal : ∀ C : Matrix (Fin n) (Fin n) K, (∀ i j, i ≤ j → C i j = W i j) → W.rank ≤ C.rank)
    {i j : Fin n} (zero : ∀ i, i ≤ j → W i j = 0) (ne : W i j ≠ 0) :
    ∃ m, j < m ∧ W i m ≠ 0 := by
  classical
  set col : Fin n → Fin n → K := fun k i => W i k with hcol
  set I : Finset (Fin n) :=
    univ.filter fun k => upto k (col k) ∉ Submodule.span K ((fun m => upto k (col m)) '' Set.Ioi k)
    with hI
  have memI : ∀ k, k ∈ I ↔
      upto k (col k) ∉ Submodule.span K ((fun m => upto k (col m)) '' Set.Ioi k) := by
    simp [hI]
  -- the visible parts of the later columns are spanned by those of `I`
  have span_I : ∀ (t : ℕ) (k k' : Fin n), n - k'.val = t → k < k' →
      upto k (col k') ∈ Submodule.span K ((fun m => upto k (col m)) '' {m | m ∈ I ∧ k < m}) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro k k' ht lt
      by_cases h : k' ∈ I
      · exact Submodule.subset_span ⟨k', ⟨h, lt⟩, rfl⟩
      rw [memI, not_not] at h
      have := Submodule.mem_map_of_mem (f := upto k) h
      rw [upto_upto lt.le, Submodule.map_span, Set.image_image] at this
      refine Submodule.span_le.2 ?_ this
      rintro _ ⟨m, hm, rfl⟩
      have hm' : k' < m := hm
      have := m.isLt
      change upto k (upto k' (col m)) ∈ _
      rw [upto_upto lt.le]
      exact ih (n - m.val) (by rw [Fin.lt_def] at hm'; omega) k m rfl (lt.trans hm')
  -- a completion of rank at most `|I|`
  have complete : ∀ k, ∃ v : Fin n → K, v ∈ Submodule.span K (col '' (I : Set (Fin n))) ∧
      upto k v = upto k (col k) := by
    intro k
    by_cases h : k ∈ I
    · exact ⟨col k, Submodule.subset_span ⟨k, h, rfl⟩, rfl⟩
    rw [memI, not_not] at h
    have h' : upto k (col k)
        ∈ Submodule.map (upto k) (Submodule.span K (col '' {m | m ∈ I ∧ k < m})) := by
      rw [Submodule.map_span, Set.image_image]
      refine Submodule.span_le.2 ?_ h
      rintro _ ⟨m, hm, rfl⟩
      exact span_I _ k m rfl hm
    obtain ⟨v, hv, e⟩ := Submodule.mem_map.1 h'
    exact ⟨v, Submodule.span_mono (Set.image_mono fun m hm => hm.1) hv, e⟩
  choose v vmem veq using complete
  set C : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => v k i with hC
  have agree : ∀ i k, i ≤ k → C i k = W i k := by
    intro i k le
    have := congrFun (veq k) i
    change (if i ≤ k then v k i else 0) = if i ≤ k then col k i else 0 at this
    rwa [ite_eq_left le, ite_eq_left le] at this
  have indep : LinearIndependent K fun m : I => col m.1 := by
    rw [Fintype.linearIndependent_iff]
    intro g total m
    by_contra gm
    set T : Finset I := univ.filter fun m => g m ≠ 0 with hT
    have Tne : T.Nonempty := ⟨m, mem_filter.2 ⟨mem_univ _, gm⟩⟩
    obtain ⟨m0, m0T, least⟩ := T.exists_min_image (fun m => m.1) Tne
    have g0 := (mem_filter.1 m0T).2
    refine (memI m0.1).1 m0.2 ?_
    have rest : col m0.1 ∈ Submodule.span K (col '' Set.Ioi m0.1) := by
      have e : g m0 • col m0.1 = -∑ m ∈ univ.erase m0, g m • col m.1 := by
        rw [eq_neg_iff_add_eq_zero,
          add_sum_erase univ (fun m => g m • col m.1) (mem_univ m0), total]
      have : g m0 • col m0.1 ∈ Submodule.span K (col '' Set.Ioi m0.1) := by
        rw [e]
        refine neg_mem (sum_mem fun m hm => ?_)
        by_cases z : g m = 0
        · rw [z, zero_smul]
          exact zero_mem _
        have lt : m0.1 < m.1 := lt_of_le_of_ne (least m (mem_filter.2 ⟨mem_univ _, z⟩))
          fun e => (mem_erase.1 hm).1 (Subtype.ext e.symm)
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m.1, lt, rfl⟩)
      have := Submodule.smul_mem _ (g m0)⁻¹ this
      rwa [inv_smul_smul₀ g0] at this
    have := Submodule.mem_map_of_mem (f := upto m0.1) rest
    rwa [Submodule.map_span, Set.image_image] at this
  -- the columns of `I` span all columns
  have range_I : Set.range (fun m : I => col m.1) = col '' (I : Set (Fin n)) := by
    ext x
    simp [Set.mem_image]
  have full : Submodule.span K (col '' (I : Set (Fin n))) = Submodule.span K (Set.range col) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_subset_range _ _)) ?_
    have r1 : Module.finrank K (Submodule.span K (Set.range col)) = W.rank := by
      rw [rank_eq_finrank_span_cols]
      rfl
    have r2 : Module.finrank K (Submodule.span K (col '' (I : Set (Fin n)))) = I.card := by
      rw [← range_I, finrank_span_eq_card indep, Fintype.card_coe]
    have r3 : C.rank ≤ I.card := by
      rw [rank_eq_finrank_span_cols, ← r2]
      refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
      rintro _ ⟨k, rfl⟩
      exact vmem k
    rw [r1, r2]
    exact (minimal C agree).trans r3
  have jI : j ∉ I := by
    rw [memI, not_not]
    have : upto j (col j) = 0 := by
      funext i
      change (if i ≤ j then W i j else 0) = 0
      split_ifs with h
      exacts [zero i h, rfl]
    rw [this]
    exact zero_mem _
  have colj : col j ∈ Submodule.span K (Set.range fun m : I => col m.1) := by
    rw [range_I, full]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨g, total⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 colj
  -- only later columns occur
  have later : ∀ m : I, g m ≠ 0 → j < m.1 := by
    intro m gm
    set T : Finset I := univ.filter fun m => g m ≠ 0 with hT
    obtain ⟨m0, m0T, least⟩ := T.exists_min_image (fun m => m.1)
      ⟨m, mem_filter.2 ⟨mem_univ _, gm⟩⟩
    have g0 := (mem_filter.1 m0T).2
    refine lt_of_lt_of_le ?_ (least m (mem_filter.2 ⟨mem_univ _, gm⟩))
    refine lt_of_le_of_ne (not_lt.1 fun lt => (memI m0.1).1 m0.2 ?_) fun e => jI (e ▸ m0.2)
    have rest : col m0.1 ∈ Submodule.span K (col '' Set.Ioi m0.1) := by
      have e : g m0 • col m0.1 = col j - ∑ m ∈ univ.erase m0, g m • col m.1 := by
        rw [eq_sub_iff_add_eq, add_sum_erase univ (fun m => g m • col m.1) (mem_univ m0), total]
      have : g m0 • col m0.1 ∈ Submodule.span K (col '' Set.Ioi m0.1) := by
        rw [e]
        refine sub_mem (Submodule.subset_span ⟨j, lt, rfl⟩) (sum_mem fun m hm => ?_)
        by_cases z : g m = 0
        · rw [z, zero_smul]
          exact zero_mem _
        have lt' : m0.1 < m.1 := lt_of_le_of_ne (least m (mem_filter.2 ⟨mem_univ _, z⟩))
          fun e => (mem_erase.1 hm).1 (Subtype.ext e.symm)
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m.1, lt', rfl⟩)
      have := Submodule.smul_mem _ (g m0)⁻¹ this
      rwa [inv_smul_smul₀ g0] at this
    have := Submodule.mem_map_of_mem (f := upto m0.1) rest
    rwa [Submodule.map_span, Set.image_image] at this
  have value := congrFun total i
  rw [Finset.sum_apply] at value
  have : ∑ m : I, (g m • col m.1) i ≠ 0 := by
    rw [value]
    exact ne
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero this
  rw [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hm
  exact ⟨m.1, later m hm.1, hm.2⟩

end LinearAlgebra

/-! ## The visible differences -/

/-- The entries of one head or one open slab, visible and off the opening row of the head. -/
def Inner (b c : ℕ) (i j : ℤ) : Prop :=
  i ≤ j ∧ ((0 < i % b ∧ j - i + i % b < c) ∨ ((c : ℤ) < i % b ∧ j - i + i % b < b))

/-- On the rows of `R`, the inner support is on starts in `D` and columns of phase `c` modulo
`D`. -/
def PGrid (R : ℤ → Prop) (b c : ℕ) (Δ : ℤ → ℤ → HField) (D : ℕ) : Prop :=
  ∀ i j, R i → Inner b c i j → Δ i j ≠ 0 → (D : ℤ) ∣ i ∧ (D : ℤ) ∣ c - j

/-- The opening row of each head has no visible difference off the phase. -/
def OpeningRow (R : ℤ → Prop) (b c : ℕ) (Δ : ℤ → ℤ → HField) (D : ℕ) : Prop :=
  ∀ i j : ℤ, R i → i % b = 0 → i ≤ j → j < i + c → ¬(D : ℤ) ∣ c - j → Δ i j = 0

variable {F G F' G' : Diagram} {l l' n M e b c D X p p' : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}
  {Q : ℕ → ZMod b → HField}

/-- **`eq:shorter-response`** for the difference of two domains: a nonzero entry of a row off `D`
at reach `c mod D - a` is at least the response of the row. -/
theorem shorter_of_domains (S : SlabDomains h h' hreach hreach' b c X n p p' Q) (cb : c < b)
    (phase : ((p + 1 : ℕ) : ZMod b) = 0) (phase' : ((p' + 1 : ℕ) : ZMod b) = 0)
    (Db : D ∣ b) (DD : 2 * D ≤ b) (D0 : 0 < D) (Mn : M ≤ n)
    (grid : PGrid (fun i => -(b : ℤ) ≤ i ∧ i < M + b) b c (winDiff h h' hreach hreach' p p') D)
    (row0 : OpeningRow (fun i => -(b : ℤ) ≤ i ∧ i < M + b) b c
      (winDiff h h' hreach hreach' p p') D)
    (higher : ∀ i j : ℤ, 0 ≤ i → i < M → (c % D : ℕ) < j - i → j - i ≤ c →
      winDiff h h' hreach hreach' p p' i j ≠ 0 → (D : ℤ) ∣ i)
    (high : ∀ i j : ℤ, 0 ≤ i → i < M → (c : ℤ) < j - i → j - i < 3 * b →
      winDiff h h' hreach hreach' p p' i j = 0) :
    ∀ (a : ℕ) (i j : ℤ), a < D → j + a = i + (c % D : ℕ) → ¬(D : ℤ) ∣ i → 0 ≤ i → i < M →
      winDiff h h' hreach hreach' p p' i j ≠ 0 → (i % D).toNat ≤ a ∧
        winDiff h h' hreach hreach' p p' i (i - i % D + (c % D : ℕ)) ≠ 0 := by
  have hb : 0 < b := by omega
  set Δ := winDiff h h' hreach hreach' p p' with hΔ
  have ρc : c % D ≤ c := Nat.mod_le _ _
  have ρD : c % D < D := Nat.mod_lt _ D0
  have bZ : (b : ℤ) ≠ 0 := by omega
  have DbZ : (D : ℤ) ∣ b := Int.natCast_dvd_natCast.2 Db
  intro a
  induction a using Nat.strong_induction_on with
  | _ a IH =>
    intro i j aD ha off i0 iM ne
    have low := S.low
    have low' := S.low'
    have room := S.room
    have room' := S.room'
    have DZ : (D : ℤ) ≠ 0 := by omega
    have n0 := Int.emod_nonneg i DZ
    have nD := Int.emod_lt_of_pos i (show (0 : ℤ) < D by omega)
    have Dρ : (D : ℤ) ∣ (c : ℤ) - (c % D : ℕ) := by
      rw [← Nat.cast_sub ρc]
      exact Int.natCast_dvd_natCast.2 (Nat.dvd_sub_mod c)
    -- the column on the phase is the response itself
    by_cases phasej : (D : ℤ) ∣ c - j
    · have : (D : ℤ) ∣ (a : ℤ) - i := by
        have := dvd_sub phasej Dρ
        rwa [show (c : ℤ) - j - (c - (c % D : ℕ)) = a - i by omega] at this
      have e : i % D = a := by
        have m : (a : ℤ) ≡ i [ZMOD D] := by
          exact (Int.modEq_iff_dvd.2 this).symm
        rw [← m.eq, Int.emod_eq_of_lt (by omega) (by omega)]
      refine ⟨by omega, ?_⟩
      rwa [show i - i % D + (c % D : ℕ) = j by omega]
    -- the window of the period of `i`
    set k : ℕ := (i / b).toNat with hk
    have kZ : (k : ℤ) = i / b := Int.toNat_of_nonneg (Int.ediv_nonneg i0 (by omega))
    have dm := Int.emod_add_mul_ediv i b
    have m0 := Int.emod_nonneg i bZ
    have mb := Int.emod_lt_of_pos i (show (0 : ℤ) < b by omega)
    have kb : ((k * b : ℕ) : ℤ) = i - i % b := by
      push_cast
      rw [kZ, mul_comm]
      omega
    obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ _).1 phase
    obtain ⟨u', hu'⟩ := (ZMod.natCast_eq_zero_iff _ _).1 phase'
    have two : ∀ {q v : ℕ}, q + 1 = b * v → 2 * b + c ≤ q + 1 → 2 ≤ v := by
      intro q v hv le
      by_contra c'
      have := Nat.mul_le_mul_left b (show v ≤ 1 by omega)
      omega
    have u2 := two hu low
    have u2' := two hu' low'
    have window : ∀ {E : Diagram} {m q v : ℕ} (hE : IsConnectedSkew E) (hm : span E = m),
        HeadCuts E m b c → q + 1 = b * v → 2 ≤ v → q + n + 2 * b + c ≤ m →
        Window hE hm (q + k * b - b) (2 * b) := by
      intro E m q v hE hm H hv v2 le
      have kn : k * b < n := by
        have : (i - i % b) < (M : ℤ) := by omega
        omega
      have start : q + k * b - b = (v + k - 1) * b - 1 := by
        have h1 : (v + k - 1) * b + b = q + 1 + k * b := by
          rw [hv, mul_comm b v, ← add_mul, ← Nat.succ_mul]
          congr 1
          omega
        omega
      have stop : q + k * b - b + 2 * b = (v + k + 1) * b - 1 := by
        have h1 : (v + k + 1) * b = q + 1 + k * b + b := by
          rw [hv, mul_comm b v, add_mul, add_mul, one_mul]
        have := Nat.mul_le_mul_right b v2
        rw [mul_comm v b, ← hv] at this
        omega
      have size : (v + k + 1) * b = q + 1 + k * b + b := by
        rw [hv, mul_comm b v, add_mul, add_mul, one_mul]
      have two_b : 2 * b ≤ q + 1 := by
        have := Nat.mul_le_mul_right b v2
        rwa [mul_comm v b, ← hv] at this
      have size' : (v + k - 1) * b + b = q + 1 + k * b := by
        rw [hv, mul_comm b v, ← add_mul, ← Nat.succ_mul]
        congr 1
        omega
      refine ⟨by omega, ?_, ?_⟩
      · rw [start]
        exact sep_of_isCut _ _ (H.before (v + k - 1) (by omega) (by omega))
      · rw [stop]
        exact sep_of_isCut _ _ (H.before (v + k + 1) (by omega) (by omega))
    have w := window h.left h.span_left S.cuts hu u2 room
    have w' := window h'.left h'.span_left S.cuts' hu' u2' room'
    -- the window entries are the differences
    have entry : ∀ (x y : Fin (2 * b)), (wK w - wK w') x y
        = Δ ((x.val : ℤ) + (i - i % b) - b) ((y.val : ℤ) + (i - i % b) - b) := by
      intro x y
      have xl := x.isLt
      have yl := y.isLt
      have le := w.le
      have le' := w'.le
      have one : ∀ {E H : Diagram} {m : ℕ} (g : Coequal E H m)
          (hg : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0) (s : ℕ),
          s + 2 * b ≤ m → (g.board e hg).ent ((s + 1 + x.val : ℕ) : ℤ) ((s + 1 + y.val : ℕ) : ℤ)
            = SkewExistenceAyb.ent (cM g.left g.span_left) (s + 1 + x.val)
              (m - (s + 1 + y.val)) := by
        intro E H m g hg s sm
        change cint (SkewExistenceAyb.ent (cM g.left g.span_left)) _ ((m : ℤ) - _) = _
        unfold cint
        rw [ite_eq_left (by omega), Int.toNat_natCast,
          show ((m : ℤ) - ((s + 1 + y.val : ℕ) : ℤ)).toNat = m - (s + 1 + y.val) by omega]
      have two_b : 2 * b ≤ p + 1 ∧ 2 * b ≤ p' + 1 := ⟨by omega, by omega⟩
      change SkewExistenceAyb.ent (cM h.left h.span_left) (p + k * b - b + 1 + x.val)
          (l - (p + k * b - b + 1 + y.val))
        - SkewExistenceAyb.ent (cM h'.left h'.span_left) (p' + k * b - b + 1 + x.val)
          (l' - (p' + k * b - b + 1 + y.val)) = _
      rw [← one h hreach _ le, ← one h' hreach' _ le']
      unfold Δ winDiff
      congr 2 <;> omega
    have im : i % b % D = i % D := Int.emod_emod_of_dvd i DbZ
    -- the two positions inside the window
    have jlt : j - i + i % b + b < 2 * b := by
      by_contra ge
      have cut : ∀ {E H : Diagram} {m q v : ℕ} (g : Coequal E H m)
          (hg : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0),
          HeadCuts E m b c → q + 1 = b * v → 2 ≤ v → q + n + 2 * b + c ≤ m →
          (g.board e hg).ent ((q : ℤ) + 1 + i) ((q : ℤ) + 1 + j) = 0 := by
        intro E H m q v g hg Hd hv v2 le
        have w := window g.left g.span_left Hd hv v2 le
        have kn : k * b < n := by
          have : (i - i % b) < (M : ℤ) := by omega
          omega
        have size : (v + k + 1) * b = q + 1 + k * b + b := by
          rw [hv, mul_comm b v, add_mul, add_mul, one_mul]
        have C := Hd.before (v + k + 1) (by omega) (by omega)
        by_cases out : (m : ℤ) < q + 1 + j
        · exact board_ent_outside (Or.inr out)
        obtain ⟨x, hx⟩ : ∃ x : ℕ, (q : ℤ) + 1 + i = x := ⟨((q : ℤ) + 1 + i).toNat, by omega⟩
        obtain ⟨y, hy⟩ : ∃ y : ℕ, (q : ℤ) + 1 + j = y := ⟨((q : ℤ) + 1 + j).toNat, by omega⟩
        rw [hx, hy]
        exact board_ent_cut C (by omega) (by omega) (by omega)
      refine ne ?_
      unfold Δ winDiff
      rw [cut h hreach S.cuts hu u2 room, cut h' hreach' S.cuts' hu' u2' room', sub_self]
    set x : Fin (2 * b) := ⟨(i % b + b).toNat, by omega⟩ with hx
    set y : Fin (2 * b) := ⟨(j - i + i % b + b).toNat, by omega⟩ with hy
    have xv : ((x.val : ℕ) : ℤ) = i % b + b := by simp only [hx]; omega
    have yv : ((y.val : ℕ) : ℤ) = j - i + i % b + b := by simp only [hy]; omega
    have Wxy : (wK w - wK w') x y = Δ i j := by
      rw [entry]
      congr 1 <;> omega
    -- the column has no visible part
    have zero : ∀ r, r ≤ y → (wK w - wK w') r y = 0 := by
      intro r ry
      rw [entry]
      have e2 : ((y.val : ℕ) : ℤ) + (i - i % b) - b = j := by omega
      rw [e2]
      set r' : ℤ := (r.val : ℤ) + (i - i % b) - b with hr'
      have rj : r' ≤ j := by
        have : (r.val : ℤ) ≤ y.val := by exact_mod_cast ry
        omega
      have t0 := Int.emod_nonneg r' bZ
      have tb := Int.emod_lt_of_pos r' (show (0 : ℤ) < b by omega)
      have rdm := Int.emod_add_mul_ediv r' b
      have rlow : -(b : ℤ) ≤ r' := by
        have : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
        omega
      -- a cut between the row and the column, in both words
      have cross : ∀ q : ℤ, r' ≤ q → q < j →
          (((q - (c : ℤ) : ℤ) : ZMod b) = 0 ∨ ((q + 1 : ℤ) : ZMod b) = 0) → Δ r' j = 0 := by
        intro q rq qj res
        have one : ∀ {E H : Diagram} {m s : ℕ} (g : Coequal E H m)
            (hg : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0),
            HeadCuts E m b c → ((s + 1 : ℕ) : ZMod b) = 0 → 2 * b + c ≤ s + 1 →
            s + n + 2 * b + c ≤ m →
            (g.board e hg).ent ((s : ℤ) + 1 + r') ((s : ℤ) + 1 + j) = 0 := by
          intro E H m s g hg Hd ph lo le
          have kn : k * b < n := by
            have : (i - i % b) < (M : ℤ) := by omega
            omega
          by_cases out : (m : ℤ) < s + 1 + j
          · exact board_ent_outside (Or.inr out)
          obtain ⟨xx, hxx⟩ : ∃ xx : ℕ, (s : ℤ) + 1 + r' = xx :=
            ⟨((s : ℤ) + 1 + r').toNat, by omega⟩
          obtain ⟨yy, hyy⟩ : ∃ yy : ℕ, (s : ℤ) + 1 + j = yy :=
            ⟨((s : ℤ) + 1 + j).toNat, by omega⟩
          obtain ⟨qq, hqq⟩ : ∃ qq : ℕ, (s : ℤ) + 1 + q = qq :=
            ⟨((s : ℤ) + 1 + q).toNat, by omega⟩
          have ql : qq < m := by omega
          have C : IsCut E qq := by
            have ph' : ((s : ZMod b)) + 1 = 0 := by exact_mod_cast ph
            have qq' : ((qq : ZMod b)) = (s : ZMod b) + 1 + (q : ZMod b) := by
              have := congrArg (Int.cast : ℤ → ZMod b) hqq
              push_cast at this
              exact this.symm
            rcases res with res | res
            · refine Hd.at_residue cb ?_ ql
              push_cast at res
              linear_combination qq' + ph' + res
            · have z : ((qq + 1 : ℕ) : ZMod b) = 0 := by
                push_cast at res ⊢
                linear_combination qq' + ph' + res
              obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).1 z
              have t1 : 1 ≤ t := by
                rcases Nat.eq_zero_or_pos t with rfl | t0
                · omega
                · exact t0
              have e : qq = t * b - 1 := by
                rw [mul_comm]
                omega
              rw [e]
              refine Hd.before t t1 ?_
              rw [mul_comm]
              omega
          rw [hxx, hyy]
          exact board_ent_cut C (by omega) (by omega) (by omega)
        unfold Δ winDiff
        rw [one h hreach S.cuts phase low room, one h' hreach' S.cuts' phase' low' room',
          sub_self]
      have bz : ((b : ℤ) : ZMod b) = 0 := by simp
      have rb : ((r' - r' % b : ℤ) : ZMod b) = 0 := by
        rw [show r' - r' % b = b * (r' / b) by omega, Int.cast_mul, bz, zero_mul]
      by_cases wraps : (b : ℤ) ≤ r' % b + (j - r')
      · refine cross (r' - r' % b + b - 1) (by omega) (by omega) (Or.inr ?_)
        rw [show r' - r' % b + (b : ℤ) - 1 + 1 = (r' - r' % b) + b by ring, Int.cast_add, rb, bz,
          add_zero]
      by_cases head : r' % b ≤ c
      swap
      · by_contra nz
        exact phasej (grid r' j ⟨by omega, by omega⟩ ⟨rj, Or.inr ⟨by omega, by omega⟩⟩ nz).2
      by_cases past : (c : ℤ) < r' % b + (j - r')
      · refine cross (r' - r' % b + c) (by omega) (by omega) (Or.inl ?_)
        rw [show r' - r' % b + (c : ℤ) - c = r' - r' % b by ring, rb]
      have short : r' % b + (j - r') ≠ c := by
        intro eq
        refine phasej ?_
        rw [show (c : ℤ) - j = -(r' - r' % b) by omega]
        exact dvd_neg.2 (DbZ.trans ⟨r' / b, by omega⟩)
      by_cases t : r' % b = 0
      · exact row0 r' j ⟨by omega, by omega⟩ t rj (by omega) phasej
      · by_contra nz
        exact phasej (grid r' j ⟨by omega, by omega⟩ ⟨rj, Or.inl ⟨by omega, by omega⟩⟩ nz).2
    obtain ⟨m, ym, nm⟩ := later_column _ (fun C hC => rank_sub_le w w' S.units (by omega) C hC)
      zero (by rw [Wxy]; exact ne)
    rw [entry] at nm
    set j' : ℤ := (m.val : ℤ) + (i - i % b) - b with hj'
    have e1 : ((x.val : ℕ) : ℤ) + (i - i % b) - b = i := by omega
    rw [e1] at nm
    have jj : j < j' := by
      have : (y.val : ℤ) < m.val := by exact_mod_cast ym
      omega
    have reach : j' - i ≤ (c % D : ℕ) := by
      by_contra far
      by_cases big : (c : ℤ) < j' - i
      · refine nm (high i j' i0 iM big ?_)
        have := m.isLt
        omega
      exact off (higher i j' i0 iM (by omega) (by omega) nm)
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, j' + a' = i + (c % D : ℕ) :=
      ⟨(i + (c % D : ℕ) - j').toNat, by omega⟩
    have lt : a' < a := by omega
    obtain ⟨le, resp⟩ := IH a' lt i j' (by omega) ha' off i0 iM nm
    exact ⟨by omega, resp⟩

end SkewExistenceAyb.ClosingInternal
