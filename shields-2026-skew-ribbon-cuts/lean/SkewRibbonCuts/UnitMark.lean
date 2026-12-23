/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Bridge
import SkewRibbonCuts.Exchange

/-!
# Marking a part in the generating polynomials

Support for `shields-2026-skew-ribbon-cuts.tex`, `lem:unit`.

`dU u` is the derivative of `Poly` in the part `u`; it is a derivation, and for an exterior `N`
without the part `u` the coefficient of `N + {u}` in a product is the coefficient of `N` in its
derivative.  The derivative of the generating polynomial `pfx μ a` of the prefixes on a mask `μ`
marks one part `u`: it is the sum over `x + u + m = a` of the prefixes of weight `x`, the stop at
`x + u`, and the prefixes of weight `m` on the mask read from `x + u`.  The coefficient of `pfx μ a`
at `N` depends only on the bits of `μ` at the subset sums of `N`.

Sorry-free.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-! ### The derivative in the part `u` -/

/-- The derivative of a polynomial in the exterior lengths with respect to the length `u`. -/
noncomputable def dU (u : ℕ) (x : Poly) : Poly :=
  x.coeff.sum fun M c => AddMonoidAlgebra.single (M.erase u) (c * M.count u)

lemma dU_single (u : ℕ) (M : Multiset ℕ) (c : ℕ) :
    dU u (AddMonoidAlgebra.single M c) = AddMonoidAlgebra.single (M.erase u) (c * M.count u) := by
  unfold dU
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

lemma dU_add (u : ℕ) (x y : Poly) : dU u (x + y) = dU u x + dU u y := by
  unfold dU
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro M; simp
  · intro M c c'
    rw [add_mul, AddMonoidAlgebra.single_add]

lemma dU_zero (u : ℕ) : dU u 0 = 0 := by
  unfold dU
  simp

lemma dU_sum (u : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Poly) :
    dU u (∑ i ∈ s, f i) = ∑ i ∈ s, dU u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dU_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dU_add, ih]

lemma erase_add_comm_of_mem {u : ℕ} {M M' : Multiset ℕ} (h1 : u ∈ M) (h2 : u ∈ M') :
    M.erase u + M' = M + M'.erase u := by
  ext a
  simp only [Multiset.count_add]
  by_cases ha : a = u
  · subst ha
    have := Multiset.count_pos.2 h1
    have := Multiset.count_pos.2 h2
    rw [Multiset.count_erase_self, Multiset.count_erase_self]
    omega
  · rw [Multiset.count_erase_of_ne ha, Multiset.count_erase_of_ne ha]

/-- Leibniz rule. -/
lemma dU_mul (u : ℕ) (x y : Poly) : dU u (x * y) = dU u x * y + x * dU u y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [dU_zero]
  | add x x' hx hx' => rw [add_mul, dU_add, hx, hx', dU_add]; ring
  | single M c =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp [dU_zero]
    | add y y' hy hy' => rw [mul_add, dU_add, hy, hy', dU_add]; ring
    | single M' c' =>
      rw [AddMonoidAlgebra.single_mul_single, dU_single, dU_single, dU_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, Multiset.count_add]
      by_cases h1 : u ∈ M
      · by_cases h2 : u ∈ M'
        · rw [Multiset.erase_add_left_pos _ h1, ← erase_add_comm_of_mem h1 h2,
            ← AddMonoidAlgebra.single_add]
          congr 1
          ring
        · rw [Multiset.erase_add_left_pos _ h1, Multiset.count_eq_zero_of_notMem h2]
          simp
          ring
      · rw [Multiset.count_eq_zero_of_notMem h1]
        by_cases h2 : u ∈ M'
        · rw [Multiset.erase_add_right_pos _ h2]
          simp
          ring
        · rw [Multiset.count_eq_zero_of_notMem h2]
          simp

/-- The coefficient of `N + {u}` in `x`, for an exterior `N` without the part `u`, is the
coefficient of `N` in the derivative. -/
lemma coeff_dU (u : ℕ) (x : Poly) {N : Multiset ℕ} (hN : u ∉ N) :
    (dU u x).coeff N = x.coeff (N + {u}) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [dU_zero]
  | add x y hx hy =>
    rw [dU_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]; simp [hx, hy]
  | single M c =>
    rw [dU_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hM : M = N + {u}
    · subst hM
      have h1 : (N + {u}).erase u = N := by
        rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self u)]; simp
      have h2 : (N + {u}).count u = 1 := by
        rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hN]; simp
      simp [h1, h2]
    · rw [ite_eq_right hM]
      by_cases hE : M.erase u = N
      · rw [ite_eq_left hE]
        by_cases hu : u ∈ M
        · have := Multiset.cons_erase hu
          rw [hE] at this
          exact absurd (by rw [← this, ← Multiset.singleton_add, add_comm]) hM
        · rw [Multiset.count_eq_zero_of_notMem hu]; simp
      · rw [ite_eq_right hE]

/-! ### The derivative of a prefix polynomial -/

/-- The generating polynomial of the prefixes of weight `a` whose stops lie in the mask `μ`
(positions `≥ 1`), by the last stop: `Exchange.gfw` with the weights `part g`, from offset `0`. -/
noncomputable abbrev pfx (μ : ℕ → Prop) : ℕ → Poly := Exchange.gfw (fun g _ => part g) μ 0

/-- The mask `μ` read from the position `v`. -/
abbrev mshift (μ : ℕ → Prop) (v : ℕ) : ℕ → Prop := Exchange.shift μ v

open Classical in
lemma pfx_succ (μ : ℕ → Prop) (a : ℕ) :
    pfx μ (a + 1) = if μ (a + 1) then ∑ x ∈ range (a + 1), pfx μ x * part (a + 1 - x) else 0 :=
  Exchange.gfw_succ _ μ 0 a

lemma pfx_zero (μ : ℕ → Prop) : pfx μ 0 = 1 := Exchange.gfw_zero _ μ 0

lemma prefPoly_eq_pfx (P : Finset ℕ) (a : ℕ) : prefPoly P a = pfx (· ∈ P) a :=
  Exchange.prefPoly_eq_gf P a

lemma erase_add_single {k : ℕ} {N : Multiset ℕ} (hk : k ∈ N) : N.erase k + {k} = N := by
  rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hk]

lemma coeff_mul_part (x : Poly) (k : ℕ) (N : Multiset ℕ) :
    (x * part k).coeff N = if k ∈ N then x.coeff (N.erase k) else 0 := by
  unfold part
  by_cases hk : k ∈ N
  · rw [ite_eq_left hk]
    conv_lhs => rw [← erase_add_single hk]
    rw [AddMonoidAlgebra.coeff_mul_single_add, mul_one]
  · rw [ite_eq_right hk]
    refine AddMonoidAlgebra.coeff_mul_single_of_forall_add_ne _ _ fun d hd => hk ?_
    rw [← hd]
    simp

lemma dU_part (u k : ℕ) : dU u (part k) = if k = u then 1 else 0 := by
  unfold part
  rw [dU_single]
  by_cases h : k = u
  · subst h
    simp [AddMonoidAlgebra.one_def]
  · simp [h, Ne.symm h]

/-- A monomial of `pfx μ a` has total `a`. -/
lemma sum_of_coeff_pfx (μ : ℕ → Prop) (a : ℕ) (N : Multiset ℕ) (h : (pfx μ a).coeff N ≠ 0) :
    N.sum = a := by
  induction a using Nat.strong_induction_on generalizing N with
  | _ a ih =>
    cases a with
    | zero =>
      simp only [pfx_zero] at h
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h
      by_cases hN : (0 : Multiset ℕ) = N
      · rw [← hN]; simp
      · simp [hN] at h
    | succ n =>
      rw [pfx_succ] at h
      by_cases hμ : μ (n + 1)
      · rw [ite_eq_left hμ, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h
        obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        rw [coeff_mul_part] at hne
        by_cases hk : (n + 1 - x) ∈ N
        · rw [ite_eq_left hk] at hne
          have h1 := ih x (Finset.mem_range.1 hx) _ hne
          have h2 : N.sum = (N.erase (n + 1 - x)).sum + (n + 1 - x) := by
            conv_lhs => rw [← erase_add_single hk]
            simp
          have := Finset.mem_range.1 hx
          omega
        · rw [ite_eq_right hk] at hne; exact absurd rfl hne
      · rw [ite_eq_right hμ] at h; simp at h

/-- The coefficient of `pfx μ a` at `N` depends only on the bits of `μ` at the subset sums of
`N`. -/
lemma coeff_pfx_congr (μ μ' : ℕ → Prop) (a : ℕ) (N : Multiset ℕ)
    (hbits : ∀ v, 1 ≤ v → v ≤ a → (∃ N' ≤ N, N'.sum = v) → (μ v ↔ μ' v)) :
    (pfx μ a).coeff N = (pfx μ' a).coeff N := by
  induction a using Nat.strong_induction_on generalizing N with
  | _ a ih =>
    cases a with
    | zero => simp [pfx_zero]
    | succ n =>
      by_cases hs : N.sum = n + 1
      · have hmem : μ (n + 1) ↔ μ' (n + 1) :=
          hbits (n + 1) (by omega) le_rfl ⟨N, le_rfl, hs⟩
        rw [pfx_succ, pfx_succ]
        by_cases hμ : μ (n + 1)
        · rw [ite_eq_left hμ, ite_eq_left (hmem.1 hμ), AddMonoidAlgebra.coeff_sum,
            AddMonoidAlgebra.coeff_sum,
            Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx' := Finset.mem_range.1 hx
          rw [coeff_mul_part, coeff_mul_part]
          split_ifs with hk
          · refine ih x hx' _ fun v hv1 hv2 ⟨N', hN', hN's⟩ => hbits v hv1 (by omega)
              ⟨N', hN'.trans (Multiset.erase_le _ _), hN's⟩
          · rfl
        · rw [ite_eq_right hμ, ite_eq_right (fun h => hμ (hmem.2 h))]
      · rw [show (pfx μ (n + 1)).coeff N = 0 from by
            by_contra h; exact hs (sum_of_coeff_pfx μ _ N h),
          show (pfx μ' (n + 1)).coeff N = 0 from by
            by_contra h; exact hs (sum_of_coeff_pfx μ' _ N h)]

open Classical in
/-- The prefixes of weight `m` on the mask `μ` read from the position `w`, after a stop at `w`. -/
noncomputable def tailPoly (μ : ℕ → Prop) (w m : ℕ) : Poly :=
  if μ w then pfx (mshift μ w) m else 0

lemma tailPoly_succ {μ : ℕ → Prop} {w m n : ℕ} (hwm : w + m = n + 1) (hμ : μ (n + 1)) (hm : 1 ≤ m) :
    tailPoly μ w m = ∑ k ∈ range m, tailPoly μ w k * part (m - k) := by
  classical
  unfold tailPoly
  by_cases hw : μ w
  · simp only [hw, ite_true]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [pfx_succ]
    have : mshift μ w (j + 1) := by
      simp only [mshift, Exchange.shift]; rwa [show w + (j + 1) = n + 1 by omega]
    simp only [this, ite_true]
  · simp [hw]

lemma tailPoly_zero_of_not {μ : ℕ → Prop} {w m n : ℕ} (hwm : w + m = n + 1) (hμ : ¬ μ (n + 1)) :
    tailPoly μ w m = 0 := by
  classical
  unfold tailPoly
  by_cases hw : μ w
  · simp only [hw, ite_true]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso; apply hμ; rwa [show n + 1 = w by omega]
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [pfx_succ]
      have : ¬ mshift μ w (j + 1) := by
        simp only [mshift, Exchange.shift]; rwa [show w + (j + 1) = n + 1 by omega]
      simp only [this, ite_false]
  · simp [hw]

open Classical in
lemma tailPoly_zero (μ : ℕ → Prop) (w : ℕ) : tailPoly μ w 0 = if μ w then 1 else 0 := by
  classical
  simp [tailPoly, pfx_zero]

/-- Reindexing of the triangular double sum. -/
lemma sum_tri_reindex (n u : ℕ) (F : ℕ → ℕ → Poly) :
    ∑ x ∈ range (n + 1), ∑ y ∈ range (x + 1 - u), F y x =
      ∑ y ∈ range (n + 1 - u), ∑ k ∈ range (n + 1 - u - y), F y (y + u + k) := by
  classical
  have h1 : ∀ x ∈ range (n + 1), ∑ y ∈ range (x + 1 - u), F y x =
      ∑ y ∈ range (n + 1), if y + u ≤ x then F y x else 0 := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ y ∈ range (n + 1), ∑ x ∈ range (n + 1), (if y + u ≤ x then F y x else 0) =
      ∑ k ∈ range (n + 1 - u - y), F y (y + u + k) := by
    intro y hy
    rw [← Finset.sum_filter]
    have : (range (n + 1)).filter (fun x => y + u ≤ x) = Finset.Ico (y + u) (n + 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [this, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1; omega) fun _ _ => rfl
  rw [Finset.sum_congr rfl h2]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (Nat.sub_le _ _)) ?_).symm
  intro y hy hy'
  have : n + 1 - u ≤ y := by simpa using hy'
  rw [show n + 1 - u - y = 0 by omega]
  simp

/-- The derivative of the generating polynomial of the prefixes on `μ`: one part `u` is marked, and
removed; the stop `x + u` after the prefix of weight `x` must be allowed. -/
theorem dU_pfx {u : ℕ} (hu : 1 ≤ u) (μ : ℕ → Prop) (a : ℕ) :
    dU u (pfx μ a) = ∑ x ∈ range (a + 1 - u), pfx μ x * tailPoly μ (x + u) (a - u - x) := by
  classical
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    cases a with
    | zero =>
      have : (1 : Poly) = AddMonoidAlgebra.single 0 1 := AddMonoidAlgebra.one_def
      have h0 : 0 + 1 - u = 0 := by omega
      simp only [pfx_zero, h0]
      rw [this, dU_single]
      simp
    | succ n =>
      by_cases hμ : μ (n + 1)
      · rw [pfx_succ, ite_eq_left hμ, dU_sum]
        simp_rw [dU_mul, dU_part]
        rw [Finset.sum_add_distrib]
        have e1 : ∑ x ∈ range (n + 1), dU u (pfx μ x) * part (n + 1 - x) =
            ∑ x ∈ range (n + 1), ∑ y ∈ range (x + 1 - u),
              pfx μ y * tailPoly μ (y + u) (x - u - y) * part (n + 1 - x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [ih x (by have := Finset.mem_range.1 hx; omega), Finset.sum_mul]
        rw [e1, sum_tri_reindex n u (fun y x => pfx μ y * tailPoly μ (y + u) (x - u - y) *
          part (n + 1 - x))]
        by_cases hun : u ≤ n + 1
        · obtain ⟨d, hd⟩ : ∃ d, n + 1 - u = d := ⟨_, rfl⟩
          have hr : n + 1 + 1 - u = d + 1 := by omega
          rw [hr, Finset.sum_range_succ (fun x => pfx μ x * tailPoly μ (x + u) (n + 1 - u - x)) d]
          have hsec : ∑ x ∈ range (n + 1), pfx μ x * (if n + 1 - x = u then (1 : Poly) else 0) =
              pfx μ d := by
            rw [Finset.sum_eq_single d]
            · rw [ite_eq_left (by omega), mul_one]
            · intro x hx hxd
              rw [ite_eq_right (by have := Finset.mem_range.1 hx; omega), mul_zero]
            · intro hd'; exfalso; apply hd'; rw [Finset.mem_range]; omega
          rw [hsec]
          have htop : tailPoly μ (d + u) (n + 1 - u - d) = 1 := by
            rw [show n + 1 - u - d = 0 by omega, tailPoly_zero, ite_eq_left]
            rw [show d + u = n + 1 by omega]; exact hμ
          rw [htop, mul_one]
          congr 1
          rw [hd]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hy' := Finset.mem_range.1 hy
          rw [tailPoly_succ (n := n) (m := d - y) (by omega) hμ (by omega), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          rw [show y + u + k - u - y = k by omega, show n + 1 - (y + u + k) = d - y - k by omega,
            mul_assoc]
        · have h1 : n + 1 - u = 0 := by omega
          have h2 : n + 1 + 1 - u = 0 := by omega
          rw [h1, h2]
          simp only [Finset.range_zero, Finset.sum_empty, zero_add]
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [ite_eq_right (by have := Finset.mem_range.1 hx; omega), mul_zero]
      · rw [pfx_succ, ite_eq_right hμ, dU_zero]
        symm
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx' := Finset.mem_range.1 hx
        rw [tailPoly_zero_of_not (n := n) (by omega) hμ, mul_zero]

/-! ### The weighted exchange on one exterior -/

/-- The multiset `N` has a sub-multiset of total `x`. -/
def SubSum (N : Multiset ℕ) (x : ℕ) : Prop := ∃ N' ≤ N, N'.sum = x

lemma exists_split_of_coeff_mul {f g : Poly} {N : Multiset ℕ} (h : (f * g).coeff N ≠ 0) :
    ∃ m1 m2, m1 + m2 = N ∧ f.coeff m1 ≠ 0 ∧ g.coeff m2 ≠ 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul] at h
  unfold Finsupp.sum at h
  obtain ⟨m1, hm1, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨m2, hm2, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  beta_reduce at h2
  by_cases hs : m1 + m2 = N
  · rw [ite_eq_left hs] at h2
    exact ⟨m1, m2, hs, left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩
  · rw [ite_eq_right hs] at h2; exact absurd rfl h2

lemma subSum_of_coeff_mul {f g : Poly} {a : ℕ} (hf : ∀ M, f.coeff M ≠ 0 → M.sum = a)
    {N : Multiset ℕ} (h : (f * g).coeff N ≠ 0) : SubSum N a := by
  obtain ⟨m1, m2, hs, h1, _⟩ := exists_split_of_coeff_mul h
  exact ⟨m1, hs ▸ le_add_right le_rfl, hf m1 h1⟩

lemma sum_of_coeff_prefPoly (P : Finset ℕ) (a : ℕ) (M : Multiset ℕ)
    (h : (prefPoly P a).coeff M ≠ 0) : M.sum = a := by
  rw [prefPoly_eq_pfx] at h
  exact sum_of_coeff_pfx _ _ _ h

/-- The coefficient at `N` of a pair `[P, Q]` with first weight `x` vanishes unless `x` is a subset
sum of `N`. -/
lemma subSum_of_coeff_join (P Q : Finset ℕ) (x y : ℕ) (N : Multiset ℕ)
    (h : (prefPoly P x * prefPoly Q y).coeff N ≠ 0) : SubSum N x :=
  subSum_of_coeff_mul (fun M hM => sum_of_coeff_prefPoly P x M hM) h

/-- The weighted exchange at one exterior: if the weights `w, w'` of the first weights agree on the
subset sums of `N` and are constant on the components of `H_r` there, the weighted coefficients of
`[P, Q]` and `[Q, P]` agree. -/
theorem weighted_exchange (P Q : Finset ℕ) (r : ℕ) (N : Multiset ℕ) (w w' : ℕ → ℕ)
    (hconst : ∀ x y, SubSum N x → SubSum N y → x ≤ r → y ≤ r →
      Reach (births P Q r) r x y → w x = w y)
    (hagree : ∀ x, SubSum N x → x ≤ r → w x = w' x) :
    ∑ x ∈ range (r + 1), w x * (prefPoly P x * prefPoly Q (r - x)).coeff N =
      ∑ x ∈ range (r + 1), w' x * (prefPoly Q x * prefPoly P (r - x)).coeff N := by
  classical
  set fP : ℕ → ℕ := fun x => (prefPoly P x * prefPoly Q (r - x)).coeff N with hfP
  set fQ : ℕ → ℕ := fun x => (prefPoly Q x * prefPoly P (r - x)).coeff N with hfQ
  set T : Finset ℕ := (range (r + 1)).filter (fun x => SubSum N x) with hT
  have hP0 : ∀ x, x ∉ T → x ∈ range (r + 1) → fP x = 0 := by
    intro x hx hxr
    by_contra h
    exact hx (Finset.mem_filter.2 ⟨hxr, subSum_of_coeff_join P Q x _ N h⟩)
  have hQ0 : ∀ x, x ∉ T → x ∈ range (r + 1) → fQ x = 0 := by
    intro x hx hxr
    by_contra h
    exact hx (Finset.mem_filter.2 ⟨hxr, subSum_of_coeff_join Q P x _ N h⟩)
  have hLHS : ∑ x ∈ range (r + 1), w x * fP x = ∑ x ∈ T, w x * fP x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxT => ?_
    rw [hP0 x hxT hx, mul_zero]
  have hRHS : ∑ x ∈ range (r + 1), w' x * fQ x = ∑ x ∈ T, w x * fQ x := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun x => SubSum N x) (range (r + 1)))
      (fun x hx hxT => by rw [hQ0 x hxT hx, mul_zero])]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    rw [hagree x hx.2 (by have := Finset.mem_range.1 hx.1; omega)]
  change ∑ x ∈ range (r + 1), w x * fP x = ∑ x ∈ range (r + 1), w' x * fQ x
  rw [hLHS, hRHS]
  -- the level sets of `w` on `T`
  have hlev : ∀ k : ℕ, ∑ x ∈ T.filter (fun x => w x = k), fP x =
      ∑ x ∈ T.filter (fun x => w x = k), fQ x := by
    intro k
    set Sk : Finset ℕ := T.filter (fun x => w x = k) with hSk
    set cl : Finset ℕ := (range (r + 1)).filter
      (fun y => ∃ x ∈ Sk, Reach (births P Q r) r x y) with hcl
    have hclos : IsClosed (births P Q r) r cl := by
      refine ⟨Finset.filter_subset _ _, fun a ha b hb hab => ?_⟩
      rw [Finset.mem_filter] at ha ⊢
      obtain ⟨x, hx, hxa⟩ := ha.2
      exact ⟨Finset.mem_range.2 (by omega), x, hx, reach_trans hxa hab⟩
    have hex := exchange_births P Q r hclos
    have hco := congrArg (fun z => (z : Poly).coeff N) hex
    simp only [joinPoly, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hco
    have hSkcl : Sk ⊆ cl := by
      intro x hx
      rw [hSk, Finset.mem_filter] at hx
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx.1).1, x, Finset.mem_filter.2 hx,
        Relation.ReflTransGen.refl⟩
    have hP : ∑ y ∈ cl, fP y = ∑ x ∈ Sk, fP x := by
      symm
      refine Finset.sum_subset hSkcl fun y hy hySk => ?_
      by_cases hyT : y ∈ T
      · exfalso
        apply hySk
        obtain ⟨x, hx, hxy⟩ := (Finset.mem_filter.1 hy).2
        have hxT := (Finset.mem_filter.1 hx).1
        have hwx := (Finset.mem_filter.1 hx).2
        rw [Finset.mem_filter] at hyT
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 hyT, ?_⟩
        rw [← hwx]
        have hxr := Finset.mem_range.1 (Finset.mem_filter.1 hxT).1
        exact (hconst x y (Finset.mem_filter.1 hxT).2 hyT.2 (by omega)
          (by have := Finset.mem_range.1 hyT.1; omega) hxy).symm
      · exact hP0 y hyT (Finset.mem_filter.1 hy).1
    have hQ : ∑ y ∈ cl, fQ y = ∑ x ∈ Sk, fQ x := by
      symm
      refine Finset.sum_subset hSkcl fun y hy hySk => ?_
      by_cases hyT : y ∈ T
      · exfalso
        apply hySk
        obtain ⟨x, hx, hxy⟩ := (Finset.mem_filter.1 hy).2
        have hxT := (Finset.mem_filter.1 hx).1
        have hwx := (Finset.mem_filter.1 hx).2
        rw [Finset.mem_filter] at hyT
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 hyT, ?_⟩
        rw [← hwx]
        have hxr := Finset.mem_range.1 (Finset.mem_filter.1 hxT).1
        exact (hconst x y (Finset.mem_filter.1 hxT).2 hyT.2 (by omega)
          (by have := Finset.mem_range.1 hyT.1; omega) hxy).symm
      · exact hQ0 y hyT (Finset.mem_filter.1 hy).1
    rw [← hP, ← hQ]
    exact hco
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (g := w) (t := T.image w)
      (fun x hx => Finset.mem_image_of_mem w hx),
    ← Finset.sum_fiberwise_of_maps_to (s := T) (g := w) (t := T.image w)
      (f := fun x => w x * fQ x) (fun x hx => Finset.mem_image_of_mem w hx)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e1 : ∑ x ∈ T.filter (fun x => w x = k), w x * fP x =
      k * ∑ x ∈ T.filter (fun x => w x = k), fP x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  have e2 : ∑ x ∈ T.filter (fun x => w x = k), w x * fQ x =
      k * ∑ x ∈ T.filter (fun x => w x = k), fQ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [e1, e2, hlev k]

lemma coeff_mul_adiag (f g : Poly) (N : Multiset ℕ) :
    (f * g).coeff N = ∑ pr ∈ (Multiset.antidiagonal N).toFinset, f.coeff pr.1 * g.coeff pr.2 := by
  classical
  refine AddMonoidAlgebra.coeff_mul_antidiag f g N _ fun {p} => ?_
  rw [Multiset.mem_toFinset, Multiset.mem_antidiagonal]

lemma tail_coeff_congr {μ μ' : ℕ → Prop} {w w' k : ℕ} {N : Multiset ℕ} (h0 : μ w ↔ μ' w')
    (hbits : ∀ v, 1 ≤ v → v ≤ k → SubSum N v → (μ (w + v) ↔ μ' (w' + v))) :
    (tailPoly μ w k).coeff N = (tailPoly μ' w' k).coeff N := by
  classical
  unfold tailPoly
  by_cases hμ : μ w
  · rw [ite_eq_left hμ, ite_eq_left (h0.1 hμ)]
    exact coeff_pfx_congr _ _ k N fun v h1 h2 h3 => hbits v h1 h2 h3
  · rw [ite_eq_right hμ, ite_eq_right (fun h => hμ (h0.2 h))]

end SkewRibbonCuts
