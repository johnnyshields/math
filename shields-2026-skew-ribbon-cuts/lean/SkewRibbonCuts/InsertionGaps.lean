/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Prefix
import SkewRibbonCoarsenings.Seam
import SkewRibbonCoarsenings.Coordinates
import SkewRibbonCoarsenings.TriangleIdentity

/-!
# Gaps of refined coarsenings

Counting lemmas behind the collapse of an interval of off-grid parts (`lem:insertion`): the number
of consecutive pairs of an endpoint set is additive over a split at a shared point, invariant under
translation, and scales under multiplication by `d`; hence the gaps of a coarsening refined inside
one gap, the split of the gaps at a retained cut, and the cuts of a coarsening with rigid gaps `B`
lie off the grid.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-! ### Consecutive pairs -/

/-- Consecutive pairs split at a shared point. -/
lemma consecCount_split {E₁ E₂ : Finset ℕ} {a : ℕ} (ha1 : a ∈ E₁) (ha2 : a ∈ E₂)
    (h₁ : ∀ y ∈ E₁, y ≤ a) (h₂ : ∀ y ∈ E₂, a ≤ y) (j : ℕ) :
    consecCount (E₁ ∪ E₂) j = consecCount E₁ j + consecCount E₂ j := by
  classical
  have key : ∀ b, IsConsec (E₁ ∪ E₂) b j ↔ IsConsec E₁ b j ∨ IsConsec E₂ b j := by
    intro b
    constructor
    · rintro ⟨hj, hb, hbj, hno⟩
      rcases Finset.mem_union.1 hb with hb1 | hb2 <;> rcases Finset.mem_union.1 hbj with hbj1 | hbj2
      · exact Or.inl ⟨hj, hb1, hbj1, fun y hy => hno y (Finset.mem_union_left _ hy)⟩
      · have e1 := h₁ b hb1
        have e2 := h₂ _ hbj2
        by_cases hba : b = a
        · subst hba
          exact Or.inr ⟨hj, ha2, hbj2, fun y hy => hno y (Finset.mem_union_right _ hy)⟩
        by_cases hba' : b + j = a
        · rw [hba'] at hbj2
          exact Or.inl ⟨hj, hb1, hba' ▸ ha1, fun y hy => hno y (Finset.mem_union_left _ hy)⟩
        · exact absurd ⟨by omega, by omega⟩ (hno a (Finset.mem_union_left _ ha1))
      · have := h₂ b hb2
        have := h₁ _ hbj1
        omega
      · exact Or.inr ⟨hj, hb2, hbj2, fun y hy => hno y (Finset.mem_union_right _ hy)⟩
    · rintro (⟨hj, hb, hbj, hno⟩ | ⟨hj, hb, hbj, hno⟩)
      · refine ⟨hj, Finset.mem_union_left _ hb, Finset.mem_union_left _ hbj, fun y hy => ?_⟩
        rcases Finset.mem_union.1 hy with hy1 | hy2
        · exact hno y hy1
        · have := h₂ y hy2
          have := h₁ _ hbj
          omega
      · refine ⟨hj, Finset.mem_union_right _ hb, Finset.mem_union_right _ hbj, fun y hy => ?_⟩
        rcases Finset.mem_union.1 hy with hy1 | hy2
        · have := h₁ y hy1
          have := h₂ _ hb
          omega
        · exact hno y hy2
  unfold consecCount
  have hset : (E₁ ∪ E₂).filter (fun b => IsConsec (E₁ ∪ E₂) b j) =
      E₁.filter (fun b => IsConsec E₁ b j) ∪ E₂.filter (fun b => IsConsec E₂ b j) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_union, key]
    constructor
    · rintro ⟨-, h | h⟩
      · exact Or.inl ⟨h.2.1, h⟩
      · exact Or.inr ⟨h.2.1, h⟩
    · rintro (⟨h1, h⟩ | ⟨h2, h⟩)
      · exact ⟨Or.inl h1, Or.inl h⟩
      · exact ⟨Or.inr h2, Or.inr h⟩
  rw [hset, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  simp only [Finset.mem_filter] at hb1 hb2
  have e1 := h₁ _ hb1.2.2.2.1
  have e2 := h₂ _ hb2.2.2.1
  have e3 := h₁ _ hb1.2.2.1
  have e4 := h₂ _ hb2.2.2.1
  have := hb1.2.1
  omega

lemma isConsec_image_add (E : Finset ℕ) (c b j : ℕ) :
    IsConsec (E.image (c + ·)) (c + b) j ↔ IsConsec E b j := by
  unfold IsConsec
  have hm : ∀ x, c + x ∈ E.image (c + ·) ↔ x ∈ E := by
    intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have : y = x := by omega
      rwa [this] at hy
    · intro hx; exact ⟨x, hx, rfl⟩
  rw [hm, show c + b + j = c + (b + j) by ring, hm]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  constructor
  · intro h y hy
    have := h (c + y) (Finset.mem_image.2 ⟨y, hy, rfl⟩)
    omega
  · intro h y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    have := h z hz
    omega

/-- Translating the endpoint set does not change the consecutive pairs. -/
lemma consecCount_image_add (E : Finset ℕ) (c j : ℕ) :
    consecCount (E.image (c + ·)) j = consecCount E j := by
  classical
  unfold consecCount
  symm
  refine Finset.card_bij (fun b _ => c + b) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_image.2 ⟨b, hb.1, rfl⟩, (isConsec_image_add E c b j).2 hb.2⟩
  · intro b1 _ b2 _ h
    simpa using h
  · intro b' hb'
    rw [Finset.mem_filter] at hb'
    obtain ⟨hb1, hb2⟩ := hb'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb1
    exact ⟨b, Finset.mem_filter.2 ⟨hb, (isConsec_image_add E c b j).1 hb2⟩, rfl⟩

lemma isConsec_image_mul {d : ℕ} (hd : 0 < d) (E : Finset ℕ) (b j : ℕ) :
    IsConsec (E.image (d * ·)) (d * b) (d * j) ↔ IsConsec E b j := by
  unfold IsConsec
  have hm : ∀ x, d * x ∈ E.image (d * ·) ↔ x ∈ E := by
    intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have : y = x := Nat.eq_of_mul_eq_mul_left hd hxy
      rwa [this] at hy
    · intro hx; exact ⟨x, hx, rfl⟩
  rw [hm, show d * b + d * j = d * (b + j) by ring, hm]
  refine and_congr (by simp [hd]) (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  constructor
  · intro h y hy
    have := h (d * y) (Finset.mem_image.2 ⟨y, hy, rfl⟩)
    intro ⟨h1, h2⟩
    apply this
    exact ⟨Nat.mul_lt_mul_of_pos_left h1 hd, Nat.mul_lt_mul_of_pos_left h2 hd⟩
  · intro h y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    have := h z hz
    rintro ⟨h1, h2⟩
    apply this
    exact ⟨Nat.lt_of_mul_lt_mul_left h1, Nat.lt_of_mul_lt_mul_left h2⟩

/-- Scaling the endpoint set by `d` scales the distances. -/
lemma consecCount_image_mul {d : ℕ} (hd : 0 < d) (E : Finset ℕ) (j : ℕ) :
    consecCount (E.image (d * ·)) j = if d ∣ j then consecCount E (j / d) else 0 := by
  classical
  by_cases hdj : d ∣ j
  · obtain ⟨j', rfl⟩ := hdj
    rw [ite_eq_left (Dvd.intro j' rfl), Nat.mul_div_cancel_left _ hd]
    unfold consecCount
    symm
    refine Finset.card_bij (fun b _ => d * b) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_image.2 ⟨b, hb.1, rfl⟩, (isConsec_image_mul hd E b j').2 hb.2⟩
    · intro b1 _ b2 _ h
      exact Nat.eq_of_mul_eq_mul_left hd h
    · intro b' hb'
      rw [Finset.mem_filter] at hb'
      obtain ⟨hb1, hb2⟩ := hb'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb1
      exact ⟨b, Finset.mem_filter.2 ⟨hb, (isConsec_image_mul hd E b j').1 hb2⟩, rfl⟩
  · rw [ite_eq_right hdj]
    unfold consecCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro b hb ⟨-, -, hbj, -⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hbj
    apply hdj
    have : j = d * y - d * x := by omega
    rw [this, ← Nat.mul_sub]
    exact Dvd.intro _ rfl

/-! ### Gaps of a refined coarsening -/

lemma count_map_mul {d : ℕ} (hd : 0 < d) (X : Multiset ℕ) (j : ℕ) :
    (X.map (d * ·)).count j = if d ∣ j then X.count (j / d) else 0 := by
  by_cases hdj : d ∣ j
  · obtain ⟨j', rfl⟩ := hdj
    rw [ite_eq_left (Dvd.intro j' rfl), Nat.mul_div_cancel_left _ hd]
    exact Multiset.count_map_eq_count' (d * ·) X (fun x y h => Nat.eq_of_mul_eq_mul_left hd h) j'
  · rw [ite_eq_right hdj, Multiset.count_eq_zero, Multiset.mem_map]
    rintro ⟨x, -, rfl⟩
    exact hdj (Dvd.intro x rfl)

/-- Refining one gap `[a, a + ℓ]` of a coarsening `T'` of `n` by cuts `Tin` inside the scaled gap:
the gaps of the scaled coarsening are the scaled gaps of `T'` other than the gap `ℓ`, together with
the gaps of `Tin`. -/
lemma gaps_refine {d n : ℕ} (hd : 0 < d) {T' Tin : Finset ℕ} (hT' : IsCutSet n T') {a ℓ : ℕ}
    (hg : IsGap n T' a ℓ) (hTin : IsCutSet (d * ℓ) Tin) :
    gaps (d * n) (T'.image (d * ·) ∪ Tin.image (d * a + ·)) =
      ((gaps n T').erase ℓ).map (d * ·) + gaps (d * ℓ) Tin := by
  classical
  obtain ⟨hℓ, hga, hgb, hno⟩ := hg
  have hT'I : ∀ y ∈ T', 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.1 (hT' hy)
  have hn : 0 < n := by
    rcases hgb with h | h
    · omega
    · have := hT'I _ h; omega
  have hab : a + ℓ ≤ n := by
    rcases hgb with h | h
    · omega
    · have := hT'I _ h; omega
  have hTinI : ∀ i ∈ Tin, 0 < i ∧ i < d * ℓ := fun i hi => Finset.mem_Ioo.1 (hTin hi)
  set Tfull := T'.image (d * ·) ∪ Tin.image (d * a + ·) with hTfull
  have hFc : IsCutSet (d * n) Tfull := by
    intro x hx
    rw [hTfull, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rw [Finset.mem_Ioo]
    rcases hx with ⟨y, hy, rfl⟩ | ⟨i, hi, rfl⟩
    · have := hT'I y hy
      exact ⟨Nat.mul_pos hd this.1, Nat.mul_lt_mul_of_pos_left this.2 hd⟩
    · have := hTinI i hi
      have h1 : d * (a + ℓ) ≤ d * n := Nat.mul_le_mul_left _ hab
      rw [Nat.mul_add] at h1
      exact ⟨by omega, by omega⟩
  have hdn : 0 < d * n := Nat.mul_pos hd hn
  have hdℓ : 0 < d * ℓ := Nat.mul_pos hd hℓ
  -- the endpoint sets
  set E' := insert 0 (insert n T') with hE'
  set ELc := E'.filter (· ≤ a) with hELc
  set ERc := E'.filter (a + ℓ ≤ ·) with hERc
  set EM := insert 0 (insert (d * ℓ) Tin) with hEM
  have haE' : a ∈ E' := by
    rcases hga with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have habE' : a + ℓ ∈ E' := by
    rcases hgb with h | h
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hE'split : E' = ELc ∪ ERc := by
    ext y
    simp only [hELc, hERc, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hy
      have : y ≤ a ∨ a + ℓ ≤ y := by
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · left; omega
        rcases Finset.mem_insert.1 hy' with rfl | hy''
        · right; exact hab
        · have := hno y hy''
          omega
      rcases this with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (⟨hy, -⟩ | ⟨hy, -⟩) <;> exact hy
  have hcE' : ∀ j, consecCount E' j = consecCount ELc j + consecCount ERc j +
      if j = ℓ then 1 else 0 := by
    intro j
    have := consecCount_union (E₁ := ELc) (E₂ := ERc) (a := a) (e := a + ℓ) (by omega)
      (Finset.mem_filter.2 ⟨haE', le_rfl⟩) (Finset.mem_filter.2 ⟨habE', le_rfl⟩)
      (fun y hy => (Finset.mem_filter.1 hy).2) (fun y hy => (Finset.mem_filter.1 hy).2) j
    rw [← hE'split] at this
    rw [this, show a + ℓ - a = ℓ by omega]
  -- the endpoint set of the scaled coarsening
  have hEfull : insert 0 (insert (d * n) Tfull) =
      ELc.image (d * ·) ∪ (EM.image (d * a + ·) ∪ ERc.image (d * ·)) := by
    ext x
    simp only [hTfull, hEM, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, hELc, hERc, hE']
    constructor
    · rintro (rfl | rfl | ⟨y, hy, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨0, ⟨Or.inl rfl, by omega⟩, by simp⟩
      · exact Or.inr (Or.inr ⟨n, ⟨Or.inr (Or.inl rfl), hab⟩, rfl⟩)
      · by_cases hya : y ≤ a
        · exact Or.inl ⟨y, ⟨Or.inr (Or.inr hy), hya⟩, rfl⟩
        · have : a + ℓ ≤ y := by
            have := hno y hy
            omega
          exact Or.inr (Or.inr ⟨y, ⟨Or.inr (Or.inr hy), this⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨i, Or.inr (Or.inr hi), rfl⟩)
    · rintro (⟨y, ⟨hy, hya⟩, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨y, ⟨hy, hya⟩, rfl⟩)
      · rcases hy with rfl | rfl | hy
        · left; simp
        · omega
        · right; right; left; exact ⟨y, hy, rfl⟩
      · rcases hz with rfl | rfl | hz
        · rcases hga with h | h
          · rw [h]; left; simp
          · right; right; left; exact ⟨a, h, by simp⟩
        · have : d * a + d * ℓ = d * (a + ℓ) := by ring
          rw [this]
          rcases hgb with h | h
          · rw [h]; right; left; rfl
          · right; right; left; exact ⟨a + ℓ, h, rfl⟩
        · right; right; right; exact ⟨z, hz, rfl⟩
      · rcases hy with rfl | rfl | hy
        · omega
        · right; left; rfl
        · right; right; left; exact ⟨y, hy, rfl⟩
  have hELe : ∀ y ∈ ELc, y ≤ a := fun y hy => (Finset.mem_filter.1 hy).2
  have hERe : ∀ y ∈ ERc, a + ℓ ≤ y := fun y hy => (Finset.mem_filter.1 hy).2
  have haL : a ∈ ELc := Finset.mem_filter.2 ⟨haE', le_rfl⟩
  have habR : a + ℓ ∈ ERc := Finset.mem_filter.2 ⟨habE', le_rfl⟩
  have h0EM : 0 ∈ EM := Finset.mem_insert_self _ _
  have hℓEM : d * ℓ ∈ EM := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hEMle : ∀ z ∈ EM, z ≤ d * ℓ := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz'
    · omega
    rcases Finset.mem_insert.1 hz' with rfl | hz''
    · exact le_rfl
    · exact (hTinI z hz'').2.le
  have hP0 : d * a + d * ℓ = d * (a + ℓ) := by ring
  -- the split of the endpoint count
  have hs2 : ∀ j, consecCount (EM.image (d * a + ·) ∪ ERc.image (d * ·)) j =
      consecCount EM j + (if d ∣ j then consecCount ERc (j / d) else 0) := by
    intro j
    rw [consecCount_split (a := d * a + d * ℓ)
      (Finset.mem_image.2 ⟨d * ℓ, hℓEM, rfl⟩)
      (Finset.mem_image.2 ⟨a + ℓ, habR, by rw [hP0]⟩)
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        have := hEMle z hz
        omega)
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        rw [hP0]
        exact Nat.mul_le_mul_left _ (hERe z hz)),
      consecCount_image_add, consecCount_image_mul hd]
  have hs1 : ∀ j, consecCount (insert 0 (insert (d * n) Tfull)) j =
      (if d ∣ j then consecCount ELc (j / d) else 0) + consecCount EM j +
        (if d ∣ j then consecCount ERc (j / d) else 0) := by
    intro j
    rw [hEfull, consecCount_split (a := d * a)
      (Finset.mem_image.2 ⟨a, haL, rfl⟩)
      (Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, h0EM, by simp⟩))
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        exact Nat.mul_le_mul_left _ (hELe z hz))
      (fun y hy => by
        rcases Finset.mem_union.1 hy with hy | hy
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
          omega
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
          have := hERe z hz
          exact Nat.mul_le_mul_left _ (by omega)),
      hs2, consecCount_image_mul hd]
    ring
  refine Multiset.ext.2 fun j => ?_
  rw [Multiset.count_add, count_map_mul hd, count_gaps hdn hFc j, count_gaps hdℓ hTin j, hs1 j,
    ← hEM]
  by_cases hdj : d ∣ j
  · simp only [ite_eq_left hdj]
    by_cases hjl : j / d = ℓ
    · have hc := count_gaps hn hT' ℓ
      rw [← hE'] at hc
      rw [hjl, Multiset.count_erase_self, hc]
      have := hcE' ℓ
      simp only [ite_true] at this
      omega
    · have hc := count_gaps hn hT' (j / d)
      rw [← hE'] at hc
      rw [Multiset.count_erase_of_ne hjl, hc]
      have := hcE' (j / d)
      simp only [hjl, ite_false] at this
      omega
  · simp only [ite_eq_right hdj]
    omega

/-! ### Splitting at a retained cut -/

/-- The gaps of a coarsening split at a retained cut `x`. -/
lemma gaps_split_eq {m x : ℕ} {T : Finset ℕ} (hT : IsCutSet m T) (hx : x ∈ T) :
    IsCutSet x (T.filter (· < x)) ∧
      IsCutSet (m - x) ((T.filter (x < ·)).image (· - x)) ∧
      gaps m T = gaps x (T.filter (· < x)) + gaps (m - x) ((T.filter (x < ·)).image (· - x)) := by
  classical
  have hxI := Finset.mem_Ioo.1 (hT hx)
  set T1 := T.filter (· < x) with hT1
  set T2 := (T.filter (x < ·)).image (· - x) with hT2
  have h1 : ∀ y ∈ T1, y < x := fun y hy => (Finset.mem_filter.1 hy).2
  have h2 : ∀ y ∈ T2, 0 < y ∧ y < m - x := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hzT, hzx⟩ := Finset.mem_filter.1 hz
    have := Finset.mem_Ioo.1 (hT hzT)
    exact ⟨by omega, by omega⟩
  have hglue := gaps_glue x (m - x) T1 T2 h1 (by omega) h2
  have hTeq : T1 ∪ T2.image (x + ·) ∪ {x} = T := by
    ext y
    simp only [hT1, hT2, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · rintro ((⟨hy, -⟩ | ⟨z, ⟨w, ⟨hw, hwx⟩, rfl⟩, rfl⟩) | rfl)
      · exact hy
      · rw [show x + (w - x) = w by omega]; exact hw
      · exact hx
    · intro hy
      rcases lt_trichotomy y x with h | h | h
      · exact Or.inl (Or.inl ⟨hy, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨y - x, ⟨y, ⟨hy, h⟩, rfl⟩, by omega⟩)
  rw [show x + (m - x) = m by omega, hTeq] at hglue
  have hc1 : IsCutSet x T1 := fun y hy =>
    Finset.mem_Ioo.2 ⟨(Finset.mem_Ioo.1 (hT (Finset.mem_filter.1 hy).1)).1, h1 y hy⟩
  have hc2 : IsCutSet (m - x) T2 := fun y hy => Finset.mem_Ioo.2 (h2 y hy)
  exact ⟨hc1, hc2, hglue⟩

/-- The gaps of a coarsening split at a retained cut `x` into two nonempty parts of totals `x`
and `m - x`. -/
lemma gaps_split_at {m x : ℕ} {T : Finset ℕ} (hT : IsCutSet m T) (hx : x ∈ T) :
    ∃ C₁ C₂ : Multiset ℕ, gaps m T = C₁ + C₂ ∧ C₁.sum = x ∧ 0 < Multiset.card C₁ ∧
      0 < Multiset.card C₂ ∧ C₂.sum = m - x := by
  obtain ⟨hc1, hc2, hglue⟩ := gaps_split_eq hT hx
  refine ⟨_, _, hglue, sum_gaps hc1, ?_, ?_, sum_gaps hc2⟩
  · rw [card_gaps hc1]; omega
  · rw [card_gaps hc2]; omega

/-- If every gap of a coarsening is a multiple of `d`, so is every cut. -/
lemma dvd_of_gaps_dvd {m d : ℕ} {T : Finset ℕ} (hT : IsCutSet m T) (hg : ∀ p ∈ gaps m T, d ∣ p)
    {x : ℕ} (hx : x ∈ T) : d ∣ x := by
  obtain ⟨hc1, -, hglue⟩ := gaps_split_eq hT hx
  have := Multiset.dvd_sum (s := gaps x (T.filter (· < x))) (a := d) (fun p hp => hg p (by
    rw [hglue]; exact Multiset.mem_add.2 (Or.inl hp)))
  rwa [sum_gaps hc1] at this

/-- With the proper sub-multisets of `B` off the grid, every cut of a coarsening with gaps `B` is
off the grid. -/
lemma offgrid_of_gaps {d m : ℕ} {B : Multiset ℕ}
    (hBo : ∀ N' : Multiset ℕ, N' ≤ B → N' ≠ 0 → N' ≠ B → ¬ d ∣ N'.sum) {T : Finset ℕ}
    (hT : IsCutSet m T) (hg : gaps m T = B) {x : ℕ} (hx : x ∈ T) : ¬ d ∣ x := by
  obtain ⟨C₁, C₂, hC, hs1, hc1, hc2, -⟩ := gaps_split_at hT hx
  rw [hg] at hC
  have hle : C₁ ≤ B := by rw [hC]; exact Multiset.le_add_right _ _
  have hne0 : C₁ ≠ 0 := by
    intro h; rw [h] at hc1; simp at hc1
  have hneB : C₁ ≠ B := by
    intro h
    rw [h] at hC
    have : C₂ = 0 := by
      have h' : B + 0 = B + C₂ := by rw [add_zero]; exact hC
      exact (add_left_cancel h').symm
    rw [this] at hc2; simp at hc2
  have := hBo C₁ hle hne0 hneB
  rwa [hs1] at this

/-- Two cut sets of weight `m` agreeing off the grid have the same number of coarsenings with gaps
`B`, when `B` has all proper sub-multisets off the grid. -/
lemma mult_congr_offgrid {d m : ℕ} {S S' : Finset ℕ} {B : Multiset ℕ}
    (hBo : ∀ N' : Multiset ℕ, N' ≤ B → N' ≠ 0 → N' ≠ B → ¬ d ∣ N'.sum)
    (hS : IsCutSet m S) (hS' : IsCutSet m S')
    (hag : ∀ i, 0 < i → i < m → ¬ d ∣ i → (i ∈ S ↔ i ∈ S')) : mult m S B = mult m S' B := by
  classical
  unfold mult
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hTS, hg⟩
    have hT : IsCutSet m T := fun x hx => hS (hTS hx)
    refine ⟨fun x hx => ?_, hg⟩
    have hx' := Finset.mem_Ioo.1 (hT hx)
    exact (hag x hx'.1 hx'.2 (offgrid_of_gaps hBo hT hg hx)).1 (hTS hx)
  · rintro ⟨hTS, hg⟩
    have hT : IsCutSet m T := fun x hx => hS' (hTS hx)
    refine ⟨fun x hx => ?_, hg⟩
    have hx' := Finset.mem_Ioo.1 (hT hx)
    exact (hag x hx'.1 hx'.2 (offgrid_of_gaps hBo hT hg hx)).2 (hTS hx)

/-- A grid cut cannot have off-grid cuts on both sides in a coarsening with gaps `d M ⊔ B`, `B`
rigid with off-grid parts. -/
lemma grid_one_side {d m : ℕ} {M B : Multiset ℕ} (hBoff : ∀ p ∈ B, ¬ d ∣ p)
    (hBo : ∀ N' : Multiset ℕ, N' ≤ B → N' ≠ 0 → N' ≠ B → ¬ d ∣ N'.sum) {T : Finset ℕ}
    (hT : IsCutSet m T) (hg : gaps m T = M.map (d * ·) + B) {g x y : ℕ} (hgT : g ∈ T)
    (hdg : d ∣ g) (hx : x ∈ T) (hxg : x < g) (hxd : ¬ d ∣ x) (hy : y ∈ T) (hgy : g < y)
    (hyd : ¬ d ∣ y) : False := by
  classical
  obtain ⟨hc1, hc2, hglue⟩ := gaps_split_eq hT hgT
  set C₁ := gaps g (T.filter (· < g)) with hC₁
  set C₂ := gaps (m - g) ((T.filter (g < ·)).image (· - g)) with hC₂
  have hx1 : x ∈ T.filter (· < g) := Finset.mem_filter.2 ⟨hx, hxg⟩
  have hy2 : y - g ∈ (T.filter (g < ·)).image (· - g) :=
    Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, hgy⟩, rfl⟩
  have hp1 : ∃ p ∈ C₁, ¬ d ∣ p := by
    by_contra hcon
    push Not at hcon
    exact hxd (dvd_of_gaps_dvd hc1 hcon hx1)
  have hp2 : ∃ p ∈ C₂, ¬ d ∣ p := by
    by_contra hcon
    push Not at hcon
    have := dvd_of_gaps_dvd hc2 hcon hy2
    apply hyd
    have h3 : y = (y - g) + g := by omega
    rw [h3]
    exact Nat.dvd_add this hdg
  obtain ⟨p1, hp1C, hp1d⟩ := hp1
  obtain ⟨p2, hp2C, hp2d⟩ := hp2
  set B₁ := C₁.filter (fun p => ¬ d ∣ p) with hB₁
  set B₂ := C₂.filter (fun p => ¬ d ∣ p) with hB₂
  have hfilt : (M.map (d * ·) + B).filter (fun p => ¬ d ∣ p) = B := by
    rw [Multiset.filter_add]
    have h1 : (M.map (d * ·)).filter (fun p => ¬ d ∣ p) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro p hp
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hp
      simp
    have h2 : B.filter (fun p => ¬ d ∣ p) = B := Multiset.filter_eq_self.2 hBoff
    rw [h1, h2, zero_add]
  have hsum : B₁ + B₂ = B := by
    rw [hB₁, hB₂, ← Multiset.filter_add, ← hglue, hg, hfilt]
  have hle : B₁ ≤ B := by rw [← hsum]; exact Multiset.le_add_right _ _
  have hne0 : B₁ ≠ 0 := by
    intro h0
    have : p1 ∈ B₁ := Multiset.mem_filter.2 ⟨hp1C, hp1d⟩
    rw [h0] at this; simp at this
  have hneB : B₁ ≠ B := by
    intro h
    rw [h] at hsum
    have : B₂ = 0 := by
      have h' : B + 0 = B + B₂ := by rw [add_zero]; exact hsum.symm
      exact (add_left_cancel h').symm
    have hm2 : p2 ∈ B₂ := Multiset.mem_filter.2 ⟨hp2C, hp2d⟩
    rw [this] at hm2; simp at hm2
  apply hBo B₁ hle hne0 hneB
  -- the grid parts of `C₁` and the total `g`
  have hCs : C₁.sum = g := sum_gaps hc1
  have hsplit : C₁.sum = (C₁.filter (fun p => d ∣ p)).sum + B₁.sum := by
    rw [hB₁, ← Multiset.sum_add, Multiset.filter_add_not]
  have hdg1 : d ∣ (C₁.filter (fun p => d ∣ p)).sum :=
    Multiset.dvd_sum fun p hp => (Multiset.mem_filter.1 hp).2
  rw [hCs] at hsplit
  have : d ∣ (C₁.filter (fun p => d ∣ p)).sum + B₁.sum := by rw [← hsplit]; exact hdg
  exact (Nat.dvd_add_right hdg1).1 this

/-! ### Multisets -/

/-- Splitting `d M ⊔ B` as `d M' ⊔ X`, with `B` off the grid. -/
lemma split_multiset {d : ℕ} (hd : 0 < d) {M M' B X : Multiset ℕ} (hBoff : ∀ p ∈ B, ¬ d ∣ p)
    (h : M'.map (d * ·) + X = M.map (d * ·) + B) : M' ≤ M ∧ X = (M - M').map (d * ·) + B := by
  have hle : M' ≤ M := by
    rw [Multiset.le_iff_count]
    intro w
    have := congrArg (Multiset.count (d * w)) h
    rw [Multiset.count_add, Multiset.count_add,
      Multiset.count_map_eq_count' (d * ·) M' (fun x y h => Nat.eq_of_mul_eq_mul_left hd h),
      Multiset.count_map_eq_count' (d * ·) M (fun x y h => Nat.eq_of_mul_eq_mul_left hd h),
      Multiset.count_eq_zero.2 (fun hh => hBoff _ hh (Dvd.intro w rfl))] at this
    omega
  refine ⟨hle, ?_⟩
  obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.1 hle
  have hMC : M - M' = C := by rw [hC]; exact add_tsub_cancel_left _ _
  rw [hMC]
  rw [hC, Multiset.map_add, add_assoc] at h
  exact add_left_cancel h

/-! ### Gaps of a coarsening -/

lemma mem_gaps_of_isGap {n : ℕ} {T : Finset ℕ} (hT : IsCutSet n T) {a ℓ : ℕ} (hg : IsGap n T a ℓ) :
    ℓ ∈ gaps n T := by
  classical
  have hn : 0 < n := by
    obtain ⟨hℓ, -, hgb, -⟩ := hg
    rcases hgb with h | h
    · omega
    · have := Finset.mem_Ioo.1 (hT h); omega
  rw [← Multiset.count_pos, count_gaps hn hT]
  have := (isGap_iff_isConsec hT a ℓ).1 hg
  unfold consecCount
  apply Finset.card_pos.2
  exact ⟨a, Finset.mem_filter.2 ⟨this.2.1, this⟩⟩

/-- The length of a gap starting at `a` is determined. -/
lemma isGap_len_unique {n : ℕ} {T : Finset ℕ} (hT : IsCutSet n T) {a l₁ l₂ : ℕ}
    (h1 : IsGap n T a l₁) (h2 : IsGap n T a l₂) : l₁ = l₂ := by
  have key : ∀ {l₁ l₂ : ℕ}, IsGap n T a l₁ → IsGap n T a l₂ → l₁ < l₂ → False := by
    intro l₁ l₂ h1 h2 hlt
    obtain ⟨hl1, -, hb1, -⟩ := h1
    obtain ⟨hl2, -, hb2, hno2⟩ := h2
    have hb2' : a + l₂ ≤ n := by
      rcases hb2 with h | h
      · omega
      · have := Finset.mem_Ioo.1 (hT h); omega
    have hmem : a + l₁ ∈ T := by
      rcases hb1 with h | h
      · omega
      · exact h
    exact hno2 _ hmem ⟨by omega, by omega⟩
  rcases lt_trichotomy l₁ l₂ with h | h | h
  · exact (key h1 h2 h).elim
  · exact h
  · exact (key h2 h1 h).elim

/-- Two gaps of `T` cannot overlap: the later start is a cut inside the earlier gap. -/
lemma isGap_start_false {n : ℕ} {T : Finset ℕ} {a₁ a₂ l₁ l₂ : ℕ} (h1 : IsGap n T a₁ l₁)
    (h2 : IsGap n T a₂ l₂) (hlt : a₁ < a₂) (hin : a₂ < a₁ + l₁) : False := by
  obtain ⟨-, -, -, hno1⟩ := h1
  obtain ⟨-, hga2, -, -⟩ := h2
  rcases hga2 with h | h
  · omega
  · exact hno1 _ h ⟨hlt, hin⟩

end SkewRibbonCuts
