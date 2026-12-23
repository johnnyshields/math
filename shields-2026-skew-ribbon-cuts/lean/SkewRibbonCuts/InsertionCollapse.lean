/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.InsertionDefs
import SkewRibbonCuts.InsertionGaps

/-!
# Collapse of the interval of off-grid parts

Formalizes `shields-2026-skew-ribbon-cuts.tex`, the proof of `lem:insertion`: in a full order take
the interval from the first through the last off-grid part, and collapse it to a distinguished
occurrence in a sampled context.

`windowCuts d F a ℓ` is the cut set of the window of the sampled gap of length `ℓ` starting at `a`:
the off-grid bits of `F` on `(d a, d (a + ℓ))`.  `collapse_count` expresses the number of
coarsenings of `F` with gaps `d M ⊔ B` (`B` with all nonempty proper sub-multisets off the grid, at
least two parts) as a sum over the sub-multisets `M'` of `M` and the starts `a` of the sampled
marked coarsenings with exterior `M'`, weighted by the number of orders of `B ⊔ d (M - M')` in the
window.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- The cut set of the window at `a` of length `ℓ`: the off-grid bits of `F` on `(d a, d (a + ℓ))`,
indexed by the relative position. -/
def windowCuts (d : ℕ) (F : Finset ℕ) (a ℓ : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (d * ℓ)).filter fun i => ¬ d ∣ i ∧ d * a + i ∈ F

lemma windowCuts_isCutSet (d : ℕ) (F : Finset ℕ) (a ℓ : ℕ) :
    IsCutSet (d * ℓ) (windowCuts d F a ℓ) :=
  fun _ hx => (Finset.mem_filter.1 hx).1

lemma mem_sampleCuts {d n : ℕ} {F : Finset ℕ} {y : ℕ} :
    y ∈ sampleCuts d n F ↔ (0 < y ∧ y < n) ∧ d * y ∈ F := by
  simp [sampleCuts]

/-- Scaling a coarsening by `d` scales its gaps. -/
lemma gaps_scale {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {T' : Finset ℕ} (hT' : IsCutSet n T') :
    gaps (d * n) (T'.image (d * ·)) = (gaps n T').map (d * ·) := by
  classical
  have hc : IsCutSet (d * n) (T'.image (d * ·)) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_Ioo.1 (hT' hy)
    exact Finset.mem_Ioo.2 ⟨Nat.mul_pos hd this.1, Nat.mul_lt_mul_of_pos_left this.2 hd⟩
  refine Multiset.ext.2 fun j => ?_
  rw [count_gaps (Nat.mul_pos hd hn) hc, count_map_mul hd, count_gaps hn hT']
  have : insert 0 (insert (d * n) (T'.image (d * ·))) = (insert 0 (insert n T')).image (d * ·) := by
    simp [Finset.image_insert]
  rw [this, consecCount_image_mul hd]

/-- A coarsening all of whose parts are multiples of `d` has all its cuts on the grid:
`mult (d n) F (d Λ) = mult n P Λ` for the sample `P` of `F`. -/
theorem mult_grid {d n : ℕ} {F : Finset ℕ} (hd : 0 < d) (hF : IsCutSet (d * n) F)
    (Λ : Multiset ℕ) (hΛ : ∀ x ∈ Λ, 0 < x) :
    mult (d * n) F (Λ.map (d * ·)) = mult n (sampleCuts d n F) Λ := by
  classical
  by_cases hn : n = 0
  · subst hn
    have hF0 : F = ∅ := Finset.subset_empty.1 (fun x hx => by
      have := Finset.mem_Ioo.1 (hF hx); omega)
    subst hF0
    have key : ∀ lam : Multiset ℕ, (∀ x ∈ lam, 0 < x) → mult 0 (∅ : Finset ℕ) lam = 0 := by
      intro lam hlam
      unfold mult
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T hT
      rw [Finset.powerset_empty, Finset.mem_singleton] at hT
      subst hT
      rw [gaps_empty]
      intro h
      have : 0 ∈ lam := h ▸ (by simp)
      exact absurd (hlam 0 this) (lt_irrefl 0)
    have hs : sampleCuts d 0 (∅ : Finset ℕ) = ∅ := by simp [sampleCuts]
    rw [hs, Nat.mul_zero, key _ hΛ, key _ (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      exact Nat.mul_pos hd (hΛ z hz))]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  unfold mult
  symm
  refine Finset.card_bij (fun T' _ => T'.image (d * ·)) ?_ ?_ ?_
  · intro T' hT'
    rw [Finset.mem_filter, Finset.mem_powerset] at hT' ⊢
    obtain ⟨hTP, hg⟩ := hT'
    have hcut : IsCutSet n T' := fun y hy => sampleCuts_isCutSet d n F (hTP hy)
    refine ⟨?_, by rw [gaps_scale hd hn' hcut, hg]⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (mem_sampleCuts.1 (hTP hy)).2
  · intro T1 _ T2 _ h
    exact Finset.image_injective (fun x y h => Nat.eq_of_mul_eq_mul_left hd h) h
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTF, hg⟩ := hT
    have hTc : IsCutSet (d * n) T := fun x hx => hF (hTF hx)
    have hdvd : ∀ x ∈ T, d ∣ x := by
      intro x hx
      refine dvd_of_gaps_dvd hTc (fun p hp => ?_) hx
      rw [hg] at hp
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hp
      exact Dvd.intro z rfl
    set T' := T.image (· / d) with hT'
    have hback : T'.image (d * ·) = T := by
      ext x
      simp only [hT', Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        have := Nat.mul_div_cancel' (hdvd z hz)
        rw [this]; exact hz
      · intro hx
        exact ⟨x / d, ⟨x, hx, rfl⟩, Nat.mul_div_cancel' (hdvd x hx)⟩
    have hT'P : T' ⊆ sampleCuts d n F := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hxI := Finset.mem_Ioo.1 (hTc hx)
      have hdx := Nat.mul_div_cancel' (hdvd x hx)
      refine mem_sampleCuts.2 ⟨⟨?_, ?_⟩, by rw [hdx]; exact hTF hx⟩
      · apply Nat.pos_of_ne_zero
        intro h0
        rw [h0, Nat.mul_zero] at hdx
        omega
      · apply Nat.lt_of_mul_lt_mul_left (a := d)
        rw [hdx]; exact hxI.2
    have hcut : IsCutSet n T' := fun y hy => sampleCuts_isCutSet d n F (hT'P hy)
    refine ⟨T', Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT'P, ?_⟩, hback⟩
    have := gaps_scale hd hn' hcut
    rw [hback, hg] at this
    exact (Multiset.map_injective (fun x y h => Nat.eq_of_mul_eq_mul_left hd h) this).symm

/-! ### The data of a collapse -/

/-- The sampled marked coarsening `T'` of the sample of `F`, with the marked gap `[a, a + ℓ]`,
`ℓ = n - M'.sum`, and exterior `M' ≤ M`, together with the coarsening `Tin` of the window with gaps
`d (M - M') ⊔ B`. -/
def CollapseData (d n : ℕ) (F : Finset ℕ) (M B M' : Multiset ℕ) (a : ℕ) (T' Tin : Finset ℕ) :
    Prop :=
  M' ≤ M ∧ a ≤ M'.sum ∧ T' ⊆ sampleCuts d n F ∧ IsGap n T' a (n - M'.sum) ∧
    (gaps n T').erase (n - M'.sum) = M' ∧ Tin ⊆ windowCuts d F a (n - M'.sum) ∧
    gaps (d * (n - M'.sum)) Tin = (M - M').map (d * ·) + B

/-- The coarsening of `F` assembled from the data of a collapse. -/
def assemble (d : ℕ) (a : ℕ) (T' Tin : Finset ℕ) : Finset ℕ :=
  T'.image (d * ·) ∪ Tin.image (d * a + ·)

lemma assemble_subset {d n : ℕ} {F : Finset ℕ} {M B M' : Multiset ℕ} {a : ℕ} {T' Tin : Finset ℕ}
    (h : CollapseData d n F M B M' a T' Tin) : assemble d a T' Tin ⊆ F := by
  obtain ⟨-, -, hT'P, -, -, hTinW, -⟩ := h
  intro x hx
  rw [assemble, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨i, hi, rfl⟩
  · exact (mem_sampleCuts.1 (hT'P hy)).2
  · exact (Finset.mem_filter.1 (hTinW hi)).2.2

lemma assemble_gaps {d n : ℕ} (hd : 0 < d) {F : Finset ℕ} {M B M' : Multiset ℕ} {a : ℕ}
    {T' Tin : Finset ℕ} (h : CollapseData d n F M B M' a T' Tin) :
    gaps (d * n) (assemble d a T' Tin) = M.map (d * ·) + B := by
  obtain ⟨hMM, haM, hT'P, hgap, herase, hTinW, hgTin⟩ := h
  have hT'c : IsCutSet n T' := fun y hy => sampleCuts_isCutSet d n F (hT'P hy)
  have hTinc : IsCutSet (d * (n - M'.sum)) Tin := fun i hi => windowCuts_isCutSet d F a _ (hTinW hi)
  rw [assemble, gaps_refine hd hT'c hgap hTinc, herase, hgTin, ← add_assoc, ← Multiset.map_add,
    add_tsub_cancel_of_le hMM]

/-- Off-grid cuts of the assembled coarsening come from the window. -/
lemma assemble_offgrid {d a : ℕ} {T' Tin : Finset ℕ} {z : ℕ}
    (hz : z ∈ assemble d a T' Tin) (hnd : ¬ d ∣ z) : ∃ i ∈ Tin, z = d * a + i := by
  rw [assemble, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hz
  rcases hz with ⟨y, -, rfl⟩ | ⟨i, hi, rfl⟩
  · exact absurd (Dvd.intro y rfl) hnd
  · exact ⟨i, hi, rfl⟩

lemma assemble_grid {d : ℕ} {a : ℕ} {T' Tin : Finset ℕ} (hTin : ∀ i ∈ Tin, ¬ d ∣ i) {z : ℕ}
    (hz : z ∈ assemble d a T' Tin) (hd : d ∣ z) : ∃ y ∈ T', z = d * y := by
  rw [assemble, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hz
  rcases hz with ⟨y, hy, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨y, hy, rfl⟩
  · exfalso
    exact hTin i hi ((Nat.dvd_add_right (Dvd.intro a rfl)).1 hd)

/-- The assembly is injective on the data of a collapse. -/
lemma assemble_inj {d n : ℕ} (hd : 0 < d) {F : Finset ℕ} {M B : Multiset ℕ}
    (hB2 : 2 ≤ Multiset.card B) {M₁ M₂ : Multiset ℕ} {a₁ a₂ : ℕ} {T₁ T₂ Tin₁ Tin₂ : Finset ℕ}
    (h₁ : CollapseData d n F M B M₁ a₁ T₁ Tin₁) (h₂ : CollapseData d n F M B M₂ a₂ T₂ Tin₂)
    (h : assemble d a₁ T₁ Tin₁ = assemble d a₂ T₂ Tin₂) :
    M₁ = M₂ ∧ a₁ = a₂ ∧ T₁ = T₂ ∧ Tin₁ = Tin₂ := by
  classical
  have hoff : ∀ {M' a T' Tin}, CollapseData d n F M B M' a T' Tin → ∀ i ∈ Tin, ¬ d ∣ i ∧ 0 < i ∧
      i < d * (n - M'.sum) := by
    intro M' a T' Tin hc i hi
    obtain ⟨-, -, -, -, -, hTinW, -⟩ := hc
    have := Finset.mem_filter.1 (hTinW hi)
    exact ⟨this.2.1, (Finset.mem_Ioo.1 this.1).1, (Finset.mem_Ioo.1 this.1).2⟩
  have hne : ∀ {M' a T' Tin}, CollapseData d n F M B M' a T' Tin → Tin.Nonempty := by
    intro M' a T' Tin hc
    have hg := hc.2.2.2.2.2.2
    have hTinc : IsCutSet (d * (n - M'.sum)) Tin := fun i hi =>
      windowCuts_isCutSet d F a _ (hc.2.2.2.2.2.1 hi)
    have := card_gaps (fun i hi => hTinc hi : Tin ⊆ Finset.Ioo 0 (d * (n - M'.sum)))
    rw [hg, Multiset.card_add] at this
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at this
    simp at this
    omega
  have hTin1 := hoff h₁
  have hTin2 := hoff h₂
  -- the grid cuts
  have hT : T₁ = T₂ := by
    apply Finset.image_injective (fun x y h => Nat.eq_of_mul_eq_mul_left hd h)
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have hmem : d * y ∈ assemble d a₂ T₂ Tin₂ := by
        rw [← h]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨y, hy, rfl⟩)
      obtain ⟨y', hy', hyy⟩ := assemble_grid (fun i hi => (hTin2 i hi).1) hmem (Dvd.intro y rfl)
      have : y = y' := Nat.eq_of_mul_eq_mul_left hd hyy
      rw [this]
      exact Finset.mem_image.2 ⟨y', hy', rfl⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have hmem : d * y ∈ assemble d a₁ T₁ Tin₁ := by
        rw [h]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨y, hy, rfl⟩)
      obtain ⟨y', hy', hyy⟩ := assemble_grid (fun i hi => (hTin1 i hi).1) hmem (Dvd.intro y rfl)
      have : y = y' := Nat.eq_of_mul_eq_mul_left hd hyy
      rw [this]
      exact Finset.mem_image.2 ⟨y', hy', rfl⟩
  subst hT
  -- the start of the marked gap
  obtain ⟨i₁, hi₁⟩ := hne h₁
  have hz₁ : d * a₁ + i₁ ∈ assemble d a₂ T₁ Tin₂ := by
    rw [← h]; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i₁, hi₁, rfl⟩)
  have hnd₁ : ¬ d ∣ d * a₁ + i₁ := fun hh =>
    (hTin1 i₁ hi₁).1 ((Nat.dvd_add_right (Dvd.intro a₁ rfl)).1 hh)
  obtain ⟨i₂, hi₂, hz₂⟩ := assemble_offgrid hz₁ hnd₁
  have hb₁ := hTin1 i₁ hi₁
  have hb₂ := hTin2 i₂ hi₂
  have ha : a₁ = a₂ := by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · -- `a₁ < a₂`
      have : a₂ < a₁ + (n - M₁.sum) := by
        have e1 : d * a₂ < d * (a₁ + (n - M₁.sum)) := by
          rw [Nat.mul_add]; omega
        exact Nat.lt_of_mul_lt_mul_left e1
      exact isGap_start_false h₁.2.2.2.1 h₂.2.2.2.1 hlt this
    · have : a₁ < a₂ + (n - M₂.sum) := by
        have e1 : d * a₁ < d * (a₂ + (n - M₂.sum)) := by
          rw [Nat.mul_add]; omega
        exact Nat.lt_of_mul_lt_mul_left e1
      exact isGap_start_false h₂.2.2.2.1 h₁.2.2.2.1 hlt this
  subst ha
  -- the window cuts
  have hTin : Tin₁ = Tin₂ := by
    ext i
    constructor
    · intro hi
      have hz : d * a₁ + i ∈ assemble d a₁ T₁ Tin₂ := by
        rw [← h]; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, hi, rfl⟩)
      have hnd : ¬ d ∣ d * a₁ + i := fun hh =>
        (hTin1 i hi).1 ((Nat.dvd_add_right (Dvd.intro a₁ rfl)).1 hh)
      obtain ⟨i', hi', hh⟩ := assemble_offgrid hz hnd
      have : i = i' := by omega
      rw [this]; exact hi'
    · intro hi
      have hz : d * a₁ + i ∈ assemble d a₁ T₁ Tin₁ := by
        rw [h]; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, hi, rfl⟩)
      have hnd : ¬ d ∣ d * a₁ + i := fun hh =>
        (hTin2 i hi).1 ((Nat.dvd_add_right (Dvd.intro a₁ rfl)).1 hh)
      obtain ⟨i', hi', hh⟩ := assemble_offgrid hz hnd
      have : i = i' := by omega
      rw [this]; exact hi'
  -- the exterior
  have hT'c : IsCutSet n T₁ := fun y hy => sampleCuts_isCutSet d n F (h₁.2.2.1 hy)
  have hℓ : n - M₁.sum = n - M₂.sum := isGap_len_unique hT'c h₁.2.2.2.1 h₂.2.2.2.1
  have hMM : M₁ = M₂ := by
    rw [← h₁.2.2.2.2.1, ← h₂.2.2.2.2.1, hℓ]
  exact ⟨hMM, rfl, rfl, hTin⟩

/-- Every coarsening of `F` with gaps `d M ⊔ B`, `B` rigid, decodes into the data of a collapse. -/
lemma decode {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {F : Finset ℕ} (hF : IsCutSet (d * n) F)
    {M B : Multiset ℕ} (hBoff : ∀ p ∈ B, ¬ d ∣ p) (hB2 : 2 ≤ Multiset.card B)
    (hBo : ∀ N' : Multiset ℕ, N' ≤ B → N' ≠ 0 → N' ≠ B → ¬ d ∣ N'.sum) {T : Finset ℕ}
    (hTF : T ⊆ F) (hg : gaps (d * n) T = M.map (d * ·) + B) :
    ∃ (M' : Multiset ℕ) (a : ℕ) (T' Tin : Finset ℕ), CollapseData d n F M B M' a T' Tin ∧
      assemble d a T' Tin = T := by
  classical
  have hTc : IsCutSet (d * n) T := fun x hx => hF (hTF hx)
  have hdn : 0 < d * n := Nat.mul_pos hd hn
  -- an off-grid cut exists
  have hTo : ∃ z ∈ T, ¬ d ∣ z := by
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card B)
    have hbg : b ∈ gaps (d * n) T := by rw [hg]; exact Multiset.mem_add.2 (Or.inr hb)
    have hcnt : 0 < (gaps (d * n) T).count b := Multiset.count_pos.2 hbg
    rw [count_gaps hdn hTc] at hcnt
    unfold consecCount at hcnt
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hcnt
    obtain ⟨-, hcons⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hx1, hx2, -⟩ := hcons
    by_cases hdx : d ∣ x
    · have hnd : ¬ d ∣ x + b := fun h => hBoff b hb ((Nat.dvd_add_right hdx).1 h)
      rcases Finset.mem_insert.1 hx2 with h0 | h1
      · have : 0 < b := Nat.pos_of_ne_zero (fun h0' => hBoff b hb (by rw [h0']; exact dvd_zero d))
        omega
      rcases Finset.mem_insert.1 h1 with hN | hT
      · exact absurd (hN ▸ Dvd.intro n rfl) hnd
      · exact ⟨x + b, hT, hnd⟩
    · rcases Finset.mem_insert.1 hx1 with h0 | h1
      · exact absurd (h0 ▸ dvd_zero d) hdx
      rcases Finset.mem_insert.1 h1 with hN | hT
      · exact absurd (hN ▸ Dvd.intro n rfl) hdx
      · exact ⟨x, hT, hdx⟩
  set To := T.filter (fun z => ¬ d ∣ z) with hToD
  have hToN : To.Nonempty := by
    obtain ⟨z, hz, hnd⟩ := hTo
    exact ⟨z, Finset.mem_filter.2 ⟨hz, hnd⟩⟩
  obtain ⟨e1, he1, hmin⟩ := Finset.exists_min_image To id hToN
  obtain ⟨e2, he2, hmax⟩ := Finset.exists_max_image To id hToN
  obtain ⟨he1T, he1d⟩ := Finset.mem_filter.1 he1
  obtain ⟨he2T, he2d⟩ := Finset.mem_filter.1 he2
  have he1I := Finset.mem_Ioo.1 (hTc he1T)
  have he2I := Finset.mem_Ioo.1 (hTc he2T)
  have he12 : e1 ≤ e2 := hmin e2 he2
  -- the sampled coarsening
  set T' := (T.filter (fun x => d ∣ x)).image (· / d) with hT'
  have hmemT' : ∀ y, y ∈ T' ↔ d * y ∈ T := by
    intro y
    simp only [hT', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hdx⟩, rfl⟩
      rw [Nat.mul_div_cancel' hdx]; exact hx
    · intro h
      exact ⟨d * y, ⟨h, Dvd.intro y rfl⟩, Nat.mul_div_cancel_left y hd⟩
  have hT'I : ∀ y ∈ T', 0 < y ∧ y < n := by
    intro y hy
    have h := Finset.mem_Ioo.1 (hTc ((hmemT' y).1 hy))
    exact ⟨Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at h; omega),
      Nat.lt_of_mul_lt_mul_left (a := d) h.2⟩
  have hT'P : T' ⊆ sampleCuts d n F := fun y hy =>
    mem_sampleCuts.2 ⟨hT'I y hy, hTF ((hmemT' y).1 hy)⟩
  have hT'c : IsCutSet n T' := fun y hy => Finset.mem_Ioo.2 (hT'I y hy)
  -- the marked gap
  have hnonL : ((insert 0 T').filter (fun y => d * y < e1)).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, by simpa using he1I.1⟩⟩
  obtain ⟨a, haS, hamax⟩ := Finset.exists_max_image _ id hnonL
  obtain ⟨haI, hae1⟩ := Finset.mem_filter.1 haS
  have hnonR : ((insert n T').filter (fun y => e2 < d * y)).Nonempty :=
    ⟨n, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, he2I.2⟩⟩
  obtain ⟨b, hbS, hbmin⟩ := Finset.exists_min_image _ id hnonR
  obtain ⟨hbI, hbe2⟩ := Finset.mem_filter.1 hbS
  have hab : a < b := by
    have : d * a < d * b := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hbn : b ≤ n := by
    rcases Finset.mem_insert.1 hbI with h | h
    · omega
    · exact (hT'I b h).2.le
  have hgap : IsGap n T' a (b - a) := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.1 haI with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rw [show a + (b - a) = b by omega]
      rcases Finset.mem_insert.1 hbI with h | h
      · exact Or.inl h
      · exact Or.inr h
    · intro y hy ⟨hay, hyb⟩
      rw [show a + (b - a) = b by omega] at hyb
      have hyT := (hmemT' y).1 hy
      by_cases h1 : d * y < e1
      · have := hamax y (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hy, h1⟩)
        simp only [id] at this
        omega
      by_cases h2 : e2 < d * y
      · have := hbmin y (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hy, h2⟩)
        simp only [id] at this
        omega
      have hne1 : d * y ≠ e1 := fun h => he1d (h ▸ Dvd.intro y rfl)
      have hne2 : d * y ≠ e2 := fun h => he2d (h ▸ Dvd.intro y rfl)
      exact grid_one_side hBoff hBo hTc hg hyT (Dvd.intro y rfl) he1T (by omega) he1d he2T
        (by omega) he2d
  set ℓ := b - a with hℓ
  set Tin := To.image (· - d * a) with hTin
  have hTinW : Tin ⊆ windowCuts d F a ℓ := by
    intro i hi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨hzT, hznd⟩ := Finset.mem_filter.1 hz
    have h1 := hmin z hz
    have h2 := hmax z hz
    simp only [id] at h1 h2
    have hdl : d * ℓ = d * b - d * a := by rw [hℓ, Nat.mul_sub]
    refine Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro hdv
      apply hznd
      have := Nat.dvd_add hdv (Dvd.intro a rfl : d ∣ d * a)
      rwa [Nat.sub_add_cancel (by omega)] at this
    · rw [Nat.add_sub_cancel' (by omega)]
      exact hTF hzT
  have hass : assemble d a T' Tin = T := by
    ext x
    simp only [assemble, hTin, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨i, ⟨z, hz, rfl⟩, rfl⟩)
      · exact (hmemT' y).1 hy
      · rw [Nat.add_sub_cancel' (by have := hmin z hz; simp only [id] at this; omega)]
        exact (Finset.mem_filter.1 hz).1
    · intro hx
      by_cases hdx : d ∣ x
      · left
        exact ⟨x / d, (hmemT' _).2 (by rw [Nat.mul_div_cancel' hdx]; exact hx),
          Nat.mul_div_cancel' hdx⟩
      · right
        have hxTo : x ∈ To := Finset.mem_filter.2 ⟨hx, hdx⟩
        have := hmin x hxTo
        simp only [id] at this
        exact ⟨x - d * a, ⟨x, hxTo, rfl⟩, by omega⟩
  have hTincut : IsCutSet (d * ℓ) Tin := fun i hi => windowCuts_isCutSet d F a ℓ (hTinW hi)
  have hrefine := gaps_refine hd hT'c hgap hTincut
  have hass' : T'.image (d * ·) ∪ Tin.image (d * a + ·) = T := hass
  rw [hass'] at hrefine
  have hmem : ℓ ∈ gaps n T' := mem_gaps_of_isGap hT'c hgap
  set M' := (gaps n T').erase ℓ with hM'
  have hMs : M'.sum + ℓ = n := by
    have := Multiset.sum_erase hmem
    rw [sum_gaps hT'c, ← hM'] at this
    omega
  have hspl := split_multiset hd hBoff (M := M) (M' := M') (B := B) (X := gaps (d * ℓ) Tin)
    (hrefine.symm.trans hg)
  have hnM : n - M'.sum = ℓ := by omega
  refine ⟨M', a, T', Tin, ⟨hspl.1, ?_, hT'P, ?_, ?_, ?_, ?_⟩, hass⟩
  · omega
  · rw [hnM]; exact hgap
  · rw [hnM]
  · rw [hnM]; exact hTinW
  · rw [hnM]; exact hspl.2

/-- `lem:insertion`, collapse: the count of coarsenings with an interval of off-grid parts. -/
theorem collapse_count {d n : ℕ} {F : Finset ℕ} (hd : 0 < d) (hF : IsCutSet (d * n) F)
    {M B : Multiset ℕ} (hB2 : 2 ≤ Multiset.card B)
    (hBo : ∀ N' : Multiset ℕ, N' ≤ B → N' ≠ 0 → N' ≠ B → ¬ d ∣ N'.sum)
    (hsum : d * M.sum + B.sum = d * n) :
    mult (d * n) F (M.map (d * ·) + B) =
      ∑ M' ∈ M.powerset.toFinset, ∑ a ∈ range (M'.sum + 1),
        markedCount n (sampleCuts d n F) M'.sum M' a *
          mult (d * (n - M'.sum)) (windowCuts d F a (n - M'.sum)) ((M - M').map (d * ·) + B) := by
  classical
  have hBoff : ∀ p ∈ B, ¬ d ∣ p := by
    intro p hp
    have := hBo {p} (Multiset.singleton_le.2 hp) (by simp) (by
      intro h
      have := congrArg Multiset.card h
      simp at this
      omega)
    simpa using this
  have hn : 0 < n := by
    obtain ⟨p, hp⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card B)
    have hppos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hBoff p hp (by rw [h0]; exact dvd_zero d))
    have := Multiset.le_sum_of_mem hp
    by_contra hn0
    have : n = 0 := by omega
    subst this
    omega
  have hmem : ∀ x : (Σ _ : Multiset ℕ, Σ _ : ℕ, Finset ℕ × Finset ℕ), x ∈
      (M.powerset.toFinset.sigma fun M' => (range (M'.sum + 1)).sigma fun a =>
        ((sampleCuts d n F).powerset.filter (fun T' => IsGap n T' a (n - M'.sum) ∧
          (gaps n T').erase (n - M'.sum) = M')) ×ˢ
        ((windowCuts d F a (n - M'.sum)).powerset.filter (fun Tin =>
          gaps (d * (n - M'.sum)) Tin = (M - M').map (d * ·) + B))) ↔
      CollapseData d n F M B x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    rintro ⟨M', a, T', Tin⟩
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
      Multiset.mem_toFinset, Multiset.mem_powerset, Finset.mem_range, CollapseData]
    constructor
    · rintro ⟨hMM, ha, ⟨hT, hg1, hg2⟩, hTin, hgg⟩
      exact ⟨hMM, by omega, hT, hg1, hg2, hTin, hgg⟩
    · rintro ⟨hMM, ha, hT, hg1, hg2, hTin, hgg⟩
      exact ⟨hMM, by omega, ⟨hT, hg1, hg2⟩, hTin, hgg⟩
  rw [show mult (d * n) F (M.map (d * ·) + B) =
    (F.powerset.filter (fun T => gaps (d * n) T = M.map (d * ·) + B)).card from rfl]
  have hS : (F.powerset.filter (fun T => gaps (d * n) T = M.map (d * ·) + B)).card =
      (M.powerset.toFinset.sigma fun M' => (range (M'.sum + 1)).sigma fun a =>
        ((sampleCuts d n F).powerset.filter (fun T' => IsGap n T' a (n - M'.sum) ∧
          (gaps n T').erase (n - M'.sum) = M')) ×ˢ
        ((windowCuts d F a (n - M'.sum)).powerset.filter (fun Tin =>
          gaps (d * (n - M'.sum)) Tin = (M - M').map (d * ·) + B))).card := by
    symm
    refine Finset.card_bij (fun x _ => assemble d x.2.1 x.2.2.1 x.2.2.2) ?_ ?_ ?_
    · intro x hx
      have hc := (hmem x).1 hx
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨assemble_subset hc, assemble_gaps hd hc⟩
    · rintro ⟨M1, a1, T1, Tin1⟩ hx ⟨M2, a2, T2, Tin2⟩ hy h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := assemble_inj hd hB2 ((hmem _).1 hx) ((hmem _).1 hy) h
      rfl
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      obtain ⟨M', a, T', Tin, hc, hass⟩ := decode hd hn hF hBoff hB2 hBo hT.1 hT.2
      exact ⟨⟨M', a, T', Tin⟩, (hmem _).2 hc, hass⟩
  rw [hS, Finset.card_sigma]
  refine Finset.sum_congr rfl fun M' _ => ?_
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_product]
  rfl

end SkewRibbonCuts
