/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Defs

/-!
# The graphs `H_t`: partitions, coherence, reflection, the component property

Formalizes `shields-2026-skew-ribbon-cuts.tex`, section `subsec:graphs` (the graphs `H_t`, their
reflection symmetry, the translates of `H_u` inside `H_t^-`, and the component property of the
births).

`Reach A t` is connectedness in the graph on `{0, …, t}` whose edges join the points at a distance
in `A`; `births P Q t` is the set of births up to `t`, so `H_t` is `Reach (births P Q t) t` and
`H_t^-` is `Reach (births P Q (t - 1)) t`.  `HCP A L H t` is the hereditary component property: at
every stage `tt ≤ t`, on each component of the graph with edge distances `A` that does not contain
`0`, the words `L, H` agree and are constant.

Sorry-free.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- `K ⊆ {0, …, t}` is a union of components of the graph with edge distances `A`. -/
def IsClosed (A : Finset ℕ) (t : ℕ) (K : Finset ℕ) : Prop :=
  K ⊆ range (t + 1) ∧ ∀ a ∈ K, ∀ b ≤ t, Reach A t a b → b ∈ K

/-- The hereditary component property of the words `L, H` for the edge distances `A`, up to `t`:
at every stage `tt ≤ t`, on each component of the graph on `{0, …, tt}` not containing `0`, the
words agree and their bits are constant. -/
def HCP (A L H : Finset ℕ) (t : ℕ) : Prop :=
  ∀ tt ≤ t, ∀ a b : ℕ, 1 ≤ a → a ≤ tt → b ≤ tt → ¬ Reach A tt 0 a → Reach A tt a b →
    (a ∈ L ↔ b ∈ L) ∧ (a ∈ L ↔ a ∈ H)

/-! ### `Reach` -/

lemma adj_symm {A : Finset ℕ} {t a b : ℕ} (h : Adj A t a b) : Adj A t b a := by
  obtain ⟨ha, hb, d, hd, h⟩ := h
  exact ⟨hb, ha, d, hd, h.symm⟩

lemma reach_symm {A : Finset ℕ} {t a b : ℕ} (h : Reach A t a b) : Reach A t b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcb ih => exact Relation.ReflTransGen.head (adj_symm hcb) ih

lemma reach_trans {A : Finset ℕ} {t a b c : ℕ} (h : Reach A t a b) (h' : Reach A t b c) :
    Reach A t a c :=
  Relation.ReflTransGen.trans h h'

/-- A point reachable from a different point lies in `{0, …, t}`. -/
lemma reach_le {A : Finset ℕ} {t a b : ℕ} (h : Reach A t a b) (hab : a ≠ b) : a ≤ t ∧ b ≤ t := by
  refine ⟨?_, ?_⟩
  · rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, _⟩
    · exact absurd h hab
    · exact hc.1
  · rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, _, hc⟩
    · exact absurd h.symm hab
    · exact hc.2.1

/-- More edge distances and a larger interval give a larger graph. -/
lemma reach_mono {A A' : Finset ℕ} {t t' a b : ℕ} (hA : A ⊆ A') (ht : t ≤ t')
    (h : Reach A t a b) : Reach A' t' a b := by
  refine Relation.ReflTransGen.mono ?_ a b h
  rintro x y ⟨hx, hy, d, hd, hxy⟩
  exact ⟨hx.trans ht, hy.trans ht, d, hA hd, hxy⟩

/-- Translation: an edge-path between `a, b ≤ t` translates by `h ≤ t' - t` into the larger graph
on `{0, …, t'}` with more distances. -/
lemma reach_shift {A A' : Finset ℕ} {t t' a b : ℕ} (hA : A ⊆ A') (ht : t ≤ t') (_ha : a ≤ t)
    (_hb : b ≤ t) (h : Reach A t a b) {s : ℕ} (hs : s ≤ t' - t) :
    Reach A' t' (a + s) (b + s) := by
  clear _ha _hb
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcb ih =>
    obtain ⟨hc, hb, d, hd, hcb⟩ := hcb
    refine ih.tail ⟨by omega, by omega, d, hA hd, ?_⟩
    omega

/-- Reflection `a ↦ t - a` preserves the graph. -/
lemma reach_reflect {A : Finset ℕ} {t a b : ℕ} (_ha : a ≤ t) (_hb : b ≤ t) (h : Reach A t a b) :
    Reach A t (t - a) (t - b) := by
  refine Relation.ReflTransGen.lift (fun x => t - x) ?_ a b h
  rintro x y ⟨hx, hy, d, hd, hxy⟩
  change Adj A t (t - x) (t - y)
  refine ⟨by omega, by omega, d, hd, ?_⟩
  omega

open Classical in
/-- The component of `a` as a set, `{b ≤ t | b ~ a}`, is closed. -/
lemma isClosed_component (A : Finset ℕ) (t a : ℕ) :
    IsClosed A t ((range (t + 1)).filter fun b => Reach A t a b) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro x hx y hy hxy
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨Finset.mem_range.2 (by omega), reach_trans hx.2 hxy⟩

/-! ### The births -/

lemma births_zero (P Q : Finset ℕ) : births P Q 0 = ∅ := by
  simp [births]

lemma births_succ_subset {P Q : Finset ℕ} (t : ℕ) : births P Q t ⊆ births P Q (t + 1) := by
  rw [births]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

lemma mem_births_succ {P Q : Finset ℕ} {t s : ℕ} (h : s ∈ births P Q (t + 1)) :
    s = t + 1 ∨ s ∈ births P Q t := by
  rw [births] at h
  split_ifs at h
  · rcases Finset.mem_insert.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact Or.inr h

lemma births_subset {P Q : Finset ℕ} {t s : ℕ} (h : s ∈ births P Q t) : 1 ≤ s ∧ s ≤ t := by
  induction t with
  | zero => rw [births_zero] at h; simp at h
  | succ t ih =>
    rcases mem_births_succ h with h | h
    · omega
    · have := ih h
      omega

lemma births_mono {P Q : Finset ℕ} {t t' : ℕ} (h : t ≤ t') : births P Q t ⊆ births P Q t' := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (births_succ_subset _)

/-- A birth `t + 1` is recorded exactly when the test of `births` holds. -/
lemma mem_births_succ_iff {P Q : Finset ℕ} {t : ℕ} :
    t + 1 ∈ births P Q (t + 1) ↔
      ¬ Reach (births P Q t) (t + 1) 0 (t + 1) ∧
        ((t + 1 ∈ P ↔ t + 1 ∉ Q) ∨ ∃ s ∈ births P Q t, (t + 1 - s ∈ P ↔ t + 1 ∉ P)) := by
  constructor
  · intro h
    rw [births] at h
    split_ifs at h with hc
    · exact hc
    · have := births_subset h
      omega
  · intro h
    rw [births, ite_eq_left h]
    exact Finset.mem_insert_self _ _

/-- The births up to `t` are the births up to `t'` that are at most `t`. -/
lemma mem_births_iff_le {P Q : Finset ℕ} {t t' s : ℕ} (h : t ≤ t') :
    s ∈ births P Q t ↔ s ∈ births P Q t' ∧ s ≤ t := by
  refine ⟨fun hs => ⟨births_mono h hs, (births_subset hs).2⟩, ?_⟩
  rintro ⟨hs, hst⟩
  induction t', h using Nat.le_induction with
  | base => exact hs
  | succ m hm ih =>
    rcases mem_births_succ hs with h | h
    · omega
    · exact ih h

/-- The graph at stage `tt ≤ t` only sees the births up to `tt`. -/
lemma reach_births_restrict {P Q : Finset ℕ} {tt t a b : ℕ} (h : tt ≤ t) :
    Reach (births P Q t) tt a b ↔ Reach (births P Q tt) tt a b := by
  have hadj : Adj (births P Q t) tt = Adj (births P Q tt) tt := by
    funext x y
    apply propext
    constructor
    · rintro ⟨hx, hy, d, hd, hxy⟩
      have := births_subset hd
      exact ⟨hx, hy, d, (mem_births_iff_le h).2 ⟨hd, by omega⟩, hxy⟩
    · rintro ⟨hx, hy, d, hd, hxy⟩
      exact ⟨hx, hy, d, births_mono h hd, hxy⟩
  unfold Reach
  rw [hadj]

/-! ### The finest family -/

theorem finest_partition (P Q : Finset ℕ) (T : ℕ) : IsPartitionThrough (finest P Q) T := by
  intro t _
  refine ⟨fun a _ => Relation.ReflTransGen.refl, fun a _ b _ h => reach_symm h, ?_⟩
  intro a _ b _ c _ h h'
  exact reach_trans h h'

/-- The component partitions of the `H_t` are coherent (`eq:clip`): every translate of `H_u`
fitting in `[0, t]` lies in `H_t^-`. -/
theorem finest_coherent (P Q : Finset ℕ) (T : ℕ) : CoherentThrough (finest P Q) T := by
  intro t _ t' _ htt a ha b hb h s hs
  exact reach_shift (births_mono htt) htt ha hb h hs

/-- The word-and-edge statement behind the component property, at the stage `u`: a vertex `a ≥ 1`
outside the component of `0` has `P_a = Q_a`, and `P` is constant along each edge at `a`. -/
lemma hcp_key (P Q : Finset ℕ) (u : ℕ) :
    ∀ a, 1 ≤ a → a ≤ u → ¬ Reach (births P Q u) u 0 a →
      (a ∈ P ↔ a ∈ Q) ∧ ∀ b, Adj (births P Q u) u a b → (a ∈ P ↔ b ∈ P) := by
  induction u with
  | zero => intro a h1 h2; omega
  | succ tt ih =>
    set u := tt + 1 with hu
    intro a h1 hau hna
    -- A common reduction to the previous stage.
    have hred : ∀ a, 1 ≤ a → a ≤ tt → ¬ Reach (births P Q tt) u 0 a →
        (a ∈ P ↔ a ∈ Q) ∧ ∀ b, b ≤ tt → Adj (births P Q tt) u a b → (a ∈ P ↔ b ∈ P) := by
      intro a h1 hatt hna
      have hna' : ¬ Reach (births P Q tt) tt 0 a := fun h => hna (reach_mono (Finset.Subset.refl _)
        (by omega) h)
      refine ⟨(ih a h1 hatt hna').1, fun b hb hab => (ih a h1 hatt hna').2 b ?_⟩
      obtain ⟨_, _, d, hd, hd'⟩ := hab
      exact ⟨hatt, hb, d, hd, hd'⟩
    by_cases hr : Reach (births P Q tt) u 0 u
    · -- no birth at `u`
      have hb : births P Q u = births P Q tt := by
        rw [hu, births, ite_eq_right]
        exact fun h => h.1 hr
      rw [hb] at hna ⊢
      have hau' : a ≠ u := by
        rintro rfl
        exact hna hr
      have hatt : a ≤ tt := by omega
      obtain ⟨h1', h2'⟩ := hred a h1 hatt hna
      refine ⟨h1', fun b hab => ?_⟩
      by_cases hbu : b = u
      · subst hbu
        exact absurd (reach_trans hr (reach_symm (Relation.ReflTransGen.single hab))) hna
      · have hbt : b ≤ tt := by have := hab.2.1; omega
        exact h2' b hbt hab
    · by_cases hbirth : u ∈ births P Q u
      · -- birth at `u`
        have hb : births P Q u = insert u (births P Q tt) := by
          rw [hu, births, ite_eq_left]
          exact mem_births_succ_iff.1 hbirth
        have h0u : Reach (births P Q u) u 0 u :=
          Relation.ReflTransGen.single ⟨by omega, le_refl _, u,
            (by rw [hb]; exact Finset.mem_insert_self _ _), Or.inl (by omega)⟩
        have hau' : a ≠ u := by
          rintro rfl
          exact hna h0u
        have hatt : a ≤ tt := by omega
        have hna2 : ¬ Reach (births P Q tt) u 0 a := fun h => hna (reach_mono
          (by rw [hb]; exact Finset.subset_insert _ _) (le_refl _) h)
        obtain ⟨h1', h2'⟩ := hred a h1 hatt hna2
        refine ⟨h1', fun b hab => ?_⟩
        have hbu : b ≠ u := by
          rintro rfl
          exact hna (reach_trans h0u (reach_symm (Relation.ReflTransGen.single hab)))
        have hbt : b ≤ tt := by have := hab.2.1; omega
        obtain ⟨_, _, d, hd, hd'⟩ := hab
        rw [hb, Finset.mem_insert] at hd
        rcases hd with rfl | hd
        · omega
        · exact h2' b hbt ⟨by omega, by omega, d, hd, hd'⟩
      · -- no birth at `u`, graph unchanged, `0` and `u` separated
        have hb : births P Q u = births P Q tt := by
          rw [hu, births, ite_eq_right]
          exact fun h => hbirth (mem_births_succ_iff.2 h)
        have hcond : (u ∈ P ↔ u ∈ Q) ∧ ∀ s ∈ births P Q tt, (u - s ∈ P ↔ u ∈ P) := by
          refine ⟨?_, fun s hs => ?_⟩
          · by_contra hne
            exact hbirth (mem_births_succ_iff.2 ⟨hr, Or.inl (by tauto)⟩)
          · by_contra hne
            exact hbirth (mem_births_succ_iff.2 ⟨hr, Or.inr ⟨s, hs, by tauto⟩⟩)
        rw [hb] at hna ⊢
        -- neighbors of `u`, and of a vertex below `u` reaching `u`
        have hedge : ∀ x, Adj (births P Q tt) u u x → (u ∈ P ↔ x ∈ P) := by
          rintro x ⟨_, hx, d, hd, hxd⟩
          have := births_subset hd
          have hxe : x = u - d := by omega
          rw [hxe]
          exact (hcond.2 d hd).symm
        by_cases hau' : a = u
        · subst hau'
          exact ⟨hcond.1, hedge⟩
        · have hatt : a ≤ tt := by omega
          obtain ⟨h1', h2'⟩ := hred a h1 hatt hna
          refine ⟨h1', fun b hab => ?_⟩
          by_cases hbu : b = u
          · subst hbu
            exact (hedge a (adj_symm hab)).symm
          · have hbt : b ≤ tt := by have := hab.2.1; omega
            exact h2' b hbt hab

/-- The component property of the births: on each component of `H_t` not containing `0` the two
words agree and their bits are constant, at every stage. -/
theorem hcp_births (P Q : Finset ℕ) (t : ℕ) : HCP (births P Q t) P Q t := by
  intro tt htt a b h1 hat hbt hn hab
  rw [reach_births_restrict htt] at hn hab
  have key : ∀ c, Reach (births P Q tt) tt a c → (a ∈ P ↔ c ∈ P) := by
    intro c hc
    induction hc with
    | refl => exact Iff.rfl
    | tail hac hcd ih =>
      rename_i c d
      have hnc : ¬ Reach (births P Q tt) tt 0 c := fun h => hn (reach_trans h (reach_symm hac))
      have hc0 : 1 ≤ c := by
        by_contra h0
        have : c = 0 := by omega
        subst this
        exact hnc Relation.ReflTransGen.refl
      have hct : c ≤ tt := hcd.1
      exact ih.trans ((hcp_key P Q tt c hc0 hct hnc).2 d hcd)
  exact ⟨key b hab, (hcp_key P Q tt a h1 hat hn).1⟩

/-- Every switch `s` (a position with `P_s ≠ Q_s`) is connected to `0` in `H_s`, even when it is not
a birth. -/
theorem switch_reach {P Q : Finset ℕ} {s : ℕ} (hs : 1 ≤ s) (h : ¬ (s ∈ P ↔ s ∈ Q)) :
    Reach (births P Q s) s 0 s := by
  by_contra hn
  exact h (hcp_key P Q s s hs le_rfl hn).1

/-- A set closed for the edge distances `births P Q s` on `{0, …, t}`, cut at `t' ≤ min s t`, is
closed for `H_{t'}`: the smaller graph is contained in the larger. -/
lemma isClosed_restrict {P Q : Finset ℕ} {s t t' : ℕ} (hs : t' ≤ s) (ht : t' ≤ t) {K : Finset ℕ}
    (hK : IsClosed (births P Q s) t K) :
    IsClosed (births P Q t') t' (K.filter fun a => a ≤ t') := by
  refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · rw [Finset.mem_filter] at ha
    exact Finset.mem_range.2 (by omega)
  · rw [Finset.mem_filter] at ha ⊢
    exact ⟨hK.2 a ha.1 b (by omega) (reach_mono (births_mono hs) ht hab), hb⟩

/-- A set closed for the graph `H_t` is closed for `H_t^-`. -/
lemma isClosed_pred {P Q : Finset ℕ} {t : ℕ} {K : Finset ℕ} (hK : IsClosed (births P Q t) t K) :
    IsClosed (births P Q (t - 1)) t K :=
  ⟨hK.1, fun a ha b hb h => hK.2 a ha b hb (reach_mono (births_mono (Nat.sub_le t 1)) le_rfl h)⟩

lemma reach_le' {A : Finset ℕ} {t a b : ℕ} (h : Reach A t a b) (ha : a ≤ t) : b ≤ t := by
  by_cases hab : a = b
  · rw [← hab]; exact ha
  · exact (reach_le h hab).2

/-! ### Sums over components -/

/-- A function constant on the components of the graph, against a function whose sum over every
union of components is prescribed by the end points `0, t`. -/
lemma sum_closed_eq {A : Finset ℕ} {t : ℕ} (f φ : ℕ → ℤ) (c0 c1 : ℤ)
    (hφ : ∀ a b, a ≤ t → b ≤ t → Reach A t a b → φ a = φ b)
    (hf : ∀ K, IsClosed A t K →
      ∑ a ∈ K, f a = (if 0 ∈ K then c0 else 0) + (if t ∈ K then c1 else 0)) :
    ∀ S, IsClosed A t S →
      ∑ a ∈ S, f a * φ a = (if 0 ∈ S then c0 * φ 0 else 0) + (if t ∈ S then c1 * φ t else 0) := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, haS⟩
    · simp
    have hat : a ≤ t := by
      have := hS.1 haS
      simp only [mem_range] at this
      omega
    set comp : Finset ℕ := (range (t + 1)).filter fun b => Reach A t a b with hcomp
    have hclC : IsClosed A t comp := isClosed_component A t a
    have hsub : comp ⊆ S := by
      intro b hb
      simp only [hcomp, mem_filter, mem_range] at hb
      exact hS.2 a haS b (by omega) hb.2
    have haC : a ∈ comp := by
      simp only [hcomp, mem_filter, mem_range]
      exact ⟨by omega, Relation.ReflTransGen.refl⟩
    have hcl' : IsClosed A t (S \ comp) := by
      refine ⟨fun x hx => hS.1 (mem_sdiff.mp hx).1, ?_⟩
      intro x hx y hy hxy
      have hxS := (mem_sdiff.mp hx).1
      have hxc := (mem_sdiff.mp hx).2
      refine mem_sdiff.mpr ⟨hS.2 x hxS y hy hxy, fun hyc => hxc ?_⟩
      simp only [hcomp, mem_filter, mem_range] at hyc ⊢
      exact ⟨by have := hS.1 hxS; simpa using this, reach_trans hyc.2 (reach_symm hxy)⟩
    have hlt : S \ comp ⊂ S := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h haS)).2 haC
    have ih' := ih (S \ comp) hlt hcl'
    have hsplit : ∑ x ∈ S, f x * φ x = ∑ x ∈ comp, f x * φ x + ∑ x ∈ S \ comp, f x * φ x := by
      rw [add_comm]; exact (Finset.sum_sdiff hsub).symm
    have hcompsum : ∑ x ∈ comp, f x * φ x = φ a * ∑ x ∈ comp, f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb' : Reach A t a b ∧ b ≤ t := by
        simp only [hcomp, mem_filter, mem_range] at hb
        exact ⟨hb.2, by omega⟩
      rw [← hφ a b hat hb'.2 hb'.1]
      ring
    have h0 : (0 ∈ comp) ↔ Reach A t a 0 := by simp [hcomp]
    have ht : (t ∈ comp) ↔ Reach A t a t := by simp [hcomp]
    rw [hsplit, ih', hcompsum, hf comp hclC]
    have hmemS : ∀ x, x ∈ S ↔ x ∈ comp ∨ x ∈ S \ comp := by
      intro x
      constructor
      · intro hx
        by_cases hxc : x ∈ comp
        · exact Or.inl hxc
        · exact Or.inr (mem_sdiff.mpr ⟨hx, hxc⟩)
      · rintro (hx | hx)
        · exact hsub hx
        · exact (mem_sdiff.mp hx).1
    by_cases h0c : 0 ∈ comp
    · have hφ0 : φ a = φ 0 := hφ a 0 hat (Nat.zero_le _) (h0.mp h0c)
      have h0S : 0 ∈ S := hsub h0c
      have h0n : 0 ∉ S \ comp := fun h => (mem_sdiff.mp h).2 h0c
      by_cases htc : t ∈ comp
      · have hφt : φ a = φ t := hφ a t hat le_rfl (ht.mp htc)
        have htS : t ∈ S := hsub htc
        have htn : t ∉ S \ comp := fun h => (mem_sdiff.mp h).2 htc
        rw [ite_eq_left h0c, ite_eq_left htc, ite_eq_right h0n, ite_eq_right htn, ite_eq_left h0S,
          ite_eq_left htS, hφ0, ← (hφ0.symm.trans hφt)]
        ring
      · have hts : t ∈ S ↔ t ∈ S \ comp := by
          constructor
          · intro h; exact mem_sdiff.mpr ⟨h, htc⟩
          · intro h; exact (mem_sdiff.mp h).1
        rw [ite_eq_left h0c, ite_eq_right htc, ite_eq_right h0n, ite_eq_left h0S, hφ0]
        by_cases htS : t ∈ S
        · rw [ite_eq_left htS, ite_eq_left (hts.mp htS)]; ring
        · rw [ite_eq_right htS, ite_eq_right (fun h => htS (hts.mpr h))]; ring
    · have h0s : 0 ∈ S ↔ 0 ∈ S \ comp := by
        constructor
        · intro h; exact mem_sdiff.mpr ⟨h, h0c⟩
        · intro h; exact (mem_sdiff.mp h).1
      by_cases htc : t ∈ comp
      · have hφt : φ a = φ t := hφ a t hat le_rfl (ht.mp htc)
        have htS : t ∈ S := hsub htc
        have htn : t ∉ S \ comp := fun h => (mem_sdiff.mp h).2 htc
        rw [ite_eq_right h0c, ite_eq_left htc, ite_eq_right htn, ite_eq_left htS, hφt]
        by_cases h0S : 0 ∈ S
        · rw [ite_eq_left h0S, ite_eq_left (h0s.mp h0S)]; ring
        · rw [ite_eq_right h0S, ite_eq_right (fun h => h0S (h0s.mpr h))]; ring
      · have hts : t ∈ S ↔ t ∈ S \ comp := by
          constructor
          · intro h; exact mem_sdiff.mpr ⟨h, htc⟩
          · intro h; exact (mem_sdiff.mp h).1
        rw [ite_eq_right h0c, ite_eq_right htc]
        by_cases h0S : 0 ∈ S <;> by_cases htS : t ∈ S
        · rw [ite_eq_left h0S, ite_eq_left htS, ite_eq_left (h0s.mp h0S),
            ite_eq_left (hts.mp htS)]; ring
        · rw [ite_eq_left h0S, ite_eq_right htS, ite_eq_left (h0s.mp h0S),
            ite_eq_right (fun h => htS (hts.mpr h))]; ring
        · rw [ite_eq_right h0S, ite_eq_left htS, ite_eq_right (fun h => h0S (h0s.mpr h)),
            ite_eq_left (hts.mp htS)]; ring
        · rw [ite_eq_right h0S, ite_eq_right htS, ite_eq_right (fun h => h0S (h0s.mpr h)),
            ite_eq_right (fun h => htS (hts.mpr h))]; ring

/-- A function constant on the components, against a function with zero sum over every union of
components. -/
lemma sum_closed_zero {A : Finset ℕ} {t : ℕ} (f φ : ℕ → ℤ)
    (hφ : ∀ a b, a ≤ t → b ≤ t → Reach A t a b → φ a = φ b)
    (hf : ∀ K, IsClosed A t K → ∑ a ∈ K, f a = 0) :
    ∑ a ∈ range (t + 1), f a * φ a = 0 := by
  have := sum_closed_eq f φ 0 0 hφ (fun K hK => by rw [hf K hK]; simp) (range (t + 1))
    ⟨subset_rfl, fun a _ b hb _ => Finset.mem_range.2 (by omega)⟩
  simpa using this

end SkewRibbonCuts
