-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/ProbeLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/ProbeLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/ProbeLists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.Lists
import SkewRibbonPeriod.Aligned.RibbonImage.Cuts
import SkewGluing.Decoder.Words
import SkewRibbonPeriod.Aligned.LiftSection.Reduction

/-!
# The beta lists of a connected diagram from its row ends

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): the beta lists of the row probes `Row_j ∘_η U` at an
empty mark.

A label `x` lies in the list `ξ` of a connected skew diagram `D` exactly when `x - 1 + minContent D`
is the content of a cell at the east end of its row, and `y` lies in `ζ` exactly when
`y + minContent D` is the content of a cell at the west end of its row (`mem_betaX_iff`,
`mem_betaY_iff`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The east ends of the rows of a diagram: a cell with no eastern neighbor in the diagram. -/
def IsEastEnd (D : Diagram) (c : ℤ × ℤ) : Prop := c ∈ D ∧ (c.1, c.2 + 1) ∉ D

/-- The west ends of the rows of a diagram: a cell with no western neighbor in the diagram. -/
def IsWestEnd (D : Diagram) (c : ℤ × ℤ) : Prop := c ∈ D ∧ (c.1, c.2 - 1) ∉ D

theorem IsEastEnd.translate_iff {D : Diagram} {v c : ℤ × ℤ} :
    IsEastEnd (translate v D) c ↔ IsEastEnd D (c - v) := by
  unfold IsEastEnd
  rw [mem_translate, mem_translate]
  have : ((c.1, c.2 + 1) : ℤ × ℤ) - v = ((c - v).1, (c - v).2 + 1) := by
    ext <;> simp <;> ring
  rw [this]

theorem IsWestEnd.translate_iff {D : Diagram} {v c : ℤ × ℤ} :
    IsWestEnd (translate v D) c ↔ IsWestEnd D (c - v) := by
  unfold IsWestEnd
  rw [mem_translate, mem_translate]
  have : ((c.1, c.2 - 1) : ℤ × ℤ) - v = ((c - v).1, (c - v).2 - 1) := by
    ext <;> simp <;> ring
  rw [this]

/-- The east ends of the cell diagram of a profile are the row ends: `ξ_i = content + 1`. -/
theorem probe_mem_image_xi_iff {n : ℕ} (P : Profile n) (x : ℤ) :
    x ∈ Finset.univ.image P.xi ↔ ∃ c, IsEastEnd P.cells c ∧ x = content c + 1 := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have hr : P.zeta i < P.xi i := by
      have := P.r_pos i
      have h2 := P.xi_sub_zeta i
      omega
    refine ⟨((i : ℤ), P.xi i + i - 1), ⟨?_, ?_⟩, ?_⟩
    · exact Profile.mem_cells.2 ⟨i, rfl, by omega, by omega⟩
    · intro h
      obtain ⟨i', hi', -, h3⟩ := Profile.mem_cells.1 h
      have : i' = i := Fin.ext (by simpa using hi')
      subst this
      omega
    · simp [content]; ring
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, rfl⟩
    obtain ⟨i, hi, hb1, hb2⟩ := Profile.mem_cells.1 h1
    refine ⟨i, ?_⟩
    subst hi
    by_contra hne
    apply h2
    refine Profile.mem_cells.2 ⟨i, rfl, by omega, ?_⟩
    simp only [content] at hne
    omega


/-- The west ends of the cell diagram of a profile are the row starts: `ζ_i = content`. -/
theorem probe_mem_image_zeta_iff {n : ℕ} (P : Profile n) (y : ℤ) :
    y ∈ Finset.univ.image P.zeta ↔ ∃ c, IsWestEnd P.cells c ∧ y = content c := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have hr : P.zeta i < P.xi i := by
      have := P.r_pos i
      have h2 := P.xi_sub_zeta i
      omega
    refine ⟨((i : ℤ), P.zeta i + i), ⟨?_, ?_⟩, ?_⟩
    · exact Profile.mem_cells.2 ⟨i, rfl, by omega, by omega⟩
    · intro h
      obtain ⟨i', hi', h3, -⟩ := Profile.mem_cells.1 h
      have : i' = i := Fin.ext (by simpa using hi')
      subst this
      simp only at h3
      omega
    · simp [content]
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, rfl⟩
    obtain ⟨i, hi, hb1, hb2⟩ := Profile.mem_cells.1 h1
    refine ⟨i, ?_⟩
    subst hi
    by_contra hne
    apply h2
    refine Profile.mem_cells.2 ⟨i, rfl, ?_, by omega⟩
    simp only [content] at hne
    omega

/-- **The beta list `ξ` from the row ends.** -/
theorem mem_betaX_iff {D : Diagram} (hD : IsConnectedSkew D) (x : ℤ) :
    x ∈ betaX D ↔ ∃ c, IsEastEnd D c ∧ x = content c + 1 - minContent D := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  have hP : (cellProfile D).2.cells.Nonempty := Profile.cells_nonempty _
  have hmin : minContent D = content v := by
    rw [hv, minContent_translate hP, minContent_cells]; ring
  unfold betaX
  rw [probe_mem_image_xi_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c + v, ?_, ?_⟩
    · rw [hv, IsEastEnd.translate_iff]; simpa using hc
    · rw [hmin, content_add]; ring
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c - v, ?_, ?_⟩
    · rw [hv, IsEastEnd.translate_iff] at hc; exact hc
    · rw [hmin, MarkedInner.content_sub]; ring

/-- **The beta list `ζ` from the row starts.** -/
theorem mem_betaY_iff {D : Diagram} (hD : IsConnectedSkew D) (y : ℤ) :
    y ∈ betaY D ↔ ∃ c, IsWestEnd D c ∧ y = content c - minContent D := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  have hP : (cellProfile D).2.cells.Nonempty := Profile.cells_nonempty _
  have hmin : minContent D = content v := by
    rw [hv, minContent_translate hP, minContent_cells]; ring
  unfold betaY
  rw [probe_mem_image_zeta_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c + v, ?_, ?_⟩
    · rw [hv, IsWestEnd.translate_iff]; simpa using hc
    · rw [hmin, content_add]; ring
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c - v, ?_, ?_⟩
    · rw [hv, IsWestEnd.translate_iff] at hc; exact hc
    · rw [hmin, MarkedInner.content_sub]


/-- Content arithmetic: the translate index of a cell one step east is the same or one more. -/
theorem index_step {t t' : ℕ} {a a' m q : ℤ} (hq : 0 < q) (ha : m ≤ a) (ha' : m ≤ a')
    (hM : a ≤ m + q - 1) (hM' : a' ≤ m + q - 1) (h : a' + t' * q = a + t * q + 1) :
    t' = t ∨ (t' = t + 1 ∧ a = m + q - 1) := by
  rcases lt_trichotomy t' t with h1 | h1 | h1
  · exfalso
    have : (t' : ℤ) + 1 ≤ t := by exact_mod_cast h1
    nlinarith
  · exact Or.inl h1
  · by_cases h2 : t' = t + 1
    · right; refine ⟨h2, ?_⟩
      subst h2; push_cast at h; nlinarith
    · exfalso
      have : (t : ℤ) + 2 ≤ t' := by
        have : t + 2 ≤ t' := by omega
        exact_mod_cast this
      nlinarith

/-- Content arithmetic: the translate index of a cell one step west is the same or one less. -/
theorem index_step_west {t t' : ℕ} {a a' m q : ℤ} (hq : 0 < q) (ha : m ≤ a) (ha' : m ≤ a')
    (hM : a ≤ m + q - 1) (hM' : a' ≤ m + q - 1) (h : a' + t' * q = a + t * q - 1) :
    t' = t ∨ (t = t' + 1 ∧ a = m) := by
  rcases lt_trichotomy t' t with h1 | h1 | h1
  · by_cases h2 : t = t' + 1
    · right; refine ⟨h2, ?_⟩
      subst h2; push_cast at h; nlinarith
    · exfalso
      have : (t' : ℤ) + 2 ≤ t := by
        have : t' + 2 ≤ t := by omega
        exact_mod_cast this
      nlinarith
  · exact Or.inl h1
  · exfalso
    have : (t : ℤ) + 1 ≤ t' := by exact_mod_cast h1
    nlinarith

/-! ### The union of `j` translates of `E` by `v = vH E` -/

section Union

variable {E C : Diagram} {v : ℤ × ℤ} {j : ℕ}

/-- The data of the union: `v = v_H(E)` and `C = ⋃_{t < j} (E + t v)`. -/
structure UnionData (E : Diagram) (v : ℤ × ℤ) (j : ℕ) (C : Diagram) : Prop where
  conn : IsConnectedSkew E
  hv : v = vH E
  hj : 1 ≤ j
  connC : IsConnectedSkew C
  mem : ∀ x, x ∈ C ↔ ∃ t : ℕ, t < j ∧ x - (t : ℤ) • v ∈ E

namespace UnionData

variable (h : UnionData E v j C)
include h

theorem content_v : content v = maxContent E - minContent E + 1 := by
  have hE := h.conn.2.1
  rw [h.hv]
  unfold vH
  simp only [content, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  have a := content_ne hE
  have b := content_sw hE
  simp only [content] at a b
  omega

theorem period_pos : 0 < content v := by
  have := h.content_v
  have h2 := maxContent_mem h.conn.2.1
  have := minContent_le h2
  omega

theorem content_mem {c : ℤ × ℤ} (hc : c ∈ C) :
    ∃ (t : ℕ) (e : ℤ × ℤ), t < j ∧ e ∈ E ∧ c = e + (t : ℤ) • v := by
  obtain ⟨t, ht, hm⟩ := (h.mem c).1 hc
  exact ⟨t, c - (t : ℤ) • v, ht, hm, by abel⟩

theorem mem_of {t : ℕ} {e : ℤ × ℤ} (ht : t < j) (he : e ∈ E) : e + (t : ℤ) • v ∈ C :=
  (h.mem _).2 ⟨t, ht, by simpa using he⟩

theorem nonempty : C.Nonempty := ⟨_, h.mem_of (t := 0) (by have := h.hj; omega)
  (sw_mem h.conn.2.1)⟩

theorem minContent_C : minContent C = minContent E := by
  have hE := h.conn.2.1
  have hq := h.period_pos
  apply minContent_eq_of
  · rw [mem_contents_iff]
    refine ⟨(sw E).1, ?_⟩
    have := h.mem_of (t := 0) (by have := h.hj; omega) (sw_mem hE)
    have e : (sw E).1 + minContent E = (sw E).2 := by
      have := content_sw hE; simp only [content] at this; omega
    simpa [e] using this
  · intro k hk
    obtain ⟨i, hi⟩ := mem_contents_iff.1 hk
    obtain ⟨t, e, ht, he, hc⟩ := h.content_mem hi
    have h1 := content_sw_le he
    rw [content_sw hE] at h1
    have h2 : content (i, i + k) = content e + (t : ℤ) * content v := by
      rw [hc, content_add, MarkedInner.content_smul]
    simp only [content] at h2
    have : (0 : ℤ) ≤ (t : ℤ) * content v := by positivity
    simp only [content] at h1 this
    omega


theorem succ_mem_iff {t : ℕ} {e : ℤ × ℤ} (ht : t < j) (he : e ∈ E) :
    ((e + (t : ℤ) • v).1, (e + (t : ℤ) • v).2 + 1) ∈ C ↔
      (e.1, e.2 + 1) ∈ E ∨ (t + 1 < j ∧ content e = maxContent E) := by
  have hE := h.conn.2.1
  have hq := h.period_pos
  have hcv := h.content_v
  have hmin := content_sw_le he
  have hmax := content_le_ne he
  rw [content_sw hE] at hmin
  rw [content_ne hE] at hmax
  constructor
  · intro hx
    obtain ⟨t', e', ht', he', hc⟩ := h.content_mem hx
    have hcc := congrArg content hc
    rw [content_add, MarkedInner.content_smul] at hcc
    have hcc2 : content (e + (t : ℤ) • v) = content e + t * content v := by
      rw [content_add, MarkedInner.content_smul]
    have h1 := content_sw_le he'
    have h2 := content_le_ne he'
    rw [content_sw hE] at h1
    rw [content_ne hE] at h2
    have hx' : content ((e + (t : ℤ) • v).1, (e + (t : ℤ) • v).2 + 1) =
        content (e + (t : ℤ) • v) + 1 := by simp [content]; ring
    rcases index_step (t := t) (t' := t') hq hmin h1 (by omega) (by omega)
        (by rw [hx', hcc2] at hcc; linarith) with rfl | ⟨rfl, hM⟩
    · left
      have : e' = (e.1, e.2 + 1) := by
        have := congrArg (fun z : ℤ × ℤ => z - (t' : ℤ) • v) hc
        simp only [add_sub_cancel_right] at this
        rw [← this]
        ext <;> simp <;> ring
      rw [← this]; exact he'
    · right; exact ⟨ht', by omega⟩
  · rintro (hx | ⟨ht1, hM⟩)
    · have := h.mem_of ht hx
      convert this using 1
      ext <;> simp <;> ring
    · have hne := MarkedInner.eq_ne_of_content h.conn he (by omega)
      refine (h.mem _).2 ⟨t + 1, ht1, ?_⟩
      have : ((e + (t : ℤ) • v).1, (e + (t : ℤ) • v).2 + 1) - ((t + 1 : ℕ) : ℤ) • v = sw E := by
        rw [h.hv, hne]; unfold vH
        ext <;> simp <;> ring
      rw [this]; exact sw_mem hE


theorem pred_mem_iff {t : ℕ} {e : ℤ × ℤ} (ht : t < j) (he : e ∈ E) :
    ((e + (t : ℤ) • v).1, (e + (t : ℤ) • v).2 - 1) ∈ C ↔
      (e.1, e.2 - 1) ∈ E ∨ (1 ≤ t ∧ content e = minContent E) := by
  have hE := h.conn.2.1
  have hq := h.period_pos
  have hcv := h.content_v
  have hmin := content_sw_le he
  have hmax := content_le_ne he
  rw [content_sw hE] at hmin
  rw [content_ne hE] at hmax
  constructor
  · intro hx
    obtain ⟨t', e', ht', he', hc⟩ := h.content_mem hx
    have hcc := congrArg content hc
    rw [content_add, MarkedInner.content_smul] at hcc
    have hcc2 : content (e + (t : ℤ) • v) = content e + t * content v := by
      rw [content_add, MarkedInner.content_smul]
    have h1 := content_sw_le he'
    have h2 := content_le_ne he'
    rw [content_sw hE] at h1
    rw [content_ne hE] at h2
    have hx' : content ((e + (t : ℤ) • v).1, (e + (t : ℤ) • v).2 - 1) =
        content (e + (t : ℤ) • v) - 1 := by simp [content]; ring
    rcases index_step_west (t := t) (t' := t') hq hmin h1 (by omega) (by omega)
        (by rw [hx', hcc2] at hcc; linarith) with rfl | ⟨rfl, hM⟩
    · left
      have : e' = (e.1, e.2 - 1) := by
        have := congrArg (fun z : ℤ × ℤ => z - (t' : ℤ) • v) hc
        simp only [add_sub_cancel_right] at this
        rw [← this]
        ext <;> simp <;> ring
      rw [← this]; exact he'
    · right; exact ⟨by omega, hM⟩
  · rintro (hx | ⟨ht1, hM⟩)
    · have := h.mem_of ht hx
      convert this using 1
      ext <;> simp <;> ring
    · have hsw := MarkedInner.eq_sw_of_content h.conn he hM
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      refine (h.mem _).2 ⟨s, by omega, ?_⟩
      have : ((e + ((s + 1 : ℕ) : ℤ) • v).1, (e + ((s + 1 : ℕ) : ℤ) • v).2 - 1) -
          (s : ℤ) • v = ne E := by
        rw [h.hv, hsw]; unfold vH
        ext <;> simp <;> ring
      rw [this]; exact ne_mem hE

theorem isEastEnd_iff {c : ℤ × ℤ} :
    IsEastEnd C c ↔ ∃ (t : ℕ) (e : ℤ × ℤ), t < j ∧ c = e + (t : ℤ) • v ∧ IsEastEnd E e ∧
      ¬ (t + 1 < j ∧ content e = maxContent E) := by
  constructor
  · rintro ⟨hc, hn⟩
    obtain ⟨t, e, ht, he, rfl⟩ := h.content_mem hc
    refine ⟨t, e, ht, rfl, ⟨he, fun h' => hn ((h.succ_mem_iff ht he).2 (Or.inl h'))⟩, fun h' =>
      hn ((h.succ_mem_iff ht he).2 (Or.inr h'))⟩
  · rintro ⟨t, e, ht, rfl, ⟨he, hn⟩, hn2⟩
    exact ⟨h.mem_of ht he, fun h' => by
      rcases (h.succ_mem_iff ht he).1 h' with h1 | h1
      · exact hn h1
      · exact hn2 h1⟩

theorem isWestEnd_iff {c : ℤ × ℤ} :
    IsWestEnd C c ↔ ∃ (t : ℕ) (e : ℤ × ℤ), t < j ∧ c = e + (t : ℤ) • v ∧ IsWestEnd E e ∧
      ¬ (1 ≤ t ∧ content e = minContent E) := by
  constructor
  · rintro ⟨hc, hn⟩
    obtain ⟨t, e, ht, he, rfl⟩ := h.content_mem hc
    refine ⟨t, e, ht, rfl, ⟨he, fun h' => hn ((h.pred_mem_iff ht he).2 (Or.inl h'))⟩, fun h' =>
      hn ((h.pred_mem_iff ht he).2 (Or.inr h'))⟩
  · rintro ⟨t, e, ht, rfl, ⟨he, hn⟩, hn2⟩
    exact ⟨h.mem_of ht he, fun h' => by
      rcases (h.pred_mem_iff ht he).1 h' with h1 | h1
      · exact hn h1
      · exact hn2 h1⟩


theorem content_translate_cell (e : ℤ × ℤ) (t : ℕ) :
    content (e + (t : ℤ) • v) = content e + t * content v := by
  rw [content_add, MarkedInner.content_smul]

theorem no_east {e : ℤ × ℤ} (he : e ∈ E) (hM : content e = maxContent E) : (e.1, e.2 + 1) ∉ E := by
  intro hx
  have := content_le_ne hx
  rw [content_ne h.conn.2.1] at this
  simp only [content] at this hM
  have h2 := hM
  omega

theorem no_west {e : ℤ × ℤ} (he : e ∈ E) (hM : content e = minContent E) : (e.1, e.2 - 1) ∉ E := by
  intro hx
  have := content_sw_le hx
  rw [content_sw h.conn.2.1] at this
  simp only [content] at this hM
  omega

/-- **The list `ξ` of the union** (`ProbeLists`): `{j q} ∪ ⋃_{t < j} ((ξ_E ∖ {q}) + t q)`. -/
theorem mem_betaX_union (x : ℤ) :
    x ∈ betaX C ↔ x = j * content v ∨
      ∃ (t : ℕ) (y : ℤ), t < j ∧ y ∈ betaX E ∧ y ≠ content v ∧ x = y + t * content v := by
  have hE := h.conn
  have hcv := h.content_v
  rw [mem_betaX_iff h.connC, h.minContent_C]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨t, e, ht, rfl, he, hn⟩ := h.isEastEnd_iff.1 hc
    have hy : content e + 1 - minContent E ∈ betaX E :=
      (mem_betaX_iff hE _).2 ⟨e, he, rfl⟩
    rw [h.content_translate_cell]
    by_cases hM : content e = maxContent E
    · left
      have : t + 1 = j := by
        by_contra hne
        exact hn ⟨by omega, hM⟩
      subst this
      push_cast; rw [hM]; nlinarith
    · right
      exact ⟨t, _, ht, hy, by omega, by ring⟩
  · rintro (rfl | ⟨t, y, ht, hy, hyq, rfl⟩)
    · have hj := h.hj
      refine ⟨ne E + ((j - 1 : ℕ) : ℤ) • v, h.isEastEnd_iff.2
        ⟨j - 1, ne E, by omega, rfl, ⟨ne_mem hE.2.1, h.no_east (ne_mem hE.2.1)
          (content_ne hE.2.1)⟩, fun h' => by omega⟩, ?_⟩
      rw [h.content_translate_cell, content_ne hE.2.1]
      push_cast [Nat.cast_sub hj]; linarith
    · obtain ⟨e, he, rfl⟩ := ((mem_betaX_iff hE _).1 hy)
      refine ⟨e + (t : ℤ) • v, h.isEastEnd_iff.2 ⟨t, e, ht, rfl, he, fun h' => ?_⟩, ?_⟩
      · apply hyq; omega
      · rw [h.content_translate_cell]; ring

/-- **The list `ζ` of the union**: `{0} ∪ ⋃_{t < j} ((ζ_E ∖ {0}) + t q)`. -/
theorem mem_betaY_union (y : ℤ) :
    y ∈ betaY C ↔ y = 0 ∨
      ∃ (t : ℕ) (z : ℤ), t < j ∧ z ∈ betaY E ∧ z ≠ 0 ∧ y = z + t * content v := by
  have hE := h.conn
  rw [mem_betaY_iff h.connC, h.minContent_C]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨t, e, ht, rfl, he, hn⟩ := h.isWestEnd_iff.1 hc
    have hz : content e - minContent E ∈ betaY E :=
      (mem_betaY_iff hE _).2 ⟨e, he, rfl⟩
    rw [h.content_translate_cell]
    by_cases hM : content e = minContent E
    · left
      have : t = 0 := by
        by_contra hne
        exact hn ⟨by omega, hM⟩
      subst this
      simp [hM]
    · right
      exact ⟨t, _, ht, hz, by omega, by ring⟩
  · rintro (rfl | ⟨t, z, ht, hz, hz0, rfl⟩)
    · have hj := h.hj
      refine ⟨sw E, h.isWestEnd_iff.2
        ⟨0, sw E, by omega, by simp, ⟨sw_mem hE.2.1, h.no_west (sw_mem hE.2.1)
          (content_sw hE.2.1)⟩, fun h' => by omega⟩, ?_⟩
      rw [content_sw hE.2.1]; ring
    · obtain ⟨e, he, rfl⟩ := ((mem_betaY_iff hE _).1 hz)
      refine ⟨e + (t : ℤ) • v, h.isWestEnd_iff.2 ⟨t, e, ht, rfl, he, fun h' => ?_⟩, ?_⟩
      · apply hz0; omega
      · rw [h.content_translate_cell]; ring

end UnionData

end Union


/-! ### The row probes at an empty mark -/

open MarkedInner in
/-- A well-formed mark of width zero is the empty mark. -/
theorem isEmptyMark_of_width {η : MarkedInner} (h : η.IsWellFormed) (hw : η.width = 0) :
    η.IsEmptyMark := by
  rcases h.2 with h1 | ⟨hne, hconn, -⟩
  · exact h1
  · exfalso
    have := SkewGluing.span_pos hconn
    unfold MarkedInner.width at hw
    omega

open MarkedInner in
/-- **The row probe is the union of `j` translates.**  For an empty mark,
`Row_j ∘_η U = ⋃_{t < j} (E + t v)`. -/
theorem unionData_rowProbe {η : MarkedInner} (hη : η.IsLegal) (hemp : η.IsEmptyMark) {j : ℕ}
    (hj : 1 ≤ j) : UnionData η.E η.v j (η.compose (rowCells 0 (j : ℤ))) := by
  have hwf := hη.1
  have hD : IsConnectedSkew (rowCells 0 (j : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast hj)
  refine ⟨hwf.1, hemp.2.1, hj, hη.isConnectedSkew_compose hD, fun x => ?_⟩
  have hne : (rowCells 0 (j : ℤ)).Nonempty := hD.2.1
  rw [mem_compose hne]
  have hcase := hemp.2.2
  constructor
  · rintro (⟨d, hd, hx⟩ | ⟨d, hd, hr, hx⟩)
    · obtain ⟨a, b⟩ := d
      rw [mem_rowCells] at hd
      obtain ⟨rfl, hb0, hbj⟩ := hd
      refine ⟨b.toNat, by omega, ?_⟩
      rw [mem_translate] at hx
      have : MarkedInner.origin η (rowCells 0 (j : ℤ)) (0, b) = (b.toNat : ℤ) • η.v := by
        unfold MarkedInner.origin
        rw [hcase]
        simp only [content, sub_zero, zero_smul, add_zero]
        rw [Int.toNat_of_nonneg hb0]
      rw [this] at hx; exact hx
    · unfold MarkedInner.SameRibbon at hr
      rw [hcase] at hr
      exact hr.2.elim
  · rintro ⟨t, ht, hx⟩
    refine Or.inl ⟨((0 : ℤ), (t : ℤ)), ?_, ?_⟩
    · rw [mem_rowCells]; exact ⟨rfl, by omega, by omega⟩
    · rw [mem_translate]
      have : MarkedInner.origin η (rowCells 0 (j : ℤ)) (0, (t : ℤ)) = (t : ℤ) • η.v := by
        unfold MarkedInner.origin
        rw [hcase]
        simp [content]
      rw [this]; exact hx

end SkewRibbonPeriod
