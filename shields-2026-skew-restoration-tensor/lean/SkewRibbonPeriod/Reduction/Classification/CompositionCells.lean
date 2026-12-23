-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/CompositionCells.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/CompositionCells.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/CompositionCells.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Classification.RibbonCellsShape

/-!
# The composition product is the empty-mark composite of ribbons

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal ...").

`emptyMark E` is the empty mark on `E`.  `compose_emptyMark_shape`: for ribbons of shapes
`(m, Cg)` and `(n, Ce)`, the empty-mark composite has the shape of weight `m * n` whose cut
`x` is an outer cut `x / n` at multiples of `n` and an inner cut `x % n` elsewhere.
`ribbonCells_compositionProduct`: the cell set of the composition product `γ ∘ ε` is a
translate of `(emptyMark (ribbonCells ε)).compose (ribbonCells γ)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation

/-- The empty mark on `E`. -/
def emptyMark (E : Diagram) : MarkedInner where
  E := E
  W := ∅
  v := vH E
  case := .a

theorem divmod_unique {n j c j' c' : ℕ} (hc : c < n) (hc' : c' < n)
    (h : j * n + c = j' * n + c') : j = j' ∧ c = c' := by
  have hj : j = j' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this
      omega
  subst hj
  exact ⟨rfl, by omega⟩

section Facts

variable {E : Diagram} {n : ℕ} {Ce : Finset ℕ}

theorem RibbonShape.content_mem (hE : RibbonShape E n Ce) {k : ℕ} (hk : k < n) :
    (k : ℤ) ∈ contents E := by
  obtain ⟨a, ha⟩ := hE.2.1 k hk
  exact mem_contents_iff.mpr ⟨a, ha⟩

theorem RibbonShape.minContent_eq (hE : RibbonShape E n Ce) (hn : 0 < n) : minContent E = 0 := by
  apply minContent_eq_of (by simpa using hE.content_mem hn)
  intro k' hk'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk'
  exact (hE.1 x hx).1

theorem RibbonShape.maxContent_eq (hE : RibbonShape E n Ce) (hn : 0 < n) :
    maxContent E = ((n - 1 : ℕ) : ℤ) := by
  apply maxContent_eq_of (hE.content_mem (by omega))
  intro k' hk'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk'
  have := (hE.1 x hx).2
  omega

theorem RibbonShape.diagLo_eq (hE : RibbonShape E n Ce) {k : ℕ} {a : ℤ} (ha : (a, a + k) ∈ E) :
    diagLo E k = a :=
  diagLo_eq_of ha (fun i hi => le_of_eq (hE.2.2.1 i a k hi ha).symm)

theorem RibbonShape.vH_eq (hE : RibbonShape E n Ce) (hn : 0 < n) {a0 aN : ℤ}
    (h0 : (a0, a0 + ((0 : ℕ) : ℤ)) ∈ E) (hN : (aN, aN + ((n - 1 : ℕ) : ℤ)) ∈ E) :
    vH E = (aN - a0, (aN - a0) + n) := by
  have hsw : sw E = (a0, a0) := by
    have := hE.diagLo_eq h0
    simp only [sw, hE.minContent_eq hn, Nat.cast_zero] at this ⊢
    rw [this]; simp
  have hne : ne E = (aN, aN + ((n - 1 : ℕ) : ℤ)) := by
    have := hE.diagLo_eq hN
    simp only [ne, hE.maxContent_eq hn] at this ⊢
    rw [this]
  unfold vH
  rw [hsw, hne]
  ext <;> simp <;> omega

end Facts

section Compose

variable {D E : Diagram} {m n : ℕ} {Cg Ce : Finset ℕ}

theorem origin_emptyMark (hE : RibbonShape E n Ce) (hn : 0 < n) {a0 aN : ℤ}
    (h0 : (a0, a0 + ((0 : ℕ) : ℤ)) ∈ E) (hN : (aN, aN + ((n - 1 : ℕ) : ℤ)) ∈ E)
    (D : Diagram) (d : ℤ × ℤ) :
    (emptyMark E).origin D d = (content d * (aN - a0) + d.1, content d * (aN - a0 + n) + d.1) := by
  have hv : (emptyMark E).v = (aN - a0, aN - a0 + n) := hE.vH_eq hn h0 hN
  unfold MarkedInner.origin
  simp only [emptyMark] at hv ⊢
  rw [hv]
  ext <;> simp [eCell]

theorem compose_emptyMark_forward (hD : RibbonShape D m Cg) (hE : RibbonShape E n Ce)
    (hm : 0 < m) (hn : 0 < n) {a0 aN : ℤ}
    (h0 : (a0, a0 + ((0 : ℕ) : ℤ)) ∈ E) (hN : (aN, aN + ((n - 1 : ℕ) : ℤ)) ∈ E)
    {x : ℤ × ℤ} (hx : x ∈ (emptyMark E).compose D) :
    ∃ (j c : ℕ) (dj ec : ℤ), j < m ∧ c < n ∧ (dj, dj + j) ∈ D ∧ (ec, ec + c) ∈ E ∧
      x = (ec + j * (aN - a0) + dj, ec + j * (aN - a0) + dj + ((j * n + c : ℕ) : ℤ)) := by
  have hDne : D.Nonempty := by
    obtain ⟨a, ha⟩ := hD.2.1 0 hm
    exact ⟨_, ha⟩
  rw [MarkedInner.compose_of_ordinary hDne (by simp [AttachCase.IsMixed, emptyMark])] at hx
  obtain ⟨⟨d1, d2⟩, hd, hxd⟩ := hx
  rw [mem_translate, origin_emptyMark hE hn h0 hN] at hxd
  have hdc := hD.1 _ hd
  simp only [content] at hdc
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = d2 - d1 := ⟨(d2 - d1).toNat, by omega⟩
  obtain ⟨y1, y2⟩ := x
  simp only [content, Prod.mk_sub_mk] at hxd
  have hyc := hE.1 _ hxd
  simp only [content] at hyc
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = y2 - ((d2 - d1) * (aN - a0 + n) + d1) -
      (y1 - ((d2 - d1) * (aN - a0) + d1)) := ⟨_, Int.toNat_of_nonneg hyc.1⟩
  have hd2 : d2 = d1 + j := by omega
  subst hd2
  have hjd : d1 + j - d1 = (j : ℤ) := by ring
  rw [hjd] at hxd hc hyc
  refine ⟨j, c, d1, y1 - ((j : ℤ) * (aN - a0) + d1), by omega, by omega, ?_, ?_, ?_⟩
  · exact hd
  · have : y1 - ((j : ℤ) * (aN - a0) + d1) + c = y2 - ((j : ℤ) * (aN - a0 + n) + d1) := by
      linarith
    rw [this]
    exact hxd
  · push_cast
    ext
    · simp only; ring
    · simp only; linarith

theorem compose_emptyMark_backward (hD : RibbonShape D m Cg) (hE : RibbonShape E n Ce)
    (hm : 0 < m) (hn : 0 < n) {a0 aN : ℤ}
    (h0 : (a0, a0 + ((0 : ℕ) : ℤ)) ∈ E) (hN : (aN, aN + ((n - 1 : ℕ) : ℤ)) ∈ E)
    {j c : ℕ} {dj ec : ℤ} (hj : (dj, dj + j) ∈ D) (hc : (ec, ec + c) ∈ E) :
    (ec + j * (aN - a0) + dj, ec + j * (aN - a0) + dj + ((j * n + c : ℕ) : ℤ)) ∈
      (emptyMark E).compose D := by
  have hDne : D.Nonempty := ⟨_, hj⟩
  rw [MarkedInner.compose_of_ordinary hDne (by simp [AttachCase.IsMixed, emptyMark])]
  refine ⟨(dj, dj + j), hj, ?_⟩
  rw [mem_translate, origin_emptyMark hE hn h0 hN]
  simp only [content, Prod.mk_sub_mk]
  have e : dj + (j : ℤ) - dj = j := by ring
  rw [e]
  have e3 : (ec + (j : ℤ) * (aN - a0) + dj - ((j : ℤ) * (aN - a0) + dj),
      ec + (j : ℤ) * (aN - a0) + dj + ((j * n + c : ℕ) : ℤ) -
        ((j : ℤ) * (aN - a0 + n) + dj)) = (ec, ec + c) := by
    ext
    · simp only; ring
    · simp only; push_cast; ring
  show _ ∈ E
  rw [e3]
  exact hc

theorem compose_emptyMark_decomp (hD : RibbonShape D m Cg) (hE : RibbonShape E n Ce)
    (hm : 0 < m) (hn : 0 < n) {a0 aN : ℤ}
    (h0 : (a0, a0 + ((0 : ℕ) : ℤ)) ∈ E) (hN : (aN, aN + ((n - 1 : ℕ) : ℤ)) ∈ E)
    {a : ℤ} {K : ℕ} (hx : (a, a + (K : ℤ)) ∈ (emptyMark E).compose D) :
    ∃ (j c : ℕ) (dj ec : ℤ), j < m ∧ c < n ∧ (dj, dj + j) ∈ D ∧ (ec, ec + c) ∈ E ∧
      K = j * n + c ∧ a = ec + j * (aN - a0) + dj := by
  obtain ⟨j, c, dj, ec, hj, hc, h1, h2, h3⟩ := compose_emptyMark_forward hD hE hm hn h0 hN hx
  simp only [Prod.mk.injEq] at h3
  refine ⟨j, c, dj, ec, hj, hc, h1, h2, ?_, h3.1⟩
  have : (K : ℤ) = ((j * n + c : ℕ) : ℤ) := by omega
  exact_mod_cast this

theorem compose_emptyMark_shape (hD : RibbonShape D m Cg) (hE : RibbonShape E n Ce)
    (hm : 0 < m) (hn : 0 < n) :
    RibbonShape ((emptyMark E).compose D) (m * n)
      ((Finset.range (m * n)).filter
        (fun x => if x % n = 0 then x / n ∈ Cg else x % n ∈ Ce)) := by
  obtain ⟨a0, h0⟩ := hE.2.1 0 hn
  obtain ⟨aN, hN⟩ := hE.2.1 (n - 1) (by omega)
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x1, x2⟩ hx
    obtain ⟨j, c, dj, ec, hj, hc, -, -, h3⟩ := compose_emptyMark_forward hD hE hm hn h0 hN hx
    simp only [Prod.mk.injEq] at h3
    have h4 := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at h4
    simp only [content]
    constructor <;> push_cast <;> [skip; skip] <;> omega
  · intro k hk
    have hj : k / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hk
    have hc : k % n < n := Nat.mod_lt _ hn
    obtain ⟨dj, hdj⟩ := hD.2.1 (k / n) hj
    obtain ⟨ec, hec⟩ := hE.2.1 (k % n) hc
    have := compose_emptyMark_backward hD hE hm hn h0 hN hdj hec
    refine ⟨ec + (k / n : ℕ) * (aN - a0) + dj, ?_⟩
    have hk' : k / n * n + k % n = k := Nat.div_add_mod' k n
    rw [hk'] at this
    exact this
  · intro a a' K hx hx'
    obtain ⟨j, c, dj, ec, hj, hc, h1, h2, hK, ha⟩ := compose_emptyMark_decomp hD hE hm hn h0 hN hx
    obtain ⟨j', c', dj', ec', hj', hc', h1', h2', hK', ha'⟩ :=
      compose_emptyMark_decomp hD hE hm hn h0 hN hx'
    obtain ⟨rfl, rfl⟩ := divmod_unique hc hc' (hK.symm.trans hK')
    have e1 := hD.2.2.1 _ _ _ h1 h1'
    have e2 := hE.2.2.1 _ _ _ h2 h2'
    rw [ha, ha', e1, e2]
  · rintro a K hx hK
    obtain ⟨j, c, dj, ec, hj, hc, h1, h2, rfl, ha⟩ :=
      compose_emptyMark_decomp hD hE hm hn h0 hN hx
    obtain ⟨r, hr⟩ : ∃ r, m = j + 1 + r := ⟨m - (j + 1), by omega⟩
    have hmn_eq : m * n = j * n + n + r * n := by rw [hr]; ring
    have hX : m * n - 1 - (j * n + c) = r * n + (n - 1 - c) := by omega
    have hdm : (r * n + (n - 1 - c)) / n = r ∧ (r * n + (n - 1 - c)) % n = n - 1 - c := by
      rw [Nat.div_mod_unique hn]
      exact ⟨by ring, by omega⟩
    have hrm : r = m - 1 - j := by omega
    by_cases hc1 : c + 1 < n
    · -- the next cell lies in the same copy of E
      have hne : n - 1 - c ≠ 0 := by omega
      have hmem : m * n - 1 - (j * n + c) ∈ (Finset.range (m * n)).filter
          (fun x => if x % n = 0 then x / n ∈ Cg else x % n ∈ Ce) ↔ n - 1 - c ∈ Ce := by
        rw [hX, Finset.mem_filter, Finset.mem_range, hdm.1, hdm.2, if_neg hne]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨by omega, h⟩
      have hstep := hE.2.2.2 ec c h2 hc1
      have hcell := compose_emptyMark_backward hD hE hm hn h0 hN h1 hstep
      by_cases hP : n - 1 - c ∈ Ce
      · rw [if_pos (hmem.mpr hP)]
        rw [if_pos hP] at hcell
        convert hcell using 2
        · rw [ha]; ring
        · rw [ha]; push_cast; ring
      · rw [if_neg (fun h => hP (hmem.mp h))]
        rw [if_neg hP] at hcell
        convert hcell using 2
        · rw [ha]; ring
        · rw [ha]; push_cast; ring
    · -- the next cell starts the next copy of E
      have hcn : c = n - 1 := by omega
      subst hcn
      have hrpos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h
          simp at hmn_eq
          omega
        · exact h
      have hjm : j + 1 < m := by omega
      have hX0 : m * n - 1 - (j * n + (n - 1)) = r * n := by omega
      have hmem : m * n - 1 - (j * n + (n - 1)) ∈ (Finset.range (m * n)).filter
          (fun x => if x % n = 0 then x / n ∈ Cg else x % n ∈ Ce) ↔ m - 1 - j ∈ Cg := by
        rw [hX0, Finset.mem_filter, Finset.mem_range, Nat.mul_mod_left,
          Nat.mul_div_cancel _ hn, hrm.symm]
        simp only [if_true]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          have : 0 < n := hn
          nlinarith
      have haN : ec = aN := hE.2.2.1 _ _ _ h2 hN
      have hstep := hD.2.2.2 dj j h1 hjm
      have hcell := compose_emptyMark_backward hD hE hm hn h0 hN hstep h0
      by_cases hP : m - 1 - j ∈ Cg
      · rw [if_pos (hmem.mpr hP)]
        rw [if_pos hP] at hcell
        convert hcell using 2
        · rw [ha, haN]; push_cast; ring
        · rw [ha, haN]; push_cast; ring_nf; omega
      · rw [if_neg (fun h => hP (hmem.mp h))]
        rw [if_neg hP] at hcell
        convert hcell using 2
        · rw [ha, haN]; push_cast; ring
        · rw [ha, haN]; push_cast; ring_nf; omega

end Compose

theorem properCuts_compositionProduct {m n : ℕ} (γ : Composition m) (ε : Composition n) :
    properCuts (compositionProduct γ ε) = (Finset.range (m * n)).filter
      (fun x => if x % n = 0 then x / n ∈ properCuts γ else x % n ∈ properCuts ε) := by
  ext x
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := properCuts_bounds _ x hx
    exact ⟨h2, (compositionProduct_cuts γ ε x h1 h2).mp hx⟩
  · rintro ⟨h2, h3⟩
    have h1 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h
        simp at h3
        exact absurd (properCuts_bounds γ 0 h3).1 (lt_irrefl 0)
      · exact h
    exact (compositionProduct_cuts γ ε x h1 h2).mpr h3

/-- The cell set of the composition product `γ ∘ ε` is the empty-mark composite of the ribbons,
up to translation. -/
theorem ribbonCells_compositionProduct {m n : ℕ} (γ : Composition m) (ε : Composition n)
    (hm : 0 < m) (hn : 0 < n) :
    ∃ t : ℤ, ribbonCells (compositionProduct γ ε) (Nat.mul_pos hm hn) =
      translate (t, t) ((emptyMark (ribbonCells ε hn)).compose (ribbonCells γ hm)) := by
  have hX := compose_emptyMark_shape (ribbonShape_ribbonCells γ hm) (ribbonShape_ribbonCells ε hn)
    hm hn
  have hY := ribbonShape_ribbonCells (compositionProduct γ ε) (Nat.mul_pos hm hn)
  rw [properCuts_compositionProduct] at hY
  exact hX.exists_translate (Nat.mul_pos hm hn) hY

end SkewRibbonPeriod
