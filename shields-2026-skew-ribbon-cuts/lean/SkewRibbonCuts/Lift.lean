/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Positions

/-!
# Window balance on sampled ribbons

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `sec:sampling` (`eq:window`, `prop:lift`).

Two ribbons `F, H` of weight `N = d n` agree off the `d`-grid.  Their samples are
`P_i = F_{d i}`, `Q_i = H_{d i}` (`sampleCuts`), and the sampled cell `b` carries the common
internal word `Z_b` (`internalWord`).  The window of the sampled gap of length `n - t` starting at
`a` is `W_t(a) = (Z_a, …, Z_{a + n - t - 1})`; equality of windows is `windowFam`.

`prop:lift`, conditions (i)–(iii): the sampled contexts balance by the windows (`LiftI`); the
internal words repeat at every birth (`LiftII`); the internal word is constant on the components of
`H_{n-1}` (`LiftIII`).  They are equivalent for samples with equal inventories
(`liftI_iff_liftII`, `liftII_iff_liftIII`), by `thm:positions`(i).

Sorry-free.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- The sample `P_i = F_{d i}`, `1 ≤ i < n`, of a ribbon of weight `d n`. -/
def sampleCuts (d n : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (Finset.Ioo 0 n).filter fun i => d * i ∈ F

lemma sampleCuts_isCutSet (d n : ℕ) (F : Finset ℕ) : IsCutSet n (sampleCuts d n F) :=
  fun _ hx => (Finset.mem_filter.1 hx).1

/-- The hypotheses of `prop:lift`: ribbons `F, H` of weight `d n` agreeing off the `d`-grid, whose
samples have equal inventories. -/
structure LiftHyp (d n : ℕ) (F H : Finset ℕ) : Prop where
  hd : 0 < d
  hn : 0 < n
  hF : IsCutSet (d * n) F
  hH : IsCutSet (d * n) H
  agree : ∀ x, 0 < x → x < d * n → ¬ d ∣ x → (x ∈ F ↔ x ∈ H)
  inv : G n (sampleCuts d n F) = G n (sampleCuts d n H)

lemma LiftHyp.pos {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) :
    PositionHyp n (sampleCuts d n F) (sampleCuts d n H) :=
  ⟨h.hn, sampleCuts_isCutSet d n F, sampleCuts_isCutSet d n H, h.inv⟩

/-- The internal word `Z_b = (F_{db+1}, …, F_{db+d-1})` of the sampled cell `b`. -/
def internalWord (d : ℕ) (F : Finset ℕ) (b : ℕ) : List Bool :=
  (List.range (d - 1)).map fun k => decide (d * b + k + 1 ∈ F)

/-- Equality of the windows `W_t(a) = W_t(b)`, `W_t(a) = (Z_a, …, Z_{a + n - t - 1})`. -/
def windowFam (d n : ℕ) (F : Finset ℕ) : Fam := fun t a b =>
  ∀ i < n - t, internalWord d F (a + i) = internalWord d F (b + i)

/-- `prop:lift`(i): the sampled contexts balance by the windows. -/
def LiftI (d n : ℕ) (F H : Finset ℕ) : Prop :=
  BalancedThrough n (sampleCuts d n F) (sampleCuts d n H) (windowFam d n F) (n - 1)

/-- `prop:lift`(ii): for every birth `t` of the samples, `Z_b = Z_{b+t}` for `0 ≤ b < n - t`. -/
def LiftII (d n : ℕ) (F H : Finset ℕ) : Prop :=
  ∀ t ∈ births (sampleCuts d n F) (sampleCuts d n H) (n - 1), ∀ b < n - t,
    internalWord d F b = internalWord d F (b + t)

/-- `prop:lift`(iii): `Z` is constant on each component of `H_{n-1}` of the samples. -/
def LiftIII (d n : ℕ) (F H : Finset ℕ) : Prop :=
  ∀ a b, a ≤ n - 1 → b ≤ n - 1 →
    Reach (births (sampleCuts d n F) (sampleCuts d n H) (n - 1)) (n - 1) a b →
      internalWord d F a = internalWord d F b

namespace windowFam

variable {d n : ℕ} {F : Finset ℕ}

lemma refl (t a : ℕ) : windowFam d n F t a a := fun _ _ => rfl

lemma symm {t a b : ℕ} (h : windowFam d n F t a b) : windowFam d n F t b a :=
  fun i hi => (h i hi).symm

lemma trans {t a b c : ℕ} (h : windowFam d n F t a b) (h' : windowFam d n F t b c) :
    windowFam d n F t a c :=
  fun i hi => (h i hi).trans (h' i hi)

end windowFam

section Equivalences

variable {d n : ℕ} {F H : Finset ℕ}

/-- The windows are equal along every path of `H_t`, when `Z` repeats at the births. -/
lemma windowFam_of_reach (h : LiftII d n F H) {t a b : ℕ} (ht : t ≤ n - 1)
    (hab : Reach (births (sampleCuts d n F) (sampleCuts d n H) t) t a b) :
    windowFam d n F t a b := by
  induction hab with
  | refl => exact windowFam.refl _ _
  | @tail x y _ hxy ih =>
    refine ih.trans ?_
    obtain ⟨hx, hy, e, he, hxe⟩ := hxy
    have hmem : e ∈ births (sampleCuts d n F) (sampleCuts d n H) (n - 1) :=
      births_mono ht he
    have hle := (births_subset he).2
    have key : ∀ u, u + e ≤ t → windowFam d n F t u (u + e) := by
      intro u hu i hi
      have := h e hmem (u + i) (by omega)
      rw [this]
      congr 1
      omega
    rcases hxe with hxe | hxe
    · subst hxe; exact key x hy
    · subst hxe; exact (key y hx).symm

open Classical in
/-- `prop:lift`, (ii) implies (i). -/
theorem liftI_of_liftII (hn : 0 < n) (hG : G n (sampleCuts d n F) = G n (sampleCuts d n H))
    (h : LiftII d n F H) : LiftI d n F H := by
  intro t ht M a hat
  have htn : t < n := by omega
  rw [classCount_eq_ctx (sampleCuts_isCutSet d n F) htn,
    classCount_eq_ctx (sampleCuts_isCutSet d n H) htn]
  have hclosed : IsClosed (births (sampleCuts d n F) (sampleCuts d n H) t) t
      ((range (t + 1)).filter (windowFam d n F t a)) := by
    refine ⟨Finset.filter_subset _ _, fun x hx y hy hxy => ?_⟩
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_range.2 (by omega),
      hx.2.trans (windowFam_of_reach h ht hxy)⟩
  rw [ctx_balanced (sampleCuts_isCutSet d n F) (sampleCuts_isCutSet d n H) hG htn hclosed]

/-- `prop:lift`, (i) implies (ii). -/
theorem liftII_of_liftI (hn : 0 < n) (hG : G n (sampleCuts d n F) = G n (sampleCuts d n H))
    (h : LiftI d n F H) : LiftII d n F H := by
  have hpos : PositionHyp n (sampleCuts d n F) (sampleCuts d n H) :=
    ⟨hn, sampleCuts_isCutSet d n F, sampleCuts_isCutSet d n H, hG⟩
  have hpart : IsPartitionThrough (windowFam d n F) (n - 1) := by
    intro t _
    refine ⟨fun a _ => windowFam.refl _ _, fun a _ b _ h => windowFam.symm h,
      fun a _ b _ c _ h h' => windowFam.trans h h'⟩
  have hcoh : CoherentThrough (windowFam d n F) (n - 1) := by
    intro t _ t' ht' htt a _ b _ hab s hs i hi
    have := hab (s + i) (by omega)
    rw [show a + s + i = a + (s + i) by omega, show b + s + i = b + (s + i) by omega]
    exact this
  have hle := finest_le hpos (by omega : n - 1 < n) hpart hcoh h
  intro t ht b hb
  have htb := births_subset ht
  have htt : t ∈ births (sampleCuts d n F) (sampleCuts d n H) t := mem_births_self ht
  have h0t : finest (sampleCuts d n F) (sampleCuts d n H) t 0 t :=
    Relation.ReflTransGen.single ⟨by omega, le_refl _, t, htt, Or.inl (by omega)⟩
  have := hle t htb.2 0 (by omega) t le_rfl h0t b (by omega)
  rw [zero_add, add_comm t b] at this
  exact this

theorem liftI_iff_liftII (hn : 0 < n) (hG : G n (sampleCuts d n F) = G n (sampleCuts d n H)) :
    LiftI d n F H ↔ LiftII d n F H :=
  ⟨liftII_of_liftI hn hG, liftI_of_liftII hn hG⟩

/-- `prop:lift`, (ii) and (iii) are equivalent. -/
theorem liftII_iff_liftIII (hn : 0 < n) : LiftII d n F H ↔ LiftIII d n F H := by
  constructor
  · intro h a b ha hb hab
    have := windowFam_of_reach h (le_refl (n - 1)) hab
    have := this 0 (by omega)
    simpa using this
  · intro h t ht b hb
    have htb := births_subset ht
    have hedge : Reach (births (sampleCuts d n F) (sampleCuts d n H) (n - 1)) (n - 1) b (b + t) :=
      Relation.ReflTransGen.single ⟨by omega, by omega, t, ht, Or.inl rfl⟩
    exact h b (b + t) (by omega) (by omega) hedge

end Equivalences

end SkewRibbonCuts
