/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/UnitSource.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChartSplit
import SkewRestorationClock.Ribbon.Homog.UnitStarts

/-!
# The splits of the source for the units

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`: "include the isolated unit as a color of span
zero"): the estimates of `source_split_bound` for the unit color (`startsColor e 1`, span `0`).
Reflection of the units is `startsUnit_turn_iff` and the neutral head lists are
`neutral_unit_lists`; the rest is the argument for a color of span `σ` with `σ = 0`.

* `beyond_hx_unit`, `beyond_suffix_unit`: the lists beyond the private interval and the suffix lists
  of the initial head;
* `private_window_reflect_unit`: the starts of the first private window reflect;
* `source_split_bound_unit`, `chart_split_bound_unit`: every split of order `rp + rn + n + 1` of the
  source has degree at least `C_* = p + w`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words

section Reflection

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- The reflection of the units, in the form of `startsColor_turn_iff` with `σ = 0`. -/
theorem startsUnit_turn_iff
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (a' : ℕ) :
    a' ∈ startsColor (turnPair e) 1 ↔
      ∃ a ∈ startsColor e 1, a + 0 ≤ m ∧ a' = m - 0 - a := by
  rw [mem_startsUnit_turn he hweak]
  simp only [add_zero, Nat.sub_zero]

/-- A unit before a cut ends before the cut. -/
theorem startUnit_add_lt (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a D : ℕ}
    (ha : a ∈ startsColor e 1)
    (hcut : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < D → ((e c : Fin (m + 1)) : ℕ) < D) (haD : a < D) :
    a + 0 < D := by omega

end Reflection

section Local

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I} {a w : ℕ}

open Classical in
/-- **`hx` and `hxbig`.**  The starts of `f` in the head at `p` are `p +` the starts of the local board
`fN`; the increasing list `x` of the starts of `f` beyond the private interval is `C_*` minus the
reversed list `z` of the starts of the reflected local board `turnPair fN`, and every later start is
beyond `p + w`. -/
theorem beyond_hx_unit {p w : ℕ}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))  (hwp : p + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p → ((e c : Fin (m + 1)) : ℕ) < p)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < p + (w + 1))
    {qf q : ℕ} {x z : ℕ → ℕ} (hx : Enum (startsColor e 1) qf x)
    (hz : Enum (startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) 1) q z) :
    (∀ β, 1 ≤ β → β ≤ q →
      x (((startsColor e 1).filter fun t => t < p).card + β) + z (q + 1 - β) = p + w - 0) ∧
    (∀ i, ((startsColor e 1).filter fun t => t < p).card + q < i → i ≤ qf →
      p + w - 0 ≤ x i) := by
  have hwin := hwin_of_balanced hweak hb1 hb2
  have heN := fun (c d : Finset.univ.filter fun j => winEmb p w hwp j ∈ C)
    (h : ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1))) => winPair_mono hwp he hwin c d h
  have hwN := fun (c : Finset.univ.filter fun j => winEmb p w hwp j ∈ C) =>
    winPair_weak hweak hwp hwin c
  have hlt : ∀ {m' : ℕ} {C' I' : Finset (Fin (m' + 1))} {e' : C' ≃ I'} {s : Lambda} {u : ℕ},
      u ∈ startsColor e' s → u < m' + 1 := fun hu => by
    rw [mem_startsColor] at hu
    obtain ⟨c, -, rfl⟩ := hu; exact c.1.2
  have hiff := startsUnit_turn_iff (e := headBoard e hweak hwp hb1 hb2) heN hwN
  have hf : ∀ u ∈ startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) 1, 0 ≤ u → u < w + 1 →
      ∃ t ∈ startsColor e 1, p ≤ t ∧ t < p + (w + 1) ∧ t + u = p + w - 0 := by
    intro u hu _ hu1
    rw [hiff u] at hu
    obtain ⟨y, hy, hle, rfl⟩ := hu
    have := (startsColor_window hwp hwin hb1 hb2 1 (p + y)).mpr ⟨y, hy, rfl⟩
    exact ⟨p + y, this.1, this.2.1, this.2.2, by omega⟩
  have hb : ∀ t ∈ startsColor e 1, p ≤ t → t < p + (w + 1) →
      ∃ u ∈ startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) 1, 0 ≤ u ∧ u < w + 1 ∧
        t + u = p + w - 0 := by
    intro t ht h1 h2
    obtain ⟨y, hy, rfl⟩ := (startsColor_window hwp hwin hb1 hb2 1 t).mp ⟨ht, h1, h2⟩
    have hend := startUnit_add_lt he hweak ht hb2 h2
    refine ⟨w - 0 - y, ?_, by omega, by omega, by omega⟩
    rw [hiff]
    exact ⟨y, hy, by omega, rfl⟩
  obtain ⟨N₁, N₂, n, hN₁, hN₂, hn2, hn1, H⟩ := enum_reflect hx hz (by omega : p ≤ p + (w + 1))
    (by omega : 0 ≤ w + 1) hf hb
  have hN₂0 : N₂ = 0 := by
    rw [hN₂]; simp
  have hnq : n = q := by
    rw [hn2, ← hz.card]
    congr 1
    ext u
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by omega, hlt h⟩
  subst hN₂0
  refine ⟨fun β hβ1 hβq => ?_, fun i hi hiq => ?_⟩
  · have := H β hβ1 (by omega)
    rw [hnq, hN₁] at this
    rwa [zero_add] at this
  · obtain ⟨Nd, hNdq, hNd, hiff⟩ := hx.below (p + (w + 1))
    have hcb := card_below_add (startsColor e 1) (by omega : p ≤ p + (w + 1))
    rw [← hNd, ← hN₁, ← hn1, hnq] at hcb
    have : ¬ (x i < p + (w + 1)) := by
      rw [hiff i (by omega) hiq]; omega
    omega

end Local

section Suffix

variable {m : ℕ} {C I C' I' : Finset (Fin (m + 1))}

open Classical in
/-- **`hx'` and `h0`.**  The increasing list `x'` of the starts of `g` in the initial head is the
suffix `z_{q - r₂ + l}` of the list `z` of the reflected neutral head (when the index is positive),
and `q ≤ r₂` unless `q = r₂ + 1` with `z_1 = 0`. -/
theorem beyond_suffix_unit {p w : ℕ} (e : C ≃ I) (g : C' ≃ I')
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (heg : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((g c : Fin (m + 1)) : ℕ) < ((g d : Fin (m + 1)) : ℕ))
    (hwg : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((g c : Fin (m + 1)) : ℕ))  (hwp : p + (w + 1) ≤ m + 1) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p → ((e c : Fin (m + 1)) : ℕ) < p)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < p + (w + 1))
    (hb2g : ∀ c : C', ((c : Fin (m + 1)) : ℕ) < 0 + (w + 1) →
      ((g c : Fin (m + 1)) : ℕ) < 0 + (w + 1)) {a : ℕ}
    (halt : Alt (boardFlags (headBoard g hwg hw0 (fun c hc => by omega) hb2g))
      (boardFlags (turnPair (headBoard e hweak hwp hb1 hb2))) a)
    (h0I : (0 : Fin (w + 1)) ∉ winSel 0 w hw0 C')
    {qg q : ℕ} {x' z : ℕ → ℕ} (hx' : Enum (startsColor g 1) qg x')
    (hz : Enum (startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) 1) q z) :
    (∀ l, 1 ≤ l → l ≤ ((startsColor g 1).filter fun t => t < w + 1).card →
      ((startsColor g 1).filter fun t => t < w + 1).card < q + l →
      x' l = z (q + l - ((startsColor g 1).filter fun t => t < w + 1).card)) ∧
    (((startsColor g 1).filter fun t => t < w + 1).card + 1 ≤ q →
      ((startsColor g 1).filter fun t => t < w + 1).card + 1 = q ∧ z 1 = 0) := by
  have hb1g : ∀ c : C', ((c : Fin (m + 1)) : ℕ) < 0 → ((g c : Fin (m + 1)) : ℕ) < 0 :=
    fun c hc => by omega
  have hwing := hwin_of_balanced hwg hb1g hb2g
  have hwin := hwin_of_balanced hweak hb1 hb2
  have heN := fun (c d : Finset.univ.filter fun j => winEmb p w hwp j ∈ C)
    (h : ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1))) => winPair_mono hwp he hwin c d h
  have hwN := fun (c : Finset.univ.filter fun j => winEmb p w hwp j ∈ C) =>
    winPair_weak hweak hwp hwin c
  have heI := fun (c d : Finset.univ.filter fun j => winEmb 0 w hw0 j ∈ C')
    (h : ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1))) => winPair_mono hw0 heg hwing c d h
  have hwI := fun (c : Finset.univ.filter fun j => winEmb 0 w hw0 j ∈ C') =>
    winPair_weak hwg hw0 hwing c
  have heT := fun (c d : (winSel p w hwp I).map Fin.revPerm.toEmbedding)
    (h : ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1))) =>
    turnPair_mono (headBoard e hweak hwp hb1 hb2) heN c d h
  have hwT := fun (c : (winSel p w hwp I).map Fin.revPerm.toEmbedding) =>
    turnPair_weak (headBoard e hweak hwp hb1 hb2) hwN c
  -- local list of the initial head
  obtain ⟨y, hy⟩ := Enum.exists (startsColor (headBoard g hwg hw0 (fun c hc => by omega) hb2g) 1)
  set gI := headBoard g hwg hw0 (fun c hc => by omega) hb2g with hgI
  have hcardI : ((startsColor g 1).filter fun t => t < w + 1).card = (startsColor gI 1).card := by
    have h1 : ((startsColor g 1).filter fun t => 0 ≤ t ∧ t < 0 + (w + 1)).card =
        (startsColor gI 1).card := card_starts_window hw0 hwing hb1g hb2g 1
    rw [← h1]
    congr 1
    ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩
  have hxy : ∀ l, 1 ≤ l → l ≤ (startsColor gI 1).card → x' l = y l := by
    intro l hl1 hl2
    obtain ⟨N, n, hN, hn, H⟩ := hx'.window (by omega : 0 ≤ w + 1)
    have hN0 : N = 0 := by rw [hN]; simp
    have hT : (startsColor g 1).filter (fun t => 0 ≤ t ∧ t < w + 1) = startsColor gI 1 := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ht, -, h2⟩
        obtain ⟨y', hy', rfl⟩ := (startsColor_window hw0 hwing hb1g hb2g 1 t).mp ⟨ht, by omega, by omega⟩
        have hy'' : y' ∈ startsColor gI 1 := hy'
        simpa using hy''
      · intro ht
        have hlt : t < w + 1 := by
          rw [mem_startsColor] at ht
          obtain ⟨c, -, rfl⟩ := ht; exact c.1.2
        have := (startsColor_window hw0 hwing hb1g hb2g 1 (0 + t)).mpr ⟨t, (ht : t ∈ startsColor (winPair hw0 g hwing) 1), rfl⟩
        rw [zero_add] at this
        exact ⟨this.1, by omega, hlt⟩
    have hn' : n = (startsColor gI 1).card := by rw [hn, hT]
    obtain ⟨hq, hmem, hrank⟩ := H l hl1 (by omega)
    rw [hN0, zero_add] at hq hmem hrank
    rw [hT] at hmem hrank
    exact (hy.eq_of_rank hmem hl1 (by omega) hrank).symm
  -- the suffix lists
  obtain ⟨hsuf, hcnt⟩ := neutral_unit_lists gI (turnPair (headBoard e hweak hwp hb1 hb2)) heI hwI heT hwT
    halt h0I
  have hcz : (startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) 1).card = q := hz.card
  rw [hcardI]
  refine ⟨fun l hl1 hl2 hl3 => ?_, fun hq => ?_⟩
  · have := hsuf l hl1 (by rw [hy.length_sort]; exact hl2) (by rw [hy.length_sort, hz.length_sort]; exact hl3)
    rw [hy.length_sort, hz.length_sort] at this
    rw [hy.sort_getElem hl1 (by omega), hz.sort_getElem (by omega) (by omega)] at this
    rw [hxy l hl1 hl2]
    exact Option.some.inj this
  · rw [hcz] at hcnt
    rcases hcnt with h | ⟨h1, h2⟩
    · omega
    · refine ⟨h1.symm, ?_⟩
      have h2' := h2
      rw [hz.2] at h2'
      obtain ⟨j, hj, hj0⟩ := Finset.mem_image.mp h2'
      obtain ⟨hj1, hjq⟩ := Finset.mem_Icc.mp hj
      rcases (show 1 ≤ j from hj1).lt_or_eq with hlt | heq
      · have := hz.1 1 j le_rfl hlt hjq; omega
      · rw [← heq] at hj0; exact hj0


end Suffix

section Private

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- **The starts of the first private window of the reading `-`.** -/
theorem private_window_reflect_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))  {w L J : ℕ} (hm : m = J + (w + 1 + L + 1) + w)
    (hcutP : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < w + 1 + L + 1 →
      ((e c : Fin (m + 1)) : ℕ) < w + 1 + L + 1)
    (hcutD : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < J + (w + 1))
    (hrep : ∀ y, y < L + 1 → (w + 1 + y ∈ startsColor e 1 ↔ J + (w + 1) + y ∈ startsColor e 1)) :
    (∀ u ∈ startsColor e 1, w + 1 ≤ u → u < w + 1 + L + 1 →
      ∃ t ∈ startsColor (turnPair e) 1, w + 1 ≤ t ∧ t < w + 1 + L + 1 ∧
        t + u = (w + 1 + L + 1) + w - 0) ∧
    (∀ t ∈ startsColor (turnPair e) 1, w + 1 ≤ t → t < w + 1 + L + 1 →
      ∃ u ∈ startsColor e 1, w + 1 ≤ u ∧ u < w + 1 + L + 1 ∧
        t + u = (w + 1 + L + 1) + w - 0) := by
  constructor
  · intro u hu h1 h2
    have hend := startUnit_add_lt he hweak hu hcutP h2
    have hu' : J + u ∈ startsColor e 1 := by
      have := (hrep (u - (w + 1)) (by omega)).mp (by rwa [show w + 1 + (u - (w + 1)) = u by omega])
      rwa [show J + (w + 1) + (u - (w + 1)) = J + u by omega] at this
    refine ⟨(w + 1 + L + 1) + w - 0 - u, ?_, by omega, by omega, by omega⟩
    rw [startsUnit_turn_iff he hweak]
    exact ⟨J + u, hu', by omega, by omega⟩
  · intro t ht h1 h2
    rw [startsUnit_turn_iff he hweak] at ht
    obtain ⟨a₀, ha₀, hle, rfl⟩ := ht
    have hge : J + (w + 1) ≤ a₀ := by
      by_contra hn
      have := startUnit_add_lt he hweak ha₀ hcutD (by omega)
      omega
    have hy : a₀ - (J + (w + 1)) < L + 1 := by omega
    have hu := (hrep _ hy).mpr (by rwa [show J + (w + 1) + (a₀ - (J + (w + 1))) = a₀ by omega])
    exact ⟨w + 1 + (a₀ - (J + (w + 1))), hu, by omega, by omega, by omega⟩

end Private

section Source

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

open Classical in
/-- **`lem:private-count`: every split of the source has degree `≥ C_*`.** -/
theorem source_split_bound_unit {w L J : ℕ} (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))  (hm : m = J + (w + 1 + L + 1) + w)
    (hc1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < w + 1 → ((e c : Fin (m + 1)) : ℕ) < w + 1)
    (hcP : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < w + 1 + L + 1 →
      ((e c : Fin (m + 1)) : ℕ) < w + 1 + L + 1)
    (hcQ : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < w + 1 + L + 1 + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < w + 1 + L + 1 + (w + 1))
    (hcJ : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J → ((e c : Fin (m + 1)) : ℕ) < J)
    (hcD : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < J + (w + 1))
    (hcE : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + (w + 1 + L + 1) →
      ((e c : Fin (m + 1)) : ℕ) < J + (w + 1 + L + 1))
    (hrep : ∀ y, y < L + 1 → (w + 1 + y ∈ startsColor e 1 ↔ J + (w + 1) + y ∈ startsColor e 1))
    {qf qf' : ℕ} {x x' : ℕ → ℕ} (hx : Enum (startsColor e 1) qf x)
    (hx' : Enum (startsColor (turnPair e) 1) qf' x') (hx0 : x 0 = 0) (hx0' : x' 0 = 0)
    {a₁ a₂ : ℕ}
    (alt₁ : Alt (boardFlags (headBoard (turnPair e) (turnPair_weak e hweak) (by omega : 0 + (w + 1) ≤ m + 1)
        (fun c hc => by omega) (turn_cut e (by omega : (J + (w + 1 + L + 1)) + (0 + (w + 1)) = m + 1) hcE)))
      (boardFlags (turnPair (headBoard e hweak (by omega : w + 1 + L + 1 + (w + 1) ≤ m + 1) hcP hcQ))) a₁)
    (h0I₁ : (0 : Fin (w + 1)) ∉ winSel 0 w (by omega : 0 + (w + 1) ≤ m + 1) (I.map Fin.revPerm.toEmbedding))
    (alt₂ : Alt (boardFlags (headBoard e hweak (by omega : 0 + (w + 1) ≤ m + 1) (fun c hc => by have := hc1 c (by omega); omega) (fun c hc => by have := hc1 c (by omega); omega)))
      (boardFlags (turnPair (headBoard (turnPair e) (turnPair_weak e hweak)
        (by omega : w + 1 + L + 1 + (w + 1) ≤ m + 1)
        (turn_cut e (by omega : (J + (w + 1)) + (w + 1 + L + 1) = m + 1) hcD)
        (turn_cut e (by omega : J + (w + 1 + L + 1 + (w + 1)) = m + 1) hcJ))) ) a₂)
    (h0I₂ : (0 : Fin (w + 1)) ∉ winSel 0 w (by omega : 0 + (w + 1) ≤ m + 1) C) :
    ∃ rp rn n : ℕ, rp = ((startsColor e 1).filter fun t => t < w + 1).card ∧
      rn = ((startsColor (turnPair e) 1).filter fun t => t < w + 1).card ∧
      n = ((startsColor e 1).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ∧
      n = ((startsColor (turnPair e) 1).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ∧
      ∀ i j, i + j = rp + rn + n + 1 → i ≤ qf → j ≤ qf' →
        w + 1 + L + 1 + w - 0 ≤ x i + x' j := by
  have hwp : w + 1 + L + 1 + (w + 1) ≤ m + 1 := by omega
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have heT := turnPair_mono e he
  have hwT := turnPair_weak e hweak
  have hcP' := turn_cut e (by omega : (J + (w + 1)) + (w + 1 + L + 1) = m + 1) hcD
  have hcQ' := turn_cut e (by omega : J + (w + 1 + L + 1 + (w + 1)) = m + 1) hcJ
  have hb2gT := turn_cut e (by omega : (J + (w + 1 + L + 1)) + (0 + (w + 1)) = m + 1) hcE
  obtain ⟨z, hz⟩ := Enum.exists (startsColor (turnPair (headBoard e hweak hwp hcP hcQ)) 1)
  obtain ⟨z', hz'⟩ := Enum.exists (startsColor (turnPair (headBoard (turnPair e) hwT hwp hcP' hcQ')) 1)
  obtain ⟨hxh, hxbig⟩ := beyond_hx_unit he hweak hwp hcP hcQ hx hz
  obtain ⟨hxs, h0s⟩ := beyond_suffix_unit e (turnPair e) he hweak heT hwT hwp hw0 hcP hcQ hb2gT
    alt₁ h0I₁ hx' hz
  obtain ⟨hyh, hybig⟩ := beyond_hx_unit heT hwT hwp hcP' hcQ' hx' hz'
  obtain ⟨hys, h0s'⟩ := beyond_suffix_unit (turnPair e) e heT hwT he hweak hwp hw0 hcP' hcQ'
    (fun c hc => hc1 c (by omega) |> fun h => by omega) alt₂ h0I₂ hx hz'
  obtain ⟨hf, hb⟩ := private_window_reflect_unit he hweak hm hcP hcD hrep
  obtain ⟨rp, rn, n, hrp, hrn, hn, hn', hrefl⟩ :=
    reflect_shape hx hx' (by omega : w + 1 ≤ w + 1 + L + 1) hf hb
  have hN₁ : ((startsColor e 1).filter fun t => t < w + 1 + L + 1).card = rp + n := by
    rw [card_below_add (startsColor e 1) (by omega : w + 1 ≤ w + 1 + L + 1), ← hrp, ← hn]
  have hN₁' : ((startsColor (turnPair e) 1).filter fun t => t < w + 1 + L + 1).card = rn + n := by
    rw [card_below_add (startsColor (turnPair e) 1) (by omega : w + 1 ≤ w + 1 + L + 1), ← hrn, ← hn']
  rw [hN₁] at hxh hxbig
  rw [hN₁'] at hyh hybig
  rw [← hrn] at hxs h0s
  rw [← hrp] at hys h0s'
  refine ⟨rp, rn, n, hrp, hrn, hn, hn', fun i j hij hi hj => ?_⟩
  exact private_count_estimate (x := x) (x' := x') (z := z) (z' := z') (v := fun α => x (rp + α))
    (hv := fun α _ _ => rfl) (hv' := fun β h1 h2 => hrefl β h1 h2)
    (fun i j h1 h2 h3 => by
      rcases h2.lt_or_eq with h4 | h4
      · exact (hz.1 i j h1 h4 h3).le
      · rw [h4])
    (fun jj h1 h2 => by have := hxh jj h1 h2; omega) hxbig hxs hx0' h0s
    (fun i j h1 h2 h3 => by
      rcases h2.lt_or_eq with h4 | h4
      · exact (hz'.1 i j h1 h4 h3).le
      · rw [h4])
    (fun jj h1 h2 => by have := hyh jj h1 h2; omega) hybig hys hx0 h0s' i j hij hi hj

end Source

section Chart

/-- **`lem:private-count`: every split of the source has degree `≥ C_*`, for units.**  On an actual
proper legal chart with ribbon outer. -/
theorem chart_split_bound_unit {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))

    {qf qf' : ℕ} {x x' : ℕ → ℕ} (hx : Enum (startsColor e 1) qf x)
    (hx' : Enum (startsColor (turnPair e) 1) qf' x') (hx0 : x 0 = 0) (hx0' : x' 0 = 0) :
    ∃ rp rn n : ℕ, rp = ((startsColor e 1).filter fun t => t < χ.ω.width + 1).card ∧
      rn = ((startsColor (turnPair e) 1).filter fun t => t < χ.ω.width + 1).card ∧
      n = ((startsColor e 1).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card ∧
      n = ((startsColor (turnPair e) 1).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card ∧
      ∀ i j, i + j = rp + rn + n + 1 → i ≤ qf → j ≤ qf' →
        p + χ.ω.width - 0 ≤ x i + x' j := by
  obtain ⟨hmJ, c1, cP, cQ, cJ, cD, cE⟩ :=
    chart_cuts_of_pairing hχ hF hD PF PH v hFeq hS (by omega) e he hweak
  have hrep : ∀ y, y < p - (χ.ω.width + 1) →
      (χ.ω.width + 1 + y ∈ startsColor e 1 ↔
        (span χ.D - 1) * p + (χ.ω.width + 1) + y ∈ startsColor e 1) :=
    fun y hy => chart_hrep hχ hF PF v hFeq hw2 e he hweak c1 cP cD cE 1 hy
  obtain ⟨cs, s, t, R, C, hs, ht, hbase, hmix, hRs, hCs, hset, h0, hM', hint⟩ :=
    chart_heads hχ hF hD PF v hFeq
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hB := PF.isConnectedSkew_cells
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨k, hk⟩ : ∃ k, span χ.D = k + 1 := ⟨span χ.D - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hkk : span χ.D - 1 = k := by omega
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have hcol0 : 0 ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0).2 := by
    simp [headLists, wordY_zero]
  have hXspan : wordX PF.cells (Prof.span PF) = 1 := by
    have := wordX_span hB
    rwa [Prof.span_cells] at this
  have hwM : χ.ω.width ∈
      (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width (span χ.D)).1 := by
    simp only [headLists, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [← hspanP]; exact hXspan
  obtain ⟨⟨a₂, halt₂⟩, -⟩ := table_alts (cs := cs) (HN := headLists (wordX PF.cells)
      (wordY PF.cells) p χ.ω.width k) hs ht hRs hCs hbase hmix h0 hM'
    (hint k hk1 (by omega)) hcol0 hwM
  obtain ⟨-, ⟨a₁, halt₁⟩⟩ := table_alts (cs := cs) (HN := headLists (wordX PF.cells)
      (wordY PF.cells) p χ.ω.width 1) hs ht hRs hCs hbase hmix h0 hM'
    (hint 1 le_rfl (by omega)) hcol0 hwM
  obtain ⟨L, rfl⟩ : ∃ L, p = χ.ω.width + 1 + L + 1 := ⟨p - χ.ω.width - 2, by omega⟩
  rw [hkk] at cJ cD cE hrep hmJ
  have hkp0 : 0 < k * (χ.ω.width + 1 + L + 1) := Nat.mul_pos (by omega) (by omega)
  refine source_split_bound_unit (w := χ.ω.width) (L := L) (J := k * (χ.ω.width + 1 + L + 1))
    e he hweak hmJ c1 cP cQ cJ cD cE (fun y hy => hrep y (by omega)) hx hx' hx0 hx0' (a₁ := a₁) (a₂ := a₂)
    ?_ ?_ ?_ ?_
  · -- `alt₁`
    rw [hk] at halt₁
    have hMp : (k + 1) * (χ.ω.width + 1 + L + 1) =
        k * (χ.ω.width + 1 + L + 1) + (χ.ω.width + 1 + L + 1) := by ring
    have h1p : 1 * (χ.ω.width + 1 + L + 1) = χ.ω.width + 1 + L + 1 := one_mul _
    have hkp : 0 < k * (χ.ω.width + 1 + L + 1) := Nat.mul_pos (by omega) (by omega)
    have hposM : 0 < (k + 1) * (χ.ω.width + 1 + L + 1) := by omega
    have hoff : Prof.span PF + 1 - (0 + (χ.ω.width + 1)) =
        k * (χ.ω.width + 1 + L + 1) + (χ.ω.width + 1 + L + 1) := by omega
    have hc1' : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < Prof.span PF + 1 - (0 + (χ.ω.width + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < Prof.span PF + 1 - (0 + (χ.ω.width + 1)) := by
      rw [hoff]; exact cE
    have hc2' : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) <
          Prof.span PF + 1 - (0 + (χ.ω.width + 1)) + (χ.ω.width + 1) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) <
            Prof.span PF + 1 - (0 + (χ.ω.width + 1)) + (χ.ω.width + 1) := by
      intro c hc; have := (e c).1.2; omega
    rw [turn_window_flags e hweak (a := 0) (w := χ.ω.width) (by omega) (by omega) _ _ hc1' hc2',
      headBoard_flags_last (M := k + 1) (p := χ.ω.width + 1 + L + 1) hweak
        (a := Prof.span PF + 1 - (0 + (χ.ω.width + 1))) (by omega) (by omega) (by omega) (by omega)
        hc1' hc2', boardFlags_turn,
      headBoard_flags_head (j := 1) (p := χ.ω.width + 1 + L + 1) hweak (a := χ.ω.width + 1 + L + 1)
        (by omega) (by omega) (by omega) (by omega) cP cQ]
    exact halt₁
  · -- `h0I₁`
    intro h
    rw [mem_winSel_iff, mem_rev_map] at h
    have : Fin.rev (winEmb 0 (χ.ω.width) (by omega) 0) = Fin.last (Prof.span PF) :=
      Fin.ext (by simp [winEmb])
    rw [this] at h
    exact Prof.properPadded_last_notMem PF h
  · -- `alt₂`
    have hkp : 0 < k * (χ.ω.width + 1 + L + 1) := Nat.mul_pos (by omega) (by omega)
    rw [turn_turn_flags e hweak (a := χ.ω.width + 1 + L + 1) (w := χ.ω.width)
      (J := k * (χ.ω.width + 1 + L + 1)) (by omega) (by omega) (by omega) _ _ cJ cD,
      headBoard_flags_head (j := k) (p := χ.ω.width + 1 + L + 1) hweak
        (a := k * (χ.ω.width + 1 + L + 1)) rfl (by omega) (by omega) hkp cJ cD,
      headBoard_flags_zero (p := χ.ω.width + 1 + L + 1) hweak (by omega) (by omega)]
    exact halt₂
  · -- `h0I₂`
    exact zero_notMem_winSel_zero _ _ (fun h => Prof.properPadded_zero_notMem PF h)



end Chart


section Turn

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}


open Classical in
/-- **The number of starts in a cut window is the number of starts of the turned board in the
reflected window.** -/
theorem card_turn_window_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) 
    {x₀ x₁ : ℕ} (h01 : x₀ ≤ x₁) (hx₁ : x₁ ≤ m + 1)
    (hc0 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < x₀ → ((e c : Fin (m + 1)) : ℕ) < x₀)
    (hc1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < x₁ → ((e c : Fin (m + 1)) : ℕ) < x₁) :
    ((startsColor (turnPair e) 1).filter fun t => m + 1 - x₁ ≤ t ∧ t < m + 1 - x₀).card =
      ((startsColor e 1).filter fun t => x₀ ≤ t ∧ t < x₁).card := by
  have hT0 := fun (c : I.map Fin.revPerm.toEmbedding) (hc : ((c : Fin (m + 1)) : ℕ) < m + 1 - x₀) =>
    turn_cut e (D := x₀) (k := m + 1 - x₀) (by omega) hc0 c hc
  refine Finset.card_bij (fun t _ => m - 0 - t) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
    (fun a ha => ?_)
  · simp only [Finset.mem_filter] at ht ⊢
    have hend := startUnit_add_lt (turnPair_mono e he) (turnPair_weak e hweak) ht.1 hT0
      ht.2.2
    obtain ⟨a, ha, hle, hta⟩ := (startsUnit_turn_iff he hweak t).mp ht.1
    refine ⟨?_, by omega, by omega⟩
    rwa [show m - 0 - t = a by omega]
  · simp only [Finset.mem_filter] at ht ht'
    have h1 := startUnit_add_lt (turnPair_mono e he) (turnPair_weak e hweak) ht.1 hT0
      ht.2.2
    have h2 := startUnit_add_lt (turnPair_mono e he) (turnPair_weak e hweak) ht'.1 hT0
      ht'.2.2
    omega
  · simp only [Finset.mem_filter] at ha
    have hend := startUnit_add_lt he hweak ha.1 hc1 ha.2.2
    refine ⟨m - 0 - a, ?_, by omega⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, by omega, by omega⟩
    rw [startsUnit_turn_iff he hweak]
    exact ⟨a, ha.1, by omega, rfl⟩


end Turn

section Indicator

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- **Reflection of the heads for units** (`turn_indicator` with `s = 1`, `σ = 0`). -/
theorem turn_indicator_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {i j p w : ℕ}
    (hm : m = i * p + j * p + w)
    (hcut : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < j * p → ((e c : Fin (m + 1)) : ℕ) < j * p)
    {l : ℕ} (hl : l ≤ w) :
    i * p + l ∈ startsColor (turnPair e) 1 ↔
      (l ≤ w ∧ j * p + (w - l) ∈ startsColor e 1) := by
  rw [mem_startsUnit_turn he hweak]
  constructor
  · rintro ⟨a, ha, hle, hq⟩
    have hge : j * p ≤ a := by
      by_contra hn
      obtain ⟨c, hc, -⟩ := (mem_startsUnit he hweak a).mp ha
      omega
    exact ⟨hl, by rwa [show j * p + (w - l) = a by omega]⟩
  · rintro ⟨-, ha⟩
    exact ⟨_, ha, by have := (mem_startsUnit he hweak _).mp ha; obtain ⟨c, hc, -⟩ := this; have := c.1.2; omega, by omega⟩

end Indicator

/-- Every positive block has a non-unit determinant, so the color `1` has every span. -/
theorem colorSpan_one (σ : ℕ) : ColorSpan 1 σ := by
  intro m C I e he hweak k P hass
  exact absurd (associated_one_iff_isUnit.mp hass.symm) ((P.irreducible he).not_isUnit)

end SkewRestorationClock.Ribbon.Homog
