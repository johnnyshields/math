/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/NeutralBeyond.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.NeutralGen
import SkewRestorationClock.Ribbon.HeadStarts
import SkewRestorationClock.Ribbon.WindowLists

/-!
# The lists beyond the private interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`): "Reflect the particular neutral head used at
`p` into the opposite orientation.  It is an allowed alternative to that initial head in
`eq:cap-table`, regardless of the opposite first step.  Use the lists of `eq:suffix`.  The first
input sees neutral starts `C_* - z_q, …, C_* - z_1`."

For a board `f` (the reading with the input beyond the private interval) and a board `g` (the other
reading), with the local board `fN` of the head of `f` at `p` and the local board `gI` of the initial
head of `g`, assume that the reflected neutral head `turnPair fN` is an allowed alternative of `gI`
(`Alt` of `CapSuffix`).  Then, with `z` the increasing list of the starts of the color in
`turnPair fN` and `C_* = p + w - σ`, the increasing lists `x`, `x'` of the starts of `f`, `g`
satisfy the hypotheses `hx`, `hxbig`, `hx'`, `h0` of `beyond_estimate` (`beyond_shape`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

section Local

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I} {a w : ℕ}

/-- The local weak pairing of a cut window is weak. -/
theorem winPair_weak
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (hw : a + (w + 1) ≤ m + 1)
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)))
    (j : Finset.univ.filter fun j => winEmb a w hw j ∈ C) :
    ((j.1 : Fin (w + 1)) : ℕ) ≤ (((winPair hw e hwin j).1 : Fin (w + 1)) : ℕ) := by
  have h1 := winPair_spec hw e hwin j
  have h3 := colWinEquiv_val hw C j
  have := hweak (colWinEquiv hw C j).1
  omega

/-- The local board of the window `[a, a + w]` of a board with cuts at both ends. -/
noncomputable def headBoard (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (hw : a + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)) :=
  winPair hw e (hwin_of_balanced hweak hb1 hb2)

/-- A start of a color of span `σ` before a cut ends before the cut. -/
theorem start_add_lt_of_cut
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {a D : ℕ} (ha : a ∈ startsColor e s₀)
    (hcut : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < D → ((e c : Fin (m + 1)) : ℕ) < D) (haD : a < D) :
    a + σ < D := by
  have hsp := startsColor_eq_startsOf_span he hweak hs₀ hCS
  rw [hsp] at ha
  unfold startsOf at ha
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  obtain ⟨-, b, hPb, hb⟩ := ha
  simp only [spanColor, Prod.mk.injEq] at hb
  have h1 := end_lt_of_cut hweak hPb hcut haD
  have h2 := spanOf_localFlags hPb
  omega

open Classical in
/-- **`hx` and `hxbig`.**  The starts of `f` in the head at `p` are `p +` the starts of the local board
`fN`; the increasing list `x` of the starts of `f` beyond the private interval is `C_*` minus the
reversed list `z` of the starts of the reflected local board `turnPair fN`, and every later start is
beyond `p + w`. -/
theorem beyond_hx {p w σ : ℕ}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) (hσ : σ ≤ w) (hwp : p + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p → ((e c : Fin (m + 1)) : ℕ) < p)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < p + (w + 1))
    {qf q : ℕ} {x z : ℕ → ℕ} (hx : Enum (startsColor e s₀) qf x)
    (hz : Enum (startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) s₀) q z) :
    (∀ β, 1 ≤ β → β ≤ q →
      x (((startsColor e s₀).filter fun t => t < p).card + β) + z (q + 1 - β) = p + w - σ) ∧
    (∀ i, ((startsColor e s₀).filter fun t => t < p).card + q < i → i ≤ qf →
      p + w - σ ≤ x i) := by
  have hwin := hwin_of_balanced hweak hb1 hb2
  have heN := fun (c d : Finset.univ.filter fun j => winEmb p w hwp j ∈ C)
    (h : ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1))) => winPair_mono hwp he hwin c d h
  have hwN := fun (c : Finset.univ.filter fun j => winEmb p w hwp j ∈ C) =>
    winPair_weak hweak hwp hwin c
  have hlt : ∀ {m' : ℕ} {C' I' : Finset (Fin (m' + 1))} {e' : C' ≃ I'} {s : Lambda} {u : ℕ},
      u ∈ startsColor e' s → u < m' + 1 := fun hu => by
    rw [mem_startsColor] at hu
    obtain ⟨c, -, rfl⟩ := hu; exact c.1.2
  have hiff := startsColor_turn_iff (e := headBoard e hweak hwp hb1 hb2) heN hwN hs₀ hCS
  have hf : ∀ u ∈ startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) s₀, 0 ≤ u → u < w + 1 →
      ∃ t ∈ startsColor e s₀, p ≤ t ∧ t < p + (w + 1) ∧ t + u = p + w - σ := by
    intro u hu _ hu1
    rw [hiff u] at hu
    obtain ⟨y, hy, hle, rfl⟩ := hu
    have := (startsColor_window hwp hwin hb1 hb2 s₀ (p + y)).mpr ⟨y, hy, rfl⟩
    exact ⟨p + y, this.1, this.2.1, this.2.2, by omega⟩
  have hb : ∀ t ∈ startsColor e s₀, p ≤ t → t < p + (w + 1) →
      ∃ u ∈ startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) s₀, 0 ≤ u ∧ u < w + 1 ∧
        t + u = p + w - σ := by
    intro t ht h1 h2
    obtain ⟨y, hy, rfl⟩ := (startsColor_window hwp hwin hb1 hb2 s₀ t).mp ⟨ht, h1, h2⟩
    have hend := start_add_lt_of_cut he hweak hs₀ hCS ht hb2 h2
    refine ⟨w - σ - y, ?_, by omega, by omega, by omega⟩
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
    have hcb := card_below_add (startsColor e s₀) (by omega : p ≤ p + (w + 1))
    rw [← hNd, ← hN₁, ← hn1, hnq] at hcb
    have : ¬ (x i < p + (w + 1)) := by
      rw [hiff i (by omega) hiq]; omega
    omega

/-- **`beyond_hx` for a color of span above `w`.**  No start of such a color lies in a window of
length `w + 1`, so the neutral head contributes nothing. -/
theorem beyond_hx_big {p w σ : ℕ}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) (hσ : w < σ) (hwp : p + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p → ((e c : Fin (m + 1)) : ℕ) < p)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < p + (w + 1))
    {qf q : ℕ} {x z : ℕ → ℕ} (hx : Enum (startsColor e s₀) qf x)
    (hz : Enum (startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) s₀) q z) :
    (∀ β, 1 ≤ β → β ≤ q →
      x (((startsColor e s₀).filter fun t => t < p).card + β) + z (q + 1 - β) = p + w - σ) ∧
    (∀ i, ((startsColor e s₀).filter fun t => t < p).card + q < i → i ≤ qf →
      p + w - σ ≤ x i) := by
  have hwin := hwin_of_balanced hweak hb1 hb2
  have heN := fun (c d : Finset.univ.filter fun j => winEmb p w hwp j ∈ C)
    (h : ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1))) => winPair_mono hwp he hwin c d h
  have hwN := fun (c : Finset.univ.filter fun j => winEmb p w hwp j ∈ C) =>
    winPair_weak hweak hwp hwin c
  have hempty : startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) s₀ = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
    have hlt : u < w + 1 := by
      rw [mem_startsColor] at hu
      obtain ⟨c, -, rfl⟩ := hu; exact c.1.2
    have := start_add_lt_of_cut (turnPair_mono (headBoard e hweak hwp hb1 hb2) heN)
      (turnPair_weak (headBoard e hweak hwp hb1 hb2) hwN) hs₀ hCS hu
      (fun c _ => (turnPair (headBoard e hweak hwp hb1 hb2) c).1.isLt) hlt
    omega
  have hq : q = 0 := by rw [← hz.card, hempty]; rfl
  refine ⟨fun β hβ1 hβq => by omega, fun i hi hiq => ?_⟩
  obtain ⟨Nd, hNdq, hNd, hiff⟩ := hx.below p
  have : ¬ (x i < p) := by rw [hiff i (by omega) hiq]; omega
  omega

/-- **`beyond_hx` for every span.** -/
theorem beyond_hx_all {p w σ : ℕ}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) (hwp : p + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p → ((e c : Fin (m + 1)) : ℕ) < p)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < p + (w + 1))
    {qf q : ℕ} {x z : ℕ → ℕ} (hx : Enum (startsColor e s₀) qf x)
    (hz : Enum (startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) s₀) q z) :
    (∀ β, 1 ≤ β → β ≤ q →
      x (((startsColor e s₀).filter fun t => t < p).card + β) + z (q + 1 - β) = p + w - σ) ∧
    (∀ i, ((startsColor e s₀).filter fun t => t < p).card + q < i → i ≤ qf →
      p + w - σ ≤ x i) := by
  rcases le_or_gt σ w with hσ | hσ
  · exact beyond_hx he hweak hs₀ hCS hσ hwp hb1 hb2 hx hz
  · exact beyond_hx_big he hweak hs₀ hCS hσ hwp hb1 hb2 hx hz

end Local

section Suffix

variable {m : ℕ} {C I C' I' : Finset (Fin (m + 1))}

open Classical in
/-- **`hx'` and `h0`.**  The increasing list `x'` of the starts of `g` in the initial head is the
suffix `z_{q - r₂ + l}` of the list `z` of the reflected neutral head (when the index is positive),
and `q ≤ r₂` unless `q = r₂ + 1` with `z_1 = 0`. -/
theorem beyond_suffix {p w σ : ℕ} (e : C ≃ I) (g : C' ≃ I')
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (heg : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((g c : Fin (m + 1)) : ℕ) < ((g d : Fin (m + 1)) : ℕ))
    (hwg : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((g c : Fin (m + 1)) : ℕ)) {s₀ : Lambda}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) (hwp : p + (w + 1) ≤ m + 1) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p → ((e c : Fin (m + 1)) : ℕ) < p)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < p + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < p + (w + 1))
    (hb2g : ∀ c : C', ((c : Fin (m + 1)) : ℕ) < 0 + (w + 1) →
      ((g c : Fin (m + 1)) : ℕ) < 0 + (w + 1)) {a : ℕ}
    (halt : Alt (boardFlags (headBoard g hwg hw0 (fun c hc => by omega) hb2g))
      (boardFlags (turnPair (headBoard e hweak hwp hb1 hb2))) a)
    (h0I : (0 : Fin (w + 1)) ∉ winSel 0 w hw0 C')
    {qg q : ℕ} {x' z : ℕ → ℕ} (hx' : Enum (startsColor g s₀) qg x')
    (hz : Enum (startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) s₀) q z) :
    (∀ l, 1 ≤ l → l ≤ ((startsColor g s₀).filter fun t => t < w + 1).card →
      ((startsColor g s₀).filter fun t => t < w + 1).card < q + l →
      x' l = z (q + l - ((startsColor g s₀).filter fun t => t < w + 1).card)) ∧
    (((startsColor g s₀).filter fun t => t < w + 1).card + 1 ≤ q →
      ((startsColor g s₀).filter fun t => t < w + 1).card + 1 = q ∧ z 1 = 0) := by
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
  obtain ⟨y, hy⟩ := Enum.exists (startsColor (headBoard g hwg hw0 (fun c hc => by omega) hb2g) s₀)
  set gI := headBoard g hwg hw0 (fun c hc => by omega) hb2g with hgI
  have hcardI : ((startsColor g s₀).filter fun t => t < w + 1).card = (startsColor gI s₀).card := by
    have h1 : ((startsColor g s₀).filter fun t => 0 ≤ t ∧ t < 0 + (w + 1)).card =
        (startsColor gI s₀).card := card_starts_window hw0 hwing hb1g hb2g s₀
    rw [← h1]
    congr 1
    ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩
  have hxy : ∀ l, 1 ≤ l → l ≤ (startsColor gI s₀).card → x' l = y l := by
    intro l hl1 hl2
    obtain ⟨N, n, hN, hn, H⟩ := hx'.window (by omega : 0 ≤ w + 1)
    have hN0 : N = 0 := by rw [hN]; simp
    have hT : (startsColor g s₀).filter (fun t => 0 ≤ t ∧ t < w + 1) = startsColor gI s₀ := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ht, -, h2⟩
        obtain ⟨y', hy', rfl⟩ := (startsColor_window hw0 hwing hb1g hb2g s₀ t).mp ⟨ht, by omega, by omega⟩
        have hy'' : y' ∈ startsColor gI s₀ := hy'
        simpa using hy''
      · intro ht
        have hlt : t < w + 1 := by
          rw [mem_startsColor] at ht
          obtain ⟨c, -, rfl⟩ := ht; exact c.1.2
        have := (startsColor_window hw0 hwing hb1g hb2g s₀ (0 + t)).mpr ⟨t, (ht : t ∈ startsColor (winPair hw0 g hwing) s₀), rfl⟩
        rw [zero_add] at this
        exact ⟨this.1, by omega, hlt⟩
    have hn' : n = (startsColor gI s₀).card := by rw [hn, hT]
    obtain ⟨hq, hmem, hrank⟩ := H l hl1 (by omega)
    rw [hN0, zero_add] at hq hmem hrank
    rw [hT] at hmem hrank
    exact (hy.eq_of_rank hmem hl1 (by omega) hrank).symm
  -- the suffix lists
  have hsuf := neutral_suffix_lists_gen gI (turnPair (headBoard e hweak hwp hb1 hb2)) heI hwI heT hwT
    hs₀ hCS halt h0I
  have hcnt := neutral_count_gen gI (turnPair (headBoard e hweak hwp hb1 hb2)) heI hwI heT hwT
    hs₀ hCS halt h0I
  have hcz : (startsColor (turnPair (headBoard e hweak hwp hb1 hb2)) s₀).card = q := hz.card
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

end SkewRestorationClock.Ribbon
