/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.Aligned.LowerLegal
import SkewGluing.Decoder
import SkewRibbonPeriod.Aligned.LiftSection.PositiveResidueCompose

/-!
# The ordinary live child at an actual private pin

For `rs:asymmetric-two-tail`, the inner keeps the first physical period and the
true terminal band of the specified mate. The two private singleton pins fix the
translation, and their single common diagonal makes the splice connected. The
marked end intervals retain the southeast and northwest additions at the actual
omission phases, including when the phases overlap.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner

/-- Translation aligning the two true singleton diagonals. -/
def livePinShift (H : Diagram) (a b : ℤ) : ℤ × ℤ :=
  let d := diagLo H a - diagLo H b
  (d, d + a - b)

@[simp] theorem content_live_pin_shift (H : Diagram) (a b : ℤ) :
    content (livePinShift H a b) = a - b := by
  simp [livePinShift, content]
  ring

/-- Keep the true lower band and the actual private interval through its last pin.
Translate the actual final band back, identifying exactly the shared pin. -/
def livePinSplice (H : Diagram) (a b : ℤ) : Diagram :=
  (H.filter fun x => content x ≤ a) ∪
    translate (livePinShift H a b) (H.filter fun x => b ≤ content x)

private def spliceLo (H : Diagram) (a b k : ℤ) : ℤ :=
  if k ≤ a then diagLo H k else diagLo H (k - a + b) + (livePinShift H a b).1

private def spliceHi (H : Diagram) (a b k : ℤ) : ℤ :=
  if k ≤ a then diagHi H k else diagHi H (k - a + b) + (livePinShift H a b).1

private theorem live_pin_splice_rows {H : Diagram} (hH : IsConnectedSkew H)
    {a b : ℤ} (ha : minContent H ≤ a) (hab : a ≤ b) (hb : b ≤ maxContent H)
    (hpa : diagLo H a = diagHi H a) (hpb : diagLo H b = diagHi H b)
    (i k : ℤ) :
    (i, i + k) ∈ livePinSplice H a b ↔
      minContent H ≤ k ∧ k ≤ maxContent H + a - b ∧
        spliceLo H a b k ≤ i ∧ i ≤ spliceHi H a b k := by
  let d := livePinShift H a b
  have hc : content (i, i + k) = k := by simp [content]
  have hsub : (i, i + k) - d = (i - d.1, i - d.1 + (k - a + b)) := by
    ext <;> simp [d, livePinShift] <;> ring
  have hsubc : content ((i, i + k) - d) = k - a + b := by
    rw [content_sub, hc]
    change k - content (livePinShift H a b) = _
    rw [content_live_pin_shift]
    ring
  change (i, i + k) ∈ (H.filter fun x => content x ≤ a) ∪
    translate d (H.filter fun x => b ≤ content x) ↔ _
  rw [Finset.mem_union, mem_translate, Finset.mem_filter, Finset.mem_filter, hc, hsubc, hsub,
    mem_D hH, mem_D hH]
  dsimp only [d]
  by_cases h : k ≤ a
  · simp only [spliceLo, spliceHi, ite_eq_left h]
    constructor
    · rintro (⟨⟨hm, hM, hl, hh⟩, -⟩ | ⟨⟨hm, hM, hl, hh⟩, hb'⟩)
      · exact ⟨hm, by omega, hl, hh⟩
      · have hk : k = a := by omega
        subst k
        have hd : (livePinShift H a b).1 = diagLo H a - diagLo H b := rfl
        rw [show a - a + b = b by omega] at hl hh
        exact ⟨ha, by omega, by omega, by omega⟩
    · rintro ⟨hm, hM, hl, hh⟩
      exact Or.inl ⟨⟨hm, by omega, hl, hh⟩, h⟩
  · simp only [spliceLo, spliceHi, ite_eq_right h]
    constructor
    · rintro (⟨-, hk⟩ | ⟨⟨hm, hM, hl, hh⟩, hb'⟩)
      · exact False.elim (h hk)
      · exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨hm, hM, hl, hh⟩
      exact Or.inr ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩

private theorem splice_content_mem {H : Diagram} (hH : IsConnectedSkew H)
    {k : ℤ} (h0 : minContent H ≤ k) (h1 : k ≤ maxContent H) : k ∈ contents H :=
  (isConnectedSkew_iff_diagonal.mp hH).mem_contents_iff.mpr ⟨h0, h1⟩

/-- Compressing the interval between the two singleton pins keeps the complete lower
and upper profiles and yields a connected skew diagram, even if the removed interval
contained wide occupied diagonals. -/
theorem live_pin_splice_connected {H : Diagram} (hH : IsConnectedSkew H)
    {a b : ℤ} (ha : minContent H ≤ a) (hab : a ≤ b) (hb : b ≤ maxContent H)
    (hpa : diagLo H a = diagHi H a) (hpb : diagLo H b = diagHi H b) :
    IsConnectedSkew (livePinSplice H a b) := by
  let E := livePinSplice H a b
  let m := minContent H
  let N := maxContent H + a - b
  have hrow := live_pin_splice_rows hH ha hab hb hpa hpb
  have hpinLo : diagLo H a = diagLo H b + (livePinShift H a b).1 := by
    change _ = _ + (diagLo H a - diagLo H b)
    ring
  have hpinHi : diagHi H a = diagHi H b + (livePinShift H a b).1 := by
    rw [← hpa, ← hpb, hpinLo]
  refine isConnectedSkew_of_rows E m N (spliceLo H a b) (spliceHi H a b)
    (by dsimp [m, N]; omega) hrow ?_ ?_ ?_ ?_ ?_
  · intro k hk hk'
    by_cases hl : k ≤ a
    · simp only [spliceLo, spliceHi, ite_eq_left hl]
      exact diagLo_le_diagHi (splice_content_mem hH hk (by omega))
    · simp only [spliceLo, spliceHi, ite_eq_right hl]
      have he : diagLo H (k - a + b) ≤ diagHi H (k - a + b) :=
        diagLo_le_diagHi (splice_content_mem hH (by dsimp [m] at hk; omega)
          (by dsimp [N] at hk'; omega))
      exact add_le_add he le_rfl
  · intro k hk hk'
    dsimp only [m] at hk
    dsimp only [N] at hk'
    by_cases hl : k ≤ a
    · simp only [spliceLo, ite_eq_left hl, ite_eq_left (show k - 1 ≤ a by omega)]
      exact (D_bits hH (by omega) (by omega)).1
    · by_cases hseam : k - 1 ≤ a
      · have he : k - 1 = a := by omega
        have hj : k - a + b = b + 1 := by omega
        simp only [spliceLo, ite_eq_right hl, he, ite_eq_left le_rfl, hj]
        rw [hpinLo]
        simpa using (D_bits hH (J := b + 1) (by omega) (by omega)).1
      · simp only [spliceLo, ite_eq_right hl, ite_eq_right hseam]
        rw [add_sub_add_right_eq_sub, show k - 1 - a + b = k - a + b - 1 by ring]
        exact (D_bits hH (by omega) (by omega)).1
  · intro k hk hk'
    dsimp only [m] at hk
    dsimp only [N] at hk'
    by_cases hl : k ≤ a
    · simp only [spliceHi, ite_eq_left hl, ite_eq_left (show k - 1 ≤ a by omega)]
      exact (D_bits hH (by omega) (by omega)).2
    · by_cases hseam : k - 1 ≤ a
      · have he : k - 1 = a := by omega
        have hj : k - a + b = b + 1 := by omega
        simp only [spliceHi, ite_eq_right hl, he, ite_eq_left le_rfl, hj]
        rw [hpinHi]
        simpa using (D_bits hH (J := b + 1) (by omega) (by omega)).2
      · simp only [spliceHi, ite_eq_right hl, ite_eq_right hseam]
        rw [add_sub_add_right_eq_sub, show k - 1 - a + b = k - a + b - 1 by ring]
        exact (D_bits hH (by omega) (by omega)).2
  · simp only [spliceLo, spliceHi, m, ite_eq_left ha]
    exact (D_ends hH).1
  · by_cases he : N ≤ a
    · have ha' : N = a := by dsimp [N] at he ⊢; omega
      simp only [spliceLo, spliceHi, ha', ite_eq_left le_rfl, hpa]
    · have hN : N - a + b = maxContent H := by dsimp [N]; ring
      simp only [spliceLo, spliceHi, ite_eq_right he, hN, (D_ends hH).2]

/-- The splice keeps every cell of the first actual band and every translated cell of
the final band. This also identifies all row endpoints in the private word. -/
theorem live_pin_splice_diagonals {H : Diagram} (hH : IsConnectedSkew H)
    {a b : ℤ} (ha : minContent H ≤ a) (hab : a ≤ b) (hb : b ≤ maxContent H)
    (hpa : diagLo H a = diagHi H a) (hpb : diagLo H b = diagHi H b) :
    let E := livePinSplice H a b
    let N := maxContent H + a - b
    minContent E = minContent H ∧ maxContent E = N ∧
      ∀ k, minContent H ≤ k → k ≤ N →
        diagLo E k = spliceLo H a b k ∧ diagHi E k = spliceHi H a b k := by
  let E := livePinSplice H a b
  let N := maxContent H + a - b
  let m := minContent H
  have hrow := live_pin_splice_rows hH ha hab hb hpa hpb
  have hmN : m ≤ N := by dsimp [m, N]; omega
  have hne (k : ℤ) (h0 : m ≤ k) (h1 : k ≤ N) : spliceLo H a b k ≤ spliceHi H a b k := by
    by_cases hl : k ≤ a
    · simp only [spliceLo, spliceHi, ite_eq_left hl]
      exact diagLo_le_diagHi (splice_content_mem hH h0 (by omega))
    · simp only [spliceLo, spliceHi, ite_eq_right hl]
      have he : diagLo H (k - a + b) ≤ diagHi H (k - a + b) :=
        diagLo_le_diagHi (splice_content_mem hH (by dsimp [m] at h0; omega)
          (by dsimp [N] at h1; omega))
      exact add_le_add he le_rfl
  have he (k : ℤ) : k ∈ contents E ↔ m ≤ k ∧ k ≤ N := by
    rw [mem_contents_iff]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨((hrow i k).mp hi).1, ((hrow i k).mp hi).2.1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨_, (hrow (spliceLo H a b k) k).mpr ⟨h0, h1, le_rfl, hne k h0 h1⟩⟩
  have hmin : minContent E = m := minContent_eq_of ((he m).mpr ⟨le_rfl, hmN⟩)
    (fun k hk => ((he k).mp hk).1)
  have hmax : maxContent E = N := maxContent_eq_of ((he N).mpr ⟨hmN, le_rfl⟩)
    (fun k hk => ((he k).mp hk).2)
  refine ⟨hmin, hmax, fun k h0 h1 => ⟨?_, ?_⟩⟩
  · exact diagLo_eq_of ((hrow (spliceLo H a b k) k).mpr ⟨h0, h1, le_rfl, hne k h0 h1⟩)
      (fun i hi => ((hrow i k).mp hi).2.2.1)
  · exact diagHi_eq_of ((hrow (spliceHi H a b k) k).mpr ⟨h0, h1, hne k h0 h1, le_rfl⟩)
      (fun i hi => ((hrow i k).mp hi).2.2.2)

/-- The actual closed cap words, including the boundary slots. The row omission
is in the lower reading and the column omission is in the returned upper reading. -/
structure OrdinaryLiveCapWords (E U : Diagram) (p w s t : ℤ) : Prop where
  /-- Lower X flags differ from the full head at exactly the omitted row. -/
  lowerX : ∀ k : ℤ, 0 ≤ k → k ≤ w →
    Xw E k = Xw U k - (if k = s then 1 else 0)
  /-- The lower Y word retains the full marked columns including the exterior cap. -/
  lowerY : ∀ k : ℤ, 0 ≤ k → k ≤ w → Yw E k = Yw U k
  /-- The upper X word retains the full marked rows including the exterior cap. -/
  upperX : ∀ k : ℤ, 0 ≤ k → k ≤ w → Xw E (p + k) = Xw U k
  /-- Upper Y flags differ from the full head at exactly the omitted column. -/
  upperY : ∀ k : ℤ, 0 ≤ k → k ≤ w →
    Yw E (p + k) = Yw U k - (if k = t then 1 else 0)

private theorem ordinary_lower_cap_endpoints {E U : Diagram} {p w s t : ℤ}
    (hE : IsConnectedSkew E) (hU : IsConnectedSkew U)
    (hwidth : (span U : ℤ) = w) (hspan : (span E : ℤ) = p + w) (hp : w < p)
    (hs : 0 < s)
    (hfirst : diagLo E (minContent E) = diagLo U (minContent U))
    (hwords : OrdinaryLiveCapWords E U p w s t) :
    ∀ k : ℤ, 0 ≤ k → k < w →
      diagLo E (minContent E + k) = diagLo U (minContent U + k) ∧
      diagHi E (minContent E + k) = diagHi U (minContent U + k) +
        (if s ≤ k then 1 else 0) := by
  intro k hk
  induction k, hk using Int.leInduction with
  | base =>
    intro _
    simp only [add_zero, ite_eq_right (not_le.mpr hs)]
    exact ⟨hfirst, by rw [← (D_ends hE).1, ← (D_ends hU).1, hfirst]⟩
  | succ k hk ih =>
    intro hkw
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    have hx := hwords.lowerX (k + 1) (by omega) (by omega)
    have hy := hwords.lowerY (k + 1) (by omega) (by omega)
    rw [Xw_of_mem (by omega) (by omega : k + 1 < (span E : ℤ)),
      Xw_of_mem (by omega) (by omega : k + 1 < (span U : ℤ))] at hx
    rw [Yw_of_mem (by omega) (by omega : k + 1 < (span E : ℤ)),
      Yw_of_mem (by omega) (by omega : k + 1 < (span U : ℤ))] at hy
    simp only [wordB, wordA, bitB, bitA,
      show minContent E + (k + 1) - 1 = minContent E + k by ring,
      show minContent U + (k + 1) - 1 = minContent U + k by ring] at hx hy
    constructor
    · omega
    · by_cases hle : s ≤ k <;> by_cases he : k + 1 = s <;> by_cases hn : s ≤ k + 1 <;>
        simp only [hle, he, hn, ite_true, ite_false] at hhi hx ⊢ <;> omega

private theorem ordinary_upper_cap_endpoints {E U : Diagram} {p w s t θ : ℤ}
    (hE : IsConnectedSkew E) (hU : IsConnectedSkew U)
    (hwidth : (span U : ℤ) = w) (hspan : (span E : ℤ) = p + w) (hp : w < p)
    (ht : t < w)
    (hlast : diagHi E (maxContent E) = diagHi U (maxContent U) + θ)
    (hwords : OrdinaryLiveCapWords E U p w s t) :
    ∀ k : ℤ, 0 ≤ k → k < w →
      diagLo E (minContent E + (p + k)) = diagLo U (minContent U + k) + θ -
        (if k < t then 1 else 0) ∧
      diagHi E (minContent E + (p + k)) = diagHi U (minContent U + k) + θ := by
  have hEmax : minContent E + (p + (w - 1)) = maxContent E := by
    have := span_eq_of_isConnectedSkew hE
    omega
  have hUmax : minContent U + (w - 1) = maxContent U := by
    have := span_eq_of_isConnectedSkew hU
    omega
  have go : ∀ j : ℤ, 0 ≤ j → ∀ k : ℤ, k = w - 1 - j → 0 ≤ k →
      diagLo E (minContent E + (p + k)) = diagLo U (minContent U + k) + θ -
        (if k < t then 1 else 0) ∧
      diagHi E (minContent E + (p + k)) = diagHi U (minContent U + k) + θ := by
    intro j hj
    induction j, hj using Int.leInduction with
    | base =>
      intro k hke _
      have hk : k = w - 1 := by omega
      rw [hk, hEmax, hUmax]
      refine ⟨?_, hlast⟩
      rw [(D_ends hE).2, (D_ends hU).2, hlast, ite_eq_right (show ¬ w - 1 < t by omega),
        sub_zero]
    | succ j hj ih =>
      intro k hke hk
      obtain ⟨hlo, hhi⟩ := ih (k + 1) (by omega) (by omega)
      have hx := hwords.upperX (k + 1) (by omega) (by omega)
      have hy := hwords.upperY (k + 1) (by omega) (by omega)
      rw [Xw_of_mem (by omega) (by omega : p + (k + 1) < (span E : ℤ)),
        Xw_of_mem (by omega) (by omega : k + 1 < (span U : ℤ))] at hx
      rw [Yw_of_mem (by omega) (by omega : p + (k + 1) < (span E : ℤ)),
        Yw_of_mem (by omega) (by omega : k + 1 < (span U : ℤ))] at hy
      simp only [wordA, wordB, bitA, bitB,
        show minContent E + (p + (k + 1)) - 1 = minContent E + (p + k) by ring,
        show minContent U + (k + 1) - 1 = minContent U + k by ring] at hx hy
      constructor
      · by_cases hlt : k < t <;> by_cases he : k + 1 = t <;> by_cases hn : k + 1 < t <;>
          simp only [hlt, he, hn, ite_true, ite_false] at hlo hy ⊢ <;> omega
      · omega
  intro k hk hkw
  exact go (w - 1 - k) (by omega) k (by omega) hk

private theorem ordinary_glueData_rotate {E : Diagram} {z : ℤ × ℤ} (G : GlueData E z)
    (hneg : ∀ J, minContent E ≤ J → J ≤ maxContent E - content z →
      gapLo E z J ≤ 0 ∧ gapHi E z J ≤ 0) : GlueData (rotate E) z := by
  let p := content z
  have hr : minContent (rotate E) = -maxContent E := minContent_rotate G.conn.2.1
  have hs : maxContent (rotate E) = -minContent E := maxContent_rotate G.conn.2.1
  have hlo (j : ℤ) : diagLo (rotate E) j = -diagHi E (-j) := by
    simpa only [neg_neg] using diagLo_rotate (D := E) (-j)
  have hsym (j : ℤ) : gapLo (rotate E) z j = gapHi E z (-j - p) ∧
      gapHi (rotate E) z j = gapLo E z (-j - p) := by
    have he : -(j + content z) = -j - p := by dsimp [p]; ring
    have he' : -j - p + content z = -j := by dsimp [p]; ring
    simp only [gapLo, gapHi, hlo, diagHi_rotate, he, he']
    constructor <;> ring
  have hbounds (j : ℤ) (h₀ : minContent (rotate E) ≤ j)
      (h₁ : j ≤ maxContent (rotate E) - content z) :
      minContent E ≤ -j - p ∧ -j - p ≤ maxContent E - content z := by
    rw [hr] at h₀
    rw [hs] at h₁
    dsimp only [p]
    constructor <;> omega
  have hnr (j : ℤ) (h₀ : minContent (rotate E) ≤ j)
      (h₁ : j ≤ maxContent (rotate E) - content z) :
      gapLo (rotate E) z j ≤ 0 ∧ gapHi (rotate E) z j ≤ 0 := by
    obtain ⟨ha, hb⟩ := hbounds j h₀ h₁
    rw [(hsym j).1, (hsym j).2]
    exact ⟨(hneg _ ha hb).2, (hneg _ ha hb).1⟩
  refine ⟨isConnectedSkew_rotate G.conn, by rw [span_rotate]; exact G.alpha_lt,
    by rw [span_rotate]; exact G.sep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h₀ h₁
    obtain ⟨ha, hb⟩ := hbounds j h₀ h₁
    have h := G.nonempty _ ha hb
    have he : -(j + content z) = -j - p := by dsimp [p]; ring
    have he' : -j - p + content z = -j := by dsimp [p]; ring
    simp only [hlo, diagHi_rotate, he, max_le_iff, le_min_iff]
    simp only [he', max_le_iff, le_min_iff] at h
    omega
  · intro j h₀ h₁
    obtain ⟨ha, hb⟩ := hbounds j h₀ h₁
    have h := G.thin_up _ ha hb
    rw [(hsym j).1, (hsym j).2]
    omega
  · intro j h₀ h₁
    obtain ⟨ha, hb⟩ := hbounds j h₀ h₁
    have h := G.thin_lo _ ha hb
    rw [(hsym j).1, (hsym j).2]
    omega
  · intro j k hj hjk hk h
    obtain ⟨ha, hb⟩ := hbounds k (hj.trans hjk) hk
    obtain ⟨hc, hd⟩ := hbounds j hj (hjk.trans hk)
    rw [(hsym j).1, (hsym j).2] at h
    rw [(hsym k).1, (hsym k).2]
    exact (G.mono_up _ _ ha (by omega) hd h.symm).symm
  · intro j k hj hjk hk h
    obtain ⟨ha, hb⟩ := hbounds k (hj.trans hjk) hk
    obtain ⟨hc, hd⟩ := hbounds j hj (hjk.trans hk)
    rw [(hsym k).1, (hsym k).2] at h
    rw [(hsym j).1, (hsym j).2]
    exact (G.mono_lo _ _ ha (by omega) hd h.symm).symm
  · intro j h₀ h₁ _
    exact (hnr (j + 1) (by omega) h₁).1
  · intro j h₀ h₁ hpos
    exact False.elim (not_lt_of_ge (hnr j h₀ (by omega)).1 hpos)
  · rw [hs, hlo, diagHi_rotate]
    have he : -(-minContent E - content z + 1) = minContent E + content z - 1 := by ring
    rw [he, G.sing_a]
  · rw [hr, hlo, diagHi_rotate]
    have he : -(-maxContent E + content z - 1) = maxContent E - content z + 1 := by ring
    rw [he, G.sing_b]

private theorem ordinary_end_attach {E U : Diagram} {p w s t θ : ℤ}
    (hE : IsConnectedSkew E) (hU : IsConnectedSkew U)
    (hspan : (span E : ℤ) = p + w) (hwidth : (span U : ℤ) = w)
    (hmin : minContent U = minContent E)
    (hp : w < p) (hs : 0 < s) (hsw : s ≤ w) (ht : 0 ≤ t) (htw : t < w)
    (hwords : OrdinaryLiveCapWords E U p w s t)
    (hl : ∀ k, 0 ≤ k → k < w →
      diagLo E (minContent E + k) = diagLo U (minContent E + k) ∧
      diagHi E (minContent E + k) = diagHi U (minContent E + k) + (if s ≤ k then 1 else 0))
    (hu : ∀ k, 0 ≤ k → k < w →
      diagLo E (minContent E + (p + k)) = diagLo U (minContent E + k) + θ -
        (if k < t then 1 else 0) ∧
      diagHi E (minContent E + (p + k)) = diagHi U (minContent E + k) + θ) :
    let ω : MarkedInner := ⟨E, U, (θ, θ + p), .a⟩
    ω.LowerH ∧ ω.UpperH := by
  let m := minContent E
  let z : ℤ × ℤ := (θ, θ + p)
  let ω : MarkedInner := ⟨E, U, z, .a⟩
  have hzp : content z = p := by simp [z, content]
  have hEmax : maxContent E = m + p + w - 1 := by
    have := span_eq_of_isConnectedSkew hE
    dsimp [m]; omega
  have hUmax : maxContent U = m + w - 1 := by
    have := span_eq_of_isConnectedSkew hU
    dsimp [m]; omega
  have hM (x : ℤ × ℤ) : x ∈ ω.middle ↔ x ∈ E ∧ x ∉ U ∧ x - z ∉ U := by
    change x ∈ E \ (U ∪ translate z U) ↔ _
    simp [Finset.mem_sdiff, Finset.mem_union, mem_translate]
  have hUc (x : ℤ × ℤ) (hx : x ∈ U) :
      m ≤ content x ∧ content x ≤ m + w - 1 := by
    obtain ⟨hl', hh⟩ := (isConnectedSkew_iff_diagonal.mp hU).mem_contents_iff.mp
      (content_mem_contents hx)
    rw [hmin] at hl'
    rw [hUmax] at hh
    exact ⟨hl', hh⟩
  have hx0 : Xw E s = 0 := by
    have hx := hwords.lowerX s hs.le hsw
    rw [ite_eq_left rfl] at hx
    rcases Xw_bit hE hs.le (by omega : s ≤ (span E : ℤ)) with h | h
    · exact h
    · rcases Xw_bit hU hs.le (by omega : s ≤ (span U : ℤ)) with h' | h' <;> omega
  have hy0 : Yw E (p + t) = 0 := by
    have hy := hwords.upperY t ht htw.le
    rw [ite_eq_left rfl] at hy
    rcases Yw_bit hE (by omega : 0 ≤ p + t) (by omega : p + t ≤ (span E : ℤ)) with h | h
    · exact h
    · rcases Yw_bit hU ht (by omega : t ≤ (span U : ℤ)) with h' | h' <;> omega
  have hrowLower : diagHi E (m + s - 1) = diagHi E (m + s) := by
    rw [Xw_of_mem (by omega) (by omega : s < (span E : ℤ)), wordB, bitB] at hx0
    dsimp [m]; omega
  have hrowUpper : diagLo E (m + (p + t) - 1) = diagLo E (m + (p + t)) := by
    rw [Yw_of_mem (by omega) (by omega : p + t < (span E : ℤ)), wordA, bitA] at hy0
    dsimp [m]; omega
  constructor
  · let i := diagHi E (m + s)
    let x : ℤ × ℤ := (i, i + (m + s))
    have hxcontent : content x = m + s := by simp [x, content]
    have hxE : x ∈ E := diagHi_mem (splice_content_mem hE (by dsimp [m]; omega) (by omega))
    have hxU : x ∉ U := by
      intro hx
      by_cases hs' : s < w
      · have hi := ((mem_D hU).mp hx).2.2.2
        have he := (hl s hs.le hs').2
        simp only [ite_eq_left le_rfl] at he
        dsimp [i, m] at hi
        omega
      · have := (hUc _ hx).2
        rw [hxcontent] at this
        omega
    have hxu : x - z ∉ U := by
      intro hx
      have := (hUc _ hx).1
      rw [content_sub, hxcontent, hzp] at this
      omega
    have hx : x ∈ ω.middle := (hM _).mpr ⟨hxE, hxU, hxu⟩
    refine ⟨x, hx, ?_, ?_⟩
    · rw [hxcontent]
      symm
      apply minContent_eq_of (hxcontent ▸ content_mem_contents hx)
      intro k hk
      obtain ⟨j, hj⟩ := mem_contents_iff.mp hk
      by_contra! hks
      obtain ⟨hE', hn, -⟩ := (hM _).mp hj
      have he := (mem_D hE).mp hE'
      have hk0 : 0 ≤ k - m := by dsimp [m]; omega
      have hkw : k - m < w := by omega
      obtain ⟨hL, hH⟩ := hl (k - m) hk0 hkw
      simp only [show minContent E + (k - m) = k by dsimp [m]; ring,
        ite_eq_right (show ¬ s ≤ k - m by omega), add_zero] at hL hH
      apply hn
      exact (mem_D hU).mpr ⟨by omega, by omega, by omega, by omega⟩
    · have hi : i = diagHi U (m + s - 1) := by
        have he := (hl (s - 1) (by omega) (by omega)).2
        simp only [show minContent E + (s - 1) = m + s - 1 by dsimp [m]; ring,
          ite_eq_right (show ¬ s ≤ s - 1 by omega), add_zero] at he
        exact hrowLower.symm.trans he
      change (i, i + (m + s) - 1) ∈ U
      rw [show i + (m + s) - 1 = i + (m + s - 1) by ring, hi]
      exact diagHi_mem (splice_content_mem hU (by dsimp [m]; omega) (by omega))
  · let i := diagLo E (m + (p + t) - 1)
    let x : ℤ × ℤ := (i, i + (m + (p + t) - 1))
    have hxcontent : content x = m + (p + t) - 1 := by simp [x, content]
    have hxE : x ∈ E := diagLo_mem (splice_content_mem hE (by dsimp [m]; omega) (by omega))
    have hxU : x ∉ U := by
      intro hx
      have := (hUc _ hx).2
      rw [hxcontent] at this
      omega
    have hxz : x - z = (i - θ, i - θ + (m + (t - 1))) := by
      ext <;> simp [x, z] <;> ring
    have hxu : x - z ∉ U := by
      intro hx
      by_cases ht' : 0 < t
      · rw [hxz] at hx
        have he := (mem_D hU).mp hx
        have hy := (hu (t - 1) (by omega) (by omega)).1
        simp only [show minContent E + (p + (t - 1)) = m + (p + t) - 1 by dsimp [m]; ring,
          ite_eq_left (show t - 1 < t by omega)] at hy
        dsimp [i, m] at he hy
        omega
      · have := (hUc _ hx).1
        rw [content_sub, hxcontent, hzp] at this
        omega
    have hx : x ∈ ω.middle := (hM _).mpr ⟨hxE, hxU, hxu⟩
    refine ⟨x, hx, ?_, ?_⟩
    · rw [hxcontent]
      symm
      apply maxContent_eq_of (hxcontent ▸ content_mem_contents hx)
      intro k hk
      obtain ⟨j, hj⟩ := mem_contents_iff.mp hk
      by_contra! hks
      obtain ⟨hE', -, hn⟩ := (hM _).mp hj
      have he := (mem_D hE).mp hE'
      let q := k - m - p
      obtain ⟨hL, hH⟩ := hu q (by dsimp [q]; omega) (by dsimp [q]; omega)
      have hq : minContent E + (p + q) = k := by dsimp [m, q]; ring
      simp only [hq, ite_eq_right (show ¬ q < t by dsimp [q]; omega), sub_zero] at hL
      rw [hq] at hH
      have hz' : (j, j + k) - z = (j - θ, j - θ + (m + q)) := by
        ext <;> simp [z, q] <;> ring
      rw [hz'] at hn
      have hmem : minContent U ≤ minContent E + q ∧
          minContent E + q ≤ maxContent U ∧ diagLo U (minContent E + q) ≤ j - θ ∧
          j - θ ≤ diagHi U (minContent E + q) := by
        exact ⟨by dsimp only [m, q] at *; omega, by dsimp only [m, q] at *; omega,
          by omega, by omega⟩
      exact hn ((mem_D hU).mpr hmem)
    · have hi : i - θ = diagLo U (m + t) := by
        have he := (hu t ht htw).1
        simp only [lt_irrefl, ite_false, sub_zero] at he
        dsimp [i, m] at he hrowUpper ⊢
        omega
      apply mem_translate.mpr
      change (i, i + (m + (p + t) - 1) + 1) - z ∈ U
      rw [show (i, i + (m + (p + t) - 1) + 1) - z =
        (i - θ, i - θ + (m + t)) by ext <;> simp [z] <;> ring, hi]
      exact diagLo_mem (splice_content_mem hU (by dsimp [m]; omega) (by omega))

/-- The returned literal omission words construct the legal ordinary mark. The
two additions may overlap in phase: their opposite sides of the full head keep
the intersection unchanged. The prior and later singleton pins give the full
periodic hat condition via the gluing window theorem. -/
theorem ordinary_live_inner_of_cap_words {E U : Diagram} {p w s t : ℤ}
    (hE : IsConnectedSkew E) (hU : IsConnectedSkew U)
    (hspan : (span E : ℤ) = p + w) (hwidth : (span U : ℤ) = w)
    (hmin : minContent U = minContent E)
    (hstart : diagLo E (minContent E) = diagLo U (minContent U))
    (hp : w < p) (hs : 0 < s) (hsw : s ≤ w) (ht : 0 ≤ t) (htw : t < w)
    (hpin₀ : diagLo E (minContent E + w) = diagHi E (minContent E + w))
    (hpin₁ : diagLo E (minContent E + p - 1) = diagHi E (minContent E + p - 1))
    (hwords : OrdinaryLiveCapWords E U p w s t) :
    ∃ ω : MarkedInner, ω.E = E ∧ ω.W = U ∧ ω.case = .a ∧ ω.period = p ∧
      ω.widthZ = w ∧ ω.IsLegal ∧ ω.HasPhases s t := by
  let m := minContent E
  let θ := diagHi E (maxContent E) - diagHi U (maxContent U)
  let z : ℤ × ℤ := (θ, θ + p)
  let ω := muOf E z .a
  have hper : content z = p := by simp [z, content]
  have hspanE := span_eq_of_isConnectedSkew hE
  have hspanU := span_eq_of_isConnectedSkew hU
  have hEmax : maxContent E = m + p + w - 1 := by dsimp [m]; omega
  have hUmax : maxContent U = m + w - 1 := by dsimp [m]; omega
  have hlast : diagHi E (maxContent E) = diagHi U (maxContent U) + θ := by
    dsimp [θ]; ring
  have hlo (k : ℤ) (hk : 0 ≤ k) (hk' : k < w) :
      diagLo E (m + k) = diagLo U (m + k) ∧
      diagHi E (m + k) = diagHi U (m + k) + (if s ≤ k then 1 else 0) := by
    simpa only [hmin] using ordinary_lower_cap_endpoints hE hU hwidth hspan hp hs hstart
      hwords k hk hk'
  have hhi (k : ℤ) (hk : 0 ≤ k) (hk' : k < w) :
      diagLo E (m + (p + k)) = diagLo U (m + k) + θ - (if k < t then 1 else 0) ∧
      diagHi E (m + (p + k)) = diagHi U (m + k) + θ := by
    simpa only [hmin] using ordinary_upper_cap_endpoints hE hU hwidth hspan hp htw hlast
      hwords k hk hk'
  have hrows (j : ℤ) (h₀ : m ≤ j) (h₁ : j ≤ m + w - 1) :
      (diagLo E j = diagLo U j ∧ diagHi E j = diagHi U j + (if s ≤ j - m then 1 else 0)) ∧
      (diagLo E (j + p) = diagLo U j + θ - (if j - m < t then 1 else 0) ∧
        diagHi E (j + p) = diagHi U j + θ) := by
    have h := hlo (j - m) (by omega) (by omega)
    have h' := hhi (j - m) (by omega) (by omega)
    rw [show m + (j - m) = j by ring] at h h'
    rw [show m + (p + (j - m)) = j + p by ring] at h'
    exact ⟨h, h'⟩
  have hgap (j : ℤ) (h₀ : m ≤ j) (h₁ : j ≤ maxContent E - content z) :
      gapLo E z j = -(if j - m < t then 1 else 0) ∧
      gapHi E z j = -(if s ≤ j - m then 1 else 0) := by
    have hr := hrows j h₀ (by rw [hEmax, hper] at h₁; omega)
    unfold gapLo gapHi
    rw [hper, hr.1.1, hr.1.2, hr.2.1, hr.2.2]
    change _ - θ = _ ∧ _ - θ = _
    constructor <;> ring
  have hneg : ∀ j, m ≤ j → j ≤ maxContent E - content z →
      gapLo E z j ≤ 0 ∧ gapHi E z j ≤ 0 := by
    intro j h₀ h₁
    obtain ⟨hl, hh⟩ := hgap j h₀ h₁
    rw [hl, hh]
    split_ifs <;> omega
  have G : GlueData E z := by
    refine ⟨hE, by rw [hper, hspan]; omega, by rw [hper, hspan]; omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j h₀ h₁
      have hj : j ≤ m + w - 1 := by rw [hEmax, hper] at h₁; omega
      have hr := hrows j h₀ hj
      have hin : diagLo U j ≤ diagHi U j := diagLo_le_diagHi
        (splice_content_mem hU (by rw [hmin]; exact h₀) (by rw [hUmax]; exact hj))
      rw [hper, hr.1.1, hr.1.2, hr.2.1, hr.2.2]
      change max _ (_ - θ) ≤ min _ (_ - θ)
      simp only [max_le_iff, le_min_iff]
      split_ifs <;> omega
    · intro j h₀ h₁
      obtain ⟨hl, hh⟩ := hgap j h₀ h₁
      rw [hl, hh]
      split_ifs <;> omega
    · intro j h₀ h₁
      obtain ⟨hl, hh⟩ := hgap j h₀ h₁
      rw [hl, hh]
      split_ifs <;> omega
    · intro j k hj hjk hk h
      obtain ⟨hjl, hjh⟩ := hgap j hj (hjk.trans hk)
      obtain ⟨hkl, hkh⟩ := hgap k (hj.trans hjk) hk
      rw [hjl, hjh] at h
      rw [hkl, hkh]
      by_cases hs' : s ≤ j - m <;> by_cases ht' : j - m < t <;>
        by_cases hs'' : s ≤ k - m <;> by_cases ht'' : k - m < t <;>
        simp only [hs', ht', hs'', ht'', ite_true, ite_false] at h ⊢ <;> omega
    · intro j k hj hjk hk h
      obtain ⟨hjl, hjh⟩ := hgap j hj (hjk.trans hk)
      obtain ⟨hkl, hkh⟩ := hgap k (hj.trans hjk) hk
      rw [hkl, hkh] at h
      rw [hjl, hjh]
      by_cases hs' : s ≤ j - m <;> by_cases ht' : j - m < t <;>
        by_cases hs'' : s ≤ k - m <;> by_cases ht'' : k - m < t <;>
        simp only [hs', ht', hs'', ht'', ite_true, ite_false] at h ⊢ <;> omega
    · intro j h₀ h₁ _
      exact (hneg (j + 1) (by omega) h₁).1
    · intro j h₀ h₁ hpos
      exact False.elim (not_lt_of_ge (hneg j h₀ (by omega)).1 hpos)
    · rw [hEmax, hper, show m + p + w - 1 - p + 1 = m + w by ring]
      exact hpin₀
    · rw [hper]
      exact hpin₁
  have hcopy : lowerCopy E z = U := by
    ext x
    obtain ⟨i, k⟩ := x
    have hcell : (i, k) = (i, i + (k - i)) := by ext <;> simp
    rw [hcell, lowerCopy_row hE, mem_D hU, hmin, hEmax, hUmax, hper]
    let j := k - i
    change ((m ≤ j ∧ j ≤ m + p + w - 1 ∧ diagLo E j ≤ i ∧ i ≤ diagHi E j) ∧
        (m ≤ j + p ∧ j + p ≤ m + p + w - 1 ∧
          diagLo E (j + p) ≤ i + θ ∧ i + θ ≤ diagHi E (j + p))) ↔
      m ≤ j ∧ j ≤ m + w - 1 ∧ diagLo U j ≤ i ∧ i ≤ diagHi U j
    by_cases hr : m ≤ j ∧ j ≤ m + w - 1
    · obtain ⟨hL, hU'⟩ := hrows j hr.1 hr.2
      rw [hL.1, hL.2, hU'.1, hU'.2]
      split_ifs <;> constructor <;> intro h <;> rcases h with ⟨ha, hb, hc, hd⟩ <;> omega
    · constructor <;> intro h <;> rcases h with ⟨ha, hb, hc, hd⟩ <;> omega
  have hω : ω = ⟨E, U, z, .a⟩ := by
    change MarkedInner.mk E (lowerCopy E z) z .a = _
    rw [hcopy]
  have hatt : ω.AttachmentMatches := by
    rw [hω]
    refine ⟨fun _ => ?_, by simp, by simp, by simp⟩
    exact ordinary_end_attach hE hU hspan hwidth hmin hp hs hsw ht htw hwords hlo hhi
  have hwf := G.isWellFormed_muOf .a hatt
  have hnon := (hwf.2.resolve_left (fun h => hU.2.1.ne_empty (hcopy.symm.trans h.1)))
  have hmax : ω.IsMaximalAtDisplacement := by
    intro W' h' hlt _ _ hshift
    apply hlt.2
    intro x hx
    change x ∈ lowerCopy E z
    have hshift' : translate z W' ⊆ E := hshift
    exact mem_lowerCopy.mpr ⟨(Finset.mem_powerset.mp h') hx,
      hshift' (mem_translate.mpr (by rw [add_sub_cancel_right]; exact hx))⟩
  have hlegal : ω.IsLegal :=
    G.isLegal_muOf (ordinary_glueData_rotate G hneg) .a hatt
      (hmax.isMaximal hE hnon)
  have hwω : ω.widthZ = w := by
    change (span (lowerCopy E z) : ℤ) = w
    rw [hcopy, hwidth]
  have hph : ω.IsPhases s t := by
    refine ⟨by omega, by omega, ht, by omega, ?_, ?_⟩
    · intro a ha hb
      have hr := hgap (m + a) (by omega) (by rw [hEmax, hper]; omega)
      change (0 < ω.dLo a ∨ ω.dHi a < 0) ↔ s ≤ a
      have hdl : ω.dLo a = gapLo E z (m + a) := by
        unfold MarkedInner.dLo MarkedInner.lo gapLo
        change diagLo E (m + (a + content z)) - z.1 - diagLo E (m + a) =
          diagLo E (m + a + content z) - diagLo E (m + a) - z.1
        rw [← add_assoc]; ring
      have hdh : ω.dHi a = gapHi E z (m + a) := by
        unfold MarkedInner.dHi MarkedInner.hi gapHi
        change diagHi E (m + (a + content z)) - z.1 - diagHi E (m + a) =
          diagHi E (m + a + content z) - diagHi E (m + a) - z.1
        rw [← add_assoc]; ring
      rw [hdl, hdh, hr.1, hr.2, add_sub_cancel_left]
      split_ifs <;> omega
    · intro a ha hb
      have hr := hgap (m + a) (by omega) (by rw [hEmax, hper]; omega)
      change (ω.dLo a < 0 ∨ 0 < ω.dHi a) ↔ a < t
      have hdl : ω.dLo a = gapLo E z (m + a) := by
        unfold MarkedInner.dLo MarkedInner.lo gapLo
        change diagLo E (m + (a + content z)) - z.1 - diagLo E (m + a) =
          diagLo E (m + a + content z) - diagLo E (m + a) - z.1
        rw [← add_assoc]; ring
      have hdh : ω.dHi a = gapHi E z (m + a) := by
        unfold MarkedInner.dHi MarkedInner.hi gapHi
        change diagHi E (m + (a + content z)) - z.1 - diagHi E (m + a) =
          diagHi E (m + a + content z) - diagHi E (m + a) - z.1
        rw [← add_assoc]; ring
      rw [hdl, hdh, hr.1, hr.2, add_sub_cancel_left]
      split_ifs <;> omega
  exact ⟨ω, rfl, hcopy, rfl, hper, hwω, hlegal, Or.inr ⟨hnon.1, hph⟩⟩

set_option maxHeartbeats 650000 in
-- The two native word branches elaborate the same splice through distinct boundary cases.
/-- The sewn child reads the complete first native word up to the private pin
and the true terminal native word after it, including the two outer closures. -/
theorem live_pin_splice_words {H : Diagram} (hH : IsConnectedSkew H)
    {p n w : ℤ} (hw : 0 < w) (hp : w < p) (hpn : p ≤ n)
    (hspan : (span H : ℤ) = n + w)
    (hpa : diagLo H (minContent H + p - 1) = diagHi H (minContent H + p - 1))
    (hpb : diagLo H (minContent H + n - 1) = diagHi H (minContent H + n - 1)) :
    let E := livePinSplice H (minContent H + p - 1) (minContent H + n - 1)
    (span E : ℤ) = p + w ∧
      (∀ k, 0 ≤ k → k < p → Xw E k = Xw H k ∧ Yw E k = Yw H k) ∧
      ∀ k, 0 ≤ k → k ≤ w → Xw E (p + k) = Xw H (n + k) ∧
        Yw E (p + k) = Yw H (n + k) := by
  let m := minContent H
  let a := m + p - 1
  let b := m + n - 1
  let E := livePinSplice H a b
  let d := livePinShift H a b
  have hsH := span_eq_of_isConnectedSkew hH
  have ha : m ≤ a := by dsimp [a]; omega
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hb : b ≤ maxContent H := by dsimp [b, m]; omega
  have hE := live_pin_splice_connected hH ha hab hb hpa hpb
  obtain ⟨hmin, hmax, hends⟩ := live_pin_splice_diagonals hH ha hab hb hpa hpb
  change minContent E = m at hmin
  change maxContent E = maxContent H + a - b at hmax
  change ∀ j, m ≤ j → j ≤ maxContent H + a - b →
    diagLo E j = spliceLo H a b j ∧ diagHi E j = spliceHi H a b j at hends
  have hfinal : maxContent E = m + p + w - 1 := by
    rw [hmax]
    dsimp [a, b, m]
    omega
  have hsE : (span E : ℤ) = p + w := by
    have he : (span E : ℤ) = maxContent E - minContent E + 1 := span_eq_of_isConnectedSkew hE
    rw [hfinal, hmin] at he
    dsimp only [m] at he
    omega
  have hl (k : ℤ) (hk : 0 ≤ k) (hkp : k < p) :
      diagLo E (m + k) = diagLo H (m + k) ∧ diagHi E (m + k) = diagHi H (m + k) := by
    have hh := hends (m + k) (by omega) (by dsimp [m, a, b]; omega)
    simpa only [spliceLo, spliceHi, ite_eq_left (show m + k ≤ a by dsimp [a]; omega)]
      using hh
  have hr (k : ℤ) (hk : p - 1 ≤ k) (hkw : k < p + w) :
      diagLo E (m + k) = diagLo H (m + n + (k - p)) + d.1 ∧
      diagHi E (m + k) = diagHi H (m + n + (k - p)) + d.1 := by
    have hh := hends (m + k) (by omega) (by dsimp [m, a, b]; omega)
    by_cases he : k = p - 1
    · subst k
      have hA : m + (p - 1) = a := by dsimp [a]; ring
      have hB : m + n + (p - 1 - p) = b := by dsimp [b]; ring
      rw [hA] at hh ⊢
      rw [hB]
      simp only [spliceLo, spliceHi, ite_eq_left le_rfl] at hh
      have hd : d.1 = diagLo H a - diagLo H b := rfl
      have hsingA : diagLo H a = diagHi H a := hpa
      have hsingB : diagLo H b = diagHi H b := hpb
      exact ⟨hh.1.trans (by rw [hd]; ring),
        hh.2.trans (by rw [← hsingA, ← hsingB, hd]; ring)⟩
    · have hcut : ¬ m + k ≤ a := by dsimp [a]; omega
      have hB : m + k - a + b = m + n + (k - p) := by dsimp [a, b]; ring
      simpa only [spliceLo, spliceHi, ite_eq_right hcut, hB] using hh
  refine ⟨hsE, ?_, ?_⟩
  · intro k hk hkp
    by_cases he : k = 0
    · subst k
      simp [Xw_zero, Yw_zero]
    · obtain ⟨hl₁, hh₁⟩ := hl k hk hkp
      obtain ⟨hl₀, hh₀⟩ := hl (k - 1) (by omega) (by omega)
      have hn : m + k - 1 = m + (k - 1) := by ring
      rw [Xw_of_mem (by omega) (by omega : k < (span E : ℤ)),
        Xw_of_mem (by omega) (by omega : k < (span H : ℤ)),
        Yw_of_mem (by omega) (by omega : k < (span E : ℤ)),
        Yw_of_mem (by omega) (by omega : k < (span H : ℤ))]
      simp only [wordA, wordB, bitA, bitB]
      rw [hmin]
      change (diagHi E (m + k - 1) - diagHi E (m + k) =
          diagHi H (m + k - 1) - diagHi H (m + k)) ∧
        (diagLo E (m + k - 1) - diagLo E (m + k) =
          diagLo H (m + k - 1) - diagLo H (m + k))
      rw [hn, hl₀, hl₁, hh₀, hh₁]
      exact ⟨rfl, rfl⟩
  · intro k hk hkw
    by_cases he : k = w
    · subst k
      rw [← hsE, ← hspan, Xw_span (SkewGluing.span_pos hE), Xw_span (SkewGluing.span_pos hH),
        Yw_span (SkewGluing.span_pos hE), Yw_span (SkewGluing.span_pos hH)]
      exact ⟨rfl, rfl⟩
    · have hpkw : p + k < p + w := by omega
      obtain ⟨hl₁, hh₁⟩ := hr (p + k) (by omega) hpkw
      obtain ⟨hl₀, hh₀⟩ := hr (p + k - 1) (by omega) (by omega)
      simp only [show p + k - p = k by ring, show p + k - 1 - p = k - 1 by ring] at *
      rw [Xw_of_mem (by omega) (by omega : p + k < (span E : ℤ)),
        Xw_of_mem (by omega) (by omega : n + k < (span H : ℤ)),
        Yw_of_mem (by omega) (by omega : p + k < (span E : ℤ)),
        Yw_of_mem (by omega) (by omega : n + k < (span H : ℤ))]
      simp only [wordA, wordB, bitA, bitB]
      rw [hmin]
      change (diagHi E (m + (p + k) - 1) - diagHi E (m + (p + k)) =
          diagHi H (m + (n + k) - 1) - diagHi H (m + (n + k))) ∧
        (diagLo E (m + (p + k) - 1) - diagLo E (m + (p + k)) =
          diagLo H (m + (n + k) - 1) - diagLo H (m + (n + k)))
      rw [show m + (p + k) - 1 = m + (p + k - 1) by ring, hl₀, hl₁, hh₀, hh₁,
        show m + (n + k) - 1 = m + n + (k - 1) by ring,
        show m + (n + k) = m + n + k by ring]
      constructor <;> ring

/-- The positions in the first and the true last bands of the original that are
sewn into the native child. The private interval is copied without replacing a
zero seam, repeated component, or genuine unit. -/
def ordinaryLiveReadPosition (p n k : ℤ) : ℤ :=
  if k < p then k else n + (k - p)

private theorem ordinary_nat_pos_bounds {p m w k : ℤ} (hp : 0 < p) (_hm : 1 ≤ m)
    (hw : 0 ≤ w) (_hk : 0 ≤ k) (hN : k ≤ m * p + w) :
    0 ≤ natPos p m k ∧ natPos p m k ≤ p + w := by
  by_cases hk0 : k ≤ 0
  · simp [natPos, hk0]; omega
  · rw [natPos, ite_eq_right hk0]
    let j := (k - 1) / p
    let r := (k - 1) % p
    have hr₀ : 0 ≤ r := Int.emod_nonneg _ hp.ne'
    have hr₁ : r < p := Int.emod_lt_of_pos _ hp
    have he : p * j + r = k - 1 := Int.mul_ediv_add_emod _ _
    change 0 ≤ k - p * min j (m - 1) ∧ k - p * min j (m - 1) ≤ p + w
    by_cases hj : j ≤ m - 1
    · rw [min_eq_left hj]
      omega
    · rw [min_eq_right (by omega : m - 1 ≤ j)]
      have hmul := mul_le_mul_of_nonneg_left (show m - 1 ≤ j by omega) hp.le
      have hpmp : p * (m - 1) = m * p - p := by ring
      constructor <;> omega

private theorem ribbon_card_of_pinned_heights {A : Diagram} (hA : IsConnectedSkew A)
    (hpin : ∀ j : ℤ, 0 ≤ j → j < (span A : ℤ) → hwd A j = 1) : A.card = span A := by
  unfold span contents
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy hc
  let j := content x - minContent A
  have hmin := minContent_le (content_mem_contents hx)
  have hmax := le_maxContent (content_mem_contents hx)
  have hspan := span_eq_of_isConnectedSkew hA
  have hp := hpin j (by dsimp [j]; omega) (by dsimp [j]; omega)
  rw [hwd_eq_height hA (by dsimp [j]; omega) (by dsimp [j]; omega),
    show minContent A + j = content x by dsimp [j]; ring] at hp
  change diagHi A (content x) - diagLo A (content x) + 1 = 1 at hp
  have hlo₁ : diagLo A (content x) ≤ x.1 := diagLo_le hx rfl
  have hhi₁ : x.1 ≤ diagHi A (content x) := le_diagHi hx rfl
  have hlo₂ : diagLo A (content x) ≤ y.1 := diagLo_le hy hc.symm
  have hhi₂ : y.1 ≤ diagHi A (content x) := le_diagHi hy hc.symm
  have hf : x.1 = y.1 := by omega
  apply Prod.ext hf
  change x.2 - x.1 = y.2 - y.1 at hc
  omega

set_option maxHeartbeats 850000 in
-- The decoder and its dependent pinned-word arguments share the large splice expressions.
/-- The HH child spliced at the actual two private pins decodes the unchanged
specified mate. The only words assumed are on the original physical diagram:
the two literal omissions and the pinned nonvariable slots (after the marked
head and private stationarity results). No geometry of the child or chart is
assumed. The complete weak zero-head pencil is a separate producer of these
nonvariable words. -/
theorem ordinary_live_pinned_chart {H U : Diagram} (hH : IsConnectedSkew H)
    (hU : IsConnectedSkew U) {p w s t : ℤ} {M : ℕ}
    (hM : 2 ≤ M) (hw : 0 < w) (hp : w < p) (hwidth : (span U : ℤ) = w)
    (hspan : (span H : ℤ) = (M : ℤ) * p + w)
    (hs : 0 < s) (hsw : s ≤ w) (ht : 0 ≤ t) (htw : t < w)
    (hmin : minContent U = minContent H)
    (hstart : diagLo H (minContent H) = diagLo U (minContent U))
    (hpa : diagLo H (minContent H + p - 1) = diagHi H (minContent H + p - 1))
    (hpb : diagLo H (minContent H + (M : ℤ) * p - 1) =
      diagHi H (minContent H + (M : ℤ) * p - 1))
    (hlow : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw H k = Xw U k - (if k = s then 1 else 0) ∧ Yw H k = Yw U k)
    (hhigh : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw H ((M : ℤ) * p + k) = Xw U k ∧
        Yw H ((M : ℤ) * p + k) = Yw U k - (if k = t then 1 else 0))
    (hpins : ∀ j : ℤ, 0 ≤ j → j < M → hwd H (j * p + w) = 1)
    (hfixed : ∀ k : ℤ, 0 ≤ k → k ≤ (span H : ℤ) →
      let read := ordinaryLiveReadPosition p ((M : ℤ) * p) (natPos p M k)
      (k % p ∉ holesB .a s t → Xw H k = Xw H read) ∧
      (k % p ∉ holesA .a s t → Yw H k = Yw H read)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf H ∧ χ.period = p ∧
      χ.ω.W = U ∧ χ.ω.case = .a ∧ χ.ω.HasPhases s t ∧
      χ.ω.E = livePinSplice H (minContent H + p - 1) (minContent H + (M : ℤ) * p - 1) ∧
      span χ.D = M ∧ χ.D.card = span χ.D ∧ χ.D.card < H.card ∧ χ.ω.E.card < H.card := by
  let m := minContent H
  let n := (M : ℤ) * p
  let a := m + p - 1
  let b := m + n - 1
  let E := livePinSplice H a b
  have hp0 : 0 < p := by omega
  have hpn : p ≤ n := by
    change p ≤ (M : ℤ) * p
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ M by omega) hp0.le
  have hN : (span H : ℤ) = n + w := hspan
  have hSH := span_eq_of_isConnectedSkew hH
  have ha : m ≤ a := by dsimp [a]; omega
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hb : b ≤ maxContent H := by dsimp [b, m] at *; omega
  have hE := live_pin_splice_connected hH ha hab hb hpa hpb
  obtain ⟨hminE, hmaxE, hends⟩ := live_pin_splice_diagonals hH ha hab hb hpa hpb
  obtain ⟨hspanE, hfirst, hlast⟩ := live_pin_splice_words hH hw hp hpn hN hpa hpb
  change maxContent E = maxContent H + a - b at hmaxE
  change ∀ k, m ≤ k → k ≤ maxContent H + a - b →
    diagLo E k = spliceLo H a b k ∧ diagHi E k = spliceHi H a b k at hends
  have hfinal : maxContent E = m + p + w - 1 := by
    rw [hmaxE]
    dsimp [a, b, m]
    omega
  have hm : minContent E = m := hminE
  have hb₁ : diagLo E (m + p - 1) = diagHi E (m + p - 1) := by
    have h := hends a ha (by dsimp [a, b]; omega)
    simp only [spliceLo, spliceHi, ite_eq_left le_rfl] at h
    change diagLo E a = diagHi E a
    exact h.1.trans (hpa.trans h.2.symm)
  have hb₀ : diagLo E (m + w) = diagHi E (m + w) := by
    have hh := hpins 0 (by omega) (by omega)
    simp only [zero_mul, zero_add] at hh
    rw [hwd_eq_height hH hw.le (by omega)] at hh
    change diagHi H (m + w) - diagLo H (m + w) + 1 = 1 at hh
    have h := hends (m + w) (by omega) (by dsimp [a, b, m]; omega)
    simp only [spliceLo, spliceHi, ite_eq_left (show m + w ≤ a by dsimp [a]; omega)] at h
    omega
  have he₀ : diagLo E (minContent E) = diagLo U (minContent U) := by
    have h := hends m le_rfl (by dsimp [a, b, m]; omega)
    simp only [spliceLo, ite_eq_left ha] at h
    rw [hm]
    exact h.1.trans hstart
  have hwords : OrdinaryLiveCapWords E U p w s t :=
    { lowerX := fun k hk hk' => (hfirst k hk (by omega)).1.trans (hlow k hk hk').1
      lowerY := fun k hk hk' => (hfirst k hk (by omega)).2.trans (hlow k hk hk').2
      upperX := fun k hk hk' => (hlast k hk hk').1.trans (hhigh k hk hk').1
      upperY := fun k hk hk' => (hlast k hk hk').2.trans (hhigh k hk hk').2 }
  obtain ⟨ω, hωE, hωW, hωa, hωp, hωw, hleg, hph⟩ :=
    ordinary_live_inner_of_cap_words hE hU hspanE hwidth (hmin.trans hm.symm) he₀ hp
      hs hsw ht htw (by rw [hm]; exact hb₀) (by rw [hm]; exact hb₁) hwords
  have hre (l : ℤ) (hl : 0 ≤ l) (hu : l ≤ p + w) :
      Xw H (ordinaryLiveReadPosition p n l) = Xw ω.E l ∧
      Yw H (ordinaryLiveReadPosition p n l) = Yw ω.E l := by
    rw [hωE]
    by_cases h : l < p
    · rw [ordinaryLiveReadPosition, ite_eq_left h]
      exact ⟨(hfirst l hl h).1.symm, (hfirst l hl h).2.symm⟩
    · rw [ordinaryLiveReadPosition, ite_eq_right h]
      have hl' := hlast (l - p) (by omega) (by omega)
      rw [show p + (l - p) = l by ring] at hl'
      exact ⟨hl'.1.symm, hl'.2.symm⟩
  have hreads : ∀ k : ℤ, 0 ≤ k → k ≤ (span H : ℤ) →
      (k % ω.period ∉ holesB ω.case s t → Xw H k = Xw ω.E (natPos ω.period M k)) ∧
      (k % ω.period ∉ holesA ω.case s t → Yw H k = Yw ω.E (natPos ω.period M k)) := by
    intro k hk hk'
    rw [hωp, hωa]
    obtain ⟨hl, hu⟩ := ordinary_nat_pos_bounds hp0 (by omega : 1 ≤ (M : ℤ)) hw.le hk
      (by omega : k ≤ (M : ℤ) * p + w)
    obtain ⟨hx, hy⟩ := hre _ hl hu
    exact ⟨fun h => ((hfixed k hk hk').1 h).trans hx,
      fun h => ((hfixed k hk hk').2 h).trans hy⟩
  obtain ⟨A, hA, hsA, hchart, -, hsample, hsize, -⟩ :=
    decoder hleg (by omega) hph hH (by omega : 1 ≤ M)
      (by rw [hωp, hωw]; exact hspan) hreads
  obtain ⟨hA₂, hE₂, hA', hE'⟩ := hsize hM
  have hR : A.card = span A := by
    apply ribbon_card_of_pinned_heights hA
    intro j hj hj'
    rw [hsA] at hj'
    rw [(hsample j hj hj').1, hωp, hωw]
    exact hpins j hj hj'
  exact ⟨⟨A, ω⟩, ⟨hA, hA₂, hE₂, hleg⟩, hchart, hωp, hωW, hωa, hph, hωE,
    hsA, hR, hA', hE'⟩

section LiteralFlags

open SkewRibbonPeriod (betaX betaY mem_betaX_iff_Xw mem_betaY_iff_Yw)

private theorem live_betaX_word {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ}
    (h₀ : 0 ≤ k) (h₁ : k ≤ (span D : ℤ)) : k ∈ betaX D ↔ Xw D k = 1 := by
  rw [mem_betaX_iff_Xw hD]
  by_cases hk : k = 0
  · subst k
    simp [Xw_zero]
  · simp [show (1 : ℤ) ≤ k by omega, h₁]

private theorem live_betaY_word {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ}
    (h₀ : 0 ≤ k) (h₁ : k ≤ (span D : ℤ)) : k ∈ betaY D ↔ Yw D k = 1 := by
  rw [mem_betaY_iff_Yw hD]
  by_cases hk : k = (span D : ℤ)
  · rw [hk, Yw_span (SkewGluing.span_pos hD)]
    simp
  · simp [h₀, show k < (span D : ℤ) by omega]

private theorem live_same_bit {x y : ℤ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : x = 1 ↔ y = 1) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

private theorem live_deleted_bit {x y k t : ℤ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (ht : k = t → y = 1) (h : x = 1 ↔ k ≠ t ∧ y = 1) :
    x = y - (if k = t then 1 else 0) := by
  by_cases hkt : k = t
  · have hy' := ht hkt
    rcases hx with rfl | rfl <;> simp_all
  · rw [ite_eq_right hkt, sub_zero]
    exact live_same_bit hx hy (h.trans ⟨And.right, fun hy' => ⟨hkt, hy'⟩⟩)

/-- The complete literal full-head flags with one deletion give the original
closed word receipts for `ordinary_live_pinned_chart`. The exterior flags
are included in `betaX` and `betaY`, not treated as interior positions. -/
theorem ordinary_live_words_of_flag_deletions {H U : Diagram}
    (hH : IsConnectedSkew H) (hU : IsConnectedSkew U) {n w s t : ℤ}
    (hn : 0 ≤ n) (hspan : (span H : ℤ) = n + w) (hwidth : (span U : ℤ) = w)
    (hs : s ∈ betaX U) (ht : t ∈ betaY U)
    (hlo : ∀ k, 0 ≤ k → k ≤ w →
      (k ∈ betaX H ↔ k ∈ (betaX U).erase s) ∧ (k ∈ betaY H ↔ k ∈ betaY U))
    (hhi : ∀ k, 0 ≤ k → k ≤ w →
      (n + k ∈ betaX H ↔ k ∈ betaX U) ∧ (n + k ∈ betaY H ↔ k ∈ (betaY U).erase t)) :
    (∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw H k = Xw U k - (if k = s then 1 else 0) ∧ Yw H k = Yw U k) ∧
    (∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw H (n + k) = Xw U k ∧ Yw H (n + k) = Yw U k - (if k = t then 1 else 0)) := by
  constructor
  · intro k h0 h1
    obtain ⟨hx, hy⟩ := hlo k h0 h1
    have hH₁ : k ≤ (span H : ℤ) := by omega
    have hU₁ : k ≤ (span U : ℤ) := by omega
    rw [Finset.mem_erase, live_betaX_word hH h0 hH₁, live_betaX_word hU h0 hU₁] at hx
    rw [live_betaY_word hH h0 hH₁, live_betaY_word hU h0 hU₁] at hy
    exact ⟨live_deleted_bit (Xw_bit hH h0 hH₁) (Xw_bit hU h0 hU₁)
      (fun h => (live_betaX_word hU h0 hU₁).mp (h.symm ▸ hs)) hx,
      live_same_bit (Yw_bit hH h0 hH₁) (Yw_bit hU h0 hU₁) hy⟩
  · intro k h0 h1
    obtain ⟨hx, hy⟩ := hhi k h0 h1
    have hH₀ : 0 ≤ n + k := by omega
    have hH₁ : n + k ≤ (span H : ℤ) := by omega
    have hU₁ : k ≤ (span U : ℤ) := by omega
    rw [live_betaX_word hH hH₀ hH₁, live_betaX_word hU h0 hU₁] at hx
    rw [Finset.mem_erase, live_betaY_word hH hH₀ hH₁, live_betaY_word hU h0 hU₁] at hy
    exact ⟨live_same_bit (Xw_bit hH hH₀ hH₁) (Xw_bit hU h0 hU₁) hx,
      live_deleted_bit (Yw_bit hH hH₀ hH₁) (Yw_bit hU h0 hU₁)
        (fun h => (live_betaY_word hU h0 hU₁).mp (h.symm ▸ ht)) hy⟩

end LiteralFlags

end SkewRestorationBash
