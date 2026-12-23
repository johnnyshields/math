/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsLive

/-!
# The extreme windows of a composite (`rs:class-size`)

The cells of `ω.compose A` on the first `q` diagonals are the cells of one translate of `E`.
-/

namespace SkewRestorationBash

open SkewGluing

variable {ω : MarkedInner}

theorem content_translate_add (v x : ℤ × ℤ) : content (x + v) = content x + content v := by
  simp [content]; ring

/-- The cells of the upper copy lie on diagonals at least `q` above the least content of `E`. -/
theorem upper_content_ge (hω : ω.IsLegal) {y : ℤ × ℤ} (hy : y ∈ ω.upper) :
    minContent ω.E + ω.period ≤ content y := by
  obtain ⟨hE, hm⟩ := hω.1
  rcases hm with hemp | hnon
  · obtain ⟨h1, -⟩ := hemp
    simp [MarkedInner.upper, h1, SkewGluing.translate] at hy
  · obtain ⟨hne, hW, hWE, hUE, hsw, hneU, -⟩ := hnon
    have hEne : ω.E.Nonempty := hE.2.1
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ ω.W, y = z + ω.v := by
      refine ⟨y - ω.v, ?_, by abel⟩
      simpa [MarkedInner.upper, mem_translate] using hy
    have h1 : minContent ω.E ≤ content z := by
      have : content (sw ω.E) ≤ content z := content_sw_le (hWE hz) 
      rwa [content_sw hEne] at this
    rw [content_translate_add]
    unfold MarkedInner.period at *
    omega

theorem content_ge_of_sub (v : ℤ × ℤ) {x : ℤ × ℤ} {E : Diagram} (hx : x - v ∈ E) :
    minContent E + content v ≤ content x := by
  have h1 : minContent E ≤ content (x - v) := minContent_le (content_mem_contents hx)
  have h2 : content x = content (x - v) + content v := by
    have := content_translate_add v (x - v)
    rwa [sub_add_cancel] at this
  omega

/-- **The first window.**  A cell of the composite on the first `q` diagonals lies in the copy of
`E` at the origin of a cell of the least diagonal of the outer. -/
theorem compose_low_window (hω : ω.IsLegal) {A : Diagram} (hA : IsConnectedSkew A)
    {x : ℤ × ℤ} (hx : x ∈ ω.compose A)
    (hlt : content x < minContent A * ω.period + minContent ω.E + ω.period) :
    ∃ d ∈ A, content d = minContent A ∧ x ∈ translate (ω.origin A d) ω.E := by
  have hq : 0 < ω.period := by
    have := hω.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  rcases (MarkedInner.mem_compose hA.2.1).mp hx with ⟨d, hd, hxd⟩ | ⟨d, hd, -, hxd⟩
  · refine ⟨d, hd, ?_, hxd⟩
    have hge := content_ge_of_sub (ω.origin A d) (mem_translate.mp hxd)
    rw [MarkedInner.content_origin] at hge
    have hmin : minContent A ≤ content d := minContent_le (content_mem_contents hd)
    by_contra hne
    have : minContent A + 1 ≤ content d := by omega
    nlinarith
  · exfalso
    have hge := content_ge_of_sub (ω.origin A d + ω.supplementalShift) (mem_translate.mp hxd)
    have hy : x - (ω.origin A d + ω.supplementalShift) ∈ ω.upper := mem_translate.mp hxd
    have hu := upper_content_ge hω hy
    have h2 : content x = content (x - (ω.origin A d + ω.supplementalShift)) +
        content (ω.origin A d + ω.supplementalShift) := by
      have := content_translate_add (ω.origin A d + ω.supplementalShift)
        (x - (ω.origin A d + ω.supplementalShift))
      rwa [sub_add_cancel] at this
    rw [content_translate_add, MarkedInner.content_origin, MarkedInner.content_supplementalShift]
      at h2
    have hmin : minContent A ≤ content d := minContent_le (content_mem_contents hd)
    nlinarith

/-- **The first window is one translate of `E`.**  On the first `q` diagonals the composite is the
copy of `E` at the origin of the southwest cell of the outer. -/
theorem compose_low_window_iff (hω : ω.IsLegal) {A : Diagram} (hA : IsConnectedSkew A)
    {x : ℤ × ℤ} (hlt : content x < minContent A * ω.period + minContent ω.E + ω.period) :
    x ∈ ω.compose A ↔ x ∈ translate (ω.origin A (sw A)) ω.E := by
  constructor
  · intro hx
    obtain ⟨d, hd, hdm, hxd⟩ := compose_low_window hω hA hx hlt
    rwa [MarkedInner.eq_sw_of_content hA hd hdm] at hxd
  · intro hx
    exact (MarkedInner.mem_compose hA.2.1).mpr (Or.inl ⟨sw A, sw_mem hA.2.1, hx⟩)

theorem content_le_of_sub (v : ℤ × ℤ) {x : ℤ × ℤ} {E : Diagram} (hx : x - v ∈ E) :
    content x ≤ maxContent E + content v := by
  have h1 : content (x - v) ≤ maxContent E := le_maxContent (content_mem_contents hx)
  have h2 : content x = content (x - v) + content v := by
    have := content_translate_add v (x - v)
    rwa [sub_add_cancel] at this
  omega

/-- The cells of `E` lie on at most `q + w` diagonals. -/
theorem maxContent_le (hω : ω.IsLegal) : maxContent ω.E ≤ minContent ω.E + ω.period + ω.width - 1 := by
  have h := hω.1.contents_eq
  have hne : ω.E.Nonempty := hω.1.1.2.1
  have this : maxContent ω.E ∈ contents ω.E := maxContent_mem hne
  rw [h] at this
  exact (Finset.mem_Icc.mp this).2

/-- **The last window.**  A cell of the composite on the last `q` diagonals lies in the copy of
`E` at the origin of a cell of the greatest diagonal of the outer. -/
theorem compose_high_window (hω : ω.IsLegal) {A : Diagram} (hA : IsConnectedSkew A)
    {x : ℤ × ℤ} (hx : x ∈ ω.compose A)
    (hge : maxContent A * ω.period + minContent ω.E + ω.width ≤ content x) :
    ∃ d ∈ A, content d = maxContent A ∧ x ∈ translate (ω.origin A d) ω.E := by
  have hq : 0 < ω.period := by
    have := hω.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hmaxE := maxContent_le hω
  rcases (MarkedInner.mem_compose hA.2.1).mp hx with ⟨d, hd, hxd⟩ | ⟨d, hd, hsr, hxd⟩
  · refine ⟨d, hd, ?_, hxd⟩
    have hle := content_le_of_sub (ω.origin A d) (mem_translate.mp hxd)
    rw [MarkedInner.content_origin] at hle
    have hmax : content d ≤ maxContent A := le_maxContent (content_mem_contents hd)
    by_contra hne
    have : content d + 1 ≤ maxContent A := by omega
    nlinarith
  · exfalso
    have hy : x - (ω.origin A d + ω.supplementalShift) ∈ ω.upper := mem_translate.mp hxd
    have hyE : x - (ω.origin A d + ω.supplementalShift) ∈ ω.E := by
      obtain ⟨-, hm⟩ := hω.1
      rcases hm with hemp | hnon
      · obtain ⟨h1, -⟩ := hemp
        simp [MarkedInner.upper, h1, SkewGluing.translate] at hy
      · exact hnon.2.2.2.1 hy
    have hle := content_le_of_sub (ω.origin A d + ω.supplementalShift) (mem_translate.mp
      (show x ∈ translate (ω.origin A d + ω.supplementalShift) ω.E from
        mem_translate.mpr hyE))
    rw [content_translate_add, MarkedInner.content_origin, MarkedInner.content_supplementalShift]
      at hle
    have hmax : content d ≤ maxContent A := le_maxContent (content_mem_contents hd)
    by_cases hlt : content d < maxContent A
    · have : content d + 1 ≤ maxContent A := by omega
      nlinarith
    · have hcd : content d = maxContent A := by omega
      have hn := hsr.1
      have : content (d.1 - 1, d.2) ≤ maxContent A := le_maxContent (content_mem_contents hn)
      simp only [content] at this hcd
      omega

/-- **The last window is one translate of `E`.** -/
theorem compose_high_window_iff (hω : ω.IsLegal) {A : Diagram} (hA : IsConnectedSkew A)
    {x : ℤ × ℤ} (hge : maxContent A * ω.period + minContent ω.E + ω.width ≤ content x) :
    x ∈ ω.compose A ↔ x ∈ translate (ω.origin A (ne A)) ω.E := by
  constructor
  · intro hx
    obtain ⟨d, hd, hdm, hxd⟩ := compose_high_window hω hA hx hge
    rwa [MarkedInner.eq_ne_of_content hA hd hdm] at hxd
  · intro hx
    exact (MarkedInner.mem_compose hA.2.1).mpr (Or.inl ⟨ne A, ne_mem hA.2.1, hx⟩)

/-- Every cell of `E` lies in the first `q` diagonals or the last `q` diagonals, since `w < q`:
`E` is the union of its two extreme windows. -/
theorem cell_in_extreme_window (hω : ω.IsLegal) {y : ℤ × ℤ} (hy : y ∈ ω.E) :
    content y < minContent ω.E + ω.period ∨ minContent ω.E + ω.width ≤ content y := by
  have hnar := hω.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  omega

theorem upper_subset_E (hω : ω.IsLegal) : ω.upper ⊆ ω.E := by
  obtain ⟨-, hm⟩ := hω.1
  rcases hm with hemp | hnon
  · obtain ⟨h1, -⟩ := hemp
    intro y hy
    simp [MarkedInner.upper, h1, SkewGluing.translate] at hy
  · exact hnon.2.2.2.1

theorem period_pos (hω : ω.IsLegal) : 0 < ω.period := by
  have := hω.2.2.1
  unfold MarkedInner.IsNarrow at this
  omega

/-- The least content of a composite, and its southwest cell. -/
theorem compose_sw (hω : ω.IsLegal) {A : Diagram} (hA : IsConnectedSkew A) :
    minContent (ω.compose A) = minContent A * ω.period + minContent ω.E ∧
    sw (ω.compose A) = ω.origin A (sw A) + sw ω.E := by
  have hq := period_pos hω
  have hF := hω.isConnectedSkew_compose hA
  have hEne : ω.E.Nonempty := hω.1.1.2.1
  have hmem : ω.origin A (sw A) + sw ω.E ∈ ω.compose A := by
    refine (MarkedInner.mem_compose hA.2.1).mpr (Or.inl ⟨sw A, sw_mem hA.2.1, ?_⟩)
    rw [mem_translate]
    simpa using sw_mem hEne
  have hc : content (ω.origin A (sw A) + sw ω.E) = minContent A * ω.period + minContent ω.E := by
    rw [content_translate_add, MarkedInner.content_origin, content_sw hEne, content_sw hA.2.1]
  have hmin : minContent (ω.compose A) = minContent A * ω.period + minContent ω.E := by
    apply le_antisymm
    · rw [← hc]; exact minContent_le (content_mem_contents hmem)
    · have hx := minContent_mem hF.2.1
      obtain ⟨i, hi⟩ := mem_contents_iff.mp hx
      have hx1 : (i, i + minContent (ω.compose A)) ∈ ω.compose A := hi
      have hx2 : content (i, i + minContent (ω.compose A)) = minContent (ω.compose A) := by
        simp [content]
      set x := (i, i + minContent (ω.compose A)) with hxdef
      rcases (MarkedInner.mem_compose hA.2.1).mp hx1 with ⟨d, hd, hxd⟩ | ⟨d, hd, -, hxd⟩
      · have := content_ge_of_sub (ω.origin A d) (mem_translate.mp hxd)
        rw [MarkedInner.content_origin] at this
        have hdm : minContent A ≤ content d := minContent_le (content_mem_contents hd)
        nlinarith
      · have hy := mem_translate.mp hxd
        have hu := upper_content_ge hω hy
        have h2 : content x = content (x - (ω.origin A d + ω.supplementalShift)) +
            content (ω.origin A d + ω.supplementalShift) := by
          have := content_translate_add (ω.origin A d + ω.supplementalShift)
            (x - (ω.origin A d + ω.supplementalShift))
          rwa [sub_add_cancel] at this
        rw [content_translate_add, MarkedInner.content_origin, MarkedInner.content_supplementalShift]
          at h2
        have hdm : minContent A ≤ content d := minContent_le (content_mem_contents hd)
        nlinarith
  exact ⟨hmin, (MarkedInner.eq_sw_of_content hF hmem (hc.trans hmin.symm)).symm⟩

/-- The greatest content of a composite, and its northeast cell. -/
theorem compose_ne (hω : ω.IsLegal) {A : Diagram} (hA : IsConnectedSkew A) :
    maxContent (ω.compose A) = maxContent A * ω.period + maxContent ω.E ∧
    ne (ω.compose A) = ω.origin A (ne A) + ne ω.E := by
  have hq := period_pos hω
  have hF := hω.isConnectedSkew_compose hA
  have hEne : ω.E.Nonempty := hω.1.1.2.1
  have hmem : ω.origin A (ne A) + ne ω.E ∈ ω.compose A := by
    refine (MarkedInner.mem_compose hA.2.1).mpr (Or.inl ⟨ne A, ne_mem hA.2.1, ?_⟩)
    rw [mem_translate]
    simpa using ne_mem hEne
  have hc : content (ω.origin A (ne A) + ne ω.E) = maxContent A * ω.period + maxContent ω.E := by
    rw [content_translate_add, MarkedInner.content_origin, content_ne hEne, content_ne hA.2.1]
  have hmax : maxContent (ω.compose A) = maxContent A * ω.period + maxContent ω.E := by
    apply le_antisymm
    · have hx := maxContent_mem hF.2.1
      obtain ⟨i, hi⟩ := mem_contents_iff.mp hx
      have hx1 : (i, i + maxContent (ω.compose A)) ∈ ω.compose A := hi
      have hx2 : content (i, i + maxContent (ω.compose A)) = maxContent (ω.compose A) := by
        simp [content]
      set x := (i, i + maxContent (ω.compose A)) with hxdef
      rcases (MarkedInner.mem_compose hA.2.1).mp hx1 with ⟨d, hd, hxd⟩ | ⟨d, hd, -, hxd⟩
      · have := content_le_of_sub (ω.origin A d) (mem_translate.mp hxd)
        rw [MarkedInner.content_origin] at this
        have hdm : content d ≤ maxContent A := le_maxContent (content_mem_contents hd)
        nlinarith
      · have hy := mem_translate.mp hxd
        have hyE := upper_subset_E hω hy
        have := content_le_of_sub (ω.origin A d + ω.supplementalShift)
          (mem_translate.mp (show x ∈ translate (ω.origin A d + ω.supplementalShift) ω.E from
            mem_translate.mpr hyE))
        rw [content_translate_add, MarkedInner.content_origin,
          MarkedInner.content_supplementalShift] at this
        have hdm : content d ≤ maxContent A := le_maxContent (content_mem_contents hd)
        nlinarith
    · rw [← hc]; exact le_maxContent (content_mem_contents hmem)
  exact ⟨hmax, (MarkedInner.eq_ne_of_content hF hmem (hc.trans hmax.symm)).symm⟩

theorem maxContent_eq (hω : ω.IsLegal) :
    maxContent ω.E = minContent ω.E + ω.period + ω.width - 1 := by
  have hne : ω.E.Nonempty := hω.1.1.2.1
  have h := hω.1.contents_eq
  apply le_antisymm (maxContent_le hω)
  apply le_maxContent
  rw [h]
  have hnar := hω.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have := minContent_mem hne
  rw [Finset.mem_Icc]
  constructor <;> omega

theorem content_sub_eq (u x : ℤ × ℤ) : content (x - u) = content x - content u := by
  have := content_translate_add u (x - u)
  rw [sub_add_cancel] at this
  omega

/-- One direction of the window comparison: a cell of the inner of `ω` goes into the inner of `ω'`
under the translation `s` determined by the two extreme windows. -/
theorem window_transport {ω ω' : MarkedInner} (hω : ω.IsLegal) (hω' : ω'.IsLegal)
    (hq : ω'.period = ω.period) (hw : ω'.width = ω.width) {A A' : Diagram}
    (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A') {u s : ℤ × ℤ}
    (hP : ∀ x, x ∈ ω.compose A ↔ x - u ∈ ω'.compose A')
    (hs1 : ω.origin A (sw A) - u - ω'.origin A' (sw A') = s)
    (hs2 : ω.origin A (ne A) - u - ω'.origin A' (ne A') = s) :
    ∀ y ∈ ω.E, y + s ∈ ω'.E := by
  have hEne : ω.E.Nonempty := hω.1.1.2.1
  have hEne' : ω'.E.Nonempty := hω'.1.1.2.1
  have hPeq : ω.compose A = translate u (ω'.compose A') := by
    ext x; simpa [mem_translate] using hP x
  have hF' := hω'.isConnectedSkew_compose hA'
  have hF := hω.isConnectedSkew_compose hA
  obtain ⟨hmin, hsw⟩ := compose_sw hω hA
  obtain ⟨hmin', hsw'⟩ := compose_sw hω' hA'
  obtain ⟨hmax, hne⟩ := compose_ne hω hA
  obtain ⟨hmax', hne'⟩ := compose_ne hω' hA'
  have hswP : sw (ω.compose A) = sw (ω'.compose A') + u := by
    rw [hPeq, sw_translate hF'.2.1]
  have hneP : ne (ω.compose A) = ne (ω'.compose A') + u := by
    rw [hPeq, ne_translate hF'.2.1]
  have hminu : minContent (ω.compose A) = minContent (ω'.compose A') + content u := by
    rw [← content_sw hF.2.1, ← content_sw hF'.2.1, hswP, content_translate_add]
  have hmaxu : maxContent (ω.compose A) = maxContent (ω'.compose A') + content u := by
    rw [← content_ne hF.2.1, ← content_ne hF'.2.1, hneP, content_translate_add]
  have hEmax := maxContent_eq hω
  have hEmax' := maxContent_eq hω'
  have hcsw : content (ω.origin A (sw A)) = minContent A * ω.period := by
    rw [MarkedInner.content_origin, content_sw hA.2.1]
  have hcne : content (ω.origin A (ne A)) = maxContent A * ω.period := by
    rw [MarkedInner.content_origin, content_ne hA.2.1]
  intro y hy
  rcases cell_in_extreme_window hω hy with hlo | hhi
  · -- first window
    have hx : y + ω.origin A (sw A) ∈ ω.compose A := by
      refine (compose_low_window_iff hω hA ?_).mpr ?_
      · rw [content_translate_add, hcsw]; omega
      · rw [mem_translate]; simpa using hy
    have hx' := (hP _).mp hx
    have hc : content (y + ω.origin A (sw A) - u) = content y + minContent A * ω.period -
        content u := by
      rw [content_sub_eq, content_translate_add, hcsw]
    have hx'' := (compose_low_window_iff hω' hA' (x := y + ω.origin A (sw A) - u) (by
      rw [hc]; omega)).mp hx'
    rw [mem_translate] at hx''
    have : y + ω.origin A (sw A) - u - ω'.origin A' (sw A') = y + s := by
      rw [← hs1]; abel
    rwa [this] at hx''
  · -- last window
    have hx : y + ω.origin A (ne A) ∈ ω.compose A := by
      refine (compose_high_window_iff hω hA ?_).mpr ?_
      · rw [content_translate_add, hcne]; omega
      · rw [mem_translate]; simpa using hy
    have hx' := (hP _).mp hx
    have hc : content (y + ω.origin A (ne A) - u) = content y + maxContent A * ω.period -
        content u := by
      rw [content_sub_eq, content_translate_add, hcne]
    have hx'' := (compose_high_window_iff hω' hA' (x := y + ω.origin A (ne A) - u) (by
      rw [hc]; omega)).mp hx'
    rw [mem_translate] at hx''
    have : y + ω.origin A (ne A) - u - ω'.origin A' (ne A') = y + s := by
      rw [← hs2]; abel
    rwa [this] at hx''

/-- **The two extreme windows determine the inner up to translation.**  If two legal marks of the
same period and width have composites equal up to a translation `u`, and their inners have the
same southwest-to-northeast displacement, then the inners are translates of one another. -/
theorem inner_eq_of_compose_eq {ω ω' : MarkedInner} (hω : ω.IsLegal) (hω' : ω'.IsLegal)
    (hq : ω'.period = ω.period) (hw : ω'.width = ω.width) {A A' : Diagram}
    (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A') {u : ℤ × ℤ}
    (hP : ∀ x, x ∈ ω.compose A ↔ x - u ∈ ω'.compose A')
    (hspan : ne ω'.E - sw ω'.E = ne ω.E - sw ω.E) :
    ∃ c : ℤ × ℤ, ∀ y, y ∈ ω'.E ↔ y - c ∈ ω.E := by
  have hF' := hω'.isConnectedSkew_compose hA'
  have hPeq : ω.compose A = translate u (ω'.compose A') := by
    ext x; simpa [mem_translate] using hP x
  obtain ⟨-, hsw⟩ := compose_sw hω hA
  obtain ⟨-, hsw'⟩ := compose_sw hω' hA'
  obtain ⟨-, hne⟩ := compose_ne hω hA
  obtain ⟨-, hne'⟩ := compose_ne hω' hA'
  have hswP : sw (ω.compose A) = sw (ω'.compose A') + u := by
    rw [hPeq, sw_translate hF'.2.1]
  have hneP : ne (ω.compose A) = ne (ω'.compose A') + u := by
    rw [hPeq, ne_translate hF'.2.1]
  have hs1 : ω.origin A (sw A) - u - ω'.origin A' (sw A') = sw ω'.E - sw ω.E := by
    have h : ω.origin A (sw A) + sw ω.E = ω'.origin A' (sw A') + sw ω'.E + u := by
      rw [← hsw, ← hsw', hswP]
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢ <;>
      omega
  have hs2 : ω.origin A (ne A) - u - ω'.origin A' (ne A') = sw ω'.E - sw ω.E := by
    have h : ω.origin A (ne A) + ne ω.E = ω'.origin A' (ne A') + ne ω'.E + u := by
      rw [← hne, ← hne', hneP]
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.mp hspan
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4 ⊢ <;>
      omega
  have hfwd := window_transport hω hω' hq hw hA hA' hP hs1 hs2
  have hP' : ∀ x, x ∈ ω'.compose A' ↔ x - (-u) ∈ ω.compose A := by
    intro x; rw [hP]; simp
  have hbwd := window_transport hω' hω hq.symm hw.symm hA' hA hP'
    (s := -(sw ω'.E - sw ω.E)) (by
      have : ω'.origin A' (sw A') - -u - ω.origin A (sw A) =
          -(ω.origin A (sw A) - u - ω'.origin A' (sw A')) := by abel
      rw [this, hs1])
    (by
      have : ω'.origin A' (ne A') - -u - ω.origin A (ne A) =
          -(ω.origin A (ne A) - u - ω'.origin A' (ne A')) := by abel
      rw [this, hs2])
  refine ⟨sw ω'.E - sw ω.E, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have := hbwd y hy
    simpa [sub_eq_add_neg] using this
  · have := hfwd _ hy
    simpa using this

end SkewRestorationBash
