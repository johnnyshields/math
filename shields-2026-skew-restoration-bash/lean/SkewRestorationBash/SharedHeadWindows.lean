/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.BalancedMarkTransfer
import SkewRestorationBash.UnequalMarkExit

/-!
# Shared physical head windows

Absolute agreement of both end windows gives the two native physical head
normalizers. The middle-band consumer recovers the windows on the actual
coequal child rather than assuming either cut or either coframe identity.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- The middle-band branch of `rs:cell-mark`, with no assumed mate head cut or
mark. The actual source minimum forces balance; the bounded square transports
the mark before it is used in any pure-cell free head. -/
theorem NondividingInnerRefinement.two_period_mark_admission {F Y : Diagram} {χ : Chart}
    (C : NondividingInnerRefinement χ Y) (hχ : χ.IsSourceMinimal F)
    (hSchur : cellSchur χ.ω.E = cellSchur Y)
    (hband₀ : C.source.period.toNat ≤ χ.ω.width)
    (hband₁ : χ.ω.width ≤ 2 * C.source.period.toNat - 2) :
    ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
      let α := χ.ω.translate (-(sw χ.ω.E))
      let β : MarkedInner := ⟨normalize Z, α.W, χ.ω.v, χ.ω.case⟩
      let γ := β.translate (sw Z)
      γ.IsLegal ∧ γ.E = Z ∧ γ.period = χ.ω.period ∧ γ.width = χ.ω.width ∧
        γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  have hψ := C.source_minimal.1
  have hq₂ := C.period_ge_two
  have hhNat : χ.ω.width + 2 ≤ 2 * C.source.period.toNat := by omega
  have hl : (C.source.period.toNat : ℤ) ≤ χ.ω.width := by exact_mod_cast hband₀
  have hh : (χ.ω.width : ℤ) + 2 ≤ 2 * (C.source.period.toNat : ℤ) := by exact_mod_cast hhNat
  rw [hψ.period_toNat] at hl hh
  have hh' : χ.ω.widthZ ≤ 2 * C.source.period - 2 := by
    change χ.ω.widthZ + 2 ≤ 2 * C.source.period at hh
    omega
  exact C.balanced_mark_transfer hχ.1 hSchur hband₀ hband₁
    (unequal_mark_exit hχ hψ C.source_minimal.2.1 hl hh' C.period_not_dvd)

open SkewAreaInduction (cellPhysicalCoframe cellPhysicalCoframe_translate
  cell_coframe_window_of_words)

private theorem diagonals_eq_of_window {E Y : Diagram} {k : ℤ}
    (h : ∀ x : ℤ × ℤ, content x = k → (x ∈ E ↔ x ∈ Y)) :
    diagLo E k = diagLo Y k ∧ diagHi E k = diagHi Y k := by
  have he : diagRows E k = diagRows Y k := by
    ext i
    simp only [diagRows, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hk⟩, hi⟩
      exact ⟨x, ⟨(h x hk).mp hx, hk⟩, hi⟩
    · rintro ⟨x, ⟨hx, hk⟩, hi⟩
      exact ⟨x, ⟨(h x hk).mpr hx, hk⟩, hi⟩
  exact ⟨congrArg (fun S : Finset ℤ => if hn : S.Nonempty then S.min' hn else 0) he,
    congrArg (fun S : Finset ℤ => if hn : S.Nonempty then S.max' hn else 0) he⟩

private theorem physical_coframe_eq_of_placed_diagonals {E Y : Diagram}
    (hE : IsConnectedSkew E) (hY : IsConnectedSkew Y) {w : ℕ}
    (hwE : w < SkewGluing.span E) (hwY : w < SkewGluing.span Y)
    (hd : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      diagLo E (minContent E + k) = diagLo Y (minContent Y + k) ∧
        diagHi E (minContent E + k) = diagHi Y (minContent Y + k))
    (hE₁ : hwd E w = 1) :
    ∀ k ≤ w, (cellPhysicalCoframe E).coeff k = (cellPhysicalCoframe Y).coeff k := by
  have hY₁ : hwd Y w = 1 := by
    rw [hwd_eq_height hY (by omega) (by omega), height, ← (hd w (by omega) le_rfl).1,
      ← (hd w (by omega) le_rfl).2, ← height, ← hwd_eq_height hE (by omega) (by omega)]
    exact hE₁
  have hwp : ((w + 1 : ℕ) : ℤ) - 1 = w := by push_cast; ring
  intro k hk
  refine cell_coframe_window_of_words hE hY (q := w + 1) (by omega) (by omega) (by omega)
    (by rwa [hwp]) (by rwa [hwp]) ?_ (by omega)
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp only [Nat.cast_zero, Xw_zero, Yw_zero, and_self]
  · have hdj := hd j (by omega) (by omega)
    have hdprev := hd ((j : ℤ) - 1) (by omega) (by omega)
    have he (a : ℤ) : a + (j : ℤ) - 1 = a + ((j : ℤ) - 1) := by ring
    constructor
    · rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega)]
      unfold wordB bitB
      rw [he, he, hdj.2, hdprev.2]
    · rw [Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega)]
      unfold wordA bitA
      rw [he, he, hdj.1, hdprev.1]

private theorem mark_first_head_height {ω : MarkedInner} (hω : ω.IsLegal) :
    hwd ω.E ω.width = 1 := by
  have hw : (ω.width : ℤ) = ω.widthZ := rfl
  have hp := hω.period_pos
  have hN := hω.1.span_eq
  have hlt : (ω.width : ℤ) < SkewGluing.span ω.E := by omega
  rw [hwd_eq_height hω.1.1 (by omega) hlt, hw]
  change ω.hi ω.widthZ - ω.lo ω.widthZ + 1 = 1
  rw [hω.private_singletons.1, sub_self, zero_add]

/-- The common absolute windows of an admitted mark determine both actual
head coframe prefixes (`a27geometry:shared-heads`, `a27geometry:head-normalizers`).
In the reflected read the first diagonal is the actual northeast diagonal,
not a new or independently positioned boundary. -/
theorem shared_head_coframes_of_mark_windows {ω : MarkedInner} (hω : ω.IsLegal)
    {Y : Diagram}
    (M : MarkWindows (normalize ω.E) (normalize Y) 0 (SkewGluing.span ω.E) ω.width) :
    ∀ k ≤ ω.width,
      (cellPhysicalCoframe ω.E).coeff k = (cellPhysicalCoframe Y).coeff k ∧
      (cellPhysicalCoframe (SkewGluing.rotate ω.E)).coeff k =
        (cellPhysicalCoframe (SkewGluing.rotate Y)).coeff k := by
  let E := normalize ω.E
  let Z := normalize Y
  let w := ω.width
  let N := SkewGluing.span ω.E
  have hY : IsConnectedSkew Y := by
    have hz := isConnectedSkew_translate (sw Y) M.conn'
    change IsConnectedSkew (SkewGluing.translate (sw Y) (SkewGluing.translate (-(sw Y)) Y)) at hz
    simpa only [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero] using hz
  have hα : (ω.translate (-(sw ω.E))).IsLegal := isLegal_translate _ hω
  have hAl : hwd E w = 1 := by
    have h := mark_first_head_height hα
    change hwd (SkewGluing.normalize ω.E) ω.width = 1
    simpa only [SkewGluing.normalize, MarkedInner.translate_E, width_translate] using h
  have hAr : hwd (SkewGluing.rotate E) w = 1 := by
    have h := mark_first_head_height (isLegal_rotate hα)
    change hwd (SkewGluing.rotate (SkewGluing.normalize ω.E)) ω.width = 1
    simpa only [SkewGluing.normalize, MarkedInner.rotate_E, MarkedInner.translate_E,
      width_rotate, width_translate] using h
  have hminE : minContent E = 0 := by
    have h := content_sw M.conn.2.1
    rw [M.sw_eq] at h
    simpa [content] using h.symm
  have hminZ : minContent Z = 0 := by
    have h := content_sw M.conn'.2.1
    rw [M.sw_eq'] at h
    simpa [content] using h.symm
  have hmaxE : maxContent E = (N : ℤ) - 1 := maxContent_normalize hω.1.1
  have hmaxZ : maxContent Z = (N : ℤ) - 1 := by
    have hspan : SkewGluing.span Y = N := (span_normalize Y).symm.trans M.span_eq'
    change maxContent (SkewGluing.normalize Y) = (N : ℤ) - 1
    rw [maxContent_normalize hY, hspan]
  have hlt : 2 * w < N := M.two_mul_lt
  have hE : w < SkewGluing.span E := by rw [M.span_eq]; omega
  have hZ : w < SkewGluing.span Z := by rw [M.span_eq']; omega
  have hdL (k : ℤ) (_hk : 0 ≤ k) (hkw : k ≤ w) :
      diagLo E (minContent E + k) = diagLo Z (minContent Z + k) ∧
        diagHi E (minContent E + k) = diagHi Z (minContent Z + k) := by
    rw [hminE, hminZ, zero_add]
    exact diagonals_eq_of_window (fun x hx => M.lower_ext (by rw [hx]; exact hkw))
  have hdH (k : ℤ) (hk : 0 ≤ k) (hkw : k ≤ w) :
      diagLo E ((N : ℤ) - 1 - k) = diagLo Z ((N : ℤ) - 1 - k) ∧
        diagHi E ((N : ℤ) - 1 - k) = diagHi Z ((N : ℤ) - 1 - k) := by
    apply diagonals_eq_of_window
    intro x hx
    have he := M.upper_ext (x := x) (by rw [hx]; omega)
    simpa only [sub_zero] using he.symm
  have hdR (k : ℤ) (hk : 0 ≤ k) (hkw : k ≤ w) :
      diagLo (SkewGluing.rotate E) (minContent (SkewGluing.rotate E) + k) =
        diagLo (SkewGluing.rotate Z) (minContent (SkewGluing.rotate Z) + k) ∧
      diagHi (SkewGluing.rotate E) (minContent (SkewGluing.rotate E) + k) =
        diagHi (SkewGluing.rotate Z) (minContent (SkewGluing.rotate Z) + k) := by
    rw [minContent_rotate M.conn.2.1, minContent_rotate M.conn'.2.1, hmaxE, hmaxZ,
      show -((N : ℤ) - 1) + k = -((N : ℤ) - 1 - k) by ring,
      diagLo_rotate, diagLo_rotate, diagHi_rotate, diagHi_rotate]
    simp only [neg_neg]
    rw [(hdH k hk hkw).1, (hdH k hk hkw).2]
    exact ⟨rfl, rfl⟩
  have hL := physical_coframe_eq_of_placed_diagonals M.conn M.conn' hE hZ hdL hAl
  have hR := physical_coframe_eq_of_placed_diagonals (isConnectedSkew_rotate M.conn)
    (isConnectedSkew_rotate M.conn') (by rwa [span_rotate]) (by rwa [span_rotate]) hdR hAr
  have translate_coframe (D : Diagram) (hD : IsConnectedSkew D) :
      cellPhysicalCoframe (normalize D) = cellPhysicalCoframe D :=
    cellPhysicalCoframe_translate hD (-(sw D))
  have translate_rotated (D : Diagram) (hD : IsConnectedSkew D) :
      cellPhysicalCoframe (SkewGluing.rotate (normalize D)) =
        cellPhysicalCoframe (SkewGluing.rotate D) := by
    unfold SkewGluing.normalize
    rw [rotate_translate_eq, cellPhysicalCoframe_translate (isConnectedSkew_rotate hD)]
  intro k hk
  have hl := hL k hk
  have hr := hR k hk
  change (cellPhysicalCoframe (normalize ω.E)).coeff k =
    (cellPhysicalCoframe (normalize Y)).coeff k at hl
  change (cellPhysicalCoframe (SkewGluing.rotate (normalize ω.E))).coeff k =
    (cellPhysicalCoframe (SkewGluing.rotate (normalize Y))).coeff k at hr
  rw [translate_coframe _ hω.1.1, translate_coframe _ hY] at hl
  rw [translate_rotated _ hω.1.1, translate_rotated _ hY] at hr
  exact ⟨hl, hr⟩

/-- After the actual unequal exit the complete mark windows are available
on the same oriented coequal child, with no assumed cuts or marks on it.
This is the middle-band geometric input of `a27geometry:shared-heads`. -/
theorem NondividingInnerRefinement.two_period_native_windows {F Y Z : Diagram} {χ : Chart}
    (C : NondividingInnerRefinement χ Y) (hχ : χ.IsSourceMinimal F)
    (hZ : C.mate.IsChartOf Z) (hSchur : cellSchur χ.ω.E = cellSchur Z)
    (hband₀ : C.source.period.toNat ≤ χ.ω.width)
    (hband₁ : χ.ω.width ≤ 2 * C.source.period.toNat - 2) :
    MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Z) 0
      (SkewGluing.span χ.ω.E) χ.ω.width := by
  let ω := χ.ω
  let η := C.source.ω
  let A := C.source.D
  let B := C.mate.D
  have hω := hχ.1.2.2.2
  have hψ := C.source_minimal.1
  have hη : η.IsLegal := hψ.2.2.2
  have hA : IsConnectedSkew A := hψ.1
  have hB : IsConnectedSkew B := C.mate_proper.1
  have hM := two_le_span_of_two_le_card hA hψ.2.1
  have hAB : cellSchur A = cellSchur B := C.outer_schur_eq
  have hspan := span_eq_of_cellSchur_eq hA hB hAB
  have hq₂ := C.period_ge_two
  have hw0 : 1 ≤ ω.width := by change 1 ≤ χ.ω.width; omega
  have hn : χ.ω.width + 2 ≤ 2 * C.source.period.toNat := by omega
  have hl : (C.source.period.toNat : ℤ) ≤ χ.ω.width := by exact_mod_cast hband₀
  have hh : (χ.ω.width : ℤ) + 2 ≤ 2 * (C.source.period.toNat : ℤ) := by exact_mod_cast hn
  rw [hψ.period_toNat] at hl hh
  have hh' : χ.ω.widthZ ≤ 2 * C.source.period - 2 := by
    change χ.ω.widthZ + 2 ≤ 2 * C.source.period at hh
    omega
  have hw1 : ω.widthZ + 1 < 2 * η.period := by
    change χ.ω.widthZ + 1 < 2 * C.source.period
    omega
  have hbal := unequal_mark_exit hχ hψ C.source_minimal.2.1 hl hh' C.period_not_dvd
  obtain ⟨_, _, _, _, hL, hL', hR, hR', _⟩ := C.two_period_end_bits hχ.1 hband₀ hband₁
  have hends := balanced_outer_head_return hA hB hM hAB (hL.trans hL'.symm)
    (hR.trans hR'.symm) hbal
  obtain ⟨u, hu⟩ := C.source_minimal.2.1
  obtain ⟨v, hv⟩ := hZ
  have hE : ω.E = SkewGluing.translate u (η.compose A) := hu
  have hZ' : Z = SkewGluing.translate v (η.compose B) := by
    simpa only [Chart.parent, C.same_mark] using hv
  have hAc := hη.isConnectedSkew_compose hA
  have hBc := hη.isConnectedSkew_compose hB
  have hZc : IsConnectedSkew Z := hZ' ▸ isConnectedSkew_translate v hBc
  have hwhole : cellSchur (η.compose A) = cellSchur (η.compose B) := by
    change cellSchur ω.E = cellSchur Z at hSchur
    rwa [hE, hZ', cellSchur_translate, cellSchur_translate] at hSchur
  have hN : SkewGluing.span ω.E = SkewGluing.span (η.compose A) := by rw [hE, span_translate]
  have hNZ : SkewGluing.span Z = SkewGluing.span ω.E := by
    rw [hZ', span_translate, ← span_eq_of_cellSchur_eq hAc hBc hwhole, ← hN]
  have hSn : SkewGluing.normalize ω.E = SkewGluing.normalize (η.compose A) := by
    rw [hE, normalize_translate hAc.2.1]
  have hTn : SkewGluing.normalize Z = SkewGluing.normalize (η.compose B) := by
    rw [hZ', normalize_translate hBc.2.1]
  have hSep : 2 * ω.width < SkewGluing.span ω.E := by
    have hp : (SkewGluing.span ω.E : ℤ) = ω.period + (ω.width : ℤ) := hω.1.span_eq
    have hwn : (ω.width : ℤ) < ω.period := hω.2.2.1.2
    exact_mod_cast (by omega : 2 * (ω.width : ℤ) < SkewGluing.span ω.E)
  change MarkWindows (SkewGluing.normalize ω.E) (SkewGluing.normalize Z) 0
    (SkewGluing.span ω.E) ω.width
  refine ⟨isConnectedSkew_normalize hω.1.1, isConnectedSkew_normalize hZc,
    sw_normalize_eq hω.1.1, sw_normalize_eq hZc, span_normalize _,
    (span_normalize _).trans hNZ, hw0, hSep, ?_, ?_, by simp [content]⟩
  · intro x hx hv
    rw [hSn, hTn]
    exact normalized_composite_first hη hA hB hspan hM hends.1.1 hends.1.2 hx
      (by change content x ≤ ω.widthZ at hv; omega)
  · intro x hx hv
    rw [hSn, hTn, SkewGluing.translate_zero]
    rw [hN] at hx hv
    exact (normalized_composite_last hη hA hB hspan hM hwhole hends.2.1.1 hends.2.1.2
      (by change (ω.width : ℤ) + 1 < 2 * η.period at hw1; omega) hv).symm

/-- The actual synchronized child has both original native head normalizers in
the admitted orientation (`a27geometry:head-normalizers`). This is the
middle-band input to the downstream pure-cell free-head word argument. -/
theorem NondividingInnerRefinement.two_period_shared_head_coframes {F Y : Diagram} {χ : Chart}
    (C : NondividingInnerRefinement χ Y) (hχ : χ.IsSourceMinimal F)
    (hSchur : cellSchur χ.ω.E = cellSchur Y)
    (hband₀ : C.source.period.toNat ≤ χ.ω.width)
    (hband₁ : χ.ω.width ≤ 2 * C.source.period.toNat - 2) :
    ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Z) 0
        (SkewGluing.span χ.ω.E) χ.ω.width ∧
      ∀ k ≤ χ.ω.width,
        (cellPhysicalCoframe χ.ω.E).coeff k = (cellPhysicalCoframe Z).coeff k ∧
        (cellPhysicalCoframe (SkewGluing.rotate χ.ω.E)).coeff k =
          (cellPhysicalCoframe (SkewGluing.rotate Z)).coeff k := by
  obtain ⟨Z, horient, hZ, hSZ⟩ :
      ∃ Z, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
        C.mate.IsChartOf Z ∧ cellSchur χ.ω.E = cellSchur Z := by
    rcases C.mate_chart with hc | hc
    · exact ⟨Y, Or.inl rfl, hc, hSchur⟩
    · exact ⟨SkewGluing.rotate Y, Or.inr rfl, hc, (cellSchur_rotate Y) ▸ hSchur⟩
  have M := C.two_period_native_windows hχ hZ hSZ hband₀ hband₁
  exact ⟨Z, horient, M, shared_head_coframes_of_mark_windows hχ.1.2.2.2 M⟩

end SkewRestorationBash
