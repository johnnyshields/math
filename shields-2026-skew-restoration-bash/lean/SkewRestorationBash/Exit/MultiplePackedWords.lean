/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePacked
import SkewRestorationBash.Exit.StraightHeadNativeSeam
import SkewRestorationBash.Exit.CellsPlacedChild
import SkewRestorationBash.Exit.CellsSeamsOccupied

/-!
# Head words of the mate inside a high child

A high component `Y` of the mate is a placed block, and the mate's words on the block are the
words of `Y`.  If `Y` is a composition `ω ∘ A` through the carried mark, its words at grid `i` of
the block are the native band words of the mark, so the mate's head words at the grids `a, …, a+t`
off the holes of the mark are those of the inner.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

/-- The head words at one grid from the band words of a composite at positive positions. -/
theorem head_words_of_band {ω : MarkedInner} (hLN : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hf : 2 ≤ ω.period) {H A : Diagram} (hA : IsConnectedSkew A) {k : ℕ}
    {i : ℤ} (hi0 : 0 ≤ i) (hi1 : i ≤ (span A : ℤ))
    (hw : ∀ x : ℤ, 0 < x → x ≤ ω.widthZ →
      Xw H ((k : ℤ) * ω.period + x) = Xw (ω.compose A) (i * ω.period + x) ∧
      Yw H ((k : ℤ) * ω.period + x) = Yw (ω.compose A) (i * ω.period + x)) :
    CellsHeadWordsAt H ω s t k := by
  intro r hr0 hrw
  obtain ⟨e1, e2⟩ := hw r hr0 hrw
  obtain ⟨n1, n2⟩ := terminal_native_word_nonport hLN hph hf hA hi0 hi1 hr0.le hrw
  have d := (terminal_dual_mark_words' hLN hph hr0.le hrw).2
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [e1, n1 hx]
    rcases hc : ω.case <;> simp_all [holesB]
  · rw [e2, n2 hx]
    rcases hc : ω.case <;> simp_all [holesA]

/-- An interior component is a translate of the composition of the mark with an outer: the form of
its chart through the carried mark. -/
def ChildThrough (ω : MarkedInner) (Y : Diagram) : Prop :=
  ∃ (A : Diagram) (v : ℤ × ℤ), IsConnectedSkew A ∧ Y = translate v (ω.compose A)

/-- The mate's head words at the grids of a high child, from the child's chart through the carried
mark.  The grids are `a, …, a + t` for a block placed at `a p` of length `t p + w`. -/
theorem child_head_words {ω : MarkedInner} (hLN : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hf : 2 ≤ ω.period) {H : Diagram} (hH : IsConnectedSkew H) {n : ℕ}
    (hspan : span H = n + 1)
    (hch : ∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y)
    {a : ℕ} {Y : Diagram} (hY : Y ∈ edgeComponents (interior H))
    (hh : ω.period.toNat ≤ span Y)
    (e : (minContent Y - minContent H).toNat = a * ω.period.toNat) :
    ∀ i : ℕ, ∀ A : Diagram, IsConnectedSkew A → span Y = span A * ω.period.toNat + ω.width →
      i ≤ span A → CellsHeadWordsAt H ω s t (a + i) := by
  intro i A hA hSY hi
  have hp0 : 0 < ω.period.toNat := by have := hLN.1.period_pos; omega
  have hpl := cells_component_placed hH hY
  rw [e] at hpl
  obtain ⟨Y', hY', hsp', hwords⟩ := cells_placed_words hH hspan hpl
  have hY'h : ω.period.toNat ≤ span Y' := by omega
  obtain ⟨A', v, hA', hY'eq⟩ := hch Y' hY' hY'h
  have hcc := hLN.1.isConnectedSkew_compose hA'
  have hspanc : span (ω.compose A') = span Y' := by rw [hY'eq, span_translate]
  have hper : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hLN.1.period_pos.le
  have hcz : (span (ω.compose A') : ℤ) = (span A' : ℤ) * ω.period + ω.widthZ :=
    MarkedInner.span_compose_Z hLN.1 hA'
  -- A and A' have the same span, hence the same grids
  have hSA : span A' * ω.period.toNat + ω.width = span A * ω.period.toNat + ω.width := by
    have h1 : (span Y' : ℤ) = ((span A' * ω.period.toNat + ω.width : ℕ) : ℤ) := by
      push_cast; rw [← hspanc, hcz, hper]; rfl
    omega
  have hAA : span A' = span A := Nat.eq_of_mul_eq_mul_right hp0 (by omega)
  refine head_words_of_band hLN hph hf hA' (k := a + i) (i := (i : ℤ)) (by positivity)
    (by rw [hAA]; exact_mod_cast hi) ?_
  intro x hx0 hxw
  obtain ⟨xn, rfl⟩ : ∃ xn : ℕ, x = xn := ⟨x.toNat, (Int.toNat_of_nonneg hx0.le).symm⟩
  have hxn : xn ≤ ω.width := by
    have : (xn : ℤ) ≤ (ω.width : ℤ) := hxw
    exact_mod_cast this
  have hk : 0 < i * ω.period.toNat + xn := by omega
  have hkS : i * ω.period.toNat + xn ≤ span Y' := by
    have : i * ω.period.toNat ≤ span A' * ω.period.toNat := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpos : ((a + i : ℕ) : ℤ) * ω.period + (xn : ℤ) =
      (((a * ω.period.toNat + (i * ω.period.toNat + xn)) : ℕ) : ℤ) := by
    push_cast; rw [hper]; ring
  have hpos' : ((i : ℤ) * ω.period + (xn : ℤ)) = (((i * ω.period.toNat + xn) : ℕ) : ℤ) := by
    push_cast; rw [hper]
  have hcl := terminal_close_translate' hcc v (x := ((i * ω.period.toNat + xn : ℕ) : ℤ))
    (by positivity) (by rw [hspanc]; exact_mod_cast hkS)
  rw [← hY'eq] at hcl
  have hHY : Xw H (((a * ω.period.toNat + (i * ω.period.toNat + xn)) : ℕ) : ℤ) =
        Xw Y' ((i * ω.period.toNat + xn : ℕ) : ℤ) ∧
      Yw H (((a * ω.period.toNat + (i * ω.period.toNat + xn)) : ℕ) : ℤ) =
        Yw Y' ((i * ω.period.toNat + xn : ℕ) : ℤ) := by
    rcases Nat.lt_or_ge (i * ω.period.toNat + xn) (span Y') with hlt | hge
    · exact hwords _ hk (by omega)
    · have heq : i * ω.period.toNat + xn = span Y' := by omega
      have htop := cells_placed_top hH hspan hpl
      have e2 : a * ω.period.toNat + (i * ω.period.toNat + xn) = a * ω.period.toNat + span Y := by
        omega
      rw [e2, heq]
      have hs1 : 1 ≤ (span Y' : ℤ) := SkewGluing.span_pos (isConnectedSkew_component
        (CornerGluing.IsSkew.interior hH.1) hY' |> fun h => h)
      rw [Xw_span hs1, Yw_span hs1]
      exact htop
  rw [hpos, hpos']
  exact ⟨hHY.1.trans hcl.1, hHY.2.trans hcl.2⟩

/-- The mate's complete head band at every grid `a, …, a + t` of a high child is a native band of
the carried mark: the child's words, positions `0` through `w`, including the seam. -/
theorem child_native_head {ω : MarkedInner} (hLN : ω.IsLegalNonempty)
    {H : Diagram} (hH : IsConnectedSkew H) {n : ℕ} (hspan : span H = n + 1)
    (hch : ∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y)
    {a : ℕ} (ha : 1 ≤ a) {Y : Diagram} (hY : Y ∈ edgeComponents (interior H))
    (hh : ω.period.toNat ≤ span Y)
    (e : (minContent Y - minContent H).toNat = a * ω.period.toNat) :
    ∀ i : ℕ, ∀ A : Diagram, IsConnectedSkew A → span Y = span A * ω.period.toNat + ω.width →
      i ≤ span A → CellsNativeHeadAt H ω (a + i) := by
  intro i A hA hSY hi
  have hp0 : 0 < ω.period.toNat := by have := hLN.1.period_pos; omega
  have hpl := cells_component_placed hH hY
  rw [e] at hpl
  obtain ⟨Y', hY', hsp', hwords⟩ := cells_placed_words hH hspan hpl
  have hY'h : ω.period.toNat ≤ span Y' := by omega
  obtain ⟨A', v, hA', hY'eq⟩ := hch Y' hY' hY'h
  have hcc := hLN.1.isConnectedSkew_compose hA'
  have hspanc : span (ω.compose A') = span Y' := by rw [hY'eq, span_translate]
  have hper : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hLN.1.period_pos.le
  have hcz : (span (ω.compose A') : ℤ) = (span A' : ℤ) * ω.period + ω.widthZ :=
    MarkedInner.span_compose_Z hLN.1 hA'
  have hSA : span A' * ω.period.toNat + ω.width = span A * ω.period.toNat + ω.width := by
    have h1 : (span Y' : ℤ) = ((span A' * ω.period.toNat + ω.width : ℕ) : ℤ) := by
      push_cast; rw [← hspanc, hcz, hper]; rfl
    omega
  have hAA : span A' = span A := Nat.eq_of_mul_eq_mul_right hp0 (by omega)
  have hs1 : 1 ≤ (span Y' : ℤ) :=
    SkewGluing.span_pos (isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY')
  refine ⟨A', hA', (i : ℤ), by positivity, by rw [hAA]; exact_mod_cast hi, ?_⟩
  intro x hx0 hxw
  obtain ⟨xn, rfl⟩ : ∃ xn : ℕ, x = xn := ⟨x.toNat, (Int.toNat_of_nonneg hx0).symm⟩
  have hxn : xn ≤ ω.width := by
    have : (xn : ℤ) ≤ (ω.width : ℤ) := hxw
    exact_mod_cast this
  have hkS : i * ω.period.toNat + xn ≤ span Y' := by
    have : i * ω.period.toNat ≤ span A' * ω.period.toNat := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpos : ((a + i : ℕ) : ℤ) * ω.period + (xn : ℤ) =
      (((a * ω.period.toNat + (i * ω.period.toNat + xn)) : ℕ) : ℤ) := by
    push_cast; rw [hper]; ring
  have hpos' : ((i : ℤ) * ω.period + (xn : ℤ)) = (((i * ω.period.toNat + xn) : ℕ) : ℤ) := by
    push_cast; rw [hper]
  have hcl := terminal_close_translate' hcc v (x := ((i * ω.period.toNat + xn : ℕ) : ℤ))
    (by positivity) (by rw [hspanc]; exact_mod_cast hkS)
  rw [← hY'eq] at hcl
  have hc0 : 0 < a * ω.period.toNat := Nat.mul_pos (by omega) hp0
  have hHY : Xw H (((a * ω.period.toNat + (i * ω.period.toNat + xn)) : ℕ) : ℤ) =
        Xw Y' ((i * ω.period.toNat + xn : ℕ) : ℤ) ∧
      Yw H (((a * ω.period.toNat + (i * ω.period.toNat + xn)) : ℕ) : ℤ) =
        Yw Y' ((i * ω.period.toNat + xn : ℕ) : ℤ) := by
    rcases Nat.eq_zero_or_pos (i * ω.period.toNat + xn) with hz | hk
    · rw [hz, Nat.add_zero]
      have hst := cells_placed_start hH hspan hc0 hpl
      rw [Nat.cast_zero, Xw_zero, Yw_zero]
      exact hst
    · rcases Nat.lt_or_ge (i * ω.period.toNat + xn) (span Y') with hlt | hge
      · exact hwords _ hk (by omega)
      · have heq : i * ω.period.toNat + xn = span Y' := by omega
        have htop := cells_placed_top hH hspan hpl
        have e2 : a * ω.period.toNat + (i * ω.period.toNat + xn) =
            a * ω.period.toNat + span Y := by omega
        rw [e2, heq]
        rw [Xw_span hs1, Yw_span hs1]
        exact htop
  rw [hpos, hpos']
  exact ⟨hHY.1.trans hcl.1, hHY.2.trans hcl.2⟩

/-- **The packed head and seam words.**  For a packed source whose mate's high components are all
charts through the carried mark, with the first period native and the seam at the top given, the
head words at every grid and the seam words at every positive grid are the carried mark's. -/
theorem packed_head_seam_words {χ : Chart} {H : Diagram} {ω : MarkedInner}
    (hη : χ.ω.IsLegal) (hq : 2 ≤ χ.ω.period)
    (hD : IsConnectedSkew χ.D) (hD2 : 2 ≤ χ.D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D))
    (hspan : span H = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (hpacked : span χ.D = (edgeComponents (interior χ.D)).card + 1 +
      ∑ C ∈ edgeComponents (interior χ.D), span C)
    (hLN : ω.IsLegalNonempty) (hper : ω.period = χ.ω.period) (hwid : ω.width = χ.ω.width)
    {s t : ℤ} (hph : ω.IsPhases s t)
    (hch : ∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y)
    (hfirst : CellsHeadWordsAt H ω s t 0)
    (hlast : (0 ∉ holesB ω.case s t →
        Xw H ((span χ.D : ℤ) * ω.period) = Xw ω.E ω.period) ∧
      (0 ∉ holesA ω.case s t → Yw H ((span χ.D : ℤ) * ω.period) = Yw ω.E ω.period)) :
    CellsHeadWords H χ ω s t ∧ CellsSeamWords H χ ω s t := by
  have hpt : ω.period.toNat = χ.ω.period.toNat := by rw [hper]
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hn : span H = (span H - 1) + 1 := by have := SkewGluing.span_pos hH; omega
  have key : ∀ k : ℕ, 1 ≤ k → k < span χ.D → CellsNativeHeadAt H ω k := by
    intro k hk1 hkM
    obtain ⟨Y, hY, hh, a, t', e, hsp, hlo, hhi⟩ :=
      packed_mate_covers hη hq hD hD2 hH hwhole hspan hpacked k hk1 hkM
    obtain ⟨a', t'', e', hsp', -, ha1, -⟩ :=
      mate_high_component_data hη hq hD hD2 hH hwhole hspan hY hh
    have hp0 : 0 < ω.period.toNat := by have := hLN.1.period_pos; omega
    have haa : a' = a := by
      rw [hpt] at hp0
      exact Nat.eq_of_mul_eq_mul_right hp0 (e'.symm.trans e)
    subst haa
    have hhh : ω.period.toNat ≤ span Y := by rw [hpt]; exact hh
    obtain ⟨A, v, hA, hYe⟩ := hch Y hY hhh
    have hcz : (span (ω.compose A) : ℤ) = (span A : ℤ) * ω.period + ω.widthZ :=
      MarkedInner.span_compose_Z hLN.1 hA
    have hper' : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hLN.1.period_pos.le
    have hSY : span Y = span A * ω.period.toNat + ω.width := by
      have h1 : (span Y : ℤ) = ((span A * ω.period.toNat + ω.width : ℕ) : ℤ) := by
        push_cast
        rw [hYe, span_translate, hcz, hper']
        rfl
      exact_mod_cast h1
    have htA : span A = t' := by
      rw [hpt, hwid] at hSY
      have : span A * χ.ω.period.toNat = t' * χ.ω.period.toNat := by omega
      exact Nat.eq_of_mul_eq_mul_right (by rw [hpt] at hp0; exact hp0) this
    have hi : k - a' ≤ span A := by omega
    have := child_native_head hLN hH (n := span H - 1) (by omega) hch ha1 hY hhh
      (by rw [hpt]; exact e) (k - a') A hA hSY hi
    have hk : a' + (k - a') = k := by omega
    rwa [hk] at this
  have hheads : ∀ k : ℕ, k < span χ.D → CellsHeadWordsAt H ω s t k := by
    intro k hkM
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0; exact hfirst
    · exact (native_head_seam_words hLN hph hq' (key k hk hkM)).1
  refine ⟨?_, ?_⟩
  · intro j r hj0 hj hr0 hrw
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0).symm⟩
    exact hheads k (by exact_mod_cast hj) r hr0 hrw
  · intro j hj0 hj
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0.le).symm⟩
    by_cases hkM : k = span χ.D
    · subst hkM; exact hlast
    · have hlt : k < span χ.D := by
        have : (k : ℤ) ≤ (span χ.D : ℤ) := hj
        omega
      have hk1 : 1 ≤ k := by exact_mod_cast hj0
      exact (native_head_seam_words hLN hph hq' (key k hk1 hlt)).2

end SkewRestorationBash
