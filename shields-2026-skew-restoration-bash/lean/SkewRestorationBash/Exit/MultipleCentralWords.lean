/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePackedFrame
import SkewRestorationBash.Exit.MultiplePackedWords

/-!
# Central words of the mate inside a high child

The closed words of a composite `ω ∘ A` at a position `i p + x` with `w < x < p`, `0 ≤ i < span A`,
are the words of the inner at `x`: no variable slot lies above the width.  A placed high child is
the composite, and the mate's words on its block are its words, so the mate's central words at the
grids `a, …, a + t - 1` of a child are the inner's.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

/-- **The composite's central words are the inner's.** -/
theorem compose_central_words {ω : MarkedInner} (hLN : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hf : 2 ≤ ω.period) {A : Diagram} (hA : IsConnectedSkew A) {i x : ℤ}
    (hi0 : 0 ≤ i) (hi1 : i + 1 ≤ (span A : ℤ)) (hx0 : ω.widthZ < x) (hx1 : x < ω.period) :
    Xw (ω.compose A) (i * ω.period + x) = Xw ω.E x ∧
      Yw (ω.compose A) (i * ω.period + x) = Yw ω.E x := by
  have hp := hLN.1.period_pos
  have hspan := MarkedInner.span_compose_Z hLN.1 hA
  have hw0 : 0 ≤ ω.widthZ := by change (0 : ℤ) ≤ (ω.width : ℤ); positivity
  have hmod : (i * ω.period + x) % ω.period = x := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hx1]
  have hnat : natPos ω.period (span A) (i * ω.period + x) = x := by
    unfold natPos
    have h1 : ¬ (i * ω.period + x ≤ 0) := by
      have : 0 ≤ i * ω.period := mul_nonneg hi0 hp.le
      omega
    rw [if_neg h1]
    have hdiv : (i * ω.period + x - 1) / ω.period = i := by
      have : i * ω.period + x - 1 = (x - 1) + i * ω.period := by ring
      rw [this, Int.add_mul_ediv_right _ _ hp.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      simp
    rw [hdiv, min_eq_left (by omega)]
    ring
  have hNative := hLN.1.compose_native (Or.inr ⟨hLN.2, hph⟩) hf hA (i * ω.period + x)
    (by have : 0 ≤ i * ω.period := mul_nonneg hi0 hp.le; omega)
    (by
      rw [hspan]
      have := mul_le_mul_of_nonneg_right (show i + 1 ≤ (span A : ℤ) from hi1) hp.le
      nlinarith)
  rw [hmod, hnat] at hNative
  have hs1 := hph.1
  have hs2 := hph.2.1
  have hs3 := hph.2.2.1
  have hs4 := hph.2.2.2.1
  refine ⟨hNative.1 ?_, hNative.2 ?_⟩
  · cases hc : ω.case <;> simp [holesB, hc] <;> omega
  · cases hc : ω.case <;> simp [holesA, hc] <;> omega

/-- **Central words inside a high child.**  For a block placed at `a p` and a chart `A` through the
common mark, the mate's words at `(a + i) p + x`, `0 ≤ i < span A`, `w < x < p`, are the inner's. -/
theorem child_central_words {ω : MarkedInner} (hLN : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {H : Diagram} (hH : IsConnectedSkew H) {n : ℕ} (hspan : span H = n + 1)
    (hch : ∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y)
    {a : ℕ} {Y : Diagram} (hY : Y ∈ edgeComponents (interior H))
    (hh : ω.period.toNat ≤ span Y)
    (e : (minContent Y - minContent H).toNat = a * ω.period.toNat) :
    ∀ i : ℕ, ∀ A : Diagram, IsConnectedSkew A → span Y = span A * ω.period.toNat + ω.width →
      i < span A → ∀ x : ℤ, ω.widthZ < x → x < ω.period →
      Xw H (((a + i : ℕ) : ℤ) * ω.period + x) = Xw ω.E x ∧
      Yw H (((a + i : ℕ) : ℤ) * ω.period + x) = Yw ω.E x := by
  intro i A hA hSY hi x hx0 hx1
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
  obtain ⟨xn, rfl⟩ : ∃ xn : ℕ, x = xn := ⟨x.toNat, (Int.toNat_of_nonneg (by
    have : 0 ≤ ω.widthZ := by change (0 : ℤ) ≤ (ω.width : ℤ); positivity
    omega)).symm⟩
  have hxw : ω.width < xn := by
    have : (ω.width : ℤ) < xn := hx0
    exact_mod_cast this
  have hxp : xn < ω.period.toNat := by
    have : (xn : ℤ) < ω.period := hx1
    omega
  have hk : 0 < i * ω.period.toNat + xn := by omega
  have hkS : i * ω.period.toNat + xn < span Y' := by
    have : (i + 1) * ω.period.toNat ≤ span A' * ω.period.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (i + 1) * ω.period.toNat = i * ω.period.toNat + ω.period.toNat := by ring
    omega
  have hpos : ((a + i : ℕ) : ℤ) * ω.period + (xn : ℤ) =
      (((a * ω.period.toNat + (i * ω.period.toNat + xn)) : ℕ) : ℤ) := by
    push_cast; rw [hper]; ring
  have hcl := terminal_close_translate' hcc v (x := ((i * ω.period.toNat + xn : ℕ) : ℤ))
    (by positivity) (by rw [hspanc]; exact_mod_cast hkS.le)
  rw [← hY'eq] at hcl
  have hHY := hwords _ hk (by omega)
  have hic : (i : ℤ) + 1 ≤ (span A' : ℤ) := by rw [hAA]; exact_mod_cast hi
  have hcen := compose_central_words hLN hph hf hA' (i := (i : ℤ)) (x := (xn : ℤ)) (by positivity)
    hic hx0 hx1
  have hpos' : ((i : ℤ) * ω.period + (xn : ℤ)) = (((i * ω.period.toNat + xn) : ℕ) : ℤ) := by
    push_cast; rw [hper]
  rw [hpos'] at hcen
  rw [hpos]
  exact ⟨hHY.1.trans (hcl.1.trans hcen.1), hHY.2.trans (hcl.2.trans hcen.2)⟩

/-- **The packed central words, from the private gaps.**  For a packed source, the mate's central
words are the inner's in the first period, inside every high child, and, by the one remaining input,
in the private interval after each child. -/
theorem packed_central_words {χ : Chart} {H : Diagram} {ω : MarkedInner} {s t : ℤ}
    (hη : χ.ω.IsLegal) (hq : 2 ≤ χ.ω.period)
    (hD : IsConnectedSkew χ.D) (hD2 : 2 ≤ χ.D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D))
    (hspan : span H = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (hpacked : span χ.D = (edgeComponents (interior χ.D)).card + 1 +
      ∑ C ∈ edgeComponents (interior χ.D), span C)
    (hLN : ω.IsLegalNonempty) (hper : ω.period = χ.ω.period) (hwid : ω.width = χ.ω.width)
    (hph : ω.IsPhases s t)
    (hch : ∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y)
    {Y0 : Diagram} (hY0 : Y0 ∈ edgeComponents (interior H))
    (hh0 : χ.ω.period.toNat ≤ span Y0)
    (hgap : ∀ j : ℕ, 1 ≤ j → j < span χ.D →
      (∃ Y ∈ edgeComponents (interior H), χ.ω.period.toNat ≤ span Y ∧ ∃ a t' : ℕ,
        (minContent Y - minContent H).toNat = a * χ.ω.period.toNat ∧
        span Y = t' * χ.ω.period.toNat + χ.ω.width ∧ j = a + t') →
      ∀ r : ℤ, ω.widthZ < r → r < ω.period →
        Xw H ((j : ℤ) * ω.period + r) = Xw ω.E r ∧ Yw H ((j : ℤ) * ω.period + r) = Yw ω.E r) :
    CellsCentralWords H χ ω := by
  have hpt : ω.period.toNat = χ.ω.period.toNat := by rw [hper]
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hpz := Int.toNat_of_nonneg hη.period_pos.le
  obtain ⟨hfirst, -⟩ := mate_first_last_words hη hq hD hD2 hH hwhole hLN.1 hper hwid hY0 hh0
    (hch Y0 hY0 (by rw [hpt]; exact hh0))
  intro j r hj0 hj hr0 hr1
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0).symm⟩
  have hkM : k < span χ.D := by exact_mod_cast hj
  have hwZ : ω.widthZ = (χ.ω.width : ℤ) := by
    change (ω.width : ℤ) = _
    rw [hwid]
  rcases Nat.eq_zero_or_pos k with h0 | hk1
  · subst h0
    obtain ⟨rn, rfl⟩ : ∃ rn : ℕ, r = rn := ⟨r.toNat, (Int.toNat_of_nonneg (by
      have : (0 : ℤ) ≤ ω.widthZ := by change (0 : ℤ) ≤ (ω.width : ℤ); positivity
      omega)).symm⟩
    have hrp : rn < χ.ω.period.toNat := by
      have : (rn : ℤ) < ω.period := hr1
      rw [hper] at this
      omega
    have := hfirst rn hrp
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact this
  · rcases packed_central_positions hη hq hD hD2 hH hwhole hspan hpacked k hkM with h0 | hin | hgp
    · omega
    · obtain ⟨Y, hY, hh, a, t', e, hsp, hlo, hhi⟩ := hin
      obtain ⟨a', t'', e', hsp', -, ha1, -⟩ :=
        mate_high_component_data hη hq hD hD2 hH hwhole hspan hY hh
      have hp0 : 0 < ω.period.toNat := by have := hLN.1.period_pos; omega
      have haa : a = a' := Nat.eq_of_mul_eq_mul_right (by rw [hpt] at hp0; exact hp0)
        (e.symm.trans e')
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
      have hi : k - a < span A := by omega
      have := child_central_words hLN hph hq' hH (n := span H - 1)
        (by have := SkewGluing.span_pos hH; omega) hch hY hhh (by rw [hpt]; exact e) (k - a) A hA
        hSY hi r hr0 hr1
      have hk : a + (k - a) = k := by omega
      rw [hk] at this
      exact this
    · exact hgap k hk1 hkM hgp r hr0 hr1

end SkewRestorationBash
