-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/CapProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/CapProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/CapProfile.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.CapSigns
import SkewRibbonPeriod.Reduction.HeightChain
import SkewRibbonPeriod.Response.Producers.Assemble
import SkewRibbonPeriod.Main.WholeLowCorner

/-!
# The cap profiles from the actual heights

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `eq:cap-height-pole`) and section "Whole-determinant noncancellation"
(`sec:whole-sign`, the reference heights `H_S(a + v) = 1 + h_D(v)` after `tab:cap-signs`).

On the full beta lists of a connected diagram the source height `#{X > u} - #{Y > u}` is the
diagonal height at `u` for `0 ≤ u < N`, and `0` at `u = -1` and `u = N` (`srcHeight_cell`,
`srcHeight_neg_one`, `srcHeight_span`).  Antitransposition preserves every diagonal, so the
source heights agree on `[-1, N]` and a cap profile of `F` is one of its antitransposition
(`capProfile_antitranspose`).  A cap profile follows from the four height formulas of
`eq:cap-height-pole` and the returned bands against one core height `h_D`
(`capProfile_of_formulas`), and an actual cap template whose reference lists are the
`p`-translate bands has one, the returns moved to the `q` horizon by `𝒫(g, c)`
(`capProfile_of_template`).

`capShiftSigns_of_profile` assembles `CapShiftSigns` from two statements on the actual comparison:

* `CapProfileStatement`: the original source carries a cap profile at `q = B g`, with
  `0 ≤ σ, τ ≤ c` — proved (`capProfileStatement`), from the cap template of the larger chart;
* `CapFilterStatement`: at that profile, the mixed alternatives with the filter of `thm:end-filter`
  in the state `10` or `01` of `prop:clocks`, or the ordinary clocked zero at `λ = a + σ - τ` with
  the filter in state `00`, on the source or, for a negative clock, on its antitransposition.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

section Bridge

variable {S : Diagram} (hS : IsConnectedSkew S)

theorem card_xi_gt_neg {n : ℕ} (P : Profile n) {u : ℤ} (hu : u ≤ 0) :
    (Finset.univ.filter fun i => u < P.xi i).card = n + 1 := by
  rw [Finset.filter_true_of_mem fun i _ => by have := P.xi_pos i; omega]
  simp

theorem card_zeta_gt_zero {n : ℕ} (P : Profile n) :
    (Finset.univ.filter fun j => 0 < P.zeta j).card = n := by
  have e : (Finset.univ.filter fun j => 0 < P.zeta j) = Finset.univ.erase (Fin.last n) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    constructor
    · intro h hj; rw [hj, P.zeta_last] at h; omega
    · intro hj
      have := P.zeta_strictAnti (lt_of_le_of_ne (Fin.le_last j) hj)
      rw [P.zeta_last] at this; exact this
  rw [e, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem srcHeight_neg_one {n : ℕ} (P : Profile n) : srcHeight P.xi P.zeta (-1) = 0 := by
  unfold srcHeight
  rw [card_xi_gt_neg P (by norm_num),
    Finset.filter_true_of_mem fun j _ => by
      have := P.zeta_strictAnti.antitone (Fin.le_last j); rw [P.zeta_last] at this; omega]
  simp

include hS in
theorem srcHeight_span : srcHeight (cellProfile S).2.xi (cellProfile S).2.zeta (span S) = 0 := by
  unfold srcHeight
  rw [Finset.filter_false_of_mem fun i _ => by have := xi_le_span hS i; omega,
    Finset.filter_false_of_mem fun j _ => by
      have h1 := xi_le_span hS j
      have h2 := (cellProfile S).2.xi_sub_zeta j
      have h3 := (cellProfile S).2.r_pos j
      omega]
  simp

include hS in
/-- **The source height is the diagonal height.** -/
theorem srcHeight_cell {u : ℤ} (h0 : 0 ≤ u) (h1 : u < span S) :
    srcHeight (cellProfile S).2.xi (cellProfile S).2.zeta u =
      SkewGluing.height S (minContent S + u) := by
  set P := (cellProfile S).2
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, u = m := ⟨u.toNat, by omega⟩
  have hc := count_diff_height hS 0 m (by omega)
  have hz := Response.height_zero hS
  simp only [Nat.cast_zero, zero_add] at hc
  rw [hz] at hc
  have hX := card_gt_split P.xi (a := 0) (b := (m : ℤ) + 1) (by omega)
  have hX' := card_gt_pred P.xi ((m : ℤ) + 1)
  have hY := card_gt_split P.zeta (a := 0) (b := (m : ℤ) + 1) (by omega)
  have hY' := card_gt_pred P.zeta ((m : ℤ) + 1)
  have cX : cnt P.xi 1 (1 + m) =
      (Finset.univ.filter fun i => 0 < P.xi i ∧ P.xi i < m + 1).card := by
    unfold cnt; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have cY : cnt P.zeta 1 (1 + m) =
      (Finset.univ.filter fun i => 0 < P.zeta i ∧ P.zeta i < m + 1).card := by
    unfold cnt; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [cX, cY] at hc
  rw [card_xi_gt_neg P le_rfl] at hX
  rw [card_zeta_gt_zero P] at hY
  simp only [add_sub_cancel_right] at hX' hY'
  unfold srcHeight
  omega

include hS in
/-- Antitransposition preserves the source heights on `[-1, N]`. -/
theorem srcHeight_antitranspose {u : ℤ} (h0 : -1 ≤ u) (h1 : u ≤ span S) :
    srcHeight (cellProfile (antitranspose S)).2.xi (cellProfile (antitranspose S)).2.zeta u =
      srcHeight (cellProfile S).2.xi (cellProfile S).2.zeta u := by
  have hA := isConnectedSkew_antitranspose hS
  have hsp : span (antitranspose S) = span S := span_antitranspose
  rcases (show u = -1 ∨ (0 ≤ u ∧ u < span S) ∨ u = span S by omega) with rfl | ⟨a, b⟩ | rfl
  · rw [srcHeight_neg_one, srcHeight_neg_one]
  · rw [srcHeight_cell hA a (by rw [hsp]; exact b), srcHeight_cell hS a b]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, u = m := ⟨u.toNat, by omega⟩
    exact height_antitranspose_at hS (by exact_mod_cast b)
  · rw [← hsp, srcHeight_span hA, hsp, srcHeight_span hS]

end Bridge

/-- **The cap profile passes to the antitransposition.** -/
theorem capProfile_antitranspose {S : Diagram} (hS : IsConnectedSkew S) {q : ℕ} {c M σ τ : ℤ}
    (hc : 0 ≤ c) (hcM : c + q ≤ M) (hMN : M + c ≤ span S)
    (h : CapProfile (cellProfile S).2 q c M σ τ) :
    CapProfile (cellProfile (antitranspose S)).2 q c M σ τ := by
  have e := fun {u : ℤ} (h0 : -1 ≤ u) (h1 : u ≤ span S) => srcHeight_antitranspose hS h0 h1
  refine ⟨fun u h0 h1 => ?_, fun u h0 h1 => ?_⟩
  · rw [e (by omega) (by omega), e (by omega) (by omega)]; exact h.1 u h0 h1
  · rw [e (by omega) (by omega), e (by omega) (by omega)]; exact h.2 u h0 h1

/-- **A cap profile from the height formulas** of `eq:cap-height-pole`: the upper cap
`H(M + u) = h(u) + 1_{u < σ}`, the upper return `H(M - q + u) = 1 + h(u)`, the lower cap
`H(u) = 1 + h(u) - 1_{u < τ}` and the lower return `H(q + u) = 1 + h(u)`, for `-1 ≤ u ≤ c`. -/
theorem capProfile_of_formulas {n : ℕ} {P : Profile n} {q : ℕ} {c M σ τ : ℤ} (h : ℤ → ℤ)
    (hU : ∀ u, -1 ≤ u → u ≤ c → srcHeight P.xi P.zeta (M + u) = h u + if u < σ then 1 else 0)
    (hUr : ∀ u, -1 ≤ u → u ≤ c → srcHeight P.xi P.zeta (M - q + u) = 1 + h u)
    (hL : ∀ u, -1 ≤ u → u ≤ c → srcHeight P.xi P.zeta u = 1 + h u - if u < τ then 1 else 0)
    (hLr : ∀ u, -1 ≤ u → u ≤ c → srcHeight P.xi P.zeta (q + u) = 1 + h u) :
    CapProfile P q c M σ τ := by
  refine ⟨fun u h0 h1 => ?_, fun u h0 h1 => ?_⟩
  · rw [hU u h0 h1, hUr u h0 h1]
    split_ifs with a b <;> omega
  · rw [hL u h0 h1, hLr u h0 h1]
    ring

section Template

open Response

/-- The flag counts of a band above `u` are a height difference. -/
theorem band_height {S : Diagram} (hS : IsConnectedSkew S) {lo hi u : ℤ} (hlo : 1 ≤ lo)
    (hu : -1 ≤ u) (hur : lo + u ≤ hi) (hhi : hi < span S) :
    (((window (flagI S) lo hi lo).filter fun i => u < i).card : ℤ) -
      ((window (flagC S) lo hi lo).filter fun j => u < j).card =
      SkewGluing.height S (minContent S + (lo + u)) - SkewGluing.height S (minContent S + hi) := by
  have e : ∀ X : Finset ℤ, (window X lo hi lo).filter (fun i => u < i) =
      window X (lo + u + 1) hi lo := by
    intro X; ext y; simp only [Finset.mem_filter, mem_window]
    exact ⟨fun ⟨⟨a, _, c⟩, _⟩ => ⟨a, by omega, c⟩, fun ⟨a, _, c⟩ => ⟨⟨a, by omega, c⟩, by omega⟩⟩
  rw [e, e]
  have hm : (((hi - lo - u).toNat : ℕ) : ℤ) = hi - lo - u := Int.toNat_of_nonneg (by omega)
  have h := card_window_diff hS (lo := lo + u + 1) (by omega) (hi - lo - u).toNat
    (by rw [hm]; omega) lo lo
  have e2 : lo + u + 1 - 1 + (((hi - lo - u).toNat : ℕ) : ℤ) = hi := by omega
  have e3 : lo + u + 1 - 1 = lo + u := by ring
  rw [e2, e3] at h
  linarith

theorem hD_neg_one (T : CapTemplate) : T.hD (-1) = 0 := by
  unfold CapTemplate.hD
  rw [Finset.filter_true_of_mem fun i hi => by
      have := T.core_range i (Finset.mem_union_left _ hi); omega,
    Finset.filter_true_of_mem fun j hj => by
      have := T.core_range j (Finset.mem_union_right _ hj); omega, T.core_card]
  ring

theorem hD_top (T : CapTemplate) : T.hD T.c = 0 := by
  unfold CapTemplate.hD
  rw [Finset.filter_false_of_mem fun i hi => by
      have := T.core_range i (Finset.mem_union_left _ hi); omega,
    Finset.filter_false_of_mem fun j hj => by
      have := T.core_range j (Finset.mem_union_right _ hj); omega]
  simp

/-- **The cap profile of an actual template** (`eq:cap-height-pole`): a template whose cap lists are
the caps of `S` and whose reference lists are the `p`-translate bands has the cap profile at the
smaller period `q = B g`, the returned heights `1 + h_D` read at `N - p - c + u` and `p + u` and
moved to `M - q + u` and `q + u` by `𝒫(g, c)`. -/
theorem capProfile_of_template {S : Diagram} (hS : IsConnectedSkew S) {g r L A B : ℕ}
    (hP : HasPHeights S g r) (hspan : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hBA : B < A) (hAL : 2 * A ≤ L) (hB : 1 ≤ B)
    {T : CapTemplate} (hA : T.Active) (hc : T.c = r)
    (h1 : T.capRows = Ucap S r) (h2 : T.capCols = Cplus S r)
    (h3 : T.lowCapRows = Iminus S r) (h4 : T.lowCapCols = Vcap S r)
    (e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r)
    (e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r)
    (e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r)
    (e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r) :
    0 ≤ T.σ ∧ T.σ ≤ r ∧ 0 ≤ T.τ ∧ T.τ ≤ r ∧
      CapProfile (cellProfile S).2 (B * g) r ((L * g : ℕ) : ℤ) T.σ T.τ := by
  have hg : 0 < g := by omega
  have hdiv : span S / g = L := by
    rw [hspan, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hrg, zero_add]
  have hpz : ((A * g : ℕ) : ℤ) = (A : ℤ) * g := by push_cast; ring
  have hqz : ((B * g : ℕ) : ℤ) = (B : ℤ) * g := by push_cast; ring
  have hMz : ((L * g : ℕ) : ℤ) = (L : ℤ) * g := by push_cast; ring
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspan
  have hrg' : (r : ℤ) < g := by exact_mod_cast hrg
  have hr0' : (0 : ℤ) < r := by exact_mod_cast hr0
  have hBg : (g : ℤ) ≤ (B : ℤ) * g := by
    have : (1 : ℤ) ≤ B := by exact_mod_cast hB
    nlinarith
  have hAB : (B : ℤ) * g + g ≤ (A : ℤ) * g := by
    have : (B : ℤ) + 1 ≤ A := by exact_mod_cast hBA
    nlinarith
  have hLA : 2 * ((A : ℤ) * g) ≤ (L : ℤ) * g := by
    have : (2 * A : ℤ) ≤ L := by exact_mod_cast hAL
    nlinarith
  have hsub : ((A : ℤ) - B) * g = (A : ℤ) * g - (B : ℤ) * g := by ring
  -- heights at singletons
  have sing1 : ∀ j : ℕ, j < L →
      SkewGluing.height S (minContent S + ((r : ℤ) + (j : ℤ) * g)) = 1 := fun j hj => by
    have := (hP.2.2.2.2 j (by rw [hdiv]; exact hj)).1
    rw [isSingletonAt_iff_height] at this
    push_cast at this; exact this
  have hsing : SkewGluing.height S (minContent S + ((L : ℤ) * g - 1)) = 1 := by
    have := (hP.2.2.2.2 (L - 1) (by rw [hdiv]; omega)).2
    rw [isSingletonAt_iff_height] at this
    have e : ((((L - 1 + 1) * g - 1 : ℕ)) : ℤ) = (L : ℤ) * g - 1 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L)]
      have : 1 ≤ L * g := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      push_cast [Nat.cast_sub this]; ring
    rw [e] at this; exact this
  -- the shift by `(A - B) g`
  have shift : ∀ x : ℤ, (r : ℤ) ≤ x → x + ((A : ℤ) * g - (B : ℤ) * g) < (L : ℤ) * g →
      SkewGluing.height S (minContent S + (x + ((A : ℤ) * g - (B : ℤ) * g))) =
        SkewGluing.height S (minContent S + x) := fun x hx hxL => by
    have hx0 : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have ex : ((x.toNat + (A - B) * g : ℕ) : ℤ) = x + ((A : ℤ) * g - (B : ℤ) * g) := by
      push_cast [Nat.cast_sub hBA.le]; rw [hx0]; ring
    have h := heights_shift hP (A - B) x.toNat (by omega) (by
      rw [hdiv]
      have : ((x.toNat + (A - B) * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) := by rw [ex, hMz]; exact hxL
      exact_mod_cast this)
    rw [ex, hx0] at h
    exact h
  have cell := fun {x : ℤ} (h0 : 0 ≤ x) (h1 : x < span S) => srcHeight_cell hS h0 h1
  -- the active indices lie in `[0, c]`
  have hσ : 0 ≤ T.σ ∧ T.σ ≤ r := by
    by_cases hk : T.kind = .ordinaryRow
    · have := (hA.sigma_row hk).2; rw [hc] at this; exact this
    · have := hA.sigma_col hk; rw [e2] at this; exact refColsOf_range this
  have hτ : 0 ≤ T.τ ∧ T.τ ≤ r := by
    by_cases hk : T.kind = .ordinaryColumn
    · have := hA.tau_col hk; rw [e3] at this; exact lowRowsOf_range this
    · have := (hA.tau_row hk).2; rw [hc] at this; exact this
  refine ⟨hσ.1, hσ.2, hτ.1, hτ.2, capProfile_of_formulas T.hD ?_ ?_ ?_ ?_⟩
  · -- the upper cap
    intro u hu0 hu1
    simp only [hMz]
    rcases (show u = -1 ∨ (0 ≤ u ∧ u < r) ∨ u = r by omega) with rfl | ⟨a, b⟩ | rfl
    · rw [cell (by linarith) (by linarith), hD_neg_one, ite_eq_left (by omega),
        show (L : ℤ) * g + -1 = (L : ℤ) * g - 1 by ring, hsing]
      ring
    · have hsing' : SkewGluing.height S (minContent S + ((span S : ℤ) - r - 1)) = 1 := by
        rw [show (span S : ℤ) - r - 1 = (L : ℤ) * g - 1 by rw [hNz]; ring]; exact hsing
      have hU := upperHeight_eq_height hS h1 h2 (by omega) (by linarith) hsing' a b
      rw [CapTemplate.upperHeight_eq hA] at hU
      rw [show (span S : ℤ) - r + u = (L : ℤ) * g + u by rw [hNz]; ring] at hU
      rw [cell (by linarith) (by linarith), ← hU]
    · rw [show (L : ℤ) * g + r = span S by rw [hNz], srcHeight_span hS,
        ← hc, hD_top, ite_eq_right (by omega)]
      ring
  · -- the upper return
    intro u hu0 hu1
    simp only [hqz, hMz]
    have hlo : (1 : ℤ) ≤ span S - ((A * g : ℕ) : ℤ) - r := by rw [hpz, hNz]; linarith
    have hb := band_height hS hlo hu0 (hi := (span S : ℤ) - ((A * g : ℕ) : ℤ))
      (by linarith) (by rw [hpz]; linarith)
    have hr := CapTemplate.refHeight_eq (T := T) u
    rw [e1, e2] at hr
    unfold refRowsOf refColsOf at hr
    have htop : SkewGluing.height S (minContent S + ((span S : ℤ) - ((A * g : ℕ) : ℤ))) = 1 := by
      have := sing1 (L - A) (by omega)
      rw [show (r : ℤ) + ((L - A : ℕ) : ℤ) * g = (span S : ℤ) - ((A * g : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show A ≤ L by omega)]; rw [hNz]; ring] at this
      exact this
    have hsh := shift ((span S : ℤ) - ((A * g : ℕ) : ℤ) - r + u) (by rw [hpz, hNz]; linarith)
      (by rw [hpz, hNz]; linarith)
    rw [cell (by linarith) (by linarith),
      show (L : ℤ) * g - (B : ℤ) * g + u =
        (span S : ℤ) - ((A * g : ℕ) : ℤ) - r + u + ((A : ℤ) * g - (B : ℤ) * g) by
        rw [hpz, hNz]; ring, hsh]
    linarith
  · -- the lower cap
    intro u hu0 hu1
    rcases (show u = -1 ∨ (0 ≤ u ∧ u < r) ∨ u = r by omega) with rfl | ⟨a, b⟩ | rfl
    · rw [srcHeight_neg_one, hD_neg_one, ite_eq_left (by omega)]; ring
    · have hL := lowerHeight_eq_height hS h3 h4 (by linarith) a b
      rw [CapTemplate.lowerHeight_eq hA] at hL
      rw [cell a (by linarith), ← hL]
    · rw [cell (by omega) (by linarith), ← hc, hD_top, ite_eq_right (by omega), hc]
      have := sing1 0 (by omega)
      simp only [Nat.cast_zero, zero_mul, add_zero] at this
      rw [this]; ring
  · -- the lower return
    intro u hu0 hu1
    simp only [hqz]
    have hb := band_height hS (lo := ((A * g : ℕ) : ℤ)) (hi := ((A * g : ℕ) : ℤ) + r)
      (by rw [hpz]; linarith) hu0 (by linarith) (by rw [hpz, hNz]; linarith)
    have hr := CapTemplate.lowRefHeight_eq (T := T) u
    rw [e3, e4] at hr
    unfold lowRowsOf lowColsOf at hr
    have htop : SkewGluing.height S (minContent S + (((A * g : ℕ) : ℤ) + r)) = 1 := by
      have := sing1 A (by omega)
      rw [show (r : ℤ) + (A : ℤ) * g = ((A * g : ℕ) : ℤ) + r by rw [hpz]; ring] at this
      exact this
    have hsh := shift ((B : ℤ) * g + u) (by linarith) (by linarith)
    rw [cell (by linarith) (by linarith), ← hsh,
      show (B : ℤ) * g + u + ((A : ℤ) * g - (B : ℤ) * g) = ((A * g : ℕ) : ℤ) + u by
        rw [hpz]; ring]
    linarith

end Template

open Response in
/-- **The cap profile of an actual comparison** (`eq:cap-height-pole`): the original source carries
a cap profile at the smaller period, with active indices in `[0, c]`.  Its antitransposition
carries the same one (`capProfile_antitranspose`). -/
def CapProfileStatement : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ},
    markKind χ.ω = .distinct → markKind χ'.ω = .distinct → IsLine χ.D → IsLine χ'.D →
    c.p = A * g → c.q = B * g → B < A → 2 ≤ B → Nat.Coprime A B →
    span F = L * g + r → 0 < r → r < g →
    ∃ σ τ : ℤ, 0 ≤ σ ∧ σ ≤ r ∧ 0 ≤ τ ∧ τ ≤ r ∧
      CapProfile (cellProfile F).2 (B * g) r ((L * g : ℕ) : ℤ) σ τ

open Response in
/-- **The Boolean state and the end-pole filter of an actual comparison** (`prop:clocks`,
`thm:end-filter`, and the original zero of `eq:whole-observers`): at the cap profile of the source,
either the competing chart is mixed and the filter holds in state `10` or `01`, or the ordinary
clocked zero holds at `λ = a + σ - τ`, `a = L g - q`, with the filter in state `00`, on the source
or, for a negative clock, on its whole antitransposition. -/
def CapFilterStatement : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ},
    markKind χ.ω = .distinct → markKind χ'.ω = .distinct → IsLine χ.D → IsLine χ'.D →
    c.p = A * g → c.q = B * g → B < A → 2 ≤ B → Nat.Coprime A B →
    span F = L * g + r → 0 < r → r < g →
    ∀ σ τ : ℤ, 0 ≤ σ → σ ≤ r → 0 ≤ τ → τ ≤ r →
    CapProfile (cellProfile F).2 (B * g) r ((L * g : ℕ) : ℤ) σ τ →
    (χ'.ω.case.IsMixed ∧ LowRowsAbove (cellProfile F).2 (B * g) r τ ∧
        UpRowsBelow (cellProfile F).2 (B * g) ((L * g : ℕ) : ℤ) σ) ∨
    (χ'.ω.case.IsMixed ∧ LowColsAbove (cellProfile F).2 (B * g) r τ ∧
        UpColsBelow (cellProfile F).2 (B * g) ((L * g : ℕ) : ℤ) σ) ∨
    (clockDer (B * g) (((((L * g : ℕ) : ℤ) - (B * g : ℕ) + σ) - τ : ℤ) : ℚ)
        (cellProfile F).2.schur = 0 ∧
      LowRowsAbove (cellProfile F).2 (B * g) r τ ∧
      UpColsBelow (cellProfile F).2 (B * g) ((L * g : ℕ) : ℤ) σ) ∨
    (clockDer (B * g) (((((L * g : ℕ) : ℤ) - (B * g : ℕ) + σ) - τ : ℤ) : ℚ)
        (cellProfile (antitranspose F)).2.schur = 0 ∧
      LowRowsAbove (cellProfile (antitranspose F)).2 (B * g) r τ ∧
      UpColsBelow (cellProfile (antitranspose F)).2 (B * g) ((L * g : ℕ) : ℤ) σ)

/-- `2 A ≤ L` for the larger period `p = A g` of a comparison with `span F = L g + c`. -/
theorem two_A_le_L {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {A g L r : ℕ} (hpA : c.p = A * g) (hspan : span F = L * g + r) (hrg : r < g) :
    2 * A ≤ L := by
  have h2p := two_period_le_span c.minF.1 c.minF.2.1
  have ep : (c.p : ℤ) = χ.period := Int.toNat_of_nonneg (by
    have h1 := c.minH.1.2.2.2.period_pos
    have h2 := c.larger
    change 0 ≤ χ.ω.period
    change 0 < χ'.ω.period at h1
    change χ'.ω.period < χ.ω.period at h2
    omega)
  rw [← ep, hpA, hspan] at h2p
  have : 2 * (A * g) ≤ L * g + r := by exact_mod_cast h2p
  by_contra hc
  have : (2 * A) * g ≥ (L + 1) * g := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **The cap profile of an actual comparison** (`eq:cap-height-pole`), from the cap template of
the larger chart: on its parent in cases (a) and (d), on the antitransposed parent in cases (b)
and (c), carried to the source by translation and antitransposition. -/
theorem capProfileStatement : CapProfileStatement := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg
  have hAL := two_A_le_L c hpA hspan hrg
  have hP := (wholeParentP_both c hd1 hd2 hDl hCl hpA hqB hB2 hcop hspan hr0 hrg).1
  obtain ⟨t0, hFt⟩ := c.minF.2.1
  have hS : IsConnectedSkew χ.parent := hP.1
  have hspanS : span χ.parent = L * g + r := by rw [← hspan, hFt, span_translate]
  have hPH : HasPHeights χ.parent g r := hP.hasPHeights
  have hg : 0 < g := by omega
  have hcM : (r : ℤ) + ((B * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by
    have : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ (by omega)
    push_cast; nlinarith
  -- the profile on the parent
  have hpar : ∃ σ τ : ℤ, 0 ≤ σ ∧ σ ≤ r ∧ 0 ≤ τ ∧ τ ≤ r ∧
      CapProfile (cellProfile χ.parent).2 (B * g) r ((L * g : ℕ) : ℤ) σ τ := by
    have hW : χ.ω.W.Nonempty := by
      by_contra hne
      have hW0 : χ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have : markKind χ.ω = .empty := by
        unfold markKind
        have : χ.ω.width = 0 := by simp [MarkedInner.width, span, contents, hW0]
        simp [this]
      rw [hd1] at this
      exact absurd this (by decide)
    have hper : χ.ω.period = ((A * g : ℕ) : ℤ) := by
      have h1 : c.p = χ.period.toNat := rfl
      have h2 : χ.period = χ.ω.period := rfl
      have := c.minF.1.2.2.2.period_pos
      omega
    have hA2 : 2 ≤ A := by omega
    cases hk : χ.ω.case
    · obtain ⟨T, hA, hc, h1, h2, h3, h4, -, -, -, -, e1, e2, e3, e4⟩ :=
        Response.capTemplate_of_comparison c (Or.inl hk) hd1 hDl hpA hA2 hspan hr0 hrg hP
      obtain ⟨a1, a2, a3, a4, a5⟩ := capProfile_of_template hS hPH hspanS hr0 hrg hBA hAL
        (by omega) hA hc h1 h2 h3 h4 e1 e2 e3 e4
      exact ⟨_, _, a1, a2, a3, a4, a5⟩
    case d =>
      obtain ⟨T, hA, hc, h1, h2, h3, h4, -, -, -, -, e1, e2, e3, e4⟩ :=
        Response.capTemplate_of_comparison c (Or.inr hk) hd1 hDl hpA hA2 hspan hr0 hrg hP
      obtain ⟨a1, a2, a3, a4, a5⟩ := capProfile_of_template hS hPH hspanS hr0 hrg hBA hAL
        (by omega) hA hc h1 h2 h3 h4 e1 e2 e3 e4
      exact ⟨_, _, a1, a2, a3, a4, a5⟩
    all_goals
      have hcase : χ.ω.case = .b ∨ χ.ω.case = .c := by rw [hk]; simp
      obtain ⟨T, hA, hc, h1, h2, h3, h4, -, -, -, -, e1, e2, e3, e4⟩ :=
        Response.capTemplate_of_chart_anti c.minF.1 hW hcase hDl hper hA2 hspanS hr0 hrg hP
      have hSa := isConnectedSkew_antitranspose hS
      have hspA : span (antitranspose χ.parent) = L * g + r := by
        rw [span_antitranspose]; exact hspanS
      obtain ⟨a1, a2, a3, a4, a5⟩ := capProfile_of_template hSa hPH.antitranspose_of hspA hr0
        hrg hBA hAL (by omega) hA hc h1 h2 h3 h4 e1 e2 e3 e4
      have := capProfile_antitranspose hSa (by omega) hcM (by rw [hspA]; push_cast; omega) a5
      rw [antitranspose_antitranspose] at this
      exact ⟨_, _, a1, a2, a3, a4, this⟩
  obtain ⟨σ, τ, h1, h2, h3, h4, h5⟩ := hpar
  refine ⟨σ, τ, h1, h2, h3, h4, ?_⟩
  rw [hFt, cellProfile_translate hS]
  exact h5

/-- **The cap signs from the cap profile and the filter.** -/
theorem capShiftSigns_of_profile (hP : CapProfileStatement) (hF : CapFilterStatement) :
    CapShiftSigns := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hAc := isConnectedSkew_antitranspose hFc
  have hg : 0 < g := by omega
  have hq : 0 < B * g := Nat.mul_pos (by omega) hg
  -- the horizon `c + q ≤ L g`, from `2 p ≤ span F`
  have hcM : (r : ℤ) + ((B * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by
    have h2p := two_period_le_span c.minF.1 c.minF.2.1
    have ep : (c.p : ℤ) = χ.period := Int.toNat_of_nonneg (by
      have h1 := c.minH.1.2.2.2.period_pos
      have h2 := c.larger
      change 0 ≤ χ.ω.period
      change 0 < χ'.ω.period at h1
      change χ'.ω.period < χ.ω.period at h2
      omega)
    rw [← ep, hpA, hspan] at h2p
    have hLA : 2 * A ≤ L := by
      have : 2 * (A * g) ≤ L * g + r := by exact_mod_cast h2p
      by_contra hc
      have : (2 * A) * g ≥ (L + 1) * g := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ (by omega)
    push_cast
    nlinarith
  have htopF : ∀ i, (cellProfile F).2.xi i ≤ ((L * g : ℕ) : ℤ) + r := fun i => by
    have := xi_le_span hFc i; rw [hspan] at this; push_cast at this ⊢; omega
  have htopA : ∀ i, (cellProfile (antitranspose F)).2.xi i ≤ ((L * g : ℕ) : ℤ) + r := fun i => by
    have := xi_le_span hAc i; rw [span_antitranspose, hspan] at this; push_cast at this ⊢; omega
  obtain ⟨σ, τ, hσ0, hσc, hτ0, hτc, hpr⟩ := hP c hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg
  have hpr' := capProfile_antitranspose hFc (by omega) hcM (by rw [hspan]; push_cast; omega) hpr
  have hrs : ∀ s : ℤ, 0 ≤ s → ((L * g : ℕ) : ℤ) ≤ (((L * g : ℕ) : ℤ) - (B * g : ℕ) + s) +
      (B * g : ℕ) := fun s hs => by omega
  rcases hF c hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg σ τ hσ0 hσc hτ0 hτc hpr with
    ⟨hm, hlo, hup⟩ | ⟨hm, hlo, hup⟩ | ⟨h0, hlo, hup⟩ | ⟨h0, hlo, hup⟩
  · exact Or.inl ⟨hm, rowsEvenCap_of_filter hq hpr htopF hlo hup⟩
  · exact Or.inr (Or.inl ⟨hm, colsEvenCap_of_filter hq hpr htopF (zeta_nonneg F) hlo hup⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, τ, hrs σ hσ0, hτc, h0,
      shiftsWeightedCap_of_filter hq hpr htopF (zeta_nonneg F) hσ0 hτc hcM hlo hup⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, τ, hrs σ hσ0, hτc, h0,
      shiftsWeightedCap_of_filter hq hpr' htopA (zeta_nonneg _) hσ0 hτc hcM hlo hup⟩))

/-- **`thm:main`**, with the cap signs reduced to the end-pole filter of the actual comparison. -/
theorem period_rigidity_capFilter (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hCF : CapFilterStatement)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_capSigns_empty hRC hNL hZ1 hZ2 hTwo hOne hSync
    (capShiftSigns_of_profile capProfileStatement hCF) hJ hline hs hn hF hH hpq hD

/-- **`thm:main`** over the whole-indicator reduction, with the cap signs reduced to the end-pole
filter of the actual comparison. -/
theorem period_rigidity_indicator_capFilter (hRC : RibbonClassification) (hNL : NoncellCoreLift)
    (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hFr : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hW : IndicatorWhole)
    (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    (hCF : CapFilterStatement)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_indicator_capSigns hRC hNL hZ1 hZ2 hFr hT hW hR hSync
    (capShiftSigns_of_profile capProfileStatement hCF) hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
