-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/BandLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/BandLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/BandLists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.BandPorts
import SkewRibbonPeriod.Coincident.Entry.FlagCount
import SkewRibbonPeriod.Coincident.Chart.BetaWindow
import SkewRibbonPeriod.Reduction.BandSingle
import SkewRibbonPeriod.CoreClass.HeightProfile

/-!
# The band lists of the reader source

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, "The whole marked-band determinant": "Each such band is consequently one
connected actual proper component `B_i` of span `u`"; `lem:coincident-reader`: "All component
slots `B_1, …, B_{L-1}` have the class `φ`").

For a source `S` with the data of the reader and any profile `P` of `S` (`S = translate v P.cells`),
the window `[i g, i g + u]` of an internal band `1 ≤ i < L` carries the shifted lists
`winXi`, `winZeta` of `BandBlock`.  Here:

* `ReaderData.toFrame`: the reader data contain the frame of `ReaderFrame`;
* `reader_band_det`: the band block of every internal band has determinant `φ`, the common class,
  since the band carries exactly one component (`band_component_unique`);
* `reader_band_window`: the hypotheses of `BandPorts` on the window, from the singleton diagonals
  of `𝒫(g, u)` and the band height two (`band_height_two`);
* `reader_band_card`: all internal bands have the same number `κ + 1` of rows: their blocks have
  the same determinant `φ` and no empty row, so the same diagonal monomial with `κ + 1` factors
  (`betaMon_eq_of_betaDet_eq`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing BandBlock

/-- The reader data contain the frame. -/
theorem ReaderData.toFrame {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}
    (h : ReaderData S χ A B g u m j k L r) : ReaderFrame S χ A B g u m j k L r :=
  ⟨h.minimal, h.case_a, h.outer_row, h.outer_span, h.outer_two, h.period, h.width, h.width_two,
    h.width_lt, h.coincident, h.A_two, h.B_two, h.coprime, h.L_eq, h.regime, h.range_eq⟩

namespace BandLists

variable {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}

/-- **One class per internal band, as a product.** -/
theorem reader_band_prod (hR : ReaderData S χ A B g u m j k L r) :
    ∃ φ : Lambda, ∀ i, 1 ≤ i → i < L → ∏ C ∈ bandComponents S g u i, cellSchur C = φ := by
  obtain ⟨φ, hφ⟩ := hR.marked_class
  refine ⟨φ, fun i hi1 hiL => ?_⟩
  have hfr := hR.toFrame
  have hH := hR.heights
  have hSc := hH.1
  have hsp := span_eq_of_isConnectedSkew hSc
  have hug := hfr.width_lt
  have hc : ∀ {k : ℤ}, k ∈ contents S ↔ minContent S ≤ k ∧ k ≤ maxContent S :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hSc).mem_contents_iff (k := k)
  have hspan := hfr.span_eq
  have hocc : ∀ c', minContent S + ((i * g : ℕ) : ℤ) ≤ c' →
      c' ≤ minContent S + ((i * g : ℕ) : ℤ) + u - 1 → ∃ z ∈ interior S, content z = c' := by
    intro c' h1 h2
    set a : ℕ := (c' - (minContent S + ((i * g : ℕ) : ℤ))).toNat with hadef
    have hau : a < u := by omega
    have e : c' = minContent S + ((i * g + a : ℕ) : ℤ) := by push_cast; omega
    have hmem : c' ∈ contents S := by
      rw [hc]
      have : i * g + a < span S := by
        rw [hspan]
        have : i * g < L * g := Nat.mul_lt_mul_of_pos_right hiL (by omega)
        omega
      constructor
      · rw [e]; push_cast; omega
      · rw [e]; zify at this; push_cast at this ⊢; omega
    rw [e] at hmem ⊢
    exact exists_interior_of_height hSc.1 hmem (band_height_two hfr hH hi1 hiL hau)
  obtain ⟨hne, hcl⟩ := hφ i hi1 hiL
  obtain ⟨C₀, hC₀⟩ := hne
  have hsing : bandComponents S g u i = {C₀} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hC₀, fun C hC => ?_⟩
    obtain ⟨hCm, -, hCw⟩ := Finset.mem_filter.mp hC
    obtain ⟨hCm', -, hCw'⟩ := Finset.mem_filter.mp hC₀
    exact band_component_unique hSc.1 hocc hCm hCm' hCw hCw'
  rw [hsing, Finset.prod_singleton]
  exact hcl C₀ hC₀

/-- The diagram height of `S` at relative content `c` is the beta height of any profile of `S`. -/
theorem beta_height_eq {n : ℕ} (P : Profile n) (v : ℤ × ℤ) {c : ℤ} (hc0 : 0 ≤ c)
    (hc : c < P.xi 0) :
    SkewGluing.height (translate v P.cells) (minContent (translate v P.cells) + c) =
      height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) c := by
  have hmin : minContent (translate v P.cells) = content v := by
    rw [minContent_translate P.cells_nonempty, minContent_profile_cells]; ring
  have hcc : c ∈ contents P.cells := by
    rw [Profile.contents_cells, Finset.mem_Icc]; omega
  rw [hmin, add_comm, height_translate_eq P.cells v hcc, height_cells P hc0 hc]

/-- **The window hypotheses of `BandPorts` on an internal band.** -/
theorem reader_band_window (hR : ReaderData S χ A B g u m j k L r) {n : ℕ} (P : Profile n)
    (v : ℤ × ℤ) (hS : S = translate v P.cells) {i : ℕ} (hi1 : 1 ≤ i) (hiL : i < L) :
    1 ≤ ((i * g : ℕ) : ℤ) ∧ ((i * g : ℕ) : ℤ) + u < P.xi 0 ∧
      NoInterior P (((i * g : ℕ) : ℤ) - 1) ∧ NoInterior P (((i * g : ℕ) : ℤ) + u) ∧
      (∀ c, ((i * g : ℕ) : ℤ) ≤ c → c ≤ ((i * g : ℕ) : ℤ) + u - 1 →
        2 ≤ height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) c) ∧
      height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (((i * g : ℕ) : ℤ) - 1) = 1 ∧
      height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (((i * g : ℕ) : ℤ) + u) = 1 := by
  have hfr := hR.toFrame
  have hH := hR.heights
  obtain ⟨-, -, hN, -, hsing⟩ := hH
  have hL := hR.span_div
  rw [hL] at hN hsing
  have hug := hR.width_lt
  have hg : 0 < g := by omega
  have hig : 1 ≤ i * g := Nat.mul_pos (by omega) hg
  have hw : 1 ≤ ((i * g : ℕ) : ℤ) := by exact_mod_cast hig
  have hsp : P.xi 0 = span S := by rw [hS, span_translate, Profile.span_cells]
  have hiLg : i * g < L * g := Nat.mul_lt_mul_of_pos_right hiL hg
  have hξ0 : ((i * g : ℕ) : ℤ) + u < P.xi 0 := by
    rw [hsp, hN]; push_cast at hiLg ⊢; omega
  have hs1 : IsSingletonAt S (((i * g : ℕ) : ℤ) - 1) := by
    have h := (hsing (i - 1) (by omega)).2
    have e1 : (((((i - 1) + 1) * g - 1 : ℕ)) : ℤ) = ((i * g : ℕ) : ℤ) - 1 := by
      rw [show i - 1 + 1 = i by omega]; push_cast [Nat.cast_sub hig]; ring
    rwa [e1] at h
  have hs2 : IsSingletonAt S (((i * g : ℕ) : ℤ) + u) := by
    have h := (hsing i hiL).1
    rwa [show (((u + i * g : ℕ)) : ℤ) = ((i * g : ℕ) : ℤ) + u by push_cast; ring] at h
  have hmin : minContent S = content v := by
    rw [hS, minContent_translate P.cells_nonempty, minContent_profile_cells]; ring
  have hcut : ∀ {c : ℤ}, IsSingletonAt S c → NoInterior P c := by
    intro c hc x hx e
    have hx' : x + v ∈ interior S := by
      rw [hS]; unfold interior; rw [filter_interior_translate]
      exact mem_translate.mpr (by rw [add_sub_cancel_right]; exact hx)
    exact noInterior_of_singleton hc _ hx' (by rw [content_add, e, hmin]; ring)
  have hbh : ∀ c, 0 ≤ c → c < P.xi 0 →
      SkewGluing.height S (minContent S + c) =
        height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) c := fun c h0 h1 => by
    rw [hS]; exact beta_height_eq P v h0 h1
  refine ⟨hw, hξ0, hcut hs1, hcut hs2, fun c h1 h2 => ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, c = ((i * g + a : ℕ) : ℤ) := ⟨(c - ((i * g : ℕ) : ℤ)).toNat, by
      push_cast; omega⟩
    have hau : a < u := by push_cast at h2; omega
    rw [← hbh _ (by positivity) (by push_cast at hξ0 ⊢; omega)]
    exact band_height_two hfr hR.heights hi1 hiL hau
  · rw [← hbh _ (by omega) (by omega)]
    exact isSingletonAt_iff_height.mp hs1
  · rw [← hbh _ (by omega) hξ0]
    exact isSingletonAt_iff_height.mp hs2

/-- The number of factors of the diagonal monomial of lists with no empty row. -/
theorem factorCount_betaMon_pos {k : ℕ} {ξ ζ : Fin k → ℤ} (h : ∀ t, ζ t < ξ t) :
    factorCount (betaMon ξ ζ) = k := by
  rw [betaMon, map_sum]
  have : ∀ t, factorCount (hExp (ξ t - ζ t).toNat) = 1 := fun t =>
    factorCount_hExp_of_pos (by have := h t; omega)
  simp [this]

/-- **Two blocks of one determinant without empty rows have the same size.** -/
theorem card_eq_of_det_eq {k k' : ℕ} {ξ ζ : Fin k → ℤ} {ξ' ζ' : Fin k' → ℤ}
    (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hlt : ∀ t, ζ t < ξ t)
    (hξ' : StrictAnti ξ') (hζ' : StrictAnti ζ') (hlt' : ∀ t, ζ' t < ξ' t)
    (h : betaDet ξ ζ = betaDet ξ' ζ') : k = k' := by
  have := betaMon_eq_of_betaDet_eq hξ hζ (fun t => (hlt t).le) hξ' hζ' (fun t => (hlt' t).le) h
  rw [← factorCount_betaMon_pos hlt, ← factorCount_betaMon_pos hlt', this]

/-- **Consecutive rows of a band overlap.**  If `ξ_{i+2} < ζ_i`, the beta height at `ξ_{i+2}` is
one; inside a band of height two this cannot happen. -/
theorem window_overlap {n : ℕ} {P : Profile n} {w u : ℤ} (hw : 1 ≤ w) (hu : 0 ≤ u)
    (hlo : NoInterior P (w - 1)) (hhi : NoInterior P (w + u)) (hξ0 : w + u < P.xi 0)
    (hH : ∀ c, w ≤ c → c ≤ w + u - 1 →
      2 ≤ height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) c)
    {i : ℕ} (hp : pIdx P w u ≤ i + 1) (hq : i + 1 < qIdx P w hw) :
    zetaN P i ≤ xiN P (i + 2) := by
  have hqn := qIdx_le (P := P) hw
  by_contra hc
  push Not at hc
  have hx2 := (xi_window_iff hw hu hlo hξ0 (show i + 2 < n + 1 by omega)).mpr ⟨by omega, by omega⟩
  have hz := (zeta_window_iff hw hhi (show i < n + 1 by omega)).mpr ⟨by omega, hp⟩
  set c := xiN P (i + 2)
  have hcx : c = P.xi ⟨i + 2, by omega⟩ := xiN_fin P ⟨i + 2, by omega⟩
  have hX := BandPorts.card_le_entry P.xi_strictAnti ⟨i + 2, by omega⟩
  rw [← hcx] at hX
  have hZ : ((Finset.univ.image P.zeta).filter (· ≤ c)).card = n - i := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ P.zeta_strictAnti.injective]
    have : (Finset.univ.filter fun j => P.zeta j ≤ c) = Finset.Ici ⟨i + 1, by omega⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      constructor
      · intro h
        by_contra h'
        have h3 := Fin.lt_def.mp (not_le.mp h')
        have h'' : j ≤ ⟨i, by omega⟩ := Fin.le_def.mpr (by simp only at h3 ⊢; omega)
        have := P.zeta_strictAnti.antitone h''
        have e : zetaN P i = P.zeta ⟨i, by omega⟩ := zetaN_fin P ⟨i, by omega⟩
        omega
      · intro h
        have := P.zeta_strictAnti.antitone h
        have e1 := zetaN_le_xiN_succ P (show i + 1 < n by omega)
        have e2 : zetaN P (i + 1) = P.zeta ⟨i + 1, by omega⟩ := zetaN_fin P ⟨i + 1, by omega⟩
        rw [show i + 1 + 1 = i + 2 by omega] at e1
        omega
    rw [this, Fin.card_Ici]
    simp only
    omega
  have h2 := hH c hx2.1 (by
    have : P.zeta ⟨i, by omega⟩ ≤ w + u := by
      rw [← zetaN_fin P ⟨i, by omega⟩]; exact hz.2
    have e : zetaN P i = P.zeta ⟨i, by omega⟩ := zetaN_fin P ⟨i, by omega⟩
    omega)
  unfold height at h2
  rw [hX, hZ] at h2
  push_cast [show i + 2 ≤ n + 1 by omega, show i ≤ n by omega] at h2
  omega

/-- **The band lists of the reader source.**  There are a class `φ` and a size `κ + 1` such that
every internal band block has `κ + 1` rows, determinant `φ`, strictly decreasing lists with no
empty row and overlapping consecutive rows, columns `≥ 0`, the port row label `u` first and the
port column label `0` last. -/
theorem reader_band_lists (hR : ReaderData S χ A B g u m j k L r) {n : ℕ} (P : Profile n)
    (v : ℤ × ℤ) (hS : S = translate v P.cells) :
    ∃ (φ : Lambda) (κ : ℕ), ∀ i, 1 ≤ i → i < L →
      ∃ hw : 1 ≤ ((i * g : ℕ) : ℤ),
        qIdx P ((i * g : ℕ) : ℤ) hw + 1 - pIdx P ((i * g : ℕ) : ℤ) u = κ + 1 ∧
        betaDet (winXi P ((i * g : ℕ) : ℤ) u (κ + 1)) (winZeta P ((i * g : ℕ) : ℤ) u (κ + 1)) =
          φ ∧
        StrictAnti (winXi P ((i * g : ℕ) : ℤ) u (κ + 1)) ∧
        StrictAnti (winZeta P ((i * g : ℕ) : ℤ) u (κ + 1)) ∧
        (∀ t, winZeta P ((i * g : ℕ) : ℤ) u (κ + 1) t < winXi P ((i * g : ℕ) : ℤ) u (κ + 1) t) ∧
        (∀ t : Fin κ, winZeta P ((i * g : ℕ) : ℤ) u (κ + 1) t.castSucc ≤
          winXi P ((i * g : ℕ) : ℤ) u (κ + 1) t.succ) ∧
        (∀ t, 0 ≤ winZeta P ((i * g : ℕ) : ℤ) u (κ + 1) t) ∧
        (∀ t, winXi P ((i * g : ℕ) : ℤ) u (κ + 1) t ≤ u) ∧
        winXi P ((i * g : ℕ) : ℤ) u (κ + 1) 0 = u ∧
        winZeta P ((i * g : ℕ) : ℤ) u (κ + 1) (Fin.last κ) = 0 := by
  obtain ⟨φ, hφ⟩ := reader_band_prod hR
  have hu2 := hR.width_two
  have hL1 : 1 < L := by rw [hR.L_eq]; have := hR.outer_two; have := hR.A_two; nlinarith
  -- the data of one band
  have band : ∀ i, 1 ≤ i → i < L → ∃ hw : 1 ≤ ((i * g : ℕ) : ℤ), ∃ κ : ℕ,
      qIdx P ((i * g : ℕ) : ℤ) hw + 1 - pIdx P ((i * g : ℕ) : ℤ) u = κ + 1 ∧
      betaDet (winXi P ((i * g : ℕ) : ℤ) u (κ + 1)) (winZeta P ((i * g : ℕ) : ℤ) u (κ + 1)) = φ ∧
      StrictAnti (winXi P ((i * g : ℕ) : ℤ) u (κ + 1)) ∧
      StrictAnti (winZeta P ((i * g : ℕ) : ℤ) u (κ + 1)) ∧
      (∀ t, winZeta P ((i * g : ℕ) : ℤ) u (κ + 1) t < winXi P ((i * g : ℕ) : ℤ) u (κ + 1) t) ∧
      (∀ t : Fin κ, winZeta P ((i * g : ℕ) : ℤ) u (κ + 1) t.castSucc ≤
        winXi P ((i * g : ℕ) : ℤ) u (κ + 1) t.succ) ∧
      (∀ t, 0 ≤ winZeta P ((i * g : ℕ) : ℤ) u (κ + 1) t) ∧
      (∀ t, winXi P ((i * g : ℕ) : ℤ) u (κ + 1) t ≤ u) ∧
      winXi P ((i * g : ℕ) : ℤ) u (κ + 1) 0 = u ∧
      winZeta P ((i * g : ℕ) : ℤ) u (κ + 1) (Fin.last κ) = 0 := by
    intro i hi1 hiL
    obtain ⟨hw, hξ0, hlo, hhi, hH, h1lo, h1hi⟩ := reader_band_window hR P v hS hi1 hiL
    obtain ⟨hw', k', hk', hdet⟩ := band_block_schur P v hS hR.heights hR.span_div hR.width_lt
      hi1 hiL
    have hu1 : (1 : ℤ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    obtain ⟨hpq, htop⟩ := BandPorts.window_top hw hu1 hlo hξ0 hH h1hi
    obtain ⟨hq1, hbot⟩ := BandPorts.window_bottom hw hu1 hH h1lo
    have hp1 := one_le_pIdx (P := P) hξ0
    have hqn := qIdx_le (P := P) hw
    obtain ⟨κ, hκ⟩ : ∃ κ, qIdx P ((i * g : ℕ) : ℤ) hw + 1 - pIdx P ((i * g : ℕ) : ℤ) u = κ + 1 :=
      ⟨qIdx P ((i * g : ℕ) : ℤ) hw - pIdx P ((i * g : ℕ) : ℤ) u, by omega⟩
    refine ⟨hw, κ, hκ, ?_, winXi_anti hw hκ.symm, winZeta_anti hξ0 hw hκ.symm, fun t => ?_,
      fun t => ?_, winZeta_nonneg hξ0 hw hκ.symm, fun t => ?_, ?_, ?_⟩
    · rw [hk'] at hdet
      rw [← hφ i hi1 hiL, ← hdet, hκ]; rfl
    · have := BandPorts.window_rows_pos hw hu1 hhi hH (i := pIdx P ((i * g : ℕ) : ℤ) u - 1 + t)
        (by omega) (by have := t.2; omega)
      unfold winXi winZeta
      rw [show pIdx P ((i * g : ℕ) : ℤ) u - 1 + ↑t + 1 = pIdx P ((i * g : ℕ) : ℤ) u + ↑t by omega]
        at this
      omega
    · have := window_overlap hw (by omega) hlo hhi hξ0 hH
        (i := pIdx P ((i * g : ℕ) : ℤ) u - 1 + t) (by omega) (by have := t.2; omega)
      unfold winXi winZeta
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [show pIdx P ((i * g : ℕ) : ℤ) u - 1 + ↑t + 2 = pIdx P ((i * g : ℕ) : ℤ) u + (↑t + 1) by
        omega] at this
      omega
    · have h1 := (xi_window_iff hw (by omega) hlo hξ0
        (show pIdx P ((i * g : ℕ) : ℤ) u + t < n + 1 by have := t.2; omega)).mpr
        ⟨by omega, by have := t.2; omega⟩
      unfold winXi; omega
    · unfold winXi; simp only [Fin.val_zero, add_zero]; omega
    · unfold winZeta
      simp only [Fin.val_last]
      rw [show pIdx P ((i * g : ℕ) : ℤ) u - 1 + κ = qIdx P ((i * g : ℕ) : ℤ) hw - 1 by omega]
      omega
  obtain ⟨hw1, κ, hκ1, hd1, hx1, hz1, hl1, -, -, -, -, -⟩ := band 1 le_rfl hL1
  refine ⟨φ, κ, fun i hi1 hiL => ?_⟩
  obtain ⟨hw, κ', hκ', hd, hx, hz, hl, rest⟩ := band i hi1 hiL
  have e : κ' + 1 = κ + 1 := card_eq_of_det_eq hx hz hl hx1 hz1 hl1 (hd.trans hd1.symm)
  obtain rfl : κ' = κ := by omega
  exact ⟨hw, hκ', hd, hx, hz, hl, rest⟩

end BandLists

end SkewRibbonPeriod
