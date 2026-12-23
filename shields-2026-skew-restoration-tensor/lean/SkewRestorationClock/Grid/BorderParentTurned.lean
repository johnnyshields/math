/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderParentTurned.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.BorderParent
import SkewRestorationClock.Grid.PaddedMinor

/-!
# The turned input of the last border against the parent's

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "At a parent end the solve before the first selected opening retains all
intervening blocks ... The strict bound keeps the next selected opening outside the prefix in
either direction."

For the last border `Z_r` of a mate `D` (window `[a_r, e_r]`, `e_r = N` the span of the parent) and
the parent board `L_H`, the turned inputs agree through degree `N - e_{r-1} - 1`: above the last
closing `e_{r-1}` the eliminated rows and columns are absent, the reversed selections agree, and the
reversed prefix has a balanced cut (`hAt` at `e_{r-1} + 1` is zero) with nonzero minor
(`bd_ne_zero_of_padded`, `bd_below_ne_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries

/-- The positions of the reversed selection below `n` are the reflections of the positions of the
selection at least `m + 1 - n`. -/
theorem below_valSet_rev {m : ℕ} (S : Finset (Fin (m + 1))) (n : ℕ) (hn : n ≤ m + 1) :
    below (valSet (S.map Fin.revPerm.toEmbedding)) n =
      (above (valSet S) (m + 1 - n)).image (fun x => m - x) := by
  ext c
  simp only [below, above, Finset.mem_filter, Finset.mem_image, mem_valSet]
  constructor
  · rintro ⟨hc, hlt⟩
    rw [mem_posSet_rev] at hc
    obtain ⟨h, hm⟩ := hc
    exact ⟨m - c, ⟨⟨by omega, hm⟩, by omega⟩, by omega⟩
  · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
    obtain ⟨hxm, hxS⟩ := hx
    refine ⟨?_, by omega⟩
    rw [mem_posSet_rev]
    refine ⟨by omega, ?_⟩
    have : (⟨m - (m - x), by omega⟩ : Fin (m + 1)) = ⟨x, hxm⟩ := Fin.ext (by simp; omega)
    rw [this]; exact hxS

theorem card_below_valSet_rev {m : ℕ} (S : Finset (Fin (m + 1))) (n : ℕ) (hn : n ≤ m + 1) :
    (below (valSet (S.map Fin.revPerm.toEmbedding)) n).card = (above (valSet S) (m + 1 - n)).card := by
  rw [below_valSet_rev S n hn]
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  have hx' := (mem_valSet S x).1 (Finset.mem_filter.1 hx).1
  have hy' := (mem_valSet S y).1 (Finset.mem_filter.1 hy).1
  have := hx'.1
  have := hy'.1
  omega

/-- **The turned input of the last border agrees with the parent's.**  `T = e_{r-1}`. -/
theorem turned_parent_agree {f : Lambda} {s : ℕ} (D : MateData f s) (hr : 1 ≤ D.r)
    {Pr Pc : Finset ℕ}
    (hQr : ∀ x, D.e (D.r - 1) < x → (x ∈ D.Qr ↔ x ∈ Pr))
    (hQc : ∀ x, D.e (D.r - 1) < x → (x ∈ D.Qc ↔ x ∈ Pc))
    (hbalP : Bal Pr Pc (D.e (D.r - 1) + 1)) (hcardP : Pr.card = Pc.card)
    (hPrN : D.e D.r ∉ Pr) (har : D.a D.r ≤ D.e (D.r - 1) + 1)
    {mH : ℕ} (hN : mH = D.e D.r)
    {LH : Matrix (Fin (mH + 1)) (Fin (mH + 1)) LambdaField} {CH IH : Finset (Fin (mH + 1))}
    (hH : IsPaddedInverse (mulMat mH jtSeries) LH CH IH)
    (hCH : ∀ c, c ∈ posSet CH ↔ c ∈ Pc) (hIH : ∀ ρ, ρ ∈ posSet IH ↔ ρ ∈ Pr)
    {m : ℕ} (hm : D.e D.r - D.a D.r = m)
    {LZ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CZ IZ : Finset (Fin (m + 1))}
    (hZ : IsPaddedInverse (mulMat m jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ CZ ↔
      D.a D.r + x ∈ window D.Qc (D.a D.r) (D.e D.r + 1))
    (hIZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ IZ ↔
      D.a D.r + x ∈ window D.Qr (D.a D.r) (D.e D.r + 1)) :
    AgreeBelow (mH - D.e (D.r - 1)) (unitU mH (antiT LH) jtSeries) (unitU m (antiT LZ) jtSeries) := by
  classical
  set T := D.e (D.r - 1) with hT
  have hTN : T < D.e D.r := D.data.e_lt (by omega) le_rfl
  set n := mH - T with hn
  have hnpos : 0 < n := by omega
  -- the last positions are not rows
  have hlH : Fin.last mH ∉ IH := fun h => hPrN ((hIH mH).1 ⟨by omega, h⟩ |> fun h' => by rw [← hN]; exact h')
  have hlZ : Fin.last m ∉ IZ := by
    intro h
    have := (hIZ m (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    have hxQ : D.a D.r + m ∈ D.Qr := this.1.1
    have e1 : D.a D.r + m = D.e D.r := by omega
    rw [e1] at hxQ
    exact hPrN ((hQr _ hTN).1 hxQ)
  have hsel : ∀ (Q P : Finset ℕ) (hQP : ∀ x, T < x → (x ∈ Q ↔ x ∈ P)) (c : ℕ), c < n →
      (mH - c ∈ P ↔ D.a D.r + (m - c) ∈ window Q (D.a D.r) (D.e D.r + 1)) := by
    intro Q P hQP c hc
    have e1 : D.a D.r + (m - c) = mH - c := by omega
    rw [e1]
    simp only [window, above, Finset.mem_filter]
    rw [hQP _ (by omega)]
    constructor
    · intro h; exact ⟨⟨h, by omega⟩, by omega⟩
    · rintro ⟨⟨h, -⟩, -⟩; exact h
  have hC' : ∀ c < n, c ∈ posSet (IH.map Fin.revPerm.toEmbedding) ↔
      c ∈ posSet (IZ.map Fin.revPerm.toEmbedding) := by
    intro c hc
    rw [mem_posSet_rev, mem_posSet_rev]
    constructor
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, (hIZ _ (by omega)).2 ?_⟩
      exact (hsel D.Qr Pr hQr c hc).1 ((hIH _).1 ⟨by omega, hmem⟩)
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, ?_⟩
      have := (hsel D.Qr Pr hQr c hc).2 ((hIZ _ (by omega)).1 hmem)
      obtain ⟨_, h2⟩ := (hIH _).2 this
      exact h2
  have hI' : ∀ ρ < n, ρ ∈ posSet (CH.map Fin.revPerm.toEmbedding) ↔
      ρ ∈ posSet (CZ.map Fin.revPerm.toEmbedding) := by
    intro c hc
    rw [mem_posSet_rev, mem_posSet_rev]
    constructor
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, (hCZ _ (by omega)).2 ?_⟩
      exact (hsel D.Qc Pc hQc c hc).1 ((hCH _).1 ⟨by omega, hmem⟩)
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, ?_⟩
      have := (hsel D.Qc Pc hQc c hc).2 ((hCZ _ (by omega)).1 hmem)
      obtain ⟨_, h2⟩ := (hCH _).2 this
      exact h2
  -- the reversed prefix system of the parent is cut and invertible
  have hHt := isPaddedInverse_antiT hH
  have hne := bd_ne_zero_of_padded hHt
  have hcardR : (valSet (CH.map Fin.revPerm.toEmbedding)).card =
      (valSet (IH.map Fin.revPerm.toEmbedding)).card := by
    rw [card_valSet, card_valSet, Finset.card_map, Finset.card_map]
    exact padded_card_eq hH
  have hbal : Bal (valSet (CH.map Fin.revPerm.toEmbedding)) (valSet (IH.map Fin.revPerm.toEmbedding)) n := by
    unfold Bal
    rw [card_below_valSet_rev _ _ (by omega), card_below_valSet_rev _ _ (by omega)]
    -- cards of the parts above `T + 1`
    have hb : (below Pr (T + 1)).card = (below Pc (T + 1)).card := hbalP
    have h1 := card_below_add_above Pr (T + 1)
    have h2 := card_below_add_above Pc (T + 1)
    have hv : ∀ (S : Finset (Fin (mH + 1))) (P : Finset ℕ), (∀ c, c ∈ posSet S ↔ c ∈ P) →
        (above (valSet S) (T + 1)).card = (above P (T + 1)).card := by
      intro S P hSP
      congr 1
      ext x
      simp only [above, Finset.mem_filter, mem_valSet, hSP]
    rw [show mH + 1 - n = T + 1 by omega, hv IH Pr hIH, hv CH Pc hCH]
    omega
  have hker := hker_of_prefix (C := IH.map Fin.revPerm.toEmbedding) (I := CH.map Fin.revPerm.toEmbedding)
    (R := below (valSet (CH.map Fin.revPerm.toEmbedding)) n)
    (Cc := below (valSet (IH.map Fin.revPerm.toEmbedding)) n) (n := n) hbal
    (fun c hc => (Finset.mem_filter.1 hc).2) (fun ρ hρ => (Finset.mem_filter.1 hρ).2)
    (fun c hc => by rw [← mem_valSet]; simp [below, hc])
    (fun ρ hρ => by rw [← mem_valSet]; simp [below, hρ])
    (bd_below_ne_zero hcardR hbal hne)
  intro j hj
  exact unitU_antiT_prefix hH hZ hlH hlZ (by omega) (by omega) hC' hI' hker hj

end SkewRestorationClock.Grid
