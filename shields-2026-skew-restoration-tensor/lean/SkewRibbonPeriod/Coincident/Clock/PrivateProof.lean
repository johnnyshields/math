-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/PrivateProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/PrivateProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/PrivateProof.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.PrivateHeights
import SkewRibbonPeriod.Coincident.Clock.PrivateNormalized

/-!
# The private records have period `B`

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "All private records therefore have period `B` in
band indices; the original `A` period and its full finite range synchronize them as well."

`reader_parent` reads the label sets of a reader source as a `SpliceParent`: the marked windows
are the literal windows `J`, `K` (`windows_eq_of_slots`, `eq:coincident-full-flags`) and the
private positions have the indicator differences of `priv_iff`.  `privateSync` applies
`units_eq` to the two splices at `(r g + τ, τ)` and `B g`: a clock equation forces the units of
the two windows to agree, and with their equal cores the two windows coincide, which is the
periodicity of the private records.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts SkewGluing Response

variable {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}

/-- The height of the source at the singleton positions `u + b g` is one. -/
theorem reader_hsing (hR : ReaderData S χ A B g u m j k L r) {n : ℕ} (P : Profile n)
    (v : ℤ × ℤ) (ρ κ' : Fin (n + 1) → ℕ) (hSv : S = translate v P.cells)
    (hρ : ∀ i, P.xi i = ρ i) (hκ : ∀ j, P.zeta j = κ' j) :
    ∀ b < L, hgtN ρ κ' (u + b * g) = 1 := by
  have hρN : ρ = natXi P := funext fun i => by
    have := natXi_eq P i; rw [hρ] at this; exact_mod_cast this
  have hκN : κ' = natZeta P := funext fun i => by
    have := natZeta_eq P i; rw [hκ] at this; exact_mod_cast this
  obtain ⟨-, -, -, -, hsing⟩ := hR.heights
  intro b hb
  have hg : 0 < g := by have := hR.width_lt; have := hR.width_two; omega
  have hsp : span S = L * g + u := hR.span_eq
  have hbg : b * g < L * g := Nat.mul_lt_mul_of_pos_right hb hg
  rw [hρN, hκN, source_hgt' hSv (t := u + b * g) (by omega)]
  exact (hsing b (by rw [hR.span_div]; exact hb)).1.height_eq

theorem mem_allRows_nat {κ : ℕ} (J : Fin (κ + 1) → ℕ) (d : ℕ) :
    ((d : ℤ) ∈ allRows J) ↔ ∃ t, J t = d := by
  rw [mem_allRows]
  constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by exact_mod_cast ht⟩

theorem mem_allCols_nat {κ : ℕ} (K : Fin (κ + 1) → ℕ) (d : ℕ) :
    ((d : ℤ) ∈ allCols K) ↔ ∃ t, K t = d := by
  rw [mem_allCols]
  constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by exact_mod_cast ht⟩

/-- **The label sets of a reader source, read as the parent of the two splices.** -/
theorem reader_parent (hR : ReaderData S χ A B g u m j k L r) {n : ℕ} (P : Profile n)
    (v : ℤ × ℤ) (ρ κ' : Fin (n + 1) → ℕ) (hSv : S = translate v P.cells)
    (hρ : ∀ i, P.xi i = ρ i) (hκ : ∀ j, P.zeta j = κ' j) {φ : Lambda} {τ κ : ℕ}
    {Jv Kv : ℕ → Fin (κ + 1) → ℕ} (ML : MarkedLists A L g u P φ τ κ Jv Kv)
    (hlit : ∀ i ≤ L, slot (Jv i) (Kv i) = slot (Jv 0) (Kv 0)) (hLr : L = r + B) :
    SpliceParent (univ.image P.xi) (univ.image P.zeta) (allRows (Jv 0)) (allCols (Kv 0))
      g u r B τ := by
  have hLB : B < L := by
    rcases hR.regime with ⟨h1, -⟩ | ⟨-, hj, hk, h1⟩
    · have := hR.A_two; have := hR.B_two; nlinarith
    · have := hR.B_two; nlinarith
  have hug := hR.width_lt
  have hB2 := hR.B_two
  have hsp : P.xi 0 = ((L * g + u : ℕ) : ℤ) := by
    rw [← hR.span_eq, hSv, span_translate, Profile.span_cells]
  have hper := reader_hper hR P v ρ κ' hSv hρ hκ
  have hsing := reader_hsing hR P v ρ κ' hSv hρ hκ
  have hρinj : Function.Injective ρ := fun i i' h =>
    P.xi_strictAnti.injective (by rw [hρ, hρ, h])
  have hκinj : Function.Injective κ' := fun i i' h =>
    P.zeta_strictAnti.injective (by rw [hκ, hκ, h])
  have hJeq : ∀ a ≤ L, allRows (Jv a) = allRows (Jv 0) := fun a ha =>
    (windows_eq_of_slots hR P v ρ κ' hSv hρ hκ ML hlit ha (Nat.zero_le L)).1
  have hKeq : ∀ a ≤ L, allCols (Kv a) = allCols (Kv 0) := fun a ha =>
    (windows_eq_of_slots hR P v ρ κ' hSv hρ hκ ML hlit ha (Nat.zero_le L)).2
  subst hLr
  refine
    { u_lt := hug
      tau_pos := ML.tau_pos
      tau_lt := ML.tau_lt
      r_pos := by omega
      B_pos := by omega
      row_sub := fun x hx => ?_
      col_sub := fun y hy => ?_
      tau_notin_J := ?_
      tau_notin_K := ?_
      mark_row := ?_
      mark_col := ?_
      priv := ?_ }
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    have h1 := P.xi_pos i
    have h2 := P.xi_strictAnti.antitone (Fin.zero_le i)
    rw [hsp] at h2
    exact ⟨h1.le, h2⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    have h1 := P.zeta_nonneg i
    have h2 := P.xi_strictAnti.antitone (Fin.zero_le i)
    have h3 := P.xi_sub_zeta i
    have h4 := P.r_pos i
    rw [hsp] at h2
    exact ⟨h1, by omega⟩
  · intro hτ
    have h1 : (τ : ℤ) ∈ allRows (Jv (r + B)) := by rw [hJeq (r + B) le_rfl]; exact hτ
    obtain ⟨t, ht⟩ := (mem_allRows_nat _ _).mp h1
    exact ML.JL_ne t ht
  · intro hτ
    obtain ⟨t, ht⟩ := (mem_allCols_nat _ _).mp hτ
    exact ML.K0_ne t ht
  · intro a ha d' hd'
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have := (ML.mem_bot d' hd').1
      simp only [zero_mul, zero_add]
      rw [this, mem_allRows_nat]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h, -⟩)
        · exact h
        · omega
    · rcases Nat.lt_or_ge a (r + B) with hlt | hge
      · have := (ML.mem_mid a ha0 hlt d' hd').1
        rw [this, ← mem_allRows_nat, hJeq a ha]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h, -⟩)
          · exact h
          · omega
      · have haL : a = r + B := le_antisymm ha hge
        subst haL
        have := (ML.mem_top d' hd').1
        rw [this, ← mem_allRows_nat, hJeq _ le_rfl]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨rfl, h⟩
        · rintro (h | ⟨-, h⟩)
          · exact Or.inl h
          · exact Or.inr h
  · intro a ha d' hd'
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have := (ML.mem_bot d' hd').2
      simp only [zero_mul, zero_add]
      rw [this, ← mem_allCols_nat, hKeq 0 (Nat.zero_le _)]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨trivial, h⟩
      · rintro (h | ⟨-, h⟩)
        · exact Or.inl h
        · exact Or.inr h
    · rcases Nat.lt_or_ge a (r + B) with hlt | hge
      · have := (ML.mem_mid a ha0 hlt d' hd').2
        rw [this, ← mem_allCols_nat, hKeq a ha]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h, -⟩)
          · exact h
          · omega
      · have haL : a = r + B := le_antisymm ha hge
        subst haL
        have := (ML.mem_top d' hd').2
        rw [this, ← mem_allCols_nat, hKeq _ le_rfl]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h, -⟩)
          · exact h
          · omega
  · intro i d' hi hd1 hd2
    have := priv_iff ρ κ' hρinj hκinj (g := g) (u := u) (L := r + B) (B := B) (i := i) (d := d')
      (by omega) hd1 hd2 hper hsing
    rw [mem_image_xi_iff P ρ hρ, mem_image_xi_iff P ρ hρ, mem_image_zeta_iff P κ' hκ,
      mem_image_zeta_iff P κ' hκ]
    exact this

/-- **`PrivateSync`.**  A clock equation on a reader source makes the private records of band `c`
and band `c + B` agree. -/
theorem privateSync : PrivateSync := by
  intro S χ A B g u m j k L r hR hc n P v ρ κ' φ τ κ Jv Kv hSv hρ hκ ML hlit c hcB d hud hdg
  have hLB : B < L := by
    rcases hR.regime with ⟨h1, -⟩ | ⟨-, hj, hk, h1⟩
    · have := hR.A_two; have := hR.B_two; nlinarith
    · have := hR.B_two; nlinarith
  have hLr : L = r + B := by have := hR.range_eq; omega
  have H := reader_parent hR P v ρ κ' hSv hρ hκ ML hlit hLr
  have hsp : P.xi 0 = ((L * g + u : ℕ) : ℤ) := by
    rw [← hR.span_eq, hSv, span_translate, Profile.span_cells]
  have hug := hR.width_lt
  have hB2 := hR.B_two
  have hg : 0 < g := by have := hR.width_two; omega
  have hsing := reader_hsing hR P v ρ κ' hSv hρ hκ
  have hρinj : Function.Injective ρ := fun i i' h =>
    P.xi_strictAnti.injective (by rw [hρ, hρ, h])
  have hκinj : Function.Injective κ' := fun i i' h =>
    P.zeta_strictAnti.injective (by rw [hκ, hκ, h])
  subst hLr
  -- the marked component's height data
  have HJ : Heights (allRows (Jv 0)) (allCols (Kv 0)) (u : ℤ) := by
    let D : SkewJacobiNegative.BetaDiagram (κ + 1) :=
      ⟨fun t => ((Jv 0 t : ℕ) : ℤ), fun t => ((Kv 0 t : ℕ) : ℤ),
        fun a b hab => Nat.cast_lt.mpr (ML.J_anti 0 hab),
        fun a b hab => Nat.cast_lt.mpr (ML.K_anti 0 hab),
        fun t => Nat.cast_lt.mpr (ML.K_lt 0 t)⟩
    have hD : D.Connected := by
      refine ⟨by omega, fun i hi => ?_⟩
      have := ML.overlap 0 ⟨i.val, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.eta] at this
      exact Nat.cast_le.mpr this
    have h0 : D.col (Fin.last κ) = 0 := by
      show ((Kv 0 (Fin.last κ) : ℕ) : ℤ) = 0
      rw [ML.K_last]; rfl
    have := heights_of_connected D hD h0
    have e : D.row 0 = (u : ℤ) := by
      show ((Jv 0 0 : ℕ) : ℤ) = u
      rw [ML.J_zero]
    rw [e] at this
    exact this
  have HH := heights_profile P
  have hN : P.xi 0 ∈ univ.image P.xi := mem_image_of_mem _ (mem_univ _)
  have h0 : (0 : ℤ) ∈ univ.image P.zeta := by
    rw [← P.zeta_last]; exact mem_image_of_mem _ (mem_univ _)
  have hc' : ((univ.image P.zeta).erase 0).card = ((univ.image P.xi).erase (P.xi 0)).card := by
    rw [card_erase_of_mem h0, card_erase_of_mem hN, card_image_of_injective _
      P.zeta_strictAnti.injective, card_image_of_injective _ P.xi_strictAnti.injective]
  -- the height at `r g + u + 1` is one
  have hδ : cnt (univ.image P.xi) (((r * g + u : ℕ) : ℤ) + 1) =
      cnt (univ.image P.zeta) (((r * g + u : ℕ) : ℤ) + 1) + 1 := by
    have h1 := hsing r (by omega)
    rw [cnt_image_eq P.xi P.xi_strictAnti.injective, cnt_image_eq P.zeta P.zeta_strictAnti.injective]
    have e1 : (univ.filter fun i => ((r * g + u : ℕ) : ℤ) + 1 ≤ P.xi i) =
        univ.filter fun i => ¬ ρ i ≤ u + r * g := by
      refine filter_congr fun i _ => ?_
      rw [hρ i]
      constructor
      · intro h; push_cast at h; omega
      · intro h; push_cast; omega
    have e2 : (univ.filter fun i => ((r * g + u : ℕ) : ℤ) + 1 ≤ P.zeta i) =
        univ.filter fun i => ¬ κ' i ≤ u + r * g := by
      refine filter_congr fun i _ => ?_
      rw [hκ i]
      constructor
      · intro h; push_cast at h; omega
      · intro h; push_cast; omega
    rw [e1, e2]
    have c1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1))))
      (fun i => ρ i ≤ u + r * g)
    have c2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1))))
      (fun i => κ' i ≤ u + r * g)
    unfold hgtN at h1
    omega
  -- the clock equation on the normalized function
  have hnorm := ClockEquation.normalized_profile P v hSv (Nat.mul_pos (by omega) hg) hc
  have hclk : fracDer (Response.clockDer (B * g) (((r * g : ℕ) : ℤ) : ℚ))
        (srcF (desc ((univ.image P.xi).erase (P.xi 0)) rfl)
          (desc ((univ.image P.zeta).erase 0) hc') (P.xi 0)) = 0 ∨
      fracDer (Response.clockDer (B * g) (-(((r * g : ℕ) : ℤ) : ℚ)))
        (srcF (desc ((univ.image P.xi).erase (P.xi 0)) rfl)
          (desc ((univ.image P.zeta).erase 0) hc') (P.xi 0)) = 0 ∨
      fracDer (Response.hallDer (B * g))
        (srcF (desc ((univ.image P.xi).erase (P.xi 0)) rfl)
          (desc ((univ.image P.zeta).erase 0) hc') (P.xi 0)) = 0 := by
    rw [srcF_desc_eq P hc', Int.cast_natCast]
    exact hnorm
  have hunits := units_eq hsp H HH HJ hδ hN h0 hc' hclk
  obtain ⟨core1, core2⟩ := core_eq H
  set A' := rowsEg (univ.image P.xi) ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ) with hA'
  set C' := colsE (univ.image P.zeta) ((r * g + u : ℕ) : ℤ) with hC'
  set F' := rowsF (univ.image P.xi) ((B * g : ℕ) : ℤ) with hF'
  set Cf' := colsFg (univ.image P.zeta) ((B * g : ℕ) : ℤ) (τ : ℤ) with hCf'
  have hA : A' = F' := by
    calc A' = (A' \ C') ∪ (A' ∩ C') := (sdiff_union_inter A' C').symm
      _ = (F' \ Cf') ∪ (F' ∩ Cf') := by rw [← core1, hunits]
      _ = F' := sdiff_union_inter F' Cf'
  have hC : C' = Cf' := by
    calc C' = (C' \ A') ∪ (A' ∩ C') := by rw [inter_comm]; exact (sdiff_union_inter C' A').symm
      _ = (Cf' \ F') ∪ (F' ∩ Cf') := by rw [← core2, hunits]
      _ = Cf' := by rw [inter_comm]; exact sdiff_union_inter Cf' F'
  have hcr : c < r := by omega
  obtain ⟨a1, a2, a3, a4⟩ := private_pos H hcr hud hdg
  have hr1 : (((c * g + d : ℕ) : ℤ) ∈ univ.image P.xi) ↔
      ((((c + B) * g + d : ℕ) : ℤ) ∈ univ.image P.xi) := by
    refine a1.symm.trans (Iff.trans ?_ a3)
    exact Iff.of_eq (congrArg (fun T => ((c * g + d : ℕ) : ℤ) ∈ T) hA)
  have hc1 : (((c * g + d : ℕ) : ℤ) ∈ univ.image P.zeta) ↔
      ((((c + B) * g + d : ℕ) : ℤ) ∈ univ.image P.zeta) := by
    refine a2.symm.trans (Iff.trans ?_ a4)
    exact Iff.of_eq (congrArg (fun T => ((c * g + d : ℕ) : ℤ) ∈ T) hC)
  rw [mem_image_xi_iff P ρ hρ, mem_image_xi_iff P ρ hρ] at hr1
  rw [mem_image_zeta_iff P κ' hκ, mem_image_zeta_iff P κ' hκ] at hc1
  exact ⟨hr1, hc1⟩

/-- **`ClockSynchronization`.**  Under the reader data, any of the three clock equations makes the
boundary words of the source invariant under the shift by `B g` on the interior. -/
theorem clockSynchronization : ClockSynchronization :=
  clockSynchronization_of_private privateSync

end SkewRibbonPeriod
