-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamFloor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamFloor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamFloor.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SeamClass

/-!
# `eq:empty-floor`: the top band and its cancellation

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`, `eq:empty-floor`): "The complete top component is
`Top_g Q_S = (∏ κ(B_i)) Q_{R_S}(h_g, h_{2g}, …)` … Cancel it in `eq:empty-floor`.  This gives an
actual ribbon equality `R_F ∼ R_H`."

* `samples_top`: for a connected `S` with flat bands sampling to `R`, the top band of `s_S` is a
  nonzero polynomial in the variables off the multiples of `g` times `± s_R(h_g, h_{2g}, …)`, and
  nothing lies above it.
* `samples_schur_eq`: Schur-equal diagrams with flat bands sample to Schur-equal diagrams.

**Differs from the paper's route.**  The paper cancels the common band product, read off the
original whole equality as `κ(E)^{μB} = κ(U)^{μA}`.  Here the two band products are only known to be
nonzero and to involve the variables off the multiples of `g` alone, and separation of variables
(`eq_C_mul_of_mul_eq`) leaves the sampled functions proportional, hence equal.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewJacobiNegative Finset MvPolynomial

variable {S R : Diagram} {g : ℕ}

/-- The block key of a label. -/
def blockKey (g : ℕ) (x : ℤ) : (WithBot ℤ)ᵒᵈ := OrderDual.toDual (bandKey g x)

theorem profile_schur_ne_zero {n : ℕ} (P : Profile n) : P.schur ≠ 0 := by
  have h := (SkewGluing.betaDet_extremal P.xi_strictAnti P.zeta_strictAnti
    (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega)).1
  intro h0
  rw [← SkewGluing.Profile.schur_eq_betaDet, h0] at h
  simp at h

/-- Every block of a band key `b ≠ ⊥` is a nonzero polynomial off the multiples of `g`. -/
theorem band_block {s : ℕ} (hS : IsConnectedSkew S) (hg : 0 < g) (hF : GridFlat S g)
    (hs : (cellProfile S).1 + 1 = s) (X Y : Fin s → ℤ)
    (hX : univ.image X = rowsS S) (hY : univ.image Y = colsS S)
    (hXi : Function.Injective X) (hYi : Function.Injective Y)
    (τ : Equiv.Perm (Fin s)) (hτ : ∀ i, bandKey g (Y (τ i)) = bandKey g (X i))
    {i₀ : Fin s} {b : ℤ} (hb : bandKey g (X i₀) = (b : WithBot ℤ)) :
    ((boardMat X (Y ∘ τ)).toSquareBlock (fun i => blockKey g (X i)) (blockKey g (X i₀))).det ∈
        supported ℚ (offGrid g) ∧
      ((boardMat X (Y ∘ τ)).toSquareBlock (fun i => blockKey g (X i))
        (blockKey g (X i₀))).det ≠ 0 := by
  classical
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hkey : ∀ x, blockKey g x = blockKey g (X i₀) ↔ bandKey g x = (b : WithBot ℤ) := by
    intro x; unfold blockKey; rw [← hb]; exact OrderDual.toDual.injective.eq_iff
  have hτ' : ∀ i, blockKey g (Y (τ i)) = blockKey g (X i) := fun i => by
    unfold blockKey; rw [hτ]
  constructor
  · refine det_mem_subalgebra _ fun i j => ?_
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, boardMat, Function.comp_apply]
    have hi := (bandKey_eq_coe_iff hg _ b).1 ((hkey _).1 i.2)
    have hj := (bandKey_eq_coe_iff hg _ b).1 ((hkey _).1 ((hτ' j.1).trans j.2))
    refine complete_mem_supported fun hpos => ?_
    change ¬ g ∣ (X i.1 - Y (τ j.1)).toNat
    intro hdv
    have h1 : 0 < (X i.1 - Y (τ j.1)).toNat := by omega
    have h2 : ((X i.1 - Y (τ j.1)).toNat : ℤ) < g := by omega
    have := Nat.le_of_dvd h1 hdv
    omega
  · set e := (Fintype.equivFin {i // blockKey g (X i) = blockKey g (X i₀)}).symm
    rw [det_block_reindex X (Y ∘ τ) _ _ e]
    have hinjX : Function.Injective fun k => X (e k).1 :=
      hXi.comp (Subtype.val_injective.comp e.injective)
    have hinjY : Function.Injective fun k => (Y ∘ τ) (e k).1 :=
      hYi.comp (τ.injective.comp (Subtype.val_injective.comp e.injective))
    refine boardDet_ne_zero_of_count _ _ hinjX hinjY fun t => ?_
    rw [card_filter_eq_image hinjX (· ≤ t), card_filter_eq_image hinjY (· ≤ t),
      image_block X (blockKey g) _ e]
    have hY' := image_block' X Y (blockKey g) _ τ hτ' e
    simp only [Function.comp_apply] at hY' ⊢
    rw [hY', filter_filter, filter_filter, hX, hY]
    have e1 : (rowsS S).filter (fun x => blockKey g x = blockKey g (X i₀) ∧ x ≤ t) =
        (rowsS S).filter (fun x => bandKey g x = (b : WithBot ℤ) ∧ x ≤ t) :=
      filter_congr fun x _ => by rw [hkey]
    have e2 : (colsS S).filter (fun x => blockKey g x = blockKey g (X i₀) ∧ x ≤ t) =
        (colsS S).filter (fun x => bandKey g x = (b : WithBot ℤ) ∧ x ≤ t) :=
      filter_congr fun x _ => by rw [hkey]
    rw [e1, e2]
    have hmem : X i₀ ∈ rowsS S := by rw [← hX]; exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨hb0, hbN⟩ := band_nonempty_lt hS hg hF (Or.inl hmem) hb
    exact band_dom hS hg hF hb0 hbN t

/-- The residue-zero block is `± s_R(h_g, h_{2g}, …)`. -/
theorem bot_block {s : ℕ} (hS : IsConnectedSkew S) (hg : 0 < g) (h : Samples S R g)
    (X Y : Fin s → ℤ) (hX : univ.image X = rowsS S) (hY : univ.image Y = colsS S)
    (hXi : Function.Injective X) (hYi : Function.Injective Y)
    (τ : Equiv.Perm (Fin s)) (hτ : ∀ i, bandKey g (Y (τ i)) = bandKey g (X i)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((boardMat X (Y ∘ τ)).toSquareBlock (fun i => blockKey g (X i))
        (OrderDual.toDual ⊥)).det = (ε : CompleteRing) * rename (scaleG g hg) (cellSchur R) := by
  classical
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hgi : Function.Injective ((g : ℤ) * ·) := fun a b hab => mul_left_cancel₀ hg'.ne' hab
  have hkey : ∀ x, blockKey g x = OrderDual.toDual ⊥ ↔ x % (g : ℤ) = 0 := by
    intro x; unfold blockKey
    rw [OrderDual.toDual.injective.eq_iff, bandKey_eq_bot_iff]
  have hτ' : ∀ i, blockKey g (Y (τ i)) = blockKey g (X i) := fun i => by
    unfold blockKey; rw [hτ]
  set P := (cellProfile R).2
  have hcard : Fintype.card {i // blockKey g (X i) = OrderDual.toDual ⊥} = (cellProfile R).1 + 1 := by
    rw [Fintype.card_subtype, card_filter_eq_image hXi (fun x => blockKey g x = OrderDual.toDual ⊥),
      hX]
    rw [filter_congr (fun x _ => hkey x), rows_bot_image hS hg h, card_image_of_injective _ hgi,
      card_image_of_injective _ P.xi_strictAnti.injective, card_univ, Fintype.card_fin]
  set e := (Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin]) :
    Fin ((cellProfile R).1 + 1) ≃ {i // blockKey g (X i) = OrderDual.toDual ⊥})
  rw [det_block_reindex X (Y ∘ τ) _ _ e]
  set X' : Fin ((cellProfile R).1 + 1) → ℤ := fun k => X (e k).1
  set Y' : Fin ((cellProfile R).1 + 1) → ℤ := fun k => (Y ∘ τ) (e k).1
  have hX0 : ∀ k, (g : ℤ) ∣ X' k := fun k => Int.dvd_of_emod_eq_zero ((hkey _).1 (e k).2)
  have hY0 : ∀ k, (g : ℤ) ∣ Y' k := fun k =>
    Int.dvd_of_emod_eq_zero ((hkey _).1 ((hτ' _).trans (e k).2))
  set U := fun k => X' k / g
  set V := fun k => Y' k / g
  have hXU : X' = fun k => (g : ℤ) * U k := funext fun k => (Int.mul_ediv_cancel' (hX0 k)).symm
  have hYV : Y' = fun k => (g : ℤ) * V k := funext fun k => (Int.mul_ediv_cancel' (hY0 k)).symm
  have hinjX : Function.Injective X' := hXi.comp (Subtype.val_injective.comp e.injective)
  have hinjY : Function.Injective Y' :=
    hYi.comp (τ.injective.comp (Subtype.val_injective.comp e.injective))
  have hU : Function.Injective U := fun a b hab => hinjX (by rw [hXU]; simp only; rw [hab])
  have hV : Function.Injective V := fun a b hab => hinjY (by rw [hYV]; simp only; rw [hab])
  have himX : univ.image X' = (univ.image U).image ((g : ℤ) * ·) := by
    rw [hXU, image_image]; rfl
  have himY : univ.image Y' = (univ.image V).image ((g : ℤ) * ·) := by
    rw [hYV, image_image]; rfl
  have hU' : univ.image U = rowsS R := by
    apply image_injective hgi
    rw [← himX, ← rows_bot_image hS hg h, image_block X (blockKey g) _ e, hX]
    exact filter_congr fun x _ => hkey x
  have hV' : univ.image V = colsS R := by
    apply image_injective hgi
    rw [← himY, ← cols_bot_image hS hg h]
    have := image_block' X Y (blockKey g) _ τ hτ' e
    change univ.image (fun k => Y (τ (e k).1)) = _
    rw [this, hY]
    exact filter_congr fun x _ => hkey x
  obtain ⟨ε, hε, hd⟩ := boardDet_eq_of_image hU P.xi_strictAnti.injective hV
    P.zeta_strictAnti.injective hU' hV'
  refine ⟨ε, hε, ?_⟩
  change boardDet X' Y' = _
  rw [hXU, hYV, boardDet_scale hg, hd, boardDet_profile, ← cellSchur_of_isConnectedSkew h.conn,
    map_mul, map_intCast]

/-- **`eq:empty-floor`.**  The top band of a diagram with flat bands, sampling to `R`. -/
theorem samples_top (hS : IsConnectedSkew S) (hg : 0 < g) (hF : GridFlat S g)
    (h : Samples S R g) :
    ∃ (W : ℤ) (Pg : CompleteRing) (ε : ℤ), Pg ∈ supported ℚ (offGrid g) ∧ Pg ≠ 0 ∧
      (ε = 1 ∨ ε = -1) ∧
      weightedHomogeneousComponent (bandW g) W (cellSchur S) =
        Pg * ((ε : CompleteRing) * rename (scaleG g hg) (cellSchur R)) ∧
      ∀ m, W < m → weightedHomogeneousComponent (bandW g) m (cellSchur S) = 0 := by
  classical
  set P := (cellProfile S).2
  have hsch : cellSchur S = boardDet P.xi P.zeta := by
    rw [cellSchur_of_isConnectedSkew hS, boardDet_profile]
  have hXi := P.xi_strictAnti.injective
  have hYi := P.zeta_strictAnti.injective
  have hcount : ∀ a, (univ.filter fun i => bandKey g (P.xi i) = a).card =
      (univ.filter fun j => bandKey g (P.zeta j) = a).card := by
    intro a
    rw [card_filter_eq_image hXi (fun x => bandKey g x = a),
      card_filter_eq_image hYi (fun x => bandKey g x = a)]
    induction a using WithBot.recBotCoe with
    | bot =>
      rw [filter_congr (fun x _ => bandKey_eq_bot_iff (g := g) x),
        filter_congr (fun x _ => bandKey_eq_bot_iff (g := g) x)]
      exact bot_eq hS hg h
    | coe b => exact band_eq hS hg hF b
  obtain ⟨τ, hτ, htop⟩ := bandTop_boardDet_bands hg P.xi P.zeta hcount
  set T := univ.image (fun i => blockKey g (P.xi i))
  have hbot : OrderDual.toDual (⊥ : WithBot ℤ) ∈ T := by
    refine mem_image.mpr ⟨0, mem_univ _, ?_⟩
    unfold blockKey
    rw [OrderDual.toDual.injective.eq_iff, bandKey_eq_bot_iff]
    have : P.xi 0 = span S := (span_eq_xi_zero hS).symm
    rw [this]
    obtain ⟨m, hm⟩ := hF.2.1
    rw [hm]; push_cast; simp
  set f := fun a => ((boardMat P.xi (P.zeta ∘ τ)).toSquareBlock
    (fun i => blockKey g (P.xi i)) a).det
  have hprod : ∏ a ∈ univ.image (fun i => OrderDual.toDual (bandKey g (P.xi i))),
      ((boardMat P.xi (P.zeta ∘ τ)).toSquareBlock
        (fun i => OrderDual.toDual (bandKey g (P.xi i))) a).det = f (OrderDual.toDual ⊥) *
          ∏ a ∈ T.erase (OrderDual.toDual ⊥), f a :=
    (mul_prod_erase T f hbot).symm
  obtain ⟨ε, hε, hfb⟩ := bot_block hS hg h P.xi P.zeta rfl rfl hXi hYi τ hτ
  have hrest : ∀ a ∈ T.erase (OrderDual.toDual ⊥), f a ∈ supported ℚ (offGrid g) ∧ f a ≠ 0 := by
    intro a ha
    obtain ⟨hne, haT⟩ := mem_erase.mp ha
    obtain ⟨i₀, -, rfl⟩ := mem_image.mp haT
    have : bandKey g (P.xi i₀) ≠ ⊥ := fun h0 => hne (by unfold blockKey; rw [h0])
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp this
    exact band_block hS hg hF rfl P.xi P.zeta rfl rfl hXi hYi τ hτ hb.symm
  refine ⟨bandTopDeg g P.xi P.zeta, ∏ a ∈ T.erase (OrderDual.toDual ⊥), f a,
    (Equiv.Perm.sign τ : ℤ) * ε, Subalgebra.prod_mem _ fun a ha => (hrest a ha).1,
    prod_ne_zero_iff.mpr fun a ha => (hrest a ha).2, ?_, ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;>
      rcases hε with rfl | rfl <;> simp [h1]
  · rw [hsch, htop]
    change (Equiv.Perm.sign τ : CompleteRing) * ∏ a ∈ T, f a = _
    rw [← mul_prod_erase T f hbot]
    change _ * (((boardMat P.xi (P.zeta ∘ τ)).toSquareBlock (fun i => blockKey g (P.xi i))
      (OrderDual.toDual ⊥)).det * _) = _
    rw [hfb]
    push_cast
    ring
  · intro m hm
    rw [hsch]
    exact bandAbove_boardDet hg _ _ hm

/-- **The cancellation of `eq:empty-floor`.**  Schur-equal diagrams with flat bands sample to
Schur-equal diagrams. -/
theorem samples_schur_eq {S' R' : Diagram} (hS : IsConnectedSkew S) (hS' : IsConnectedSkew S')
    (hg : 0 < g) (hF : GridFlat S g) (hF' : GridFlat S' g) (h : Samples S R g)
    (h' : Samples S' R' g) (hs : cellSchur S = cellSchur S') : cellSchur R = cellSchur R' := by
  obtain ⟨W, Pg, ε, hP, hP0, hε, hW, habove⟩ := samples_top hS hg hF h
  obtain ⟨W', Pg', ε', hP', hP0', hε', hW', habove'⟩ := samples_top hS' hg hF' h'
  have hren : ∀ {Q : Diagram}, IsConnectedSkew Q → ∀ {e : ℤ}, (e = 1 ∨ e = -1) →
      (e : CompleteRing) * rename (scaleG g hg) (cellSchur Q) ≠ 0 := by
    intro Q hQ e he
    refine mul_ne_zero (by rcases he with rfl | rfl <;> simp) ?_
    intro h0
    rw [← map_zero (rename (scaleG g hg) : CompleteRing →ₐ[ℚ] CompleteRing)] at h0
    have := rename_injective _ (scaleG_injective hg) h0
    rw [cellSchur_of_isConnectedSkew hQ] at this
    exact profile_schur_ne_zero _ this
  have hnz : weightedHomogeneousComponent (bandW g) W (cellSchur S) ≠ 0 := by
    rw [hW]; exact mul_ne_zero hP0 (hren h.conn hε)
  have hnz' : weightedHomogeneousComponent (bandW g) W' (cellSchur S') ≠ 0 := by
    rw [hW']; exact mul_ne_zero hP0' (hren h'.conn hε')
  have hWW : W = W' := by
    rcases lt_trichotomy W W' with hl | he | hl
    · exact absurd (by rw [← hs]; exact habove W' hl) hnz'
    · exact he
    · exact absurd (by rw [hs]; exact habove' W hl) hnz
  subst hWW
  rw [hs, hW'] at hW
  have hQ : ∀ {Q : Diagram} {e : ℤ}, (e : CompleteRing) * rename (scaleG g hg) (cellSchur Q) ∈
      supported ℚ (offGrid g)ᶜ := fun {Q e} =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (rename_scaleG_mem hg _)
  obtain ⟨c, hc, hcq⟩ := eq_C_mul_of_mul_eq hP' hP hQ hQ hP0' hP0 hW
  -- `ε' r' = c ε r` with `r = rename s_R`
  have hu : ∀ {e : ℤ}, (e = 1 ∨ e = -1) → (e : CompleteRing) * e = 1 := by
    intro e he; rcases he with rfl | rfl <;> simp
  have key : rename (scaleG g hg) (cellSchur R') =
      rename (scaleG g hg) (C ((ε' : ℚ) * c * ε) * cellSchur R) := by
    rw [map_mul, rename_C]
    calc rename (scaleG g hg) (cellSchur R')
        = (ε' : CompleteRing) * ε' * rename (scaleG g hg) (cellSchur R') := by rw [hu hε', one_mul]
      _ = (ε' : CompleteRing) * (C c * ((ε : CompleteRing) * rename (scaleG g hg) (cellSchur R))) := by
          rw [mul_assoc, hcq]
      _ = _ := by rw [C_mul, C_mul]; simp only [map_intCast]; ring
  have hR := rename_injective _ (scaleG_injective hg) key
  rw [cellSchur_of_isConnectedSkew h'.conn, cellSchur_of_isConnectedSkew h.conn] at hR
  rw [cellSchur_of_isConnectedSkew h.conn, cellSchur_of_isConnectedSkew h'.conn]
  exact (schur_eq_of_eq_C_mul hR).symm

end SkewRibbonPeriod
