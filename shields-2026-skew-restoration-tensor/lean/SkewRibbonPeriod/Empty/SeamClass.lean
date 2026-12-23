-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamClass.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamClass.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamClass.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SeamWords
import SkewRibbonPeriod.Empty.SeamTop
import SkewGluing.Decoder.Words

/-!
# The top band of a diagram with flat bands

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`, `eq:empty-floor`): "The complete top component is
`Top_g Q_S = (∏ κ(B_i)) Q_{R_S}(h_g, h_{2g}, …)`, where `R_S` is the actual ribbon recording the
selected seams."

`Samples S R g` says that `R` is `S` read at the multiples of `g`: `N_S = g N_R` and the two
boundary words of `S` at `g k` are those of `R` at `k`.  Then the residue-zero labels of `S` are
`g` times the labels of `R` (`samples_xi_iff`, `samples_zeta_iff`).  For `S` with flat bands
(`GridFlat`), the top band of `s_S` is a nonzero polynomial in the variables off the multiples
of `g` times `s_R(h_g, h_{2g}, …)`, and nothing lies above it (`samples_top`).  Two Schur-equal
diagrams with flat bands sample to Schur-equal diagrams (`samples_schur_eq`): this is the
cancellation of `eq:empty-floor`, done by separating the two sets of variables, so no equality of
the band products is needed.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewJacobiNegative Finset MvPolynomial

/-- `R` is `S` read at the multiples of `g`. -/
structure Samples (S R : Diagram) (g : ℕ) : Prop where
  conn : IsConnectedSkew R
  span_eq : span S = g * span R
  wordA_eq : ∀ k : ℕ, 1 ≤ k → k < span R → wordA S ((g * k : ℕ) : ℤ) = wordA R k
  wordB_eq : ∀ k : ℕ, 1 ≤ k → k < span R → wordB S ((g * k : ℕ) : ℤ) = wordB R k

variable {S R : Diagram} {g : ℕ}

theorem samples_xi_iff (hS : IsConnectedSkew S) (h : Samples S R g) (hg : 0 < g) (x : ℤ) :
    (g : ℤ) * x ∈ univ.image (cellProfile S).2.xi ↔ x ∈ univ.image (cellProfile R).2.xi := by
  rw [mem_xi_iff_word hS, mem_xi_iff_word h.conn]
  have hN : (span S : ℤ) = g * span R := by rw [h.span_eq]; push_cast; ring
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  constructor
  · rintro (h1 | ⟨h1, h2, h3⟩)
    · left; rw [hN] at h1; exact mul_left_cancel₀ hg'.ne' h1
    · right
      have hx : 1 ≤ x := by
        by_contra hc; push Not at hc; nlinarith
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat, by omega⟩
      have hk : k < span R := by
        have : (g : ℤ) * k < g * span R := by rw [← hN]; exact h2
        exact_mod_cast lt_of_mul_lt_mul_left this hg'.le
      refine ⟨hx, by exact_mod_cast hk, ?_⟩
      rw [← h.wordB_eq k (by exact_mod_cast hx) hk]
      push_cast; exact h3
  · rintro (h1 | ⟨h1, h2, h3⟩)
    · left; rw [hN, h1]
    · right
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat, by omega⟩
      have hk : k < span R := by exact_mod_cast h2
      refine ⟨by nlinarith, by rw [hN]; exact mul_lt_mul_of_pos_left h2 hg', ?_⟩
      have := h.wordB_eq k (by exact_mod_cast h1) hk
      push_cast at this; rw [this]; exact h3

theorem samples_zeta_iff (hS : IsConnectedSkew S) (h : Samples S R g) (hg : 0 < g) (y : ℤ) :
    (g : ℤ) * y ∈ univ.image (cellProfile S).2.zeta ↔ y ∈ univ.image (cellProfile R).2.zeta := by
  rw [mem_zeta_iff_word hS, mem_zeta_iff_word h.conn]
  have hN : (span S : ℤ) = g * span R := by rw [h.span_eq]; push_cast; ring
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  constructor
  · rintro (h1 | ⟨h1, h2, h3⟩)
    · left; rcases mul_eq_zero.mp h1 with h | h
      · omega
      · exact h
    · right
      have hx : 1 ≤ y := by
        by_contra hc; push Not at hc; nlinarith
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat, by omega⟩
      have hk : k < span R := by
        have : (g : ℤ) * k < g * span R := by rw [← hN]; exact h2
        exact_mod_cast lt_of_mul_lt_mul_left this hg'.le
      refine ⟨hx, by exact_mod_cast hk, ?_⟩
      rw [← h.wordA_eq k (by exact_mod_cast hx) hk]
      push_cast; exact h3
  · rintro (h1 | ⟨h1, h2, h3⟩)
    · left; rw [h1, mul_zero]
    · right
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat, by omega⟩
      have hk : k < span R := by exact_mod_cast h2
      refine ⟨by nlinarith, by rw [hN]; exact mul_lt_mul_of_pos_left h2 hg', ?_⟩
      have := h.wordA_eq k (by exact_mod_cast h1) hk
      push_cast at this; rw [this]; exact h3

/-! ### Boards up to relabeling -/

/-- Two injective listings of one finite set differ by a permutation. -/
theorem exists_perm_of_image_eq {m : ℕ} {X X' : Fin m → ℤ} (hX : Function.Injective X)
    (hX' : Function.Injective X') (h : univ.image X = univ.image X') :
    ∃ π : Equiv.Perm (Fin m), X ∘ π = X' := by
  have hmem : ∀ k, ∃ i, X i = X' k := fun k => by
    have : X' k ∈ univ.image X := by rw [h]; exact mem_image_of_mem _ (mem_univ _)
    simpa using this
  choose f hf using hmem
  have hinj : Function.Injective f := fun a b hab => hX' (by rw [← hf a, ← hf b, hab])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), funext fun k => hf k⟩

theorem sign_mul_self {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : ℤ) : CompleteRing) * ((Equiv.Perm.sign σ : ℤ) : CompleteRing) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **Boards with the same label sets agree up to sign.** -/
theorem boardDet_eq_of_image {m : ℕ} {X X' Y Y' : Fin m → ℤ} (hX : Function.Injective X)
    (hX' : Function.Injective X') (hY : Function.Injective Y) (hY' : Function.Injective Y')
    (h1 : univ.image X = univ.image X') (h2 : univ.image Y = univ.image Y') :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ boardDet X Y = (ε : CompleteRing) * boardDet X' Y' := by
  obtain ⟨π, rfl⟩ := exists_perm_of_image_eq hX hX' h1
  obtain ⟨π', rfl⟩ := exists_perm_of_image_eq hY hY' h2
  refine ⟨(Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π' : ℤ), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign π') with h' | h' <;> simp [h, h']
  · rw [boardDet_col_perm, boardDet_row_perm]
    push_cast
    calc boardDet X Y = ((Equiv.Perm.sign π : ℤ) : CompleteRing) * (Equiv.Perm.sign π : ℤ) *
          (((Equiv.Perm.sign π' : ℤ) : CompleteRing) * (Equiv.Perm.sign π' : ℤ)) *
            boardDet X Y := by rw [sign_mul_self, sign_mul_self, one_mul, one_mul]
      _ = _ := by ring

/-- A square block of a board, reindexed to `Fin`. -/
theorem det_block_reindex {s m : ℕ} (X Y : Fin s → ℤ) (b : Fin s → (WithBot ℤ)ᵒᵈ)
    (a : (WithBot ℤ)ᵒᵈ) (e : Fin m ≃ {i // b i = a}) :
    ((boardMat X Y).toSquareBlock b a).det =
      boardDet (fun k => X (e k).1) (fun k => Y (e k).1) := by
  rw [← Matrix.det_submatrix_equiv_self e]
  rfl

/-! ### Heights and label counts -/

theorem card_filter_le_split (T : Finset ℤ) {a t : ℤ} (hat : a ≤ t) :
    ((T.filter (· ≤ t)).card : ℤ) =
      (T.filter (· ≤ a)).card + (T.filter fun x => a < x ∧ x ≤ t).card := by
  have : T.filter (· ≤ t) = T.filter (· ≤ a) ∪ T.filter fun x => a < x ∧ x ≤ t := by
    ext x; simp only [mem_filter, mem_union]; constructor
    · rintro ⟨h1, h2⟩; by_cases h : x ≤ a
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, by omega⟩
  rw [this, card_union_of_disjoint]
  · push_cast; ring
  · rw [disjoint_left]; intro x h1 h2; simp only [mem_filter] at h1 h2; omega

/-- The height difference counts the labels in between. -/
theorem height_sub_eq (X Y : Finset ℤ) {a t : ℤ} (hat : a ≤ t) :
    height X Y t - height X Y a =
      ((Y.filter fun y => a < y ∧ y ≤ t).card : ℤ) - (X.filter fun x => a < x ∧ x ≤ t).card := by
  unfold height
  rw [card_filter_le_split X hat, card_filter_le_split Y hat]
  ring

theorem bandKey_eq_bot_iff {g : ℕ} (x : ℤ) : bandKey g x = ⊥ ↔ x % (g : ℤ) = 0 := by
  unfold bandKey; split_ifs with h <;> simp [h]

theorem bandKey_eq_coe_iff {g : ℕ} (hg : 0 < g) (x b : ℤ) :
    bandKey g x = (b : WithBot ℤ) ↔ (g : ℤ) * b < x ∧ x < g * b + g := by
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  unfold bandKey
  have hx := Int.emod_add_mul_ediv x g
  have hx0 := Int.emod_nonneg x hg'.ne'
  have hxg := Int.emod_lt_of_pos x hg'
  split_ifs with h
  · simp only [WithBot.bot_ne_coe, false_iff]
    intro ⟨h1, h2⟩
    have : x = g * (x / g) := by omega
    have a : b < x / g := by nlinarith
    have c : x / g < b + 1 := by nlinarith
    omega
  · rw [WithBot.coe_inj]
    constructor
    · rintro rfl
      have : 0 < x % (g : ℤ) := lt_of_le_of_ne hx0 (Ne.symm h)
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have a : b ≤ x / g := by
        by_contra hc; push Not at hc
        have : x / g + 1 ≤ b := by omega
        nlinarith
      have c : x / g ≤ b := by
        by_contra hc; push Not at hc
        nlinarith
      omega

/-! ### Counting labels of a block -/

theorem card_filter_eq_image {m : ℕ} {f : Fin m → ℤ} (hf : Function.Injective f) (p : ℤ → Prop)
    [DecidablePred p] : (univ.filter fun k => p (f k)).card = ((univ.image f).filter p).card := by
  rw [filter_image, card_image_of_injective _ hf]

theorem image_block {β : Type*} [DecidableEq β] {s m : ℕ} (X : Fin s → ℤ) (κ : ℤ → β) (a : β)
    (e : Fin m ≃ {i // κ (X i) = a}) :
    univ.image (fun k => X (e k).1) = (univ.image X).filter (fun x => κ x = a) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨⟨_, rfl⟩, (e k).2⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    exact ⟨e.symm ⟨i, hi⟩, by simp⟩

theorem image_block' {β : Type*} [DecidableEq β] {s m : ℕ} (X Y : Fin s → ℤ) (κ : ℤ → β) (a : β)
    (τ : Equiv.Perm (Fin s)) (hτ : ∀ i, κ (Y (τ i)) = κ (X i))
    (e : Fin m ≃ {i // κ (X i) = a}) :
    univ.image (fun k => Y (τ (e k).1)) = (univ.image Y).filter (fun y => κ y = a) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨⟨_, rfl⟩, by rw [hτ]; exact (e k).2⟩
  · rintro ⟨⟨j, rfl⟩, hj⟩
    have hi : κ (X (τ.symm j)) = a := by rw [← hτ, Equiv.apply_symm_apply]; exact hj
    exact ⟨e.symm ⟨τ.symm j, hi⟩, by simp⟩

/-! ### The labels of a diagram with flat bands -/

section Flat

variable (hS : IsConnectedSkew S)

/-- The row labels of `S`. -/
noncomputable abbrev rowsS (S : Diagram) : Finset ℤ := univ.image (cellProfile S).2.xi

/-- The column labels of `S`. -/
noncomputable abbrev colsS (S : Diagram) : Finset ℤ := univ.image (cellProfile S).2.zeta

include hS in
theorem rowsS_range {x : ℤ} (hx : x ∈ rowsS S) : 1 ≤ x ∧ x ≤ span S := by
  rcases (mem_xi_iff_word hS x).1 hx with h | ⟨h1, h2, -⟩
  · have : (1 : ℤ) ≤ span S := span_pos hS
    omega
  · omega

include hS in
theorem colsS_range {y : ℤ} (hy : y ∈ colsS S) : 0 ≤ y ∧ y < span S := by
  rcases (mem_zeta_iff_word hS y).1 hy with h | ⟨h1, h2, -⟩
  · have : (1 : ℤ) ≤ span S := span_pos hS
    omega
  · omega

include hS in
theorem height_labels_at {t : ℤ} (h0 : 0 ≤ t) (ht : t < span S) :
    height (rowsS S) (colsS S) t = SkewGluing.height S (minContent S + t) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k := ⟨t.toNat, by omega⟩
  exact (height_eq_labels hS (by exact_mod_cast ht)).symm

include hS in
theorem band_nonempty_lt {g : ℕ} (hg : 0 < g) (hF : GridFlat S g) {x b : ℤ}
    (hx : x ∈ rowsS S ∨ x ∈ colsS S) (hk : bandKey g x = (b : WithBot ℤ)) :
    0 ≤ b ∧ g * b + g ≤ span S := by
  rw [bandKey_eq_coe_iff hg] at hk
  have hr : 0 ≤ x ∧ x ≤ span S := by
    rcases hx with h | h
    · have := rowsS_range hS h; omega
    · have := colsS_range hS h; omega
  obtain ⟨m, hm⟩ := hF.2.1
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hmz : (span S : ℤ) = g * m := by exact_mod_cast hm
  refine ⟨?_, ?_⟩
  · by_contra hc; push Not at hc
    have : (g : ℤ) * b + g ≤ 0 := by nlinarith
    omega
  · have : b < m := by
      by_contra hc; push Not at hc
      have : (g : ℤ) * m ≤ g * b := mul_le_mul_of_nonneg_left hc hg'.le
      omega
    rw [hmz]; nlinarith

include hS in
/-- The height difference across part of a band, in labels. -/
theorem flat_counts {g : ℕ} (hF : GridFlat S g) (bn L : ℕ) (hL : L = bn * g) (u : ℤ)
    (hu1 : (L : ℤ) < u) (hu2 : u ≤ L + g - 1) (hN : L + g ≤ span S) :
    ((rowsS S).filter (fun x => (L : ℤ) < x ∧ x ≤ u)).card ≤
      ((colsS S).filter (fun y => (L : ℤ) < y ∧ y ≤ u)).card ∧
    (u = L + g - 1 →
      ((rowsS S).filter (fun x => (L : ℤ) < x ∧ x ≤ u)).card =
        ((colsS S).filter (fun y => (L : ℤ) < y ∧ y ≤ u)).card) := by
  obtain ⟨un, rfl⟩ : ∃ un : ℕ, u = un := ⟨u.toNat, by omega⟩
  have hd := height_sub_eq (rowsS S) (colsS S) (a := (L : ℤ)) (t := (un : ℤ)) hu1.le
  rw [height_labels_at hS (by positivity) (by omega),
    height_labels_at hS (by positivity) (by omega)] at hd
  obtain ⟨h1, h2⟩ := hF.2.2 bn un (by omega) (by omega) (by omega)
  rw [← hL] at h1 h2
  refine ⟨by omega, fun hu => ?_⟩
  have : un = L + g - 1 := by omega
  subst this
  rw [h2] at hd
  omega

theorem filter_band_eq (T : Finset ℤ) {g : ℕ} (hg : 0 < g) {b : ℤ} {L : ℕ}
    (e : (g : ℤ) * b = L) (t : ℤ) (ht : (L : ℤ) < t) :
    T.filter (fun x => bandKey g x = (b : WithBot ℤ) ∧ x ≤ t) =
      T.filter (fun x => (L : ℤ) < x ∧ x ≤ min t (L + g - 1)) := by
  ext x
  simp only [mem_filter, bandKey_eq_coe_iff hg, e]
  constructor
  · rintro ⟨hx, ⟨h1, h2⟩, h3⟩; exact ⟨hx, h1, le_min h3 (by omega)⟩
  · rintro ⟨hx, h1, h2⟩
    exact ⟨hx, ⟨h1, by have := min_le_right t ((L : ℤ) + g - 1); omega⟩,
      le_trans h2 (min_le_left _ _)⟩

include hS in
/-- **Domination inside a band.** -/
theorem band_dom {g : ℕ} (hg : 0 < g) (hF : GridFlat S g) {b : ℤ} (hb : 0 ≤ b)
    (hbN : g * b + g ≤ span S) (t : ℤ) :
    ((rowsS S).filter (fun x => bandKey g x = (b : WithBot ℤ) ∧ x ≤ t)).card ≤
      ((colsS S).filter (fun y => bandKey g y = (b : WithBot ℤ) ∧ y ≤ t)).card := by
  obtain ⟨bn, rfl⟩ : ∃ bn : ℕ, b = bn := ⟨b.toNat, by omega⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = bn * g := ⟨_, rfl⟩
  have e : (g : ℤ) * bn = L := by rw [hL]; push_cast; ring
  rw [e] at hbN
  by_cases ht : t ≤ (L : ℤ) ∨ g ≤ 1
  · have : (rowsS S).filter (fun x => bandKey g x = ((bn : ℤ) : WithBot ℤ) ∧ x ≤ t) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro x - ⟨hk, hxt⟩
      rw [bandKey_eq_coe_iff hg, e] at hk
      rcases ht with ht | ht
      · omega
      · have : (g : ℤ) ≤ 1 := by exact_mod_cast ht
        omega
    rw [this, card_empty]; exact Nat.zero_le _
  push Not at ht
  obtain ⟨ht, hg2⟩ := ht
  have hg2' : (2 : ℤ) ≤ g := by exact_mod_cast hg2
  rw [filter_band_eq _ hg e t ht, filter_band_eq _ hg e t ht]
  exact (flat_counts hS hF bn L hL _ (lt_min ht (by omega)) (min_le_right _ _)
    (by exact_mod_cast hbN)).1

include hS in
/-- **Equal counts in a band.** -/
theorem band_eq {g : ℕ} (hg : 0 < g) (hF : GridFlat S g) (b : ℤ) :
    ((rowsS S).filter (fun x => bandKey g x = (b : WithBot ℤ))).card =
      ((colsS S).filter (fun y => bandKey g y = (b : WithBot ℤ))).card := by
  by_cases hin : 0 ≤ b ∧ g * b + g ≤ span S ∧ 2 ≤ g
  · obtain ⟨hb, hbN, hg2⟩ := hin
    have hg2' : (2 : ℤ) ≤ g := by exact_mod_cast hg2
    obtain ⟨bn, rfl⟩ : ∃ bn : ℕ, b = bn := ⟨b.toNat, by omega⟩
    obtain ⟨L, hL⟩ : ∃ L : ℕ, L = bn * g := ⟨_, rfl⟩
    have e : (g : ℤ) * bn = L := by rw [hL]; push_cast; ring
    rw [e] at hbN
    have eX : ∀ T : Finset ℤ, T.filter (fun x => bandKey g x = ((bn : ℤ) : WithBot ℤ)) =
        T.filter (fun x => (L : ℤ) < x ∧ x ≤ min ((L : ℤ) + g - 1) (L + g - 1)) := by
      intro T
      rw [← filter_band_eq T hg e _ (by omega)]
      refine filter_congr fun x _ => ⟨fun hk => ⟨hk, ?_⟩, fun h => h.1⟩
      have := (bandKey_eq_coe_iff hg x bn).1 hk
      rw [e] at this
      omega
    rw [eX, eX, min_self]
    exact (flat_counts hS hF bn L hL _ (by omega) le_rfl (by exact_mod_cast hbN)).2 rfl
  · have hne : ∀ x, (x ∈ rowsS S ∨ x ∈ colsS S) → bandKey g x ≠ (b : WithBot ℤ) := by
      intro x hx hk
      obtain ⟨a1, a2⟩ := band_nonempty_lt hS hg hF hx hk
      have hg2 : ¬ 2 ≤ g := fun h => hin ⟨a1, a2, h⟩
      rw [bandKey_eq_coe_iff hg] at hk
      have : (g : ℤ) ≤ 1 := by exact_mod_cast (by omega : g ≤ 1)
      omega
    have h1 : (rowsS S).filter (fun x => bandKey g x = (b : WithBot ℤ)) = ∅ := by
      rw [filter_eq_empty_iff]
      exact fun x hx => hne x (Or.inl hx)
    have h2 : (colsS S).filter (fun y => bandKey g y = (b : WithBot ℤ)) = ∅ := by
      rw [filter_eq_empty_iff]
      exact fun x hx => hne x (Or.inr hx)
    rw [h1, h2]

include hS in
theorem rows_bot_image {g : ℕ} (hg : 0 < g) (h : Samples S R g) :
    (rowsS S).filter (fun x => x % (g : ℤ) = 0) = (rowsS R).image ((g : ℤ) * ·) := by
  ext x
  rw [mem_filter, Finset.mem_image (f := ((g : ℤ) * ·))]
  constructor
  · rintro ⟨hx, h0⟩
    obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero h0
    exact ⟨c, (samples_xi_iff hS h hg c).1 hx, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(samples_xi_iff hS h hg c).2 hc, by simp⟩

include hS in
theorem cols_bot_image {g : ℕ} (hg : 0 < g) (h : Samples S R g) :
    (colsS S).filter (fun x => x % (g : ℤ) = 0) = (colsS R).image ((g : ℤ) * ·) := by
  ext x
  rw [mem_filter, Finset.mem_image (f := ((g : ℤ) * ·))]
  constructor
  · rintro ⟨hx, h0⟩
    obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero h0
    exact ⟨c, (samples_zeta_iff hS h hg c).1 hx, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(samples_zeta_iff hS h hg c).2 hc, by simp⟩

include hS in
/-- **Equal counts at residue zero**, through the sampled diagram. -/
theorem bot_eq {g : ℕ} (hg : 0 < g) (h : Samples S R g) :
    ((rowsS S).filter (fun x => x % (g : ℤ) = 0)).card =
      ((colsS S).filter (fun y => y % (g : ℤ) = 0)).card := by
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have e1 : (rowsS S).filter (fun x => x % (g : ℤ) = 0) = (rowsS R).image ((g : ℤ) * ·) := by
    ext x
    rw [mem_filter, Finset.mem_image (f := ((g : ℤ) * ·))]
    constructor
    · rintro ⟨hx, h0⟩
      obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero h0
      exact ⟨c, (samples_xi_iff hS h hg c).1 hx, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨(samples_xi_iff hS h hg c).2 hc, by simp⟩
  have e2 : (colsS S).filter (fun y => y % (g : ℤ) = 0) = (colsS R).image ((g : ℤ) * ·) := by
    ext x
    rw [mem_filter, Finset.mem_image (f := ((g : ℤ) * ·))]
    constructor
    · rintro ⟨hx, h0⟩
      obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero h0
      exact ⟨c, (samples_zeta_iff hS h hg c).1 hx, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨(samples_zeta_iff hS h hg c).2 hc, by simp⟩
  have hinj : Function.Injective ((g : ℤ) * ·) := fun a b hab => mul_left_cancel₀ hg'.ne' hab
  rw [e1, e2, card_image_of_injective _ hinj, card_image_of_injective _ hinj,
    card_image_of_injective _ (cellProfile R).2.xi_strictAnti.injective,
    card_image_of_injective _ (cellProfile R).2.zeta_strictAnti.injective]

end Flat

end SkewRibbonPeriod
