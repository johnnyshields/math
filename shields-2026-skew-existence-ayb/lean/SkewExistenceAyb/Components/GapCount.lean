/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import SkewExistenceAyb.Components.Gaps

/-!
# The generating function by bounding height and width

The count of `subsec:component-counts` for diagrams up to translation only.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing

variable {D E F : Diagram} {p q u v : ℕ}

theorem compress_transpose (E : Diagram) :
    compress (SkewGluing.transpose E) = SkewGluing.transpose (compress E) := by
  unfold compress
  conv_lhs => arg 2; unfold SkewGluing.transpose
  unfold SkewGluing.transpose
  rw [image_image, image_image]
  refine image_congr fun x _ => ?_
  change compressMap (SkewGluing.transpose E) x.swap = (compressMap E x).swap
  unfold compressMap
  rw [rowSet_transpose, colSet_transpose]
  rfl

theorem exists_col_gaps (hE : IsSkew E) (ha : Anchored E) (hne : E.Nonempty)
    (hq : (colCuts (compress E)).card = q) :
    ∃ b : Fin q → ℕ, ∀ x ∈ E, spread (colCuts (compress E)) b (below (colSet E) x.2) = x.2 := by
  have at' : Anchored (SkewGluing.transpose E) := by
    refine ⟨fun x hx => ?_, fun _ => ?_⟩
    · rw [transpose_mem_iff] at hx
      exact (ha.1 _ hx).symm
    · obtain ⟨⟨x, hx, ex⟩, y, hy, ey⟩ := ha.2 hne
      exact ⟨⟨y.swap, mem_image_of_mem _ hy, ey⟩, x.swap, mem_image_of_mem _ hx, ex⟩
  have cuts : rowCuts (compress (SkewGluing.transpose E)) = colCuts (compress E) := by
    rw [compress_transpose, colCuts_eq]
  obtain ⟨b, hb⟩ := exists_row_gaps (isSkew_transpose hE) at' (hne.image _) (p := q)
    (by rw [cuts, hq])
  refine ⟨b, fun x hx => ?_⟩
  have h := hb x.swap (mem_image_of_mem _ hx)
  rwa [cuts, rowSet_transpose] at h

/-- Every anchored skew diagram is its compression with empty rows and columns inserted at the
cuts. -/
theorem exists_inflate (hE : IsSkew E) (ha : Anchored E) (hne : E.Nonempty)
    (hp : (rowCuts (compress E)).card = p) (hq : (colCuts (compress E)).card = q) :
    ∃ (a : Fin p → ℕ) (b : Fin q → ℕ), inflate (compress E) a b = E := by
  obtain ⟨a, h1⟩ := exists_row_gaps hE ha hne hp
  obtain ⟨b, h2⟩ := exists_col_gaps hE ha hne hq
  refine ⟨a, b, ?_⟩
  unfold inflate
  conv_lhs => arg 2; unfold compress
  rw [image_image]
  conv_rhs => rw [← image_id (s := E)]
  exact image_congr fun x hx => Prod.ext (h1 x hx) (h2 x hx)

/-! ### Heights of inflated diagrams -/

theorem rk_top {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Ico 1 N) : rk S (N - 1) = S.card := by
  unfold rk
  rw [filter_true_of_mem fun s hs => by
    have := mem_Ico.1 (hS hs)
    omega]

theorem height_spread {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Ico 1 N) (hN : 0 < N) (hp : S.card = p)
    (a : Fin p → ℕ) : (spread S a ((N - 1 : ℕ) : ℤ)).toNat + 1 = N + ∑ j, a j := by
  unfold spread
  rw [Int.toNat_natCast, rk_top hS, hp, psum_top]
  omega

theorem height'_inflate (hr : IsReduced F) (hne : F.Nonempty) (hp : (rowCuts F).card = p)
    (a : Fin p → ℕ) (b : Fin q → ℕ) : height' (inflate F a b) = nRows F + ∑ j, a j := by
  have hn : 0 < nRows F := card_pos.2 (hne.image _)
  have sub : rowCuts F ⊆ Ico 1 (nRows F) := filter_subset _ _
  have rows : ∀ x ∈ F, 0 ≤ x.1 ∧ x.1 < nRows F := fun x hx => by
    have h : x.1 ∈ rowSet F := mem_image_of_mem _ hx
    rwa [hr.1, mem_Ico] at h
  have top := height_spread sub hn hp a
  unfold height' inflate
  rw [sup_image]
  refine le_antisymm (Finset.sup_le fun x hx => ?_) ?_
  · have h := rows x hx
    have le : spread (rowCuts F) a x.1 ≤ spread (rowCuts F) a ((nRows F - 1 : ℕ) : ℤ) :=
      spread_le_iff.2 (by omega)
    change (spread (rowCuts F) a x.1).toNat + 1 ≤ _
    omega
  · have : ((nRows F - 1 : ℕ) : ℤ) ∈ rowSet F := by
      rw [hr.1, mem_Ico]
      omega
    obtain ⟨x, hx, ex⟩ := mem_image.1 this
    refine le_trans ?_ (le_sup hx)
    change _ ≤ (spread (rowCuts F) a x.1).toNat + 1
    rw [ex]
    omega

theorem width'_eq_height'_transpose (E : Diagram) :
    width' E = height' (SkewGluing.transpose E) := by
  unfold width' height' SkewGluing.transpose
  rw [sup_image]
  rfl

theorem transpose_inflate (F : Diagram) (a : Fin p → ℕ) (b : Fin q → ℕ) :
    SkewGluing.transpose (inflate F a b) = inflate (SkewGluing.transpose F) b a := by
  have e1 : rowCuts (SkewGluing.transpose F) = colCuts F := (colCuts_eq F).symm
  have e2 : colCuts (SkewGluing.transpose F) = rowCuts F := by
    rw [colCuts_eq]
    congr 1
    ext x
    rw [transpose_mem_iff, transpose_mem_iff, Prod.swap_swap]
  unfold inflate
  rw [e1, e2]
  unfold SkewGluing.transpose
  rw [image_image, image_image]
  rfl

theorem width'_inflate (hr : IsReduced F) (hne : F.Nonempty) (hq : (colCuts F).card = q)
    (a : Fin p → ℕ) (b : Fin q → ℕ) : width' (inflate F a b) = nCols F + ∑ j, b j := by
  have n : nRows (SkewGluing.transpose F) = nCols F := by rw [nRows, rowSet_transpose, nCols]
  rw [width'_eq_height'_transpose, transpose_inflate,
    height'_inflate (isReduced_transpose hr) (hne.image _) (by rwa [← colCuts_eq]) b a, n]

theorem anchored_inflate (hr : IsReduced F) (a : Fin p → ℕ) (b : Fin q → ℕ) :
    Anchored (inflate F a b) := by
  have zero : ∀ (S : Finset ℕ), S ⊆ Ico 1 (S.sup id + 1) → ∀ {j} (c : Fin j → ℕ),
      spread S c 0 = 0 := by
    intro S _ j c
    have : rk S 0 = 0 ∨ 0 ∈ S := by
      by_cases h : 0 ∈ S
      · exact .inr h
      left
      rw [rk, card_eq_zero, filter_eq_empty_iff]
      intro s hs hle
      exact h (by rwa [Nat.le_zero.1 hle] at hs)
    rcases this with h | h
    · simp [spread, h, psum_zero]
    · exfalso
      have := ‹S ⊆ Ico 1 (S.sup id + 1)› h
      simp at this
  have bound : ∀ (S : Finset ℕ), (∀ s ∈ S, 1 ≤ s) → S ⊆ Ico 1 (S.sup id + 1) := by
    intro S h s hs
    have := le_sup (f := id) hs
    simp only [id_eq] at this
    exact mem_Ico.2 ⟨h s hs, by omega⟩
  have z1 : spread (rowCuts F) a 0 = 0 :=
    zero _ (bound _ fun s hs => (mem_Ico.1 (mem_filter.1 hs).1).1) a
  have z2 : spread (colCuts F) b 0 = 0 :=
    zero _ (bound _ fun s hs => (mem_Ico.1 (mem_filter.1 hs).1).1) b
  refine ⟨fun x hx => ?_, fun hne => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have h := nonneg_of_isReduced hr hy
    have h1 := (spread_le_iff (S := rowCuts F) (a := a)).2 h.1
    have h2 := (spread_le_iff (S := colCuts F) (a := b)).2 h.2
    rw [z1] at h1
    rw [z2] at h2
    exact ⟨h1, h2⟩
  · have ne : F.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨y, hy, -⟩ := mem_image.1 hx
      exact ⟨y, hy⟩
    have hn : 0 < nRows F := card_pos.2 (ne.image _)
    have hm : 0 < nCols F := card_pos.2 (ne.image _)
    have r : (0 : ℤ) ∈ rowSet F := by
      rw [hr.1, mem_Ico]
      omega
    have c : (0 : ℤ) ∈ colSet F := by
      rw [hr.2, mem_Ico]
      omega
    obtain ⟨x, hx, ex⟩ := mem_image.1 r
    obtain ⟨y, hy, ey⟩ := mem_image.1 c
    refine ⟨⟨_, mem_image_of_mem _ hx, ?_⟩, _, mem_image_of_mem _ hy, ?_⟩
    · change spread (rowCuts F) a x.1 = 0
      rw [ex, z1]
    · change spread (colCuts F) b y.2 = 0
      rw [ey, z2]

/-- The gaps are determined by the inflated diagram. -/
theorem row_gaps_injective (hr : IsReduced F) (hp : (rowCuts F).card = p) {a a' : Fin p → ℕ}
    (h : ∀ x ∈ F, spread (rowCuts F) a x.1 = spread (rowCuts F) a' x.1) : a = a' := by
  set S := rowCuts F with hS
  have each : ∀ j ≤ p, psum a j = psum a' j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp [psum_zero]
    set c := S.orderEmbOfFin hp ⟨j - 1, by omega⟩ with hc
    have mem : c ∈ S := orderEmbOfFin_mem _ _ _
    have rkc : rk S c = j := by
      have : S.filter (fun s => s ≤ c) = (Iic (⟨j - 1, by omega⟩ : Fin p)).image
          (S.orderEmbOfFin hp) := by
        ext s
        rw [mem_filter, mem_image]
        constructor
        · rintro ⟨hs, hle⟩
          have : s ∈ Set.range (S.orderEmbOfFin hp) := by
            rw [range_orderEmbOfFin]
            exact hs
          obtain ⟨i, rfl⟩ := this
          exact ⟨i, mem_Iic.2 ((S.orderEmbOfFin hp).le_iff_le.1 hle), rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨orderEmbOfFin_mem _ _ _, (S.orderEmbOfFin hp).monotone (mem_Iic.1 hi)⟩
      rw [rk, this, card_image_of_injective _ (S.orderEmbOfFin hp).injective, Fin.card_Iic]
      simp only
      omega
    have row : (c : ℤ) ∈ rowSet F := by
      have := mem_Ico.1 (mem_filter.1 mem).1
      rw [hr.1, mem_Ico]
      omega
    obtain ⟨x, hx, ex⟩ := mem_image.1 row
    have e := h x hx
    unfold spread at e
    rw [ex, Int.toNat_natCast, rkc] at e
    omega
  funext i
  have h1 := each i i.2.le
  have h2 := each (i + 1) i.2
  rw [psum_succ, psum_succ] at h2
  omega

theorem inflate_injective (hr : IsReduced F) (hp : (rowCuts F).card = p)
    (hq : (colCuts F).card = q) {a a' : Fin p → ℕ} {b b' : Fin q → ℕ}
    (h : inflate F a b = inflate F a' b') : a = a' ∧ b = b' := by
  have mono : ∀ (a a' : Fin p → ℕ) (b b' : Fin q → ℕ), inflate F a b = inflate F a' b' →
      ∀ x ∈ F, spread (rowCuts F) a x.1 = spread (rowCuts F) a' x.1 := by
    intro a a' b b' h x hx
    have key : ∀ (a : Fin p → ℕ) (b : Fin q → ℕ),
        below (rowSet (inflate F a b)) (spread (rowCuts F) a x.1) = below (rowSet F) x.1
          ∧ spread (rowCuts F) a x.1 ∈ rowSet (inflate F a b) := by
      intro a b
      have r : rowSet (inflate F a b) = (rowSet F).image (spread (rowCuts F) a) := by
        simp only [rowSet, inflate, image_image]
        rfl
      have mono : StrictMono (spread (rowCuts F) a) := fun _ _ => spread_lt
      refine ⟨?_, r ▸ mem_image_of_mem _ (mem_image_of_mem _ hx)⟩
      rw [r]
      unfold below
      rw [filter_image, card_image_of_injective _ mono.injective]
      congr 2
      exact filter_congr fun y _ => mono.lt_iff_lt
    obtain ⟨k1, m1⟩ := key a b
    obtain ⟨k2, m2⟩ := key a' b'
    rw [← h] at k2 m2
    have e := k1.trans k2.symm
    exact le_antisymm ((below_le_below_iff m1 m2).1 e.le) ((below_le_below_iff m2 m1).1 e.ge)
  refine ⟨row_gaps_injective hr hp (mono a a' b b' h), ?_⟩
  have t : inflate (SkewGluing.transpose F) b a = inflate (SkewGluing.transpose F) b' a' := by
    rw [← transpose_inflate, ← transpose_inflate, h]
  have hq' : (rowCuts (SkewGluing.transpose F)).card = q := by rwa [← colCuts_eq]
  have e : colCuts (SkewGluing.transpose F) = rowCuts F := by
    rw [colCuts_eq]
    congr 1
    ext x
    rw [transpose_mem_iff, transpose_mem_iff, Prod.swap_swap]
  refine row_gaps_injective (isReduced_transpose hr) hq' fun x hx => ?_
  -- the column positions are the row positions of the transpose
  have key : ∀ (b b' : Fin q → ℕ) (a a' : Fin p → ℕ),
      inflate (SkewGluing.transpose F) b a = inflate (SkewGluing.transpose F) b' a' →
      spread (rowCuts (SkewGluing.transpose F)) b x.1
        = spread (rowCuts (SkewGluing.transpose F)) b' x.1 := by
    intro b b' a a' h
    have one : ∀ (b : Fin q → ℕ) (a : Fin p → ℕ),
        rowSet (inflate (SkewGluing.transpose F) b a)
          = (rowSet (SkewGluing.transpose F)).image
            (spread (rowCuts (SkewGluing.transpose F)) b) := fun b a => by
      simp only [rowSet, inflate, image_image]
      rfl
    have idx : ∀ (b : Fin q → ℕ), below ((rowSet (SkewGluing.transpose F)).image
          (spread (rowCuts (SkewGluing.transpose F)) b))
          (spread (rowCuts (SkewGluing.transpose F)) b x.1)
        = below (rowSet (SkewGluing.transpose F)) x.1 := fun b => by
      have mono : StrictMono (spread (rowCuts (SkewGluing.transpose F)) b) := fun _ _ => spread_lt
      unfold below
      rw [filter_image, card_image_of_injective _ mono.injective]
      congr 2
      exact filter_congr fun y _ => mono.lt_iff_lt
    have m : ∀ (b : Fin q → ℕ) (a : Fin p → ℕ), spread (rowCuts (SkewGluing.transpose F)) b x.1
        ∈ rowSet (inflate (SkewGluing.transpose F) b a) := fun b a => by
      rw [one]
      exact mem_image_of_mem _ (mem_image_of_mem _ hx)
    have m1 := m b a
    have m2 := m b' a'
    rw [← h] at m2
    have k2 : below (rowSet (inflate (SkewGluing.transpose F) b a))
          (spread (rowCuts (SkewGluing.transpose F)) b' x.1)
        = below (rowSet (SkewGluing.transpose F)) x.1 := by
      rw [h, one, idx]
    have k1 : below (rowSet (inflate (SkewGluing.transpose F) b a))
          (spread (rowCuts (SkewGluing.transpose F)) b x.1)
        = below (rowSet (SkewGluing.transpose F)) x.1 := by rw [one, idx]
    have e := k1.trans k2.symm
    exact le_antisymm ((below_le_below_iff m1 m2).1 e.le) ((below_le_below_iff m2 m1).1 e.ge)
  exact key b b' a a' t

/-! ### The count -/

/-- The ways of writing `w` as an ordered sum of `p` natural numbers. -/
noncomputable def gapVectors (p w : ℕ) : Finset (Fin p → ℕ) :=
  (finsuppAntidiag (univ : Finset (Fin p)) w).image
    fun f : Fin p →₀ ℕ => (f : Fin p → ℕ)

theorem mem_gapVectors {w : ℕ} {a : Fin p → ℕ} : a ∈ gapVectors p w ↔ ∑ j, a j = w := by
  unfold gapVectors
  rw [mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (mem_finsuppAntidiag.1 hf).1
  · intro h
    exact ⟨Finsupp.equivFunOnFinite.symm a, mem_finsuppAntidiag.2 ⟨h, subset_univ _⟩, rfl⟩

theorem card_gapVectors (p w : ℕ) : (gapVectors p w).card = p.multichoose w := by
  rw [gapVectors, card_image_of_injective _ DFunLike.coe_injective,
    card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_fin]

/-- **The count up to translation only**: the diagrams with the function of `D`, of bounding
height `h₀ + u` and width `b₀ + v`, number `T` times the numbers of ways of distributing `u` and
`v` empty lines over the `k - 1` joins. -/
theorem ncard_placements (hD : IsSkew D) (hne : D.Nonempty) (u v : ℕ) :
    (placements D u v).ncard = (mates D).ncard
      * ((edgeComponents D).card - 1).multichoose u
      * ((edgeComponents D).card - 1).multichoose v := by
  classical
  set p := (edgeComponents D).card - 1 with hp
  have hfin : (mates D).Finite := (ncard_mates hD).1
  have facts : ∀ F ∈ mates D, F.Nonempty ∧ (rowCuts F).card = p ∧ (colCuts F).card = p ∧
      nRows F = nRows D ∧ nCols F = nCols D := by
    rintro F ⟨hF, hr, h⟩
    have card := card_eq_of_cellSchur_eq hF hD h
    have ne : F.Nonempty := card_pos.1 (card ▸ card_pos.2 hne)
    have k : (edgeComponents F).card = (edgeComponents D).card := by
      have := congrArg Multiset.card ((cellSchur_eq_iff_components hF hD).1 h)
      rwa [Multiset.card_map, Multiset.card_map] at this
    have a := card_rowCuts hF hr ne
    have b := card_colCuts hF hr ne
    have s := nRows_nCols_eq_of_cellSchur_eq hF hD h
    refine ⟨ne, ?_, ?_, s.1, s.2⟩
    · rw [hp, ← k, ← a, Nat.add_sub_cancel]
    · rw [hp, ← k, ← b, Nat.add_sub_cancel]
  set G := gapVectors p u with hG
  set G' := gapVectors p v with hG'
  set S : Finset (Diagram × ((Fin p → ℕ) × (Fin p → ℕ))) := hfin.toFinset ×ˢ (G ×ˢ G') with hS
  set g : Diagram × ((Fin p → ℕ) × (Fin p → ℕ)) → Diagram := fun t => inflate t.1 t.2.1 t.2.2
    with hg
  have image : placements D u v = g '' (S : Set (Diagram × ((Fin p → ℕ) × (Fin p → ℕ)))) := by
    ext E
    constructor
    · rintro ⟨hE, ha, h, hh, hw⟩
      have card := card_eq_of_cellSchur_eq hE hD h
      have Ene : E.Nonempty := card_pos.1 (card ▸ card_pos.2 hne)
      have hF : compress E ∈ mates D :=
        ⟨isSkew_compress hE, isReduced_compress E, (cellSchur_compress hE).trans h⟩
      obtain ⟨Fne, c1, c2, r, c⟩ := facts _ hF
      obtain ⟨a, b, e⟩ := exists_inflate hE ha Ene c1 c2
      refine ⟨(compress E, a, b), ?_, e⟩
      have s1 := height'_inflate (isReduced_compress E) Fne c1 a b
      have s2 := width'_inflate (isReduced_compress E) Fne c2 a b
      rw [e, hh, r] at s1
      rw [e, hw, c] at s2
      rw [mem_coe, hS, mem_product, mem_product, Set.Finite.mem_toFinset, hG, hG',
        mem_gapVectors, mem_gapVectors]
      exact ⟨hF, (Nat.add_left_cancel s1).symm, (Nat.add_left_cancel s2).symm⟩
    · rintro ⟨⟨F, a, b⟩, ht, rfl⟩
      rw [mem_coe, hS, mem_product, mem_product, Set.Finite.mem_toFinset, hG, hG',
        mem_gapVectors, mem_gapVectors] at ht
      obtain ⟨hF, ha, hb⟩ := ht
      obtain ⟨Fne, c1, c2, r, c⟩ := facts _ hF
      refine ⟨isSkew_inflate hF.1 hF.2.1 a b, anchored_inflate hF.2.1 a b,
        (cellSchur_inflate hF.1 hF.2.1 a b).trans hF.2.2, ?_, ?_⟩
      · rw [height'_inflate hF.2.1 Fne c1, r, ha]
      · rw [width'_inflate hF.2.1 Fne c2, c, hb]
  have inj : Set.InjOn g (S : Set (Diagram × ((Fin p → ℕ) × (Fin p → ℕ)))) := by
    rintro ⟨F, a, b⟩ ht ⟨F', a', b'⟩ ht' h
    rw [mem_coe, hS, mem_product, Set.Finite.mem_toFinset] at ht ht'
    have e : F = F' := by
      have := congrArg compress h
      rwa [compress_inflate ht.1.2.1, compress_inflate ht'.1.2.1] at this
    subst e
    obtain ⟨-, c1, c2, -, -⟩ := facts _ ht.1
    obtain ⟨x, y⟩ := inflate_injective ht.1.2.1 c1 c2 h
    exact Prod.ext rfl (Prod.ext x y)
  rw [image, inj.ncard_image, Set.ncard_coe_finset, hS, card_product, card_product, hG, hG',
    card_gapVectors, card_gapVectors, Set.ncard_eq_toFinset_card _ hfin, mul_assoc]

/-- The same count with binomial coefficients, for at least two components. -/
theorem ncard_placements_choose (hD : IsSkew D) (hne : D.Nonempty)
    (hk : 2 ≤ (edgeComponents D).card) (u v : ℕ) :
    (placements D u v).ncard = (mates D).ncard
      * (u + (edgeComponents D).card - 2).choose ((edgeComponents D).card - 2)
      * (v + (edgeComponents D).card - 2).choose ((edgeComponents D).card - 2) := by
  have h : ∀ w, ((edgeComponents D).card - 1).multichoose w
      = (w + (edgeComponents D).card - 2).choose ((edgeComponents D).card - 2) := by
    intro w
    rw [Nat.multichoose_eq,
      show (edgeComponents D).card - 1 + w - 1 = w + (edgeComponents D).card - 2 by omega,
      show w + (edgeComponents D).card - 2 = w + ((edgeComponents D).card - 2) by omega,
      Nat.choose_symm_add]
  rw [ncard_placements hD hne, h, h]

/-- The coefficients of `(1 - x)^{-(k-1)}`. -/
theorem coeff_invOneSubPow (k w : ℕ) :
    PowerSeries.coeff w (PowerSeries.invOneSubPow ℤ k : PowerSeries ℤ) = k.multichoose w := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp [PowerSeries.invOneSubPow]
    · obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      simp [PowerSeries.invOneSubPow]
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.multichoose_eq,
      show k + 1 + w - 1 = k + w by omega, Nat.choose_symm_add]

/-- **The generating function by bounding height and width**: its coefficient at `u, v` beyond
`x^{h₀} y^{b₀}` is that of `T / ((1-x)^{k-1} (1-y)^{k-1})`. -/
theorem ncard_placements_eq_coeff (hD : IsSkew D) (hne : D.Nonempty) (u v : ℕ) :
    ((placements D u v).ncard : ℤ) = (mates D).ncard
      * PowerSeries.coeff u
          (PowerSeries.invOneSubPow ℤ ((edgeComponents D).card - 1) : PowerSeries ℤ)
      * PowerSeries.coeff v
          (PowerSeries.invOneSubPow ℤ ((edgeComponents D).card - 1) : PowerSeries ℤ) := by
  rw [ncard_placements hD hne, coeff_invOneSubPow, coeff_invOneSubPow]
  push_cast
  ring

/-- All diagrams with the function of `D`, up to translation. -/
def translationClass (D : Diagram) : Set Diagram :=
  {E | IsSkew E ∧ Anchored E ∧ cellSchur E = cellSchur D}

/-- **With only translation removed, the class is countably infinite for `k ≥ 2`.** -/
theorem infinite_translationClass (hD : IsSkew D) (hk : 2 ≤ (edgeComponents D).card) :
    (translationClass D).Infinite ∧ (translationClass D).Countable := by
  refine ⟨?_, Set.to_countable _⟩
  have hne : D.Nonempty := by
    obtain ⟨C, hC⟩ := card_pos.1 (show 0 < (edgeComponents D).card by omega)
    exact (component_nonempty hC).mono (component_subset hC)
  have T : 0 < (mates D).ncard := by
    refine (Set.ncard_pos (ncard_mates hD).1).2 ⟨compress D, isSkew_compress hD,
      isReduced_compress D, cellSchur_compress hD⟩
  have nonempty : ∀ u, (placements D u 0).Nonempty := fun u => by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [ncard_placements hD hne]
    have pos : 0 < ((edgeComponents D).card - 1).multichoose u := by
      rw [Nat.multichoose_eq]
      exact Nat.choose_pos (by omega)
    refine (Nat.mul_pos (Nat.mul_pos T pos) ?_).ne'
    rw [Nat.multichoose_zero_right]
    exact one_pos
  choose f hf using nonempty
  refine Set.infinite_of_injective_forall_mem (f := f) (fun a b h => ?_)
    fun u => ⟨(hf u).1, (hf u).2.1, (hf u).2.2.1⟩
  have x := (hf a).2.2.2.1
  have y := (hf b).2.2.2.1
  rw [h] at x
  omega

end SkewExistenceAyb.Components
