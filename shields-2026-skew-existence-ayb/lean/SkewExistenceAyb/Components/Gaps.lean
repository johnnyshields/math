/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Order.Antidiag.Pi
import SkewExistenceAyb.Components.HallPairing
import SkewExistenceAyb.Components.Orders

/-!
# Placements up to translation only

`subsec:component-counts`: with only the overall translation removed, a class with `k ≥ 2`
components is countably infinite, and the number of its diagrams with bounding height `h₀ + u`
and width `b₀ + v` is `T · C(u+k-2, k-2) · C(v+k-2, k-2)`, the coefficient of
`T x^{h₀} y^{b₀} / ((1-x)^{k-1} (1-y)^{k-1})`.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing

variable {D E F : Diagram}

/-! ### Cuts of a reduced diagram -/

/-- The rows of a reduced diagram which begin a new component: no cell of row `r` has a cell of
the diagram above it. -/
def rowCuts (F : Diagram) : Finset ℕ :=
  {r ∈ Ico 1 (nRows F) | ∀ x ∈ F, x.1 = (r : ℤ) → (x.1 - 1, x.2) ∉ F}

/-- The columns which begin a new component. -/
def colCuts (F : Diagram) : Finset ℕ :=
  {c ∈ Ico 1 (nCols F) | ∀ x ∈ F, x.2 = (c : ℤ) → (x.1, x.2 - 1) ∉ F}

/-- The position of row `r` after inserting `a j` empty rows before the `j`-th cut. -/
def spread {j : ℕ} (S : Finset ℕ) (a : Fin j → ℕ) (r : ℤ) : ℤ := r + psum a (rk S r.toNat)

/-- Insert empty rows and columns at the cuts. -/
def inflate {p q : ℕ} (F : Diagram) (a : Fin p → ℕ) (b : Fin q → ℕ) : Diagram :=
  F.image fun x => (spread (rowCuts F) a x.1, spread (colCuts F) b x.2)

theorem spread_lt {j : ℕ} {S : Finset ℕ} {a : Fin j → ℕ} {r s : ℤ} (h : r < s) :
    spread S a r < spread S a s := by
  have := psum_mono a (rk_mono S (Int.toNat_le_toNat h.le))
  unfold spread
  omega

theorem spread_le_iff {j : ℕ} {S : Finset ℕ} {a : Fin j → ℕ} {r s : ℤ} :
    spread S a r ≤ spread S a s ↔ r ≤ s := by
  constructor
  · intro h
    by_contra hc
    exact absurd (spread_lt (S := S) (a := a) (not_le.1 hc)) (not_lt.2 h)
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact (spread_lt h).le
    · exact le_rfl

theorem rk_eq_of_notMem {S : Finset ℕ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ r, a < r → r ≤ b → r ∉ S) : rk S b = rk S a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [rk_succ, ite_eq_right (h _ (by omega) le_rfl), add_zero,
      ih fun r h1 h2 => h r h1 (by omega)]

theorem nonneg_of_isReduced (h : IsReduced F) {x : ℤ × ℤ} (hx : x ∈ F) : 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  have h1 : x.1 ∈ rowSet F := mem_image_of_mem _ hx
  have h2 : x.2 ∈ colSet F := mem_image_of_mem _ hx
  rw [h.1, mem_Ico] at h1
  rw [h.2, mem_Ico] at h2
  exact ⟨h1.1, h2.1⟩

theorem isSkew_inflate {p q : ℕ} (hF : IsSkew F) (hr : IsReduced F) (a : Fin p → ℕ)
    (b : Fin q → ℕ) : IsSkew (inflate F a b) := by
  intro x hx y hy h1 h2 i hi j hj
  obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hx
  obtain ⟨y0, hy0, rfl⟩ := mem_image.1 hy
  rw [mem_Icc] at hi hj
  have r1 : x0.1 ≤ y0.1 := spread_le_iff.1 h1
  have c1 : x0.2 ≤ y0.2 := spread_le_iff.1 h2
  have nx := nonneg_of_isReduced hr hx0
  have rect : ∀ k l : ℤ, x0.1 ≤ k → k ≤ y0.1 → x0.2 ≤ l → l ≤ y0.2 → (k, l) ∈ F :=
    fun k l a1 a2 a3 a4 => hF x0 hx0 y0 hy0 r1 c1 k (mem_Icc.2 ⟨a1, a2⟩) l (mem_Icc.2 ⟨a3, a4⟩)
  have rows : rk (rowCuts F) y0.1.toNat = rk (rowCuts F) x0.1.toNat := by
    refine rk_eq_of_notMem (by omega) fun r h3 h4 hmem => ?_
    have hc := (mem_filter.1 hmem).2
    have m1 : ((r : ℤ), x0.2) ∈ F := rect _ _ (by omega) (by omega) le_rfl c1
    have m2 : ((r : ℤ) - 1, x0.2) ∈ F := rect _ _ (by omega) (by omega) le_rfl c1
    exact hc _ m1 rfl m2
  have cols : rk (colCuts F) y0.2.toNat = rk (colCuts F) x0.2.toNat := by
    refine rk_eq_of_notMem (by omega) fun r h3 h4 hmem => ?_
    have hc := (mem_filter.1 hmem).2
    have m1 : (x0.1, (r : ℤ)) ∈ F := rect _ _ le_rfl r1 (by omega) (by omega)
    have m2 : (x0.1, (r : ℤ) - 1) ∈ F := rect _ _ le_rfl r1 (by omega) (by omega)
    exact hc _ m1 rfl m2
  have constR : ∀ k, x0.1 ≤ k → k ≤ y0.1 →
      spread (rowCuts F) a k = k + psum a (rk (rowCuts F) x0.1.toNat) := by
    intro k a1 a2
    have h3 := rk_mono (rowCuts F) (Int.toNat_le_toNat a1)
    have h4 := rk_mono (rowCuts F) (Int.toNat_le_toNat a2)
    unfold spread
    rw [show rk (rowCuts F) k.toNat = rk (rowCuts F) x0.1.toNat by omega]
  have constC : ∀ k, x0.2 ≤ k → k ≤ y0.2 →
      spread (colCuts F) b k = k + psum b (rk (colCuts F) x0.2.toNat) := by
    intro k a1 a2
    have h3 := rk_mono (colCuts F) (Int.toNat_le_toNat a1)
    have h4 := rk_mono (colCuts F) (Int.toNat_le_toNat a2)
    unfold spread
    rw [show rk (colCuts F) k.toNat = rk (colCuts F) x0.2.toNat by omega]
  simp only [constR x0.1 le_rfl r1, constR y0.1 r1 le_rfl] at hi
  simp only [constC x0.2 le_rfl c1, constC y0.2 c1 le_rfl] at hj
  set s := (psum a (rk (rowCuts F) x0.1.toNat) : ℤ) with hs
  set t := (psum b (rk (colCuts F) x0.2.toNat) : ℤ) with ht
  refine mem_image.2 ⟨(i - s, j - t), rect _ _ (by omega) (by omega) (by omega) (by omega), ?_⟩
  refine Prod.ext ?_ ?_
  · change spread (rowCuts F) a (i - s) = i
    rw [constR _ (by omega) (by omega), sub_add_cancel]
  · change spread (colCuts F) b (j - t) = j
    rw [constC _ (by omega) (by omega), sub_add_cancel]

/-- A strictly increasing relabeling of rows and columns does not change the compression. -/
theorem compress_image (f g : ℤ → ℤ) (hf : StrictMono f) (hg : StrictMono g) (F : Diagram) :
    compress (F.image fun x => (f x.1, g x.2)) = compress F := by
  have shift : ∀ (h : ℤ → ℤ), StrictMono h → ∀ (s : Finset ℤ) (i : ℤ),
      below (s.image h) (h i) = below s i := by
    intro h hh s i
    unfold below
    rw [filter_image, card_image_of_injective _ hh.injective]
    congr 2
    exact filter_congr fun x _ => hh.lt_iff_lt
  have r : rowSet (F.image fun x => (f x.1, g x.2)) = (rowSet F).image f := by
    simp only [rowSet, image_image]
    rfl
  have c : colSet (F.image fun x => (f x.1, g x.2)) = (colSet F).image g := by
    simp only [colSet, image_image]
    rfl
  unfold compress
  rw [image_image]
  refine image_congr fun x _ => Prod.ext ?_ ?_
  · change below (rowSet (F.image fun x => (f x.1, g x.2))) (f x.1) = below (rowSet F) x.1
    rw [r, shift f hf]
  · change below (colSet (F.image fun x => (f x.1, g x.2))) (g x.2) = below (colSet F) x.2
    rw [c, shift g hg]

theorem compress_inflate {p q : ℕ} (hr : IsReduced F) (a : Fin p → ℕ) (b : Fin q → ℕ) :
    compress (inflate F a b) = F :=
  (compress_image (spread (rowCuts F) a) (spread (colCuts F) b) (fun _ _ => spread_lt)
    (fun _ _ => spread_lt) F).trans (compress_of_isReduced hr)

theorem cellSchur_inflate {p q : ℕ} (hF : IsSkew F) (hr : IsReduced F) (a : Fin p → ℕ)
    (b : Fin q → ℕ) : cellSchur (inflate F a b) = cellSchur F := by
  rw [← cellSchur_compress (isSkew_inflate hF hr a b), compress_inflate hr]

/-! ### The number of cuts -/

theorem card_rowCuts (hF : IsSkew F) (hr : IsReduced F) (hne : F.Nonempty) :
    (rowCuts F).card + 1 = (edgeComponents F).card := by
  classical
  have conn : ∀ C ∈ edgeComponents F, IsConnectedSkew C := fun C hC =>
    isConnectedSkew_component hF hC
  have cne : ∀ C ∈ edgeComponents F, (rowSet C).Nonempty := fun C hC =>
    (component_nonempty hC).image _
  set low : Diagram → ℕ := fun C => if h : (rowSet C).Nonempty then ((rowSet C).min' h).toNat else 0
    with hlow
  have lowSpec : ∀ C ∈ edgeComponents F, ∃ x ∈ C, x.1 = (low C : ℤ) ∧ ∀ y ∈ C, x.1 ≤ y.1 := by
    intro C hC
    have h := cne C hC
    obtain ⟨x, hx, e⟩ := mem_image.1 (min'_mem (rowSet C) h)
    have nn := (nonneg_of_isReduced hr (component_subset hC hx)).1
    refine ⟨x, hx, ?_, fun y hy => e ▸ min'_le _ _ (mem_image_of_mem _ hy)⟩
    simp only [hlow, dite_eq_left h, ← e]
    omega
  -- two cells of a common row lie in one component
  have sameRow : ∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → DiagReach F x y := by
    intro x hx y hy h
    rcases le_total x.2 y.2 with c | c
    · exact hF.reach_rect hx hy h.le c h.le le_rfl c le_rfl
    · exact (hF.reach_rect hy hx h.ge c h.ge le_rfl c le_rfl).symm
  have compOf : ∀ C ∈ edgeComponents F, ∀ x ∈ C, ∀ y ∈ F, DiagReach F x y → y ∈ C := by
    intro C hC x hx y hy h
    rw [component_eq_of_mem hC hx, mem_filter]
    exact ⟨hy, h⟩
  have rowI : ∀ C ∈ edgeComponents F, ∀ k : ℤ, ∀ a ∈ C, ∀ b ∈ C, a.1 ≤ k → k ≤ b.1 →
      ∃ z ∈ C, z.1 = k := fun C hC k a ha b hb h1 h2 =>
    mem_image.1 (mem_image_of_between (conn C hC).2 Prod.fst abs_fst_le_of_adj ha hb h1 h2)
  have inj : Set.InjOn low (edgeComponents F) := by
    intro A hA B hB h
    obtain ⟨x, hx, ex, -⟩ := lowSpec A hA
    obtain ⟨y, hy, ey, -⟩ := lowSpec B hB
    have r := sameRow x (component_subset hA hx) y (component_subset hB hy) (by rw [ex, ey, h])
    have : y ∈ A := compOf A hA x hx y (component_subset hB hy) r
    rw [component_eq_of_mem hA this, component_eq_of_mem hB hy]
  have image : (edgeComponents F).image low = insert 0 (rowCuts F) := by
    ext r
    rw [mem_image, mem_insert]
    constructor
    · rintro ⟨C, hC, rfl⟩
      obtain ⟨x, hx, ex, hmin⟩ := lowSpec C hC
      rcases Nat.eq_zero_or_pos (low C) with h | h
      · exact .inl h
      refine .inr (mem_filter.2 ⟨mem_Ico.2 ⟨h, ?_⟩, fun y hy ey habove => ?_⟩)
      · have : x.1 ∈ rowSet F := mem_image_of_mem _ (component_subset hC hx)
        rw [hr.1, mem_Ico] at this
        omega
      · have hyC : y ∈ C := compOf C hC x hx y hy
          (sameRow x (component_subset hC hx) y hy (by rw [ex, ey]))
        have : DiagReach F y (y.1 - 1, y.2) :=
          Relation.ReflTransGen.single ⟨hy, habove, by rw [cellAdj_iff]; simp⟩
        have h2 := hmin _ (compOf C hC y hyC _ habove this)
        simp only at h2
        omega
    · intro h
      have hn : 0 < nRows F := card_pos.2 (hne.image _)
      have hr' : r < nRows F := by
        rcases h with rfl | h
        · exact hn
        · exact (mem_Ico.1 (mem_filter.1 h).1).2
      have : (r : ℤ) ∈ rowSet F := by
        rw [hr.1, mem_Ico]
        omega
      obtain ⟨x, hx, ex⟩ := mem_image.1 this
      set C := F.filter fun y => DiagReach F x y with hCdef
      have hC : C ∈ edgeComponents F := mem_edgeComponents.2 ⟨x, hx, rfl⟩
      have hxC : x ∈ C := mem_filter.2 ⟨hx, Relation.ReflTransGen.refl⟩
      refine ⟨C, hC, ?_⟩
      obtain ⟨w, hw, ew, hmin⟩ := lowSpec C hC
      have le : low C ≤ r := by
        have := hmin x hxC
        omega
      rcases le.lt_or_eq with lt | eq
      swap
      · exact eq
      exfalso
      rcases h with h0 | h
      · omega
      obtain ⟨z, hz, ez⟩ := rowI C hC ((r : ℤ) - 1) w hw x hxC (by omega) (by omega)
      have hc := (mem_filter.1 h).2
      -- the component reaches row `r` from row `r - 1` through a vertical step
      have step : ∀ y, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ CellAdj a b) z y →
          (r : ℤ) ≤ y.1 → ∃ q ∈ F, q.1 = (r : ℤ) ∧ (q.1 - 1, q.2) ∈ F := by
        intro y hy
        induction hy with
        | refl => intro h'; omega
        | @tail b c _ hbc ih =>
          intro h'
          by_cases hb : (r : ℤ) ≤ b.1
          · exact ih hb
          · have adj := hbc.2.2
            rw [cellAdj_iff] at adj
            have e1 : c.1 = (r : ℤ) := by omega
            have e2 : b = (c.1 - 1, c.2) := Prod.ext (by simp only; omega) (by simp only; omega)
            exact ⟨c, component_subset hC hbc.2.1, e1, e2 ▸ component_subset hC hbc.1⟩
      obtain ⟨q, hq, e1, e2⟩ := step x ((conn C hC).2.2 z hz x hxC) ex.ge
      exact hc q hq e1 e2
  have := card_image_of_injOn inj
  rw [image, card_insert_of_notMem] at this
  · exact this
  · intro h
    have := (mem_Ico.1 (mem_filter.1 h).1).1
    omega

theorem transpose_mem_iff (F : Diagram) (x : ℤ × ℤ) : x ∈ SkewGluing.transpose F ↔ x.swap ∈ F := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h
    rwa [Prod.swap_swap]
  · exact fun h => mem_image.2 ⟨_, h, Prod.swap_swap x⟩

theorem rowSet_transpose (F : Diagram) : rowSet (SkewGluing.transpose F) = colSet F := by
  unfold rowSet colSet SkewGluing.transpose
  rw [image_image]
  rfl

theorem colSet_transpose (F : Diagram) : colSet (SkewGluing.transpose F) = rowSet F := by
  unfold rowSet colSet SkewGluing.transpose
  rw [image_image]
  rfl

theorem isReduced_transpose (h : IsReduced F) : IsReduced (SkewGluing.transpose F) := by
  unfold IsReduced nRows nCols
  rw [rowSet_transpose, colSet_transpose]
  exact ⟨h.2, h.1⟩

theorem colCuts_eq (F : Diagram) : colCuts F = rowCuts (SkewGluing.transpose F) := by
  have n : nRows (SkewGluing.transpose F) = nCols F := by
    rw [nRows, rowSet_transpose, nCols]
  unfold colCuts rowCuts
  rw [n]
  refine filter_congr fun c _ => ⟨fun h x hx e => ?_, fun h x hx e => ?_⟩
  · rw [transpose_mem_iff] at hx ⊢
    exact h x.swap hx e
  · have hx' : x.swap ∈ SkewGluing.transpose F := by rwa [transpose_mem_iff, Prod.swap_swap]
    have := h x.swap hx' e
    rwa [transpose_mem_iff] at this

theorem card_colCuts (hF : IsSkew F) (hr : IsReduced F) (hne : F.Nonempty) :
    (colCuts F).card + 1 = (edgeComponents F).card := by
  rw [colCuts_eq, card_rowCuts (isSkew_transpose hF) (isReduced_transpose hr) (hne.image _),
    edgeComponents_transpose, card_image_of_injective _ transpose_injective]

/-! ### Placements -/

/-- The bounding height of a diagram in the quadrant. -/
def height' (E : Diagram) : ℕ := E.sup fun x => x.1.toNat + 1

/-- The bounding width. -/
def width' (E : Diagram) : ℕ := E.sup fun x => x.2.toNat + 1

/-- A diagram translated to touch both axes from the positive side. -/
def Anchored (E : Diagram) : Prop :=
  (∀ x ∈ E, 0 ≤ x.1 ∧ 0 ≤ x.2) ∧ (E.Nonempty → (∃ x ∈ E, x.1 = 0) ∧ ∃ x ∈ E, x.2 = 0)

/-- The diagrams with the function of `D`, up to translation, with bounding height
`h₀ + u` and width `b₀ + v`. -/
def placements (D : Diagram) (u v : ℕ) : Set Diagram :=
  {E | IsSkew E ∧ Anchored E ∧ cellSchur E = cellSchur D ∧ height' E = nRows D + u ∧
    width' E = nCols D + v}

theorem nRows_nCols_eq_of_cellSchur_eq (hD : IsSkew D) (hE : IsSkew E)
    (h : cellSchur D = cellSchur E) : nRows D = nRows E ∧ nCols D = nCols E := by
  have top : ∀ F : Diagram, IsSkew F → colCount F 1 = nCols F := by
    intro F hF
    have e : colCount F 1 = #(F.filter fun x => colIndex F x = 0) := by
      unfold colCount
      refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun a _ b _ h => Subtype.ext h)
        fun x hx => ?_
      · rw [mem_filter] at hx ⊢
        exact ⟨x.2, by omega⟩
      · rw [mem_filter] at hx
        exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩
    rw [e, nCols, colSet]
    refine card_bij (fun x _ => x.2) (fun x hx => mem_image_of_mem _ (mem_filter.1 hx).1)
      (fun a ha b hb h => ?_) fun j hj => ?_
    · rw [mem_filter] at ha hb
      rcases lt_trichotomy a.1 b.1 with c | c | c
      · have := colIndex_lt_colIndex ha.1 h c
        omega
      · exact Prod.ext c h
      · have := colIndex_lt_colIndex hb.1 h.symm c
        omega
    · obtain ⟨x, hx, ex⟩ := mem_image.1 hj
      obtain ⟨y, hy, hmin⟩ := exists_min_image (F.filter fun y => y.2 = j) Prod.fst
        ⟨x, mem_filter.2 ⟨hx, ex⟩⟩
      rw [mem_filter] at hy
      refine ⟨y, mem_filter.2 ⟨hy.1, ?_⟩, hy.2⟩
      rw [colIndex, card_eq_zero, filter_eq_empty_iff]
      intro z hz ⟨a, b⟩
      exact absurd (hmin z (mem_filter.2 ⟨hz, a.trans hy.2⟩)) (not_le.2 b)
  have c := colCount_and_rowCount_eq hD hE h 1
  have r := c.2
  rw [top _ (isSkew_transpose hD), top _ (isSkew_transpose hE)] at r
  have c1 := c.1
  rw [top D hD, top E hE] at c1
  refine ⟨?_, c1⟩
  rwa [nCols, nCols, colSet_transpose, colSet_transpose] at r

/-- The row positions of an anchored diagram, read on its compression, are the spread by the gaps
at the cuts. -/
theorem exists_row_gaps (hE : IsSkew E) (ha : Anchored E) (hne : E.Nonempty) {p : ℕ}
    (hp : (rowCuts (compress E)).card = p) :
    ∃ a : Fin p → ℕ, ∀ x ∈ E, spread (rowCuts (compress E)) a (below (rowSet E) x.1) = x.1 := by
  set F := compress E with hF
  set s := rowSet E with hs
  have hsne : s.Nonempty := hne.image _
  have n : nRows F = s.card := by
    have : rowSet F = s.image (below s) := by
      rw [hF, hs]
      simp only [rowSet, compress, image_image]
      rfl
    rw [nRows, this, image_below, Int.card_Ico]
    omega
  -- the actual row of each rank
  have pick : ∀ r < s.card, ∃ i ∈ s, below s i = r := by
    intro r hr
    have : (r : ℤ) ∈ s.image (below s) := by
      rw [image_below, mem_Ico]
      omega
    exact mem_image.1 this
  set ρ : ℕ → ℤ := fun r => if h : r < s.card then (pick r h).choose else 0 with hρ
  have ρspec : ∀ r < s.card, ρ r ∈ s ∧ below s (ρ r) = r := by
    intro r hr
    simp only [hρ, dite_eq_left hr]
    exact (pick r hr).choose_spec
  have ρbelow : ∀ i ∈ s, ρ (below s i).toNat = i := by
    intro i hi
    have h0 : 0 ≤ below s i := Int.natCast_nonneg _
    have lt : (below s i).toNat < s.card := by
      have : below s i ∈ Ico 0 (s.card : ℤ) := by
        rw [← image_below]
        exact mem_image_of_mem _ hi
      rw [mem_Ico] at this
      omega
    obtain ⟨m, e⟩ := ρspec _ lt
    rw [Int.toNat_of_nonneg h0] at e
    exact le_antisymm ((below_le_below_iff m hi).1 e.le) ((below_le_below_iff hi m).1 e.ge)
  have mono : ∀ r, r + 1 < s.card → ρ r < ρ (r + 1) := by
    intro r hr
    obtain ⟨m1, e1⟩ := ρspec r (by omega)
    obtain ⟨m2, e2⟩ := ρspec (r + 1) hr
    by_contra h
    have := (below_le_below_iff m2 m1).2 (not_lt.1 h)
    omega
  have consecutive : ∀ r, r + 1 < s.card → r + 1 ∉ rowCuts F → ρ (r + 1) = ρ r + 1 := by
    intro r hr hnot
    have h : ¬ ∀ x ∈ F, x.1 = ((r + 1 : ℕ) : ℤ) → (x.1 - 1, x.2) ∉ F := fun h =>
      hnot (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, n ▸ hr⟩, h⟩)
    push Not at h
    obtain ⟨x, hx, ex, habove⟩ := h
    obtain ⟨y, hy, ey⟩ := mem_image.1 hx
    obtain ⟨z, hz, ez⟩ := mem_image.1 habove
    have yr : y.1 ∈ s := mem_image_of_mem _ hy
    have zr : z.1 ∈ s := mem_image_of_mem _ hz
    have by1 : below s y.1 = (r + 1 : ℕ) := by
      rw [← ex, ← ey]
      rfl
    have bz1 : below s z.1 = r := by
      have := congrArg Prod.fst ez
      change below s z.1 = x.1 - 1 at this
      rw [this, ex]
      push_cast
      ring
    have yρ : ρ (r + 1) = y.1 := by
      have := ρbelow _ yr
      rwa [by1, Int.toNat_natCast] at this
    have zρ : ρ r = z.1 := by
      have := ρbelow _ zr
      rwa [bz1, Int.toNat_natCast] at this
    have col : y.2 = z.2 := by
      have h1 := congrArg Prod.snd ez
      have h2 := congrArg Prod.snd ey
      change below (colSet E) z.2 = x.2 at h1
      change below (colSet E) y.2 = x.2 at h2
      have cy : y.2 ∈ colSet E := mem_image_of_mem _ hy
      have cz : z.2 ∈ colSet E := mem_image_of_mem _ hz
      exact le_antisymm ((below_le_below_iff cy cz).1 (by omega))
        ((below_le_below_iff cz cy).1 (by omega))
    have lt := mono r hr
    rw [yρ, zρ] at lt ⊢
    -- a gap would contradict the column of `E` being an interval
    by_contra hgap
    have mem : (z.1 + 1, z.2) ∈ E :=
      hE z hz y hy lt.le col.ge (z.1 + 1) (mem_Icc.2 ⟨by omega, by omega⟩) z.2
        (mem_Icc.2 ⟨le_rfl, col.ge⟩)
    have m : z.1 + 1 ∈ s := mem_image.2 ⟨_, mem, rfl⟩
    have a1 := below_lt_below zr (show z.1 < z.1 + 1 by omega)
    have a2 := below_lt_below m (show z.1 + 1 < y.1 by omega)
    omega
  have ρ0 : ρ 0 = 0 := by
    obtain ⟨x, hx, ex⟩ := (ha.2 hne).1
    have m : (0 : ℤ) ∈ s := mem_image.2 ⟨x, hx, ex⟩
    have : below s 0 = 0 := by
      rw [below, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro i hi
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
      exact not_lt.2 (ha.1 y hy).1
    have h := ρbelow 0 m
    rwa [this] at h
  set e := (rowCuts F).orderEmbOfFin hp with he
  set a : Fin p → ℕ := fun j => (ρ (e j) - ρ (e j - 1) - 1).toNat with haa
  have rkc : ∀ j : Fin p, rk (rowCuts F) (e j) = j + 1 := by
    intro j
    have : (rowCuts F).filter (fun c => c ≤ e j) = (Iic j).image e := by
      ext c
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨hc, hle⟩
        have : c ∈ Set.range e := by rw [he, range_orderEmbOfFin]; exact hc
        obtain ⟨i, rfl⟩ := this
        exact ⟨i, mem_Iic.2 (e.le_iff_le.1 hle), rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨orderEmbOfFin_mem _ _ _, e.monotone (mem_Iic.1 hi)⟩
    rw [rk, this, card_image_of_injective _ e.injective, Fin.card_Iic]
  have main : ∀ r < s.card, ρ r = spread (rowCuts F) a r := by
    intro r
    induction r with
    | zero =>
      intro _
      have : rk (rowCuts F) 0 = 0 := by
        rw [rk, card_eq_zero, filter_eq_empty_iff]
        intro c hc
        have := (mem_Ico.1 (mem_filter.1 hc).1).1
        omega
      simp [spread, this, psum_zero, ρ0]
    | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      unfold spread at ih' ⊢
      simp only [Int.toNat_natCast] at ih' ⊢
      rw [rk_succ]
      by_cases hc : r + 1 ∈ rowCuts F
      · have : r + 1 ∈ Set.range e := by rw [he, range_orderEmbOfFin]; exact hc
        obtain ⟨j, hj⟩ := this
        have h1 := rkc j
        rw [hj, rk_succ, ite_eq_left hc] at h1
        have h2 : rk (rowCuts F) r = j := by omega
        rw [ite_eq_left hc, h2, psum_succ]
        have aj : a j = (ρ (r + 1) - ρ r - 1).toNat := by
          simp only [haa, hj, Nat.add_sub_cancel]
        have := mono r hr
        rw [h2] at ih'
        omega
      · rw [ite_eq_right hc, add_zero, consecutive r hr hc, ih']
        push_cast
        ring
  refine ⟨a, fun x hx => ?_⟩
  have xr : x.1 ∈ s := mem_image_of_mem _ hx
  have h0 : 0 ≤ below s x.1 := Int.natCast_nonneg _
  have lt : (below s x.1).toNat < s.card := by
    have : below s x.1 ∈ Ico 0 (s.card : ℤ) := by
      rw [← image_below]
      exact mem_image_of_mem _ xr
    rw [mem_Ico] at this
    omega
  have h := main _ lt
  rw [Int.toNat_of_nonneg h0, ρbelow _ xr] at h
  exact h.symm

end SkewExistenceAyb.Components
