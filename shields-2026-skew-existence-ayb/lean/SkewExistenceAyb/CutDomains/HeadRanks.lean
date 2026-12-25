/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutChart

/-!
# The heads and slabs of one word, by ranks

The rank arguments of the proof of `lem:two-cuts`, on one connected word and its kernel.

* `head_le_first`: a head between cuts, with the upper triangle of the first head, has letters
  below those of the first head.
* `last_le_first`: the last head lies below the first.
* `slab_letters`: a slab with the triangle of the first one has its letters.
* `chart_of_letters`: these three statements give a chart at the period.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.Boxes Submodule

variable {A : Diagram} {N b c d s v Λ : ℕ}

local notation "supp" => SkewRestorationClock.Words.support

/-- The entries crossing a cut vanish. -/
theorem kap_cut (hA : IsConnectedSkew A) (hN : span A = N) {e x j : ℕ} (cut : heightB A e = 1)
    (eN : e < N) (xe : x ≤ e) (ej : e < j) (jN : j ≤ N) : kap hA hN x j = 0 := by
  have z := cM_eq_zero_of_cut hA hN (c := e) (i := x) (j := j) ⟨by omega, cut⟩ xe ej jN
  have q : kap hA hN x j = SkewExistenceAyb.ent (cM hA hN) x (N - j) := rfl
  rw [q]
  exact z

/-- The rank of a block is that of the matrix on the two index intervals. -/
theorem rk_eq_block (κ : ℕ → ℕ → HField) (α i t β : ℕ) :
    rk κ α i t β = (Matrix.of fun (a : Icc α i) (b : Icc t β) => κ a.1 b.1).rank := by
  set M := Matrix.of fun (a : Icc α i) (b : Icc t β) => κ a.1 b.1 with hM
  let E : (Icc t β → HField) →ₗ[HField] (ℕ → HField) :=
    { toFun := fun f j => if h : j ∈ Icc t β then f ⟨j, h⟩ else 0
      map_add' := fun f g => by
        funext j
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a f => by
        funext j
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  have inj : Function.Injective E := fun f g h => by
    funext ⟨j, hj⟩
    have := congrFun h j
    simpa only [E, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hj] using this
  have row : ∀ a : Icc α i, E (M.row a) = rowv κ t β a.1 := by
    intro a
    funext j
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, rowv]
    by_cases p : j ∈ Icc t β
    · rw [dite_eq_left p, ite_eq_left (mem_Icc.1 p)]
      rfl
    · rw [dite_eq_right p, ite_eq_right (mt mem_Icc.2 p)]
  have img : rowSpan κ α i t β = (span HField (Set.range M.row)).map E := by
    unfold rowSpan
    rw [map_span, ← Set.range_comp]
    congr 1
    ext f
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, mem_Icc.2 ⟨hx.1, hx.2⟩⟩, row _⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, ⟨(mem_Icc.1 a.2).1, (mem_Icc.1 a.2).2⟩, (row a).symm⟩
  rw [Matrix.rank_eq_finrank_span_row]
  unfold rk
  rw [img]
  exact (equivMapOfInjective E inj _).finrank_eq.symm

/-- **The rank of a block is that of its reflection**, rows and columns exchanged. -/
theorem rk_reflect (κ : ℕ → ℕ → HField) {α i t β M : ℕ} (αM : α ≤ M) (iM : i ≤ M) (tM : t ≤ M)
    (βM : β ≤ M) :
    rk κ α i t β = rk (fun x j => κ (M - j) (M - x)) (M - β) (M - t) (M - i) (M - α) := by
  rw [rk_eq_block, rk_eq_block, ← Matrix.rank_transpose]
  let er : Icc (M - β) (M - t) ≃ Icc t β :=
    { toFun := fun x => ⟨M - x.1, by
        have := mem_Icc.1 x.2
        exact mem_Icc.2 (by omega)⟩
      invFun := fun x => ⟨M - x.1, by
        have := mem_Icc.1 x.2
        exact mem_Icc.2 (by omega)⟩
      left_inv := fun x => by
        have := mem_Icc.1 x.2
        exact Subtype.ext (show M - (M - x.1) = x.1 by omega)
      right_inv := fun x => by
        have := mem_Icc.1 x.2
        exact Subtype.ext (show M - (M - x.1) = x.1 by omega) }
  let ec : Icc (M - i) (M - α) ≃ Icc α i :=
    { toFun := fun x => ⟨M - x.1, by
        have := mem_Icc.1 x.2
        exact mem_Icc.2 (by omega)⟩
      invFun := fun x => ⟨M - x.1, by
        have := mem_Icc.1 x.2
        exact mem_Icc.2 (by omega)⟩
      left_inv := fun x => by
        have := mem_Icc.1 x.2
        exact Subtype.ext (show M - (M - x.1) = x.1 by omega)
      right_inv := fun x => by
        have := mem_Icc.1 x.2
        exact Subtype.ext (show M - (M - x.1) = x.1 by omega) }
  rw [← Matrix.rank_submatrix _ er ec]
  rfl

/-- **The flags**: the letters of a head between cuts, with the upper triangle of the first head,
are below those of the first head. -/
theorem head_le_first (hA : IsConnectedSkew A) (hN : span A = N) (s0 : 0 < s) (sc : s ≤ c)
    (d0 : 0 < d) (cd : c < d) (dN : d + c < N) (cutc : heightB A c = 1)
    (cutd' : heightB A (d - 1) = 1) (cutd : heightB A (d + c) = 1)
    (tri : ∀ x j, 0 < x → x ≤ j → j ≤ c → kap hA hN (x + d) (j + d) = kap hA hN x j) :
    wordY A (d + s) ≤ wordY A s ∧ wordX A s ≤ wordX A (d + s) := by
  set κ := kap hA hN with hκ
  have zero : ∀ e, e < N → heightB A e = 1 → ∀ x j, x ≤ e → e < j → j ≤ N → κ x j = 0 :=
    fun e eN he x j xe ej jN => kap_cut hA hN he eN xe ej jN
  have cut0 : heightB A 0 = 1 := by
    have cw := closedWord_wordX_wordY hA
    rw [heightB, wordHeight_zero, cw.cap_zero.1, cw.cap_zero.2, sub_zero]
  have weak : ∀ p t, p ≤ d + c → d ≤ t → rk κ 0 p t N = rk κ d p t (d + c) := by
    intro p t pc dt
    refine rk_block dt pc (by omega) (fun x j x1 x2 x3 => ?_) (fun x j x1 x2 x3 => ?_)
    · exact zero (d - 1) (by omega) cutd' x j (by omega) (by omega) x3
    · exact zero (d + c) (by omega) cutd x j x1 x2 x3
  have first : ∀ p t, p ≤ c → 1 ≤ t → rk κ 0 p t N = rk κ 1 p t c := by
    intro p t pc t1
    refine rk_block t1 pc (by omega) (fun x j x1 x2 x3 => ?_) (fun x j x1 x2 x3 => ?_)
    · exact zero 0 (by omega) cut0 x j (by omega) (by omega) x3
    · exact zero c (by omega) cutc x j x1 x2 x3
  have split : ∀ p t : ℕ, p ≤ s → s ≤ t → d ≤ d + p →
      rk κ 0 (d + p) (d + t) N = rk κ 0 p t N + jump κ d (d + p) (d + t) (d + c) := by
    intro p t ps st _
    rw [weak (d + p) (d + t) (by omega) (by omega),
      rk_first_row (κ := κ) (α := d) (i := d + p) (by omega), first p t (by omega) (by omega)]
    congr 1
    have tr := rk_translate (κ := κ) (α := 1) (i := p) (t := t) (β := c) (d := d)
      (fun x j x1 x2 x3 x4 => (tri x j x1 (by omega) x4).symm)
    rwa [show 1 + d = d + 1 by omega, show p + d = d + p by omega,
      show t + d = d + t by omega, show c + d = d + c by omega] at tr
  have r1 := split s s le_rfl le_rfl (by omega)
  have r2 := split (s - 1) s (by omega) le_rfl (by omega)
  have r3 := split s (s + 1) le_rfl (by omega) (by omega)
  have m1 : jump κ d (d + s) (d + s) (d + c) ≤ jump κ d (d + (s - 1)) (d + s) (d + c) :=
    jump_anti (by omega) le_rfl
  have m2 : jump κ d (d + s) (d + (s + 1)) (d + c) ≤ jump κ d (d + s) (d + s) (d + c) :=
    jump_anti le_rfl (by omega)
  have y1 := wordY_eq_rank hA hN (p := d + s) (by omega) (by omega)
  have y2 := wordY_eq_rank hA hN (p := s) s0 (by omega)
  have x1 := wordX_eq_rank hA hN (p := d + s) (by omega)
  have x2 := wordX_eq_rank hA hN (p := s) (by omega)
  rw [← hκ] at y1 y2 x1 x2
  rw [show d + s - 1 = d + (s - 1) by omega] at y1
  rw [show d + s + 1 = d + (s + 1) by omega] at x1
  constructor <;> omega

/-- **The last head lies below the first**: on the common interior triangle the first head gains
the last column and the last head the first row. -/
theorem last_le_first (hA : IsConnectedSkew A) (hN : span A = N) (s0 : 0 < s) (sc : s < c)
    (d0 : 0 < d) (cd : c < d) (dN : d + c = N) (cutc : heightB A c = 1)
    (cutd' : heightB A (d - 1) = 1)
    (tri : ∀ x j, 0 < x → x ≤ j → j < c → kap hA hN (x + d) (j + d) = kap hA hN x j) :
    wordY A (d + s) ≤ wordY A s ∧ wordX A s ≤ wordX A (d + s) := by
  set κ := kap hA hN with hκ
  set κ' : ℕ → ℕ → HField := fun x j => κ (c - j) (c - x) with hκ'
  have zero : ∀ e, e < N → heightB A e = 1 → ∀ x j, x ≤ e → e < j → j ≤ N → κ x j = 0 :=
    fun e eN he x j xe ej jN => kap_cut hA hN he eN xe ej jN
  have cut0 : heightB A 0 = 1 := by
    have cw := closedWord_wordX_wordY hA
    rw [heightB, wordHeight_zero, cw.cap_zero.1, cw.cap_zero.2, sub_zero]
  have closing : ∀ x, κ x N = 0 := fun x => by
    have q : κ x N = SkewExistenceAyb.ent (cM hA hN) x 0 := by
      rw [hκ, kap, Nat.sub_self]
    rw [q]
    exact ent_cM_col_zero hA hN _
  have first : ∀ p t, p ≤ c → 1 ≤ t → rk κ 0 p t N = rk κ 1 p t c := by
    intro p t pc t1
    refine rk_block t1 pc (by omega) (fun x j x1 x2 x3 => ?_) (fun x j x1 x2 x3 => ?_)
    · exact zero 0 (by omega) cut0 x j (by omega) (by omega) x3
    · exact zero c (by omega) cutc x j x1 x2 x3
  have lastb : ∀ p t, p < c → 0 < t → t ≤ c →
      rk κ 0 (d + p) (d + t) N = rk κ d (d + p) (d + t) (d + c - 1) := by
    intro p t pc t0 tc
    refine rk_block (by omega) (by omega) (by omega) (fun x j x1 x2 x3 => ?_)
      (fun x j x1 x2 x3 => ?_)
    · exact zero (d - 1) (by omega) cutd' x j (by omega) (by omega) x3
    · rw [show j = N by omega]
      exact closing x
  -- the interior block, the gain of a column and the gain of a row
  have F : ∀ p t, p < c → 0 < t → t ≤ c →
      rk κ 0 p t N = rk κ 1 p t (c - 1) + jump κ' 0 (c - t) (c - p) (c - 1) := by
    intro p t pc t0 tc
    rw [first p t pc.le t0, rk_reflect κ (M := c) (by omega) pc.le tc le_rfl,
      rk_reflect κ (M := c) (α := 1) (β := c - 1) (by omega) pc.le tc (by omega), Nat.sub_self,
      show c - (c - 1) = 1 by omega, rk_first_row (κ := κ') (α := 0) (Nat.zero_le _)]
  have L : ∀ p t, p < c → p ≤ t → 0 < t → t ≤ c →
      rk κ 0 (d + p) (d + t) N = rk κ 1 p t (c - 1) + jump κ d (d + p) (d + t) (d + c - 1) := by
    intro p t pc pt t0 tc
    rw [lastb p t pc t0 tc, rk_first_row (κ := κ) (α := d) (i := d + p) (by omega)]
    congr 1
    have tr := rk_translate (κ := κ) (α := 1) (i := p) (t := t) (β := c - 1) (d := d)
      (fun x j x1 x2 x3 x4 => (tri x j x1 (by omega) (by omega)).symm)
    rwa [show 1 + d = d + 1 by omega, show p + d = d + p by omega,
      show t + d = d + t by omega, show c - 1 + d = d + c - 1 by omega] at tr
  have f1 := F s s sc s0 sc.le
  have f2 := F (s - 1) s (by omega) s0 sc.le
  have f3 := F s (s + 1) sc (by omega) (by omega)
  have l1 := L s s sc le_rfl s0 sc.le
  have l2 := L (s - 1) s (by omega) (by omega) s0 sc.le
  have l3 := L s (s + 1) sc (by omega) (by omega) (by omega)
  have m1 : jump κ d (d + s) (d + s) (d + c - 1) ≤ jump κ d (d + (s - 1)) (d + s) (d + c - 1) :=
    jump_anti (by omega) le_rfl
  have m2 : jump κ d (d + s) (d + (s + 1)) (d + c - 1) ≤ jump κ d (d + s) (d + s) (d + c - 1) :=
    jump_anti le_rfl (by omega)
  have n1 : jump κ' 0 (c - s) (c - (s - 1)) (c - 1) ≤ jump κ' 0 (c - s) (c - s) (c - 1) :=
    jump_anti le_rfl (by omega)
  have n2 : jump κ' 0 (c - s) (c - s) (c - 1) ≤ jump κ' 0 (c - (s + 1)) (c - s) (c - 1) :=
    jump_anti (by omega) le_rfl
  have y1 := wordY_eq_rank hA hN (p := d + s) (by omega) (by omega)
  have y2 := wordY_eq_rank hA hN (p := s) s0 (by omega)
  have x1 := wordX_eq_rank hA hN (p := d + s) (by omega)
  have x2 := wordX_eq_rank hA hN (p := s) (by omega)
  rw [← hκ] at y1 y2 x1 x2
  rw [show d + s - 1 = d + (s - 1) by omega] at y1
  rw [show d + s + 1 = d + (s + 1) by omega] at x1
  constructor <;> omega

/-- **A slab with the triangle of the first one has its letters.** -/
theorem slab_letters (hA : IsConnectedSkew A) (hN : span A = N) (cv : c < v) (vb : v < b)
    (bd : b ≤ d) (dN : d + b ≤ N) (cut0 : heightB A c = 1) (cut1 : heightB A (d + c) = 1)
    (cut2 : heightB A (d + b - 1) = 1) (cut3 : heightB A (b - 1) = 1)
    (tri : ∀ x j, c < x → x ≤ j → j < b → kap hA hN (x + d) (j + d) = kap hA hN x j) :
    wordY A (d + v) = wordY A v ∧ wordX A (d + v) = wordX A v := by
  set κ := kap hA hN with hκ
  have zero : ∀ e, e < N → heightB A e = 1 → ∀ x j, x ≤ e → e < j → j ≤ N → κ x j = 0 :=
    fun e eN he x j xe ej jN => kap_cut hA hN he eN xe ej jN
  have zc : ∀ p t, p ≤ b - 1 → c + 1 ≤ t → rk κ 0 p t N = rk κ (c + 1) p t (b - 1) := by
    intro p t pb ct
    refine rk_block ct pb (by omega) (fun x j x1 x2 x3 => ?_) (fun x j x1 x2 x3 => ?_)
    · exact zero c (by omega) cut0 x j (by omega) (by omega) x3
    · exact zero (b - 1) (by omega) cut3 x j x1 x2 x3
  have zd : ∀ p t, p ≤ d + b - 1 → d + c + 1 ≤ t →
      rk κ 0 p t N = rk κ (d + c + 1) p t (d + b - 1) := by
    intro p t pb ct
    refine rk_block ct pb (by omega) (fun x j x1 x2 x3 => ?_) (fun x j x1 x2 x3 => ?_)
    · exact zero (d + c) (by omega) cut1 x j (by omega) (by omega) x3
    · exact zero (d + b - 1) (by omega) cut2 x j x1 x2 x3
  have same : ∀ p t : ℕ, p ≤ v → v ≤ t → rk κ 0 (d + p) (d + t) N = rk κ 0 p t N := by
    intro p t pv vt
    rw [zd (d + p) (d + t) (by omega) (by omega), zc p t (by omega) (by omega)]
    have tr := rk_translate (κ := κ) (α := c + 1) (i := p) (t := t) (β := b - 1) (d := d)
      (fun x j x1 x2 x3 x4 => (tri x j (by omega) (by omega) (by omega)).symm)
    rwa [show c + 1 + d = d + c + 1 by omega, show p + d = d + p by omega,
      show t + d = d + t by omega, show b - 1 + d = d + b - 1 by omega] at tr
  have r1 := same v v le_rfl le_rfl
  have r2 := same (v - 1) v (by omega) le_rfl
  have r3 := same v (v + 1) le_rfl (by omega)
  have y1 := wordY_eq_rank hA hN (p := d + v) (by omega) (by omega)
  have y2 := wordY_eq_rank hA hN (p := v) (by omega) (by omega)
  have x1 := wordX_eq_rank hA hN (p := d + v) (by omega)
  have x2 := wordX_eq_rank hA hN (p := v) (by omega)
  rw [← hκ] at y1 y2 x1 x2
  rw [show d + v - 1 = d + (v - 1) by omega] at y1
  rw [show d + v + 1 = d + (v + 1) by omega] at x1
  constructor <;> omega

/-- **The chart at the period `b`** from the letters of the heads and the slabs. -/
theorem chart_of_letters (hA : IsConnectedSkew A) (hN : span A = N) (b2 : 2 ≤ b) (cb : c < b)
    (eN : N = Λ * b + c) (Λ2 : 2 ≤ Λ) (cut0 : heightB A c = 1)
    (cutL : heightB A (Λ * b - 1) = 1)
    (upper : ∀ i v, 0 < i → i < Λ → v ≤ c →
      wordY A (i * b + v) ≤ wordY A v ∧ wordX A v ≤ wordX A (i * b + v))
    (lower : ∀ i v, 0 < i → i < Λ → v ≤ c →
      wordY A (Λ * b + v) ≤ wordY A (i * b + v) ∧ wordX A (i * b + v) ≤ wordX A (Λ * b + v))
    (slab : ∀ i v, i < Λ → c < v → v < b →
      wordY A (i * b + v) = wordY A v ∧ wordX A (i * b + v) = wordX A v) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A ∧ χ.period = b := by
  have b0 : 0 < b := by omega
  have spF : span A = N := hN
  have cw := closedWord_wordX_wordY hA
  rw [hN] at cw
  set X := wordX A with hX
  set Y := wordY A with hY
  have bin : ∀ k ≤ N, (X k = 0 ∨ X k = 1) ∧ (Y k = 0 ∨ Y k = 1) := fun k kN => cw.binary_le kN
  have mono : ∀ i, i ≤ Λ → i * b ≤ Λ * b := fun i le => Nat.mul_le_mul_right b le
  -- the descents
  have binS : ∀ ℓ k, k ≤ N → supp X Y ℓ k = 0 ∨ supp X Y ℓ k = 1 := by
    intro ℓ k kN
    have := bin k kN
    cases ℓ <;> simp only [SkewRestorationClock.Words.support] <;> omega
  have Λb : b ≤ Λ * b := Nat.le_mul_of_pos_left b (by omega)
  have chain : ∀ ℓ i v, i ≤ Λ → v ≤ c →
      supp X Y ℓ (Λ * b + v) ≤ supp X Y ℓ (i * b + v) ∧
        supp X Y ℓ (i * b + v) ≤ supp X Y ℓ v := by
    intro ℓ i v iΛ vc
    have mid : ∀ i, 0 < i → i < Λ → supp X Y ℓ (Λ * b + v) ≤ supp X Y ℓ (i * b + v) ∧
        supp X Y ℓ (i * b + v) ≤ supp X Y ℓ v := by
      intro i i0 iΛ
      have u := upper i v i0 iΛ vc
      have w := lower i v i0 iΛ vc
      cases ℓ <;> simp only [SkewRestorationClock.Words.support] <;> omega
    have ends : supp X Y ℓ (Λ * b + v) ≤ supp X Y ℓ v := by
      have := mid 1 Nat.one_pos (by omega)
      exact this.1.trans this.2
    rcases Nat.eq_zero_or_pos i with i0 | i0
    · rw [i0, zero_mul, zero_add]
      exact ⟨ends, le_rfl⟩
    rcases iΛ.lt_or_eq with p | p
    · exact mid i i0 p
    · rw [p]
      exact ⟨le_rfl, ends⟩
  set T : Finset (Label × ℕ) := (univ ×ˢ range (c + 1)).filter fun a =>
    supp X Y a.1 a.2 - supp X Y a.1 (Λ * b + a.2) = 1 with hT
  have pop : ∑ a ∈ (univ : Finset Label) ×ˢ range (c + 1),
      (supp X Y a.1 a.2 - supp X Y a.1 (Λ * b + a.2)) = 2 := by
    have total : ∀ s : ℕ, ∑ v ∈ range (c + 1), (supp X Y .X (s + v) + supp X Y .Y (s + v))
        = (c + 1 : ℕ) + ∑ v ∈ range (c + 1), (Y (s + v) - X (s + v)) := by
      intro s
      have : ((c + 1 : ℕ) : ℤ) = ∑ v ∈ range (c + 1), (1 : ℤ) := by simp
      rw [this, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := support_sum_sub_one X Y (s + v)
      omega
    have first : ∑ v ∈ range (c + 1), (Y v - X v) = 1 := cut0
    have last : ∑ v ∈ range (c + 1), (Y (Λ * b + v) - X (Λ * b + v)) = -1 := by
      have h0 : wordHeight X Y N = 0 := cw.height_span
      have h1 : wordHeight X Y (Λ * b - 1) = 1 := cutL
      unfold wordHeight at h0 h1
      rw [show N + 1 = (Λ * b - 1 + 1) + (c + 1) by omega, sum_range_add, h1] at h0
      rw [show Λ * b - 1 + 1 = Λ * b by omega] at h0
      omega
    have a := total 0
    have b' := total (Λ * b)
    simp only [zero_add] at a
    rw [first] at a
    rw [last] at b'
    rw [sum_product, show (univ : Finset Label) = {Label.X, Label.Y} from rfl,
      sum_pair (by decide)]
    simp only [sum_sub_distrib]
    rw [sum_add_distrib] at a b'
    omega
  have Tcard : T.card ≤ 2 := by
    have nonneg : ∀ a ∈ (univ : Finset Label) ×ˢ range (c + 1),
        0 ≤ supp X Y a.1 a.2 - supp X Y a.1 (Λ * b + a.2) := by
      intro a ha
      rw [mem_product, mem_range] at ha
      have := chain a.1 0 a.2 (Nat.zero_le _) (by omega)
      rw [zero_mul, zero_add] at this
      omega
    have le : ∑ a ∈ T, (supp X Y a.1 a.2 - supp X Y a.1 (Λ * b + a.2)) ≤ 2 := by
      rw [← pop]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a ha _ => nonneg a ha
    have one : ∑ a ∈ T, (supp X Y a.1 a.2 - supp X Y a.1 (Λ * b + a.2)) = (T.card : ℤ) := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [hT, mem_filter] at ha
      exact ha.2
    omega
  have sub : diagramVariesSet A b ⊆ T := by
    rintro ⟨ℓ, r⟩ hr
    unfold diagramVariesSet at hr
    rw [mem_variesSet] at hr
    obtain ⟨rb, v⟩ := hr
    unfold Varies at v
    obtain ⟨p, hp, q, hq, pr, qr, ne⟩ := v
    rw [spF, mem_range] at hp hq
    rw [← hX, ← hY] at ne
    change p % b = r at pr
    change q % b = r at qr
    have lift : ∀ p, p < N + 1 → p % b = r → ∃ i, p = i * b + r ∧ (r ≤ c → i ≤ Λ) ∧
        (c < r → i < Λ) := by
      intro p pN pr
      refine ⟨p / b, ?_, fun rc => ?_, fun cr => ?_⟩
      · rw [← pr, mul_comm]
        exact (Nat.div_add_mod p b).symm
      all_goals
        have e := Nat.div_add_mod p b
        rw [pr, mul_comm] at e
      · by_contra n
        have := mono
        have := Nat.mul_le_mul_right b (show Λ + 1 ≤ p / b by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      · by_contra n
        have := Nat.mul_le_mul_right b (show Λ ≤ p / b by omega)
        omega
    obtain ⟨i, ei, i1, i2⟩ := lift p hp pr
    obtain ⟨j, ej, j1, j2⟩ := lift q hq qr
    dsimp only at ne ⊢
    rcases le_or_gt r c with rc | rc
    swap
    · exfalso
      refine ne ?_
      have a := slab i r (i2 rc) rc rb
      have a' := slab j r (j2 rc) rc rb
      rw [ei, ej]
      cases ℓ <;> simp only [word, a.1, a.2, a'.1, a'.2]
    have ne' : supp X Y ℓ p
        ≠ supp X Y ℓ q := by
      cases ℓ
      · simp only [word] at ne
        simp only [SkewRestorationClock.Words.support]
        omega
      · exact ne
    rw [hT, mem_filter, mem_product, mem_range]
    refine ⟨⟨mem_univ _, by omega⟩, ?_⟩
    have ci := chain ℓ i r (i1 rc) rc
    have cj := chain ℓ j r (j1 rc) rc
    rw [← ei] at ci
    rw [← ej] at cj
    have s0 := binS ℓ r (by omega)
    have s1 := binS ℓ (Λ * b + r) (by omega)
    dsimp only
    omega
  have := two_positions hA (b := b) (M := Λ) (w := c) b2 (by omega) cb
    (by rw [spF]; exact eN) ((card_le_card sub).trans Tcard)
  obtain ⟨-, χ, c1, c2, c3, -⟩ := this
  exact ⟨χ, c1, c2, c3⟩

end SkewExistenceAyb.CutDomains
