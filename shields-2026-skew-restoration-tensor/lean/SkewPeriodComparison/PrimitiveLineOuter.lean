-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/PrimitiveLineOuter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/PrimitiveLineOuter.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/PrimitiveLineOuter.lean (dependency closure of the cell admission)
import SkewPeriodComparison.FusedEndEdges

/-!
# Line outers in primitive comparisons

The line-outer branch of `thm:nonparallel-lcm` uses the selected multiplicity at one
inner-copy length, followed by translation on the candidate's boundary circle.
-/

namespace SkewPeriodComparison.PrimitiveLineOuter

open Finset FusionWindows FusedAtomBridge FusedWindowTransfer FusedWindowAssembly FusedEndEdges

private abbrev letters (w : List ℕ) : ℕ → ℕ := fun i => w.getD i 0
private abbrev totalSpan (w : List ℕ) : ℕ := ∑ i ∈ range w.length, letters w i

private theorem empty_cut {A c z : ℕ} (hz : z ≤ c * A) : IsCut A c ∅ z :=
  ⟨hz, by simp⟩

private theorem empty_window_iff {A c j x y : ℕ} :
    IsWindow A c ∅ j x y ↔ y ≤ c * A ∧ y = x + j := by
  constructor
  · rintro ⟨-, hy, hxy, hj⟩
    have h := atomsIn_of_cuts (A := A) (c := c) (F := ∅) (p := x) (q := y)
      (fun z _ hz => empty_cut (hz.le.trans hy.1))
    exact ⟨hy.1, by omega⟩
  · rintro ⟨hy, rfl⟩
    refine ⟨empty_cut ((Nat.le_add_right _ _).trans hy), empty_cut hy, Nat.le_add_right _ _, ?_⟩
    have h := atomsIn_of_cuts (A := A) (c := c) (F := ∅) (p := x) (q := x + j)
      (fun z _ hz => empty_cut (hz.le.trans hy))
    omega

private theorem unfused_inventory_const (w : List ℕ) (x : ℕ) :
    entryInventory w x (x + w.length) = entryInventory w 0 w.length := by
  let A := w.length
  let f := fun z => Finsupp.single ((letters w (z % A)).toPNat') (1 : ℕ)
  change (∑ z ∈ Ico x (x + A), f z) = ∑ z ∈ Ico 0 A, f z
  by_cases hA : A = 0
  · simp [hA]
  induction x with
  | zero => rw [Nat.zero_add]
  | succ x ih =>
    rw [show x.succ + A = (x + A).succ by omega]
    have h₁ := (sum_Ico_consecutive f (Nat.le_succ x) (show x.succ ≤ (x + A).succ by omega)).symm
    have h₂ := sum_Ico_succ_top (Nat.le_add_right x A) f
    have hf : f (x + A) = f x := by dsimp [f]; rw [Nat.add_mod_right]
    rw [Nat.Ico_succ_singleton, sum_singleton] at h₁
    have he : (∑ z ∈ Ico x.succ (x + A).succ, f z) = ∑ z ∈ Ico x (x + A), f z := by
      apply add_left_cancel (a := f x)
      rw [← h₁, h₂, hf, add_comm]
    exact he.trans ih

/-- Without fusion, every window of one copy's length has the full-copy inventory.
Consequently the selected multiplicity is the number of all starts. -/
theorem selected_unfused_copy {w : List ℕ} {c μ : ℕ} {v : ℕ+ →₀ ℕ}
    (hA : 0 < w.length) (hc : 0 < c) (hs : IsSelectedWindow w c ∅ w.length v μ) :
    μ = c * w.length - w.length + 1 ∧
      windowMax (letters w) w.length c ∅ w.length = totalSpan w := by
  let A := w.length
  let n := c * A
  have hAn : A ≤ n := Nat.le_mul_of_pos_left _ hc
  have hmax : windowMax (letters w) A c ∅ A = totalSpan w := by
    refine le_antisymm (windowMax_le (letters w) fun x y hw => ?_) ?_
    · rw [(empty_window_iff.mp hw).2, span_period (letters w) hA]
    · have hw : IsWindow A c ∅ A 0 (0 + A) := empty_window_iff.mpr ⟨by simpa using hAn, rfl⟩
      exact (span_period (letters w) hA 0).ge.trans (le_windowMax (letters w) hw)
  have hvec (p : ℕ × ℕ) (hp : p ∈ maximizingWindows w c ∅ A) :
      virtualSpanCount w c ∅ A p.1 = entryInventory w 0 A := by
    have hw := (mem_maximizingWindows.mp hp).1
    obtain ⟨hy, he⟩ := empty_window_iff.mp hw
    rw [virtualSpanCount_eq_cutInventory hw, cutInventory_no_fusion w c ∅
      (fun z _ hz => empty_cut (hz.trans hy)), he]
    exact unfused_inventory_const w p.1
  obtain ⟨p₀, hp₀, hsel⟩ := hs.1
  have hcanon := (hvec p₀ hp₀).symm.trans hsel
  have hset : maximizingWindows w c ∅ A =
      (range (n - A + 1)).image (fun i => (i, i + A)) := by
    ext ⟨x, y⟩
    rw [mem_maximizingWindows, mem_image, empty_window_iff]
    constructor
    · rintro ⟨⟨hy, he⟩, -⟩
      change y ≤ n at hy
      change y = x + A at he
      exact ⟨x, mem_range.mpr (by omega), Prod.ext rfl he.symm⟩
    · rintro ⟨i, hi, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hi' := mem_range.mp hi
      refine ⟨⟨?_, rfl⟩, (span_period (letters w) hA i).trans hmax.symm⟩
      change i + A ≤ n
      omega
  refine ⟨?_, hmax⟩
  rw [hs.2.2, selectedWindowCount_eq_maxCount (fun p hp => (hvec p hp).trans hcanon)]
  change (maximizingWindows w c ∅ A).card = _
  rw [hset, card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he), card_range]

private theorem all_max_of_selected {w : List ℕ} {c R p μ : ℕ} {H : Finset ℕ}
    {v : ℕ+ →₀ ℕ} (hA : 0 < w.length) (hH : H ⊆ Ioo 0 c)
    (_hR : R ≤ c * w.length - H.card)
    (hs : IsSelectedWindow w c H R v μ) (hμ : c * w.length - H.card - R + 1 ≤ μ)
    (hM : windowMax (letters w) w.length c H R = p) :
    ∀ i ≤ c * w.length - H.card - R, boundaryAt w c H (i + R) = boundaryAt w c H i + p := by
  let A := w.length
  let n := c * A - H.card
  let rank := fun x => atomsIn A c H 0 x
  let S := maximizingWindows w c H R
  have ranks (q : ℕ × ℕ) (hq : q ∈ S) : rank q.1 ≤ n - R ∧ rank q.2 = rank q.1 + R := by
    have hw := (mem_maximizingWindows.mp hq).1
    have h₁ := atomsIn_add (A := A) (c := c) (F := H) (Nat.zero_le q.1) hw.2.2.1
    have hn := cut_rank_le hA hH hw.2.1
    have hj := hw.2.2.2
    change rank q.2 = rank q.1 + atomsIn A c H q.1 q.2 at h₁
    change rank q.2 ≤ n at hn
    change atomsIn A c H q.1 q.2 = R at hj
    exact ⟨by omega, by omega⟩
  have hinj : (S : Set (ℕ × ℕ)).InjOn (fun q => rank q.1) := by
    intro x hx y hy he
    have hwx := (mem_maximizingWindows.mp hx).1
    have hwy := (mem_maximizingWindows.mp hy).1
    have he' : rank x.2 = rank y.2 :=
      (ranks x hx).2.trans ((congrArg (· + R) he).trans (ranks y hy).2.symm)
    exact Prod.ext (((indexCut_rank hwx.1).2.symm.trans (congrArg (indexCut A c H) he)).trans
      (indexCut_rank hwy.1).2)
      (((indexCut_rank hwx.2.1).2.symm.trans (congrArg (indexCut A c H) he')).trans
        (indexCut_rank hwy.2.1).2)
  have hcard : n - R + 1 ≤ S.card := by
    refine hμ.trans ?_
    rw [hs.2.2]
    unfold selectedWindowCount
    exact card_le_card (filter_subset _ _)
  have himage : S.image (fun q => rank q.1) = range (n - R + 1) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.lt_succ_of_le (ranks q hq).1)
    · rw [card_range, card_image_of_injOn hinj]
      exact hcard
  intro i hi
  have hi' : i ∈ range (n - R + 1) := mem_range.mpr (Nat.lt_succ_of_le hi)
  rw [← himage] at hi'
  obtain ⟨q, hq, hqi⟩ := mem_image.mp hi'
  obtain ⟨hw, hspan⟩ := mem_maximizingWindows.mp hq
  have hqj : rank q.2 = i + R := (ranks q hq).2.trans (congrArg (· + R) hqi)
  have hc := content_add w hw.2.2.1
  rw [hspan, hM] at hc
  unfold boundaryAt
  rw [← hqj, ← hqi, (indexCut_rank hw.1).2, (indexCut_rank hw.2.1).2]
  exact hc

private noncomputable def rankFiber (w : List ℕ) (c : ℕ) (H : Finset ℕ) (σ : ℕ)
    (r : ZMod σ) : Finset ℕ :=
  (range (c * w.length - H.card)).filter fun i => (boundaryAt w c H i : ZMod σ) = r

private noncomputable def positionFiber (w : List ℕ) (c : ℕ) (H : Finset ℕ) (σ : ℕ)
    (r : ZMod σ) : Finset ℕ :=
  (range (c * w.length)).filter fun z =>
    IsCut w.length c H z ∧ (virtualContent w z : ZMod σ) = r

private theorem rankFiber_card {w : List ℕ} {c σ : ℕ} {H : Finset ℕ} (r : ZMod σ)
    (hA : 0 < w.length) (hH : H ⊆ Ioo 0 c) :
    (rankFiber w c H σ r).card = (positionFiber w c H σ r).card := by
  let A := w.length
  let n := c * A - H.card
  have htop := indexCut_top hA hH
  apply card_nbij (indexCut A c H)
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
    have hin : i < n := mem_range.mp hi₁
    have hlt := indexCut_lt hin htop.1
    rw [htop.2] at hlt
    exact mem_filter.mpr ⟨mem_range.mpr hlt, indexCut_isCut (hin.trans htop.1), hi₂⟩
  · intro i hi j hj he
    have hi' : i < n := mem_range.mp (mem_filter.mp hi).1
    have hj' : j < n := mem_range.mp (mem_filter.mp hj).1
    have hr := congrArg (atomsIn A c H 0) he
    rw [rank_indexCut (hi'.trans htop.1), rank_indexCut (hj'.trans htop.1)] at hr
    exact hr
  · intro z hz
    obtain ⟨hzr, hzc, hzf⟩ := mem_filter.mp hz
    let i := atomsIn A c H 0 z
    have hi : i ≤ n := cut_rank_le hA hH hzc
    have he : indexCut A c H i = z := (indexCut_rank hzc).2
    have hin : i < n := lt_of_le_of_ne hi fun h => by
      rw [h, htop.2] at he
      exact (mem_range.mp hzr).ne he.symm
    refine ⟨i, mem_filter.mpr ⟨mem_range.mpr hin, ?_⟩, he⟩
    unfold boundaryAt
    rw [he]
    exact hzf

private theorem phase_content {w : List ℕ} {σ : ℕ} [NeZero σ] (hA : 0 < w.length)
    (hσ : totalSpan w = σ) (z : ℕ) :
    (virtualContent w z : ZMod σ) =
      (AlmostBorder.prefixSum (letters w) (z % w.length) : ZMod σ) := by
  conv_lhs => rw [← Nat.div_add_mod' z w.length]
  rw [content_block _ hA _ _ (Nat.mod_lt _ hA).le]
  change ((z / w.length * totalSpan w + AlmostBorder.prefixSum (letters w) (z % w.length) : ℕ) :
    ZMod σ) = _
  rw [hσ, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]

private theorem phase_content_iff {w : List ℕ} {σ i : ℕ} [NeZero σ] (hi : i < w.length)
    (hσ : totalSpan w = σ) (hpos : ∀ z < w.length, 0 < letters w z) (z : ℕ) :
    (virtualContent w z : ZMod σ) = (AlmostBorder.prefixSum (letters w) i : ZMod σ) ↔
      z % w.length = i := by
  let P := AlmostBorder.prefixSum (letters w)
  have hA : 0 < w.length := by omega
  have hstep (k : ℕ) (hk : k < w.length) : P k < P (k + 1) := by
    show AlmostBorder.prefixSum (letters w) k < AlmostBorder.prefixSum (letters w) (k + 1)
    rw [AlmostBorder.prefixSum_succ]
    exact Nat.lt_add_of_pos_right (hpos k hk)
  have hless (k : ℕ) (hk : k < w.length) : P k < σ :=
    (AlmostBorder.lt_of_step_lt hstep hk le_rfl).trans_eq hσ
  have hz := Nat.mod_lt z hA
  rw [phase_content hA hσ]
  change ((P (z % w.length) : ℕ) : ZMod σ) = (P i : ZMod σ) ↔ z % w.length = i
  constructor
  · intro he
    have he' := congrArg ZMod.val he
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hless _ hz),
      Nat.mod_eq_of_lt (hless _ hi)] at he'
    rcases lt_trichotomy (z % w.length) i with h | h | h
    · exact ((AlmostBorder.lt_of_step_lt hstep h hi.le).ne he').elim
    · exact h
    · exact ((AlmostBorder.lt_of_step_lt hstep h hz.le).ne he'.symm).elim
  · intro h
    rw [h]

private theorem positionFiber_card {w : List ℕ} {c σ i : ℕ} [NeZero σ] {H : Finset ℕ}
    (hH : H ⊆ Ioo 0 c) (hσ : totalSpan w = σ) (hpos : ∀ z < w.length, 0 < letters w z)
    (hi : i < w.length) :
    (positionFiber w c H σ (AlmostBorder.prefixSum (letters w) i)).card =
      if i = 0 then c - H.card else c := by
  let A := w.length
  let s := (range c).filter fun k => i ≠ 0 ∨ k ∉ H
  have hA : 0 < A := hi.pos
  have hcard : s.card = if i = 0 then c - H.card else c := by
    have hsub : H ⊆ range c := fun k hk => mem_range.mpr (mem_Ioo.mp (hH hk)).2
    by_cases h : i = 0
    · have he : s = range c \ H := by ext k; simp [s, h]
      rw [he, card_sdiff_of_subset hsub, card_range, ite_eq_left h]
    · simp [s, h]
  rw [← hcard]
  symm
  apply card_nbij (fun k => k * A + i)
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_filter.mp hk
    have hk' := mem_range.mp hk₁
    have hN : k * A + i < c * A := by
      have h := Nat.mul_le_mul_right A (Nat.succ_le_of_lt hk')
      rw [Nat.succ_mul] at h
      omega
    have hmod : (k * A + i) % A = i := Nat.mul_add_mod_of_lt hi
    refine mem_filter.mpr ⟨mem_range.mpr hN, ⟨hN.le, ?_⟩,
      (phase_content_iff hi hσ hpos _).mpr hmod⟩
    intro j hj he
    have h₀ := congrArg (· % A) he
    rw [hmod] at h₀
    have hi₀ : i = 0 := by
      change (j * A) % A = i at h₀
      simpa using h₀.symm
    have hkj : j = k := (mul_left_injective₀ hA.ne') (by simpa only [hi₀, Nat.add_zero] using he)
    exact (hk₂.resolve_left (not_not_intro hi₀)) (hkj ▸ hj)
  · intro k _ j _ he
    exact (mul_left_injective₀ hA.ne') (Nat.add_right_cancel he)
  · intro z hz
    obtain ⟨hz₁, hz₂, hz₃⟩ := mem_filter.mp hz
    have hmod := (phase_content_iff hi hσ hpos z).mp hz₃
    let k := z / A
    have hk : k < c := Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]
      exact mem_range.mp hz₁)
    have he : k * A + i = z := by rw [← hmod]; exact Nat.div_add_mod' _ _
    refine ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, ?_⟩, he⟩
    by_cases hi₀ : i = 0
    · exact Or.inr fun hkH => hz₂.2 k hkH (by simpa only [hi₀, Nat.add_zero] using he)
    · exact Or.inl hi₀

private theorem translate_zero_fiber {w : List ℕ} {c σ R b p : ℕ} [NeZero σ] {H : Finset ℕ}
    (hR : 0 < R) (hb : 0 < b) (hn : c * w.length - H.card = b * R)
    (hp : b * p = c * σ)
    (hW : ∀ i ≤ c * w.length - H.card - R,
      boundaryAt w c H (i + R) = boundaryAt w c H i + p) :
    (rankFiber w c H σ 0).card = (rankFiber w c H σ (p : ZMod σ)).card := by
  let n := c * w.length - H.card
  let W := boundaryAt w c H
  change ∀ i ≤ n - R, W (i + R) = W i + p at hW
  have hn' : n = b * R := hn
  have hRn : R ≤ n := by rw [hn']; exact Nat.le_mul_of_pos_left R hb
  have hdec : (b - 1) * R + R = n := by
    have he : (b - 1).succ = b := by omega
    rw [← Nat.succ_mul, he, hn']
  have hpdec : (b - 1) * p + p = c * σ := by
    have he : (b - 1).succ = b := by omega
    rw [← Nat.succ_mul, he, hp]
  have hiterate (k i : ℕ) (hki : k * R + i ≤ n) : W (k * R + i) = W i + k * p := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : k.succ * R + i = (k * R + i) + R := by rw [Nat.succ_mul]; omega
      change k.succ * R + i ≤ n at hki
      rw [he] at hki
      have hle : k * R + i ≤ n - R := by omega
      rw [he, hW (k * R + i) hle, ih (by omega), Nat.succ_mul, Nat.add_assoc]
  let f := fun i => if i + R < n then i + R else i + R - n
  let g := fun i => if R ≤ i then i - R else n - R + i
  have hf (i : ℕ) (hi : i < n) : f i < n := by dsimp [f]; split <;> omega
  have hg (i : ℕ) (hi : i < n) : g i < n := by dsimp [g]; split <;> omega
  have hgf (i : ℕ) (hi : i < n) : g (f i) = i := by dsimp [f, g]; split_ifs <;> omega
  have hfg (i : ℕ) (hi : i < n) : f (g i) = i := by dsimp [f, g]; split_ifs <;> omega
  have hres (i : ℕ) (hi : i < n) : (W (f i) : ZMod σ) = (W i : ZMod σ) + (p : ZMod σ) := by
    by_cases h : i + R < n
    · change (W (if i + R < n then i + R else i + R - n) : ZMod σ) = _
      rw [ite_eq_left h, hW i (by omega), Nat.cast_add]
    · let j := i + R - n
      have hji : (b - 1) * R + j = i := by dsimp [j]; omega
      have he := hiterate (b - 1) j (hji ▸ hi.le)
      rw [hji] at he
      change (W (if i + R < n then i + R else i + R - n) : ZMod σ) = _
      rw [ite_eq_right h, he, ← Nat.cast_add, Nat.add_assoc, hpdec, Nat.cast_add,
        Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  refine card_nbij' f g ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi₀, hi₁⟩ := mem_filter.mp hi
    have hin : i < n := mem_range.mp hi₀
    exact mem_filter.mpr ⟨mem_range.mpr (hf i hin), by rw [hres i hin, hi₁, zero_add]⟩
  · intro i hi
    obtain ⟨hi₀, hi₁⟩ := mem_filter.mp hi
    have hin : i < n := mem_range.mp hi₀
    have hgi := hg i hin
    refine mem_filter.mpr ⟨mem_range.mpr hgi, ?_⟩
    have he := hres (g i) hgi
    rw [hfg i hin, hi₁] at he
    change (W (g i) : ZMod σ) = 0
    exact add_right_cancel (he.symm.trans (zero_add _).symm)
  · intro i hi
    exact hgf i (mem_range.mp (mem_filter.mp hi).1)
  · intro i hi
    exact hfg i (mem_range.mp (mem_filter.mp hi).1)

private theorem target_unfused {w : List ℕ} {a b g R : ℕ} {H : Finset ℕ}
    (hb : 0 < b) (hcop : Nat.Coprime a b) (hb₂ : 2 ≤ b)
    (hA : 0 < w.length) (hg : 0 < g) (hH : H ⊆ Ioo 0 a) (hσ : totalSpan w = b * g)
    (hpos : ∀ i < w.length, 0 < letters w i) (hR : 0 < R)
    (hn : a * w.length - H.card = b * R)
    (hW : ∀ i ≤ a * w.length - H.card - R,
      boundaryAt w a H (i + R) = boundaryAt w a H i + a * g) : H = ∅ := by
  let σ := b * g
  have : NeZero σ := ⟨(Nat.mul_pos hb hg).ne'⟩
  have hnonzero : ((a * g : ℕ) : ZMod σ) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    simp only [ZMod.val_natCast, ZMod.val_zero] at hv
    change (a * g) % (b * g) = 0 at hv
    rw [Nat.mul_mod_mul_right] at hv
    have hdiv := Nat.dvd_of_mod_eq_zero ((Nat.mul_eq_zero.mp hv).resolve_right hg.ne')
    have hbb := Nat.Coprime.coprime_dvd_left hdiv hcop
    rw [Nat.coprime_self] at hbb
    omega
  have hWR : boundaryAt w a H R = a * g := by
    have h := hW 0 (Nat.zero_le _)
    rw [Nat.zero_add, boundary_zero hA hH, Nat.zero_add] at h
    exact h
  let z := indexCut w.length a H R
  let i := z % w.length
  have hi : i < w.length := Nat.mod_lt _ hA
  have hphase := phase_content (σ := σ) hA hσ z
  change (boundaryAt w a H R : ZMod σ) =
    (AlmostBorder.prefixSum (letters w) i : ZMod σ) at hphase
  rw [hWR] at hphase
  have hi₀ : i ≠ 0 := by
    intro h
    apply hnonzero
    simpa [h, AlmostBorder.prefixSum] using hphase
  have hfiber := translate_zero_fiber (w := w) (H := H) (σ := σ) (p := a * g)
    hR hb hn (by dsimp [σ]; ring) hW
  rw [rankFiber_card _ hA hH, rankFiber_card _ hA hH, hphase] at hfiber
  have hzero : (positionFiber w a H σ 0).card = a - H.card := by
    simpa [AlmostBorder.prefixSum] using
      (positionFiber_card (c := a) (H := H) hH hσ hpos (i := 0) hA)
  rw [hzero, positionFiber_card hH hσ hpos hi, ite_eq_right hi₀] at hfiber
  have ha : 0 < a := Nat.pos_of_ne_zero fun h => by
    subst a
    exact (Nat.mul_pos hb hR).ne' (by simpa using hn.symm)
  have hempty : H.card = 0 := by omega
  exact card_eq_zero.mp hempty

private theorem column_forces_column {w u : List ℕ} {a b g : ℕ} {F H : Finset ℕ}
    (_ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (h : Comparison w u a b g F H)
    (hF : F = ∅) : H = ∅ := by
  subst F
  have hRSource : w.length ≤ b * w.length := Nat.le_mul_of_pos_left _ (by omega)
  have hn : a * u.length - H.card = b * w.length := by simpa using h.same_count.symm
  obtain ⟨v, μ, hsw, hsu⟩ := h.same_selected w.length h.source_pos (by simpa using hRSource)
  obtain ⟨hμ, hspan⟩ := selected_unfused_copy h.source_pos (by omega) hsw
  have hM : windowMax (letters u) u.length a H w.length = a * g :=
    (h.same_max w.length).symm.trans (hspan.trans h.source_total)
  have hall := all_max_of_selected h.candidate_pos h.candidate_internal
    (hn.symm ▸ hRSource) hsu (by rw [hn, hμ]) hM
  refine target_unfused (by omega) hcop hb h.candidate_pos h.scale_pos
    h.candidate_internal h.candidate_total (fun i hi => ?_) h.source_pos hn hall
  have hp : 0 < u.getD (i % u.length) 0 := h.candidate_letters i
  simpa only [Nat.mod_eq_of_lt hi] using hp

/-- In a primitive comparison a column reading on either side forces a column reading on the
other side. No equality of unfiltered maximizing counts is used. -/
theorem empty_fusions_iff {w u : List ℕ} {a b g : ℕ} {F H : Finset ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (h : Comparison w u a b g F H) : F = ∅ ↔ H = ∅ := by
  refine ⟨column_forces_column ha hb hcop h, ?_⟩
  have h' : Comparison u w b a g H F := by
    refine ⟨h.candidate_pos, h.source_pos, h.scale_pos, h.candidate_internal, h.source_internal,
      h.candidate_total, h.source_total, h.candidate_letters, h.source_letters, h.same_count.symm,
      fun j => (h.same_max j).symm, ?_⟩
    intro j hj hjn
    rw [← h.same_count] at hjn
    obtain ⟨v, μ, hs, hs'⟩ := h.same_selected j hj hjn
    exact ⟨v, μ, hs', hs⟩
  exact column_forces_column hb ha hcop.symm h'

open SkewGluing in
private theorem column_iff_no_fusions {D : Diagram} (hD : GaugeExample.IsRibbon D) :
    IsColumnDiagram D ↔ horizontalEdges D = ∅ := by
  constructor
  · rintro ⟨r, hr⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hki, hn⟩ := mem_sdiff.mp hk
    apply hn
    obtain ⟨hk₀, hk₁⟩ := mem_Ioo.mp hki
    apply SkewRibbonPeriod.mem_ribbonCuts.mpr
    refine ⟨⟨hk₀, by simpa only [SkewRibbonPeriod.IsRibbon.card_eq_span hD]⟩, ?_⟩
    rintro ⟨x, hx, -, he⟩
    have h₁ := hr x hx
    have h₂ := hr (x + (0, 1)) he
    change x.2 + 1 = r at h₂
    omega
  · intro h
    have noEast (x : ℤ × ℤ) (hx : x ∈ D) (he : x + (0, 1) ∈ D) : False := by
      let k := (content x - minContent D + 1).toNat
      have hc : minContent D ≤ content x := minContent_le (mem_image_of_mem _ hx)
      have hk : (k : ℤ) = content x - minContent D + 1 := by dsimp [k]; omega
      have he' : content (x + (0, 1)) = content x + 1 := by rw [SkewGluing.content_add]; rfl
      have hmax : content (x + (0, 1)) ≤ maxContent D := le_maxContent (mem_image_of_mem _ he)
      have hspan := span_eq_of_isConnectedSkew hD.1
      have hkI : k ∈ Ioo 0 (SkewGluing.span D) := mem_Ioo.mpr ⟨by omega, by omega⟩
      have hcut : k ∉ SkewRibbonPeriod.ribbonCuts D := fun hm =>
        (SkewRibbonPeriod.mem_ribbonCuts.mp hm).2 ⟨x, hx, by omega, he⟩
      have hmem : k ∈ horizontalEdges D := mem_sdiff.mpr ⟨hkI, hcut⟩
      rw [h] at hmem
      exact notMem_empty _ hmem
    obtain ⟨x, hx⟩ := hD.1.2.1
    refine ⟨x.2, fun y hy => ?_⟩
    have hpath := hD.1.2.2 x hx y hy
    induction hpath with
    | refl => rfl
    | @tail z y hpath hzy ih =>
      have e : y.2 = z.2 := by
        rcases cellAdj_iff.mp hzy.2.2 with hxy | hxy
        · rcases hxy.2 with hyz | hzy'
          · exact (noEast y hzy.2.1 (by
              have he : y + ((0 : ℤ), (1 : ℤ)) = z := Prod.ext
                (by change y.1 + 0 = z.1; omega) (by change y.2 + 1 = z.2; omega)
              rw [he]
              exact hzy.1)).elim
          · exact (noEast z hzy.1 (by
              have he : z + ((0 : ℤ), (1 : ℤ)) = y := Prod.ext
                (by change z.1 + 0 = y.1; omega) (by change z.2 + 1 = y.2; omega)
              rw [he]
              exact hzy.2.1)).elim
        · exact hxy.1.symm
      exact e.trans (ih hzy.1)

open SkewGluing in
theorem row_iff_anti_column (D : Diagram) : IsRowDiagram D ↔ IsColumnDiagram (antitranspose D) := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨-r, fun x hx => ?_⟩
    have h := hr _ (mem_antitranspose'.mp hx)
    change -x.2 = r at h
    omega
  · intro h
    have hr := isRowDiagram_antitranspose h
    rwa [antitranspose_antitranspose] at hr

open SkewGluing in
private theorem ribbon_anti {D : Diagram} (hD : GaugeExample.IsRibbon D) :
    GaugeExample.IsRibbon (antitranspose D) := by
  apply SkewRibbonPeriod.isRibbon_of_card_eq_span (isConnectedSkew_antitranspose hD.1)
  rw [card_antitranspose, span_antitranspose, SkewRibbonPeriod.IsRibbon.card_eq_span hD]

open SkewGluing in
theorem actual_empty_anti {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalEmpty) (hD : IsConnectedSkew D) :
    antitranspose (ω.compose D) = (emptyMarkH (antitranspose ω.E)).compose (antitranspose D) := by
  conv_lhs => rw [MarkedInner.eq_emptyMarkH hω.isEmptyMark]
  have hE := hω.1.1.1
  rw [MarkedInner.antitranspose_compose_of_isLegal (emptyMarkH_isLegal hE) hD,
    emptyMarkH_anti hE]
  have he := compose_emptyMarks_antitranspose (D := antitranspose D)
    (isConnectedSkew_antitranspose hD).2.1 (antitranspose ω.E)
  rw [antitranspose_antitranspose] at he
  exact he.symm

/-- Primitive Schur-equal empty ribbon compositions have parallel line outers. The proof
derives the selected atom data in both orientations from the two actual compositions. -/
theorem nonparallel_lcm {ω η : SkewGluing.MarkedInner} {D C : SkewGluing.Diagram} {a b g : ℕ}
    (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
    (hD : SkewGluing.GaugeExample.IsRibbon D) (hC : SkewGluing.GaugeExample.IsRibbon C)
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hDb : D.card = b) (hCa : C.card = a)
    (hE : SkewGluing.span ω.E = a * g) (hU : SkewGluing.span η.E = b * g)
    (he : SkewGluing.cellSchur (ω.compose D) = SkewGluing.cellSchur (η.compose C)) :
    (SkewGluing.IsColumnDiagram D ∧ SkewGluing.IsColumnDiagram C) ∨
      (SkewGluing.IsRowDiagram D ∧ SkewGluing.IsRowDiagram C) := by
  have ha : 2 ≤ a := by omega
  have hDspan : SkewGluing.span D = b := (SkewRibbonPeriod.IsRibbon.card_eq_span hD).symm.trans hDb
  have hCspan : SkewGluing.span C = a := (SkewRibbonPeriod.IsRibbon.card_eq_span hC).symm.trans hCa
  obtain ⟨w, u, h⟩ := comparison_of_cellSchur_eq hω hη hD hC hDspan hCspan hE hU he
  have hno := empty_fusions_iff ha hb hcop h
  by_cases hC₀ : horizontalEdges C = ∅
  · exact Or.inl ⟨(column_iff_no_fusions hD).mpr (hno.mpr hC₀),
      (column_iff_no_fusions hC).mpr hC₀⟩
  have hCpos : 0 < (horizontalEdges C).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hC₀)
  have hCbound : (horizontalEdges C).card ≤ a - 1 := by
    simpa only [Nat.card_Ioo, Nat.sub_zero] using card_le_card h.candidate_internal
  by_cases hCfull : (horizontalEdges C).card = a - 1
  · let D' := SkewGluing.antitranspose D
    let C' := SkewGluing.antitranspose C
    let ω' := SkewGluing.emptyMarkH (SkewGluing.antitranspose ω.E)
    let η' := SkewGluing.emptyMarkH (SkewGluing.antitranspose η.E)
    have hD' : SkewGluing.GaugeExample.IsRibbon D' := ribbon_anti hD
    have hC' : SkewGluing.GaugeExample.IsRibbon C' := ribbon_anti hC
    have hc' : horizontalEdges C' = ∅ := by
      change horizontalEdges (SkewGluing.antitranspose C) = ∅
      rw [horizontalEdges_antitranspose hC, hCspan, ← card_eq_zero,
        card_sdiff_of_subset h.candidate_internal, Nat.card_Ioo, Nat.sub_zero, hCfull, Nat.sub_self]
    have hω' : ω'.IsLegalEmpty := SkewGluing.MarkedInner.emptyH_legalEmpty
      (SkewGluing.isConnectedSkew_antitranspose hω.1.1.1)
    have hη' : η'.IsLegalEmpty := SkewGluing.MarkedInner.emptyH_legalEmpty
      (SkewGluing.isConnectedSkew_antitranspose hη.1.1.1)
    have hD'' : SkewGluing.span D' = b := SkewGluing.span_antitranspose.trans hDspan
    have hC'' : SkewGluing.span C' = a := SkewGluing.span_antitranspose.trans hCspan
    have hE' : SkewGluing.span ω'.E = a * g := SkewGluing.span_antitranspose.trans hE
    have hU' : SkewGluing.span η'.E = b * g := SkewGluing.span_antitranspose.trans hU
    have he' : SkewGluing.cellSchur (ω'.compose D') = SkewGluing.cellSchur (η'.compose C') := by
      have hcomp : SkewGluing.antitranspose (ω.compose D) = ω'.compose D' := actual_empty_anti hω hD.1
      have hcomp' : SkewGluing.antitranspose (η.compose C) = η'.compose C' := actual_empty_anti hη hC.1
      rw [← hcomp, ← hcomp', SkewGluing.cellSchur_antitranspose, SkewGluing.cellSchur_antitranspose, he]
    obtain ⟨w', u', h'⟩ := comparison_of_cellSchur_eq hω' hη' hD' hC' hD'' hC'' hE' hU' he'
    have hd' := (empty_fusions_iff ha hb hcop h').mpr hc'
    exact Or.inr ⟨(row_iff_anti_column D).mpr ((column_iff_no_fusions hD').mpr hd'),
      (row_iff_anti_column C).mpr ((column_iff_no_fusions hC').mpr hc')⟩
  · exact (nonparallel_nonlinear_cellSchur_ne hω hη hD hC hab hb hcop hDb hCa hE hU hCpos
      (lt_of_le_of_ne hCbound hCfull) he).elim

end SkewPeriodComparison.PrimitiveLineOuter
