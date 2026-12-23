/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TotalsThreshold.lean (dependency closure of the cell admission)
import SkewRestorationClock.Ribbon.RankLists
import SkewRestorationClock.Cell.UniqTotalsCount

/-!
# Cap split lower bound and mate initial-count upper bounds from `lem:threshold`

Formalizes the combinatorial core of `shields-2026-skew-restoration-clock.tex`, «Heads»
(`lem:unique-end`) and «Admitting a mark on a single copy» (`prop:admission`): "The first product
order `m + 1` is at `c` by `lem:threshold`, including `m = 0`. ... No mate initial list can have
`m + 1` starts before `c`, and their total is `2m + 1`."

* `source_cap_total_and_split`: when the two initial start lists of the source reflect into each
  other on `(0, c)` and exactly one contains `c`, their combined count on `[0, w]` is `2m + 1`
  and every split `i + j = m + 1` of the full source start lists has sum at least `c`.
* `mate_Ioo_card_le_of_first_degree`: given the first-degree comparison of `lem:threshold`
  (`first_degree_enum_mate` or `first_degree_enum_mate_unit`) and the source split lower bound at
  `m + 1`, neither mate initial list has more than `m` starts strictly between `0` and `c`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open Finset SkewRestorationClock.Ribbon

/-- When `0 ∉ S`, filtering `S` below `c` equals filtering `Ioo 0 c` by membership in `S`. -/
theorem filter_lt_eq_Ioo_filter {S : Finset ℕ} {c : ℕ} (h0 : 0 ∉ S) :
    S.filter (· < c) = (Ioo 0 c).filter (· ∈ S) := by
  ext t
  simp only [mem_filter, mem_Ioo]
  constructor
  · rintro ⟨htS, htc⟩
    have ht0 : t ≠ 0 := fun h => h0 (h ▸ htS)
    exact ⟨⟨by omega, htc⟩, htS⟩
  · rintro ⟨⟨-, htc⟩, htS⟩
    exact ⟨htS, htc⟩

/-- Reflected membership on `(0, c)` gives equal counts on `(0, c)`. -/
theorem card_Ioo_eq_of_reflect {SA SB : Finset ℕ} {c : ℕ}
    (href : ∀ a, 0 < a → a < c → (a ∈ SA ↔ c - a ∈ SB)) :
    ((Ioo 0 c).filter (· ∈ SB)).card = ((Ioo 0 c).filter (· ∈ SA)).card := by
  refine Finset.card_bij' (fun y _ => c - y) (fun x _ => c - x) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_Ioo] at hy ⊢
    obtain ⟨⟨h0, h1⟩, h2⟩ := hy
    have hsub := href (c - y) (by omega) (by omega)
    rw [show c - (c - y) = y by omega] at hsub
    exact ⟨⟨by omega, by omega⟩, hsub.mpr h2⟩
  · intro x hx
    simp only [mem_filter, mem_Ioo] at hx ⊢
    obtain ⟨⟨h0, h1⟩, h2⟩ := hx
    exact ⟨⟨by omega, by omega⟩, (href x h0 h1).mp h2⟩
  · intro y hy
    simp only [mem_filter, mem_Ioo] at hy
    omega
  · intro x hx
    simp only [mem_filter, mem_Ioo] at hx
    omega

/-- **Source cap total `2m' + 1` and split lower bound `c ≤ x i + x' j` at `k = m' + 1`.** -/
theorem source_cap_total_and_split {SA SB : Finset ℕ} {c w q q' : ℕ} {x x' : ℕ → ℕ}
    (hc : 1 ≤ c) (hcw : c ≤ w) (hA0 : 0 ∉ SA) (hB0 : 0 ∉ SB)
    (hAle : ∀ a ∈ SA, a < w + 1 → a ≤ c) (hBle : ∀ b ∈ SB, b < w + 1 → b ≤ c)
    (href : ∀ a, 0 < a → a < c → (a ∈ SA ↔ c - a ∈ SB))
    (hone : (c ∈ SA ∧ c ∉ SB) ∨ (c ∉ SA ∧ c ∈ SB))
    (hEx : Enum SA q x) (hEx' : Enum SB q' x') (hx0 : x 0 = 0) (hx0' : x' 0 = 0) :
    let m' := ((Ioo 0 c).filter (· ∈ SA)).card
    (SA.filter (· < w + 1)).card + (SB.filter (· < w + 1)).card = 2 * m' + 1 ∧
      ∀ i j, i + j = m' + 1 → i ≤ q → j ≤ q' → c ≤ x i + x' j := by
  classical
  intro m'
  have hBm : ((Ioo 0 c).filter (· ∈ SB)).card = m' := card_Ioo_eq_of_reflect href
  have hAf0 : 0 ∉ SA.filter (· < w + 1) := fun h => hA0 (mem_filter.mp h).1
  have hBf0 : 0 ∉ SB.filter (· < w + 1) := fun h => hB0 (mem_filter.mp h).1
  have hAfle : ∀ a ∈ SA.filter (· < w + 1), a ≤ c := fun a ha =>
    hAle a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have hBfle : ∀ b ∈ SB.filter (· < w + 1), b ≤ c := fun b hb =>
    hBle b (mem_filter.mp hb).1 (mem_filter.mp hb).2
  have hAsplit := card_split_of_le hc hAf0 hAfle
  have hBsplit := card_split_of_le hc hBf0 hBfle
  have hIooA : (Ioo 0 c).filter (· ∈ SA.filter (· < w + 1)) = (Ioo 0 c).filter (· ∈ SA) := by
    ext t
    simp only [mem_filter, mem_Ioo]
    exact ⟨fun ⟨h, h2, _⟩ => ⟨h, h2⟩, fun ⟨h, h2⟩ => ⟨h, h2, by omega⟩⟩
  have hIooB : (Ioo 0 c).filter (· ∈ SB.filter (· < w + 1)) = (Ioo 0 c).filter (· ∈ SB) := by
    ext t
    simp only [mem_filter, mem_Ioo]
    exact ⟨fun ⟨h, h2, _⟩ => ⟨h, h2⟩, fun ⟨h, h2⟩ => ⟨h, h2, by omega⟩⟩
  rw [hIooA] at hAsplit
  rw [hIooB, hBm] at hBsplit
  have htot : (SA.filter (· < w + 1)).card + (SB.filter (· < w + 1)).card = 2 * m' + 1 := by
    rcases hone with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : c ∈ SA.filter (· < w + 1) := mem_filter.mpr ⟨h1, by omega⟩
      have h2' : c ∉ SB.filter (· < w + 1) := fun h => h2 (mem_filter.mp h).1
      simp only [h1', h2', ite_true, ite_false] at hAsplit hBsplit
      omega
    · have h1' : c ∉ SA.filter (· < w + 1) := fun h => h1 (mem_filter.mp h).1
      have h2' : c ∈ SB.filter (· < w + 1) := mem_filter.mpr ⟨h2, by omega⟩
      simp only [h1', h2', ite_true, ite_false] at hAsplit hBsplit
      omega
  refine ⟨htot, fun i j hij hi hj => ?_⟩
  by_contra hlt
  push Not at hlt
  set A0 := (Ioo 0 c).filter (· ∈ SA) with hA0def
  have hx_le : ∀ a b, 1 ≤ a → a ≤ b → b ≤ q → x a ≤ x b := fun a b ha hab hbq => by
    rcases hab.lt_or_eq with h | rfl
    · exact (hEx.1 a b ha h hbq).le
    · exact le_rfl
  have hx'_le : ∀ a b, 1 ≤ a → a ≤ b → b ≤ q' → x' a ≤ x' b := fun a b ha hab hbq => by
    rcases hab.lt_or_eq with h | rfl
    · exact (hEx'.1 a b ha h hbq).le
    · exact le_rfl
  set U := (Icc 1 i).image x with hUdef
  set V := ((Icc 1 j).image x').image (fun y => c - y) with hVdef
  have hUsub : U ⊆ A0 := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨ha1, hai⟩ := mem_Icc.mp ha
    have hmem : x a ∈ SA := hEx.mem ha1 (by omega)
    have hpos : 0 < x a := by
      have : x a ≠ 0 := fun h => hA0 (h ▸ hmem)
      omega
    have hle : x a ≤ x i := hx_le a i ha1 hai hi
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hpos, by omega⟩, hmem⟩
  have hVsub : V ⊆ A0 := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨hb1, hbj⟩ := mem_Icc.mp hb
    have hmem : x' b ∈ SB := hEx'.mem hb1 (by omega)
    have hpos : 0 < x' b := by
      have : x' b ≠ 0 := fun h => hB0 (h ▸ hmem)
      omega
    have hle : x' b ≤ x' j := hx'_le b j hb1 hbj hj
    have hltc : x' b < c := by omega
    have hsub := href (c - x' b) (by omega) (by omega)
    rw [show c - (c - x' b) = x' b by omega] at hsub
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, hsub.mpr hmem⟩
  have hUcard : U.card = i := by
    rw [hUdef, card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro a ha b hb hab
      simp only [coe_Icc, Set.mem_Icc] at ha hb
      exact hEx.inj ha.1 (by omega) hb.1 (by omega) hab
  have hVcard : V.card = j := by
    have h1 : ((Icc 1 j).image x').card = j := by
      rw [card_image_of_injOn, Nat.card_Icc]
      · omega
      · intro a ha b hb hab
        simp only [coe_Icc, Set.mem_Icc] at ha hb
        exact hEx'.inj ha.1 (by omega) hb.1 (by omega) hab
    rw [hVdef, card_image_of_injOn, h1]
    intro y₁ hy₁ y₂ hy₂ heq
    simp only [coe_image, coe_Icc, Set.mem_image, Set.mem_Icc] at hy₁ hy₂
    obtain ⟨b₁, ⟨hb₁1, hb₁j⟩, rfl⟩ := hy₁
    obtain ⟨b₂, ⟨hb₂1, hb₂j⟩, rfl⟩ := hy₂
    have hlt₁ : x' b₁ < c :=
      lt_of_le_of_lt (hx'_le b₁ j hb₁1 hb₁j hj) (lt_of_le_of_lt (Nat.le_add_left _ _) hlt)
    have hlt₂ : x' b₂ < c :=
      lt_of_le_of_lt (hx'_le b₂ j hb₂1 hb₂j hj) (lt_of_le_of_lt (Nat.le_add_left _ _) hlt)
    dsimp only at heq
    have hsub := congrArg (c - ·) heq
    rwa [Nat.sub_sub_self hlt₁.le, Nat.sub_sub_self hlt₂.le] at hsub
  have hdisj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro z hzU hzV
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hzU
    obtain ⟨ha1, hai⟩ := mem_Icc.mp ha
    obtain ⟨y, hy, hyz⟩ := mem_image.mp hzV
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨hb1, hbj⟩ := mem_Icc.mp hb
    have hle1 : x a ≤ x i := hx_le a i ha1 hai hi
    have hle2 : x' b ≤ x' j := hx'_le b j hb1 hbj hj
    omega
  have hleA : (U ∪ V).card ≤ A0.card := card_le_card (Finset.union_subset hUsub hVsub)
  have hm' : A0.card = m' := congrArg Finset.card (by ext t; simp [hA0def])
  rw [card_union_of_disjoint hdisj, hUcard, hVcard, hm', hij] at hleA
  exact Nat.not_succ_le_self m' hleA

/-- **Neither mate initial list has more than `m'` starts strictly between `0` and `c`.** -/
theorem mate_Ioo_card_le_of_first_degree {SH SH' : Finset ℕ}
    {q q' q₃ q₄ m c m' : ℕ} {x x' x₃ x₄ : ℕ → ℕ}
    (hcm : c ≤ m) (hH0 : 0 ∉ SH) (hH0' : 0 ∉ SH')
    (hEx₃ : Enum SH q₃ x₃) (hEx₄ : Enum SH' q₄ x₄) (hx03 : x₃ 0 = 0) (hx04 : x₄ 0 = 0)
    (hsrc : ∀ i j, i + j = m' + 1 → i ≤ q → j ≤ q' → c ≤ x i + x' j)
    (hfd : ∀ k, k ≤ q₃ + q₄ → ∃ i₁ j₁, i₁ + j₁ = k ∧ i₁ ≤ q₃ ∧ j₁ ≤ q₄ ∧
      (∀ i j, i + j = k → i ≤ q₃ → j ≤ q₄ → x₃ i₁ + x₄ j₁ ≤ x₃ i + x₄ j) ∧
      (x₃ i₁ + x₄ j₁ ≤ m → k ≤ q + q' ∧ ∃ i₀ j₀, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
        x i₀ + x' j₀ = x₃ i₁ + x₄ j₁ ∧
        ∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j)) :
    ((Ioo 0 c).filter (· ∈ SH)).card ≤ m' ∧ ((Ioo 0 c).filter (· ∈ SH')).card ≤ m' := by
  constructor
  · by_contra hgt
    push Not at hgt
    obtain ⟨N, hNq, hNcard, hNiff⟩ := hEx₃.below c
    rw [filter_lt_eq_Ioo_filter hH0] at hNcard
    have hmN : m' + 1 ≤ N := by omega
    have hmq : m' + 1 ≤ q₃ := le_trans hmN hNq
    have hxlt : x₃ (m' + 1) < c := (hNiff (m' + 1) (by omega) hmq).mpr hmN
    obtain ⟨i₁, j₁, -, -, -, hmin, hmatch⟩ := hfd (m' + 1) (by omega)
    have hle : x₃ i₁ + x₄ j₁ ≤ x₃ (m' + 1) + x₄ 0 :=
      hmin (m' + 1) 0 (by omega) hmq (Nat.zero_le _)
    rw [hx04, add_zero] at hle
    obtain ⟨-, i₀, j₀, hij₀, hi₀, hj₀, heq, -⟩ := hmatch (by omega)
    have hge := hsrc i₀ j₀ hij₀ hi₀ hj₀
    omega
  · by_contra hgt
    push Not at hgt
    obtain ⟨N, hNq, hNcard, hNiff⟩ := hEx₄.below c
    rw [filter_lt_eq_Ioo_filter hH0'] at hNcard
    have hmN : m' + 1 ≤ N := by omega
    have hmq : m' + 1 ≤ q₄ := le_trans hmN hNq
    have hxlt : x₄ (m' + 1) < c := (hNiff (m' + 1) (by omega) hmq).mpr hmN
    obtain ⟨i₁, j₁, -, -, -, hmin, hmatch⟩ := hfd (m' + 1) (by omega)
    have hle : x₃ i₁ + x₄ j₁ ≤ x₃ 0 + x₄ (m' + 1) :=
      hmin 0 (m' + 1) (by omega) (Nat.zero_le _) hmq
    rw [hx03, zero_add] at hle
    obtain ⟨-, i₀, j₀, hij₀, hi₀, hj₀, heq, -⟩ := hmatch (by omega)
    have hge := hsrc i₀ j₀ hij₀ hi₀ hj₀
    omega

end SkewRestorationClock.Cell
