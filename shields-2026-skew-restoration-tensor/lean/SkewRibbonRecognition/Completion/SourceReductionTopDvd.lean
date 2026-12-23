-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTopDvd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTopDvd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTopDvd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTopEntry
import SkewRibbonRecognition.Completion.SourceReductionPivotCoeff

/-!
# The top part of `G_k` is divisible by `C^k`

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): at pivot weight exactly `k` "no mixed-sector entry can attain its cost.  Within
the balanced private sector, a strictly forward block entry cannot close a permutation; each of its
`k` diagonal blocks therefore contributes its entire determinant `C`", and `Top_k G_k = C^k Ψ_k`.

With the doubled potentials of `pot`, the private blocks are the odd levels `1, 3, …, 2k - 1`.
The key `topKey` sends a label of odd level `a` to `2k + 1 - a` and every other label to `0`.  The
leading entry from a row to a column of strictly smaller key vanishes (`topEntry_key_zero`), the key
classes of the two native lists have the same sizes, and the class of key `2k + 1 - a` is the native
block `a`, whose determinant is `C` (`topEntry_same`).  Hence `C ^ k ∣ Top G_k`
(`C_pow_dvd_ztop_insG`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset SkewGluing SkewRibbonRecognition.Comparison

/-- The block key: `2 k + 1 - pot x` on odd potentials and `0` on even ones. -/
def topKey (r v : ℤ) (k : ℕ) (x : ℤ) : ℕ :=
  if pot r v x % 2 = 1 then (2 * (k : ℤ) + 1 - pot r v x).toNat else 0

theorem topEntry_key_zero (r v : ℤ) (hr : 0 < r) (k : ℕ) (x y : ℤ)
    (h : topKey r v k y < topKey r v k x) : topEntry r v x y = 0 := by
  unfold topKey at h
  by_cases hx : pot r v x % 2 = 1
  · by_cases hy : pot r v y % 2 = 1
    · rw [if_pos hx, if_pos hy] at h
      have hlt : pot r v x < pot r v y := by omega
      exact topEntry_neg r v x y (by
        by_contra hge; push Not at hge
        have := pot_mono (v := v) hr hge
        omega)
    · exact topEntry_odd r v x y (by omega)
  · rw [if_neg hx] at h; omega

section fibers

variable {r v : ℤ} {Sp Sm : Finset ℤ}

theorem mem_T_pot (hr : 0 < r) (hv : v < r) (hv0 : 0 ≤ v) (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v)
    (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1) (k : ℕ) {e : ℤ} (he0 : 0 ≤ pot r v e)
    (he : pot r v e ≤ 2 * k) {x : ℤ} (hx : x ∈ insert e (chainUnion (nativeBlock r Sp Sm) (2 * k + 1))) :
    0 ≤ pot r v x ∧ pot r v x ≤ 2 * k := by
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact ⟨he0, he⟩
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
    have := pot_nativeBlock hr hv hv0 hp hm a x hxa
    have := Finset.mem_range.1 ha
    omega

theorem fiber_eq (hr : 0 < r) (hv : v < r) (hv0 : 0 ≤ v) (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v)
    (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1) (k : ℕ) {e : ℤ} (he : pot r v e % 2 = 0) {c : ℕ}
    (hc0 : c ≠ 0) (hc : c < 2 * k + 2) :
    (insert e (chainUnion (nativeBlock r Sp Sm) (2 * k + 1))).filter (topKey r v k · = c) =
      if c % 2 = 0 then nativeBlock r Sp Sm (2 * k + 1 - c) else ∅ := by
  ext x
  rw [Finset.mem_filter, Finset.mem_insert]
  have hpn := pot_nativeBlock hr hv hv0 hp hm
  split_ifs with hce
  · constructor
    · rintro ⟨hx | hx, hk⟩
      · subst hx; unfold topKey at hk; rw [if_neg (by omega)] at hk; omega
      · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
        have h1 := hpn a x hxa
        have ha' := Finset.mem_range.1 ha
        unfold topKey at hk
        rw [h1] at hk
        by_cases hodd : (a : ℤ) % 2 = 1
        · rw [if_pos hodd] at hk
          have : a = 2 * k + 1 - c := by omega
          rw [← this]; exact hxa
        · rw [if_neg hodd] at hk; omega
    · intro hx
      have hxb := nativeBlock_bounds hv hp hm (2 * k + 1 - c) x hx
      have h1 := hpn (2 * k + 1 - c) x hx
      refine ⟨Or.inr (Finset.mem_biUnion.2 ⟨2 * k + 1 - c, Finset.mem_range.2 (by omega), hx⟩), ?_⟩
      unfold topKey
      rw [h1, if_pos (by omega)]
      omega
  · refine iff_of_false ?_ (Finset.notMem_empty x)
    rintro ⟨hx | hx, hk⟩
    · subst hx; unfold topKey at hk; rw [if_neg (by omega)] at hk; omega
    · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
      have h1 := hpn a x hxa
      have ha' := Finset.mem_range.1 ha
      unfold topKey at hk
      rw [h1] at hk
      by_cases hodd : (a : ℤ) % 2 = 1
      · rw [if_pos hodd] at hk; omega
      · rw [if_neg hodd] at hk; omega

end fibers

section main

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)

include d hs0 hs hsp ht0 ht htp

/-- **`C^k` divides the top part of `G_k`.** -/
theorem C_pow_dvd_ztop_insG (k : ℕ) :
    jtDet hh Bm Cm ^ k ∣ ztop (pivW r v) (2 * k) (insG hh r Bp Bm Cp Cm s t k) := by
  classical
  have hr : 0 < r := by have := d.hv; have := d.hv0; omega
  obtain ⟨hn1, hn2⟩ := rowk_notmem d hs0 hs hsp ht0 ht htp k
  obtain ⟨hc1, hc2⟩ := rowk_card d hs0 hs hsp ht0 ht htp k
  set I' := insert (r * (k : ℤ) + s) (rowI r Bp Bm k) with hI'
  set C' := insert t (rowI r Cp Cm k) with hC'
  have hcard : I'.card = C'.card := by rw [hc1, hc2]
  have hpρ : pot r v (r * (k : ℤ) + s) = 2 * k := by
    unfold pot
    obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := r * (k : ℤ) + s) (b := r) (r := s) (q := k) hr).2
      ⟨by ring, hs0, by have := d.hv; omega⟩
    rw [e1, e2, if_pos hs]; ring
  have hpγ : pot r v t = 0 := by
    unfold pot
    obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := t) (b := r) (r := t) (q := 0) hr).2
      ⟨by ring, ht0, by have := d.hv; omega⟩
    rw [e1, e2, if_pos ht]; ring
  have hG : insG hh r Bp Bm Cp Cm s t k = jtDet hh I' C' := by
    unfold insG insDet
    simp [hI', hC']
  have hsum : ∑ x ∈ I', pot r v x - ∑ y ∈ C', pot r v y = 2 * k := by
    rw [hI', hC', Finset.sum_insert hn1, Finset.sum_insert hn2]
    have := sum_chain_pot d hr (2 * k + 1)
    unfold rowI
    rw [this, hpρ, hpγ]; ring
  have htop := ztop_jtDet (w := pivW r v) hh (pot r v) I' C' hcard
    (fun x _ y _ => entry_zdeg hr d.hv0 d.hv x y)
  rw [hsum] at htop
  rw [hG, htop]
  have hI0 : ∀ x ∈ I', 0 ≤ pot r v x ∧ pot r v x ≤ 2 * k := fun x hx =>
    mem_T_pot hr d.hv d.hv0 d.hp d.hm k (by omega) (by omega) hx
  have hC0 : ∀ x ∈ C', 0 ≤ pot r v x ∧ pot r v x ≤ 2 * k := fun x hx =>
    mem_T_pot hr d.hv d.hv0 d.hp' d.hm' k (by omega) (by omega) hx
  have hKI : ∀ x ∈ I', topKey r v k x < 2 * k + 2 := fun x hx => by
    have := hI0 x hx; unfold topKey; split_ifs <;> omega
  have hKC : ∀ x ∈ C', topKey r v k x < 2 * k + 2 := fun x hx => by
    have := hC0 x hx; unfold topKey; split_ifs <;> omega
  have hfib : ∀ c, c < 2 * k + 2 → c ≠ 0 →
      (I'.filter (topKey r v k · = c)).card = (C'.filter (topKey r v k · = c)).card := by
    intro c hc hc0
    rw [hI', hC', fiber_eq hr d.hv d.hv0 d.hp d.hm k (by omega) hc0 hc,
      fiber_eq hr d.hv d.hv0 d.hp' d.hm' k (by omega) hc0 hc]
    split_ifs
    · exact d.card_block _
    · rfl
  obtain ⟨u, -, hu⟩ := jtDetGen_blocks (topEntry r v) I' C' (topKey r v k) (2 * k + 2) hKI hKC
    hcard hfib (fun x _ y _ h => topEntry_key_zero r v hr k x y h)
  show _ ∣ jtDetGen (topEntry r v) I' C'
  rw [hu]
  refine Dvd.dvd.mul_left ?_ u
  set E := (Finset.range k).image (fun i => 2 * (i + 1)) with hE
  have hEs : E ⊆ Finset.range (2 * k + 2) := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    have := Finset.mem_range.1 hi
    exact Finset.mem_range.2 (by omega)
  have hblock : ∀ c ∈ E, jtDetGen (topEntry r v) (I'.filter (topKey r v k · = c))
      (C'.filter (topKey r v k · = c)) = jtDet hh Bm Cm := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    have hik := Finset.mem_range.1 hi
    have hc' : 2 * (i + 1) < 2 * k + 2 := by omega
    rw [hI', hC', fiber_eq hr d.hv d.hv0 d.hp d.hm k (by omega) (by omega) hc',
      fiber_eq hr d.hv d.hv0 d.hp' d.hm' k (by omega) (by omega) hc']
    rw [if_pos (by omega), if_pos (by omega)]
    have hpb := pot_nativeBlock hr d.hv d.hv0 d.hp d.hm
    have hpb' := pot_nativeBlock hr d.hv d.hv0 d.hp' d.hm'
    rw [jtDetGen_congr (g' := fun x y => hh (x - y)) (fun x hx y hy => by
      refine topEntry_same hr d.hv0 d.hv ?_
      rw [hpb _ x hx, hpb' _ y hy]), ← jtDet_eq_jtDetGen, jtDet_nativeBlock]
    rw [if_neg (by omega)]
  have hprodE : ∏ c ∈ E, jtDetGen (topEntry r v) (I'.filter (topKey r v k · = c))
      (C'.filter (topKey r v k · = c)) = jtDet hh Bm Cm ^ k := by
    rw [Finset.prod_congr rfl hblock, Finset.prod_const, hE,
      Finset.card_image_of_injective _ (fun a b h => by simp at h; omega), Finset.card_range]
  rw [← Finset.prod_sdiff hEs, hprodE]
  exact Dvd.intro_left _ rfl

end main

end SkewRibbonRecognition
