/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadProfile.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ListsProfile
import SkewRestorationClock.Operators.Diagram
import SkewRestorationClock.Ribbon.SortedSquare

/-!
# The profile of a spanning head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): a head whose selection is a positive component from `0` to `w` is a
whole connected diagram of span `w`.

Increasing column and row lists `c`, `r` of length `n + 1` with `c_{t+1} ≤ r_t`, `c_0 < r_0`, first
column `c_0 = 0` come from a profile `P`: `ξ_i = r_{n-i}`, `ζ_i = c_{n-i}`
(`exists_profile_of_head_lists`); its selected columns and rows are the images of `c` and `r`, its
span is the last row (`head_profile_sets`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon

theorem exists_profile_of_head_lists {n : ℕ} (c r : Fin (n + 1) → ℕ) (hc : StrictMono c)
    (hr : StrictMono r) (hint : ∀ t : Fin n, c t.succ ≤ r t.castSucc) (hpos : c 0 < r 0)
    (hc0 : c 0 = 0) :
    ∃ P : Profile n, (∀ i : Fin (n + 1), P.xi i = (r i.rev : ℤ)) ∧
      ∀ i : Fin (n + 1), P.zeta i = (c i.rev : ℤ) := by
  have hξ : StrictAnti (fun i : Fin (n + 1) => (r i.rev : ℤ)) := fun i j hij => by
    have := hr (Fin.rev_lt_rev.mpr hij)
    show (r j.rev : ℤ) < r i.rev
    exact_mod_cast this
  have hζ : StrictAnti (fun i : Fin (n + 1) => (c i.rev : ℤ)) := fun i j hij => by
    have := hc (Fin.rev_lt_rev.mpr hij)
    show (c j.rev : ℤ) < c i.rev
    exact_mod_cast this
  have hint' : ∀ j : Fin n, (c j.castSucc.rev : ℤ) ≤ (r j.succ.rev : ℤ) := fun j => by
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact_mod_cast hint j.rev
  have hpos' : (c (Fin.last n).rev : ℤ) < (r (Fin.last n).rev : ℤ) := by
    rw [Fin.rev_last]; exact_mod_cast hpos
  obtain ⟨P, hP⟩ := exists_profile_of_lists (fun i : Fin (n + 1) => (r i.rev : ℤ))
    (fun i : Fin (n + 1) => (c i.rev : ℤ)) hξ hζ hint' hpos'
  have hz : ∀ j : Fin (n + 1), P.zeta j = (c j.rev : ℤ) := by
    intro j
    have h1 := hP 0 j
    have h2 := hP 0 (Fin.last n)
    rw [P.zeta_last] at h2
    simp only [Fin.rev_last, hc0] at h2
    omega
  refine ⟨P, fun i => ?_, hz⟩
  have h2 := hP i (Fin.last n)
  rw [P.zeta_last] at h2
  simp only [Fin.rev_last, hc0] at h2
  simpa using h2

/-- The profile of a spanning head: its span is `w` and its selected columns and rows are the lists
`c`, `r` (reversed). -/
theorem head_profile_values {n w : ℕ} (c r : Fin (n + 1) → ℕ) (hc : StrictMono c)
    (hr : StrictMono r) (hint : ∀ t : Fin n, c t.succ ≤ r t.castSucc) (hpos : c 0 < r 0)
    (hc0 : c 0 = 0) (hrw : r (Fin.last n) = w) :
    ∃ P : Profile n, Prof.span P = w ∧
      (∀ i : Fin (n + 1), ((Prof.colIdx P i : Fin (Prof.span P + 1)) : ℕ) = c i.rev) ∧
      ∀ i : Fin (n + 1), ((Prof.rowIdx P i : Fin (Prof.span P + 1)) : ℕ) = r i.rev := by
  obtain ⟨P, hx, hz⟩ := exists_profile_of_head_lists c r hc hr hint hpos hc0
  have hspan : Prof.span P = w := by
    simp only [Prof.span, hx, Fin.rev_zero, hrw, Int.toNat_natCast]
  refine ⟨P, hspan, fun i => ?_, fun i => ?_⟩
  · simp only [Prof.colIdx, hz, Int.toNat_natCast]
  · simp only [Prof.rowIdx, hx, Int.toNat_natCast]

/-- A padded inverse of the full selection of a profile is `fullPaddedInverse`; the proper square is
the one with the corner seats deleted. -/
theorem head_eq_fullPaddedInverse {n : ℕ} (P : Profile n)
    {Lh : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat (Prof.span P) jtSeries) Lh
      (insert 0 (Finset.univ.image (Prof.properCol P)))
      (insert (Fin.last (Prof.span P)) (Finset.univ.image (Prof.properRow P)))) :
    Lh = Prof.fullPaddedInverse P :=
  hL.unique (Prof.isPaddedInverse_fullPaddedInverse P)

/-- **The head's sorted lists.**  A sorted pairing `e` of the selection of a head with the extreme
pair `0 ∈ C`, `w ∈ I`, `w > 0`, in which the only start is the column `0` (one positive component
from `0` to `w`), gives increasing lists `c`, `r` with `c_{t+1} ≤ r_t`, `c_0 = 0 < r_0`,
`r_n = w`, enumerating `C` and the rows paired to it. -/
theorem head_lists {w : ℕ} (hw : 0 < w) {C I : Finset (Fin (w + 1))} (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((e c : Fin (w + 1)) : ℕ) < ((e d : Fin (w + 1)) : ℕ))
    (h0 : (0 : Fin (w + 1)) ∈ C) (hlast : Fin.last w ∈ I)
    (hstart : ∀ s : C, 0 < ((s : Fin (w + 1)) : ℕ) → ¬ IsStart e s) :
    ∃ (n : ℕ) (emb : Fin (n + 1) ↪o Fin (w + 1)) (hmem : ∀ k, emb k ∈ C),
      (∀ x, x ∈ C ↔ ∃ k, emb k = x) ∧
      StrictMono (fun k => ((emb k : Fin (w + 1)) : ℕ)) ∧
      StrictMono (fun k => ((e ⟨emb k, hmem k⟩ : Fin (w + 1)) : ℕ)) ∧
      (∀ t : Fin n, ((emb t.succ : Fin (w + 1)) : ℕ) ≤ ((e ⟨emb t.castSucc, hmem _⟩ : Fin (w + 1)) : ℕ)) ∧
      ((emb 0 : Fin (w + 1)) : ℕ) = 0 ∧
      ((e ⟨emb 0, hmem 0⟩ : Fin (w + 1)) : ℕ) > 0 ∧
      ((e ⟨emb (Fin.last _), hmem _⟩ : Fin (w + 1)) : ℕ) = w := by
  classical
  have hne : C.Nonempty := ⟨0, h0⟩
  obtain ⟨n, hn⟩ : ∃ n, C.card = n + 1 := ⟨C.card - 1, by have := hne.card_pos; omega⟩
  let emb := C.orderEmbOfFin hn
  have hmem : ∀ k, emb k ∈ C := fun k => C.orderEmbOfFin_mem hn k
  have hrange : ∀ x, x ∈ C ↔ ∃ k, emb k = x := fun x => by
    have := Finset.range_orderEmbOfFin C hn
    rw [← Finset.mem_coe, ← this, Set.mem_range]
  have hc : StrictMono (fun k => ((emb k : Fin (w + 1)) : ℕ)) := fun k l hkl => by
    exact_mod_cast emb.strictMono hkl
  have hr : StrictMono (fun k => ((e ⟨emb k, hmem k⟩ : Fin (w + 1)) : ℕ)) := fun k l hkl =>
    he ⟨emb k, hmem k⟩ ⟨emb l, hmem l⟩ (by exact_mod_cast emb.strictMono hkl)
  have hc0 : ((emb 0 : Fin (w + 1)) : ℕ) = 0 := by
    obtain ⟨k, hk⟩ := (hrange 0).mp h0
    have : emb 0 ≤ emb k := emb.monotone (Fin.zero_le k)
    rw [hk] at this
    have h1 : ((emb 0 : Fin (w + 1)) : ℕ) ≤ 0 := by exact_mod_cast this
    omega
  have hrlast : ((e ⟨emb (Fin.last n), hmem _⟩ : Fin (w + 1)) : ℕ) = w := by
    have hsurj := e.surjective ⟨Fin.last w, hlast⟩
    obtain ⟨s, hs⟩ := hsurj
    obtain ⟨k, hk⟩ := (hrange s.1).mp s.2
    have h1 : ((e ⟨emb k, hmem k⟩ : Fin (w + 1)) : ℕ) = w := by
      have : (⟨emb k, hmem k⟩ : C) = s := Subtype.ext hk
      rw [this, hs]; simp
    have h2 := hr.monotone (Fin.le_last k)
    beta_reduce at h2
    have h3 := ((e ⟨emb (Fin.last n), hmem _⟩ : Fin (w + 1))).2
    omega
  have hint : ∀ t : Fin n, ((emb t.succ : Fin (w + 1)) : ℕ) ≤
      ((e ⟨emb t.castSucc, hmem _⟩ : Fin (w + 1)) : ℕ) := by
    intro t
    have hpos : 0 < ((emb t.succ : Fin (w + 1)) : ℕ) := by
      have := hc (Fin.succ_pos t)
      beta_reduce at this
      omega
    have hns := hstart ⟨emb t.succ, hmem _⟩ hpos
    unfold IsStart at hns
    push Not at hns
    obtain ⟨c', hc'lt0, hc'ge0⟩ := hns
    have hc'lt : ((c' : Fin (w + 1)) : ℕ) < ((emb t.succ : Fin (w + 1)) : ℕ) := hc'lt0
    have hc'ge : ((emb t.succ : Fin (w + 1)) : ℕ) ≤ ((e c' : Fin (w + 1)) : ℕ) := hc'ge0
    obtain ⟨k', hk'⟩ := (hrange c'.1).mp c'.2
    have hk'lt : k' < t.succ := by
      by_contra hcon
      have := emb.monotone (not_lt.mp hcon)
      have h2 : ((emb t.succ : Fin (w + 1)) : ℕ) ≤ ((emb k' : Fin (w + 1)) : ℕ) := by exact_mod_cast this
      rw [hk'] at h2
      omega
    have hk'le : k' ≤ t.castSucc := by
      rw [Fin.le_def]; rw [Fin.lt_def] at hk'lt; simp at hk'lt ⊢; omega
    have hcc : c' = ⟨emb k', hmem k'⟩ := Subtype.ext hk'.symm
    have h3 := hr.monotone hk'le
    beta_reduce at h3
    rw [hcc] at hc'ge
    omega
  refine ⟨n, emb, hmem, hrange, hc, hr, hint, hc0, ?_, hrlast⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    have : (0 : Fin (0 + 1)) = Fin.last 0 := rfl
    rw [this, hrlast]; exact hw
  · have h1 := hint ⟨0, hn0⟩
    have h2 := hc (show (0 : Fin (n + 1)) < (⟨0, hn0⟩ : Fin n).succ from by
      simp [Fin.lt_def])
    beta_reduce at h2
    have : (⟨0, hn0⟩ : Fin n).castSucc = 0 := rfl
    rw [this] at h1
    omega

/-- **A spanning head is the full padded inverse of a profile.**  A padded inverse `Lh` of the
selection `(C, I)` of `M_H` on the window `[0, w]`, `w > 0`, with the extreme pair `0 ∈ C`,
`w ∈ I`, and a sorted pairing whose only start is the column `0` (one positive component from `0` to
`w`), is `fullPaddedInverse P` of a profile `P` of span `w`. -/
theorem head_eq_full_of_sorted {w : ℕ} (hw : 0 < w)
    {Lh : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lh C I) (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((e c : Fin (w + 1)) : ℕ) < ((e d : Fin (w + 1)) : ℕ))
    (h0 : (0 : Fin (w + 1)) ∈ C) (hlast : Fin.last w ∈ I)
    (hstart : ∀ s : C, 0 < ((s : Fin (w + 1)) : ℕ) → ¬ IsStart e s) :
    ∃ (n : ℕ) (P : Profile n) (hs : Prof.span P = w),
      Lh = hs ▸ Prof.fullPaddedInverse P ∧
      (∀ x : Fin (w + 1), x ∈ C ↔ ∃ i, ((Prof.colIdx P i : Fin (Prof.span P + 1)) : ℕ) = (x : ℕ)) ∧
      (∀ x : Fin (w + 1), x ∈ I ↔ ∃ i, ((Prof.rowIdx P i : Fin (Prof.span P + 1)) : ℕ) = (x : ℕ)) := by
  obtain ⟨n, emb, hmem, hrange, hc, hr, hint, hc0, hpos, hrlast⟩ :=
    head_lists hw e he h0 hlast hstart
  obtain ⟨P, hs, hcol, hrow⟩ := head_profile_values (n := n) (w := w)
    (fun k => ((emb k : Fin (w + 1)) : ℕ))
    (fun k => ((e ⟨emb k, hmem k⟩ : Fin (w + 1)) : ℕ)) hc hr hint
    (by rw [hc0]; exact hpos) hc0 hrlast
  refine ⟨n, P, hs, ?_⟩
  subst hs
  have hC : C = Finset.univ.image (Prof.colIdx P) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (hrange x).mp hx
      refine ⟨k.rev, Fin.ext ?_⟩
      rw [hcol, Fin.rev_rev, ← hk]
    · rintro ⟨i, hi⟩
      have : x = emb i.rev := Fin.ext (by rw [← hi, hcol])
      rw [this]; exact hmem _
  have hI : I = Finset.univ.image (Prof.rowIdx P) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := e.surjective ⟨x, hx⟩
      obtain ⟨k, hk⟩ := (hrange s.1).mp s.2
      have hsk : s = ⟨emb k, hmem k⟩ := Subtype.ext hk.symm
      refine ⟨k.rev, Fin.ext ?_⟩
      rw [hrow, Fin.rev_rev, ← hsk, hs]
    · rintro ⟨i, hi⟩
      have : x = (e ⟨emb i.rev, hmem _⟩ : Fin _) := Fin.ext (by rw [← hi, hrow])
      rw [this]; exact (e _).2
  have hCs : ∀ x : Fin (Prof.span P + 1), x ∈ C ↔
      ∃ i, ((Prof.colIdx P i : Fin (Prof.span P + 1)) : ℕ) = (x : ℕ) := by
    intro x
    rw [hC]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun i => ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  have hIs : ∀ x : Fin (Prof.span P + 1), x ∈ I ↔
      ∃ i, ((Prof.rowIdx P i : Fin (Prof.span P + 1)) : ℕ) = (x : ℕ) := by
    intro x
    rw [hI]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun i => ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  rw [Prof.image_colIdx] at hC
  rw [Prof.image_rowIdx] at hI
  rw [hC, hI] at hL
  exact ⟨head_eq_fullPaddedInverse P hL, hCs, hIs⟩

end SkewRestorationClock.Operators
