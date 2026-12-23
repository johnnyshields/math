-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/ProbeDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/ProbeDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/ProbeDet.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.ProbeCoframe

/-!
# The proper determinant of a row probe

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:phi`): the factor `ξ^j` of the section calibration.

The proper matrix of the row probe `Row_j ∘_η U` at an empty mark is block triangular with `j`
diagonal blocks, each the proper matrix of `E`, so its determinant is the `j`th power of that of
`E` (`det_probe_eq`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- Two strictly decreasing integer lists with the same set of values agree entry by entry. -/
theorem strictAnti_eq_of_image {k m : ℕ} {f : Fin k → ℤ} {g : Fin m → ℤ} (hf : StrictAnti f)
    (hg : StrictAnti g) (h : Finset.univ.image f = Finset.univ.image g) :
    k = m ∧ ∀ (i : Fin k) (i' : Fin m), (i : ℕ) = i' → f i = g i' := by
  have hk : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hf.injective]; simp
  have hm : (Finset.univ.image g).card = m := by
    rw [Finset.card_image_of_injective _ hg.injective]; simp
  have hkm : k = m := by rw [← hk, ← hm, h]
  subst hkm
  refine ⟨rfl, fun i i' hii => ?_⟩
  have hi : i = i' := Fin.ext hii
  subst hi
  set s := Finset.univ.image f
  have e1 : f ∘ Fin.rev = s.orderEmbOfFin hk := by
    refine Finset.orderEmbOfFin_unique hk (fun x => ?_) ?_
    · exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
    · intro a b hab
      exact hf (Fin.rev_lt_rev.2 hab)
  have e2 : g ∘ Fin.rev = s.orderEmbOfFin hk := by
    refine Finset.orderEmbOfFin_unique hk (fun x => ?_) ?_
    · rw [h]; exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
    · intro a b hab
      exact hg (Fin.rev_lt_rev.2 hab)
  have := congrFun (e1.trans e2.symm) i.rev
  simpa using this


section Enum

variable {nE : ℕ} (j q : ℕ) (a : Fin nE → ℤ)

/-- The copies of a decreasing list shifted by `t q`, listed from the top copy down. -/
def enumShift (hnE : 0 < nE) (i : Fin (j * nE)) : ℤ :=
  a ⟨i % nE, Nat.mod_lt _ hnE⟩ + ((j : ℤ) - 1 - ((i / nE : ℕ) : ℤ)) * q

variable {j q a}

theorem enumShift_strictAnti (hnE : 0 < nE) (ha : StrictAnti a) (h1 : ∀ i, 1 ≤ a i)
    (h2 : ∀ i, a i < q) : StrictAnti (enumShift j q a hnE) := by
  intro i i' hii
  have hlt : (i : ℕ) < i' := hii
  have hdiv : (i : ℕ) / nE ≤ (i' : ℕ) / nE := Nat.div_le_div_right hlt.le
  unfold enumShift
  rcases hdiv.lt_or_eq with hc | hc
  · have hc' : (((i : ℕ) / nE : ℕ) : ℤ) + 1 ≤ (((i' : ℕ) / nE : ℕ) : ℤ) := by exact_mod_cast hc
    have := h1 ⟨i % nE, Nat.mod_lt _ hnE⟩
    have := h2 ⟨i' % nE, Nat.mod_lt _ hnE⟩
    nlinarith
  · have hmod : (i : ℕ) % nE < (i' : ℕ) % nE := by
      have e1 := Nat.mod_add_div (i : ℕ) nE
      have e2 := Nat.mod_add_div (i' : ℕ) nE
      rw [hc] at e1
      omega
    have := ha (show (⟨i % nE, Nat.mod_lt _ hnE⟩ : Fin nE) < ⟨i' % nE, Nat.mod_lt _ hnE⟩ from hmod)
    rw [hc]
    linarith

theorem mem_image_enumShift (hnE : 0 < nE) (x : ℤ) :
    x ∈ Finset.univ.image (enumShift j q a hnE) ↔
      ∃ (t : ℕ) (i : Fin nE), t < j ∧ x = a i + t * q := by
  constructor
  · intro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have hc : (i : ℕ) / nE < j := (Nat.div_lt_iff_lt_mul hnE).2 i.2
    refine ⟨j - 1 - (i : ℕ) / nE, ⟨i % nE, Nat.mod_lt _ hnE⟩,
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt hc) one_pos), ?_⟩
    unfold enumShift
    have hcast : ((j - 1 - (i : ℕ) / nE : ℕ) : ℤ) = (j : ℤ) - 1 - (((i : ℕ) / nE : ℕ) : ℤ) := by
      omega
    rw [hcast]
  · rintro ⟨t, i, ht, rfl⟩
    have hlt : (i : ℕ) + nE * (j - 1 - t) < j * nE := by
      have : (i : ℕ) < nE := i.2
      have h3 : nE * (j - 1 - t + 1) ≤ nE * j := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add, mul_one] at h3
      rw [mul_comm j nE]
      omega
    refine Finset.mem_image.2 ⟨⟨(i : ℕ) + nE * (j - 1 - t), hlt⟩, Finset.mem_univ _, ?_⟩
    unfold enumShift
    have e1 : ((i : ℕ) + nE * (j - 1 - t)) % nE = i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
    have e2 : ((i : ℕ) + nE * (j - 1 - t)) / nE = j - 1 - t := by
      rw [Nat.add_mul_div_left _ _ hnE, Nat.div_eq_of_lt i.2, zero_add]
    simp only [e1, e2]
    have hcast : ((j - 1 - t : ℕ) : ℤ) = (j : ℤ) - 1 - t := by omega
    rw [hcast]
    simp only [Fin.eta]
    ring

end Enum


section Det

variable {nE n : ℕ} {PE : Profile nE} {P : Profile n} {q j : ℕ}

/-- The proper lists of the row probe are the enumerations of the shifted proper lists of `E`. -/
theorem probe_lists (hnE : 0 < nE) (hq : 0 < q) (hj : 1 ≤ j) (hPE0 : PE.xi 0 = q)
    (hs : ProbeShape P q j (Finset.univ.image PE.xi) (Finset.univ.image PE.zeta)) :
    ∃ h : n = j * nE,
      (∀ (i : Fin n) (i' : Fin (j * nE)), (i : ℕ) = i' →
        P.xi i.succ = enumShift j q (fun k : Fin nE => PE.xi k.succ) hnE i') ∧
      (∀ (i : Fin n) (i' : Fin (j * nE)), (i : ℕ) = i' →
        P.zeta i.castSucc = enumShift j q (fun k : Fin nE => PE.zeta k.castSucc) hnE i') := by
  have hxi0 := ProbeShape.xi_zero P _ _ hs hj hq
  set a : Fin nE → ℤ := fun k => PE.xi k.succ with ha
  set b : Fin nE → ℤ := fun k => PE.zeta k.castSucc with hb
  have ha1 : ∀ k, 1 ≤ a k := fun k => PE.xi_pos _
  have ha2 : ∀ k, a k < q := fun k => by
    have := PE.xi_strictAnti (Fin.succ_pos k)
    simp only [ha]; omega
  have hb1 : ∀ k, 1 ≤ b k := fun k => by
    have := PE.zeta_strictAnti (Fin.castSucc_lt_last k)
    rw [PE.zeta_last] at this
    simp only [hb]; omega
  have hb2 : ∀ k, b k < q := fun k => by
    have h1 : PE.zeta k.castSucc < PE.xi k.castSucc := by
      have := PE.r_pos k.castSucc
      have h2 := PE.xi_sub_zeta k.castSucc
      omega
    have h3 : PE.xi k.castSucc ≤ PE.xi 0 := PE.xi_strictAnti.antitone (Fin.zero_le _)
    simp only [hb]; omega
  have haa : StrictAnti a := fun x y hxy => PE.xi_strictAnti (Fin.succ_lt_succ_iff.2 hxy)
  have hbb : StrictAnti b := fun x y hxy => PE.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 hxy)
  have hFx := enumShift_strictAnti (j := j) hnE haa ha1 ha2
  have hFz := enumShift_strictAnti (j := j) hnE hbb hb1 hb2
  -- the images
  have himx : Finset.univ.image (fun i : Fin n => P.xi i.succ) =
      Finset.univ.image (enumShift j q a hnE) := by
    ext x
    rw [mem_image_enumShift]
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      have hlt : P.xi i.succ < j * q := by
        have := P.xi_strictAnti (Fin.succ_pos i); rw [hxi0] at this; exact this
      have hmem : P.xi i.succ ∈ Finset.univ.image P.xi :=
        Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
      rcases (hs.X _).1 hmem with h | ⟨t, ht, y, hy, hyq, h⟩
      · exact absurd h hlt.ne
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 (show k ≠ 0 from fun h0 => hyq (by rw [h0, hPE0]))
        exact ⟨t, k', ht, h⟩
    · rintro ⟨t, k, ht, rfl⟩
      have hmem : a k + t * q ∈ Finset.univ.image P.xi := by
        rw [hs.X]; right
        exact ⟨t, ht, a k, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, (ha2 k).ne, rfl⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      have hlt : a k + t * q < j * q := by
        have ht' : (t : ℤ) + 1 ≤ j := by exact_mod_cast ht
        have := ha2 k
        nlinarith
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 (show i ≠ 0 from fun h0 => by
        rw [h0, hxi0] at hi; omega)
      exact Finset.mem_image.2 ⟨i', Finset.mem_univ _, hi⟩
  have himz : Finset.univ.image (fun i : Fin n => P.zeta i.castSucc) =
      Finset.univ.image (enumShift j q b hnE) := by
    ext x
    rw [mem_image_enumShift]
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      have hpos : 0 < P.zeta i.castSucc := by
        have := P.zeta_strictAnti (Fin.castSucc_lt_last i)
        rw [P.zeta_last] at this; exact this
      have hmem : P.zeta i.castSucc ∈ Finset.univ.image P.zeta :=
        Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
      rcases (hs.Y _).1 hmem with h | ⟨t, ht, z, hz, hz0, h⟩
      · omega
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.2
          (show k ≠ Fin.last nE from fun h0 => hz0 (by rw [h0, PE.zeta_last]))
        exact ⟨t, k', ht, h⟩
    · rintro ⟨t, k, ht, rfl⟩
      have hmem : b k + t * q ∈ Finset.univ.image P.zeta := by
        rw [hs.Y]; right
        exact ⟨t, ht, b k, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, (by have := hb1 k; omega), rfl⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      have hpos : 0 < b k + t * q := by
        have := hb1 k
        have : (0 : ℤ) ≤ t * q := by positivity
        omega
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 (show i ≠ Fin.last n from fun h0 => by
        rw [h0, P.zeta_last] at hi; omega)
      exact Finset.mem_image.2 ⟨i', Finset.mem_univ _, hi⟩
  have sx : StrictAnti (fun i : Fin n => P.xi i.succ) :=
    fun x y hxy => P.xi_strictAnti (Fin.succ_lt_succ_iff.2 hxy)
  have sz : StrictAnti (fun i : Fin n => P.zeta i.castSucc) :=
    fun x y hxy => P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 hxy)
  obtain ⟨hn, hx⟩ := strictAnti_eq_of_image sx hFx himx
  obtain ⟨-, hz⟩ := strictAnti_eq_of_image sz hFz himz
  exact ⟨hn, hx, hz⟩

end Det


section DetEq

variable {K : Type*} [CommRing K] {nE n : ℕ} {PE : Profile nE} {P : Profile n} {q j : ℕ}

/-- **The proper determinant of the row probe is the `j`th power of that of `E`.** -/
theorem det_probe_eq (hq : 0 < q) (hj : 1 ≤ j) (hPE0 : PE.xi 0 = q)
    (hs : ProbeShape P q j (Finset.univ.image PE.xi) (Finset.univ.image PE.zeta))
    (φ : Lambda →+* K) :
    ∃ _ : n = j * nE,
      ((jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map φ).det =
        (((jtMatrix (PE.xi ∘ Fin.succ) (PE.zeta ∘ Fin.castSucc)).map φ).det) ^ j := by
  rcases Nat.eq_zero_or_pos nE with h0 | hnE
  · subst h0
    -- `E` is a single row: both lists are singletons
    have hcard : (Finset.univ.image P.xi).card = n + 1 := by
      rw [Finset.card_image_of_injective _ P.xi_strictAnti.injective]; simp
    have hn : n = 0 := by
      have h1 : Finset.univ.image P.xi = {(j : ℤ) * q} := by
        ext x
        rw [hs.X, Finset.mem_singleton]
        constructor
        · rintro (h | ⟨t, ht, y, hy, hyq, h⟩)
          · exact h
          · exfalso
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
            have : k = 0 := Fin.ext (by have := k.2; omega)
            exact hyq (by rw [this, hPE0])
        · intro h; exact Or.inl h
      rw [h1] at hcard
      simpa using hcard.symm
    subst hn
    exact ⟨by simp, by simp⟩
  · obtain ⟨hn, hx, hz⟩ := probe_lists hnE hq hj hPE0 hs
    refine ⟨hn, ?_⟩
    set a : Fin nE → ℤ := fun k => PE.xi k.succ with ha
    set b : Fin nE → ℤ := fun k => PE.zeta k.castSucc with hb
    have ha1 : ∀ k, 1 ≤ a k := fun k => PE.xi_pos _
    have ha2 : ∀ k, a k < q := fun k => by
      have := PE.xi_strictAnti (Fin.succ_pos k)
      simp only [ha]; omega
    have hb1 : ∀ k, 1 ≤ b k := fun k => by
      have := PE.zeta_strictAnti (Fin.castSucc_lt_last k)
      rw [PE.zeta_last] at this
      simp only [hb]; omega
    have hb2 : ∀ k, b k < q := fun k => by
      have h1 : PE.zeta k.castSucc < PE.xi k.castSucc := by
        have := PE.r_pos k.castSucc
        have h2 := PE.xi_sub_zeta k.castSucc
        omega
      have h3 : PE.xi k.castSucc ≤ PE.xi 0 := PE.xi_strictAnti.antitone (Fin.zero_le _)
      simp only [hb]; omega
    let N : Matrix (Fin (j * nE)) (Fin (j * nE)) K := Matrix.of fun i i' =>
      φ (hh (enumShift j q a hnE i - enumShift j q b hnE i'))
    have hA : ((jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map φ).det = N.det := by
      rw [← Matrix.det_submatrix_equiv_self (finCongr hn) N]
      congr 1
      ext i i'
      simp only [Matrix.map_apply, jtMatrix, Matrix.of_apply, Function.comp, Matrix.submatrix_apply,
        finCongr_apply, N]
      rw [hx i (Fin.cast hn i) rfl, hz i' (Fin.cast hn i') rfl]
    rw [hA]
    have hbt : N.BlockTriangular (fun i : Fin (j * nE) => (i : ℕ) / nE) := by
      intro i i' hlt
      have hlt' : (i' : ℕ) / nE < (i : ℕ) / nE := hlt
      have hc : (((i' : ℕ) / nE : ℕ) : ℤ) + 1 ≤ (((i : ℕ) / nE : ℕ) : ℤ) := by exact_mod_cast hlt'
      have h1 := ha2 ⟨i % nE, Nat.mod_lt _ hnE⟩
      have h2 := hb1 ⟨i' % nE, Nat.mod_lt _ hnE⟩
      have hneg : enumShift j q a hnE i - enumShift j q b hnE i' < 0 := by
        unfold enumShift
        have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
        nlinarith
      change φ (hh _) = 0
      rw [hh_of_neg hneg, map_zero]
    rw [hbt.det]
    have himg : Finset.univ.image (fun i : Fin (j * nE) => (i : ℕ) / nE) = Finset.range j := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        exact (Nat.div_lt_iff_lt_mul hnE).2 i.2
      · intro hc
        refine ⟨⟨nE * c, ?_⟩, ?_⟩
        · calc nE * c < nE * j := Nat.mul_lt_mul_of_pos_left hc hnE
            _ = j * nE := mul_comm _ _
        · exact Nat.mul_div_cancel_left _ hnE
    rw [himg]
    have hblock : ∀ c ∈ Finset.range j,
        (N.toSquareBlock (fun i : Fin (j * nE) => (i : ℕ) / nE) c).det =
          ((jtMatrix (PE.xi ∘ Fin.succ) (PE.zeta ∘ Fin.castSucc)).map φ).det := by
      intro c hc
      have hc' : c < j := Finset.mem_range.1 hc
      have hlt : ∀ x : Fin nE, (x : ℕ) + nE * c < j * nE := fun x => by
        have := x.2
        have h3 : nE * (c + 1) ≤ nE * j := Nat.mul_le_mul_left _ hc'
        rw [mul_add, mul_one] at h3
        rw [mul_comm j nE]; omega
      have hdiv : ∀ x : Fin nE, ((x : ℕ) + nE * c) / nE = c := fun x => by
        rw [Nat.add_mul_div_left _ _ hnE, Nat.div_eq_of_lt x.2, zero_add]
      have hmod : ∀ x : Fin nE, ((x : ℕ) + nE * c) % nE = x := fun x => by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2]
      let f : Fin nE → {i : Fin (j * nE) // (i : ℕ) / nE = c} := fun x =>
        ⟨⟨(x : ℕ) + nE * c, hlt x⟩, hdiv x⟩
      have hf : Function.Bijective f := by
        constructor
        · intro x y hxy
          have := congrArg (fun z : {i : Fin (j * nE) // (i : ℕ) / nE = c} => (z.1 : ℕ)) hxy
          simp only [f] at this
          exact Fin.ext (by omega)
        · rintro ⟨i, hi⟩
          have e1 := Nat.mod_add_div (i : ℕ) nE
          refine ⟨⟨(i : ℕ) % nE, Nat.mod_lt _ hnE⟩, ?_⟩
          apply Subtype.ext
          apply Fin.ext
          simp only [f]
          rw [hi] at e1
          omega
      rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hf)]
      congr 1
      ext x y
      simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.map_apply, jtMatrix,
        Matrix.of_apply, Function.comp, Equiv.ofBijective_apply, f, N]
      unfold enumShift
      simp only [hdiv, hmod]
      congr 2
      simp only [ha, hb]
      ring
    rw [Finset.prod_congr rfl hblock, Finset.prod_const, Finset.card_range]

end DetEq

end SkewRibbonPeriod
