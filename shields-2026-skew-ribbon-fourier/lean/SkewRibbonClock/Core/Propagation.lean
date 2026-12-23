/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/Propagation.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Mixed
import SkewRibbonClock.Core.Mcoef

/-!
# Propagation on a finite interval

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:propagation` (`lem:propagation`).

The mixed derivative of `eq:mixed` at an index set `I` (`mixed_mcoef`, `prefix_identity`, the
sum of `eq:prefix` over the splittings `I = J ⊔ R`).  For a list `D = (a_1, …, a_q)` as in
`PropList` and a test `(u, y)`, the two conditions of the lemma (`TestConds`) reduce the sum to the
four terms of `eq:propagation` (`TestData.identity`).  `Ctx.alt_pos` and `Ctx.alt` read it off the
profile `B0` for a displacement of either sign (the negative ones by reflection,
`Ctx.defect_reflect`), and `Ctx.main` is the final argument with the least period `ℓ` of `B0`.
`propagation` is the statement of `lem:propagation`.

Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset MvPolynomial

/-! ### Signs -/

theorem sgn_eq_or (S : Finset ℕ) (k : ℕ) : sgn S k = 1 ∨ sgn S k = -1 := by
  unfold sgn; split_ifs <;> simp

/-! ### Mixed coefficients of the series -/

theorem sig_empty : sig ∅ = 0 := by simp [sig]

theorem adm_empty (F W : Finset ℕ) : adm F W ∅ = 0 := by
  simp [adm, sig_empty, zp_zero, mcoef_zero]

theorem sig_sdiff_add {I J : Finset ℕ} (h : J ⊆ I) : sig J + sig (I \ J) = sig I := by
  unfold sig
  rw [add_comm]
  exact Finset.sum_sdiff h

theorem sig_pos_of_pos {J : Finset ℕ} (hJ : ∀ i ∈ J, 0 < i) (hne : J.Nonempty) : 0 < sig J := by
  obtain ⟨x, hx⟩ := hne
  exact lt_of_lt_of_le (hJ x hx)
    (Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hx)

theorem sig_eq_zero_iff {J : Finset ℕ} (hJ : ∀ i ∈ J, 0 < i) : sig J = 0 ↔ J = ∅ := by
  constructor
  · intro h
    by_contra hne
    exact (sig_pos_of_pos hJ (Finset.nonempty_iff_ne_empty.mpr hne)).ne' h
  · rintro rfl; exact sig_empty

theorem wt_sqf (J : Finset ℕ) : (sqf J).sum (fun i e => i * e) = sig J := by
  unfold sqf sig
  rw [← Finsupp.sum_finsetSum_index (fun i => mul_zero i) (fun i a b => mul_add i a b)]
  simp

theorem eq_sig_of_mcoef_ne {F W : Finset ℕ} {m : ℕ} {J : Finset ℕ}
    (h : mcoef (zp F W m) J ≠ 0) : m = sig J := by
  have := zp_weight F W m h
  rw [wt_sqf] at this
  exact this.symm

/-- The mixed coefficient of the product `(XY)_{σ(I)}` over the splittings of `I`. -/
theorem mcoef_zxy (N : ℕ) (F H : Finset ℕ) {I : Finset ℕ} (hI : ∀ i ∈ I, 0 < i) :
    mcoef (zxy N F H (sig I)) I =
      ∑ J ∈ I.powerset, adm F H J * adm F (revCuts N H) (I \ J) := by
  unfold zxy
  rw [mcoef_sum]
  simp_rw [mcoef_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
  have hsum := sig_sdiff_add hJI
  have hposJ : ∀ i ∈ J, 0 < i := fun i hi => hI i (hJI hi)
  have hposR : ∀ i ∈ I \ J, 0 < i := fun i hi => hI i (Finset.mem_sdiff.mp hi).1
  by_cases hmem : sig J ∈ Finset.Ioo 0 (sig I)
  · rw [Finset.sum_eq_single (sig J)]
    · have : sig I - sig J = sig (I \ J) := by omega
      unfold adm
      rw [this]
    · intro i _ hi
      by_cases h0 : mcoef (zp F H i) J = 0
      · rw [h0, zero_mul]
      · exact absurd (eq_sig_of_mcoef_ne h0) hi
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · rcases Nat.eq_zero_or_pos (sig J) with h0 | h0
      · rw [(sig_eq_zero_iff hposJ).mp h0, adm_empty, zero_mul]
      · have h1 : sig (I \ J) = 0 := by
          rw [Finset.mem_Ioo] at hmem; omega
        rw [(sig_eq_zero_iff hposR).mp h1, adm_empty, mul_zero]
    · intro i hi
      by_cases h0 : mcoef (zp F H i) J = 0
      · rw [h0, zero_mul]
      · have hi' := eq_sig_of_mcoef_ne h0
        subst hi'
        exact absurd hi hmem

theorem ite_sum_zero {ι : Type*} (c : Prop) [Decidable c] (s : Finset ι) (f : ι → ℤ) :
    (if c then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if c then f i else 0 := by
  split_ifs <;> simp

/-- The mixed derivative of `eq:mixed` at the index set `I`, before collecting by the set that
differentiates `X`. -/
theorem mixed_mcoef {N : ℕ} {F H : Finset ℕ} (hc : Consistent N F H) {I : Finset ℕ}
    (hI : ∀ i ∈ I, 0 < i) (hc2 : 2 ≤ I.card) (hN : sig I < N) :
    ∑ J ∈ I.powerset, adm F H J * adm F (revCuts N H) (I \ J) =
      ∑ j ∈ I, ((if sgn F j ≠ sgn (revCuts N F) (sig I) then
              ∑ J ∈ (I.erase j).powerset, adm F H J * adm F (revCuts N H) ((I.erase j) \ J)
            else 0)
        + sgn F j * beta N F H (sig I) * adm F H (I.erase j)
        + sgn F j * alpha F H (sig I) * adm F (revCuts N H) (I.erase j)) := by
  have hne : I.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hkpos : 0 < sig I := sig_pos_of_pos hI hne
  have e := mixed_eq hc hkpos hN
  have e2 := congrArg (fun P => mcoef P I) e
  rw [mcoef_zxy N F H hI] at e2
  rw [e2, mcoef_sum]
  have hjlt : ∀ j ∈ I, j ∈ Finset.Ioo 0 (sig I) := by
    intro j hj
    refine Finset.mem_Ioo.mpr ⟨hI j hj, ?_⟩
    have hex : (I.erase j).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hj]; omega
    have := sig_pos_of_pos (fun i hi => hI i (Finset.mem_of_mem_erase hi)) hex
    have h2 := sig_erase hj
    omega
  have hsub : I ⊆ Finset.Ioo 0 (sig I) := hjlt
  simp_rw [mcoef_X_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hsj : sig I - j = sig (I.erase j) := by have := sig_erase hj; omega
  have hpos' : ∀ i ∈ I.erase j, 0 < i := fun i hi => hI i (Finset.mem_of_mem_erase hi)
  rw [mcoef_add, mcoef_add, mcoef_C_mul, mcoef_C_mul, hsj]
  have h1 : mcoef (if sgn F j ≠ sgn (revCuts N F) (sig I) then
        zxy N F H (sig (I.erase j)) else 0) (I.erase j) =
      if sgn F j ≠ sgn (revCuts N F) (sig I) then
        ∑ J ∈ (I.erase j).powerset, adm F H J * adm F (revCuts N H) ((I.erase j) \ J)
      else 0 := by
    split_ifs
    · exact mcoef_zxy N F H hpos'
    · exact mcoef_zero _
  rw [h1]
  rfl

/-- `eq:prefix`, summed over the splittings `I = J ⊔ R` (`Y[∅] = 0`):
`∑_J X[J] (Y[R] - ∑_{j ∈ R} [f_j ≠ r_k] Y[R ∖ j]) = β_k ∑_j f_j X[I ∖ j] + α_k ∑_j f_j Y[I ∖ j]`
with `k = σ(I)`. -/
theorem prefix_identity {N : ℕ} {F H : Finset ℕ} (hc : Consistent N F H) {I : Finset ℕ}
    (hI : ∀ i ∈ I, 0 < i) (hc2 : 2 ≤ I.card) (hN : sig I < N) :
    ∑ J ∈ I.powerset, adm F H J *
        (adm F (revCuts N H) (I \ J) - ∑ j ∈ I \ J,
          if sgn F j ≠ sgn (revCuts N F) (sig I) then adm F (revCuts N H) ((I \ J).erase j)
          else 0) =
      beta N F H (sig I) * ∑ j ∈ I, sgn F j * adm F H (I.erase j)
        + alpha F H (sig I) * ∑ j ∈ I, sgn F j * adm F (revCuts N H) (I.erase j) := by
  have e := mixed_mcoef hc hI hc2 hN
  have hswap : ∑ j ∈ I, (if sgn F j ≠ sgn (revCuts N F) (sig I) then
        ∑ J ∈ (I.erase j).powerset, adm F H J * adm F (revCuts N H) ((I.erase j) \ J)
        else 0) =
      ∑ J ∈ I.powerset, adm F H J * ∑ j ∈ I \ J,
        if sgn F j ≠ sgn (revCuts N F) (sig I) then adm F (revCuts N H) ((I \ J).erase j)
        else 0 := by
    simp_rw [ite_sum_zero]
    rw [Finset.sum_comm' (t' := I.powerset) (s' := fun J => I \ J)]
    · refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.erase_sdiff_comm]
      split_ifs <;> simp
    · intro j J
      simp only [Finset.mem_powerset, Finset.mem_sdiff]
      constructor
      · rintro ⟨hj, hJ⟩
        exact ⟨⟨hj, fun h => (Finset.mem_erase.mp (hJ h)).1 rfl⟩,
          fun x hx => (Finset.mem_erase.mp (hJ hx)).2⟩
      · rintro ⟨⟨hj, hjJ⟩, hJ⟩
        exact ⟨hj, fun x hx => Finset.mem_erase.mpr ⟨fun h => hjJ (h ▸ hx), hJ hx⟩⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap] at e
  have hb : ∑ j ∈ I, sgn F j * beta N F H (sig I) * adm F H (I.erase j) =
      beta N F H (sig I) * ∑ j ∈ I, sgn F j * adm F H (I.erase j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have ha : ∑ j ∈ I, sgn F j * alpha F H (sig I) * adm F (revCuts N H) (I.erase j) =
      alpha F H (sig I) * ∑ j ∈ I, sgn F j * adm F (revCuts N H) (I.erase j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hb, ha] at e
  linarith

/-! ### The list `D` and the test set -/

/-- `J_i`: the set of the first `i` entries of `D`. -/
def jset (D : List ℕ) (i : ℕ) : Finset ℕ := (D.take i).toFinset

/-- The index set `I = J_q ∪ {u, y}` of a test. -/
def testSet (D : List ℕ) (u y : ℕ) : Finset ℕ := D.toFinset ∪ {u, y}

theorem jset_zero (D : List ℕ) : jset D 0 = ∅ := by simp [jset]

theorem jset_len (D : List ℕ) : jset D D.length = D.toFinset := by simp [jset]

theorem jset_subset (D : List ℕ) (i : ℕ) : jset D i ⊆ D.toFinset := by
  intro x hx
  simp only [jset, List.mem_toFinset] at hx ⊢
  exact List.mem_of_mem_take hx

theorem card_jset {D : List ℕ} (hD : D.Nodup) {i : ℕ} (hi : i ≤ D.length) :
    (jset D i).card = i := by
  unfold jset
  rw [List.toFinset_card_of_nodup (hD.sublist (List.take_sublist _ _)), List.length_take]
  omega

theorem sig_jset {D : List ℕ} (hD : D.Nodup) (i : ℕ) : sig (jset D i) = (D.take i).sum := by
  unfold sig jset
  rw [List.sum_toFinset _ (hD.sublist (List.take_sublist _ _))]
  simp

theorem sig_toFinset {D : List ℕ} (hD : D.Nodup) : sig D.toFinset = D.sum := by
  unfold sig
  rw [List.sum_toFinset _ hD]
  simp

theorem jset_succ {D : List ℕ} {i : ℕ} (hi : i < D.length) :
    jset D (i + 1) = insert (D.getD i 0) (jset D i) := by
  ext x
  simp only [jset, List.mem_toFinset, Finset.mem_insert]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi, List.mem_append]
  simp only [Option.toList_some, List.mem_singleton]
  exact or_comm

theorem getD_notMem_jset {D : List ℕ} (hD : D.Nodup) {i : ℕ} (hi : i < D.length) :
    D.getD i 0 ∉ jset D i := by
  rw [List.getD_eq_getElem _ _ hi]
  intro h
  simp only [jset, List.mem_toFinset] at h
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at hjeq
  have hj' : j < i := (by simpa using hj : j < i ∧ j < D.length).1
  have := (List.Nodup.getElem_inj_iff hD).mp hjeq
  omega

theorem getD_mem {D : List ℕ} {i : ℕ} (hi : i < D.length) : D.getD i 0 ∈ D := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem sum_take_succ {D : List ℕ} {i : ℕ} (hi : i < D.length) :
    (D.take (i + 1)).sum = (D.take i).sum + D.getD i 0 := by
  rw [List.sum_take_succ D i hi, List.getD_eq_getElem _ _ hi]

/-- The data of one test `(u, y)` of `lem:propagation`, as conditions on signs. -/
structure TestData (N : ℕ) (F H : Finset ℕ) (D : List ℕ) (u y : ℕ) : Prop where
  ne_nil : D ≠ []
  nodup : D.Nodup
  pos : ∀ a ∈ D, 0 < a
  hu : 0 < u
  hy : 0 < y
  u_nmem : u ∉ D
  y_nmem : y ∉ D
  uy : u ≠ y
  small : D.sum + u + y < N
  beta_D : ∀ a ∈ D, sgn F a = sgn (revCuts N H) a
  beta_u : sgn F u = sgn (revCuts N H) u
  beta_y : sgn F y ≠ sgn (revCuts N H) y
  alpha_k : sgn F (D.sum + u + y) = sgn H (D.sum + u + y)
  defect : sgn F u ≠ sgn H (D.sum + u)
  y_blocked : sgn F y = sgn H (D.sum + y)
  cond1 : ∀ i < D.length, ∀ j ∈ testSet D u y \ jset D i,
    (sgn F j ≠ sgn H ((D.take i).sum + j) ↔ j = D.getD i 0)
  cond2 : ∀ i, 1 ≤ i → i < D.length →
    sgn (revCuts N H) (D.sum + u + y - (D.take i).sum) = sgn (revCuts N F) (D.sum + u + y)

theorem adm_eq_single (F W : Finset ℕ) {J : Finset ℕ} (hJ : ∀ i ∈ J, 0 < i) (hc : 1 < J.card)
    {a : ℕ} (ha : a ∈ J) (hall : sgn F a ≠ sgn W (sig J))
    (h0 : ∀ j ∈ J, j ≠ a → adm F W (J.erase j) = 0) :
    adm F W J = adm F W (J.erase a) := by
  rw [adm_rec F W hJ hc, Finset.sum_eq_single a]
  · rw [if_pos hall]
  · intro j hj hja
    rw [h0 j hj hja]; simp
  · intro h; exact absurd ha h

/-- The bracket of `eq:prefix` for the complement `R` of the set differentiating `X`. -/
noncomputable def bk (N : ℕ) (F H : Finset ℕ) (k : ℕ) (R : Finset ℕ) : ℤ :=
  adm F (revCuts N H) R - ∑ j ∈ R,
    if sgn F j ≠ sgn (revCuts N F) k then adm F (revCuts N H) (R.erase j) else 0

namespace TestData

variable {N : ℕ} {F H : Finset ℕ} {D : List ℕ} {u y : ℕ}

theorem mem_I {x : ℕ} : x ∈ testSet D u y ↔ x ∈ D ∨ x = u ∨ x = y := by
  simp only [testSet, Finset.mem_union, List.mem_toFinset, Finset.mem_insert,
    Finset.mem_singleton]

theorem I_pos (T : TestData N F H D u y) : ∀ i ∈ testSet D u y, 0 < i := by
  intro i hi
  rcases mem_I.mp hi with h | rfl | rfl
  · exact T.pos i h
  · exact T.hu
  · exact T.hy

theorem u_mem_I : u ∈ testSet D u y := mem_I.mpr (Or.inr (Or.inl rfl))

theorem y_mem_I : y ∈ testSet D u y := mem_I.mpr (Or.inr (Or.inr rfl))

theorem u_nmem_D (T : TestData N F H D u y) : u ∉ D.toFinset := by
  simpa using T.u_nmem

theorem y_nmem_D (T : TestData N F H D u y) : y ∉ D.toFinset := by
  simpa using T.y_nmem

theorem sig_I (T : TestData N F H D u y) : sig (testSet D u y) = D.sum + u + y := by
  unfold testSet sig
  have hd : Disjoint D.toFinset {u, y} := by
    rw [Finset.disjoint_left]
    intro a ha hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact T.u_nmem (List.mem_toFinset.mp ha)
    · exact T.y_nmem (List.mem_toFinset.mp ha)
  rw [Finset.sum_union hd, Finset.sum_pair T.uy]
  have := sig_toFinset T.nodup
  unfold sig at this
  omega

theorem card_I (T : TestData N F H D u y) : (testSet D u y).card = D.length + 2 := by
  unfold testSet
  have hd : Disjoint D.toFinset {u, y} := by
    rw [Finset.disjoint_left]
    intro a ha hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact T.u_nmem (List.mem_toFinset.mp ha)
    · exact T.y_nmem (List.mem_toFinset.mp ha)
  rw [Finset.card_union_of_disjoint hd, Finset.card_pair T.uy,
    List.toFinset_card_of_nodup T.nodup]

theorem I_eq_insert : testSet D u y = insert y (insert u D.toFinset) := by
  ext x
  simp [testSet]
  tauto

theorem length_pos (T : TestData N F H D u y) : 0 < D.length :=
  List.length_pos_iff.mpr T.ne_nil

/-- The sets `J` with `X[J] ≠ 0`: the initial sets of `D`, `J_q ∪ {u}`, and `I`. -/
theorem fam (T : TestData N F H D u y) :
    ∀ n, ∀ J : Finset ℕ, J.card = n → J ⊆ testSet D u y → adm F H J ≠ 0 →
      (∃ i, i ≤ D.length ∧ J = jset D i) ∨ J = insert u D.toFinset ∨ J = testSet D u y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J hJc hJI hne
  have hpos : ∀ i ∈ J, 0 < i := fun i hi => T.I_pos i (hJI hi)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · left
      exact ⟨0, Nat.zero_le _, by rw [Finset.card_eq_zero.mp hJc, jset_zero]⟩
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hJc
      rw [adm_singleton F H (hpos j (Finset.mem_singleton_self j))] at hne
      have hj : sgn F j ≠ sgn H j := by
        by_contra h; simp [h] at hne
      have hjI : j ∈ testSet D u y := hJI (Finset.mem_singleton_self j)
      have hjn : j ∈ testSet D u y \ jset D 0 := by simp [jset_zero, hjI]
      have := (T.cond1 0 T.length_pos j hjn).mp (by simpa using hj)
      left
      refine ⟨1, T.length_pos, ?_⟩
      rw [jset_succ T.length_pos, jset_zero, ← this]; simp
  · rw [adm_rec F H hpos (by omega)] at hne
    obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    by_cases hcond : sgn F j ≠ sgn H (sig J)
    swap
    · simp [hcond] at hjne
    rw [if_pos hcond] at hjne
    have hcard : (J.erase j).card = n - 1 := by rw [Finset.card_erase_of_mem hj, hJc]
    have hsub : J.erase j ⊆ testSet D u y := (Finset.erase_subset _ _).trans hJI
    have hjI : j ∈ testSet D u y := hJI hj
    have hjnot : j ∉ J.erase j := Finset.notMem_erase j J
    have hsigJ := sig_erase hj
    rcases ih (n - 1) (by omega) (J.erase j) hcard hsub hjne with ⟨i, hi, hEq⟩ | hEq | hEq
    · have hjn : j ∈ testSet D u y \ jset D i := by
        rw [Finset.mem_sdiff]; exact ⟨hjI, hEq ▸ hjnot⟩
      have hallow : sgn F j ≠ sgn H ((D.take i).sum + j) := by
        rw [hsigJ, hEq, sig_jset T.nodup] at hcond
        rwa [add_comm] at hcond
      rcases Nat.lt_or_ge i D.length with hlt | hge
      · have := (T.cond1 i hlt j hjn).mp hallow
        left
        refine ⟨i + 1, by omega, ?_⟩
        rw [jset_succ hlt, ← this, ← hEq, Finset.insert_erase hj]
      · have hiq : i = D.length := by omega
        subst hiq
        rw [jset_len] at hEq
        rw [mem_I] at hjI
        rcases hjI with hD' | rfl | rfl
        · exact absurd (hEq ▸ List.mem_toFinset.mpr hD') hjnot
        · right; left; rw [← hEq, Finset.insert_erase hj]
        · exfalso
          rw [List.take_length] at hallow
          exact hallow T.y_blocked
    · right; right
      rcases mem_I.mp hjI with hD' | rfl | rfl
      · exact absurd (hEq ▸ Finset.mem_insert_of_mem (List.mem_toFinset.mpr hD')) hjnot
      · exact absurd (hEq ▸ Finset.mem_insert_self _ _) hjnot
      · rw [I_eq_insert, ← hEq, Finset.insert_erase hj]
    · exfalso
      apply hjnot
      rw [hEq]; exact hjI

theorem I_sub_D {J : Finset ℕ} (hJ : J ⊆ D.toFinset) : J ⊆ testSet D u y :=
  hJ.trans Finset.subset_union_left

theorem pos_of_sub_I (T : TestData N F H D u y) {J : Finset ℕ} (hJ : J ⊆ testSet D u y) :
    ∀ x ∈ J, 0 < x := fun x hx => T.I_pos x (hJ hx)

theorem X_erase_jset (T : TestData N F H D u y) {i : ℕ} (hi : i < D.length) {j : ℕ}
    (hj : j ∈ jset D (i + 1)) (hja : j ≠ D.getD i 0) :
    adm F H ((jset D (i + 1)).erase j) = 0 := by
  by_contra hne
  have hsubD : (jset D (i + 1)).erase j ⊆ D.toFinset :=
    (Finset.erase_subset _ _).trans (jset_subset D _)
  have hjnot : j ∉ (jset D (i + 1)).erase j := Finset.notMem_erase j _
  rcases T.fam _ _ rfl (I_sub_D hsubD) hne with ⟨i', hi', hEq⟩ | hEq | hEq
  · have c1 : ((jset D (i + 1)).erase j).card = i := by
      rw [Finset.card_erase_of_mem hj, card_jset T.nodup (by omega)]; rfl
    rw [hEq, card_jset T.nodup hi'] at c1
    subst c1
    have hj' : j ∈ jset D i' := by
      rw [jset_succ hi, Finset.mem_insert] at hj
      rcases hj with h | h
      · exact absurd h hja
      · exact h
    exact hjnot (hEq ▸ hj')
  · exact T.u_nmem_D (hsubD (hEq ▸ Finset.mem_insert_self _ _))
  · exact T.u_nmem_D (hsubD (hEq ▸ u_mem_I))

theorem X_jset (T : TestData N F H D u y) :
    ∀ i, 1 ≤ i → i ≤ D.length → adm F H (jset D i) = 1 := by
  intro i hi1 hiq
  induction i, hi1 using Nat.le_induction with
  | base =>
    have hmem : D.getD 0 0 ∈ testSet D u y \ jset D 0 := by
      rw [jset_zero, Finset.sdiff_empty]
      exact mem_I.mpr (Or.inl (getD_mem T.length_pos))
    have hall := (T.cond1 0 T.length_pos _ hmem).mpr rfl
    rw [jset_succ T.length_pos, jset_zero]
    simp only [List.take_zero, List.sum_nil, zero_add] at hall
    rw [show insert (D.getD 0 0) (∅ : Finset ℕ) = {D.getD 0 0} from rfl,
      adm_singleton F H (T.pos _ (getD_mem T.length_pos)), if_pos hall]
  | succ i hi1 ih =>
    have hlt : i < D.length := by omega
    have hcard : 1 < (jset D (i + 1)).card := by rw [card_jset T.nodup hiq]; omega
    have hposJ : ∀ x ∈ jset D (i + 1), 0 < x :=
      fun x hx => T.pos x (List.mem_toFinset.mp (jset_subset D _ hx))
    have hmem : D.getD i 0 ∈ testSet D u y \ jset D i := by
      rw [Finset.mem_sdiff]
      exact ⟨mem_I.mpr (Or.inl (getD_mem hlt)), getD_notMem_jset T.nodup hlt⟩
    have hall := (T.cond1 i hlt _ hmem).mpr rfl
    have ha : D.getD i 0 ∈ jset D (i + 1) := by
      rw [jset_succ hlt]; exact Finset.mem_insert_self _ _
    rw [adm_eq_single F H hposJ hcard ha ?_ (fun j hj hja => T.X_erase_jset hlt hj hja)]
    · rw [jset_succ hlt, Finset.erase_insert (getD_notMem_jset T.nodup hlt)]
      exact ih (by omega)
    · rw [sig_jset T.nodup, sum_take_succ hlt, add_comm]
      simpa [add_comm] using hall

theorem X_u (T : TestData N F H D u y) : adm F H (insert u D.toFinset) = 1 := by
  have hcard : (insert u D.toFinset).card = D.length + 1 := by
    rw [Finset.card_insert_of_notMem T.u_nmem_D, List.toFinset_card_of_nodup T.nodup]
  have hsub : insert u D.toFinset ⊆ testSet D u y := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact u_mem_I
    · exact mem_I.mpr (Or.inl (List.mem_toFinset.mp h))
  have hpos := T.pos_of_sub_I hsub
  have hlen := T.length_pos
  rw [adm_eq_single F H hpos (by omega) (Finset.mem_insert_self u _) ?_ ?_]
  · rw [Finset.erase_insert T.u_nmem_D, ← jset_len]
    exact T.X_jset _ hlen le_rfl
  · rw [sig, Finset.sum_insert T.u_nmem_D]
    have := sig_toFinset T.nodup
    unfold sig at this
    rw [this, add_comm]
    exact T.defect
  · intro j hj hju
    by_contra hne
    have hjD : j ∈ D.toFinset := by
      rcases Finset.mem_insert.mp hj with h | h
      · exact absurd h hju
      · exact h
    have hsub' : (insert u D.toFinset).erase j ⊆ testSet D u y :=
      (Finset.erase_subset _ _).trans hsub
    have hjnot : j ∉ (insert u D.toFinset).erase j := Finset.notMem_erase j _
    have huj : u ∈ (insert u D.toFinset).erase j :=
      Finset.mem_erase.mpr ⟨fun h => hju h.symm, Finset.mem_insert_self _ _⟩
    rcases T.fam _ _ rfl hsub' hne with ⟨i', hi', hEq⟩ | hEq | hEq
    · exact T.u_nmem_D (jset_subset D i' (hEq ▸ huj))
    · have c1 : ((insert u D.toFinset).erase j).card = D.length := by
        rw [Finset.card_erase_of_mem hj, hcard]; rfl
      rw [hEq, hcard] at c1
      omega
    · have hy : y ∈ (insert u D.toFinset).erase j := hEq ▸ y_mem_I
      have := (Finset.mem_erase.mp hy).2
      rcases Finset.mem_insert.mp this with h | h
      · exact T.uy h.symm
      · exact T.y_nmem_D h

theorem Y_zero (T : TestData N F H D u y) :
    ∀ n, ∀ R : Finset ℕ, R.card = n → R ⊆ testSet D u y → y ∉ R →
      adm F (revCuts N H) R = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hRc hRI hyR
  have hpos := T.pos_of_sub_I hRI
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [Finset.card_eq_zero.mp hRc, adm_empty]
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hRc
      rw [adm_singleton F _ (hpos j (Finset.mem_singleton_self j))]
      have hjI := hRI (Finset.mem_singleton_self j)
      have hjy : j ≠ y := fun h => hyR (h ▸ Finset.mem_singleton_self j)
      have : sgn F j = sgn (revCuts N H) j := by
        rcases mem_I.mp hjI with h | rfl | h
        · exact T.beta_D j h
        · exact T.beta_u
        · exact absurd h hjy
      simp [this]
  · rw [adm_rec F _ hpos (by omega)]
    refine Finset.sum_eq_zero fun j hj => ?_
    split_ifs
    · refine ih (n - 1) (by omega) _ (by rw [Finset.card_erase_of_mem hj, hRc]) ?_ ?_
      · exact (Finset.erase_subset _ _).trans hRI
      · exact fun h => hyR (Finset.mem_of_mem_erase h)
    · rfl

theorem Y_y (T : TestData N F H D u y) : adm F (revCuts N H) {y} = 1 := by
  rw [adm_singleton F _ T.hy, if_pos T.beta_y]

theorem X_erase_I (T : TestData N F H D u y) {j : ℕ} (hj : j ∈ testSet D u y) (hjy : j ≠ y) :
    adm F H ((testSet D u y).erase j) = 0 := by
  by_contra hne
  have hy : y ∈ (testSet D u y).erase j := Finset.mem_erase.mpr ⟨fun h => hjy h.symm, y_mem_I⟩
  have hjnot : j ∉ (testSet D u y).erase j := Finset.notMem_erase j _
  rcases T.fam _ _ rfl (Finset.erase_subset _ _) hne with ⟨i', hi', hEq⟩ | hEq | hEq
  · exact T.y_nmem_D (jset_subset D i' (hEq ▸ hy))
  · rw [hEq] at hy
    rcases Finset.mem_insert.mp hy with h | h
    · exact T.uy h.symm
    · exact T.y_nmem_D h
  · exact hjnot (by rw [hEq]; exact hj)

theorem sub_jset_I (D : List ℕ) (u y i : ℕ) : jset D i ⊆ testSet D u y :=
  (jset_subset D i).trans Finset.subset_union_left

theorem bk_prefix (T : TestData N F H D u y) {i : ℕ} (hi1 : 1 ≤ i) (hiq : i < D.length) :
    bk N F H (D.sum + u + y) (testSet D u y \ jset D i) = 0 := by
  have hsub := sub_jset_I D u y i
  have hcardR : (testSet D u y \ jset D i).card = D.length + 2 - i := by
    rw [Finset.card_sdiff_of_subset hsub, T.card_I, card_jset T.nodup hiq.le]
  have hRpos : ∀ x ∈ testSet D u y \ jset D i, 0 < x :=
    T.pos_of_sub_I Finset.sdiff_subset
  have hsigR : sig (testSet D u y \ jset D i) = D.sum + u + y - (D.take i).sum := by
    have := sig_sdiff_add hsub
    rw [T.sig_I, sig_jset T.nodup] at this
    omega
  unfold bk
  rw [adm_rec F _ hRpos (by omega), hsigR, T.cond2 i hi1 hiq, sub_self]

theorem bk_Jq (T : TestData N F H D u y) :
    bk N F H (D.sum + u + y) (testSet D u y \ D.toFinset) =
      (if sgn F u ≠ sgn (revCuts N H) (u + y) then 1 else 0)
        - (if sgn F u ≠ sgn (revCuts N F) (D.sum + u + y) then 1 else 0) := by
  have hR : testSet D u y \ D.toFinset = {u, y} := by
    ext x
    simp only [Finset.mem_sdiff, mem_I, List.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h, hn⟩
      · exact absurd h hn
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), T.u_nmem⟩
      · exact ⟨Or.inr (Or.inr rfl), T.y_nmem⟩
  have hpos : ∀ x ∈ ({u, y} : Finset ℕ), 0 < x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact T.hu
    · exact T.hy
  have hcard : 1 < ({u, y} : Finset ℕ).card := by rw [Finset.card_pair T.uy]; omega
  have hsig : sig ({u, y} : Finset ℕ) = u + y := by simp [sig, Finset.sum_pair T.uy]
  have e1 : ({u, y} : Finset ℕ).erase u = {y} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    have := T.uy
    omega
  have e2 : ({u, y} : Finset ℕ).erase y = {u} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    have := T.uy
    omega
  have Yu : adm F (revCuts N H) {u} = 0 := by
    rw [adm_singleton F _ T.hu, if_neg]; simp [T.beta_u]
  unfold bk
  rw [hR, adm_rec F _ hpos hcard, hsig, Finset.sum_pair T.uy, Finset.sum_pair T.uy, e1, e2, Yu,
    T.Y_y]
  simp

theorem bk_u (T : TestData N F H D u y) :
    bk N F H (D.sum + u + y) (testSet D u y \ insert u D.toFinset) = 1 := by
  have hR : testSet D u y \ insert u D.toFinset = {y} := by
    ext x
    simp only [Finset.mem_sdiff, mem_I, List.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h, hn⟩
      · exact absurd (Or.inr h) hn
      · exact absurd (Or.inl h) hn
      · exact h
    · rintro rfl
      refine ⟨Or.inr (Or.inr rfl), ?_⟩
      rintro (h | h)
      · exact T.uy h.symm
      · exact T.y_nmem h
  unfold bk
  rw [hR, T.Y_y, Finset.sum_singleton, Finset.erase_singleton, adm_empty]
  simp

theorem bk_I :
    bk N F H (D.sum + u + y) (testSet D u y \ testSet D u y) = 0 := by
  simp [bk, adm_empty]

/-- The propagation identity `eq:propagation`, before the profile is used. -/
theorem identity (hc : Consistent N F H) (T : TestData N F H D u y) :
    (if sgn F u ≠ sgn (revCuts N H) (u + y) then (1 : ℤ) else 0)
      - (if sgn F u ≠ sgn (revCuts N F) (D.sum + u + y) then 1 else 0) + 1
      = beta N F H (D.sum + u + y) * sgn F y := by
  have hc2 : 2 ≤ (testSet D u y).card := by rw [T.card_I]; omega
  have hN : sig (testSet D u y) < N := by rw [T.sig_I]; exact T.small
  have pre := prefix_identity hc T.I_pos hc2 hN
  rw [T.sig_I] at pre
  have hα : alpha F H (D.sum + u + y) = 0 := by
    unfold alpha; rw [T.alpha_k]; simp
  rw [hα, zero_mul, add_zero] at pre
  have hsumR : ∑ j ∈ testSet D u y, sgn F j * adm F H ((testSet D u y).erase j) = sgn F y := by
    rw [Finset.sum_eq_single y]
    · have : (testSet D u y).erase y = insert u D.toFinset := by
        rw [I_eq_insert, Finset.erase_insert]
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => T.uy h.symm, T.y_nmem_D⟩
      rw [this, T.X_u, mul_one]
    · intro j hj hjy
      rw [T.X_erase_I hj hjy, mul_zero]
    · intro h; exact absurd y_mem_I h
  rw [hsumR] at pre
  change ∑ J ∈ (testSet D u y).powerset,
    adm F H J * bk N F H (D.sum + u + y) (testSet D u y \ J) = _ at pre
  have hne : D.toFinset ≠ insert u D.toFinset := by
    intro h
    exact T.u_nmem_D (h ▸ Finset.mem_insert_self _ _)
  have hsub : ({D.toFinset, insert u D.toFinset} : Finset (Finset ℕ)) ⊆
      (testSet D u y).powerset := by
    intro J hJ
    rw [Finset.mem_powerset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl
    · exact Finset.subset_union_left
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact u_mem_I
      · exact mem_I.mpr (Or.inl (List.mem_toFinset.mp h))
  have hzero : ∀ J ∈ (testSet D u y).powerset,
      J ∉ ({D.toFinset, insert u D.toFinset} : Finset (Finset ℕ)) →
      adm F H J * bk N F H (D.sum + u + y) (testSet D u y \ J) = 0 := by
    intro J hJ hnot
    have hJI : J ⊆ testSet D u y := Finset.mem_powerset.mp hJ
    by_cases hX : adm F H J = 0
    · rw [hX, zero_mul]
    rcases T.fam _ J rfl hJI hX with ⟨i, hi, rfl⟩ | rfl | rfl
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exfalso; rw [jset_zero, adm_empty] at hX; exact hX rfl
      · rcases Nat.lt_or_ge i D.length with hlt | hge
        · rw [T.bk_prefix hi0 hlt, mul_zero]
        · exfalso
          have : i = D.length := by omega
          subst this
          apply hnot
          rw [jset_len]; simp
    · exfalso; apply hnot; simp
    · rw [bk_I, mul_zero]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hne] at pre
  have hXq : adm F H D.toFinset = 1 := by
    rw [← jset_len]; exact T.X_jset _ T.length_pos le_rfl
  rw [hXq, T.X_u, T.bk_Jq, T.bk_u] at pre
  linarith

end TestData

/-! ### The statement of `lem:propagation` -/

/-- A position is neutral when the four signs `f, g, r, t` agree there. -/
def Neutral (N : ℕ) (F H : Finset ℕ) (x : ℕ) : Prop :=
  sgn F x = sgn H x ∧ sgn F x = sgn (revCuts N F) x ∧ sgn F x = sgn (revCuts N H) x

/-- A defect for a list of total weight `d` (`sec:propagation`): a neutral position `u ∉ ℓℤ`
with `0 < u < N - d` and `f_u ≠ f_{d+u}`. -/
def IsDefect (N : ℕ) (F H : Finset ℕ) (ℓ d u : ℕ) : Prop :=
  Neutral N F H u ∧ ¬ ℓ ∣ u ∧ 0 < u ∧ u < N - d ∧ sgn F u ≠ sgn F (d + u)

/-- The lists `D = (a_1, …, a_q)` of `sec:propagation`: distinct proper positions, the first a
switch, the others in `ℓℤ ∖ pℤ`. -/
structure PropList (N : ℕ) (F H : Finset ℕ) (p ℓ : ℕ) (D : List ℕ) : Prop where
  ne_nil : D ≠ []
  nodup : D.Nodup
  proper : ∀ a ∈ D, 0 < a ∧ a < N
  head_switch : ∀ a ∈ D.head?, a ∈ switches N F H
  tail_mem : ∀ b ∈ D.tail, ℓ ∣ b ∧ ¬ p ∣ b

/-- The two conditions of `lem:propagation` for the test `(u, y)`, with `I = J_q ∪ {u, y}` and
`k = d + u + y`: (1) after the first `i` entries of `D`, the only member of `I ∖ J_i` allowed next
by the rule for `X` is `a_{i+1}`, which is allowed; (2) `t_{k - s_i} = r_k` for `1 ≤ i < q`. -/
def TestConds (N : ℕ) (F H : Finset ℕ) (D : List ℕ) (u y : ℕ) : Prop :=
  (∀ i < D.length, ∀ j ∈ (D.toFinset ∪ {u, y}) \ (D.take i).toFinset,
      (sgn F j ≠ sgn H ((D.take i).sum + j) ↔ j = D.getD i 0)) ∧
    ∀ i, 1 ≤ i → i < D.length →
      sgn (revCuts N H) (D.sum + u + y - (D.take i).sum) = sgn (revCuts N F) (D.sum + u + y)

/-- The hypothesis of `lem:propagation`: both conditions for every defect `u` and every `y > 0`
with `B0(y) ≠ 0` and `u + y < h`, where `h = N - d`. -/
def PropHyp (N : ℕ) (F H : Finset ℕ) (p ℓ : ℕ) (B0 : ZMod p → ℤ) (D : List ℕ) : Prop :=
  ∀ u : ℕ, IsDefect N F H ℓ D.sum u → ∀ y : ℕ, 0 < y → B0 (y : ZMod p) ≠ 0 → u + y < N - D.sum →
    TestConds N F H D u y

/-! ### Facts from the profile -/

namespace Profile

variable {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ}

theorem ell_dvd_N (hp : Profile N F H p ℓ B0) : ℓ ∣ N := hp.ell_dvd.trans hp.p_dvd

theorem B0_period (hp : Profile N F H p ℓ B0) (x : ZMod p) : B0 (x + ℓ) = B0 x :=
  hp.least_period.1.2 x

theorem B0_congr_int (hp : Profile N F H p ℓ B0) (x : ZMod p) (m : ℤ) :
    B0 (x + (m : ZMod p) * ℓ) = B0 x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have e : x + (((i : ℤ) + 1 : ℤ) : ZMod p) * ℓ = (x + ((i : ℤ) : ZMod p) * ℓ) + ℓ := by
      push_cast; ring
    rw [e, hp.B0_period, ih]
  | pred i ih =>
    have h1 := hp.B0_period (x + ((-(i : ℤ) - 1 : ℤ) : ZMod p) * ℓ)
    have e : x + ((-(i : ℤ) - 1 : ℤ) : ZMod p) * ℓ + ℓ = x + ((-(i : ℤ) : ℤ) : ZMod p) * ℓ := by
      push_cast; ring
    rw [e, ih] at h1
    exact h1.symm

theorem B0_cong (hp : Profile N F H p ℓ B0) {x y : ZMod p} {m : ℤ} (h : x = y + m * ℓ) :
    B0 x = B0 y := by
  rw [h]; exact hp.B0_congr_int y m

theorem B0_of_dvd (hp : Profile N F H p ℓ B0) {n : ℕ} (h : ℓ ∣ n) : B0 (n : ZMod p) = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [← hp.B0_zero]
  exact hp.B0_cong (m := c) (by push_cast; ring)

theorem B0_add_dvd (hp : Profile N F H p ℓ B0) {m : ℕ} (h : ℓ ∣ m) (x : ℕ) :
    B0 ((m + x : ℕ) : ZMod p) = B0 (x : ZMod p) := by
  obtain ⟨c, rfl⟩ := h
  exact hp.B0_cong (m := c) (by push_cast; ring)

theorem B0_modEq (hp : Profile N F H p ℓ B0) {a b : ℕ} (h : a ≡ b [MOD ℓ]) :
    B0 (a : ZMod p) = B0 (b : ZMod p) := by
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp h
  refine hp.B0_cong (m := -k) ?_
  have := congrArg (Int.cast : ℤ → ZMod p) (show (b : ℤ) = a + ℓ * k by omega)
  push_cast at this
  rw [show (a : ZMod p) = b + ((-k : ℤ) : ZMod p) * ℓ by push_cast; rw [this]; ring]

theorem not_dvd_p (hp : Profile N F H p ℓ B0) {x : ℕ} (h : ¬ ℓ ∣ x) : ¬ p ∣ x :=
  fun hx => h (hp.ell_dvd.trans hx)

theorem not_dvd_p_sub (hp : Profile N F H p ℓ B0) {x : ℕ} (hxN : x ≤ N) (h : ¬ p ∣ x) :
    ¬ p ∣ N - x := fun hx => h ((Nat.dvd_sub_iff_right hxN hp.p_dvd).mp hx)

theorem beta_eq (hp : Profile N F H p ℓ B0) {x : ℕ} (hx0 : 0 < x) (hxN : x < N)
    (hpx : ¬ p ∣ x) : beta N F H x = B0 (x : ZMod p) := by
  unfold beta
  rw [sgn_rev N H hx0 hxN.le,
    ← hp.agree (N - x) (by omega) (by omega) (hp.not_dvd_p_sub hxN.le hpx)]
  exact hp.profile x hx0 hxN hpx

theorem B0_eq_sgn (hp : Profile N F H p ℓ B0) {x : ℕ} (hx0 : 0 < x) (hxN : x < N)
    (hpx : ¬ p ∣ x) (hB : B0 (x : ZMod p) ≠ 0) : B0 (x : ZMod p) = sgn F x := by
  have h := hp.profile x hx0 hxN hpx
  rcases sgn_eq_or F x with h1 | h1 <;> rcases sgn_eq_or F (N - x) with h2 | h2 <;>
    rw [h1, h2] at h <;> omega

theorem neutral_iff (hp : Profile N F H p ℓ B0) {x : ℕ} (hx0 : 0 < x) (hxN : x < N)
    (hpx : ¬ p ∣ x) : Neutral N F H x ↔ B0 (x : ZMod p) = 0 := by
  have hb := hp.beta_eq hx0 hxN hpx
  have hag := hp.agree x hx0 hxN hpx
  constructor
  · rintro ⟨_, _, h3⟩
    rw [← hb]; unfold beta; rw [← h3]; simp
  · intro h0
    rw [h0] at hb
    unfold beta at hb
    have hrev := sgn_rev N F hx0 hxN.le
    have hag2 := hp.agree (N - x) (by omega) (by omega) (hp.not_dvd_p_sub hxN.le hpx)
    have hrevH := sgn_rev N H hx0 hxN.le
    refine ⟨hag, ?_, ?_⟩
    · rw [hrev]
      rcases sgn_eq_or F x with h1 | h1 <;> rcases sgn_eq_or (revCuts N H) x with h2 | h2 <;>
        rcases sgn_eq_or F (N - x) with h3 | h3 <;> rw [h1, h2] at hb <;> omega
    · rcases sgn_eq_or F x with h1 | h1 <;> rcases sgn_eq_or (revCuts N H) x with h2 | h2 <;>
        rw [h1, h2] at hb <;> omega

end Profile

theorem neutral_reflect {N : ℕ} {F H : Finset ℕ} {x : ℕ} (hx0 : 0 < x) (hxN : x < N)
    (h : Neutral N F H x) : Neutral N F H (N - x) := by
  obtain ⟨h1, h2, h3⟩ := h
  have a1 := sgn_rev N F hx0 hxN.le
  have a2 := sgn_rev N H hx0 hxN.le
  have b1 := sgn_rev N F (show 0 < N - x by omega) (by omega : N - x ≤ N)
  have b2 := sgn_rev N H (show 0 < N - x by omega) (by omega : N - x ≤ N)
  rw [show N - (N - x) = x by omega] at b1 b2
  refine ⟨?_, ?_, ?_⟩
  · rw [← a1, ← a2, ← h2]; exact h3
  · rw [b1, ← a1, ← h2]
  · rw [b2, ← a1, ← h2]; exact h1

/-- The hypotheses of `lem:propagation`. -/
structure Ctx (N : ℕ) (F H : Finset ℕ) (p ℓ : ℕ) (B0 : ZMod p → ℤ) (D : List ℕ) : Prop where
  hc : Consistent N F H
  hp : Profile N F H p ℓ B0
  hD : PropList N F H p ℓ D
  hh : ℓ ≤ N - D.sum
  hyp : PropHyp N F H p ℓ B0 D

namespace Ctx

variable {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ} {D : List ℕ}

theorem dvd_of_mem (C : Ctx N F H p ℓ B0 D) {a : ℕ} (ha : a ∈ D) : ℓ ∣ a := by
  obtain ⟨a0, tl, hDeq⟩ := List.exists_cons_of_ne_nil C.hD.ne_nil
  rcases List.mem_cons.mp (hDeq ▸ ha) with h | h
  · have := C.hD.head_switch a0 (by rw [hDeq]; simp)
    rw [h]
    exact C.hp.ell_dvd.trans (C.hp.p_dvd_switch a0 this)
  · exact (C.hD.tail_mem a (by rw [hDeq]; simpa using h)).1

theorem ell_dvd_sum (C : Ctx N F H p ℓ B0 D) : ℓ ∣ D.sum :=
  List.dvd_sum fun _ ha => C.dvd_of_mem ha

theorem sum_lt (C : Ctx N F H p ℓ B0 D) : D.sum < N := by
  have := C.hh; have := C.hp.three_le_ell; omega

theorem ell_dvd_h (C : Ctx N F H p ℓ B0 D) : ℓ ∣ N - D.sum :=
  Nat.dvd_sub C.hp.ell_dvd_N C.ell_dvd_sum

theorem defect_B0 (C : Ctx N F H p ℓ B0 D) {u : ℕ} (hu : IsDefect N F H ℓ D.sum u) :
    B0 (u : ZMod p) = 0 := by
  obtain ⟨hn, hl, h0, hlt, _⟩ := hu
  exact (C.hp.neutral_iff h0 (by omega) (C.hp.not_dvd_p hl)).mp hn

theorem neutral_add (C : Ctx N F H p ℓ B0 D) {u : ℕ} (hu : IsDefect N F H ℓ D.sum u) :
    Neutral N F H (D.sum + u) := by
  have hd := C.sum_lt
  have hl : ¬ ℓ ∣ D.sum + u := fun h => hu.2.1 ((Nat.dvd_add_right C.ell_dvd_sum).mp h)
  refine (C.hp.neutral_iff (by have := hu.2.2.1; omega) (by have := hu.2.2.2.1; omega)
    (C.hp.not_dvd_p hl)).mpr ?_
  rw [C.hp.B0_add_dvd C.ell_dvd_sum]; exact C.defect_B0 hu

/-- Reflection interchanges the two signs of a defect (`sec:propagation`). -/
theorem defect_reflect (C : Ctx N F H p ℓ B0 D) {u : ℕ} (hu : IsDefect N F H ℓ D.sum u) :
    IsDefect N F H ℓ D.sum (N - D.sum - u) ∧ sgn F (N - D.sum - u) = - sgn F u := by
  have hd := C.sum_lt
  obtain ⟨hn, hl, h0, hlt, hdef⟩ := hu
  have hnd := C.neutral_add ⟨hn, hl, h0, hlt, hdef⟩
  have hnr := neutral_reflect (by omega : 0 < D.sum + u) (by omega : D.sum + u < N) hnd
  rw [show N - (D.sum + u) = N - D.sum - u by omega] at hnr
  have hr1 := sgn_rev N F (by omega : 0 < D.sum + u) (by omega : D.sum + u ≤ N)
  have hr2 := sgn_rev N F h0 (by omega : u ≤ N)
  rw [show N - (D.sum + u) = N - D.sum - u by omega] at hr1
  have e1 : sgn F (N - D.sum - u) = sgn F (D.sum + u) := by
    rw [← hr1]; exact hnd.2.1.symm
  have e2 : sgn F (D.sum + (N - D.sum - u)) = sgn F u := by
    rw [show D.sum + (N - D.sum - u) = N - u by omega, ← hr2]; exact hn.2.1.symm
  have hndl : ¬ ℓ ∣ N - D.sum - u := by
    intro h
    apply hl
    have := Nat.dvd_sub C.ell_dvd_h h
    rwa [show N - D.sum - (N - D.sum - u) = u by omega] at this
  refine ⟨⟨hnr, hndl, by omega, by omega, ?_⟩, ?_⟩
  · rw [e1, e2]; exact fun h => hdef h.symm
  · rw [e1]
    rcases sgn_eq_or F u with h1 | h1 <;> rcases sgn_eq_or F (D.sum + u) with h2 | h2 <;>
      rw [h1, h2] at hdef ⊢ <;> omega

theorem beta_D (C : Ctx N F H p ℓ B0 D) {a : ℕ} (ha : a ∈ D) :
    sgn F a = sgn (revCuts N H) a := by
  have hpr := C.hD.proper a ha
  obtain ⟨a0, tl, hDeq⟩ := List.exists_cons_of_ne_nil C.hD.ne_nil
  rcases List.mem_cons.mp (hDeq ▸ ha) with h | h
  · have hsw : a ∈ switches N F H := by
      rw [h]; exact C.hD.head_switch a0 (by rw [hDeq]; simp)
    have hne : sgn F a ≠ sgn H a := (Finset.mem_filter.mp hsw).2
    have lin := linear_rel C.hc hpr.1 hpr.2
    rcases sgn_eq_or F a with h1 | h1 <;> rcases sgn_eq_or H a with h2 | h2 <;>
      rcases sgn_eq_or (revCuts N F) a with h3 | h3 <;>
      rcases sgn_eq_or (revCuts N H) a with h4 | h4 <;> omega
  · have ht := C.hD.tail_mem a (by rw [hDeq]; simpa using h)
    exact ((C.hp.neutral_iff hpr.1 hpr.2 ht.2).mpr (C.hp.B0_of_dvd ht.1)).2.2

theorem not_dvd_add (C : Ctx N F H p ℓ B0 D) {u y : ℕ} (hu : IsDefect N F H ℓ D.sum u)
    (hB : B0 (y : ZMod p) ≠ 0) : ¬ ℓ ∣ u + y := by
  rintro ⟨c, hc⟩
  apply hB
  have e : (y : ZMod p) = -(u : ZMod p) + ((c : ℤ) : ZMod p) * ℓ := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hc
    push_cast at this ⊢
    linear_combination this
  rw [C.hp.B0_cong e, C.hp.B0_odd, C.defect_B0 hu, neg_zero]

theorem testData (C : Ctx N F H p ℓ B0 D) {u y : ℕ} (hu : IsDefect N F H ℓ D.sum u) (hy : 0 < y)
    (hB : B0 (y : ZMod p) ≠ 0) (hlt : u + y < N - D.sum) : TestData N F H D u y := by
  have hd := C.sum_lt
  have hpD := C.hD.proper
  have hyl : ¬ ℓ ∣ y := fun h => hB (C.hp.B0_of_dvd h)
  have hyp' : ¬ p ∣ y := C.hp.not_dvd_p hyl
  have hnadd := C.not_dvd_add hu hB
  have hk : ¬ ℓ ∣ D.sum + u + y := by
    rw [add_assoc]; exact fun h => hnadd ((Nat.dvd_add_right C.ell_dvd_sum).mp h)
  have hdu : ¬ ℓ ∣ D.sum + u := fun h => hu.2.1 ((Nat.dvd_add_right C.ell_dvd_sum).mp h)
  have hdy : ¬ ℓ ∣ D.sum + y := fun h => hyl ((Nat.dvd_add_right C.ell_dvd_sum).mp h)
  have hu0 := hu.2.2.1
  have hult := hu.2.2.2.1
  have hcnd := C.hyp u hu y hy hB hlt
  refine ⟨C.hD.ne_nil, C.hD.nodup, fun a ha => (C.hD.proper a ha).1, hu0, hy, ?_, ?_, ?_, ?_,
    fun a ha => C.beta_D ha, hu.1.2.2, ?_, ?_, ?_, ?_, hcnd.1, hcnd.2⟩
  · exact fun h => hu.2.1 (C.dvd_of_mem h)
  · exact fun h => hyl (C.dvd_of_mem h)
  · intro h; subst h; exact hB (C.defect_B0 hu)
  · omega
  · intro h
    have := C.hp.beta_eq hy (by omega) hyp'
    unfold beta at this
    rw [h] at this
    exact hB (by omega)
  · exact C.hp.agree _ (by omega) (by omega) (C.hp.not_dvd_p hk)
  · rw [← C.hp.agree (D.sum + u) (by omega) (by omega) (C.hp.not_dvd_p hdu)]
    exact hu.2.2.2.2
  · rw [← C.hp.agree (D.sum + y) (by omega) (by omega) (C.hp.not_dvd_p hdy)]
    have h1 := C.hp.B0_eq_sgn hy (by omega) hyp' hB
    have h2 : B0 ((D.sum + y : ℕ) : ZMod p) = B0 (y : ZMod p) :=
      C.hp.B0_add_dvd C.ell_dvd_sum y
    have h3 := C.hp.B0_eq_sgn (x := D.sum + y) (by omega) (by omega) (C.hp.not_dvd_p hdy)
      (by rw [h2]; exact hB)
    rw [← h1, ← h3]
    exact h2.symm

/-- `eq:propagation` read off the profile, for a positive displacement `y`: the alternative of
`lem:propagation`. -/
theorem alt_pos (C : Ctx N F H p ℓ B0 D) {u y : ℕ} (hu : IsDefect N F H ℓ D.sum u) (hy : 0 < y)
    (hB : B0 (y : ZMod p) ≠ 0) (hlt : u + y < N - D.sum) :
    (B0 ((u + y : ℕ) : ZMod p) ≠ 0 → B0 ((u + y : ℕ) : ZMod p) = B0 (y : ZMod p)) ∧
    (B0 ((u + y : ℕ) : ZMod p) = 0 →
      IsDefect N F H ℓ D.sum (u + y) ∧ sgn F (u + y) = sgn F u) := by
  have hd := C.sum_lt
  have T := C.testData hu hy hB hlt
  have id := T.identity C.hc
  have hnadd := C.not_dvd_add hu hB
  have hk : ¬ ℓ ∣ D.sum + u + y := by
    rw [add_assoc]; exact fun h => hnadd ((Nat.dvd_add_right C.ell_dvd_sum).mp h)
  have hyl : ¬ ℓ ∣ y := fun h => hB (C.hp.B0_of_dvd h)
  have hyp' : ¬ p ∣ y := C.hp.not_dvd_p hyl
  have hβ : beta N F H (D.sum + u + y) = B0 ((u + y : ℕ) : ZMod p) := by
    rw [C.hp.beta_eq (by omega) (by omega) (C.hp.not_dvd_p hk), add_assoc,
      C.hp.B0_add_dvd C.ell_dvd_sum]
  have hfy : sgn F y = B0 (y : ZMod p) := (C.hp.B0_eq_sgn hy (by omega) hyp' hB).symm
  have hbd : -1 ≤ B0 ((u + y : ℕ) : ZMod p) ∧ B0 ((u + y : ℕ) : ZMod p) ≤ 1 := by
    rw [← hβ]; unfold beta
    rcases sgn_eq_or F (D.sum + u + y) with h1 | h1 <;>
      rcases sgn_eq_or (revCuts N H) (D.sum + u + y) with h2 | h2 <;> (rw [h1, h2]; omega)
  have hc1 : B0 (y : ZMod p) = 1 ∨ B0 (y : ZMod p) = -1 := by
    rw [← hfy]; exact sgn_eq_or F y
  rw [hβ, hfy] at id
  refine ⟨fun hne => ?_, fun h0 => ?_⟩
  · rcases hc1 with hc | hc <;> rw [hc] at id ⊢ <;> split_ifs at id <;> omega
  · rw [h0, zero_mul] at id
    have hA : ¬ (sgn F u ≠ sgn (revCuts N H) (u + y)) := by
      intro h1; rw [if_pos h1] at id; split_ifs at id <;> omega
    have hB' : sgn F u ≠ sgn (revCuts N F) (D.sum + u + y) := by
      intro h2; rw [if_neg (not_not.mpr h2)] at id; split_ifs at id; omega
    have hk' : ¬ ℓ ∣ D.sum + (u + y) := by rw [← add_assoc]; exact hk
    have hn1 : Neutral N F H (u + y) :=
      (C.hp.neutral_iff (by omega) (by omega) (C.hp.not_dvd_p hnadd)).mpr h0
    have hn2 : Neutral N F H (D.sum + (u + y)) :=
      (C.hp.neutral_iff (by omega) (by omega) (C.hp.not_dvd_p hk')).mpr
        (by rw [C.hp.B0_add_dvd C.ell_dvd_sum]; exact h0)
    have hsame : sgn F (u + y) = sgn F u := hn1.2.2.trans (not_not.mp hA).symm
    refine ⟨⟨hn1, hnadd, by omega, hlt, ?_⟩, hsame⟩
    rw [hsame, hn2.2.1]
    rw [add_assoc] at hB'
    exact hB'

/-- The alternative of `lem:propagation` for a target position `w` and displacement `w - u` of
either sign (the negative displacements by reflection). -/
theorem alt (C : Ctx N F H p ℓ B0 D) {u w : ℕ} (hu : IsDefect N F H ℓ D.sum u) (hw0 : 0 < w)
    (hwh : w < N - D.sum) (hdisp : B0 ((w : ZMod p) - u) ≠ 0) :
    (B0 (w : ZMod p) ≠ 0 → B0 (w : ZMod p) = B0 ((w : ZMod p) - u)) ∧
    (B0 (w : ZMod p) = 0 → IsDefect N F H ℓ D.sum w ∧ sgn F w = sgn F u) := by
  rcases lt_trichotomy u w with huw | huw | huw
  · obtain ⟨y, rfl⟩ : ∃ y, w = u + y := ⟨w - u, by omega⟩
    have e : ((u + y : ℕ) : ZMod p) - u = (y : ZMod p) := by push_cast; ring
    rw [e] at hdisp ⊢
    exact C.alt_pos hu (by omega) hdisp hwh
  · subst huw
    exact absurd (by rw [sub_self, C.hp.B0_zero]) hdisp
  · obtain ⟨hr, hsr⟩ := C.defect_reflect hu
    have hB' : B0 ((u - w : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_sub huw.le, ← neg_sub, C.hp.B0_odd]
      exact neg_ne_zero.mpr hdisp
    have hy' : B0 ((u - w : ℕ) : ZMod p) = - B0 ((w : ZMod p) - u) := by
      rw [Nat.cast_sub huw.le, ← neg_sub, C.hp.B0_odd]
    have hu0 := hu.2.2.1
    have hult := hu.2.2.2.1
    have hd := C.sum_lt
    obtain ⟨A1, A2⟩ := C.alt_pos hr (by omega : 0 < u - w) hB'
      (by omega : (N - D.sum - u) + (u - w) < N - D.sum)
    rw [show (N - D.sum - u) + (u - w) = N - D.sum - w by omega] at A1 A2
    have hneg : B0 ((N - D.sum - w : ℕ) : ZMod p) = - B0 (w : ZMod p) := by
      obtain ⟨c, hc⟩ := C.ell_dvd_h
      rw [← C.hp.B0_odd]
      refine C.hp.B0_cong (m := c) ?_
      rw [Nat.cast_sub (by omega : w ≤ N - D.sum), hc]
      push_cast; ring
    refine ⟨fun hne => ?_, fun h0 => ?_⟩
    · have := A1 (by rw [hneg]; exact neg_ne_zero.mpr hne)
      rw [hneg, hy'] at this
      omega
    · obtain ⟨hd1, hs1⟩ := A2 (by rw [hneg, h0, neg_zero])
      obtain ⟨hd2, hs2⟩ := C.defect_reflect hd1
      rw [show N - D.sum - (N - D.sum - w) = w by omega] at hd2 hs2
      refine ⟨hd2, ?_⟩
      rw [hs2, hs1, hsr, neg_neg]

theorem exists_level (C : Ctx N F H p ℓ B0 D) {u : ℕ} (hu : IsDefect N F H ℓ D.sum u) :
    ∃ b : ZMod p, B0 b ≠ 0 ∧ B0 ((u : ZMod p) + b) ≠ B0 b := by
  by_contra hcon
  push Not at hcon
  have chain : ∀ z : ZMod p, B0 z ≠ 0 → ∀ j : ℕ, B0 (z + j * u) = B0 z := by
    intro z hz j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : z + ((j + 1 : ℕ) : ZMod p) * u = (u : ZMod p) + (z + j * u) := by push_cast; ring
      rw [e, hcon _ (by rw [ih]; exact hz), ih]
  have hp1 : 1 ≤ p := by have := C.hp.one_lt; omega
  have hper : ∀ x : ZMod p, B0 (x + u) = B0 x := by
    intro x
    by_cases hx : B0 x = 0
    · by_contra hne
      have hz : B0 (x + u) ≠ 0 := fun h => hne (by rw [h, hx])
      have h1 := chain (x + u) hz (p - 1)
      have e : x + u + ((p - 1 : ℕ) : ZMod p) * u = x := by
        rw [Nat.cast_sub hp1, ZMod.natCast_self]; push_cast; ring
      rw [e] at h1
      exact hz (by rw [← h1]; exact hx)
    · rw [add_comm]; exact hcon x hx
  have hmod : ∀ n : ℕ, (∀ x : ZMod p, B0 (x + n) = B0 x) → ℓ ∣ n := by
    intro n hn
    by_contra hnd
    have hpos : 0 < n % ℓ := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hmem : n % ℓ ∈ {q : ℕ | 0 < q ∧ ∀ x : ZMod p, B0 (x + q) = B0 x} := by
      refine ⟨hpos, fun x => ?_⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n = n % ℓ + ℓ * k := ⟨n / ℓ, (Nat.mod_add_div n ℓ).symm⟩
      have e : x + (n : ZMod p) = (x + ((n % ℓ : ℕ) : ZMod p)) + ((k : ℤ) : ZMod p) * ℓ := by
        conv_lhs => rw [hk]
        push_cast; ring
      rw [← hn x]
      exact (C.hp.B0_cong e).symm
    have h1 := C.hp.least_period.2 hmem
    have h2 := Nat.mod_lt n (by have := C.hp.three_le_ell; omega : 0 < ℓ)
    omega
  exact hu.2.1 (hmod u hper)

theorem main (C : Ctx N F H p ℓ B0 D) {u : ℕ} (hu : IsDefect N F H ℓ D.sum u) :
    ∀ v, 0 < v → v < N - D.sum → v ≡ u [MOD ℓ] →
      sgn F v = sgn F u ∧ sgn F u ≠ sgn F (D.sum + v) := by
  intro v hv0 hvh hvu
  have : NeZero p := ⟨by have := C.hp.one_lt; omega⟩
  have hℓ3 := C.hp.three_le_ell
  obtain ⟨b, hb, hub⟩ := C.exists_level hu
  have hu0 : B0 (u : ZMod p) = 0 := C.defect_B0 hu
  -- the representative `w` of `u + b` modulo `ℓ`
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = ((u : ZMod p) + b).val % ℓ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ((u : ZMod p) + b).val = w + ℓ * c :=
    ⟨((u : ZMod p) + b).val / ℓ, by rw [hw]; exact (Nat.mod_add_div _ _).symm⟩
  have hzval : (((u : ZMod p) + b).val : ZMod p) = (u : ZMod p) + b := ZMod.natCast_zmod_val _
  have hwz : (w : ZMod p) = (u : ZMod p) + b - ((c : ℤ) : ZMod p) * ℓ := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hc
    push_cast at this
    rw [hzval] at this
    push_cast
    linear_combination -this
  have hw_cong : B0 (w : ZMod p) = B0 ((u : ZMod p) + b) :=
    C.hp.B0_cong (m := -(c : ℤ)) (by rw [hwz]; push_cast; ring)
  have hw_diff : B0 ((w : ZMod p) - u) = B0 b :=
    C.hp.B0_cong (m := -(c : ℤ)) (by rw [hwz]; push_cast; ring)
  have hwlt : w < ℓ := by rw [hw]; exact Nat.mod_lt _ (by omega)
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · exfalso
      apply hb
      rw [← hw_diff, h0]
      simp only [Nat.cast_zero, zero_sub]
      rw [C.hp.B0_odd, hu0, neg_zero]
    · exact h0
  have hwh : w < N - D.sum := by have := C.hh; omega
  obtain ⟨A1, A2⟩ := C.alt hu hw0 hwh (by rw [hw_diff]; exact hb)
  have hB0w : B0 (w : ZMod p) = 0 := by
    by_contra hne
    exact hub (by rw [← hw_cong, A1 hne, hw_diff])
  obtain ⟨hdw, hfw⟩ := A2 hB0w
  -- from `w` to `v`
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp hvu
  have hvz : (v : ZMod p) = u - ((k : ℤ) : ZMod p) * ℓ := by
    have := congrArg (Int.cast : ℤ → ZMod p) (show (u : ℤ) = v + ℓ * k by omega)
    push_cast at this
    linear_combination -this
  have hdisp : B0 ((v : ZMod p) - w) ≠ 0 := by
    have e : (v : ZMod p) - w = -((w : ZMod p) - u) + ((-k : ℤ) : ZMod p) * ℓ := by
      rw [hvz]; push_cast; ring
    rw [C.hp.B0_cong e, C.hp.B0_odd, hw_diff]
    exact neg_ne_zero.mpr hb
  have hBv : B0 (v : ZMod p) = 0 := by
    rw [C.hp.B0_modEq hvu]; exact hu0
  obtain ⟨hdv, hfv⟩ := (C.alt hdw hv0 hvh hdisp).2 hBv
  have hfvu : sgn F v = sgn F u := hfv.trans hfw
  refine ⟨hfvu, ?_⟩
  have := hdv.2.2.2.2
  rwa [hfvu] at this

end Ctx

/-- `lem:propagation`.  Let `D = (a_1, …, a_q)` be a list of distinct proper positions with `a_1`
a switch and the others in `ℓℤ ∖ pℤ`, `d = a_1 + ⋯ + a_q` and `h = N - d ≥ ℓ`.  Assume, for every
defect `u` and every `y > 0` with `B0(y) ≠ 0` and `u + y < h`, the two conditions of
`TestConds` (with `I = J_q ∪ {u, y}` and `k = d + u + y`).  If `u` is a defect, then
`f_v = f_u ≠ f_{d+v}` for `0 < v < h` with `v ≡ u (mod ℓ)`. -/
theorem propagation {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ}
    (hc : Consistent N F H) (hp : Profile N F H p ℓ B0)
    {D : List ℕ} (hD : PropList N F H p ℓ D)
    (hh : ℓ ≤ N - D.sum) (hyp : PropHyp N F H p ℓ B0 D) {u : ℕ}
    (hu : IsDefect N F H ℓ D.sum u) :
    ∀ v, 0 < v → v < N - D.sum → v ≡ u [MOD ℓ] →
      sgn F v = sgn F u ∧ sgn F u ≠ sgn F (D.sum + v) :=
  Ctx.main ⟨hc, hp, hD, hh, hyp⟩ hu

end SkewRibbonClock
