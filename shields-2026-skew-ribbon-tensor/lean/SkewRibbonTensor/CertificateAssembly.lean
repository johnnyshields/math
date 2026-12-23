/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Finset.Sort
import SkewRibbonTensor.Certificate
import SkewRibbonTensor.BasisSelection
import SkewRibbonTensor.PinnedEntry
import SkewRibbonTensor.Repetition

/-!
# Selecting birth certificates

The first changing birth is the first supported change. At that birth the pinned-entry
coefficient gives the inventory formula once the diagonal has been computed. The greedy list
of individual comparisons depends on the chosen triples and samples, not on the column bits.
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings

/-- A supported displacement preserves the columns if all births up to it do. -/
theorem preservesAllCols_of_preserving_births {d m a : ℕ} {F P Q : Finset ℕ}
    (ha : IsSupported m P Q a)
    (hbirth : ∀ b ≤ a, isBirth P Q b → PreservesAllCols d m F b) :
    PreservesAllCols d m F a := by
  intro i hi hid j hj
  have hreach := sampleR_ne_zero_reach P Q ha.2.1 ha.1 ha.2.2
  have hpath : ∀ x, birthReach (birthSet P Q a) a 0 x →
      colBit d F i (j + x) = colBit d F i j := by
    intro x hx
    induction hx with
    | refl => simp
    | @tail x y _ hxy ih =>
      obtain ⟨hx, hy, b, hb, h | h⟩ := hxy
      · have hstep := hbirth b (birthSet_subset hb).2 (mem_birthSet_self hb)
          i hi hid (j + x) (by omega)
        have heq := sub_eq_zero.mp hstep
        have hidx : j + x + b = j + y := by omega
        change colBit d F i (j + x + b) = colBit d F i (j + x) at heq
        rw [hidx] at heq
        exact heq.trans ih
      · have hstep := hbirth b (birthSet_subset hb).2 (mem_birthSet_self hb)
          i hi hid (j + y) (by omega)
        have heq := sub_eq_zero.mp hstep
        have hidx : j + y + b = j + x := by omega
        change colBit d F i (j + y + b) = colBit d F i (j + y) at heq
        rw [hidx] at heq
        exact heq.symm.trans ih
  exact sub_eq_zero.mpr (hpath a hreach)

/-- The first changing birth is exactly the first supported change. -/
theorem firstSupportedChange_iff_first_changing_birth {d m k : ℕ} {F G' : Finset ℕ} :
    IsFirstSupportedChange d m F G' k ↔
      k < m ∧ isBirth (sampleCuts d m F) (sampleCuts d m G') k ∧
        ¬ PreservesAllCols d m F k ∧
        ∀ a < k, isBirth (sampleCuts d m F) (sampleCuts d m G') a →
          PreservesAllCols d m F a := by
  constructor
  · intro hk
    refine ⟨hk.1.1, ?_, hk.2.1, ?_⟩
    · by_contra hnot
      apply hk.2.1 (preservesAllCols_of_preserving_births hk.1 ?_)
      intro a ha hb
      have halt : a < k := lt_of_le_of_ne ha (fun he => hnot (he ▸ hb))
      exact hk.2.2 a halt ⟨lt_trans halt hk.1.1, hb.1, birth_supported _ _ _ hb⟩
    · intro a ha hb
      exact hk.2.2 a ha ⟨lt_trans ha hk.1.1, hb.1, birth_supported _ _ _ hb⟩
  · rintro ⟨hkm, hb, hchange, hbefore⟩
    refine ⟨⟨hkm, hb.1, birth_supported _ _ hkm hb⟩, hchange, ?_⟩
    intro a ha hs
    exact preservesAllCols_of_preserving_births hs (fun b hb => hbefore b (lt_of_le_of_lt hb ha))

/-- If no birth changes a column, there is no supported change. -/
theorem preservesAllCols_of_no_changing_birth {d m : ℕ} {F G' : Finset ℕ}
    (h : ∀ k < m, isBirth (sampleCuts d m F) (sampleCuts d m G') k →
      PreservesAllCols d m F k) :
    ∀ a, IsSupported m (sampleCuts d m F) (sampleCuts d m G') a → PreservesAllCols d m F a :=
  fun _ ha => preservesAllCols_of_preserving_births ha (fun k hk => h k (lt_of_le_of_lt hk ha.1))

/-- The least changing birth, if any, supplies a first supported change. Otherwise every
supported displacement preserves all columns. -/
theorem first_change_or_preserves_all_supported {d m : ℕ} {F G' : Finset ℕ} :
    (∃ k, IsFirstSupportedChange d m F G' k) ∨
      ∀ a, IsSupported m (sampleCuts d m F) (sampleCuts d m G') a → PreservesAllCols d m F a := by
  classical
  by_cases hex : ∃ k < m, isBirth (sampleCuts d m F) (sampleCuts d m G') k ∧
      ¬ PreservesAllCols d m F k
  · obtain ⟨hkm, hb, hchange⟩ := Nat.find_spec hex
    refine Or.inl ⟨Nat.find hex, firstSupportedChange_iff_first_changing_birth.mpr
      ⟨hkm, hb, hchange, ?_⟩⟩
    intro a ha hba
    by_contra hnp
    exact Nat.find_min hex ha ⟨lt_trans ha hkm, hba, hnp⟩
  · refine Or.inr (preservesAllCols_of_no_changing_birth fun a ha hba => ?_)
    by_contra hnp
    exact hex ⟨a, ha, hba, hnp⟩

/-- The lower-displacement input to the pinned diagonal formula, supplied by the first change. -/
theorem sampleR_mul_colDelta_eq_zero_before_first_change {d m k : ℕ} {F G' : Finset ℕ}
    (hk : IsFirstSupportedChange d m F G' k) :
    ∀ h : ℕ, 0 < h → ∀ hhk : h < k, ∀ i, 0 < i → i < d → ∀ j, j + h < m →
      sampleR m (sampleCuts d m F) (sampleCuts d m G') ⟨h, lt_trans hhk hk.1.1⟩ *
        (colDelta d F i j h : GridRing) = 0 := by
  intro h hh0 hhk i hi0 hid j hj
  by_cases hR : sampleR m (sampleCuts d m F) (sampleCuts d m G')
      ⟨h, lt_trans hhk hk.1.1⟩ = 0
  · rw [hR, zero_mul]
  · rw [hk.2.2 h hhk ⟨_, hh0, hR⟩ i hi0 hid j hj, Int.cast_zero, mul_zero]

/-- A first change has a nonzero selector among any family covering the prescribed orbits. -/
theorem first_change_has_chosen_selector {N d m p k b : ℕ} {F G' : Finset ℕ}
    {γ : ZMod d → ℤ} (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hk : IsFirstSupportedChange d m F G' k) (triple : Fin b → ℕ × ℕ × ℕ)
    (hvalid : ∀ t, IsTripleChoice d γ (triple t).1 (triple t).2.1 (triple t).2.2)
    (hcovers : ∀ r, 0 < r → r < d → ¬ IsColConst d m F r →
      ∃ t, (triple t).2.2 = r ∨ (triple t).2.2 = d - r) :
    k ≤ m - 2 ∧ ∃ t j, j + k < m ∧ selector d γ F (triple t).1 (triple t).2.2 k j ≠ 0 := by
  obtain ⟨hkm, r, hr0, hrd, _, _, hnc, _, _, _, hsel, hsel'⟩ := cor_first_change hprof hall hk
  obtain ⟨t, ht⟩ := hcovers r hr0 hrd hnc
  have hv := hvalid t
  rcases ht with ht | ht
  · rw [ht] at hv
    obtain ⟨j, hj, hj'⟩ := hsel _ _ hv
    exact ⟨hkm, t, j, by omega, by rwa [ht]⟩
  · rw [ht] at hv
    obtain ⟨j, hj, hj'⟩ := hsel' _ _ hv
    exact ⟨hkm, t, j, by omega, by rwa [ht]⟩

/-- The individual multiset prescribed for an entry at a birth. -/
noncomputable def birthCertificate (N d : ℕ) (P Q : Finset ℕ) (u v r k j : ℕ) : Multiset ℕ :=
  Bfamily N d u v r k j + (birthExt P Q k).map (d * ·)

/-- `eq:certificate` for actual inventory counts, using the diagonal of the actual pinned matrix.
The counts may be taken on either orientation of the second ribbon. -/
theorem birth_certificate_inventory {N d m p u v r k j : ℕ} {F G G' : Finset ℕ}
    {γ : ZMod d → ℤ} (hprof : ProfileData N d m p F G' γ)
    (hG : IsCutSet N G) (hG' : G' = G ∨ G' = revCuts N G)
    (hchoice : IsTripleChoice d γ u v r) (hjk : j + k < m)
    (hb : isBirth (sampleCuts d m F) (sampleCuts d m G') k)
    (hdiag : pinnedMatrix N d m u v r γ F G' ⟨j + k, hjk⟩ ⟨j, by omega⟩ =
      -sampleR m (sampleCuts d m F) (sampleCuts d m G') ⟨k, by omega⟩ *
        MvPolynomial.C (selector d γ F u r k j : ℚ)) :
    let lam := birthCertificate N d (sampleCuts d m F) (sampleCuts d m G') u v r k j
    let Δ : ℤ := (mult N F lam : ℤ) - (mult N G lam : ℤ)
    (multFactorial (Bfamily N d u v r k j) : ℤ) * Δ =
        γ (v : ZMod d) * birthSign (sampleCuts d m F) (sampleCuts d m G') k *
          selector d γ F u r k j ∧
      (selector d γ F u r k j ≠ 0 → |Δ| = 1 ∨ |Δ| = 2) := by
  dsimp only
  have hγ : |γ (v : ZMod d)| = 1 := by
    rcases hprof.γ_vals (v : ZMod d) with h | h | h
    · simp [h]
    · exact absurd h hchoice.2.2.2.2.1
    · simp [h]
  have hNpos : 0 < N := by
    rw [hprof.N_eq]
    exact Nat.mul_pos (by have := hprof.three_d; omega) (by omega)
  let lam := birthCertificate N d (sampleCuts d m F) (sampleCuts d m G') u v r k j
  have hmult := mult_eq_of_eq_or_rev hNpos hG hG' lam
  have hgrid := coeff_pinnedMatrix hprof.N_eq hprof.hF hprof.hG' hchoice hjk
    (birthExt_pos hb) (birthExt_sum hb)
  change _ = _ * _ * _ * ((mult N F lam : ℚ) - (mult N G' lam : ℚ)) at hgrid
  rw [hmult] at hgrid
  have heq := certificate_discrepancy_eq (by omega : k < m) hb hγ
    (μB := (multFactorial (Bfamily N d u v r k j) : ℤ))
    (ΔI := (mult N F lam : ℤ) - (mult N G lam : ℤ))
    (by
      push_cast
      exact hgrid) hdiag
  exact ⟨heq, fun hne => discrepancy_abs_one_or_two
    (by exact_mod_cast (multFactorial_pos (Bfamily N d u v r k j) : 1 ≤ _))
    hγ (abs_birthSign hb) hne (abs_selector_le_two hprof hchoice (by omega)) heq⟩

/-- The gcd of `m` and all its positive birth distances below `m`. -/
noncomputable def birthGcd (m : ℕ) (P Q : Finset ℕ) : ℕ :=
  Nat.gcd m ((birthSet P Q (m - 1)).gcd id)

private lemma birthGcd_dvd {m k : ℕ} {P Q : Finset ℕ} (hk : k < m) (hb : isBirth P Q k) :
    birthGcd m P Q ∣ k := by
  have hmem : k ∈ birthSet P Q (m - 1) :=
    birthSet_mono (by omega) (isBirth_iff_mem_birthSet.mp hb)
  exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (f := id) hmem)

private structure BirthRow (b m : ℕ) where
  shift : ℕ
  target : Fin b
  start : ℕ
  fits : start + shift < m

private def birthBatch (b m k : ℕ) : List (BirthRow b m) :=
  (List.finRange b).flatMap fun t =>
    (List.finRange (m - k)).map fun j => ⟨k, t, j.val, by have := j.isLt; omega⟩

open Classical in
private noncomputable def birthRows (b m : ℕ) (P Q : Finset ℕ) : List (BirthRow b m) :=
  (birthSet P Q (m - 2)).sort.flatMap (birthBatch b m)

private lemma mem_birthBatch {b m k : ℕ} {e : BirthRow b m} :
    e ∈ birthBatch b m k ↔ e.shift = k := by
  simp only [birthBatch, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨_, _, h⟩
    exact (congrArg BirthRow.shift h).symm
  · rcases e with ⟨a, t, j, hj⟩
    intro h
    change a = k at h
    subst a
    exact ⟨t, ⟨j, by omega⟩, rfl⟩

private lemma mem_birthRows {b m : ℕ} {P Q : Finset ℕ} {e : BirthRow b m} :
    e ∈ birthRows b m P Q ↔ isBirth P Q e.shift ∧ e.shift ≤ m - 2 := by
  simp only [birthRows, List.mem_flatMap, Finset.mem_sort, mem_birthBatch]
  constructor
  · rintro ⟨_, hk, rfl⟩
    exact ⟨mem_birthSet_self hk, (birthSet_subset hk).2⟩
  · rintro ⟨hb, hk⟩
    exact ⟨e.shift, birthSet_mono hk (isBirth_iff_mem_birthSet.mp hb), rfl⟩

private lemma birthRows_ordered (b m : ℕ) (P Q : Finset ℕ) :
    (birthRows b m P Q).Pairwise (fun a e => a.shift ≤ e.shift) := by
  rw [birthRows, List.pairwise_flatMap]
  refine ⟨fun _ _ => List.pairwise_iff_getElem.mpr ?_, ?_⟩
  · intro i j hi hj _
    exact ((mem_birthBatch.mp (List.getElem_mem hi)).trans
      (mem_birthBatch.mp (List.getElem_mem hj)).symm).le
  · apply (Finset.pairwise_sort _ (· ≤ ·)).imp
    intro a e h x hx y hy
    simpa only [mem_birthBatch.mp hx, mem_birthBatch.mp hy] using h

private def wordDelta {b m : ℕ} (t : Fin b) (reverse : Bool) {j k : ℕ} (hjk : j + k < m) :
    ((Fin b × Fin m → ℚ) →ₗ[ℚ] ℚ) :=
  let atRow (x : Fin m) : Fin m :=
    if reverse then ⟨m - 1 - x.val, by have := x.isLt; omega⟩ else x
  { toFun := fun w => w (t, atRow ⟨j + k, hjk⟩) - w (t, atRow ⟨j, by omega⟩)
    map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
    map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private lemma wordDelta_eq_zero {b m D : ℕ} {hD : 0 < D} {hDm : D ∣ m}
    {w : Fin b × Fin m → ℚ} (hw : w ∈ periodicSubspace b m D hD hDm)
    {k j : ℕ} (hDk : D ∣ k) (hjk : j + k < m) (t : Fin b) (reverse : Bool) :
    wordDelta t reverse hjk w = 0 := by
  cases reverse
  · simpa [wordDelta] using (periodic_diff_eq_zero hw hDk hjk t).1
  · simpa [wordDelta] using (periodic_diff_eq_zero hw hDk hjk t).2

open Classical in
private noncomputable def pinDelta {b m : ℕ} (d : ℕ) (target : Fin b → ℕ) (u : ℕ)
    {k : ℕ} (hk : 0 + k < m) : ((Fin b × Fin m → ℚ) →ₗ[ℚ] ℚ) :=
  if h : ∃ t, target t = u then wordDelta (Classical.choose h) false hk
  else if h : ∃ t, target t = d - u then wordDelta (Classical.choose h) true hk
  else 0

private noncomputable def birthForm {b m : ℕ} (d : ℕ) (γ : ZMod d → ℤ)
    (triple : Fin b → ℕ × ℕ × ℕ) (e : BirthRow b m) : ((Fin b × Fin m → ℚ) →ₗ[ℚ] ℚ) :=
  ((1 + |γ ((triple e.target).1 : ZMod d)| : ℤ) : ℚ) • wordDelta e.target false e.fits -
    pinDelta d (fun t => (triple t).2.2) (triple e.target).1 (k := e.shift)
      (by have := e.fits; omega)

private lemma birthForm_eq_zero {b m D d : ℕ} {γ : ZMod d → ℤ}
    {triple : Fin b → ℕ × ℕ × ℕ} {e : BirthRow b m} {hD : 0 < D} {hDm : D ∣ m}
    {w : Fin b × Fin m → ℚ} (hw : w ∈ periodicSubspace b m D hD hDm) (he : D ∣ e.shift) :
    birthForm d γ triple e w = 0 := by
  classical
  simp only [birthForm, LinearMap.sub_apply, LinearMap.smul_apply,
    wordDelta_eq_zero hw he, smul_zero, zero_sub, neg_eq_zero]
  unfold pinDelta
  split_ifs <;> first | exact wordDelta_eq_zero hw he _ _ _ | rfl

private def actualBirthWords {b m : ℕ} (d : ℕ) (F : Finset ℕ) (target : Fin b → ℕ) :
    (Fin b × Fin m → ℚ) := fun (t, j) => colBit d F (target t) j.val

private lemma birthForm_apply_actual {N d m p b : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (triple : Fin b → ℕ × ℕ × ℕ)
    (hvalid : ∀ t, IsTripleChoice d γ (triple t).1 (triple t).2.1 (triple t).2.2)
    (hneutral : ∀ t, γ ((triple t).2.2 : ZMod d) = 0)
    (hcovers : ∀ r, 0 < r → r < d → ¬ IsColConst d m F r →
      ∃ t, (triple t).2.2 = r ∨ (triple t).2.2 = d - r) (e : BirthRow b m) :
    birthForm d γ triple e (actualBirthWords d F (fun t => (triple t).2.2)) =
      (selector d γ F (triple e.target).1 (triple e.target).2.2 e.shift e.start : ℚ) := by
  classical
  let u := (triple e.target).1
  let r (t : Fin b) := (triple t).2.2
  have hk : 0 + e.shift < m := by have := e.fits; omega
  have hu0 : 0 < u := (hvalid e.target).1
  have hud : u < d := by
    have := (hvalid e.target).2.2.1
    have := (hvalid e.target).2.2.2.1
    omega
  have hp : pinDelta d r u hk (actualBirthWords d F r) = (colDelta d F u 0 e.shift : ℚ) := by
    unfold pinDelta
    split_ifs with hd hr
    · simp [wordDelta, actualBirthWords, Classical.choose_spec hd, colDelta, Int.cast_sub]
    · let t := Classical.choose hr
      have ht : r t = d - u := Classical.choose_spec hr
      have hrt0 : 0 < r t := by omega
      have hrtd : r t < d := by omega
      have hru : d - r t = u := by omega
      have hrev (x : ℕ) (hx : x < m) : colBit d F (r t) (m - 1 - x) = colBit d F u x := by
        have heq := hprof.colBit_rev hrt0 hrtd (show m - 1 - x < m by omega)
        rw [show m - 1 - (m - 1 - x) = x by omega, hru, hneutral t, sub_eq_zero] at heq
        exact heq
      change (colBit d F (r t) (m - 1 - (0 + e.shift)) : ℚ) -
          (colBit d F (r t) (m - 1 - 0) : ℚ) = _
      rw [hrev _ hk, hrev 0 (by omega)]
      simp only [colDelta, Int.cast_sub]
    · have hconst : IsColConst d m F u := by
        by_contra hn
        obtain ⟨t, ht | ht⟩ := hcovers u hu0 hud hn
        · exact hd ⟨t, ht⟩
        · exact hr ⟨t, ht⟩
      have heq := hconst (0 + e.shift) hk 0 (by omega)
      rw [colDelta, heq, sub_self]
      simp
  simp only [birthForm, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, selector,
    Int.cast_sub, Int.cast_mul]
  rw [hp]
  simp [wordDelta, actualBirthWords, colDelta, u]

private noncomputable def keptBirthRows {b m : ℕ} (d : ℕ) (γ : ZMod d → ℤ)
    (triple : Fin b → ℕ × ℕ × ℕ) (P Q : Finset ℕ) : List (BirthRow b m) :=
  let rows := birthRows b m P Q
  let forms := rows.map (birthForm d γ triple)
  (selectIndep forms).pmap (fun i hi => rows[i]'hi) (fun i hi => by
    simpa only [forms, List.length_map] using selectIndep_lt forms i hi)

/-- The prescribed test list of `cor:basis`: keep independent rows in order of birth, and put the
same birth exterior on every retained entry in its batch. Neither the row construction nor its
greedy reduction reads the interior column bits. -/
noncomputable def birthBasis {b : ℕ} (N d m : ℕ) (γ : ZMod d → ℤ)
    (triple : Fin b → ℕ × ℕ × ℕ) (P Q : Finset ℕ) : List (Multiset ℕ) :=
  (keptBirthRows (m := m) d γ triple P Q).map fun e =>
    birthCertificate N d P Q (triple e.target).1 (triple e.target).2.1 (triple e.target).2.2
      e.shift e.start

private lemma birth_basis_selector {b m : ℕ} (hm : 0 < m) (d : ℕ) (γ : ZMod d → ℤ)
    (triple : Fin b → ℕ × ℕ × ℕ) (P Q : Finset ℕ) :
    let rows := birthRows b m P Q
    let forms := rows.map (birthForm d γ triple)
    let kept := selectIndep forms
    kept.length ≤ b * (m - birthGcd m P Q) ∧
      ∀ (w : Fin b × Fin m → ℚ) {idx : ℕ} (hi : idx < forms.length), forms[idx] w ≠ 0 →
        ∃ q ∈ kept, ∃ hq : q < forms.length, q ≤ idx ∧ forms[q] w ≠ 0 := by
  dsimp only
  have hD : 0 < birthGcd m P Q := Nat.gcd_pos_of_pos_left _ hm
  have hDm : birthGcd m P Q ∣ m := Nat.gcd_dvd_left _ _
  have h := basis_selector hD hDm ((birthRows b m P Q).map (birthForm d γ triple)) (by
    rintro φ hφ w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hφ
    exact birthForm_eq_zero hw (birthGcd_dvd (by have := e.fits; omega) (mem_birthRows.mp he).1))
  exact ⟨h.1, h.2.2.1⟩

/-- Both bounds in `cor:basis` hold for the list before any inventory is evaluated. -/
theorem birthBasis_bounds {b N d m : ℕ} (hm : 3 ≤ m) (γ : ZMod d → ℤ)
    (triple : Fin b → ℕ × ℕ × ℕ) (P Q : Finset ℕ) :
    (birthBasis N d m γ triple P Q).length ≤ b * (m - birthGcd m P Q) ∧
      ∀ lam ∈ birthBasis N d m γ triple P Q, lam.card ≤ 3 + Nat.log 2 (m - 1) := by
  constructor
  · simpa only [birthBasis, keptBirthRows, List.length_map, List.length_pmap] using
      (birth_basis_selector (by omega : 0 < m) d γ triple P Q).1
  · intro lam hlam
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hlam
    have hrow : e ∈ birthRows b m P Q := by
      obtain ⟨_, _, rfl⟩ := List.mem_pmap.mp he
      exact List.getElem_mem _
    obtain ⟨hb, hb_le⟩ := mem_birthRows.mp hrow
    exact certificate_card_parts hm hb_le hb

/-- At the first changing birth, a kept row has nonzero selector at that same birth. This is the
part of `cor:basis` independent of the diagonal formula and the common factor construction. -/
theorem birthBasis_has_first_change {N d m p k b : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hk : IsFirstSupportedChange d m F G' k) (triple : Fin b → ℕ × ℕ × ℕ)
    (hvalid : ∀ t, IsTripleChoice d γ (triple t).1 (triple t).2.1 (triple t).2.2)
    (hneutral : ∀ t, γ ((triple t).2.2 : ZMod d) = 0)
    (hcovers : ∀ r, 0 < r → r < d → ¬ IsColConst d m F r →
      ∃ t, (triple t).2.2 = r ∨ (triple t).2.2 = d - r) :
    ∃ t j, j + k < m ∧ selector d γ F (triple t).1 (triple t).2.2 k j ≠ 0 ∧
      birthCertificate N d (sampleCuts d m F) (sampleCuts d m G')
        (triple t).1 (triple t).2.1 (triple t).2.2 k j ∈
        birthBasis N d m γ triple (sampleCuts d m F) (sampleCuts d m G') := by
  let P := sampleCuts d m F
  let Q := sampleCuts d m G'
  let rows := birthRows b m P Q
  let forms := rows.map (birthForm d γ triple)
  let w := actualBirthWords (m := m) d F (fun t => (triple t).2.2)
  obtain ⟨hkm, t, j, hjk, hsel⟩ :=
    first_change_has_chosen_selector hprof hall hk triple hvalid hcovers
  let e : BirthRow b m := ⟨k, t, j, hjk⟩
  have he : e ∈ rows :=
    mem_birthRows.mpr ⟨(firstSupportedChange_iff_first_changing_birth.mp hk).2.1, hkm⟩
  obtain ⟨idx, hi, hie⟩ := List.getElem_of_mem he
  have hif : idx < forms.length := by simpa only [forms, List.length_map] using hi
  have hnonzero : (forms[idx]'hif) w ≠ 0 := by
    have hform : forms[idx]'hif = birthForm d γ triple e := by
      simp only [forms, List.getElem_map, hie]
    rw [hform, birthForm_apply_actual hprof triple hvalid hneutral hcovers]
    exact_mod_cast hsel
  have hm : 0 < m := by have := hprof.three_m; omega
  obtain ⟨q, hq, hqf, hqi, hqw⟩ := (birth_basis_selector hm d γ triple P Q).2 w hif hnonzero
  have hqr : q < rows.length := by simpa only [forms, List.length_map] using hqf
  let e' := rows[q]'hqr
  have hqle : e'.shift ≤ k := by
    rcases eq_or_lt_of_le hqi with heq | hlt
    · subst q
      simpa only [e', hie, e] using (le_refl k)
    · have hle := (birthRows_ordered b m P Q).rel_getElem_of_lt hqr hi hlt
      simpa only [hie, e] using hle
  have hsel' :
      selector d γ F (triple e'.target).1 (triple e'.target).2.2 e'.shift e'.start ≠ 0 := by
    intro hzero
    apply hqw
    have hform : forms[q]'hqf = birthForm d γ triple e' := by
      simp only [forms, List.getElem_map, e']
    rw [hform, birthForm_apply_actual hprof triple hvalid hneutral hcovers, hzero, Int.cast_zero]
  have hqe : e'.shift = k := by
    by_contra hne
    have hlt : e'.shift < k := lt_of_le_of_ne hqle hne
    have hb := (mem_birthRows.mp (List.getElem_mem hqr)).1
    have hm' : e'.shift < m := by have := e'.fits; omega
    have hpres := hk.2.2 e'.shift hlt ⟨hm', hb.1, birth_supported P Q hm' hb⟩
    have hc := hvalid e'.target
    have hr0 : 0 < (triple e'.target).2.2 := by
      have := hc.1
      have := hc.2.1
      have := hc.2.2.1
      omega
    have hud : (triple e'.target).1 < d := by
      have := hc.2.2.1
      have := hc.2.2.2.1
      omega
    exact hsel' (by
      unfold selector
      rw [hpres _ hr0 hc.2.2.2.1 _ e'.fits, hpres _ hc.1 hud 0 (by omega)]
      simp)
  have hkept : e' ∈ keptBirthRows d γ triple P Q := List.mem_pmap.mpr ⟨q, hq, rfl⟩
  refine ⟨e'.target, e'.start, by simpa only [hqe] using e'.fits,
    by simpa only [hqe] using hsel', ?_⟩
  exact List.mem_map.mpr ⟨e', hkept, by rw [hqe]⟩

end SkewRibbonTensor
