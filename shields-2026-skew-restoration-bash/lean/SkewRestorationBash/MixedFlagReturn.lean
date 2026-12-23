/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SkewRestorationBash.MixedContacts
import SkewRestorationBash.UpperRecognition

/-!
# Mixed cap inclusions and the restored mark's flag profile

In `rs:one-mixed-tail` and `subsec:two-mixed-tails-e51`, the physical upper sector of the
cap-to-head difference gives the two literal inclusions.  After the paired cut rank chooses
the deficient direction, its two literal cap operations reconstruct the contact slots.
Weak feasibility of the actual caps proves strict positivity outside the raised interval.
The results here stop at the mark's flag profile; they do not assert the I–IV chart.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

section UpperSector

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

private def flagEmbedding (S : Finset ι) : (↥S) ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype ι] [LinearOrder ι] in
private theorem mem_range_flagEmbedding (S : Finset ι) (i : ι) :
    i ∈ Set.range (flagEmbedding S) ↔ i ∈ S :=
  ⟨fun ⟨j, hj⟩ => hj ▸ j.property, fun hi => ⟨⟨i, hi⟩, rfl⟩⟩

private abbrev rawInv (X Y : Finset ι) (B : Matrix (↥Y) (↥X) K) : Matrix ι ι K :=
  embeddedNegativeInverse (flagEmbedding X) (flagEmbedding Y) B

/-- The raw upper-sector comparison gives both actual flag inclusions, including diagonal
witnesses for genuine units.  The rank-one correction is supported on the cap output flags
and the distinguished creation coordinate `z`. -/
theorem mixed_cap_inclusions_of_upper
    (X Y I C : Finset ι) (H : Matrix ι ι K) (hH : H.IsLowerTriangular)
    (B : Matrix (↥Y) (↥X) K) (A : Matrix (↥C) (↥I) K)
    (hB : B * H.submatrix (flagEmbedding X) (flagEmbedding Y) = 1)
    (hA : H.submatrix (flagEmbedding I) (flagEmbedding C) * A = 1)
    (z : ι)
    (hupper : ∀ i j, i ≤ j →
      rawInv X Y B i j - rawInv I C A i j =
        creationColumn (rawInv I C A) H (fun k => if k = z then 1 else 0) i * rawInv X Y B z j) :
    I ⊆ X ∧ Y.erase z ⊆ C := by
  have entry_zero {U V : Finset ι} (D : Matrix (↥V) (↥U) K) {i j : ι}
      (h : i ∉ V ∨ j ∉ U) : rawInv U V D i j = 0 := by
    let L : Matrix ι (↥V) K := (1 : Matrix ι ι K).submatrix id (flagEmbedding V)
    let R : Matrix (↥U) ι K := (1 : Matrix ι ι K).submatrix (flagEmbedding U) id
    have he : rawInv U V D = -(L * D * R) := by
      change -(((1 : Matrix ι ι K).submatrix (flagEmbedding V) id).transpose * D * R) = _
      rw [Matrix.transpose_submatrix, Matrix.transpose_one]
    rw [he, Matrix.neg_apply]
    rcases h with hi | hj
    · rw [Matrix.mul_assoc, Matrix.mul_apply]
      have hl (c : ↥V) : L i c = 0 := Matrix.one_apply_ne fun e => by
        change i = (c : ι) at e
        exact hi (e.symm ▸ c.property)
      simp [hl]
    · rw [Matrix.mul_apply]
      have hr (r : ↥U) : R r j = 0 := Matrix.one_apply_ne fun e => by
        change (r : ι) = j at e
        exact hj (e ▸ r.property)
      simp [hr]
  constructor
  · intro j hj
    by_contra hjX
    obtain ⟨v, hv, _, hn⟩ :=
      (embedded_input_witness_iff (flagEmbedding I) (flagEmbedding C) H hH A hA j).mpr
        ((mem_range_flagEmbedding I j).mpr hj)
    apply hn
    rw [Matrix.vecMul, dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : j < i
    · rw [hv i h, zero_mul]
    · have hb := entry_zero B (i := i) (Or.inr hjX)
      have hbz := entry_zero B (i := z) (Or.inr hjX)
      have he := hupper i j (le_of_not_gt h)
      rw [hb, hbz, mul_zero, zero_sub, neg_eq_zero] at he
      exact mul_eq_zero_of_right _ he
  · intro i hi
    obtain ⟨hiz, hiY⟩ := Finset.mem_erase.mp hi
    by_contra hiC
    obtain ⟨v, hv, _, hn⟩ :=
      (embedded_output_witness_iff (flagEmbedding X) (flagEmbedding Y) H hH B hB i).mpr
        ((mem_range_flagEmbedding Y i).mpr hiY)
    apply hn
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j < i
    · rw [hv j h, mul_zero]
    · have ha := entry_zero A (j := j) (Or.inl hiC)
      have he := hupper i j (le_of_not_gt h)
      have hrow (k : ι) : rawInv I C A i k = 0 := entry_zero A (Or.inl hiC)
      have hg : creationColumn (rawInv I C A) H (fun k => if k = z then 1 else 0) i = 0 := by
        have hz : (rawInv I C A * H) i z = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (hrow k) _
        simpa [creationColumn, hiz, Matrix.mulVec, dotProduct] using hz
      rw [ha, hg, zero_mul, sub_zero] at he
      exact mul_eq_zero_of_left he _

end UpperSector

open SkewRibbonPeriod (height)

/-- Reflect an actual flag list in the closed marked band, keeping every common flag. -/
def mixedReflectFlags (w : ℤ) (S : Finset ℤ) : Finset ℤ := S.image (fun i => w - i)

@[simp] theorem mem_mixedReflectFlags {w i : ℤ} {S : Finset ℤ} :
    i ∈ mixedReflectFlags w S ↔ w - i ∈ S := by
  unfold mixedReflectFlags
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, he⟩
    have h : w - i = x := by omega
    simpa only [h] using hx
  · intro h
    exact ⟨w - i, h, by omega⟩

private theorem reflect_prefix_card (S : Finset ℤ) (w k : ℤ) :
    ((mixedReflectFlags w S).filter (· ≤ k)).card +
      (S.filter (· ≤ w - 1 - k)).card = S.card := by
  have hInjective : Function.Injective (fun i : ℤ => w - i) := by
    intro a b hab
    change w - a = w - b at hab
    omega
  rw [mixedReflectFlags, Finset.filter_image, Finset.card_image_of_injective _ hInjective]
  have he : S.filter (fun i => w - i ≤ k) = S.filter (fun i => ¬ i ≤ w - 1 - k) := by
    ext i
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hi, hbound⟩ <;> exact ⟨hi, by omega⟩
  rw [he, add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- The common closed-band reflection swaps rows and columns.  Equal ranks turn its suffix
counts into the original prefix charge, at the reflected occupied content `w - 1 - k`. -/
theorem height_mixed_reflect {X Y : Finset ℤ} (h : X.card = Y.card) (w k : ℤ) :
    height (mixedReflectFlags w Y) (mixedReflectFlags w X) k = height X Y (w - 1 - k) := by
  have hx := reflect_prefix_card X w k
  have hy := reflect_prefix_card Y w k
  unfold height
  omega

private theorem height_zero_of_nonneg (X Y : Finset ℤ)
    (hx : ∀ i ∈ X, 0 ≤ i) (hy : ∀ i ∈ Y, 0 ≤ i) :
    height X Y 0 = (if (0 : ℤ) ∈ Y then 1 else 0) - (if (0 : ℤ) ∈ X then 1 else 0) := by
  have hneg : height X Y (0 - 1) = 0 := by
    unfold height
    rw [Finset.filter_eq_empty_iff.mpr (fun i hi => by have := hy i hi; omega),
      Finset.filter_eq_empty_iff.mpr (fun i hi => by have := hx i hi; omega)]; simp
  simpa only [hneg, sub_zero, SkewRibbonPeriod.indicator] using
    SkewRibbonPeriod.height_step X Y 0

private theorem zero_notMem_rows {X Y : Finset ℤ}
    (hx : ∀ i ∈ X, 0 ≤ i) (hy : ∀ i ∈ Y, 0 ≤ i) (hY : (0 : ℤ) ∉ Y)
    (hweak : 0 ≤ height X Y 0) : (0 : ℤ) ∉ X := by
  intro hX
  rw [height_zero_of_nonneg X Y hx hy, ite_eq_right hY, ite_eq_left hX] at hweak
  omega

private theorem height_before_deficient_contact {X Y : Finset ℤ} {t k : ℤ} (hz : 0 ∈ Y)
    (hk : 0 ≤ k) (hkt : k < t) :
    height (X.erase t) (Y.erase 0) k = height X Y k - 1 := by
  have hyz : 0 ∈ Y.filter (· ≤ k) := Finset.mem_filter.mpr ⟨hz, hk⟩
  have hxt : t ∉ X.filter (· ≤ k) := fun h => (not_le_of_gt hkt) (Finset.mem_filter.mp h).2
  have hyPos := Finset.card_pos.mpr ⟨0, hyz⟩
  unfold height
  rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_notMem hxt,
    Finset.card_erase_of_mem hyz]
  omega

private theorem height_before_column_move {X Y : Finset ℤ} {u k : ℤ} (hz : 0 ∈ Y)
    (hk : 0 ≤ k) (hku : k < u) :
    height X (insert u (Y.erase 0)) k = height X Y k - 1 := by
  have hyz : 0 ∈ Y.filter (· ≤ k) := Finset.mem_filter.mpr ⟨hz, hk⟩
  have hyPos := Finset.card_pos.mpr ⟨0, hyz⟩
  unfold height
  rw [Finset.filter_insert, ite_eq_right (not_le_of_gt hku), Finset.filter_erase,
    Finset.card_erase_of_mem hyz]
  omega

/-- Weighted size of actual closed row and column lists.  The weight of a common unit is zero;
its two flags have not been discarded from the lists. -/
def mixedFlagWeight (X Y : Finset ℤ) : ℤ := (∑ i ∈ X, i) - ∑ i ∈ Y, i

private theorem weight_deficient {X Y : Finset ℤ} {t : ℤ} (ht : t ∈ X) (hz : 0 ∈ Y) :
    mixedFlagWeight (X.erase t) (Y.erase 0) = mixedFlagWeight X Y - t := by
  have hx := Finset.sum_erase_add X (fun i : ℤ => i) ht
  have hy := Finset.sum_erase_add Y (fun i : ℤ => i) hz
  unfold mixedFlagWeight
  omega

private theorem weight_replaced_column {X Y : Finset ℤ} {u : ℤ} (hu : u ∉ Y) (hz : 0 ∈ Y) :
    mixedFlagWeight X (insert u (Y.erase 0)) = mixedFlagWeight X Y - u := by
  have hy := Finset.sum_erase_add Y (fun i : ℤ => i) hz
  unfold mixedFlagWeight
  rw [Finset.sum_insert (fun h => hu (Finset.mem_of_mem_erase h))]
  omega

/-- Closed flag profile of the reconstructed mark, before checking its two physical placements
and the hatted conditions. -/
structure MixedMarkedFlagProfile (X Y : Finset ℤ) (w : ℤ) : Prop where
  square : X.card = Y.card
  rows_on_band : ∀ i ∈ X, 0 ≤ i ∧ i ≤ w
  cols_on_band : ∀ i ∈ Y, 0 ≤ i ∧ i ≤ w
  lower_flags : 0 ∉ X ∧ 0 ∈ Y
  upper_flags : w ∈ X ∧ w ∉ Y
  positive : ∀ k, 0 ≤ k → k < w → 0 < height X Y k
  lower_singleton : height X Y 0 = 1
  upper_singleton : height X Y (w - 1) = 1

private theorem height_at_upper_singleton {X Y : Finset ℤ} {w : ℤ}
    (hX : ∀ i ∈ X, i ≤ w) (hY : ∀ i ∈ Y, i ≤ w)
    (hxw : w ∈ X) (hyw : w ∉ Y) (hsquare : X.card = Y.card) : height X Y (w - 1) = 1 := by
  have hx : X.filter (· ≤ w - 1) = X.erase w := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases hi : i ∈ X
    · have := hX i hi
      simp only [hi, true_and, and_true]
      omega
    · simp [hi]
  have hy : Y.filter (· ≤ w - 1) = Y := by
    apply Finset.filter_eq_self.mpr
    intro i hi
    have := hY i hi
    have hne : i ≠ w := fun e => hyw (e ▸ hi)
    omega
  unfold height
  rw [hx, hy, Finset.card_erase_of_mem hxw]
  have hpos := Finset.card_pos.mpr ⟨w, hxw⟩
  omega

/-- The actual cap operations and their measured paired weight recover both contacts and the
full positive closed flag profile.  Near either end, strict positivity comes from the weak cap
inequality plus the missing column, not from a hypothesized legal mark.  The endpoint equalities
are kept: both returned contacts are nonextreme if the zero head has no row at zero and has a
row at `w`. -/
theorem mixed_mark_flags_of_cap_moves
    {X Y L I R C : Finset ℤ} {w t s : ℤ} (hw : 0 ≤ w) (hsource : t < s)
    (hsquare : X.card = Y.card)
    (hx : ∀ i ∈ X, 0 ≤ i ∧ i ≤ w) (hy : ∀ i ∈ Y, 0 ≤ i ∧ i ≤ w)
    (hb : ∀ i ∈ C, 0 ≤ i ∧ i ≤ w) (hc0 : 0 ∉ C)
    (hdel : MixedCapDeletes X Y L I)
    (hkeep : MixedCapKeepsRows (mixedReflectFlags w Y) (mixedReflectFlags w X) R C)
    (hZ : ∀ k, 0 ≤ height X Y k) (hL : ∀ k, 0 ≤ height L I k)
    (hR : ∀ k, 0 ≤ height R C k)
    (hweight : mixedFlagWeight L I + mixedFlagWeight R C =
      mixedFlagWeight X Y + mixedFlagWeight (mixedReflectFlags w Y) (mixedReflectFlags w X) +
        (s - t - w)) :
    ∃ t' s', t' ∈ X ∧ s' ∉ X ∧ L = X.erase t' ∧ I = Y.erase 0 ∧
      0 ≤ t' ∧ t' < s' ∧ s' ≤ w ∧ s' - t' = s - t ∧
      (t' = 0 ↔ 0 ∈ X) ∧ (s' = w ↔ w ∉ X) ∧
      ((0 ∉ X ∧ w ∈ X) → 0 < t' ∧ s' < w) ∧
      ((s' = w ∧ C = mixedReflectFlags w X) ∨
        (s' < w ∧ w ∈ X ∧ C = insert (w - s') ((mixedReflectFlags w X).erase 0))) ∧
      MixedMarkedFlagProfile (insert s' (X.erase t')) Y w ∧
      ∀ k, height (insert s' (X.erase t')) Y k =
        height X Y k + (if t' ≤ k ∧ k < s' then 1 else 0) := by
  obtain ⟨t', ht', hl⟩ := hdel.row_erased
  have hI := hdel.cols_eq
  have hr := hkeep.rows_eq
  have hLweight : mixedFlagWeight L I = mixedFlagWeight X Y - t' := by
    rw [hl, hI, weight_deficient ht' hdel.zero_mem]
  obtain ⟨u, hu0, huw, hcontact⟩ : ∃ u : ℤ, 0 ≤ u ∧ u ≤ w ∧
      ((u = 0 ∧ 0 ∉ mixedReflectFlags w X ∧ C = mixedReflectFlags w X) ∨
       (0 < u ∧ 0 ∈ mixedReflectFlags w X ∧ u ∉ mixedReflectFlags w X ∧
         C = insert u ((mixedReflectFlags w X).erase 0))) := by
    rcases hkeep.cols_eq with ⟨hz, he⟩ | ⟨hz, u, hu, hpos, hn, he⟩
    · exact ⟨0, le_rfl, hw, Or.inl ⟨rfl, hz, he⟩⟩
    · exact ⟨u, hpos.le, (hb u hu).2, Or.inr ⟨hpos, hz, hn, he⟩⟩
  let s' := w - u
  have hsu : s' = w - u := rfl
  have hsAbsent : s' ∉ X := by
    rcases hcontact with ⟨hu, hz, _⟩ | ⟨_, _, hu, _⟩
    · intro hs'
      exact hz (mem_mixedReflectFlags.mpr (by simpa [s', hu] using hs'))
    · intro hs'
      exact hu (mem_mixedReflectFlags.mpr hs')
  have hterminal : s' = w ↔ w ∉ X := by
    rcases hcontact with ⟨hu, hz, _⟩ | ⟨hpos, hz, _, _⟩
    · have hn : w ∉ X := by simpa using hz
      exact ⟨fun _ => hn, fun _ => by omega⟩
    · have hm : w ∈ X := by simpa using hz
      exact ⟨fun h => by omega, fun h => (h hm).elim⟩
  have hRweight : mixedFlagWeight R C =
      mixedFlagWeight (mixedReflectFlags w Y) (mixedReflectFlags w X) - u := by
    rcases hcontact with ⟨hu, _, he⟩ | ⟨_, hz, hn, he⟩
    · rw [hu, hr, he, sub_zero]
    · rw [hr, he, weight_replaced_column hn hz]
  have hd : s' - t' = s - t := by omega
  obtain ⟨ht0, htlt, hsw, hcard, hraise⟩ := mixed_contact_charge hsquare ht' hsAbsent hx
    (show s' ≤ w by omega) hsource (by omega)
  have hLrows : ∀ i ∈ L, 0 ≤ i := fun i hi =>
    (hx i (Finset.mem_of_mem_erase (hl ▸ hi))).1
  have hLcols : ∀ i ∈ I, 0 ≤ i := fun i hi =>
    (hy i (Finset.mem_of_mem_erase (hI ▸ hi))).1
  have hLzero : 0 ∉ L := zero_notMem_rows hLrows hLcols (by simp [hI]) (hL 0)
  have htzero : t' = 0 ↔ 0 ∈ X := by
    refine ⟨fun ht => ht ▸ ht', fun hm => ?_⟩
    by_contra hne
    exact hLzero (hl.symm ▸ Finset.mem_erase.mpr ⟨fun h => hne h.symm, hm⟩)
  have hRrows : ∀ i ∈ R, 0 ≤ i := by
    intro i hi
    have hm := mem_mixedReflectFlags.mp (hr ▸ hi)
    have := (hy (w - i) hm).2
    omega
  have hRzero : 0 ∉ R := zero_notMem_rows hRrows (fun i hi => (hb i hi).1) hc0 (hR 0)
  have hyw : w ∉ Y := fun hm => hRzero (hr.symm ▸ mem_mixedReflectFlags.mpr (by simpa using hm))
  have hxnew : ∀ i ∈ insert s' (X.erase t'), 0 ≤ i ∧ i ≤ w := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨by omega, hsw⟩
    · exact hx i (Finset.mem_of_mem_erase hi)
  have hnew0 : 0 ∉ insert s' (X.erase t') := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · exact hLzero (hl.symm ▸ h)
  have hneww : w ∈ insert s' (X.erase t') := by
    by_cases h : s' = w
    · exact Finset.mem_insert.mpr (Or.inl h.symm)
    · have hm : w ∈ X := by by_contra hn; exact h (hterminal.mpr hn)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨by omega, hm⟩))
  have hpos : ∀ k, 0 ≤ k → k < w → 0 < height (insert s' (X.erase t')) Y k := by
    intro k hk hkw
    rw [hraise]
    by_cases hkt : k < t'
    · have he := height_before_deficient_contact hdel.zero_mem hk hkt (X := X)
      have hn := hL k
      rw [hl, hI, he] at hn
      rw [ite_eq_right (fun h => (not_le_of_gt hkt) h.1)]
      omega
    · by_cases hks : k < s'
      · rw [ite_eq_left ⟨le_of_not_gt hkt, hks⟩]
        have := hZ k
        omega
      · rcases hcontact with ⟨hu, _, _⟩ | ⟨_, hz, _, he⟩
        · omega
        · have hj0 : 0 ≤ w - 1 - k := by omega
          have hju : w - 1 - k < u := by omega
          have hn := hR (w - 1 - k)
          rw [hr, he, height_before_column_move hz hj0 hju, height_mixed_reflect hsquare] at hn
          have hindex : w - 1 - (w - 1 - k) = k := by omega
          rw [hindex] at hn
          rw [ite_eq_right (fun h => hks h.2)]
          omega
  have hfirst : height (insert s' (X.erase t')) Y 0 = 1 := by
    rw [height_zero_of_nonneg _ _ (fun i hi => (hxnew i hi).1) (fun i hi => (hy i hi).1),
      ite_eq_left hdel.zero_mem, ite_eq_right hnew0, sub_zero]
  have hlast := height_at_upper_singleton (fun i hi => (hxnew i hi).2) (fun i hi => (hy i hi).2)
    hneww hyw hcard
  have hnonextreme : (0 ∉ X ∧ w ∈ X) → 0 < t' ∧ s' < w := by
    rintro ⟨h₀, htop⟩
    exact ⟨lt_of_le_of_ne ht0 (fun h => h₀ (htzero.mp h.symm)),
      lt_of_le_of_ne hsw (fun h => (hterminal.mp h) htop)⟩
  refine ⟨t', s', ht', hsAbsent, hl, hI, ht0, htlt, hsw, hd, htzero, hterminal, hnonextreme, ?_,
    ⟨hcard, hxnew, hy, ⟨hnew0, hdel.zero_mem⟩, ⟨hneww, hyw⟩, hpos, hfirst, hlast⟩, hraise⟩
  rcases hcontact with ⟨hu, _, he⟩ | ⟨hposu, hz, _, he⟩
  · exact Or.inl ⟨by omega, he⟩
  · have hu' : w - s' = u := by omega
    exact Or.inr ⟨by omega, (by simpa using hz), by rw [hu']; exact he⟩

/-- One genuine marked content lies in neither tail.  It is the content used to compare
the two full end intervals when checking maximality of the mixed overlap. -/
theorem mixed_tail_free_content {t s w : ℤ}
    (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ w) :
    0 ≤ s - 1 ∧ s - 1 < w ∧ t ≤ s - 1 ∧ s - 1 < s := by
  omega

end SkewRestorationBash
