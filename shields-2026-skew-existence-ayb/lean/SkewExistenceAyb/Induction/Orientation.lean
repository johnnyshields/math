/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Statements

/-!
# `lem:orientation`: the change of orientation

A common template survives turning both words, and the lag against the turned mate can be read
from either member of a coequal pair.  Hence the oriented conclusion does not depend on the order
of the pair (unconditionally), and `lem:orientation` follows from `lem:maximal`.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words PowerSeries

/-- Turning exchanges the two words and reverses the positions. -/
theorem word_rotate {A : Diagram} (hA : IsConnectedSkew A) (ℓ : Label) {k : ℕ} (hk : k ≤ span A) :
    word (wordX (rotate A)) (wordY (rotate A)) ℓ k
      = word (wordX A) (wordY A) ℓ.swap (span A - k) := by
  obtain ⟨hY, hX⟩ := support_rotate hA hk
  cases ℓ
  · simp only [support] at hX
    change wordX (rotate A) k = wordY A (span A - k)
    omega
  · simp only [support] at hY
    change wordY (rotate A) k = wordX A (span A - k)
    omega

/-- A common template survives turning both words. -/
theorem commonTemplate_rotate {b : ℕ} {F G : Diagram} (hF : IsConnectedSkew F)
    (hG : IsConnectedSkew G) (h : CommonTemplate b F G) :
    CommonTemplate b (rotate F) (rotate G) := by
  obtain ⟨hs, S, hS, hc⟩ := h
  refine ⟨by rw [span_rotate, span_rotate, hs], S.image fun v => (v.1.swap, (span F - v.2) % b),
    Finset.card_image_le.trans hS, fun ℓ r hr hv => ?_⟩
  rw [span_rotate]
  by_cases hrN : r ≤ span F
  swap
  · exact ⟨0, fun i hi hir => absurd ((hir ▸ Nat.mod_le i b).trans hi) hrN⟩
  have hb : 0 < b := by omega
  set s := (span F - r) % b with hs'
  have hsb : s < b := Nat.mod_lt _ hb
  have hsN : s ≤ span F := (Nat.mod_le _ _).trans (Nat.sub_le _ _)
  have back : (span F - s) % b = r := by
    have h1 : span F - r = s + b * ((span F - r) / b) := (Nat.mod_add_div _ _).symm
    have h2 : span F - s = r + b * ((span F - r) / b) := by omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hmem : (ℓ.swap, s) ∉ S := by
    intro hm
    refine hv (Finset.mem_image.mpr ⟨_, hm, ?_⟩)
    rw [back]
    cases ℓ <;> rfl
  obtain ⟨c, hc⟩ := hc ℓ.swap s hsb hmem
  refine ⟨c, fun i hi hir => ?_⟩
  have hmod : (span F - i) % b = s := by
    have h1 : i = r + b * (i / b) := by rw [← hir]; exact (Nat.mod_add_div _ _).symm
    have h2 : span F - r = (span F - i) + b * (i / b) := by omega
    rw [hs', h2, Nat.add_mul_mod_self_left]
  obtain ⟨h1, h2⟩ := hc (span F - i) (Nat.sub_le _ _) hmod
  rw [word_rotate hF ℓ hi, word_rotate hG ℓ (hs ▸ hi), ← hs]
  exact ⟨h1, h2⟩

theorem uA_congr {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (h : A = B) :
    uA hA = uA hB := by
  subst h; rfl

theorem lagLt_iff_not_dvd {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (b : ℕ) : LagLt hA hB b ↔ ¬ (X : PowerSeries HField) ^ b ∣ mk (uA hB) - mk (uA hA) := by
  unfold LagLt
  rw [X_pow_dvd_iff]
  push Not
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [map_sub, coeff_mk, coeff_mk, ne_eq, sub_ne_zero]

theorem mk_pairedW {A : Diagram} (hA : IsConnectedSkew A) :
    mk (pairedW hA) = mk (uA hA) * mk (uA (isConnectedSkew_rotate hA)) := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, pairedW]
  simp

/-- One implication of the exchange of the two other lags. -/
private theorem dvd_swap {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (h : cellSchur F = cellSchur G) {b : ℕ} (hb : b ≤ span F)
    (hd : (X : PowerSeries HField) ^ b ∣ mk (uA (isConnectedSkew_rotate hG)) - mk (uA hF)) :
    (X : PowerSeries HField) ^ b ∣ mk (uA (isConnectedSkew_rotate hF)) - mk (uA hG) := by
  have hW : (X : PowerSeries HField) ^ b ∣ mk (pairedW hF) - mk (pairedW hG) := by
    rw [X_pow_dvd_iff]
    intro d hd'
    rw [map_sub, coeff_mk, coeff_mk, paired_input hF hG h (by omega), sub_self]
  rw [mk_pairedW, mk_pairedW] at hW
  have hmul : (X : PowerSeries HField) ^ b ∣
      mk (uA hF) * (mk (uA (isConnectedSkew_rotate hF)) - mk (uA hG)) := by
    have := dvd_add hW (hd.mul_left (mk (uA hG)))
    convert this using 1
    ring
  have hunit : IsUnit (mk (uA hF)) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_mk, uA_zero]
    exact isUnit_one
  exact (hunit.dvd_mul_left).mp hmul

/-- **The other lag can be read from either member**: `U_{G*}` and `U_F` differ below `b` exactly
when `U_{F*}` and `U_G` do. -/
theorem lagLt_rotate_comm {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (h : cellSchur F = cellSchur G) {b : ℕ} (hb : b ≤ span F) :
    LagLt hF (isConnectedSkew_rotate hG) b ↔ LagLt hG (isConnectedSkew_rotate hF) b := by
  have hspan : span F = span G := (coequal_invariants hF hG h).1
  rw [lagLt_iff_not_dvd, lagLt_iff_not_dvd]
  exact not_congr ⟨dvd_swap hF hG h hb, dvd_swap hG hF h.symm (hspan ▸ hb)⟩

theorem lagLt_comm {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (b : ℕ) :
    LagLt hA hB b ↔ LagLt hB hA b :=
  exists_congr fun _ => and_congr_right fun _ => ne_comm

/-- **The oriented conclusion does not depend on the order of the pair.** -/
theorem orientedConclusion_symm {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (h : cellSchur F = cellSchur G) (hc : OrientedConclusion G F hG) :
    OrientedConclusion F G hF := by
  obtain ⟨B, hB, b, hBr, hb, hbN, ht, hlag⟩ := hc
  have hspan : span F = span G := (coequal_invariants hF hG h).1
  rcases hBr with rfl | rfl
  · exact ⟨G, hG, b, Or.inl rfl, hb, hspan ▸ hbN, ht.symm,
      (lagLt_rotate_comm hF hG h (by omega)).mpr hlag⟩
  · have ht' := commonTemplate_rotate hG hB ht
    rw [SkewGluing.rotate_rotate] at ht'
    refine ⟨rotate G, isConnectedSkew_rotate hG, b, Or.inr rfl, hb, hspan ▸ hbN, ht'.symm, ?_⟩
    have h1 : uA (isConnectedSkew_rotate hB) = uA hF :=
      uA_congr _ _ SkewGluing.rotate_rotate
    have h2 : uA (isConnectedSkew_rotate (isConnectedSkew_rotate hG)) = uA hG :=
      uA_congr _ _ SkewGluing.rotate_rotate
    unfold LagLt at hlag ⊢
    rw [h1] at hlag
    rw [h2]
    exact (lagLt_comm hG hF b).mp hlag

/-! ## `lem:orientation` -/

/-- A chart on the first member gives the oriented conclusion, by `lem:maximal`. -/
theorem orientedConclusion_of_chart_left {N : ℕ} (hmax : MaximalPitchStatement N)
    (hF : FirstMarkBelow N) {A B : Diagram} (h : IsNonrotationPair A B) (hN : span A ≤ N)
    (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A) : OrientedConclusion A B h.left := by
  obtain ⟨T, hT, f, hTr, hf, hfN, ht, hlag, -⟩ := hmax A B h hN hF hχ
  exact ⟨T, hT, f, hTr, hf, hfN, ht, hlag⟩

/-- **`lem:orientation`**: it suffices to find one proper chart on one member of the pair. -/
theorem orientedConclusion_of_chart {N : ℕ} (hmax : MaximalPitchStatement N)
    (hF : FirstMarkBelow N) {F G : Diagram} (h : IsNonrotationPair F G) (hN : span F = N)
    (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf G)) :
    OrientedConclusion F G h.left := by
  obtain ⟨χ, hp, hc | hc⟩ := hχ
  · exact orientedConclusion_of_chart_left hmax hF h hN.le ⟨χ, hp, hc⟩
  · have hspan : span F = span G := (coequal_invariants h.left h.right h.coequal).1
    have h' : IsNonrotationPair G F := by
      refine ⟨h.right, h.left, h.coequal.symm, fun hs => h.not_same ?_, fun hs => h.not_turn ?_⟩
      · obtain ⟨v, rfl⟩ := hs
        exact ⟨-v, by rw [translate_translate, neg_add_cancel, translate_zero]⟩
      · obtain ⟨v, hv⟩ := hs
        refine ⟨v, ?_⟩
        have := congrArg rotate hv
        rw [rotate_translate_eq, SkewGluing.rotate_rotate] at this
        rw [this, translate_translate, add_neg_cancel, translate_zero]
    exact orientedConclusion_symm h.left h.right h.coequal
      (orientedConclusion_of_chart_left hmax hF h' (hspan ▸ hN.le) ⟨χ, hp, hc⟩)

/-- `E_{<N}` from `F_{<N}`, by `lem:maximal`. -/
theorem orientedBelow_of_firstMarkBelow {N : ℕ} (hmax : MaximalPitchStatement N)
    (hF : FirstMarkBelow N) : OrientedBelow N := by
  intro l hl F G h hFl
  obtain ⟨χ, hp, hc⟩ := hF l hl F G h hFl
  exact orientedConclusion_of_chart_left hmax hF h (hFl ▸ hl.le) ⟨χ, hp, hc⟩

/-! ## The bridge to `thm:first-mark` -/

/-- The statement of `thm:first-mark` is its restriction to every span. -/
theorem firstMarkStatement_iff :
    Classification.FirstMarkStatement ↔ ∀ N, FirstMarkAt N := by
  constructor
  · intro h N F G hFG _
    exact h F hFG.left ⟨G, hFG.right, hFG.coequal.symm, hFG.not_same, hFG.not_turn⟩
  · intro h F hF ⟨G, hG, hs, h1, h2⟩
    exact h (span F) F G ⟨hF, hG, hs.symm, h1, h2⟩ rfl

end SkewExistenceAyb.Induction
