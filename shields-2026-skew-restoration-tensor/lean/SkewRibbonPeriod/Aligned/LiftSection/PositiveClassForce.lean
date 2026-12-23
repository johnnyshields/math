-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveClassForce.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveClassForce.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveClassForce.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PhaseUniqueQuotient
import SkewRibbonPeriod.Aligned.LiftSection.PositiveTransportPhase

/-!
# The residue class of a composite is the class of the phase of its mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`).

Let `E` be a translate of `ω ∘ A`, with `ω` an empty or ordinary coincident mark of period `d` and
phase `s`, and let `J` be a connected diagram of span `R ≥ 2` that is a residue quotient of `E` at
a phase `ρ` modulo `q = d q'`, with `R q' ≤ span A`.  Then `ρ ≡ s (mod d)`
(`class_force`).

At a residue `ρ` with `0 < ρ`, `ρ ≢ s (mod d)`, the words of `E` at the positions `ρ + i q`,
`0 ≤ i < R`, read the same native word of `ω.E` (`compose_native`), and the caps `0 ∈ Y_J`,
`0 ∉ X_J` make that word the pair `(0, 1)`, so `Y_J ⊇ [0, R)` while `X_J ⊆ {R}`, against
`|X_J| = |Y_J|` (`class_force_pos`).  At `ρ = 0` the half-turn of `E` carries the class to the
residue `u = span E - R q`, which is positive and not the phase of the half-turn of `ω`.

Checked by `scripts/check_feasible_residue_unique.py`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The words of a composite at a residue that is not a phase read the native words of the
inner. -/
theorem compose_words_native_residue {ω : MarkedInner} {A : Diagram} (h : ω.IsLegal)
    (hA : IsConnectedSkew A) {s : ℤ} (hph : ω.HasPhases s s)
    (hca : ω.case = .a ∨ ω.case = .b) (hd : 2 ≤ ω.period) {k : ℤ} (hk0 : 0 ≤ k)
    (hk : k ≤ (span (ω.compose A) : ℤ)) (hne : k % ω.period ≠ s) :
    Xw (ω.compose A) k = Xw ω.E (natPos ω.period (span A) k) ∧
      Yw (ω.compose A) k = Yw ω.E (natPos ω.period (span A) k) := by
  have hn := h.compose_native hph hd hA k hk0 hk
  refine ⟨hn.1 ?_, hn.2 ?_⟩ <;> rcases hca with hca | hca <;> rw [hca] <;>
    simp [holesA, holesB, hne]

/-- **The class is that of the phase, at a positive residue.** -/
theorem class_force_pos {ω : MarkedInner} {A J : Diagram} (h : ω.IsLegal)
    (hA : IsConnectedSkew A) (hJ : IsConnectedSkew J) {s : ℤ} (hph : ω.HasPhases s s)
    (hca : ω.case = .a ∨ ω.case = .b) (hd : 2 ≤ ω.period) {q' R : ℕ} (hq' : 0 < q')
    (hR2 : 2 ≤ R) (hsJ : span J = R) (hm : R * q' ≤ span A) {ρ : ℤ} (hρ0 : 0 < ρ)
    (hρq : ρ < ω.period * q') (hne : ρ % ω.period ≠ s) (v : ℤ × ℤ)
    (hQ : ResidueQuotient (translate v (ω.compose A)) (ω.period * q') ρ J) : False := by
  have hC : IsConnectedSkew (ω.compose A) := h.isConnectedSkew_compose hA
  have hN := span_compose_Z h hA
  have hspA : (0 : ℤ) < span A := by exact_mod_cast span_pos hA
  have hd0 : 0 < ω.period := by omega
  have hwZ : (0 : ℤ) ≤ ω.widthZ := by
    have e : ω.widthZ = (ω.width : ℤ) := rfl
    omega
  have hm' : (R : ℤ) * q' ≤ span A := by exact_mod_cast hm
  have hq'0 : (0 : ℤ) < q' := by exact_mod_cast hq'
  have hR0 : (0 : ℤ) ≤ R := by exact_mod_cast Nat.zero_le R
  set d := ω.period with hdd
  set p₀ := natPos d (span A) ρ with hp₀
  have hρ1 : (ρ - 1) / d < q' := Int.ediv_lt_of_lt_mul hd0 (by nlinarith)
  have hρ1' : 0 ≤ (ρ - 1) / d := Int.ediv_nonneg (by omega) hd0.le
  have W : ∀ i : ℤ, 0 ≤ i → i < R →
      Xw (ω.compose A) (ρ + i * (d * q')) = Xw ω.E p₀ ∧
        Yw (ω.compose A) (ρ + i * (d * q')) = Yw ω.E p₀ := by
    intro i hi0 hiR
    have hk0 : 0 ≤ ρ + i * (d * q') := by nlinarith [mul_nonneg hi0 (mul_nonneg hd0.le hq'0.le)]
    have hkN : ρ + i * (d * q') ≤ (span (ω.compose A) : ℤ) := by
      rw [hN]
      have : i * (d * q') ≤ (R - 1) * (d * q') :=
        mul_le_mul_of_nonneg_right (by omega) (mul_nonneg hd0.le hq'0.le)
      nlinarith
    have hmod : (ρ + i * (d * q')) % d = ρ % d := by
      rw [show ρ + i * (d * q') = ρ + d * (i * q') by ring, Int.add_mul_emod_self_left]
    have key := compose_words_native_residue h hA hph hca hd hk0 hkN (by rw [hmod]; exact hne)
    have hdiv : (ρ + i * (d * q') - 1) / d = (ρ - 1) / d + i * q' := by
      rw [show ρ + i * (d * q') - 1 = (ρ - 1) + d * (i * q') by ring,
        Int.add_mul_ediv_left _ _ hd0.ne']
    have hle : (ρ - 1) / d + i * q' ≤ (span A : ℤ) - 1 := by
      have : i * q' ≤ (R - 1) * q' := mul_le_mul_of_nonneg_right (by omega) hq'0.le
      nlinarith
    have hnat : natPos d (span A) (ρ + i * (d * q')) = p₀ := by
      rw [hp₀]
      unfold natPos
      rw [if_neg (not_le.2 (by nlinarith [mul_nonneg hi0 (mul_nonneg hd0.le hq'0.le)])),
        if_neg (not_le.2 hρ0), hdiv, min_eq_left hle,
        min_eq_left (by nlinarith)]
      ring
    rw [hnat] at key
    exact key
  have hY0 : (0 : ℤ) ∈ betaY J := (betaY_iff_word hJ 0).2 (Or.inl rfl)
  have hρY : ρ ∈ betaY (ω.compose A) := by
    have := (hQ.2 ρ).2 ⟨0, hY0, by ring⟩
    rw [mem_betaY_translate hC] at this
    exact this.1
  have hρX : ρ ∉ betaX (ω.compose A) := by
    intro hx
    obtain ⟨x', hx', e⟩ := (hQ.1 ρ).1 ⟨by rw [mem_betaX_translate hC]; exact hx, by simp⟩
    have : (d * q') * x' = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · have : (0 : ℤ) < d * q' := by nlinarith
      omega
    · have := (betaX_bounds hJ hx').1
      omega
  have hy₀ : Yw ω.E p₀ = 1 := by
    have := ((mem_betaY_iff_Yw hC ρ).1 hρY).2.2
    rw [← (W 0 le_rfl (by omega)).2]
    simpa using this
  have hx₀ : Xw ω.E p₀ ≠ 1 := by
    intro h1
    apply hρX
    rw [mem_betaX_iff_Xw hC]
    have h0 := (W 0 le_rfl (by omega)).1
    rw [zero_mul, add_zero, h1] at h0
    exact ⟨hρ0, by rw [hN]; nlinarith, h0⟩
  have hXsub : betaX J ⊆ {(R : ℤ)} := by
    intro x' hx'
    obtain ⟨a1, a2⟩ := betaX_bounds hJ hx'
    rw [Finset.mem_singleton]
    by_contra hne'
    have hlt : x' < R := by
      have : (span J : ℤ) = R := by exact_mod_cast hsJ
      omega
    have hm1 := ((hQ.1 ((d * q') * x' + ρ)).2 ⟨x', hx', rfl⟩).1
    rw [mem_betaX_translate hC] at hm1
    have h3 := ((mem_betaX_iff_Xw hC _).1 hm1).2.2
    have h4 := (W x' (by omega) hlt).1
    rw [show (d * q') * x' + ρ = ρ + x' * (d * q') by ring, h4] at h3
    exact hx₀ h3
  have hYsup : Finset.Ico (0 : ℤ) R ⊆ betaY J := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hmem : ρ + j * (d * q') ∈ betaY (ω.compose A) := by
      rw [mem_betaY_iff_Yw hC]
      refine ⟨by nlinarith [mul_nonneg hj.1 (mul_nonneg hd0.le hq'0.le)], ?_, ?_⟩
      · rw [hN]
        have : j * (d * q') ≤ (R - 1) * (d * q') :=
          mul_le_mul_of_nonneg_right (by omega) (mul_nonneg hd0.le hq'0.le)
        nlinarith
      · rw [(W j hj.1 hj.2).2]; exact hy₀
    have hmem' : ρ + j * (d * q') ∈ betaY (translate v (ω.compose A)) := by
      rw [mem_betaY_translate hC]; exact hmem
    obtain ⟨y', hy', hy⟩ := (hQ.2 _).1 ⟨hmem', ⟨j, by ring⟩⟩
    have : y' = j := by
      have : (d * q') * y' = (d * q') * j := by linarith
      exact mul_left_cancel₀ (by nlinarith) this
    rwa [this] at hy'
  have c1 := Finset.card_le_card hXsub
  have c2 := Finset.card_le_card hYsup
  have c3 := card_betaX_eq_card_betaY J
  rw [Finset.card_singleton] at c1
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at c2
  omega

/-- **The residue class of a composite is the class of the phase of its mark.**  If `J` is a
connected residue quotient of a translate of `ω ∘ A` at a phase `ρ` modulo `d q'`, with `R ≥ 2`
and `span E = R q + u`, `0 < u < q`, then `ρ ≡ s` modulo the period `d`. -/
theorem class_force {ω : MarkedInner} {A J : Diagram} (h : ω.IsLegal)
    (hA : IsConnectedSkew A) (hJ : IsConnectedSkew J) {s : ℤ} (hph : ω.HasPhases s s)
    (hca : ω.case = .a ∨ ω.case = .b) (hd : 2 ≤ ω.period) {q' R : ℕ} (hq' : 0 < q')
    (hR2 : 2 ≤ R) (hsJ : span J = R) (hm : R * q' ≤ span A) {ρ : ℤ} (hρ0 : 0 ≤ ρ)
    (hρq : ρ < ω.period * q') (v : ℤ × ℤ) {u : ℤ} (hu0 : 0 < u) (huq : u < ω.period * q')
    (hsE : (span (translate v (ω.compose A)) : ℤ) = R * (ω.period * q') + u)
    (hQ : ResidueQuotient (translate v (ω.compose A)) (ω.period * q') ρ J) :
    ρ % ω.period = s := by
  rcases hρ0.lt_or_eq with hpos | hzero
  · by_contra hne
    exact class_force_pos h hA hJ hph hca hd hq' hR2 hsJ hm hpos hρq hne v hQ
  · subst hzero
    by_cases hs0 : s = 0
    · simp [hs0]
    exfalso
    rcases hph with ⟨-, hs0', -⟩ | ⟨hW, hph'⟩
    · exact hs0 hs0'
    have hl : ω.IsLegalNonempty := ⟨h, hW⟩
    have hC : IsConnectedSkew (ω.compose A) := h.isConnectedSkew_compose hA
    have hN := span_compose_Z h hA
    have hwd := hl.width_lt_period
    have hwZ : 0 ≤ ω.widthZ := by
      have e : ω.widthZ = (ω.width : ℤ) := rfl
      omega
    have hsE' : (span (translate v (ω.compose A)) : ℤ) = (span A : ℤ) * ω.period + ω.widthZ := by
      rw [span_translate]; exact hN
    have hTc : IsConnectedSkew (translate v (ω.compose A)) := isConnectedSkew_translate v hC
    have hrot := residueQuotient_rotate (E := translate v (ω.compose A)) (J := J) (q := ω.period * q')
      (ρ := 0) (u := u) (R := R) hTc hJ hsE hsJ hQ
    have e₁ : SkewGluing.rotate (translate v (ω.compose A)) =
        translate (-v) (ω.rotate.compose (SkewGluing.rotate A)) := by
      rw [rotate_translate_diagram, MarkedInner.rotate_compose hA.2.1]
    rw [e₁, sub_zero] at hrot
    have hrph := isPhases_rotate hl hph'
    refine class_force_pos (ω := ω.rotate) (isLegal_rotate h) (isConnectedSkew_rotate hA)
      (isConnectedSkew_rotate hJ) (s := ω.widthZ - s)
      (Or.inr ⟨rotate_W_nonempty hW, hrph⟩) ?_ (by rw [period_rotate]; exact hd) hq' hR2
      (by rw [span_rotate]; exact hsJ) (by rw [span_rotate]; exact hm) hu0
      (by rw [period_rotate]; exact huq) ?_ (-v) (by rw [period_rotate]; exact hrot)
    · rw [rotate_case]; rcases hca with hca | hca <;> rw [hca] <;> simp [AttachCase.rotate]
    · rw [period_rotate]
      have hu : u = ω.period * ((span A : ℤ) - R * q') + ω.widthZ := by
        have h1 : (span A : ℤ) * ω.period + ω.widthZ = R * (ω.period * q') + u := by
          rw [← hsE', hsE]
        nlinarith
      rw [hu, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hwZ hwd]
      omega

end SkewRibbonPeriod
