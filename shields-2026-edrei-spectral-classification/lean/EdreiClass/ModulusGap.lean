/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.GapDischarge
import EdreiClass.CanonicalProduct

/-!
# The modulus gap at rank `k`

`lem:no-escape`'s selection and `eq:app-local-error`'s `hgap` both wait on one thing: that the
`k` modulus-smallest roots be *strictly* separated from the rest.  `Shields.not_forall_lt_of_eq`
says why it cannot be dropped — strict separation cannot split a tie, so where several roots share
the boundary modulus no `k`-element set has the separation property at all — and
`Shields.exists_finset_lt_of_notMem` accordingly delivers `k ≤ S.card` rather than equality.

This module makes that condition explicit and proves everything downstream of it.

`HasModulusGap ζ k` is the condition.  `hasModulusGap_iff` shows it is a **threshold** condition:
it holds exactly when some radius carries `k` roots strictly inside and none on it.  That is what
makes it a scope condition on the pencil — a property one reads off a given family by sorting its
moduli — rather than an assertion about the pencil that would need proving.

* `HasModulusGap`, `hasModulusGap_iff` — the condition, and its threshold form.
* `existsUnique_packet_of_hasModulusGap` — under the gap the packet of size **exactly** `k` exists
  and is unique.  Uniqueness is `Shields.eq_of_forall_lt_of_card_eq` and needs no gap; existence is
  what the gap buys.
* `exists_radius_of_packet` — the separating circle, in the set form the packet supplies.
* `hgap_of_pointwise_on` — `GapDischarge.hgap_of_pointwise` with the bound asked only on the
  packet, which is all a configuration drawn from the packet uses.
* `exists_radius_and_hgap_of_hasModulusGap` — the two composed: from the gap, a radius and the
  product hypothesis of `MixedRatio.norm_mixed_le_gap_mul_rootTerm` at every configuration.

Sorry-free.
-/

open scoped BigOperators

namespace EdreiClass

/-- **The modulus gap at rank `k`**: a `k`-element set of indices, every member strictly smaller
in modulus than every non-member.  This is membership of `Ω_k^fin`. -/
def HasModulusGap {N : ℕ} (ζ : Fin N → ℂ) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin N), S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, ‖ζ i‖ < ‖ζ j‖

/-- **The gap is a threshold condition.**  It holds exactly when some radius `r` carries `k` of
the roots strictly inside and none of them on it.  So it is a property one reads off a family by
sorting its moduli — a scope condition — and not an assertion needing proof. -/
theorem hasModulusGap_iff {N : ℕ} (ζ : Fin N → ℂ) (k : ℕ) :
    HasModulusGap ζ k ↔ ∃ r : ℝ,
      (Finset.univ.filter fun i => ‖ζ i‖ < r).card = k ∧ ∀ i, ‖ζ i‖ ≠ r := by
  classical
  constructor
  · rintro ⟨S, hcard, hsep⟩
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine ⟨-1, ?_, fun i hcon => ?_⟩
      · have hemp : (Finset.univ.filter fun i => ‖ζ i‖ < (-1 : ℝ)) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun i _ => ?_
          have := norm_nonneg (ζ i)
          linarith
        rw [hemp, Finset.card_empty, ← hcard, Finset.card_empty]
      · have h0 := norm_nonneg (ζ i)
        rw [hcon] at h0
        linarith
    · rcases (Sᶜ : Finset (Fin N)).eq_empty_or_nonempty with hc | hcne
      · -- `S` is everything: a radius above every modulus
        have hSuniv : S = Finset.univ := by
          rw [← Finset.compl_eq_empty_iff]; exact hc
        set M : ℝ := S.sup' hSne fun i => ‖ζ i‖ with hM
        have hle : ∀ i, ‖ζ i‖ ≤ M := by
          intro i
          have hiS : i ∈ S := by rw [hSuniv]; exact Finset.mem_univ i
          have := Finset.le_sup' (fun j => ‖ζ j‖) hiS
          rwa [← hM] at this
        refine ⟨M + 1, ?_, fun i hcon => ?_⟩
        · have hall : (Finset.univ.filter fun i => ‖ζ i‖ < M + 1) = Finset.univ := by
            refine Finset.filter_eq_self.mpr fun i _ => ?_
            have := hle i
            linarith
          rw [hall, ← hcard, hSuniv]
        · have := hle i
          rw [hcon] at this
          linarith
      · -- both sides nonempty: split between the largest inner and the smallest outer modulus
        set M : ℝ := S.sup' hSne fun i => ‖ζ i‖ with hM
        set μ : ℝ := (Sᶜ : Finset (Fin N)).inf' hcne fun j => ‖ζ j‖ with hμ
        have hleM : ∀ i ∈ S, ‖ζ i‖ ≤ M := by
          intro i hiS
          have := Finset.le_sup' (fun j => ‖ζ j‖) hiS
          rwa [← hM] at this
        have hgeμ : ∀ j ∉ S, μ ≤ ‖ζ j‖ := by
          intro j hjS
          have hjc : j ∈ (Sᶜ : Finset (Fin N)) := by simpa using hjS
          have := Finset.inf'_le (fun i => ‖ζ i‖) hjc
          rwa [← hμ] at this
        obtain ⟨i₀, hi₀S, hi₀⟩ := Finset.exists_mem_eq_sup' hSne fun i => ‖ζ i‖
        obtain ⟨j₀, hj₀S, hj₀⟩ := Finset.exists_mem_eq_inf' hcne fun j => ‖ζ j‖
        have hMμ : M < μ := by
          rw [hM, hi₀, hμ, hj₀]
          exact hsep i₀ hi₀S j₀ (by simpa using hj₀S)
        refine ⟨(M + μ) / 2, ?_, fun i hcon => ?_⟩
        · have hfil : (Finset.univ.filter fun i => ‖ζ i‖ < (M + μ) / 2) = S := by
            refine Finset.ext fun i => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hlt
              by_contra hiS
              have := hgeμ i hiS
              linarith
            · intro hiS
              have := hleM i hiS
              linarith
          rw [hfil, hcard]
        · by_cases hiS : i ∈ S
          · have := hleM i hiS
            rw [hcon] at this
            linarith
          · have := hgeμ i hiS
            rw [hcon] at this
            linarith
  · rintro ⟨r, hcard, hne⟩
    refine ⟨Finset.univ.filter fun i => ‖ζ i‖ < r, hcard, fun i hi j hj => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hjr : r < ‖ζ j‖ := lt_of_le_of_ne (not_lt.mp hj) (Ne.symm (hne j))
    exact hi.trans hjr

/-- **Under the gap the packet of size exactly `k` exists and is unique.**  Uniqueness needs no
gap — it is `Shields.eq_of_forall_lt_of_card_eq`, pure antisymmetry over a linear order — and
existence is exactly what the gap buys, `Shields.not_forall_lt_of_eq` showing a tie destroys it. -/
theorem existsUnique_packet_of_hasModulusGap {N : ℕ} {ζ : Fin N → ℂ} {k : ℕ}
    (h : HasModulusGap ζ k) :
    ∃! S : Finset (Fin N), S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, ‖ζ i‖ < ‖ζ j‖ := by
  obtain ⟨S, hcard, hsep⟩ := h
  refine ⟨S, ⟨hcard, hsep⟩, fun T hT => ?_⟩
  exact Shields.eq_of_forall_lt_of_card_eq (f := fun i => ‖ζ i‖) (hT.1.trans hcard.symm) hT.2 hsep

/-- **The separating circle, in the set form the packet supplies.**  The packet sits inside `q·R`
with `q < 1` and every remaining root outside `R`.  The empty-complement case needs no gap at all,
the outer condition being vacuous there. -/
theorem exists_radius_of_packet {N : ℕ} {ζ : Fin N → ℂ} {S : Finset (Fin N)}
    (hSne : S.Nonempty) (h0 : ∀ i ∈ S, ζ i ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, ‖ζ i‖ < ‖ζ j‖) :
    ∃ R q : ℝ, 0 < R ∧ 0 < q ∧ q < 1 ∧ (∀ i ∈ S, ‖ζ i‖ ≤ q * R) ∧ ∀ j ∉ S, R < ‖ζ j‖ := by
  classical
  set M : ℝ := S.sup' hSne fun i => ‖ζ i‖ with hM
  obtain ⟨i₀, hi₀S, hi₀⟩ := Finset.exists_mem_eq_sup' hSne fun i => ‖ζ i‖
  have hMpos : 0 < M := by
    rw [hM, hi₀]
    exact norm_pos_iff.mpr (h0 i₀ hi₀S)
  have hupM : ∀ i ∈ S, ‖ζ i‖ ≤ M := by
    intro i hi
    have := Finset.le_sup' (fun j => ‖ζ j‖) hi
    rwa [← hM] at this
  rcases (Sᶜ : Finset (Fin N)).eq_empty_or_nonempty with hc | hcne
  · refine ⟨2 * M, 1 / 2, by linarith, by norm_num, by norm_num, fun i hi => ?_, fun j hj => ?_⟩
    · have := hupM i hi
      linarith
    · have hjc : j ∈ (Sᶜ : Finset (Fin N)) := by simpa using hj
      rw [hc] at hjc
      exact absurd hjc (Finset.notMem_empty j)
  · set μ : ℝ := (Sᶜ : Finset (Fin N)).inf' hcne fun j => ‖ζ j‖ with hμ
    have hlowμ : ∀ j ∉ S, μ ≤ ‖ζ j‖ := by
      intro j hj
      have hjc : j ∈ (Sᶜ : Finset (Fin N)) := by simpa using hj
      have := Finset.inf'_le (fun i => ‖ζ i‖) hjc
      rwa [← hμ] at this
    obtain ⟨j₀, hj₀S, hj₀⟩ := Finset.exists_mem_eq_inf' hcne fun j => ‖ζ j‖
    have hMμ : M < μ := by
      rw [hM, hi₀, hμ, hj₀]
      exact hsep i₀ hi₀S j₀ (by simpa using hj₀S)
    refine ⟨(M + μ) / 2, M / ((M + μ) / 2), by linarith, div_pos hMpos (by linarith), ?_,
      fun i hi => ?_, fun j hj => ?_⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · rw [div_mul_cancel₀ _ (by linarith : ((M + μ) / 2 : ℝ) ≠ 0)]
      exact hupM i hi
    · have := hlowμ j hj
      linarith

/-- `GapDischarge.hgap_of_pointwise` with the pointwise bound asked only on the packet, which is
all a configuration drawn from the packet uses. -/
theorem hgap_of_pointwise_on {k N : ℕ} {ζ : Fin N → ℂ} {S : Finset (Fin N)} {v : Fin k → Fin N}
    {x : Fin k → ℝ} {q R : ℝ} (outer : Fin k → Prop) [DecidablePred outer]
    (hv : ∀ a, v a ∈ S) (hgapζ : ∀ i ∈ S, ‖ζ i‖ ≤ q * R)
    (hxout : ∀ a, outer a → x a = R) (hxin : ∀ a, ¬ outer a → x a = ‖ζ (v a)‖) :
    (∏ ν, ‖ζ (v ν)‖) ≤ q ^ (Finset.univ.filter outer).card * ∏ a, x a := by
  classical
  rw [← GapDischarge.prod_ite_eq_pow_card outer q]
  refine GapDischarge.prod_le_prod_mul (fun a => norm_nonneg _) fun a => ?_
  by_cases h : outer a
  · rw [ite_eq_left h, hxout a h]
    exact hgapζ (v a) (hv a)
  · rw [ite_eq_right h, hxin a h, one_mul]

/-- **The modulus gap discharges `eq:app-local-error`'s `hgap`.**  From the gap at rank `k` — a
scope condition, by `hasModulusGap_iff` — the separating radius exists and the product hypothesis
of `MixedRatio.norm_mixed_le_gap_mul_rootTerm` holds at every configuration drawn from the packet.
This is item 5's single remaining link, and it is a link to a threshold on the pencil. -/
theorem exists_radius_and_hgap_of_hasModulusGap {N k r : ℕ} {ζ : Fin N → ℂ}
    (h0 : ∀ i, ζ i ≠ 0) (hgap : HasModulusGap ζ r) (hr : 0 < r) :
    ∃ (S : Finset (Fin N)) (R q : ℝ), S.card = r ∧ 0 < R ∧ 0 < q ∧ q < 1 ∧
      (∀ j ∉ S, R < ‖ζ j‖) ∧
      ∀ (v : Fin k → Fin N) (x : Fin k → ℝ) (outer : Fin k → Prop),
        ∀ _ : DecidablePred outer, (∀ a, v a ∈ S) →
        (∀ a, outer a → x a = R) → (∀ a, ¬ outer a → x a = ‖ζ (v a)‖) →
        (∏ ν, ‖ζ (v ν)‖) ≤ q ^ (Finset.univ.filter outer).card * ∏ a, x a := by
  classical
  obtain ⟨S, hcard, hsep⟩ := hgap
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hr)
  obtain ⟨R, q, hR, hq, hq1, hin, hout⟩ :=
    exists_radius_of_packet hSne (fun i _ => h0 i) hsep
  exact ⟨S, R, q, hcard, hR, hq, hq1, hout,
    fun v x outer _ hv hxout hxin => hgap_of_pointwise_on outer hv hin hxout hxin⟩

/-! ### Non-vacuity

The gap is satisfiable and its failure is exhibited: two roots of equal modulus straddling the
boundary destroy it, which is why it is a hypothesis. -/

/-- The gap holds at rank `1` on a family with distinct moduli. -/
theorem hasModulusGap_two : HasModulusGap (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 2) 1 := by
  classical
  refine ⟨{0}, by simp, fun i hi j hj => ?_⟩
  have hi0 : i = 0 := Finset.mem_singleton.mp hi
  have hj0 : j ≠ 0 := fun h => hj (by rw [h]; exact Finset.mem_singleton_self 0)
  subst hi0
  fin_cases j
  · simp at hj0
  · norm_num

/-- **The gap fails on a tie**, which is `Shields.not_forall_lt_of_eq` in the concrete: two roots
of equal modulus cannot be split at rank `1`. -/
theorem not_hasModulusGap_tie : ¬ HasModulusGap (fun _ : Fin 2 => (1 : ℂ)) 1 := by
  classical
  rintro ⟨S, hcard, hsep⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  subst hi
  have hjS : (if i = 0 then (1 : Fin 2) else 0) ∉ ({i} : Finset (Fin 2)) := by
    rw [Finset.mem_singleton]
    by_cases h : i = 0
    · rw [ite_eq_left h, h]
      decide
    · rw [ite_eq_right h]
      exact fun hcon => h hcon.symm
  have hlt := hsep i (Finset.mem_singleton_self i) _ hjS
  exact absurd hlt (lt_irrefl _)

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.hasModulusGap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasModulusGap_iff

/-- info: 'EdreiClass.existsUnique_packet_of_hasModulusGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_packet_of_hasModulusGap

/-- info: 'EdreiClass.exists_radius_and_hgap_of_hasModulusGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_and_hgap_of_hasModulusGap

end EdreiClass
