/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersRel.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersPeel

/-!
# The proper determinant and the eliminated block of a mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): the eliminated squares are the selected proper parts and the intervening blocks.

For a mate whose `r` occurrences have determinant `± f`, `proper_relation` gives
`det(proper) · (∂_{h_s} f)^r = ± det Q · f^r`.  `mates_q_eq`: two mates with the same proper
determinant, and `f` prime with `∂_{h_s} f` outside `(f)`, have the same number of occurrences and
`det Q¹ = ± det Q²` exactly.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing MvPolynomial Finset

namespace MateData

variable {f : Lambda} {s : ℕ} (D : MateData f s)

/-- The minor of the proper board: `Q` with all occurrence endpoints added. -/
noncomputable def properMinor : Lambda :=
  bd toep (rowsB D.Qr D.e D.r) (colsB D.Qc D.a D.r)

theorem occ_window_card {k : ℕ} (hk : k < D.r) :
    (window D.Qr (D.a (k + 1)) (D.e k + 1)).card =
      (window D.Qc (D.a (k + 1)) (D.e k + 1)).card := by
  have hlt := D.data.open_lt k hk
  have h12 : D.a (k + 1) ≤ D.e k + 1 := by omega
  have h1 := card_below_add_window D.Qr h12
  have h2 := card_below_add_window D.Qc h12
  have b1 := D.data.bal_a (k + 1) (by omega)
  have b2 := D.data.bal_e k (by omega)
  unfold Bal at b1 b2
  omega

/-- **The relation between the proper determinant and `Q`.** -/
theorem proper_relation (hs : 0 < s) (hocc : ∀ k, k < D.r → ∃ ε : ℤˣ,
    occMinor D.Qr D.Qc D.a D.e k = ((ε : ℤ) : Lambda) * f) :
    ∃ σ : Lambda, Sg σ ∧
      D.properMinor * (pderiv s.toPNat' f) ^ D.r = σ * D.q * f ^ D.r := by
  classical
  have hℓ : ∀ k, k < D.r → (s.toPNat' : ℕ) = D.e k - D.a (k + 1) := by
    intro k hk
    have := D.e_eq k hk
    rw [Nat.toPNat'_coe, if_pos hs]
    omega
  have hq : ∀ k, k < D.r → ∃ τ : Lambda, Sg τ ∧
      qwinMinor D.Qr D.Qc D.a D.e k = τ * pderiv s.toPNat' f := by
    intro k hk
    obtain ⟨ε, hε⟩ := hocc k hk
    have hlt := D.data.open_lt k hk
    have hei : D.e k ∉ D.Qr := D.data.e_not_mem k (by omega)
    have hai : D.a (k + 1) ∉ D.Qc := D.data.a_not_mem (k + 1) (by omega)
    have he : ∀ w ∈ window D.Qr (D.a (k + 1)) (D.e k + 1), w < D.e k := by
      intro w hw
      simp only [window, above, mem_filter] at hw
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hw.2) with h | h
      · exact h
      · exact absurd (h ▸ hw.1.1) hei
    have ha : ∀ w ∈ window D.Qc (D.a (k + 1)) (D.e k + 1), D.a (k + 1) < w := by
      intro w hw
      simp only [window, above, mem_filter] at hw
      rcases lt_or_eq_of_le hw.1.2 with h | h
      · exact h
      · exact absurd (h ▸ hw.1.1) hai
    have hocc' : bd toep (insert (D.e k) (window D.Qr (D.a (k + 1)) (D.e k + 1)))
        (insert (D.a (k + 1)) (window D.Qc (D.a (k + 1)) (D.e k + 1))) =
        ((ε : ℤ) : Lambda) * f := by
      rw [← hε]
      unfold occMinor
      rw [window_insert_row hlt.le, window_insert_col hlt.le]
    have hf : s.toPNat' ∉ ((ε : ℤ) : Lambda).vars := free_unit _ ε
    have hc := corner_coeff rfl (D.occ_window_card hk).symm he ha hlt s.toPNat' (hℓ k hk)
      hf hocc'
    refine ⟨(-1) ^ (window D.Qr (D.a (k + 1)) (D.e k + 1)).card * ((ε : ℤ) : Lambda),
      (Sg.neg_one_pow _).mul ⟨ε, rfl⟩, ?_⟩
    unfold qwinMinor
    have hsq := (Sg.neg_one_pow (window D.Qr (D.a (k + 1)) (D.e k + 1)).card).sq
    calc _ = ((-1 : Lambda) ^ (window D.Qr (D.a (k + 1)) (D.e k + 1)).card *
          (-1 : Lambda) ^ (window D.Qr (D.a (k + 1)) (D.e k + 1)).card) *
          bd toep (window D.Qr (D.a (k + 1)) (D.e k + 1)) (window D.Qc (D.a (k + 1)) (D.e k + 1))
          := by rw [hsq, one_mul]
      _ = (-1 : Lambda) ^ (window D.Qr (D.a (k + 1)) (D.e k + 1)).card *
          ((-1) ^ (window D.Qr (D.a (k + 1)) (D.e k + 1)).card *
          bd toep (window D.Qr (D.a (k + 1)) (D.e k + 1))
            (window D.Qc (D.a (k + 1)) (D.e k + 1))) := by ring
      _ = _ := by rw [hc]; ring
  choose! τ hτS hτe using hq
  choose! ε hε using hocc
  have hmain := D.data.proper_factor (n := D.r) le_rfl
  have hqw : ∏ k ∈ range D.r, qwinMinor D.Qr D.Qc D.a D.e k =
      (∏ k ∈ range D.r, τ k) * (pderiv s.toPNat' f) ^ D.r := by
    rw [Finset.prod_congr rfl fun k hk => hτe k (Finset.mem_range.1 hk), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]
  have hoc : ∏ k ∈ range D.r, occMinor D.Qr D.Qc D.a D.e k =
      (∏ k ∈ range D.r, ((ε k : ℤ) : Lambda)) * f ^ D.r := by
    rw [Finset.prod_congr rfl fun k hk => hε k (Finset.mem_range.1 hk), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]
  have hT : Sg (∏ k ∈ range D.r, τ k) := Sg.prod _ _ fun k hk => hτS k (Finset.mem_range.1 hk)
  have hE : Sg (∏ k ∈ range D.r, ((ε k : ℤ) : Lambda)) := Sg.prod _ _ fun k _ => ⟨ε k, rfl⟩
  refine ⟨(∏ k ∈ range D.r, τ k) * (∏ k ∈ range D.r, ((ε k : ℤ) : Lambda)), hT.mul hE, ?_⟩
  rw [hqw, hoc] at hmain
  have hsq := hT.sq
  unfold properMinor q
  calc _ = ((∏ k ∈ range D.r, τ k) * (∏ k ∈ range D.r, τ k)) *
        (bd toep (rowsB D.Qr D.e D.r) (colsB D.Qc D.a D.r) * (pderiv s.toPNat' f) ^ D.r) := by
        rw [hsq, one_mul]
    _ = (∏ k ∈ range D.r, τ k) * (bd toep (rowsB D.Qr D.e D.r) (colsB D.Qc D.a D.r) *
        ((∏ k ∈ range D.r, τ k) * (pderiv s.toPNat' f) ^ D.r)) := by ring
    _ = _ := by rw [hmain]; ring

end MateData

theorem not_lt_of_rel {f d P q₁ q₂ σ₁ σ₂ : Lambda} (hf : Prime f) (hd : d ∉ Ideal.span {f})
    (hq₁ : q₁ ∉ Ideal.span {f}) (hσ₁ : Sg σ₁) {r₁ r₂ : ℕ} (hlt : r₁ < r₂)
    (h₁ : P * d ^ r₁ = σ₁ * q₁ * f ^ r₁) (h₂ : P * d ^ r₂ = σ₂ * q₂ * f ^ r₂) : False := by
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hcross : f ^ r₁ * (σ₁ * q₁ * d ^ (r₁ + c + 1)) =
      f ^ r₁ * (f ^ (c + 1) * (σ₂ * q₂ * d ^ r₁)) := by
    have e1 : P * d ^ r₁ * d ^ (c + 1) = σ₁ * q₁ * f ^ r₁ * d ^ (c + 1) := by rw [h₁]
    have e2 : P * d ^ (r₁ + c + 1) = σ₂ * q₂ * f ^ (r₁ + c + 1) := h₂
    have e3 : P * d ^ r₁ * d ^ (c + 1) = P * d ^ (r₁ + c + 1) := by ring
    calc _ = σ₁ * q₁ * f ^ r₁ * d ^ (c + 1) * d ^ r₁ := by ring
      _ = P * d ^ r₁ * d ^ (c + 1) * d ^ r₁ := by rw [e1]
      _ = P * d ^ (r₁ + c + 1) * d ^ r₁ := by rw [e3]
      _ = _ := by rw [e2]; ring
  have hcancel := mul_left_cancel₀ (pow_ne_zero r₁ hf.ne_zero) hcross
  have hmem : σ₁ * q₁ * d ^ (r₁ + c + 1) ∈ Ideal.span {f} := by
    rw [hcancel]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self f) (c + 1) (Nat.succ_pos c))
  rcases hprime.mem_or_mem hmem with h | h
  · rcases hprime.mem_or_mem h with h | h
    · obtain ⟨u, rfl⟩ := hσ₁
      exact hf.not_isUnit (isUnit_of_dvd_unit (Ideal.mem_span_singleton.1 h)
        (by rcases Int.units_eq_one_or u with rfl | rfl <;> simp))
    · exact hq₁ h
  · exact hd (hprime.mem_of_pow_mem _ h)

theorem q_eq_of_rel {f d P q₁ q₂ σ₁ σ₂ : Lambda} (hf : Prime f) (hd : d ∉ Ideal.span {f})
    (hq₁ : q₁ ∉ Ideal.span {f}) (hq₂ : q₂ ∉ Ideal.span {f}) (hσ₁ : Sg σ₁) (hσ₂ : Sg σ₂)
    {r₁ r₂ : ℕ} (h₁ : P * d ^ r₁ = σ₁ * q₁ * f ^ r₁) (h₂ : P * d ^ r₂ = σ₂ * q₂ * f ^ r₂) :
    r₁ = r₂ ∧ ∃ u : ℤˣ, q₁ = ((u : ℤ) : Lambda) * q₂ := by
  have hr : r₁ = r₂ := by
    rcases lt_trichotomy r₁ r₂ with h | h | h
    · exact (not_lt_of_rel hf hd hq₁ hσ₁ h h₁ h₂).elim
    · exact h
    · exact (not_lt_of_rel hf hd hq₂ hσ₂ h h₂ h₁).elim
  subst hr
  refine ⟨rfl, ?_⟩
  have hd0 : d ≠ 0 := fun h => hd (h ▸ Ideal.zero_mem _)
  have hne : f ^ r₁ ≠ 0 := pow_ne_zero _ hf.ne_zero
  have h4 : (σ₁ * q₁) * f ^ r₁ = (σ₂ * q₂) * f ^ r₁ := by
    calc σ₁ * q₁ * f ^ r₁ = P * d ^ r₁ := h₁.symm
      _ = σ₂ * q₂ * f ^ r₁ := h₂
  have h5 := mul_right_cancel₀ hne h4
  obtain ⟨u₁, rfl⟩ := hσ₁
  obtain ⟨u₂, rfl⟩ := hσ₂
  refine ⟨u₂ * u₁⁻¹, ?_⟩
  have hsq : ((u₁ : ℤ) : Lambda) * ((u₁ : ℤ) : Lambda) = 1 := Sg.sq ⟨u₁, rfl⟩
  have hinv : (((u₂ * u₁⁻¹ : ℤˣ) : ℤ) : Lambda) = ((u₂ : ℤ) : Lambda) * ((u₁ : ℤ) : Lambda) := by
    rcases Int.units_eq_one_or u₁ with rfl | rfl <;> simp
  rw [hinv]
  calc q₁ = ((u₁ : ℤ) : Lambda) * ((u₁ : ℤ) : Lambda) * q₁ := by rw [hsq, one_mul]
    _ = ((u₁ : ℤ) : Lambda) * (((u₁ : ℤ) : Lambda) * q₁) := by ring
    _ = _ := by rw [h5]; ring

/-- **Equal proper determinants give equal `Q` exactly, and equal occurrence counts.** -/
theorem mates_q_eq {f : Lambda} (hf : Prime f) {s : ℕ} (hs : 0 < s) (D₁ D₂ : MateData f s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hocc₁ : ∀ k, k < D₁.r → ∃ ε : ℤˣ, occMinor D₁.Qr D₁.Qc D₁.a D₁.e k = ((ε : ℤ) : Lambda) * f)
    (hocc₂ : ∀ k, k < D₂.r → ∃ ε : ℤˣ, occMinor D₂.Qr D₂.Qc D₂.a D₂.e k = ((ε : ℤ) : Lambda) * f)
    (hP : D₁.properMinor = D₂.properMinor) :
    D₁.r = D₂.r ∧ ∃ u : ℤˣ, D₁.q = ((u : ℤ) : Lambda) * D₂.q := by
  obtain ⟨σ₁, hσ₁, h₁⟩ := D₁.proper_relation hs hocc₁
  obtain ⟨σ₂, hσ₂, h₂⟩ := D₂.proper_relation hs hocc₂
  rw [hP] at h₁
  exact q_eq_of_rel hf hd D₁.q_ne D₂.q_ne hσ₁ hσ₂ h₁ h₂

end SkewRestorationClock.Windows
