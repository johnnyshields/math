/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralUpperReturn
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# Rolling two actual ordinary interior loops

The polarized equation `eq:two-unwrapped-paths-ELOOP` is tested on two
reflected paths with equal residue edge types. Their connection terms
telescope on each path, and the signed mixed terms cancel between paths.
Neither path passes through grid zero or the exterior terminal grid.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)
open SkewGluing

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) CohField
local notation:max "T[" q "]" => ordinaryStrideShift CohField d q

/-- The trace of the actual complete moving connection against the shifted increment. -/
noncomputable def eloopFlux (T W X : Mat) : CohField := Matrix.trace (T * X * W)

private theorem eloop_path_mod {g b i : ℕ} (hb : 0 < b) (hbg : g ∣ b) :
    (b - 1 + i) % g = (g - 1 + i) % g := by
  obtain ⟨k, hk⟩ := hbg
  have hk₀ : 0 < k := by
    by_contra! h
    have he : k = 0 := by omega
    rw [he, Nat.mul_zero] at hk
    omega
  have hg₀ : 0 < g := by
    by_contra! h
    have he : g = 0 := by omega
    rw [he, Nat.zero_mul] at hk
    omega
  have hN : g * (k - 1) + g = b := calc
    _ = g * (k - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = b := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k), ← hk]
  rw [show b - 1 + i = (g - 1 + i) + g * (k - 1) by omega, Nat.add_mul_mod_self_left]

private theorem eloop_path_bit {M g : ℕ} (δ : ℕ → CohField)
    (hSupport : ∀ j, 0 < j → j < M → ¬ g ∣ j → δ j = 0)
    {b : ℕ} (hg : 2 ≤ g) (hb : 0 < b) (hbg : g ∣ b) (hbM : b + g ≤ M)
    {i : ℕ} (hi : i ≤ g) : δ (b - 1 + i) = if i = 1 then δ b else 0 := by
  have hbg' := Nat.le_of_dvd hb hbg
  by_cases he : i = 1
  · rw [ite_eq_left he, show b - 1 + i = b by omega]
  · rw [ite_eq_right he]
    apply hSupport _ (by omega) (by omega)
    intro hd
    by_cases hz : i = 0
    · have hn := Nat.dvd_sub hbg hd
      rw [show b - (b - 1 + i) = 1 by omega] at hn
      have := Nat.le_of_dvd (by decide : 0 < 1) hn
      omega
    · have hn := Nat.dvd_sub hd hbg
      rw [show b - 1 + i - b = i - 1 by omega] at hn
      have := Nat.le_of_dvd (by omega : 0 < i - 1) hn
      omega

private theorem eloop_telescope {L : ℕ} (s : ℕ) (f : ℕ → CohField) :
    (∑ j ∈ Finset.range L, (f (s + j + 1) - f (s + j))) = f (s + L) - f s := by
  simpa only [Nat.add_assoc, Nat.add_zero] using Finset.sum_range_sub (fun j => f (s + j)) L

/-- The two exact nonwrapped interior paths close the northeast defect.
The period is the full rational defect period delivered by the zero graph;
no periodicity of the individual bit allocations or of the physical heads
is imposed. The input local equation is ELOOP with its mixed term moved to
the right. -/
theorem ordinary_eloop_upper_return {M g a : ℕ}
    (X : ℕ → Mat) (U : Mat) (δ δF : ℕ → CohField)
    (Ω ΩF : ℕ → Mat) (hg : 0 < g) (hgM : g ∣ M) (ha : 0 < a) (haM : a < M)
    (hAs : δ a ≠ 0) (hReflect : δ (M - a) = -δ a)
    (hSupport : ∀ j, 0 < j → j < M → ¬ g ∣ j → δ j = 0 ∧ δF j = 0)
    (hPeriod : ∀ i j, 0 < i → i < M → 0 < j → j < M → i % g = j % g → X i = X j)
    (hSeed : X a = 0)
    (hLoop : ∀ j q, 0 < j → j + 1 < M → q < d →
      let D := X (j + 1) - X j
      let η := δ (j + 1) - δ j
      let ηF := δF (j + 1) - δF j
      tracePair T[q] T[q] D D = η * tracePair T[q] T[q] D U +
        (eloopFlux T[q] (Ω q) D - η * (eloopFlux T[q] (Ω q) U / 2) +
          ηF * (eloopFlux T[q] (ΩF q) U / 2))) :
    ∀ j, 0 < j → j < M → ∀ i k : Fin d, i ≤ k → X j i k = 0 := by
  by_cases hg₁ : g = 1
  · intro j hj hjM i k _
    have hm : j % g = a % g := by rw [hg₁, Nat.mod_one, Nat.mod_one]
    rw [hPeriod j a hj hjM ha haM hm, hSeed, Matrix.zero_apply]
  have hg₂ : 2 ≤ g := by omega
  have hga : g ∣ a := by
    by_contra h
    exact hAs (hSupport a ha haM h).1
  let a' := M - a
  have ha' : 0 < a' := by dsimp [a']; omega
  have ha'M : a' < M := by dsimp [a']; omega
  have hga' : g ∣ a' := Nat.dvd_sub hgM hga
  have hBounds (b : ℕ) (hb : 0 < b) (hbM : b < M) (hbg : g ∣ b) :
      0 < b - 1 ∧ b + g ≤ M := by
    have h₁ := Nat.le_of_dvd hb hbg
    have h₂ := Nat.le_of_dvd (show 0 < M - b by omega) (Nat.dvd_sub hgM hbg)
    omega
  have hδ (b : ℕ) (hb : 0 < b) (hbm : b + g ≤ M) (hbg : g ∣ b) (i : ℕ) (hi : i ≤ g) :
      δ (b - 1 + i) = if i = 1 then δ b else 0 :=
    eloop_path_bit δ (fun j hj hjM hnd => (hSupport j hj hjM hnd).1)
      hg₂ hb hbg hbm (i := i) hi
  have hδF (b : ℕ) (hb : 0 < b) (hbm : b + g ≤ M) (hbg : g ∣ b) (i : ℕ) (hi : i ≤ g) :
      δF (b - 1 + i) = if i = 1 then δF b else 0 :=
    eloop_path_bit δF (fun j hj hjM hnd => (hSupport j hj hjM hnd).2)
      hg₂ hb hbg hbm (i := i) hi
  have oneLoop (b : ℕ) (hb : 0 < b) (hbM : b < M) (hbg : g ∣ b) (q : ℕ) (hq : q < d) :
      (∑ j ∈ Finset.range g,
        tracePair T[q] T[q] (X (b - 1 + j + 1) - X (b - 1 + j))
          (X (b - 1 + j + 1) - X (b - 1 + j))) =
      ∑ j ∈ Finset.range g, (δ (b - 1 + j + 1) - δ (b - 1 + j)) *
        tracePair T[q] T[q] (X (b - 1 + j + 1) - X (b - 1 + j)) U := by
    obtain ⟨hs, hB⟩ := hBounds b hb hbM hbg
    let s := b - 1
    let D (j : ℕ) := X (s + j + 1) - X (s + j)
    let E (j : ℕ) := δ (s + j + 1) - δ (s + j)
    let EF (j : ℕ) := δF (s + j + 1) - δF (s + j)
    let c := eloopFlux T[q] (Ω q) U / 2
    let cF := eloopFlux T[q] (ΩF q) U / 2
    have hXend : X (s + g) = X s := by
      apply hPeriod _ _ (by change 0 < b - 1 + g; omega)
        (by change b - 1 + g < M; omega) hs (by omega)
      change (b - 1 + g) % g = (b - 1) % g
      rw [Nat.add_mod_right]
    have hEend : δ (s + g) = δ s := by
      change δ (b - 1 + g) = δ (b - 1 + 0)
      rw [hδ b hb hB hbg g le_rfl, hδ b hb hB hbg 0 (Nat.zero_le _),
        ite_eq_right (by omega : g ≠ 1), ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
    have hFend : δF (s + g) = δF s := by
      change δF (b - 1 + g) = δF (b - 1 + 0)
      rw [hδF b hb hB hbg g le_rfl, hδF b hb hB hbg 0 (Nat.zero_le _),
        ite_eq_right (by omega : g ≠ 1), ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
    have hf : (∑ j ∈ Finset.range g, eloopFlux T[q] (Ω q) (D j)) = 0 := by
      simp only [D, eloopFlux, mul_sub, sub_mul, Matrix.trace_sub]
      rw [eloop_telescope (L := g) s (fun j => Matrix.trace (T[q] * X j * Ω q)),
        hXend, sub_self]
    have hm : (∑ j ∈ Finset.range g, E j * c) = 0 := by
      rw [← Finset.sum_mul]
      change (∑ j ∈ Finset.range g, (δ (s + j + 1) - δ (s + j))) * c = 0
      rw [eloop_telescope (L := g) s δ, hEend, sub_self, zero_mul]
    have hmf : (∑ j ∈ Finset.range g, EF j * cF) = 0 := by
      rw [← Finset.sum_mul]
      change (∑ j ∈ Finset.range g, (δF (s + j + 1) - δF (s + j))) * cF = 0
      rw [eloop_telescope (L := g) s δF, hFend, sub_self, zero_mul]
    have hh := Finset.sum_congr (s₁ := Finset.range g) rfl (fun j hj =>
      hLoop (s + j) q (by change 0 < b - 1 + j; omega)
        (by have := Finset.mem_range.mp hj; change b - 1 + j + 1 < M; omega) hq)
    change (∑ j ∈ Finset.range g, tracePair T[q] T[q] (D j) (D j)) =
      (∑ j ∈ Finset.range g, (E j * tracePair T[q] T[q] (D j) U +
        (eloopFlux T[q] (Ω q) (D j) - E j * c + EF j * cF))) at hh
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hh
    simp only [hf, hm, hmf, sub_self, add_zero] at hh
    exact hh
  obtain ⟨ha₀, haG⟩ := hBounds a ha haM hga
  obtain ⟨ha'₀, ha'G⟩ := hBounds a' ha' ha'M hga'
  let s := a - 1
  let s' := a' - 1
  have Xsame (j : ℕ) (hj : j ≤ g) : X (s' + j) = X (s + j) := by
    apply hPeriod _ _ (by omega) (by dsimp [s']; omega) (by omega) (by dsimp [s]; omega)
    change (a' - 1 + j) % g = (a - 1 + j) % g
    rw [eloop_path_mod ha' hga', eloop_path_mod ha hga]
  have δopp (j : ℕ) (hj : j ≤ g) : δ (s' + j) = -δ (s + j) := by
    change δ (a' - 1 + j) = -δ (a - 1 + j)
    rw [hδ a' ha' ha'G hga' j hj, hδ a ha haG hga j hj]
    by_cases h : j = 1
    · simpa only [ite_eq_left h] using hReflect
    · simp only [ite_eq_right h, neg_zero]
  have hEnergy (q : ℕ) (hq : q < d) :
      (∑ j ∈ Finset.range g, tracePair T[q] T[q]
          (X (s + j + 1) - X (s + j)) (X (s + j + 1) - X (s + j))) = 0 := by
    have hA := oneLoop a ha haM hga q hq
    have hB := oneLoop a' ha' ha'M hga' q hq
    have hL : (∑ j ∈ Finset.range g, tracePair T[q] T[q]
        (X (s' + j + 1) - X (s' + j)) (X (s' + j + 1) - X (s' + j))) =
      ∑ j ∈ Finset.range g, tracePair T[q] T[q]
        (X (s + j + 1) - X (s + j)) (X (s + j + 1) - X (s + j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := Finset.mem_range.mp hj
      rw [show s' + j + 1 = s' + (j + 1) by omega, Xsame (j + 1) (by omega),
        Xsame j (by omega), ← Nat.add_assoc]
    have hR : (∑ j ∈ Finset.range g, (δ (s' + j + 1) - δ (s' + j)) *
        tracePair T[q] T[q] (X (s' + j + 1) - X (s' + j)) U) =
      -(∑ j ∈ Finset.range g, (δ (s + j + 1) - δ (s + j)) *
        tracePair T[q] T[q] (X (s + j + 1) - X (s + j)) U) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := Finset.mem_range.mp hj
      rw [show s' + j + 1 = s' + (j + 1) by omega, Xsame (j + 1) (by omega),
        Xsame j (by omega), δopp (j + 1) (by omega), δopp j (by omega), ← Nat.add_assoc]
      ring
    change (∑ j ∈ Finset.range g, tracePair T[q] T[q]
        (X (s + j + 1) - X (s + j)) (X (s + j + 1) - X (s + j))) =
      ∑ j ∈ Finset.range g, (δ (s + j + 1) - δ (s + j)) *
        tracePair T[q] T[q] (X (s + j + 1) - X (s + j)) U at hA
    change (∑ j ∈ Finset.range g, tracePair T[q] T[q]
        (X (s' + j + 1) - X (s' + j)) (X (s' + j + 1) - X (s' + j))) =
      ∑ j ∈ Finset.range g, (δ (s' + j + 1) - δ (s' + j)) *
        tracePair T[q] T[q] (X (s' + j + 1) - X (s' + j)) U at hB
    rw [hL, hR] at hB
    have h₂ : (2 : CohField) * (∑ j ∈ Finset.range g, tracePair T[q] T[q]
        (X (s + j + 1) - X (s + j)) (X (s + j + 1) - X (s + j))) = 0 := by
      linear_combination hA + hB
    exact (mul_eq_zero.mp h₂).resolve_left (by norm_num)
  have hUpper := central_upper_stationary_of_square_energies (fun j => X (s + j)) (L := g)
    (fun q hq => by simpa only [← Nat.add_assoc] using hEnergy q hq)
  intro j hj hjM i k hik
  let r := j % g
  have hr : r < g := Nat.mod_lt _ hg
  have hFound : ∃ l < g, (s + l) % g = j % g := by
    by_cases he : r = g - 1
    · refine ⟨0, hg, ?_⟩
      change (a - 1 + 0) % g = r
      rw [eloop_path_mod ha hga, add_zero, Nat.mod_eq_of_lt (by omega), he]
    · refine ⟨r + 1, by omega, ?_⟩
      change (a - 1 + (r + 1)) % g = r
      rw [eloop_path_mod ha hga, show g - 1 + (r + 1) = g + r by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  obtain ⟨l, hl, hmod⟩ := hFound
  have he := hPeriod j (s + l) hj hjM (by omega) (by dsimp [s]; omega) hmod.symm
  have hSeed' : X (s + 1) = 0 := by rw [show s + 1 = a by dsimp [s]; omega, hSeed]
  change X j i k = 0
  rw [he]
  exact (hUpper l hl.le i k hik).trans
    ((hUpper 1 (by omega) i k hik).symm.trans (by rw [hSeed', Matrix.zero_apply]))

private theorem eloop_quadratic (T D U : Mat) (e : CohField) :
    tracePair T T (D - e • U) (D - e • U) =
      tracePair T T D D - 2 * e * tracePair T T D U + e ^ 2 * tracePair T T U U := by
  have hs : Matrix.trace (T * U * T * D) = Matrix.trace (T * D * T * U) := by
    simpa only [mul_assoc] using Matrix.trace_mul_comm (T * U) (T * D)
  simp only [tracePair, mul_sub, sub_mul, Matrix.trace_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, hs]
  ring

private theorem eloop_flux_sub (T W D U : Mat) (e : CohField) :
    eloopFlux T W (D - e • U) = eloopFlux T W D - e * eloopFlux T W U := by
  simp only [eloopFlux, mul_sub, sub_mul, Matrix.trace_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- Same-index self terms and full projected adjacent derivative determine
the signed ELOOP equation at the actual edge. Its reference term is the
source's own connection, which need not agree separately with either mate
connection. -/
theorem ordinary_eloop_edge_from_projected_comparisons
    (T D U W₀ W₁ Y₀ Y₁ A₀ A₁ B₀ B₁ C₀ C₁ E₀ E₁ : Mat)
    (e₀ e₁ f₀ f₁ : CohField)
    (hc₀ : Commute T W₀) (hc₁ : Commute T W₁)
    (hd₀ : Commute T Y₀) (hd₁ : Commute T Y₁)
    (h₀ : B₀ - A₀ = D - e₀ • U) (h₁ : B₁ - A₁ = -D - e₁ • U)
    (hf₀ : E₀ - C₀ = -(f₀ • U)) (hf₁ : E₁ - C₁ = -(f₁ • U))
    (hW : W₀ + W₁ = Y₀ + Y₁)
    (hCount : e₀ + e₁ = f₀ + f₁) (hAsq : (e₀ - e₁) ^ 2 = (f₀ - f₁) ^ 2)
    (hEdge : pathEdge T W₀ A₀ B₀ + pathEdge T W₁ A₁ B₁ =
      pathEdge T Y₀ C₀ E₀ + pathEdge T Y₁ C₁ E₁)
    (hLeft : tracePair T T A₀ A₀ + tracePair T T A₁ A₁ =
      tracePair T T C₀ C₀ + tracePair T T C₁ C₁)
    (hRight : tracePair T T B₀ B₀ + tracePair T T B₁ B₁ =
      tracePair T T E₀ E₀ + tracePair T T E₁ E₁) :
    tracePair T T D D = (e₀ - e₁) * tracePair T T D U +
      (eloopFlux T (W₀ - W₁) D - (e₀ - e₁) * (eloopFlux T (W₀ - W₁) U / 2) +
        (f₀ - f₁) * (eloopFlux T (Y₀ - Y₁) U / 2)) := by
  have hPol (W A B : Mat) (hTW : Commute T W) :
      tracePair T T (B - A) (B - A) - 2 * eloopFlux T W (B - A) =
        (tracePair T T A A + tracePair T T B B) -
          2 * Matrix.trace (T * pathEdge T W A B) := by
    simpa only [eloopFlux, two_mul] using
      crossed_edge_polarization T T W W A B hTW hTW
  have hEdge' := congrArg (fun X : Mat => Matrix.trace (T * X)) hEdge
  simp only [mul_add, Matrix.trace_add] at hEdge'
  have hEnergy :
      tracePair T T (D - e₀ • U) (D - e₀ • U) +
        tracePair T T (-D - e₁ • U) (-D - e₁ • U) -
        2 * (eloopFlux T W₀ (D - e₀ • U) + eloopFlux T W₁ (-D - e₁ • U)) =
      tracePair T T (-(f₀ • U)) (-(f₀ • U)) +
        tracePair T T (-(f₁ • U)) (-(f₁ • U)) -
        2 * (eloopFlux T Y₀ (-(f₀ • U)) + eloopFlux T Y₁ (-(f₁ • U))) := by
    have hA := hPol W₀ A₀ B₀ hc₀
    have hB := hPol W₁ A₁ B₁ hc₁
    have hC := hPol Y₀ C₀ E₀ hd₀
    have hE := hPol Y₁ C₁ E₁ hd₁
    rw [h₀] at hA
    rw [h₁] at hB
    rw [hf₀] at hC
    rw [hf₁] at hE
    linear_combination hA + hB - hC - hE + hLeft + hRight - 2 * hEdge'
  have hNeg (A B : Mat) : tracePair T T (-A) B = -tracePair T T A B := by
    simp only [tracePair, mul_neg, neg_mul, Matrix.trace_neg]
  have hBoth (A : Mat) : tracePair T T (-A) (-A) = tracePair T T A A := by
    simp only [tracePair, mul_neg, neg_mul, neg_neg]
  have hScale (x : CohField) :
      tracePair T T (-(x • U)) (-(x • U)) = x ^ 2 * tracePair T T U U := by
    rw [hBoth]
    simp only [tracePair, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  have hFluxNeg (W A : Mat) : eloopFlux T W (-A) = -eloopFlux T W A := by
    simp only [eloopFlux, mul_neg, neg_mul, Matrix.trace_neg]
  have hFluxScale (W : Mat) (x : CohField) : eloopFlux T W (x • U) = x * eloopFlux T W U := by
    simp only [eloopFlux, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hQ : e₀ ^ 2 + e₁ ^ 2 = f₀ ^ 2 + f₁ ^ 2 := by
    have hs := congrArg (fun x : CohField => x ^ 2) hCount
    have he : (2 : CohField) * ((e₀ ^ 2 + e₁ ^ 2) - (f₀ ^ 2 + f₁ ^ 2)) = 0 := by
      linear_combination hs + hAsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))
  have hwU : eloopFlux T W₀ U + eloopFlux T W₁ U =
      eloopFlux T Y₀ U + eloopFlux T Y₁ U := by
    have hx := congrArg (fun W => eloopFlux T W U) hW
    simpa only [eloopFlux, mul_add, Matrix.trace_add] using hx
  have hWeighted :
      2 * (e₀ * eloopFlux T W₀ U + e₁ * eloopFlux T W₁ U) -
        2 * (f₀ * eloopFlux T Y₀ U + f₁ * eloopFlux T Y₁ U) =
      (e₀ - e₁) * (eloopFlux T W₀ U - eloopFlux T W₁ U) -
        (f₀ - f₁) * (eloopFlux T Y₀ U - eloopFlux T Y₁ U) := by
    have he := congrArg₂ (· * ·) hCount hwU
    linear_combination he
  rw [hScale f₀, hScale f₁] at hEnergy
  simp only [eloop_quadratic, hBoth, hNeg, eloop_flux_sub, hFluxNeg, hFluxScale] at hEnergy
  have hQU := congrArg (fun x => x * tracePair T T U U) hQ
  apply (mul_left_cancel₀ (by norm_num : (2 : CohField) ≠ 0))
  simp only [eloopFlux, mul_sub, Matrix.trace_sub] at hEnergy hWeighted ⊢
  linear_combination hEnergy - hWeighted - hQU

/-- The physical scalar of a marked binary head choice. -/
noncomputable def eloopBit (b : Bool) : CohField := if b then 1 else 0

/-- Signed reflected allocation; the two directions are not identified. -/
noncomputable def eloopSignedBit (b : Bool → ℕ → Bool) (j : ℕ) : CohField :=
  eloopBit (b false j) - eloopBit (b true j)

private theorem eloop_bit_square (b : Bool) : eloopBit b ^ 2 = eloopBit b := by
  cases b <;> norm_num [eloopBit]

private theorem eloop_signed_squares {b c : Bool → ℕ → Bool} {j : ℕ}
    (h : eloopBit (b false j) + eloopBit (b true j) =
      eloopBit (c false j) + eloopBit (c true j)) :
    eloopSignedBit b j ^ 2 = eloopSignedBit c j ^ 2 := by
  unfold eloopSignedBit
  have hs := congrArg (fun x : CohField => x ^ 2) h
  linear_combination 2 * eloop_bit_square (b false j) + 2 * eloop_bit_square (b true j) -
    2 * eloop_bit_square (c false j) - 2 * eloop_bit_square (c true j) + 2 * h - hs

private theorem eloop_adjacent_signed_squares {b c : Bool → ℕ → Bool} {M g j : ℕ}
    (hg : 2 ≤ g) (hj : 0 < j) (hjM : j + 1 < M)
    (hCount : ∀ k, 0 < k → k < M →
      eloopBit (b false k) + eloopBit (b true k) = eloopBit (c false k) + eloopBit (c true k))
    (hSupport : ∀ k, 0 < k → k < M → ¬ g ∣ k →
      eloopSignedBit b k = 0 ∧ eloopSignedBit c k = 0) :
    (eloopSignedBit b (j + 1) - eloopSignedBit b j) ^ 2 =
      (eloopSignedBit c (j + 1) - eloopSignedBit c j) ^ 2 := by
  by_cases hDj : g ∣ j
  · have hn : ¬ g ∣ j + 1 := by
      intro h
      have he := Nat.dvd_sub h hDj
      rw [show j + 1 - j = 1 by omega] at he
      have := Nat.le_of_dvd (by decide : 0 < 1) he
      omega
    obtain ⟨hb, hc⟩ := hSupport _ (by omega) hjM hn
    simpa only [hb, hc, zero_sub, neg_sq] using
      eloop_signed_squares (hCount j hj (by omega))
  · obtain ⟨hb, hc⟩ := hSupport j hj (by omega) hDj
    simpa only [hb, hc, sub_zero] using eloop_signed_squares (hCount (j + 1) (by omega) hjM)

private theorem eloop_driver_sum {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) CohField)
    (q : Fin d) (h : A + B = C + D) :
    Shields.toeplitzLower (columnCoefficients (A *ᵥ Pi.single q 1)) d +
        Shields.toeplitzLower (columnCoefficients (B *ᵥ Pi.single q 1)) d =
      Shields.toeplitzLower (columnCoefficients (C *ᵥ Pi.single q 1)) d +
        Shields.toeplitzLower (columnCoefficients (D *ᵥ Pi.single q 1)) d := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Shields.toeplitzLower_apply]
  by_cases hj : j.val ≤ i.val
  · have hk := (Nat.sub_le i.val j.val).trans_lt i.isLt
    simp only [ite_eq_left hj, columnCoefficients, dite_eq_left hk, Matrix.mulVec_single_one,
      Matrix.col, Matrix.transpose_apply]
    exact congrArg (fun X : Matrix (Fin d) (Fin d) CohField => X ⟨i.val - j.val, hk⟩ q) h
  · simp only [ite_eq_right hj]

/-- ELOOP for the original two directional reads. The two whole comparisons
are projected separately: the positive raw at the adjacent stride and the
same-index self term, using the genuine fixed unit when the offset is zero.
The calibrated reference decomposition and the full rational defect period
from the remote zero graph are distinct inputs. -/
theorem ordinary_original_eloop_upper {F H : Diagram} {N M p w g a : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (Z ZF : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (b bF : Bool → ℕ → Bool)
    (hg : 0 < g) (hgM : g ∣ M) (ha : 0 < a) (haM : a < M)
    (hAs : eloopSignedBit b a ≠ 0) (hReflect : eloopSignedBit b (M - a) = -eloopSignedBit b a)
    (hSupport : ∀ k, 0 < k → k < M → ¬ g ∣ k →
      eloopSignedBit b k = 0 ∧ eloopSignedBit bF k = 0)
    (hPeriod : ∀ i j, 0 < i → i < M → 0 < j → j < M → i % g = j % g → X i = X j)
    (hSeed : X a = 0)
    (hCount : ∀ k, 0 < k → k < M →
      eloopBit (b false k) + eloopBit (b true k) =
        eloopBit (bF false k) + eloopBit (bF true k)) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    (∀ σ k, 0 < k → k < M → oneTailBand (h σ) p w k =
      Z σ - eloopBit (b σ k) • U + (if σ then -X k else X k)) →
    (∀ σ k, 0 < k → k < M → oneTailBand (f σ) p w k = ZF σ - eloopBit (bF σ k) • U) →
    ∀ j, 0 < j → j < M → ∀ i k : Fin (w + 1), i ≤ k → X j i k = 0 := by
  intro f h hDec hDecF
  by_cases he : g = 1
  · intro j hj hjM i k _
    rw [hPeriod j a hj hjM ha haM (by rw [he, Nat.mod_one, Nat.mod_one]),
      hSeed, Matrix.zero_apply]
  have hg₂ : 2 ≤ g := by omega
  let d := w + 1
  let shift (q : ℕ) := ordinaryStrideShift CohField (w + 1) q
  let A (σ : Bool) (k : ℕ) := oneTailBand (h σ) p w k
  let B (σ : Bool) (k : ℕ) := oneTailBand (f σ) p w k
  let W (R : Bool → ℕ → Matrix (Fin d) (Fin d) CohField) (σ : Bool) (q : ℕ) :=
    if hq : q < d then
      Shields.toeplitzLower (columnCoefficients (R σ 1 *ᵥ Pi.single (⟨q, hq⟩ : Fin d) 1)) d else 0
  let Ω (q : ℕ) := W A false q - W A true q
  let ΩF (q : ℕ) := W B false q - W B true q
  have hN₁ : 1 < N + 1 := by
    have hm := Nat.mul_le_mul_right p (show 2 ≤ M by omega)
    rw [two_mul] at hm
    omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hWhole (f false).top (f true).top (h false).top (h true).top
  have hWin (k : ℕ) (hk : k < M) : k * p + (w + 1) ≤ N + 1 := by
    have he := Nat.mul_le_mul_right p (show k + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at he
    omega
  have hBand (R : NoTailRead N) (k : ℕ) (hk : k < M) :
      oneTailBand R p w k =
        R.Q.submatrix (strideWindow (hWin k hk)) (strideWindow (hWin k hk)) :=
    dite_eq_left (hWin k hk)
  let L : Set (NoTailRead N) := {h false, h true, f false, f true}
  have hGrid (R : NoTailRead N) (hR : R ∈ L) : OrdinaryRibbonGridCuts R.diagram M p w := by
    simp only [L, Set.mem_insert_iff, Set.mem_singleton_iff] at hR
    rcases hR with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hSelf (k q : ℕ) (hk : 0 < k) (hkM : k < M) (hq : q < d) :
      tracePair (shift q) (shift q) (A false k) (A false k) +
        tracePair (shift q) (shift q) (A true k) (A true k) =
      tracePair (shift q) (shift q) (B false k) (B false k) +
        tracePair (shift q) (shift q) (B true k) (B true k) := by
    have he := no_tail_self_of_original_pair h f hEq (hWin k hkM) hN₁
      (fun R hR => (hGrid R hR).1 k hk hkM.le)
      (fun R hR => by simpa only [Nat.add_assoc] using (hGrid R hR).2 k hkM) hq
    simpa only [A, B, ← hBand _ k hkM] using he
  have hComm (R : Bool → ℕ → Matrix (Fin d) (Fin d) CohField)
      (σ : Bool) (q : ℕ) (hq : q < d) : Commute (shift q) (W R σ q) := by
    simp only [W, dite_eq_left hq]
    exact no_tail_shift_commute _ _
  have hDriver (q : ℕ) (hq : q < d) : W A false q + W A true q = W B false q + W B true q := by
    simp only [W, dite_eq_left hq]
    exact eloop_driver_sum _ _ _ _ (⟨q, hq⟩ : Fin d)
      (ordinary_one_tail_original_band_pair hF hH hWhole hNF hNH hN hp (show 1 < M by omega))
  apply ordinary_eloop_upper_return X U (eloopSignedBit b) (eloopSignedBit bF) Ω ΩF
    hg hgM ha haM hAs hReflect hSupport hPeriod hSeed
  intro j q hj hjM hq
  let e₀ := eloopBit (b false (j + 1)) - eloopBit (b false j)
  let e₁ := eloopBit (b true (j + 1)) - eloopBit (b true j)
  let f₀ := eloopBit (bF false (j + 1)) - eloopBit (bF false j)
  let f₁ := eloopBit (bF true (j + 1)) - eloopBit (bF true j)
  let Δ := X (j + 1) - X j
  have hη : e₀ - e₁ = eloopSignedBit b (j + 1) - eloopSignedBit b j := by
    dsimp only [e₀, e₁, eloopSignedBit]
    ring
  have hηF : f₀ - f₁ = eloopSignedBit bF (j + 1) - eloopSignedBit bF j := by
    dsimp only [f₀, f₁, eloopSignedBit]
    ring
  have hs : e₀ + e₁ = f₀ + f₁ := by
    dsimp only [e₀, e₁, f₀, f₁]
    linear_combination hCount (j + 1) (by omega) hjM - hCount j hj (by omega)
  have hSq : (e₀ - e₁) ^ 2 = (f₀ - f₁) ^ 2 := by
    rw [hη, hηF]
    exact eloop_adjacent_signed_squares hg₂ hj hjM hCount hSupport
  have hD₀ : A false (j + 1) - A false j = Δ - e₀ • U := by
    simp only [A, hDec false (j + 1) (by omega) hjM, hDec false j hj (by omega),
      Bool.false_eq_true, ite_false, Δ, e₀, sub_smul]
    abel
  have hD₁ : A true (j + 1) - A true j = -Δ - e₁ • U := by
    simp only [A, hDec true (j + 1) (by omega) hjM, hDec true j hj (by omega),
      ite_true, Δ, e₁, sub_smul]
    abel
  have hF₀ : B false (j + 1) - B false j = -(f₀ • U) := by
    simp only [B, hDecF false (j + 1) (by omega) hjM, hDecF false j hj (by omega), f₀, sub_smul]
    abel
  have hF₁ : B true (j + 1) - B true j = -(f₁ • U) := by
    simp only [B, hDecF true (j + 1) (by omega) hjM, hDecF true j hj (by omega), f₁, sub_smul]
    abel
  have hEdge := ordinary_one_tail_original_marked_edges hF hH hWhole hNF hNH hN hp
    cF cFr cH cHr hj (show 0 < 1 by decide) hjM (⟨q, hq⟩ : Fin (w + 1))
  have hEdge' : pathEdge (shift q) (W A false q) (A false j) (A false (j + 1)) +
      pathEdge (shift q) (W A true q) (A true j) (A true (j + 1)) =
      pathEdge (shift q) (W B false q) (B false j) (B false (j + 1)) +
      pathEdge (shift q) (W B true q) (B true j) (B true (j + 1)) := by
    have hq' : q < d := hq
    simpa only [oneTailMarkedEdge, W, dite_eq_left hq', A, B] using hEdge
  have hEn := ordinary_eloop_edge_from_projected_comparisons (shift q) Δ U _ _ _ _
    _ _ _ _ _ _ _ _ e₀ e₁ f₀ f₁
    (hComm A false q hq) (hComm A true q hq) (hComm B false q hq) (hComm B true q hq)
    hD₀ hD₁ hF₀ hF₁ (hDriver q hq) hs hSq hEdge'
    (hSelf j q hj (by omega) hq) (hSelf (j + 1) q (by omega) hjM hq)
  simpa only [Ω, ΩF, Δ, hη, hηF] using hEn

/-- A returned northeast defect gives the original literal complete flags,
including isolated units on the marked board. The live/zero reference
used in the readout has the genuine marks and is chosen by the actual
occupied-pole inventory, not by the source direction. -/
theorem ordinary_eloop_literal_head_flags {w M : ℕ}
    (A : ℕ → OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (V Z : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (g : (PowerSeries CohField)ˣ)
    (b : ℕ → Bool) (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hA : ∀ j, 0 < j → j < M → normalizedInverse (capSeriesGauge w g) (A j).physicalInverse =
      normalizedInverse (capSeriesGauge w g) (if b j then V else Z).physicalInverse + X j)
    (hUpper : ∀ j, 0 < j → j < M → ∀ i k : Fin (w + 1), i ≤ k → X j i k = 0) :
    ∀ j, 0 < j → j < M →
      (A j).rows = (if b j then V else Z).rows ∧
      (A j).cols = (if b j then V else Z).cols ∧
      (A j).physicalInverse = (if b j then V else Z).physicalInverse := by
  intro j hj hjM
  have read (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
      (hm : normalizedInverse (capSeriesGauge w g) (A j).physicalInverse =
        normalizedInverse (capSeriesGauge w g) B.physicalInverse + X j) :
      (A j).rows = B.rows ∧ (A j).cols = B.cols ∧ (A j).physicalInverse = B.physicalInverse := by
    apply ordinary_balanced_literal_return_of_upper (A j) B g
    intro i k hik
    have he := congrArg (fun R : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => R i k) hm
    rw [Matrix.add_apply, hUpper j hj hjM i k hik, add_zero] at he
    exact he
  have hm := hA j hj hjM
  cases hb : b j with
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at hm ⊢
    exact read Z hm
  | true =>
    simp only [hb, ite_true] at hm ⊢
    exact read V hm

end SkewRestorationBash
