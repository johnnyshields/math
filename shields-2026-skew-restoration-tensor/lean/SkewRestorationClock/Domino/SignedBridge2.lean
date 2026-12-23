/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedBridge2.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SignedBridge1

/-!
# `lem:signed`, the triple identity for the induction step

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`, `eq:induct-triple`): "`𝒴(f, β) + 𝒴(Θ, g) + Σ_{-h<v'<v} 𝒴(Z_{v'}, (B₀)_{τ-v'}) = 0`.
Unless all three residues are zero, the last sum depends only on the residues."

`signedEnv_hE`: from `HorizonTriple` (in the form of `SignedInput.triple`) and the regularity and
level skew of the earlier levels, the triple identity of `SignedEnv` holds at every nonnegative
low triple that is not all gridded, with the right side `Rf (i % q) (j % q)` defined by the
earlier levels at the residues.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

variable {p q w h b : ℕ} {Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}

theorem sum_Icc_split {M : Type*} [AddCommMonoid M] (F : ℤ → M) {a c : ℤ} (hac : a < c) :
    ∑ v ∈ Finset.Icc a c, F v = F c + F a + ∑ v ∈ Finset.Ioo a c, F v := by
  rw [Finset.Icc_eq_cons_Ioc hac.le, Finset.sum_cons, ← Finset.Ioo_insert_right hac,
    Finset.sum_insert (by simp)]
  abel

/-- `ysym` on natural numbers, read through the integer extension. -/
theorem ysym_eq_ysymZ (hp : 0 < p) (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v u : ℤ)
    (i j l : ℕ) :
    ysym (sLevel P v) (sLevel Q u) i j l =
      ysymZ (sZ p P v) (sZ p Q u) (i : ℤ) (j : ℤ) (l : ℤ) := by
  unfold ysym ysymZ
  simp only [sZ_nat hp]

/-- The data of the induction of `lem:signed` for the red and blue matrices `Z`, `B`. -/
structure SignedInput (p q w h b : ℕ) (Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop where
  hp : 0 < p
  hq : 0 < q
  hqp : q ∣ p
  hhw : (h : ℤ) ≡ w [ZMOD q]
  skewZ : LevelSkew p w Z
  skewB : LevelSkew p w B
  triple : ∀ (τ : ℤ) (i j l : ℕ), (i : ℤ) + j + l ≡ (w : ℤ) - τ [ZMOD p] →
    τ + b ≤ p → τ + h ≤ p →
    ((i : ℤ) ≤ p + w + 1 - τ ∨ (j : ℤ) ≤ p + w + 1 - τ ∨ (l : ℤ) ≤ p + w + 1 - τ) →
    ∑ v ∈ Finset.Icc (-(h : ℤ)) (τ + b), ysym (sLevel Z v) (sLevel B (τ - v)) i j l = 0

theorem signedEnv_mid (I : SignedInput p q w h b Z B) {τ : ℤ} (hτ : -(h : ℤ) - b < τ)
    (hτb : τ + b ≤ p) (hτh : τ + h ≤ p)
    (IH : ∀ τ' : ℤ, -(h : ℤ) - b ≤ τ' → τ' < τ →
      RegularLevel q w Z (τ' + b) ∧ RegularLevel q w B (τ' + h)) :
    ∃ Rf : ℤ → ℤ → LambdaField, ∀ i j l : ℤ, 0 ≤ i → 0 ≤ j → 0 ≤ l →
      i + j + l ≡ (w : ℤ) - τ [ZMOD p] →
      ¬ (i ≡ w [ZMOD q] ∧ j ≡ w [ZMOD q] ∧ l ≡ w [ZMOD q]) →
      (i ≤ p + w + 1 - τ ∨ j ≤ p + w + 1 - τ ∨ l ≤ p + w + 1 - τ) →
      tripleE (sZ p Z (τ + b)) (sZ p B (τ + h)) (sZ p Z (-(h : ℤ))) (sZ p B (-(b : ℤ))) i j l =
        Rf (i % q) (j % q) := by
  have hp := I.hp
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hqZ : (0 : ℤ) < q := by exact_mod_cast I.hq
  have hqp' : (q : ℤ) ∣ p := by exact_mod_cast I.hqp
  set mid : ℤ → ℤ → ℤ → LambdaField := fun i j l =>
    ∑ v ∈ Finset.Ioo (-(h : ℤ)) (τ + b), ysymZ (sZ p Z v) (sZ p B (τ - v)) i j l with hmid
  -- regularity of the earlier levels
  have hregZ : ∀ v ∈ Finset.Ioo (-(h : ℤ)) (τ + b), RegList LambdaField q p (w : ℤ) v (sZ p Z v) := by
    intro v hv
    have hv' := Finset.mem_Ioo.mp hv
    have := (IH (v - b) (by omega) (by omega)).1
    rw [show v - (b : ℤ) + b = v by ring] at this
    exact regList_of_regular hp I.hqp Z rfl this I.skewZ (by omega)
  have hregB : ∀ v ∈ Finset.Ioo (-(h : ℤ)) (τ + b),
      RegList LambdaField q p (w : ℤ) (τ - v) (sZ p B (τ - v)) := by
    intro v hv
    have hv' := Finset.mem_Ioo.mp hv
    have := (IH (τ - v - h) (by omega) (by omega)).2
    rw [show τ - v - (h : ℤ) + h = τ - v by ring] at this
    exact regList_of_regular hp I.hqp B rfl this I.skewB (by omega)
  refine ⟨fun a c => -mid a c ((w : ℤ) - τ - a - c), ?_⟩
  intro i j l hi hj hl hsum hn hlow
  have hHT := I.triple τ i.toNat j.toNat l.toNat (by
    rw [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj, Int.toNat_of_nonneg hl]; exact hsum)
    hτb hτh (by
      rw [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj, Int.toNat_of_nonneg hl]; exact hlow)
  rw [sum_Icc_split _ (by omega : -(h : ℤ) < τ + b)] at hHT
  simp only [ysym_eq_ysymZ hp, Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj,
    Int.toNat_of_nonneg hl] at hHT
  rw [show τ - (τ + b) = -(b : ℤ) by ring, show τ - -(h : ℤ) = τ + h by ring] at hHT
  have hmidIjl : tripleE (sZ p Z (τ + b)) (sZ p B (τ + h)) (sZ p Z (-(h : ℤ))) (sZ p B (-(b : ℤ))) i j l
      = - mid i j l := by
    unfold tripleE
    simp only [hmid, ysymZ]
    simp only [ysymZ] at hHT
    linear_combination hHT
  rw [hmidIjl]
  -- reduce to the canonical triple
  have hl' : l ≡ (w : ℤ) - τ - i - j [ZMOD p] := by
    have := Int.modEq_iff_dvd.mp hsum
    exact Int.modEq_iff_dvd.mpr (by
      rw [show ((w : ℤ) - τ - i - j) - l = ((w : ℤ) - τ) - (i + j + l) by ring]; exact this)
  have h5 : mid i j l = mid i j ((w : ℤ) - τ - i - j) := by
    simp only [hmid]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold ysymZ
    rw [sZ_congr Z v hl', sZ_congr B (τ - v) hl']
  have hmodq : ∀ a : ℤ, a % (q : ℤ) ≡ a [ZMOD q] := fun a => Int.mod_modEq a q
  have e1 : i % (q : ℤ) + i / (q : ℤ) * q = i := by
    have := Int.mul_ediv_add_emod i (q : ℤ); linear_combination this
  have e2 : j % (q : ℤ) + j / (q : ℤ) * q = j := by
    have := Int.mul_ediv_add_emod j (q : ℤ); linear_combination this
  have hsq : i + j + l ≡ (w : ℤ) - τ [ZMOD q] := hsum.of_dvd hqp'
  have hlq : l ≡ (w : ℤ) - τ - i - j [ZMOD q] := hl'.of_dvd hqp'
  have hn0 : ¬ (i % (q : ℤ) ≡ w [ZMOD q] ∧ j % (q : ℤ) ≡ w [ZMOD q] ∧
      ((w : ℤ) - τ - i % (q : ℤ) - j % (q : ℤ)) ≡ w [ZMOD q]) := by
    rintro ⟨h1, h2, h3⟩
    apply hn
    refine ⟨(hmodq i).symm.trans h1, (hmodq j).symm.trans h2, ?_⟩
    refine hlq.trans ?_
    have h4 : (w : ℤ) - τ - i - j ≡ (w : ℤ) - τ - i % q - j % q [ZMOD q] :=
      (((Int.ModEq.refl _).sub (hmodq i).symm).sub (hmodq j).symm)
    exact h4.trans h3
  have h6 := midSum_shift (Finset.Ioo (-(h : ℤ)) (τ + b)) I.hqp (w := (w : ℤ)) (τ := τ)
    (fun v => v) (fun v => τ - v) (fun v => sZ p Z v) (fun v => sZ p B (τ - v)) hregZ hregB
    (fun m _ => by ring) (i := i % (q : ℤ)) (j := j % (q : ℤ))
    (l := (w : ℤ) - τ - i % (q : ℤ) - j % (q : ℤ))
    (by rw [show i % (q : ℤ) + j % (q : ℤ) + ((w : ℤ) - τ - i % (q : ℤ) - j % (q : ℤ)) = (w : ℤ) - τ by ring])
    hn0 (i / (q : ℤ)) (j / (q : ℤ))
  rw [e1, e2, show (w : ℤ) - τ - i % (q : ℤ) - j % (q : ℤ) - (i / (q : ℤ) + j / (q : ℤ)) * q =
    (w : ℤ) - τ - i - j by linear_combination (-1 : ℤ) * e1 - e2] at h6
  rw [h5]
  simp only [hmid] at h6 ⊢
  rw [h6]

end SkewRestorationClock.Domino
