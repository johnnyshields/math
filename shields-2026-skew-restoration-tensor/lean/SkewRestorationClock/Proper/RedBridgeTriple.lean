/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedBridgeTriple.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedBridgeLists

/-!
# `lem:red-supply`: `eq:triple` as the three-combination identity of the lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`lem:lift-horizon`, `eq:triple`) in the form used by the induction of `lem:red-supply`.

`hact_of_triple`: the coefficient identity `Σ_{v+u=τ} 𝒴(Z_v, (B₀)_u) = 0` on natural inputs
(`TripleClause`, the last clause of `LiftHorizonS`) gives, for `τ = A - h - b`, the identity
`Σ_{a ≤ A} 𝒴(F_a, G_{A-a}) = 0` for the lists `F_a = Z_{a-h}`, `G_c = (B₀)_{c-b}` on `ℤ`, at every
triple of integers of sum `≡ w + h + b - A (mod p)` with one entry having a representative
`≤ p + w + 1 + h + b - A`.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries

variable {p w h b : ℕ}

/-- The last clause of `LiftHorizonS`: `eq:triple` on natural inputs, one of them at most
`p + w + 1 - τ`, all contributing levels at most `p + w + 1`. -/
def TripleClause (p w h b : ℕ) (Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop :=
  ∀ (τ : ℤ) (i j l : ℕ), (i : ℤ) + j + l ≡ (w : ℤ) - τ [ZMOD p] →
    τ + b ≤ (p : ℤ) + w + 1 → τ + h ≤ (p : ℤ) + w + 1 →
    ((i : ℤ) ≤ p + w + 1 - τ ∨ (j : ℤ) ≤ p + w + 1 - τ ∨ (l : ℤ) ≤ p + w + 1 - τ) →
    ∑ v ∈ Finset.Icc (-(h : ℤ)) (τ + b), ysym (sLevel Z v) (sLevel B (τ - v)) i j l = 0

theorem ysymZ_perm {K : Type*} [Field K] (f g : ℤ → K) (i j k : ℤ) :
    ysymZ f g i j k = ysymZ f g k j i := by
  unfold ysymZ; ring

theorem hact_core (hp : 0 < p) {Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hT : TripleClause p w h b Z B) {A : ℕ} (hAh : (A : ℤ) - h ≤ (p : ℤ) + w + 1)
    (hAb : (A : ℤ) - b ≤ (p : ℤ) + w + 1) (i j k : ℤ)
    (hs : i + j + k ≡ (w : ℤ) + h + b - A [ZMOD p])
    (hlow : LowRep p ((p : ℤ) + w + 1 + h + b - A) i) :
    ∑ a ∈ Finset.range (A + 1),
      ysymZ (sZ p Z ((a : ℤ) - h)) (sZ p B (((A - a : ℕ) : ℤ) - b)) i j k = 0 := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  obtain ⟨y, hy1, hy0, hyΛ⟩ := hlow
  set τ : ℤ := (A : ℤ) - h - b with hτ
  have hmodj : (((j % (p : ℤ)).toNat : ℕ) : ℤ) ≡ j [ZMOD p] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')]; exact Int.mod_modEq j p
  have hmodk : (((k % (p : ℤ)).toNat : ℕ) : ℤ) ≡ k [ZMOD p] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')]; exact Int.mod_modEq k p
  have hmody : ((y.toNat : ℕ) : ℤ) ≡ i [ZMOD p] := by
    rw [Int.toNat_of_nonneg hy0]; exact hy1
  have h1 : ((y.toNat : ℕ) : ℤ) + (((j % (p : ℤ)).toNat : ℕ) : ℤ) + (((k % (p : ℤ)).toNat : ℕ) : ℤ)
      ≡ (w : ℤ) - τ [ZMOD p] := by
    have := (hmody.add hmodj).add hmodk
    refine this.trans ?_
    rw [show (w : ℤ) - τ = (w : ℤ) + h + b - A by rw [hτ]; ring]
    exact hs
  have hT' := hT τ y.toNat (j % (p : ℤ)).toNat (k % (p : ℤ)).toNat h1
    (by rw [hτ]; linarith) (by rw [hτ]; linarith)
    (Or.inl (by rw [Int.toNat_of_nonneg hy0, hτ]; linarith))
  have hcongr : ∀ (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v u : ℤ),
      ysymZ (sZ p P v) (sZ p B u) ((y.toNat : ℕ) : ℤ) (((j % (p : ℤ)).toNat : ℕ) : ℤ)
        (((k % (p : ℤ)).toNat : ℕ) : ℤ) = ysymZ (sZ p P v) (sZ p B u) i j k := by
    intro P v u
    unfold ysymZ
    rw [sZ_congr P v hmody, sZ_congr P v hmodj, sZ_congr P v hmodk, sZ_congr B u hmody,
      sZ_congr B u hmodj, sZ_congr B u hmodk]
  simp only [ysym_eq_ysymZ hp, hcongr] at hT'
  -- reindex the sum
  have himg : (Finset.range (A + 1)).image (fun a : ℕ => (a : ℤ) - h) =
      Finset.Icc (-(h : ℤ)) (τ + b) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩
      constructor <;> push_cast [hτ] <;> omega
    · rintro ⟨h1', h2'⟩
      refine ⟨(v + h).toNat, ?_, ?_⟩
      · rw [hτ] at h2'; omega
      · omega
  rw [← himg, Finset.sum_image (fun a _ b _ hab => by
    have : (a : ℤ) = b := by omega
    exact_mod_cast this)] at hT'
  rw [← hT']
  refine Finset.sum_congr rfl fun a ha => ?_
  have haA := Finset.mem_range.1 ha
  have : τ - ((a : ℤ) - h) = (((A - a : ℕ) : ℤ)) - b := by
    rw [Nat.cast_sub (by omega), hτ]; ring
  rw [this]

theorem hact_of_triple (hp : 0 < p) {Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hT : TripleClause p w h b Z B) {A : ℕ} (hAh : (A : ℤ) - h ≤ (p : ℤ) + w + 1)
    (hAb : (A : ℤ) - b ≤ (p : ℤ) + w + 1) (i j k : ℤ)
    (hs : i + j + k ≡ (w : ℤ) + h + b - A [ZMOD p])
    (hlow : LowRep p ((p : ℤ) + w + 1 + h + b - A) i ∨ LowRep p ((p : ℤ) + w + 1 + h + b - A) j ∨
      LowRep p ((p : ℤ) + w + 1 + h + b - A) k) :
    ∑ a ∈ Finset.range (A + 1),
      ysymZ (sZ p Z ((a : ℤ) - h)) (sZ p B (((A - a : ℕ) : ℤ) - b)) i j k = 0 := by
  rcases hlow with hl | hl | hl
  · exact hact_core hp hT hAh hAb i j k hs hl
  · have := hact_core hp hT hAh hAb j i k (by
      rw [show j + i + k = i + j + k by ring]; exact hs) hl
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => ysymZ_swap _ _ _ _ _
  · have := hact_core hp hT hAh hAb k j i (by
      rw [show k + j + i = i + j + k by ring]; exact hs) hl
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => ysymZ_perm _ _ _ _ _

end SkewRestorationClock.Proper
