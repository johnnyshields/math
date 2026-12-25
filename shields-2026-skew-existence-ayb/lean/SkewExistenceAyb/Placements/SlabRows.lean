/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Words
import SkewExistenceAyb.Slab.RowData

/-!
# The positioned row from two placements

`lem:short-slab`: `eq:positioned-row` obtained from the two families `eq:short-arms` of two
placements, and `Slab.SubtractedRows` from one pair of placements for every residue of the row.
The identification of the placement differences with the window differences of the slabs is a
hypothesis.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words

variable {b : ℕ}

/-- Two placements of the row at residue `s`, column residue `X`, adjusted length `k`: `z u` and
`m u` are the differences of the two moving families. -/
structure RowPlacement [NeZero b] (e : ℕ) (Q : ℕ → ZMod b → HField) (ρ k : ℕ) (X s : ZMod b)
    (z m : ℕ → HField) : Prop where
  data : ∃ (B₁ B₂ : Board HField) (x₁ x₂ : ℤ) (T t I₁ I₂ J₁ J₂ U : ℕ),
    B₁ = B₂ ∧ B₁.e = e ∧ b ≤ U ∧ k < U ∧ B₁.e + B₁.l < U ∧
    (I₁ : ℤ) = x₁ + t - B₁.e ∧ (I₂ : ℤ) = x₂ + t - B₁.e ∧ (J₁ : ℤ) = x₁ + T ∧
    (J₂ : ℤ) = x₂ + T ∧ I₁ ≤ B₁.l ∧ I₂ ≤ B₁.l ∧ J₁ ≤ B₁.l ∧ J₂ ≤ B₁.l ∧ 0 < t ∧ t ≤ B₁.l ∧
    B₁.deriv I₁ (B₁.l - J₁) (B₁.l - t) = B₁.deriv I₂ (B₁.l - J₂) (B₁.l - t) ∧
    quadPart B₁.X I₁ (B₁.l - J₁) (B₁.l - t) = quadPart B₁.X I₂ (B₁.l - J₂) (B₁.l - t) ∧
    (∀ u < U, B₁.arm u I₁ = B₁.arm u I₂ ∧ B₁.arm u (B₁.l - J₁) = B₁.arm u (B₁.l - J₂)) ∧
    (∀ u < U, B₁.arm u I₁ = Q u (s + (X + k - u))) ∧
    (∀ u < U, B₁.arm u (B₁.l - t) = -Q u s) ∧
    (∀ u < U, B₁.arm u (B₁.l - J₁) = -Q u (X + ρ - e)) ∧
    (∀ u < U, z u = B₁.ent (x₁ - u) J₁ - B₂.ent (x₂ - u) J₂) ∧
    (∀ u < U, m u = B₁.ent I₁ ((J₁ : ℤ) + t - B₁.e + u)
      - B₂.ent I₂ ((J₂ : ℤ) + t - B₁.e + u)) ∧
    (∀ u < U, b ≤ u → z u * (Q u (s + (X + k - u)) - Q u s) = 0) ∧
    (∀ u < U, k < u → m u * (Q u (X + ρ - e) + Q u s) = 0)

/-- **`eq:positioned-row`** from two placements. -/
theorem RowPlacement.row [NeZero b] {e ρ k : ℕ} {Q : ℕ → ZMod b → HField} {X s : ZMod b}
    {z m : ℕ → HField} (P : RowPlacement e Q ρ k X s z m) :
    0 = firstSum Q z (fun u => X + k - u) s
      + ∑ u ∈ Finset.range (k + 1), m u * (Q u (X + ρ - e) + Q u s) := by
  obtain ⟨B, B₂, x₁, x₂, T, t, I₁, I₂, J₁, J₂, U, rfl, he, hbU, hkU, hU, hI₁, hI₂, hJ₁, hJ₂,
    hIl₁, hIl₂, hJl₁, hJl₂, ht, htl, hderiv, hquad, hper, hstart, hcol, hend, hz, hm, ztail,
    mtail⟩ := P.data
  have H := B.difference hI₁ hI₂ hJ₁ hJ₂ hIl₁ hIl₂ hJl₁ hJl₂ ht htl hU hderiv hquad
    (fun u hu => by rw [(hper u hu).1, sub_self, zero_mul])
    (fun u hu => by rw [(hper u hu).2, sub_self, zero_mul])
  have eq : ∑ u ∈ Finset.range U, (z u * (Q u (s + (X + k - u)) - Q u s)
      + m u * (Q u (X + ρ - e) + Q u s)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_) H
    have hu' := Finset.mem_range.1 hu
    rw [hstart u hu', hcol u hu', hend u hu', hz u hu', hm u hu']
    ring
  rw [Finset.sum_add_distrib] at eq
  have first : ∑ u ∈ Finset.range U, z u * (Q u (s + (X + k - u)) - Q u s)
      = firstSum Q z (fun u => X + k - u) s := by
    refine (Finset.sum_subset (Finset.range_mono hbU) fun u hu h => ?_).symm
    exact ztail u (Finset.mem_range.1 hu) (not_lt.1 fun c => h (Finset.mem_range.2 c))
  have second : ∑ u ∈ Finset.range U, m u * (Q u (X + ρ - e) + Q u s)
      = ∑ u ∈ Finset.range (k + 1), m u * (Q u (X + ρ - e) + Q u s) := by
    refine (Finset.sum_subset (Finset.range_mono hkU) fun u hu h => ?_).symm
    exact mtail u (Finset.mem_range.1 hu) (by simp only [Finset.mem_range] at h; omega)
  rw [first, second] at eq
  exact eq.symm

/-- `RowPlacement` holds on identical words, with all the lists and coefficients zero.  This shows
that its fields are consistent; it says nothing about the coefficients of two different words. -/
theorem rowPlacement_self [NeZero b] {F : Diagram} {l : ℕ} (hF : IsConnectedSkew F)
    (hl : span F = l) (h1 : 1 ≤ l) (ρ k : ℕ) (X r : ZMod b) :
    RowPlacement 0 (fun _ _ => 0) ρ k X r 0 0 := by
  obtain ⟨h, hreach, z⟩ := Coequal.self_instance hF hl 0
  refine ⟨h.board 0 hreach, h.board 0 hreach, 0, 0, 0, 1, 1, 1, 0, 0, b + k + l + 1, rfl, rfl,
    by omega, by omega, show 0 + l < b + k + l + 1 by omega, by simp [Coequal.board],
    by simp [Coequal.board], rfl, rfl, h1, h1, Nat.zero_le _, Nat.zero_le _, one_pos, h1,
    rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => z _ _, fun _ _ => by rw [z, neg_zero],
    fun _ _ => by rw [z, neg_zero], fun _ _ => (sub_self _).symm, fun _ _ => (sub_self _).symm,
    fun _ _ _ => zero_mul _, fun _ _ _ => zero_mul _⟩

variable {N M n s s' d c φ D D' e : ℕ} {A B : Diagram} {hA : IsConnectedSkew A} {hN : span A = N}
  {hB : IsConnectedSkew B} {hM : span B = M}

/-- **`Slab.SubtractedRows` from placements**: the properties of the coefficients, and a pair of
placements at every residue of the row off the lost arc. -/
theorem subtractedRows_of_placements [NeZero b] {Q : ℕ → ZMod b → HField} {w : Window hA hN s n}
    {w' : Window hB hM s' n}
    (H : ∀ i : Corner n c d φ ⊕ Corner n c d φ, D ∣ famCol b i → ∀ k, 0 < k → k < D →
      ∃ (μ : ℕ) (z : ℕ → HField) (m : ℕ → ZMod b → HField),
        ((c % D : ℕ) : ℤ) - e ≤ μ ∧
        (∀ u ≤ k, z u = famResp w w' i (k - u)) ∧
        (∀ u < b, k < u → z u ≠ 0 → (D' : ℤ) ∣ (famCol b i : ℤ) + k - u) ∧
        (∀ u ≤ k, ∀ s : ZMod b, m u s ≠ 0 → ∃ I J : Fin n, m u s = (wK w - wK w') I J ∧
          J.val + (k - u) = I.val + c ∧
          Slab.Placed φ c D (((s + (k : ZMod b)).val : ℕ) : ZMod D) i I J) ∧
        (∀ s : ZMod b, s + (k : ZMod b) ∉ SkewExistenceAyb.Slab.H b D →
          (∀ j, j + μ ≤ k → s ≠ ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b)) →
          RowPlacement e Q (c % D) k (famCol b i : ZMod b) s z (fun u => m u s))) :
    SubtractedRows e D' Q w w' d c φ D := by
  intro i hi k hk0 hkD
  obtain ⟨μ, z, m, hμ, hz, hzhi, hm, hrow⟩ := H i hi k hk0 hkD
  exact ⟨μ, z, m, hμ, hz, hzhi, hm, fun s h1 h2 => (hrow s h1 h2).row⟩

end SkewExistenceAyb.Placements
