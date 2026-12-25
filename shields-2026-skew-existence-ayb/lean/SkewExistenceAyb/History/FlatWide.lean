/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.FlatTangent
import SkewExistenceAyb.Layers.HolderPaper

/-!
# `subsec:lag-row`: the trivial tangent below `s`, positive excess

`lem:holder-price`(1) at `a = Q`: the whole item has width `H + K`, `K > 0`.  The price strips at
`0`, `Q` and `z₀ = N - H - Q - K` follow from the direct grid of the normalized array, so at
unequal weights `Q ≠ z₀` the substitution from the physical entries to the normalized array is the
identity through order `s`.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Layers
open PowerSeries (coeff constantCoeff)

variable {F G : Diagram} {N : ℕ}

/-- **The trivial tangent below `s`, positive excess.**  `[Q, Q + H + K]` is a whole item,
`m = N - H`, `0 < s ≤ H, K`, the weights `Q` and `m - Q - K` are distinct multiples of `s`, and
`X = substXY Ψ (ent h.xM)` vanishes below the total `m` with direct support on `s ℤ²`.  Then `Ψ`
is the identity through order `s`. -/
theorem flat_of_positive_excess (h : Coequal F G N) {s Q H K m : ℕ} {D : Diagram}
    (I : ItemOf F Q (H + K) D) (Nm : N = m + H) (s0 : 0 < s) (sH : s ≤ H) (sK : s ≤ K)
    (sQ : s ∣ Q) (sm : s ∣ m) (sKd : s ∣ K) (weights : Q ≠ m - Q - K)
    (active : ent h.xM Q (m - Q) ≠ 0) (first : ∀ i < Q, ent h.xM i (m - i) = 0)
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    {X : ℕ → ℕ → HField} (hX : ∀ a b, X a b = substXY Ψ (ent h.xM) a b)
    (below : ∀ a b, a + b < m → X a b = 0)
    (grid : ∀ a b, a + b ≤ N → X a b ≠ 0 → s ∣ a ∧ s ∣ b) :
    ∀ t, 2 ≤ t → t ≤ s → coeff t Ψ = 0 := by
  obtain ⟨V, V1, inv⟩ := exists_subst_inverse h0 h1
  have mH : N - H = m := by omega
  have off : ∀ x i j, s ∣ x → x ≤ m → 0 < i → i < s → j ≤ i → X (x + i) (N - H - x - j) = 0 := by
    intro x i j sx xm i0 is ji
    by_contra nz
    have total : x + i + (N - H - x - j) ≤ N := by
      have := I.lt_span
      rw [h.span_left] at this
      omega
    have := (Nat.dvd_add_right sx).1 (grid _ _ total nz).1
    exact Nat.not_dvd_of_pos_of_lt i0 is this
  have room : Q + (H + K) < N := h.span_left ▸ I.lt_span
  have zdvd : s ∣ N - H - Q - K := by
    rw [show N - H - Q - K = m - Q - K by omega]
    exact Nat.dvd_sub (Nat.dvd_sub sm sQ) sKd
  have res := holder_item1 (b := s) h I (T := V) V1 (by omega) (by omega) sK
    (by rwa [mH]) (fun i iQ => by rw [mH]; exact first i iQ) X
    (fun p q pq => below p q (by omega))
    (fun r _ c _ => physical_of_normalized h h0 inv hX r c)
    (fun i j i0 is ji => off 0 i j (dvd_zero s) (Nat.zero_le _) i0 is ji)
    (fun i j i0 is ji => off Q i j sQ (by omega) i0 is ji)
    (fun i j i0 is ji => off _ i j zdvd (by omega) i0 is ji)
  exact flat_of_inverse h0 V1 inv (res.2.2 (by omega))

end SkewExistenceAyb.History
