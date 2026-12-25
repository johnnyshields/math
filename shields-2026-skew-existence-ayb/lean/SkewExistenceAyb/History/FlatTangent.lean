/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.FirstRows
import SkewExistenceAyb.Layers.HolderLemma
import SkewExistenceAyb.Layers.NoDropRows
import SkewExistenceAyb.Reach.PrincipalSquare

/-!
# `subsec:lag-row`: the trivial tangent below `s`, at exact width

`lem:holder-price`(2) at `a = Q`, cutoff `s`.  Both price strips follow from the direct grid of
the normalized array, and the four initial inputs miss `h_H` by the cuts before the lag, which is
`s` on both headings.  Hence the substitution from the physical entries to the normalized array is
the identity through order `s`.
-/

namespace SkewExistenceAyb.History

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Induction SkewExistenceAyb.Boxes SkewExistenceAyb.Layers
open PowerSeries (coeff constantCoeff)

variable {F G : Diagram} {N : ℕ}

/-- The half turn negates `X`. -/
private theorem ent_halfTurn (h : Coequal F G N) (i j : ℕ) :
    ent (halfTurn h).xM i j = -ent h.xM i j := by
  have T : (halfTurn h).xM = h.xMᵀ := by
    change cM (halfTurn h).right (halfTurn h).span_right
        - cM (halfTurn h).left (halfTurn h).span_left = _
    rw [cM_rotate h.right h.span_right, cM_rotate h.left h.span_left, Coequal.xM,
      transpose_sub]
  have e : ent (halfTurn h).xM i j = ent h.xM j i := by
    rw [T]
    unfold ent
    by_cases c : i < N + 1 ∧ j < N + 1
    · rw [dite_eq_left c, dite_eq_left c.symm, transpose_apply]
    · rw [dite_eq_right c, dite_eq_right fun d => c d.symm]
  rw [e, h.ent_skew]

/-- The cuts before the lag. -/
private theorem cuts_before_lag (h : Coequal F G N) {s : ℕ}
    (low : ∀ i < s, uA h.left i = uA h.right i) (ne : uA h.left s ≠ uA h.right s) :
    heightB F (s - 1) = 1 ∧ heightB G (s - 1) = 1 := by
  have nt : ¬IsTranslate F G := fun tr => ne (by
    rw [uA_congr h.left h.right (h.span_left.trans h.span_right.symm)
      fun k hk => words_of_isTranslate h.left tr hk])
  obtain ⟨l, l1, -, cut, words, ag, c, -, d, -⟩ :=
    first_difference cutWindow h.left h.right h.span_left h.span_right nt
  have ls : l = s := by
    have d' : uA h.right l ≠ uA h.left l := fun e => d (by
      rw [e, sub_self]; exact (dhHom c).map_zero)
    rcases lt_trichotomy l s with o | o | o
    · exact absurd (low l o).symm d'
    · exact o
    · exact absurd (ag s o).symm ne.symm
  subst ls
  refine ⟨cut.2, ?_⟩
  have e : heightB G (l - 1) = heightB F (l - 1) := by
    unfold heightB wordHeight
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [(words j (by omega)).1, (words j (by omega)).2]
  rw [e]
  exact cut.2

/-- The half turn has the same lag. -/
private theorem lag_halfTurn (h : Coequal F G N) {s : ℕ}
    (low : ∀ i < s, uA h.left i = uA h.right i) (ne : uA h.left s ≠ uA h.right s) :
    (∀ i < s, uA (halfTurn h).left i = uA (halfTurn h).right i) ∧
      uA (halfTurn h).left s ≠ uA (halfTurn h).right s := by
  have nt : ¬IsTranslate F G := fun tr => ne (by
    rw [uA_congr h.left h.right (h.span_left.trans h.span_right.symm)
      fun k hk => words_of_isTranslate h.left tr hk])
  obtain ⟨D, -, -, low₁, ne₁, rows₁, j₁, jN₁, nz₁⟩ := h.exists_pivot_row cutWindow nt
  have Ds : D = s := by
    rcases lt_trichotomy D s with o | o | o
    · exact absurd (low D o) ne₁
    · exact o
    · exact absurd (low₁ s o) ne
  subst Ds
  have nt' : ¬IsTranslate (rotate F) (rotate G) := by
    intro tr
    have w : uA (halfTurn h).left = uA (halfTurn h).right := by
      funext k
      rw [uA_congr (halfTurn h).left (halfTurn h).right
        ((halfTurn h).span_left.trans (halfTurn h).span_right.symm)
        fun k hk => words_of_isTranslate (halfTurn h).left tr hk]
    have z : (halfTurn h).xM = 0 := by
      have c : cM (halfTurn h).right (halfTurn h).span_right
          = cM (halfTurn h).left (halfTurn h).span_left :=
        SkewExistenceAyb.FullDiagonal.cM_congr _ _ _ _ fun k hk =>
          words_of_isTranslate (halfTurn h).left tr
            (by rw [(halfTurn h).span_left]; exact hk)
      change cM (halfTurn h).right _ - cM (halfTurn h).left _ = 0
      rw [c, sub_self]
    have e := ent_halfTurn h D j₁
    rw [z] at e
    have : ent (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) D j₁ = 0 := by
      unfold ent
      split_ifs <;> rfl
    rw [this] at e
    exact nz₁ (neg_eq_zero.1 e.symm)
  obtain ⟨E, -, -, low₂, ne₂, rows₂, j₂, jN₂, nz₂⟩ :=
    (halfTurn h).exists_pivot_row cutWindow nt'
  have ED : E = D := by
    rcases lt_trichotomy E D with o | o | o
    · refine absurd ?_ nz₂
      rw [ent_halfTurn h, rows₁ E o j₂ (by omega), neg_zero]
    · exact o
    · refine absurd ?_ nz₁
      have := rows₂ D o j₁ (by omega)
      rwa [ent_halfTurn h, neg_eq_zero] at this
  subst ED
  exact ⟨low₂, ne₂⟩

/-- The inverse substitution `z V`: the physical entries from the normalized ones. -/
theorem physical_of_normalized (h : Coequal F G N) {Ψ V : PowerSeries HField}
    (h0 : constantCoeff Ψ = 0) (inv : Ψ.subst (PowerSeries.X * V) = PowerSeries.X)
    {X : ℕ → ℕ → HField} (hX : ∀ a b, X a b = substXY Ψ (ent h.xM) a b) (a b : ℕ) :
    ent h.xM a b = SkewExistenceAyb.Slab.subst V X a b := by
  have χ0 : constantCoeff (PowerSeries.X * V) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have e : X = substXY Ψ (ent h.xM) := funext fun i => funext fun j => hX i j
  have bridge : SkewExistenceAyb.Slab.subst V X a b = substXY (PowerSeries.X * V) X a b := by
    unfold SkewExistenceAyb.Slab.subst substXY powC
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  rw [bridge, e, substXY_comp χ0 h0, inv, Layers.substXY_X]

/-- A substitution whose inverse `z V` is trivial below `s` is itself the identity through `s`. -/
theorem flat_of_inverse {Ψ V : PowerSeries HField} (h0 : constantCoeff Ψ = 0)
    (V1 : constantCoeff V = 1) (inv : Ψ.subst (PowerSeries.X * V) = PowerSeries.X) {s : ℕ}
    (trivial : ∀ k, 0 < k → k < s → coeff k V = 0) :
    ∀ t, 2 ≤ t → t ≤ s → coeff t Ψ = 0 := by
  have χ0 : constantCoeff (PowerSeries.X * V) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have χ1 : coeff 1 (PowerSeries.X * V) = 1 := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, V1]
  have flat : ∀ t, 2 ≤ t → t ≤ s → coeff t (PowerSeries.X * V) = 0 := by
    intro t t2 ts
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [PowerSeries.coeff_succ_X_mul]
    exact trivial k (by omega) (by omega)
  intro t t2 ts
  have e := Layers.powC_subst (χ := Ψ) χ0 t 1
  rw [inv] at e
  have lhs : powC (PowerSeries.X : PowerSeries HField) t 1 = 0 := by
    rw [Layers.powC_X, ite_eq_right (by omega)]
  rw [lhs, sum_range_succ, sum_eq_zero, zero_add, powC_self χ0 χ1, one_mul] at e
  · rw [powC, pow_one] at e
    exact e.symm
  intro p hp
  have pt := mem_range.1 hp
  rcases Nat.eq_zero_or_pos p with p0 | p0
  · have : powC Ψ p 1 = 0 := powC_of_lt h0 (by omega)
    rw [this, mul_zero]
  · rw [powC_eq_zero_of_flat χ0 χ1 flat pt (by omega), zero_mul]

/-- **The trivial tangent below `s`, exact width.**  `[Q, Q + H]` is the holder of the whole item,
`m = N - H`, `2 Q < m` (unequal weights), `s ≤ H`, the lag is `s`, and the normalized array
`X = substXY Ψ (ent h.xM)` vanishes below the total `m` and has its direct support on `s ℤ²`.
Then `Ψ` is the identity through order `s`. -/
theorem flat_of_exact_width (h : Coequal F G N) {s Q H m : ℕ} {D : Diagram}
    (I : ItemOf F Q H D) (Nm : N = m + H) (Q0 : 0 < Q) (weights : 2 * Q < m) (s0 : 0 < s)
    (sH : s ≤ H) (sQ : s ∣ Q) (sm : s ∣ m)
    (exact_width : ∀ b e, h.Covers Q H b e → b = Q ∧ e = Q + H)
    (active : ent h.xM Q (m - Q) ≠ 0)
    (lagLow : ∀ i < s, uA h.left i = uA h.right i) (ne : uA h.left s ≠ uA h.right s)
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    {X : ℕ → ℕ → HField} (hX : ∀ a b, X a b = substXY Ψ (ent h.xM) a b)
    (below : ∀ a b, a + b < m → X a b = 0)
    (grid : ∀ a b, a + b ≤ N → X a b ≠ 0 → s ∣ a ∧ s ∣ b) :
    ∀ t, 2 ≤ t → t ≤ s → coeff t Ψ = 0 := by
  obtain ⟨V, V1, inv⟩ := exists_subst_inverse h0 h1
  have phys := physical_of_normalized h h0 inv hX
  have off : ∀ x i, s ∣ x → 0 < i → i < s → ∀ q, x + i + q ≤ N → X (x + i) q = 0 := by
    intro x i sx i0 is q hq
    by_contra nz
    have := (Nat.dvd_add_right sx).1 (grid _ _ hq nz).1
    exact Nat.not_dvd_of_pos_of_lt i0 is this
  have mH : N - H = m := by omega
  have zdvd : s ∣ N - Q - H := by
    rw [show N - Q - H = m - Q by omega]
    exact Nat.dvd_sub sm sQ
  have strips₁ : Strips Q H s V h := by
    refine ⟨X, fun p q pq => below p q (by omega), fun i i0 is => ?_, fun i j ji is => ?_,
      fun i _ c _ => ?_⟩
    · exact off Q i sQ i0 is _ (by omega)
    · exact off Q i sQ (by omega) is _ (by omega)
    · exact phys _ _
  have strips₂ : Strips (N - Q - H) H s V (halfTurn h) := by
    refine ⟨fun a b => -X a b, fun p q pq => show -X p q = 0 by rw [below p q (by omega), neg_zero],
      fun i i0 is => ?_, fun i j ji is => ?_, fun i _ c _ => ?_⟩
    · change -X _ _ = 0
      rw [off _ i zdvd i0 is _ (by omega), neg_zero]
    · change -X _ _ = 0
      rw [off _ i zdvd (by omega) is _ (by omega), neg_zero]
    · rw [ent_halfTurn h, phys]
      unfold SkewExistenceAyb.Slab.subst
      simp only [neg_mul, sum_neg_distrib]
  -- the inputs miss `h_H`
  have H0 : 0 < H := by omega
  set lH : ℕ+ := ⟨H, H0⟩ with hlH
  have miss : ∀ (A : Diagram) (hA : IsConnectedSkew A), span A = N → heightB A (s - 1) = 1 →
      ∀ k < s, dh lH (uA hA k) = 0 := fun A hA sA cut k ks =>
    inputs_miss_of_cut hA (by omega : s - 1 < span A) cut lH (by change s - 1 < H; omega) k
      (by omega)
  have c₁ := cuts_before_lag h lagLow ne
  obtain ⟨low₂, ne₂⟩ := lag_halfTurn h lagLow ne
  have c₂ := cuts_before_lag (halfTurn h) low₂ ne₂
  have act : ent h.xM Q (N - (Q + H)) ≠ 0 := by
    rwa [show N - (Q + H) = m - Q by omega]
  have trivial := holder_price_miss h I (T := V) V1 Q0 (by omega) sH exact_width act strips₁
    strips₂ lH rfl fun k ks =>
      ⟨miss _ h.left h.span_left c₁.1 k ks, miss _ h.right h.span_right c₁.2 k ks,
        miss _ (halfTurn h).left (halfTurn h).span_left c₂.1 k ks,
        miss _ (halfTurn h).right (halfTurn h).span_right c₂.2 k ks⟩
  exact flat_of_inverse h0 V1 inv fun k k0 ks => (trivial k k0 ks).1

/-- **The private charges vanish at exact width.**  `private_charges_vanish_of_lag` with the
tangent hypothesis discharged by `flat_of_exact_width`. -/
theorem private_charges_vanish_of_exact_width {h : Coequal F G N} {m n : ℕ}
    {X Y : ℕ → ℕ → HField} (A : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g β Q H : ℕ} [NeZero s] (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ) (βg : β < g)
    (NR : N = R * s + γ) (nN : n + e = N)
    {D : Diagram} (I : ItemOf F Q H D) (Nm : N = m + H) (Q0 : 0 < Q) (weights : 2 * Q < m)
    (sH : s ≤ H) (sQ : s ∣ Q) (sm : s ∣ m)
    (exact_width : ∀ b e, h.Covers Q H b e → b = Q ∧ e = Q + H)
    (active : ent h.xM Q (m - Q) ≠ 0)
    (lagLow : ∀ i < s, uA h.left i = uA h.right i) (ne : uA h.left s ≠ uA h.right s)
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    (hX : ∀ a b, X a b = substXY Ψ (ent h.xM) a b)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (input : X s ((R - 1) * s) ≠ 0) (last : ∀ b < (R - 1) * s, X s b = 0)
    (counted : ∀ i, γ < i → i < κ → X (s + i) ((R - 1) * s) = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField) (period : ∀ j < β, ∀ x, f j (x + g) = f j x)
    (cycle : ∀ j ≤ κ + β, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    {I₀ x : ℕ} (priv : ¬s ∣ I₀) (IN : I₀ ≤ N) (xN : x ≤ N)
    (third : R * s + n + (κ + β) ≤ I₀ + x + N) (total : I₀ + x ≤ R * s + n + (κ + β)) :
    charge X Y n R s γ (κ + β) I₀ x = 0 :=
  private_charges_vanish_of_lag A large γs es gs gκ sum_le γκ βg NR nN lagLow ne h0 h1
    (flat_of_exact_width h I Nm Q0 weights (by omega) sH sQ sm exact_width active lagLow ne h0 h1
      hX A.X_below (NR ▸ grid))
    hX grid input last counted low f period cycle priv IN xN third total

end SkewExistenceAyb.History
