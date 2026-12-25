/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.BoundaryCycle
import SkewExistenceAyb.ClosingInternal.BoundaryRow
import SkewExistenceAyb.ClosingInternal.Global
import SkewExistenceAyb.ClosingInternal.TranslatesEnds

/-!
# The steps above the head, joined to the comparisons over all periods

For `c < D` the boundary columns of the difference of two translates, and of its turn, vanish
(`boundary_row`, `boundary_confine_cycle`).  With `CrossingSpan` this gives `RowsVanish` and
`CrossingClosing`, and `endInputs_of_cross` feeds them to the induction over the growth, which
removes the corners.  The inputs left at `c < D` are `BoundaryResidues` and `CrossingSpan`.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset

variable {F G : Diagram} {l b c d D N n p q q' : ℕ} {h : Coequal F G l}
  {hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
  {Q : ℕ → ZMod b → HField} {Γ Γ' : ℤ → ℤ → HField}

/-- The heads near the `N` periods, in window coordinates. -/
def IsHead (b N : ℕ) (z : ℤ) : Prop :=
  (b : ℤ) ∣ z ∧ -(8 * b : ℤ) ≤ z ∧ z < ((N * b : ℕ) : ℤ) + 8 * b

/-- A nonzero response of length `α` on the boundary column of some head, in `Γ` or `Γ'`. -/
def HeadResponse (b c N : ℕ) (Γ Γ' : ℤ → ℤ → HField) (α : ℕ) : Prop :=
  ∃ z, IsHead b N z ∧ (Γ (z + α) (z + c) ≠ 0 ∨ Γ' (z + α) (z + c) ≠ 0)

/-- `eq:shorter-response` at the boundary columns: a nonzero second difference of
`eq:internal-arms` requires two shorter boundary responses, of lengths adding to `k - u`. -/
def BoundaryResidues (b c D N : ℕ) (Γ Γ' : ℤ → ℤ → HField) : Prop :=
  ∀ Δ : ℤ → ℤ → HField, Δ = Γ ∨ Δ = Γ' → ∀ z, IsHead b N z → ∀ k g u : ℕ, 0 < k → k < D →
    u ≤ k → 1 ≤ g → g ≤ D → Δ (z + k + g) (z + g + c + u) ≠ 0 →
    ((g : ZMod b) + (k : ZMod b)).val % D + (-(g : ZMod b) - (u : ZMod b)).val % D = k - u ∧
    (0 < ((g : ZMod b) + (k : ZMod b)).val % D →
      HeadResponse b c N Γ Γ' (((g : ZMod b) + (k : ZMod b)).val % D)) ∧
    (0 < (-(g : ZMod b) - (u : ZMod b)).val % D →
      HeadResponse b c N Γ Γ' ((-(g : ZMod b) - (u : ZMod b)).val % D))

/-- The column `c` of a head spans its other columns on the rows `0 < α < D`: the auxiliary solve
at a crossing, where the homogeneous space is spanned by the initial line and the last-column
response. -/
def CrossingSpan (b c D N : ℕ) (Δ : ℤ → ℤ → HField) : Prop :=
  ∀ z, IsHead b N z → ∀ α β : ℕ, 0 < α → α < D → β < c →
    Δ (z + α) (z + β) ≠ 0 → Δ (z + α) (z + c) ≠ 0

/-- The row equation of one head and offset, from the domains of a long window starting `8 b`
before the collar coordinates. -/
private lemma head_equation [NeZero b] (hQ : SlabLists b d c 0 Q)
    (S : SlabDomains h h hreach hreach b c D ((N + 18) * b) q q' Q)
    (free : ∀ u < b, 0 < u → ((c : ℤ) - (0 : ℕ) + u : ZMod b) = 0 →
      (h.board 0 hreach).arm u (l - c) = -Q u ((c : ZMod b) - (0 : ℕ)))
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    (phase : ((q + 1 : ℕ) : ZMod b) = 0) (phase' : ((q' + 1 : ℕ) : ZMod b) = 0)
    (cb : c < b) (cD : c < D) (Db : D ∣ b) (ltD : D < b)
    (Γ : ℤ → ℤ → HField) (hΓ : ∀ i j, winDiff h h hreach hreach q q' (i + 8 * b) (j + 8 * b)
      = Γ i j)
    {z : ℤ} (hz : IsHead b N z) {k g : ℕ} (g1 : 1 ≤ g) (gD : g ≤ D) (hk : k < D) :
    (∀ u < b, k < u → Γ (z + k - u) (z + c) = 0) ∧
    (∀ u < b, k < u → Γ (z + k + g) (z + g + c + u) = 0) ∧
    0 = firstSum Q (fun u => Γ (z + k - u) (z + c)) (fun u => (k : ZMod b) - u) g
      + ∑ u ∈ range (k + 1), Γ (z + k + g) (z + g + c + u)
          * (Q u ((c : ZMod b) - (0 : ℕ)) + Q u g) := by
  obtain ⟨zb, zlo, zhi⟩ := hz
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have DD : 2 * D ≤ b := by
    obtain ⟨m, hm⟩ := Db
    rcases m with _ | _ | m
    · omega
    · omega
    rw [hm, mul_comm 2 D]
    exact Nat.mul_le_mul_left D (by omega)
  have D0 : 0 < D := by omega
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = z + 8 * b := ⟨(z + 8 * b).toNat, by omega⟩
  have bs : b ∣ s := by
    refine Int.natCast_dvd_natCast.1 ?_
    rw [hs]
    exact dvd_add zb (dvd_mul_left _ _)
  have fits : s + 2 * b ≤ (N + 18) * b := by
    have e1 : (N + 18) * b = N * b + 18 * b := add_mul _ _ _
    omega
  have T := S.shift fits
  have ph : ∀ {m : ℕ}, ((m + 1 : ℕ) : ZMod b) = 0 → ((m + s + 1 : ℕ) : ZMod b) = 0 := by
    intro m hm
    rw [show m + s + 1 = m + 1 + s by omega, Nat.cast_add, hm,
      (ZMod.natCast_eq_zero_iff _ _).2 bs, add_zero]
  have W : ∀ i j : ℤ, winDiff h h hreach hreach (q + s) (q' + s) i j = Γ (z + i) (z + j) := by
    intro i j
    rw [winDiff_shift, hs, ← hΓ]
    congr 1 <;> ring
  have high : ∀ i j : ℤ, (c : ℤ) < j - i → -(2 * b : ℤ) ≤ i → i ≤ 2 * b + c →
      Γ (z + i) (z + j) = 0 := fun i j a a' a'' => by
    rw [← W]
    exact winDiff_high T cb (ph phase) (ph phase') a a' a''
  have zfirst : ∀ u < b, k < u → Γ (z + k - u) (z + c) = 0 := fun u ub ku => by
    have := high ((k : ℤ) - u) c (by omega) (by omega) (by omega)
    rwa [← add_sub_assoc] at this
  have zsecond : ∀ u < b, k < u → Γ (z + k + g) (z + g + c + u) = 0 := fun u ub ku => by
    have := high ((k : ℤ) + g) ((g : ℤ) + c + u) (by omega) (by omega) (by omega)
    rwa [← add_assoc, show z + ((g : ℤ) + c + u) = z + g + c + u by ring] at this
  refine ⟨zfirst, zsecond, ?_⟩
  obtain ⟨-, eq⟩ := boundary_row (k := k) (g := g) hQ T (by omega)
    (fun u ub u0 zu => ⟨free u ub u0 zu, free u ub u0 zu⟩) letters (ph phase) (ph phase') cb cD
    Db ltD D0 (Nat.zero_le _) g1 gD hk
  rw [sum_add_distrib] at eq
  have second : ∑ u ∈ range b, winDiff h h hreach hreach (q + s) (q' + s) ((k : ℤ) + g)
        ((g : ℤ) + c + u) * (Q u ((c : ZMod b) - (0 : ℕ)) + Q u g)
      = ∑ u ∈ range (k + 1), Γ (z + k + g) (z + g + c + u)
          * (Q u ((c : ZMod b) - (0 : ℕ)) + Q u g) := by
    rw [← sum_subset (range_mono (show k + 1 ≤ b by omega))]
    · refine sum_congr rfl fun u _ => ?_
      rw [W, ← add_assoc, show z + ((g : ℤ) + c + u) = z + g + c + u by ring]
    · intro u hu nu
      rw [mem_range] at hu
      rw [mem_range] at nu
      rw [W, ← add_assoc, show z + ((g : ℤ) + c + u) = z + g + c + u by ring,
        zsecond u hu (by omega), zero_mul]
  have first : ∑ u ∈ range b, winDiff h h hreach hreach (q + s) (q' + s) ((k : ℤ) - u) c
        * (Q u ((g : ZMod b) + ((k : ZMod b) - u)) - Q u g)
      = firstSum Q (fun u => Γ (z + k - u) (z + c)) (fun u => (k : ZMod b) - u) g := by
    refine sum_congr rfl fun u _ => ?_
    rw [W, ← add_sub_assoc]
  rwa [first, second] at eq

/-- **The boundary columns of the difference and of its turn vanish.** -/
theorem boundary_columns_vanish [NeZero b] {F' G' : Diagram} {l' : ℕ}
    {h' : Coequal F' G' l'} {hreach' : ∀ i j, i + j + 0 < l' → SkewExistenceAyb.ent h'.xM i j = 0}
    {q₁ q₁' : ℕ} (hQ : SlabLists b d c 0 Q) (hD : SlabStep b d c 0 Q D)
    (S : SlabDomains h h hreach hreach b c D ((N + 18) * b) q q' Q)
    (T : SlabDomains h' h' hreach' hreach' b c D ((N + 18) * b) q₁ q₁' (fun u s => -Q u s))
    (free : ∀ u < b, 0 < u → ((c : ℤ) - (0 : ℕ) + u : ZMod b) = 0 →
      (h.board 0 hreach).arm u (l - c) = -Q u ((c : ZMod b) - (0 : ℕ)))
    (freeT : ∀ u < b, 0 < u → ((c : ℤ) - (0 : ℕ) + u : ZMod b) = 0 →
      (h'.board 0 hreach').arm u (l' - c) = Q u ((c : ZMod b) - (0 : ℕ)))
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    (phase : ((q + 1 : ℕ) : ZMod b) = 0) (phase' : ((q' + 1 : ℕ) : ZMod b) = 0)
    (phaseT : ((q₁ + 1 : ℕ) : ZMod b) = 0) (phaseT' : ((q₁' + 1 : ℕ) : ZMod b) = 0)
    (cb : c < b) (cD : c < D) (ltD : D < b)
    (Γ Γ' : ℤ → ℤ → HField)
    (hΓ : ∀ i j, winDiff h h hreach hreach q q' (i + 8 * b) (j + 8 * b) = Γ i j)
    (hΓ' : ∀ i j, winDiff h' h' hreach' hreach' q₁ q₁' (i + 8 * b) (j + 8 * b) = Γ' i j)
    (res : BoundaryResidues b c D N Γ Γ') :
    ∀ z, IsHead b N z → ∀ α : ℕ, 0 < α → α < D →
      Γ (z + α) (z + c) = 0 ∧ Γ' (z + α) (z + c) = 0 := by
  obtain ⟨-, Db⟩ := hD.dvd hQ.d_dvd
  set resp : {z // IsHead b N z} ⊕ {z // IsHead b N z} → ℕ → HField :=
    Sum.elim (fun z k => Γ (z.1 + k) (z.1 + c)) (fun z k => Γ' (z.1 + k) (z.1 + c)) with hresp
  have member : ∀ α, HeadResponse b c N Γ Γ' α → ∃ y, resp y α ≠ 0 := by
    rintro α ⟨z, hz, ne | ne⟩
    exacts [⟨.inl ⟨z, hz⟩, ne⟩, ⟨.inr ⟨z, hz⟩, ne⟩]
  have E : BoundaryCycle c 0 D Q resp := by
    refine ⟨fun y k k0 kD => ?_⟩
    have one : ∀ (Δ : ℤ → ℤ → HField), Δ = Γ ∨ Δ = Γ' → ∀ z, IsHead b N z →
        (∀ g, 1 ≤ g → g ≤ D → (∀ u < b, k < u → Δ (z + k - u) (z + c) = 0) ∧
          0 = firstSum Q (fun u => Δ (z + k - u) (z + c)) (fun u => (k : ZMod b) - u) g
            + ∑ u ∈ range (k + 1), Δ (z + k + g) (z + g + c + u)
                * (Q u ((c : ZMod b) - (0 : ℕ)) + Q u g)) →
        ∃ (zz : ℕ → HField) (m : ℕ → ℕ → HField),
          (∀ u ≤ k, zz u = Δ (z + (k - u : ℕ)) (z + c)) ∧
          (∀ u < b, k < u → zz u = 0) ∧
          (∀ u ≤ k, ∀ g, 1 ≤ g → g ≤ D → m u g ≠ 0 →
            ((g : ZMod b) + (k : ZMod b)).val % D + (-(g : ZMod b) - (u : ZMod b)).val % D
              = k - u ∧
            (0 < ((g : ZMod b) + (k : ZMod b)).val % D →
              ∃ i', resp i' (((g : ZMod b) + (k : ZMod b)).val % D) ≠ 0) ∧
            (0 < (-(g : ZMod b) - (u : ZMod b)).val % D →
              ∃ i', resp i' ((-(g : ZMod b) - (u : ZMod b)).val % D) ≠ 0)) ∧
          (∀ g, 1 ≤ g → g ≤ D → (g : ZMod b) + (k : ZMod b) ∉ H b D →
            0 = firstSum Q zz (fun u => (k : ZMod b) - u) g
              + ∑ u ∈ range (k + 1), m u g * (Q u ((c : ZMod b) - (0 : ℕ)) + Q u g)) := by
      intro Δ which z hz eqs
      refine ⟨fun u => Δ (z + k - u) (z + c), fun u g => Δ (z + k + g) (z + g + c + u),
        fun u uk => ?_, (eqs 1 le_rfl (by omega)).1, fun u uk g g1 gD ne => ?_,
        fun g g1 gD _ => (eqs g g1 gD).2⟩
      · change Δ (z + k - u) (z + c) = _
        rw [Nat.cast_sub uk, add_sub_assoc]
      obtain ⟨a, a', a''⟩ := res Δ which z hz k g u k0 kD uk g1 gD ne
      exact ⟨a, fun q => member _ (a' q), fun q => member _ (a'' q)⟩
    rcases y with ⟨z, hz⟩ | ⟨z, hz⟩
    · refine one Γ (Or.inl rfl) z hz fun g g1 gD => ?_
      obtain ⟨a, -, a'⟩ := head_equation hQ S free letters phase phase' cb cD Db ltD Γ hΓ hz
        g1 gD kD
      exact ⟨a, a'⟩
    · refine one Γ' (Or.inr rfl) z hz fun g g1 gD => ?_
      obtain ⟨a, -, a'⟩ := head_equation hQ.neg T
        (fun u ub u0 zu => (freeT u ub u0 zu).trans (neg_neg _).symm)
        (fun v vb z0 t ht => by rw [dh_neg, letters v vb z0 t ht, neg_zero])
        phaseT phaseT' cb cD Db ltD Γ' hΓ' hz g1 gD kD
      refine ⟨a, ?_⟩
      have n1 : firstSum (fun u s => -Q u s) (fun u => Γ' (z + k - u) (z + c))
            (fun u => (k : ZMod b) - u) g
          = -firstSum Q (fun u => Γ' (z + k - u) (z + c)) (fun u => (k : ZMod b) - u) g := by
        unfold firstSum
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun u _ => by ring
      have n2 : ∑ u ∈ range (k + 1), Γ' (z + k + g) (z + g + c + u)
            * (-Q u ((c : ZMod b) - (0 : ℕ)) + -Q u g)
          = -∑ u ∈ range (k + 1), Γ' (z + k + g) (z + g + c + u)
            * (Q u ((c : ZMod b) - (0 : ℕ)) + Q u g) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun u _ => by ring
      rw [n1, n2, ← neg_add, eq_comm, neg_eq_zero] at a'
      exact a'.symm
  intro z hz α α0 αD
  have V := boundary_confine_cycle hQ hD E
  exact ⟨V (.inl ⟨z, hz⟩) α α0 αD, V (.inr ⟨z, hz⟩) α α0 αD⟩

/-- `RowsVanish` from the vanishing of the boundary columns and `CrossingSpan`. -/
theorem rowsVanish_of_span {Δ : ℤ → ℤ → HField} (hb : 0 < b) (cD : c < D)
    (column : ∀ z, IsHead b N z → ∀ α : ℕ, 0 < α → α < D → Δ (z + α) (z + c) = 0)
    (span : CrossingSpan b c D N Δ) : RowsVanish (Near b N) b c Δ D := by
  intro i j ni i0 iD lo hi
  have bZ : (0 : ℤ) < b := by exact_mod_cast hb
  have dm := Int.emod_add_mul_ediv i b
  have hz : IsHead b N (i - i % b) := by
    have h8 : (-8 : ℤ) ≤ i / b := (Int.le_ediv_iff_mul_le bZ).2 (by have := ni.1; omega)
    have := mul_le_mul_of_nonneg_left h8 bZ.le
    refine ⟨⟨i / b, by omega⟩, by omega, ?_⟩
    have := ni.2
    omega
  rw [Nat.mod_eq_of_lt cD] at hi
  obtain ⟨α, hα⟩ : ∃ α : ℕ, (α : ℤ) = i % b := ⟨(i % b).toNat, by omega⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, (β : ℤ) = j - (i - i % b) := ⟨(j - (i - i % b)).toNat, by omega⟩
  have col := column _ hz α (by omega) (by omega)
  rw [show i - i % b + (α : ℤ) = i by omega] at col
  have βc : β ≤ c := by omega
  rcases βc.lt_or_eq with lt | eq
  · by_contra ne
    refine span _ hz α β (by omega) (by omega) lt ?_ ?_
    · rwa [show i - i % b + (α : ℤ) = i by omega, show i - i % b + (β : ℤ) = j by omega]
    · rw [show i - i % b + (α : ℤ) = i by omega]
      exact col
  · rw [show j = i - i % b + c by omega]
    exact col

/-- `CrossingClosing` at `c < D` from the vanishing of the boundary columns, continued past the
head width. -/
theorem crossingClosing_of_column {Δ : ℤ → ℤ → HField} (cD : c < D) (ltD : D < b)
    (column : ∀ z, IsHead b N z → ∀ α : ℕ, 0 < α → α < D → Δ (z + α) (z + c) = 0) :
    CrossingClosing (Near b N) b c Δ D := by
  intro i j ni bj pos lt
  rw [Nat.mod_eq_of_lt cD] at lt
  have hz : IsHead b N (j - c) := by
    have bz : (b : ℤ) ∣ j - c := by
      have := dvd_neg.2 bj
      rwa [neg_sub] at this
    obtain ⟨t, ht⟩ := bz
    have bZ : (0 : ℤ) < b := by
      have : 0 < b := by omega
      exact_mod_cast this
    have low : (-9 : ℤ) < t := by
      by_contra c'
      have := mul_le_mul_of_nonneg_left (show t ≤ -9 by omega) bZ.le
      have := ni.1
      omega
    have := mul_le_mul_of_nonneg_left (show (-8 : ℤ) ≤ t by omega) bZ.le
    refine ⟨⟨t, ht⟩, by omega, ?_⟩
    have := ni.2
    omega
  obtain ⟨α, hα⟩ : ∃ α : ℕ, (α : ℤ) = i - (j - c) := ⟨(i - (j - c)).toNat, by omega⟩
  have := column _ hz α (by omega) (by omega)
  rwa [show j - c + (α : ℤ) = i by omega, sub_add_cancel] at this

/-- The inputs of a step `c < D`, for the windows `p` and `p + n b`. -/
structure CrossStep (h : Coequal F G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (b c D N n p : ℕ) [NeZero b] (Q : ℕ → ZMod b → HField) : Prop where
  low : 8 * b ≤ l - (p + n * b + (c + N * b + 1) + 1)
  /-- The domains of a long window starting `8 b` before each window. -/
  base : SlabDomains h h hreach hreach b c D ((N + 18) * b) (p - 8 * b) (p + n * b - 8 * b) Q
  baseT : SlabDomains h.rot h.rot (reach_rot hreach) (reach_rot hreach) b c D ((N + 18) * b)
    (l - (p + (c + N * b + 1) + 1) - 8 * b) (l - (p + n * b + (c + N * b + 1) + 1) - 8 * b)
    (fun u s => -Q u s)
  residues : BoundaryResidues b c D N (winDiff h h hreach hreach p (p + n * b))
    (turned (c + N * b) (winDiff h h hreach hreach p (p + n * b)))
  span : CrossingSpan b c D N (winDiff h h hreach hreach p (p + n * b))
  spanT : CrossingSpan b c D N (turned (c + N * b) (winDiff h h hreach hreach p (p + n * b)))

/-- The inputs for two translates, with `BoundaryResidues` and `CrossingSpan` in place of the
rows and the closing column at the steps `c < D`. -/
structure TranslateCrossInputs (h : Coequal F G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (b c d N n p : ℕ) [NeZero b] (Q : ℕ → ZMod b → HField) : Prop where
  lists : SlabLists b d c 0 Q
  cb : c < b
  growth : SlabStep b d c 0 Q b
  letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0
  phase : ((p + 1 : ℕ) : ZMod b) = 0
  /-- `eq:nested-intervals`. -/
  nested : NestedUpper h b c d (atPos Q)
  low : 8 * b ≤ p
  room : p + N * b + 10 * b + c + n * b < l
  ends : ∀ i j : ℤ, Near b N i → -(b : ℤ) ≤ j - i →
    winDiff h h hreach hreach p (p + n * b) i j ≠ 0 → 0 ≤ i ∧ i < (N * b : ℕ)
  short : ∀ i j : ℤ, Near b N i → Inner b c i j → j - i ≤ (c % d : ℕ) →
    winDiff h h hreach hreach p (p + n * b) i j ≠ 0 → (d : ℤ) ∣ i ∧ (d : ℤ) ∣ c - j
  steps : ∀ D D', SlabStep b d c 0 Q D → IsSucc c 0 Q D D' → D < b →
    PGrid (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D →
    SlabDomains h h hreach hreach b c (D + (c - c % D)) ((N + 4) * b) p (p + n * b) Q ∧
    SlabDomains h.rot h.rot (reach_rot hreach) (reach_rot hreach) b c (D + (c - c % D))
      ((N + 4) * b) (l - (p + (c + N * b + 1) + 1)) (l - (p + n * b + (c + N * b + 1) + 1))
      (fun u s => -Q u s) ∧
    (∀ u < b, 0 < u → ((c : ℤ) - (0 : ℕ) + u : ZMod b) = 0 →
      (h.board 0 hreach).arm u (l - c) = -Q u ((c : ZMod b) - (0 : ℕ))) ∧
    (∀ u < b, 0 < u → ((c : ℤ) - (0 : ℕ) + u : ZMod b) = 0 →
      (h.rot.board 0 (reach_rot hreach)).arm u (l - c) = Q u ((c : ZMod b) - (0 : ℕ))) ∧
    (D ≤ c →
      (HeadsAgainstInitial h.left h.span_left b c D N p ∧
        HeadsAgainstInitial h.left h.span_left b c D N (p + n * b) ∧
        HeadsAgainstInitial h.rot.left h.rot.span_left b c D N (l - (p + (c + N * b + 1) + 1)) ∧
        HeadsAgainstInitial h.rot.left h.rot.span_left b c D N
          (l - (p + n * b + (c + N * b + 1) + 1))) ∧
      CrossingClosing (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D ∧
      CrossingClosing (Near b N) b c (turned (c + N * b)
        (winDiff h h hreach hreach p (p + n * b))) D) ∧
    (c < D → CrossStep h hreach b c D N n p Q)

/-- **The inputs with `BoundaryResidues` and `CrossingSpan` give the inputs over all periods.** -/
theorem endInputs_of_cross [NeZero b] (I : TranslateCrossInputs h hreach b c d N n p Q) :
    TranslateEndInputs h hreach b c d N n p Q := by
  obtain ⟨hQ, cb, growth, letters, phase, nested, low, room, ends, short, steps⟩ := I
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  refine ⟨hQ, cb, growth, letters, phase, nested, low, room, ends, short,
    fun D D' hD hs ltD grid => ?_⟩
  obtain ⟨S, T, free, freeT, small, big⟩ := steps D D' hD hs ltD grid
  have cross : c < D →
      (RowsVanish (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D ∧
        RowsVanish (Near b N) b c (turned (c + N * b)
          (winDiff h h hreach hreach p (p + n * b))) D) ∧
      CrossingClosing (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D ∧
      CrossingClosing (Near b N) b c (turned (c + N * b)
        (winDiff h h hreach hreach p (p + n * b))) D := by
    intro cD
    obtain ⟨lowT, base, baseT, res, sp, spT⟩ := big cD
    have phase' : ((p + n * b + 1 : ℕ) : ZMod b) = 0 := by
      rw [show p + n * b + 1 = p + 1 + n * b by omega, Nat.cast_add, phase, zero_add,
        Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have back : ∀ m : ℕ, ((m + 1 : ℕ) : ZMod b) = 0 → 8 * b ≤ m →
        ((m - 8 * b + 1 : ℕ) : ZMod b) = 0 := by
      intro m hm le
      have e : m - 8 * b + 1 + 8 * b = m + 1 := by omega
      have := congrArg (Nat.cast : ℕ → ZMod b) e
      rwa [Nat.cast_add, hm, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at this
    have phaseT : ∀ s : ℕ, ((s + 1 : ℕ) : ZMod b) = 0 → s + (c + N * b) + 2 ≤ l →
        ((l - (s + (c + N * b + 1) + 1) + 1 : ℕ) : ZMod b) = 0 := by
      intro s hs' le
      have hl : (l : ZMod b) = c := by
        obtain ⟨m, hm⟩ := S.cuts.form
        rw [hm]
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      have e1 : l - (s + (c + N * b + 1) + 1) + 1 + (s + 1) + (c + N * b) = l := by omega
      generalize l - (s + (c + N * b + 1) + 1) + 1 = m at e1 ⊢
      generalize s + 1 = t at hs' e1
      have := congrArg (Nat.cast : ℕ → ZMod b) e1
      rw [Nat.cast_add, Nat.cast_add, hs', add_zero, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, mul_zero, add_zero, hl] at this
      linear_combination this
    have collar : ∀ {E E' : Diagram} {m : ℕ} (g : Coequal E E' m)
        (hg : ∀ i j, i + j + 0 < m → SkewExistenceAyb.ent g.xM i j = 0) (a a' : ℕ),
        8 * b ≤ a → 8 * b ≤ a' → ∀ i j : ℤ,
        winDiff g g hg hg (a - 8 * b) (a' - 8 * b) (i + 8 * b) (j + 8 * b)
          = winDiff g g hg hg a a' i j := by
      intro E E' m g hg a a' la la' i j
      have := winDiff_shift (h := g) (h' := g) (hreach := hg) (hreach' := hg)
        (p := a - 8 * b) (p' := a' - 8 * b) (8 * b) i j
      rw [show a - 8 * b + 8 * b = a by omega, show a' - 8 * b + 8 * b = a' by omega,
        Nat.cast_mul] at this
      exact this.symm
    have turn : winDiff h.rot h.rot (reach_rot hreach) (reach_rot hreach)
        (l - (p + (c + N * b + 1) + 1)) (l - (p + n * b + (c + N * b + 1) + 1)) (e := 0)
        = turned (c + N * b) (winDiff h h hreach hreach p (p + n * b)) :=
      winDiff_rot (by omega) (by omega)
    have V := boundary_columns_vanish (N := N) hQ hD base baseT free freeT letters
      (back p phase low) (back _ phase' (by omega))
      (back _ (phaseT p phase (by omega)) (by omega))
      (back _ (phaseT _ phase' (by omega)) (by omega)) cb cD ltD
      (winDiff h h hreach hreach p (p + n * b))
      (turned (c + N * b) (winDiff h h hreach hreach p (p + n * b)))
      (collar h hreach p (p + n * b) low (by omega))
      (fun i j => by
        rw [collar h.rot (reach_rot hreach) _ _ (by omega) (by omega), turn]) res
    refine ⟨⟨rowsVanish_of_span hb cD (fun z hz α a a' => (V z hz α a a').1) sp,
      rowsVanish_of_span hb cD (fun z hz α a a' => (V z hz α a a').2) spT⟩,
      crossingClosing_of_column cD ltD (fun z hz α a a' => (V z hz α a a').1),
      crossingClosing_of_column cD ltD (fun z hz α a a' => (V z hz α a a').2)⟩
  refine ⟨S, T, free, freeT, fun Dc => (small Dc).1, fun cD => (cross cD).1, ?_⟩
  by_cases Dc : D ≤ c
  · exact (small Dc).2
  · exact (cross (by omega)).2

/-- **The internal comparisons of two translates**, from `TranslateCrossInputs`. -/
theorem internal_vanish_cross [NeZero b] (I : TranslateCrossInputs h hreach b c d N n p Q)
    {i j : ℤ} (nr : Near b N i) (hij : Inner b c i j) :
    winDiff h h hreach hreach p (p + n * b) i j = 0 :=
  internal_vanish_translates_ends (endInputs_of_cross I) nr hij

end SkewExistenceAyb.ClosingInternal
