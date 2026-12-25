/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.CenterAux
import SkewExistenceAyb.Placements.TwoOffsetsStatement

/-!
# The lists of the auxiliary word of `lem:center-reading` as matrix entries

The lists of `lem:center-reading` are entries `[Y]_{i,i+η-u}` of the opposed reading
`Y = h.turn.xM`.

* The paired products `U U^*` of the auxiliary and of the original words agree below the pitch `f`
  of the marked inner.
* Under the raw upper bound an entry of grade `u` is a combination of row derivatives of grades at
  most `u` with the coefficients of `1/(U U^*)` of degree at most `u`; hence the entries of grade
  `u < f` of the auxiliary are those of the original words.
* The lists of the original rows `0 < i < f + b` give the lists of the auxiliary on all positive
  exponent pairs off the omitted ones: by the period motion, and, at multiples of `f` and on the
  last head, by the skew placement `prop:polarization` with the reflection of the lists.
-/

namespace SkewExistenceAyb.Clocks.CenterLists

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Ribbon SkewExistenceAyb.Clocks.StripRows
  SkewExistenceAyb.Clocks.CenterAux SkewExistenceAyb.CellsSec SkewExistenceAyb.Placements
open PowerSeries (coeff)

variable {ω : MarkedInner} {f : ℕ}

/-! ## The paired products -/

/-- **The composites through one mark have one input below the pitch**: `U_(ω∘T)` and `U_(ω∘S)`
agree there. -/
theorem uA_low (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) {T S : Diagram}
    (hT : IsConnectedSkew T) (hS : IsConnectedSkew S) {k : ℕ} (hk : k < f) :
    uA (hω.isConnectedSkew_compose hT) k = uA (hω.isConnectedSkew_compose hS) k := by
  have f0 : 0 < f := by omega
  obtain ⟨s, t, hph⟩ := exists_phases hω
  obtain ⟨R, hR⟩ := exists_rowWords (n := span T + span S + 1) (by omega)
  have key : ∀ {A : Diagram} (hA : IsConnectedSkew A), span A < span T + span S + 1 →
      uA (hω.isConnectedSkew_compose hA) k = coeff k (diagU (ω.compose R)) := by
    intro A hA AN
    obtain ⟨l, O⟩ := exists_outerStrip hω hp hf hph hR hA rfl AN
    have pos : f ≤ span A * f := Nat.le_mul_of_pos_left f (SkewRestorationClock.Words.span_pos hA)
    have le : k ≤ span (ω.compose A) := by
      rw [span_compose_nat hω hp hA]; omega
    rw [SkewExistenceAyb.Grids.uA_eq_coeff_diagU _ le, O.agree k (by omega),
      PowerSeries.coeff_mul, sum_eq_single (k, 0)]
    · have : coeff 0 (gridExpand f l) = 1 := by
        rw [gridExpand_eq_expand f0.ne' l, PowerSeries.coeff_expand, ite_eq_left (dvd_zero f),
          Nat.zero_div, O.l0]
      rw [this, mul_one]
    · intro x hx ne
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      have x2 : x.2 ≠ 0 := fun c => ne (Prod.ext (by simp only; omega) c)
      have : coeff x.2 (gridExpand f l) = 0 := by
        rw [gridExpand_eq_expand f0.ne' l, PowerSeries.coeff_expand, ite_eq_right]
        intro d
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero x2) d
        omega
      rw [this, mul_zero]
    · exact fun h => absurd (by rw [HasAntidiagonal.mem_antidiagonal]; rfl) h
  rw [key hT (by omega), key hS (by omega)]

/-- **The paired products agree below the pitch**, and so do their inverses. -/
theorem winv_low (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) {T S S' : Diagram}
    (hT : IsConnectedSkew T) (hS : IsConnectedSkew S) {N N₀ : ℕ}
    (h : Coequal (ω.compose T) (ω.compose (SkewGluing.rotate T)) N)
    (h₀ : Coequal (ω.compose S) (ω.compose (SkewGluing.rotate S')) N₀) {k : ℕ} (hk : k < f) :
    coeff k (wS h.turn.left)⁻¹ = coeff k (wS h₀.turn.left)⁻¹ := by
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = f := by rw [MarkedInner.period_rotate]; exact hp
  -- the turn of a composite is the composite of the turns
  have turn : ∀ {A : Diagram} (hA : IsConnectedSkew A) (hX : IsConnectedSkew (ω.compose A))
      (n : ℕ), uA (isConnectedSkew_rotate hX) n
        = uA (hω'.isConnectedSkew_compose (isConnectedSkew_rotate hA)) n := by
    intro A hA hX n
    exact congrFun (Induction.uA_congr _ _ (MarkedInner.rotate_compose hA.2.1 ω).symm) n
  have agree : ∀ n ≤ k, coeff n (wS h.turn.left) = coeff n (wS h₀.turn.left) := by
    intro n hn
    unfold wS
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    simp only [uS, PowerSeries.coeff_mk]
    congr 1
    · exact uA_low hω hp hf hT hS (by omega)
    · rw [turn hT (hω.isConnectedSkew_compose hT), turn hS (hω.isConnectedSkew_compose hS)]
      exact uA_low hω' hp' hf (isConnectedSkew_rotate hT) (isConnectedSkew_rotate hS) (by omega)
  have e := toep_inv_congr (N := k) (constantCoeff_wS h.turn.left)
    (constantCoeff_wS h₀.turn.left) (toep_congr agree)
  have := congrFun (congrFun e (Fin.last k)) 0
  simpa [toep] using this

/-! ## Entries from row derivatives -/

/-- **An entry under the raw upper bound**: if row `i` of `Q_G - Q_F` vanishes above the column
`j + g`, the entry at the reflected input `N - j` involves the columns `j, …, j + g` only, with
the coefficients of `1/(U U^*)`. -/
theorem entry_formula {F G : Diagram} {N : ℕ} (h : Coequal F G N) {i j g : ℕ} (iN : i ≤ N)
    (jN : j ≤ N) (reach : ∀ a, j + g < a → SkewExistenceAyb.ent h.dQ i a = 0) :
    SkewExistenceAyb.ent h.xM i (N - j)
      = ∑ t ∈ range (g + 1), SkewExistenceAyb.ent h.dQ i (j + t) * coeff t (wS h.left)⁻¹ := by
  set w := (wS h.left)⁻¹ with hw
  set term : ℕ → HField := fun a =>
    SkewExistenceAyb.ent h.dQ i a * (if j ≤ a then coeff (a - j) w else 0) with hterm
  have i1 : i < N + 1 := by omega
  have k1 : N - j < N + 1 := by omega
  have lhs : SkewExistenceAyb.ent h.xM i (N - j) = ∑ a ∈ range (N + 1), term a := by
    rw [ent_of_lt _ i1 k1, h.xM_eq, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun a _ => ?_
    have rv : (Fin.rev (⟨N - j, k1⟩ : Fin (N + 1)) : ℕ) = j := by
      rw [Fin.val_rev]; simp only; omega
    simp only [hterm]
    rw [ent_of_lt _ i1 a.isLt]
    congr 1
    unfold hankelInv
    simp only [submatrix_apply, id_eq, toep, of_apply, Fin.le_def, rv, ← hw]
  have out : ∀ a, N + 1 ≤ a → term a = 0 := fun a ha => by
    simp only [hterm, SkewExistenceAyb.ent]
    rw [dite_eq_right (by omega), zero_mul]
  have low : ∀ a, a < j → term a = 0 := fun a ha => by
    simp only [hterm]
    rw [ite_eq_right (by omega), mul_zero]
  have high : ∀ a, j + g < a → term a = 0 := fun a ha => by
    simp only [hterm, reach a ha, zero_mul]
  set M := N + 1 + (j + g + 1) with hM
  have a1 : ∑ a ∈ range (N + 1), term a = ∑ a ∈ range M, term a :=
    sum_subset (range_subset_range.2 (by omega)) fun a _ ha => by
      rw [mem_range] at ha
      exact out a (by omega)
  have a2 : ∑ a ∈ Ico j (j + g + 1), term a = ∑ a ∈ range M, term a := by
    refine sum_subset (fun a ha => ?_) fun a _ ha => ?_
    · rw [mem_Ico] at ha
      rw [mem_range]
      omega
    · rw [mem_Ico] at ha
      rcases lt_or_ge a j with c | c
      · exact low a c
      · exact high a (by omega)
  rw [lhs, a1, ← a2, sum_Ico_eq_sum_range, show j + g + 1 - j = g + 1 by omega]
  refine sum_congr rfl fun t _ => ?_
  simp only [hterm]
  rw [ite_eq_left (by omega), show j + t - j = t by omega]

/-- No letter at or above the span occurs in the input of a connected word. -/
theorem qS_high {X : Diagram} (hX : IsConnectedSkew X) (a : ℕ+) (ha : span X ≤ a) :
    qS hX a = 0 := by
  have X0 := SkewRestorationClock.Words.span_pos hX
  have z := deriv_diagU_low hX (q := span X - 1) (by omega)
    (SkewRestorationClock.Words.heightB_pred hX) (Dh a) (fun i hi => Dh_low a (by omega))
  have d : dS a (uS hX) = 0 := by
    ext k
    rw [dS, PowerSeries.coeff_mk, map_zero]
    by_cases hk : k < span X
    · have e : coeff k (uS hX) = coeff k (diagU X) := StripRows.coeff_uS hX (by omega)
      rw [e, ← Dh_eq_dh]
      exact z k (by omega)
    · have : coeff k (uS hX) = 0 := by rw [uS, PowerSeries.coeff_mk, uA_of_le hX (by omega)]
      rw [this, dh_zero]
  rw [qS, d, zero_mul]

/-- The columns of `Q_G - Q_F` of the opposed reading are the derivatives of the log rows. -/
theorem turn_dQ (hω : ω.IsLegal) {S S' : Diagram} (hS : IsConnectedSkew S)
    (hS' : IsConnectedSkew S') {N : ℕ}
    (h : Coequal (ω.compose S) (ω.compose (SkewGluing.rotate S')) N) {i : ℕ} (i0 : 0 < i)
    (iN : i ≤ N) (a : ℕ+) :
    SkewExistenceAyb.ent h.turn.dQ i a
      = dh a (logRow (hω.isConnectedSkew_compose hS)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') i) := by
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have i1 : i < N + 1 := by omega
  have eG : SkewGluing.rotate (ω.compose (SkewGluing.rotate S')) = ω.rotate.compose S' := by
    rw [← MarkedInner.rotate_compose (isConnectedSkew_rotate hS').2.1 ω, SkewGluing.rotate_rotate]
  have sF : span (ω.compose S) = N := h.span_left
  have sG : span (ω.rotate.compose S') = N := by rw [← eG]; exact h.turn.span_right
  rw [dh_logRow _ _ _ i0]
  by_cases aN : (a : ℕ) ≤ N
  swap
  · rw [qS_high _ a (by omega), qS_high _ a (by omega), sub_self, SkewExistenceAyb.ent,
      dite_eq_right (by omega)]
  have a1 : (a : ℕ) < N + 1 := by omega
  rw [ent_of_lt _ i1 a1, dQ_apply h.turn ⟨i, i1⟩ ⟨a, a1⟩ a.pos]
  have q : qS h.turn.right a = qS (hω'.isConnectedSkew_compose hS') a := by
    have c : ∀ {B B' : Diagram} (hB : IsConnectedSkew B) (hB' : IsConnectedSkew B'), B = B' →
        qS hB a = qS hB' a := fun _ _ e => by subst e; rfl
    exact c _ _ eG
  have e := congrArg (coeff i) q
  exact congrArg (· - _) e

/-- **Heat annihilation** for one word: `Q_A` kills the column of `H`. -/
theorem qM_mulVec_hS {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N) :
    qM hA hN *ᵥ vec N hS = 0 := by
  have e : toep N (uS hA) *ᵥ vec N hS = vec N (hS * uS hA) := by
    rw [toep_mulVec_vec, mul_comm]
  rw [qM, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, lM_mulVec_output, mulVec_zero,
    neg_zero]

/-- The column `0` of `Q_G - Q_F` is determined by the others. -/
theorem dQ_zero {F G : Diagram} {N : ℕ} (h : Coequal F G N) {i M : ℕ} (iN : i ≤ N)
    (reach : ∀ a, M < a → SkewExistenceAyb.ent h.dQ i a = 0) :
    SkewExistenceAyb.ent h.dQ i 0
      = -∑ a ∈ range M, SkewExistenceAyb.ent h.dQ i (a + 1) * hK (a + 1) := by
  have i1 : i < N + 1 := by omega
  have row : ∑ a ∈ range (N + 1), SkewExistenceAyb.ent h.dQ i a * hK a = 0 := by
    have z : (h.dQ *ᵥ vec N hS) ⟨i, i1⟩ = 0 := by
      rw [Coequal.dQ, sub_mulVec, qM_mulVec_hS, qM_mulVec_hS, sub_zero, Pi.zero_apply]
    rw [← z, mulVec, dotProduct, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun a _ => ?_
    rw [ent_of_lt _ i1 a.isLt]
    simp [vec, hS]
  have out : ∀ a, N + 1 ≤ a → SkewExistenceAyb.ent h.dQ i a * hK a = 0 := fun a ha => by
    simp only [SkewExistenceAyb.ent]
    rw [dite_eq_right (by omega), zero_mul]
  set K := N + 1 + (M + 1) with hK'
  have a1 : ∑ a ∈ range (N + 1), SkewExistenceAyb.ent h.dQ i a * hK a
      = ∑ a ∈ range K, SkewExistenceAyb.ent h.dQ i a * hK a :=
    sum_subset (range_subset_range.2 (by omega)) fun a _ ha => by
      rw [mem_range] at ha
      exact out a (by omega)
  have a2 : ∑ a ∈ range (M + 1), SkewExistenceAyb.ent h.dQ i a * hK a
      = ∑ a ∈ range K, SkewExistenceAyb.ent h.dQ i a * hK a :=
    sum_subset (range_subset_range.2 (by omega)) fun a _ ha => by
      rw [mem_range] at ha
      rw [reach a (by omega), zero_mul]
  have h0 : hK 0 = 1 := by simp [hK]
  rw [a1, ← a2, sum_range_succ', h0, mul_one] at row
  exact eq_neg_of_add_eq_zero_right row

/-! ## The entries of the auxiliary -/

/-- The data of the original words: an auxiliary outer `T`, the outers `S`, `S'` of the opposed
comparison, the two direct pairs, and the raw upper bound `i + η` on the original rows
`0 < i < f`, and on the row `f` when `η < ω.width`. -/
structure Original (hω : ω.IsLegal) (f η : ℕ) (T S S' : Diagram) (N N₀ : ℕ) : Prop where
  pitch : ω.period = f
  two : 2 ≤ f
  card : 2 ≤ ω.E.card
  bound : η < f
  hT : IsConnectedSkew T
  hS : IsConnectedSkew S
  hS' : IsConnectedSkew S'
  spanT : 3 ≤ span T
  spanS : 3 ≤ span S
  spanS' : 3 ≤ span S'
  aux : Coequal (ω.compose T) (ω.compose (SkewGluing.rotate T)) N
  orig : Coequal (ω.compose S) (ω.compose (SkewGluing.rotate S')) N₀
  reach : ∀ i, 0 < i → i < f → ∀ j : ℕ+, i + η < (j : ℕ) →
    dh j (logRow (hω.isConnectedSkew_compose hS)
      ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') i) = 0
  reachRow : η < ω.width → ∀ j : ℕ+, f + η < (j : ℕ) →
    dh j (logRow (hω.isConnectedSkew_compose hS)
      ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose hS') f) = 0

variable {hω : ω.IsLegal} {η N N₀ : ℕ} {T S S' : Diagram}

namespace Original

theorem spanN (D : Original hω f η T S S' N N₀) : N = span T * f + ω.width := by
  rw [← D.aux.span_left, span_compose_nat hω D.pitch D.hT]

theorem spanN₀ (D : Original hω f η T S S' N N₀) : N₀ = span S * f + ω.width := by
  rw [← D.orig.span_left, span_compose_nat hω D.pitch D.hS]

/-- Three pitches lie below the spans. -/
theorem room (D : Original hω f η T S S' N N₀) : 3 * f ≤ N ∧ 3 * f ≤ N₀ := by
  have h1 := Nat.mul_le_mul_right f D.spanT
  have h2 := Nat.mul_le_mul_right f D.spanS
  have e1 := D.spanN
  have e2 := D.spanN₀
  omega

/-- The rows of the original comparison which give the lists: below `2 f`, off the pitch, or the
row `f` when `η < ω.width`. -/
def Good (ω : MarkedInner) (f η i : ℕ) : Prop := 0 < i ∧ i < 2 * f ∧ (¬ f ∣ i ∨ i = f ∧ η < ω.width)

/-- On a good row the auxiliary and the original comparison have the same derivatives. -/
theorem same (D : Original hω f η T S S' N N₀) {i : ℕ} (g : Good ω f η i) (a : ℕ+) :
    dh a (logRow (hω.isConnectedSkew_compose D.hT)
        ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose D.hT) i)
      = dh a (logRow (hω.isConnectedSkew_compose D.hS)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose D.hS') i) := by
  obtain ⟨i0, i2, g⟩ := g
  have below : ∀ {A : Diagram}, 3 ≤ span A → i < span A * f := fun h => by
    have := Nat.mul_le_mul_right f h
    omega
  by_cases fi : f ∣ i
  swap
  · rw [logRow_outer_indep hω D.pitch D.two D.hT D.hT D.hS D.hS' i0 fi (below D.spanT)
      (below D.spanT) (below D.spanS) (below D.spanS')]
  obtain ⟨rfl, wη⟩ := g.resolve_left (not_not.2 fi)
  have sT := D.spanT
  have sS := D.spanS
  have sS' := D.spanS'
  exact (pitch_row_deriv hω D.pitch D.two D.hT D.hS D.hS' (by omega) (by omega) (by omega) wη
    (D.reachRow wη) a).symm

/-- The raw upper bound on the rows of the auxiliary below its last head. -/
theorem below (D : Original hω f η T S S' N N₀) {i : ℕ} (i0 : 0 < i) (iT : i < span T * f)
    (a : ℕ+) (ha : i + η < (a : ℕ)) :
    dh a (logRow (hω.isConnectedSkew_compose D.hT)
      ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose D.hT) i) = 0 := by
  have sT := D.spanT
  have sS := D.spanS
  have sS' := D.spanS'
  exact auxiliary_reach_below hω D.pitch D.two D.card D.hT D.hS D.hS' (by omega) (by omega)
    (by omega) D.reach D.reachRow i i0 iT a ha

/-- **Lists as entries**: on a good row the entry of grade `g < f` of the auxiliary is that of the
original words. -/
theorem entry_eq (D : Original hω f η T S S' N N₀) {i j g : ℕ} (good : Good ω f η i)
    (gf : g < f) (e : j + g = i + η) :
    SkewExistenceAyb.ent D.aux.turn.xM i (N - j)
      = SkewExistenceAyb.ent D.orig.turn.xM i (N₀ - j) := by
  have i0 := good.1
  have i2 := good.2.1
  obtain ⟨r1, r2⟩ := D.room
  have ηf := D.bound
  have iT : i < span T * f := by
    have := Nat.mul_le_mul_right f D.spanT
    omega
  have dA : ∀ a : ℕ+, SkewExistenceAyb.ent D.aux.turn.dQ i a
      = dh a (logRow (hω.isConnectedSkew_compose D.hT)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose D.hT) i) :=
    fun a => turn_dQ hω D.hT D.hT D.aux i0 (by omega) a
  have dO : ∀ a : ℕ+, SkewExistenceAyb.ent D.orig.turn.dQ i a
      = SkewExistenceAyb.ent D.aux.turn.dQ i a := fun a => by
    rw [dA, D.same good a]
    exact turn_dQ hω D.hS D.hS' D.orig i0 (by omega) a
  have rA : ∀ a, i + η < a → SkewExistenceAyb.ent D.aux.turn.dQ i a = 0 := fun a ha => by
    have a0 : 0 < a := by omega
    exact (dA ⟨a, a0⟩).trans (D.below i0 iT ⟨a, a0⟩ ha)
  have rO : ∀ a, i + η < a → SkewExistenceAyb.ent D.orig.turn.dQ i a = 0 := fun a ha => by
    have a0 : 0 < a := by omega
    exact (dO ⟨a, a0⟩).trans (rA a ha)
  have all : ∀ a, SkewExistenceAyb.ent D.aux.turn.dQ i a
      = SkewExistenceAyb.ent D.orig.turn.dQ i a := by
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | a0
    · rw [dQ_zero D.aux.turn (M := i + η) (by omega) rA,
        dQ_zero D.orig.turn (M := i + η) (by omega) rO]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [show SkewExistenceAyb.ent D.orig.turn.dQ i (a + 1)
        = SkewExistenceAyb.ent D.aux.turn.dQ i (a + 1) from dO ⟨a + 1, Nat.succ_pos a⟩]
    · exact (dO ⟨a, a0⟩).symm
  rw [entry_formula D.aux.turn (i := i) (j := j) (g := g) (by omega) (by omega)
      (fun a ha => rA a (by omega)),
    entry_formula D.orig.turn (i := i) (j := j) (g := g) (by omega) (by omega)
      (fun a ha => rO a (by omega))]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  rw [all, winv_low hω D.pitch D.two D.hT D.hS D.aux D.orig (by omega : t < f)]

/-- **The period motion of the entries of the auxiliary**, below its last head. -/
theorem entry_shift (D : Original hω f η T S S' N N₀) {i j g k : ℕ} (i0 : 0 < i)
    (iT : i + k * f < span T * f) (j0 : 0 < j) (jN : j + k * f ≤ N) (e : j + g = i + η) :
    SkewExistenceAyb.ent D.aux.turn.xM (i + k * f) (N - (j + k * f))
      = SkewExistenceAyb.ent D.aux.turn.xM i (N - j) := by
  have sN := D.spanN
  have dA : ∀ (m : ℕ), 0 < m → m ≤ N → ∀ a : ℕ+, SkewExistenceAyb.ent D.aux.turn.dQ m a
      = dh a (logRow (hω.isConnectedSkew_compose D.hT)
          ((MarkedInner.isLegal_rotate hω).isConnectedSkew_compose D.hT) m) :=
    fun m m0 mN a => turn_dQ hω D.hT D.hT D.aux m0 mN a
  have rA : ∀ m, 0 < m → m < span T * f → ∀ a, m + η < a →
      SkewExistenceAyb.ent D.aux.turn.dQ m a = 0 := fun m m0 mT a ha => by
    have a0 : 0 < a := by omega
    exact (dA m m0 (by omega) ⟨a, a0⟩).trans (D.below m0 mT ⟨a, a0⟩ ha)
  rw [entry_formula D.aux.turn (i := i + k * f) (j := j + k * f) (g := g) (by omega) jN
      (fun a ha => rA _ (by omega) iT a (by omega)),
    entry_formula D.aux.turn (i := i) (j := j) (g := g) (by omega) (by omega)
      (fun a ha => rA _ i0 (by omega) a (by omega))]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  set r : ℕ+ := ⟨j + t, by omega⟩ with hr
  set r' : ℕ+ := ⟨j + k * f + t, by omega⟩ with hr'
  have rv : (r' : ℕ) = r + k * f := by
    change j + k * f + t = j + t + k * f
    omega
  change SkewExistenceAyb.ent D.aux.turn.dQ (i + k * f) r'
    = SkewExistenceAyb.ent D.aux.turn.dQ i r
  rw [dA _ (by omega) (by omega), dA _ i0 (by omega)]
  exact diag_row hω D.pitch D.two D.card D.hT i0 k iT r r' rv

/-! ## The lists -/

variable {b : ℕ} {F : ℕ → ZMod b → HField}

/-- The lists of the original rows `0 < i < f + b`: `[Y]_{i,i+η-u} = F u i` for `u < b`, off the
omitted pairs, on the rows off the pitch and, when `η < ω.width`, on the row `f`; with the
reflection of `F` about `η - ω.width`. -/
structure Lists (D : Original hω f η T S S' N N₀) (F : ℕ → ZMod b → HField) : Prop where
  dvd : b ∣ f
  small : η < b
  data : ∀ u < b, ∀ i, 0 < i → i < f + b → (¬ f ∣ i ∨ i = f ∧ η < ω.width) → u ≤ η + i →
    ¬ (b ∣ i ∧ (u : ZMod b) = (η : ZMod b) - ω.width) →
    SkewExistenceAyb.ent D.orig.turn.xM i (N₀ - (i + η - u)) = F u i
  reflect : ∀ u < b, ∀ z : ZMod b, F u (u + ω.width - η - z) = -F u z

/-- The lists on the rows of the auxiliary reached by the period motion. -/
theorem direct (D : Original hω f η T S S' N N₀) (L : D.Lists F) {u i : ℕ} (ub : u < b)
    (i0 : 0 < i) (ui : u ≤ η + i) (iT : i < span T * f)
    (ok : ¬ f ∣ i ∨ i = f ∧ η < ω.width)
    (om : ¬ (b ∣ i ∧ (u : ZMod b) = (η : ZMod b) - ω.width))
    (jN : i + η - u ≤ N) :
    SkewExistenceAyb.ent D.aux.turn.xM i (N - (i + η - u)) = F u i := by
  have f0 : 0 < f := by have := D.two; omega
  have bf : b ≤ f := Nat.le_of_dvd f0 L.dvd
  have ηb := L.small
  -- the value on a good row
  have val : ∀ m, Good ω f η m → m < f + b → u ≤ η + m →
      ¬ (b ∣ m ∧ (u : ZMod b) = (η : ZMod b) - ω.width) →
      SkewExistenceAyb.ent D.aux.turn.xM m (N - (m + η - u)) = F u m := by
    intro m g mb um om'
    rw [D.entry_eq g (lt_of_lt_of_le ub bf) (by omega : m + η - u + u = m + η)]
    exact L.data u ub m g.1 mb g.2.2 um om'
  rcases ok with fi | ⟨fe, wη⟩
  swap
  · exact val i ⟨i0, by omega, Or.inr ⟨fe, wη⟩⟩ (by omega) ui om
  have m0 : 0 < i % f := Nat.pos_of_ne_zero fun c => fi (Nat.dvd_of_mod_eq_zero c)
  have mf : i % f < f := Nat.mod_lt _ f0
  have e : i = i % f + i / f * f := (Nat.mod_add_div' i f).symm
  -- a representative `i % f + d f`, `k` pitches below `i`
  have rep : ∀ d k : ℕ, d ≤ 1 → i = i % f + d * f + k * f → i % f + d * f < f + b →
      u ≤ η + (i % f + d * f) → (k = 0 ∨ 0 < i % f + d * f + η - u) →
      SkewExistenceAyb.ent D.aux.turn.xM i (N - (i + η - u)) = F u i := by
    intro d k d1 ei lt um pos
    set m := i % f + d * f with hm
    have df : d * f ≤ 1 * f := Nat.mul_le_mul_right f d1
    have md : m % f = i % f := by rw [hm, Nat.add_mul_mod_self_right, Nat.mod_mod]
    have fm : ¬ f ∣ m := fun h => by
      rw [Nat.dvd_iff_mod_eq_zero, md] at h
      omega
    have cong : (m : ZMod b) = (i : ZMod b) := by
      have : (f : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff f b).2 L.dvd
      rw [ei]
      push_cast
      rw [this]
      ring
    have bm : b ∣ m ↔ b ∣ i := by
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, cong]
    have good : Good ω f η m := ⟨by omega, by omega, Or.inl fm⟩
    have v := val m good lt um (by rwa [bm])
    rw [cong] at v
    rcases pos with k0 | pos
    · have : m = i := by rw [ei, k0, zero_mul, add_zero]
      rwa [this] at v
    have shift := D.entry_shift (i := m) (j := m + η - u) (g := u) (k := k) good.1
      (by rwa [← ei]) pos (by omega) (by omega)
    rw [← ei, show m + η - u + k * f = i + η - u by omega] at shift
    rw [shift]
    exact v
  by_cases c : u < i % f + η ∨ i / f = 0
  · refine rep 0 (i / f) zero_le_one (by rw [zero_mul, add_zero]; exact e) (by omega) ?_ ?_
    · rcases c with c | c
      · omega
      · rw [c, zero_mul, add_zero] at e
        omega
    · rcases c with c | c
      · exact Or.inr (by omega)
      · exact Or.inl c
  have q0 : 0 < i / f := Nat.pos_of_ne_zero fun z => c (Or.inr z)
  have ek : (i / f - 1) * f + f = i / f * f := by
    rw [← Nat.succ_mul]; congr 1; omega
  have cu : i % f + η ≤ u := by
    by_contra h
    exact c (Or.inl (by omega))
  exact rep 1 (i / f - 1) le_rfl (by omega) (by omega) (by omega) (Or.inr (by omega))

/-- **The lists of the auxiliary** on all rows: `[Y]_{i,i+η-u} = F u i` for every positive
exponent pair `i ≤ N`, `i + η - u < N`, off the omitted ones.  The rows at multiples of `f` and
those of the last head are read through the skew placement. -/
theorem lists (D : Original hω f η T S S' N N₀) (L : D.Lists F) {u i : ℕ} (ub : u < b)
    (i0 : 0 < i) (ui : u ≤ η + i) (iN : i ≤ N) (jN : i + η < N + u)
    (om : ¬ (b ∣ i ∧ (u : ZMod b) = (η : ZMod b) - ω.width)) :
    SkewExistenceAyb.ent D.aux.turn.xM i (N - (i + η - u)) = F u i := by
  have f0 : 0 < f := by have := D.two; omega
  have bf : b ≤ f := Nat.le_of_dvd f0 L.dvd
  have ηb := L.small
  have sN := D.spanN
  have sT := D.spanT
  have wf := SkewRestorationClock.Strip.width_lt_of_legal hω D.pitch
  have three := Nat.mul_le_mul_right f sT
  by_cases ok : i < span T * f ∧ (¬ f ∣ i ∨ i = f ∧ η < ω.width)
  · exact D.direct L ub i0 ui ok.1 ok.2 om (by omega)
  -- the skew placement
  set i' := N - (i + η - u) with hi'
  have i'0 : 0 < i' := by omega
  have i'N : i' ≤ N := by omega
  have back : i' + η - u = N - i := by omega
  have sk := D.aux.turn.ent_skew i i'
  have cast' : (i' : ZMod b) = u + ω.width - η - i := by
    have f_0 : (f : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff f b).2 L.dvd
    have : i' + i + η = N + u := by omega
    have c := congrArg (Nat.cast : ℕ → ZMod b) this
    rw [sN] at c
    push_cast at c
    rw [f_0, mul_zero, zero_add] at c
    linear_combination c
  have om' : ¬ (b ∣ i' ∧ (u : ZMod b) = (η : ZMod b) - ω.width) := by
    rintro ⟨h1, h2⟩
    refine om ⟨?_, h2⟩
    rw [← ZMod.natCast_eq_zero_iff] at h1 ⊢
    rw [cast', h2] at h1
    linear_combination -h1
  -- the mirrored row is reached
  have ok' : i' < span T * f ∧ (¬ f ∣ i' ∨ i' = f ∧ η < ω.width) := by
    by_cases fi : f ∣ i
    · have bi : b ∣ i := dvd_trans L.dvd fi
      have nb : ¬ b ∣ i' := fun h => om' ⟨h, by
        rw [← ZMod.natCast_eq_zero_iff, cast'] at h
        rw [← ZMod.natCast_eq_zero_iff] at bi
        rw [bi] at h
        linear_combination h⟩
      refine ⟨?_, Or.inl fun h => nb (dvd_trans L.dvd h)⟩
      obtain ⟨m, hm⟩ := fi
      have m0 : 0 < m := Nat.pos_of_ne_zero fun c => by rw [c, mul_zero] at hm; omega
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt m0) with m1 | m2
      · have : i = f := by rw [hm, ← m1, Nat.succ_eq_add_one, zero_add, mul_one]
        have : ω.width ≤ η := by
          by_contra h
          exact ok ⟨by omega, Or.inr ⟨this, by omega⟩⟩
        omega
      · have : f * 2 ≤ i := hm ▸ Nat.mul_le_mul_left f m2
        omega
    · have big : span T * f ≤ i := by
        by_contra h
        exact ok ⟨by omega, Or.inl fi⟩
      refine ⟨by omega, ?_⟩
      by_cases fi' : f ∣ i'
      swap
      · exact Or.inl fi'
      obtain ⟨m, hm⟩ := fi'
      have m0 : 0 < m := Nat.pos_of_ne_zero fun c => by rw [c, mul_zero] at hm; omega
      have m2 : m < 2 := by
        by_contra h
        have : f * 2 ≤ i' := hm ▸ Nat.mul_le_mul_left f (by omega)
        omega
      have : i' = f := by rw [hm, show m = 1 by omega, mul_one]
      exact Or.inr ⟨this, by omega⟩
  have v := D.direct L (i := i') ub i'0 (by omega) ok'.1 ok'.2 om' (by omega)
  rw [back, show N - (N - i) = i by omega] at v
  rw [sk, v, cast', L.reflect u ub, neg_neg]

end Original

/-! ## The measurements of `eq:shorter-lists` for the auxiliary -/

/-- **The fields `reach` and `lists` of `ShorterLists` hold on the auxiliary**, the lists on the
rows `i ≤ N` of the matrix, with `H + c = η` and `c = ω.width % b`; the remaining fields of
`ShorterLists` are properties of `F` alone. -/
theorem shorterLists_entries (D : Original hω f η T S S' N N₀) {b H c : ℕ}
    {F : ℕ → ZMod b → HField} (bf : b ∣ f) (small : η < b) (hc : c = ω.width % b)
    (hH : H + c = η)
    (data : ∀ u < b, ∀ i, 0 < i → i < f + b → (¬ f ∣ i ∨ i = f ∧ η < ω.width) → u ≤ η + i →
      ¬ (b ∣ i ∧ (u : ZMod b) = (η : ZMod b) - ω.width) →
      SkewExistenceAyb.ent D.orig.turn.xM i (N₀ - (i + η - u)) = F u i)
    (reflect : ∀ u < b, ∀ z : ZMod b, F u (u - H - z) = -F u z) :
    (∀ i j, i + j + (H + c) < N → SkewExistenceAyb.ent D.aux.turn.xM i j = 0) ∧
      ∀ u < b, ∀ i : ℕ, 0 < i → u ≤ H + c + i → i + (H + c) < N + u → (u = H → ¬ b ∣ i) →
        i ≤ N → SkewExistenceAyb.ent D.aux.turn.xM i (N + u - (H + c) - i) = F u i := by
  have wc : (ω.width : ZMod b) = c := by rw [hc, ZMod.natCast_mod]
  have L : D.Lists F := by
    refine ⟨bf, small, data, fun u ub z => ?_⟩
    have e : (u : ZMod b) + ω.width - η - z = u - H - z := by
      rw [wc, ← hH]
      push_cast
      ring
    rw [e, reflect u ub z]
  constructor
  · intro i j h
    have sT := D.spanT
    have sS := D.spanS
    have sS' := D.spanS'
    exact auxiliary_entries hω D.pitch D.two D.card D.hT D.hS D.hS' (by omega) (by omega)
      (by omega) D.reach D.reachRow D.spanN D.aux i j (by omega)
  · intro u ub i i0 ui iN om le
    rw [hH] at ui iN ⊢
    rw [show N + u - η - i = N - (i + η - u) by omega]
    refine D.lists L ub i0 ui le iN fun ⟨bi, e⟩ => om ?_ bi
    have : (u : ZMod b) = (H : ZMod b) := by
      rw [e, wc, ← hH]
      push_cast
      ring
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ub, Nat.mod_eq_of_lt (by omega)] at this
    exact this

/-- The data `Original` are jointly satisfiable: `markP3W1`, all three outers `+ + a − a −` and
`η = 2`, where the bound holds because a row below the pitch has no letter at or above it.
These data carry no lists `F`; instances with nonzero lists are in `CenterWitness`. -/
theorem original_witness : ∃ N N₀,
    Original markP3W1_legal 3 2 auxOuter auxOuter auxOuter N N₀ := by
  have hω := markP3W1_legal
  have hp := markP3W1_period
  have hr := MarkedInner.isLegal_rotate hω
  have pr : markP3W1.rotate.period = 3 := by
    rw [MarkedInner.period_rotate]; exact hp
  have hA := auxOuter_connected
  have hAr := isConnectedSkew_rotate hA
  have s5 : span auxOuter = 5 := span_auxOuter
  have schur : cellSchur (markP3W1.compose auxOuter)
      = cellSchur (markP3W1.compose (SkewGluing.rotate auxOuter)) :=
    cellSchur_compose_eq hω hA hAr (cellSchur_rotate auxOuter).symm
  have h : Coequal (markP3W1.compose auxOuter)
      (markP3W1.compose (SkewGluing.rotate auxOuter)) (span (markP3W1.compose auxOuter)) :=
    ⟨hω.isConnectedSkew_compose hA, hω.isConnectedSkew_compose hAr, schur, rfl⟩
  have width : markP3W1.width = 1 := by decide +kernel
  have low : ∀ (ω : MarkedInner) (hω : ω.IsLegal), ω.period = (3 : ℕ) → ∀ i < 3,
      ∀ j : ℕ+, 3 ≤ (j : ℕ) → coeff i (qS (hω.isConnectedSkew_compose hA) j) = 0 := by
    intro ω hω hp i i3 j hj
    set hQ := hω.isConnectedSkew_compose hA
    have sQ : span (ω.compose auxOuter) = 15 + ω.width := by
      rw [span_compose_nat hω hp hA, s5]
    have cut : heightB (ω.compose auxOuter) 2 = 1 := by
      have := heightB_compose_private (j := 0) hω hp (by omega) hA (by omega)
      rw [show (0 + 1) * 3 - 1 = 2 by omega] at this
      rw [this]
      exact heightB_zero _
    have z := deriv_diagU_low hQ (q := 2) (by omega) cut (Dh j) (fun k hk => Dh_low j (by omega))
    rw [qS, PowerSeries.coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    have : coeff x.1 (dS j (uS hQ)) = 0 := by
      have e : coeff x.1 (uS hQ) = coeff x.1 (diagU (ω.compose auxOuter)) :=
        StripRows.coeff_uS hQ (by omega)
      rw [dS, PowerSeries.coeff_mk, e, ← Dh_eq_dh]
      exact z x.1 (by omega)
    rw [this, zero_mul]
  refine ⟨_, _, hp, by omega, by decide +kernel, by omega, hA, hA, hA, by omega, by omega,
    by omega, h, h, fun i i0 i3 j hj => ?_, fun c => by omega⟩
  rw [dh_logRow _ _ _ i0, low _ hr pr i i3 j (by omega), low _ hω hp i i3 j (by omega), sub_zero]

end SkewExistenceAyb.Clocks.CenterLists
