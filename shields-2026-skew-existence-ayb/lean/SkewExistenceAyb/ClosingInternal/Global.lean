/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Shorter

/-!
# The internal comparisons over all periods (`subsec:refine-column`)

For two domains whose difference vanishes outside `N` periods, the responses are taken at every
site of every period, and the turn is the one about `(c + N b) / 2`.  `eq:shorter-response` is
then not an input: it is `shorter_of_domains`, for the pair and for its turn.

`internal_vanish_global`: the difference vanishes inside every head and every open slab.

**Differs from the paper's route**: one turn of the whole stretch replaces the turn of each head
and slab.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset

variable {F G F' G' : Diagram} {l l' e b c d D D' N X n p p' : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}
  {Q : ℕ → ZMod b → HField}

/-- The domains of a longer window serve every shifted window inside it. -/
theorem _root_.SkewExistenceAyb.Slab.SlabDomains.shift
    (S : SlabDomains h h' hreach hreach' b c X n p p' Q) {s n₀ : ℕ}
    (le : s + n₀ ≤ n) : SlabDomains h h' hreach hreach' b c X n₀ (p + s) (p' + s) Q := by
  have low := S.low
  have low' := S.low'
  have room := S.room
  have room' := S.room'
  exact ⟨S.cuts, S.cuts', S.units, S.reads, S.reads', S.slabs, S.long, S.strips, by omega,
    by omega, by omega, by omega⟩

theorem winDiff_shift (s : ℕ) (i j : ℤ) :
    winDiff h h' hreach hreach' (p + s) (p' + s) i j
      = winDiff h h' hreach hreach' p p' (i + s) (j + s) := by
  unfold winDiff
  congr 2 <;> push_cast <;> ring

/-- The sites of all periods: multiples of `D` below `M`, off the boundary columns. -/
abbrev Sitez (b c D M : ℕ) : Type :=
  {z : ℕ // z < M ∧ D ∣ z ∧ z % b ≠ 0 ∧ z % b ≠ c - c % D}

/-- The boundary columns carry no response: `z + c mod D` is not a column of a site. -/
def BoundarySites (b c D M : ℕ) (Δ : ℤ → ℤ → HField) : Prop :=
  ∀ z α : ℕ, z < M → D ∣ z → (z % b = 0 ∨ z % b = c - c % D) → 0 < α → α < D →
    Δ ((z : ℤ) + α) ((z : ℤ) + (c % D : ℕ)) = 0

/-- The responses of the sites of the difference and of its turn about `K / 2`. -/
def responses (b c D M K : ℕ) (Δ : ℤ → ℤ → HField) :
    Sitez b c D M ⊕ Sitez b c D M → ℕ → HField :=
  Sum.elim (fun z j => Δ (z.1 + j) (z.1 + (c % D : ℕ)))
    fun z j => turned K Δ (z.1 + j) (z.1 + (c % D : ℕ))

/-- The column of a site is off the exceptional class. -/
theorem site_column_ne_zero {M D : ℕ} (cb : c < b) (z : Sitez b c D M) :
    (((c : ℤ) - (c % D : ℕ) - (z.1 : ℕ) : ℤ) : ZMod b) ≠ 0 := by
  obtain ⟨-, -, z0, z1⟩ := z.2
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have zm := Nat.mod_lt z.1 (show 0 < b by omega)
  have zd := Nat.mod_add_div z.1 b
  have ρc : c % D ≤ c := Nat.mod_le _ _
  have : (b : ℤ) ∣ (c : ℤ) - (c % D : ℕ) - (z.1 % b : ℕ) := by
    have e : (c : ℤ) - (c % D : ℕ) - (z.1 % b : ℕ)
        = ((c : ℤ) - (c % D : ℕ) - (z.1 : ℕ)) + b * (z.1 / b : ℕ) := by
      have : ((z.1 : ℕ) : ℤ) = (z.1 % b : ℕ) + b * (z.1 / b : ℕ) := by exact_mod_cast zd.symm
      omega
    rw [e]
    exact dvd_add h0 (dvd_mul_right _ _)
  have := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- The collar: the rows within `8 b` of the `N` periods. -/
def Near (b N : ℕ) (i : ℤ) : Prop := -(8 * b : ℤ) ≤ i ∧ i < ((N * b : ℕ) : ℤ) + 8 * b

/-- The opening row of each head has no difference at reaches below `c mod D`. -/
def OpeningShort (R : ℤ → Prop) (b c : ℕ) (Δ : ℤ → ℤ → HField) (D : ℕ) : Prop :=
  ∀ i j : ℤ, R i → i % b = 0 → i ≤ j → j < i + (c % D : ℕ) → Δ i j = 0

/-- The inputs of the comparisons over all periods.  Every input on the difference is asked on
rows near the `N` periods only; `turned (c + N b)` is the turned difference. -/
structure GlobalInputs (h : Coequal F G l) (h' : Coequal F' G' l')
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0)
    (b c d N p p' : ℕ) (Q : ℕ → ZMod b → HField) : Prop where
  lists : SlabLists b d c e Q
  cb : c < b
  growth : SlabStep b d c e Q b
  letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0
  phase : ((p + 1 : ℕ) : ZMod b) = 0
  phase' : ((p' + 1 : ℕ) : ZMod b) = 0
  /-- Near the `N` periods, the difference vanishes outside them. -/
  supp : ∀ i j : ℤ, Near b N i → -(b : ℤ) ≤ j - i →
    winDiff h h' hreach hreach' p p' i j ≠ 0 → 0 ≤ i ∧ i < (N * b : ℕ)
  base : PGrid (Near b N) b c (winDiff h h' hreach hreach' p p') d
  steps : ∀ D D', SlabStep b d c e Q D → IsSucc c e Q D D' → D < b →
    PGrid (Near b N) b c (winDiff h h' hreach hreach' p p') D →
    e ≤ c % D ∧
    SlabDomains h h' hreach hreach' b c (D + (c - c % D)) ((N + 4) * b) p p' Q ∧
    SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c (D + (c - c % D))
      ((N + 4) * b) (l - (p + (c + N * b + 1) + 1)) (l' - (p' + (c + N * b + 1) + 1))
      (fun u s => -Q u s) ∧
    (∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      (h.board e hreach).arm u (l - c) = -Q u ((c : ZMod b) - e) ∧
      (h'.board e hreach').arm u (l' - c) = -Q u ((c : ZMod b) - e)) ∧
    (∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      (h.rot.board e (reach_rot hreach)).arm u (l - c) = Q u ((c : ZMod b) - e) ∧
      (h'.rot.board e (reach_rot hreach')).arm u (l' - c) = Q u ((c : ZMod b) - e)) ∧
    (∀ i j : ℤ, Near b N i → (c % D : ℕ) < j - i → j - i ≤ c →
      winDiff h h' hreach hreach' p p' i j ≠ 0 → (D' : ℤ) ∣ i ∧ (D' : ℤ) ∣ c - j) ∧
    OpeningShort (Near b N) b c (winDiff h h' hreach hreach' p p') D ∧
    OpeningShort (Near b N) b c (turned (c + N * b) (winDiff h h' hreach hreach' p p')) D ∧
    BoundarySites b c D ((N + 2) * b) (winDiff h h' hreach hreach' p p') ∧
    BoundarySites b c D ((N + 2) * b)
      (turned (c + N * b) (winDiff h h' hreach hreach' p p'))

/-- The turn about `(c + N b) / 2` carries heads to heads and slabs to slabs. -/
theorem inner_turn (cb : c < b) {i j : ℤ} (hij : Inner b c i j) :
    Inner b c (((c + N * b : ℕ) : ℤ) - j) (((c + N * b : ℕ) : ℤ) - i) := by
  obtain ⟨le, hij⟩ := hij
  have bZ : (b : ℤ) ≠ 0 := by omega
  have dm := Int.emod_add_mul_ediv i b
  have m0 := Int.emod_nonneg i bZ
  have mb := Int.emod_lt_of_pos i (show (0 : ℤ) < b by omega)
  have shape : ∀ r : ℤ, 0 ≤ r → r < b →
      (∃ q : ℤ, ((c + N * b : ℕ) : ℤ) - j = r + b * q) → (((c + N * b : ℕ) : ℤ) - j) % b = r := by
    rintro r r0 rb ⟨q, hq⟩
    rw [hq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt r0 rb]
  refine ⟨by omega, ?_⟩
  rcases hij with ⟨i0, jc⟩ | ⟨ic, jb⟩
  · have e := shape (c - (j - i + i % b)) (by omega) (by omega)
      ⟨N - i / b, by
        have : (b : ℤ) * ((N : ℤ) - i / b) = ((N * b : ℕ) : ℤ) - b * (i / b) := by
          push_cast; ring
        omega⟩
    left
    rw [e]
    omega
  · have e := shape (b + c - (j - i + i % b)) (by omega) (by omega)
      ⟨N - i / b - 1, by
        have : (b : ℤ) * ((N : ℤ) - i / b - 1) = ((N * b : ℕ) : ℤ) - b * (i / b) - b := by
          push_cast; ring
        omega⟩
    right
    rw [e]
    omega

/-- **The internal comparisons over all periods.** -/
theorem internal_vanish_global [NeZero b]
    (I : GlobalInputs h h' hreach hreach' b c d N p p' Q) {i j : ℤ} (nr : Near b N i)
    (hij : Inner b c i j) :
    winDiff h h' hreach hreach' p p' i j = 0 := by
  obtain ⟨hQ, cb, growth, letters, phase, phase', supp, base, steps⟩ := I
  set Δ := winDiff h h' hreach hreach' p p' with hΔ
  have hb : 0 < b := by omega
  have bZ : (b : ℤ) ≠ 0 := by omega
  set K := c + N * b with hK
  set Δ' := turned K Δ with hΔ'
  set M := (N + 2) * b with hM
  have MN : M = N * b + 2 * b := by rw [hM, add_mul]
  have n4 : (N + 4) * b = N * b + 4 * b := add_mul _ _ _
  suffices grid : ∀ D, SlabStep b d c e Q D → PGrid (Near b N) b c Δ D by
    by_contra ne
    have bi := (grid b growth i j nr hij ne).1
    have := Int.emod_eq_zero_of_dvd bi
    rcases hij.2 with ⟨a, -⟩ | ⟨a, -⟩ <;> omega
  intro D0' hD0
  induction hD0 with
  | base => exact base
  | @succ D D' hD hs grid =>
    intro i j nr hij ne
    obtain ⟨Di, Dj⟩ := grid i j nr hij ne
    have i0 := Int.emod_nonneg i bZ
    have ib := Int.emod_lt_of_pos i (show (0 : ℤ) < b by omega)
    have ipos : 0 < i % b := by rcases hij.2 with ⟨a, -⟩ | ⟨a, -⟩ <;> omega
    have le := hij.1
    obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
    have D0 : 0 < D := Nat.pos_of_dvd_of_pos Db hb
    have DbZ : (D : ℤ) ∣ b := Int.natCast_dvd_natCast.2 Db
    have Dim : (D : ℤ) ∣ i % b := by
      rw [Int.emod_def]
      exact dvd_sub Di (dvd_mul_of_dvd_left DbZ _)
    have ltD : D < b := by
      have := Int.le_of_dvd ipos Dim
      omega
    have DD : 2 * D ≤ b := by
      obtain ⟨q, hq⟩ := Db
      rcases q with _ | _ | q
      · omega
      · omega
      rw [hq, mul_comm 2 D]
      exact Nat.mul_le_mul_left D (by omega)
    obtain ⟨eρ, S, T, free, free', higher, row0, row0', bs, bs'⟩ := steps D D' hD hs ltD grid
    have heD : e < D := hQ.e_lt.trans_le (Nat.le_of_dvd D0 dD)
    set ρ := c % D with hρ
    have ρD : ρ < D := Nat.mod_lt _ D0
    have ρc : ρ ≤ c := Nat.mod_le _ _
    have Dρ : (D : ℤ) ∣ (c : ℤ) - ρ := by
      rw [← Nat.cast_sub ρc]
      exact Int.natCast_dvd_natCast.2 (Nat.dvd_sub_mod c)
    have DK : (D : ℤ) ∣ (K : ℤ) - c := by
      rw [hK]
      push_cast
      rw [add_sub_cancel_left]
      exact dvd_mul_of_dvd_right DbZ _
    have D'b : (D' : ℤ) ∣ b := Int.natCast_dvd_natCast.2 hs.dvd_b
    have D'K : (D' : ℤ) ∣ (K : ℤ) - c := by
      rw [hK]
      push_cast
      rw [add_sub_cancel_left]
      exact dvd_mul_of_dvd_right D'b _
    have DD' : (D : ℤ) ∣ D' := Int.natCast_dvd_natCast.2 hs.dvd
    have room := S.room
    have low := S.low
    have Tlow := T.low
    have Tlow' := T.low'
    have room' := S.room'
    have Kl : p + K + 2 ≤ l := by omega
    have Kl' : p' + K + 2 ≤ l' := by omega
    have turn : winDiff h.rot h'.rot (reach_rot hreach) (reach_rot hreach')
        (l - (p + (K + 1) + 1)) (l' - (p' + (K + 1) + 1)) (e := e) = Δ' :=
      winDiff_rot (by omega) (by omega)
    have phaseT : ∀ {m q : ℕ} {E : Diagram}, HeadCuts E m b c → ((q + 1 : ℕ) : ZMod b) = 0 →
        q + K + 2 ≤ m → ((m - (q + (K + 1) + 1) + 1 : ℕ) : ZMod b) = 0 := by
      intro m q E H hq le
      have hm : (m : ZMod b) = c := by
        obtain ⟨t, ht⟩ := H.form
        rw [ht]
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      have hK' : (K : ZMod b) = c := by
        rw [hK]
        push_cast
        rw [ZMod.natCast_self, mul_zero, add_zero]
      have e1 : m - (q + (K + 1) + 1) + 1 + (q + 1) + K = m := by omega
      have := congrArg (Nat.cast : ℕ → ZMod b) e1
      rw [Nat.cast_add, Nat.cast_add, hq, add_zero, hK', hm] at this
      linear_combination this
    -- entries of reach larger than `c`
    have high : ∀ i j : ℤ, Near b N i → (c : ℤ) < j - i → Δ i j = 0 := by
      intro i j ni big
      by_contra nz
      obtain ⟨a, a'⟩ := supp i j ni (by omega) nz
      refine nz ?_
      have H := ent_high_eq (h := h) (h' := h') (hreach := hreach) (hreach' := hreach')
        S.cuts S.cuts' cb S.slabs (x := (p : ℤ) + 1 + i) (x' := (p' : ℤ) + 1 + i) (r := j - i)
        (by
          have t := congrArg (fun z : ZMod b => z + (i : ZMod b)) (phase.trans phase'.symm)
          push_cast at t ⊢
          exact t) big (by omega) (by omega) (by omega) (by omega)
      unfold Δ winDiff
      rw [show (p : ℤ) + 1 + j = (p : ℤ) + 1 + i + (j - i) by ring,
        show (p' : ℤ) + 1 + j = (p' : ℤ) + 1 + i + (j - i) by ring]
      exact sub_eq_zero.2 H
    have back : ∀ i j : ℤ, Δ' i j = Δ (K - j) (K - i) := fun _ _ => rfl
    have Kc : (K : ℤ) = c + ((N * b : ℕ) : ℤ) := by rw [hK, Nat.cast_add]
    have Mc : (M : ℤ) = ((N * b : ℕ) : ℤ) + 2 * b := by
      rw [MN]
      push_cast
      ring
    have n4' : (((N + 4) * b : ℕ) : ℤ) = ((N * b : ℕ) : ℤ) + 4 * b := by
      rw [n4]
      push_cast
      ring
    have Nb0 : (0 : ℤ) ≤ ((N * b : ℕ) : ℤ) := Int.natCast_nonneg _
    have high' : ∀ i j : ℤ, -(b : ℤ) ≤ i → i < ((N * b : ℕ) : ℤ) + 4 * b → (c : ℤ) < j - i →
        j - i < 3 * b → Δ' i j = 0 := fun i j lo hi big small =>
      high _ _ ⟨by omega, by omega⟩ (by omega)
    have suppΔ : ∀ i j : ℤ, -(b : ℤ) ≤ j - i → j - i ≤ c → -(3 * b : ℤ) ≤ i →
        i < ((N * b : ℕ) : ℤ) + 4 * b → Δ i j ≠ 0 → 0 ≤ i ∧ i < M := by
      intro i j reach _ lo hi nz
      obtain ⟨a, a'⟩ := supp i j ⟨by omega, by omega⟩ reach nz
      omega
    have supp' : ∀ i j : ℤ, -(b : ℤ) ≤ j - i → j - i ≤ c → -(3 * b : ℤ) ≤ i →
        i < ((N * b : ℕ) : ℤ) + 4 * b → Δ' i j ≠ 0 → 0 ≤ i ∧ i < M := by
      intro i j reach small lo hi nz
      obtain ⟨a, a'⟩ := supp (K - j) (K - i) ⟨by omega, by omega⟩ (by omega) nz
      omega
    have grid' : PGrid (fun i => -(b : ℤ) ≤ i ∧ i < M + b) b c Δ' D := by
      intro i j ri hij nz
      have H := inner_turn (N := N) cb hij
      rw [← hK] at H
      have small : j - i < b := by
        have i0' := Int.emod_nonneg i bZ
        rcases hij.2 with ⟨a, t⟩ | ⟨a, t⟩ <;> omega
      have le' := hij.1
      obtain ⟨a, a'⟩ := grid _ _ ⟨by omega, by omega⟩ H nz
      have e1 := dvd_sub a' DK
      rw [show (c : ℤ) - (K - i) - (K - c) = i - 2 * (K - c) by ring,
        dvd_sub_left (dvd_mul_of_dvd_right DK 2)] at e1
      have e2 := dvd_sub a DK
      rw [show (K : ℤ) - j - (K - c) = c - j by ring] at e2
      exact ⟨e1, e2⟩
    have higherT : ∀ i j : ℤ, -(b : ℤ) ≤ i → i < ((N * b : ℕ) : ℤ) + 4 * b → (ρ : ℤ) < j - i →
        j - i ≤ c → Δ' i j ≠ 0 → (D' : ℤ) ∣ i ∧ (D' : ℤ) ∣ c - j := by
      intro i j lo hi far near' nz
      obtain ⟨a, a'⟩ := higher (K - j) (K - i) ⟨by omega, by omega⟩ (by omega) (by omega) nz
      have e1 := dvd_sub a' D'K
      rw [show (c : ℤ) - (K - i) - (K - c) = i - 2 * (K - c) by ring,
        dvd_sub_left (dvd_mul_of_dvd_right D'K 2)] at e1
      have e2 := dvd_sub a D'K
      rw [show (K : ℤ) - j - (K - c) = c - j by ring] at e2
      exact ⟨e1, e2⟩
    -- the opening rows, longer reaches from the nested entries
    have opening : ∀ (Γ : ℤ → ℤ → HField), OpeningShort (Near b N) b c Γ D →
        (∀ i j : ℤ, -(b : ℤ) ≤ i → i < ((N * b : ℕ) : ℤ) + 4 * b → (ρ : ℤ) < j - i →
          j - i ≤ c → Γ i j ≠ 0 → (D' : ℤ) ∣ i ∧ (D' : ℤ) ∣ c - j) →
        OpeningRow (fun i => -(b : ℤ) ≤ i ∧ i < M + b) b c Γ D := by
      intro Γ short hi i j ri i0' le' lt off
      by_cases s : j < i + (ρ : ℕ)
      · exact short i j ⟨by omega, by omega⟩ i0' le' s
      by_contra nz
      have far : (ρ : ℤ) < j - i := by
        refine lt_of_le_of_ne (by omega) fun eq => off ?_
        have Di' : (D : ℤ) ∣ i := DbZ.trans (Int.dvd_of_emod_eq_zero i0')
        rw [show (c : ℤ) - j = (c - ρ) - i by omega]
        exact dvd_sub Dρ Di'
      exact off (DD'.trans (hi i j ri.1 (by omega) far (by omega) nz).2)
    -- `eq:shorter-response`, for the pair and its turn
    have one := shorter_of_domains (M := M) S cb phase phase' Db DD D0 (by omega)
      (fun i j ri => grid i j ⟨by omega, by omega⟩)
      (opening Δ row0 fun i j lo hi far near' nz =>
        higher i j ⟨by omega, by omega⟩ far near' nz)
      (fun i j i0' iM far near' nz =>
        DD'.trans (higher i j ⟨by omega, by omega⟩ far near' nz).1)
      (fun i j i0' iM big _ => high i j ⟨by omega, by omega⟩ big)
    have other := shorter_of_domains (M := M) T cb (phaseT S.cuts phase Kl)
      (phaseT S.cuts' phase' Kl') Db DD D0 (by omega)
      (by rw [turn]; exact grid') (by rw [turn]; exact opening Δ' row0' higherT)
      (by
        rw [turn]
        exact fun i j i0' iM far near' nz =>
          DD'.trans (higherT i j (by omega) (by omega) far near' nz).1)
      (by
        rw [turn]
        exact fun i j i0' iM big small => high' i j (by omega) (by omega) big small)
    rw [turn] at other
    set resp := responses b c D M K Δ with hresp
    -- a response of a row off `D`, as a member of the family
    have member : ∀ (Γ : ℤ → ℤ → HField), BoundarySites b c D M Γ → ∀ i : ℤ, 0 ≤ i → i < M →
        0 < (i % D).toNat → Γ i (i - i % D + ρ) ≠ 0 →
        ∃ z : Sitez b c D M, Γ (z.1 + ((i % D).toNat : ℕ)) (z.1 + (ρ : ℕ)) ≠ 0 := by
      intro Γ bsite i i0 iM α0 nz
      have DZ : (D : ℤ) ≠ 0 := by omega
      have n0 := Int.emod_nonneg i DZ
      have nD := Int.emod_lt_of_pos i (show (0 : ℤ) < D by omega)
      have dm := Int.emod_add_mul_ediv i D
      have q0 : 0 ≤ (D : ℤ) * (i / D) :=
        mul_nonneg (by omega) (Int.ediv_nonneg i0 (by omega))
      obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = i - i % D :=
        ⟨(i - i % D).toNat, by omega⟩
      have Dz : D ∣ z := Int.natCast_dvd_natCast.1 ⟨i / D, by omega⟩
      have e1 : (z : ℤ) + ((i % D).toNat : ℕ) = i := by omega
      have e2 : (z : ℤ) + (ρ : ℕ) = i - i % D + ρ := by omega
      have nz' : Γ (z + ((i % D).toNat : ℕ)) (z + (ρ : ℕ)) ≠ 0 := by rwa [e1, e2]
      have off : ¬(z % b = 0 ∨ z % b = c - ρ) := fun c' =>
        nz' (bsite z (i % D).toNat (by omega) Dz c' α0 (by omega))
      rw [not_or] at off
      exact ⟨⟨z, by omega, Dz, off.1, off.2⟩, nz'⟩
    -- both least residues
    have two : ∀ (i j : ℤ) (a : ℕ), a < D → j + a = i + (ρ : ℕ) → 0 ≤ i → i < M →
        ¬(D : ℤ) ∣ i →
        (Δ i j ≠ 0 ∨ Δ' i j ≠ 0) → (i % D).toNat ≤ a ∧
          (0 < (i % D).toNat → ∃ y, resp y (i % D).toNat ≠ 0) ∧
          (0 < a - (i % D).toNat → ∃ y, resp y (a - (i % D).toNat) ≠ 0) := by
      intro i j a aD ha i0 iM off nz
      have DZ : (D : ℤ) ≠ 0 := by omega
      have n0 := Int.emod_nonneg i DZ
      have nD := Int.emod_lt_of_pos i (show (0 : ℤ) < D by omega)
      -- the column residue
      have col : (i % D).toNat ≤ a → ((K : ℤ) - j) % D = (a - (i % D).toNat : ℕ) := by
        intro le
        have modeq : (K : ℤ) - j ≡ ((a - (i % D).toNat : ℕ) : ℤ) [ZMOD D] := by
          refine Int.modEq_iff_dvd.2 ?_
          have e1 : ((a - (i % D).toNat : ℕ) : ℤ) - ((K : ℤ) - j)
              = D * (i / D) - ((K : ℤ) - c) - ((c : ℤ) - ρ) := by
            have := Int.emod_add_mul_ediv i D
            omega
          rw [e1]
          exact dvd_sub (dvd_sub (dvd_mul_right _ _) DK) Dρ
        exact modeq.eq.trans (Int.emod_eq_of_lt (by omega) (by omega))
      have colOff : 0 < a - (i % D).toNat → (i % D).toNat ≤ a → ¬(D : ℤ) ∣ (K : ℤ) - j := by
        intro q le dv
        have := col le
        rw [Int.emod_eq_zero_of_dvd dv] at this
        omega
      rcases nz with nz | nz
      · obtain ⟨le, r⟩ := one a i j aD ha off i0 iM nz
        refine ⟨le, fun q => ?_, fun q => ?_⟩
        · obtain ⟨z, hz⟩ := member Δ bs i i0 iM q r
          exact ⟨.inl z, hz⟩
        have nz' : Δ' ((K : ℤ) - j) ((K : ℤ) - i) ≠ 0 := by
          rwa [back, sub_sub_cancel, sub_sub_cancel]
        have small : j - i ≤ c := by omega
        obtain ⟨u0, uM⟩ := supp' ((K : ℤ) - j) ((K : ℤ) - i) (by omega) (by omega) (by omega)
          (by omega) nz'
        obtain ⟨-, r'⟩ := other a ((K : ℤ) - j) ((K : ℤ) - i) aD (by omega) (colOff q le) u0 uM
          nz'
        have α := col le
        obtain ⟨z, hz⟩ := member Δ' bs' ((K : ℤ) - j) u0 uM (by rw [α, Int.toNat_natCast]; exact q)
          r'
        rw [α, Int.toNat_natCast] at hz
        exact ⟨.inr z, hz⟩
      · obtain ⟨le, r⟩ := other a i j aD ha off i0 iM nz
        refine ⟨le, fun q => ?_, fun q => ?_⟩
        · obtain ⟨z, hz⟩ := member Δ' bs' i i0 iM q r
          exact ⟨.inr z, hz⟩
        have nz' : Δ ((K : ℤ) - j) ((K : ℤ) - i) ≠ 0 := nz
        obtain ⟨u0, uM⟩ := suppΔ ((K : ℤ) - j) ((K : ℤ) - i) (by omega) (by omega) (by omega)
          (by omega) nz'
        obtain ⟨-, r'⟩ := one a ((K : ℤ) - j) ((K : ℤ) - i) aD (by omega) (colOff q le) u0 uM
          nz'
        have α := col le
        obtain ⟨z, hz⟩ := member Δ bs ((K : ℤ) - j) u0 uM
          (by rw [α, Int.toNat_natCast]; exact q) r'
        rw [α, Int.toNat_natCast] at hz
        exact ⟨.inl z, hz⟩
    -- the rows of all sites
    have rows : Slab.RowEquations c e D D' Q
        (fun y : Sitez b c D M ⊕ Sitez b c D M => Sum.elim (·.1) (·.1) y) resp := by
      have site : ∀ z : Sitez b c D M, z.1 % b < b ∧ 0 < z.1 % b ∧ D ∣ z.1 % b
          ∧ z.1 % b + z.1 / b * b = z.1 ∧ z.1 / b * b + 2 * b ≤ (N + 4) * b := by
        intro z
        obtain ⟨zM, Dz, z0, -⟩ := z.2
        have zd := Nat.mod_add_div' z.1 b
        have le : z.1 / b * b ≤ z.1 := Nat.div_mul_le_self _ _
        exact ⟨Nat.mod_lt _ hb, Nat.pos_of_ne_zero z0, (Nat.dvd_mod_iff Db).2 Dz, zd, by omega⟩
      refine ⟨fun y => ?_, fun y => ?_, ?_⟩
      · rcases y with y | y <;> exact y.2.2.1
      · rcases y with y | y <;> exact site_column_ne_zero cb y
      intro y k k0 kD
      have shiftD : ∀ s : ℕ, (b : ℕ) ∣ s → ∀ i : ℤ, (D : ℤ) ∣ i + s ↔ (D : ℤ) ∣ i :=
        fun s bs i => dvd_add_left (Int.natCast_dvd_natCast.2 (Db.trans bs))
      have shiftD' : ∀ s : ℕ, (b : ℕ) ∣ s → (D' : ℤ) ∣ (s : ℤ) := fun s bs =>
        Int.natCast_dvd_natCast.2 (hs.dvd_b.trans bs)
      have emodD : ∀ s : ℕ, b ∣ s → ∀ i : ℤ, (i + s) % (D : ℤ) = i % D := by
        intro s bs i
        have := Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.2 (Db.trans bs))
        rw [Int.add_emod, this, add_zero, Int.emod_emod]
      have phaseS : ∀ {q s : ℕ}, ((q + 1 : ℕ) : ZMod b) = 0 → b ∣ s →
          ((q + s + 1 : ℕ) : ZMod b) = 0 := by
        intro q s hq bs
        rw [show q + s + 1 = q + 1 + s by omega, Nat.cast_add, hq,
          (ZMod.natCast_eq_zero_iff _ _).2 bs, add_zero]
      -- the data of one site in one orientation
      have orient : ∀ {E E' H₀ H₁ : Diagram} {m m' q q' : ℕ} {g : Coequal E H₀ m}
          {g' : Coequal E' H₁ m'}
          {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0}
          {gr' : ∀ i j, i + j + e < m' → SkewExistenceAyb.ent g'.xM i j = 0}
          {R : ℕ → ZMod b → HField} (hR : SlabLists b d c e R)
          (U : SlabDomains g g' gr gr' b c (D + (c - c % D)) ((N + 4) * b) q q' R)
          (freeU : ∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
            (g.board e gr).arm u (m - c) = -R u ((c : ZMod b) - e) ∧
            (g'.board e gr').arm u (m' - c) = -R u ((c : ZMod b) - e))
          (lettersR : ∀ v < b, ∀ z : ZMod b, ∀ t : ℕ, b + v < t → dh t.toPNat' (R v z) = 0)
          (ph : ((q + 1 : ℕ) : ZMod b) = 0) (ph' : ((q' + 1 : ℕ) : ZMod b) = 0)
          (Γ : ℤ → ℤ → HField) (hΓ : winDiff g g' gr gr' q q' = Γ)
          (hi : ∀ i j : ℤ, -(b : ℤ) ≤ i → i < ((N * b : ℕ) : ℤ) + 4 * b → (ρ : ℤ) < j - i →
            j - i ≤ c → Γ i j ≠ 0 →
            (D' : ℤ) ∣ i ∧ (D' : ℤ) ∣ c - j)
          (sh : ∀ (i j : ℤ) (a : ℕ), a < D → j + a = i + (ρ : ℕ) → 0 ≤ i → i < M →
            ¬(D : ℤ) ∣ i → Γ i j ≠ 0 → (i % D).toNat ≤ a ∧
              (0 < (i % D).toNat → ∃ y, resp y (i % D).toNat ≠ 0) ∧
              (0 < a - (i % D).toNat → ∃ y, resp y (a - (i % D).toNat) ≠ 0))
          (supΓ : ∀ i j : ℤ, -(b : ℤ) ≤ j - i → j - i ≤ c → -(3 * b : ℤ) ≤ i →
            i < ((N * b : ℕ) : ℤ) + 4 * b → Γ i j ≠ 0 → 0 ≤ i ∧ i < M)
          (z : Sitez b c D M) (r : ℕ → HField)
          (hr : ∀ u ≤ k, Γ ((z.1 : ℤ) + k - u) ((z.1 : ℤ) + (ρ : ℕ)) = r (k - u)),
          ∃ (μ : ℕ) (zz : ℕ → HField) (mm : ℕ → ZMod b → HField),
            (ρ : ℤ) - e ≤ μ ∧
            (∀ u ≤ k, zz u = r (k - u)) ∧
            (∀ u < b, k < u → zz u ≠ 0 → (D' : ℤ) ∣ (z.1 : ℤ) + k - u) ∧
            (∀ u ≤ k, ∀ s : ZMod b, mm u s ≠ 0 →
              (s + (k : ZMod b)).val % D + (-s - (u : ZMod b)).val % D = k - u ∧
              (0 < (s + (k : ZMod b)).val % D →
                ∃ y, resp y ((s + (k : ZMod b)).val % D) ≠ 0) ∧
              (0 < (-s - (u : ZMod b)).val % D →
                ∃ y, resp y ((-s - (u : ZMod b)).val % D) ≠ 0)) ∧
            (∀ s : ZMod b, s + (k : ZMod b) ∉ H b D →
              (∀ j, j + μ ≤ k → s ≠ (((ρ : ℤ) - e - k + j : ℤ) : ZMod b)) →
              0 = firstSum R zz (fun u => (z.1 : ZMod b) + k - u) s
                + ∑ u ∈ range (k + 1),
                    mm u s * (R u ((z.1 : ZMod b) + (ρ : ZMod b) - e) + R u s)) := by
        intro E E' H₀ H₁ m m' q q' g g' gr gr' R hR U freeU lettersR ph ph' Γ hΓ hi sh supΓ z r hr
        obtain ⟨xb, x0, Dx, split, fits⟩ := site z
        set x := z.1 % b with hx
        set s := z.1 / b * b with hsdef
        have bs : b ∣ s := dvd_mul_left _ _
        have cast : (z.1 : ℤ) = x + s := by exact_mod_cast split.symm
        have castZ : (z.1 : ZMod b) = x := by
          rw [← split, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 bs, add_zero]
        have W : ∀ i j : ℤ, winDiff g g' gr gr' (q + s) (q' + s) i j = Γ (i + s) (j + s) :=
          fun i j => by rw [winDiff_shift, hΓ]
        have xa : x ≠ c - c % D := z.2.2.2.2
        have sZ : (s : ℤ) + b ≤ ((N * b : ℕ) : ℤ) + 2 * b := by
          have : s + b ≤ (N + 2) * b := by
            have zM := z.2.1
            have : s ≤ (N + 1) * b := by
              refine Nat.mul_le_mul_right b (Nat.lt_succ_iff.1 ?_)
              exact (Nat.div_lt_iff_lt_mul hb).2 (by simpa [hM] using zM)
            rw [show (N + 2) * b = (N + 1) * b + b by rw [Nat.succ_mul]]
            omega
          rw [← hM] at this
          have := Int.ofNat_le.2 this
          push_cast at this ⊢
          omega
        have out := rows_of_orientation (D' := D') (resp := resp) hR (U.shift fits) freeU lettersR
          (phaseS ph bs) (phaseS ph' bs) cb Db hs.dvd ltD heD eρ
          (fun i j lo hi' far near nz => by
            rw [W] at nz
            obtain ⟨a, a'⟩ := hi (i + s) (j + s) (by omega) (by omega) (by omega) (by omega)
              nz
            refine ⟨(dvd_add_left (shiftD' s bs)).1 a, ?_⟩
            have := dvd_add a' (shiftD' s bs)
            rwa [show (c : ℤ) - (j + s) + s = c - j by ring] at this)
          (fun i j a aD ha i0 _ off nz => by
            rw [W] at nz
            have off' : ¬(D : ℤ) ∣ i + s := fun c' => off ((shiftD s bs i).1 c')
            obtain ⟨a0, a1⟩ := supΓ (i + s) (j + s) (by omega) (by omega) (by omega) (by omega)
              nz
            have := sh (i + s) (j + s) a aD (by omega) a0 a1 off' nz
            rwa [emodD s bs] at this)
          x0 xb Dx xa kD (r := r) (fun u uk => by
            rw [W, ← hr u uk]
            congr 1 <;> omega)
        obtain ⟨μ, zz, mm, hμ, hz, high, second, eqn⟩ := out
        refine ⟨μ, zz, mm, hμ, hz, fun u ub ku nz => ?_, second, fun s0 a1 a2 => ?_⟩
        · have := dvd_add (high u ub ku nz) (shiftD' s bs)
          rwa [show (x : ℤ) + k - u + s = (z.1 : ℤ) + k - u by omega] at this
        · rw [castZ]
          exact eqn s0 a1 a2
      rcases y with z | z
      · exact orient hQ S free letters phase phase' Δ rfl
          (fun i j lo hi far near' nz => higher i j ⟨by omega, by omega⟩ far near' nz)
          (fun i j a aD ha i0 iM off nz => two i j a aD ha i0 iM off (Or.inl nz)) suppΔ
          z (resp (.inl z)) fun u uk => by
            change _ = Δ ((z.1 : ℤ) + (k - u : ℕ)) ((z.1 : ℤ) + (ρ : ℕ))
            rw [Nat.cast_sub uk, add_sub_assoc]
      · obtain ⟨μ, zz, mm, hμ, hz, high1, second, eqn⟩ := orient hQ.neg T
          (fun u ub u0 z0 => by
            obtain ⟨a, a'⟩ := free' u ub u0 z0
            exact ⟨a.trans (neg_neg _).symm, a'.trans (neg_neg _).symm⟩)
          (fun v vb z0 t ht => by rw [dh_neg, letters v vb z0 t ht, neg_zero])
          (phaseT S.cuts phase Kl) (phaseT S.cuts' phase' Kl') Δ' turn higherT
          (fun i j a aD ha i0 iM off nz => two i j a aD ha i0 iM off (Or.inr nz)) supp'
          z (resp (.inr z)) fun u uk => by
            change _ = Δ' ((z.1 : ℤ) + (k - u : ℕ)) ((z.1 : ℤ) + (ρ : ℕ))
            rw [Nat.cast_sub uk, add_sub_assoc]
        refine ⟨μ, zz, mm, hμ, hz, high1, second, fun s0 a1 a2 => ?_⟩
        have E := eqn s0 a1 a2
        have n1 : firstSum (fun u s => -Q u s) zz (fun u => (z.1 : ZMod b) + k - u) s0
            = -firstSum Q zz (fun u => (z.1 : ZMod b) + k - u) s0 := by
          unfold firstSum
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun u _ => by ring
        have n2 : ∑ u ∈ range (k + 1), mm u s0
              * (-Q u ((z.1 : ZMod b) + (ρ : ZMod b) - e) + -Q u s0)
            = -∑ u ∈ range (k + 1), mm u s0
              * (Q u ((z.1 : ZMod b) + (ρ : ZMod b) - e) + Q u s0) := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun u _ => by ring
        rw [n1, n2, ← neg_add, eq_comm, neg_eq_zero] at E
        exact E.symm
    -- the corners go to the next step
    have corner : i + ρ ≤ j := by
      by_contra lt
      have : (D : ℤ) ∣ i + ρ - j := by
        have e1 : i + (ρ : ℤ) - j = ((c : ℤ) - j) + i - ((c : ℤ) - ρ) := by ring
        rw [e1]
        exact dvd_sub (dvd_add Dj Di) Dρ
      have := Int.le_of_dvd (by omega) this
      omega
    rcases corner.lt_or_eq with far | near
    · by_cases big : (c : ℤ) < j - i
      · exact absurd (high i j nr big) ne
      exact higher i j nr (by omega) (by omega) ne
    have row := positioned_row hQ hD hs rows
    obtain ⟨a, a'⟩ := supp i j nr (by omega) ne
    obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = i := ⟨i.toNat, by omega⟩
    have xm : ((x % b : ℕ) : ℤ) = i % b := by rw [Int.natCast_emod, hx]
    have xsite : x < M ∧ D ∣ x ∧ x % b ≠ 0 ∧ x % b ≠ c - c % D := by
      refine ⟨by omega, Int.natCast_dvd_natCast.1 (hx ▸ Di), by omega, fun q => ?_⟩
      have : i % b = (c : ℤ) - ρ := by omega
      rcases hij.2 with ⟨-, t⟩ | ⟨t, -⟩ <;> omega
    refine ⟨?_, ?_⟩
    · rw [← hx]
      refine Int.natCast_dvd_natCast.2 (row.2 (.inl ⟨x, xsite⟩) ?_)
      change Δ (x + (0 : ℕ)) (x + (ρ : ℕ)) ≠ 0
      rw [Nat.cast_zero, add_zero, hx, near]
      exact ne
    · -- the turned corner
      have turned0 : Δ' ((K : ℤ) - j) ((K : ℤ) - i) ≠ 0 := by
        rwa [back, sub_sub_cancel, sub_sub_cancel]
      have small : j - i ≤ c := by omega
      obtain ⟨u0, uM⟩ := supp' ((K : ℤ) - j) ((K : ℤ) - i) (by omega) (by omega) (by omega)
        (by omega) turned0
      obtain ⟨y, hy⟩ : ∃ y : ℕ, (y : ℤ) = (K : ℤ) - j := ⟨((K : ℤ) - j).toNat, by omega⟩
      have Hturn := inner_turn (N := N) cb hij
      rw [← hK, ← hy] at Hturn
      have ym : ((y % b : ℕ) : ℤ) = (y : ℤ) % b := Int.natCast_emod _ _
      have Dy : (D : ℤ) ∣ y := by
        rw [hy, show (K : ℤ) - j = (K - c) + (c - j) by ring]
        exact dvd_add DK Dj
      have ysite : y < M ∧ D ∣ y ∧ y % b ≠ 0 ∧ y % b ≠ c - c % D := by
        have ypos : (0 : ℤ) < (y : ℤ) % b := by
          rcases Hturn.2 with ⟨t, -⟩ | ⟨t, -⟩ <;> omega
        refine ⟨by omega, Int.natCast_dvd_natCast.1 Dy, by omega, fun q => ?_⟩
        have e1 : (y : ℤ) % b = (c : ℤ) - ρ := by omega
        have e2 : (K : ℤ) - i - y = ρ := by omega
        rcases Hturn.2 with ⟨-, t⟩ | ⟨t, -⟩ <;> omega
      have D'y := row.2 (.inr ⟨y, ysite⟩) (by
        change Δ' (y + (0 : ℕ)) (y + (ρ : ℕ)) ≠ 0
        rw [Nat.cast_zero, add_zero, hy, show (K : ℤ) - j + (ρ : ℕ) = K - i by omega]
        exact turned0)
      have := dvd_sub (Int.natCast_dvd_natCast.2 D'y) D'K
      change (D' : ℤ) ∣ (y : ℤ) - (K - c) at this
      rwa [hy, show (K : ℤ) - j - (K - c) = c - j by ring] at this

end SkewExistenceAyb.ClosingInternal
