/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.DomainClosings

/-!
# The diagonal of `eq:free-closing` in every domain

At a free closing column of a domain the diagonal entry is that of the column `c > 0`: by
compensated idempotence at the two closings if `B c ≠ 0`, and from the first identity at reach zero
if `B c = 0`.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes

variable {F G D D' : Diagram} {N b c A C len o : ℕ} {B : ZMod b → HField} {h : Coequal F G N}
  {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k : Coequal D D' len} {kr : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent k.xM i j = 0}

/-- **The diagonal of `eq:free-closing`**: the diagonal entry at a free closing column of a domain
is that of the column `c`. -/
theorem dclosing_diag (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o)
    (G : DiagChain h b c D k.left len o) (c0 : 0 < c) {i : ℕ} (fit : i * b + c + b ≤ len)
    (free : Free D len b c (i * b + c)) :
    (k.board 0 kr).ent (i * b + c : ℕ) (i * b + c : ℕ) = (k.board 0 kr).ent (c : ℕ) (c : ℕ) := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have L := S.facts
  have l : (k.board 0 kr).l = len := rfl
  have lc : (len : ZMod b) = c := L.span
  have N2 := S.two
  set Bd := k.board 0 kr with hBd
  set J := i * b + c with hJ
  have Jz : (J : ZMod b) = c := by
    rw [hJ, Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add]
  have cz : (c : ZMod b) ≠ 0 := zmod_ne_zero_of_lt c0 cb
  have nd : ∀ n : ℕ, (n : ZMod b) ≠ 0 → ¬b ∣ n := fun n ne d =>
    ne ((ZMod.natCast_eq_zero_iff n b).2 d)
  have Bc : B (c : ZMod b) = -B 0 := by
    have := L.odd 0
    rwa [sub_zero] at this
  have armc : ∀ n : ℕ, 0 < n → n < len → (n : ZMod b) = c → Bd.arm 0 n = -B 0 := by
    intro n n0 nN e
    rw [L.diag n n0 (by rw [l]; exact nN) (fun z => absurd z c0.ne'), e, Bc]
  have IH : ∀ T', 0 < T' → T' < b → T' ≠ c → ∀ n, n * b + c + b ≤ len →
      Free D len b c (n * b + c) → ClosedAt k b c T' n := dcv_free_closing H S
  -- the entries of positive reach into a free column are those of the smallest domain
  have canon : ∀ j : ℕ, (j : ZMod b) = c → Free D len b c j → ∀ s : ℕ, 0 < s → j ≤ len →
      Bd.ent ((j : ℤ) - s) j = cv k b c ((j : ℤ) - s) j := by
    intro j jz fj s s0 jl
    refine dboard_eq_cv (by omega) fun p q ep eq pq qN => ?_
    refine draw_none pq qN fun a l pos alN long ap qa => ?_
    exact fj a l pos alN long.le ⟨by omega, by omega⟩
  by_cases B0 : B 0 = 0
  swap
  · -- `B c ≠ 0`: compensated idempotence at the two closings
    have right : ∀ j : ℕ, (j : ZMod b) = c → 0 < j → j + b ≤ len → Free D len b c j → ∀ s, 0 < s →
        Bd.ent j (j + s : ℕ) = 0 := by
      intro j jz j0 jN fj s s0
      have j1 : (j : ZMod b) ≠ 0 := jz.symm ▸ cz
      rcases lt_or_ge len (j + s) with p | p
      · exact ent_past (by rw [l]; exact_mod_cast p)
      have raw : Bd.ent j (j + s : ℕ) = cv k b c j (j + s : ℕ) := by
        refine dboard_eq_cv (by omega) fun p q ep eq pq qN => ?_
        have pj : p = j := by omega
        refine draw_none pq qN fun a l pos alN long ap qa => ?_
        obtain ⟨E, hE⟩ := exists_itemWord k.left pos (by rw [k.span_left]; exact alN)
        obtain ⟨d, -⟩ := wide_alignment S.facts cb H.least hE pos (by omega)
        have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
        have ne : a ≠ j := fun q => j1 (by rw [← q, az])
        exact fj a l pos alN long.le ⟨by omega, by omega⟩
      rw [raw]
      rcases lt_or_ge s b with sb | sb
      swap
      · exact dcv_large S H sb p (Or.inl j1)
      have j2 : (j : ZMod b) + s ≠ c := by
        rw [jz]
        intro e
        exact zmod_ne_zero_of_lt s0 sb (add_left_cancel (e.trans (add_zero _).symm))
      exact dcv_cross H S s0 sb j1 j2 p le_rfl (by omega) (Or.inr jz)
    have left : ∀ s, 0 < s → mulL k kr s J * Bd.ent ((J : ℤ) - s) J
        = mulL k kr s c * Bd.ent ((c : ℤ) - s) c := by
      intro s s0
      rcases lt_or_ge s b with sb | sb
      swap
      · have a : Bd.ent ((J : ℤ) - s) J = 0 := by
          rw [canon J Jz free s s0 (by omega)]
          exact dcv_free S H free sb (by omega)
        rw [a, ent_neg (by omega : (c : ℤ) - s < 0), mul_zero, mul_zero]
      by_cases sc : s = c
      · have z : ∀ y : ℕ, y < len → c ≤ y → ((y - c : ℕ) : ZMod b) = 0 → mulL k kr c y = 0 := by
          intro y yN cy ph
          obtain ⟨q, hk⟩ := (ZMod.natCast_eq_zero_iff (y - c) b).1 ph
          have ey : y = c + q * b := by rw [mul_comm]; omega
          refine Eq.trans (sum_congr rfl fun u hu => ?_) (mulL_self (h := k) (hreach := kr)
            (x := c) (by omega))
          rw [mem_range] at hu
          rw [← hBd]
          congr 1
          rcases Nat.eq_zero_or_pos u with u0 | u0
          · rw [u0, armc y (by omega) yN (by
                rw [ey, Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero]),
              armc c c0 (by omega) rfl]
          rw [ey]
          exact arm_period L u0 (by omega) (by omega) (fun _ _ => nd _ cz) q (by rw [l]; omega)
        rw [sc, z J (by omega) (by omega) (by
              rw [show J - c = i * b by omega, Nat.cast_mul, self, mul_zero]),
          z c (by omega) le_rfl (by rw [Nat.sub_self, Nat.cast_zero]), zero_mul, zero_mul]
      have e : Bd.ent ((J : ℤ) - s) J = Bd.ent ((c : ℤ) - s) c := by
        rw [canon J Jz free s s0 (by omega), canon c rfl (dfree_first S H) s s0 (by omega)]
        exact IH s s0 sb sc i fit free
      rw [e]
      rcases lt_or_ge c s with p | p
      · rw [ent_neg (by omega : (c : ℤ) - s < 0), mul_zero, mul_zero]
      congr 1
      refine sum_congr rfl fun u hu => ?_
      rw [mem_range] at hu
      rw [← hBd]
      congr 1
      rcases Nat.eq_zero_or_pos u with u0 | u0
      · rw [u0, armc J (by omega) (by omega) Jz, armc c c0 (by omega) rfl]
      rw [show J = c + i * b by omega]
      exact arm_period L u0 (by omega) (by omega) (fun _ _ => nd _ cz) i (by rw [l]; omega)
    have e1 := idempotence_entry (h := k) (hreach := kr) (T := 0) (x := J) (by omega)
    have e2 := idempotence_entry (h := k) (hreach := kr) (T := 0) (x := c) (by omega)
    rw [← hBd, ite_eq_left rfl] at e1 e2
    simp only [Nat.add_zero] at e1 e2
    have rsum : ∀ j : ℕ, (j : ZMod b) = c → 0 < j → j + b ≤ len → Free D len b c j →
        ∑ s ∈ range (len + 1), mulR k kr s j * Bd.ent j (j + s : ℕ)
          = mulR k kr 0 j * Bd.ent j j := by
      intro j jz j0 jN fj
      rw [sum_eq_single 0]
      · rw [Nat.add_zero]
      · intro s _ ne
        rw [right j jz j0 jN fj s (Nat.pos_of_ne_zero ne), mul_zero]
      · exact fun n => absurd (mem_range.2 (Nat.succ_pos _)) n
    rw [rsum J Jz (by omega) (by omega) free, sum_range_succ' (fun s => mulL k kr s J
      * Bd.ent ((J : ℤ) - s) J)] at e1
    rw [rsum c rfl c0 (by omega) (dfree_first S H), sum_range_succ' (fun s => mulL k kr s c
      * Bd.ent ((c : ℤ) - s) c)] at e2
    rw [sum_congr rfl fun s _ => left (s + 1) (Nat.succ_pos s)] at e1
    have m0 : ∀ y : ℕ, mulL k kr 0 y = Bd.arm 0 y ∧ mulR k kr 0 y = Bd.arm 0 y := by
      intro y
      simp [mulL, mulR, compW_zero, hBd]
    rw [(m0 J).1, (m0 J).2, armc J (by omega) (by omega) Jz] at e1
    rw [(m0 c).1, (m0 c).2, armc c c0 (by omega) rfl] at e2
    simp only [Nat.cast_zero, sub_zero] at e1 e2
    have E := e1.trans e2.symm
    have z : (2 * B 0) * (Bd.ent J J - Bd.ent c c) = 0 := by linear_combination E
    rcases mul_eq_zero.1 z with w | w
    · exact absurd w (mul_ne_zero two_ne_zero B0)
    · exact sub_eq_zero.1 w
  -- `B c = 0`: the free closing at `T = 0`
  by_contra diff
  rw [← sub_eq_zero] at diff
  have i0 : 0 < i := by
    refine Nat.pos_of_ne_zero fun e => diff ?_
    rw [show J = c by rw [hJ, e, zero_mul, zero_add], sub_self]
  have bJ : b ≤ i * b := Nat.le_mul_of_pos_left b i0
  -- the diagonal entries of the two closings at the offset `t`
  have diagt : ∀ t, 0 < t → t < b → (c : ZMod b) + t ≠ 0 →
      Bd.ent (J + t : ℕ) (J + t : ℕ) = Bd.ent (c + t : ℕ) (c + t : ℕ) := by
    intro t t0 tb priv
    have zk : ((J + t : ℕ) : ZMod b) = c + t := by rw [Nat.cast_add, Jz]
    have zc : ((c + t : ℕ) : ZMod b) = c + t := Nat.cast_add c t
    have ne : (c : ZMod b) + t ≠ c := fun e =>
      zmod_ne_zero_of_lt t0 tb (add_left_cancel (e.trans (add_zero _).symm))
    have aligned : ∀ a l, IsPositiveItem (wordX D) (wordY D) a (a + l) → a + l < len →
        b + c < l → b ∣ a ∧ b ≤ a := by
      intro a l pos alN long
      obtain ⟨E, hE⟩ := exists_itemWord k.left pos (by rw [k.span_left]; exact alN)
      obtain ⟨d, -⟩ := wide_alignment S.facts cb H.least hE pos (by omega)
      have := pos.one_le
      exact ⟨d, Nat.le_of_dvd (by omega) d⟩
    have one : ∀ y : ℕ, 0 < y → y < len → (y : ZMod b) = c + t →
        (∀ a l, IsPositiveItem (wordX D) (wordY D) a (a + l) → a + l < len → b + c < l →
          a < y → y < a + l → y - a < b ∨ a + l - y < b) →
        Bd.ent y y = diagEntry (b + c) F h.left (o + y) := by
      intro y y0 yl yz near
      rw [raw_diag S.facts cb S.two H.least y0 yl (yz.symm ▸ priv) (yz.symm ▸ ne) near]
      exact G y y0 yl (yz.symm ▸ priv) (yz.symm ▸ ne)
    have e1 := one (J + t) (by omega) (by omega) zk fun a l pos alN long ay ya => by
      obtain ⟨-, ba⟩ := aligned a l pos alN long
      have out : ¬(a < J ∧ J ≤ a + l) := free a l pos alN long.le
      have : J ≤ a := by
        by_contra n
        exact out ⟨by omega, by omega⟩
      omega
    have e2 := one (c + t) (by omega) (by omega) zc fun a l pos alN long ay ya => by
      obtain ⟨-, ba⟩ := aligned a l pos alN long
      omega
    rw [e1, e2]
    have az : (o : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.offset
    have c1 : ((o + (J + t) : ℕ) : ZMod b) = c + t := by rw [Nat.cast_add, az, zero_add, zk]
    have c2 : ((o + (c + t) : ℕ) : ZMod b) = c + t := by rw [Nat.cast_add, az, zero_add, zc]
    have Fk := S.fit
    exact diag_class H (by rw [c1, c2]) (c1.symm ▸ priv) (c1.symm ▸ ne) (by omega) (by omega)
  have step : ∀ t, 0 < t → t < b → t ≠ c → (c : ZMod b) + t ≠ 0 →
      B ((c : ZMod b) + t) = B t := by
    intro t t0 tb ct' priv
    have ct : c + t ≠ b := fun e => priv (by rw [← Nat.cast_add, e, self])
    have priv' : (c : ZMod b) - (0 : ℕ) + t ≠ 0 := by simpa using priv
    have higher : ∀ u ∈ range Bd.l, closeTerm Bd 0 t J (u + 1) = closeTerm Bd 0 t c (u + 1) := by
      intro u hu
      rw [mem_range] at hu
      have nh : 0 < c → t ≠ c := fun _ e => ct' e
      have z := dcv_close_higher H S b0 (Ne.symm c0.ne') IH t0 tb.le (fun _ => tb) nh
        (fun _ => tb) priv' fit free (Nat.succ_pos u) (by omega)
      rwa [← dcloseTerm_eq S H b0 t0 tb.le Jz free (by omega) priv' (u + 1) (Or.inr (Nat.succ_pos
          u))
          (fun _ => tb),
        ← dcloseTerm_eq S H b0 t0 tb.le rfl (dfree_first S H) (by omega) priv' (u + 1)
          (Or.inr (Nat.succ_pos u)) (fun _ => tb)] at z
    have expand : ∀ n J' : ℕ, n = J' + t → n ≤ len → J' ≤ len →
        Bd.deriv n (len - J') (len - t)
          = ∑ u ∈ range (len + 1), closeTerm Bd 0 t J' u
            + quadPart Bd.X n (len - J') (len - t) := by
      intro n J' e nl Jl
      have o := Bd.ordered_armsZ (x := (J' : ℤ)) (T := 0) (t := t) (I := n) (J := J') (U := len + 1)
        (by rw [L.zero]; push_cast; omega) (by ring) (by rw [l]; exact nl)
        (by rw [l]; exact Jl) t0 (by rw [l]; omega) (by rw [L.zero, l]; omega)
      rw [l] at o
      rw [o]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      have en : ((J' : ℤ) - (0 : ℕ) + t).toNat = n := by omega
      unfold Board.armsZ closeTerm
      rw [L.zero, en]
      simp only [Nat.cast_zero, sub_zero, add_zero]
      rw [show (n : ℤ) = (J' : ℤ) + t by omega]
    have e1 := expand (J + t) J rfl (by omega) (by omega)
    have e2 := expand (c + t) c rfl (by omega) (by omega)
    have value : Bd.X (J + t) (len - J) = Bd.X (c + t) (len - c) := by
      have val : ∀ m J' : ℕ, m = J' + t → J' ≤ len → Bd.X m (len - J') = Bd.arm t m := by
        intro m J' e Jl
        unfold Board.arm armF
        rw [L.zero, l, ite_eq_left (by omega : m + 0 ≤ len + t),
          show len + t - 0 - m = len - J' by omega]
      rw [val _ J rfl (by omega), val _ c rfl (by omega),
        show J + t = c + t + i * b by omega]
      refine arm_period L t0 tb (by omega) (fun _ e d => ct (by omega)) i (by rw [l]; omega)
    have deriv := L.deriv _ _ _ _ (len - t) value
    -- the quadratic parts
    have quad : ∀ J' : ℕ, (J' : ZMod b) = c → 0 < J' → J' + b ≤ len →
        quadPart Bd.X (J' + t) (len - J') (len - t) = B ((c : ZMod b) + t) * B t := by
      intro J' jz j0 jN
      have q := Bd.quadPart_eq_arms (a := J' + t) (b := len - J') (k := len - t) (m := 0)
        (by rw [L.zero, l]; omega)
      rw [q, sum_range_one]
      have a1 : Bd.arm 0 (J' + t) = B ((c : ZMod b) + t) := by
        rw [L.diag (J' + t) (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'),
          Nat.cast_add, jz]
      have a2 : Bd.arm 0 (len - J') = 0 := by
        have e : ((len - J' : ℕ) : ZMod b) = 0 := by
          rw [Nat.cast_sub (by omega), lc, jz, sub_self]
        rw [L.diag (len - J') (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'), e, B0]
      have a3 : Bd.arm 0 (len - t) = -B t := by
        have e : ((len - t : ℕ) : ZMod b) = c - t := by rw [Nat.cast_sub (by omega), lc]
        rw [L.diag (len - t) (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'), e, L.odd]
      simp only [Nat.sub_zero]
      rw [a1, a2, a3]
      ring
    have quadJ := quad J Jz (by omega) (by omega)
    have quadc := quad c rfl c0 (by omega)
    rw [quadJ] at e1
    rw [quadc] at e2
    have sums := add_right_cancel (e1.symm.trans (deriv.trans e2))
    rw [sum_range_succ', sum_range_succ',
      sum_congr rfl fun u hu => higher u (by rw [mem_range] at hu ⊢; rw [l]; omega)] at sums
    have zeroth := add_left_cancel sums
    -- the term of grade `0`
    have term : ∀ J' : ℕ, (J' : ZMod b) = c → 0 < J' → J' + b ≤ len →
        closeTerm Bd 0 t J' 0 = (B ((c : ZMod b) + t) - B t) * Bd.ent J' J'
          + B t * Bd.ent (J' + t : ℕ) (J' + t : ℕ)
          - B ((c : ZMod b) + t) * Bd.ent ((len : ℤ) - t) ((len : ℤ) - t) := by
      intro J' jz j0 jN
      have a1 : Bd.arm 0 (J' + t) = B ((c : ZMod b) + t) := by
        rw [L.diag (J' + t) (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'),
          Nat.cast_add, jz]
      have a2 : Bd.arm 0 (len - J') = 0 := by
        have e : ((len - J' : ℕ) : ZMod b) = 0 := by
          rw [Nat.cast_sub (by omega), lc, jz, sub_self]
        rw [L.diag (len - J') (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'), e, B0]
      have a3 : Bd.arm 0 (len - t) = -B t := by
        have e : ((len - t : ℕ) : ZMod b) = c - t := by rw [Nat.cast_sub (by omega), lc]
        rw [L.diag (len - t) (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'), e, L.odd]
      unfold closeTerm
      simp only [Nat.cast_zero, sub_zero, add_zero, l]
      rw [show ((J' : ℤ) + t).toNat = J' + t by omega, a1, a2, a3,
        show (J' : ℤ) + t = ((J' + t : ℕ) : ℤ) by omega]
      ring
    rw [term J Jz (by omega) (by omega), term c rfl c0 (by omega)] at zeroth
    have same : B t * Bd.ent (J + t : ℕ) (J + t : ℕ) = B t * Bd.ent (c + t : ℕ) (c + t : ℕ) := by
      rw [diagt t t0 tb priv]
    have z : (B ((c : ZMod b) + t) - B t) * (Bd.ent J J - Bd.ent c c) = 0 := by
      linear_combination zeroth - same
    exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right diff)
  have : NeZero b := ⟨b0.ne'⟩
  have total : ∑ z : ZMod b, (B (c + z) - B z) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addLeft (c : ZMod b)) B
  have Bcc : B ((c : ZMod b) + c) - B c = B (c + -c) - B (-c) := by
    have e1 : (c : ZMod b) + c = c - -c := by ring
    rw [add_neg_cancel, e1, L.odd, Bc, B0, neg_zero]
    ring
  have most : ∀ z : ZMod b, z ≠ -(c : ZMod b) → z ≠ (c : ZMod b) → B (c + z) - B z = 0 := by
    intro z z1 z2
    by_cases z0 : z = 0
    · rw [z0, add_zero, Bc, B0, neg_zero, sub_zero]
    have v0 : 0 < z.val := Nat.pos_of_ne_zero fun e => z0 ((ZMod.val_eq_zero z).1 e)
    have hz : (z.val : ZMod b) = z := ZMod.natCast_zmod_val z
    have priv : (c : ZMod b) + (z.val : ℕ) ≠ 0 := by
      rw [hz]
      exact fun e => z1 (by linear_combination e)
    have := step z.val v0 (ZMod.val_lt z) (fun e => z2 (by rw [← hz, e])) priv
    rw [hz] at this
    rw [this, sub_self]
  have sum : ∑ w ∈ ({-(c : ZMod b), (c : ZMod b)} : Finset (ZMod b)), (B (c + w) - B w) = 0 := by
    rw [← total]
    refine sum_subset (subset_univ _) fun w _ n => ?_
    rw [mem_insert, mem_singleton, not_or] at n
    exact most w n.1 n.2
  have zero : B (c + -c) - B (-(c : ZMod b)) = 0 := by
    by_cases e : -(c : ZMod b) = c
    · rw [e, insert_eq_of_mem (mem_singleton_self _), sum_singleton, Bcc, e] at sum
      rw [e]
      exact sum
    rw [sum_pair e, Bcc] at sum
    have : (2 : HField) * (B (c + -c) - B (-(c : ZMod b))) = 0 := by linear_combination sum
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have all : ∀ z : ZMod b, B (c + z) - B z = 0 := by
    intro z
    by_cases z1 : z = -(c : ZMod b)
    · rw [z1]
      exact zero
    by_cases z2 : z = (c : ZMod b)
    · rw [z2]
      exact Bcc.trans zero
    exact most z z1 z2
  exact cz (H.least c fun z => by
    rw [add_comm]
    exact sub_eq_zero.1 (all z))

end SkewExistenceAyb.CutDomains
