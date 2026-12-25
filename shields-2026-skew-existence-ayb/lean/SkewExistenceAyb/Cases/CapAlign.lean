/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.CapRestriction
import SkewExistenceAyb.Prefix.Growth

/-!
# Alignment at a positive center on the cap comparison (`subsec:cap-read`)

The cap comparison has its leading cycle and full lists at reach `η = c - a`, so
`lem:proper-alignment` applies to the items of both end pieces: from width `d` on they are aligned
at `d`, and above `b + c` at `b`, with both gauges one through `b - 1`.
-/

namespace SkewExistenceAyb.Induction.CapRead

open SkewExistenceAyb SkewGluing SkewRestorationClock SkewRestorationClock.Words
  SkewExistenceAyb.Layers SkewExistenceAyb.Placements SkewExistenceAyb.LeadingCycle Finset
open PowerSeries (coeff)

variable {F G P Zs A : Diagram} {N t c b d a a₀ l : ℕ} {f : ℕ → ZMod b → HField}

/-- The list measurements of the setting, as `CapProfiles`; `a < c` is the positive center. -/
theorem CapSetting.profiles (S : CapSetting F G P Zs N t c b d a f) (ac : a < c) :
    CapProfiles a b c d f :=
  capProfiles_of_lists S.lists ac (by have := S.cb; omega)

/-- **The leading cycle of the cap comparison** at reach `η`. -/
theorem CapSetting.leadingCycle (S : CapSetting F G P Zs N t c b d a f) (ac : a < c) :
    LeadingCycle (capPair S.cap) (c - a) b c d (lead d f) := by
  have Pr := S.profiles ac
  have L := Pr.lists
  have a0 := Pr.pos
  have cd := Pr.step
  have cb := S.cb
  have : NeZero b := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  have db : d ∣ b := Pr.dvd
  refine ⟨S.cap_reach, L.h_lt, db, Pr.b_pos, ?_, fun i i1 iN _ => ?_, fun k k1 kc => ?_,
    fun x => ?_, fun p hp => L.least p fun i => by rw [add_comm]; exact hp i⟩
  · rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 (db.trans S.dvd_t), zero_add]
  · have := S.cap_lists (v := 0) (i := i) (by omega) i1 (by omega) (by omega) (by omega)
      (fun h => by omega)
    rw [Nat.sub_zero] at this
    change SkewExistenceAyb.ent (capPair S.cap).xM i (t + c - (i + (c - a))) = _
    rw [this, Pr.leading, map_natCast]
  · have h := Pr.leading (-(k : ZMod b))
    have z := S.lists.lead_blank (-(k : ℤ)) (Or.inl ⟨by omega, by omega⟩)
    rw [Int.cast_neg, Int.cast_natCast] at z
    rw [z, map_neg, map_natCast] at h
    exact h.symm
  · exact L.refl x

/-- **The full lists of the cap comparison**. -/
theorem CapSetting.fullLists (S : CapSetting F G P Zs N t c b d a f) (ac : a < c) :
    FullLists (capPair S.cap) (c - a) b c f := by
  intro u ub i i1 ui iN ile om
  have a0 := S.lists.pos
  have cb := S.cb
  refine S.cap_lists ub i1 ile (by omega) iN fun h => om ⟨?_, ?_⟩
  · rw [Nat.cast_sub ac.le, show (c : ZMod b) - ((c : ZMod b) - a) + u = ((a + u : ℕ) : ZMod b) by
      push_cast; ring, show a + u = b by have := h.1; omega, ZMod.natCast_self]
  · exact (ZMod.natCast_eq_zero_iff _ _).2 h.2

/-- **The restricted growth of `lem:two-caps` as a growth chain** of `lem:proper-alignment`. -/
theorem growth_chain (Pr : CapProfiles a b c d f) {E : ℕ} (G : CapGrowth f a d E) :
    E ∣ b ∧ d ∣ E ∧ ∃ (n : ℕ) (D : ℕ → ℕ), D 0 = d ∧ D n = E ∧ (∀ i < n, D i ∣ D (i + 1)) ∧
      (∀ i < n, Preserves f (c - a) c (D i) (D (i + 1))) ∧
      ∀ i < n, ∀ s, D i ∣ s → Preserves f (c - a) c (D i) s → D (i + 1) ∣ s := by
  have : NeZero b := ⟨Pr.b_pos.ne'⟩
  have a0 := Pr.pos
  have ac := Pr.lt
  have cd := Pr.step
  have eca : ∀ u : ℕ, (c : ZMod u) - ((c - a : ℕ) : ZMod u) = a := fun u => by
    rw [Nat.cast_sub ac.le]
    ring
  induction G with
  | base => exact ⟨Pr.dvd, dvd_rfl, 0, fun _ => d, rfl, rfl, by omega, by omega, by omega⟩
  | @step E E₂ prev DE Eb keeps least ih =>
    obtain ⟨Eb₀, dE, n, D, D0, Dn, dn, kp, lst⟩ := ih
    have aE : a < E := by
      have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos Eb₀ Pr.b_pos) dE
      omega
    -- the omitted outputs
    have omit' : ∀ v, 0 < v → v < E → ∀ x : ZMod b,
        (¬((c : ZMod E) - ((c - a : ℕ) : ZMod E) + v = 0 ∧ (x.val : ZMod E) = 0)) ↔
          (v = E - a → ZMod.castHom (DE.trans Eb) (ZMod E) x ≠ 0) := by
      intro v v0 vE x
      have e1 : (c : ZMod E) - ((c - a : ℕ) : ZMod E) + v = 0 ↔ v = E - a := by
        rw [eca, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
        constructor
        · intro dv
          obtain ⟨q, hq⟩ := dv
          have : q = 1 := by
            have h1 : 0 < q := Nat.pos_of_ne_zero fun z => by rw [z] at hq; omega
            have h2 : q < 2 := by
              by_contra h
              have := Nat.mul_le_mul_left E (show 2 ≤ q by omega)
              omega
            omega
          rw [this] at hq
          omega
        · intro h
          rw [show a + v = E by omega]
      have e2 : (x.val : ZMod E) = ZMod.castHom (DE.trans Eb) (ZMod E) x := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [e1, e2, not_and]
    refine ⟨Eb, dE.trans DE, n + 1, fun i => if i ≤ n then D i else E₂, ?_, ?_, ?_, ?_, ?_⟩
    · simp [D0]
    · simp
    · intro i hi
      dsimp only
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | rfl
      · rw [ite_eq_left h.le, ite_eq_left (show i + 1 ≤ n by omega)]
        exact dn i h
      · rw [ite_eq_left le_rfl, ite_eq_right (by omega), Dn]
        exact DE
    · intro i hi
      dsimp only
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | rfl
      · rw [ite_eq_left h.le, ite_eq_left (show i + 1 ≤ n by omega)]
        exact kp i h
      · rw [ite_eq_left le_rfl, ite_eq_right (by omega), Dn]
        intro v v0 vE x om
        exact keeps v vE x ((omit' v v0 vE x).1 om)
    · intro i hi s ds pre
      dsimp only at ds pre ⊢
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | rfl
      · rw [ite_eq_left h.le] at ds pre
        rw [ite_eq_left (show i + 1 ≤ n by omega)]
        exact lst i h s ds pre
      · rw [ite_eq_left le_rfl, Dn] at ds pre
        rw [ite_eq_right (by omega)]
        set E' := Nat.gcd s b with hE'
        have DE' : E ∣ E' := Nat.dvd_gcd ds Eb₀
        obtain ⟨k, hk⟩ : ∃ k : ℕ, (E' : ZMod b) = (k : ZMod b) * (s : ZMod b) := by
          refine ⟨((Nat.gcdA s b : ℤ) : ZMod b).val, ?_⟩
          have bez := congrArg (fun z : ℤ => (z : ZMod b)) (Nat.gcd_eq_gcd_ab s b)
          simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self,
            zero_mul, add_zero] at bez
          rw [ZMod.natCast_zmod_val, hE', bez, mul_comm]
        have sz : ZMod.castHom (DE.trans Eb) (ZMod E) (s : ZMod b) = 0 := by
          rw [map_natCast, ZMod.natCast_eq_zero_iff]
          exact ds
        have keep' : ∀ v < E, ∀ r : ZMod b,
            (v = E - a → ZMod.castHom (DE.trans Eb) (ZMod E) r ≠ 0) → f v (r + E') = f v r := by
          intro v vE r om
          have one : ∀ r : ZMod b, (v = E - a → ZMod.castHom (DE.trans Eb) (ZMod E) r ≠ 0) →
              f v (r + s) = f v r := by
            intro r om
            rcases Nat.eq_zero_or_pos v with rfl | v0
            · obtain ⟨m, hm⟩ := dE.trans ds
              rw [hm, Nat.cast_mul, mul_comm]
              exact Pr.period.nat_mul _ _
            · exact pre v v0 vE r ((omit' v v0 vE r).2 om)
          have it : ∀ n : ℕ, f v (r + (n : ZMod b) * (s : ZMod b)) = f v r := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Nat.cast_succ, add_one_mul, ← add_assoc,
                one (r + (n : ZMod b) * (s : ZMod b)) (fun e => ?_), ih]
              rw [map_add, map_mul, sz, mul_zero, add_zero]
              exact om e
          rw [hk]
          exact it k
        exact (least E' DE' (Nat.gcd_dvd_right _ _) keep').trans (Nat.gcd_dvd_left _ _)

/-- **Alignment at a positive center** on a comparison with the cycle, the lists and the growth:
from width `d` on an item is aligned at `d`; above `b + c` it is aligned at `b`, has width at
least `2 b + c` and both gauges are one through `b - 1`. -/
theorem aligned_of {X Y : Diagram} {n : ℕ} {h : Coequal X Y n} {g : ℕ → ZMod b → HField}
    {Bl : ZMod d → HField} (H : LeadingCycle h (c - a) b c d Bl)
    (L : FullLists h (c - a) b c g) {m : ℕ} {D : ℕ → ℕ} (Gr : Growth g (c - a) c d m D)
    (hn : (n : ZMod b) = c) (hA : ItemOf X a₀ l A)
    (hpos : IsPositiveItem (wordX X) (wordY X) a₀ (a₀ + l)) :
    (d ≤ l → d ∣ a₀ ∧ (l : ZMod d) = c) ∧
      (b + c < l → b ∣ a₀ ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧
        (∀ s, 0 < s → s < b → coeff s (hA.nu h.left) = 0) ∧
        ∀ s, 0 < s → s < b → coeff s (hA.mu h.left) = 0) :=
  ⟨H.proper_alignment hA hpos, H.proper_alignment_growth L Gr hn hA hpos⟩

/-- **The items of both end pieces** (`lem:two-caps`, "Alignment at a positive center"): with the
restricted growth from `d` reaching `b`, `aligned_of` holds on `P` and on `Z^*`. -/
theorem CapSetting.aligned (S : CapSetting F G P Zs N t c b d a f) (ac : a < c)
    (Gr : CapGrowth f a d b) {X : Diagram} (side : X = P ∨ X = Zs) (hA : ItemOf X a₀ l A)
    (hpos : IsPositiveItem (wordX X) (wordY X) a₀ (a₀ + l)) :
    (d ≤ l → d ∣ a₀ ∧ (l : ZMod d) = c) ∧
      (b + c < l → b ∣ a₀ ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧
        ∃ hX : IsConnectedSkew X,
          (∀ s, 0 < s → s < b → coeff s (hA.nu hX) = 0) ∧
          ∀ s, 0 < s → s < b → coeff s (hA.mu hX) = 0) := by
  have Pr := S.profiles ac
  obtain ⟨-, -, m, D, D0, Dm, dn, kp, lst⟩ := growth_chain Pr Gr
  have G1 : Growth f (c - a) c d m D := ⟨D0, Dm, dn, kp, lst⟩
  have H := S.leadingCycle ac
  have L := S.fullLists ac
  have hn : ((t + c : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_t, zero_add]
  set Q := capPair S.cap with hQ
  rcases side with rfl | rfl
  · obtain ⟨h1, h2⟩ := aligned_of H L G1 hn hA hpos
    refine ⟨h1, fun w => ?_⟩
    obtain ⟨p1, p2, p3, p4, p5⟩ := h2 w
    exact ⟨p1, p2, p3, Q.left, p4, p5⟩
  · have H' : LeadingCycle Q.swap (c - a) b c d (-lead d f) := by
      refine ⟨Q.vanish_swap H.reach, H.lt_step, H.step_dvd, H.pos, H.span_eq,
        fun i i1 iN om => ?_, fun k k1 kc => ?_, fun x => ?_, fun p hp => H.least p fun x => ?_⟩
      · have := H.values i i1 iN om
        change SkewExistenceAyb.ent Q.swap.xM i (t + c - (i + (c - a))) = -lead d f i
        rw [Q.ent_swap]
        exact congrArg Neg.neg this
      · rw [Pi.neg_apply, H.blank k k1 kc, neg_zero]
      · rw [Pi.neg_apply, Pi.neg_apply, H.odd]
      · have := hp x
        rwa [Pi.neg_apply, Pi.neg_apply, neg_inj] at this
    have L' : FullLists Q.swap (c - a) b c (-f) := fun u ub i i1 ui iN ile om => by
      have := L u ub i i1 ui iN ile om
      change SkewExistenceAyb.ent Q.swap.xM i (t + c - (i + (c - a) - u)) = -f u i
      rw [Q.ent_swap]
      exact congrArg Neg.neg this
    obtain ⟨h1, h2⟩ := aligned_of H' L' G1.neg hn hA hpos
    refine ⟨h1, fun w => ?_⟩
    obtain ⟨p1, p2, p3, p4, p5⟩ := h2 w
    exact ⟨p1, p2, p3, Q.right, p4, p5⟩

/-- **The only width from `b` to `b + c` is `b + c`** (`lem:two-caps`), for a width of the class
of `c` modulo `d`. -/
theorem width_eq (db : d ∣ b) (cd : c < d) (lo : b ≤ l) (hi : l ≤ b + c) (cl : (l : ZMod d) = c)
    (b0 : 0 < b) : l = b + c := by
  have dl := Nat.le_of_dvd b0 db
  have h : ((l : ℤ) - c : ZMod d) = 0 := by
    push_cast
    rw [cl, sub_self]
  have h' : (((l : ℤ) - c - b : ℤ) : ZMod d) = 0 := by
    have bz : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 db
    push_cast
    rw [cl, bz, sub_self, sub_zero]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; omega)
  omega

end SkewExistenceAyb.Induction.CapRead
