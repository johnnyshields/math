/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.TiedLowerActiveHistory
import SkewExistenceAyb.ChangeWords.TiedSharedCarrier
import SkewExistenceAyb.OriginalStop.PrimaryColumn

/-!
# Tied physical entrance (`lem:whole-layer`, `subsec:tied-first`)

The completion's selected period and the comparison leading data must be
read on one and the same changed carrier.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset Function
open PowerSeries (coeff)

variable {d n a e N M P : ℕ}

/-- The same proper physical pulse slice determines its entire cyclic
profile; the zero phase is sampled only at a positive proper lift. -/
theorem tied_pulse_values_from_slice [NeZero d]
    {X : ℕ → ℕ → HField} {F : ZMod d → HField} {profile : ℤ → HField}
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ)))
    (phase : ∀ j : ℕ, 0 < j → j < n + a → profile (-((n + a - j : ℕ) : ℤ)) = F j) :
    ∀ j, 0 < j → j < n + a → X (n + a - j) j = F j := by
  intro j j0 jn
  rw [slice (n + a - j) j (by omega) j0 (by omega)]
  exact phase j j0 jn

/-- A periodic integer profile canonically descends to a cycle. -/
noncomputable def tiedPulseCycle (profile : ℤ → HField) (d : ℕ) : ZMod d → HField :=
  fun z => profile ((z.val : ℕ) : ℤ)

/-- Reading at any integer gives the actual periodic profile, including
negative indices. -/
theorem tied_pulse_cycle_read [NeZero d] (profile : ℤ → HField)
    (per : Periodic profile (d : ℤ)) (z : ℤ) :
    tiedPulseCycle profile d (z : ZMod d) = profile z := by
  have modval : (((z : ZMod d).val : ℕ) : ℤ) = z % (d : ℤ) := ZMod.val_intCast z
  unfold tiedPulseCycle
  rw [modval]
  have shift := per.int_mul (-(z / (d : ℤ))) z
  have eq : z + (-(z / (d : ℤ))) * d = z % (d : ℤ) := by
    rw [Int.emod_def]
    ring
  push_cast at shift
  rwa [eq] at shift

/-- The actual integer pulse from `lem:whole-layer` gives the exact
`OddCycle`, proper pulse values and negative blanks required at the tied
entrance. No zero phase is read at an axis. -/
theorem tied_pulse_cycle_package [NeZero d]
    {X : ℕ → ℕ → HField} (dn : d ∣ n) (_a0 : 0 < a) (ae : a ≤ e) (_ed : e < d)
    (_four : 4 * d ≤ n) (profile : ℤ → HField)
    (per : Periodic profile (d : ℤ))
    (least : ∀ k : ℕ, Periodic profile (k : ℤ) → d ∣ k)
    (odd : ∀ z : ℤ, profile (-(a : ℤ) - z) = -profile z)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ)))
    (physical_blank : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → profile z = 0) :
    OddCycle (tiedPulseCycle (fun z => profile (z - a)) d) (a : ZMod d) ∧
    (∀ j, 0 < j → j < n + a →
      X (n + a - j) j = tiedPulseCycle (fun z => profile (z - a)) d j) ∧
    (∀ r : ℕ, 0 < r → r ≤ e - a →
      tiedPulseCycle (fun z => profile (z - a)) d (-(r : ZMod d)) = 0) := by
  have qper : Periodic (fun z : ℤ => profile (z - a)) (d : ℤ) := by
    intro z
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using per (z - a)
  have cycleOdd : ∀ x : ZMod d,
      tiedPulseCycle (fun z => profile (z - a)) d ((a : ZMod d) - x) =
        -tiedPulseCycle (fun z => profile (z - a)) d x := by
    intro x
    have left := tied_pulse_cycle_read (fun z => profile (z - a)) qper
      ((a : ℤ) - (x.val : ℤ))
    have right := tied_pulse_cycle_read (fun z => profile (z - a)) qper (x.val : ℤ)
    have xv : ((x.val : ℤ) : ZMod d) = x := by simp
    have left' : tiedPulseCycle (fun z => profile (z - a)) d ((a : ZMod d) - x) =
        profile ((a : ℤ) - x.val - a) := by
      convert left using 1
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [xv] at right
    rw [left', right]
    have o := odd ((x.val : ℤ) - a)
    convert o using 1
    ring_nf
  have cycleLeast : ∀ c : ZMod d,
      (∀ x, tiedPulseCycle (fun z => profile (z - a)) d (x + c) =
        tiedPulseCycle (fun z => profile (z - a)) d x) → c = 0 := by
    intro c h
    have cp : Periodic profile (c.val : ℤ) := by
      intro z
      have h' := h ((z + a : ℤ) : ZMod d)
      have add : (((z + a : ℤ) : ZMod d) + c) =
          (((z + a + c.val : ℤ)) : ZMod d) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [add, tied_pulse_cycle_read _ qper, tied_pulse_cycle_read _ qper] at h'
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h'
    have div := least c.val cp
    have z : (c.val : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 div
    simpa using z
  refine ⟨⟨cycleOdd, cycleLeast⟩, ?_, ?_⟩
  · intro j j0 jn
    rw [slice (n + a - j) j (by omega) j0 (by omega)]
    have read := tied_pulse_cycle_read (fun z => profile (z - a)) qper (j : ℤ)
    have cj : (((j : ℤ) : ZMod d)) = (j : ZMod d) := by simp
    rw [cj] at read
    rw [read]
    obtain ⟨m, hm⟩ := dn
    have shift := per.int_mul (-(m : ℤ)) ((j : ℤ) - a)
    have idx : (j : ℤ) - a + (-(m : ℤ)) * d =
        -((n + a - j : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, hm]
      push_cast
      ring
    push_cast at shift
    rwa [idx] at shift
  · intro r r0 re
    have read := tied_pulse_cycle_read (fun z => profile (z - a)) qper (-(r : ℤ))
    have read' : tiedPulseCycle (fun z => profile (z - a)) d (-(r : ZMod d)) =
        profile (-(r : ℤ) - a) := by simpa using read
    rw [read']
    exact physical_blank (-(r : ℤ) - a) (by omega) (by omega)

 
/-- A selected `lem:whole-layer` completion descends from its ambient
cycle to its proved least cycle. Its integer profile retains exactly the
selected period, oddness and negative blank interval. -/
theorem tied_completion_descend {D d a e : ℕ} [NeZero D] [NeZero d]
    (dd : d ∣ D) (nD : D ∣ n)
    (G : ZMod D → HField)
    (perG : ∀ z, G (z + d) = G z)
    (leastG : ∀ k : ℕ, (∀ z, G (z + k) = G z) → d ∣ k)
    (oddG : ∀ z, G (-(a : ZMod D) - z) = -G z)
    (blankG : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → G z = 0)
    {X : ℕ → ℕ → HField}
    (sliceG : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      X u v = G (-(u : ℤ))) (a0 : 0 < a) (ae : a ≤ e) (ed : e < d)
    (four : 4 * d ≤ n) :
    let profile : ℤ → HField := fun z => G z
    let cyc : ZMod d → HField := tiedPulseCycle (fun z => profile (z - a)) d
    Periodic profile (d : ℤ) ∧
    (∀ k : ℕ, Periodic profile (k : ℤ) → d ∣ k) ∧
    (∀ z : ℤ, profile (-(a : ℤ) - z) = -profile z) ∧
    (∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ))) ∧
    (∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → profile z = 0) ∧
    OddCycle cyc (a : ZMod d) ∧
    (∀ j, 0 < j → j < n + a → X (n + a - j) j = cyc j) ∧
    (∀ r : ℕ, 0 < r → r ≤ e - a → cyc (-(r : ZMod d)) = 0) := by
  have nd : d ∣ n := dvd_trans dd nD
  have per : Periodic (fun z : ℤ => G z) (d : ℤ) := by
    intro z
    simpa only [Int.cast_add, Int.cast_natCast] using perG (z : ZMod D)
  have least : ∀ k : ℕ, Periodic (fun z : ℤ => G z) (k : ℤ) → d ∣ k := by
    intro k hp
    apply leastG k
    intro z
    have eq := hp (z.val : ℤ)
    simpa using eq
  have odd : ∀ z : ℤ, (fun z : ℤ => G z) (-(a : ℤ) - z) =
      -(fun z : ℤ => G z) z := by
    intro z
    simpa only [Int.cast_sub, Int.cast_neg, Int.cast_natCast] using oddG (z : ZMod D)
  have slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      X u v = (fun z : ℤ => G z) (-(u : ℤ)) := by
    intro u v u0 v0 uv
    simpa using sliceG u v u0 v0 uv
  have blank : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 →
      (fun z : ℤ => G z) z = 0 := blankG
  have package := tied_pulse_cycle_package nd a0 ae ed four (fun z => G z)
    per least odd slice blank
  exact ⟨per, least, odd, slice, blank, package.1, package.2.1, package.2.2⟩

 
/-- The selected carrier's positive branch supplies the entire proper
pulse slice and both physical blank intervals on that *same carrier*.
The period here is the least period returned by `lem:whole-layer`. -/
theorem tied_whole_layer_pulse_profile {D : ℕ} [NeZero D] (S : Carrier HField D)
    (tie : S.H = 0) :
    ∃ S' : Carrier HField D,
      S'.m = S.m ∧ S'.H = 0 ∧ S'.c = S.c ∧
      Changed S.X S.Y S'.X S'.Y ∧
      (S'.Lower (S.c + 1) ∨
        ∃ (a : ℕ) (_a0 : 0 < a) (_ae : a ≤ S'.c) (_low : S'.Lower a)
          (d : ℕ) (G : ZMod D → HField),
          1 < d ∧ d < D ∧ d ∣ D ∧
          (∀ z, G (z + d) = G z) ∧
          (∀ k : ℕ, (∀ z, G (z + k) = G z) → d ∣ k) ∧
          (∀ z, G (-(a : ZMod D) - z) = -G z) ∧
          (∀ z : ℤ, 1 ≤ z → z ≤ (S'.c : ℤ) - a → G z = 0) ∧
          (∀ z : ℤ, -(S'.c : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → G z = 0) ∧
          (∀ u v : ℕ, 0 < u → 0 < v → u + v = S'.m + a →
            S'.X u v = G (-(u : ℤ)))) := by
  obtain ⟨S', em, eH, ec, eQ, eg, changed, alt⟩ := whole_layer_carrier S
  refine ⟨S', em, by rw [eH, tie], ec, changed, ?_⟩
  rcases alt with low | ⟨a, a0, ae, low, live, value, skew, d, d1, dD, dd, dH, per,
      least, far, blank1, blank2⟩
  · exact Or.inl low
  right
  refine ⟨a, a0, ae, low, d, (S'.layer a a0 ae low).strip.F, d1, dD, dd, per,
    least, ?_, ?_, ?_, ?_⟩
  · intro z
    have v := skew z
    have Hz : (((S'.layer a a0 ae low).H : ℤ) : ZMod D) = 0 := by
      change ((S'.H : ℤ) : ZMod D) = 0
      rw [eH, tie]
      simp
    have Rz : ((S'.layer a a0 ae low).r : ZMod D) = a := by
      change ((a : ℤ) : ZMod D) = a
      simp
    simpa only [Hz, Rz, sub_zero] using v
  · intro z z0 zhi
    have v := blank1 z z0 zhi
    have Hz : (S'.layer a a0 ae low).H = 0 := by change (S'.H : ℤ) = 0; rw [eH, tie]; simp
    simpa [Hz] using v
  · intro z zlo zhi
    have v := blank2 z zlo zhi
    have Hz : (S'.layer a a0 ae low).H = 0 := by change (S'.H : ℤ) = 0; rw [eH, tie]; simp
    simpa [Hz] using v
  · intro u v u0 v0 uv
    have val : (S'.layer a a0 ae low).x ((S'.m : ℤ) - u) =
        (S'.layer a a0 ae low).strip.F
          (((((S'.m : ℤ) - u) - (S'.layer a a0 ae low).H : ℤ)) : ZMod D) :=
      value ((S'.m : ℤ) - u) (by change -((a : ℕ) : ℤ) < (S'.m : ℤ) - u; omega)
        (by change (S'.m : ℤ) - u < (S'.m : ℤ); omega)
    have lhs : (S'.layer a a0 ae low).x ((S'.m : ℤ) - u) = S'.X u v := by
      change S'.ext S'.X ((S'.m : ℤ) - ((S'.m : ℤ) - u))
        ((S'.m : ℤ) - u + a) = _
      rw [show (S'.m : ℤ) - ((S'.m : ℤ) - u) = u by ring,
        show (S'.m : ℤ) - u + a = (v : ℤ) by omega,
        S'.ext_nat _ _ _ (by omega) (by omega)]
    rw [← lhs, val]
    have Hz : (S'.layer a a0 ae low).H = 0 := by change (S'.H : ℤ) = 0; rw [eH, tie]; simp
    simp only [Hz, sub_zero]
    have nm : ((S'.m : ℤ) : ZMod D) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      (by exact_mod_cast S'.hdm)
    rw [Int.cast_sub, nm, zero_sub]

 
/-- The actual increasing lower common-change chain retains both the
normalization of its substitution and all strict old-pulse coefficients. -/
theorem tied_lower_chain_preserves_old {X Y : ℕ → ℕ → HField}
    {n d a e : ℕ} [NeZero d]
    (_S : SiteArrays d n a N X Y) (ae : a ≤ e)
    (Xbelow : ∀ i j, i + j < n → X i j = 0)
    (Ybelow : ∀ i j, i + j < n → Y i j = 0)
    {Ψ Φ : PowerSeries HField} {k : ℕ} (Ψ0 : PowerSeries.constantCoeff Ψ = 0)
    (Ψ1 : coeff 1 Ψ = 1)
    (initialX : ∀ i j, i + j < n + a → substXY Ψ X i j = X i j)
    (initialY : ∀ i j, i + j < n + a → substXY Ψ Y i j = Y i j)
    (chain : LowerHistoryChain e Ψ k Φ) :
    PowerSeries.constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧
    (∀ i j, i + j < n + a → substXY Φ X i j = X i j) ∧
    (∀ i j, i + j < n + a → substXY Φ Y i j = Y i j) := by
  induction chain with
  | start => exact ⟨Ψ0, Ψ1, initialX, initialY⟩
  | @step k χ prior θ ih =>
    have z := lower_history_composite ih.1 ih.2.1 (s := e + k + 1) (by omega) θ
    refine ⟨z.1, z.2, ?_, ?_⟩
    · intro i j total
      rw [← substXY_comp (constantCoeff_shift θ (e + k + 1)) ih.1]
      rw [substXY_eq_of_lt θ (by omega)
        (fun p q pq => substXY_eq_zero Xbelow pq) (by omega)]
      exact ih.2.2.1 i j total
    · intro i j total
      rw [← substXY_comp (constantCoeff_shift θ (e + k + 1)) ih.1]
      rw [substXY_eq_of_lt θ (by omega)
        (fun p q pq => substXY_eq_zero Ybelow pq) (by omega)]
      exact ih.2.2.2 i j total

 
/-- The original old-support divisor induces the exact age divisibility
and vanishes against a comparison diagonal disjoint from that support. -/
theorem tied_entrance_old_age_inputs
    {X Y : ℕ → ℕ → HField} {n d M P : ℕ} [NeZero d]
    (grid : n = M * d) (pdiv : P ∣ M)
    (old_support : ∀ i ≤ n, X i (n - i) ≠ 0 → d * P ∣ i)
    (disjoint : ∀ i j, i + j = n → X i j ≠ 0 → Y i j = 0) :
    (∀ i ≤ M, X (n - i * d) (i * d) ≠ 0 → P ∣ i) ∧
      (∀ i j, i + j = n → X i j ≠ 0 → Y i j = 0) := by
  constructor
  · intro i iM nz
    have bound : i * d ≤ n := by
      have h := Nat.mul_le_mul_right d iM
      rw [grid]
      omega
    have first : d * P ∣ n - i * d := old_support (n - i * d) (by omega) (by
      rwa [show n - (n - i * d) = i * d by omega])
    have pn : d * P ∣ n := by
      rw [grid, Nat.mul_comm M d]
      exact Nat.mul_dvd_mul_left d pdiv
    have pd : d * P ∣ i * d := by
      have h := Nat.dvd_sub pn first
      rwa [show n - (n - i * d) = i * d by omega] at h
    have pd' : d * P ∣ d * i := by simpa [Nat.mul_comm] using pd
    exact (Nat.mul_dvd_mul_iff_left (NeZero.pos d)).1 pd'
  · exact disjoint

 
/-- The comparison `B` list is the actual leading profile at grid ages.
Its periodicity and oddness are inherited from the same integer profile,
including both literal axes. -/
theorem tied_comparison_profile_samples {X Y : ℕ → ℕ → HField}
    {n d M P q t k p : ℕ} [NeZero d] {W : ℤ → HField}
    (G : Guard X Y n n 1 p) (Wdata : SkewExistenceAyb.Induction.Profile Y n n p q t k W)
    (grid : n = M * d) (dP : d * P = k) (_dk : d ∣ k)
    (_leading : ∀ i ≤ n, Y i (n - i) ≠ 0 → d ∣ i) (pivot : Y d (n - d) ≠ 0) :
    let B : ℤ → HField := fun i => W (-(i * d))
    (∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ)) ∧
    (∀ z, B (-z) = -B z) ∧ (∀ z, B (z + P) = B z) ∧ B 1 ≠ 0 := by
  have d0 : 0 < d := NeZero.pos d
  have PM : P ∣ M := by
    have mul : d * P ∣ d * M := by
      rw [dP, Nat.mul_comm d M, ← grid]
      exact Wdata.dp.trans G.p_dvd
    exact (Nat.mul_dvd_mul_iff_left d0).1 mul
  have e1 : 1 ≤ M := by
    by_contra hh
    have M0 : M = 0 := by omega
    have nzero : n = 0 := by rw [grid, M0, Nat.zero_mul]
    have yz := G.skY d 0
    rw [G.rows 0 (by omega), neg_zero] at yz
    apply pivot
    simpa [nzero] using yz
  have npos : 0 < n := by
    rw [grid]
    exact Nat.mul_pos (by omega) d0
  have nper : Periodic W (n : ℤ) := by
    have pn : (p : ℤ) ∣ n := by
      have := G.p_dvd
      exact_mod_cast this
    obtain ⟨m, hm⟩ := pn
    simpa [hm, mul_comm] using Wdata.per.int_mul m
  have Wneg : ∀ z : ℤ, W (-z) = -W z := by
    intro z
    have h := Wdata.odd z
    have hp := nper (-z)
    rw [show -z + (n : ℤ) = (n : ℤ) - z by ring] at hp
    rwa [hp] at h
  have W0 : W 0 = 0 := by
    have h := Wdata.blank n (by simp) (by simp)
    have p := nper 0
    simpa [h] using p.symm
  have Yaxis : Y n 0 = 0 := by
    rw [G.skY, G.rows 0 (by omega), neg_zero]
  have samp : ∀ i ≤ M, W (-((i * d : ℕ) : ℤ)) = Y (n - i * d) (i * d) := by
    intro i iM
    have idn : i * d ≤ n := by
      have v := Nat.mul_le_mul_right d iM
      rw [grid]
      omega
    by_cases iz : i = 0
    · subst i
      simp only [Nat.zero_mul, Nat.cast_zero, neg_zero, Nat.sub_zero]
      rw [W0, Yaxis]
    by_cases iM' : i = M
    · subst i
      have nval : M * d = n := grid.symm
      rw [nval, Nat.sub_self, G.rows 0 (by omega)]
      have h := nper (-(n : ℤ))
      rw [show -(n : ℤ) + n = 0 by ring, W0] at h
      exact h.symm
    have x0 : 0 < n - i * d := by
      by_contra c
      have equal : i * d = M * d := by rw [← grid]; omega
      have := Nat.eq_of_mul_eq_mul_right d0 equal
      omega
    have xn : n - i * d < n := by
      have id0 : 0 < i * d := Nat.mul_pos (by omega) d0
      omega
    have diag := Wdata.diag (n - i * d) x0 xn
    rw [show n - (n - i * d) = i * d by omega] at diag
    have hp := nper (-((i * d : ℕ) : ℤ))
    rw [show -((i * d : ℕ) : ℤ) + n = ((n - i * d : ℕ) : ℤ) by
      rw [Nat.cast_sub idn]; ring] at hp
    exact hp.symm.trans diag.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i iM
    unfold zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast, Int.toNat_natCast]
    exact samp i iM
  · intro z
    dsimp only
    have h := Wneg (-(z * d))
    convert h using 1
    congr 1
    ring
  · intro z
    change W (-((z + P) * d)) = W (-(z * d))
    have h := Wdata.perd.neg (-(z * d))
    have eq : -((z + (P : ℤ)) * d) = -(z * d) + -(k : ℤ) := by
      rw [← dP]
      push_cast
      ring
    rw [eq]
    exact h
  · have h := samp 1 e1
    simp only [Nat.one_mul] at h
    change W (-(1 * (d : ℤ))) ≠ 0
    rw [one_mul, h, G.skY]
    exact neg_ne_zero.2 pivot

 
/-- Divisibility of the raw comparison support and the selected least
pulse period produces the exact two-exponent grid on the leading total. -/
theorem tied_entrance_leading_grid [NeZero d]
    {Y : ℕ → ℕ → HField} (dn : d ∣ n)
    (support : ∀ i ≤ n, Y i (n - i) ≠ 0 → d ∣ i) :
    ∀ i j, i + j = n → Y i j ≠ 0 → d ∣ i ∧ d ∣ j := by
  intro i j total nz
  have first := support i (by omega) (by rwa [show n - i = j by omega])
  exact ⟨first, by rw [show j = n - i by omega]; exact Nat.dvd_sub dn first⟩

/-- Strict gridding through the physical span and the true lower-total
bound give the complete positive comparison zero band `1,...,e`. -/
theorem tied_entrance_zero_band [NeZero d]
    {Y : ℕ → ℕ → HField} (dn : d ∣ n) (ed : e < d)
    (grid : ∀ i j, n < i + j → i + j ≤ n + e → Y i j ≠ 0 → d ∣ i ∧ d ∣ j) :
    ∀ i j, n < i + j → i + j ≤ n + e → Y i j = 0 := by
  intro i j lo hi
  by_contra nz
  obtain ⟨di, dj⟩ := grid i j lo hi nz
  have ds : d ∣ i + j - n := Nat.dvd_sub (dvd_add di dj) dn
  have z := Nat.eq_zero_of_dvd_of_lt ds (by omega : i + j - n < d)
  omega

/-- An old leading support of step `p=dP`, with `d∤1`, is disjoint from
a comparison profile of exact step `P` on the actual grid ages. -/
theorem tied_entrance_disjoint_of_periodic_zero
    {X Y : ℕ → ℕ → HField} {P : ℕ}
    (_dP : 2 ≤ P) (div : ∀ i ≤ n, X i (n - i) ≠ 0 → P ∣ i)
    (blank : ∀ i ≤ n, P ∣ i → Y i (n - i) = 0) :
    ∀ i j, i + j = n → X i j ≠ 0 → Y i j = 0 := by
  intro i j total nz
  rw [show j = n - i by omega] at nz ⊢
  exact blank i (by omega) (div i (by omega) nz)

 
/-- A selected carrier at the exact physical span supplies the actual
`SiteArrays` on the very same substituted pair once the preceding old
strict-grid conclusion is available. -/
theorem tied_selected_site_arrays {D d : ℕ} [NeZero D]
    {F₀ G₀ : Diagram} {N n a e : ℕ}
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (S : Carrier HField D) (em : S.m = n) (tie : S.H = 0)
    (span : N = n + e) (ec : S.c = e) (a0 : 0 < a) (ae : a ≤ e) (ad : a < d)
    (dn : d ∣ n)
    (identX : S.X = substXY Ψ (ent h.turn.xM))
    (identY : S.Y = substXY Ψ (ent h.xM))
    (old : ∀ i j, i + j < n + a → substXY Ψ (ent h.turn.xM) i j ≠ 0 →
      d ∣ i ∧ d ∣ j) :
    SiteArrays d n a N (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)) := by
  have Xs : ∀ i j, substXY Ψ (ent h.turn.xM) i j = -substXY Ψ (ent h.turn.xM) j i := by
    rw [← identX]
    exact S.X_skew
  have Ys : ∀ i j, substXY Ψ (ent h.xM) i j = -substXY Ψ (ent h.xM) j i := by
    rw [← identY]
    exact S.Y_skew
  have pol : ∀ x ≤ N, ∀ y ≤ N, ∀ z ≤ N,
      EquationsEarly.polTerm (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)) x y z +
        EquationsEarly.polTerm (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)) y z x +
        EquationsEarly.polTerm (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)) z x y = 0 := by
    intro x hx y hy z hz
    rw [← identX, ← identY]
    have v := S.polarized x (by omega) y (by omega) z (by omega)
    exact v
  have below : ∀ i j, i + j < n → substXY Ψ (ent h.xM) i j = 0 := by
    intro i j total
    rw [← identY]
    apply S.Y_below
    omega
  have row : ∀ j, substXY Ψ (ent h.turn.xM) 0 j = 0 := by
    intro j
    rw [← identX]
    exact S.X_row j
  exact ⟨⟨Xs, Ys, pol, below⟩, dn, a0, ad, by omega, row, old⟩

 
/-- On the selected literal physical arrays, exact comparison grid,
leading profile and old support provide every non-pulse entry field of the
lower/high-grade theorem. -/
theorem tied_selected_entry_fields
    {D d : ℕ} [NeZero D] [NeZero d] {F₀ G₀ : Diagram} {N n a e M P p q t k : ℕ}
    {W : ℤ → HField} (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (S : Carrier HField D) (em : S.m = n) (tie : S.H = 0)
    (span : N = n + e) (ec : S.c = e) (a0 : 0 < a) (ae : a ≤ e) (ed : e < d)
    (grid : n = M * d) (_three : 3 ≤ P) (pdiv : P ∣ M) (_pM : P < M)
    (_four : 4 * d ≤ n)
    (identX : S.X = substXY Ψ (ent h.turn.xM))
    (identY : S.Y = substXY Ψ (ent h.xM))
    (G : Guard S.X S.Y n n 1 p)
    (Wdata : SkewExistenceAyb.Induction.Profile S.Y n n p q t k W) (dP : d * P = k)
    (old : ∀ i j, i + j < n + a → S.X i j ≠ 0 → d ∣ i ∧ d ∣ j)
    (ygrid : ∀ i j, n < i + j → i + j ≤ n + e → S.Y i j ≠ 0 → d ∣ i ∧ d ∣ j)
    (leading : ∀ i ≤ n, S.Y i (n - i) ≠ 0 → d ∣ i)
    (pivot : S.Y d (n - d) ≠ 0)
    (old_support : ∀ i ≤ n, S.X i (n - i) ≠ 0 → d * P ∣ i)
    (disjoint : ∀ i j, i + j = n → S.X i j ≠ 0 → S.Y i j = 0) :
    ∃ B : ℤ → HField,
      SiteArrays d n a N (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)) ∧
      (∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i) ∧
      (∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0) ∧
      (∀ i ≤ M, B i = zEntry (substXY Ψ (ent h.xM)) (n - i * d : ℕ) (i * d : ℕ)) ∧
      (∀ z, B (-z) = -B z) ∧ (∀ z, B (z + P) = B z) ∧ B 1 ≠ 0 ∧
      (∀ i ≤ M, substXY Ψ (ent h.turn.xM) (n - i * d) (i * d) ≠ 0 → P ∣ i) ∧
      ∀ i j, i + j = n → substXY Ψ (ent h.turn.xM) i j ≠ 0 →
        substXY Ψ (ent h.xM) i j = 0 := by
  have dn : d ∣ n := by rw [grid]; exact dvd_mul_left d M
  have old' : ∀ i j, i + j < n + a → substXY Ψ (ent h.turn.xM) i j ≠ 0 →
      d ∣ i ∧ d ∣ j := by
    intro i j total nz
    apply old i j total
    rwa [identX]
  have sites := tied_selected_site_arrays h S em tie span ec a0 ae (by omega) dn identX identY old'
  have lead' : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i := by
    intro i j total nz
    apply leading i (by omega)
    rw [identY, show n - i = j by omega]
    exact nz
  have ygrid' : ∀ i j, n < i + j → i + j ≤ n + e →
      substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i ∧ d ∣ j := by
    intro i j lo hi nz
    apply ygrid i j lo hi
    rwa [identY]
  have band := tied_entrance_zero_band dn ed ygrid'
  have reads := tied_comparison_profile_samples G Wdata grid dP
    (by rw [← dP]; exact dvd_mul_right d P) leading pivot
  have age := tied_entrance_old_age_inputs grid pdiv old_support disjoint
  refine ⟨fun z => W (-(z * d)), sites, lead', band, ?_, reads.2.1,
    reads.2.2.1, reads.2.2.2, ?_, ?_⟩
  · intro i hi
    rw [← identY]
    exact reads.1 i hi
  · intro i hi nz
    apply age.1 i hi
    rwa [identX]
  · intro i j total nz
    rw [← identY]
    apply age.2 i j total
    rwa [identX]

 
/-- A selected tied whole-layer completion, together with the explicitly
named strict-grid and old-support conditions on that *same selected pair*,
feeds the complete physical lower/high-grade theorem. -/
theorem tied_selected_to_all_grades
    {D d : ℕ} [NeZero D] [NeZero d] {F₀ G₀ : Diagram} {N n a e M P p q t k : ℕ}
    {W : ℤ → HField} (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (S : Carrier HField D) (em : S.m = n) (tie : S.H = 0)
    (span : N = n + e) (ec : S.c = e) (a0 : 0 < a) (ae : a ≤ e) (ed : e < d)
    (grid : n = M * d) (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (belowX : VanishesBelow (ent h.turn.xM) N n)
    (belowY : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (identX : S.X = substXY Ψ (ent h.turn.xM))
    (identY : S.Y = substXY Ψ (ent h.xM))
    (G : Guard S.X S.Y n n 1 p)
    (Wdata : SkewExistenceAyb.Induction.Profile S.Y n n p q t k W) (dP : d * P = k)
    (old : ∀ i j, i + j < n + a → S.X i j ≠ 0 → d ∣ i ∧ d ∣ j)
    (ygrid : ∀ i j, n < i + j → i + j ≤ n + e → S.Y i j ≠ 0 → d ∣ i ∧ d ∣ j)
    (leading : ∀ i ≤ n, S.Y i (n - i) ≠ 0 → d ∣ i)
    (pivot : S.Y d (n - d) ≠ 0)
    (old_step : p = d * P)
    (dD : d ∣ D) (Q : ZMod D → HField)
    (perQ : ∀ z, Q (z + d) = Q z)
    (leastQ : ∀ r : ℕ, (∀ z, Q (z + r) = Q z) → d ∣ r)
    (oddQ : ∀ z, Q (-(a : ZMod D) - z) = -Q z)
    (blankQ : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → Q z = 0)
    (sliceQ : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → S.X u v = Q (-(u : ℤ))) :
    let profile : ℤ → HField := fun z => Q z
    let F : ZMod d → HField := tiedPulseCycle (fun z => profile (z - a)) d
    ∃ B : ℤ → HField, ∃ Φ : PowerSeries HField,
      LowerHistoryChain e Ψ (d - 1 - e) Φ ∧
      PowerSeries.constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧
      TiedData d n a e N M P (substXY Φ (ent h.turn.xM)) (substXY Φ (ent h.xM)) F B ∧
      ∃ X₁ Y₁ X₂ Y₂ : ℕ → ℕ → HField,
        IntermediatePostcomposition d a (substXY Φ (ent h.turn.xM))
          (substXY Φ (ent h.xM)) X₁ Y₁ ∧
        HigherPostcomposition d a e X₁ Y₁ X₂ Y₂ ∧
        UpperData d n a e N M P X₂ Y₂ F B ∧
        (∀ l, 0 < l → l < d → ∀ j, ent h.xM (d + l) j = 0) ∧
        (∀ x q, d < x → x < 2 * d → Y₂ x q = 0) ∧
        (∀ i j, i + j < n + (d + 1) →
          X₂ i j = substXY Φ (ent h.turn.xM) i j ∧ Y₂ i j = substXY Φ (ent h.xM) i j) ∧
        (∀ s, 0 < s → s ≤ d + e → s ≠ d → Y₂ (n - d) (d + s) = 0) ∧
        (∀ b, a ≤ b → b ≤ e → ∀ x q,
          x + q = n + (d + b) → Y₂ x q ≠ 0 → x = d ∨ q = d) ∧
        ∀ b, a ≤ b → b ≤ e → ∀ j,
          ¬d ∣ n + a - j → ¬d ∣ j + (d + b) → j + d + (d + b) ≤ n + a →
          X₂ (n + a - j) (j + (d + b)) =
            X₂ (n + a - (j + d)) (j + d + (d + b)) := by
  have d0 : 0 < d := NeZero.pos d
  have four : 4 * d ≤ n := by
    have pm : 2 * P ≤ M := by
      have gap : P ∣ M - P := Nat.dvd_sub pdiv dvd_rfl
      have size := Nat.le_of_dvd (by omega : 0 < M - P) gap
      omega
    have m4 : 4 ≤ M := by omega
    have h := Nat.mul_le_mul_right d m4
    rw [grid]
    omega
  have nD : D ∣ n := by rw [← em]; exact S.hdm
  have pulse := tied_completion_descend dD nD Q perQ leastQ oddQ blankQ
    (X := S.X) sliceQ a0 ae ed four
  have old_support : ∀ i ≤ n, S.X i (n - i) ≠ 0 → d * P ∣ i := by
    intro i hi nz
    rw [← old_step]
    exact G.supp i hi nz
  have disjoint : ∀ i j, i + j = n → S.X i j ≠ 0 → S.Y i j = 0 := by
    have W0 : W 0 = 0 := by
      have hz := Wdata.blank n (by simp) (by simp)
      have pn : (p : ℤ) ∣ n := by exact_mod_cast G.p_dvd
      obtain ⟨m, hm⟩ := pn
      have v := Wdata.per.int_mul m 0
      have eq : (m : ℤ) * p = n := by simpa [mul_comm] using hm.symm
      simpa [eq, hz] using v.symm
    intro i j total nz
    have pi : p ∣ i := G.supp i (by omega) (by rwa [show n - i = j by omega])
    rcases Nat.eq_zero_or_pos i with iz | ip
    · subst i
      exact G.rows 0 (by omega) _
    by_cases interior : i < n
    swap
    · have eq : i = n := by omega
      subst i
      rw [show j = 0 by omega, G.skY, G.rows 0 (by omega), neg_zero]
    rw [show j = n - i by omega, Wdata.diag i ip interior]
    obtain ⟨m, hm⟩ := pi
    have per := Wdata.per.int_mul (m : ℤ) 0
    simpa [hm, W0, mul_comm] using per
  have fields := tied_selected_entry_fields h S em tie span ec a0 ae ed grid three pdiv pM four
    identX identY G Wdata dP old ygrid leading pivot old_support disjoint
  obtain ⟨B, sites, lead, band, sampleB, oddB, perB, firstB, active, disj⟩ := fields
  have slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      substXY Ψ (ent h.turn.xM) u v = (fun z : ℤ => Q z) (-(u : ℤ)) := by
    intro u v u0 v0 total
    rw [← identX]
    simpa using sliceQ u v u0 v0 total
  have values : ∀ i, 0 < i → i < n + a →
      substXY Ψ (ent h.turn.xM) (n + a - i) i =
        tiedPulseCycle (fun z : ℤ => (fun z : ℤ => Q z) (z - a)) d i := by
    intro i i0 iA
    rw [← identX]
    exact pulse.2.2.2.2.2.2.1 i i0 iA
  refine ⟨B, ?_⟩
  exact tied_physical_all_grades h zero one sites span ae ed four grid three pdiv pM belowX belowY
    agree ne lead band sampleB oddB perB firstB active disj pulse.2.2.2.2.2.1 values
    (fun z => Q z) pulse.1 slice pulse.2.2.2.2.1

 
/-- At a proper tied span, strict comparison gridding is exactly the
zero-band input needed by the lower/high-grade assembly. -/
theorem tied_carrier_grid_band
    {D d : ℕ} [NeZero D] [NeZero d]
    (S : Carrier HField D) (em : S.m = n) (ec : S.c = e) (dn : d ∣ n) (ed : e < d)
    (grid : ∀ i ≤ S.m + S.c, ∀ j ≤ S.m + S.c,
      i + j ≤ S.m + S.c → S.Y i j ≠ 0 → d ∣ i ∧ d ∣ j) :
    ∀ i j, n < i + j → i + j ≤ n + e → S.Y i j = 0 := by
  apply tied_entrance_zero_band dn ed
  intro i j lo hi ne
  exact grid i (by omega) j (by omega) (by omega) ne

 
/-- The old leading diagonal is genuinely disjoint from the comparison:
the profile is blank at the literal zero phase, and every old active site
is a multiple of its actual period. -/
theorem tied_comparison_disjoint_from_period
    {X Y : ℕ → ℕ → HField} {n p q t k : ℕ} {W : ℤ → HField}
    (G : Guard X Y n n 1 p) (Wdata : SkewExistenceAyb.Induction.Profile Y n n p q t k W) :
    ∀ i j, i + j = n → X i j ≠ 0 → Y i j = 0 := by
  have W0 : W 0 = 0 := by
    have h := Wdata.blank n (by simp) (by simp)
    have pn : (p : ℤ) ∣ n := by exact_mod_cast G.p_dvd
    obtain ⟨m, hm⟩ := pn
    have v := Wdata.per.int_mul m 0
    have eq : (m : ℤ) * p = n := by simpa [mul_comm] using hm.symm
    simpa [eq, h] using v.symm
  intro i j total nz
  have pi : p ∣ i := G.supp i (by omega) (by rwa [show n - i = j by omega])
  rcases Nat.eq_zero_or_pos i with iz | ip
  · subst i
    exact G.rows 0 (by omega) _
  by_cases interior : i < n
  swap
  · have eq : i = n := by omega
    subst i
    rw [show j = 0 by omega, G.skY, G.rows 0 (by omega), neg_zero]
  rw [show j = n - i by omega, Wdata.diag i ip interior]
  obtain ⟨m, hm⟩ := pi
  have per := Wdata.per.int_mul (m : ℤ) 0
  simpa [hm, W0, mul_comm] using per

 
/-- The strict age period is forced by the actual nonzero interior old
coefficient and its support divisor; no independent period-size premise
is needed. -/
theorem tied_age_period_strict [NeZero d]
    {n M P i : ℕ} (grid : n = M * d) (pdiv : P ∣ M)
    (i0 : 0 < i) (inside : i < n) (old_div : d * P ∣ i) : P < M := by
  have d0 : 0 < d := NeZero.pos d
  have Mpos : 0 < M := by
    by_contra hh
    have M0 : M = 0 := by omega
    rw [M0, Nat.zero_mul] at grid
    omega
  have Ple : P ≤ M := Nat.le_of_dvd Mpos pdiv
  by_contra hh
  have eq : P = M := by omega
  subst P
  have div : n ∣ i := by simpa [grid, Nat.mul_comm] using old_div
  have bound := Nat.le_of_dvd i0 div
  omega

 
/-- One jointly selected pulse period divides both tied old total and
old support step; the arithmetic needed by the high-grid age model is
therefore inherited rather than postulated independently. -/
theorem tied_selected_age_arithmetic [NeZero d]
    {n p t : ℕ} (dn : d ∣ n) (dp : d ∣ p) (dt : d ∣ t)
    (three : 3 * p ≤ n) :
    ∃ M P T, n = M * d ∧ p = P * d ∧ t = T * d ∧ 3 * P ≤ M := by
  obtain ⟨M, hm⟩ := dn
  obtain ⟨P, hp⟩ := dp
  obtain ⟨T, ht⟩ := dt
  refine ⟨M, P, T, by simpa [Nat.mul_comm] using hm,
    by simpa [Nat.mul_comm] using hp, by simpa [Nat.mul_comm] using ht, ?_⟩
  have d0 : 0 < d := NeZero.pos d
  have bound : (3 * P) * d ≤ M * d := by
    have h := three
    rw [hp, hm] at h
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  exact (Nat.mul_le_mul_right_iff d0).1 bound

 
/-- The *same* `lem:whole-layer` selection yields the pulse and preserves
the tied leading profile, old guard, and one common substitution. -/
theorem tied_whole_layer_joint_selection
    {D p q t k r : ℕ} [NeZero D] {W : ℤ → HField}
    (S : Carrier HField D) (tie : S.H = 0)
    (G : Guard S.X S.Y S.m S.m 1 p)
    (P : SkewExistenceAyb.Induction.Profile S.Y S.m S.m p q t k W)
    (tm : t ≤ S.m)
    (support : ∀ j ≤ S.m, S.Y j (S.m - j) ≠ 0 → r ∣ j)
    (anchor : Guard.layer S.Y S.m 0 (S.m - t) ≠ 0) :
    ∃ S' : Carrier HField D, ∃ Ψ : PowerSeries HField,
      S'.m = S.m ∧ S'.H = 0 ∧ S'.c = S.c ∧
      Changed S.X S.Y S'.X S'.Y ∧
      PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
      (∀ i j, S'.X i j = substXY Ψ S.X i j) ∧
      (∀ i j, S'.Y i j = substXY Ψ S.Y i j) ∧
      Guard S'.X S'.Y S'.m S'.m 1 p ∧
      SkewExistenceAyb.Induction.Profile S'.Y S'.m S'.m p q t k W ∧
      (∀ j ≤ S'.m, S'.Y j (S'.m - j) ≠ 0 → r ∣ j) ∧
      Guard.layer S'.Y S'.m 0 (S'.m - t) ≠ 0 ∧
      (S'.Lower (S.c + 1) ∨
        ∃ (a : ℕ) (_a0 : 0 < a) (_ae : a ≤ S'.c) (_low : S'.Lower a)
          (d : ℕ) (Q : ZMod D → HField),
          1 < d ∧ d < D ∧ d ∣ D ∧
          (∀ z, Q (z + d) = Q z) ∧
          (∀ k : ℕ, (∀ z, Q (z + k) = Q z) → d ∣ k) ∧
          (∀ z, Q (-(a : ZMod D) - z) = -Q z) ∧
          (∀ z : ℤ, 1 ≤ z → z ≤ (S'.c : ℤ) - a → Q z = 0) ∧
          (∀ z : ℤ, -(S'.c : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → Q z = 0) ∧
          (∀ u v : ℕ, 0 < u → 0 < v → u + v = S'.m + a →
            S'.X u v = Q (-(u : ℤ)))) := by
  obtain ⟨S', em, eH, ec, changed, pulse⟩ := tied_whole_layer_pulse_profile S tie
  obtain ⟨Ψ, Ψ0, Ψ1, ex, ey⟩ := OriginalStop.changed_subst_both changed
  have guard : Guard S'.X S'.Y S'.m S'.m 1 p := by
    simpa only [em] using Changed.tied_guard changed G
  have prof : SkewExistenceAyb.Induction.Profile S'.Y S'.m S'.m p q t k W := by
    simpa only [em] using Changed.tied_profile changed G P
  obtain ⟨supp, piv⟩ := Changed.tied_support_anchor changed G tm support anchor
  refine ⟨S', Ψ, em, eH, ec, changed, Ψ0, Ψ1, ex, ey, guard, prof, ?_, ?_, pulse⟩
  · simpa only [em] using supp
  · simpa only [em] using piv

 
/-- `lem:whole-layer` selection and the tied leading profile refer to a
single actual changed pair, and that pair is represented by one common
substitution on both original arrays. -/
theorem tied_selected_single_substitution
    {k p q t d r : ℕ} [NeZero k] {W : ℤ → HField}
    (S : Carrier HField k) (G : Guard S.X S.Y S.m S.m 1 p)
    (P : SkewExistenceAyb.Induction.Profile S.Y S.m S.m p q t d W) (tm : t ≤ S.m)
    (support : ∀ j ≤ S.m, S.Y j (S.m - j) ≠ 0 → r ∣ j)
    (anchor : Guard.layer S.Y S.m 0 (S.m - t) ≠ 0) :
    ∃ S' : Carrier HField k, ∃ Ψ : PowerSeries HField,
      S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧
      Changed S.X S.Y S'.X S'.Y ∧
      PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
      (∀ i j, S'.X i j = substXY Ψ S.X i j) ∧
      (∀ i j, S'.Y i j = substXY Ψ S.Y i j) ∧
      Guard S'.X S'.Y S'.m S'.m 1 p ∧
      SkewExistenceAyb.Induction.Profile S'.Y S'.m S'.m p q t d W ∧
      (∀ j ≤ S'.m, S'.Y j (S'.m - j) ≠ 0 → r ∣ j) ∧
      Guard.layer S'.Y S'.m 0 (S'.m - t) ≠ 0 ∧
      (S'.Lower (S.c + 1) ∨ ∃ R, R ≤ S'.c ∧
        TiedFirstXPulse S'.X S'.m (S'.m + S'.c) R) := by
  obtain ⟨S', em, eH, ec, eQ, changed, guard, prof, supp, pivot, alt⟩ :=
    tied_shared_carrier_from_whole_layer S G P tm support anchor
  obtain ⟨Ψ, Ψ0, Ψ1, ex, ey⟩ := OriginalStop.changed_subst_both changed
  exact ⟨S', Ψ, em, eH, ec, eQ, changed, Ψ0, Ψ1, ex, ey, guard, prof, supp, pivot, alt⟩

 
/-- If the actual selected carrier arrays are literally the two coequal
tables under the selected initial substitution, the one common change from
`lem:whole-layer` composes to one common physical substitution. -/
theorem tied_selected_physical_join {D p q t k r : ℕ} [NeZero D]
    {F₀ G₀ : Diagram} {N : ℕ} {W : ℤ → HField}
    (h : Coequal F₀ G₀ N) {φ : PowerSeries HField}
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (S : Carrier HField D) (tie : S.H = 0)
    (identX : S.X = substXY φ (ent h.turn.xM))
    (identY : S.Y = substXY φ (ent h.xM))
    (G : Guard S.X S.Y S.m S.m 1 p)
    (P : SkewExistenceAyb.Induction.Profile S.Y S.m S.m p q t k W)
    (tm : t ≤ S.m)
    (support : ∀ j ≤ S.m, S.Y j (S.m - j) ≠ 0 → r ∣ j)
    (anchor : Guard.layer S.Y S.m 0 (S.m - t) ≠ 0) :
    ∃ S' : Carrier HField D, ∃ Ψ : PowerSeries HField,
      S'.m = S.m ∧ S'.H = 0 ∧ S'.c = S.c ∧
      PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
      (∀ i j, S'.X i j = substXY Ψ (ent h.turn.xM) i j) ∧
      (∀ i j, S'.Y i j = substXY Ψ (ent h.xM) i j) ∧
      (∀ i j, i + j = S.m →
        S'.X i j = S.X i j ∧ S'.Y i j = S.Y i j) ∧
      Guard S'.X S'.Y S'.m S'.m 1 p ∧
      SkewExistenceAyb.Induction.Profile S'.Y S'.m S'.m p q t k W ∧
      (∀ j ≤ S'.m, S'.Y j (S'.m - j) ≠ 0 → r ∣ j) ∧
      Guard.layer S'.Y S'.m 0 (S'.m - t) ≠ 0 ∧
      (S'.Lower (S.c + 1) ∨
        ∃ (a : ℕ) (_a0 : 0 < a) (_ae : a ≤ S'.c) (_low : S'.Lower a)
          (d : ℕ) (Q : ZMod D → HField),
          1 < d ∧ d < D ∧ d ∣ D ∧
          (∀ z, Q (z + d) = Q z) ∧
          (∀ k : ℕ, (∀ z, Q (z + k) = Q z) → d ∣ k) ∧
          (∀ z, Q (-(a : ZMod D) - z) = -Q z) ∧
          (∀ z : ℤ, 1 ≤ z → z ≤ (S'.c : ℤ) - a → Q z = 0) ∧
          (∀ z : ℤ, -(S'.c : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → Q z = 0) ∧
          (∀ u v : ℕ, 0 < u → 0 < v → u + v = S'.m + a →
            S'.X u v = Q (-(u : ℤ)))) := by
  obtain ⟨S', χ, em, eH, ec, changed, χ0, χ1, ex, ey, guard, prof, supp, piv, pulse⟩ :=
    tied_whole_layer_joint_selection S tie G P tm support anchor
  let Ψ := PowerSeries.subst χ φ
  have Ψ0 : PowerSeries.constantCoeff Ψ = 0 := by
    have val := powC_subst (χ := φ) χ0 0 1
    rw [sum_range_one, show powC φ 0 1 = 0 from powC_of_lt φ0 (by omega), mul_zero] at val
    simpa only [powC, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] using val
  have Ψ1 : coeff 1 Ψ = 1 := by
    have val := powC_subst (χ := φ) χ0 1 1
    rw [sum_range_succ, sum_range_one, show powC φ 0 1 = 0 from powC_of_lt φ0 (by omega),
      mul_zero, zero_add, powC_self χ0 χ1, one_mul] at val
    simpa only [powC, pow_one, φ1] using val
  refine ⟨S', Ψ, em, eH, ec, Ψ0, Ψ1, ?_, ?_, ?_, guard, prof, supp, piv, pulse⟩
  · intro i j
    rw [ex, identX, substXY_comp χ0 φ0]
  · intro i j
    rw [ey, identY, substXY_comp χ0 φ0]
  · intro i j total
    have diag := Changed.tied_diagonals changed G
    exact ⟨diag.1 i j total, diag.2 i j total⟩

 
end SkewExistenceAyb.FirstGrid
