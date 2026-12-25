/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseOverrunShortMean

/-! # Higher old partner grades

The score index is a grade index, not a new modulus. The physical complementary
coordinate is read directly from the actual `V_j` table.
-/
namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb
open SkewGluing (Diagram)
open SkewExistenceAyb.History SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

/-- Exact score/quotient–residue reading of a higher partner. The equality is
padded only as the original tables are, and makes no periodicity assertion. -/
theorem higher_partner_table_read (Y : ℕ → ℕ → HField) {N s v w τ : ℕ} (i : ℤ) :
    table Y N v s τ w i =
      tabC Y N (v + w * s) ((N : ℤ) - (i * s + τ)) := by
  unfold table tabC
  change zent Y _ _ = zent Y _ _
  congr 1 <;> push_cast <;> ring

/-- The actual quotient–residue representation at a fitting higher-grade site. -/
theorem higher_partner_quotient_residue {N s v w z : ℕ} (s0 : 0 < s)
    (fit : z + (v + w * s) ≤ N) :
    ∃ i τ, τ < s ∧ i * s + τ = N - z ∧
      ((N : ℤ) - ((i : ℤ) * s + τ)) = z := by
  refine ⟨(N - z) / s, (N - z) % s, Nat.mod_lt _ s0, ?_, ?_⟩
  · simpa only [Nat.mul_comm] using Nat.div_add_mod (N - z) s
  · have eq := Nat.div_add_mod (N - z) s
    have e : (N - z) / s * s + (N - z) % s = N - z := by
      simpa only [Nat.mul_comm] using eq
    have ez : (((N - z) / s * s + (N - z) % s : ℕ) : ℤ) = (N : ℤ) - z := by omega
    push_cast at ez
    omega

/-- A higher regular table period becomes a `p`-step between two actual
opposite entries. The lower fitted bound includes the score index `w`; no
endpoint or simultaneous class is silently added. -/
theorem higher_partner_regular_transport
    {F G : Diagram} {N H δ p P Q t D q₀ l s v W w τ σ : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    {l' γ R : ℤ}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (_hH : H ≤ N) (_hδ : δ ≤ H)
    (s0 : 0 < s) (divisor : directPrefixDivisor X (N - H) p (H - δ) = P)
    (sP : s ∣ P)
    (split : RegularSplit s N ((N : ℤ) - N) v l' τ σ R γ)
    (hprefix : (((N - H) / s + W : ℕ) : ℤ) ≤ R)
    (last : W * s + v < H - δ)
    (wW : w ≤ W) {i : ℤ}
    (il : l' - ((N : ℤ) - σ) / s + w ≤ i)
    (ih : i + (p / s : ℕ) ≤ ((N : ℤ) - τ) / s)
    (physical0 : 0 ≤ (N : ℤ) - ((i + (p / s : ℕ)) * s + τ))
    (physicalN : (N : ℤ) - ((i + (p / s : ℕ)) * s + τ) +
      p + (v + w * s : ℕ) ≤ N) :
    let z := (N : ℤ) - ((i + (p / s : ℕ)) * s + τ)
    0 ≤ z ∧ z + p + (v + w * s : ℕ) ≤ N ∧
      tabC Y N (v + w * s) (z + p) = tabC Y N (v + w * s) z := by
  refine ⟨physical0, physicalN, ?_⟩
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have sp : s ∣ p := sP.trans Pp
  have sm : s ∣ N - H := sp.trans LD.p_dvd
  have ps : p / s * s = p := Nat.div_mul_cancel sp
  have ms : (N - H) / s * s = N - H := Nat.div_mul_cancel sm
  have facts := arrayFacts data pre
  have grid : ∀ u u', u + u' ≤ ((N - H) / s + W) * s + v →
      X u u' ≠ 0 → s ∣ u ∧ s ∣ u' := by
    intro u u' fit ne
    have bound : u + u' < (N - H) + (H - δ) := by
      rw [Nat.add_mul, ms] at fit
      omega
    obtain ⟨da, db⟩ := directPrefixDivisor_grid facts.X_skew divisor bound ne
    exact ⟨sP.trans da, sP.trans db⟩
  have e := regular_prefix_step data LD pQ low (Nat.sub_le N H) pre s0 sp split hprefix grid
    wW il ih
  rw [higher_partner_table_read, higher_partner_table_read] at e
  have castps : (((p / s : ℕ) : ℤ) * s) = p := by exact_mod_cast ps
  have arg : (N : ℤ) - (i * s + τ) =
      (N : ℤ) - ((i + (p / s : ℕ)) * s + τ) + p := by
    push_cast
    nlinarith
  rw [arg] at e
  exact e.symm

set_option maxHeartbeats 800000 in
/-- Complete physical regular `p`-transport at the higher old grade. The two
actual exponents of the lower endpoint are required off `s`; quotient,
residue, split and both fitted bounds are constructed from the physical pair. -/
theorem higher_partner_regular_physical_step
    {F G : Diagram} {N H δ p P Q t D q₀ l s v W z : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H)
    (s0 : 0 < s) (vs : v < s)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (sP : s ∣ P)
    (room : (N - H) / s + W ≤ N / s) (last : W * s + v < H - δ)
    (fit : z + p + (v + W * s) ≤ N)
    (off1 : ¬s ∣ N - z - p) (off2 : ¬s ∣ z + (v + W * s)) :
    tabC Y N (v + W * s) ((z : ℤ) + p) = tabC Y N (v + W * s) z := by
  let b := N - z - p
  let c := z + (v + W * s)
  let i := b / s
  let j := c / s
  let τ := b % s
  let σ := c % s
  let R := N / s
  let γ := N % s
  let q : ℤ := (i : ℤ) + j + (p / s : ℕ) - W
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have sp : s ∣ p := sP.trans Pp
  have ps : p / s * s = p := Nat.div_mul_cancel sp
  have bs : i * s + τ = b := by simpa only [i, τ, Nat.mul_comm] using Nat.div_add_mod b s
  have cs : j * s + σ = c := by simpa only [j, σ, Nat.mul_comm] using Nat.div_add_mod c s
  have Ns : R * s + γ = N := by simpa only [R, γ, Nat.mul_comm] using Nat.div_add_mod N s
  have τs : τ < s := Nat.mod_lt _ s0
  have σs : σ < s := Nat.mod_lt _ s0
  have γs : γ < s := Nat.mod_lt _ s0
  have τ0 : 0 < τ := Nat.pos_of_ne_zero fun hz => off1 (Nat.dvd_of_mod_eq_zero hz)
  have σ0 : 0 < σ := Nat.pos_of_ne_zero fun hz => off2 (Nat.dvd_of_mod_eq_zero hz)
  have bplus : b + p = N - z := by dsimp [b]; omega
  have cplus : c + p ≤ N := by dsimp [c]; omega
  have sz : (0 : ℤ) < s := by exact_mod_cast s0
  have splitEq : (N : ℤ) + v = q * s + τ + σ := by
    have bs' : (i : ℤ) * s + τ = b := by exact_mod_cast bs
    have cs' : (j : ℤ) * s + σ = c := by exact_mod_cast cs
    have ps' : ((p / s : ℕ) : ℤ) * s = p := by exact_mod_cast ps
    have raw : b + c + p = N + v + W * s := by dsimp [b, c]; omega
    have raw' : (b : ℤ) + c + p = N + v + W * s := by exact_mod_cast raw
    dsimp only [q]
    linear_combination -raw' - bs' - cs' - ps'
  have split : RegularSplit s N ((N : ℤ) - N) v q τ σ R γ :=
    { s_pos := sz
      v0 := Int.natCast_nonneg _
      vs := by exact_mod_cast vs
      e0 := by omega
      es := by rwa [sub_self]
      γ0 := Int.natCast_nonneg _
      γs := by exact_mod_cast γs
      total := by rw [sub_self, add_zero]; exact_mod_cast Ns.symm
      split := splitEq
      τ0 := by exact_mod_cast τ0
      τs := by exact_mod_cast τs
      σ0 := by exact_mod_cast σ0
      σs := by exact_mod_cast σs }
  have jc : (j : ℤ) + (p / s : ℕ) ≤ ((N : ℤ) - σ) / s := by
    apply (Int.le_ediv_iff_mul_le sz).2
    have jj : ((j : ℤ) + (p / s : ℕ)) * s + σ = c + p := by
      have a : (j : ℤ) * s + σ = c := by exact_mod_cast cs
      have b : ((p / s : ℕ) : ℤ) * s = p := by exact_mod_cast ps
      linear_combination a + b
    omega
  have il : q - ((N : ℤ) - σ) / s + W ≤ i := by dsimp only [q]; omega
  have ih : (i : ℤ) + (p / s : ℕ) ≤ ((N : ℤ) - τ) / s := by
    apply (Int.le_ediv_iff_mul_le sz).2
    have ii : ((i : ℤ) + (p / s : ℕ)) * s + τ = b + p := by
      have a : (i : ℤ) * s + τ = b := by exact_mod_cast bs
      have b : ((p / s : ℕ) : ℤ) * s = p := by exact_mod_cast ps
      linear_combination a + b
    omega
  have zread : (N : ℤ) - (((i : ℤ) + (p / s : ℕ)) * s + τ) = z := by
    have ii : ((i : ℤ) + (p / s : ℕ)) * s + τ = b + p := by
      have a : (i : ℤ) * s + τ = b := by exact_mod_cast bs
      have b : ((p / s : ℕ) : ℤ) * s = p := by exact_mod_cast ps
      linear_combination a + b
    have bp : (b : ℤ) + p = N - z := by omega
    omega
  have result := higher_partner_regular_transport data LD pQ low pre hH hδ s0 divisor sP split
    (by exact_mod_cast room) last (wW := le_rfl) il ih (by rw [zread]; omega)
    (by rw [zread]; exact_mod_cast fit)
  simpa only [zread] using result.2.2

/-- One regular residue test on the short class controls both actual exponent
residues on every lift. It does not fill either exceptional residue. -/
theorem higher_partner_regular_class_residues
    {N L p I b grade : ℕ} (Lp : L ∣ p) (LI : L ∣ I)
    (first : ¬(L : ℤ) ∣ (N : ℤ) - b - p)
    (second : ¬(L : ℤ) ∣ (b : ℤ) + grade) :
    ∀ z : ℕ, z + p + grade ≤ N → (Nat.gcd p I : ℤ) ∣ (z : ℤ) - b →
      ¬L ∣ N - z - p ∧ ¬L ∣ z + grade := by
  have Ld : L ∣ Nat.gcd p I := Nat.dvd_gcd Lp LI
  have Ld' : (L : ℤ) ∣ (Nat.gcd p I : ℤ) := by exact_mod_cast Ld
  intro z fit cls
  have zclass : (L : ℤ) ∣ (z : ℤ) - b := Ld'.trans cls
  constructor
  · intro contra
    have d : (L : ℤ) ∣ (((N - z - p : ℕ) : ℤ)) := by exact_mod_cast contra
    have asInt : (((N - z - p : ℕ) : ℤ)) = (N : ℤ) - z - p := by omega
    rw [asInt] at d
    apply first
    convert d.add zclass using 1
    ring
  · intro contra
    have d : (L : ℤ) ∣ (((z + grade : ℕ) : ℤ)) := by exact_mod_cast contra
    apply second
    convert d.sub zclass using 1
    push_cast
    ring

/-- A complete short mirrored mean on a physically regular class, using the
actual higher linked-list period rather than a presumed base-grade period.
The two exceptional residues are explicitly excluded at every used start. -/
theorem higher_partner_short_regular_mean
    {F G : Diagram} {N H δ U r L p P I w b Q t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero (p / Nat.gcd p I)]
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (room : 3 * p ≤ N - H)
    (p0 : 0 < p) (I0 : 0 < I) (Ip : I < p)
    (L0 : 0 < L) (Lm : L ∣ N - H) (LU : L ∣ U) (Lw : L ∣ w)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L) (sL : U + r - (H - δ) < L)
    (wold : w < H - δ) (w0 : 0 < w) (wU : w ≤ U)
    (b0 : 0 < b) (bd : b ≤ Nat.gcd p I)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P) (LI : L ∣ I)
    (first : ¬(L : ℤ) ∣ (N : ℤ) - b - p)
    (second : ¬(L : ℤ) ∣ (b : ℤ) + (U + r - w : ℕ)) :
    0 < U + r - w ∧ U + r - w < H - δ ∧
      ∑ z : ZMod (p / Nat.gcd p I), tabX X N H w (N - I : ℕ) *
        (tabC Y N (U + r - w) (b + (Nat.gcd p I : ℤ) * z.val) -
         tabC Y N (U + r - w) (b + (Nat.gcd p I : ℤ) * z.val + I)) = 0 := by
  have facts := arrayFacts data pre
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have regular := higher_partner_regular_class_residues (LP.trans Pp) LI first second
  have idx := overrun_short_higher_linked_grade hH hδ L0 Lm LU Lw old pulse last
    r0 rL sL wold w0 wU
  have grade : r + ((U - w) / L) * L = U + r - w := by omega
  apply overrun_short_mirror_mean hH room p0 I0 Ip hδ old pulse last r0 L0
    sL wold w0 wU Lw b0 bd facts.X_skew
  intro z z0 zN cls
  obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le z0
  have fit : u + p + (U + r - w) ≤ N := by omega
  obtain ⟨off1, off2⟩ := regular u fit cls
  have fit' : u + p + (r + ((U - w) / L) * L) ≤ N := by rwa [grade]
  have off2' : ¬L ∣ u + (r + ((U - w) / L) * L) := by rwa [grade]
  have step := higher_partner_regular_physical_step data LD pQ low pre hH hδ L0 rL divisor LP
    idx.2.2.2.2 (by omega) fit' off1 off2'
  simpa only [grade] using step

/-- Earlier old costs do not change the second exceptional residue of the
chosen class: every active `w` and the greatest old cost `U` are on `L`. -/
theorem higher_partner_old_grade_residue {L U r w b : ℕ}
    (LU : L ∣ U) (Lw : L ∣ w) (wU : w ≤ U)
    (safe : ¬(L : ℤ) ∣ (b : ℤ) + r) :
    ¬(L : ℤ) ∣ (b : ℤ) + (U + r - w : ℕ) := by
  intro bad
  have d : L ∣ U - w := Nat.dvd_sub LU Lw
  have dz : (L : ℤ) ∣ ((U - w : ℕ) : ℤ) := by exact_mod_cast d
  apply safe
  have e := bad.sub dz
  convert e using 1
  have grade : U + r - w = (U - w) + r := by omega
  rw [grade]
  push_cast
  ring

/-- The entire positive old response has zero short mean on a single
physically regular class, including all higher linked grades. -/
theorem higher_partner_short_positive_regular_mean
    {F G : Diagram} {N H δ U r L p P I b Q t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero (p / Nat.gcd p I)]
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (room : 3 * p ≤ N - H)
    (p0 : 0 < p) (I0 : 0 < I) (Ip : I < p)
    (L0 : 0 < L) (Lm : L ∣ N - H) (LU : L ∣ U) (LI : L ∣ I)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L) (sL : U + r - (H - δ) < L)
    (b0 : 0 < b) (bd : b ≤ Nat.gcd p I)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (activeMax : ∀ w < H - δ, tabX X N H w (N - I : ℕ) ≠ 0 → w ≤ U)
    (first : ¬(L : ℤ) ∣ (N : ℤ) - b - p)
    (second : ¬(L : ℤ) ∣ (b : ℤ) + r) :
    ∑ z : ZMod (p / Nat.gcd p I), ∑ w ∈ Ico 1 (H - δ),
      tabX X N H w (N - I : ℕ) *
        (tabC Y N (H - δ + (U + r - (H - δ)) - w)
            (b + (Nat.gcd p I : ℤ) * z.val) -
         tabC Y N (H - δ + (U + r - (H - δ)) - w)
            (b + (Nat.gcd p I : ℤ) * z.val + I)) = 0 := by
  have facts := arrayFacts data pre
  have grid := reverse_overrun_old_grid_of_counted hH hδ facts.X_skew divisor LP
  rw [sum_comm]
  apply sum_eq_zero
  intro w hw
  have w0 : 0 < w := (mem_Ico.mp hw).1
  have wold : w < H - δ := (mem_Ico.mp hw).2
  by_cases zero : tabX X N H w (N - I : ℕ) = 0
  · simp [zero]
  have Lw := overrun_old_cost_grid hH hδ Lm grid wold zero
  have wU := activeMax w wold zero
  have second' := higher_partner_old_grade_residue LU Lw wU second
  have mean := higher_partner_short_regular_mean data LD pQ low pre hH hδ room p0 I0 Ip
    L0 Lm LU Lw old pulse last r0 rL sL wold w0 wU b0 bd divisor LP LI first second'
  have grade : H - δ + (U + r - (H - δ)) - w = U + r - w := by omega
  simpa only [grade] using mean.2.2

/-- A higher mixed table period becomes a `p`-step on its actual opposite
entries. The positive-lift lower bound is retained, so the simultaneous pair
is never filled in. -/
theorem higher_partner_mixed_transport
    {F G : Diagram} {N H δ p P Q t D q₀ l s v W w l' σ γ R i : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (s0 : 0 < s) (vs : v < s) (γs : γ < s)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (sP : s ∣ P)
    (total : N = R * s + γ) (split : N + v = l' * s + σ)
    (σ0 : 0 < σ) (σs : σ < s)
    (hprefix : (N - H) / s + W ≤ R)
    (last : W * s + v < H - δ)
    (wW : w ≤ W)
    (il : max 1 (w + (l' - (N - σ) / s)) ≤ i)
    (ih : i + p / s ≤ R)
    (physical0 : 0 ≤ (N : ℤ) - ((i + p / s : ℕ) : ℤ) * s)
    (physicalN : (N : ℤ) - ((i + p / s : ℕ) : ℤ) * s +
      p + (v + w * s : ℕ) ≤ N) :
    let z := (N : ℤ) - ((i + p / s : ℕ) : ℤ) * s
    0 ≤ z ∧ z + p + (v + w * s : ℕ) ≤ N ∧
      tabC Y N (v + w * s) (z + p) = tabC Y N (v + w * s) z := by
  refine ⟨physical0, physicalN, ?_⟩
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have sp : s ∣ p := sP.trans Pp
  have sm : s ∣ N - H := sp.trans LD.p_dvd
  have ps : p / s * s = p := Nat.div_mul_cancel sp
  have ms : (N - H) / s * s = N - H := Nat.div_mul_cancel sm
  have facts := arrayFacts data pre
  have grid : ∀ u u', u + u' ≤ ((N - H) / s + W) * s + v →
      X u u' ≠ 0 → s ∣ u ∧ s ∣ u' := by
    intro u u' fit ne
    have bound : u + u' < (N - H) + (H - δ) := by
      rw [Nat.add_mul, ms] at fit
      omega
    obtain ⟨da, db⟩ := directPrefixDivisor_grid facts.X_skew divisor bound ne
    exact ⟨sP.trans da, sP.trans db⟩
  have e := mixed_arbitrary_prefix_step data LD pQ low (Nat.sub_le N H) pre
    s0 sp vs s0 γs (Nat.add_zero N) (by simpa only [Nat.add_zero] using total) split σ0 σs
    hprefix grid wW il ih
  rw [higher_partner_table_read, higher_partner_table_read] at e
  have castps : (((p / s : ℕ) : ℤ) * s) = p := by exact_mod_cast ps
  have arg : (N : ℤ) - ((i : ℤ) * s + 0) =
      (N : ℤ) - ((i + p / s : ℕ) : ℤ) * s + p := by
    push_cast
    nlinarith
  simp only [Nat.cast_zero, add_zero] at e
  have arg' : (N : ℤ) - (i : ℤ) * s =
      (N : ℤ) - ((i + p / s : ℕ) : ℤ) * s + p := by simpa using arg
  rw [arg'] at e
  exact e.symm

/-- The mixed period in the other orientation is read by the true skew
reflection at the higher partner's own total. -/
theorem higher_partner_reflected_transport {K : Type*} [Field K]
    {Y : ℕ → ℕ → K} {N grade p : ℕ} (skew : ∀ a b, Y a b = -Y b a)
    {z : ℤ}
    (reflected : tabC Y N grade ((N : ℤ) - grade - (z + p)) =
      tabC Y N grade ((N : ℤ) - grade - z)) :
    tabC Y N grade (z + p) = tabC Y N grade z := by
  have a := reverse_tabC_skew skew (N := N) (v := grade) (z + p)
  have b := reverse_tabC_skew skew (N := N) (v := grade) z
  linear_combination a - b - reflected

end SkewExistenceAyb.AfterChange
