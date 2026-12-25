/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseOverrunHighPartners

/-! # Higher mixed partner periods and short means

The physical mixed split is built on the true side. Simultaneous endpoints
remain excluded; no `P`-step is inferred from the leading `p`-step.
-/
namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb
open SkewGluing (Diagram)
open SkewExistenceAyb.History SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

set_option maxHeartbeats 800000 in
/-- A physical higher mixed pair, with its grid exponent on the first side,
has the actual linked-list `p`-step. The other exponent is required off-grid. -/
theorem higher_partner_mixed_physical_step
    {F G : Diagram} {N H δ p P Q t D q₀ l s v W z : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (s0 : 0 < s) (vs : v < s) (grade0 : 0 < v + W * s)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (sP : s ∣ P)
    (room : (N - H) / s + W ≤ N / s) (last : W * s + v < H - δ)
    (fit : z + p + (v + W * s) ≤ N)
    (on : s ∣ N - z - p) (off : ¬s ∣ z + (v + W * s)) :
    tabC Y N (v + W * s) ((z : ℤ) + p) = tabC Y N (v + W * s) z := by
  let b := N - z - p
  let c := z + (v + W * s)
  let i := b / s
  let j := c / s
  let σ := c % s
  let R := N / s
  let γ := N % s
  let q := (N + v) / s
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have sp : s ∣ p := sP.trans Pp
  have ps : p / s * s = p := Nat.div_mul_cancel sp
  have bs : i * s = b := Nat.div_mul_cancel on
  have cs : j * s + σ = c := by simpa only [j, σ, Nat.mul_comm] using Nat.div_add_mod c s
  have Ns : R * s + γ = N := by simpa only [R, γ, Nat.mul_comm] using Nat.div_add_mod N s
  have σs : σ < s := Nat.mod_lt _ s0
  have γs : γ < s := Nat.mod_lt _ s0
  have σ0 : 0 < σ := Nat.pos_of_ne_zero fun hz => off (Nat.dvd_of_mod_eq_zero hz)
  have raw : b + c + p = N + v + W * s := by dsimp [b, c]; omega
  have cplus : c + p ≤ N := by dsimp [c]; omega
  have bplus : b + p = N - z := by dsimp [b]; omega
  have b0 : 0 < b := by dsimp [b]; omega
  have modEq : (N + v) % s = σ := by
    have bm : b % s = 0 := Nat.mod_eq_zero_of_dvd on
    have pm : p % s = 0 := Nat.mod_eq_zero_of_dvd sp
    have left : (b + c + p) % s = c % s := by simp [Nat.add_mod, bm, pm]
    have right : (N + v + W * s) % s = (N + v) % s := by simp [Nat.add_mod]
    rw [raw, right] at left
    exact left
  have qtot : q * s + σ = N + v := by
    have eq := Nat.div_add_mod (N + v) s
    simpa only [q, modEq, Nat.mul_comm] using eq
  have indexEq : i + j + p / s = q + W := by
    have left : (i + j + p / s) * s + σ = b + c + p := by
      rw [Nat.add_mul, Nat.add_mul, bs, ps]
      omega
    have right : (q + W) * s + σ = N + v + W * s := by
      rw [Nat.add_mul]
      omega
    have eq : (i + j + p / s) * s = (q + W) * s := by omega
    exact Nat.eq_of_mul_eq_mul_right s0 eq
  have il : max 1 (W + (q - (N - σ) / s)) ≤ i := by
    have Wi : W ≤ i := (Nat.le_div_iff_mul_le s0).2 (by
      dsimp only [i, b] at *
      omega)
    have ji : j + p / s ≤ (N - σ) / s := (Nat.le_div_iff_mul_le s0).2 (by
      rw [Nat.add_mul, ps]
      omega)
    apply max_le
    · have ie : 0 < i := by
        by_contra no
        have iz : i = 0 := by omega
        rw [iz, zero_mul] at bs
        omega
      omega
    · by_cases hq : q ≤ (N - σ) / s
      · rw [Nat.sub_eq_zero_of_le hq, add_zero]
        exact Wi
      · have eq := Nat.sub_add_cancel (show (N - σ) / s ≤ q by omega)
        omega
  have ih : i + p / s ≤ R := by
    apply (Nat.le_div_iff_mul_le s0).2
    rw [Nat.add_mul, bs, ps]
    omega
  have zread : (N : ℤ) - ((i + p / s : ℕ) : ℤ) * s = z := by
    have ii : (i + p / s) * s = b + p := by rw [Nat.add_mul, bs, ps]
    have cast : (((i + p / s) * s : ℕ) : ℤ) = (b : ℤ) + p := by exact_mod_cast ii
    push_cast at cast
    omega
  have step := higher_partner_mixed_transport data LD pQ low pre s0 vs γs divisor sP
    Ns.symm qtot.symm σ0 σs room last (wW := le_rfl) il ih (by rw [zread]; omega)
    (by rw [zread]; exact_mod_cast fit)
  simpa only [zread] using step.2.2

/-- The physically mixed pair in the other orientation is transferred by
skew reflection at its own higher grade. Both reflected endpoints are genuine. -/
theorem higher_partner_mixed_reflected_physical_step
    {F G : Diagram} {N H δ p P Q t D q₀ l s v W z : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (s0 : 0 < s) (vs : v < s) (grade0 : 0 < v + W * s)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (sP : s ∣ P)
    (room : (N - H) / s + W ≤ N / s) (last : W * s + v < H - δ)
    (fit : z + p + (v + W * s) ≤ N)
    (off : ¬s ∣ N - z - p) (on : s ∣ z + (v + W * s)) :
    tabC Y N (v + W * s) ((z : ℤ) + p) = tabC Y N (v + W * s) z := by
  let u := N - (z + p + (v + W * s))
  have ufit : u + p + (v + W * s) ≤ N := by dsimp [u]; omega
  have uon : s ∣ N - u - p := by
    have e : N - u - p = z + (v + W * s) := by dsimp [u]; omega
    rwa [e]
  have uoff : ¬s ∣ u + (v + W * s) := by
    have e : u + (v + W * s) = N - z - p := by dsimp [u]; omega
    rwa [e]
  have step := higher_partner_mixed_physical_step data LD pQ low pre s0 vs grade0 divisor sP
    room last ufit uon uoff
  apply higher_partner_reflected_transport (arrayFacts data pre).Y_skew
  have a : (N : ℤ) - (v + W * s : ℕ) - ((z : ℤ) + p) = u := by dsimp [u]; omega
  have b : (N : ℤ) - (v + W * s : ℕ) - z = (u : ℤ) + p := by dsimp [u]; omega
  rw [a, b]
  exact step.symm

/-- On the short class the first exponent stays private and the second stays
on-grid. This is the reflected mixed orientation used by private exterior sites. -/
theorem higher_partner_reflected_mixed_class_residues
    {N L p I b grade : ℕ} (Lp : L ∣ p) (LI : L ∣ I)
    (first : ¬(L : ℤ) ∣ (N : ℤ) - b - p)
    (second : (L : ℤ) ∣ (b : ℤ) + grade) :
    ∀ z : ℕ, z + p + grade ≤ N → (Nat.gcd p I : ℤ) ∣ (z : ℤ) - b →
      ¬L ∣ N - z - p ∧ L ∣ z + grade := by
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
  · have d := second.add zclass
    have cast : (L : ℤ) ∣ (((z + grade : ℕ) : ℤ)) := by
      convert d using 1
      push_cast
      ring
    exact_mod_cast cast

/-- The two mixed residue conditions are constant along the short
`gcd(p,I)` class. The second, simultaneous residue remains excluded. -/
theorem higher_partner_mixed_class_residues
    {N L p I b grade : ℕ} (Lp : L ∣ p) (LI : L ∣ I)
    (first : (L : ℤ) ∣ (N : ℤ) - b - p)
    (second : ¬(L : ℤ) ∣ (b : ℤ) + grade) :
    ∀ z : ℕ, z + p + grade ≤ N → (Nat.gcd p I : ℤ) ∣ (z : ℤ) - b →
      L ∣ N - z - p ∧ ¬L ∣ z + grade := by
  have Ld : L ∣ Nat.gcd p I := Nat.dvd_gcd Lp LI
  have Ld' : (L : ℤ) ∣ (Nat.gcd p I : ℤ) := by exact_mod_cast Ld
  intro z fit cls
  have zclass : (L : ℤ) ∣ (z : ℤ) - b := Ld'.trans cls
  constructor
  · have d := first.sub zclass
    have e : (((N - z - p : ℕ) : ℤ)) = (N : ℤ) - z - p := by omega
    have cast : (L : ℤ) ∣ (((N - z - p : ℕ) : ℤ)) := by
      rw [e]
      convert d using 1
      ring
    exact_mod_cast cast
  · intro contra
    have d : (L : ℤ) ∣ (((z + grade : ℕ) : ℤ)) := by exact_mod_cast contra
    apply second
    convert d.sub zclass using 1
    push_cast
    ring

/-- A complete short mirrored mean on one physical mixed class. Only the
linked `p`-step is used; no counted `P`-step or simultaneous endpoint is
asserted. -/
theorem higher_partner_short_mixed_mean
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
    (first : (L : ℤ) ∣ (N : ℤ) - b - p)
    (second : ¬(L : ℤ) ∣ (b : ℤ) + (U + r - w : ℕ)) :
    0 < U + r - w ∧ U + r - w < H - δ ∧
      ∑ z : ZMod (p / Nat.gcd p I), tabX X N H w (N - I : ℕ) *
        (tabC Y N (U + r - w) (b + (Nat.gcd p I : ℤ) * z.val) -
         tabC Y N (U + r - w) (b + (Nat.gcd p I : ℤ) * z.val + I)) = 0 := by
  have facts := arrayFacts data pre
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have mixed := higher_partner_mixed_class_residues (LP.trans Pp) LI first second
  have idx := overrun_short_higher_linked_grade hH hδ L0 Lm LU Lw old pulse last
    r0 rL sL wold w0 wU
  have grade : r + ((U - w) / L) * L = U + r - w := by omega
  apply overrun_short_mirror_mean hH room p0 I0 Ip hδ old pulse last r0 L0
    sL wold w0 wU Lw b0 bd facts.X_skew
  intro z z0 zN cls
  obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le z0
  have fit : u + p + (U + r - w) ≤ N := by omega
  obtain ⟨on, off⟩ := mixed u fit cls
  have fit' : u + p + (r + ((U - w) / L) * L) ≤ N := by rwa [grade]
  have off' : ¬L ∣ u + (r + ((U - w) / L) * L) := by rwa [grade]
  have step := higher_partner_mixed_physical_step data LD pQ low pre L0 rL (by omega) divisor LP
    idx.2.2.2.2 (by omega) fit' on off'
  simpa only [grade] using step

/-- The short mean on the reflected mixed class: the exterior start remains
private while the other exponent is on-grid. The simultaneous class is excluded. -/
theorem higher_partner_short_reflected_mixed_mean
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
    (second : (L : ℤ) ∣ (b : ℤ) + (U + r - w : ℕ)) :
    0 < U + r - w ∧ U + r - w < H - δ ∧
      ∑ z : ZMod (p / Nat.gcd p I), tabX X N H w (N - I : ℕ) *
        (tabC Y N (U + r - w) (b + (Nat.gcd p I : ℤ) * z.val) -
         tabC Y N (U + r - w) (b + (Nat.gcd p I : ℤ) * z.val + I)) = 0 := by
  have facts := arrayFacts data pre
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have mixed := higher_partner_reflected_mixed_class_residues (LP.trans Pp) LI first second
  have idx := overrun_short_higher_linked_grade hH hδ L0 Lm LU Lw old pulse last
    r0 rL sL wold w0 wU
  have grade : r + ((U - w) / L) * L = U + r - w := by omega
  apply overrun_short_mirror_mean hH room p0 I0 Ip hδ old pulse last r0 L0
    sL wold w0 wU Lw b0 bd facts.X_skew
  intro z z0 zN cls
  obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le z0
  have fit : u + p + (U + r - w) ≤ N := by omega
  obtain ⟨off, on⟩ := mixed u fit cls
  have fit' : u + p + (r + ((U - w) / L) * L) ≤ N := by rwa [grade]
  have on' : L ∣ u + (r + ((U - w) / L) * L) := by rwa [grade]
  have step := higher_partner_mixed_reflected_physical_step data LD pQ low pre L0 rL (by omega)
    divisor LP idx.2.2.2.2 (by omega) fit' off on'
  simpa only [grade] using step

/-- Earlier grid costs preserve the on-grid second residue. -/
theorem higher_partner_old_grade_on_residue {L U r w b : ℕ}
    (LU : L ∣ U) (Lw : L ∣ w) (wU : w ≤ U)
    (on : (L : ℤ) ∣ (b : ℤ) + r) :
    (L : ℤ) ∣ (b : ℤ) + (U + r - w : ℕ) := by
  have d : L ∣ U - w := Nat.dvd_sub LU Lw
  have dz : (L : ℤ) ∣ ((U - w : ℕ) : ℤ) := by exact_mod_cast d
  have e := on.add dz
  convert e using 1
  have grade : U + r - w = (U - w) + r := by omega
  rw [grade]
  push_cast
  ring

/-- The entire positive old response has zero short mean on a single
private exterior class, regardless of whether its other residue is regular or
mixed. The simultaneous exterior class remains omitted. -/
theorem higher_partner_short_positive_private_mean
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
    (first : ¬(L : ℤ) ∣ (N : ℤ) - b - p) :
    ∑ z : ZMod (p / Nat.gcd p I), ∑ w ∈ Ico 1 (H - δ),
      tabX X N H w (N - I : ℕ) *
        (tabC Y N (H - δ + (U + r - (H - δ)) - w)
            (b + (Nat.gcd p I : ℤ) * z.val) -
         tabC Y N (H - δ + (U + r - (H - δ)) - w)
            (b + (Nat.gcd p I : ℤ) * z.val + I)) = 0 := by
  by_cases second : (L : ℤ) ∣ (b : ℤ) + r
  swap
  · exact higher_partner_short_positive_regular_mean data LD pQ low pre hH hδ room p0 I0 Ip
      L0 Lm LU LI old pulse last r0 rL sL b0 bd divisor LP activeMax first second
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
  have second' := higher_partner_old_grade_on_residue LU Lw wU second
  have mean := higher_partner_short_reflected_mixed_mean data LD pQ low pre hH hδ room p0 I0 Ip
    L0 Lm LU Lw old pulse last r0 rL sL wold w0 wU b0 bd divisor LP LI first second'
  have grade : H - δ + (U + r - (H - δ)) - w = U + r - w := by omega
  simpa only [grade] using mean.2.2

end SkewExistenceAyb.AfterChange
