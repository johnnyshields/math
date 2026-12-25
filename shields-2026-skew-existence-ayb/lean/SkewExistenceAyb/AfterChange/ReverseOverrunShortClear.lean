/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseOverrunClassClear
import SkewExistenceAyb.AfterChange.ReverseCutoffPeriod

/-! # Short mixed sites at positive overrun

The mirror is cost-dependent. A zero mean for the shift `I` alone is not a
clearance of the original old shift; the chronological mirror equations must
first separate the active periods.
-/
namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb

/-- The coefficient of the cyclic difference operator on the group algebra. -/
private theorem short_coeff_diff {p : ℕ} [NeZero p] (c : HField) (s x : ZMod p)
    (v : AddMonoidAlgebra HField (ZMod p)) :
    (c • (1 - AddMonoidAlgebra.single (-s) 1) * v).coeff x =
      c * (v.coeff x - v.coeff (x + s)) := by
  have e : (AddMonoidAlgebra.single (-s) (1 : HField) * v).coeff x = v.coeff (x + s) := by
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (x + s) (fun m _ => ?_), one_mul]
    constructor
    · rintro rfl; abel
    · rintro rfl; abel
  rw [smul_mul_assoc, sub_mul, one_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, e, smul_eq_mul]

/-- Chronological mirror equations on the actual cycle separate each active
older shift. The equations themselves are the explicit, non-circular input. -/
theorem short_mirror_frequency_separation {p K : ℕ} [NeZero p]
    (A : ℕ → HField) (S : ℕ → ZMod p) (F : ℕ → ZMod p → HField)
    (equation : ∀ k ≤ K, ∀ z : ZMod p,
      ∑ t ∈ range (k + 1), A t * (F (k - t) z - F (k - t) (z + S t)) = 0) :
    ∀ t ≤ K, A t ≠ 0 → Function.Periodic (F (K - t)) (S t) := by
  let α : ℕ → AddMonoidAlgebra HField (ZMod p) := fun t =>
    A t • (1 - AddMonoidAlgebra.single (-S t) 1)
  let β : ℕ → AddMonoidAlgebra HField (ZMod p) := fun k =>
    ∑ z : ZMod p, AddMonoidAlgebra.single z (F k z)
  have βc : ∀ k z, (β k).coeff z = F k z := by
    intro k z
    classical
    simp [β, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply, Finsupp.finsetSum_apply]
  have term : ∀ t k z, (α t * β k).coeff z = A t * (F k z - F k (z + S t)) := by
    intro t k z
    dsimp only [α]
    rw [short_coeff_diff, βc, βc]
  have conv : ∀ k ≤ K, ∑ t ∈ range (k + 1), α t * β (k - t) = 0 := by
    intro k hk
    apply AddMonoidAlgebra.coeff_injective
    ext z
    rw [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.finsetSum_apply,
      Finsupp.zero_apply]
    simp only [term]
    exact equation k hk z
  intro t tK active z
  have zero := Boxes.mul_eq_zero_of_conv α β K conv t (K - t) (by omega)
  have e := congrArg (fun a : AddMonoidAlgebra HField (ZMod p) => a.coeff z) zero
  simp only [term, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left active)).symm

/-- Once the long mixed sites are cleared, the actual mirror at a cost
`w ≤ I` is cleared as well. Costs `w > I` are not covered by this range. -/
theorem short_mirror_current_zero_of_long
    {X : ℕ → ℕ → HField} {N H δ s L p Q I w : ℕ}
    (hH : H ≤ N) (room : 2 * Q + p ≤ N - H)
    (_I0 : 0 < I) (Ip : I < p) (wI : w ≤ I)
    (Lm : L ∣ N - H) (LI : L ∣ I) (Lw : L ∣ w)
    (clearedLong : ∀ J, Q ≤ J → J ≤ N - H → L ∣ J →
      tabX X N δ s (N - J : ℕ) = 0) :
    tabX X N δ s (I + H - w : ℕ) = 0 := by
  let J := N - H + w - I
  have JQ : Q ≤ J := by dsimp [J]; omega
  have Jm : J ≤ N - H := by dsimp [J]; omega
  have LJ : L ∣ J := by dsimp [J]; exact Nat.dvd_sub (dvd_add Lm Lw) LI
  have eq : N - J = I + H - w := by dsimp [J]; omega
  have h := clearedLong J JQ Jm LJ
  rwa [eq] at h

/-- The chronological mirror equations force the `I`-period of the actual
old partner cycle at any active cost. The input keeps every earlier equation;
an averaged zero alone is not substituted for them. -/
theorem short_actual_mirror_frequency
    {X : ℕ → ℕ → HField} {N H L p I w K : ℕ} [NeZero p]
    (IN : I ≤ N) (wH : w ≤ H) (_L0 : 0 < L) (Lw : L ∣ w)
    (skew : ∀ a b, X a b = -X b a)
    (active : tabX X N H w (N - I : ℕ) ≠ 0)
    (F : ℕ → ZMod p → HField) (tK : w / L ≤ K)
    (equation : ∀ k ≤ K, ∀ z : ZMod p,
      ∑ t ∈ range (k + 1), tabX X N H (L * t) (I + H - w : ℕ) *
        (F (k - t) z - F (k - t) (z + ((I : ZMod p) + L * t - w))) = 0) :
    Function.Periodic (F (K - w / L)) (I : ZMod p) := by
  have wquot : L * (w / L) = w := by rw [Nat.mul_comm, Nat.div_mul_cancel Lw]
  have mirror := overrun_short_mirror_entry (N := N) (H := H) (I := I) (w := w) IN wH skew
  have activeMirror : tabX X N H (L * (w / L)) (I + H - w : ℕ) ≠ 0 := by
    rw [wquot, mirror]
    exact neg_ne_zero.mpr active
  have result := short_mirror_frequency_separation
    (fun t => tabX X N H (L * t) (I + H - w : ℕ))
    (fun t => (I : ZMod p) + ((L * t : ℕ) : ZMod p) - (w : ZMod p))
    F (fun k hk z => by simpa only [Nat.cast_mul] using equation k hk z) (w / L) tK activeMirror
  have shift : (I : ZMod p) + ((L * (w / L) : ℕ) : ZMod p) - (w : ZMod p) = I := by
    rw [wquot]
    ring
  simpa only [shift] using result

/-- A `p`-cycle invariant under `I` is invariant under `gcd(p,I)`.
This is the precise shorter period needed for the mixed mean. -/
theorem short_mirror_gcd_period {p I : ℕ} [NeZero p]
    (F : ZMod p → HField) (per : Function.Periodic F (I : ZMod p)) :
    Function.Periodic F ((Nat.gcd p I : ℕ) : ZMod p) := by
  have e : ((Nat.gcd p I : ℕ) : ZMod p) = Nat.gcdB p I • (I : ZMod p) := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) (Nat.gcd_eq_gcd_ab p I)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      zero_add] at h
    rw [h, zsmul_eq_mul, mul_comm]
  rw [e]
  exact per.zsmul _

/-- The common shortened class and the actual old shifted partners fit for a
short mixed carrier site. The interval has length `gcd(p,I)`, not `p` or `Q`. -/
theorem short_actual_common_fit {N H U r p I L b w : ℕ}
    [NeZero (Nat.gcd p I / L)]
    (hH : H ≤ N) (I0 : 0 < I) (Im : I ≤ N - H)
    (L0 : 0 < L) (Lp : L ∣ p) (LI : L ∣ I)
    (b0 : 0 < b) (bL : b ≤ L) (last : U + r < H) (wU : w ≤ U) :
    ∀ z : ZMod (Nat.gcd p I / L),
      0 ≤ ((b + z.val * L : ℕ) : ℤ) ∧
      ((b + z.val * L : ℕ) : ℤ) + (U + r - w : ℕ) ≤ N ∧
      0 ≤ ((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w ∧
      ((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w +
        (U + r - w : ℕ) ≤ N := by
  have Lg : L ∣ Nat.gcd p I := Nat.dvd_gcd Lp LI
  have gI : Nat.gcd p I ≤ I := Nat.le_of_dvd I0 (Nat.gcd_dvd_right p I)
  intro z
  have per : Nat.gcd p I / L * L = Nat.gcd p I := Nat.div_mul_cancel Lg
  obtain ⟨pos, upper, -⟩ := overrun_complete_class_bounds L0 b0 bL z
  rw [per] at upper
  have upper' : ((b + z.val * L : ℕ) : ℤ) ≤ I := by
    exact_mod_cast upper.trans gI
  have nonneg : (0 : ℤ) ≤ ((b + z.val * L : ℕ) : ℤ) := by exact_mod_cast pos.le
  have nmi : (((N - I : ℕ) : ℤ)) = (N : ℤ) - I := by omega
  rw [nmi]
  omega

/-- Chronological separation transports every `L`-multiple shift on the
complete `gcd(p,I)/L` class as a permutation. -/
theorem short_mirror_gcd_class_transport {p I L : ℕ} [NeZero p]
    [NeZero (Nat.gcd p I / L)] (Lp : L ∣ p) (LI : L ∣ I)
    (F : ZMod p → HField) (perI : Function.Periodic F (I : ZMod p))
    (b shift : ℤ) :
    ∃ f : ZMod (Nat.gcd p I / L) → HField, ∃ a : ZMod (Nat.gcd p I / L), ∀ z,
      F ((b + (L : ℤ) * z.val : ℤ) : ZMod p) = f z ∧
      F ((b + (L : ℤ) * z.val + L * shift : ℤ) : ZMod p) = f (z + a) := by
  let g := Nat.gcd p I
  let M := g / L
  have Lg : L ∣ g := Nat.dvd_gcd Lp LI
  have prod : L * M = g := by dsimp [M]; rw [Nat.mul_comm, Nat.div_mul_cancel Lg]
  have perG : Function.Periodic F (g : ZMod p) := short_mirror_gcd_period F perI
  let f : ZMod M → HField := fun z => F ((b + (L : ℤ) * z.val : ℤ) : ZMod p)
  have transport : ∀ z : ZMod M,
      F ((b + (L : ℤ) * z.val + L * shift : ℤ) : ZMod p) = f (z + shift) := by
    intro z
    let z' : ZMod M := z + shift
    have castzero : (((z.val : ℤ) + shift - (z'.val : ℤ) : ℤ) : ZMod M) = 0 := by
      dsimp [z']
      push_cast
      simp
    have divM : (M : ℤ) ∣ (z.val : ℤ) + shift - z'.val :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp castzero
    obtain ⟨k, hk⟩ := divM
    have e : (b + (L : ℤ) * z.val + L * shift) -
        (b + (L : ℤ) * z'.val) = (g : ℤ) * k := by
      have prod' : (L : ℤ) * M = g := by exact_mod_cast prod
      calc
        _ = (L : ℤ) * ((z.val : ℤ) + shift - z'.val) := by ring
        _ = (L : ℤ) * (M * k) := by rw [hk]
        _ = (g : ℤ) * k := by rw [← prod']; ring
    have periodic := (perG.zsmul k) (((b + (L : ℤ) * z'.val : ℤ) : ZMod p))
    have args : (((b + (L : ℤ) * z'.val : ℤ) : ZMod p) + k • (g : ZMod p)) =
        ((b + (L : ℤ) * z.val + L * shift : ℤ) : ZMod p) := by
      rw [zsmul_eq_mul]
      have eq' : b + (L : ℤ) * z'.val + k * g = b + L * z.val + L * shift := by
        linear_combination -e
      have cast := congrArg (fun x : ℤ => (x : ZMod p)) eq'
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using cast
    rw [args] at periodic
    exact periodic
  exact ⟨f, (shift : ZMod M), fun z => ⟨rfl, transport z⟩⟩

/-- For one actual short mixed site, a full set of fitted chronological
mirror equations supplies the exact shortened transport required by the
mixed-clearance mean. All `read` entries are actual physical values. -/
theorem short_actual_transport_of_mirror_equations
    {X Y : ℕ → ℕ → HField} {N H δ U r L p P I b w K : ℕ}
    [NeZero p] [NeZero (Nat.gcd p I / L)]
    (hH : H ≤ N) (hδ : δ ≤ H) (L0 : 0 < L)
    (Lm : L ∣ N - H) (LI : L ∣ I) (I0 : 0 < I) (Im : I ≤ N - H)
    (last : U + r < H) (wold : w < H - δ) (wU : w ≤ U)
    (b0 : 0 < b) (bL : b ≤ L)
    (skew : ∀ a b, X a b = -X b a)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (active : tabX X N H w (N - I : ℕ) ≠ 0)
    (F : ℕ → ZMod p → HField) (tK : w / L ≤ K)
    (equation : ∀ k ≤ K, ∀ z : ZMod p,
      ∑ t ∈ range (k + 1), tabX X N H (L * t) (I + H - w : ℕ) *
        (F (k - t) z - F (k - t) (z + ((I : ZMod p) + L * t - w))) = 0)
    (read : ∀ z : ZMod (Nat.gcd p I / L),
      tabC Y N (U + r - w) (b + z.val * L : ℕ) =
        F (K - w / L) (((b + z.val * L : ℕ) : ℤ) : ZMod p) ∧
      tabC Y N (U + r - w)
          (((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w) =
        F (K - w / L)
          (((((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w) : ℤ) : ZMod p)) :
    (∀ z : ZMod (Nat.gcd p I / L),
      0 ≤ ((b + z.val * L : ℕ) : ℤ) ∧
      ((b + z.val * L : ℕ) : ℤ) + (U + r - w : ℕ) ≤ N ∧
      0 ≤ ((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w ∧
      ((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w +
        (U + r - w : ℕ) ≤ N) ∧
    ∃ f : ZMod (Nat.gcd p I / L) → HField, ∃ a : ZMod (Nat.gcd p I / L), ∀ z,
      tabC Y N (U + r - w) (b + z.val * L : ℕ) = f z ∧
      tabC Y N (U + r - w) (((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w) = f (z + a) := by
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have Lp : L ∣ p := LP.trans Pp
  have pshift := overrun_old_shift_dvd hH hδ skew divisor wold active
  have lshift : (L : ℤ) ∣ ((N - I : ℕ) : ℤ) - H + w := by
    have cast : (L : ℤ) ∣ (P : ℤ) := by exact_mod_cast LP
    exact cast.trans pshift
  obtain ⟨shift, shiftEq⟩ := lshift
  have Lw : L ∣ w := overrun_old_cost_grid hH hδ Lm
    (reverse_overrun_old_grid_of_counted hH hδ skew divisor LP) wold active
  have perI := short_actual_mirror_frequency (X := X) (N := N) (H := H)
    (L := L) (p := p) (I := I) (w := w) (K := K)
    (by omega) (by omega) L0 Lw skew active F tK equation
  obtain ⟨f, a, reads⟩ := short_mirror_gcd_class_transport Lp LI (F (K - w / L)) perI b shift
  refine ⟨short_actual_common_fit hH I0 Im L0 Lp LI b0 bL last wU, f, a, fun z => ⟨?_, ?_⟩⟩
  · rw [(read z).1]
    simpa only [Nat.cast_add, Nat.cast_mul, mul_comm] using (reads z).1
  · rw [(read z).2]
    have eq : (((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w) =
        (b : ℤ) + (L : ℤ) * z.val + L * shift := by
      rw [← shiftEq]
      push_cast
      ring
    rw [eq]
    exact (reads z).2

/-- An off-grid total inside the strict old prefix is actually zero: both
exponents would otherwise be on `L`. -/
theorem short_old_offgrade_zero
    {X : ℕ → ℕ → HField} {N H δ L v : ℕ}
    (hH : H ≤ N) (hδ : δ ≤ H) (Lm : L ∣ N - H)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (vold : v < H - δ) (off : ¬L ∣ v)
    {a b : ℕ} (aN : a ≤ N) (bN : b ≤ N) (total : a + b = N - H + v) :
    X a b = 0 := by
  by_contra ne
  obtain ⟨da, db⟩ := grid a b aN bN (by omega) ne
  have d : L ∣ N - H + v := total ▸ dvd_add da db
  exact off ((Nat.dvd_add_right Lm).mp d)

/-- Every earlier point on the tested residue progression is strictly before
the pulse; only the final point can overrun it. -/
theorem short_chronology_before_last {H δ U r L k : ℕ}
    (_L0 : 0 < L) (LU : L ∣ U)
    (pulse : H - δ < U + r) (sL : U + r - (H - δ) < L)
    (klt : k < U / L) :
    r + L * k < H - δ := by
  have Ueq : L * (U / L) = U := by rw [Nat.mul_comm, Nat.div_mul_cancel LU]
  have mul := Nat.mul_le_mul_left L (show k + 1 ≤ U / L by omega)
  rw [Nat.mul_add, mul_one, Ueq] at mul
  omega

/-- The chronological cycle index corresponding to an old cost has exactly
that old partner grade. -/
theorem short_mirror_grade_index {U r L w : ℕ}
    (LU : L ∣ U) (Lw : L ∣ w) (wU : w ≤ U) :
    r + L * (U / L - w / L) = U + r - w := by
  have ueq : L * (U / L) = U := by rw [Nat.mul_comm, Nat.div_mul_cancel LU]
  have weq : L * (w / L) = w := by rw [Nat.mul_comm, Nat.div_mul_cancel Lw]
  rw [Nat.mul_sub, ueq, weq]
  omega

/-- The strict old off-grade vanishes on every actual carrier reading. -/
theorem short_old_offgrade_tabX_zero
    {X : ℕ → ℕ → HField} {N H δ L v i : ℕ}
    (hH : H ≤ N) (hδ : δ ≤ H) (Lm : L ∣ N - H)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (vold : v < H - δ) (off : ¬L ∣ v) (iN : i ≤ N) :
    tabX X N H v i = 0 := by
  unfold tabX zent
  split_ifs with fit
  swap
  · rfl
  apply short_old_offgrade_zero hH hδ Lm grid vold off (by omega) (by omega)
  omega

/-- The actual projected difference equation at an intermediate strict-old
off-grade and one mixed mirror. The current term vanishes by the old grid;
both private old legs vanish individually. -/
theorem short_strict_old_mirror_equation
    {X₀ X Y : ℕ → ℕ → HField} {N H δ L v i j k : ℕ}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (L0 : 0 < L) (Lm : L ∣ N - H)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (vold : v < H - δ) (off : ¬L ∣ v)
    (sum : i + j + k = N + (H - v))
    (iN : i ≤ N) (jN : j ≤ N) (kN : k ≤ N)
    (jp : (j : ZMod L) ≠ N) (kp : (k : ZMod L) ≠ N) :
    ∑ w ∈ range v, tabX X N H w i *
      (tabC Y N (v - w) j - tabC Y N (v - w) ((j : ℤ) + i - H + w)) = 0 := by
  have frontZero (a : ℕ) (aN : a ≤ N) : tabX X N (H - v) 0 a = 0 := by
    have eq : tabX X N (H - v) 0 a = tabX X N H v a := by
      have cast : ((H - v : ℕ) : ℤ) = (H : ℤ) - v := by omega
      unfold tabX
      rw [cast]
      congr 1
      ring
    rw [eq]
    exact short_old_offgrade_tabX_zero hH hδ Lm grid vold off aN
  have oldZero (a : ℕ) (aN : a ≤ N) (priv : (a : ZMod L) ≠ N) (b c : ℤ) :
      ∑ w ∈ range v, tabX X N H w a *
        (tabC Y N (v - w) b + tabC Y N (v - w) c) = 0 := by
    apply sum_eq_zero
    intro w hw
    have oldw : w < H - δ := by have := mem_range.mp hw; omega
    rw [reverse_old_representative_zero hH hδ L0 oldw aN facts.X_skew facts.X_row grid
      (Or.inr priv), zero_mul]
  have sumZ : (i : ℤ) + j + k = (N : ℤ) + (H - v : ℕ) := by exact_mod_cast sum
  have eq := Terminal.projected_full (e := 0) (s := 0) (δ := H - v)
    facts.X_skew facts.Y_skew (by omega) facts.X_below facts.Y_below
    (fun a ha b hb c hc => by simpa only [Nat.add_zero, polTerm] using facts.polarized a ha b hb c hc)
    (i := i) (j := j) (l := k) (by omega) (by exact_mod_cast iN)
    (by omega) (by exact_mod_cast jN) (by omega) (by exact_mod_cast kN) (by omega)
  dsimp only [Terminal.cyc] at eq
  simp only [Nat.zero_add, sum_range_one, Nat.sub_zero] at eq
  rw [frontZero i iN, frontZero j jN, frontZero k kN] at eq
  simp only [zero_add, mul_zero, add_zero, Nat.sub_sub_self (by omega : v ≤ H)] at eq
  rw [oldZero j jN jp k i, oldZero k kN kp i j, add_zero, add_zero] at eq
  refine Eq.trans (sum_congr rfl fun w hw => ?_) eq
  have wv := mem_range.mp hw
  have reflect := reverse_tabC_skew facts.Y_skew (N := N) (v := v - w) k
  have kEq : (N : ℤ) - (v - w : ℕ) - k = (j : ℤ) + i - H + w := by omega
  rw [kEq] at reflect
  rw [reflect]
  ring

/-- All strictly earlier chronological equations on one actual mirror. The
finite-cycle reads are only used where both physical entries are supplied;
no equation at the pulse or overrun is assumed. -/
theorem short_strict_mirror_chronological_equations
    {X₀ X Y : ℕ → ℕ → HField} {N H δ L p base K i : ℕ} [NeZero p]
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (L0 : 0 < L) (Lm : L ∣ N - H)
    (base0 : 0 < base) (baseL : base < L)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (gradeFit : ∀ k ≤ K, base + L * k < H - δ)
    (iN : i ≤ N)
    (valid : ZMod p → Prop)
    (site : ZMod p → ℕ) (mate : ℕ → ZMod p → ℕ)
    (triples : ∀ k ≤ K, ∀ z, valid z →
      i + site z + mate k z = N + (H - (base + L * k)) ∧
      site z ≤ N ∧ mate k z ≤ N ∧
      (site z : ZMod L) ≠ N ∧ (mate k z : ZMod L) ≠ N)
    (F : ℕ → ZMod p → HField)
    (support : ∀ k ≤ K, ∀ z, ¬valid z → F k z = 0)
    (stable : ∀ t z, valid (z + (((i : ℤ) - H + L * t : ℤ) : ZMod p)) ↔ valid z)
    (reads : ∀ k ≤ K, ∀ t ≤ k, ∀ z, valid z →
      tabC Y N (base + L * (k - t)) (site z) = F (k - t) z ∧
      tabC Y N (base + L * (k - t))
          ((site z : ℤ) + i - H + L * t) =
        F (k - t) (z + (((i : ℤ) - H + L * t : ℤ) : ZMod p))) :
    ∀ k ≤ K, ∀ z,
      ∑ t ∈ range (k + 1), tabX X N H (L * t) i *
        (F (k - t) z - F (k - t) (z + (((i : ℤ) - H + L * t : ℤ) : ZMod p))) = 0 := by
  classical
  intro k kK z
  by_cases vz : valid z
  swap
  · apply sum_eq_zero
    intro t ht
    have tk : t ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have notShift : ¬valid (z + (((i : ℤ) - H + L * t : ℤ) : ZMod p)) :=
      fun h => vz ((stable t z).mp h)
    rw [support (k - t) (by omega) z vz,
      support (k - t) (by omega) _ notShift, sub_self, mul_zero]
  have vOld := gradeFit k kK
  have vOff : ¬L ∣ base + L * k := by
    intro div
    have db : L ∣ base := (Nat.dvd_add_left (dvd_mul_right L k)).mp div
    exact (not_le_of_gt baseL) (Nat.le_of_dvd base0 db)
  obtain ⟨sum, jN, kN, jp, kp⟩ := triples k kK z vz
  have actual := short_strict_old_mirror_equation facts hH hδ L0 Lm grid vOld vOff sum iN jN kN jp kp
  let g : ℕ → HField := fun u => tabX X N H u i *
    (tabC Y N (base + L * k - u) (site z) -
      tabC Y N (base + L * k - u) ((site z : ℤ) + i - H + u))
  have support : ∀ u, u < k * L + base → ¬L ∣ u → g u = 0 := by
    intro u hu off
    have uold : u < H - δ := by nlinarith
    by_cases xz : tabX X N H u i = 0
    · simp [g, xz]
    · exact (off (overrun_old_cost_grid hH hδ Lm grid uold xz)).elim
  have reindex := reverse_score_reindex L0 base0 baseL g support
  have oldSum : ∑ u ∈ range (k * L + base), g u = 0 := by
    have trange : k * L + base = base + L * k := by ring
    rw [trange]
    exact actual
  rw [reindex] at oldSum
  refine Eq.trans (sum_congr rfl fun t ht => ?_) oldSum
  have tk : t ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ht)
  have age : base + L * k - L * t = base + L * (k - t) := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left L tk
    omega
  have rd := reads k kK t tk z vz
  dsimp only [g]
  rw [Nat.mul_comm t L, age, Nat.cast_mul, rd.1, rd.2]

set_option maxHeartbeats 800000 in
/-- The final chronological mirror equation, on its actual fitting triples,
when the reflected current entry lies in the already-cleared long range.
No equation at another post-pulse total is assumed. -/
theorem short_tested_mirror_chronological_equation
    {X₀ X Y : ℕ → ℕ → HField} {N H δ U r L p Q I w : ℕ} [NeZero L] [NeZero p]
    {B : ZMod L → HField}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (pQle : p ≤ Q) (room : 2 * Q + p ≤ N - H)
    (I0 : 0 < I) (Ip : I < p) (wI : w ≤ I) (wold : w < H - δ) (δL : δ < L)
    (Lm : L ∣ N - H) (LU : L ∣ U) (LI : L ∣ I) (Lw : L ∣ w)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L)
    (paid : ∀ u, 0 < u → u ≤ U + r - (H - δ) → ∀ a : ℤ, tabC Y N u a = 0)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (lift : RegularLifts L (N % L) (δ - (U + r - (H - δ))) N B
      (fun a => tabX X N δ (U + r - (H - δ)) a))
    (distinct : ((N % L : ℕ) : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (clearedLong : ∀ J, Q ≤ J → J ≤ N - H → L ∣ J →
      tabX X N δ (U + r - (H - δ)) (N - J : ℕ) = 0)
    (maxMirror : ∀ u < H - δ, tabX X N H u (I + H - w : ℕ) ≠ 0 → u ≤ U)
    (valid : ZMod p → Prop) (site mate : ZMod p → ℕ)
    (triples : ∀ z, valid z → (I + H - w) + site z + mate z =
        N + (δ - (U + r - (H - δ))) ∧
      0 < site z ∧ site z < N ∧ 0 < mate z ∧ mate z < N ∧
      (site z : ZMod L) ≠ N ∧ (mate z : ZMod L) ≠ N ∧
      (site z : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L) ∧
      (mate z : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (Breads : ∀ z, valid z → tabC Y N 0 (site z) = B (site z) ∧ tabC Y N 0 (mate z) = B (mate z))
    (F : ℕ → ZMod p → HField)
    (support : ∀ k ≤ U / L, ∀ z, ¬valid z → F k z = 0)
    (stable : ∀ t z, valid (z + (((I + H - w : ℕ) : ℤ) - H + L * t : ℤ)) ↔ valid z)
    (reads : ∀ t ≤ U / L, ∀ z, valid z →
      tabC Y N (r + L * (U / L - t)) (site z) = F (U / L - t) z ∧
      tabC Y N (r + L * (U / L - t))
          ((site z : ℤ) + (I + H - w : ℕ) - H + L * t) =
        F (U / L - t)
          (z + (((I + H - w : ℕ) : ℤ) - H + L * t : ℤ))) :
    ∀ z, ∑ t ∈ range (U / L + 1), tabX X N H (L * t) (I + H - w : ℕ) *
      (F (U / L - t) z -
        F (U / L - t) (z + (((I + H - w : ℕ) : ℤ) - H + L * t : ℤ))) = 0 := by
  classical
  intro z
  by_cases vz : valid z
  swap
  · apply sum_eq_zero
    intro t ht
    have tU : t ≤ U / L := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have notShift : ¬valid (z + (((I + H - w : ℕ) : ℤ) - H + L * t : ℤ)) :=
      fun h => vz ((stable t z).mp h)
    rw [support (U / L - t) (by omega) z vz,
      support (U / L - t) (by omega) _ notShift, sub_self, mul_zero]
  let s := U + r - (H - δ)
  let η := δ - s
  let i := I + H - w
  have L0 : 0 < L := NeZero.pos L
  have iN : i ≤ N := (overrun_short_mirror_geometry hH (by omega) I0 Ip (by omega)).1
  have im : (i : ZMod L) = N % L := by
    dsimp [i]
    rw [Nat.cast_sub (by omega : w ≤ I + H), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff I L).2 LI, (ZMod.natCast_eq_zero_iff w L).2 Lw,
      zero_add, sub_zero, ZMod.natCast_mod]
    have mzero : ((N - H : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Lm
    have e : ((N - H : ℕ) : ZMod L) + H = N := by rw [← Nat.cast_add, Nat.sub_add_cancel hH]
    simpa only [mzero, zero_add] using e
  have sδ : s < δ := by dsimp [s]; omega
  have eta0 : 0 < η := by dsimp [η]; omega
  have etaL : η < L := by dsimp [η]; omega
  have current : tabX X N δ s i = 0 :=
    short_mirror_current_zero_of_long hH room I0 Ip wI Lm LI Lw clearedLong
  have first := overrun_first_mixed_value_zero lift eta0 etaL distinct
  change tabX X N δ s (N % L : ℕ) = 0 at first
  obtain ⟨sum, j0, jN, k0, kN, jp, kp, je, ke⟩ := triples z vz
  obtain ⟨bj, bk⟩ := Breads z vz
  have eq := overrun_one_mixed_old_balance facts hδ sδ.le paid lift distinct sum iN im
    j0 jN k0 kN (by simpa only [ZMod.natCast_mod] using jp)
    (by simpa only [ZMod.natCast_mod] using kp) je ke bj bk
  rw [current, first, sub_self, zero_mul, zero_add] at eq
  rw [overrun_old_mixed_difference facts hH hδ sδ.le L0 grid sum jN.le kN.le jp kp] at eq
  let f : ℕ → HField := fun u => tabX X N H u i *
    (tabC Y N (H - δ + s - u) (site z) -
      tabC Y N (H - δ + s - u) ((site z : ℤ) + i - H + u))
  change ∑ u ∈ range (H - δ), f u = 0 at eq
  have sub : range (U + 1) ⊆ range (H - δ) := fun a ha =>
    mem_range.mpr (by have := mem_range.mp ha; omega)
  have fs : ∀ u ∈ range (H - δ), u ∉ range (U + 1) → f u = 0 := by
    intro u hu outside
    by_cases zero : tabX X N H u i = 0
    · simp [f, zero]
    · have := maxMirror u (mem_range.mp hu) zero
      exact (outside (mem_range.mpr (by omega))).elim
  have smallSum : ∑ u ∈ range (U + 1), f u = 0 := by
    rw [sum_subset sub fs]
    exact eq
  have Ueq : U / L * L = U := Nat.div_mul_cancel LU
  have Ueq' : L * (U / L) = U := by rw [Nat.mul_comm, Ueq]
  have Lbig : 1 < L := by omega
  have support : ∀ u, u < (U / L) * L + 1 → ¬L ∣ u → f u = 0 := by
    intro u hu off
    have uold : u < H - δ := by rw [Ueq] at hu; omega
    by_cases zero : tabX X N H u i = 0
    · simp [f, zero]
    · exact (off (overrun_old_cost_grid hH hδ Lm grid uold zero)).elim
  have reindex := reverse_score_reindex L0 (show 0 < 1 by omega) Lbig f support
  rw [Ueq] at reindex
  rw [reindex] at smallSum
  refine Eq.trans (sum_congr rfl fun t ht => ?_) smallSum
  have tU : t ≤ U / L := Nat.lt_succ_iff.mp (mem_range.mp ht)
  have tmul := Nat.mul_le_mul_left L tU
  have age : H - δ + s - L * t = r + L * (U / L - t) := by
    dsimp [s]
    rw [Nat.mul_sub]
    omega
  have rd := reads t tU z vz
  dsimp [f, i]
  rw [Nat.mul_comm t L, age, mul_comm (t : ℤ) (L : ℤ), rd.1, rd.2]

/-- A short `I`-mean can vanish while the desired shorter-class old-shift
mean is nonzero. Thus the frequency separation cannot be replaced by an
unrelated mean or by the old `p`-period alone. -/
theorem short_mean_does_not_imply_old_shift_mean :
    let f : ℕ → ℚ := fun n => if n % 12 = 0 then 1 else 0
    (f 0 - f 4 + (f 4 - f 8) + (f 8 - f 12) = 0) ∧
      (f 0 - f 2 + (f 2 - f 4) = 1) := by
  norm_num

/-- The short hypotheses do not force every old cost to satisfy `w ≤ I`.
At these feasible arithmetic values its mirror lies beyond the proved
long-clearance range, so that case needs a separate argument. -/
theorem short_mirror_beyond_long_range_is_possible :
    ∃ L p Q I w U r δ H N : ℕ,
      0 < I ∧ I < p ∧ p ≤ Q ∧ L ∣ p ∧ L ∣ I ∧ L ∣ w ∧ L ∣ U ∧
      w ≤ U ∧ I < w ∧ 0 < r ∧ r < L ∧ δ < L ∧
      U < H - δ ∧ H - δ < U + r ∧ U + r < H ∧
      2 * Q + p ≤ N - H ∧ N - H < N - H + w - I := by
  refine ⟨4, 8, 8, 4, 8, 8, 3, 3, 13, 37, ?_⟩
  norm_num

/-- The tested-grade anchor `Q`-step alone does not supply the `p`-cycle
needed by the mirror frequency argument when `p` is a proper divisor of `Q`. -/
theorem short_Q_period_does_not_give_p_period :
    let f : ℕ → ℚ := fun n => if n % 12 = 0 then 1 else 0
    (∀ n, f (n + 12) = f n) ∧ f 0 ≠ f 4 := by
  constructor
  · intro n
    simp
  · norm_num

/-- The precise finite input still owed by the physical mirror argument at one
old cost: every chronological projected equation and its actual fitted reads. -/
structure ShortMirrorCertificate (X Y : ℕ → ℕ → HField)
    (N H U r L p I b w : ℕ) [NeZero p] [NeZero (Nat.gcd p I / L)] where
  K : ℕ
  F : ℕ → ZMod p → HField
  index_fit : w / L ≤ K
  equation : ∀ k ≤ K, ∀ z : ZMod p,
    ∑ t ∈ range (k + 1), tabX X N H (L * t) (I + H - w : ℕ) *
      (F (k - t) z - F (k - t) (z + ((I : ZMod p) + L * t - w))) = 0
  reads : ∀ z : ZMod (Nat.gcd p I / L),
    tabC Y N (U + r - w) (b + z.val * L : ℕ) =
      F (K - w / L) (((b + z.val * L : ℕ) : ℤ) : ZMod p) ∧
    tabC Y N (U + r - w)
        (((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w) =
      F (K - w / L)
        (((((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w) : ℤ) : ZMod p)

/-- Strict-old mirror equations and the single tested mirror equation splice
into the chronological certificate. The short-orbit reads remain separate
physical inputs. -/
theorem short_certificate_of_chronology
    {X Y : ℕ → ℕ → HField} {N H U r L p I b w : ℕ}
    [NeZero p] [NeZero (Nat.gcd p I / L)]
    (wH : w ≤ H) (wU : w ≤ U)
    (F : ℕ → ZMod p → HField)
    (strictEq : ∀ k < U / L, ∀ z : ZMod p,
      ∑ t ∈ range (k + 1), tabX X N H (L * t) (I + H - w : ℕ) *
        (F (k - t) z - F (k - t)
          (z + (((I + H - w : ℕ) : ℤ) - H + L * t : ℤ))) = 0)
    (testedEq : ∀ z : ZMod p,
      ∑ t ∈ range (U / L + 1), tabX X N H (L * t) (I + H - w : ℕ) *
        (F (U / L - t) z - F (U / L - t)
          (z + (((I + H - w : ℕ) : ℤ) - H + L * t : ℤ))) = 0)
    (reads : ∀ z : ZMod (Nat.gcd p I / L),
      tabC Y N (U + r - w) (b + z.val * L : ℕ) =
        F (U / L - w / L) (((b + z.val * L : ℕ) : ℤ) : ZMod p) ∧
      tabC Y N (U + r - w)
          (((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w) =
        F (U / L - w / L)
          (((((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w) : ℤ) : ZMod p)) :
    Nonempty (ShortMirrorCertificate X Y N H U r L p I b w) := by
  refine ⟨⟨U / L, F, Nat.div_le_div_right wU, ?_, reads⟩⟩
  intro k kU z
  have e := if lt : k < U / L then strictEq k lt z else by
    have eq : k = U / L := by omega
    subst k
    exact testedEq z
  have shift : ∀ t : ℕ, (((I + H - w : ℕ) : ℤ) - H + L * t : ℤ) =
      (I : ℤ) + L * t - w := by
    intro t
    have c : (((I + H - w : ℕ) : ℤ)) = (I : ℤ) + H - w := by omega
    rw [c]
    ring
  simp_rw [shift] at e
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul] using e

/-- All actual old responses, including cost zero, share the same shortened
physical class once their individual mirror certificates have been supplied. -/
theorem short_all_old_transport_of_mirror_certificates
    {X Y : ℕ → ℕ → HField} {N H δ U r L p P I b : ℕ}
    [NeZero p] [NeZero (Nat.gcd p I / L)]
    (hH : H ≤ N) (hδ : δ ≤ H) (L0 : 0 < L)
    (Lm : L ∣ N - H) (LI : L ∣ I) (I0 : 0 < I) (Im : I ≤ N - H)
    (pulse : H - δ ≤ U + r) (last : U + r < H)
    (b0 : 0 < b) (bL : b ≤ L)
    (skew : ∀ a b, X a b = -X b a)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (activeMax : ∀ w < H - δ, tabX X N H w (N - I : ℕ) ≠ 0 → w ≤ U)
    (certificate : ∀ w < H - δ, tabX X N H w (N - I : ℕ) ≠ 0 →
      Nonempty (ShortMirrorCertificate X Y N H U r L p I b w)) :
    ∀ w ∈ range (H - δ), tabX X N H w (N - I : ℕ) ≠ 0 →
      ∃ f : ZMod (Nat.gcd p I / L) → HField, ∃ a : ZMod (Nat.gcd p I / L), ∀ z,
        tabC Y N (H - δ + (U + r - (H - δ)) - w) (b + z.val * L : ℕ) = f z ∧
        tabC Y N (H - δ + (U + r - (H - δ)) - w)
          (((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w) = f (z + a) := by
  intro w hw active
  have wold := mem_range.mp hw
  obtain ⟨cert⟩ := certificate w wold active
  have result := short_actual_transport_of_mirror_equations hH hδ L0 Lm LI I0 Im last wold
    (activeMax w wold active) b0 bL skew divisor LP active cert.F cert.index_fit
    cert.equation cert.reads
  have grade : H - δ + (U + r - (H - δ)) - w = U + r - w := by omega
  simpa only [grade] using result.2

/-- One actual short mixed site is cleared from the checked mirror equations on
its common `gcd(p,I)/L` class. The nonzero multiplier is an increment of the
actual least cycle; completion-exception classes remain explicit. -/
theorem short_actual_mixed_zero_of_mirror_certificates
    {N H δ U r d L p P I b : ℕ}
    {X₀ X Y : ℕ → ℕ → HField} {C : ZMod L → HField}
    [NeZero L] [NeZero p] [NeZero (Nat.gcd p I / L)]
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (δd : δ < d) (dL : d ≤ L)
    (Lm : L ∣ N - H) (LU : L ∣ U) (LI : L ∣ I)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L) (dN : d ∣ N)
    (I0 : 0 < I) (Im : I ≤ N - H) (b0 : 0 < b) (bL : b ≤ L)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (activeMax : ∀ w < H - δ, tabX X N H w (N - I : ℕ) ≠ 0 → w ≤ U)
    (paid : ∀ u, 0 < u → u < r → ∀ a b, a + b = N + u →
      Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    (profile : Boxes.Profile N (N - H) N X Y L C)
    (jb : (b : ZMod L) ≠ N)
    (kb : (((δ - (U + r - (H - δ)) : ℕ) : ZMod L) - b) ≠ N)
    (je : (b : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (bnonzero : (b : ZMod L) ≠ 0)
    (increment : C b ≠ C ((b : ZMod L) + (U + r : ℕ)))
    (certificate : ∀ w < H - δ, tabX X N H w (N - I : ℕ) ≠ 0 →
      Nonempty (ShortMirrorCertificate X Y N H U r L p I b w)) :
    tabX X N δ (U + r - (H - δ)) (N - I : ℕ) = 0 := by
  let s := U + r - (H - δ)
  let η := δ - s
  let ρ := N % L
  let B : ZMod L → HField := fun z => -C z
  let g := Nat.gcd p I
  let site : ZMod (g / L) → ℕ := fun z => b + z.val * L
  let mate : ZMod (g / L) → ℕ := fun z => I + η - site z
  have bounds := overrun_bounds_and_not_multiple hδ δd dL old last pulse LU r0 rL
  have paid' : ∀ u, 0 < u → u ≤ s → ∀ z : ℤ, tabC Y N u z = 0 :=
    reverse_prefix_paid_of_grid dN bounds.2.2.1
      (fun u u0 us => paid u u0 (us.trans_lt bounds.2.2.2.2.1))
  have long : 3 * L + η < N := by
    have := profile.three
    dsimp [s, η]
    omega
  have grid := reverse_overrun_old_grid_of_counted hH hδ facts.X_skew divisor LP
  obtain ⟨least, odd, lead⟩ := class_profile_cycle_inputs facts profile
  have lift : RegularLifts L ρ η N B (fun z => tabX X N δ s z) :=
    reverse_overrun_regularLifts facts hH hδ bounds.2.1 long paid' grid B least odd lead
  have notTotal := overrun_layer_not_multiple hH hδ last (by omega) Lm bounds.2.2.2.2.2.2
  have distinct : (ρ : ZMod L) ≠ (η : ZMod L) := overrun_distinct_exceptions lift notTotal
  have η0 : 0 < η := by dsimp [s, η]; omega
  have ηL : η < L := by dsimp [η]; omega
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have Lp : L ∣ p := LP.trans Pp
  have Lg : L ∣ g := Nat.dvd_gcd Lp LI
  have gI : g ≤ I := Nat.le_of_dvd I0 (Nat.gcd_dvd_right p I)
  have i0 : 0 < N - I := by omega
  have iN : N - I < N := by omega
  have im : ((N - I : ℕ) : ZMod L) = ρ := by
    rw [Nat.cast_sub (by omega : I ≤ N), (ZMod.natCast_eq_zero_iff I L).2 LI, sub_zero]
    exact (ZMod.natCast_mod N L).symm
  have center : (N : ZMod L) = ρ := (ZMod.natCast_mod N L).symm
  have jρ : (b : ZMod L) ≠ ρ := by simpa only [center] using jb
  have kρ : ((η : ZMod L) - b) ≠ ρ := by simpa only [center] using kb
  have fit : ∀ z, (N - I) + site z + mate z = N + (δ - s) ∧
      0 < site z ∧ site z < N ∧ 0 < mate z ∧ mate z < N ∧
      (site z : ZMod L) ≠ ρ ∧ (mate z : ZMod L) ≠ ρ ∧
      (site z : ZMod L) ≠ ((δ - s : ℕ) : ZMod L) ∧
      (mate z : ZMod L) ≠ ((δ - s : ℕ) : ZMod L) :=
    class_long_fitted_triples Lg LI (by omega) b0 bL (by omega)
      (by omega) (by omega) center jρ kρ je bnonzero
  have same : ∀ z, (site z : ZMod L) = site 0 := by
    intro z
    dsimp [site]
    simp
  have reads : ∀ z, tabC Y N 0 (site z) = B (site z) ∧
      tabC Y N 0 (mate z) = B (mate z) := by
    intro z
    obtain ⟨_, j0, jN, k0, kN, jp, kp, _, _⟩ := fit z
    constructor
    · exact class_profile_private_read facts profile j0 jN (by rw [center]; exact jp)
    · exact class_profile_private_read facts profile k0 kN (by rw [center]; exact kp)
  have transport := short_all_old_transport_of_mirror_certificates hH hδ (NeZero.pos L)
    Lm LI I0 Im (by omega) last b0 bL facts.X_skew divisor LP activeMax certificate
  have centerT := class_overrun_center hH hδ last (by omega) Lm
  have centerT' : (N : ZMod L) - (η : ZMod L) = ((U + r : ℕ) : ZMod L) := by
    simpa only [Nat.cast_add] using centerT
  have mult := class_multiplier_of_increment profile.odd centerT' (b : ZMod L) increment
  have siteZero : site 0 = b := by simp [site]
  have g0 : 0 < g := Nat.pos_of_ne_zero fun e => by
    have h : g ∣ p := Nat.gcd_dvd_left p I
    rw [e, zero_dvd_iff] at h
    exact (NeZero.ne p) h
  have bg : b ≤ g := bL.trans (Nat.le_of_dvd g0 Lg)
  have mateCast : (mate 0 : ZMod L) = (η : ZMod L) - b := by
    dsimp [mate]
    rw [siteZero, Nat.cast_sub (by omega : b ≤ I + η), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff I L).2 LI, zero_add]
  have nz : B (site 0) + B (mate 0) ≠ 0 := by
    dsimp [B]
    rw [siteZero, mateCast]
    exact mult
  exact class_one_mixed_site_zero facts hH hδ (by omega) η0 ηL paid' grid lift distinct
    i0 iN im site mate 0 fit same reads transport nz

/-- The corresponding shortened class mean, with no assumption that the
shift itself is a multiple of the old `p`-period. -/
theorem short_mirror_gcd_class_mean {p I L : ℕ} [NeZero p]
    [NeZero (Nat.gcd p I / L)] (Lp : L ∣ p) (LI : L ∣ I)
    (F : ZMod p → HField) (perI : Function.Periodic F (I : ZMod p))
    (b shift : ℤ) :
    ∑ z : ZMod (Nat.gcd p I / L),
      (F ((b + (L : ℤ) * z.val : ℤ) : ZMod p) -
       F ((b + (L : ℤ) * z.val + L * shift : ℤ) : ZMod p)) = 0 := by
  obtain ⟨f, a, reads⟩ := short_mirror_gcd_class_transport Lp LI F perI b shift
  simp_rw [(reads _).1, (reads _).2]
  rw [sum_sub_distrib, show ∑ z : ZMod (Nat.gcd p I / L), f (z + a) = ∑ z, f z from
    Equiv.sum_comp (Equiv.addRight a) f, sub_self]

end SkewExistenceAyb.AfterChange
