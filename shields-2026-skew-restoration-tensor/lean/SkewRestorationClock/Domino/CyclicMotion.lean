/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CyclicMotion.lean (neutral strip)
import SkewRestorationClock.Domino.Cyclic
import SkewRestorationClock.Operators.Variation

/-!
# The motion of the cyclic strip signal

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`, `eq:period-motion`, first formula).

The strip signal with the restored seat `s` and coefficient `a` is `u = a · û` with
`û = z^s - L 𝓗 z^s` (`cycSig`): `û` has phase vector `e_s - L M_𝓗 e_s`, so it is supported on the
allowed phases `C` and the seat `s`, with `(𝓗 û)` zero on the prohibited phases `I`, for
`L` the padded inverse of the selected square of `M_𝓗` over `K⟦t⟧`.  When `s = 0 ∉ C` this is
`1 - L 𝓗`.

For a derivation `∂` of the letters with `∂𝓗 = 𝓗 f` (applied coefficientwise), over `𝒜`,
`∂ log û = -P f` (`cyc_partial_log`), with `P = M_{1/û} L M_{𝓗 û}` the cyclic projection.  The
restored coefficient `a` contributes the scalar `(∂ log a)·1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K] {p : ℕ}

/-- A derivation of a commutative ring over `ℤ` from its additive data. -/
def mkDer {S : Type*} [CommRing S] (f : S → S) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℤ) x, f (c • x) = c • f x) (hone : f 1 = 0)
    (hleib : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℤ S S where
  toFun := f
  map_add' := hadd
  map_smul' c x := by simpa using hsmul c x
  map_one_eq_zero' := hone
  leibniz' a b := by simpa [smul_eq_mul] using hleib a b

/-- `Derivation ℤ S S`, with the instances of a generic commutative ring. -/
abbrev DerOf (S : Type*) [CommRing S] : Type _ := Derivation ℤ S S

/-- The coefficientwise derivation on `K⟦X⟧`. -/
noncomputable def serDer (D : Derivation ℤ K K) : DerOf K⟦X⟧ :=
  mkDer (S := K⟦X⟧) (serD D) (serD_add D)
    (fun c g => by ext n; simp [coeff_serD]) (serD_one D)
    (fun a b => by rw [serD_mul]; ring)

theorem serDer_apply (D : Derivation ℤ K K) (g : K⟦X⟧) : serDer D g = serD D g := rfl

theorem phase_serD (D : Derivation ℤ K K) (u : K⟦X⟧) (i : ℕ) :
    phase p (serD D u) i = serD D (phase p u i) := by
  ext n
  simp [coeff_phase]

theorem matD_phaseMat (D : Derivation ℤ K K) (g : K⟦X⟧) :
    matD (serDer D) (phaseMat p g) = phaseMat p (serD D g) := by
  ext j i n
  simp only [matD_apply, serDer_apply, coeff_serD, coeff_phaseMat]
  split_ifs
  · rfl
  · exact map_zero D

theorem ofPhases_phaseVec (hp : 0 < p) (u : K⟦X⟧) : ofPhases p (phaseVec p u) = u := by
  ext d
  simp only [ofPhases, coeff_mk, hp, ↓reduceDIte, phaseVec, coeff_phase]
  have h1 : d / p * p + d % p = d := by
    rw [mul_comm]; exact Nat.div_add_mod d p
  rw [h1]

theorem phaseVec_mul (g u : K⟦X⟧) : phaseVec p (g * u) = phaseMat p g *ᵥ phaseVec p u := by
  funext j
  exact phase_mul g u j

theorem phaseVec_sub (a b : K⟦X⟧) : phaseVec p (a - b) = phaseVec p a - phaseVec p b := by
  funext j
  ext n
  simp [phaseVec, coeff_phase]

/-- The strip signal with restored seat `s`, normalized to coefficient `1` at the seat:
`û = z^s - L 𝓗 z^s`. -/
noncomputable def cycSig (L : Matrix (Fin p) (Fin p) K⟦X⟧) (H : K⟦X⟧) (s : Fin p) : K⟦X⟧ :=
  X ^ (s : ℕ) - ofPhases p (L *ᵥ phaseVec p (H * X ^ (s : ℕ)))

theorem phaseVec_cycSig (L : Matrix (Fin p) (Fin p) K⟦X⟧) (H : K⟦X⟧) (s : Fin p) :
    phaseVec p (cycSig L H s) =
      phaseVec p (X ^ (s : ℕ) : K⟦X⟧) - L *ᵥ (phaseMat p H *ᵥ phaseVec p (X ^ (s : ℕ) : K⟦X⟧)) := by
  unfold cycSig
  rw [phaseVec_sub, ← phaseVec_mul]
  congr 1
  funext j
  exact phase_ofPhases _ j

theorem serD_phaseVec_X_pow (D : Derivation ℤ K K) (s j : Fin p) :
    serD D (phaseVec p (X ^ (s : ℕ) : K⟦X⟧) j) = 0 := by
  unfold phaseVec
  rw [phase_X_pow]
  split_ifs
  · exact serD_one D
  · ext n; simp

/-- A signal `û` of the cyclic strip: its phase vector moves as `∂û = -L M_{∂𝓗} û` for every
derivation of the letters.  Both the input-seat signal `z^s - L 𝓗 z^s` (`cycSig_isCycSignal`) and
the output-seat signal `L e_r` (`cycSigOut_isCycSignal`) are signals. -/
def IsCycSignal (L : Matrix (Fin p) (Fin p) K⟦X⟧) (H û : K⟦X⟧) : Prop :=
  ∀ D : Derivation ℤ K K, (fun i => serDer D (phaseVec p û i)) =
    -(L *ᵥ (phaseMat p (serD D H) *ᵥ phaseVec p û))

theorem cycSig_isCycSignal {L : Matrix (Fin p) (Fin p) K⟦X⟧} {C I : Finset (Fin p)} {H : K⟦X⟧}
    (hL : IsPaddedInverse (phaseMat p H) L C I) (s : Fin p) :
    IsCycSignal L H (cycSig L H s) := by
  intro D
  set û := cycSig L H s with hû
  set M := phaseMat p H with hM
  set e := phaseVec p (X ^ (s : ℕ) : K⟦X⟧) with he
  have dM : matD (serDer D) M = phaseMat p (serD D H) := by rw [hM, matD_phaseMat]
  have hdL : matD (serDer D) L = -(L * phaseMat p (serD D H) * L) := by
    rw [hL.matD_eq (serDer D), dM]
  have de : (fun i => serDer D (e i)) = 0 := by
    funext i; exact serD_phaseVec_X_pow D s i
  have h1 : phaseVec p û = e - L *ᵥ (M *ᵥ e) := phaseVec_cycSig L H s
  have hv1 := matD_mulVec (serDer D) L (M *ᵥ e)
  have hv2 := matD_mulVec (serDer D) M e
  rw [de, dM] at hv2
  have hv3 : (fun i => serDer D (phaseVec p û i)) =
      (fun i => serDer D (e i)) - fun i => serDer D ((L *ᵥ (M *ᵥ e)) i) := by
    funext i; rw [h1]; simp
  rw [hv3, de, hv1, hdL, hv2, h1]
  simp only [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec, Matrix.mulVec_sub,
    Matrix.mul_assoc, zero_sub]
  rw [Matrix.neg_mul]
  simp only [Matrix.neg_mulVec, Matrix.mul_assoc]
  abel

/-- **The exact motion of a signal.**  For any derivation `∂` of the letters,
`phase (∂û / û) = -M_{1/û} L M_{∂𝓗} (phase û)`. -/
theorem cyc_partial_log_exact_abs (D : Derivation ℤ K K) {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {H û : K⟦X⟧} (hsig : IsCycSignal L H û) :
    phaseVec p (serD D û * û⁻¹) =
      -(phaseMat p û⁻¹ *ᵥ (L *ᵥ (phaseMat p (serD D H) *ᵥ phaseVec p û))) := by
  have h2 : phaseVec p (serD D û * û⁻¹) =
      phaseMat p û⁻¹ *ᵥ (fun i => serDer D (phaseVec p û i)) := by
    rw [mul_comm, phaseVec_mul]
    congr 1
    funext i
    exact phase_serD D û i
  rw [h2, hsig D, Matrix.mulVec_neg]

/-- **The exact motion of `û`.**  For any derivation `∂` of the letters,
`phase (∂û / û) = -M_{1/û} L M_{∂𝓗} (phase û)`. -/
theorem cyc_partial_log_exact (D : Derivation ℤ K K) {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} {H : K⟦X⟧} (hL : IsPaddedInverse (phaseMat p H) L C I) (s : Fin p) :
    phaseVec p (serD D (cycSig L H s) * (cycSig L H s)⁻¹) =
      -(phaseMat p (cycSig L H s)⁻¹ *ᵥ
        (L *ᵥ (phaseMat p (serD D H) *ᵥ phaseVec p (cycSig L H s)))) :=
  cyc_partial_log_exact_abs D (cycSig_isCycSignal hL s)

/-- **`eq:period-motion`, first formula, over `𝒜`.**  For `∂𝓗 = 𝓗 f` (coefficientwise, exact in all
degrees), `∂ log û = -P f` in `𝒜`, in phases: `phase (∂û / û) = -(P f)`, with
`P = M_{1/û} L M_{𝓗 û}`. -/
theorem cyc_partial_log (D : Derivation ℤ K K) {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} {H f : K⟦X⟧} (hL : IsPaddedInverse (phaseMat p H) L C I)
    (hHf : serD D H = H * f) (s : Fin p) :
    phaseVec p (serD D (cycSig L H s) * (cycSig L H s)⁻¹) =
      -(cycProj L H (cycSig L H s) *ᵥ phaseVec p f) := by
  rw [cyc_partial_log_exact D hL s, hHf, phaseMat_mul]
  have h3 : (phaseMat p H * phaseMat p f) *ᵥ phaseVec p (cycSig L H s) =
      phaseMat p (H * cycSig L H s) *ᵥ phaseVec p f := by
    rw [← Matrix.mulVec_mulVec, ← phaseVec_mul, ← phaseVec_mul, ← phaseVec_mul]
    congr 1
    ring
  rw [h3]
  unfold cycProj
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **The motion of `û` for a truncated variation.**  If `∂𝓗 ≡ 𝓗 f` only through degree `J p - 1`,
then `phase (∂û / û) = -(P f) + ρ` with every entry of `ρ` divisible by `t^J`. -/
theorem cyc_partial_log_mod (D : Derivation ℤ K K) {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {H f : K⟦X⟧} (J : ℕ)
    (hvar : ∀ n, n < J * p → coeff n (serD D H) = coeff n (H * f)) {û : K⟦X⟧}
    (hsig : IsCycSignal L H û) :
    ∃ ρ : Fin p → K⟦X⟧, (∀ i, (X : K⟦X⟧) ^ J ∣ ρ i) ∧
      phaseVec p (serD D û * û⁻¹) =
        -(cycProj L H û *ᵥ phaseVec p f) + ρ := by
  set E : Matrix (Fin p) (Fin p) K⟦X⟧ := phaseMat p (serD D H) - phaseMat p (H * f) with hE
  have hEd : ∀ j i, (X : K⟦X⟧) ^ J ∣ E j i := by
    intro j i
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    simp only [hE, Matrix.sub_apply, map_sub, coeff_phaseMat]
    split_ifs with h
    · have h1 : n * p + p ≤ J * p := by
        have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hn)
        rw [Nat.succ_mul] at this; exact this
      rw [hvar _ (by have := j.2; omega), sub_self]
    · simp
  have hsplit : phaseMat p (serD D H) = phaseMat p (H * f) + E := by rw [hE]; abel
  refine ⟨-(phaseMat p û⁻¹ *ᵥ (L *ᵥ (E *ᵥ phaseVec p û))), ?_, ?_⟩
  · intro i
    have hv : ∀ k, (X : K⟦X⟧) ^ J ∣ (E *ᵥ phaseVec p û) k := fun k => by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (hEd k l) _
    have hw : ∀ k, (X : K⟦X⟧) ^ J ∣ (L *ᵥ (E *ᵥ phaseVec p û)) k := fun k => by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (hv l) _
    have hz : ∀ k, (X : K⟦X⟧) ^ J ∣ (phaseMat p û⁻¹ *ᵥ (L *ᵥ (E *ᵥ phaseVec p û))) k := fun k => by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (hw l) _
    exact (dvd_neg).mpr (hz i)
  · rw [cyc_partial_log_exact_abs D hsig, hsplit, Matrix.add_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_add]
    have h3 : phaseMat p (H * f) *ᵥ phaseVec p û = phaseMat p (H * û) *ᵥ phaseVec p f := by
      rw [phaseMat_mul, ← Matrix.mulVec_mulVec, ← phaseVec_mul, ← phaseVec_mul, ← phaseVec_mul]
      congr 1
      ring
    rw [h3]
    unfold cycProj
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, neg_add]

end SkewRestorationClock.Domino
