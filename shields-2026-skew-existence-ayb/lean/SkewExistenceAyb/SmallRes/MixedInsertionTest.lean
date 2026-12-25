/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.CoequalInstance

/-!
# The mixed insertion on a symmetric erasure

`eq:mixed-insertion`: for two coequal color installations `E + F`, `E + G` on a symmetric pure
word, with `X = F - G` odd and `Y = F - Ḡ`, the motions `x = v_X`, `y = v_Y` satisfy
`[z^N] P Q x y = 0`.

**Differs from the paper's route.**  The paper takes the coefficient of degree two of the
determinant at the pure top.  Here the two installation determinants are compared before and after
the substitution `h_N ↦ h_N + 1`, as for `eq:complementary-test`.
-/

namespace SkewExistenceAyb.SmallRes

open Finset Matrix SkewGluing
open PowerSeries (coeff)

/-- The bilinear step: if `f` and `g` have the same quadratic value for a persymmetric `T`, and
`X = f - g` is odd under the reflection, then `X` pairs to zero against `Y = f - g ∘ ρ`. -/
theorem mixed_insertion_algebra {K m : Type*} [CommRing K] [Fintype m] (ρ : m ≃ m)
    (hρ : ∀ i, ρ (ρ i) = i) (T : Matrix m m K) (hT : ∀ i k, T (ρ k) (ρ i) = T i k)
    (q f g : m → K) (hX : ∀ i, f (ρ i) - g (ρ i) = -(f i - g i))
    (h : ∑ i, q (ρ i) * f i * ∑ k, T i k * (f k * q k)
      = ∑ i, q (ρ i) * g i * ∑ k, T i k * (g k * q k)) :
    ∑ i, q i * (f i - g i) * ∑ k, T (ρ i) k * ((f k - g (ρ k)) * q k) = 0 := by
  set Bf : (m → K) → (m → K) → K := fun a b => ∑ i, ∑ k, q (ρ i) * a i * (T i k * (b k * q k))
    with hBf
  have asSum : ∀ a b : m → K, ∑ i, q (ρ i) * a i * ∑ k, T i k * (b k * q k) = Bf a b := by
    intro a b
    simp only [hBf, mul_sum]
  have turn : ∀ a b : m → K, Bf a b = Bf (b ∘ ρ) (a ∘ ρ) := by
    intro a b
    have r : ∀ G : m → K, ∑ i, G (ρ i) = ∑ i, G i := fun G => Equiv.sum_comp ρ G
    simp only [hBf, Function.comp_apply]
    conv_rhs =>
      rw [← r]
      enter [2, i]
      rw [← r]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    simp only [hρ, hT]
    ring
  have addl : ∀ a a' b : m → K, Bf (a - a') b = Bf a b - Bf a' b := by
    intro a a' b
    simp only [hBf, Pi.sub_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have addr : ∀ a b b' : m → K, Bf a (b - b') = Bf a b - Bf a b' := by
    intro a b b'
    simp only [hBf, Pi.sub_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have negr : ∀ a b : m → K, Bf a (-b) = -Bf a b := by
    intro a b
    simp only [hBf, Pi.neg_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  set g' : m → K := g ∘ ρ with hg'
  set Y : m → K := f - g' with hY
  have e1 : Bf f f = Bf g' g' := by
    rw [hg', ← turn g g, ← asSum, ← asSum]
    exact h
  have Yrho : Y ∘ ρ = -Y := by
    funext i
    have := hX i
    simp only [hY, hg', Function.comp_apply, Pi.sub_apply, Pi.neg_apply, hρ]
    linear_combination this
  have z : Bf (g' - f ∘ ρ) Y = 0 := by
    have s1 : Bf Y f = -Bf (f ∘ ρ) Y := by rw [turn Y f, Yrho, negr]
    have s2 : Bf f f - Bf g' g' = Bf Y f + Bf g' Y := by
      rw [hY, addl, addr g']
      ring
    rw [addl]
    linear_combination -s2 + e1 - s1
  have val : Bf (g' - f ∘ ρ) Y = -∑ i, q i * (f i - g i) * ∑ k, T (ρ i) k * (Y k * q k) := by
    rw [← asSum, ← Equiv.sum_comp ρ, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [hg', Pi.sub_apply, Function.comp_apply, hρ]
    ring
  rw [val, neg_eq_zero] at z
  simpa only [hY, hg', Pi.sub_apply, Function.comp_apply] using z

/-- A symmetric pure word of span `N` with its neutral positions `S`. -/
structure SymmetricErasure (E : Diagram) (N : ℕ) (S : Finset (Fin (N + 1))) : Prop where
  conn : IsConnectedSkew E
  span_eq : span E = N
  pos : 0 < N
  pure : Disjoint (boundaryY E) (boundaryX E)
  symm : IsSymmetric E N
  neutral : ∀ k, k ∈ S ↔ k.val ∉ boundaryY E ∧ k.val ∉ boundaryX E

set_option maxHeartbeats 1600000 in
-- one assembly of the block data and the two signals
/-- **`eq:mixed-insertion`.**  `F` and `G` are the positions of color one of the two
installations. -/
theorem mixed_insertion {E : Diagram} {N : ℕ} {S : Finset (Fin (N + 1))}
    (h : SymmetricErasure E N S) {Cf Cg : Finset ℕ} (hCf : Neutral E Cf) (hCg : Neutral E Cg)
    (hs : cellSchur (installed E Cf) = cellSchur (installed E Cg))
    (X Y : Fin (N + 1) → ℤ)
    (hX0 : ∀ k, X k = (if k.val ∈ Cf then 1 else 0) - (if k.val ∈ Cg then 1 else 0))
    (hY : ∀ k, Y k = (if k.val ∈ Cf then 1 else 0) - (if N - k.val ∈ Cg then 1 else 0))
    (hX : ∀ k ∈ S, ((if N - k.val ∈ Cf then (1 : ℤ) else 0) - (if N - k.val ∈ Cg then 1 else 0))
      = -((if k.val ∈ Cf then 1 else 0) - (if k.val ∈ Cg then 1 else 0)))
    (x y : PowerSeries HField) (hx : IsMotion h.conn N (signAt S X) x)
    (hy : IsMotion h.conn N (signAt S Y) y) :
    coeff N (uS h.conn * signal h.conn N * x * y) = 0 := by
  have rv : ∀ k : Fin (N + 1), k.rev.val = N - k.val := fun k => by rw [Fin.val_rev]; omega
  have hE := h.conn
  have nF : Neutral E Cf := hCf
  have nG : Neutral E Cg := hCg
  have mA : ∀ k, k ∈ boundaryY E → k ≤ N := fun k hk =>
    h.span_eq ▸ (mem_boundaryY_iff.1 hk).1
  have mB : ∀ k, k ∈ boundaryX E → k ≤ N := fun k hk =>
    h.span_eq ▸ (mem_boundaryX_iff.1 hk).1
  have disj : ∀ k, k ∈ boundaryY E → k ∉ boundaryX E := fun k hk => disjoint_left.1 h.pure hk
  -- the rises, the falls and the neutrals
  set I := {k : Fin (N + 1) // k.val ∈ boundaryY E} with hI
  set n := Fintype.card I with hn
  set e : Fin n ≃ I := (Fintype.equivFin I).symm with he
  set cA : Fin n → Fin (N + 1) := fun i => (e i).1 with hcA
  set rB : Fin n → Fin (N + 1) := fun i => (cA i).rev with hrB
  set p : S → Fin (N + 1) := Subtype.val with hp
  have cAi : Function.Injective cA := Subtype.val_injective.comp e.injective
  have rBi : Function.Injective rB := Fin.rev_injective.comp cAi
  have pi : Function.Injective p := Subtype.val_injective
  have cAY : ∀ i, (cA i).val ∈ boundaryY E := fun i => (e i).2
  have rBX : ∀ i, (rB i).val ∈ boundaryX E := fun i => by
    have hle := mA _ (cAY i)
    refine (h.symm _ (by rw [hrB]; simp only [rv]; omega)).2 ?_
    rw [hrB]
    simp only [rv]
    rw [Nat.sub_sub_self hle]
    exact cAY i
  have pY : ∀ s : S, (p s).val ∉ boundaryY E := fun s => ((h.neutral _).1 s.2).1
  have pX : ∀ s : S, (p s).val ∉ boundaryX E := fun s => ((h.neutral _).1 s.2).2
  have hBA : ∀ b c, rB b ≠ cA c := fun b c q => disj _ (cAY c) (q ▸ rBX b)
  have hBS : ∀ b s, rB b ≠ p s := fun b s q => pX s (q ▸ rBX b)
  have hSA : ∀ s c, p s ≠ cA c := fun s c q => pY s (q ▸ cAY c)
  have p0 : ∀ s : S, (p s).val ≠ 0 := fun s q =>
    pY s (mem_boundaryY_iff.2 ⟨by omega, by rw [q, SkewRestorationClock.Words.wordY_zero]⟩)
  have pN : ∀ s : S, (p s).val ≠ N := fun s q => pX s (mem_boundaryX_iff.2
    ⟨by rw [q, h.span_eq], by rw [q, ← h.span_eq, SkewRestorationClock.Words.wordX_span hE]⟩)
  -- the index of the rise at `0`
  have Y0 : (0 : ℕ) ∈ boundaryY E :=
    mem_boundaryY_iff.2 ⟨Nat.zero_le _, SkewRestorationClock.Words.wordY_zero E⟩
  set a0 : Fin n := e.symm ⟨0, Y0⟩ with ha0
  have cA0 : ∀ i, (cA i).val = 0 ↔ i = a0 := by
    intro i
    constructor
    · intro q
      rw [ha0, Equiv.eq_symm_apply]
      exact Subtype.ext (Fin.ext q)
    · rintro rfl
      rw [hcA, ha0]
      simp only [Equiv.apply_symm_apply, Fin.val_zero]
  -- the blocks
  set A : Matrix (Fin n) (Fin n) Lambda := Matrix.of fun i a => strictT N (rB i) (cA a) with hA
  set B : Matrix (Fin n) S Lambda := Matrix.of fun i s => strictT N (rB i) (p s) with hB
  set C : Matrix S (Fin n) Lambda := Matrix.of fun s a => strictT N (p s) (cA a) with hC
  set D : Matrix S S Lambda := Matrix.of fun s t => strictT N (p s) (p t) with hD
  set mk1 : Finset ℕ → S → Bool := fun C s => decide ((p s).val ∈ C) with hmk
  set ind : Finset ℕ → S → Lambda := fun C s => if (p s).val ∈ C then 1 else 0 with hind
  have scaled : ∀ Cs : Finset ℕ,
      scaleHom (installMatrix (lamT N) rB cA p (mk1 Cs)).det
        = PowerSeries.X ^ n * (blockPencil A B C D (ind Cs)).det := by
    intro Cs
    have w : (fun s => if mk1 Cs s then (1 : Lambda) else 0) = ind Cs := by
      funext s
      simp [hmk, hind]
    have := scale_install rB cA p (mk1 Cs) pi hSA
    rwa [w, Fintype.card_fin] at this
  -- the two installations
  have sign : ∀ Cs : Finset ℕ, Neutral E Cs → ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      (installMatrix (lamT N) rB cA p (mk1 Cs)).det = ε • cellSchur (installed E Cs) := by
    intro Cs nC
    have inS : ∀ k ∈ Cs, ∃ s : {s : S // mk1 Cs s}, (p s.1).val = k := by
      intro k hk
      obtain ⟨hle, hY, hX⟩ := nC k hk
      have hlt : k < N + 1 := by have := h.span_eq; omega
      have kS : (⟨k, hlt⟩ : Fin (N + 1)) ∈ S := (h.neutral _).2 ⟨hY, hX⟩
      exact ⟨⟨⟨⟨k, hlt⟩, kS⟩, decide_eq_true hk⟩, rfl⟩
    refine det_installMatrix_lamT rBi cAi pi hBA hBS hSA
      (isConnectedSkew_installed hE nC) ?_ ?_
    · ext k
      rw [mem_coe, mem_boundaryX_installed hE nC, Set.Sum.elim_range, Set.mem_union]
      refine or_congr ⟨?_, fun hk => ?_⟩ ⟨?_, fun hk => ?_⟩
      · rintro ⟨i, rfl⟩
        exact rBX i
      · have hle := mB k hk
        have hA' : N - k ∈ boundaryY E := (h.symm k hle).1 hk
        refine ⟨e.symm ⟨⟨N - k, by omega⟩, hA'⟩, ?_⟩
        simp only [hrB, hcA, Equiv.apply_symm_apply, rv]
        omega
      · rintro ⟨s, rfl⟩
        exact of_decide_eq_true s.2
      · exact inS k hk
    · ext k
      rw [mem_coe, mem_boundaryY_installed hE nC, Set.Sum.elim_range, Set.mem_union]
      refine or_congr ⟨?_, fun hk => ?_⟩ ⟨?_, fun hk => ?_⟩
      · rintro ⟨i, rfl⟩
        exact cAY i
      · have hle := mA k hk
        refine ⟨e.symm ⟨⟨k, by omega⟩, hk⟩, ?_⟩
        simp only [hcA, Equiv.apply_symm_apply]
      · rintro ⟨s, rfl⟩
        exact of_decide_eq_true s.2
      · exact inS k hk
  -- the unperturbed determinant of the corner
  have detA : A.det ≠ 0 := by
    have hX : Set.range (Sum.elim (fun b => (rB b).val)
        (fun s : {s : S // (fun _ => false) s} => (p s.1).val)) = ↑(boundaryX E) := by
      ext k
      rw [Set.Sum.elim_range, Set.mem_union, mem_coe]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨s, -⟩)
        · exact rBX i
        · exact absurd s.2 Bool.false_ne_true
      · intro hk
        have hle := mB k hk
        have hA' : N - k ∈ boundaryY E := (h.symm k hle).1 hk
        refine Or.inl ⟨e.symm ⟨⟨N - k, by omega⟩, hA'⟩, ?_⟩
        simp only [hrB, hcA, Equiv.apply_symm_apply, rv]
        omega
    have hY : Set.range (Sum.elim (fun c => (cA c).val)
        (fun s : {s : S // (fun _ => false) s} => (p s.1).val)) = ↑(boundaryY E) := by
      ext k
      rw [Set.Sum.elim_range, Set.mem_union, mem_coe]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨s, -⟩)
        · exact cAY i
        · exact absurd s.2 Bool.false_ne_true
      · intro hk
        have hle := mA k hk
        refine Or.inl ⟨e.symm ⟨⟨k, by omega⟩, hk⟩, ?_⟩
        simp only [hcA, Equiv.apply_symm_apply]
    obtain ⟨ε, hε, q⟩ := det_installMatrix_lamT rBi cAi pi hBA hBS hSA hE hX hY
    have mat : installMatrix (lamT N) rB cA p (fun _ => false) = fromBlocks A B 0 1 :=
      install_false rB cA p pi hSA
    rw [mat, det_fromBlocks_zero₂₁, det_one, mul_one] at q
    rw [q]
    obtain ⟨T⟩ := nonempty_seats hE
    refine smul_ne_zero ?_ T.cellSchur_ne_zero
    rcases hε with rfl | rfl <;> norm_num
  -- the two pencils agree
  have pencils : (blockPencil A B C D (ind (Cf))).det
      = (blockPencil A B C D (ind (Cg))).det := by
    obtain ⟨ε, hε, d1⟩ := sign Cf nF
    obtain ⟨η, hη, d2⟩ := sign Cg nG
    have s1 := scaled (Cf)
    have s2 := scaled (Cg)
    rw [d1] at s1
    rw [d2, ← hs] at s2
    set s0 := cellSchur (installed E (Cf)) with hs0
    have const : ∀ Cs : Finset ℕ,
        PowerSeries.constantCoeff (blockPencil A B C D (ind Cs)).det = A.det := by
      intro Cs
      have : PowerSeries.constantCoeff.mapMatrix (blockPencil A B C D (ind Cs))
          = fromBlocks A B 0 1 := by
        ext r c : 1
        rcases r with i | s <;> rcases c with a | t <;>
          simp [blockPencil, Matrix.one_apply, apply_ite (PowerSeries.constantCoeff (R := Lambda))]
      rw [RingHom.map_det, this, det_fromBlocks_zero₂₁, det_one, mul_one]
    have eta : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
    have rel : PowerSeries.X ^ n * (blockPencil A B C D (ind (Cf))).det
        = PowerSeries.X ^ n * (PowerSeries.C (MvPolynomial.C (ε * η))
          * (blockPencil A B C D (ind (Cg))).det) := by
      rw [mul_left_comm, ← s1, ← s2]
      have : ε • s0 = MvPolynomial.C (ε * η) * (η • s0) := by
        rw [MvPolynomial.C_mul', smul_smul, mul_assoc, eta, mul_one]
      rw [this, map_mul]
      congr 1
      simp [scaleHom]
    have rel' := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) rel
    have one : ε * η = 1 := by
      have := congrArg PowerSeries.constantCoeff rel'
      rw [map_mul, PowerSeries.constantCoeff_C, const, const] at this
      have : MvPolynomial.C (σ := ℕ+) (ε * η) = 1 :=
        mul_right_cancel₀ detA (by rw [one_mul, ← this])
      exact MvPolynomial.C_injective ℕ+ ℚ (by rw [this, map_one])
    rwa [one, map_one, map_one, one_mul] at rel'
  -- over the field, before and after the shift of the last letter
  set κ : Lambda →+* HField := algebraMap Lambda HField with hκ
  have κi : Function.Injective κ := IsFractionRing.injective Lambda HField
  set AK := A.map κ with hAK
  set BK := B.map κ with hBK
  set CK := C.map κ with hCK
  set DK := D.map κ with hDK
  set indK : Finset ℕ → S → HField := fun Cs s => if (p s).val ∈ Cs then 1 else 0 with hindK
  have indmap : ∀ (φ : Lambda →+* HField) Cs, (fun s => φ (ind Cs s)) = indK Cs := by
    intro φ Cs
    funext s
    simp only [hind, hindK]
    split_ifs <;> simp
  have detAK : AK.det ≠ 0 := by
    rw [hAK, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff κ κi).2 detA
  set u : Fin n → HField := Pi.single a0 1 with hu
  set κs := κ.comp (shiftHom N 1) with hκs
  have shiftA : A.map κs = AK + vecMulVec u u := by
    ext i a : 1
    rw [map_apply, hA, of_apply, hκs, RingHom.comp_apply, shiftHom_strictT h.pos, map_add,
      Matrix.add_apply, hAK, map_apply]
    congr 1
    have c1 : (rB i).val = N ↔ i = a0 := by
      rw [← cA0, hrB]
      simp only [rv]
      have := mA _ (cAY i)
      omega
    rw [vecMulVec_apply, hu, Pi.single_apply, Pi.single_apply]
    simp only [c1, cA0]
    by_cases q1 : i = a0 <;> by_cases q2 : a = a0 <;> simp [q1, q2]
  have shiftB : B.map κs = BK := by
    ext i s : 1
    rw [map_apply, hB, of_apply, hκs, RingHom.comp_apply, shiftHom_strictT h.pos,
      ite_eq_right (fun q => p0 s q.2), add_zero, hBK, map_apply]
    rfl
  have shiftC : C.map κs = CK := by
    ext s a : 1
    rw [map_apply, hC, of_apply, hκs, RingHom.comp_apply, shiftHom_strictT h.pos,
      ite_eq_right (fun q => pN s q.1), add_zero, hCK, map_apply]
    rfl
  have shiftD : D.map κs = DK := by
    ext s t : 1
    rw [map_apply, hD, of_apply, hκs, RingHom.comp_apply, shiftHom_strictT h.pos,
      ite_eq_right (fun q => pN s q.1), add_zero, hDK, map_apply]
    rfl
  have detA' : (AK + vecMulVec u u).det ≠ 0 := by
    rw [← shiftA, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    refine (map_ne_zero_iff κs (κi.comp (shiftHom_injective N))).2 detA
  set T := DK - CK * AK⁻¹ * BK with hT
  set q : S → HField := CK *ᵥ (AK⁻¹ *ᵥ u) with hq
  set r : S → HField := (u ᵥ* AK⁻¹) ᵥ* BK with hr
  set δ : HField := 1 + u ⬝ᵥ (AK⁻¹ *ᵥ u) with hδ
  have unitA : IsUnit AK.det := isUnit_iff_ne_zero.2 detAK
  have δ0 : δ ≠ 0 := by
    intro z
    refine detA' ?_
    have e1 : AK + vecMulVec u u
        = AK * (1 + replicateCol Unit (AK⁻¹ *ᵥ u) * replicateRow Unit u) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← replicateCol_mulVec,
        mulVec_mulVec, mul_nonsing_inv _ unitA, one_mulVec, vecMulVec_eq Unit]
    rw [e1, det_mul, det_one_add_replicateCol_mul_replicateRow, ← hδ, z, mul_zero]
  have inv : (AK + vecMulVec u u)⁻¹
      = AK⁻¹ - δ⁻¹ • vecMulVec (AK⁻¹ *ᵥ u) (u ᵥ* AK⁻¹) := by
    refine inv_eq_right_inv ?_
    have a1 : AK * vecMulVec (AK⁻¹ *ᵥ u) (u ᵥ* AK⁻¹) = vecMulVec u (u ᵥ* AK⁻¹) := by
      rw [mul_vecMulVec, mulVec_mulVec, mul_nonsing_inv _ unitA, one_mulVec]
    have a2 : vecMulVec u u * AK⁻¹ = vecMulVec u (u ᵥ* AK⁻¹) := by
      rw [vecMulVec_mul]
    have a3 : vecMulVec u u * vecMulVec (AK⁻¹ *ᵥ u) (u ᵥ* AK⁻¹)
        = (δ - 1) • vecMulVec u (u ᵥ* AK⁻¹) := by
      rw [vecMulVec_mul_vecMulVec, hδ, add_sub_cancel_left, vecMulVec_smul]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      mul_nonsing_inv _ unitA, a1, a2, a3, smul_smul]
    have : δ⁻¹ * (δ - 1) = 1 - δ⁻¹ := by
      rw [mul_sub, inv_mul_cancel₀ δ0, mul_one]
    rw [this, sub_smul, one_smul]
    abel
  have T' : DK - CK * (AK + vecMulVec u u)⁻¹ * BK = T + δ⁻¹ • vecMulVec q r := by
    rw [inv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
      vecMulVec_mul, ← hq, ← hr, hT]
    abel
  have first : (1 + (PowerSeries.X : PowerSeries HField)
        • (diagonal (indK (Cf)) * T).map PowerSeries.C).det
      = (1 + (PowerSeries.X : PowerSeries HField)
        • (diagonal (indK (Cg)) * T).map PowerSeries.C).det := by
    have z := congrArg (PowerSeries.map κ) pencils
    rw [map_blockPencil, map_blockPencil, indmap, indmap, ← hAK, ← hBK, ← hCK, ← hDK,
      det_blockPencil _ _ _ _ _ detAK, det_blockPencil _ _ _ _ _ detAK, ← hT] at z
    exact mul_left_cancel₀ ((map_ne_zero_iff _ PowerSeries.C_injective).2 detAK) z
  have second : (1 + (PowerSeries.X : PowerSeries HField)
        • (diagonal (indK (Cf))
          * (T + δ⁻¹ • vecMulVec q r)).map PowerSeries.C).det
      = (1 + (PowerSeries.X : PowerSeries HField)
        • (diagonal (indK (Cg))
          * (T + δ⁻¹ • vecMulVec q r)).map PowerSeries.C).det := by
    have z := congrArg (PowerSeries.map κs) pencils
    rw [map_blockPencil, map_blockPencil, indmap, indmap, shiftA, shiftB, shiftC, shiftD,
      det_blockPencil _ _ _ _ _ detA', det_blockPencil _ _ _ _ _ detA', T'] at z
    exact mul_left_cancel₀ ((map_ne_zero_iff _ PowerSeries.C_injective).2 detA') z
  have quad := quadratic_of_rank_one T q r _ _ (inv_ne_zero δ0) first second
  -- the reflection of the neutrals
  have closed : ∀ k ∈ S, k.rev ∈ S := by
    intro k hk
    obtain ⟨hY, hX⟩ := (h.neutral k).1 hk
    have hk' : k.val ≤ N := Nat.lt_succ_iff.1 k.isLt
    refine (h.neutral _).2 ⟨fun c => hX ?_, fun c => hY ?_⟩
    · rw [rv] at c
      exact (h.symm _ hk').2 c
    · rw [rv] at c
      have := (h.symm _ (Nat.sub_le N k.val)).1 c
      rwa [Nat.sub_sub_self hk'] at this
  set ρ : S ≃ S :=
    { toFun := fun s => ⟨s.1.rev, closed _ s.2⟩
      invFun := fun s => ⟨s.1.rev, closed _ s.2⟩
      left_inv := fun s => Subtype.ext (Fin.rev_rev _)
      right_inv := fun s => Subtype.ext (Fin.rev_rev _) } with hρ
  have ρρ : ∀ s, ρ (ρ s) = s := fun s => Subtype.ext (Fin.rev_rev _)
  have symA : AKᵀ = AK := by
    ext i a : 1
    simp only [hAK, hA, hrB, transpose_apply, map_apply, of_apply]
    rw [← strictT_rev, Fin.rev_rev]
  have symInv : ∀ i a, AK⁻¹ i a = AK⁻¹ a i := fun i a => by
    have := congrFun (congrFun (transpose_nonsing_inv AK) a) i
    rwa [symA, transpose_apply] at this
  have BC : ∀ i s, BK i s = CK (ρ s) i := by
    intro i s
    have z : strictT N (rB i) (p s) = strictT N (p (ρ s)) (cA i) := by
      have := strictT_rev (cA i) (p (ρ s))
      simpa only [hρ, hp, hrB, Equiv.coe_fn_mk, Fin.rev_rev] using this
    simp only [hBK, hCK, hB, hC, map_apply, of_apply, z]
  have rq : ∀ s, r s = q (ρ s) := by
    intro s
    have l : u ᵥ* AK⁻¹ = AK⁻¹ *ᵥ u := by
      funext i
      simp only [vecMul, mulVec, dotProduct]
      exact sum_congr rfl fun a _ => by rw [symInv, mul_comm]
    rw [hr, l, hq]
    unfold vecMul mulVec dotProduct
    exact sum_congr rfl fun i _ => (congrArg _ (BC i s)).trans (mul_comm _ _)
  have persym : ∀ s t, T (ρ t) (ρ s) = T s t := by
    intro s t
    have dk : DK (ρ t) (ρ s) = DK s t := by
      have z : strictT N (p (ρ t)) (p (ρ s)) = strictT N (p s) (p t) := by
        simp only [hρ, hp, Equiv.coe_fn_mk, strictT_rev]
      simp only [hDK, hD, map_apply, of_apply, z]
    have prod : ∀ s t, (CK * AK⁻¹ * BK) s t = ∑ a, ∑ i, CK s i * AK⁻¹ i a * CK (ρ t) a := by
      intro s t
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply, sum_mul]
      exact sum_congr rfl fun i _ => by rw [BC]
    rw [hT, Matrix.sub_apply, Matrix.sub_apply, dk, prod, prod, ρρ, sum_comm]
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    rw [symInv]
    ring
  -- the lists
  set fK : S → HField := indK Cf with hfK
  set gK : S → HField := indK Cg with hgK
  set XK : S → HField := fun s => fK s - gK s with hXK
  set YK : S → HField := fun s => fK s - gK (ρ s) with hYK
  have Xodd : ∀ s, XK (ρ s) = -XK s := by
    intro s
    have o := hX s.1 s.2
    have e : (ρ s).1.val = N - s.1.val := rv s.1
    simp only [hXK, hfK, hgK, hindK, hp, e]
    have := congrArg (fun z : ℤ => (z : HField)) o
    push_cast [apply_ite (Int.cast : ℤ → HField)] at this ⊢
    exact this
  simp only [rq] at quad
  have mix := mixed_insertion_algebra ρ ρρ T persym q fK gK Xodd quad
  -- the signals
  set P : Fin n → HField := fun i => uA hE (cA i).val with hP
  set χ : HField := coeff N (hS * uS hE) with hχ
  have split : ∀ F : Fin (N + 1) → HField,
      ∑ k, F k = ∑ i, F (cA i) + ∑ i, F (rB i) + ∑ s : S, F (p s) := by
    intro F
    have d1 : Disjoint (univ.image cA) (univ.image rB) := by
      refine disjoint_left.2 fun k h1 h2 => ?_
      obtain ⟨a, -, rfl⟩ := mem_image.1 h1
      obtain ⟨b, -, c⟩ := mem_image.1 h2
      exact hBA b a c
    have d2 : Disjoint (univ.image cA ∪ univ.image rB) S := by
      refine disjoint_left.2 fun k h1 h2 => ?_
      rcases mem_union.1 h1 with h1 | h1
      · obtain ⟨a, -, rfl⟩ := mem_image.1 h1
        exact hSA ⟨_, h2⟩ a rfl
      · obtain ⟨a, -, rfl⟩ := mem_image.1 h1
        exact hBS a ⟨_, h2⟩ rfl
    have all : univ.image cA ∪ univ.image rB ∪ S = univ := by
      refine eq_univ_iff_forall.2 fun k => ?_
      have hk : k.val ≤ N := Nat.lt_succ_iff.1 k.isLt
      rw [mem_union, mem_union]
      by_cases cy : k.val ∈ boundaryY E
      · exact Or.inl (Or.inl (mem_image.2 ⟨e.symm ⟨k, cy⟩, mem_univ _, by
          simp only [hcA, Equiv.apply_symm_apply]⟩))
      by_cases cx : k.val ∈ boundaryX E
      · have hA' : k.rev.val ∈ boundaryY E := by
          rw [rv]
          exact (h.symm _ hk).1 cx
        refine Or.inl (Or.inr (mem_image.2 ⟨e.symm ⟨k.rev, hA'⟩, mem_univ _, ?_⟩))
        simp only [hrB, hcA, Equiv.apply_symm_apply, Fin.rev_rev]
      exact Or.inr ((h.neutral k).2 ⟨cy, cx⟩)
    rw [← all, sum_union d2, sum_union d1, sum_image cAi.injOn, sum_image rBi.injOn,
      ← sum_coe_sort S]
  have Psupp : ∀ k, k ∉ boundaryY E → coeff k (uS hE) = 0 := fun k hk => by
    rw [coeff_uS]
    exact (isInput_uA hE).support k hk
  have heatP : ∀ i : Fin (N + 1), coeff i.val (hS * uS hE) - coeff i.val (uS hE)
      = ∑ a, κ (strictT N i (cA a)) * P a := by
    intro i
    rw [coeff_heat_sub, split, sum_eq_zero (s := univ) (f := fun i_1 => κ (strictT N i (rB i_1))
      * coeff (rB i_1).val (uS hE)), sum_eq_zero (s := univ) (f := fun s : S =>
        κ (strictT N i (p s)) * coeff (p s).val (uS hE)), add_zero, add_zero]
    · exact sum_congr rfl fun a _ => by rw [coeff_uS]
    · exact fun s _ => by rw [Psupp _ (pY s), mul_zero]
    · exact fun b _ => by rw [Psupp _ fun c => disj _ c (rBX b), mul_zero]
  have AP : AK *ᵥ P = χ • u := by
    funext i
    have z : (AK *ᵥ P) i = ∑ a, κ (strictT N (rB i) (cA a)) * P a := rfl
    rw [z, ← heatP, Psupp _ fun c => disj _ c (rBX i), sub_zero, Pi.smul_apply, smul_eq_mul, hu,
      Pi.single_apply]
    have c1 : (rB i).val = N ↔ i = a0 := by
      rw [← cA0, hrB]
      simp only [rv]
      have := mA _ (cAY i)
      omega
    split_ifs with c
    · rw [mul_one, c1.2 c]
    · rw [mul_zero]
      have lt : (rB i).val < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 (rB i).isLt) (mt c1.1 c)
      rw [coeff_hS_mul_uS]
      exact (isInput_uA hE).test _ (rBX i) (by rw [h.span_eq]; exact lt.ne)
  have Pval : P = χ • (AK⁻¹ *ᵥ u) := by
    rw [← mulVec_smul, ← AP, mulVec_mulVec, nonsing_inv_mul _ unitA, one_mulVec]
  have χ0 : χ ≠ 0 := by
    intro c
    have := congrFun Pval a0
    rw [c, zero_smul, Pi.zero_apply] at this
    simp only [hP, (cA0 a0).2 rfl, uA_zero] at this
    exact one_ne_zero this
  set Qh := strictHead hE N with hQh
  have Qsig : ∀ s : S, coeff (p s).val (signal hE N) = χ * q s := by
    intro s
    have lt : (p s).val < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 (p s).isLt) (pN s)
    rw [signal, map_sub, ← hQh, hQh, coeff_strictHead, ite_eq_left lt, ← coeff_hS_mul_uS hE,
      heatP]
    have z : ∑ a, κ (strictT N (p s) (cA a)) * P a = (CK *ᵥ P) s := rfl
    rw [z, Pval, mulVec_smul, Pi.smul_apply, smul_eq_mul, hq]
  set w := y * uS hE with hw
  have hH : ∀ (G : PowerSeries HField), (∀ k < N, coeff k G = coeff k (hS * uS hE)) →
      ∀ m ≤ N, coeff m (G * y) = coeff m (hS * w) := by
    intro G hG m hm
    rw [show hS * w = (hS * uS hE) * y by rw [hw]; ring, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.2 with c | c
    · rw [c, hy.head, mul_zero, mul_zero]
    · rw [hG _ (by omega)]
  have Qh_low : ∀ k < N, coeff k Qh = coeff k (hS * uS hE) := fun k hk => by
    rw [hQh, coeff_hS_uS hE hk]
  have sig_low : ∀ m ≤ N, coeff m (signal hE N * y)
      = coeff m (hS * w) - coeff m w := by
    intro m hm
    rw [signal, sub_mul, map_sub, ← hQh, hH Qh Qh_low m hm, hw, mul_comm y]
  have hYval : ∀ s : S, ((Y s.1 : ℤ) : HField) = YK s := by
    intro s
    have e : (ρ s).1.val = N - s.1.val := rv s.1
    simp only [hY, hYK, hfK, hgK, hindK, hp, e]
    push_cast [apply_ite (Int.cast : ℤ → HField)]
    rfl
  have wA : ∀ k : Fin (N + 1), k.val ∉ boundaryY E →
      coeff k.val w = (signAt S Y k.val : HField) * coeff k.val Qh := by
    intro k hk
    rw [hw, hy.first _ (Nat.lt_succ_iff.1 k.isLt) hk, coeff_signDiag]
  have wB : ∀ b, coeff (rB b).val w = 0 := by
    intro b
    rw [wA _ fun c => disj _ c (rBX b), signAt_eq_zero h.neutral Y _ (Or.inr (rBX b)),
      Int.cast_zero, zero_mul]
  have wS : ∀ s : S, coeff (p s).val w = YK s * (χ * q s) := by
    intro s
    have z : coeff (p s).val Qh = χ * q s := by
      rw [← Qsig, signal, map_sub, ← hQh, Psupp _ (pY s), sub_zero]
    rw [wA _ (pY s), z, hp, signAt_mem s.2, hYval]
  have rows : ∀ i : Fin (N + 1), coeff i.val (hS * w) - coeff i.val w
      = ∑ a, κ (strictT N i (cA a)) * coeff (cA a).val w
        + ∑ s : S, κ (strictT N i (p s)) * (YK s * (χ * q s)) := by
    intro i
    rw [coeff_heat_sub, split, sum_eq_zero (s := univ) (f := fun i_1 => κ (strictT N i (rB i_1))
      * coeff (rB i_1).val w), add_zero]
    · exact congrArg _ (sum_congr rfl fun s _ => by rw [wS])
    · exact fun b _ => by rw [wB, mul_zero]
  set wa : Fin n → HField := fun a => coeff (cA a).val w with hwa
  set z : S → HField := fun s => YK s * (χ * q s) with hz
  have sys : AK *ᵥ wa + BK *ᵥ z = 0 := by
    funext i
    have r1 := rows (rB i)
    rw [wB, sub_zero, ← hH Qh Qh_low _ (Nat.lt_succ_iff.1 (rB i).isLt), hy.second _ (rBX i)] at r1
    exact r1.symm
  have waval : wa = -(AK⁻¹ *ᵥ (BK *ᵥ z)) := by
    have := congrArg (AK⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left sys)
    simpa only [mulVec_mulVec, nonsing_inv_mul _ unitA, one_mulVec, mulVec_neg] using this
  have Qy : ∀ s : S, coeff (p s).val (signal hE N * y) = (T *ᵥ z) s := by
    intro s
    rw [sig_low _ (Nat.lt_succ_iff.1 (p s).isLt), rows]
    have e1 : ∑ a, κ (strictT N (p s) (cA a)) * coeff (cA a).val w = (CK *ᵥ wa) s := rfl
    have e2 : ∑ t : S, κ (strictT N (p s) (p t)) * (YK t * (χ * q t)) = (DK *ᵥ z) s := rfl
    rw [e1, e2, waval, hT, sub_mulVec, mulVec_neg, mulVec_mulVec, mulVec_mulVec, Pi.neg_apply,
      Pi.sub_apply]
    ring
  have Tz : ∀ s : S, (T *ᵥ z) s = χ * ∑ t, T s t * (YK t * q t) := by
    intro s
    unfold mulVec dotProduct
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by rw [hz]; ring
  -- the coefficient of the product, position by position
  have goal : coeff N (uS hE * signal hE N * x * y)
      = ∑ k : Fin (N + 1), coeff k.val (x * uS hE) * coeff k.rev.val (signal hE N * y) := by
    rw [show uS hE * signal hE N * x * y = (x * uS hE) * (signal hE N * y) by ring,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Fin.sum_univ_eq_sum_range fun k => coeff k (x * uS hE) * coeff (N - k) (signal hE N * y)]
    exact sum_congr rfl fun k _ => by rw [rv]
  have xoff : ∀ k : Fin (N + 1), k.val ∉ boundaryY E →
      coeff k.val (x * uS hE) = (signAt S X k.val : HField) * coeff k.val Qh := fun k hk => by
    rw [hx.first _ (Nat.lt_succ_iff.1 k.isLt) hk, coeff_signDiag]
  have onA : ∀ a : Fin n, coeff (cA a).rev.val (signal hE N * y) = 0 := by
    intro a
    have e : (cA a).rev = rB a := rfl
    rw [e, sig_low _ (Nat.lt_succ_iff.1 (rB a).isLt),
      ← hH Qh Qh_low _ (Nat.lt_succ_iff.1 (rB a).isLt), hy.second _ (rBX a), wB, sub_zero]
  have onB : ∀ b : Fin n, coeff (rB b).val (x * uS hE) = 0 := by
    intro b
    rw [xoff _ fun c => disj _ c (rBX b), signAt_eq_zero h.neutral X _ (Or.inr (rBX b)),
      Int.cast_zero, zero_mul]
  have onS : ∀ s : S, coeff (p s).val (x * uS hE) * coeff (p s).rev.val (signal hE N * y)
      = χ * χ * (q s * XK s * ∑ t, T (ρ s) t * (YK t * q t)) := by
    intro s
    have z : coeff (p s).val Qh = χ * q s := by
      rw [← Qsig, signal, map_sub, ← hQh, Psupp _ (pY s), sub_zero]
    have hXval : ((X s.1 : ℤ) : HField) = XK s := by
      simp only [hX0, hXK, hfK, hgK, hindK, hp]
      push_cast [apply_ite (Int.cast : ℤ → HField)]
      rfl
    have e : (p s).rev = p (ρ s) := rfl
    rw [xoff _ (pY s), z, hp, signAt_mem s.2, hXval, ← hp, e, Qy, Tz]
    ring
  rw [goal, split, sum_eq_zero (s := univ) (f := fun a => coeff (cA a).val (x * uS hE)
      * coeff (cA a).rev.val (signal hE N * y)) (fun a _ => by rw [onA, mul_zero]),
    sum_eq_zero (s := univ) (f := fun b => coeff (rB b).val (x * uS hE)
      * coeff (rB b).rev.val (signal hE N * y)) (fun b _ => by rw [onB, zero_mul]),
    zero_add, zero_add, sum_congr rfl fun s _ => onS s, ← mul_sum, mix, mul_zero]

end SkewExistenceAyb.SmallRes
