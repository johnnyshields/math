/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.PencilLemmas
import SkewExistenceAyb.Boundary.Items
import SkewExistenceAyb.Induction.Terminal

/-!
# The installation pencil

The pencil `f = D_{tz}(L)` of the proof of `lem:sign-installations`, as a polynomial in the
complete letters over `ℚ[t]`: its values at `t = 0` and `t = 1`, its linearity in the last letter,
its irreducibility and the vanishing of its specializations from a kernel series.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing

/-- The coefficient ring `ℚ[t][h_1, h_2, …]` of the pencil. -/
abbrev PencilRing : Type := MvPolynomial ℕ+ (Polynomial ℚ)

/-- The heat matrix on `[0, N]` over the symmetric functions. -/
noncomputable def lamT (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) Lambda :=
  Matrix.of fun i j => hh ((i.val : ℤ) - j.val)

/-- The heat matrix on `[0, N]` over `ℚ[t]`. -/
noncomputable def pencilT (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) PencilRing :=
  (lamT N).map (MvPolynomial.map Polynomial.C)

/-- The weights `t z_s` of the neutral rows. -/
noncomputable def pencilZ {σ : Type*} (z : σ → Bool) : σ → PencilRing :=
  fun s => if z s then MvPolynomial.C Polynomial.X else 0

/-- **The pencil** `D_{tz}`. -/
noncomputable def pencil {N a : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    (rB cA : Fin a → Fin (N + 1)) (p : σ → Fin (N + 1)) (z : σ → Bool) : PencilRing :=
  (installW (pencilT N) rB cA p (pencilZ z)).det

theorem pencilT_apply {N : ℕ} (i j : Fin (N + 1)) :
    pencilT N i j = MvPolynomial.map Polynomial.C (hh ((i.val : ℤ) - j.val)) := rfl

/-- Below the diagonal `T_{ij} = h_{i-j}`. -/
theorem pencilT_apply_of_le {N : ℕ} {i j : Fin (N + 1)} (h : j.val ≤ i.val) :
    pencilT N i j = MvPolynomial.map Polynomial.C (hPos (i.val - j.val)) := by
  rw [pencilT_apply, ← Nat.cast_sub h, hh_natCast]

theorem pencilT_apply_of_lt {N : ℕ} {i j : Fin (N + 1)} (h : i.val < j.val) :
    pencilT N i j = 0 := by
  rw [pencilT_apply, hh_of_neg (by omega), map_zero]

/-! ### The values at `t = 0` and `t = 1` -/

theorem map_eval_pencil {N a : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    (rB cA : Fin a → Fin (N + 1)) (p : σ → Fin (N + 1)) (z : σ → Bool) (r : ℚ) (g : σ → Bool)
    (hg : ∀ s, (if z s then r else 0) = if g s then 1 else 0) :
    MvPolynomial.map (Polynomial.evalRingHom r) (pencil rB cA p z)
      = (installMatrix (lamT N) rB cA p g).det := by
  rw [pencil, RingHom.map_det, RingHom.mapMatrix_apply, installW_map, ← installW_bool]
  have hT : (pencilT N).map (MvPolynomial.map (Polynomial.evalRingHom r)) = lamT N := by
    refine Matrix.ext fun i j => ?_
    rw [pencilT, map_apply, map_apply, MvPolynomial.map_map]
    have : (Polynomial.evalRingHom r).comp Polynomial.C = RingHom.id ℚ := by
      ext
      simp
    rw [this, MvPolynomial.map_id]
  have hz : (fun s => MvPolynomial.map (Polynomial.evalRingHom r) (pencilZ z s))
      = fun s => if g s then (1 : Lambda) else 0 := by
    funext s
    have h := congrArg (MvPolynomial.C (σ := ℕ+)) (hg s)
    rw [pencilZ]
    split_ifs at h ⊢ with h1 h2 h2 <;> simp_all
  rw [hT, hz]

/-- An enumeration of the two kinds of seats by a strictly increasing list of the same values. -/
theorem exists_seatEquiv {m : ℕ} {ι : Type*} (g : ι → ℕ) (hg : Function.Injective g)
    (x : Fin m → ℕ) (hx : StrictMono x) (h : Set.range g = Set.range x) :
    ∃ e : Fin m ≃ ι, ∀ i, x i = g (e i) := by
  refine ⟨(Equiv.ofInjective x hx.injective).trans
    ((Equiv.subtypeEquivRight fun y => by rw [h]).trans (Equiv.ofInjective g hg).symm), fun i => ?_⟩
  simp only [Equiv.trans_apply]
  rw [Equiv.apply_ofInjective_symm hg]
  rfl

/-- **The installed determinant is the skew Schur function up to sign**, over `Λ`. -/
theorem det_installMatrix_lamT {N a : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    {rB cA : Fin a → Fin (N + 1)} {p : σ → Fin (N + 1)} {f : σ → Bool}
    (hrB : Function.Injective rB) (hcA : Function.Injective cA) (hp : Function.Injective p)
    (hBA : ∀ b c, rB b ≠ cA c) (hBS : ∀ b s, rB b ≠ p s) (hSA : ∀ s c, p s ≠ cA c)
    {C : Diagram} (hC : IsConnectedSkew C)
    (hX : Set.range (Sum.elim (fun b => (rB b).val) (fun s : {s // f s} => (p s.1).val))
      = ↑(boundaryX C))
    (hY : Set.range (Sum.elim (fun c => (cA c).val) (fun s : {s // f s} => (p s.1).val))
      = ↑(boundaryY C)) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ (installMatrix (lamT N) rB cA p f).det = ε • cellSchur C := by
  obtain ⟨S⟩ := nonempty_seats hC
  have inj : ∀ q : Fin a → Fin (N + 1), Function.Injective q → (∀ b s, q b ≠ p s) →
      Function.Injective (Sum.elim (fun b => (q b).val) (fun s : {s // f s} => (p s.1).val)) := by
    intro q hq hqp
    refine Function.Injective.sumElim (fun x y h => hq (Fin.ext h))
      (fun x y h => Subtype.ext (hp (Fin.ext h))) fun b s h => hqp b s.1 (Fin.ext h)
  have range_eq : ∀ (x : Fin (S.rows + 1) → ℕ) (s : Finset ℕ), univ.image x = s →
      (s : Set ℕ) = Set.range x := by
    intro x s h
    rw [← h, coe_image, coe_univ, Set.image_univ]
  obtain ⟨ex, hex⟩ := exists_seatEquiv _ (inj rB hrB hBS) S.x S.x_mono
    (hX.trans (range_eq _ _ S.image_x))
  obtain ⟨ey, hey⟩ := exists_seatEquiv _ (inj cA hcA fun c s => (hSA s c).symm) S.y S.y_mono
    (hY.trans (range_eq _ _ S.image_y))
  have hxe : ∀ i, S.x i = (Sum.elim rB (fun s => p s.1) (ex i) : Fin (N + 1)).val := fun i => by
    rw [hex i]
    rcases ex i with b | s <;> rfl
  have hye : ∀ i, S.y i = (Sum.elim cA (fun s => p s.1) (ey i) : Fin (N + 1)).val := fun i => by
    rw [hey i]
    rcases ey i with b | s <;> rfl
  obtain ⟨ε, hε, h⟩ := det_installMatrix_eq_cellSchur rB cA p f hp hBA hBS hSA hC S.x S.y
    S.x_mono S.y_mono S.image_x S.image_y ex ey hxe hye
  have hmap : (lamT N).map (algebraMap Lambda HField) = toep N hS := by
    ext i j
    rw [map_apply, toep_hS_apply]
    rfl
  have h' : algebraMap Lambda HField (installMatrix (lamT N) rB cA p f).det
      = ε * algebraMap Lambda HField (cellSchur C) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← installW_bool, installW_map, hmap, ← h,
      ← installW_bool]
    congr 2
    funext s
    split_ifs <;> simp
  have hinj := IsFractionRing.injective Lambda HField
  rcases hε with rfl | rfl
  · refine ⟨1, Or.inl rfl, hinj ?_⟩
    rw [h', one_mul, one_smul]
  · refine ⟨-1, Or.inr rfl, hinj ?_⟩
    rw [h', neg_one_mul, neg_one_smul, map_neg]

/-! ### The last letter -/

/-- The letters before `h_N`, over `ℚ[t]`. -/
noncomputable def earlier (N : ℕ) : Subalgebra (Polynomial ℚ) PencilRing :=
  MvPolynomial.supported (Polynomial ℚ) {k : ℕ+ | (k : ℕ) < N}

theorem map_C_hPos_mem {N n : ℕ} (h : 0 < n → n < N) :
    MvPolynomial.map Polynomial.C (hPos n) ∈ earlier N := by
  unfold hPos
  split_ifs with hn
  · have e := MvPolynomial.map_X (Polynomial.C : ℚ →+* Polynomial ℚ) (⟨n, hn⟩ : ℕ+)
    exact e.symm ▸ MvPolynomial.X_mem_supported.2 (h hn)
  · rw [map_one]
    exact one_mem _

theorem pencilT_mem {N : ℕ} {i j : Fin (N + 1)} (h : ¬(i.val = N ∧ j.val = 0)) :
    pencilT N i j ∈ earlier N := by
  rcases lt_or_ge i.val j.val with hij | hij
  · rw [pencilT_apply_of_lt hij]
    exact zero_mem _
  · rw [pencilT_apply_of_le hij]
    refine map_C_hPos_mem fun _ => ?_
    have := i.isLt
    omega

theorem det_mem_subalgebra {R A n : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype n]
    [DecidableEq n] (s : Subalgebra R A) (M : Matrix n n A) (h : ∀ i j, M i j ∈ s) : M.det ∈ s := by
  rw [det_apply]
  refine sum_mem fun σ _ => ?_
  have := prod_mem (S := s) (t := univ) (f := fun i => M (σ i) i) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact neg_mem this

/-- **The pencil is linear in the last letter.** -/
theorem exists_pencil_linear {N a : ℕ} (hN : 0 < N) {σ : Type*} [Fintype σ] [DecidableEq σ]
    {rB cA : Fin a → Fin (N + 1)} {p : σ → Fin (N + 1)} (z : σ → Bool)
    (hrB : Function.Injective rB) (hcA : Function.Injective cA)
    (hBS : ∀ b s, rB b ≠ p s) (hSA : ∀ s c, p s ≠ cA c)
    (hlast : ∃ b, (rB b).val = N) (hzero : ∃ c, (cA c).val = 0) :
    ∃ U ∈ earlier N, ∃ V ∈ earlier N,
      pencil rB cA p z = U * MvPolynomial.X ⟨N, hN⟩ + V := by
  obtain ⟨b0, hb0⟩ := hlast
  obtain ⟨c0, hc0⟩ := hzero
  set M := installW (pencilT N) rB cA p (pencilZ z) with hM
  set r0 : Fin a ⊕ σ := Sum.inl b0 with hr0
  set k0 : Fin a ⊕ σ := Sum.inl c0 with hk0
  have hentry : ∀ r c, ¬(r = r0 ∧ c = k0) → M r c ∈ earlier N := by
    intro r c h
    have col : (Sum.elim cA p c).val = 0 → c = k0 := by
      intro e
      rcases c with c | s
      · exact congrArg Sum.inl (hcA (Fin.ext (e.trans hc0.symm)))
      · exact absurd (Fin.ext (e.trans hc0.symm)) (hSA s c0)
    have one : ∀ i j : Fin (N + 1), (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) PencilRing) i j
        ∈ earlier N := fun i j => by
      rw [one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    rcases r with b | s
    · rw [hM]
      simp only [installW, of_apply, Matrix.sub_apply]
      refine sub_mem (pencilT_mem fun e => h ⟨?_, col e.2⟩) (one _ _)
      exact congrArg Sum.inl (hrB (Fin.ext (e.1.trans hb0.symm)))
    · rw [hM]
      simp only [installW, of_apply, Matrix.sub_apply]
      refine add_mem (one _ _) (mul_mem ?_ (sub_mem (pencilT_mem fun e => ?_) (one _ _)))
      · rw [pencilZ]
        split_ifs
        exacts [Subalgebra.algebraMap_mem (earlier N) Polynomial.X, zero_mem _]
      · exact absurd (Fin.ext (e.1.trans hb0.symm)) (hBS b0 s).symm
  have hcorner : M r0 k0 = MvPolynomial.X ⟨N, hN⟩ := by
    have h10 : rB b0 ≠ cA c0 := fun e => by
      have := congrArg Fin.val e
      omega
    rw [hM, hr0, hk0]
    simp only [installW, of_apply, Matrix.sub_apply, Sum.elim_inl]
    rw [show Sum.elim cA p (Sum.inl c0) = cA c0 from rfl, one_apply_ne h10, sub_zero, pencilT_apply_of_le (by omega), hb0, hc0, Nat.sub_zero,
      hPos, dite_eq_left hN]
    exact MvPolynomial.map_X _ _
  have hrow : M r0 = Function.update (M r0) k0 0
      + (MvPolynomial.X ⟨N, hN⟩ : PencilRing) • (Pi.single k0 1) := by
    funext c
    by_cases h : c = k0
    · subst h
      rw [Pi.add_apply, Function.update_self, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one, zero_add, hcorner]
    · rw [Pi.add_apply, Function.update_of_ne h, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero,
        add_zero]
  have hlin := det_eq_linear_in_entry M r0 _ _ _ hrow
  refine ⟨_, det_mem_subalgebra _ (M.updateRow r0 (Pi.single k0 1)) fun r c => ?_,
    _, det_mem_subalgebra _ (M.updateRow r0 (Function.update (M r0) k0 0)) fun r c => ?_, ?_⟩
  · rw [updateRow_apply]
    split_ifs with h
    · rw [Pi.single_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    · exact hentry r c fun e => h e.1
  · rw [updateRow_apply]
    split_ifs with h
    · rw [Function.update_apply]
      split_ifs with h'
      · exact zero_mem _
      · exact hentry r0 c fun e => h' e.2
    · exact hentry r c fun e => h e.1
  · change M.det = _
    rw [hlin, add_comm, mul_comm]

/-! ### Independence of the specialized letters -/

/-- The specialization `t ↦ t`, `h_k ↦ l_k` in `K⟦t⟧`. -/
noncomputable def specialize (l : ℕ+ → PowerSeries HField) : PencilRing →+* PowerSeries HField :=
  MvPolynomial.eval₂Hom
    (Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (algebraMap ℚ HField))) l

theorem specialize_C_X (l : ℕ+ → PowerSeries HField) :
    specialize l (MvPolynomial.C Polynomial.X) = PowerSeries.X := by
  rw [specialize, MvPolynomial.eval₂Hom_C]
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

/-- **The specialized letters are independent over `ℚ(t)`** when their values at `t = 0` are the
images of the letters under an injective ring map. -/
theorem eq_zero_of_specialize_of_injective {N : ℕ} (ω : Lambda →+* Lambda)
    (hω : Function.Injective ω) (l : ℕ+ → PowerSeries HField)
    (hl : ∀ k : ℕ+, (k : ℕ) < N
      → PowerSeries.constantCoeff (l k) = algebraMap Lambda HField (ω (MvPolynomial.X k)))
    {R : PencilRing} (hR : R ∈ earlier N) (h : specialize l R = 0) : R = 0 := by
  induction hn : ∑ d ∈ R.support, (R.coeff d).natDegree using Nat.strong_induction_on
    generalizing R with
  | _ n ih =>
    by_contra hR0
    have hvars := MvPolynomial.mem_supported.1 hR
    -- the value at `t = 0` vanishes
    set R0 := MvPolynomial.map (Polynomial.evalRingHom (0 : ℚ)) R with hR0def
    have hconst : PowerSeries.constantCoeff (specialize l R)
        = algebraMap Lambda HField (ω R0) := by
      have comp : (PowerSeries.constantCoeff.comp (specialize l))
          = MvPolynomial.eval₂Hom ((algebraMap ℚ HField).comp (Polynomial.evalRingHom 0))
              (fun k => PowerSeries.constantCoeff (l k)) := by
        refine MvPolynomial.ringHom_ext (fun r => ?_) fun k => ?_
        · rw [RingHom.comp_apply, specialize, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
            RingHom.comp_apply, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
            Polynomial.coe_mapRingHom, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
            Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero]
          rfl
        · simp [specialize]
      have lam : algebraMap Lambda HField (ω R0)
          = MvPolynomial.eval₂Hom ((algebraMap ℚ HField).comp (Polynomial.evalRingHom 0))
              (fun k : ℕ+ => algebraMap Lambda HField (ω (MvPolynomial.X k))) R := by
        have comp' : ((algebraMap Lambda HField).comp ω).comp
              (MvPolynomial.map (Polynomial.evalRingHom (0 : ℚ)))
            = MvPolynomial.eval₂Hom ((algebraMap ℚ HField).comp (Polynomial.evalRingHom 0))
              (fun k : ℕ+ => algebraMap Lambda HField (ω (MvPolynomial.X k))) := by
          refine MvPolynomial.ringHom_ext (fun r => ?_) fun k => ?_
          · rw [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
              RingHom.comp_apply]
            exact (RingHom.congr_fun (Subsingleton.elim
              (((algebraMap Lambda HField).comp ω).comp MvPolynomial.C) (algebraMap ℚ HField)) _)
          · rw [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
            rfl
        exact RingHom.congr_fun comp' R
      rw [← RingHom.comp_apply, comp, lam]
      refine MvPolynomial.eval₂Hom_congr' rfl (fun k hk _ => hl k (hvars hk)) rfl
    rw [h, map_zero, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective Lambda HField),
      map_eq_zero_iff _ hω] at hconst
    -- so `t` divides every coefficient
    have hdvd : ∀ d, Polynomial.X ∣ R.coeff d := fun d => by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      have := congrArg (fun P : MvPolynomial ℕ+ ℚ => P.coeff d) hconst
      rwa [hR0def, MvPolynomial.coeff_map] at this
    obtain ⟨R1, hR1⟩ : MvPolynomial.C Polynomial.X ∣ R :=
      MvPolynomial.C_dvd_iff_dvd_coeff _ _ |>.2 hdvd
    have hR10 : R1 ≠ 0 := fun e => hR0 (by rw [hR1, e, mul_zero])
    have hcoeff : ∀ d, R.coeff d = Polynomial.X * R1.coeff d := fun d => by
      rw [hR1, MvPolynomial.coeff_C_mul]
    have hsupp : R.support = R1.support := by
      ext d
      rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, hcoeff, Ne, Ne, mul_eq_zero]
      simp [Polynomial.X_ne_zero]
    have hR1mem : R1 ∈ earlier N := by
      refine MvPolynomial.mem_supported.2 fun k hk => hvars ?_
      rw [mem_coe, MvPolynomial.mem_vars] at hk ⊢
      rwa [hsupp]
    have hR1zero : specialize l R1 = 0 := by
      rw [hR1, map_mul, specialize_C_X] at h
      exact (mul_eq_zero.1 h).resolve_left PowerSeries.X_ne_zero
    refine hR10 (ih _ ?_ hR1mem hR1zero rfl)
    rw [← hn, hsupp]
    refine sum_lt_sum_of_nonempty (MvPolynomial.support_nonempty.2 hR10) fun d hd => ?_
    rw [hcoeff, Polynomial.natDegree_X_mul (MvPolynomial.mem_support_iff.1 hd)]
    omega

/-- The specialized letters are independent over `ℚ(t)` when their values at `t = 0` are the
letters. -/
theorem eq_zero_of_specialize {N : ℕ} (l : ℕ+ → PowerSeries HField)
    (hl : ∀ k : ℕ+, (k : ℕ) < N → PowerSeries.constantCoeff (l k) = hK k)
    {R : PencilRing} (hR : R ∈ earlier N) (h : specialize l R = 0) : R = 0 :=
  eq_zero_of_specialize_of_injective (RingHom.id Lambda) Function.injective_id l
    (fun k hk => by rw [hl k hk, hK, hPos, dite_eq_left k.pos]; rfl) hR h

/-! ### Kernel series -/

/-- **A kernel series kills the specialized pencil.**  `G = H' - 1` has zero head and `V` is
supported on the columns; the rows say `(G V)_B = 0` and `V_s + z_s t (G V)_s = 0`. -/
theorem specialize_pencil_eq_zero {N a : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    {rB cA : Fin a → Fin (N + 1)} {p : σ → Fin (N + 1)} {z : σ → Bool}
    (hcol : Function.Injective (Sum.elim cA p))
    (G V : PowerSeries (PowerSeries HField)) (hG : PowerSeries.constantCoeff G = 0)
    (l : ℕ+ → PowerSeries HField) (hl : ∀ k : ℕ+, l k = PowerSeries.coeff k G)
    (hV : ∀ j : Fin (N + 1), j ∉ Set.range (Sum.elim cA p) → PowerSeries.coeff j.val V = 0)
    (hrow : ∀ b, PowerSeries.coeff (rB b).val (G * V) = 0)
    (hneu : ∀ s, PowerSeries.coeff (p s).val V
      + (if z s then PowerSeries.X else 0) * PowerSeries.coeff (p s).val (G * V) = 0)
    (hne : ∃ c, PowerSeries.coeff (Sum.elim cA p c).val V ≠ 0) :
    specialize l (pencil rB cA p z) = 0 := by
  rw [pencil, RingHom.map_det, RingHom.mapMatrix_apply, installW_map]
  set T := (pencilT N).map (specialize l) with hT
  have hTe : ∀ i j : Fin (N + 1), (T - 1) i j
      = if j.val ≤ i.val then PowerSeries.coeff (i.val - j.val) G else 0 := by
    intro i j
    rw [hT, Matrix.sub_apply, map_apply]
    split_ifs with h
    · rw [pencilT_apply_of_le h, hPos]
      split_ifs with h0
      · erw [MvPolynomial.map_X]
        rw [specialize]
        erw [MvPolynomial.eval₂Hom_X']
        erw [hl ⟨_, h0⟩]
        rw [one_apply_ne (fun e => by rw [e] at h0; omega), sub_zero]
        rfl
      · have e : i = j := Fin.ext (by omega)
        rw [map_one, map_one, e, one_apply_eq, sub_self, Nat.sub_self,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hG]
    · rw [pencilT_apply_of_lt (by omega), map_zero,
        one_apply_ne (fun e => by rw [e] at h; omega), sub_zero]
  have hmul : ∀ i : Fin (N + 1), ∑ j, (T - 1) i j * PowerSeries.coeff j.val V
      = PowerSeries.coeff i.val (G * V) := by
    intro i
    rw [mul_comm G, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [hTe, ite_mul, zero_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then
      PowerSeries.coeff (i.val - j) G * PowerSeries.coeff j V else 0) (N + 1), ← sum_filter]
    refine sum_congr ?_ fun j _ => mul_comm _ _
    ext j
    have := i.isLt
    rw [mem_filter, mem_range, mem_range]
    omega
  have hcols : ∀ g : Fin (N + 1) → PowerSeries HField,
      ∑ c, g (Sum.elim cA p c) * PowerSeries.coeff (Sum.elim cA p c).val V
        = ∑ j, g j * PowerSeries.coeff j.val V := by
    intro g
    refine Fintype.sum_of_injective _ hcol _ _ (fun j hj => ?_) fun c => rfl
    rw [hV j hj, mul_zero]
  refine exists_mulVec_eq_zero_iff.1
    ⟨fun c => PowerSeries.coeff (Sum.elim cA p c).val V, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hne
    exact fun e => hc (congrFun e c)
  · funext r
    change ∑ c, _ * PowerSeries.coeff (Sum.elim cA p c).val V = 0
    rcases r with b | s
    · simp only [installW, of_apply]
      rw [hcols fun j => (T - 1) (rB b) j, hmul, hrow]
    · simp only [installW, of_apply, add_mul, mul_assoc]
      rw [sum_add_distrib, ← mul_sum, hcols fun j => (1 : Matrix _ _ (PowerSeries HField)) (p s) j,
        hcols fun j => (T - 1) (p s) j, hmul]
      have h1 : ∑ j, (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) (PowerSeries HField)) (p s) j
          * PowerSeries.coeff j.val V = PowerSeries.coeff (p s).val V := by
        simp [one_apply]
      have h2 : specialize l (pencilZ z s) = if z s then PowerSeries.X else 0 := by
        rw [pencilZ]
        split_ifs
        exacts [specialize_C_X l, map_zero _]
      rw [h1, h2]
      exact hneu s

end SkewExistenceAyb
