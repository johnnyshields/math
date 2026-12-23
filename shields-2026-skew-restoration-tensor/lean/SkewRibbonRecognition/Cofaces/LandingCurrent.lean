-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingCurrent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.KeyedChart
import SkewRibbonRecognition.Comparison.NeutralChartSupport
import SkewRibbonRecognition.Cofaces.OrdinaryBlocks

/-!
# The keyed effective current on the grade-zero landing chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:effective-current`, proof of `ph:finite-block`: "Scale
all positive coarse returns by an auxiliary parameter …").

The landing chart with both waves, its positive returns `R_ℓ` scaled by `ε`, is a point
`H_ε = P_ε / G'` over `(WaveRing F)⟦ε⟧`, `F` the rational coordinate field of the landing
(`landingEpsH`).  On an ordinary or empty finer (case (a)) the coarse Schur complement of the
source `V ∘_μ J` at this point is the graded evaluation of the coherent Jacobi--Trudi matrix of `V`
at `ρ = R_0 = P'_s`, `x_ℓ = R_ℓ` (`landingEv`; at an empty finer `R_0 = P'_0 = ν`), its grade-zero
part is the two-wave grade-zero chart `(P₀ + T₀ z^e + T₁ z^{e'}) / G'`, and `grade_keyed_current`
gives the keyed current `∑_{j,k} ev(ΔA^{[μ]})(x_j, y_k) (W K_Q U)_{j k} = 0` at the first grade
`μ` of the keyed difference: the premise `hcur` of `neutral_keyed_two_wave`
(`landing_keyed_current`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable (L : LandingData)

/-- The chart coordinates of the coherent letters: `ρ ↦ P'_s`, `x_ℓ ↦ R_ℓ`. -/
def landingEvCoord (s : ℕ) : Option ℕ+ → LandingCoords L
  | none => .inr (.inr (.inl (.inl s)))
  | some ℓ => .inr (.inr (.inr ℓ))

theorem landingEvCoord_injective (s : ℕ) : Function.Injective (landingEvCoord L s) := by
  rintro (_ | a) (_ | b) h <;> simp_all [landingEvCoord, PNat.coe_inj]

/-- The evaluation of the coherent coordinates at the returned coordinates of the landing chart:
`ρ ↦ R_0 = P'_s`, `x_ℓ ↦ R_ℓ`. -/
noncomputable def landingEv (s : ℕ) : CoordRing →+* CoordField (LandingCoords L) :=
  (algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L))).comp
    (MvPolynomial.rename (landingEvCoord L s)).toRingHom

theorem landingEv_injective (s : ℕ) : Function.Injective (landingEv L s) :=
  (IsFractionRing.injective _ _).comp (MvPolynomial.rename_injective _
    (landingEvCoord_injective L s))

theorem landingEv_rho (s : ℕ) :
    landingEv L s (MvPolynomial.X none) = landingX L (.inr (.inr (.inl (.inl s)))) := by
  simp [landingEv, landingEvCoord, landingX, coordElt]

theorem landingEv_x (s : ℕ) (ℓ : ℕ+) :
    landingEv L s (MvPolynomial.X (some ℓ)) = landingR L ℓ := by
  simp [landingEv, landingEvCoord, landingR, landingX, coordElt]

/-- The low numerator coordinate at a missing row `s ≤ v` is the coefficient of `z^s`. -/
theorem coeff_landingNeutralP_low {s : ℕ} (hsv : s ≤ L.μ.width) (hsX : (s : ℤ) ∉ betaX L.μ.E) :
    (landingNeutralP L).coeff s = landingX L (.inr (.inr (.inl (.inl s)))) := by
  classical
  unfold landingNeutralP
  have hlow : s ∈ lowPPositions L := by
    simp only [lowPPositions, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hsX⟩
  rw [Polynomial.coeff_add, coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow, Finset.sum_ite_eq,
    ite_eq_left hlow, Finset.sum_eq_zero fun p _ => ?_, add_zero]
  · refine ite_eq_right ?_
    intro h
    have hp := p.2
    simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
    omega

/-- Two injective listings of the same finite set are related by an equivalence. -/
theorem exists_equiv_of_image {α β : Type*} (g : α → ℤ) (f : β → ℕ)
    (hg : Function.Injective g) (hf : Function.Injective f)
    (h : ∀ k : ℤ, (∃ a, g a = k) ↔ ∃ b, (f b : ℤ) = k) :
    ∃ e : α ≃ β, ∀ a, (f (e a) : ℤ) = g a := by
  choose φ hφ using fun a => (h (g a)).mp ⟨a, rfl⟩
  have hinj : Function.Injective φ := fun a a' e => hg (by rw [← hφ a, ← hφ a', e])
  have hsurj : Function.Surjective φ := fun b => by
    obtain ⟨a, ha⟩ := (h (f b)).mpr ⟨b, rfl⟩
    exact ⟨a, hf (by exact_mod_cast (hφ a).trans ha)⟩
  exact ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, hφ⟩

/-- Block values with phases below the period are injective in the block and the phase. -/
theorem block_eq {r a b x y : ℕ} (hx : x < r) (hy : y < r) (h : a * r + x = b * r + y) :
    a = b ∧ x = y := by
  have := (mul_add_eq_iff (r := (r : ℤ)) (x := a) (y := x) (q := b) (β := y) (by omega)
    (by omega) (by exact_mod_cast hx) (by omega) (by exact_mod_cast hy)).mp (by exact_mod_cast h)
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-- An outside numerator wave never sits at a returned position `d r + s`. -/
theorem wave_ne_returned {r v s : ℕ} (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    (hsv : s ≤ v) (hvr : v < r) (hrs : ((r + s : ℕ) : ℤ) ∈ betaX L.μ.E)
    (p : OutsideP L.μ.E L.μ.width) (c d : ℕ) : c * r + p.val.toNat ≠ d * r + s := by
  have hN := span_landing (L := L)
  have _ := hr
  have hp := p.2
  simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
  set i := p.val.toNat with hi
  have hi0 : (i : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  intro heq
  rcases Nat.lt_or_ge i r with hir | hir
  · have := (block_eq hir (by omega) heq).2; omega
  · obtain ⟨i', hi'⟩ : ∃ i', i = r + i' := ⟨i - r, by omega⟩
    have heq' : (c + 1) * r + i' = d * r + s := by rw [← heq, hi']; ring
    have := (block_eq (by omega) (by omega) heq').2
    apply hp.2
    rw [← hi0, hi', this]
    exact hrs

/-- The returned shift vanishes at the fixed phases. -/
theorem coeff_returnedShift_block {r s : ℕ} (hr : 0 < r) (hs : s < r) (M d b : ℕ) (hb : b < r)
    (hbs : b ≠ s) (R : ℕ → CoordField (LandingCoords L)) :
    (returnedShift M r s R).coeff (d * r + b) = 0 :=
  coeff_returnedShift_of_not M r s R fun j _ h =>
    hbs (block_eq (a := d) (b := j) hb hs (by rw [h]; ring)).2

/-- The native row list `X_J ∩ (0, r)`. -/
theorem mem_mixRowSet_iff {E : Diagram} (hE : IsConnectedSkew E) {r x : ℕ}
    (hr : (r : ℤ) ≤ span E) :
    x ∈ FoldSupplied.mixRowSet E r ↔ x < r ∧ 1 ≤ x ∧ (x : ℤ) ∈ betaX E := by
  simp only [FoldSupplied.mixRowSet, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hx => and_congr_right fun h1 => ?_
  rw [Endpoints.wordB_eq_betaX hE (by exact_mod_cast h1) (by omega)]
  split_ifs with h <;> simp [h]

/-- The native column list `Y_J ∩ [0, r)`. -/
theorem mem_nativeColSet_iff {E : Diagram} (hE : IsConnectedSkew E) {r y : ℕ} (hr0 : 0 < r)
    (hr : (r : ℤ) ≤ span E) :
    y ∈ FoldSupplied.nativeColSet E r ↔ y < r ∧ (y : ℤ) ∈ betaY E := by
  unfold FoldSupplied.nativeColSet
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp only [true_or, true_iff]
    exact ⟨hr0, by exact_mod_cast Endpoints.mem_betaY_iff.mpr ⟨Fin.last _, Profile.zeta_last _⟩⟩
  · by_cases hyr : y < r
    · rw [Endpoints.wordA_eq_betaY hE (by exact_mod_cast hy) (by omega)]
      constructor
      · rintro (h | ⟨h1, -, h3⟩)
        · omega
        · refine ⟨h1, ?_⟩; by_contra hn; rw [ite_eq_right_iff.mpr (fun h => absurd h hn)] at h3
          exact zero_ne_one h3
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨h1, hy, by rw [ite_eq_left h2]⟩
    · constructor
      · rintro (h | ⟨h1, -⟩) <;> omega
      · rintro ⟨h1, -⟩; omega

/-- The beta values of a profile as natural numbers. -/
def natXi {n : ℕ} (P : Profile n) (i : Fin (n + 1)) : ℕ := (P.xi i).toNat

def natZeta {n : ℕ} (P : Profile n) (l : Fin (n + 1)) : ℕ := (P.zeta l).toNat

theorem natXi_eq {n : ℕ} (P : Profile n) (i : Fin (n + 1)) : (natXi P i : ℤ) = P.xi i :=
  Int.toNat_of_nonneg (P.xi_pos i).le

theorem zeta_nonneg {n : ℕ} (P : Profile n) (l : Fin (n + 1)) : 0 ≤ P.zeta l := by
  have := P.zeta_strictAnti.antitone (Fin.le_last l)
  rw [P.zeta_last] at this
  exact this

theorem natZeta_eq {n : ℕ} (P : Profile n) (l : Fin (n + 1)) : (natZeta P l : ℤ) = P.zeta l :=
  Int.toNat_of_nonneg (zeta_nonneg P l)

theorem natXi_injective {n : ℕ} (P : Profile n) : Function.Injective (natXi P) := fun a b h =>
  P.xi_strictAnti.injective (by rw [← natXi_eq, ← natXi_eq, h])

theorem natZeta_injective {n : ℕ} (P : Profile n) : Function.Injective (natZeta P) := fun a b h =>
  P.zeta_strictAnti.injective (by rw [← natZeta_eq, ← natZeta_eq, h])

theorem natXi_le {D : Diagram} (hD : IsConnectedSkew D) (i : Fin ((cellProfile D).1 + 1)) :
    natXi (cellProfile D).2 i ≤ span D := by
  have h := (cellProfile D).2.xi_strictAnti.antitone (Fin.zero_le i)
  have := span_eq_xi_zero hD
  have := natXi_eq (cellProfile D).2 i
  omega

theorem natZeta_lt {D : Diagram} (hD : IsConnectedSkew D) (l : Fin ((cellProfile D).1 + 1)) :
    natZeta (cellProfile D).2 l + 1 ≤ span D := by
  have h := (cellProfile D).2.xi_strictAnti.antitone (Fin.zero_le l)
  have h2 := (cellProfile D).2.xi_sub_zeta l
  have h3 := (cellProfile D).2.r_pos l
  have := span_eq_xi_zero hD
  have := natZeta_eq (cellProfile D).2 l
  omega

section Source

variable {L}

/-- **The listings of an actual ordinary source.**  For a first factor `V₀` of span `M`, the rows
of `V₀ ∘_μ J` are listed injectively by the coarse rows `x r + s` of `V₀` and the retained fixed
rows `q r + B₀ b`, and its columns by `y r + t` and `q r + C₀ c`. -/
theorem ordinary_source_listing (hc : L.μ.case = .a) {s t : ℕ}
    (hph : L.μ.HasPhases s t) {r v : ℕ} (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀)
    (hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x)
    (hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase t ↔ ∃ c, C₀ c = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) {V₀ : Diagram} (hV₀ : IsConnectedSkew V₀)
    (hM : span V₀ = L.M) :
    Function.Injective (colVal (fun l => natZeta (cellProfile V₀).2 l * r + t)
      (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2)) ∧
    ∃ eR eC : Fin ((cellProfile (L.μ.compose V₀)).1 + 1) ≃
        Fin ((cellProfile V₀).1 + 1) ⊕ FixIdx L.M v B₀,
      (∀ i, ((Sum.elim (fun i => natXi (cellProfile V₀).2 i * r + s)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + B₀ q.1.2) (eR i) : ℕ) : ℤ)
          = (cellProfile (L.μ.compose V₀)).2.xi i) ∧
      (∀ j, ((Sum.elim (fun l => natZeta (cellProfile V₀).2 l * r + t)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) (eC j) : ℕ) : ℤ)
          = (cellProfile (L.μ.compose V₀)).2.zeta j) := by
  classical
  have hph' := hph
  obtain ⟨hs1, hsv, ht0, htv⟩ := hasPhases_bounds hph
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hspJ := (period_span L.legal).2
  have hr1 := (period_span L.legal).1
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have hrspan : (r : ℤ) ≤ span L.μ.E := by omega
  have hBr : ∀ b, B₀ b < r ∧ 1 ≤ B₀ b ∧ ((B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E := fun b =>
    (mem_mixRowSet_iff hE hrspan).mp ((hBset _).mpr ⟨b, rfl⟩)
  have hCr : ∀ c, C₀ c ≠ t ∧ C₀ c < r ∧ ((C₀ c : ℕ) : ℤ) ∈ betaY L.μ.E := fun c => by
    have h := (hCset _).mpr ⟨c, rfl⟩
    rw [Finset.mem_erase, mem_nativeColSet_iff hE (by omega) hrspan] at h
    exact ⟨h.1, h.2⟩
  have hsX : ((s : ℕ) : ℤ) ∉ betaX L.μ.E := ordinary_s_not_mem_betaX L.legal hph' hc
  set P := (cellProfile V₀).2
  set PF := (cellProfile (L.μ.compose V₀)).2
  have hsr : s < r := by omega
  have htr : t < r := by omega
  -- the row listing
  set fR : Fin ((cellProfile V₀).1 + 1) ⊕ FixIdx L.M v B₀ → ℕ :=
    Sum.elim (fun i => natXi P i * r + s) (fun q : FixIdx L.M v B₀ => q.1.1.val * r + B₀ q.1.2)
  set fC : Fin ((cellProfile V₀).1 + 1) ⊕ FixIdx L.M v B₀ → ℕ :=
    Sum.elim (fun l => natZeta P l * r + t) (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2)
  have hfixinj : ∀ (B : Fin k' → ℕ), Function.Injective B → (∀ b, B b < r) →
      ∀ q q' : FixIdx L.M v B₀, q.1.1.val * r + B q.1.2 = q'.1.1.val * r + B q'.1.2 → q = q' := by
    intro B hB hBlt q q' h
    obtain ⟨h1, h2⟩ := block_eq (hBlt _) (hBlt _) h
    exact Subtype.ext (Prod.ext (Fin.ext h1) (hB h2))
  have hRinj : Function.Injective fR := by
    rintro (i | q) (i' | q') h <;> simp only [fR, Sum.elim_inl, Sum.elim_inr] at h
    · rw [natXi_injective P (block_eq hsr hsr h).1]
    · exact absurd ((block_eq hsr (hBr _).1 h).2 ▸ (hBr q'.1.2).2.2) hsX
    · exact absurd ((block_eq (hBr _).1 hsr h).2 ▸ (hBr q.1.2).2.2) hsX
    · rw [hfixinj B₀ hBinj (fun b => (hBr b).1) q q' h]
  have hCinj' : Function.Injective fC := by
    rintro (i | q) (i' | q') h <;> simp only [fC, Sum.elim_inl, Sum.elim_inr] at h
    · rw [natZeta_injective P (block_eq htr htr h).1]
    · exact absurd (block_eq htr (hCr _).2.1 h).2.symm (hCr q'.1.2).1
    · exact absurd (block_eq (hCr _).2.1 htr h).2 (hCr q.1.2).1
    · rw [hfixinj C₀ hCinj (fun b => (hCr b).2.1) q q' h]
  refine ⟨hCinj', ?_⟩
  have hFR := fun k => caseA_rows_iff L.legal hc hph hV₀ k
  have hFC := fun k => caseA_cols_iff L.legal hc hph hV₀ k
  rw [← hr, ← hv, hM] at hFR hFC
  obtain ⟨eR, hER⟩ := exists_equiv_of_image PF.xi fR PF.xi_strictAnti.injective hRinj
    fun k => by
      rw [← Endpoints.mem_betaX_iff, hFR]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, b, hb, hbr, hqb, rfl⟩)
        · obtain ⟨i, rfl⟩ := Endpoints.mem_betaX_iff.mp hx
          exact ⟨.inl i, by simp only [fR, Sum.elim_inl]; push_cast; rw [natXi_eq]⟩
        · have hb1 := ((mem_betaX_iff_Xw hE b).mp hb).1
          obtain ⟨c, hc'⟩ := (hBset b.toNat).mp ((mem_mixRowSet_iff hE hrspan).mpr
            ⟨by omega, by omega, by rwa [Int.toNat_of_nonneg (by omega)]⟩)
          refine ⟨.inr ⟨(⟨q, by omega⟩, c), ?_⟩, ?_⟩
          · rcases hqb with h | h
            · exact Or.inl (by simpa using h)
            · exact Or.inr (by rw [hc']; omega)
          · simp only [fR, Sum.elim_inr]; push_cast; rw [hc', Int.toNat_of_nonneg (by omega)]
      · rintro ⟨i | q, rfl⟩
        · exact Or.inl ⟨P.xi i, Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩, by
            simp only [fR, Sum.elim_inl]; push_cast; rw [natXi_eq]⟩
        · refine Or.inr ⟨q.1.1.val, by omega, B₀ q.1.2, (hBr _).2.2, by exact_mod_cast (hBr _).1,
            ?_, by simp only [fR, Sum.elim_inr]; push_cast; ring⟩
          rcases q.2 with h | h
          · exact Or.inl (by exact_mod_cast h)
          · exact Or.inr (by exact_mod_cast h)
  obtain ⟨eC, hEC⟩ := exists_equiv_of_image PF.zeta fC PF.zeta_strictAnti.injective hCinj'
    fun k => by
      rw [← Endpoints.mem_betaY_iff, hFC]
      constructor
      · rintro (⟨y, hy, rfl⟩ | ⟨q, hq, c, hc', hcr, hct, hqc, rfl⟩)
        · obtain ⟨l, rfl⟩ := Endpoints.mem_betaY_iff.mp hy
          exact ⟨.inl l, by simp only [fC, Sum.elim_inl]; push_cast; rw [natZeta_eq]⟩
        · have hc0 := ((mem_betaY_iff_Yw hE c).mp hc').1
          obtain ⟨c', hcc⟩ := (hCset c.toNat).mp (Finset.mem_erase.mpr ⟨by omega,
            (mem_nativeColSet_iff hE (by omega) hrspan).mpr
              ⟨by omega, by rwa [Int.toNat_of_nonneg hc0]⟩⟩)
          refine ⟨.inr ⟨(⟨q, by omega⟩, c'), ?_⟩, ?_⟩
          · rcases hqc with h | h
            · exact Or.inl (by simpa using h)
            · exact Or.inr ((hlo c').mpr (by rw [hcc]; omega))
          · simp only [fC, Sum.elim_inr]; push_cast; rw [hcc, Int.toNat_of_nonneg hc0]
      · rintro ⟨l | q, rfl⟩
        · exact Or.inl ⟨P.zeta l, Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩, by
            simp only [fC, Sum.elim_inl]; push_cast; rw [natZeta_eq]⟩
        · refine Or.inr ⟨q.1.1.val, by omega, C₀ q.1.2, (hCr _).2.2,
            by exact_mod_cast (hCr _).2.1, fun h => (hCr q.1.2).1 (by exact_mod_cast h), ?_,
            by simp only [fC, Sum.elim_inr]; push_cast; ring⟩
          rcases q.2 with h | h
          · exact Or.inl (by exact_mod_cast h)
          · exact Or.inr (by exact_mod_cast (hlo _).mp h)
  exact ⟨eR, eC, hER, hEC⟩

end Source

section Series

variable {L}

local notation "F" => CoordField (LandingCoords L)

/-- The two-wave grade-zero series `(P₀ + T₀ z^e + T₁ z^{e'}) / G'` of the landing chart. -/
noncomputable def landingWaveH (s₀ t e e' : ℕ) : (WaveRing F)⟦X⟧ :=
  waveP ((landingNeutralP L : Polynomial F) : F⟦X⟧) e e' * waveLift (landingBaseGinv (L := L) s₀ t)

/-- The returned part `z^s (R(z^r) - R_0)` as a series. -/
noncomputable def landingRetS (M r s : ℕ) : F⟦X⟧ :=
  ((returnedShift M r s (landingR L) : Polynomial F) : F⟦X⟧)

/-- The scaled numerator `P_ε = P₀ + T₀ z^e + T₁ z^{e'} + ε z^s (R(z^r) - R_0)`. -/
noncomputable def landingEpsP (M r s e e' : ℕ) : ((WaveRing F)⟦X⟧)⟦X⟧ :=
  PowerSeries.map PowerSeries.C (waveP ((landingNeutralP L : Polynomial F) : F⟦X⟧) e e') +
    PowerSeries.C PowerSeries.X * PowerSeries.map PowerSeries.C (waveLift (landingRetS M r s))

/-- The denominator `G'`, constant in `ε` and the waves. -/
noncomputable def landingEpsG (s₀ t : ℕ) : ((WaveRing F)⟦X⟧)⟦X⟧ :=
  PowerSeries.map PowerSeries.C (waveLift ((landingBaseG L s₀ t : Polynomial F) : F⟦X⟧))

/-- The scaled two-wave series `H_ε = P_ε / G'`. -/
noncomputable def landingEpsH (M r s s₀ t e e' : ℕ) : ((WaveRing F)⟦X⟧)⟦X⟧ :=
  PowerSeries.map PowerSeries.C (landingWaveH s₀ t e e') + PowerSeries.C PowerSeries.X *
    PowerSeries.map PowerSeries.C (waveLift (landingRetS M r s * landingBaseGinv (L := L) s₀ t))

theorem landingEps_mul (M r s s₀ t e e' : ℕ) :
    landingEpsG (L := L) s₀ t * landingEpsH M r s s₀ t e e' = landingEpsP M r s e e' := by
  have hG := landingBaseGinv_mul (L := L) s₀ t
  unfold landingEpsG landingEpsH landingEpsP landingWaveH waveLift
  set g : F⟦X⟧ := ((landingBaseG L s₀ t : Polynomial F) : F⟦X⟧)
  set gi := landingBaseGinv (L := L) s₀ t
  set φ := (PowerSeries.map (PowerSeries.C (R := WaveRing F))).comp (PowerSeries.map waveC)
  have h1 : φ g * φ gi = 1 := by rw [← map_mul, mul_comm, hG, map_one]
  change PowerSeries.map PowerSeries.C (PowerSeries.map waveC g) * (PowerSeries.map PowerSeries.C
      (waveP _ e e' * PowerSeries.map waveC gi) + PowerSeries.C PowerSeries.X *
        PowerSeries.map PowerSeries.C (PowerSeries.map waveC (landingRetS M r s * gi))) = _
  have e1 : PowerSeries.map PowerSeries.C (PowerSeries.map waveC g) = φ g := rfl
  have e2 : PowerSeries.map PowerSeries.C (PowerSeries.map waveC gi) = φ gi := rfl
  have e3 : PowerSeries.map PowerSeries.C (PowerSeries.map waveC (landingRetS M r s * gi)) =
      φ (landingRetS M r s) * φ gi := by rw [← map_mul]; rfl
  rw [map_mul (PowerSeries.map PowerSeries.C), e1, e2, e3]
  rw [show PowerSeries.map PowerSeries.C (PowerSeries.map waveC (landingRetS M r s)) =
    φ (landingRetS M r s) from rfl]
  linear_combination (PowerSeries.map PowerSeries.C (waveP (((landingNeutralP L :
    Polynomial F) : F⟦X⟧)) e e') + PowerSeries.C PowerSeries.X * φ (landingRetS M r s)) * h1

theorem map_constantCoeff_landingEpsH (M r s s₀ t e e' : ℕ) :
    PowerSeries.map PowerSeries.constantCoeff (landingEpsH (L := L) M r s s₀ t e e')
      = landingWaveH s₀ t e e' := by
  ext n
  simp [landingEpsH, PowerSeries.coeff_map]

theorem coeff_landingEpsP (M r s e e' n : ℕ) :
    coeff n (landingEpsP (L := L) M r s e e') =
      PowerSeries.C (waveC ((landingNeutralP L).coeff n) + (if n = e then MvPowerSeries.X 0 else 0)
        + (if n = e' then MvPowerSeries.X 1 else 0)) +
      PowerSeries.X * PowerSeries.C (waveC ((returnedShift M r s (landingR L)).coeff n)) := by
  unfold landingEpsP landingRetS
  rw [map_add, PowerSeries.coeff_map, coeff_waveP, Polynomial.coeff_coe, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, coeff_waveLift, Polynomial.coeff_coe]

end Series

section Producer

variable {L}

local notation "F" => CoordField (LandingCoords L)

open Polynomial in
/-- **The keyed effective current on the grade-zero ordinary landing chart** (`hcur` of
`neutral_keyed_two_wave`).  At an ordinary or empty finer (case (a)), given `ph:current`, at the
first grade `μ` of the keyed difference `ΔA = A_V - A_{V'}` of the absolute adjugates of the coarse
factors, for every pair of outside numerator inputs `p, p'` and depths `a, a'`, and any injective
candidate lists `jx`, `ky` covering the row and column flags of `V` and `V'`:
`∑_{j,k} ev(ΔA^{[μ]})(x_j, y_k) (W K_Q U)_{j k} = 0` on the two-wave grade-zero chart, with
`ev : ρ ↦ R_0 = P'_s, x_ℓ ↦ R_ℓ`. -/
theorem landing_keyed_current (hcurE : CurrentEq L) (hc : L.μ.case = .a)
    {s t : ℕ} (hph : L.μ.HasPhases s t) (s₀ : ℕ) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀)
    (hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x)
    (hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase t ↔ ∃ c, C₀ c = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (p p' : OutsideP L.μ.E L.μ.width) (a a' Q : ℕ)
    (hQ : (Q : ℤ) = L.Q)
    (hD₀ : IsUnit (actualFixed (((landingNeutralP L : F[X]) : F⟦X⟧) *
      landingBaseGinv (L := L) s₀ t) L.M r v B₀ C₀).det)
    (μ : ℕ) (hlow : ∀ g < μ, ∀ j k : ℤ,
      gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    {m : Type*} [Fintype m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ x ∈ betaX L.V, ∃ j, (jx j : ℤ) = x)
    (hkyV : ∀ y ∈ betaY L.V, ∃ k, (ky k : ℤ) = y) (hjxV' : ∀ x ∈ betaX L.V', ∃ j, (jx j : ℤ) = x)
    (hkyV' : ∀ y ∈ betaY L.V', ∃ k, (ky k : ℤ) = y) :
    ∑ j, ∑ k, waveC (landingEv L s (gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2
        (jx j) (ky k))) *
      actualCompress (waveP ((landingNeutralP L : F[X]) : F⟦X⟧) ((L.M - a) * r + p.val.toNat)
        ((L.M - a') * r + p'.val.toNat) * waveLift (landingBaseGinv (L := L) s₀ t))
        L.M r v s t B₀ C₀ jx ky Q j k = 0 := by
  classical
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hph' := hph
  obtain ⟨hs1, hsv, ht0, htv⟩ := hasPhases_bounds hph
  have hr1 := (period_span L.legal).1
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hN := span_landing (L := L)
  have hvr : v < r := by omega
  have hsvn : s ≤ v := by omega
  have htvn : t ≤ v := by omega
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have hrspan : (r : ℤ) ≤ span L.μ.E := by omega
  have hV := L.connV
  have hV' := L.connV'
  have hM' : span L.V' = L.M := L.span_eq.symm
  -- the flags in list form
  have hCr : ∀ c, C₀ c < r := fun c => by
    have h := (hCset _).mpr ⟨c, rfl⟩
    rw [Finset.mem_erase, mem_nativeColSet_iff hE (by omega) hrspan] at h
    exact h.2.1
  obtain ⟨hBX, hBX1, hCY, hCY1, hrt⟩ := ordinary_list_flags L.legal hph' hc hr hv B₀ C₀
    (fun b => (hBset _).mpr ⟨b, rfl⟩) (fun y hy => (hCset y).mp hy) hCr hlo
  have hBr : ∀ b, B₀ b < r := fun b =>
    ((mem_mixRowSet_iff hE hrspan).mp ((hBset _).mpr ⟨b, rfl⟩)).1
  have hsX : ((s : ℕ) : ℤ) ∉ betaX L.μ.E := ordinary_s_not_mem_betaX L.legal hph' hc
  have hsB : ∀ b, B₀ b ≠ s := fun b h => hsX (h ▸ hBX b)
  have hrsX : ((r + s : ℕ) : ℤ) ∈ betaX L.μ.E := by
    push_cast; rw [hr]; exact ordinary_rs_mem_betaX L.legal hph' hc
  -- the two sources
  obtain ⟨hinj, eR, eC, hER, hEC⟩ := ordinary_source_listing hc hph hr hv B₀ C₀ hBinj hCinj
    hBset hCset hlo hV rfl
  obtain ⟨hinj', eR', eC', hER', hEC'⟩ := ordinary_source_listing hc hph hr hv B₀ C₀ hBinj
    hCinj hBset hCset hlo hV' hM'
  set V := (cellProfile L.V).2
  set V' := (cellProfile L.V').2
  have hs : V.schur = V'.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hV, cellSchur_of_isConnectedSkew hV'] at this
  have hsEU : (cellProfile L.E).2.schur = (cellProfile L.U).2.schur := by
    have := cellSchur_compose_eq L.legal hV hV' L.schur_eq
    rwa [cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV),
      cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV')] at this
  have hT : raisedTrace (cellProfile L.E).2 Q = raisedTrace (cellProfile L.U).2 Q := by
    have := hcurE
    unfold CurrentEq diagramRaisedTrace at this
    rwa [← hQ] at this
  -- the point
  set e := (L.M - a) * r + p.val.toNat
  set e' := (L.M - a') * r + p'.val.toNat
  set H := landingEpsH (L := L) L.M r s s₀ t e e'
  set G := landingEpsG (L := L) s₀ t
  set P := landingEpsP (L := L) L.M r s e e' with hPdef
  set ev := landingEv L s
  have hev := landingEv_injective L s
  have hr0 : 0 < r := by omega
  -- the grade-zero map
  set φ : (WaveRing F)⟦X⟧ →+* F := waveEv.comp PowerSeries.constantCoeff
  have hφH : PowerSeries.map φ H = ((landingNeutralP L : F[X]) : F⟦X⟧) *
      landingBaseGinv (L := L) s₀ t := by
    ext n
    rw [PowerSeries.coeff_map]
    change waveEv (PowerSeries.constantCoeff (PowerSeries.coeff n H)) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change waveEv (PowerSeries.constantCoeff (PowerSeries.coeff n H)) = _
    have h1 := congrArg (PowerSeries.coeff n)
      (map_constantCoeff_landingEpsH (L := L) L.M r s s₀ t e e')
    rw [PowerSeries.coeff_map] at h1
    rw [h1, ← PowerSeries.coeff_map, landingWaveH, map_mul, map_waveEv_waveP,
      map_waveEv_waveLift]
  have hD : IsUnit (actualFixed H L.M r v B₀ C₀).det := by
    rw [← hφH, actualFixed_map, show ((actualFixed H L.M r v B₀ C₀).map φ).det =
      φ (actualFixed H L.M r v B₀ C₀).det from (RingHom.map_det φ _).symm] at hD₀
    exact PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_of_isUnit_waveEv hD₀)
  have h0 : PowerSeries.coeff 0 H ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 0) hφH
    rw [PowerSeries.coeff_map, h, map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul] at h1
    have hG := congrArg PowerSeries.constantCoeff (landingBaseGinv_mul (L := L) s₀ t)
    rw [map_mul, map_one] at hG
    have hP0 : PowerSeries.constantCoeff ((landingNeutralP L : F[X]) : F⟦X⟧) ≠ 0 := by
      rw [Polynomial.constantCoeff_coe, coeff_landingNeutralP_low L (by omega)
        (fun h0 => by have := ((mem_betaX_iff_Xw hE 0).mp (by exact_mod_cast h0)).1; omega)]
      exact landingX_ne_zero _
    exact hP0 (by
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact h2
      · rw [h2, zero_mul] at hG; exact absurd hG zero_ne_one)
  -- the records of the coarse columns
  have hcoarseV : ∀ (D : Diagram), IsConnectedSkew D → ∀ k₀ k,
      shiftCoeff G (natZeta (cellProfile D).2 k₀ * r) (natZeta (cellProfile D).2 k * r + t)
        = if k = k₀ then 1 else 0 := fun D hD k₀ k => by
    simp only [G, landingEpsG, waveLift, shiftCoeff_map]
    rw [neutral_hcoarse s₀ t r v hmix hr hv hvr htvn hrt _ (natZeta_injective _) k₀ k]
    split_ifs <;> simp
  have hYV : ∀ (D : Diagram), IsConnectedSkew D → span D = L.M → ∀ k₀ m',
      PowerSeries.coeff m' G ≠ 0 →
      ∃ z, colVal (fun l => natZeta (cellProfile D).2 l * r + t)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z
          = natZeta (cellProfile D).2 k₀ * r + m' := fun D hD hDM k₀ m' h =>
    neutral_hY s₀ t r v L.M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 _
      (fun l => hDM ▸ natZeta_lt hD l) k₀ m' fun h0 => h (by
        simp only [G, landingEpsG, waveLift, PowerSeries.coeff_map, Polynomial.coeff_coe, h0,
          map_zero])
  have hfixV : ∀ (D : Diagram), ∀ k₀ (q : FixIdx L.M v B₀),
      natZeta (cellProfile D).2 k₀ * r ≤ q.1.1.val * r + B₀ q.1.2 →
      PowerSeries.coeff (q.1.1.val * r + B₀ q.1.2 - natZeta (cellProfile D).2 k₀ * r) P = 0 := by
    intro D k₀ q hq
    set y := natZeta (cellProfile D).2 k₀
    have hb := hBr q.1.2
    have hge : y ≤ q.1.1.val := by
      by_contra hh
      have : (q.1.1.val + 1) * r ≤ y * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at this; omega
    obtain ⟨d, hd⟩ : ∃ d, q.1.1.val = y + d := ⟨q.1.1.val - y, by omega⟩
    have he : q.1.1.val * r + B₀ q.1.2 - y * r = d * r + B₀ q.1.2 := by
      rw [hd, add_mul]; omega
    rw [hPdef, coeff_landingEpsP, neutral_hnull r v L.M hr hv hvr B₀ hBr hBX hBX1 _ k₀ q hq,
      ite_eq_right (neutral_hoff r v L.M a hr hv hvr B₀ hBr hBX hBX1 _ k₀ p q hq),
      ite_eq_right (neutral_hoff r v L.M a' hr hv hvr B₀ hBr hBX hBX1 _ k₀ p' q hq), he,
      coeff_returnedShift_block L hr0 (by omega) L.M d _ hb (hsB _)]
    simp
  -- the coarse letters
  have hlet : ∀ x y : ℕ, y ≤ x → x ≤ L.M →
      PowerSeries.coeff ((x - y) * r + s) P = gradedEval ev (coherentLetter ((x : ℤ) - y)) := by
    intro x y hyx hxM
    obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
    rw [show y + d - y = d by omega, show ((y + d : ℕ) : ℤ) - y = d by push_cast; ring,
      hPdef, coeff_landingEpsP,
      ite_eq_right fun h => wave_ne_returned L hr hv hsvn hvr hrsX p (L.M - a) d h.symm,
      ite_eq_right fun h => wave_ne_returned L hr hv hsvn hvr hrsX p' (L.M - a') d h.symm]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [zero_mul, zero_add, coeff_landingNeutralP_low L (by omega) hsX,
        coeff_returnedShift_of_not L.M r s _ fun j hj h => by
          have := (Finset.mem_Icc.mp hj).1
          have : 0 < j * r := Nat.mul_pos (by omega) hr0
          omega]
      simp only [Nat.cast_zero, coherentLetter, lt_self_iff_false, dite_false, dite_true,
        gradedEval_C, ev, landingEv_rho, map_zero, add_zero, mul_zero]
    · have hP0 : (landingNeutralP L).coeff (d * r + s) = 0 := by
        refine coeff_landingNeutralP_eq_zero _ ?_ (by omega) (by omega)
        rcases Nat.lt_or_ge d 2 with h2 | h2
        · left
          rw [show d = 1 by omega, one_mul]
          exact hrsX
        · right
          have : 2 * r ≤ d * r := Nat.mul_le_mul_right r h2
          have : ((2 * r : ℕ) : ℤ) ≤ ((d * r : ℕ) : ℤ) := by exact_mod_cast this
          push_cast at this ⊢
          omega
      rw [hP0, show d * r + s = s + d * r by ring,
        coeff_returnedShift_at L.M r s _ hr0 (Finset.mem_Icc.mpr ⟨hd, by omega⟩)]
      have hd0 : ¬ ((d : ℤ) < 0) := by omega
      have hd1 : ¬ ((d : ℤ) = 0) := by omega
      simp only [coherentLetter, hd0, hd1, dite_false, map_mul, gradedEval_X, gradedEval_C, ev,
        map_zero, zero_add, add_zero]
      congr 3
      exact (landingEv_x L s ⟨d, hd⟩).symm
  exact grade_keyed_current ev (landingWaveH s₀ t e e') H G P
    (landingEps_mul L.M r s s₀ t e e') h0 (map_constantCoeff_landingEpsH L.M r s s₀ t e e')
    V V' hs (cellProfile L.E).2 (cellProfile L.U).2 Q hT hsEU L.M r v s t B₀ C₀ (by omega)
    (natXi V) (natZeta V) (natXi V') (natZeta V') (natXi_eq V) (natZeta_eq V) (natXi_eq V')
    (natZeta_eq V') (natXi_le hV) (fun i => hM' ▸ natXi_le hV' i) eR eC hER hEC eR' eC' hER' hEC'
    hinj hinj' (hcoarseV L.V hV) (hcoarseV L.V' hV') (hYV L.V hV rfl) (hYV L.V' hV' hM')
    (hfixV L.V) (hfixV L.V') hlet hD (gradedEval_det_ne_zero ev hev V) jx ky hjx hky
    (fun i => by
      obtain ⟨j, hj⟩ := hjxV _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq V i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hkyV _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq V l).symm⟩)
    (fun i => by
      obtain ⟨j, hj⟩ := hjxV' _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq V' i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hkyV' _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq V' l).symm⟩)
    μ fun g hg j k => hlow g hg _ _

open Polynomial in
/-- `landing_keyed_current` on the candidate lists `x_j = j + 1`, `y_k = k`, `0 ≤ j, k < M`, which
cover the flags of every first factor of span `M`. -/
theorem landing_keyed_current_fin (hcurE : CurrentEq L) (hc : L.μ.case = .a)
    {s t : ℕ} (hph : L.μ.HasPhases s t) (s₀ : ℕ) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀)
    (hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x)
    (hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase t ↔ ∃ c, C₀ c = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (p p' : OutsideP L.μ.E L.μ.width) (a a' Q : ℕ)
    (hQ : (Q : ℤ) = L.Q)
    (hD₀ : IsUnit (actualFixed (((landingNeutralP L : F[X]) : F⟦X⟧) *
      landingBaseGinv (L := L) s₀ t) L.M r v B₀ C₀).det)
    (μ : ℕ) (hlow : ∀ g < μ, ∀ j k : ℤ,
      gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0) :
    ∑ j : Fin L.M, ∑ k : Fin L.M, waveC (landingEv L s (gradeDiff μ (cellProfile L.V).2
        (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ))) *
      actualCompress (waveP ((landingNeutralP L : F[X]) : F⟦X⟧) ((L.M - a) * r + p.val.toNat)
        ((L.M - a') * r + p'.val.toNat) * waveLift (landingBaseGinv (L := L) s₀ t))
        L.M r v s t B₀ C₀ (fun j => j.val + 1) (fun k => k.val) Q j k = 0 := by
  have hrow : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ x ∈ betaX D,
      ∃ j : Fin L.M, ((j.val + 1 : ℕ) : ℤ) = x := fun D hD hDM x hx => by
    obtain ⟨h1, h2, -⟩ := (mem_betaX_iff_Xw hD x).mp hx
    exact ⟨⟨x.toNat - 1, by omega⟩, by simp only; omega⟩
  have hcol : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ y ∈ betaY D,
      ∃ k : Fin L.M, ((k.val : ℕ) : ℤ) = y := fun D hD hDM y hy => by
    obtain ⟨h1, h2, -⟩ := (mem_betaY_iff_Yw hD y).mp hy
    exact ⟨⟨y.toNat, by omega⟩, by simp only; omega⟩
  exact landing_keyed_current hcurE hc hph s₀ hr hv B₀ C₀ hBinj hCinj hBset hCset hlo p p' a a'
    Q hQ hD₀ μ hlow (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun a b h => Fin.ext h)
    (hrow L.V L.connV rfl) (hcol L.V L.connV rfl) (hrow L.V' L.connV' L.span_eq.symm)
    (hcol L.V' L.connV' L.span_eq.symm)

end Producer

end SkewRibbonRecognition.Comparison
