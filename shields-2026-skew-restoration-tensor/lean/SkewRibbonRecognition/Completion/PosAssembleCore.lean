-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosAssembleCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosAssembleCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosAssembleCore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosAssembleL0
import SkewRibbonRecognition.Completion.PosAssemblePole
import SkewRibbonRecognition.Completion.PosCarry
import SkewRibbonRecognition.Completion.PosTransfer
import SkewRibbonRecognition.Completion.PosFree
import SkewRibbonRecognition.Completion.PosRecordProp

/-!
# The algebraic core of the positive reader

From the relation `relP = 0` at the actual chart, with the weights `ψ(a_{ij})`, `e_i`, and the cap
`Z = ZN / C_{vt}`, the low values `Φ_0 = ρ_0 A / B`, `g_{c,0} = ρ_c C_c / B`, and a reader pair
`(d, c₀)`, conclude that `ψ(∑_{i+j=K} a_{ij}) = 0` for every `K ≤ 2 M - 2`
(`pos_core`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

/-- The coarse alphabet `chartPhi φ` of a chart, `φ_j = q_{s,j} / q_{s,0}`. -/
noncomputable abbrev posΦ (q : ℕ → ℕ → FractionRing Lambda) (s : ℕ) : ℕ → FractionRing Lambda :=
  chartPhi (posPhi q s)

theorem antiSum_psi {M : ℕ} (Φ : ℕ → FractionRing Lambda) (a : ℕ → ℕ → Lambda) (K : ℕ) :
    antiSum M (fun i j => psiOf Φ (a i j)) K =
      psiOf Φ (∑ i ∈ range M, ∑ j ∈ range M, if i + j = K then a i j else 0) := by
  unfold antiSum
  simp only [map_sum, apply_ite (psiOf Φ), map_zero]

set_option maxHeartbeats 3200000 in
theorem pos_core {r v t s w M Lv : ℕ} {B0 C0 : Finset ℕ} (hr : 0 < r) (hvr : v < r)
    (hvw : v < w) (hw : w < r) (htv : t < v) (hs1 : 1 ≤ s) (hsv : s ≤ v) (hsB : s ∉ B0)
    (htC : t ∉ C0) (hC0r : ∀ c ∈ C0, c < r) (hB0 : ∀ b ∈ B0, 0 < b ∧ b < r)
    (hLv : 2 * M + 1 ≤ Lv) {g q : ℕ → ℕ → FractionRing Lambda}
    (hrec : ChartRecurrenceP r Lv t C0 B0 (fun n => hΛK n) g q) (hπ : posPi C0 t g ≠ 0)
    (hind : AlgebraicIndependent ℚ (posCoords r Lv C0 B0 g q))
    (a : ℕ → ℕ → Lambda) (b : ℕ → Lambda) (ha : ∀ i j, a i j ∈ lowLetters M)
    (hb : ∀ i, b i ∈ lowLetters M) (Nf Df : Lambda) (hNf : Nf ∈ lowLetters M)
    (hDf : Df ∈ lowLetters M) (hDf0 : psiOf (posΦ q s) Df ≠ 0) (ZN : ℕ → Lambda)
    (hZN : ∀ k, ZN k ∈ lowLetters (v - 1)) (hZsupp : ∀ k, ZN k ≠ 0 → k ∈ C0 ∧ k < v)
    (Dcap : Lambda) (hDcap : Dcap ∈ lowLetters v) (hD0 : Dcap ≠ 0)
    (hrel : relP r v t ((2 * v - w : ℤ)) B0 C0
      (fun k => algebraMap Lambda (FractionRing Lambda) (ZN k) /
        algebraMap Lambda (FractionRing Lambda) Dcap) M
      (fun i j => psiOf (posΦ q s) (a i j))
      (fun i => q s 0 * psiOf (posΦ q s) Nf / psiOf (posΦ q s) Df * psiOf (posΦ q s) (b i))
      q g = 0)
    (A B : Lambda) (Cf : ℕ → Lambda) (hAp : Prime A) (hAm : A ∈ lowLetters v)
    (hBm : B ∈ lowLetters v) (hCm : ∀ c, Cf c ∈ lowLetters v) (hB0' : B ≠ 0)
    (hCA : ∀ c ∈ C0, c ≤ v → ¬ A ∣ Cf c) (hDA : ¬ A ∣ Dcap)
    (hq0 : ∃ ρ : ℚ, ρ ≠ 0 ∧ q s 0 = algebraMap ℚ (FractionRing Lambda) ρ *
      (algebraMap Lambda (FractionRing Lambda) A / algebraMap Lambda (FractionRing Lambda) B))
    (hg0 : ∀ c ∈ C0, c ≤ v → ∃ ρ : ℚ, ρ ≠ 0 ∧ g c 0 =
      algebraMap ℚ (FractionRing Lambda) ρ *
        (algebraMap Lambda (FractionRing Lambda) (Cf c) /
          algebraMap Lambda (FractionRing Lambda) B))
    (d c0 : ℕ) (hd : d < r) (hdB : d ∉ B0) (hds : d ≠ s) (hc0 : c0 = t ∨ c0 ∈ C0)
    (hdiv : (r : ℤ) ∣ (d : ℤ) + c0 - (2 * v - w)) :
    AlgebraicIndependent ℚ (fun k : Fin M => posΦ q s ((k : ℕ) + 1)) ∧
      ∀ K : ℕ, K + 2 ≤ 2 * M →
        psiOf (posΦ q s) (∑ i ∈ range M, ∑ j ∈ range M, if i + j = K then a i j else 0) = 0 := by
  classical
  set Φ := posΦ q s with hΦdef
  have hΦ0 : Φ 0 = 1 := by simp [hΦdef, posΦ, chartPhi]
  have hΦk : ∀ k, 1 ≤ k → Φ k = q s k / q s 0 := fun k hk => by
    simp [hΦdef, posΦ, chartPhi, posPhi, show k ≠ 0 by omega]
  have hh0 : (fun n : ℕ => hΛK (n : ℤ)) 0 = 1 := by simp [hΛK, hh]
  have hB0pos : ∀ b ∈ B0, 0 < b := fun b hb => (hB0 b hb).1
  have hsr : s < r := by omega
  -- the low field and independence of the coarse alphabet over it
  obtain ⟨L0, hq0L, hq0ne, hlettersL0, hAIq⟩ :=
    pos_L0 (v := v) (t := t) (M := M) hr hvr hs1 hsr hsB hB0pos (by omega) hrec hπ hind
  have hunit : IsUnit (⟨(q s 0)⁻¹, L0.inv_mem hq0L⟩ : L0) := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    have := congrArg Subtype.val h
    exact inv_ne_zero hq0ne (by simpa using this)
  have hAIΦ : AlgebraicIndependent L0 (fun k : Fin M => Φ ((k : ℕ) + 1)) := by
    have := algebraicIndependent_smul_unit hAIq hunit
    convert this using 1
    funext k
    rw [hΦk _ (by omega), div_eq_inv_mul]
    rfl
  have hAIQ : AlgebraicIndependent ℚ (fun k : Fin M => Φ ((k : ℕ) + 1)) :=
    hAIΦ.restrictScalars (algebraMap ℚ L0).injective
  refine ⟨hAIQ, ?_⟩
  intro K' hK'
  -- the field of the fixed coordinates
  set F0 : Finset ℕ := (Finset.range r).filter (fun d => v < d) with hF0def
  have h0F : 0 ∉ F0 := by simp [hF0def]
  have hF0mem : ∀ d, v < d → d < r → d ∈ F0 := fun d h1 h2 => by simp [hF0def, h1, h2]
  set F := IntermediateField.adjoin ℚ (posCoords r Lv C0 B0 g q ''
    (Set.range (freeIdx (s := s) (r := r) (L := Lv) (C0 := C0) (B0 := B0) h0F))ᶜ) with hF
  have hindF := pos_free_independent' (s := s) h0F g q hind
  have hqFmem : ∀ d ℓ, d < r → d ∉ B0 → ℓ ≤ Lv → PosFixed F0 s Lv d ℓ → q d ℓ ∈ F :=
    fun d ℓ hd hdB hℓ hf => posQ_fixed_mem h0F g q hr hrec hh0 hB0pos hd hdB hℓ hf
  have hgFmem : ∀ c ∈ C0, g c 0 ∈ F := fun c hc => posG_zero_mem h0F g q hc
  have hqsF : ∀ j, j ≤ Lv → q s j ∈ F := fun j hj =>
    hqFmem s j hsr hsB hj (Or.inr (Or.inl rfl))
  have hΦF : ∀ k, 1 ≤ k → k ≤ M → Φ k ∈ F := fun k h1 h2 => by
    rw [hΦk k h1]; exact F.div_mem (hqsF k (by omega)) (hqsF 0 (Nat.zero_le _))
  have hψF : ∀ x ∈ lowLetters M, psiOf Φ x ∈ F := fun x hx =>
    algHom_lowLetters_mem F (psiOf Φ) (fun n h1 h2 => by
      rw [psi_hh Φ hΦ0]
      simp only [Hl]
      rw [if_neg (by omega)]
      simpa using hΦF n h1 h2) hx
  have hletF : ∀ n : ℕ, 1 ≤ n → n ≤ v → hΛK (n : ℤ) ∈ F := fun n h1 h2 => by
    have := posLetter_mem_free (s := s) (F0 := F0) hr h0F hrec hh0 hπ (n := n) (by omega)
      (by
        have : r ≤ r * (Lv + 1) := Nat.le_mul_of_pos_right r (Nat.succ_pos _)
        omega) (fun d hd => by
        have := (Finset.mem_filter.1 hd).2; omega)
    exact this
  have hAlgF : ∀ (m : ℕ), m ≤ v → ∀ x ∈ lowLetters m,
      algebraMap Lambda (FractionRing Lambda) x ∈ F := fun m hm x hx =>
    algHom_lowLetters_mem F (IsScalarTower.toAlgHom ℚ Lambda (FractionRing Lambda))
      (fun n h1 h2 => by simpa [hΛK] using hletF n h1 (by omega)) hx
  -- weights in `F`
  let cF : ℕ → ℕ → F := fun i j => ⟨psiOf Φ (a i j), hψF _ (ha i j)⟩
  have hNfF := hψF _ hNf
  have hDfF := hψF _ hDf
  let eF : ℕ → F := fun i => ⟨q s 0 * psiOf Φ Nf / psiOf Φ Df * psiOf Φ (b i),
    F.mul_mem (F.div_mem (F.mul_mem (hqsF 0 (Nat.zero_le _)) hNfF) hDfF) (hψF _ (hb i))⟩
  have hDcapF := hAlgF v le_rfl _ hDcap
  let ZF : ℕ → F := fun k => ⟨algebraMap Lambda (FractionRing Lambda) (ZN k) /
    algebraMap Lambda (FractionRing Lambda) Dcap,
    F.div_mem (hAlgF (v - 1) (by omega) _ (hZN k)) hDcapF⟩
  let qF : ℕ → ℕ → F := fun d ℓ => if h : q d ℓ ∈ F then ⟨q d ℓ, h⟩ else 0
  let gF : ℕ → ℕ → F := fun c ℓ => if h : g c ℓ ∈ F then ⟨g c ℓ, h⟩ else 0
  have hrel' : relP r v t ((2 * v - w : ℤ)) B0 C0
      (fun k => algebraMap F (FractionRing Lambda) (ZF k)) M
      (fun i j => algebraMap F (FractionRing Lambda) (cF i j))
      (fun i => algebraMap F (FractionRing Lambda) (eF i)) q g = 0 := hrel
  have hτr : ((2 * v - w : ℤ)) < r := by omega
  have htrans := pos_transfer (F := F) (s := s) (F0 := F0) hr hτr hLv cF eF ZF qF gF q g
    (fun d ℓ hd hdB hℓ hf => by simp [qF, hqFmem d ℓ hd hdB hℓ hf])
    (fun c hc ℓ hℓ hf => by
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      simp [gF, hgFmem c hc])
    hindF hrel' 
  have hspec : ∀ q' g' : ℕ → ℕ → FractionRing Lambda,
      (∀ d ℓ, PosFixed F0 s Lv d ℓ → q' d ℓ = q d ℓ) →
      (∀ c ℓ, (ℓ = 0 ∨ Lv < ℓ) → g' c ℓ = g c ℓ) →
      relP r v t ((2 * v - w : ℤ)) B0 C0
        (fun k => algebraMap Lambda (FractionRing Lambda) (ZN k) /
          algebraMap Lambda (FractionRing Lambda) Dcap) M
        (fun i j => psiOf Φ (a i j))
        (fun i => q s 0 * psiOf Φ Nf / psiOf Φ Df * psiOf Φ (b i)) q' g' = 0 :=
    fun q' g' hq' hg' => htrans q' g' (fun d ℓ _ _ _ hf => hq' d ℓ hf)
      (fun c _ ℓ _ hf => hg' c ℓ hf)
  -- the extraction
  have hZ0 : ∀ k ∈ range v, (algebraMap Lambda (FractionRing Lambda) (ZN k) /
      algebraMap Lambda (FractionRing Lambda) Dcap) ≠ 0 → k ∈ C0 := fun k _ hk => by
    by_contra hkC
    apply hk
    have : ZN k = 0 := by
      by_contra hne
      exact hkC (hZsupp k hne).1
    rw [this, map_zero, zero_div]
  have hsum_mem : (∑ i ∈ range M, ∑ j ∈ range M, if i + j = K' then a i j else 0) ∈
      lowLetters M :=
    (lowLetters M).sum_mem fun i _ => (lowLetters M).sum_mem fun j _ => by
      split_ifs
      · exact ha i j
      · exact Subalgebra.zero_mem _
  rw [← antiSum_psi]
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  by_cases hdir : (r : ℤ) ∣ ((2 * v - w : ℤ)) - t - d
  · obtain ⟨ε, hε⟩ := hdir
    have hε' : ((2 * v - w : ℤ)) - t - d = ε * r := by rw [hε]; ring
    have hε1 : -1 ≤ ε := by
      by_contra hn
      have : ε ≤ -2 := by omega
      nlinarith
    have hε2 : ε ≤ 1 := by
      by_contra hn
      have : 2 ≤ ε := by omega
      nlinarith
    exact pos_extract_direct_gen (S := FractionRing Lambda) hr hvr htv hC0r htC hZ0 hLv q g
      hspec hd hdB hds hε' hε1 hε2 hK'
  · have hc0C : c0 ∈ C0 := by
      rcases hc0 with rfl | h
      · exfalso
        apply hdir
        have := dvd_neg.2 hdiv
        convert this using 1
        ring
      · exact h
    obtain ⟨k, hk⟩ := hdiv
    have hε' : ((2 * v - w : ℤ)) - c0 - d = (-k) * r := by linarith
    have hc0r := hC0r c0 hc0C
    have hε1 : -2 ≤ -k := by
      by_contra hn
      have : -k ≤ -3 := by omega
      nlinarith
    have hε2 : -k ≤ 1 := by
      by_contra hn
      have : 2 ≤ -k := by omega
      nlinarith
    have hpair := pos_extract_pair_all (S := FractionRing Lambda) hr hvr hw rfl hC0r hLv hF0mem q g
      hspec hc0C hd hdB hds hdir hε' hε1 hε2 hK'
    have hgne : g c0 0 ≠ 0 :=
      hind.ne_zero (⟨(Sum.inl ⟨c0, hc0C⟩, ⟨0, Nat.succ_pos _⟩), fun _ => by simp⟩ :
        PosIdx r Lv C0 B0)
    by_cases hcv : c0 < v ∧ (algebraMap Lambda (FractionRing Lambda) (ZN c0) /
        algebraMap Lambda (FractionRing Lambda) Dcap) ≠ 0 ∧ M ≤ K'
    · obtain ⟨hc0v, hZne, hMK⟩ := hcv
      obtain ⟨ρ, hρ, hgρ⟩ := hg0 c0 hc0C hc0v.le
      obtain ⟨ρ0, hρ0, hqρ⟩ := hq0
      have hSum : (∑ i ∈ range M, if i + M = K' then
          q s 0 * psiOf Φ Nf / psiOf Φ Df * psiOf Φ (b i) else 0) =
          q s 0 * psiOf Φ Nf / psiOf Φ Df * psiOf Φ (b (K' - M)) := by
        rw [Finset.sum_eq_single (K' - M)]
        · rw [if_pos (by omega)]
        · intro i _ hne
          rw [if_neg]
          omega
        · intro hn
          exact absurd (Finset.mem_range.2 (by omega)) hn
      rw [if_pos hc0v, hSum, hgρ, antiSum_psi] at hpair
      rw [hqρ] at hpair
      have hψL : ∀ m, m ≤ v → ∀ x ∈ lowLetters m,
          algebraMap Lambda (FractionRing Lambda) x ∈ L0 := fun m hm x hx =>
        algHom_lowLetters_mem L0 (IsScalarTower.toAlgHom ℚ Lambda (FractionRing Lambda))
          (fun n h1 h2 => by simpa [hΛK] using hlettersL0 n h1 (by omega)) hx
      have hΔ := hsum_mem
      have hres := pos_pole_step (K := FractionRing Lambda) L0 Φ hΦ0 hAIΦ hAp
        (hCA c0 hc0C hc0v.le) hDA hD0 hB0' (hψL v le_rfl _ hAm) (hψL v le_rfl _ hBm)
        (hψL v le_rfl _ (hCm c0)) (hψL (v - 1) (by omega) _ (hZN c0)) (hψL v le_rfl _ hDcap)
        hρ hρ0 hΔ (hb (K' - M)) hNf hDf hDf0 (by
          have h2 := hpair
          rw [neg_mul_eq_neg_mul] at h2
          simpa using h2)
      rw [antiSum_psi]
      exact hres
    · have hR : (if c0 < v then (∑ i ∈ range M, if i + M = K' then
          q s 0 * psiOf Φ Nf / psiOf Φ Df * psiOf Φ (b i) else 0) *
          (algebraMap Lambda (FractionRing Lambda) (ZN c0) /
            algebraMap Lambda (FractionRing Lambda) Dcap) else 0) = 0 := by
        by_cases h1 : c0 < v
        · rw [if_pos h1]
          by_cases h2 : (algebraMap Lambda (FractionRing Lambda) (ZN c0) /
              algebraMap Lambda (FractionRing Lambda) Dcap) = 0
          · rw [h2, mul_zero]
          · have h3 : ¬ M ≤ K' := fun h3 => hcv ⟨h1, h2, h3⟩
            rw [Finset.sum_eq_zero, zero_mul]
            intro i _
            rw [if_neg]
            omega
        · rw [if_neg h1]
      rw [hR, neg_zero] at hpair
      exact (mul_eq_zero.1 hpair).resolve_left hgne

end SkewRibbonRecognition
