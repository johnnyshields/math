import SkewAreaInduction.HalfBand
import SkewAreaInduction.HalfBandInterlacing

/-!
# Rank from the actual oriented coframe expansions

The coarse induction uses only connected equal-whole classes of strictly smaller occupied
area. The expansion input is a whole identity on each actual composed (or reflected)
diagram. It is not an independent-observation premise on an original packet.
-/

namespace SkewAreaInduction

open SkewGluing
open SkewCoframeRigidity.Coframe (seriesOf)
open scoped BigOperators

universe u

/-- The complete normalized version of the two physical cap identities. The two signs use
the coframes of the corresponding actual coarse orientations and the same finite row-head
factors. The scalar is left unnormalized; the constant coframe term determines it. -/
def OrientedMarkedCoframeExpansion : Prop :=
  ∀ (η : MarkedInner) (hη : η.IsLegal) (_ : 2 ≤ η.period)
    (O : Diagram) (_ : IsConnectedSkew O) (flip : Bool),
    ∃ γ : PhysicalCoframeField, ∀ l : ℕ,
      (cellPhysicalCoframe (if flip then rotate (η.compose O) else η.compose O)).coeff l =
        γ * shiftedBandCoefficient (span O) η.period.toNat
          (fun k r => markedCapFieldMap hη ((cellPhysicalCoframe (if flip then rotate O else O)).coeff k) *
            (markedRowHeadFactor η (span O - k) * (markedRowCoframe η (span O - k) flip).coeff r)) l

private theorem span_compose_nat {η : MarkedInner} (hη : η.IsLegal)
    {O : Diagram} (hO : IsConnectedSkew O) :
    span (η.compose O) = span O * η.period.toNat + η.width := by
  have hp : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have he := MarkedInner.span_compose hO hη
  rw [← hp] at he
  exact_mod_cast he

/-- A normalized all-length physical cap identity, before extracting any coframe
coefficients. `γ` is independent of the added row length and retains the signed head
and the complete finite whole normalizer. -/
def MarkedCapExpansionAt (η : MarkedInner) (hη : η.IsLegal) (O : Diagram)
    (flip : Bool) : Prop :=
    ∃ γ : PhysicalCoframeField, ∀ t : ℕ, 0 < t →
      PowerSeries.coeff (span (η.compose O) + t)
        (seriesOf physicalCoframeLetters *
          (cellPhysicalCoframe (if flip then rotate (η.compose O) else η.compose O) :
            PowerSeries PhysicalCoframeField)) =
        γ * (∑ k ∈ Finset.range (span O),
          markedCapFieldMap hη ((cellPhysicalCoframe (if flip then rotate O else O)).coeff k) *
            (markedRowHeadFactor η (span O - k) * markedRowCap η (span O - k) t flip))

/-- The two actual oriented expansions have the same physical interpretation. -/
def OrientedMarkedCapExpansion : Prop :=
  ∀ (η : MarkedInner) (hη : η.IsLegal) (_ : 2 ≤ η.period)
    (O : Diagram) (_ : IsConnectedSkew O) (flip : Bool), MarkedCapExpansionAt η hη O flip

/-- Whole reflection turns an actual left response into a right response. The native coarse
alphabet and signed row-head factors, including their finite last-block terms, are unchanged. -/
theorem oriented_marked_caps_of_right
    (right : ∀ (η : MarkedInner) (hη : η.IsLegal) (_ : 2 ≤ η.period)
      (O : Diagram) (_ : IsConnectedSkew O), MarkedCapExpansionAt η hη O false) :
    OrientedMarkedCapExpansion := by
  intro η hη hf O hO flip
  cases flip
  · exact right η hη hf O hO
  · have hη' := MarkedInner.isLegal_rotate hη
    have hf' : 2 ≤ η.rotate.period := by rwa [MarkedInner.period_rotate]
    obtain ⟨γ, hγ⟩ := right η.rotate hη' hf' (rotate O) (isConnectedSkew_rotate hO)
    refine ⟨γ, fun t ht => ?_⟩
    have he := hγ t ht
    have hrot := MarkedInner.rotate_compose hO.2.1 η
    simp only [Bool.false_eq_true, ite_false, hrot, span_rotate, markedCapFieldMap_rotate hη] at he
    refine he.trans (congrArg (γ * ·) ?_)
    apply Finset.sum_congr rfl
    intro k hk
    have hlen : 0 < span O - k := by have := Finset.mem_range.mp hk; omega
    simp only [ite_true, markedRowHeadFactor_rotate hη hlen, markedRowCap_rotate_right hη hlen]

/-- A complete family of actual physical caps proves the entire directed coframe expansion.
Each finite summand starts at its proper shifted degree. The comparison uses actual fresh
complete generators only after all rational coefficients have been fixed. -/
theorem oriented_coframe_expansion_of_caps (hcap : OrientedMarkedCapExpansion) :
    OrientedMarkedCoframeExpansion := by
  intro η hη hf O hO flip
  obtain ⟨γ, hγ⟩ := hcap η hη hf O hO flip
  let G := cellPhysicalCoframe (if flip then rotate (η.compose O) else η.compose O)
  let m := span O
  let q := η.period.toNat
  let N := span (η.compose O)
  let a (k : ℕ) := markedCapFieldMap hη ((cellPhysicalCoframe (if flip then rotate O else O)).coeff k)
  let μ (k : ℕ) := markedRowHeadFactor η (m - k)
  let R (k : ℕ) := markedRowCoframe η (m - k) flip
  let P (k : ℕ) := Polynomial.C (γ * (a k * μ k)) * R k
  let Q := shiftedBandPolynomial m q P
  let H := seriesOf physicalCoframeLetters
  have hN : N = m * q + η.width := span_compose_nat hη hO
  have hQ : G = Q := by
    apply eq_of_all_rowCap_coeff_eq G Q N
    intro t ht
    change PowerSeries.coeff (N + t) (H * (G : PowerSeries PhysicalCoframeField)) = _
    rw [hγ t ht, series_coeff_shiftedBandPolynomial]
    unfold shiftedBandCoefficient
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hprod : k * q ≤ m * q := Nat.mul_le_mul_right q hkm.le
    have hj : 0 < m - k := by omega
    have hle : k * q ≤ N + t := by omega
    rw [ite_eq_left hle]
    have hs : N + t - k * q = span (markedRowCells η (m - k)) + t := by
      rw [markedRowCells_span hη hj]
      change N + t - k * q = (m - k) * q + η.width + t
      rw [Nat.sub_mul]
      omega
    change γ * (a k * (μ k * markedRowCap η (m - k) t flip)) =
      PowerSeries.coeff (N + t - k * q) (H * (P k : PowerSeries PhysicalCoframeField))
    unfold P
    rw [hs, Polynomial.coe_mul, Polynomial.coe_C,
      mul_left_comm H (PowerSeries.C (γ * (a k * μ k))), PowerSeries.coeff_C_mul]
    change γ * (a k * (μ k * markedRowCap η (m - k) t flip)) =
      (γ * (a k * μ k)) * markedRowCap η (m - k) t flip
    ac_rfl
  refine ⟨γ, fun l => ?_⟩
  change G.coeff l = γ * shiftedBandCoefficient m q
    (fun k r => a k * (μ k * (R k).coeff r)) l
  rw [hQ, coeff_shiftedBandPolynomial]
  unfold shiftedBandCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : k * q ≤ l
  · simp only [ite_eq_left he, P, Polynomial.coeff_C_mul, mul_assoc]
  · simp only [ite_eq_right he, mul_zero]

private theorem coarse_orientation_connected {O : Diagram} (hO : IsConnectedSkew O) (s : Bool) :
    IsConnectedSkew (if s then rotate O else O) := by
  cases s
  · exact hO
  · exact isConnectedSkew_rotate hO

private theorem coarse_orientation_schur (O : Diagram) (s : Bool) :
    cellSchur (if s then rotate O else O) = cellSchur O := by
  cases s
  · rfl
  · exact cellSchur_rotate O

private theorem same_coframe_implies_same_profile {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (h : cellPhysicalCoframe F = cellPhysicalCoframe H) : cellProfile F = cellProfile H := by
  by_contra hne
  obtain ⟨k, _, _, _, hk, _⟩ := cell_strict_half_of_cellSchur_eq hF hH hs hne
  exact hk (congrArg (fun p : Polynomial PhysicalCoframeField => p.coeff k) h)

private theorem scaled_marked_coeff_ne {η : MarkedInner} {j ε : ℕ}
    {μ : PhysicalCoframeField} (hμ : μ ≠ 0)
    (hne : (cellPhysicalCoframe (markedRowCells η j)).coeff ε ≠
      (cellPhysicalCoframe (rotate (markedRowCells η j))).coeff ε) :
    μ * (markedRowCoframe η j false).coeff ε ≠ μ * (markedRowCoframe η j true).coeff ε := by
  intro h
  have he := mul_left_cancel₀ hμ h
  apply hne
  simpa [markedRowCoframe] using he

set_option maxHeartbeats 4000000 in
-- The two orientation subtypes and their dependent fine/coarse bands need a larger limit.
private theorem rank_of_charted_expansions (expansion : OrientedMarkedCoframeExpansion)
    {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {F O₀ : Diagram} (hbase : IsConnectedSkew O₀)
    {ι : Type u} [Fintype ι] (D O : ι → Diagram) (flip : ι → Bool)
    (hD : ∀ i, IsConnectedSkew (D i)) (hO : ∀ i, IsConnectedSkew (O i))
    (hFull : ∀ i, cellSchur F = cellSchur (D i))
    (hOwn : ∀ i, cellSchur O₀ = cellSchur (O i))
    (hSpan : span F = span O₀ * η.period.toNat + η.width)
    (hprofile : ∀ i, cellProfile (D i) =
      cellProfile (if flip i then rotate (η.compose (O i)) else η.compose (O i)))
    (hliteral : Function.Injective (cellProfile ∘ D))
    (hInd : ∀ {κ : Type u} [Fintype κ] (A : κ → Diagram),
      (∀ i, IsConnectedSkew (A i)) → (∀ i, cellSchur O₀ = cellSchur (A i)) →
      Function.Injective (cellProfile ∘ A) →
      LinearIndependent PhysicalCoframeField (fun i => cellHalfBand (span O₀) (A i))) :
    LinearIndependent PhysicalCoframeField (fun i => cellHalfBand (span F) (D i)) := by
  classical
  let m := span O₀
  let q := η.period.toNat
  let α := η.width
  let φ := markedCapFieldMap hη
  let A : ι → Diagram := fun i => if flip i then rotate (O i) else O i
  let coarse : ι → ℕ → PhysicalCoframeField :=
    fun i k => φ ((cellPhysicalCoframe (A i)).coeff k)
  let μ : ℕ → PhysicalCoframeField := fun k => markedRowHeadFactor η (m - k)
  let stream : Bool → ℕ → ℕ → PhysicalCoframeField :=
    fun s k r => μ k * (markedRowCoframe η (m - k) s).coeff r
  have hm : 0 < m := by have := SkewGluing.span_pos hbase; omega
  have hq : 0 < q := by dsimp only [q]; omega
  have hα : α < q := by
    have := hη.2.2.1.2
    have hp : (q : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    change (α : ℤ) < η.period at this
    omega
  have hμ (k : ℕ) (hk : k < m) : μ k ≠ 0 :=
    markedRowHeadFactor_ne_zero hη (by omega)
  have hconst (s : Bool) (k : ℕ) : stream s k 0 = μ k := by
    simp only [stream, markedRowCoframe, cellPhysicalCoframe_coeff_zero, mul_one]
  have hcoarse0 (i : ι) : coarse i 0 = 1 := by
    simp only [coarse, cellPhysicalCoframe_coeff_zero, map_one]
  have hK (i : ι) : span (O i) = m :=
    (span_eq_of_cellSchur_eq hbase (hO i) (hOwn i)).symm
  have hex (i : ι) : ∃ γ : PhysicalCoframeField, ∀ l : ℕ,
      (cellPhysicalCoframe (D i)).coeff l =
        γ * shiftedBandCoefficient m q (fun k r => coarse i k * stream (flip i) k r) l := by
    obtain ⟨γ, hγ⟩ := expansion η hη hf (O i) (hO i) (flip i)
    refine ⟨γ, fun l => ?_⟩
    have hread := hγ l
    rw [hK i] at hread
    unfold cellPhysicalCoframe at ⊢
    rw [hprofile i]
    exact hread
  choose γ hγ using hex
  have hγ0 (i : ι) : γ i * μ 0 = 1 := by
    have h := hγ i 0
    rwa [cellPhysicalCoframe_coeff_zero, shiftedBandCoefficient_zero hm hq,
      hcoarse0, hconst, one_mul, eq_comm] at h
  have hγne (i : ι) : γ i ≠ 0 := fun h => by simpa [h] using hγ0 i
  have hγeq (i j : ι) : γ i = γ j :=
    mul_right_cancel₀ (hμ 0 hm) ((hγ0 i).trans (hγ0 j).symm)
  have hAc (i : ι) : IsConnectedSkew (A i) := coarse_orientation_connected (hO i) _
  have hAw (i : ι) : cellSchur O₀ = cellSchur (A i) :=
    (hOwn i).trans (coarse_orientation_schur (O i) (flip i)).symm
  have hc_eq {i j : ι} (h : cellProfile (A i) = cellProfile (A j)) : coarse i = coarse j := by
    have hp : cellPhysicalCoframe (A i) = cellPhysicalCoframe (A j) := by
      unfold cellPhysicalCoframe
      rw [h]
    funext k
    change φ ((cellPhysicalCoframe (A i)).coeff k) = φ ((cellPhysicalCoframe (A j)).coeff k)
    rw [hp]
  have hD_eq {i j : ι} (h : coarse i = coarse j)
      (hs : stream (flip i) = stream (flip j)) : i = j := by
    have he : cellPhysicalCoframe (D i) = cellPhysicalCoframe (D j) := by
      apply Polynomial.ext
      intro l
      rw [hγ i, hγ j, hγeq i j, h, hs]
    exact hliteral (same_coframe_implies_same_profile (hD i) (hD j)
      ((hFull i).symm.trans (hFull j)) he)
  by_cases hself : cellProfile η.E = cellProfile (rotate η.E)
  · have same (s : Bool) (k : ℕ) (hk : k < m) : stream s k = stream false k := by
      cases s
      · rfl
      · have hlen : 0 < m - k := by omega
        have hrow : markedRowCoframe η (m - k) true = markedRowCoframe η (m - k) false :=
          markedRowCells_coframes_eq_of_selfrotating hη hlen hself
        exact congrArg (fun p : Polynomial PhysicalCoframeField => fun r => μ k * p.coeff r) hrow
    have hsi (i : ι) : ∀ l,
        shiftedBandCoefficient m q (fun k r => coarse i k * stream (flip i) k r) l =
          shiftedBandCoefficient m q (fun k r => coarse i k * stream false k r) l := by
      intro l
      unfold shiftedBandCoefficient
      exact Finset.sum_congr rfl (fun k hk => by simp only [same _ k (Finset.mem_range.mp hk)])
    have hAI : Function.Injective (cellProfile ∘ A) := by
      intro i j h
      have hc := hc_eq h
      have he : cellPhysicalCoframe (D i) = cellPhysicalCoframe (D j) := by
        apply Polynomial.ext
        intro l
        rw [hγ i, hγ j, hsi i, hsi j, hγeq i j, hc]
      exact hliteral (same_coframe_implies_same_profile (hD i) (hD j)
        ((hFull i).symm.trans (hFull j)) he)
    have hcoarse := linearIndependent_field_map φ (hInd A hAc hAw hAI)
    have hwindow (k : Fin (halfBandLength m)) :
        k.val < m ∧ k.val * q < halfBandLength (span F) := by
      have hk := k.isLt
      refine ⟨by unfold halfBandLength at hk; omega, ?_⟩
      rw [hSpan]
      exact halfBand_probe_deficit_self hq hk
    have hc₀ (k : ℕ) (hk : k < m) : stream false k 0 ≠ 0 := by
      rw [hconst]
      exact hμ k hk
    exact linearIndependent_of_single_half_band hq hwindow (stream false) hc₀
      coarse γ hγne hcoarse _ (fun i s =>
        (hγ i s).trans (congrArg (γ i * ·) (hsi i s)))
  · obtain ⟨ε, hε₀, hεinner, hDiff⟩ := markedRowCells_first_discrepancy hη hf hself
    have hε : ε < q := by change 2 * ε < q + α at hεinner; omega
    let I := {i : ι // flip i = false}
    let J := {i : ι // ¬ flip i = false}
    let e : I ⊕ J ≃ ι := Equiv.sumCompl (fun i : ι => flip i = false)
    have Iflip (i : I) : flip i.val = false := i.property
    have Jflip (i : J) : flip i.val = true := by
      cases h : flip i.val
      · exact (i.property h).elim
      · rfl
    have inj (s : Bool) (i j : ι) (hi : flip i = s) (hj : flip j = s)
        (h : cellProfile (A i) = cellProfile (A j)) : i = j :=
      hD_eq (hc_eq h) (by rw [hi, hj])
    have hI : Function.Injective (cellProfile ∘ fun i : I => A i.val) := by
      intro i j h
      exact Subtype.ext (inj false i.val j.val (Iflip i) (Iflip j) h)
    have hJ' : Function.Injective (cellProfile ∘ fun i : J => A i.val) := by
      intro i j h
      exact Subtype.ext (inj true i.val j.val (Jflip i) (Jflip j) h)
    have hIr := linearIndependent_field_map φ
      (hInd (fun i : I => A i.val) (fun i => hAc i.val) (fun i => hAw i.val) hI)
    have hJr := linearIndependent_field_map φ
      (hInd (fun i : J => A i.val) (fun i => hAc i.val) (fun i => hAw i.val) hJ')
    have hRank : LinearIndependent PhysicalCoframeField
        (fun i : I ⊕ J => cellHalfBand (span F) (D (e i))) := by
      have hwindow (k : Fin (halfBandLength m)) :
          k.val < m ∧ k.val * q + ε < halfBandLength (span F) := by
        have hk := k.isLt
        refine ⟨by unfold halfBandLength at hk; omega, ?_⟩
        rw [hSpan]
        exact (halfBand_probe_deficits hα hε₀ hεinner hk).2.2
      have hc₀ (k : ℕ) (hk : k < m) :
          stream false k 0 = stream true k 0 ∧ stream false k 0 ≠ 0 :=
        ⟨(hconst false k).trans (hconst true k).symm, (hconst false k).symm ▸ hμ k hk⟩
      have hcε (k : ℕ) (hk : k < m) : stream false k ε ≠ stream true k ε := by
        have hlen : 0 < m - k := by omega
        simpa only [stream] using scaled_marked_coeff_ne (hμ k hk) (hDiff (m - k) hlen).2
      have hleft (i : I) (s : Fin (halfBandLength (span F))) :
          cellHalfBand (span F) (D (e (.inl i))) s =
            γ i.val * shiftedBandCoefficient m q (fun k r => coarse i.val k * stream false k r) s := by
        have he : e (.inl i) = i.val := rfl
        rw [he]
        have h := hγ i.val s.val
        exact h.trans (congrArg
          (fun B : ℕ → ℕ → PhysicalCoframeField =>
            γ i.val * shiftedBandCoefficient m q (fun k r => coarse i.val k * B k r) s)
          (congrArg stream (Iflip i)))
      have hright (i : J) (s : Fin (halfBandLength (span F))) :
          cellHalfBand (span F) (D (e (.inr i))) s =
            γ i.val * shiftedBandCoefficient m q (fun k r => coarse i.val k * stream true k r) s := by
        have he : e (.inr i) = i.val := rfl
        rw [he]
        have h := hγ i.val s.val
        exact h.trans (congrArg
          (fun B : ℕ → ℕ → PhysicalCoframeField =>
            γ i.val * shiftedBandCoefficient m q (fun k r => coarse i.val k * B k r) s)
          (congrArg stream (Jflip i)))
      exact linearIndependent_of_interlaced_half_bands hε hwindow (stream false) (stream true)
        hc₀ hcε (fun i : I => coarse i.val) (fun i : J => coarse i.val) (fun i => γ i.val)
        (fun i => γ i.val) (fun i => hγne i.val) (fun i => hγne i.val) hIr hJr _ hleft hright
    simpa only [Equiv.apply_symm_apply, Function.comp_def] using hRank.comp e.symm e.symm.injective

/-- The actual lower class rank follows once the complete oriented normalized caps have
been proved for legal marks. The induction never changes the original area ceiling. -/
theorem cellHalfBand_rank_of_oriented_expansion {n : ℕ} (hJ : JointPackage n)
    (expansion : OrientedMarkedCoframeExpansion) {F : Diagram} (hF : IsConnectedSkew F)
    (hn : F.card < n + 1) {ι : Type u} [Fintype ι] (D : ι → Diagram)
    (hD : ∀ i, IsConnectedSkew (D i)) (hFull : ∀ i, cellSchur F = cellSchur (D i))
    (hliteral : Function.Injective (cellProfile ∘ D)) :
    LinearIndependent PhysicalCoframeField (fun i => cellHalfBand (span F) (D i)) := by
  classical
  suffices h : ∀ a : ℕ, ∀ G : Diagram, IsConnectedSkew G → G.card = a → a < n + 1 →
    ∀ {κ : Type u} [Fintype κ] (B : κ → Diagram),
      (∀ i, IsConnectedSkew (B i)) → (∀ i, cellSchur G = cellSchur (B i)) →
      Function.Injective (cellProfile ∘ B) →
      LinearIndependent PhysicalCoframeField (fun i => cellHalfBand (span G) (B i)) by
    exact h F.card F hF rfl hn D hD hFull hliteral
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro G hG hGa hb κ _ B hB hFULL hLit
    have hsmall : G.card < n + 1 := hGa ▸ hb
    by_cases hroot : HasProperChart G
    · obtain ⟨χ, hχ, hCharts⟩ := exists_halfBand_common_fiber_charts hJ hG hsmall hroot
      let η := χ.ω
      have hη : η.IsLegal := hχ.1.2.2.2
      have hf : 2 ≤ η.period := by
        have ht := hχ.1.two_le_period
        have hp : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
        change 2 ≤ η.period.toNat at ht
        omega
      have hg : ∃ v, G = translate v χ.parent := hχ.2.1
      have hArea : χ.D.card < a := by
        obtain ⟨v, hv⟩ := hg
        have hh := (halfBand_proper_factor_areas hχ.1).1
        rw [hv, card_translate] at hGa
        exact hGa ▸ hh
      have hSpan : span G = span χ.D * η.period.toNat + η.width := by
        obtain ⟨v, hv⟩ := hg
        rw [hv, span_translate]
        exact span_compose_nat hη hχ.1.1
      have hActual (i : κ) : ∃ O : Diagram, ∃ flip : Bool,
          IsConnectedSkew O ∧ cellSchur χ.D = cellSchur O ∧
            cellProfile (B i) = cellProfile (if flip then rotate (η.compose O) else η.compose O) := by
        obtain ⟨ψ, hψ, ⟨v, hv⟩, hm, hw⟩ := hCharts (B i) (hB i) (hFULL i)
        rcases hm with e | e
        · refine ⟨ψ.D, false, hψ.1, hw.symm, ?_⟩
          change B i = translate v (ψ.ω.compose ψ.D) at hv
          rw [e] at hv
          rw [hv, cellProfile_translate (hη.isConnectedSkew_compose hψ.1)]
          rfl
        · have hR := isConnectedSkew_rotate hψ.1
          refine ⟨rotate ψ.D, true, hR, hw.symm.trans (cellSchur_rotate _).symm, ?_⟩
          change B i = translate v (ψ.ω.compose ψ.D) at hv
          have hr : rotate (rotate ψ.D) = ψ.D := rotate_rotate
          rw [e, ← hr, MarkedInner.rotate_compose hR.2.1 η] at hv
          rw [hv, cellProfile_translate (isConnectedSkew_rotate (hη.isConnectedSkew_compose hR))]
          rfl
      choose O flip hO hOwn hprofile using hActual
      exact rank_of_charted_expansions expansion hη hf hχ.1.1 B O flip hB hO hFULL hOwn
        hSpan hprofile hLit (fun A hc hw hi =>
          ih _ hArea χ.D hχ.1.1 rfl (hArea.trans hb) A hc hw hi)
    · exact cellHalfBand_linearIndependent_of_chartless_class hJ hG hsmall hroot B hB hFULL hLit

/-- A paid sum band recovers the literal multiplicities of the actual lower class. -/
theorem halfBand_multiset_eq_of_oriented_expansion {n : ℕ} (hJ : JointPackage n)
    (expansion : OrientedMarkedCoframeExpansion) {F : Diagram} (hF : IsConnectedSkew F)
    (hn : F.card < n + 1) {ι : Type u} [Fintype ι] [DecidableEq ι] (D : ι → Diagram)
    (hD : ∀ i, IsConnectedSkew (D i)) (hFull : ∀ i, cellSchur F = cellSchur (D i))
    (hliteral : Function.Injective (cellProfile ∘ D)) {a b : Multiset ι}
    (hpaid : ∀ k : Fin (halfBandLength (span F)),
      (a.map (fun i => cellHalfBand (span F) (D i) k)).sum =
        (b.map (fun i => cellHalfBand (span F) (D i) k)).sum) :
    a = b :=
  halfBand_multiset_eq_of_linearIndependent D
    (cellHalfBand_rank_of_oriented_expansion hJ expansion hF hn D hD hFull hliteral) hpaid

/-- The ordered tensor consumer combines separately paid half-band variables. It supplies
no physical observation identifying those variables with positions on an original. -/
theorem cellHalfBand_ordered_products_of_oriented_expansion {n m : ℕ}
    (hJ : JointPackage n) (expansion : OrientedMarkedCoframeExpansion)
    {ι : Fin m → Type u} [∀ i, Fintype (ι i)] (F : Fin m → Diagram)
    (D : (i : Fin m) → ι i → Diagram) (hF : ∀ i, IsConnectedSkew (F i))
    (hn : ∀ i, (F i).card < n + 1) (hD : ∀ i j, IsConnectedSkew (D i j))
    (hFull : ∀ i j, cellSchur (F i) = cellSchur (D i j))
    (hlit : ∀ i, Function.Injective (cellProfile ∘ D i)) :
    LinearIndependent PhysicalCoframeField
      (fun d : (∀ i, ι i) => fun k : (∀ i, Fin (halfBandLength (span (F i)))) =>
        ∏ i, cellHalfBand (span (F i)) (D i (d i)) (k i)) :=
  linearIndependent_ordered_coefficient_products (I := ι)
    (A := fun i => Fin (halfBandLength (span (F i))))
    (fun i j => cellHalfBand (span (F i)) (D i j))
    (fun i => cellHalfBand_rank_of_oriented_expansion hJ expansion (hF i) (hn i)
      (D i) (hD i) (hFull i) (hlit i))

end SkewAreaInduction
