/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.SingleAnchorRestorationUpper
import SkewRestorationBash.TerminalMeasurement

/-!
# High cap observations at the terminal window

The high product observation in `a20local:inclusive` is obtained from the
matched actual bordered responses, after one specialization at the actual
connected anchor. Separately, the ordered and crossed terminal symbols reduce
to the same native-modified weak-square comparison. The passage from the
physical coefficient products to those native symbols still uses actual cuts
at the two ends of the terminal window.
-/

open scoped Matrix

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewAreaInduction

section HighCaps

variable {Y : Diagram} {hY : IsConnectedSkew Y}
variable (c : SelectedCoordinate Y hY)

private abbrev lowerExterior {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) : ℤ :=
  P.zeta (interiorBlockLast P b.val.val).castSucc

private abbrev upperExterior {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) : ℤ := P.xi 0 - P.xi b.val.val.succ

private theorem selected_enumeration_eq {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hc : originalSelectedCount (hD := hY) P = 1)
    (i : Fin (originalSelectedCount (hD := hY) P)) :
    originalSelectedEnumeration (hD := hY) P i = b := by
  obtain ⟨j, hj⟩ := (originalSelectedEnumeration (hD := hY) P).surjective b
  have he : j = i := by
    apply Fin.ext
    have hi := i.isLt
    have hj' := j.isLt
    omega
  exact he ▸ hj

private theorem actual_cap_tops {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hc : originalSelectedCount (hD := hY) P = 1) :
    originalHessenbergDistance (hD := hY) P 0 0 = upperExterior P b + (c.top : ℤ) ∧
      originalHessenbergDistance (hD := hY) P (Fin.last _) (Fin.last _) =
        lowerExterior P b + (c.top : ℤ) := by
  have ht := c.originalSelected_endpoint_distance P b
  constructor
  · rw [originalHessenbergDistance_first P (by omega), selected_enumeration_eq P b hc]
    unfold originalFirstCapDistance upperExterior
    omega
  · rw [originalHessenbergDistance_last P (by omega), selected_enumeration_eq P b hc]
    unfold originalLastCapDistance lowerExterior
    rw [P.zeta_last]
    omega

/-- The two actual exterior polynomials and the two actual proper-core factors.
The right lift is outgoing in the original frame; the left lift is incoming at
its true upper cut. Neither is a native cap substituted into the mate. -/
structure ActualTerminalCapProducts {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) where
  lowerLift : Polynomial c.RegularRing
  upperLift : Polynomial c.RegularRing
  lowerResidue : ∀ k : ℕ, (k : ℤ) < lowerExterior P b →
    (lowerLift.map c.regularResidue).coeff k =
      (c.originalResidueRightEndpointPolynomial P (some b) none).coeff k
  upperResidue : ∀ k : ℕ, (k : ℤ) < upperExterior P b →
    (upperLift.map c.regularResidue).coeff k =
      (c.originalResidueLeftEndpointPolynomial P none (some b)).coeff k
  lowerPhysical : ∀ k : ℕ, (k : ℤ) < lowerExterior P b →
    (lowerLift.map c.regularEmbedding).coeff k = (cellPhysicalCoframe P.cells).coeff k
  upperPhysical : ∀ k : ℕ, (k : ℤ) < upperExterior P b →
    (upperLift.map c.regularEmbedding).coeff k =
      (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff k

namespace ActualTerminalCapProducts

variable {c} {n : ℕ} {P : Profile n} {b : OriginalSelectedBlocks (hD := hY) P}

/-- The product observed by the true lower bordered cap. -/
noncomputable def lower (A : ActualTerminalCapProducts c P b) : Polynomial (OtherField c.top) :=
  let T := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
  c.selectedCoreLeftPolynomial T (originalSelectedProfile_schur P b).symm *
    A.lowerLift.map c.regularResidue

/-- The product observed by the true upper bordered cap. -/
noncomputable def upper (A : ActualTerminalCapProducts c P b) : Polynomial (OtherField c.top) :=
  let T := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
  A.upperLift.map c.regularResidue *
    c.selectedCoreRightPolynomial T (originalSelectedProfile_schur P b).symm

/-- Both physical exterior lifts are available without a cutoff on their lengths. -/
theorem exists_actual (hc : originalSelectedCount (hD := hY) P = 1) :
    Nonempty (ActualTerminalCapProducts c P b) := by
  obtain ⟨R, hRr, hRp, _⟩ := lower_cap_exterior_regular_lift c P b hc
  obtain ⟨L, hLr, hLp, _⟩ := upper_cap_exterior_regular_lift c P b hc
  exact ⟨⟨R, L, hRr, hLr,
    fun k hk => by rw [cellPhysicalCoframe_profile]; exact hRp k hk,
    fun k hk => by rw [cellPhysicalCoframe_profile_rotate]; exact hLp k hk⟩⟩

/-- A genuinely protected raw reads the product at one lower cap coefficient. -/
theorem lower_coeff (A : ActualTerminalCapProducts c P b)
    (hc : originalSelectedCount (hD := hY) P = 1) {j : ℕ+} (hj : c.top < j)
    {k : ℕ} (hk : k ≤ (c.top : ℕ)) (hband : (k : ℤ) < lowerExterior P b)
    (hpos : (j : ℤ) = lowerExterior P b + (c.top : ℤ) - k) :
    A.lower.coeff k = residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
      (c.regularResidue (c.originalHessenbergResponse P (Fin.last _) (Fin.last _))) :=
  (one_anchor_lower_cap_gradient c P b hc A.lowerLift A.lowerResidue hj hband hk hpos).symm

/-- A genuinely protected raw reads the product at one upper cap coefficient. -/
theorem upper_coeff (A : ActualTerminalCapProducts c P b)
    (hc : originalSelectedCount (hD := hY) P = 1) {j : ℕ+} (hj : c.top < j)
    {k : ℕ} (hk : k ≤ (c.top : ℕ)) (hband : (k : ℤ) < upperExterior P b)
    (hpos : (j : ℤ) = upperExterior P b + (c.top : ℤ) - k) :
    A.upper.coeff k = residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
      (c.regularResidue (c.originalHessenbergResponse P 0 0)) :=
  (one_anchor_upper_cap_gradient c P b hc A.upperLift A.upperResidue hj hband hk hpos).symm

end ActualTerminalCapProducts

/-- `a20local:inclusive`, at the normalized original profiles. The original whole
pairs the actual bordered caps, with their physical tops, in one common order.
Differentiating at the same protected raw gives the entire coefficient band,
including the actual terminal degree `c.top`. No literal anchor identity is used. -/
theorem original_terminal_cap_products {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hPmax : ∀ A ∈ edgeComponents (diagramInterior P.cells), span A ≤ (c.top : ℕ))
    (hQmax : ∀ A ∈ edgeComponents (diagramInterior Q.cells), span A ≤ (c.top : ℕ))
    (hwhole : P.schur = Q.schur)
    (hlP : (c.top : ℤ) < lowerExterior P b) (huP : (c.top : ℤ) < upperExterior P b)
    (hlQ : (c.top : ℤ) < lowerExterior Q d) (huQ : (c.top : ℤ) < upperExterior Q d) :
    ∃ A : ActualTerminalCapProducts c P b, ∃ B : ActualTerminalCapProducts c Q d,
      ((∀ k ≤ (c.top : ℕ), A.lower.coeff k = B.lower.coeff k) ∧
        (∀ k ≤ (c.top : ℕ), A.upper.coeff k = B.upper.coeff k)) ∨
      ((∀ k ≤ (c.top : ℕ), A.lower.coeff k = B.upper.coeff k) ∧
        (∀ k ≤ (c.top : ℕ), A.upper.coeff k = B.lower.coeff k)) := by
  obtain ⟨A⟩ := ActualTerminalCapProducts.exists_actual (c := c) (b := b) hP
  obtain ⟨B⟩ := ActualTerminalCapProducts.exists_actual (c := c) (b := d) hQ
  -- The next two protected indices are used only with `k ≤ c.top`.
  have hleft (k : ℕ) (hk : k ≤ (c.top : ℕ)) :
      ∃ j : ℕ+, c.top < j ∧ (j : ℤ) = lowerExterior P b + (c.top : ℤ) - k := by
    refine ⟨⟨(lowerExterior P b + (c.top : ℤ) - k).toNat, by omega⟩, ?_, ?_⟩
    · change (c.top : ℕ) < (lowerExterior P b + (c.top : ℤ) - k).toNat
      omega
    · change ((lowerExterior P b + (c.top : ℤ) - k).toNat : ℤ) = _
      omega
  have hright (k : ℕ) (hk : k ≤ (c.top : ℕ)) :
      ∃ j : ℕ+, c.top < j ∧ (j : ℤ) = upperExterior P b + (c.top : ℤ) - k := by
    refine ⟨⟨(upperExterior P b + (c.top : ℤ) - k).toNat, by omega⟩, ?_, ?_⟩
    · change (c.top : ℕ) < (upperExterior P b + (c.top : ℤ) - k).toNat
      omega
    · change ((upperExterior P b + (c.top : ℤ) - k).toNat : ℤ) = _
      omega
  have hPT := actual_cap_tops c P b hP
  have hQT := actual_cap_tops c Q d hQ
  refine ⟨A, B, ?_⟩
  rcases one_anchor_cap_residue_pair c P Q hP hQ hPmax hQmax hwhole with h | h
  · have hlau := congrArg Prod.fst h.2
    have huau := congrArg Prod.fst h.1
    change originalHessenbergDistance (hD := hY) P (Fin.last _) (Fin.last _) =
      originalHessenbergDistance (hD := hY) Q (Fin.last _) (Fin.last _) at hlau
    change originalHessenbergDistance (hD := hY) P 0 0 =
      originalHessenbergDistance (hD := hY) Q 0 0 at huau
    rw [hPT.2, hQT.2] at hlau
    rw [hPT.1, hQT.1] at huau
    left
    constructor
    · intro k hk
      obtain ⟨j, hj, hjp⟩ := hleft k hk
      have he := congrArg Prod.snd h.2
      change c.regularResidue (c.originalHessenbergResponse P (Fin.last _) (Fin.last _)) =
        c.regularResidue (c.originalHessenbergResponse Q (Fin.last _) (Fin.last _)) at he
      rw [A.lower_coeff hP hj hk (by omega) hjp,
        B.lower_coeff hQ hj hk (by omega) (by omega)]
      exact congrArg (fun z : OtherField c.top => residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ z) he
    · intro k hk
      obtain ⟨j, hj, hjp⟩ := hright k hk
      have he := congrArg Prod.snd h.1
      change c.regularResidue (c.originalHessenbergResponse P 0 0) =
        c.regularResidue (c.originalHessenbergResponse Q 0 0) at he
      rw [A.upper_coeff hP hj hk (by omega) hjp,
        B.upper_coeff hQ hj hk (by omega) (by omega)]
      exact congrArg (fun z : OtherField c.top => residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ z) he
  · have hlau := congrArg Prod.fst h.2
    have huau := congrArg Prod.fst h.1
    change originalHessenbergDistance (hD := hY) P (Fin.last _) (Fin.last _) =
      originalHessenbergDistance (hD := hY) Q 0 0 at hlau
    change originalHessenbergDistance (hD := hY) P 0 0 =
      originalHessenbergDistance (hD := hY) Q (Fin.last _) (Fin.last _) at huau
    rw [hPT.2, hQT.1] at hlau
    rw [hPT.1, hQT.2] at huau
    right
    constructor
    · intro k hk
      obtain ⟨j, hj, hjp⟩ := hleft k hk
      have he := congrArg Prod.snd h.2
      change c.regularResidue (c.originalHessenbergResponse P (Fin.last _) (Fin.last _)) =
        c.regularResidue (c.originalHessenbergResponse Q 0 0) at he
      rw [A.lower_coeff hP hj hk (by omega) hjp,
        B.upper_coeff hQ hj hk (by omega) (by omega)]
      exact congrArg (fun z : OtherField c.top => residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ z) he
    · intro k hk
      obtain ⟨j, hj, hjp⟩ := hright k hk
      have he := congrArg Prod.snd h.1
      change c.regularResidue (c.originalHessenbergResponse P 0 0) =
        c.regularResidue (c.originalHessenbergResponse Q (Fin.last _) (Fin.last _)) at he
      rw [A.upper_coeff hP hj hk (by omega) hjp,
        B.lower_coeff hQ hj hk (by omega) (by omega)]
      exact congrArg (fun z : OtherField c.top => residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ z) he

/-- Equal residues of genuinely regular fractions mean divisibility by the actual
connected anchor prime in that same local ring. In particular no pole of an
unselected regular block is discarded in interpreting the cap congruence. -/
theorem actual_prime_dvd_of_residue_eq (x y : c.RegularRing)
    (h : c.regularResidue x = c.regularResidue y) :
    algebraMap Lambda c.RegularRing (cellSchur Y hY.1) ∣ x - y := by
  have hz : c.regularResidue (x - y) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨⟨u, v⟩, huv⟩ :=
    IsLocalization.mk'_surjective c.selectedIdeal.primeCompl (x - y)
  change IsLocalization.mk' c.RegularRing u v = x - y at huv
  rw [← huv] at hz ⊢
  obtain ⟨z, hz⟩ := (c.regularResidue_fraction_eq_zero_iff u v).mp hz
  refine ⟨IsLocalization.mk' c.RegularRing z v, c.regularEmbedding_injective ?_⟩
  rw [c.regularEmbedding_fraction, map_mul, c.regularEmbedding_polynomial,
    c.regularEmbedding_fraction, hz, map_mul]
  simp only [div_eq_mul_inv, mul_assoc]

namespace ActualTerminalCapProducts

variable {c} {n : ℕ} {P : Profile n} {b : OriginalSelectedBlocks (hD := hY) P}

/-- The selected core factors lift in the very same original local ring.
The resulting lower and upper products are the actual exterior times the
actual opposite anchor through its inclusive terminal degree. -/
theorem lift_products (A : ActualTerminalCapProducts c P b)
    (hl : (c.top : ℤ) < lowerExterior P b) (hu : (c.top : ℤ) < upperExterior P b) :
    let T := interiorBlockProfile P b.val.val
      (originalBlockSelected_nonempty P b.val b.property)
    ∃ L U : Polynomial c.RegularRing,
      L.map c.regularResidue = A.lower ∧ U.map c.regularResidue = A.upper ∧
      (∀ k ≤ (c.top : ℕ), (L.map c.regularEmbedding).coeff k =
        (cellPhysicalCoframe (SkewGluing.rotate T.cells) *
          cellPhysicalCoframe P.cells).coeff k) ∧
      (∀ k ≤ (c.top : ℕ), (U.map c.regularEmbedding).coeff k =
        (cellPhysicalCoframe (SkewGluing.rotate P.cells) *
          cellPhysicalCoframe T.cells).coeff k) := by
  intro T
  have hT : cellSchur Y hY.1 = T.schur := (originalSelectedProfile_schur P b).symm
  obtain ⟨L, R, hLp, hRp, hLr, hRr⟩ := selected_core_physical_lifts c T hT
  refine ⟨L * A.lowerLift, A.upperLift * R, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.map_mul, hLr]
    rfl
  · rw [Polynomial.map_mul, hRr]
    rfl
  · intro k hk
    rw [Polynomial.map_mul, hLp, Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    rw [A.lowerPhysical i.2 (by omega)]
  · intro k hk
    rw [Polynomial.map_mul, hRp, Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    rw [A.upperPhysical i.1 (by omega)]

end ActualTerminalCapProducts

/-- The inclusive high comparison is literally a congruence in the actual local
ring. The four product polynomials can each be read in the original field using
`ActualTerminalCapProducts.lift_products`; the congruence holds at every
coefficient through the real terminal one. -/
theorem original_terminal_cap_congruence {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hPmax : ∀ A ∈ edgeComponents (diagramInterior P.cells), span A ≤ (c.top : ℕ))
    (hQmax : ∀ A ∈ edgeComponents (diagramInterior Q.cells), span A ≤ (c.top : ℕ))
    (hwhole : P.schur = Q.schur)
    (hlP : (c.top : ℤ) < lowerExterior P b) (huP : (c.top : ℤ) < upperExterior P b)
    (hlQ : (c.top : ℤ) < lowerExterior Q d) (huQ : (c.top : ℤ) < upperExterior Q d) :
    let TP := interiorBlockProfile P b.val.val
      (originalBlockSelected_nonempty P b.val b.property)
    let TQ := interiorBlockProfile Q d.val.val
      (originalBlockSelected_nonempty Q d.val d.property)
    let f := algebraMap Lambda c.RegularRing (cellSchur Y hY.1)
    ∃ PL PU QL QU : Polynomial c.RegularRing,
      (∀ k ≤ (c.top : ℕ),
        (PL.map c.regularEmbedding).coeff k =
          (cellPhysicalCoframe (SkewGluing.rotate TP.cells) *
            cellPhysicalCoframe P.cells).coeff k ∧
        (PU.map c.regularEmbedding).coeff k =
          (cellPhysicalCoframe (SkewGluing.rotate P.cells) *
            cellPhysicalCoframe TP.cells).coeff k ∧
        (QL.map c.regularEmbedding).coeff k =
          (cellPhysicalCoframe (SkewGluing.rotate TQ.cells) *
            cellPhysicalCoframe Q.cells).coeff k ∧
        (QU.map c.regularEmbedding).coeff k =
          (cellPhysicalCoframe (SkewGluing.rotate Q.cells) *
            cellPhysicalCoframe TQ.cells).coeff k) ∧
      ((∀ k ≤ (c.top : ℕ), f ∣ PL.coeff k - QL.coeff k) ∧
        (∀ k ≤ (c.top : ℕ), f ∣ PU.coeff k - QU.coeff k) ∨
       (∀ k ≤ (c.top : ℕ), f ∣ PL.coeff k - QU.coeff k) ∧
        (∀ k ≤ (c.top : ℕ), f ∣ PU.coeff k - QL.coeff k)) := by
  dsimp only
  obtain ⟨A, B, hmatch⟩ :=
    original_terminal_cap_products c P Q b d hP hQ hPmax hQmax hwhole hlP huP hlQ huQ
  obtain ⟨PL, PU, hPL, hPU, hPLphys, hPUphys⟩ := A.lift_products hlP huP
  obtain ⟨QL, QU, hQL, hQU, hQLphys, hQUphys⟩ := B.lift_products hlQ huQ
  refine ⟨PL, PU, QL, QU, fun k hk => ⟨hPLphys k hk, hPUphys k hk, hQLphys k hk, hQUphys k hk⟩,
    ?_⟩
  have hdiv {L U : Polynomial c.RegularRing} {k : ℕ}
      (h : (L.map c.regularResidue).coeff k = (U.map c.regularResidue).coeff k) :
      algebraMap Lambda c.RegularRing (cellSchur Y hY.1) ∣ L.coeff k - U.coeff k := by
    apply actual_prime_dvd_of_residue_eq c
    simpa only [Polynomial.coeff_map] using h
  rcases hmatch with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · exact Or.inl ⟨fun k hk => hdiv (by rw [hPL, hQL]; exact hl k hk),
      fun k hk => hdiv (by rw [hPU, hQU]; exact hu k hk)⟩
  · exact Or.inr ⟨fun k hk => hdiv (by rw [hPL, hQU]; exact hl k hk),
      fun k hk => hdiv (by rw [hPU, hQL]; exact hu k hk)⟩

/-- From actual connected originals, normalization for the high observation is
only a choice of profiles and their genuine selected blocks. This consumes the
whole equality of `F,H`, not a same-whole assertion about a cap numerator. -/
theorem actual_original_terminal_frames {F H A : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hs : cellSchur F hF.1 = cellSchur H hH.1)
    (hA : A ∈ edgeComponents (diagramInterior F))
    (hB : Y ∈ edgeComponents (diagramInterior H))
    (hAf : cellSchur Y hY.1 = cellSchur A (isSkew_component hF.1.interior hA))
    (hlowF : ∀ C ∈ edgeComponents (diagramInterior F), C ≠ A → span C < (c.top : ℕ))
    (hlowH : ∀ C ∈ edgeComponents (diagramInterior H), C ≠ Y → span C < (c.top : ℕ))
    (hlF : (c.top : ℤ) < minContent A - minContent F)
    (huF : (c.top : ℤ) < (span F : ℤ) - (minContent A - minContent F) - (c.top : ℤ))
    (hlH : (c.top : ℤ) < minContent Y - minContent H)
    (huH : (c.top : ℤ) < (span H : ℤ) - (minContent Y - minContent H) - (c.top : ℤ)) :
    ∃ (n m : ℕ) (P : Profile n) (Q : Profile m)
      (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q),
      (∃ u, F = translate u P.cells) ∧ (∃ v, H = translate v Q.cells) ∧
      lowerExterior P b = minContent A - minContent F ∧
      upperExterior P b = (span F : ℤ) - (minContent A - minContent F) - (c.top : ℤ) ∧
      lowerExterior Q d = minContent Y - minContent H ∧
      upperExterior Q d = (span H : ℤ) - (minContent Y - minContent H) - (c.top : ℤ) ∧
      ∃ LP : ActualTerminalCapProducts c P b, ∃ LQ : ActualTerminalCapProducts c Q d,
        ((∀ k ≤ (c.top : ℕ), LP.lower.coeff k = LQ.lower.coeff k) ∧
          (∀ k ≤ (c.top : ℕ), LP.upper.coeff k = LQ.upper.coeff k)) ∨
        ((∀ k ≤ (c.top : ℕ), LP.lower.coeff k = LQ.upper.coeff k) ∧
          (∀ k ≤ (c.top : ℕ), LP.upper.coeff k = LQ.lower.coeff k)) := by
  obtain ⟨n, P, b, u, _, hFP, _, hP, hPmax, hlP, huP⟩ :=
    normalized_single_anchor_frame hF c hA hAf hlowF
  obtain ⟨m, Q, d, v, _, hHQ, _, hQ, hQmax, hlQ, huQ⟩ :=
    normalized_single_anchor_frame hH c hB rfl hlowH
  have hwhole := (cellSchur_eq_profile hF P u hFP).symm.trans
    (hs.trans (cellSchur_eq_profile hH Q v hHQ))
  exact ⟨n, m, P, Q, b, d, ⟨u, hFP⟩, ⟨v, hHQ⟩, hlP, huP, hlQ, huQ,
    original_terminal_cap_products c P Q b d hP hQ hPmax hQmax hwhole
      (by simpa only [lowerExterior, hlP] using hlF)
      (by simpa only [upperExterior, huP] using huF)
      (by simpa only [lowerExterior, hlQ] using hlH)
      (by simpa only [upperExterior, huQ] using huH)⟩

end HighCaps

section Symbols

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Ordered native symbol: at the real terminal window the opposite anchor
contribution cancels, leaving the native rank-one row carried by the true
initial multiplier. -/
theorem ordered_terminal_cap_symbol (G C₀ A T N : Matrix ι ι K) (u r : ι → K)
    (hN : N = T + Matrix.vecMulVec u r) :
    C₀ * (A - N) * G =
      C₀ * (A - T) * G + Matrix.vecMulVec (-(C₀ *ᵥ u)) (r ᵥ* G) := by
  rw [hN]
  have he : A - (T + Matrix.vecMulVec u r) = (A - T) - Matrix.vecMulVec u r := by abel
  rw [he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    Pi.neg_apply, neg_mul, sub_eq_add_neg]

/-- Crossed native symbol: the opposite native terminal correction still has the
same row `ρ`. Both own multipliers are retained in the full selected symbol. -/
theorem crossed_terminal_cap_symbol (G C₀ A T T' N' : Matrix ι ι K)
    (u r ρ : ι → K) (hN : N' = T' + Matrix.vecMulVec u r)
    (hρ : r ᵥ* C₀ = ρ) :
    C₀ * A * G + G * T' * C₀ - G * N' * C₀ - C₀ * T * G =
      C₀ * (A - T) * G + Matrix.vecMulVec (-(G *ᵥ u)) ρ := by
  rw [hN, Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    hρ, Matrix.mul_sub, Matrix.sub_mul]
  have he : Matrix.vecMulVec (-(G *ᵥ u)) ρ = -(Matrix.vecMulVec (G *ᵥ u) ρ) := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.neg_apply, neg_mul, Matrix.neg_apply]
  rw [he]
  abel

/-- Once the inclusive cap congruence is expressed in the actual selected raws,
either ordered symbol or crossed symbol gives the same terminal-kernel test.
The affine constants may differ, and neither preceding forest is identified
with the other. -/
theorem terminal_hyperplane_of_cap_order [DecidableEq ι]
    (G C₀ : (Matrix ι ι K)ˣ) (A T T' N N' : Matrix ι ι K)
    (u u' r r' d : ι → K) (last : ι) (a : K)
    (hN : N = T + Matrix.vecMulVec u r) (hN' : N' = T' + Matrix.vecMulVec u' r')
    (hρ : r' ᵥ* (↑C₀ : Matrix ι ι K) = r ᵥ* (↑G : Matrix ι ι K))
    (hunit : (r ᵥ* (↑G : Matrix ι ι K)) last = 1)
    (h : let ρ := r ᵥ* (↑G : Matrix ι ι K)
         let f := MvPolynomial.C a + terminalLinearForm ρ
         (∀ i, f ∣ MvPolynomial.C (d i) +
           terminalLinearForm (((↑C₀ : Matrix ι ι K) * (A - N) * (↑G : Matrix ι ι K)).row i)) ∨
         (∀ i, f ∣ MvPolynomial.C (d i) + terminalLinearForm
           (((↑C₀ : Matrix ι ι K) * A * (↑G : Matrix ι ι K) +
               (↑G : Matrix ι ι K) * T' * (↑C₀ : Matrix ι ι K) -
               (↑G : Matrix ι ι K) * N' * (↑C₀ : Matrix ι ι K) -
               (↑C₀ : Matrix ι ι K) * T * (↑G : Matrix ι ι K)).row i))) :
    ∀ v : ι → K, r ⬝ᵥ v = 0 → A *ᵥ v = T *ᵥ v := by
  dsimp only at h
  rcases h with ho | hc
  · refine terminal_hyperplane_of_matched_cap_symbol G C₀ T A r
      (-((↑C₀ : Matrix ι ι K) *ᵥ u)) d last a hunit ?_
    dsimp only
    simpa only [ordered_terminal_cap_symbol _ _ A T N u r hN] using ho
  · refine terminal_hyperplane_of_matched_cap_symbol G C₀ T A r
      (-((↑G : Matrix ι ι K) *ᵥ u')) d last a hunit ?_
    dsimp only
    simpa only [crossed_terminal_cap_symbol _ _ A T T' N' u' r' _ hN' hρ] using hc

/-- At the actual grid `t*p`, the terminal band `t*p+[0,w]` sees no product
of two selected responses. This uses `w<p` and a genuine positive grid. -/
theorem terminal_grid_product_affine {R : Type*} [CommRing R]
    (g c L U : PowerSeries R) {p t w i : ℕ} (ht : 0 < t) (hw : w < p) (hi : i ≤ w) :
    PowerSeries.coeff (t * p + i)
        ((g + PowerSeries.X ^ (t * p) * L) * (c + PowerSeries.X ^ (t * p) * U)) =
      PowerSeries.coeff (t * p + i) (g * c) + PowerSeries.coeff i (L * c) +
        PowerSeries.coeff i (g * U) := by
  have hp : p ≤ t * p := by
    have h : 1 * p ≤ t * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt ht)
    simpa only [one_mul] using h
  exact terminal_product_no_quadratic g c L U (hi.trans_lt (hw.trans_le hp))

end Symbols

end SkewRestorationBash
