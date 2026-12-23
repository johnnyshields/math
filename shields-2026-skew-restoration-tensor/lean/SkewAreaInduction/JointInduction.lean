-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/JointInduction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/JointInduction.lean (dependency closure of the cell admission)
import SkewGluing.MainTheorems
import SkewGluing.OlsonHarris.Plan.MarkFacts.Positivity

/-!
# The joint package and the area-induction step

Formalizes `shields-2026-skew-area-induction.tex`, «The joint induction» and «The area step and
the main theorem» (`sec:joint-induction`, `sec:assembly`, `def:joint-package`,
`prop:joint-equivalences` (first equivalence),
`thm:conditional-area-step`, `cor:conditional-global-necessity`), over the objects of
`SkewGluing`.

* `card_eq_of_cellSchur_eq`: area is constant on a connected Schur class.
* `TerminalRigidityLE`, `KeyInvarianceLE`, `RestoreLE`, `ExistsLE`, `JointPackage`: the
  area-bounded statements `TR_{≤n}`, `K_{≤n}`, `Restore_{≤n}` (program R1, rootedness transfer),
  `Exists_{≤n}` (program R2, root existence) and `J(n)` of `def:joint-package`; the
  `…At` versions are the same statements at exact area `n`.
* `terminalRigidityLE_iff`, `terminalRigidityAt_iff`: `TR ↔ Restore ∧ Exists`.
* `jointPackage_zero`, `jointPackage_succ`: the base and the final assembly of the area step.
* `forall_jointPackage_iff`: `J(n)` at every `n` is exactly the gluing statement
  `TerminalRigidityAndKeyInvariance`.
* `AreaStep`, `terminalRigidityAndKeyInvariance_of_areaSteps`,
  `terminalRigidityAndKeyInvariance_of_base_of_areaSteps`, `commonPresentations_of_areaSteps`:
  `cor:conditional-global-necessity` in area-induction form.  The area-step obligations are
  `Prop`s and are not proved here.

Sorry-free.
-/

namespace SkewAreaInduction

open SkewGluing

/-! ### Area on a Schur class -/

/-- The skew Schur function of a connected skew diagram is nonzero. -/
theorem cellSchur_ne_zero_of_isConnectedSkew {F : Diagram} (hF : IsConnectedSkew F) :
    cellSchur F ≠ 0 :=
  Plan.MarkFacts.cellSchur_ne_zero hF.1

/-- Area is constant on a connected Schur class: `s_F` is nonzero and homogeneous of degree
`|F|`. -/
theorem card_eq_of_cellSchur_eq {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (h : cellSchur F = cellSchur G) : F.card = G.card :=
  (isWeightedHomogeneous_cellSchur hF.1).inj_right (cellSchur_ne_zero_of_isConnectedSkew hF)
    (h ▸ isWeightedHomogeneous_cellSchur hG.1)

/-! ### Rotation mates and rootedness -/

theorem hasProperChart_rotate_iff {F : Diagram} :
    HasProperChart (rotate F) ↔ HasProperChart F := by
  refine ⟨fun h => ?_, HasProperChart.rotate⟩
  simpa only [rotate_rotate] using h.rotate

/-- Rotation mates are rooted together. -/
theorem RotationMates.hasProperChart_iff {F G : Diagram} (h : RotationMates F G) :
    HasProperChart F ↔ HasProperChart G := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact (hasProperChart_translate_iff t).symm
  · rw [hasProperChart_translate_iff, hasProperChart_rotate_iff]

/-! ### The area-bounded statements

Each statement quantifies over connected `F`, `G` with `s_F = s_G` and a bound on `|F|`; by
`card_eq_of_cellSchur_eq` the bound on `|F|` bounds `|G|` as well. -/

/-- `TR_{≤n}`: a chartless connected diagram of area at most `n` is a rotation mate of each of its
connected Schur mates, so its class is `{F, F*}` up to translation. -/
def TerminalRigidityLE (n : ℕ) : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
    F.card ≤ n → ¬ HasProperChart F → RotationMates F G

/-- `K_{≤n}`: already rooted connected Schur mates of area at most `n` have equal keys, whatever
their source-minimal charts. -/
def KeyInvarianceLE (n : ℕ) : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
    F.card ≤ n → HasProperChart F → HasProperChart G →
      ∀ χ χ' : Chart, χ.IsSourceMinimal F → χ'.IsSourceMinimal G → χ.key = χ'.key

/-- `Restore_{≤n}` (program R1, rootedness transfer): at area at most `n`, every connected Schur
mate of a rooted connected diagram is rooted. -/
def RestoreLE (n : ℕ) : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
    F.card ≤ n → HasProperChart F → HasProperChart G

/-- `Exists_{≤n}` (program R2, root existence): at area at most `n`, a connected Schur class
containing a nonrotation pair has a rooted connected member. -/
def ExistsLE (n : ℕ) : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
    F.card ≤ n → ¬ RotationMates F G →
      ∃ H : Diagram, IsConnectedSkew H ∧ cellSchur H = cellSchur F ∧ HasProperChart H

/-- The joint package `J(n) = TR_{≤n} ∧ K_{≤n}` of `def:joint-package`. -/
def JointPackage (n : ℕ) : Prop := TerminalRigidityLE n ∧ KeyInvarianceLE n

/-- `TR_n`: `TerminalRigidityLE` at exact area `n`. -/
def TerminalRigidityAt (n : ℕ) : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
    F.card = n → ¬ HasProperChart F → RotationMates F G

/-- `K_n`: `KeyInvarianceLE` at exact area `n`. -/
def KeyInvarianceAt (n : ℕ) : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
    F.card = n → HasProperChart F → HasProperChart G →
      ∀ χ χ' : Chart, χ.IsSourceMinimal F → χ'.IsSourceMinimal G → χ.key = χ'.key

/-- `Restore_n` (program R1): `RestoreLE` at exact area `n`. -/
def RestoreAt (n : ℕ) : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
    F.card = n → HasProperChart F → HasProperChart G

/-- `Exists_n` (program R2): `ExistsLE` at exact area `n`. -/
def ExistsAt (n : ℕ) : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
    F.card = n → ¬ RotationMates F G →
      ∃ H : Diagram, IsConnectedSkew H ∧ cellSchur H = cellSchur F ∧ HasProperChart H

/-! ### `prop:joint-equivalences`, first equivalence -/

/-- The first equivalence of `prop:joint-equivalences` on the area universe cut out by any
predicate `A` on areas. -/
theorem terminalRigidity_iff_restore_and_exists (A : ℕ → Prop) :
    (∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
        A F.card → ¬ HasProperChart F → RotationMates F G) ↔
      (∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
          A F.card → HasProperChart F → HasProperChart G) ∧
        ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
          A F.card → ¬ RotationMates F G →
            ∃ H : Diagram, IsConnectedSkew H ∧ cellSchur H = cellSchur F ∧ HasProperChart H := by
  constructor
  · intro hTR
    refine ⟨fun F G hF hG hFG hA hroot => ?_, fun F G hF hG hFG hA hnm => ?_⟩
    · by_contra hG'
      have hA' : A G.card := card_eq_of_cellSchur_eq hF hG hFG ▸ hA
      exact hG' ((RotationMates.hasProperChart_iff (hTR G F hG hF hFG.symm hA' hG')).mpr hroot)
    · by_cases hroot : HasProperChart F
      · exact ⟨F, hF, rfl, hroot⟩
      · exact absurd (hTR F G hF hG hFG hA hroot) hnm
  · rintro ⟨hR, hE⟩ F G hF hG hFG hA hchartless
    by_contra hnm
    obtain ⟨H, hH, hHF, hroot⟩ := hE F G hF hG hFG hA hnm
    have hA' : A H.card := (card_eq_of_cellSchur_eq hH hF hHF).symm ▸ hA
    exact hchartless (hR H F hH hF hHF hA' hroot)

/-- **`prop:joint-equivalences`, first equivalence.**  `TR_{≤n} ↔ Restore_{≤n} ∧ Exists_{≤n}`. -/
theorem terminalRigidityLE_iff (n : ℕ) :
    TerminalRigidityLE n ↔ RestoreLE n ∧ ExistsLE n :=
  terminalRigidity_iff_restore_and_exists (· ≤ n)

/-- The first equivalence of `prop:joint-equivalences` at exact area `n`:
`TR_n ↔ Restore_n ∧ Exists_n`. -/
theorem terminalRigidityAt_iff (n : ℕ) :
    TerminalRigidityAt n ↔ RestoreAt n ∧ ExistsAt n :=
  terminalRigidity_iff_restore_and_exists (· = n)

/-! ### The area induction -/

/-- `J(0)` holds vacuously: a connected diagram is nonempty. -/
theorem jointPackage_zero : JointPackage 0 := by
  refine ⟨fun F _ hF _ _ hA _ => ?_, fun F _ hF _ _ hA _ _ _ _ _ _ => ?_⟩ <;>
    exact absurd (Nat.le_zero.mp hA) (Finset.card_ne_zero.mpr hF.2.1)

/-- The joint package is downward closed in the area. -/
theorem JointPackage.mono {m n : ℕ} (hmn : m ≤ n) (h : JointPackage n) : JointPackage m :=
  ⟨fun F G hF hG hFG hA => h.1 F G hF hG hFG (hA.trans hmn),
    fun F G hF hG hFG hA => h.2 F G hF hG hFG (hA.trans hmn)⟩

/-- The final assembly in `thm:conditional-area-step`: `J(n)`, `Restore_{n+1}`, `Exists_{n+1}`
and `K_{n+1}` give `J(n+1)`. The manuscript obtains `K_{n+1}` from `J(n)` by
`thm:key-by-topology`; this assembly takes `K_{n+1}` as a premise. -/
theorem jointPackage_succ {n : ℕ} (hJ : JointPackage n) (hR : RestoreAt (n + 1))
    (hE : ExistsAt (n + 1)) (hK : KeyInvarianceAt (n + 1)) : JointPackage (n + 1) := by
  have hTR := (terminalRigidityAt_iff (n + 1)).mpr ⟨hR, hE⟩
  refine ⟨fun F G hF hG hFG hA => ?_, fun F G hF hG hFG hA => ?_⟩
  · rcases Nat.lt_or_eq_of_le hA with hA | hA
    · exact hJ.1 F G hF hG hFG (Nat.lt_succ_iff.mp hA)
    · exact hTR F G hF hG hFG hA
  · rcases Nat.lt_or_eq_of_le hA with hA | hA
    · exact hJ.2 F G hF hG hFG (Nat.lt_succ_iff.mp hA)
    · exact hK F G hF hG hFG hA

/-- `J(n)` at every area is exactly (TR) ∧ (RI) in every connected Schur class. -/
theorem forall_jointPackage_iff :
    (∀ n, JointPackage n) ↔ TerminalRigidityAndKeyInvariance := by
  constructor
  · intro hJ P
    refine ⟨fun F G hF hG hroot => ?_, fun F H hF hH hFr hHr χ χ' hχ hχ' => ?_⟩
    · exact (hJ F.card).1 F G hF.1 hG.1 (hF.2.trans hG.2.symm) le_rfl hroot
    · exact (hJ F.card).2 F H hF.1 hH.1 (hF.2.trans hH.2.symm) le_rfl hFr hHr χ χ' hχ hχ'
  · intro h n
    refine ⟨fun F G hF hG hFG _ hroot => ?_, fun F G hF hG hFG _ hFr hGr => ?_⟩
    · exact (h (cellSchur F)).1 F G ⟨hF, rfl⟩ ⟨hG, hFG.symm⟩ hroot
    · exact (h (cellSchur F)).2 F G ⟨hF, rfl⟩ ⟨hG, hFG.symm⟩ hFr hGr

/-- The current-area obligations of the area step from `J(n)` to `J(n+1)`:
`Restore_{n+1}` (program R1, rootedness transfer), `Exists_{n+1}` (program R2, root existence)
and rooted-key invariance `K_{n+1}`. The manuscript supplies the last via `thm:key-by-topology`;
this definition does not prove any of the obligations. -/
def AreaStep (n : ℕ) : Prop :=
  JointPackage n → RestoreAt (n + 1) ∧ ExistsAt (n + 1) ∧ KeyInvarianceAt (n + 1)

/-- **`cor:conditional-global-necessity`, with a base.**  A base `J(n₀)` and the area step at
every `n ≥ n₀` give (TR) ∧ (RI) in every connected Schur class. -/
theorem terminalRigidityAndKeyInvariance_of_base_of_areaSteps {n₀ : ℕ}
    (hbase : JointPackage n₀) (hstep : ∀ n, n₀ ≤ n → AreaStep n) :
    TerminalRigidityAndKeyInvariance := by
  refine forall_jointPackage_iff.mp fun n => ?_
  rcases le_total n n₀ with h | h
  · exact hbase.mono h
  · induction n, h using Nat.le_induction with
    | base => exact hbase
    | succ n hn ih =>
      obtain ⟨hR, hE, hK⟩ := hstep n hn ih
      exact jointPackage_succ ih hR hE hK

/-- **`cor:conditional-global-necessity`, area-induction form.**  The area step at every area
gives (TR) ∧ (RI) in every connected Schur class. -/
theorem terminalRigidityAndKeyInvariance_of_areaSteps (hstep : ∀ n, AreaStep n) :
    TerminalRigidityAndKeyInvariance :=
  terminalRigidityAndKeyInvariance_of_base_of_areaSteps jointPackage_zero fun n _ => hstep n

/-- **`cor:conditional-global-necessity`.**  A base `J(n₀)` and the area step at every `n ≥ n₀`
give composition-and-reversal necessity for connected skew Schur equality, through the necessity
reduction of the gluing paper. -/
theorem commonPresentations_of_base_of_areaSteps {n₀ : ℕ} (hbase : JointPackage n₀)
    (hstep : ∀ n, n₀ ≤ n → AreaStep n) : CommonPresentations :=
  (necessity_reduction_tfae.out 1 2).mpr
    (terminalRigidityAndKeyInvariance_of_base_of_areaSteps hbase hstep)

/-- Composition-and-reversal necessity from the area step at every area. -/
theorem commonPresentations_of_areaSteps (hstep : ∀ n, AreaStep n) : CommonPresentations :=
  commonPresentations_of_base_of_areaSteps jointPackage_zero fun n _ => hstep n

end SkewAreaInduction
