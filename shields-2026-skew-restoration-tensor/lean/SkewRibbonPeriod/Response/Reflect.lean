-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Reflect.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Reflect.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Reflect.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.WeightedLimit

/-!
# The lower cap response by transposition and reversal

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`: "Transpose and reverse the finite index interval for the
lower formula").

The reflection `x ↦ c - x` exchanges rows and columns of the matrix `(h_{i-j})`, since
`(c - j) - (c - i) = i - j`.  `ProjSetup.reflect S c` has core rows `c - C₀`, core columns `c - I₀`
and units `c - Z`.

* `det_reflect`: its core block has the determinant of the original.
* `isColProj_iff`: a column projection `x` (supported on the columns, `∑_j h_{i-j} x_j = v_i` on the
  rows) of the original is exactly a row projection of the reflected setup, read through `c - ·`.
* `fullResidual_reflect`: the reflected full residual of the reflected top row `c` is the lower
  full residual `u_i = h_i + ∑_j h_{i-j} x_j` of the bottom column `0`.
* `numer_reflect`: the reflected numerator is `∑_j x_j z^j`, the lower series `y_L`.
* `lower_boolean_present`: the lower Boolean limit `T_L → 1` when the bottom vacancy is a return
  unit over the core of the cap.
* `lower_boolean_absent`: the lower Boolean limit `T_L → 0` when the bottom column `0` is absent
  from the return setup.
* `lower_weighted_limit`: the lower weighted numerator `y_L⁰ = ∑ x_j z^j` of the weighted residual
  `u⁰(i) = ∑_j (i - j) h_{i-j} r_j` tends to `-Θ_z r_∞ = ∑_{j ∈ C₀} (-j) r_{∞,j} z^j`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

namespace ProjSetup

variable (S : ProjSetup)

/-- The reflection `x ↦ c - x` as an embedding. -/
def refl (c : ℤ) : ℤ ↪ ℤ := ⟨fun x => c - x, fun a b h => by simpa using h⟩

theorem refl_apply (c x : ℤ) : refl c x = c - x := rfl

theorem refl_refl (c x : ℤ) : refl c (refl c x) = x := by simp [refl_apply]

theorem mem_map_refl {c x : ℤ} {T : Finset ℤ} : x ∈ T.map (refl c) ↔ c - x ∈ T := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
    simpa [refl_apply] using hy
  · intro h
    exact Finset.mem_map.mpr ⟨c - x, h, by simp [refl_apply]⟩

/-- The bijection `T ≃ c - T`. -/
def reflEquiv (c : ℤ) (T : Finset ℤ) : T ≃ T.map (refl c) where
  toFun x := ⟨c - x, mem_map_refl.mpr (by simp)⟩
  invFun x := ⟨c - x, mem_map_refl.mp x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

/-- The reflected setup: core rows `c - C₀`, core columns `c - I₀`, units `c - Z`. -/
def reflect (c : ℤ) : ProjSetup where
  I₀ := S.C₀.map (refl c)
  C₀ := S.I₀.map (refl c)
  Z := S.Z.map (refl c)
  hIZ := by rw [Finset.disjoint_map]; exact S.hCZ
  hCZ := by rw [Finset.disjoint_map]; exact S.hIZ
  hIC := by rw [Finset.disjoint_map]; exact S.hIC.symm
  e := (reflEquiv c S.C₀).symm.trans (S.e.symm.trans (reflEquiv c S.I₀))

/-- The core rows of the reflected setup are the reflected core columns, `c - e a`. -/
def reflSigma (c : ℤ) : S.I₀ ≃ (S.reflect c).I₀ := S.e.trans (reflEquiv c S.C₀)

/-- The reflected core block is the transpose of the original. -/
theorem reflect_A_submatrix (c : ℤ) :
    (S.reflect c).A.submatrix (S.reflSigma c) (S.reflSigma c) = S.A.transpose := by
  ext a b
  have hb : (S.reflect c).e (S.reflSigma c b) = (reflEquiv c S.I₀) b := by
    change (reflEquiv c S.I₀) (S.e.symm ((reflEquiv c S.C₀).symm ((reflEquiv c S.C₀) (S.e b)))) = _
    simp
  change hK (((S.reflSigma c a : (S.reflect c).I₀) : ℤ) - (((S.reflect c).e (S.reflSigma c b)) : ℤ))
    = hK ((b : ℤ) - (S.e a : ℤ))
  rw [hb]
  have ha : ((S.reflSigma c a : (S.reflect c).I₀) : ℤ) = c - (S.e a : ℤ) := rfl
  rw [ha]
  change hK ((c - (S.e a : ℤ)) - (c - (b : ℤ))) = _
  congr 1
  ring

/-- **The reflected core block has the original determinant.** -/
theorem det_reflect (c : ℤ) : (S.reflect c).A.det = S.A.det := by
  rw [← Matrix.det_submatrix_equiv_self (S.reflSigma c), reflect_A_submatrix,
    Matrix.det_transpose]

/-- `x` solves the column projection problem `H[R, C] x = v`: supported on the columns `C₀ ∪ Z`
and matching `v` on the rows `I₀ ∪ Z`. -/
def IsColProj (v x : ℤ → HahnSeries ℤ LamK) : Prop :=
  (∀ j, j ∉ S.C₀ ∪ S.Z → x j = 0) ∧
    ∀ i ∈ S.I₀ ∪ S.Z, ∑ j ∈ S.C₀ ∪ S.Z, hnu (i - j) * x j = v i

theorem reflect_rows (c : ℤ) : (S.reflect c).I₀ ∪ (S.reflect c).Z = (S.C₀ ∪ S.Z).map (refl c) := by
  simp [reflect, Finset.map_union]

theorem reflect_cols (c : ℤ) : (S.reflect c).C₀ ∪ (S.reflect c).Z = (S.I₀ ∪ S.Z).map (refl c) := by
  simp [reflect, Finset.map_union]

/-- **The column projection is the reflected row projection.** -/
theorem isColProj_iff (c : ℤ) (v x : ℤ → HahnSeries ℤ LamK) :
    S.IsColProj v x ↔ (S.reflect c).IsProj (fun j => v (c - j)) (fun i => x (c - i)) := by
  unfold IsColProj IsProj
  rw [reflect_rows, reflect_cols]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => h1 _ fun h => hi (mem_map_refl.mpr h), fun j hj => ?_⟩
    simp only [Finset.sum_map, refl_apply, sub_sub_cancel]
    have := h2 (c - j) (mem_map_refl.mp hj)
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]; congr 2; ring
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · have := h1 (c - j) fun h => hj (by simpa using mem_map_refl.mp h)
      simpa using this
    · have := h2 (c - i) (mem_map_refl.mpr (by simpa using hi))
      rw [Finset.sum_map] at this
      simp only [refl_apply, sub_sub_cancel] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm]; congr 2; ring

/-- The lower full residual of the column vector `(x_0 = 1, x)` at the row `i`: the bottom column
contributes `h_i`, with `h_0 = ν` at the row `0` itself. -/
noncomputable def lowerResidual (x : ℤ → HahnSeries ℤ LamK) (i : ℤ) : HahnSeries ℤ LamK :=
  hnu i + ∑ j ∈ S.C₀ ∪ S.Z, hnu (i - j) * x j

/-- The reflected full residual of the top row `c` is the lower full residual of the column `0`. -/
theorem fullResidual_reflect (c : ℤ) (x : ℤ → HahnSeries ℤ LamK) (i : ℤ) :
    (S.reflect c).fullResidual c (fun i' => x (c - i')) (c - i) = S.lowerResidual x i := by
  unfold fullResidual lowerResidual
  rw [reflect_rows, Finset.sum_map]
  simp only [refl_apply, sub_sub_cancel]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_comm]; congr 2; ring

/-- The lower series `∑_j x_j z^j` over the core columns and units. -/
noncomputable def colNumer (x : ℤ → HahnSeries ℤ LamK) : PowerSeries (HahnSeries ℤ LamK) :=
  ∑ j : S.C₀, PowerSeries.monomial (j : ℤ).toNat (x j) +
    ∑ z : S.Z, PowerSeries.monomial (z : ℤ).toNat (x z)

/-- The reflected numerator is the lower series. -/
theorem numer_reflect (c : ℤ) (x : ℤ → HahnSeries ℤ LamK) :
    (S.reflect c).numer c (fun i' => x (c - i')) = S.colNumer x := by
  unfold numer colNumer
  congr 1
  · refine Fintype.sum_equiv (reflEquiv c S.C₀).symm _ _ fun i => ?_
    simp [reflEquiv, reflect]
  · refine Fintype.sum_equiv (reflEquiv c S.Z).symm _ _ fun i => ?_
    simp [reflEquiv, reflect]

/-- The lower series `r = 1 + ∑_j x_j z^j` of the column vector. -/
noncomputable def colL (x : ℤ → HahnSeries ℤ LamK) : PowerSeries (HahnSeries ℤ LamK) :=
  1 + S.colNumer x

theorem capL_reflect (c : ℤ) (x : ℤ → HahnSeries ℤ LamK) :
    (S.reflect c).capL c (fun i' => x (c - i')) = S.colL x := by
  unfold capL colL; rw [numer_reflect]

/-- The lower cap right-hand side `-h_i` on the rows, from the bottom column `0`. -/
noncomputable def lowerRhs (i : ℤ) : HahnSeries ℤ LamK := -cK (hK i)

theorem capRhs_reflect (c i : ℤ) : capRhs c (c - i) = lowerRhs i := by
  unfold capRhs lowerRhs; congr 3; ring

/-- **`lem:boolean`, lower end, vacancy present.**  Let every cap column lie above `0`, let `0` not
be a core row, and let the return setup over the core of the cap carry `0` as a unit, its other
units either cap rows or off the cap columns.  The column projection of the lower full residual,
divided by the lower series `r`, tends to `1`. -/
theorem lower_boolean_present (hdet : S.A.det ≠ 0)
    (hlt : ∀ j ∈ S.C₀ ∪ S.Z, 0 < j) (h0I : (0 : ℤ) ∉ S.I₀) (ZR : Finset ℤ)
    (hIZ : Disjoint S.I₀ ZR) (hCZ : Disjoint S.C₀ ZR) (h0Z : (0 : ℤ) ∈ ZR)
    (hvac : ∀ z ∈ ZR, z ≠ 0 → z ∉ S.I₀ ∪ S.Z → z ∉ S.C₀ ∪ S.Z) :
    ∃ x : ℤ → HahnSeries ℤ LamK, S.IsColProj lowerRhs x ∧
      ∃ xR : ℤ → HahnSeries ℤ LamK,
        (S.retSetup ZR hIZ hCZ).IsColProj (S.lowerResidual x) xR ∧
        ∀ T : PowerSeries (HahnSeries ℤ LamK),
          T * S.colL x = (S.retSetup ZR hIZ hCZ).colNumer xR → BooleanLimit T := by
  set c : ℤ := 0 with hc
  set S' := S.reflect c with hS'
  set R : ProjSetup := S.retSetup ZR hIZ hCZ with hR
  have hIZ' : Disjoint S'.I₀ (ZR.map (refl c)) := by
    rw [hS', reflect, Finset.disjoint_map]; exact hCZ
  have hCZ' : Disjoint S'.C₀ (ZR.map (refl c)) := by
    rw [hS', reflect, Finset.disjoint_map]; exact hIZ
  have hRR : S'.retSetup (ZR.map (refl c)) hIZ' hCZ' = R.reflect c := rfl
  have hdet' : S'.A.det ≠ 0 := by rw [hS', det_reflect]; exact hdet
  have hlt' : ∀ i ∈ S'.I₀ ∪ S'.Z, i < c := fun i hi => by
    rw [hS', reflect_rows] at hi
    have := hlt _ (mem_map_refl.mp hi); omega
  have hcC : c ∉ S'.C₀ := fun h => h0I (by simpa [hS', reflect, hc] using mem_map_refl.mp h)
  have hvac' : ∀ z ∈ ZR.map (refl c), z ≠ c → z ∉ S'.C₀ ∪ S'.Z → z ∉ S'.I₀ ∪ S'.Z := by
    intro z hz hzc hn hm
    rw [hS', reflect_cols] at hn
    rw [hS', reflect_rows] at hm
    exact hvac (c - z) (mem_map_refl.mp hz) (by omega) (fun h => hn (mem_map_refl.mpr h))
      (mem_map_refl.mp hm)
  obtain ⟨y, hp, yR, hpR, hT⟩ := S'.upper_boolean_present hdet' c hlt' hcC (ZR.map (refl c))
    hIZ' hCZ' (mem_map_refl.mpr (by simpa [hc] using h0Z)) hvac'
  refine ⟨fun j => y (c - j), ?_, fun j => yR (c - j), ?_, fun T hTl => hT T ?_⟩
  · rw [S.isColProj_iff c]
    have e1 : (fun i => y (c - (c - i))) = y := by funext i; simp
    have e2 : (fun j => lowerRhs (c - j)) = capRhs c := by
      funext j; rw [← capRhs_reflect c]; simp
    rw [e1, e2]; exact hp
  · rw [R.isColProj_iff c, ← hRR]
    have e1 : (fun i => yR (c - (c - i))) = yR := by funext i; simp
    have e2 : (fun j => S.lowerResidual (fun j => y (c - j)) (c - j)) = S'.fullResidual c y := by
      funext j
      have := S.fullResidual_reflect c (fun j => y (c - j)) (c - j)
      simp only [sub_sub_cancel] at this
      rw [← this]
    rw [e1, e2]; exact hpR
  · have e1 : S'.capL c y = S.colL (fun j => y (c - j)) := by
      rw [← S.capL_reflect c]; congr 1; funext i; simp
    have e2 : (S'.retSetup (ZR.map (refl c)) hIZ' hCZ').numer c yR =
        R.colNumer (fun j => yR (c - j)) := by
      rw [hRR, ← R.numer_reflect c]; congr 1; funext i; simp
    rw [e1, e2]; exact hTl

/-- **`lem:boolean`, lower side, absent vacancy.**  If the bottom column `0` is neither a core
row nor a unit of the return setup `R`, whose core rows are cap rows and whose units missing from
the cap rows are missing from the cap columns too, the lower response tends to `0`. -/
theorem lower_boolean_absent (hdet : S.A.det ≠ 0)
    (hlt : ∀ j ∈ S.C₀ ∪ S.Z, 0 < j) (R : ProjSetup) (hRdet : R.A.det ≠ 0)
    (hcore : ∀ i ∈ R.I₀, i ∈ S.I₀ ∪ S.Z)
    (hvac : ∀ z ∈ R.Z, z ∉ S.I₀ ∪ S.Z → z ∉ S.C₀ ∪ S.Z) (h0 : (0 : ℤ) ∉ R.I₀ ∪ R.Z) :
    ∃ x : ℤ → HahnSeries ℤ LamK, S.IsColProj lowerRhs x ∧
      ∃ xR : ℤ → HahnSeries ℤ LamK, R.IsColProj (S.lowerResidual x) xR ∧
        ∀ T : PowerSeries (HahnSeries ℤ LamK), T * S.colL x = R.colNumer xR →
          BooleanLimit T := by
  set c : ℤ := 0 with hc
  set S' := S.reflect c with hS'
  set R' := R.reflect c with hR'
  have hdet' : S'.A.det ≠ 0 := by rw [hS', det_reflect]; exact hdet
  have hRdet' : R'.A.det ≠ 0 := by rw [hR', det_reflect]; exact hRdet
  have hlt' : ∀ i ∈ S'.I₀ ∪ S'.Z, i < c := fun i hi => by
    rw [hS', reflect_rows] at hi
    have := hlt _ (mem_map_refl.mp hi); omega
  have hcore' : ∀ k : R'.I₀, (R'.e k : ℤ) ∈ S'.C₀ ∪ S'.Z := fun k => by
    rw [hS', reflect_cols, mem_map_refl]
    have hk : (R'.e k : ℤ) = c - (R.e.symm ((reflEquiv c R.C₀).symm k) : ℤ) := rfl
    rw [hk, sub_sub_cancel]
    exact hcore _ (R.e.symm ((reflEquiv c R.C₀).symm k)).2
  have hvac' : ∀ z : R'.Z, (z : ℤ) ∉ S'.C₀ ∪ S'.Z → (z : ℤ) ∉ S'.I₀ ∪ S'.Z := by
    intro z hn hm
    rw [hS', reflect_cols] at hn
    rw [hS', reflect_rows] at hm
    have hz : c - (z : ℤ) ∈ R.Z := mem_map_refl.mp z.2
    exact hvac _ hz (fun h => hn (mem_map_refl.mpr h)) (mem_map_refl.mp hm)
  have hc' : c ∉ R'.C₀ ∪ R'.Z := fun h => by
    rw [hR', reflect_cols, mem_map_refl] at h
    exact h0 (by simpa [hc] using h)
  obtain ⟨y, hp, yR, hpR, hT⟩ := S'.upper_boolean_absent hdet' c hlt' R' hRdet' hcore' hvac' hc'
  refine ⟨fun j => y (c - j), ?_, fun j => yR (c - j), ?_, fun T hTl => hT T ?_⟩
  · rw [S.isColProj_iff c]
    have e1 : (fun i => y (c - (c - i))) = y := by funext i; simp
    have e2 : (fun j => lowerRhs (c - j)) = capRhs c := by
      funext j; rw [← capRhs_reflect c]; simp
    rw [e1, e2]; exact hp
  · rw [R.isColProj_iff c]
    have e1 : (fun i => yR (c - (c - i))) = yR := by funext i; simp
    have e2 : (fun j => S.lowerResidual (fun j => y (c - j)) (c - j)) = S'.fullResidual c y := by
      funext j
      have := S.fullResidual_reflect c (fun j => y (c - j)) (c - j)
      simp only [sub_sub_cancel] at this
      rw [← this]
    rw [e1, e2]; exact hpR
  · have e1 : S'.capL c y = S.colL (fun j => y (c - j)) := by
      rw [← S.capL_reflect c]; congr 1; funext i; simp
    have e2 : R'.numer c yR = R.colNumer (fun j => yR (c - j)) := by
      rw [← R.numer_reflect c]; congr 1; funext i; simp
    rw [e1, e2]; exact hTl

/-- The lower weighted residual `u⁰(i) = ∑_j (i - j) h_{i-j} r_j` of the column vector
`(r_0 = 1, x)`. -/
noncomputable def lowerWeighted (x : ℤ → HahnSeries ℤ LamK) (i : ℤ) : HahnSeries ℤ LamK :=
  cK ((i : LamK) * hK i) + ∑ j ∈ S.C₀ ∪ S.Z, cK ((i - j : ℤ) : LamK) * (x j * hnu (i - j))

theorem weightedResidual_reflect (c : ℤ) (x : ℤ → HahnSeries ℤ LamK) (i : ℤ) :
    (S.reflect c).weightedResidual c (fun i' => x (c - i')) (c - i) = S.lowerWeighted x i := by
  unfold weightedResidual lowerWeighted
  rw [reflect_rows, Finset.sum_map]
  simp only [refl_apply, sub_sub_cancel]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  congr 3 <;> ring

/-- The limit `r_∞` of the lower column vector on the column `j`, in reflected coordinates. -/
noncomputable def lowerLim (j : ℤ) : LamK := (S.reflect 0).capLim 0 (-j)

/-- The lower weighted limit `-Θ_z r_∞ = ∑_{j ∈ C₀} (-j) r_{∞,j} z^j`. -/
noncomputable def lowerWeightedLim : PowerSeries LamK :=
  ∑ j : S.C₀, PowerSeries.monomial (j : ℤ).toNat ((-(j : ℤ) : ℤ) * S.lowerLim j)

theorem weightedLim_reflect : (S.reflect 0).weightedLim 0 = S.lowerWeightedLim := by
  unfold weightedLim lowerWeightedLim lowerLim
  refine Fintype.sum_equiv (reflEquiv 0 S.C₀).symm _ _ fun i => ?_
  simp [reflEquiv, reflect]

/-- **`lem:boolean`, the lower weighted limit.**  Over the return setup with the core of the cap and
units `ZR`, the column projection of the lower weighted residual is `O(ν⁻¹)` on the units, and the
lower weighted numerator `y_L⁰ = ∑ x_j z^j` tends to `-Θ_z r_∞`. -/
theorem lower_weighted_limit (hdet : S.A.det ≠ 0) (ZR : Finset ℤ)
    (hIZ : Disjoint S.I₀ ZR) (hCZ : Disjoint S.C₀ ZR) :
    ∃ x : ℤ → HahnSeries ℤ LamK, S.IsColProj lowerRhs x ∧
      ∃ xR : ℤ → HahnSeries ℤ LamK,
        (S.retSetup ZR hIZ hCZ).IsColProj (S.lowerWeighted x) xR ∧
        (∀ x', (S.retSetup ZR hIZ hCZ).IsColProj (S.lowerWeighted x) x' → x' = xR) ∧
        (∀ z ∈ ZR, Small 1 (xR z)) ∧
        WeightedLimit ((S.retSetup ZR hIZ hCZ).colNumer xR) S.lowerWeightedLim := by
  set S' := S.reflect 0 with hS'
  set R : ProjSetup := S.retSetup ZR hIZ hCZ with hR
  have hIZ' : Disjoint S'.I₀ (ZR.map (refl 0)) := by
    rw [hS', reflect, Finset.disjoint_map]; exact hCZ
  have hCZ' : Disjoint S'.C₀ (ZR.map (refl 0)) := by
    rw [hS', reflect, Finset.disjoint_map]; exact hIZ
  have hRR : S'.retSetup (ZR.map (refl 0)) hIZ' hCZ' = R.reflect 0 := rfl
  have hdet' : S'.A.det ≠ 0 := by rw [hS', det_reflect]; exact hdet
  obtain ⟨y, hp, yR, hpR, huR, hz, -, hW⟩ := S'.upper_weighted_limit hdet' 0 (ZR.map (refl 0))
    hIZ' hCZ'
  have hres :
      (fun j => S.lowerWeighted (fun j => y (0 - j)) (0 - j)) = S'.weightedResidual 0 y := by
    funext j
    have := S.weightedResidual_reflect 0 (fun j => y (0 - j)) (0 - j)
    simp only [sub_sub_cancel] at this
    rw [← this]
  refine ⟨fun j => y (0 - j), ?_, fun j => yR (0 - j), ?_, fun x' hx' => ?_, fun z hz' => ?_, ?_⟩
  · rw [S.isColProj_iff 0]
    have e1 : (fun i => y (0 - (0 - i))) = y := by funext i; simp
    have e2 : (fun j => lowerRhs (0 - j)) = capRhs 0 := by
      funext j; rw [← capRhs_reflect 0]; simp
    rw [e1, e2]; exact hp
  · rw [R.isColProj_iff 0, ← hRR]
    have e1 : (fun i => yR (0 - (0 - i))) = yR := by funext i; simp
    rw [e1, hres]; exact hpR
  · rw [R.isColProj_iff 0, ← hRR, hres] at hx'
    have := huR _ hx'
    funext j
    have := congrFun this (0 - j)
    simpa using this
  · exact hz (0 - z) (mem_map_refl.mpr (by simpa using hz'))
  · have e2 : (S'.retSetup (ZR.map (refl 0)) hIZ' hCZ').numer 0 yR =
        R.colNumer (fun j => yR (0 - j)) := by
      rw [hRR, ← R.numer_reflect 0]; congr 1; funext i; simp
    rw [← e2, ← S.weightedLim_reflect]
    exact hW

end ProjSetup

end SkewRibbonPeriod.Response
