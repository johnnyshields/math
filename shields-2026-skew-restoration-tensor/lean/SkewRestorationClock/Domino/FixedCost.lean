/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/FixedCost.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SubgroupDefs
import SkewRestorationClock.Domino.SmallerFromChain
import SkewRestorationClock.Domino.OrderedLead3

/-!
# `lem:fixed-cost`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Changing the grid» (`sec:proper-subgroup`,
`lem:fixed-cost`): \(L_*=\max(U,\ell)+d_*-1\le L_0\).  The proof splits on the head cut
(\(\ell\le w\) or \(w<x\)) and on the greatest individual reach \(U\).

* `partner_bound`: for \(w<x\), \(2x+h+d_*\le p+w\) (`eq:last-shift`): the reflected row
  \(x'=p+w-h-x\) is active, differs from \(x\) by skewness, and \(d_*\) divides both.
* `LemHeadCut`: "by the head cut either \(\ell\le w\) or \(w<x\)".
* `LemReachPrivate`: for \(\ell\le w<U\), \(U\le p-w-2\) ("the greatest reach lies in
  \([w+1,p-1]\)").
* `LemCopyReach`: the last sentence of `lem:component-copy` in the form used at \(T=U\): if
  \(w<x\), \(U>\ell\) and every nonsimultaneous entry of reach \(U\) vanishes, then
  \(U\le p+w-2x\).
* `vanish_of_period`: a list of reach \(U>d_*\) with period \(d_*\) outside the simultaneous
  \(q\)-ends vanishes outside them (missing-end zeros).
* `lemFixedCost_of`: `LemFixedCost` from `LemRedSupply`, `LemJointTransfer` and the three
  statements above.

Sorry-free; the three statements are named inputs.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **The head cut**: either `ℓ = h + x ≤ w` or `w < x`. -/
def LemHeadCut : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ → h + x ≤ w ∨ w < x

/-- **The greatest reach beyond the head** (`lem:fixed-cost`, second case): `ℓ ≤ w < U` gives
`U ≤ p - w - 2`. -/
def LemReachPrivate : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      h + x ≤ w → w < indU S₁ S₂ S₃ S₄ → indU S₁ S₂ S₃ S₄ + w + 2 ≤ p

/-- **`lem:component-copy`, last sentence, at the greatest reach**: if `w < x`, `U > ℓ` and every
entry of reach `U` outside the simultaneous `q`-ends vanishes, then `U ≤ p + w - 2x`. -/
def LemCopyReach : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      w < x → h + x < indU S₁ S₂ S₃ S₄ →
      (∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ i : ℕ, ¬ Simultaneous q w (-(indU S₁ S₂ S₃ S₄ : ℤ)) i →
        sLevel M (-(indU S₁ S₂ S₃ S₄ : ℤ)) i = 0) →
      indU S₁ S₂ S₃ S₄ + 2 * x ≤ p + w

/-- **`eq:last-shift`**: for `w < x` the reflected row `x' = p + w - h - x` satisfies
`x' ≥ x + d_*`, i.e. `2x + h + d_* ≤ p + w`. -/
theorem partner_bound {p r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (hwx : w < x) :
    2 * x + h + dStar (redMat S₁ S₂ S₃) h q ≤ p + w := by
  have hs := ctx.setting
  have hsh := hs.shift
  obtain ⟨hxact, hxmin⟩ := hs.least
  obtain ⟨K', iK, iA, ζ, hζ, hpK, h2, hqeq, hmax, hsk⟩ := hsh.root
  have hskew := thetaSkew_of_skewLaw hsh.hp hζ hpK h2 hsk hsh.both
    (by rw [← hqeq]; exact hsh.hqd) (by rw [← hsh.hh, ← hqeq]; exact hsh.hhw)
  rw [← hsh.hh, ← hqeq] at hskew
  obtain ⟨hqx, hxh⟩ := hsh.shiftMult x hxact.1 hxact.2.1 hxact.2.2
  have hpos : 0 < p := by have := hsh.hp; omega
  have e : (((w : ℤ) - h - x) % p).toNat = p + w - h - x := by
    have h1 : (((w : ℤ) - h - x) % p) = (w : ℤ) - h - x + p := by
      rw [← Int.add_emod_right]
      apply Int.emod_eq_of_lt <;> omega
    rw [h1]; omega
  have hk := hskew x hxact.2.1
  rw [e] at hk
  set x' := p + w - h - x with hx'
  have hθ' : theta (redMat S₁ S₂ S₃) h q x' ≠ 0 := by
    intro h0
    rw [h0, neg_zero] at hk
    exact hxact.2.2 hk
  have hx'act : ActiveShift (redMat S₁ S₂ S₃) h q x' := ⟨by omega, by omega, hθ'⟩
  have hle : x ≤ x' := hxmin x' hx'act
  have hne : x ≠ x' := by
    intro heq
    rw [← heq] at hk
    have : (2 : LambdaField) * theta (redMat S₁ S₂ S₃) h q x = 0 := by linear_combination hk
    exact hxact.2.2 ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  have hd1 := dStar_dvd_active hxact.1 hxact.2.1 hxact.2.2
  have hd2 := dStar_dvd_active hx'act.1 hx'act.2.1 hx'act.2.2
  have hd3 : dStar (redMat S₁ S₂ S₃) h q ∣ x' - x := Nat.dvd_sub hd2 hd1
  have hpos' : 0 < x' - x := by omega
  have := Nat.le_of_dvd hpos' hd3
  omega

/-- A list of reach `U > d_*` with period `d_*` outside the simultaneous `q`-ends (`q ∣ d_*`)
vanishes outside them: descend by `d_*` to an input below `U`, where the missing-end zero is
read off. -/
theorem vanish_of_period {p q w d U : ℕ} {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hqd : q ∣ d) (hd0 : 0 < d) (hdU : d < U) (hUp : U < p)
    (hper : PeriodOutsideSim q d w M (-(U : ℤ))) :
    ∀ i : ℕ, ¬ Simultaneous q w (-(U : ℤ)) i → sLevel M (-(U : ℤ)) i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases hlt : i < U
    · exact sLevel_zero_of_neg M (by omega) (by omega)
    · push_neg at hlt
      obtain ⟨i', hi'⟩ : ∃ i', i = i' + d := ⟨i - d, by omega⟩
      have hns : ¬ Simultaneous q w (-(U : ℤ)) i' := by
        intro hs
        apply hi
        obtain ⟨h1, h2⟩ := hs
        have hq : (d : ℤ) ≡ 0 [ZMOD q] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hqd)
        refine ⟨?_, ?_⟩
        · rw [hi']; push_cast
          simpa using h1.add hq
        · rw [hi']; push_cast
          have := h2.add hq
          rw [add_zero] at this
          have e : ((i' : ℤ) + d + -(U : ℤ)) = ((i' : ℤ) + -(U : ℤ)) + d := by ring
          rw [e]; simpa using this
      rw [hi', hper i' hns]
      exact ih i' (by omega) hns

/-- **`lem:fixed-cost`** from `lem:red-supply`, `lem:joint-transfer`, the head cut, the reach beyond
the head and `lem:component-copy`. -/
theorem lemFixedCost_of (hRS : LemRedSupply) (hJT : LemJointTransfer) (hHC : LemHeadCut)
    (hRP : LemReachPrivate) (hCR : LemCopyReach) : LemFixedCost := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hs := ctx.setting
  have hsh := hs.shift
  obtain ⟨hxact, -⟩ := hs.least
  have hdq := hs.hdq
  have hq3 := hsh.hq
  have hbq := hsh.hbq
  have hqd : q ∣ dStar (redMat S₁ S₂ S₃) h q :=
    q_dvd_dStar hsh.hqd (fun y h0 hp hθ => (hsh.shiftMult y h0 hp hθ).1)
  have hxd : dStar (redMat S₁ S₂ S₃) h q ≤ x := dStar_le_active hxact.1 hxact.2.1 hxact.2.2
  have hxp : x < p := hxact.2.1
  have hDx : dStar (redMat S₁ S₂ S₃) h q ∣ x := dStar_dvd_active hxact.1 hxp hxact.2.2
  have hDp : dStar (redMat S₁ S₂ S₃) h q ∣ p := dStar_dvd_p
  obtain ⟨hqx, hxh⟩ := hsh.shiftMult x hxact.1 hxp hxact.2.2
  have hqle : q ≤ x := Nat.le_of_dvd hxact.1 hqx
  have hUp : indU S₁ S₂ S₃ S₄ ≤ p - 1 := indU_le S₁ S₂ S₃ S₄
  have hpx : dStar (redMat S₁ S₂ S₃) h q ≤ p - x := by
    obtain ⟨a, ha⟩ := hDp
    obtain ⟨c, hc⟩ := hDx
    have hD0 : 0 < dStar (redMat S₁ S₂ S₃) h q := by omega
    have : c < a := by
      by_contra hca
      push_neg at hca
      have : dStar (redMat S₁ S₂ S₃) h q * a ≤ dStar (redMat S₁ S₂ S₃) h q * c :=
        Nat.mul_le_mul_left _ hca
      omega
    have h1 : dStar (redMat S₁ S₂ S₃) h q * (c + 1) ≤ dStar (redMat S₁ S₂ S₃) h q * a :=
      Nat.mul_le_mul_left _ this
    have : x + dStar (redMat S₁ S₂ S₃) h q ≤ p :=
      calc x + dStar (redMat S₁ S₂ S₃) h q = dStar (redMat S₁ S₂ S₃) h q * c + dStar (redMat S₁ S₂ S₃) h q := by rw [← hc]
        _ = dStar (redMat S₁ S₂ S₃) h q * (c + 1) := by ring
        _ ≤ dStar (redMat S₁ S₂ S₃) h q * a := h1
        _ = p := ha.symm
    omega
  unfold LemFixedCost at *
  unfold Lstar L0
  set D := dStar (redMat S₁ S₂ S₃) h q with hD
  set U := indU S₁ S₂ S₃ S₄ with hU
  rcases hHC p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx with hA | hB
  · -- `ℓ ≤ w`
    by_cases hUw : U ≤ w
    · have : max U (h + x) ≤ w := max_le hUw hA
      have : ((max U (h + x) : ℕ) : ℤ) ≤ w := by exact_mod_cast this
      omega
    · push_neg at hUw
      have hr := hRP p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hA hUw
      have : max U (h + x) = U := max_eq_left (by omega)
      rw [this]
      omega
  · -- `w < x`
    have hpart := partner_bound ctx hB
    by_cases hUl : U ≤ h + x
    · have : max U (h + x) = h + x := max_eq_right hUl
      rw [this]
      push_cast
      omega
    · push_neg at hUl
      -- the nonsimultaneous entries of reach `U` vanish
      have hvan : ∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ i : ℕ, ¬ Simultaneous q w (-(U : ℤ)) i →
          sLevel M (-(U : ℤ)) i = 0 := by
        intro M hM
        have hL0 : (0 : ℤ) ≤ (p : ℤ) + w + 1 + b - x := by omega
        have hL0z : ((((p : ℤ) + w + 1 + b - x).toNat : ℕ) : ℤ) = (p : ℤ) + w + 1 + b - x :=
          Int.toNat_of_nonneg hL0
        have hbx : b < x := by omega
        have hper := hJT p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx q
          (((p : ℤ) + w + 1 + b - x).toNat) dvd_rfl hqd (by omega)
          (fun a ha => (hRS p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx a (by unfold L0; omega)).1)
          (U : ℤ) (by omega) (by
            have h2q : 2 * q ≤ D := by
              obtain ⟨c, hc⟩ := hqd
              have : 2 ≤ c := by
                by_contra hc'
                have : c ≤ 1 := by omega
                interval_cases c <;> omega
              rw [hc]; nlinarith
            refine max_le (by omega) (max_le (by omega) (by omega))) M hM
        exact vanish_of_period hqd (by omega) (by omega) (by omega) hper
      have hc := hCR p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hB hUl hvan
      have : max U (h + x) = U := max_eq_left (by omega)
      rw [this]
      omega

end SkewRestorationClock.Domino
