/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.NativeProbeFlags
import SkewRestorationBash.GeneralMarkSolution

/-!
# Lengthening the last row of a profile

Replacing the top beta value `ξ_0` of a profile by `ξ_0 + 1` and keeping every other row and every
column gives a profile, whose diagram is connected and one longer.  Its closed words agree with
those of the original at every coordinate strictly below the old span; the old closing pair
`(X, Y) = (1, 0)` at the old span becomes the interior pair `(0, 0)`.

Sorry-free.
-/

namespace SkewRestorationBash

variable {n : ℕ}

/-- The beta pair with the top value `ξ_0` increased by one. -/
def lengthenPair (P : CornerGluing.Profile n) : CornerGluing.Profile.BetaPair n where
  xi := Function.update P.xi 0 (P.xi 0 + 1)
  zeta := P.zeta
  xi_strictAnti := by
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      have hj : j ≠ 0 := by intro h; subst h; exact lt_irrefl _ hij
      rw [Function.update_self, Function.update_of_ne hj]
      have := P.xi_strictAnti hij
      omega
    · have hj : j ≠ 0 := by
        intro h; subst h; exact absurd hij (by simp [Fin.not_lt_zero])
      rw [Function.update_of_ne hi, Function.update_of_ne hj]
      exact P.xi_strictAnti hij
  zeta_strictAnti := P.zeta_strictAnti
  zeta_last := P.zeta_last
  zeta_le_xi_succ := fun j => by
    rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    exact P.zeta_le_xi_succ j
  xi_last_pos := by
    by_cases h : Fin.last n = 0
    · rw [h, Function.update_self]; have := P.xi_pos 0; omega
    · rw [Function.update_of_ne h]; exact P.xi_pos _

/-- The profile with its top row lengthened by one cell. -/
def lengthen (P : CornerGluing.Profile n) : CornerGluing.Profile n :=
  CornerGluing.Profile.ofBetaPair (lengthenPair P)

theorem lengthen_xi_zero (P : CornerGluing.Profile n) : (lengthen P).xi 0 = P.xi 0 + 1 := by
  have := congrArg CornerGluing.Profile.BetaPair.xi (CornerGluing.Profile.equivBetaPair.right_inv (lengthenPair P))
  have h := congrFun this 0
  simp only [CornerGluing.Profile.equivBetaPair, Equiv.coe_fn_mk, CornerGluing.Profile.toBetaPair, Equiv.coe_fn_symm_mk] at h
  change (CornerGluing.Profile.ofBetaPair (lengthenPair P)).xi 0 = _ at h
  rw [lengthen, h]; simp [lengthenPair]

theorem lengthen_xi_ne_zero (P : CornerGluing.Profile n) {i : Fin (n + 1)} (hi : i ≠ 0) :
    (lengthen P).xi i = P.xi i := by
  have := congrArg CornerGluing.Profile.BetaPair.xi (CornerGluing.Profile.equivBetaPair.right_inv (lengthenPair P))
  have h := congrFun this i
  simp only [CornerGluing.Profile.equivBetaPair, Equiv.coe_fn_mk, CornerGluing.Profile.toBetaPair, Equiv.coe_fn_symm_mk] at h
  change (CornerGluing.Profile.ofBetaPair (lengthenPair P)).xi i = _ at h
  rw [lengthen, h]; simp [lengthenPair, hi]

theorem lengthen_zeta (P : CornerGluing.Profile n) (i : Fin (n + 1)) : (lengthen P).zeta i = P.zeta i := by
  have := congrArg CornerGluing.Profile.BetaPair.zeta (CornerGluing.Profile.equivBetaPair.right_inv (lengthenPair P))
  have h := congrFun this i
  simp only [CornerGluing.Profile.equivBetaPair, Equiv.coe_fn_mk, CornerGluing.Profile.toBetaPair, Equiv.coe_fn_symm_mk] at h
  change (CornerGluing.Profile.ofBetaPair (lengthenPair P)).zeta i = _ at h
  rw [lengthen, h]; rfl

theorem span_lengthen (P : CornerGluing.Profile n) :
    SkewGluing.span (lengthen P).cells = SkewGluing.span P.cells + 1 := by
  change CornerGluing.span (lengthen P).cells = CornerGluing.span P.cells + 1
  rw [CornerGluing.Profile.span_cells_eq_topVar, CornerGluing.Profile.span_cells_eq_topVar]
  have h1 := CornerGluing.Profile.topVar_coe (lengthen P)
  have h2 := CornerGluing.Profile.topVar_coe P
  rw [lengthen_xi_zero] at h1
  have : (((CornerGluing.Profile.topVar (lengthen P) : ℕ+) : ℕ) : ℤ) = ((((CornerGluing.Profile.topVar P : ℕ+) : ℕ) + 1 : ℕ) : ℤ) := by
    push_cast; omega
  exact_mod_cast this


private theorem span_eq_xi_zero (P : CornerGluing.Profile n) :
    (SkewGluing.span P.cells : ℤ) = P.xi 0 := by
  change (CornerGluing.span P.cells : ℤ) = _
  rw [CornerGluing.Profile.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]

/-- The closed words of the lengthened profile agree with the original ones up to the old span,
except that the old closing row bit `1` becomes `0`. -/
theorem lengthen_words (P : CornerGluing.Profile n) {k : ℤ} (hk0 : 0 ≤ k)
    (hk : k ≤ (SkewGluing.span P.cells : ℤ)) :
    SkewGluing.Yw (lengthen P).cells k = SkewGluing.Yw P.cells k ∧
      SkewGluing.Xw (lengthen P).cells k =
        if k = (SkewGluing.span P.cells : ℤ) then 0 else SkewGluing.Xw P.cells k := by
  have hP := CornerGluing.Profile.isConnectedSkew_cells P
  have hW := CornerGluing.Profile.isConnectedSkew_cells (lengthen P)
  have hsp : ((SkewGluing.span (lengthen P).cells : ℕ) : ℤ) = SkewGluing.span P.cells + 1 := by
    exact_mod_cast span_lengthen P
  have hsP := SkewGluing.span_pos hP
  have hxi : ∀ i : Fin n, (lengthen P).xi i.succ = P.xi i.succ := fun i =>
    lengthen_xi_ne_zero P (Fin.succ_ne_zero i)
  have hbitEq : ∀ a b : ℤ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (a = 1 ↔ b = 1) → a = b := by
    intro a b ha hb h; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  by_cases h0 : k = 0
  · subst h0; simp [SkewGluing.Xw_zero, SkewGluing.Yw_zero, show (0 : ℤ) ≠ SkewGluing.span P.cells
      by omega]
  by_cases hs : k = (SkewGluing.span P.cells : ℤ)
  · rw [if_pos hs]
    have hk0' : 0 < k := by omega
    have hK' : k < (SkewGluing.span (lengthen P).cells : ℤ) := by omega
    have hflag := original_profile_proper_flag_words (lengthen P) hk0' hK'
    have hX : SkewGluing.Xw (lengthen P).cells k ≠ 1 := by
      intro h1
      obtain ⟨i, hi⟩ := hflag.1.mpr h1
      have hi' : (lengthen P).xi i.succ = k := hi
      rw [hxi] at hi'
      have := P.xi_strictAnti (Fin.succ_pos i)
      rw [← span_eq_xi_zero] at this
      omega
    have hY : SkewGluing.Yw (lengthen P).cells k ≠ 1 := by
      intro h1
      obtain ⟨i, hi⟩ := hflag.2.mpr h1
      have hi' : (lengthen P).zeta i.castSucc = k := hi
      rw [lengthen_zeta] at hi'
      have h2 := P.zeta_le_xi_succ i
      have := P.xi_strictAnti (Fin.succ_pos i)
      rw [← span_eq_xi_zero] at this
      omega
    refine ⟨?_, ?_⟩
    · have hb := SkewGluing.Yw_bit hW hk0 (by omega)
      rw [hs, SkewGluing.Yw_span hsP]
      rcases hb with h | h
      · rw [← hs]; exact h
      · exact absurd h hY
    · have hb := SkewGluing.Xw_bit hW hk0 (by omega)
      rcases hb with h | h
      · exact h
      · exact absurd h hX
  · simp only [hs, ite_false]
    have hk0' : 0 < k := by omega
    have hKP : k < (SkewGluing.span P.cells : ℤ) := by omega
    have hK' : k < (SkewGluing.span (lengthen P).cells : ℤ) := by omega
    have hfW := original_profile_proper_flag_words (lengthen P) hk0' hK'
    have hfP := original_profile_proper_flag_words P hk0' hKP
    refine ⟨hbitEq _ _ (SkewGluing.Yw_bit hW hk0 (by omega)) (SkewGluing.Yw_bit hP hk0 hk) ?_,
      hbitEq _ _ (SkewGluing.Xw_bit hW hk0 (by omega)) (SkewGluing.Xw_bit hP hk0 hk) ?_⟩
    · rw [← hfW.2, ← hfP.2]
      simp only [lengthen_zeta]
    · rw [← hfW.1, ← hfP.1]
      simp only [hxi]


section Compose

open SkewGluing

theorem slots_eq_of_port (x : SkewGluing.AttachCase) (s t f : ℤ) (P Q : SkewGluing.Diagram) (j : ℤ)
    (h : portDecode x s t f P j = portDecode x s t f Q j) :
    (∀ r ∈ holesB x s t, Xw P (j * f + r) = Xw Q (j * f + r)) ∧
      (∀ r ∈ holesA x s t, Yw P (j * f + r) = Yw Q (j * f + r)) := by
  revert h
  cases x <;> simp only [portDecode, holesA, holesB, Prod.mk.injEq, Finset.mem_singleton,
    Finset.mem_insert, Finset.notMem_empty] <;> intro h <;> constructor <;> intro r hr <;>
    (try rcases hr with rfl | rfl) <;> omega


/-- Two connected outer diagrams of spans `m` and `m + 1` whose closed words agree below block
`m` have composites with the same closed words at every coordinate below `m p`. -/
theorem compose_words_prefix {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D D' : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D)
    (hD' : SkewGluing.IsConnectedSkew D') (hspan : span D' = span D + 1)
    (hX : ∀ j : ℤ, 0 ≤ j → j < (span D : ℤ) → Xw D' j = Xw D j)
    (hY : ∀ j : ℤ, 0 ≤ j → j < (span D : ℤ) → Yw D' j = Yw D j) {k : ℤ} (hk0 : 0 ≤ k)
    (hk : k < (span D : ℤ) * ω.period) :
    Xw (ω.compose D') k = Xw (ω.compose D) k ∧ Yw (ω.compose D') k = Yw (ω.compose D) k := by
  have hpos := hω.period_pos
  have hwn : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hspD : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ := by
    rw [SkewGluing.MarkedInner.span_compose hD hω]; rfl
  have hspD' : (span (ω.compose D') : ℤ) = (span D' : ℤ) * ω.period + ω.widthZ := by
    rw [SkewGluing.MarkedInner.span_compose hD' hω]; rfl
  have hspan' : (span D' : ℤ) = span D + 1 := by exact_mod_cast hspan
  by_cases h0 : k = 0
  · subst h0; simp [Xw_zero, Yw_zero]
  have hk1 : 0 < k := by omega
  have hmp : 0 ≤ (span D : ℤ) * ω.period := by positivity
  have hkG : k ≤ (span (ω.compose D) : ℤ) := by omega
  have hkG' : k ≤ (span (ω.compose D') : ℤ) := by rw [hspD', hspan']; nlinarith
  have hnat : natPos ω.period (span D : ℤ) k = natPos ω.period (span D' : ℤ) k := by
    rw [natPos_of_le hpos hk1 hk.le, natPos_of_le hpos hk1 (by rw [hspan']; nlinarith)]
  have hj : k / ω.period < (span D : ℤ) := (Int.ediv_lt_iff_lt_mul hpos).mpr hk
  have hj0 : 0 ≤ k / ω.period := Int.ediv_nonneg hk0 hpos.le
  have hdec := Int.mul_ediv_add_emod k ω.period
  have hd2 : k / ω.period * ω.period + k % ω.period = k := by rw [mul_comm]; exact hdec
  have hport : portDecode ω.case s t ω.period (ω.compose D) (k / ω.period) =
      portDecode ω.case s t ω.period (ω.compose D') (k / ω.period) := by
    rw [hω.compose_ports hph hD _ hj0 hj.le,
      hω.compose_ports hph hD' _ hj0 (by rw [hspan']; omega)]
    simp only [Prod.mk.injEq]
    exact ⟨(hX _ hj0 hj).symm, (hY _ hj0 hj).symm⟩
  obtain ⟨hsX, hsY⟩ := slots_eq_of_port ω.case s t ω.period _ _ _ hport
  constructor
  · by_cases hs : k % ω.period ∈ holesB ω.case s t
    · have := hsX _ hs
      rw [hd2] at this
      exact this.symm
    · rw [(hω.compose_native hph hp hD' k hk0 hkG').1 hs,
        (hω.compose_native hph hp hD k hk0 hkG).1 hs, hnat]
  · by_cases hs : k % ω.period ∈ holesA ω.case s t
    · have := hsY _ hs
      rw [hd2] at this
      exact this.symm
    · rw [(hω.compose_native hph hp hD' k hk0 hkG').2 hs,
        (hω.compose_native hph hp hD k hk0 hkG).2 hs, hnat]

/-- **The lengthened chart shares the proper prefix.**  The composite of the row-lengthened profile
with a legal marked inner has the same closed words as the composite of the original profile at
every coordinate below `span P * period`; it is one period longer. -/
theorem lengthen_compose_words_prefix {n : ℕ} {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal)
    {s t : ℤ} (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (P : CornerGluing.Profile n) {k : ℤ}
    (hk0 : 0 ≤ k) (hk : k < (SkewGluing.span P.cells : ℤ) * ω.period) :
    SkewGluing.Xw (ω.compose (lengthen P).cells) k = SkewGluing.Xw (ω.compose P.cells) k ∧
      SkewGluing.Yw (ω.compose (lengthen P).cells) k = SkewGluing.Yw (ω.compose P.cells) k :=
  compose_words_prefix hω hph hp (CornerGluing.Profile.isConnectedSkew_cells P)
    (CornerGluing.Profile.isConnectedSkew_cells (lengthen P)) (span_lengthen P)
    (fun j hj hjs => by
      rw [(lengthen_words P hj hjs.le).2, if_neg hjs.ne])
    (fun j hj hjs => (lengthen_words P hj hjs.le).1) hk0 hk

end Compose

end SkewRestorationBash
