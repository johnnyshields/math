/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkBoard
import SkewRestorationBash.Exit.MultipleCapBoard
import SkewRestorationBash.Exit.MultipleBottomCap
import SkewRestorationBash.PureCellSynchronization

/-!
# The link, the top cap and the bottom cap of actual records

Two blocks `s_a..e_a` and `s_b..e_b` of the profile of the mate, with `e_a < s_b`, are the earlier
and the later occurrences of the link of `MultipleLinkBoard`.  A block of `JT(I, C)` is linked
inside, `C_k ≤ I_{k+1}`, and `C` is strictly decreasing, so every flag of a block after its first
carries a nonempty interior row.  Only the first flag of the earlier block needs its row nonempty
as a hypothesis; the later block's first flag is the deleted row and is not constrained.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

section Blocks

variable {m : ℕ} (P : SkewGluing.Profile m)

/-- Inside a block, `ζ_k ≤ ξ_{k+2}` for consecutive flags. -/
theorem block_zeta_le_xi {s e : Fin m}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {k : ℕ} (hk : k + 2 < m + 1)
    (h1 : s.val ≤ k) (h2 : k < e.val) : P.zeta ⟨k, by omega⟩ ≤ P.xi ⟨k + 2, hk⟩ :=
  hb.linked k (by omega) h1 h2

/-- Inside a block, every flag after the first carries a nonempty interior row. -/
theorem block_zeta_lt_xi {s e : Fin m}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {j : ℕ} (hj : j + 1 < m + 1)
    (h1 : s.val < j) (h2 : j ≤ e.val) : P.zeta ⟨j, by omega⟩ < P.xi ⟨j + 1, hj⟩ := by
  have hk : (j - 1) + 2 < m + 1 := by omega
  have h := block_zeta_le_xi P hb hk (by omega) (by omega)
  have hlt : P.zeta ⟨j, by omega⟩ < P.zeta ⟨j - 1, by omega⟩ :=
    P.zeta_strictAnti (Fin.mk_lt_mk.mpr (by omega))
  have e1 : j - 1 + 2 = j + 1 := by omega
  have e2 : P.xi ⟨j - 1 + 2, hk⟩ = P.xi ⟨j + 1, hj⟩ := by congr 1; exact Fin.ext e1
  exact lt_of_lt_of_le hlt (e2 ▸ h)

/-- **The link of two consecutive records.** -/
theorem linkHyps_of_records {sa ea sb eb : Fin m}
    (hba : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) sa ea)
    (hbb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) sb eb) (hlt : ea.val < sb.val)
    (hgen : P.zeta ⟨sa.val, by omega⟩ < P.xi ⟨sa.val + 1, by omega⟩) :
    LinkHyps P sa.val ea.val sb.val (eb.val - sa.val - 1) := by
  have ha := hba.le
  have hb := hbb.le
  have hea := ea.isLt
  have heb := eb.isLt
  refine ⟨ha, hlt, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro j hj h1 h2
    by_cases hF : j = sa.val
    · subst hF; exact hgen
    · exact block_zeta_lt_xi P hba hj (by omega) (by omega)
  · intro j hj h1 h2
    exact block_zeta_lt_xi P hbb hj h1 (by omega)
  · intro j hj h1 h2
    exact block_zeta_le_xi P hba hj h1 (by omega)
  · intro j hj h1 h2
    exact block_zeta_le_xi P hbb hj (by omega) (by omega)

/-- **The top cap of the first record.** -/
theorem capHyps_of_record {s e : Fin m}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) :
    CapHyps P s.val e.val := by
  have hs := hb.le
  refine ⟨hs, e.isLt, ?_, ?_⟩
  · intro j hj h1 h2
    exact block_zeta_lt_xi P hb hj h1 h2
  · intro j hj h1 h2
    exact block_zeta_le_xi P hb hj h1 (by omega)

/-- **The bottom cap of the last record.**  Its first flag needs its row nonempty. -/
theorem botCapHyps_of_record {s e : Fin m} {n' : ℕ} (hm : s.val + n' + 1 = m)
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hgen : P.zeta ⟨s.val, by omega⟩ < P.xi ⟨s.val + 1, by omega⟩) :
    BotCapHyps P s.val e.val n' := by
  have hs := hb.le
  refine ⟨hm, hs, e.isLt, ?_, ?_⟩
  · intro j hj h1 h2
    by_cases hF : j = s.val
    · subst hF; exact hgen
    · exact block_zeta_lt_xi P hb hj (by omega) (by omega)
  · intro j hj h1 h2
    exact block_zeta_le_xi P hb hj h1 (by omega)

end Blocks

end SkewRestorationBash
