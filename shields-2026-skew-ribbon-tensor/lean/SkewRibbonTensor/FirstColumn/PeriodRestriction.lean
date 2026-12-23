/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.FirstColumn.PrefixOps

/-!
# Truncating periodic columns

A word of period `h` has the same cyclic periods on a positive prefix whose length is divisible
by `h` (`subsec:shortening`). The word itself need not be binary.
-/

namespace SkewRibbonTensor.FirstColumn

private theorem HasCyclicPeriod.eq_of_mod_eq {m h : ℕ} {C : Fin m → ℤ}
    (hh : 0 < h) (hm : 0 < m) (hp : HasCyclicPeriod m C h)
    {i j : Fin m} (hij : i.val % h = j.val % h) : C i = C j := by
  have hrepr : ∀ k (hk : k < m), C ⟨k, hk⟩ = C ⟨k % h, (Nat.mod_le k h).trans_lt hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hlt : k < h
      · exact congrArg C (Fin.ext (Nat.mod_eq_of_lt hlt).symm)
      · have hle : h ≤ k := Nat.le_of_not_gt hlt
        have hsub : k - h < k := Nat.sub_lt (hh.trans_le hle) hh
        have hs : k - h + h = k := Nat.sub_add_cancel hle
        have hstep := hp hm ⟨k - h, hsub.trans hk⟩
        simp only [hs, Nat.mod_eq_of_lt hk] at hstep
        have hmod : (k - h) % h = k % h := (Nat.add_mod_right (k - h) h).symm.trans
          (congrArg (· % h) hs)
        exact hstep.trans ((ih _ hsub (hsub.trans hk)).trans (congrArg C (Fin.ext hmod)))
  exact (hrepr i.val i.isLt).trans ((congrArg C (Fin.ext hij)).trans (hrepr j.val j.isLt).symm)

/-- Restricting a word to any positive integral number of complete blocks of length `h`
preserves and reflects every cyclic period. -/
theorem hasCyclicPeriod_truncate_iff {m n h p : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hh : 0 < h)
    (hhm : h ∣ m) (hhn : h ∣ n) {C : Fin m → ℤ} (hC : HasCyclicPeriod m C h) :
    HasCyclicPeriod n (fun i => C (i.castLE hnm)) p ↔ HasCyclicPeriod m C p := by
  have hm : 0 < m := hn.trans_le hnm
  have hsmall : h ≤ n := Nat.le_of_dvd hn hhn
  constructor
  · intro hp _ i
    let j : Fin n := ⟨i.val % h, (Nat.mod_lt _ hh).trans_le hsmall⟩
    have hstart : C (j.castLE hnm) = C i :=
      hC.eq_of_mod_eq hh hm (by simp [j])
    have hend : C ⟨(i.val + p) % m, Nat.mod_lt _ hm⟩ =
        C ((⟨(j.val + p) % n, Nat.mod_lt _ hn⟩ : Fin n).castLE hnm) := by
      apply hC.eq_of_mod_eq hh hm
      change ((i.val + p) % m) % h = ((i.val % h + p) % n) % h
      rw [Nat.mod_mod_of_dvd _ hhm, Nat.mod_mod_of_dvd _ hhn, Nat.mod_add_mod]
    exact hend.trans ((hp hn j).trans hstart)
  · intro hp _ i
    have hend : C ((⟨(i.val + p) % n, Nat.mod_lt _ hn⟩ : Fin n).castLE hnm) =
        C ⟨(i.val + p) % m, Nat.mod_lt _ hm⟩ := by
      apply hC.eq_of_mod_eq hh hm
      change ((i.val + p) % n) % h = ((i.val + p) % m) % h
      rw [Nat.mod_mod_of_dvd _ hhn, Nat.mod_mod_of_dvd _ hhm]
    exact hend.trans (hp hm (i.castLE hnm))

/-- Reversing a word preserves every cyclic period. -/
theorem HasCyclicPeriod.reverse {m p : ℕ} {C : Fin m → ℤ} (hp : HasCyclicPeriod m C p) :
    HasCyclicPeriod m (fun i => C ⟨m - 1 - i.val, by have := i.isLt; omega⟩) p := by
  intro hm i
  have hi := i.isLt
  have hmod := Nat.mod_lt (i.val + p) hm
  let j : Fin m := ⟨m - 1 - (i.val + p) % m, by omega⟩
  have hsum := Nat.mod_add_div (i.val + p) m
  have hadd : j.val + p = (m - 1 - i.val) + m * ((i.val + p) / m) := by
    change m - 1 - (i.val + p) % m + p = (m - 1 - i.val) + m * ((i.val + p) / m)
    omega
  have hdst : (j.val + p) % m = m - 1 - i.val := by
    rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact (hp hm j).symm.trans (congrArg C (Fin.ext hdst))

/-- Reversal commutes with taking a prefix of whole period blocks, including when the prefix
contains just one block. -/
theorem HasCyclicPeriod.truncate_reverse_eq {m n h : ℕ} {C : Fin m → ℤ}
    (hC : HasCyclicPeriod m C h) (hh : 0 < h) (hnm : n ≤ m) (hhm : h ∣ m) (hhn : h ∣ n)
    (i : Fin n) :
    C ⟨m - 1 - i.val, by have := i.isLt; omega⟩ =
      C ⟨n - 1 - i.val, by have := i.isLt; omega⟩ := by
  have hi := i.isLt
  apply hC.eq_of_mod_eq hh (by omega)
  change (m - 1 - i.val) % h = (n - 1 - i.val) % h
  have hsub : m - 1 - i.val = n - 1 - i.val + (m - n) := by omega
  obtain ⟨k, hk⟩ := Nat.dvd_sub hhm hhn
  rw [hsub, hk, Nat.add_mul_mod_self_left]

end SkewRibbonTensor.FirstColumn
