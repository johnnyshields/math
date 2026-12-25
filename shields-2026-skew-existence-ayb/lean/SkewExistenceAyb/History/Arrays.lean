/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Later
import SkewExistenceAyb.History.Splits

/-!
# The leading score of the linked equations, from the data of an entry

With a unit `s ∣ p` of the visible support, `a = m / s`, `q = Q / s` and `P = p / s`, the leading
score `A_{a,y}` is the first diagonal of `X` at `y s`.  The data of an entry give every condition
on it used by the linked equations, except the repetition of its sites with `q`.
-/

namespace SkewExistenceAyb.History

open SkewExistenceAyb SkewExistenceAyb.Classification SkewExistenceAyb.Induction SkewGluing

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N} {W : ℤ → HField}

/-- The leading score `A_{a,y}` in units of `s`. -/
noncomputable def leadScore (h : Coequal F B N) (m s y : ℕ) : HField :=
  if 0 < y ∧ y < m / s then diagList (ent h.xM) m (y * s) else 0

/-- **The leading score from the data.** -/
theorem leadScore_facts (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) {s : ℕ} (s0 : 0 < s) (sp : s ∣ p) :
    0 < p / s ∧ 0 < Q / s ∧ p / s ∣ Q / s ∧ p / s ∣ m / s ∧ 2 * (Q / s) + p / s ≤ m / s ∧
      (∀ y, leadScore h m s y ≠ 0 → 0 < y ∧ y < m / s ∧ p / s ∣ y) ∧
      (∀ y, 0 < y → y < m / s → leadScore h m s (m / s - y) = -leadScore h m s y) ∧
      leadScore h m s (m / s - Q / s) ≠ 0 ∧
      ((∀ y, 0 < y → y < Q / s → leadScore h m s y ≠ 0 → leadScore h m s (y + Q / s) ≠ 0) →
        ∀ f : ℤ → HField, Function.Periodic f (Q / s : ℕ) →
          (∀ y, Q / s ≤ y → leadScore h m s y ≠ 0 →
            Function.Periodic f ((m / s : ℕ) - (y : ℤ))) →
          Function.Periodic f (p / s : ℕ)) ∧
      AddSubgroup.closure {z : ZMod (m / s / (p / s)) | ∃ i, i < m / s / (p / s) ∧
        leadScore h m s (i * (p / s)) ≠ 0 ∧ (i : ZMod (m / s / (p / s))) = z} = ⊤ := by
  have p0 := LD.p_pos
  obtain ⟨P, hP⟩ := sp
  have P0 : 0 < P := Nat.pos_of_ne_zero fun c => by
    rw [c, mul_zero] at hP
    omega
  obtain ⟨c, hc⟩ := pQ
  obtain ⟨M, hM⟩ := LD.p_dvd
  have eP : p / s = P := by rw [hP, Nat.mul_div_cancel_left _ s0]
  have eq : Q / s = P * c := by rw [hc, hP, mul_assoc, Nat.mul_div_cancel_left _ s0]
  have ea : m / s = P * M := by rw [hM, hP, mul_assoc, Nat.mul_div_cancel_left _ s0]
  have zero := h.diagList_zero mN
  have Q0 : 0 < Q := by
    refine Nat.pos_of_ne_zero fun c0 => data.activeX ?_
    have := zero
    rw [diagList, ite_eq_left (Nat.zero_le m), Nat.sub_zero] at this
    rwa [c0, Nat.sub_zero]
  have c0 : 0 < c := Nat.pos_of_ne_zero fun z => by
    rw [z, mul_zero] at hc
    omega
  have Qm : Q < m := by omega
  have qs : Q / s * s = Q := by rw [eq, mul_comm, ← mul_assoc, ← hP, ← hc]
  have as : m / s * s = m := by rw [ea, mul_comm, ← mul_assoc, ← hP, ← hM]
  -- a nonzero diagonal entry is a proper multiple of `p`
  have supp : ∀ k, diagList (ent h.xM) m k ≠ 0 → 0 < k ∧ k < m ∧ p ∣ k := by
    intro k hk
    have km : k ≤ m := by
      by_contra c
      exact hk (by rw [diagList, ite_eq_right c])
    have k0 : k ≠ 0 := fun c => hk (c ▸ zero)
    have k1 : k ≠ m := fun c => hk (c ▸ h.diagList_top (m := m) mN)
    have mem : (k : ℤ) ∈ Function.support (intList (diagList (ent h.xM) m)) := by
      rw [Function.mem_support, intList, ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast]
      exact hk
    have d := AddSubgroup.subset_closure mem
    rw [LD.gen, SetLike.mem_coe, Int.mem_zmultiples_iff] at d
    exact ⟨by omega, by omega, Int.natCast_dvd_natCast.1 d⟩
  have active : ∀ y, leadScore h m s y ≠ 0 →
      (0 < y ∧ y < m / s) ∧ diagList (ent h.xM) m (y * s) ≠ 0 := by
    intro y hy
    unfold leadScore at hy
    split_ifs at hy with c
    · exact ⟨c, hy⟩
    · exact absurd rfl hy
  have value : ∀ y, 0 < y → y < m / s → leadScore h m s y = diagList (ent h.xM) m (y * s) :=
    fun y y0 ya => ite_eq_left ⟨y0, ya⟩
  have skew : ∀ y, 0 < y → y < m / s → leadScore h m s (m / s - y) = -leadScore h m s y := by
    intro y y0 ya
    have le : y * s ≤ m := as ▸ Nat.mul_le_mul_right s ya.le
    rw [value _ (by omega) (by omega), value y y0 ya, Nat.sub_mul, as]
    exact h.diagList_odd le
  have mem_supp : ∀ x ∈ Function.support (intList (diagList (ent h.xM) m)),
      ∃ k : ℕ, x = k ∧ diagList (ent h.xM) m k ≠ 0 := by
    intro x hx
    rw [Function.mem_support, intList] at hx
    split_ifs at hx with c
    · exact ⟨x.toNat, by omega, hx⟩
    · exact absurd rfl hx
  have pmem : (p : ℤ) ∈ AddSubgroup.closure
      (Function.support (intList (diagList (ent h.xM) m))) := by
    rw [LD.gen]
    exact AddSubgroup.mem_zmultiples _
  -- multiples of `s` which are sites
  have site : ∀ k, diagList (ent h.xM) m k ≠ 0 →
      ∃ y, k = y * s ∧ 0 < y ∧ y < m / s ∧ leadScore h m s y ≠ 0 := by
    intro k hk
    obtain ⟨k0, km, pk⟩ := supp k hk
    have sk : s ∣ k := (Dvd.intro P hP.symm).trans pk
    have e : k / s * s = k := Nat.div_mul_cancel sk
    have y0 : 0 < k / s := Nat.div_pos (Nat.le_of_dvd k0 sk) s0
    have ya : k / s < m / s := Nat.lt_of_mul_lt_mul_right (e.trans_lt (km.trans_eq as.symm))
    refine ⟨k / s, e.symm, y0, ya, ?_⟩
    rw [value _ y0 ya, e]
    exact hk
  have eM : m / s / (p / s) = M := by rw [ea, eP, Nat.mul_div_cancel_left _ P0]
  refine ⟨eP ▸ P0, eq ▸ Nat.mul_pos P0 c0, eP ▸ eq ▸ dvd_mul_right _ _,
    eP ▸ ea ▸ dvd_mul_right _ _, ?_, fun y hy => ?_, skew, ?_, fun repeats f per act => ?_, ?_⟩
  · rw [eP]
    refine Nat.le_of_mul_le_mul_right ?_ s0
    rw [add_mul, mul_assoc, qs, as, mul_comm P, ← hP]
    exact low
  · obtain ⟨⟨y0, ya⟩, d⟩ := active y hy
    obtain ⟨-, -, pk⟩ := supp _ d
    rw [hP, mul_comm y] at pk
    exact ⟨y0, ya, eP ▸ (Nat.mul_dvd_mul_iff_left s0).1 pk⟩
  · have qa : Q / s < m / s := Nat.lt_of_mul_lt_mul_right (a := s) (by rw [qs, as]; exact Qm)
    have q0 : 0 < Q / s := eq ▸ Nat.mul_pos P0 c0
    rw [skew _ q0 qa, value _ q0 qa, qs, neg_ne_zero, diagList, ite_eq_left Qm.le]
    exact data.activeX
  · let G : AddSubgroup ℤ :=
      { carrier := {c | Function.Periodic f c}
        zero_mem' := fun x => by rw [add_zero]
        add_mem' := fun a b => a.add_period b
        neg_mem' := fun a => a.neg }
    have actG : ∀ y, leadScore h m s y ≠ 0 → ((m / s : ℕ) - (y : ℤ)) ∈ G := by
      intro y hy
      by_cases c : Q / s ≤ y
      · exact act y c hy
      have y0 := (active y hy).1.1
      have r := repeats y y0 (by omega) hy
      have ya := (active _ r).1.2
      have := Function.Periodic.add_period (act (y + Q / s) (by omega) r) per
      rwa [show ((m / s : ℕ) : ℤ) - ((y + Q / s : ℕ) : ℤ) + ((Q / s : ℕ) : ℤ)
        = (m / s : ℕ) - (y : ℤ) by rw [Nat.cast_add]; ring] at this
    have yG : ∀ y, leadScore h m s y ≠ 0 → (y : ℤ) ∈ G := by
      intro y hy
      obtain ⟨y0, ya⟩ := (active y hy).1
      have m' : leadScore h m s (m / s - y) ≠ 0 := by
        rw [skew y y0 ya]
        exact neg_ne_zero.2 hy
      have := actG _ m'
      rwa [show ((m / s : ℕ) : ℤ) - ((m / s - y : ℕ) : ℤ) = y by
        rw [Nat.cast_sub ya.le]; ring] at this
    have le : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m)))
        ≤ G.map (AddMonoidHom.mulLeft (s : ℤ)) := by
      rw [AddSubgroup.closure_le]
      intro x hx
      obtain ⟨k, rfl, hk⟩ := mem_supp x hx
      obtain ⟨y, rfl, -, -, hy⟩ := site k hk
      exact ⟨y, yG y hy, by simp [mul_comm]⟩
    obtain ⟨g, gG, hg⟩ := le pmem
    have : g = ((p / s : ℕ) : ℤ) := by
      have s0' : (s : ℤ) ≠ 0 := by exact_mod_cast s0.ne'
      refine mul_left_cancel₀ s0' ?_
      rw [eP, ← Nat.cast_mul, ← hP]
      exact hg
    exact this ▸ gG
  · rw [eM]
    set C := AddSubgroup.closure {z : ZMod M | ∃ i, i < M ∧ leadScore h m s (i * (p / s)) ≠ 0 ∧
      (i : ZMod M) = z} with hC
    let H : AddSubgroup ℤ := (C.comap (Int.castAddHom (ZMod M))).map
      (AddMonoidHom.mulLeft (p : ℤ))
    have le : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) ≤ H := by
      rw [AddSubgroup.closure_le]
      intro x hx
      obtain ⟨k, rfl, hk⟩ := mem_supp x hx
      obtain ⟨k0, km, pk⟩ := supp k hk
      obtain ⟨i, rfl⟩ := pk
      have iM : i < M := Nat.lt_of_mul_lt_mul_left (km.trans_eq hM)
      have iP : i * P < m / s := by
        rw [ea, mul_comm P]
        exact Nat.mul_lt_mul_of_pos_right iM P0
      have i0 : 0 < i := Nat.pos_of_mul_pos_left k0
      have val : leadScore h m s (i * (p / s)) ≠ 0 := by
        rw [eP, value _ (Nat.mul_pos i0 P0) iP, mul_assoc, mul_comm P, ← hP, mul_comm i]
        exact hk
      refine ⟨i, ?_, by simp⟩
      exact AddSubgroup.subset_closure ⟨i, iM, val, by simp⟩
    obtain ⟨g, gC, hg⟩ := le pmem
    have g1 : g = 1 := by
      have p0' : (p : ℤ) ≠ 0 := by exact_mod_cast p0.ne'
      refine mul_left_cancel₀ p0' ?_
      rw [mul_one]
      exact hg
    have one : (1 : ZMod M) ∈ C := by
      have : (Int.castAddHom (ZMod M)) g ∈ C := gC
      simpa [g1] using this
    have : NeZero M := ⟨fun c => by
      rw [c, mul_zero] at hM
      omega⟩
    refine top_le_iff.1 fun z _ => ?_
    have mem := AddSubgroup.nsmul_mem _ one z.val
    rwa [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at mem

/-- **The table bounds of a regular split**: the fields `H_lo`, `H_hi`, `B_le` and `length` of the
linked equations, with `H = l - ⌊(N - σ)/s⌋` and `B = ⌊(N - τ)/s⌋`. -/
theorem regular_bounds {s n' e v l' τ σ R γ : ℤ} (h : RegularSplit s n' e v l' τ σ R γ) :
    -1 ≤ l' - (n' + e - σ) / s ∧ l' - (n' + e - σ) / s ≤ 1 ∧ (n' + e - τ) / s ≤ l' + 1 ∧
      R - 1 ≤ (n' + e - τ) / s - (l' - (n' + e - σ) / s) + 1 := by
  have a := h.start_bounds
  have b := h.end_bound
  exact ⟨a.1, a.2, by omega, h.length.1⟩

end SkewExistenceAyb.History
