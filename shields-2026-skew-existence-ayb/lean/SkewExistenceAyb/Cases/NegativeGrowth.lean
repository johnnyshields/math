/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.NegativeGridded
import SkewExistenceAyb.Cases.NegativeEntry

/-!
# The restricted growth to a stable step (`subsec:negative-ages`)

The lists of `subsec:negative-ages` are the profiles of total `m + r + v`, `0 < v`, on the window
`[v, m]` of first indices.  A step `b` is stable when every list `0 < v < b` has period `b`, the
gridded class `bℤ` omitted when `b ∣ r + v`.  The modulus `l` is stable, and the growth from any
`h ∣ l` stops at a stable step that divides every stable multiple of `h` dividing `l`.
-/

namespace SkewExistenceAyb.Induction

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- **A stable step** of the profile lists: every list `0 < v < b` of total `m + r + v` has period
`b` on the window `[v, m]`, omitting the class `b ℤ` only when `b ∣ r + v`. -/
def Stable (X : ℕ → ℕ → HField) (m r b : ℕ) : Prop :=
  ∀ v, 0 < v → v < b → ∀ I I', v ≤ I → I ≤ m → v ≤ I' → I' ≤ m → (b : ℤ) ∣ (I' : ℤ) - I →
    (b ∣ r + v → ¬b ∣ I) → X I (m + r + v - I) = X I' (m + r + v - I')

/-- **The restricted growth**: from `h ∣ l`, lists of period `l` below `l` on a window of length at
least `l` reach a stable step `b`, `h ∣ b ∣ l`, which divides every stable `b'` with
`h ∣ b' ∣ l`. -/
theorem exists_stable_step {X : ℕ → ℕ → HField} {m r l h : ℕ} (l0 : 0 < l) (lm : 2 * l ≤ m)
    (top : Stable X m r l) (hl : h ∣ l) :
    ∃ b, h ∣ b ∧ b ∣ l ∧ Stable X m r b ∧
      ∀ b', h ∣ b' → b' ∣ l → Stable X m r b' → b ∣ b' := by
  -- the lists as functions on `ℤ`, by a representative in `[v, v + l)`
  have l0' : (0 : ℤ) < l := by exact_mod_cast l0
  let rep : ℕ → ℤ → ℕ := fun v x => v + ((x - v) % l).toNat
  let g : ℕ → ℤ → HField := fun v x => X (rep v x) (m + r + v - rep v x)
  have rep_spec : ∀ v x, v ≤ l → v ≤ rep v x ∧ rep v x ≤ m ∧ (l : ℤ) ∣ x - rep v x := by
    intro v x vl
    have h1 := Int.emod_nonneg (x - v) l0'.ne'
    have h2 := Int.emod_lt_of_pos (x - v) l0'
    refine ⟨by simp only [rep]; omega, by simp only [rep]; omega, ?_⟩
    have : ((rep v x : ℕ) : ℤ) = v + (x - v) % l := by
      simp only [rep]
      omega
    rw [this, show x - ((v : ℤ) + (x - v) % l) = (x - v) - (x - v) % l by ring]
    exact Int.dvd_self_sub_emod
  have gper : ∀ v x y, (l : ℤ) ∣ y - x → g v y = g v x := by
    intro v x y d
    have : rep v y = rep v x := by
      have e : (y - v) % l = (x - v) % l :=
        (Int.modEq_iff_dvd.2 (show (l : ℤ) ∣ (y - v) - (x - v) by
          rwa [sub_sub_sub_cancel_right]) : (x - v) ≡ (y - v) [ZMOD l]).symm
      simp only [rep, e]
    simp only [g, this]
  -- an entry of the window is the value of `g` at any representative of its class
  have gval : ∀ v I x, 0 < v → v < l → v ≤ I → I ≤ m → (l ∣ r + v → ¬l ∣ I) →
      (l : ℤ) ∣ x - I → g v x = X I (m + r + v - I) := by
    intro v I x v0 vl vI Im om d
    obtain ⟨r1, r2, r3⟩ := rep_spec v x vl.le
    have d' : (l : ℤ) ∣ (rep v x : ℤ) - I := by
      have := dvd_sub d r3
      rwa [show x - (I : ℤ) - (x - rep v x) = (rep v x : ℤ) - I by ring] at this
    exact (top v v0 vl I (rep v x) vI Im r1 r2 d' om).symm
  have omit_of : ∀ δ v I x : ℕ, δ ∣ l → (δ ∣ r + v → ¬(δ : ℤ) ∣ (x : ℤ)) → (l : ℤ) ∣ (x : ℤ) - I →
      (l ∣ r + v → ¬l ∣ I) := by
    intro δ v I x δl om d a c
    refine om (δl.trans a) ?_
    have h1 : (δ : ℤ) ∣ (x : ℤ) - I := (Int.natCast_dvd_natCast.2 δl).trans d
    have := dvd_add h1 (Int.natCast_dvd_natCast.2 (δl.trans c))
    rwa [sub_add_cancel] at this
  -- the periods of the lists below `δ`
  let P : ℕ → AddSubgroup ℤ := fun δ =>
    { carrier := {z | (δ : ℤ) ∣ z ∧ ∀ v x, 0 < v → v < δ → (δ ∣ r + v → ¬(δ : ℤ) ∣ x) →
        g v (x + z) = g v x}
      zero_mem' := ⟨dvd_zero _, fun v x _ _ _ => by rw [add_zero]⟩
      add_mem' := fun {a b} ha hb => ⟨dvd_add ha.1 hb.1, fun v x v0 vd om => by
        rw [← add_assoc, hb.2 v (x + a) v0 vd (fun c d => om c ((dvd_add_left ha.1).1 d)),
          ha.2 v x v0 vd om]⟩
      neg_mem' := fun {a} ha => ⟨dvd_neg.2 ha.1, fun v x v0 vd om => by
        have := ha.2 v (x + -a) v0 vd
          (fun c d => om c ((dvd_add_left (dvd_neg.2 ha.1)).1 d))
        rw [neg_add_cancel_right] at this
        exact this.symm⟩ }
  have mem_l : ∀ δ, δ ∣ l → (l : ℤ) ∈ P δ := fun δ δl =>
    ⟨Int.natCast_dvd_natCast.2 δl, fun v x _ _ _ => gper v x (x + l) (by simp)⟩
  -- a stable step is a period of the lists below any divisor of it
  have stable_mem : ∀ δ b', δ ∣ b' → b' ∣ l → Stable X m r b' → (b' : ℤ) ∈ P δ := by
    intro δ b' δb bl st
    have b0 := Nat.pos_of_dvd_of_pos bl l0
    have δ0 := Nat.pos_of_dvd_of_pos δb b0
    have δle := Nat.le_of_dvd b0 δb
    have ble := Nat.le_of_dvd l0 bl
    refine ⟨Int.natCast_dvd_natCast.2 δb, fun v x v0 vd om => ?_⟩
    obtain ⟨a1, a2, a3⟩ := rep_spec v x (by omega)
    obtain ⟨c1, c2, c3⟩ := rep_spec v (x + b') (by omega)
    have om' : b' ∣ r + v → ¬b' ∣ rep v x := by
      intro a c
      refine om (δb.trans a) ?_
      have h1 : (δ : ℤ) ∣ x - rep v x := (Int.natCast_dvd_natCast.2 (δb.trans bl)).trans a3
      have := dvd_add h1 (Int.natCast_dvd_natCast.2 (δb.trans c))
      rwa [sub_add_cancel] at this
    have d : (b' : ℤ) ∣ (rep v (x + b') : ℤ) - rep v x := by
      have h1 : (b' : ℤ) ∣ x - rep v x := (Int.natCast_dvd_natCast.2 bl).trans a3
      have h2 : (b' : ℤ) ∣ x + b' - rep v (x + b') := (Int.natCast_dvd_natCast.2 bl).trans c3
      have := dvd_add (dvd_sub h1 h2) (dvd_refl (b' : ℤ))
      rwa [show x - (rep v x : ℤ) - (x + b' - rep v (x + b')) + b'
        = (rep v (x + b') : ℤ) - rep v x by ring] at this
    exact (st v v0 (by omega) _ _ a1 a2 c1 c2 d om').symm
  have mem_stable : ∀ δ, δ ∣ l → (δ : ℤ) ∈ P δ → Stable X m r δ := by
    intro δ δl mem v v0 vd I I' vI Im vI' Im' d om
    have δle := Nat.le_of_dvd l0 δl
    have vl : v < l := by omega
    have om1 : l ∣ r + v → ¬l ∣ I := fun a c => om (δl.trans a) (δl.trans c)
    have om2 : l ∣ r + v → ¬l ∣ I' := fun a c => by
      refine om (δl.trans a) (Int.natCast_dvd_natCast.1 ?_)
      have := dvd_sub (Int.natCast_dvd_natCast.2 (δl.trans c)) d
      rwa [sub_sub_cancel] at this
    have mz : (I' : ℤ) - I ∈ P δ := by
      obtain ⟨k, hk⟩ := d
      rw [hk, mul_comm, ← smul_eq_mul]
      exact (P δ).zsmul_mem mem k
    have := mz.2 v I v0 vd (fun a c => om a (Int.natCast_dvd_natCast.1 c))
    rw [add_sub_cancel] at this
    rw [gval v I' I' v0 vl vI' Im' om2 (by simp), gval v I I v0 vl vI Im om1 (by simp)] at this
    exact this.symm
  have main : ∀ k δ, l - δ = k → h ∣ δ → δ ∣ l →
      (∀ b', h ∣ b' → b' ∣ l → Stable X m r b' → δ ∣ b') →
      ∃ b, h ∣ b ∧ b ∣ l ∧ Stable X m r b ∧
        ∀ b', h ∣ b' → b' ∣ l → Stable X m r b' → b ∣ b' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro δ hk hδ δl least
    by_cases st : Stable X m r δ
    · exact ⟨δ, hδ, δl, st, least⟩
    obtain ⟨d, hd⟩ := Int.subgroup_cyclic (P δ)
    rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hd
    have mem : ∀ z : ℕ, (z : ℤ) ∈ P δ ↔ d.natAbs ∣ z := fun z => by
      rw [hd, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]
    have self : (d.natAbs : ℤ) ∈ P δ := (mem _).2 dvd_rfl
    have dl : d.natAbs ∣ l := (mem _).1 (mem_l δ δl)
    have δd : δ ∣ d.natAbs := Int.natCast_dvd_natCast.1 self.1
    have ne : d.natAbs ≠ δ := fun e => st (mem_stable δ δl (e ▸ self))
    have d0 := Nat.pos_of_dvd_of_pos dl l0
    have δle := Nat.le_of_dvd d0 δd
    have dle := Nat.le_of_dvd l0 dl
    refine ih (l - d.natAbs) (by omega) d.natAbs rfl (hδ.trans δd) dl fun b' hb bl st' => ?_
    exact (mem _).1 (stable_mem δ b' (least b' hb bl st') bl st')
  exact main _ h rfl dvd_rfl hl fun b' hb _ _ => hb

namespace Data

variable {X Y : ℕ → ℕ → HField} {m n p q l r t M : ℕ}

/-- **The modulus `l` is stable** (`Data.profile_period`). -/
theorem stable_l (D : Data X Y m n p q l r t M)
    (G : ∀ w < q, ¬l ∣ r + w → Good X Y m n q l r M w) : Stable X m r l :=
  fun _ v0 vl _ _ vI Im vI' Im' dv om => D.profile_period G v0 vl vI Im vI' Im' dv om

/-- **The restricted growth from `h` to a stable `b`** (`subsec:negative-ages`). -/
theorem exists_stable (D : Data X Y m n p q l r t M)
    (G : ∀ w < q, ¬l ∣ r + w → Good X Y m n q l r M w) {h : ℕ} (hl : h ∣ l) :
    ∃ b, h ∣ b ∧ b ∣ l ∧ Stable X m r b ∧
      ∀ b', h ∣ b' → b' ∣ l → Stable X m r b' → b ∣ b' := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have := Nat.le_of_dvd q0 lq
  have := Nat.le_of_dvd p0 lp
  exact exists_stable_step l0 (by omega) (D.stable_l G) hl

end Data

/-- **The blanks, the `l`-period and the stable step on an entry** with `n < m`
(`subsec:negative-ages`): after further common changes of variable above the cost `r > 0`, once
`N - m - r < l`, the profiles below `l` have period `l`, both blanks `(r+v, c]`, `[v-η, -1]`
(`c = N - m`, `η = c - r`), and grow to a stable step.  The arrays agree with the given ones below
the totals `m + r` and `n + r`. -/
theorem exists_negative_blanks {F B : Diagram} {N m n Q t D q₀ p l₀ r k : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (data : Entry h m n Q t D q₀) (nm : n < m)
    (LD : LeadingData h m n p l₀ W) (pQ : p ∣ Q) (room : 2 * Q + p ≤ m) (tl : t < l₀)
    (q0l : q₀ ∣ l₀) {X' Y' : ℕ → ℕ → HField} (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    {f : ℤ → HField} (per : Periodic f k) (kq : k ∣ q₀) (rt : r + t < p) (mr : m + r ≤ N)
    (r0 : 0 < r)
    (lower : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < m + r → X' i j = 0)
    (slice : ∀ u w : ℕ, 0 < u → u < m + r → u + w = m + r → X' u w = f (-u)) :
    ∃ l, l ∣ q₀ ∧ (N < m + r + l → ∃ X'' Y'' : ℕ → ℕ → HField,
      Changed (ent h.xM) (ent h.turn.xM) X'' Y'' ∧
      (∀ i j, i + j < m + r → X'' i j = X' i j) ∧ (∀ i j, i + j < n + r → Y'' i j = Y' i j) ∧
      Data X'' Y'' m n p q₀ l r t N ∧
      (∀ v z, 0 < v → v < l → v < z → m + r + z ≤ N →
        X'' (r + z) (m + v - z) = 0 ∧ X'' (m + v - z) (r + z) = 0) ∧
      Stable X'' m r l ∧
      ∀ g, g ∣ l → ∃ b, g ∣ b ∧ b ∣ l ∧ Stable X'' m r b ∧
        ∀ b', g ∣ b' → b' ∣ l → Stable X'' m r b' → b ∣ b') := by
  obtain ⟨X₂, Y₂, l, -, eX, eY, N₂, main⟩ :=
    exists_negative_good data nm LD pQ room tl q0l ch per kq rt mr r0 lower slice
  refine ⟨l, N₂.gcd.dvd_q, fun eta => ?_⟩
  obtain ⟨X₃, Y₃, ch₃, a1, a2, D₃, good⟩ := main eta
  have window : ∀ z, m + r + z ≤ N → r + z ≤ m := fun z zN => by
    have q0 := D₃.facts.2.1
    have := Nat.le_of_dvd q0 D₃.gcd.dvd_q
    have := D₃.qt
    have := D₃.room
    omega
  refine ⟨X₃, Y₃, ch₃, fun i j ij => ?_, fun i j ij => ?_, D₃,
    fun v z v0 vl vz zM =>
      ⟨D₃.blank good v0 vl vz zM (window z zM), D₃.blank_skew good v0 vl vz zM (window z zM)⟩,
    D₃.stable_l good, fun g gl => D₃.exists_stable good gl⟩
  · rw [a1 i j ij, eX i j ij.le]
  · rw [a2 i j ij, eY i j ij.le]

end SkewExistenceAyb.Induction
