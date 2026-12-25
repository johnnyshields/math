/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Final
import SkewExistenceAyb.Slab.Three.Row

/-!
# Domains read on a window

The hypotheses of `lem:short-slab` on a domain of span `l` used only for its first `M` slabs: the
cuts of those slabs, the one cut before the last complete slab of the domain, the lists at the
positions of the window and at their reflections, and the slab comparisons of the window.  The
entries of reach larger than `c` then vanish or agree as they do on a whole domain, at starts
inside the window.
-/

namespace SkewExistenceAyb.Slab.Window

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab
  SkewExistenceAyb.Slab.Three SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' M M' e b c D : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- **The cuts of the window**: separated heads for the first `M` slabs, and the cut before the
last complete slab of the domain. -/
structure WCuts (F : Diagram) (l b c M : ℕ) : Prop where
  form : ∃ q, l = q * b + c
  one : 1 ≤ M
  room : M * b + c ≤ l
  before : ∀ i, 1 ≤ i → i ≤ M → IsCut F (i * b - 1)
  after : ∀ i, i ≤ M → i * b + c < l → IsCut F (i * b + c)
  far : IsCut F (l - b)

/-- Separated heads on the whole domain give those of every window. -/
theorem wcuts_of_headCuts (H : HeadCuts F l b c) (hb : 0 < b) (hl : l = M * b + c) {N : ℕ}
    (N1 : 1 ≤ N) (NM : N ≤ M) : WCuts F l b c N := by
  have le : ∀ i ≤ M, i * b + c ≤ l := fun i hi => by
    have := Nat.mul_le_mul_right b hi
    omega
  have bl : b + c ≤ l := by
    have := le 1 (by omega)
    omega
  exact
    { form := H.form
      one := N1
      room := le N NM
      before := fun i i1 iN => H.before i i1 (le i (by omega))
      after := fun i _ hi => H.after i hi
      far := (H.fixed hb bl).2 }

/-- The lists `eq:slab-period` at the positions of the window and at their reflections. -/
def ReadsNear (B : Board HField) (b : ℕ) (r : ZMod b) (Q : ℕ → ZMod b → HField) (W : ℕ) :
    Prop :=
  ∀ u < b, ∀ i ≤ B.l, i ≤ W ∨ B.l ≤ i + W → u ≤ i + B.e → i + B.e ≤ B.l + u →
    ¬(0 < u ∧ r + u = 0 ∧ (i : ZMod b) = 0) → B.arm u i = Q u ((i : ZMod b) - u)

theorem readsNear_of_readsOff {B : Board HField} {r : ZMod b} {Q : ℕ → ZMod b → HField}
    (R : ReadsOff B b r Q) (W : ℕ) : ReadsNear B b r Q W :=
  fun u hu i il _ f1 f2 ex => R u hu i il f1 f2 ex

/-- The entries of reach larger than `c` of the slabs of the windows agree. -/
def SlabsAgreeW (B B' : Board HField) (b c M M' : ℕ) : Prop :=
  ∀ j j' x y : ℕ, j < M → j' < M' → c < x → y < b → x + c < y →
    B.ent (j * b + x : ℕ) (j * b + y : ℕ) = B'.ent (j' * b + x : ℕ) (j' * b + y : ℕ)

/-- An entry of reach `r > c` starting in the window and not inside one slab crosses a head
cut. -/
theorem ent_cross_w (H : WCuts F l b c M) (hc : c < b) {x r : ℤ} (hr : c < r) (h0 : 0 ≤ x + r)
    (win : x < (M * b + c : ℕ)) (cross : x % b ≤ c ∨ (b : ℤ) ≤ x % b + r) :
    (h.board e hreach).ent x (x + r) = 0 := by
  by_cases neg : x < 0
  · exact board_ent_outside (Or.inl neg)
  by_cases out : (l : ℤ) < x + r
  · exact board_ent_outside (Or.inr out)
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y := ⟨x.toNat, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s := ⟨r.toNat, by omega⟩
  have hdm := Nat.div_add_mod' y b
  have hmod := Nat.mod_lt y (show 0 < b by omega)
  set q := y / b
  set ρ := y % b with hρ
  have cross' : ρ ≤ c ∨ b ≤ ρ + s := by
    rcases cross with a | a
    · left
      rw [← Int.natCast_emod] at a
      omega
    · right
      rw [← Int.natCast_emod] at a
      omega
  have e1 : (y : ℤ) + s = ((y + s : ℕ) : ℤ) := by push_cast; ring
  rw [e1]
  have yW : y < M * b + c := by exact_mod_cast win
  have qM : q ≤ M := by
    by_contra c'
    have := Nat.mul_le_mul_right b (show M + 1 ≤ q by omega)
    rw [Nat.succ_mul] at this
    omega
  by_cases hρc : ρ ≤ c
  · exact board_ent_cut (H.after q qM (by omega)) (by omega) (by omega) (by omega)
  have hb' : b ≤ ρ + s := by omega
  have qlt : q < M := by
    by_contra c'
    have : q = M := by omega
    rw [this] at hdm
    omega
  have cut := H.before (q + 1) (Nat.le_add_left 1 q) qlt
  have p1 : y ≤ (q + 1) * b - 1 := by
    rw [Nat.succ_mul]
    omega
  have p2 : (q + 1) * b - 1 < y + s := by
    rw [Nat.succ_mul]
    omega
  exact board_ent_cut cut p1 p2 (by omega)

/-- **Entries of reach larger than `c` agree**, at starts congruent modulo `b` inside the
windows. -/
theorem ent_high_eq_w (H : WCuts F l b c M) (H' : WCuts F' l' b c M') (hc : c < b)
    (slabs : SlabsAgreeW (h.board e hreach) (h'.board e hreach') b c M M') {x x' r : ℤ}
    (res : (x : ZMod b) = x') (hr : c < r) (h0 : 0 ≤ x + r) (h0' : 0 ≤ x' + r)
    (win : x < (M * b : ℕ)) (win' : x' < (M' * b : ℕ)) :
    (h.board e hreach).ent x (x + r) = (h'.board e hreach').ent x' (x' + r) := by
  have hmod : x % (b : ℤ) = x' % b := (ZMod.intCast_eq_intCast_iff' _ _ _).1 res
  have hb : (0 : ℤ) < b := by omega
  by_cases cross : x % b ≤ c ∨ (b : ℤ) ≤ x % b + r
  · rw [ent_cross_w H hc hr h0 (by push_cast at win ⊢; omega) cross,
      ent_cross_w H' hc hr h0' (by push_cast at win' ⊢; omega) (hmod ▸ cross)]
  have m0 := Int.emod_nonneg x hb.ne'
  have high : (c : ℤ) < x % b := not_le.1 fun z => cross (Or.inl z)
  have slab : ∀ (N : ℕ) (y : ℤ), y % b = x % b → 0 ≤ y + r → y < (N * b : ℕ) →
      ∃ j : ℕ, y = j * b + x % b ∧ j < N := by
    intro N y hy y0 yroom
    have hd := Int.mul_ediv_add_emod y b
    rw [hy] at hd
    have q0 : 0 ≤ y / (b : ℤ) := by
      by_contra neg
      have : (b : ℤ) * (y / b) ≤ b * (-1) := mul_le_mul_of_nonneg_left (by omega) hb.le
      have := Int.emod_lt_of_pos x hb
      have e2 : (y : ℤ) < 0 := by omega
      have : x % (b : ℤ) = y % b := hy.symm
      have : ¬((b : ℤ) ≤ x % b + r) := fun z => cross (Or.inr z)
      omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, y / (b : ℤ) = j := ⟨_, (Int.toNat_of_nonneg q0).symm⟩
    rw [hj, mul_comm] at hd
    refine ⟨j, hd.symm, ?_⟩
    have h1 : (j : ℤ) * b < (N : ℤ) * b := by
      push_cast at yroom
      omega
    exact_mod_cast lt_of_mul_lt_mul_right h1 hb.le
  obtain ⟨j, hj, le⟩ := slab M x rfl h0 win
  obtain ⟨j', hj', le'⟩ := slab M' x' hmod.symm h0' win'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, x % (b : ℤ) = ρ := ⟨_, (Int.toNat_of_nonneg m0).symm⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s := ⟨r.toNat, by omega⟩
  have lt : x % (b : ℤ) + s < b := not_le.1 fun z => cross (Or.inr z)
  have H1 := slabs j j' ρ (ρ + s) le le' (by omega) (by omega) (by omega)
  have a1 : x = ((j * b + ρ : ℕ) : ℤ) := by rw [hj, hρ]; push_cast; ring
  have a2 : x' = ((j' * b + ρ : ℕ) : ℤ) := by rw [hj', hρ]; push_cast; ring
  have a3 : x + s = ((j * b + (ρ + s) : ℕ) : ℤ) := by rw [a1]; push_cast; ring
  have a4 : x' + s = ((j' * b + (ρ + s) : ℕ) : ℤ) := by rw [a2]; push_cast; ring
  rw [a3, a4, a1, a2]
  exact H1

/-- No entry of reach at least `b + c + 1 - D` starts in the window, when each of its slabs is cut
at distance at least `D` from both ends. -/
theorem long_w (H : WCuts F l b c M) (hc : c < b) (D0 : D < b)
    (cuts : ∀ j, j < M → ∃ v, D ≤ v ∧ v + D ≤ b ∧ IsCut F (j * b + v + c))
    (x r : ℤ) (hr : (b : ℤ) + c + 1 - D ≤ r) (win : x < (M * b : ℕ)) :
    (h.board e hreach).ent x (x + r) = 0 := by
  by_cases neg : x < 0
  · exact board_ent_outside (Or.inl neg)
  by_cases out : (l : ℤ) < x + r
  · exact board_ent_outside (Or.inr out)
  have rc : (c : ℤ) < r := by omega
  by_cases cross : x % b ≤ c ∨ (b : ℤ) ≤ x % b + r
  · exact ent_cross_w H hc rc (by omega) (by push_cast at win ⊢; omega) cross
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y := ⟨x.toNat, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s := ⟨r.toNat, by omega⟩
  have hdm := Nat.div_add_mod' y b
  set j := y / b
  set ρ := y % b with hρ
  have ρc : c < ρ := by
    have : ¬((y : ℤ) % b ≤ c) := fun h => cross (Or.inl h)
    rw [← Int.natCast_emod, ← hρ] at this
    omega
  have ρs : ρ + s < b := by
    have : ¬((b : ℤ) ≤ (y : ℤ) % b + s) := fun h => cross (Or.inr h)
    rw [← Int.natCast_emod, ← hρ] at this
    omega
  have jM : j < M := by
    by_contra c'
    have := Nat.mul_le_mul_right b (show M ≤ j by omega)
    have : y < M * b := by exact_mod_cast win
    omega
  obtain ⟨v, v1, v2, cut⟩ := cuts j jM
  have c1 : ρ ≤ v + c := by omega
  have c2 : v + c < ρ + s := by omega
  rw [show (y : ℤ) + s = ((y + s : ℕ) : ℤ) by push_cast; ring]
  exact board_ent_cut cut (by omega) (by omega) (by omega)

/-- The cuts of the window at the positions of residue `c`. -/
theorem WCuts.at_residue (H : WCuts F l b c M) (hc : c < b) {q : ℕ} (hq : (q : ZMod b) = c)
    (ql : q < l) (win : q ≤ M * b + c) : IsCut F q := by
  have h1 : q % b = c := by
    rw [CharP.natCast_eq_natCast (ZMod b) b] at hq
    exact Eq.trans hq (Nat.mod_eq_of_lt hc)
  have h2 := Nat.div_add_mod' q b
  rw [h1] at h2
  have iM : q / b ≤ M := by
    by_contra c'
    have := Nat.mul_le_mul_right b (show M + 1 ≤ q / b by omega)
    rw [Nat.succ_mul] at this
    omega
  have := H.after (q / b) iM (by omega)
  rwa [h2] at this

/-- The slab `j` of the window is a window of the word. -/
theorem slabWindow_w (H : WCuts F l b c M) (hF : IsConnectedSkew F) (hl : span F = l)
    (hc : c < b) (j : ℕ) (hj : j < M) : Window hF hl (j * b + c) (b - c - 1) := by
  have le := Nat.mul_le_mul_right b (show j + 1 ≤ M by omega)
  rw [Nat.succ_mul] at le
  have room := H.room
  have e : j * b + c + (b - c - 1) = (j + 1) * b - 1 := by
    rw [Nat.succ_mul]
    omega
  refine ⟨by omega, sep_of_isCut _ _ (H.after j (by omega) (by omega)), sep_of_isCut _ _ ?_⟩
  rw [e]
  exact H.before (j + 1) (by omega) hj

/-- The letters below `b` of the weight do not involve the high variables. -/
theorem dh_wS_low_w {A : Diagram} (hA : IsConnectedSkew A) {L : ℕ} (hL : span A = L)
    (hb : 0 < b) (bl : b ≤ L) (cut : IsCut A (b - 1)) (far : IsCut A (L - b)) {m : ℕ+}
    (hm : b ≤ (m : ℕ)) {k : ℕ} (hk : k < b) : dh m (coeff k (SkewExistenceAyb.wS hA)) = 0 := by
  have rcut : IsCut (rotate A) (b - 1) := by
    exact isCut_rotate hA hL (p := L - b) (q := b - 1) (by omega) far
  rw [SkewExistenceAyb.wS, PowerSeries.coeff_mul]
  change dhHom m _ = 0
  rw [map_sum]
  refine sum_eq_zero fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  change dh m (coeff p.1 (uS hA) * coeff p.2 (uS (isConnectedSkew_rotate hA))) = 0
  rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, dh_mul,
    dh_uA_low hA cut hb hm (by omega),
    dh_uA_low (isConnectedSkew_rotate hA) rcut hb hm (by omega), zero_mul, mul_zero, add_zero]

end SkewExistenceAyb.Slab.Window
