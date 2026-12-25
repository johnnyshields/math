/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.Assembly
import SkewExistenceAyb.SortForm.Classes

/-!
# The static form of a sorted pair

`subsec:reverse-sort`.  `A → B` is coequal with ratio on the `p`-grid and `D`, `E` are its sorted
words, on a common template of pitch `f`, a multiple of the even number `p`.  With the receiver
residue `r₁` odd, the donor residue `r₂` and the selected phases even, the bundle `StaticForm`
holds with its `zero` field proved: the donors are the classes of the moved positions, their lists
record where the sort moved a bit, and `S` is the aligned ratio of `D → E`
(`staticForm_of_sort`).

The last donor age of every class is asked to be below the number `M` of ages.  This holds for the
same-horizon sort when `N % f < r₁` (`lastAge_lt`).
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids SkewExistenceAyb.Induction

/-- For the same-horizon sort with `N % f < r₁` every class ends before the last age. -/
theorem lastAge_lt {M f w p r₁ r₂ c : ℕ} (M0 : 0 < M) (r₂p : r₂ < p) (pf : p ∣ f) (wr : w < r₁)
    (hc : c ∈ classes p f r₁) : lastAge (M * f + w) f p r₂ 0 c < M := by
  rw [classes, mem_filter, mem_range] at hc
  obtain ⟨cf, cp⟩ := hc
  have p0 : 0 < p := by omega
  have r1c : r₁ ≤ c := cp ▸ Nat.mod_le _ _
  obtain ⟨m, hm⟩ := pf
  have part : partner p r₂ 0 c < f := by
    have h1 : c / p < m := (Nat.div_lt_iff_lt_mul p0).2 (by rw [mul_comm]; omega)
    have h2 : (c / p + 1) * p ≤ m * p := Nat.mul_le_mul_right p h1
    rw [add_mul, one_mul, mul_comm m] at h2
    rw [partner, Nat.add_zero]
    omega
  have h1 : (M * f + w - c) / f < M := by
    refine (Nat.div_lt_iff_lt_mul (by omega)).2 ?_
    have : f ≤ M * f := Nat.le_mul_of_pos_left f M0
    omega
  rw [lastAge, Nat.div_eq_of_lt part]
  omega

/-- A coefficient of `G · sortOp x` below `M` depends on `G` and `x` below `M` only. -/
theorem coeff_mul_sortOp_congr {R : Type*} [CommRing R] (b : R⟦X⟧) (wA wB : ℕ → ℤ)
    {G G' x x' : R⟦X⟧} {M n : ℕ} (n_lt : n < M) (hG : (X : R⟦X⟧) ^ M ∣ G - G')
    (hx : (X : R⟦X⟧) ^ M ∣ x - x') :
    coeff n (G * sortOp b wA wB x) = coeff n (G' * sortOp b wA wB x') := by
  have gj : ∀ j ≤ n, coeff j G = coeff j G' := fun j hj => by
    rw [← sub_eq_zero, ← map_sub]
    exact X_pow_dvd_iff.1 hG j (by omega)
  have xj : ∀ j ≤ n, coeff j x = coeff j x' := fun j hj => by
    rw [← sub_eq_zero, ← map_sub]
    exact X_pow_dvd_iff.1 hx j (by omega)
  have sj : ∀ j ≤ n, coeff j (sortOp b wA wB x) = coeff j (sortOp b wA wB x') := fun j hj => by
    rw [coeff_sortOp, coeff_sortOp]
    refine sum_congr rfl fun y hy => ?_
    rw [mem_range] at hy
    rw [xj y (by omega)]
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun q hq => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hq
  rw [gj q.1 (by omega), sj q.2 (by omega)]

set_option maxHeartbeats 600000 in
-- the statement carries the whole chart of the sorted pair
/-- **The static form of a sorted pair**, `eq:inverse-sort` included.

`A → B` is coequal with ratio on the `p`-grid, `p` even; `r₁` is odd and `r₂` even; `D`, `E` are
the sorted words, of span `N = M f + w` with `p ∣ f`.  `(D, E)` is on a common template of pitch
`f` with outers `F`, `G`, whose selected slots are `pY`, at an even phase at most `w`, and
`pX = (X, w)`.  `P'` is the first period of `E^*`.  `c₀` is a class whose donor residue is not
selected and has a constantly occupied head in `D`, with `V_{P'}` nonzero at its turned residue.

Then `StaticForm` holds for the classes of the moved positions: the donors `Γ`, and the one class
possibly on the selected slot `pY` in the separate term. -/
theorem staticForm_of_sort {A B D E F G : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) (co : cellSchur A = cellSchur B)
    {N p r₁ r₂ e f w M : ℕ} (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (same : ∀ t, p * t + r₁ < N ↔ p * (t + e) + r₂ < N)
    (grid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit A .Y ((k / p - e) * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit B .Y ((k / p - e) * p + r₁)) (bit B .Y k)
      else bit B .Y k)
    (evenp : Even p) (odd₁ : Odd r₁) (even₂ : Even r₂) (pf : p ∣ f) (hf : f ≠ 0) (hw : w < f)
    (hN : N = M * f + w) (M0 : 0 < M) (sF : span F = M) (sG : span G = M)
    (hco : cellSchur F = cellSchur G) {pY : Label × ℕ} (hpY : pY.2 ≤ w)
    (hne : pY ≠ (Label.X, w)) (evenY : Even pY.2) (evenw : Even w)
    (portD : ∀ j ≤ M, bit D pY.1 (j * f + pY.2) = bit F .Y j ∧
      bit D .X (j * f + w) = bit F .X j)
    (portE : ∀ j ≤ M, bit E pY.1 (j * f + pY.2) = bit G .Y j ∧
      bit E .X (j * f + w) = bit G .X j)
    (off : ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ (Label.X, w) → ∃ c : ℤ,
      ∀ k ≤ M * f + w, k % f = r → bit D l k = c ∧ bit E l k = c)
    {P' : Diagram} (hP : IsConnectedSkew P') (sP : span P' = f)
    (pre : ∀ k < f, wordX P' k = wordX (rotate E) k ∧ wordY P' k = wordY (rotate E) k)
    (eX : ∀ j < f, wordX (rotate E) j = 1 → ∀ a, a * f + j < span (rotate E) →
      wordX (rotate E) (a * f + j) = 1)
    (eY : ∀ s < f, wordY (rotate E) s = 0 → ∀ a, a * f + s ≤ span (rotate E) →
      wordY (rotate E) (a * f + s) = 0)
    (ages : ∀ c ∈ classes p f r₁, lastAge N f p r₂ e c < M)
    {c₀ : ℕ} (hc₀ : c₀ ∈ classes p f r₁) (unsel : (Label.Y, donorRes f p r₂ e c₀) ≠ pY)
    (occ₀ : bit D .Y (donorRes f p r₂ e c₀) = 1) (nz : vA hP (turnedRes N f c₀) ≠ 0) :
    ∃ (S : HField⟦X⟧) (Γ : Finset ℕ) (wAs wBs : ℕ → ℤ) (hs : ℕ), c₀ ∈ Γ ∧
      Γ ⊆ classes p f r₁ ∧ (∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD))) ∧
      Nonempty (StaticForm Γ c₀ S (classList A N f p r₁ r₂ e) (classList B N f p r₁ r₂ e)
        (lastAge N f p r₂ e) wAs wBs hs) := by
  classical
  have p0 : 0 < p := by omega
  have f0 : 0 < f := Nat.pos_of_ne_zero hf
  have fN : f ≤ N := by
    have : f ≤ M * f := Nat.le_mul_of_pos_left f M0
    omega
  have evenf : Even f := by
    obtain ⟨m, hm⟩ := pf
    rw [hm]
    exact evenp.mul_right m
  have cDE := (sort_coequal_shift hA hB hD hE co sA sD sE r₁p r₂p ne r₁0 r₂0 end₁ end₂ same grid
    DX EX DY EY).1
  have sD' : span D = M * f + w := sD.trans hN
  have sE' : span E = M * f + w := sE.trans hN
  -- the residues of a class
  have cls : ∀ c ∈ classes p f r₁, c < f ∧ c % p = r₁ := fun c hc => by
    rwa [classes, mem_filter, mem_range] at hc
  have dlt : ∀ c, donorRes f p r₂ e c < f := fun c => Nat.mod_lt _ f0
  have vlt : ∀ c, turnedRes N f c < f := fun c => Nat.mod_lt _ f0
  have dp : ∀ c, donorRes f p r₂ e c % p = r₂ := fun c => by
    rw [donorRes, Nat.mod_mod_of_dvd _ pf, partner, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt r₂p]
  have dinj : ∀ c ∈ classes p f r₁, ∀ c' ∈ classes p f r₁,
      donorRes f p r₂ e c = donorRes f p r₂ e c' → c = c' := by
    intro c hc c' hc' h
    have J : ∀ x ∈ classes p f r₁, partner p r₂ e x + r₁ = x + (e * p + r₂) := fun x hx => by
      have h1 := Nat.div_add_mod' x p
      rw [(cls x hx).2] at h1
      rw [partner, add_mul]
      omega
    have m1 : partner p r₂ e c ≡ partner p r₂ e c' [MOD f] := h
    have m2 := m1.add_right r₁
    rw [J c hc, J c' hc'] at m2
    have m3 := Nat.ModEq.add_right_cancel' _ m2
    have := Nat.mod_eq_of_lt (cls c hc).1
    have := Nat.mod_eq_of_lt (cls c' hc').1
    unfold Nat.ModEq at m3
    omega
  set Γ := (classes p f r₁).filter (fun c => (Label.Y, donorRes f p r₂ e c) ≠ pY) with hΓ
  have mem₀ : c₀ ∈ Γ := mem_filter.2 ⟨hc₀, unsel⟩
  have dY : ∀ c, (Label.Y, donorRes f p r₂ e c) ≠ (Label.X, w) := fun c h => by
    exact absurd (Prod.ext_iff.1 h).1 (by simp)
  -- the class possibly on the selected slot
  obtain ⟨cs, csum⟩ : ∃ cs : Option ℕ,
      (∀ c, c ∈ cs ↔ c ∈ classes p f r₁ ∧ (Label.Y, donorRes f p r₂ e c) = pY) := by
    by_cases h : ∃ c ∈ classes p f r₁, (Label.Y, donorRes f p r₂ e c) = pY
    · obtain ⟨c, hc, hs⟩ := h
      refine ⟨some c, fun c' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
      · obtain rfl : c = c' := Option.mem_some_iff.1 h'
        exact ⟨hc, hs⟩
      · refine Option.mem_some_iff.2 (dinj c hc c' h'.1 ?_)
        exact (Prod.ext_iff.1 (hs.trans h'.2.symm)).2
    · exact ⟨none, fun c => ⟨fun h' => (Option.not_mem_none _ h').elim,
        fun h' => (h ⟨c, h'.1, h'.2⟩).elim⟩⟩
  set wAs : ℕ → ℤ := cs.elim 0 (classList A N f p r₁ r₂ e) with hwAs
  set wBs : ℕ → ℤ := cs.elim 0 (classList B N f p r₁ r₂ e) with hwBs
  set hs : ℕ := cs.elim 0 (lastAge N f p r₂ e) with hhs
  set vs : Fin f := ⟨turnedRes N f (cs.getD 0), vlt _⟩ with hvs
  have donor : ∀ c ∈ Γ, 0 < ((Label.Y, donorRes f p r₂ e c) : Label × ℕ).2 ∧
      donorRes f p r₂ e c < f ∧ Even (donorRes f p r₂ e c) ∧
      (Label.Y, donorRes f p r₂ e c) ≠ pY ∧ (Label.Y, donorRes f p r₂ e c) ≠ (Label.X, w) := by
    intro c hc
    have pos : 0 < donorRes f p r₂ e c := by
      refine Nat.pos_of_ne_zero fun h => ?_
      have := dp c
      rw [h, Nat.zero_mod] at this
      omega
    refine ⟨pos, dlt c, ?_, (mem_filter.1 hc).2, dY c⟩
    have ep : Even (partner p r₂ e c) := (evenp.mul_left _).add even₂
    rw [donorRes, Nat.even_iff, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.1 evenf),
      ← Nat.even_iff]
    exact ep
  have occ : ∀ a < M, bit D .Y (a * f + donorRes f p r₂ e c₀) = 1 := by
    intro a ha
    obtain ⟨c, hc⟩ := off .Y _ (dlt c₀) unsel (dY c₀)
    have le : a * f + donorRes f p r₂ e c₀ ≤ M * f + w := by
      have : (a + 1) * f ≤ M * f := Nat.mul_le_mul_right f ha
      have := dlt c₀
      rw [add_mul, one_mul] at *
      omega
    have h0 := (hc (donorRes f p r₂ e c₀) (by
      have : f ≤ M * f := Nat.le_mul_of_pos_left f M0
      have := dlt c₀
      omega) (Nat.mod_eq_of_lt (dlt c₀))).1
    rw [(hc _ le (by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (dlt c₀)])).1, ← h0, occ₀]
  have odd₀ : Odd (turnedRes N f c₀) := by
    have c0 := cls c₀ hc₀
    have oc : Odd c₀ := by
      have h1 := Nat.div_add_mod' c₀ p
      rw [c0.2] at h1
      rw [← h1]
      exact (evenp.mul_left _).add_odd odd₁
    have : Even (M * f) := evenf.mul_left M
    have en : Even N := hN ▸ this.add evenw
    have od : Odd (N - c₀) := Nat.Even.sub_odd (by omega) en oc
    rw [turnedRes, Nat.odd_iff, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.1 evenf), ← Nat.odd_iff]
    exact od
  have fixed : ∀ l r, r < f → Odd r → FixedSlot D f l r := by
    intro l r hr odd
    have n1 : (l, r) ≠ pY := fun h => by
      have : r = pY.2 := (Prod.ext_iff.1 h).2
      exact Nat.not_even_iff_odd.2 odd (this ▸ evenY)
    have n2 : (l, r) ≠ (Label.X, w) := fun h => by
      have : r = w := (Prod.ext_iff.1 h).2
      exact Nat.not_even_iff_odd.2 odd (this ▸ evenw)
    obtain ⟨c, hc⟩ := off l r hr n1 n2
    exact ⟨c, fun k hk h => (hc k (by omega) h).1⟩
  obtain ⟨S, Q, Φ, rel, Qs, Φcong, -, PF, form⟩ := exists_staticForm hD hE hF hG cDE hf hw sD' sE'
    sF sG hco (pY := pY) (pX := (.X, w)) hpY le_rfl hne evenY evenw portD portE off fixed hP sP pre
    eX eY (Γ := Γ) (γ₀ := c₀) mem₀ (fun c => (.Y, donorRes f p r₂ e c))
    (fun a ha b hb h => dinj a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 (Prod.ext_iff.1 h).2)
    donor occ (fun c => ⟨turnedRes N f c, vlt c⟩) vs odd₀ nz (ps := pY) (.inl rfl)
    (classList A N f p r₁ r₂ e) (classList B N f p r₁ r₂ e) (lastAge N f p r₂ e)
    (ages c₀ hc₀) wAs wBs hs
  have rel' : ∀ k ≤ N, uA hE k = coeff k (expand f hf S * mk (uA hD)) := fun k hk =>
    rel k (by omega)
  refine ⟨S, Γ, wAs, wBs, hs, mem₀, filter_subset _ _, rel', form ?_⟩
  -- `eq:inverse-sort`
  have main := inverse_sort_operator hA hB hD hE co sA sD sE r₁p r₂p ne r₁0 r₂0 end₁ end₂ same
    grid DX EX DY EY cDE pf fN hf S rel'
  have hE' := isConnectedSkew_rotate hE
  have Qphase : (X : HField⟦X⟧) ^ M ∣ Q - phase f (mk (uA hE')) 0 := by
    rw [X_pow_dvd_iff]
    intro j hj
    have z : signal hE' .Y 0 = 1 := signal_zero hE' .Y
    rw [map_sub, Qs j hj, coeff_phase, coeff_mk, stream, coeff_mk]
    change signal hE' .Y (j * f + (w - w)) / signal hE' .Y (w - w) - uA hE' (j * f + 0) = 0
    rw [Nat.sub_self, z, div_one, Nat.add_zero]
    exact sub_self (uA hE' (j * f))
  have opposed : ∀ u : Fin f, (X : HField⟦X⟧) ^ M ∣
      Q * Φ u - phase f (mk (vA hE')) u := fun u => by
    have e : Q * Φ u - phase f (mk (vA hE')) u
        = (Q - phase f (mk (uA hE')) 0) * Φ u
          - (phase f (mk (vA hE')) u - Φ u * phase f (mk (uA hE')) 0) := by ring
    rw [e]
    exact dvd_sub (Qphase.mul_right _) (Φcong u)
  have slot : ∀ r, (X : HField⟦X⟧) ^ M ∣ slotSeries hD f M .Y r - phase f (mk (uA hD)) r := by
    intro r
    rw [X_pow_dvd_iff]
    intro j hj
    rw [map_sub, slotSeries, coeff_mk, ite_eq_left hj, coeff_phase, coeff_mk, sub_eq_zero]
    rfl
  -- each class term, on the static series
  have term : ∀ c ∈ classes p f r₁, ∀ x : HField⟦X⟧,
      (X : HField⟦X⟧) ^ M ∣ x - phase f (mk (uA hD)) (donorRes f p r₂ e c) →
      coeff (lastAge N f p r₂ e c) (Q * Φ ⟨turnedRes N f c, vlt c⟩
          * sortOp S (classList A N f p r₁ r₂ e c) (classList B N f p r₁ r₂ e c) x)
        = coeff (lastAge N f p r₂ e c) (phase f (mk (vA hE')) (turnedRes N f c)
          * sortOp S (classList A N f p r₁ r₂ e c) (classList B N f p r₁ r₂ e c)
            (phase f (mk (uA hD)) (donorRes f p r₂ e c))) := fun c hc x hx =>
    coeff_mul_sortOp_congr S _ _ (ages c hc) (opposed _) hx
  have donors : ∀ c ∈ Γ, (X : HField⟦X⟧) ^ M ∣
      slotSeries hD f M pY.1 pY.2 * staticSlot hD f M pY.1 pY.2 .Y (donorRes f p r₂ e c)
        - phase f (mk (uA hD)) (donorRes f p r₂ e c) := by
    intro c hc
    have := dvd_add (PF c hc) (slot (donorRes f p r₂ e c))
    rwa [sub_add_sub_cancel] at this
  rw [inverseSum]
  refine Eq.trans ?_ main
  rw [← sum_filter_add_sum_filter_not (classes p f r₁)
      (fun c => (Label.Y, donorRes f p r₂ e c) ≠ pY)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun c hc => ?_) ?_
  · exact term c (mem_filter.1 hc).1 _ (donors c hc)
  have rest : (classes p f r₁).filter (fun c => ¬(Label.Y, donorRes f p r₂ e c) ≠ pY)
      = cs.toFinset := by
    ext c
    rw [mem_filter, Option.mem_toFinset, csum, not_not]
  rw [rest]
  rcases hcs : cs with _ | c
  · have z : ∀ x : HField⟦X⟧, sortOp S 0 0 x = 0 := fun x => by
      ext n
      rw [coeff_sortOp]
      simp
    simp [hwAs, hwBs, hcs, z]
  · have hc := (csum c).1 (by rw [hcs]; rfl)
    have l : pY.1 = .Y := by rw [← hc.2]
    have r : pY.2 = donorRes f p r₂ e c := by rw [← hc.2]
    have v : vs = ⟨turnedRes N f c, vlt c⟩ := by
      simp only [hvs, hcs, Option.getD_some]
    have x : (X : HField⟦X⟧) ^ M ∣ slotSeries hD f M pY.1 pY.2
        - phase f (mk (uA hD)) (donorRes f p r₂ e c) := by
      rw [l, r]
      exact slot _
    rw [Option.toFinset_some, sum_singleton, v]
    simp only [hwAs, hwBs, hhs, hcs, Option.elim_some]
    exact term c hc.1 _ x

end SkewExistenceAyb.PhaseCoords.SortForm
