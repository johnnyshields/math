/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricELoop
import SkewRestorationBash.OrdinaryZeroPencil

/-!
# The remote zero graph on actual interior indices

The nonzero levels of the specialized defect have no one-sided boundary.
Modular arithmetic is used only after every move in a level is checked
against an actual positive derivative stride, including the reflected lag
for a wrapped residue move. The original missing grid zero is never tested.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

private theorem remote_least_period {A : Type*} (f : ℕ → A) {M : ℕ}
    (hM : 0 < M) (hper : ∀ i, f (i + M) = f i) :
    ∃ g, 0 < g ∧ g ∣ M ∧ g ≤ M ∧
      (∀ t, (∀ i, f (i + t) = f i) → g ∣ t) ∧
      ∀ i j, i % g = j % g → f i = f j := by
  classical
  let P (p : ℕ) := 0 < p ∧ ∀ i, f (i + p) = f i
  have hExists : ∃ p, P p := ⟨M, hM, hper⟩
  let g := Nat.find hExists
  obtain ⟨hg, hG⟩ := Nat.find_spec hExists
  have hRep (i k : ℕ) : f (i + g * k) = f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i + g * (k + 1) = (i + g * k) + g by ring, hG, ih]
  have hRem (i : ℕ) : f i = f (i % g) := by
    calc
      f i = f (i % g + g * (i / g)) := congrArg f (Nat.mod_add_div i g).symm
      _ = f (i % g) := hRep _ _
  have hDiv (t : ℕ) (ht : ∀ i, f (i + t) = f i) : g ∣ t := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hne
    have hPr : P (t % g) := ⟨Nat.pos_of_ne_zero hne, fun i => calc
      f (i + t % g) = f ((i + t % g) + g * (t / g)) := (hRep _ _).symm
      _ = f (i + t) := by rw [Nat.add_assoc, Nat.mod_add_div]
      _ = f i := ht i⟩
    exact (not_le_of_gt (Nat.mod_lt t hg)) (Nat.find_min' hExists hPr)
  refine ⟨g, hg, hDiv M hper, Nat.find_min' hExists ⟨hM, hper⟩, hDiv, ?_⟩
  intro i j he
  rw [hRem i, hRem j, he]

private theorem remote_mod_add (x t M : ℕ) : (x % M + t) % M = (x + t) % M := by
  rw [Nat.add_mod (x % M) t M, Nat.mod_mod, ← Nat.add_mod]

private theorem remote_cycle_subset_period (A : ℕ → Prop) {m M : ℕ} (hM : 0 < M)
    (hStep : ∀ i < M, A i → A ((i + m) % M)) :
    ∀ n, A ((n + m) % M) = A (n % M) := by
  have hN (n : ℕ) (hn : A (n % M)) (k : ℕ) : A ((n + k * m) % M) := by
    induction k with
    | zero => simpa only [Nat.zero_mul, Nat.add_zero] using hn
    | succ k ih =>
      have h := hStep ((n + k * m) % M) (Nat.mod_lt _ hM) ih
      rw [remote_mod_add] at h
      simpa only [Nat.succ_mul, Nat.add_assoc] using h
  intro n
  apply propext
  constructor
  · intro h
    have he := hN (n + m) h (M - 1)
    have hr : n + m + (M - 1) * m = n + M * m := by
      calc
        _ = n + (M - 1 + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ M)]
    rwa [hr, Nat.add_mul_mod_self_left] at he
  · intro h
    simpa only [Nat.one_mul] using hN n h 1

private theorem remote_mod_dvd {M g t : ℕ} (hgM : g ∣ M) (hgt : g ∣ t) (x : ℕ) :
    ((x + t) % M) % g = x % g := by
  rw [Nat.mod_mod_of_dvd _ hgM]
  obtain ⟨k, rfl⟩ := hgt
  rw [Nat.add_mul_mod_self_left]

private theorem remote_level_forward
    {M m : ℕ} (hM : 0 < M) (S A : ℕ → Prop)
    (hInside : ∀ t, S t → 0 < t ∧ t < M)
    (hTurn : ∀ t, S t → S (M - t))
    (hm : S m) (hMin : ∀ t, S t → m ≤ t)
    (hA : ∀ i, A i → 0 < i ∧ i < M) (hDisj : ∀ i, A i → ¬ S i)
    (hEnter : ∀ i k, 0 < i → i < k → k < M → S (k - i) → A k → ¬ S i → A i)
    (hNoExit : ∀ i k, i < k → k < M → S (k - i) → A i → A k) :
    ∀ i t, A i → S t → A ((i + t) % M) := by
  obtain ⟨hm₀, hmM⟩ := hInside m hm
  have hMinStep (i : ℕ) (_ : i < M) (hi : A i) : A ((i + m) % M) := by
    obtain ⟨hi₀, hiM⟩ := hA i hi
    rcases lt_trichotomy (i + m) M with hp | he | hp
    · rw [Nat.mod_eq_of_lt hp]
      exact hNoExit i (i + m) (by omega) hp (by simpa only [Nat.add_sub_cancel_left] using hm) hi
    · have hi' : i = M - m := by omega
      exact ((hDisj i hi) (hi' ▸ hTurn m hm)).elim
    · let k := i + m - M
      have hk : 0 < k ∧ k < m ∧ k < i := by dsimp [k]; omega
      have hk' : k < M := hk.2.1.trans hmM
      have hM' : i + m = M + k := by dsimp [k]; omega
      rw [hM', Nat.add_mod_left, Nat.mod_eq_of_lt hk']
      apply hEnter k i hk.1 hk.2.2 hiM _ hi
      · exact fun hs => (not_le_of_gt hk.2.1) (hMin _ hs)
      · rw [show i - k = M - m by dsimp [k]; omega]
        exact hTurn m hm
  let f (i : ℕ) := A (i % M)
  have hf (i : ℕ) : f (i + M) = f i := by dsimp only [f]; rw [Nat.add_mod_right]
  obtain ⟨g, hg, hgM, _, hdiv, hEq⟩ := remote_least_period f hM hf
  have hgm : g ∣ m := hdiv m (remote_cycle_subset_period A hM hMinStep)
  have hgm' := Nat.le_of_dvd hm₀ hgm
  have hPosA (i : ℕ) (hi : A i) : 0 < i % g := by
    by_contra! h
    have hiM := (hA i hi).2
    have hZ : i % g = 0 % g := by simp; omega
    have hf' := hEq i 0 hZ
    dsimp only [f] at hf'
    rw [Nat.mod_eq_of_lt hiM, Nat.zero_mod] at hf'
    exact (Nat.lt_irrefl _ ((hA 0 (hf' ▸ hi)).1))
  intro i t hi ht
  let r := i % g
  have hr₀ : 0 < r := hPosA i hi
  have hrt : r < g := Nat.mod_lt _ hg
  have htg : t ≤ M - m := by
    have h := hMin (M - t) (hTurn t ht)
    have htM := (hInside t ht).2
    omega
  have hiM := (hA i hi).2
  have hrM : r < M := by omega
  have hAr : A r := by
    have he := hEq i r (by change r = r % g; rw [Nat.mod_eq_of_lt hrt])
    dsimp only [f] at he
    rw [Nat.mod_eq_of_lt hiM, Nat.mod_eq_of_lt hrM] at he
    exact he ▸ hi
  have hrT : r + t < M := by omega
  have hArT : A (r + t) := hNoExit r (r + t) (by have := (hInside t ht).1; omega)
    hrT (by simpa only [Nat.add_sub_cancel_left] using ht) hAr
  have hEqR : (i + t) % g = (r + t) % g := (remote_mod_add i t g).symm
  have he := hEq (i + t) (r + t) hEqR
  dsimp only [f] at he
  rw [Nat.mod_eq_of_lt hrT] at he
  exact he.symm ▸ hArT

private theorem remote_reflected_step {M i t : ℕ}
    (hi : 0 < i) (hiM : i < M) (ht : 0 < t) (htM : t < M) (hNe : i + t ≠ M) :
    (M - i + (M - t)) % M = M - ((i + t) % M) := by
  rcases lt_or_gt_of_ne hNe with h | h
  · rw [Nat.mod_eq_of_lt h,
      show M - i + (M - t) = M + (M - (i + t)) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  · let r := i + t - M
    have hr : r < M := by dsimp [r]; omega
    rw [show i + t = M + r by dsimp [r]; omega, Nat.add_mod_left, Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt (show M - i + (M - t) < M by omega)]
    dsimp [r]
    omega

private theorem remote_level_backward
    {M m : ℕ} (hM : 0 < M) (S A : ℕ → Prop)
    (hInside : ∀ t, S t → 0 < t ∧ t < M)
    (hTurn : ∀ t, S t → S (M - t))
    (hm : S m) (hMin : ∀ t, S t → m ≤ t)
    (hA : ∀ i, A i → 0 < i ∧ i < M) (hDisj : ∀ i, A i → ¬ S i)
    (hExit : ∀ i k, 0 < i → i < k → k < M → S (k - i) → A i → ¬ S k → A k)
    (hNoEnter : ∀ i k, 0 < i → i < k → S (k - i) → A k → A i) :
    ∀ i t, A i → S t → A ((i + t) % M) := by
  let R (i : ℕ) := A (M - i)
  have hRB (i : ℕ) (hi : R i) : 0 < i ∧ i < M := by
    have h := hA _ hi
    omega
  have hRS (i : ℕ) (hi : R i) (hs : S i) : False := hDisj _ hi (hTurn _ hs)
  have hRC (i k : ℕ) (hi : 0 < i) (hik : i < k) (hkM : k < M)
      (hS : S (k - i)) (hk : R k) (hni : ¬ S i) : R i := by
    have hb : S (M - i - (M - k)) := by rwa [show M - i - (M - k) = k - i by omega]
    apply hExit (M - k) (M - i) (by omega) (by omega) (by omega) hb hk
    intro hν
    have hb' := hTurn _ hν
    rw [show M - (M - i) = i by omega] at hb'
    exact hni hb'
  have hRo (i k : ℕ) (hik : i < k) (hkM : k < M) (hS : S (k - i)) (hi : R i) : R k := by
    have hi₀ := (hRB i hi).1
    have hb : S (M - i - (M - k)) := by rwa [show M - i - (M - k) = k - i by omega]
    exact hNoEnter (M - k) (M - i) (by omega) (by omega) hb hi
  have hF := remote_level_forward hM S R hInside hTurn hm hMin hRB hRS hRC hRo
  intro i t hi ht
  obtain ⟨hi₀, hiM⟩ := hA i hi
  obtain ⟨ht₀, htM⟩ := hInside t ht
  have hne : i + t ≠ M := by
    intro he
    apply hDisj i hi
    rw [show i = M - t by omega]
    exact hTurn t ht
  have hRi : R (M - i) := by
    change A (M - (M - i))
    rwa [show M - (M - i) = i by omega]
  have he := hF (M - i) (M - t) hRi (hTurn t ht)
  rw [remote_reflected_step hi₀ hiM ht₀ htM hne] at he
  change A (M - (M - ((i + t) % M))) at he
  rw [show M - (M - ((i + t) % M)) = (i + t) % M by have := Nat.mod_lt (i + t) hM; omega] at he
  exact he

/-- The EZZ level-set graph returns a common period dividing the original
whole length and every genuine asymmetric site. No vertex at grid zero is
used in any test. A zero value is assigned there only after closure, to
read out the least positive common period of the extended defect. -/
theorem ordinary_remote_zero_graph_period {K : Type*} [Field K] {d M : ℕ}
    (δ : ℕ → K) (X : ℕ → Matrix (Fin d) (Fin d) K) (P V : Matrix (Fin d) (Fin d) K)
    {a : ℕ} (ha : 0 < a) (haM : a < M) (hAs : δ a ≠ 0)
    (hReflect : ∀ t, 0 < t → t < M → δ (M - t) = -δ t)
    (hKnown : ∀ t, 0 < t → t < M → δ t ≠ 0 → X t = 0)
    (hCorner : ∀ j, 0 < j → j < M → P * X j * V = 0)
    (hEZZ : ∀ i j, 0 < i → i < j → j < M → δ (j - i) ≠ 0 →
      δ (j - i) • (X j - X i) + δ j • (P * X i) + δ i • (X j * V) = 0) :
    ∃ g, 0 < g ∧ g ∣ M ∧
      (∀ t, 0 < t → t < M → δ t ≠ 0 → g ∣ t) ∧ X a = 0 ∧
      ∀ i j, 0 < i → i < M → 0 < j → j < M → i % g = j % g → X i = X j := by
  classical
  let S (t : ℕ) := 0 < t ∧ t < M ∧ δ t ≠ 0
  have hSa : S a := ⟨ha, haM, hAs⟩
  have hM : 0 < M := by omega
  have hex : ∃ t, S t := ⟨a, hSa⟩
  let m := Nat.find hex
  have hm : S m := Nat.find_spec hex
  have hMin (t : ℕ) (ht : S t) : m ≤ t := Nat.find_min' hex ht
  have hInside (t : ℕ) (ht : S t) : 0 < t ∧ t < M := ⟨ht.1, ht.2.1⟩
  have hTurn (t : ℕ) (ht : S t) : S (M - t) := by
    obtain ⟨ht₀, htM, hδ⟩ := ht
    refine ⟨by omega, by omega, ?_⟩
    rw [hReflect t ht₀ htM, neg_ne_zero]
    exact hδ
  have hZero (i : ℕ) (hi : 0 < i) (hiM : i < M) (h : ¬ S i) : δ i = 0 := by
    by_contra he
    exact h ⟨hi, hiM, he⟩
  have hSame (i j : ℕ) (hi : 0 < i) (hij : i < j) (hjM : j < M)
      (hs : S (j - i)) (hni : ¬ S i) (hnj : ¬ S j) : X j = X i := by
    have he := hEZZ i j hi hij hjM hs.2.2
    rw [hZero i hi (by omega) hni, hZero j (by omega) hjM hnj,
      zero_smul, zero_smul, add_zero, add_zero] at he
    have h := congrArg (fun B : Matrix (Fin d) (Fin d) K => (δ (j - i))⁻¹ • B) he
    rw [smul_smul, inv_mul_cancel₀ hs.2.2, one_smul, smul_zero] at h
    exact sub_eq_zero.mp h
  have hStable (i t : ℕ) (hi : 0 < i) (hiM : i < M) (hX : X i ≠ 0) (ht : S t) :
      0 < (i + t) % M ∧ X ((i + t) % M) = X i := by
    let Q := X i
    let A (k : ℕ) := 0 < k ∧ k < M ∧ X k = Q
    have hA (k : ℕ) (hk : A k) : 0 < k ∧ k < M := ⟨hk.1, hk.2.1⟩
    have hAS (k : ℕ) (hk : A k) (hs : S k) : False :=
      hX (hk.2.2.symm.trans (hKnown k hs.1 hs.2.1 hs.2.2))
    have hWalk (j k : ℕ) (hj : 0 < j) (hjk : j < k) (hkM : k < M) (hs : S (k - j)) :
        (A j → ¬ S k → A k) ∧ (A k → ¬ S j → A j) := by
      constructor
      · intro h hn
        exact ⟨by omega, hkM, (hSame j k hj hjk hkM hs (hAS j h) hn).trans h.2.2⟩
      · intro h hn
        exact ⟨hj, by omega, (hSame j k hj hjk hkM hs hn (hAS k h)).symm.trans h.2.2⟩
    have hExit (j k : ℕ) (hjk : j < k) (hkM : k < M) (hs : S (k - j))
        (hj : A j) (hk : ¬ A k) : ∃ c : K, Q = c • (P * Q) := by
      have hkS : S k := by
        by_contra he
        exact hk ((hWalk j k hj.1 hjk hkM hs).1 hj he)
      have he := hEZZ j k hj.1 hjk hkM hs.2.2
      rw [hZero j hj.1 hj.2.1 (hAS j hj), hj.2.2,
        hKnown k hkS.1 hkS.2.1 hkS.2.2, zero_sub, zero_smul, add_zero, smul_neg] at he
      have hmul : δ (k - j) • Q = δ k • (P * Q) := by
        apply Eq.symm
        apply sub_eq_zero.mp
        simpa only [sub_eq_add_neg, add_comm] using he
      refine ⟨(δ (k - j))⁻¹ * δ k, ?_⟩
      have h := congrArg (fun B : Matrix (Fin d) (Fin d) K => (δ (k - j))⁻¹ • B) hmul
      simpa only [smul_smul, inv_mul_cancel₀ hs.2.2, one_smul] using h
    have hEnter (j k : ℕ) (hj : 0 < j) (hjk : j < k) (hs : S (k - j))
        (hk : A k) (hn : ¬ A j) : ∃ c : K, Q = c • (Q * V) := by
      have hjS : S j := by
        by_contra he
        exact hn ((hWalk j k hj hjk hk.2.1 hs).2 hk he)
      have he := hEZZ j k hj hjk hk.2.1 hs.2.2
      rw [hZero k hk.1 hk.2.1 (hAS k hk), hk.2.2,
        hKnown j hjS.1 hjS.2.1 hjS.2.2, sub_zero, zero_smul, add_zero] at he
      have hmul : δ (k - j) • Q = (-δ j) • (Q * V) := by
        apply sub_eq_zero.mp
        simpa only [neg_smul, sub_neg_eq_add] using he
      refine ⟨(δ (k - j))⁻¹ * (-δ j), ?_⟩
      have h := congrArg (fun B : Matrix (Fin d) (Fin d) K => (δ (k - j))⁻¹ • B) hmul
      simpa only [smul_smul, inv_mul_cancel₀ hs.2.2, one_smul] using h
    have hAi : A i := ⟨hi, hiM, rfl⟩
    have hNext : A ((i + t) % M) := by
      by_cases hNoExit : ∀ j k, j < k → k < M → S (k - j) → A j → A k
      · exact remote_level_forward hM S A hInside hTurn hm hMin hA hAS
          (fun j k hj hjk hkM hS => (hWalk j k hj hjk hkM hS).2) hNoExit i t hAi ht
      · push Not at hNoExit
        obtain ⟨j, k, hjk, hkM, hs, hj, hk⟩ := hNoExit
        obtain ⟨c, hcol⟩ := hExit j k hjk hkM hs hj hk
        have hNoEnter (u v : ℕ) (hu : 0 < u) (huv : u < v) (hs' : S (v - u)) (hv : A v) :
            A u := by
          by_contra hn
          obtain ⟨c', hrow⟩ := hEnter u v hu huv hs' hv hn
          have hZero := hCorner i hi hiM
          change P * Q * V = 0 at hZero
          apply hX
          change Q = 0
          calc
            Q = c • (P * Q) := hcol
            _ = c • (P * (c' • (Q * V))) :=
              congrArg (fun B : Matrix (Fin d) (Fin d) K => c • (P * B)) hrow
            _ = 0 := by rw [Matrix.mul_smul, ← mul_assoc, hZero, smul_zero, smul_zero]
        exact remote_level_backward hM S A hInside hTurn hm hMin hA hAS
          (fun j k hj hjk hkM hS => (hWalk j k hj hjk hkM hS).1) hNoEnter i t hAi ht
    exact ⟨hNext.1, hNext.2.2⟩
  let X₀ (i : ℕ) := if i = 0 then 0 else X i
  have hTransfer (i t : ℕ) (hiM : i < M) (ht : S t) : X₀ ((i + t) % M) = X₀ i := by
    by_cases hi : i = 0
    · subst i
      rw [zero_add, Nat.mod_eq_of_lt ht.2.1]
      simp only [X₀, ite_eq_left rfl, ite_eq_right (Nat.ne_of_gt ht.1),
        hKnown t ht.1 ht.2.1 ht.2.2]
    · have hi₀ := Nat.pos_of_ne_zero hi
      by_cases he : X i = 0
      · rcases Nat.eq_zero_or_pos ((i + t) % M) with hk | hk
        · simp only [X₀, hk, ite_eq_left rfl, ite_eq_right hi, he]
        · let j := (i + t) % M
          have hjM := Nat.mod_lt (i + t) hM
          change 0 < j at hk
          have hj : X j = 0 := by
            by_contra hn
            have hm := (hStable j (M - t) hk hjM hn (hTurn t ht)).2
            have hI : (j + (M - t)) % M = i := by
              change ((i + t) % M + (M - t)) % M = i
              rw [remote_mod_add, show i + t + (M - t) = i + M by have := ht.2.1; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hiM]
            rw [hI, he] at hm
            exact hn hm.symm
          change X₀ j = X₀ i
          simp only [X₀, ite_eq_right (Nat.ne_of_gt hk), ite_eq_right hi, hj, he]
      · obtain ⟨hj, hT⟩ := hStable i t hi₀ hiM he ht
        simp only [X₀, ite_eq_right (Nat.ne_of_gt hj), ite_eq_right hi, hT]
  let f (i : ℕ) := X₀ (i % M)
  have hPer (i : ℕ) : f (i + M) = f i := by dsimp only [f]; rw [Nat.add_mod_right]
  obtain ⟨g, hg, hgM, _, hdiv, hEq⟩ := remote_least_period f hM hPer
  refine ⟨g, hg, hgM, ?_, hKnown a ha haM hAs, ?_⟩
  · intro t ht htM hAs'
    apply hdiv t
    intro i
    dsimp only [f]
    rw [← remote_mod_add i t M]
    exact hTransfer _ t (Nat.mod_lt i hM) ⟨ht, htM, hAs'⟩
  · intro i j hi hiM hj hjM he
    have h := hEq i j he
    simpa only [f, X₀, Nat.mod_eq_of_lt hiM, Nat.mod_eq_of_lt hjM,
      ite_eq_right (Nat.ne_of_gt hi), ite_eq_right (Nat.ne_of_gt hj)] using h

end SkewRestorationBash
