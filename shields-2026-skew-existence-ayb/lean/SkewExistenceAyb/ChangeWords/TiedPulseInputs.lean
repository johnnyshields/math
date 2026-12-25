/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedGap

/-! Actual first-slice and strictly earlier-grid inputs for the tied square. -/
namespace SkewExistenceAyb.Induction
open Finset SkewExistenceAyb.Layers

/-- The true first nonzero physical total on a `Carrier` produces the exact
first-X-pulse contract, with its real box and age conversion. -/
theorem Carrier.tied_first_pulse {d R : ℕ} (S : Carrier HField d)
    (R0 : 0 < R) (lower : S.Lower R)
    (live : ∃ z : ℤ, -(R : ℤ) < z ∧ z < S.m ∧ S.xL R z ≠ 0) :
    TiedFirstXPulse S.X S.m (S.m+S.c) R := by
  refine ⟨R0, ?_, ?_⟩
  · intro u u0 uR i iM j jM total
    exact lower i iM j jM (by omega) (by omega)
  · obtain ⟨z, zlo, zhi, nz⟩ := live
    unfold Carrier.xL Carrier.ext at nz
    split_ifs at nz with fit
    swap
    · exact absurd rfl nz
    refine ⟨((S.m : ℤ)-z).toNat, ?_, (z+R).toNat, ?_, ?_, nz⟩
    · omega
    · omega
    · have e1 : (((S.m : ℤ)-z).toNat : ℤ) = (S.m : ℤ)-z := Int.toNat_of_nonneg (by omega)
      have e2 : ((z+R).toNat : ℤ) = z+R := Int.toNat_of_nonneg (by omega)
      omega

/-- The nonzero branch of the checked whole-layer entrance actually
produces a first pulse on the changed carrier, while the other branch
records vanishing of all positive costs through the span. -/
theorem tied_pulse_from_whole_layer {d : ℕ} [NeZero d] (S : Carrier HField d) :
    ∃ S' : Carrier HField d,
      S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧
      Changed S.X S.Y S'.X S'.Y ∧
      (S'.Lower (S.c+1) ∨ ∃ R, R ≤ S'.c ∧
        TiedFirstXPulse S'.X S'.m (S'.m+S'.c) R) := by
  obtain ⟨S', em, eH, ec, eQ, eg, changed, alternatives⟩ := whole_layer_carrier S
  refine ⟨S', em, eH, ec, eQ, changed, ?_⟩
  rcases alternatives with zero | ⟨R, R0, Rc, lower, live, rest⟩
  · exact Or.inl zero
  · right
    refine ⟨R, Rc, ?_⟩
    apply Carrier.tied_first_pulse S' R0 lower
    change ∃ z : ℤ, -(R : ℤ) < z ∧ z < S'.m ∧ S'.xL R z ≠ 0 at live
    exact live

/-- Strict support through totals below the first failure.  The target is a
physical Y total `m+s`, not a shifted X cost. -/
structure TiedFirstYFailure (Y : ℕ → ℕ → HField) (m M h s : ℕ) : Prop where
  positive : 0 < s
  total_fit : m+s ≤ M
  failure : ∃ i ≤ M, ∃ j ≤ M, i+j = m+s ∧ Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)
  earlier : ∀ i ≤ M, ∀ j ≤ M, i+j < m+s → Y i j ≠ 0 → h ∣ i ∧ h ∣ j

/-- A true off-grid Y coefficient above the first diagonal selects the
least positive failure total; the old diagonal is separately gridded. -/
theorem Guard.tied_first_Y_failure_exists {X Y : ℕ → ℕ → HField} {m p M h : ℕ}
    (G : Guard X Y m m 1 p)
    (leading : ∀ i ≤ M, ∀ j ≤ M, i+j = m → Y i j ≠ 0 → h ∣ i ∧ h ∣ j)
    (exists_failure : ∃ i ≤ M, ∃ j ≤ M,
      m < i+j ∧ i+j ≤ M ∧ Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)) :
    ∃ s, TiedFirstYFailure Y m M h s := by
  classical
  have ex : ∃ s : ℕ, 0 < s ∧ m+s ≤ M ∧
      ∃ i ≤ M, ∃ j ≤ M, i+j = m+s ∧ Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j) := by
    obtain ⟨i, iM, j, jM, low, high, ne, off⟩ := exists_failure
    exact ⟨i+j-m, by omega, by omega, i, iM, j, jM, by omega, ne, off⟩
  let s := Nat.find ex
  obtain ⟨s0, fit, failure⟩ := Nat.find_spec ex
  refine ⟨s, s0, fit, failure, ?_⟩
  intro i iM j jM before ne
  rcases lt_trichotomy (i+j) m with below | same | above
  · exact False.elim (ne (G.belowY i j below))
  · exact leading i iM j jM same ne
  · by_contra not_grid
    have off : ¬h ∣ i ∨ ¬h ∣ j := by tauto
    have small : i+j-m < s := by omega
    have notmin := Nat.find_min ex small
    exact notmin ⟨by omega, by omega, i, iM, j, jM, by omega, ne, off⟩

/-- The single-index leading support and `h ∣ m` produce the genuine
two-index leading grid, including the actual axis entries. -/
theorem tied_leading_Y_grid {Y : ℕ → ℕ → HField} {m M h : ℕ}
    (hm : h ∣ m)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j) :
    ∀ i ≤ M, ∀ j ≤ M, i+j = m → Y i j ≠ 0 → h ∣ i ∧ h ∣ j := by
  intro i iM j jM total ne
  have ij : j = m-i := by omega
  have hi : h ∣ i := support i (by omega) (by simpa [ij] using ne)
  exact ⟨hi, by rw [ij]; exact Nat.dvd_sub hm hi⟩

/-- Select the first real positive Y failure directly from the actual
leading support and old guard. -/
theorem Guard.tied_first_Y_failure_of_support {X Y : ℕ → ℕ → HField} {m p M h : ℕ}
    (G : Guard X Y m m 1 p) (hp : h ∣ p)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (exists_failure : ∃ i ≤ M, ∃ j ≤ M,
      m < i+j ∧ i+j ≤ M ∧ Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)) :
    ∃ s, TiedFirstYFailure Y m M h s :=
  G.tied_first_Y_failure_exists (tied_leading_Y_grid (hp.trans G.p_dvd) support) exists_failure

/-- Strict earlier-total gridding at the first Y failure supplies exactly
the positive ages needed by the short pulse-window argument. -/
theorem TiedFirstYFailure.earlier_grid {Y : ℕ → ℕ → HField} {m M h s eta : ℕ}
    (F : TiedFirstYFailure Y m M h s) :
    ∀ v, 0 < v → v < s → v ≤ eta → ∀ i ≤ M, ∀ j ≤ M,
      i+j = m+v → Y i j ≠ 0 → h ∣ i ∧ h ∣ j := by
  intro v v0 vs veta i iM j jM total ne
  exact F.earlier i iM j jM (by omega) ne

/-- The strict first-failure grid gives the physical earlier-Y-zero band
when the pulse window is shorter than the actual grid. -/
theorem TiedFirstYFailure.earlier_zero {Y : ℕ → ℕ → HField} {m M h s eta : ℕ}
    (F : TiedFirstYFailure Y m M h s) (hm : h ∣ m) (short : eta < h) :
    TiedEarlierYZero Y m M eta s :=
  TiedEarlierYZero.of_grid hm short F.earlier_grid

/-- The established `NegativeGcd` grid produces the earlier-Y-zero band
in any physical box; its q-range contains the short pulse window. -/
theorem NegativeGcd.tied_earlier_zero_in_box {Y : ℕ → ℕ → HField}
    {m p q h s eta M : ℕ} (L : NegativeGcd Y m p q h)
    (short : eta < h) (q0 : 0 < q) :
    TiedEarlierYZero Y m M eta s := by
  have hq : h ≤ q := Nat.le_of_dvd q0 L.dvd_q
  apply TiedEarlierYZero.of_grid L.dvd_n short
  intro v v0 vs ve i iM j jM total ne
  exact L.grid v (by omega) i j total ne

/-- On the actual changed carrier and its first Y failure, the whole-layer
first-pulse input and strict earlier grid discharge the tied square's pulse
and Y-band contracts. -/
theorem Carrier.tied_last_square_from_first_failure
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (G : Guard S.X S.Y S.m S.m 1 p)
    (P : Profile S.Y S.m S.m p q t d' W)
    (R0 : 0 < R) (Rc : R ≤ S.c) (lower : S.Lower R)
    (live : ∃ z : ℤ, -(R : ℤ) < z ∧ z < S.m ∧ S.xL R z ≠ 0)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (short : S.c-R < h)
    (t0 : 0 < t) (ht : h ∣ t) (hp : h ∣ p) (hs : ¬h ∣ s)
    (support : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer S.Y S.m 0 (S.m-t) ≠ 0)
    (probe : Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-p)) :
    ∀ k, k < S.m/p →
      Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-k*p) ∧
      (0 < k → S.X (S.m-k*p) (k*p) ≠ 0 →
        S.X (S.m-k*p) (s+k*p) = S.X S.m s) := by
  have pulse := Carrier.tied_first_pulse S R0 lower live
  have silent := F.earlier_zero (hp.trans G.p_dvd) short
  exact G.tied_last_square_of_first_pulse P S.polarized pulse silent F.positive
    (by have := F.total_fit; omega) F.total_fit t0 ht hp hs support anchor probe

/-- From an actual off-grid Y coefficient in the changed carrier, select its
first failure and discharge the pulse and strict-earlier-grid inputs. -/
theorem Carrier.tied_first_failure_square
    {d p q h t d' R : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (G : Guard S.X S.Y S.m S.m 1 p)
    (P : Profile S.Y S.m S.m p q t d' W)
    (R0 : 0 < R) (Rc : R ≤ S.c) (lower : S.Lower R)
    (live : ∃ z : ℤ, -(R : ℤ) < z ∧ z < S.m ∧ S.xL R z ≠ 0)
    (short : S.c-R < h) (t0 : 0 < t) (ht : h ∣ t) (hp : h ∣ p)
    (support : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer S.Y S.m 0 (S.m-t) ≠ 0)
    (failure : ∃ i ≤ S.m+S.c, ∃ j ≤ S.m+S.c,
      S.m < i+j ∧ i+j ≤ S.m+S.c ∧ S.Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)) :
    ∃ s, TiedFirstYFailure S.Y S.m (S.m+S.c) h s ∧
      (¬h ∣ s →
       Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-p) →
       ∀ k, k < S.m/p →
        Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-k*p) ∧
        (0 < k → S.X (S.m-k*p) (k*p) ≠ 0 →
          S.X (S.m-k*p) (s+k*p) = S.X S.m s)) := by
  obtain ⟨s, first⟩ := G.tied_first_Y_failure_of_support hp support failure
  refine ⟨s, first, ?_⟩
  intro hs probe
  exact Carrier.tied_last_square_from_first_failure S G P R0 Rc lower live first
    short t0 ht hp hs support anchor probe

/-- The whole-layer no-pulse branch independently supplies the tied square
through the actual span; it does not fabricate a first nonzero slice. -/
theorem Carrier.tied_last_square_of_no_pulse
    {d p q h t d' s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (G : Guard S.X S.Y S.m S.m 1 p)
    (P : Profile S.Y S.m S.m p q t d' W)
    (lower : S.Lower (S.c+1)) (s0 : 0 < s) (sc : s ≤ S.c)
    (t0 : 0 < t) (ht : h ∣ t) (hp : h ∣ p) (hs : ¬h ∣ s)
    (support : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer S.Y S.m 0 (S.m-t) ≠ 0)
    (probe : Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-p)) :
    ∀ k, k < S.m/p →
      Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-k*p) ∧
      (0 < k → S.X (S.m-k*p) (k*p) ≠ 0 →
        S.X (S.m-k*p) (s+k*p) = S.X S.m s) := by
  have gap : ∀ i j, S.m < i+j → i+j < S.m+s → S.X i j = 0 := by
    intro i j lo hi
    exact lower i (by omega) j (by omega) lo (by omega)
  exact G.tied_wrap_last_square P S.polarized gap s0 t0 ht hp hs support
    (by omega) anchor probe

end SkewExistenceAyb.Induction
