/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedDivisibleFailure
import SkewExistenceAyb.ChangeWords.Unknown

/-! Physical residual terms for the divisible tied mixed equation. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- In the actual first inactive `p`-window the old-X multiplier is zero,
including the true endpoint at `a=m`. -/
theorem Guard.tied_mixed_inactive_old {X Y : ℕ → ℕ → HField} {m p a : ℕ}
    (G : Guard X Y m m 1 p) (am : a ≤ m) (window : m-p < a) : X a (m-a) = 0 := by
  by_cases endpt : a = m
  · subst a
    rw [Nat.sub_self, G.skX, G.rowX, neg_zero]
  · by_contra ne
    have pa := G.supp a am ne
    have px := Nat.dvd_sub G.p_dvd pa
    have pos : 0 < m-a := by omega
    have bound := Nat.le_of_dvd pos px
    omega

/-- The old-X/higher-Y history is identically zero on the actual first
inactive window, without assuming any period of the higher Y layer. -/
theorem Guard.tied_mixed_inactive_equation {X Y : ℕ → ℕ → HField}
    {m p h M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (hp : h ∣ p)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a+b+c = m+m+(R+s))
    (offb : ¬h ∣ b) (offc : ¬h ∣ c) (am : a ≤ m) (window : m-p < a) :
    TiedMixedTerm X Y m (R+s) a b c R +
      (∑ v ∈ range s,
        (X (m+(R+1+v)-c) c - X b (m+(R+1+v)-b)) *
          Guard.layer Y m (R+s-(R+1+v)) a) = 0 := by
  have h := G.tied_mixed_obstruction pol pulse F Rbox sbox hp aM bM cM sum offb offc
  rw [G.tied_mixed_inactive_old am window, zero_mul, sub_zero] at h
  exact h

/-- If the old-X multiplier is active, its companion shift is an actual
positive old p-multiple.  Both Y read indices stay off the omitted h-class;
skewness identifies the true second read with the shifted first read. -/
theorem Guard.tied_mixed_active_geometry {X Y : ℕ → ℕ → HField}
    {m p h R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (hp : h ∣ p) (am : a ≤ m) (sum : a+b+c = m+m+(R+s))
    (fit : m-a ≤ b) (offb : ¬h ∣ b) (_offc : ¬h ∣ c) (active : X a (m-a) ≠ 0) :
    0 < m-a ∧ p ∣ m-a ∧ X (m-(m-a)) (m-a) ≠ 0 ∧
      ¬h ∣ b ∧ ¬h ∣ b-(m-a) ∧
      Guard.layer Y m (R+s) c = -Guard.layer Y m (R+s) (b-(m-a)) := by
  have xpos : 0 < m-a := by
    by_contra no
    have eq : m-a = 0 := by omega
    apply active
    rw [eq, G.skX, G.rowX, neg_zero]
  have pa := G.supp a am active
  have px : p ∣ m-a := Nat.dvd_sub G.p_dvd pa
  have hx : h ∣ m-a := hp.trans px
  have shifted_off : ¬h ∣ b-(m-a) := by
    intro d
    apply offb
    have h := dvd_add d hx
    simpa [Nat.sub_add_cancel fit] using h
  have cfit : c ≤ m+(R+s) := by omega
  have ec : m+(R+s)-c = b-(m-a) := by omega
  refine ⟨xpos, px, ?_, offb, shifted_off, ?_⟩
  · simpa [Nat.sub_sub_self am] using active
  · rw [G.layer_skew (s := R+s) (c := c) cfit, ec]

/-- If the required higher-age private shift is separately established on
those genuine reads, the active old-X history vanishes.  The p-step is an
explicit input: the already proved step at age `s` is not reused at `R+s`. -/
theorem Guard.tied_mixed_active_old_of_higher_step {X Y : ℕ → ℕ → HField}
    {m p h R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (hp : h ∣ p) (am : a ≤ m) (sum : a+b+c = m+m+(R+s))
    (fit : m-a ≤ b) (offb : ¬h ∣ b) (offc : ¬h ∣ c)
    (higher_step : Guard.layer Y m (R+s) b = Guard.layer Y m (R+s) (b-(m-a))) :
    X a (m-a) * (Guard.layer Y m (R+s) b + Guard.layer Y m (R+s) c) = 0 := by
  by_cases active : X a (m-a) = 0
  · rw [active, zero_mul]
  · have geo := G.tied_mixed_active_geometry hp am sum fit offb offc active
    rw [geo.2.2.2.2.2, ← higher_step, add_neg_cancel, mul_zero]

/-- The earlier-history summand indexed by its actual Y age. -/
noncomputable def TiedEarlierProduct (X Y : ℕ → ℕ → HField)
    (m R s a b c ell : ℕ) : HField :=
  (X (m+(R+s-ell)-c) c - X b (m+(R+s-ell)-b)) * Guard.layer Y m ell a

/-- The exact history is merely reindexed from the X date to the genuine
earlier Y age; the zero age remains present. -/
theorem tied_earlier_history_reindex {X Y : ℕ → ℕ → HField}
    {m R s a b c : ℕ} :
    (∑ v ∈ range s,
      (X (m+(R+1+v)-c) c - X b (m+(R+1+v)-b)) *
        Guard.layer Y m (R+s-(R+1+v)) a) =
    ∑ ell ∈ range s, TiedEarlierProduct X Y m R s a b c ell := by
  rw [← sum_range_reflect]
  refine sum_congr rfl fun v hv => ?_
  rw [mem_range] at hv
  have cost : R+1+(s-1-v) = R+s-v := by omega
  have age : R+s-(R+s-v) = v := by omega
  simp only [TiedEarlierProduct, cost, age]

/-- The strict first-failure grid kills an entire earlier Y age off the
actual `h`-grid, including the true-zero tail. -/
theorem TiedFirstYFailure.off_grid_earlier_age {Y : ℕ → ℕ → HField}
    {m M h s ell a : ℕ} (F : TiedFirstYFailure Y m M h s)
    (hm : h ∣ m) (box : m+s ≤ M) (lt : ell < s) (off : ¬h ∣ ell) :
    Guard.layer Y m ell a = 0 := by
  unfold Guard.layer
  split_ifs with fit
  · by_contra ne
    have grid := F.earlier a (by omega) (m+ell-a) (by omega) (by omega) ne
    have total : h ∣ m+ell := by
      have d := dvd_add grid.1 grid.2
      simpa [Nat.add_sub_cancel' fit] using d
    have d := Nat.dvd_sub total hm
    apply off
    simpa using d
  · rfl

/-- After removing the genuine zero-age term, only positive earlier Y
ages on `h` and at least `h` remain.  The omitted short range is zero by
the actual strict first-failure grid, not by an assumed period. -/
theorem Guard.tied_earlier_history_grid_range {X Y : ℕ → ℕ → HField}
    {m p h M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (F : TiedFirstYFailure Y m M h s) (hp : h ∣ p) (h0 : 0 < h) (sbox : m+s ≤ M) :
    (∑ v ∈ range s,
      (X (m+(R+1+v)-c) c - X b (m+(R+1+v)-b)) *
        Guard.layer Y m (R+s-(R+1+v)) a) =
    TiedEarlierProduct X Y m R s a b c 0 +
      ∑ ell ∈ (Ico h s).filter (fun ell => h ∣ ell),
        TiedEarlierProduct X Y m R s a b c ell := by
  rw [tied_earlier_history_reindex]
  have s0 := F.positive
  have range_split : range s = insert 0 (Ico 1 s) := by
    ext j
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  have subset : (Ico h s).filter (fun ell => h ∣ ell) ⊆ Ico 1 s := by
    intro ell hm
    rw [mem_filter, mem_Ico] at hm
    rw [mem_Ico]
    omega
  have tail : (∑ ell ∈ Ico 1 s, TiedEarlierProduct X Y m R s a b c ell) =
      ∑ ell ∈ (Ico h s).filter (fun ell => h ∣ ell),
        TiedEarlierProduct X Y m R s a b c ell := by
    symm
    apply sum_subset subset
    intro ell hell hnot
    rw [mem_Ico] at hell
    have off : ¬h ∣ ell := by
      intro div
      have bound := Nat.le_of_dvd (show 0 < ell by omega) div
      apply hnot
      rw [mem_filter, mem_Ico]
      exact ⟨⟨by omega, by omega⟩, div⟩
    have zero := F.off_grid_earlier_age (a := a) (hp.trans G.p_dvd) sbox (by omega) off
    simp only [TiedEarlierProduct, zero, mul_zero]
  rw [range_split, sum_insert (by simp), tail]

/-- The zero-age history has zero true cyclic mean when both endpoint reads
are identified with the same *fitted actual* p-cycle.  The physical tests
and both real exponents are required at every point; no axis value is inserted. -/
theorem Guard.tied_zero_history_actual_cycle_mean
    {X Y : ℕ → ℕ → HField} {m p h M R s a : ℕ} [NeZero p] [NeZero h]
    (G : Guard X Y m m 1 p) (hp : h ∣ p) (ha : h ∣ a) (am : a ≤ m)
    (b c : ZMod p → ℕ) (V : ZMod p → HField) (j : ZMod p)
    (physical : ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      b z ≤ M ∧ c z ≤ M ∧ b z ≤ m+(R+s) ∧ c z ≤ m+(R+s) ∧
      m+(R+s)-b z ≤ M ∧ m+(R+s)-c z ≤ M ∧
      m-a ≤ b z ∧ a+b z+c z = m+m+(R+s) ∧
      ¬h ∣ b z ∧ ¬h ∣ c z)
    (read : ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      X (b z) (m+(R+s)-b z) = V (j+z) ∧
      X (b z-(m-a)) (m+(R+s)-(b z-(m-a))) =
        V (j+z-(m-a : ℕ))) :
    ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      TiedEarlierProduct X Y m R s a (b z) (c z) 0 = 0 := by
  have hx : h ∣ m-a := Nat.dvd_sub (hp.trans G.p_dvd) ha
  have hxcast : ((m-a : ℕ) : ZMod h) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hx
  have kernel : ZMod.castHom hp (ZMod h) (-((m-a : ℕ) : ZMod p)) = 0 := by
    simp only [map_neg, map_natCast, hxcast, neg_zero]
  have shift := SkewExistenceAyb.ChangeWords.sum_grid_shift hp (fun z => V (j+z)) kernel
  have terms :
      (∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
        TiedEarlierProduct X Y m R s a (b z) (c z) 0) =
      (∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
        (V (j+z-(m-a : ℕ)) - V (j+z)) * Guard.layer Y m 0 a) := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨bM, cM, bfit, cfit, bmM, cmM, xb, total, offb, offc⟩ := physical z hz
    obtain ⟨right, left⟩ := read z hz
    have e1 : m+(R+s)-c z = b z-(m-a) := by omega
    have e2 : c z = m+(R+s)-(b z-(m-a)) := by omega
    simp only [TiedEarlierProduct, Nat.sub_zero]
    rw [e1, e2, left, right]
  rw [terms, ← sum_mul, sum_sub_distrib]
  have diff :
      (∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, V (j+z-(m-a : ℕ))) =
      ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, V (j+z) := by
    simpa only [sub_eq_add_neg, add_assoc] using shift
  rw [diff, sub_self, zero_mul]

/-- Real fitted p-period comparisons produce the cyclic read contract.
The cyclic function is defined from the *actual* first-block coefficient,
and both moving indices must stay on private fitted physical pairs. -/
theorem tied_cycle_reads_of_actual_period
    {X : ℕ → ℕ → HField} {m p h M U delta : ℕ} [NeZero p] [NeZero h]
    (hp : h ∣ p) (hdelta : h ∣ delta) (b : ZMod p → ℕ) (j : ZMod p)
    (physical : ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      delta ≤ b z ∧ b z ≤ M ∧ b z ≤ m+U ∧
      m+U-b z ≤ M ∧ m+U-(b z-delta) ≤ M ∧ ¬h ∣ b z)
    (phase : ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp, ((b z : ℕ) : ZMod p) = j+z)
    (period : ∀ u, ¬h ∣ u → u ≤ M → u ≤ m+U → m+U-u ≤ M →
      X u (m+U-u) = X (u%p) (m+U-(u%p))) :
    let V : ZMod p → HField := fun z => X z.val (m+U-z.val)
    ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      X (b z) (m+U-b z) = V (j+z) ∧
      X (b z-delta) (m+U-(b z-delta)) = V (j+z-(delta : ZMod p)) := by
  dsimp only
  intro z hz
  obtain ⟨le, bM, bfit, bmM, shiftM, off⟩ := physical z hz
  have offshift : ¬h ∣ b z-delta := by
    intro hd
    apply off
    have all := dvd_add hd hdelta
    simpa [Nat.sub_add_cancel le] using all
  have val1 : (j+z).val = b z%p := by
    rw [← phase z hz, ZMod.val_natCast]
  have val2 : (j+z-(delta : ZMod p)).val = (b z-delta)%p := by
    have e : ((b z-delta : ℕ) : ZMod p) = j+z-(delta : ZMod p) := by
      rw [Nat.cast_sub le, phase z hz]
    rw [← e, ZMod.val_natCast]
  constructor
  · rw [val1]
    exact period (b z) off bM bfit bmM
  · rw [val2]
    exact period (b z-delta) offshift (by omega) (by omega) shiftM

/-- A positive earlier grid-Y age has zero true cyclic mean when the
corresponding higher-X reads form one fitted actual p-cycle.  In contrast
to a formal completion, each physical mate and both box bounds are part
of the contract; the too-short/axis case is deliberately not included. -/
theorem Guard.tied_earlier_grid_actual_cycle_mean
    {X Y : ℕ → ℕ → HField} {m p h M R s ell a : ℕ} [NeZero p] [NeZero h]
    (G : Guard X Y m m 1 p) (hp : h ∣ p) (ha : h ∣ a) (am : a ≤ m)
    (ellh : h ∣ ell) (ells : ell < s)
    (b c : ZMod p → ℕ) (V : ZMod p → HField) (j : ZMod p)
    (physical : ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      b z ≤ M ∧ c z ≤ M ∧ b z ≤ m+(R+s-ell) ∧ c z ≤ m+(R+s-ell) ∧
      m+(R+s-ell)-b z ≤ M ∧ m+(R+s-ell)-c z ≤ M ∧
      m-a+ell ≤ b z ∧ a+b z+c z = m+m+(R+s) ∧
      ¬h ∣ b z ∧ ¬h ∣ c z)
    (read : ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      X (b z) (m+(R+s-ell)-b z) = V (j+z) ∧
      X (b z-(m-a+ell)) (m+(R+s-ell)-(b z-(m-a+ell))) =
        V (j+z-(m-a+ell : ℕ))) :
    ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      TiedEarlierProduct X Y m R s a (b z) (c z) ell = 0 := by
  have hx : h ∣ m-a+ell := dvd_add (Nat.dvd_sub (hp.trans G.p_dvd) ha) ellh
  have hxcast : ((m-a+ell : ℕ) : ZMod h) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hx
  have kernel : ZMod.castHom hp (ZMod h) (-((m-a+ell : ℕ) : ZMod p)) = 0 := by
    simp only [map_neg, map_natCast, hxcast, neg_zero]
  have shift := SkewExistenceAyb.ChangeWords.sum_grid_shift hp (fun z => V (j+z)) kernel
  have terms :
      (∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
        TiedEarlierProduct X Y m R s a (b z) (c z) ell) =
      (∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
        (V (j+z-(m-a+ell : ℕ)) - V (j+z)) * Guard.layer Y m ell a) := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨bM, cM, bfit, cfit, bmM, cmM, xb, total, offb, offc⟩ := physical z hz
    obtain ⟨right, left⟩ := read z hz
    have e1 : m+(R+s-ell)-c z = b z-(m-a+ell) := by omega
    have e2 : c z = m+(R+s-ell)-(b z-(m-a+ell)) := by omega
    simp only [TiedEarlierProduct]
    rw [e1, e2, left, right]
  rw [terms, ← sum_mul, sum_sub_distrib]
  have diff :
      (∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, V (j+z-(m-a+ell : ℕ))) =
      ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, V (j+z) := by
    simpa only [sub_eq_add_neg, add_assoc] using shift
  rw [diff, sub_self, zero_mul]

/-- The zero age and the only positive earlier Y ages allowed by the
strict two-index grid. -/
def TiedAdmissibleEarlier (h s : ℕ) : Finset ℕ :=
  insert 0 ((Ico h s).filter (fun ell => h ∣ ell))

/-- If every actually surviving earlier history admits a fitted physical
p-cycle, the *whole* earlier-Y history has zero true h-class mean.  Each
age has its own X cycle; no common period is silently transferred across
grades or into a missing axis. -/
theorem Guard.tied_earlier_history_actual_cycle_mean
    {X Y : ℕ → ℕ → HField} {m p h M R s a : ℕ} [NeZero p] [NeZero h]
    (G : Guard X Y m m 1 p) (F : TiedFirstYFailure Y m M h s)
    (hp : h ∣ p) (ha : h ∣ a) (am : a ≤ m) (h0 : 0 < h) (sbox : m+s ≤ M)
    (b c : ZMod p → ℕ) (V : ℕ → ZMod p → HField) (j : ZMod p)
    (physical : ∀ ell ∈ TiedAdmissibleEarlier h s, ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      b z ≤ M ∧ c z ≤ M ∧ b z ≤ m+(R+s-ell) ∧ c z ≤ m+(R+s-ell) ∧
      m+(R+s-ell)-b z ≤ M ∧ m+(R+s-ell)-c z ≤ M ∧
      m-a+ell ≤ b z ∧ a+b z+c z = m+m+(R+s) ∧
      ¬h ∣ b z ∧ ¬h ∣ c z)
    (read : ∀ ell ∈ TiedAdmissibleEarlier h s, ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      X (b z) (m+(R+s-ell)-b z) = V ell (j+z) ∧
      X (b z-(m-a+ell)) (m+(R+s-ell)-(b z-(m-a+ell))) =
        V ell (j+z-(m-a+ell : ℕ))) :
    ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      ∑ v ∈ range s,
        (X (m+(R+1+v)-c z) (c z) - X (b z) (m+(R+1+v)-b z)) *
          Guard.layer Y m (R+s-(R+1+v)) a = 0 := by
  have notzero : 0 ∉ (Ico h s).filter (fun ell => h ∣ ell) := by
    simp only [mem_filter, mem_Ico, not_and]
    omega
  have each (z : ZMod p) :
      (∑ v ∈ range s,
        (X (m+(R+1+v)-c z) (c z) - X (b z) (m+(R+1+v)-b z)) *
          Guard.layer Y m (R+s-(R+1+v)) a) =
      ∑ ell ∈ TiedAdmissibleEarlier h s, TiedEarlierProduct X Y m R s a (b z) (c z) ell := by
    rw [G.tied_earlier_history_grid_range F hp h0 sbox]
    unfold TiedAdmissibleEarlier
    rw [sum_insert notzero]
  calc
    _ = ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
        ∑ ell ∈ TiedAdmissibleEarlier h s, TiedEarlierProduct X Y m R s a (b z) (c z) ell := by
          exact sum_congr rfl fun z _ => each z
    _ = ∑ ell ∈ TiedAdmissibleEarlier h s,
        ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, TiedEarlierProduct X Y m R s a (b z) (c z) ell := by
          rw [sum_comm]
    _ = 0 := by
      refine sum_eq_zero fun ell he => ?_
      have prop : h ∣ ell ∧ ell < s := by
        unfold TiedAdmissibleEarlier at he
        rcases mem_insert.mp he with rfl | he
        · exact ⟨dvd_zero _, F.positive⟩
        · rw [mem_filter, mem_Ico] at he
          exact ⟨he.2, he.1.2⟩
      exact G.tied_earlier_grid_actual_cycle_mean hp ha am prop.1 prop.2 b c (V ell) j
        (physical ell he) (read ell he)

/-- On the actual inactive-window triples, fitted per-age X cycles cancel
both residual histories in the h-class mean.  This is an averaged physical
current equation, not yet a pointwise profile or component theorem. -/
theorem Guard.tied_inactive_current_actual_mean
    {X Y : ℕ → ℕ → HField} {m p h M R s a : ℕ} [NeZero p] [NeZero h]
    (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (hp : h ∣ p) (ha : h ∣ a) (am : a ≤ m) (h0 : 0 < h)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (aM : a ≤ M) (window : m-p < a)
    (b c : ZMod p → ℕ) (V : ℕ → ZMod p → HField) (j : ZMod p)
    (physical : ∀ ell ∈ TiedAdmissibleEarlier h s, ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      b z ≤ M ∧ c z ≤ M ∧ b z ≤ m+(R+s-ell) ∧ c z ≤ m+(R+s-ell) ∧
      m+(R+s-ell)-b z ≤ M ∧ m+(R+s-ell)-c z ≤ M ∧
      m-a+ell ≤ b z ∧ a+b z+c z = m+m+(R+s) ∧
      ¬h ∣ b z ∧ ¬h ∣ c z)
    (read : ∀ ell ∈ TiedAdmissibleEarlier h s, ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      X (b z) (m+(R+s-ell)-b z) = V ell (j+z) ∧
      X (b z-(m-a+ell)) (m+(R+s-ell)-(b z-(m-a+ell))) =
        V ell (j+z-(m-a+ell : ℕ))) :
    ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      TiedMixedTerm X Y m (R+s) a (b z) (c z) R = 0 := by
  have zero_age : 0 ∈ TiedAdmissibleEarlier h s := by simp [TiedAdmissibleEarlier]
  have each : ∀ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      TiedMixedTerm X Y m (R+s) a (b z) (c z) R +
      (∑ v ∈ range s,
        (X (m+(R+1+v)-c z) (c z) - X (b z) (m+(R+1+v)-b z)) *
          Guard.layer Y m (R+s-(R+1+v)) a) = 0 := by
    intro z hz
    obtain ⟨bM, cM, bfit, cfit, bmM, cmM, xb, total, offb, offc⟩ := physical 0 zero_age z hz
    exact G.tied_mixed_inactive_equation pol pulse F Rbox sbox hp aM bM cM total
      offb offc am window
  have total : (∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp,
      (TiedMixedTerm X Y m (R+s) a (b z) (c z) R +
        ∑ v ∈ range s,
          (X (m+(R+1+v)-c z) (c z) - X (b z) (m+(R+1+v)-b z)) *
            Guard.layer Y m (R+s-(R+1+v)) a)) = 0 :=
    sum_eq_zero each
  have history := G.tied_earlier_history_actual_cycle_mean F hp ha am h0 sbox b c V j physical read
  rw [sum_add_distrib, history, add_zero] at total
  exact total

/-- At the first possible positive divisible age `s≤h`, every positive
earlier-grid-Y history term vanishes.  The true leading-age term at `ell=0`
is retained, rather than assigned a cyclic value. -/
theorem Guard.tied_first_divisible_earlier_history {X Y : ℕ → ℕ → HField}
    {m p h M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (F : TiedFirstYFailure Y m M h s) (hp : h ∣ p) (sbox : m+s ≤ M)
    (sh : s ≤ h) :
    (∑ v ∈ range s,
      (X (m+(R+1+v)-c) c - X b (m+(R+1+v)-b)) *
        Guard.layer Y m (R+s-(R+1+v)) a) =
      (X (m+(R+s)-c) c - X b (m+(R+s)-b)) * Guard.layer Y m 0 a := by
  rw [tied_earlier_history_reindex]
  have eq : (∑ ell ∈ range s, TiedEarlierProduct X Y m R s a b c ell) =
      TiedEarlierProduct X Y m R s a b c 0 := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr F.positive)]
    intro ell hell ne
    have lt := mem_range.mp hell
    have ell0 : 0 < ell := by omega
    have off : ¬h ∣ ell := by
      intro div
      have bound := Nat.le_of_dvd ell0 div
      omega
    have zero := F.off_grid_earlier_age (a := a) (hp.trans G.p_dvd) sbox lt off
    simp only [TiedEarlierProduct, zero, mul_zero]
  rw [eq]
  simp only [TiedEarlierProduct, Nat.sub_zero]

/-- A positive divisible age below `2h` is exactly the first grid age. -/
theorem TiedFirstYFailure.divisible_below_twice {Y : ℕ → ℕ → HField}
    {m M h s : ℕ} (F : TiedFirstYFailure Y m M h s)
    (hs : h ∣ s) (small : s < 2*h) : s = h := by
  obtain ⟨k, hk⟩ := hs
  have k0 : 0 < k := by
    by_contra no
    have : k = 0 := by omega
    simp [this] at hk
    have := F.positive
    omega
  have h0 : 0 < h := by
    by_contra no
    have hz : h = 0 := by omega
    simp [hz] at hk
    have := F.positive
    omega
  have k1 : k = 1 := by nlinarith [hk]
  simpa [k1] using hk

/-- The exact inactive-window equation, with earlier Y histories supported
only on their actual positive grid ages; no assumed earlier X period has
yet been used. -/
theorem Guard.tied_mixed_inactive_grid_history {X Y : ℕ → ℕ → HField}
    {m p h M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (hp : h ∣ p) (h0 : 0 < h)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a+b+c = m+m+(R+s))
    (offb : ¬h ∣ b) (offc : ¬h ∣ c) (am : a ≤ m) (window : m-p < a) :
    TiedMixedTerm X Y m (R+s) a b c R + TiedEarlierProduct X Y m R s a b c 0 +
      (∑ ell ∈ (Ico h s).filter (fun ell => h ∣ ell),
        TiedEarlierProduct X Y m R s a b c ell) = 0 := by
  have eq := G.tied_mixed_inactive_equation pol pulse F Rbox sbox hp aM bM cM sum
    offb offc am window
  rw [G.tied_earlier_history_grid_range F hp h0 sbox] at eq
  linear_combination eq

/-- In the actual inactive window at the first divisible age, both the
old-X/higher-Y term and every *positive* earlier-Y history term vanish.
The age-zero history remains as an explicit physical product. -/
theorem Guard.tied_mixed_inactive_first_divisible {X Y : ℕ → ℕ → HField}
    {m p h M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (hp : h ∣ p) (sh : s ≤ h)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a+b+c = m+m+(R+s))
    (offb : ¬h ∣ b) (offc : ¬h ∣ c) (am : a ≤ m) (window : m-p < a) :
    TiedMixedTerm X Y m (R+s) a b c R +
      (X (m+(R+s)-c) c - X b (m+(R+s)-b)) * Guard.layer Y m 0 a = 0 := by
  have eq := G.tied_mixed_inactive_equation pol pulse F Rbox sbox hp aM bM cM sum
    offb offc am window
  rw [G.tied_first_divisible_earlier_history F hp sbox sh] at eq
  exact eq

end SkewExistenceAyb.Induction
