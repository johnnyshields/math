/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.TwoCuts

/-!
# The slabs of the leaves

For `lem:two-cuts`, the private comparison identifies the ambient slab triangle. Its derivative
in the leaf's top letter kills the reciprocal border of `eq:local-block`. The remaining change
of units is triangular on each northeast flag, so the intrinsic and initial slab have the same
ranks, hence the same letters.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' E E' P : Diagram} {N b c A C len o a : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k : Coequal D D' len} {kr : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent k.xM i j = 0}
  {kT : Coequal E E' len} {krT : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent kT.xM i j = 0}

/-- The coefficient of a product is independent of a letter if all contributing coefficients
of its factors are independent of that letter. -/
theorem dh_coeff_mul_zero (n : ℕ+) {f g : PowerSeries HField} {m : ℕ}
    (hf : ∀ i ≤ m, dh n (coeff i f) = 0) (hg : ∀ i ≤ m, dh n (coeff i g) = 0) :
    dh n (coeff m (f * g)) = 0 := by
  rw [PowerSeries.coeff_mul, dh_sum]
  refine sum_eq_zero fun ij hij => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
  rw [dh_mul, hf _ (by omega), hg _ (by omega), zero_mul, mul_zero, add_zero]

/-- Taking the inverse of a unit preserves independence of the coefficients through `m`. -/
theorem dh_coeff_inv_zero (n : ℕ+) {f : PowerSeries HField} {m : ℕ}
    (f0 : PowerSeries.constantCoeff f ≠ 0) (hf : ∀ i ≤ m, dh n (coeff i f) = 0) :
    dh n (coeff m f⁻¹) = 0 := by
  have zero : dM n (toep m f) = 0 := by
    rw [dM_toep]
    ext i j
    simp only [toep, of_apply, dS, PowerSeries.coeff_mk, Matrix.zero_apply]
    split_ifs
    · exact hf _ (by have := i.isLt; omega)
    · rfl
  have e := congrArg (dM n) (show toep m f * toep m f⁻¹ = 1 by
    rw [toep_mul, PowerSeries.mul_inv_cancel _ f0, toep_one])
  rw [dM_mul, zero, Matrix.zero_mul, zero_add, dM_one] at e
  have z := congrArg (toep m f⁻¹ * ·) e
  rw [← Matrix.mul_assoc, toep_mul, PowerSeries.inv_mul_cancel _ f0, toep_one,
    Matrix.one_mul, Matrix.mul_zero] at z
  rw [dM_toep] at z
  have z' := congrFun (congrFun z ⟨m, by omega⟩) 0
  change (if 0 ≤ m then coeff (m - 0) (dS n f⁻¹) else 0) = 0 at z'
  simpa only [Nat.zero_le, ite_true, Nat.sub_zero, dS, PowerSeries.coeff_mk] using z'

/-- The input coefficients through a true cut are independent of every higher letter. -/
theorem prefix_dh_zero {D : Diagram} (hD : IsConnectedSkew D) {e : ℕ}
    (cut : IsCut D e) (n : ℕ+) (en : e < n) {i : ℕ} (ie : i ≤ e) :
    dh n (uA hD i) = 0 := by
  obtain ⟨Q, hQ, sp, -, u⟩ := exists_prefix hD cut
  rw [← u i ie]
  exact dh_uA hQ (by omega) i

private theorem proper_dh_zero {D : Diagram} (hD : IsConnectedSkew D) (sp : span D = len)
    {e : ℕ} (cut : IsCut D e) (n : ℕ+) (en : e < n) {p q : Fin (len + 1)}
    (pe : p.val ≤ e) : dh n (lM hD sp p q) = 0 := by
  change dM n (lM hD sp) p q = 0
  rw [dM_lM, Matrix.neg_apply, Matrix.mul_apply, neg_eq_zero]
  refine sum_eq_zero fun t _ => ?_
  rw [Matrix.mul_apply, sum_eq_zero, zero_mul]
  intro s _
  by_cases se : s.val ≤ e
  · have z : toep len (PowerSeries.X ^ (n : ℕ)) s t = 0 := by
      simp only [toep, of_apply, PowerSeries.coeff_X_pow]
      split_ifs with h₁ h₂
      · omega
      · rfl
      · rfl
    rw [z, mul_zero]
  · rw [lM_eq_zero_of_cut hD sp cut pe (by omega), zero_mul]

/-- On a row before a cut, the northeast kernel is independent of letters above that cut if its
right-hand unit coefficients on the retained columns are independent as well. -/
theorem kap_dh_zero {D : Diagram} (hD : IsConnectedSkew D) (sp : span D = len)
    {e x j : ℕ} (cut : IsCut D e) (n : ℕ+) (en : e < n) (xe : x ≤ e) (jlen : j ≤ len)
    (right : ∀ i ≤ e - j, dh n (uA (isConnectedSkew_rotate hD) i) = 0) :
    dh n (kap hD sp x j) = 0 := by
  have elen := sp ▸ cut.1
  rw [kap, ent_of_lt _ (by omega) (by omega), cM_eq, Matrix.neg_apply,
    Matrix.submatrix_apply, id_eq, dh_neg, neg_eq_zero]
  have rev : (⟨len - j, by omega⟩ : Fin (len + 1)).rev = ⟨j, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [rev, Matrix.mul_apply, dh_sum]
  refine sum_eq_zero fun q _ => ?_
  by_cases qj : j ≤ q.val
  swap
  · rw [show toep len (uS (isConnectedSkew_rotate hD))⁻¹ q ⟨j, by omega⟩ = 0 from
      ite_eq_right qj, mul_zero, dh_zero]
  by_cases qe : q.val ≤ e
  swap
  · rw [Matrix.mul_apply, sum_eq_zero, zero_mul, dh_zero]
    intro p _
    by_cases px : p.val ≤ x
    · rw [lM_eq_zero_of_cut hD sp cut (by omega : p.val ≤ e) (by omega : e < q.val), mul_zero]
    · rw [show toep len (uS hD)⁻¹ ⟨x, by omega⟩ p = 0 from ite_eq_right px, zero_mul]
  rw [dh_mul, Matrix.mul_apply, dh_sum, sum_eq_zero, zero_mul, zero_add]
  · rw [show toep len (uS (isConnectedSkew_rotate hD))⁻¹ q ⟨j, by omega⟩ =
        coeff (q.val - j) (uS (isConnectedSkew_rotate hD))⁻¹ from ite_eq_left qj,
      dh_coeff_inv_zero n (constantCoeff_uS _) (fun i hi => by
        simpa only [uS, PowerSeries.coeff_mk] using right i (by omega)), mul_zero]
  · intro p _
    by_cases px : p.val ≤ x
    · rw [show toep len (uS hD)⁻¹ ⟨x, by omega⟩ p = coeff (x - p.val) (uS hD)⁻¹ from
        ite_eq_left px, dh_mul, proper_dh_zero hD sp cut n en (by omega : p.val ≤ e), mul_zero,
        dh_coeff_inv_zero n (constantCoeff_uS _) (fun i hi => by
          have ie : i ≤ e := by omega
          simpa only [uS, PowerSeries.coeff_mk] using prefix_dh_zero hD cut n en ie),
        zero_mul, add_zero]
    · rw [show toep len (uS hD)⁻¹ ⟨x, by omega⟩ p = 0 from ite_eq_right px, zero_mul, dh_zero]

private theorem initial_cuts (H : CutHeading h hreach b c A C B)
    (W : Twin h hreach b c B k kr o kT krT) :
    IsCut D c ∧ IsCut D (b - 1) := by
  have cb := H.cb
  have two := W.sub.two
  have opening : ∀ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) → s + w < len →
      b + c ≤ w → b ≤ s := by
    intro s w pos sw wide
    have div := (domain_aligned W.sub.facts cb H.least pos sw (by omega)).1
    exact Nat.le_of_dvd (by have := pos.one_le; omega) div
  have first := W.cut_after H (i := 0) (by omega) fun s w pos sw wide q => by
    have := opening s w pos sw wide
    omega
  have last := W.cut_before H (i := 1) Nat.one_pos (by omega) fun s w pos sw wide q => by
    have := opening s w pos sw wide
    omega
  refine ⟨⟨by rw [k.span_left]; omega, ?_⟩, ⟨by rw [k.span_left]; omega, ?_⟩⟩
  · simpa only [zero_mul, zero_add] using first
  · simpa only [one_mul] using last

private theorem height_of_prefix {D P : Diagram} {t : ℕ}
    (e : ∀ i ≤ t, wordX P i = wordX D i ∧ wordY P i = wordY D i) :
    heightB P t = heightB D t := by
  unfold heightB wordHeight
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [(e i (by omega)).1, (e i (by omega)).2]

private theorem leaf_cuts_and_units (H : CutHeading h hreach b c A C B)
    (W : Twin h hreach b c B k kr o kT krT) {P' : Diagram}
    (M : Matched (D := P) (D' := P') k a (b + c)) (ha : b ∣ a) :
    IsCut P c ∧ IsCut P (b - 1) ∧
      (∀ t < b, dh (⟨b + c, by have := H.cb; omega⟩ : ℕ+) (uA k.left t) = 0) ∧
      (∀ t < b, dh (⟨b + c, by have := H.cb; omega⟩ : ℕ+)
        (uA (isConnectedSkew_rotate k.left) t) = 0) := by
  have cb := H.cb
  have two := W.sub.two
  have fit := W.sub.fit
  have roots := initial_cuts H (Twin.root H)
  have rootsT := initial_cuts H.turned (Twin.root H.turned)
  have spP := M.left.span_eq
  have gauges := leaf_gauges W.sub.facts H.least cb M ha rfl W.sub.facts.span
  have units := Offsets.commonUnits_item (g := c + 1) (n := c + 1) M.left k.left
    (fun s s0 sc => (gauges s s0 (by omega)).1) (fun s s0 sc => (gauges s s0 (by omega)).2)
    le_rfl
  have low : ∀ t ≤ c, wordX P t = wordX F t ∧ wordY P t = wordY F t := fun t tc =>
    letters_of_units h.left M.left.connected h.span_left spP (by have := H.two; omega)
      (g := c + 1) (by omega)
      (fun i ic => ((W.sub.units.left i (by omega)).trans (units.left i ic)).symm) t (by omega)
  have high : ∀ t ≤ c, wordX (rotate P) t = wordX (rotate F) t ∧
      wordY (rotate P) t = wordY (rotate F) t := fun t tc =>
    letters_of_units (isConnectedSkew_rotate h.left) (isConnectedSkew_rotate M.left.connected)
      (span_rotate.trans h.span_left) (span_rotate.trans spP) (by have := H.two; omega)
      (g := c + 1) (by omega)
      (fun i ic => ((W.sub.units.right i (by omega)).trans (units.right i ic)).symm) t (by omega)
  have cutP : IsCut P c := ⟨by omega, (height_of_prefix low).trans roots.1.2⟩
  have cutPT := (height_of_prefix high).trans rootsT.1.2
  rw [Induction.heightB_rotate M.left.connected (by omega), spP,
    show b + c - 1 - c = b - 1 by omega] at cutPT
  refine ⟨cutP, ⟨by omega, cutPT⟩, ?_, ?_⟩
  · intro t tb
    rw [← W.sub.units.left t tb]
    exact prefix_dh_zero h.left roots.2 _ (by change b - 1 < b + c; omega) (by omega)
  · intro t tb
    rw [← W.sub.units.right t tb]
    exact prefix_dh_zero (isConnectedSkew_rotate h.left) rootsT.2 _
      (by change b - 1 < b + c; omega) (by omega)

private theorem leaf_triangle (H : CutHeading h hreach b c A C B)
    (W : Twin h hreach b c B k kr o kT krT)
    (pos : IsPositiveItem (wordX D) (wordY D) a (a + (b + c)))
    (fit : a + (b + c) < len) (ha : b ∣ a) {x j : ℕ} (cx : c < x) (xj : x ≤ j) (jb : j < b) :
    kap k.left k.span_left (a + x) (a + j) = kap k.left k.span_left x j := by
  have cb := H.cb
  obtain ⟨i, hi⟩ := ha
  have ha' : a = i * b := by rwa [mul_comm] at hi
  have priv : ∀ y, c < y → y < b → (y : ZMod b) ≠ c := fun y cy yb e => by
    have := Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff y c b).1 e) yb cb
    omega
  have xz := zmod_ne_zero_of_lt (b := b) (n := x) (by omega) (by omega)
  have outer : ∀ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) → s + w < len →
      b + c < w → s ≤ a + x → a + x ≤ s + w → False := by
    intro s w item _ long sx xs
    rcases lt_trichotomy s a with sa | sa | sa
    · have q := item.above (a - 1) (by omega) (by omega)
      rw [pos.cut] at q
      omega
    · have q := item.above (a + (b + c)) (by omega) (by omega)
      rw [pos.ret] at q
      omega
    · have q := pos.above (s - 1) (by omega) (by omega)
      rw [item.cut] at q
      omega
  have initial : ∀ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) → s + w < len →
      b + c < w → s ≤ x → False := by
    intro s w item sw long sx
    have d := (domain_aligned W.sub.facts cb H.least item sw (by omega)).1
    have bd := Nat.le_of_dvd (by have := item.one_le; omega) d
    omega
  rw [Heading.kap_board (hreach := kr) (by omega) (by omega),
    Heading.kap_board (hreach := kr) (by omega) (by omega), ha', add_comm (i * b) x,
    add_comm (i * b) j]
  rcases xj.lt_or_eq with strict | eq
  · obtain ⟨r, rfl⟩ : ∃ r, j = x + r := ⟨j - x, by omega⟩
    rw [show x + r + i * b = x + i * b + r by omega]
    have jz : (x : ZMod b) + r ≠ c := by
      rw [← Nat.cast_add]
      exact priv _ (by omega) jb
    refine raw_shift H W.sub (by omega) (by omega) xz jz (by omega)
      (fun s w item sw long q => outer s w item sw long (by omega) (by omega))
      (fun s w item sw long q => initial s w item sw long q.1)
  · subst j
    exact raw_diag_shift H W.sub W.diag xz (priv x cx jb) (by omega)
      (fun s w item sw long q => outer s w item sw long (by omega) (by omega))
      (fun s w item sw long q => initial s w item sw long q.1.le)

/-- Removing an isolated slab's triangular change of units does not change any northeast rank. -/
theorem rk_triangular_pair {K L : ℕ → ℕ → HField} {α p t β : ℕ}
    (f g : PowerSeries HField) (f₀ : coeff 0 f = 1) (g₀ : coeff 0 g = 1)
    (eq : ∀ x ∈ Icc α p, ∀ j ∈ Icc t β,
      K x j = ∑ u ∈ Icc α x, ∑ v ∈ Icc j β, coeff (x - u) f * coeff (v - j) g * L u v) :
    rk K α p t β = rk L α p t β := by
  classical
  let toe (s : PowerSeries HField) (u v : ℕ) : HField := if v ≤ u then coeff (u - v) s else 0
  have unit (s : PowerSeries HField) (s₀ : coeff 0 s = 1) (l r : ℕ) :
      IsUnit (Matrix.of fun (x y : Icc l r) => toe s x y).det := by
    have tri : (Matrix.of fun (x y : Icc l r) => toe s x y).IsLowerTriangular :=
      fun x y xy => ite_eq_right (not_le_of_gt (show x.val < y.val from xy))
    rw [det_of_isLowerTriangular _ tri]
    simp [toe, s₀]
  let U : Matrix (Icc α p) (Icc α p) HField := Matrix.of fun x y => toe f x y
  let V : Matrix (Icc t β) (Icc t β) HField := Matrix.of fun x y => toe g x y
  let M : Matrix (Icc α p) (Icc t β) HField := Matrix.of fun x y => L x y
  have block : Matrix.of (fun (x : Icc α p) (y : Icc t β) => K x y) = U * M * V := by
    ext x y
    rw [of_apply, eq x x.2 y y.2, Matrix.mul_apply]
    simp only [U, V, M, Matrix.mul_apply, of_apply]
    have inner (v : ℕ) :
        ∑ u : Icc α p, toe f x u * L u v =
          ∑ u ∈ Icc α (x : ℕ), coeff (x.val - u) f * L u v := by
      rw [← sum_subtype (Icc α p) (fun _ => Iff.rfl) (fun u => toe f x u * L u v),
        ← sum_subset (Icc_subset_Icc_right (mem_Icc.1 x.2).2)]
      · exact sum_congr rfl fun u hu => by dsimp only [toe]; rw [ite_eq_left (mem_Icc.1 hu).2]
      · intro u hu hnot
        dsimp only [toe]
        rw [ite_eq_right (fun le => hnot (mem_Icc.2 ⟨(mem_Icc.1 hu).1, le⟩)), zero_mul]
    have out : (∑ v : Icc t β, (∑ u : Icc α p, toe f x u * L u v) * toe g v y) =
        ∑ v : Icc t β, (∑ u ∈ Icc α x.val, coeff (x.val - u) f * L u v) * toe g v y :=
      sum_congr rfl (fun v _ => congrArg (· * toe g v y) (inner v))
    rw [Finset.sum_comm, out,
      ← sum_subtype (Icc t β) (fun _ => Iff.rfl)
        (fun v => (∑ u ∈ Icc α x.val, coeff (x.val - u) f * L u v) * toe g v y),
      ← sum_subset (Icc_subset_Icc_left (mem_Icc.1 y.2).1)]
    · refine sum_congr rfl fun v hv => ?_
      dsimp only [toe]
      rw [ite_eq_left (mem_Icc.1 hv).1, sum_mul]
      exact sum_congr rfl fun u _ => by ring
    · intro v hv hnot
      dsimp only [toe]
      rw [ite_eq_right (fun le => hnot (mem_Icc.2 ⟨le, (mem_Icc.1 hv).2⟩)), mul_zero]
  rw [rk_eq_block, rk_eq_block, block, rank_mul_eq_left_of_isUnit_det V _ (unit g g₀ t β),
    rank_mul_eq_right_of_isUnit_det U M (unit f f₀ α p)]

private theorem slab_local_block (H : CutHeading h hreach b c A C B)
    (W : Twin h hreach b c B k kr o kT krT) {P' : Diagram}
    (M : Matched (D := P) (D' := P') k a (b + c))
    (pos : IsPositiveItem (wordX D) (wordY D) a (a + (b + c)))
    (fit : a + (b + c) < len) (ha : b ∣ a) {x j : ℕ} (cx : c < x) (xj : x ≤ j) (jb : j < b) :
    kap k.left k.span_left x j = ∑ p ∈ Icc (c + 1) x, ∑ q ∈ Icc j (b - 1),
      coeff (x - p) (M.left.nu k.left) * coeff (q - j) (M.left.mu k.left) *
        kap M.left.connected M.left.span_eq p q := by
  have cb := H.cb
  set l := b + c with el
  have spP : span P = l := M.left.span_eq
  let n : ℕ+ := ⟨l, by omega⟩
  have hn : (n : ℕ) = l := rfl
  have yb : l - j < b := by omega
  obtain ⟨cutP, cutP', left, right⟩ := leaf_cuts_and_units H W M ha
  have cut := (initial_cuts H W).2
  have init : dh n (kap k.left k.span_left x j) = 0 :=
    kap_dh_zero k.left k.span_left cut n (by omega) (by omega) (by omega)
      (fun i hi => right i (by omega))
  have dν : ∀ i < b, dh n (coeff i (M.left.nu k.left)) = 0 := by
    intro i ib
    unfold ItemOf.nu
    refine dh_coeff_mul_zero n ?_ ?_
    · intro s _
      simpa only [uS, PowerSeries.coeff_mk] using dh_uA M.left.connected (by omega : span P ≤ n) s
    · intro s hs
      refine dh_coeff_inv_zero n (constantCoeff_uS _) fun t ht => ?_
      simpa only [uS, PowerSeries.coeff_mk] using left t (by omega)
  have dμ : ∀ i < b, dh n (coeff i (M.left.mu k.left)) = 0 := by
    intro i ib
    unfold ItemOf.mu
    refine dh_coeff_mul_zero n ?_ ?_
    · intro s _
      have sp : span (rotate P) ≤ n := by rw [span_rotate]; omega
      simpa only [uS, PowerSeries.coeff_mk] using
        dh_uA (isConnectedSkew_rotate M.left.connected) sp s
    · intro s hs
      refine dh_coeff_inv_zero n (constantCoeff_uS _) fun t ht => ?_
      simpa only [uS, PowerSeries.coeff_mk] using right t (by omega)
  have block := M.left.local_block k.left k.span_left (x := x) (y := l - j) (by omega) (by omega)
  rw [show a + (b + c) - (l - j) = a + j by omega] at block
  change kap k.left k.span_left (a + x) (a + j) = _ at block
  rw [leaf_triangle H W pos fit ha cx xj jb] at block
  set f := M.left.nu k.left
  set g := M.left.mu k.left
  set κ := kap M.left.connected M.left.span_eq with hκ
  set χ := chi M.left.connected with hχ
  have block' : kap k.left k.span_left x j =
      (∑ p ∈ range (x + 1), ∑ q ∈ range (l - j + 1),
        coeff (x - p) f * coeff (l - j - q) g * κ p (l - q)) -
      coeff x f * coeff (l - j) g * χ⁻¹ := by
    rw [block]
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun p _ => sum_congr rfl fun q hq => by
        rw [mem_range] at hq
        have hq' : l - (l - q) = q := by omega
        simp only [κ, kap, hq']
    · rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _))]
      · rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _))]
        · simp
        · intro q _ q0
          simp [q0]
      · intro p _ p0
        exact sum_eq_zero fun q _ => by simp [p0]
  have nz : χ ≠ 0 := chi_ne_zero _
  have dκ : ∀ p ≤ x, ∀ q ≤ l - j, dh n (κ p (l - q)) = 0 := by
    intro p px q qj
    exact kap_dh_zero M.left.connected spP cutP' n (by omega) (by omega) (by omega)
      (fun i _ => dh_uA _ (by rw [span_rotate]; omega) i)
  have deriv := congrArg (dh n) block'
  rw [init, dh_sub, dh_sum, sum_eq_zero, zero_sub, dh_mul, dh_mul, dν x (by omega), dμ _ yb,
    zero_mul, mul_zero, add_zero, zero_mul, zero_add] at deriv
  swap
  · intro p hp
    rw [mem_range] at hp
    rw [dh_sum]
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    rw [dh_mul, dh_mul, dν _ (by omega), dμ _ (by omega), dκ _ (by omega) _ (by omega),
      zero_mul, mul_zero, add_zero, zero_mul, mul_zero, add_zero]
  have dχ : dh n χ = 1 := by rw [hχ, dh_chi _ (by omega), ite_eq_left (by omega)]
  have dinv : dh n χ⁻¹ = -(1 / χ ^ 2) := by
    rw [← one_div, dh_quot n nz, dh_one, dχ, zero_mul, mul_one, zero_sub, neg_div]
  rw [dinv, mul_neg, neg_neg, eq_comm, mul_eq_zero] at deriv
  have kill : coeff x f * coeff (l - j) g = 0 :=
    deriv.resolve_right (div_ne_zero one_ne_zero (pow_ne_zero 2 nz))
  rw [block', kill, zero_mul, sub_zero]
  rw [← sum_subset (show Icc (c + 1) x ⊆ range (x + 1) from fun p hp =>
    mem_range.2 (by have := mem_Icc.1 hp; omega))]
  · refine sum_congr rfl fun p hp => ?_
    have px := mem_Icc.1 hp
    rw [← sum_subset (show Icc (l - (b - 1)) (l - j) ⊆ range (l - j + 1) from fun q hq =>
      mem_range.2 (by have := mem_Icc.1 hq; omega))]
    · refine sum_bij (fun q _ => l - q) (fun q hq => mem_Icc.2 (by have := mem_Icc.1 hq; omega))
        (fun q hq s hs e => by have := mem_Icc.1 hq; have := mem_Icc.1 hs; omega)
        (fun q hq => ⟨l - q, mem_Icc.2 (by have := mem_Icc.1 hq; omega),
          by have := mem_Icc.1 hq; omega⟩) fun q hq => ?_
      have := mem_Icc.1 hq
      rw [show l - j - q = l - q - j by omega]
    · intro q hq out
      rw [mem_range] at hq
      have q' : b - 1 < l - q := by
        by_contra hz
        exact out (mem_Icc.2 (by omega))
      rw [hκ, kap_cut M.left.connected spP cutP'.2 (by omega) (by omega) q' (by omega), mul_zero]
  · intro p hp out
    rw [mem_range] at hp
    have pc : p ≤ c := by
      by_contra hz
      exact out (mem_Icc.2 (by omega))
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    rw [hκ, kap_cut M.left.connected spP cutP.2 (by omega) pc (by omega) (by omega), mul_zero]

/-- The slab of a positive leaf in any domain has the letters of the domain's first slab. -/
theorem positive_leaf_slab (H : CutHeading h hreach b c A C B)
    (W : Twin h hreach b c B k kr o kT krT)
    (pos : IsPositiveItem (wordX D) (wordY D) a (a + (b + c)))
    (fit : a + (b + c) < len) (ha : b ∣ a) {v : ℕ} (cv : c < v) (vb : v < b) :
    wordY D (a + v) = wordY D v ∧ wordX D (a + v) = wordX D v := by
  have cb := H.cb
  obtain ⟨P, hP⟩ := exists_itemWord k.left pos (by rw [k.span_left]; exact fit)
  have r : k.ReachLE 0 := fun i j _ _ ij => kr i j (by omega)
  obtain ⟨P', M, -⟩ := k.reach_match_item r hP pos (by omega)
  have spP := M.left.span_eq
  obtain ⟨cutP, cutP', -, -⟩ := leaf_cuts_and_units H W M ha
  obtain ⟨cutD, cutD'⟩ := initial_cuts H W
  have coeffs := constantCoeff_nu M.left k.left
  have f₀ : coeff 0 (M.left.nu k.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, coeffs.1]
  have g₀ : coeff 0 (M.left.mu k.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, coeffs.2]
  have full {Q : Diagram} (hQ : IsConnectedSkew Q) {m : ℕ} (spQ : span Q = m)
      (cut₁ : IsCut Q c) (cut₂ : IsCut Q (b - 1)) {p t : ℕ} (pv : p ≤ v) (vt : v ≤ t) :
      rk (kap hQ spQ) 0 p t m = rk (kap hQ spQ) (c + 1) p t (b - 1) := by
    have hcut₁ := cut₁.1
    have hcut₂ := cut₂.1
    exact rk_block (by omega) (by omega) (by omega)
      (fun x j x₁ j₁ jm => kap_cut hQ spQ cut₁.2 (by omega) (by omega) (by omega) jm)
      (fun x j x₁ j₁ jm => kap_cut hQ spQ cut₂.2 (by omega) x₁ j₁ jm)
  have flags (p t : ℕ) (pv : p ≤ v) (vt : v ≤ t) :
      rk (kap k.left k.span_left) 0 p t len =
        rk (kap M.left.connected spP) 0 p t (b + c) := by
    rw [full k.left k.span_left cutD cutD' pv vt, full M.left.connected spP cutP cutP' pv vt]
    refine rk_triangular_pair _ _ f₀ g₀ fun x hx j hj => ?_
    have := mem_Icc.1 hx
    have := mem_Icc.1 hj
    exact slab_local_block H W M pos fit ha (by omega) (by omega) (by omega)
  have f := flags v v le_rfl le_rfl
  have fY := flags (v - 1) v (by omega) le_rfl
  have fX := flags v (v + 1) le_rfl (by omega)
  have dY := wordY_eq_rank k.left k.span_left (p := v) (by omega) (by omega)
  have dX := wordX_eq_rank k.left k.span_left (p := v) (by omega)
  have pY := wordY_eq_rank M.left.connected spP (p := v) (by omega) (by omega)
  have pX := wordX_eq_rank M.left.connected spP (p := v) (by omega)
  rw [f, fY] at dY
  rw [f, fX] at dX
  rw [← hP.wordY_eq v (by omega), ← hP.wordX_eq v (by omega)]
  exact ⟨pY.trans dY.symm, pX.trans dX.symm⟩

private theorem relative_height {P D : Diagram} {s w m t : ℕ}
    (letters : ∀ j ≤ w, wordX P j = wordX D (s + j) ∧ wordY P j = wordY D (s + j))
    (mt : m ≤ t) (tw : t ≤ w) :
    heightB P t - heightB P m = heightB D (s + t) - heightB D (s + m) := by
  unfold heightB wordHeight
  rw [show t + 1 = (m + 1) + (t - m) by omega,
    show s + t + 1 = (s + m + 1) + (t - m) by omega,
    sum_range_add _ (m + 1), sum_range_add _ (s + m + 1)]
  have e : ∑ j ∈ range (t - m), (wordY P (m + 1 + j) - wordX P (m + 1 + j)) =
      ∑ j ∈ range (t - m), (wordY D (s + m + 1 + j) - wordX D (s + m + 1 + j)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    obtain ⟨eX, eY⟩ := letters (m + 1 + j) (by omega)
    rw [eX, eY, show s + (m + 1 + j) = s + m + 1 + j by omega]
  rw [e]
  ring

/-- Leaves nested in a word are handled in the first domain where their opening is at a cut. -/
theorem leaf_slabs (H : CutHeading h hreach b c A C B) : LeafSlabs F N b c := by
  have cb := H.cb
  have all : ∀ len : ℕ, ∀ (D D' E E' : Diagram) (k : Coequal D D' len)
      (kr : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent k.xM i j = 0) (o : ℕ)
      (kT : Coequal E E' len)
      (krT : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent kT.xM i j = 0),
      Twin h hreach b c B k kr o kT krT → LeafSlabs D len b c := by
    intro len
    induction len using Nat.strong_induction_on with
    | _ len IH =>
      intro D D' E E' k kr o kT krT W a v a1 ha fit ret above cv vb
      by_cases cut : heightB D (a - 1) = 1
      · have pos : IsPositiveItem (wordX D) (wordY D) a (a + (b + c)) :=
          ⟨a1, by omega, cut, ret.trans cut, fun t at' ht => by rw [← cut]; exact above t at' ht⟩
        exact positive_leaf_slab H W pos fit ha cv vb
      have cw := closedWord_wordX_wordY k.left
      have base : 1 < heightB D (a - 1) := by
        have p := cw.height_pos (a - 1) (by rw [k.span_left]; omega)
        change 0 < heightB D (a - 1) at p
        omega
      have a2 : 1 ≤ a - 1 := by
        by_contra n
        rw [show a - 1 = 0 by omega, show heightB D 0 = 1 from cw.height_first] at base
        omega
      obtain ⟨s, e, sa, ae, pos, el⟩ := exists_covering_item k.left a2
        (show a - 1 < a + (b + c) by omega) (by rw [k.span_left]; exact fit)
        (fun t st ta hc => by
          rcases (show t = a - 1 ∨ a ≤ t by omega) with eq | le
          · exact cut (eq ▸ hc.2)
          · have := above t le ta
            have := hc.2
            omega)
      have ae' : a + (b + c) < e := by
        by_contra n
        rw [show a + (b + c) = e by omega, show heightB D e = 1 from pos.ret] at ret
        omega
      obtain ⟨w, rfl⟩ : ∃ w, e = s + w := ⟨e - s, by omega⟩
      rw [k.span_left] at el
      obtain ⟨P, P', Q, Q', j, jr, jT, jrT, hs, -, W', letters⟩ :=
        W.child H pos el (show b + c < w by omega)
      have d : b ∣ a - s := Nat.dvd_sub ha hs
      have relative : heightB P (a - s + (b + c)) = heightB P (a - s - 1) := by
        have eq := relative_height letters (m := a - s - 1) (t := a - s + (b + c))
          (by omega) (by omega)
        rw [show s + (a - s + (b + c)) = a + (b + c) by omega,
          show s + (a - s - 1) = a - 1 by omega, ret, sub_self] at eq
        omega
      have relAbove : ∀ t, a - s ≤ t → t < a - s + (b + c) →
          heightB P (a - s - 1) < heightB P t := by
        intro t st te
        have eq := relative_height letters (m := a - s - 1) (t := t) (by omega) (by omega)
        rw [show s + (a - s - 1) = a - 1 by omega] at eq
        have := above (s + t) (by omega) (by omega)
        omega
      have child := IH w (by omega) P P' Q Q' j jr (o + s) jT jrT W'
        (a - s) v (by omega) d (by omega) relative relAbove cv vb
      have e := letters (a - s + v) (by omega)
      rw [show s + (a - s + v) = a + v by omega] at e
      have first := letters_of_units k.left j.left k.span_left j.span_left
        (by omega) (g := b) (by have := W'.sub.two; omega)
        (fun t tb => (W'.sub.units.left t tb).symm.trans (W.sub.units.left t tb)) v vb
      exact ⟨e.2.symm.trans (child.1.trans first.2), e.1.symm.trans (child.2.trans first.1)⟩
  exact all N F G _ _ h hreach 0 h.rot (reach_rot hreach) (Twin.root H)

/-- **`lem:two-cuts`** with items of any width: the first word has a proper chart of period `b`. -/
theorem two_cuts_of_heading (H : CutHeading h hreach b c A C B) (B0 : B ≠ 0) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b :=
  two_cuts H B0 (leaf_slabs H)

/-- The two-cut chart criterion on a physical comparison. -/
theorem two_cuts_proved : TwoCutsStatement := by
  intro F G N b c A C h hreach B cb cN span long B0 least facts bA AN bdA bC CN bdC cutA cutC
  have length : if c = 0 then 4 * b ≤ N else 5 * b + c ≤ N := by
    split_ifs with hc
    · simpa [hc] using long
    · have bound : 5 * b ≤ N - c := by simpa [hc] using long
      omega
  exact two_cuts_of_heading (h := h) (hreach := hreach)
    ⟨facts, cb, length, least, bA, AN, bdA, cutA, bC, CN, bdC, cutC⟩ B0

/-! ## A word with a nested leaf -/

private def leafX (i : ℕ) : ℤ := if i ∈ [1, 4, 7, 9, 10, 12, 13, 15] then 1 else 0

private def leafY (i : ℕ) : ℤ := if i ∈ [0, 1, 3, 4, 6, 7, 10, 13] then 1 else 0

private theorem leafWord : ClosedWord 15 leafX leafY where
  pos := by decide
  cap_zero := by decide
  cap_span := by decide
  binary i _ _ := by unfold leafX leafY; split_ifs <;> simp
  height_pos i hi := by interval_cases i <;> decide +kernel
  height_span := by decide +kernel

/-- A word of span `15` with wide item `[3, 12]`, nested leaf `[6, 9]` and slab at `7, 8`.
The two cuts of `lem:two-cuts` at pitch `3` are at `2` and `12`. -/
theorem nested_leaf_word_satisfiable :
    ∃ F : Diagram, IsConnectedSkew F ∧ span F = 15 ∧
      IsPositiveItem (wordX F) (wordY F) 3 12 ∧
      heightB F 2 = 1 ∧ heightB F 12 = 1 ∧
      heightB F 9 = heightB F 5 ∧ (∀ t, 6 ≤ t → t < 9 → heightB F 5 < heightB F t) ∧
      wordX F 7 = 1 ∧ wordY F 7 = 1 ∧ wordX F 8 = 0 ∧ wordY F 8 = 0 := by
  obtain ⟨F, hF, sp, w, -⟩ := exists_connectedSkew_of_closedWord leafWord
  have heights : ∀ i ≤ 15, heightB F i = wordHeight leafX leafY i := by
    intro i hi
    unfold heightB wordHeight
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    rw [(w t (by omega)).1, (w t (by omega)).2]
  have h2 : heightB F 2 = 1 := by rw [heights _ (by decide)]; decide +kernel
  have h12 : heightB F 12 = 1 := by rw [heights _ (by decide)]; decide +kernel
  refine ⟨F, hF, sp, ?_, h2, h12, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, h2, h12, fun t ht ts => ?_⟩
    change 1 < heightB F t
    rw [heights _ (by omega)]
    interval_cases t <;> decide +kernel
  · rw [heights _ (by decide), heights 5 (by decide)]
    decide +kernel
  · intro t ht th
    rw [heights _ (by decide), heights t (by omega)]
    interval_cases t <;> decide +kernel
  · exact (w 7 (by decide)).1
  · exact (w 7 (by decide)).2
  · exact (w 8 (by decide)).1
  · exact (w 8 (by decide)).2

end SkewExistenceAyb.CutDomains
