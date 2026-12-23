-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/SeamBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/SeamBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/SeamBlock.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.SeamFibers

/-!
# One diagonal block of the paired top-degree matrix

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"): "the private block is band
triangular with its actual diagonal blocks", and "Each such band is consequently one connected
actual proper component `B_i` of span `u`", whose block is the Jacobi–Trudi matrix of `B_i`.

A block is given by a finite type `T` mapped injectively onto the rows of one fine label `c`, its
row labels `ρ` and its column labels `κ ∘ e` through the pairing `e`.

* `block_ne_zero`: for a label with a window the Jacobi–Trudi determinant of the block is nonzero:
  the window sits over a height-one floor, so it is dominated (`win_dom`).
* `block_cellSchur`: for an internal band `1 ≤ a < L` of a source `S = v + cells(P)` with
  `𝒫(g, u)` heights, the determinant is `± ∏_{C ∈ bandComponents S g u a} s_C`: the rows and
  columns of the block carry the betas of `P` in `[a g, a g + u]`, which are the lists of
  `band_block_schur`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Finset

/-- **An injective map onto the image of another is a bijection matching values.** -/
theorem exists_equiv_of_image {A B : Type*} [Fintype A] [Fintype B] (f : A → ℤ) (f' : B → ℤ)
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (h : univ.image f = univ.image f') : ∃ e : B ≃ A, ∀ b, f (e b) = f' b := by
  have hex : ∀ b, ∃ a, f a = f' b := fun b => by
    have : f' b ∈ univ.image f := h ▸ mem_image_of_mem f' (mem_univ b)
    obtain ⟨a, -, ha⟩ := mem_image.mp this
    exact ⟨a, ha⟩
  choose φ hφ using hex
  refine ⟨Equiv.ofBijective φ ⟨fun b b' hb => hf' (by rw [← hφ, ← hφ, hb]), fun a => ?_⟩, hφ⟩
  have : f a ∈ univ.image f' := h ▸ mem_image_of_mem f (mem_univ a)
  obtain ⟨b, -, hb⟩ := mem_image.mp this
  exact ⟨b, hf (by rw [hφ, hb])⟩

/-- **Two blocks with the same row and column values have one determinant up to sign.** -/
theorem jt_det_of_images {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (rr cc : A → ℤ) (rr' cc' : B → ℤ) (hr : Function.Injective rr) (hc : Function.Injective cc)
    (hr' : Function.Injective rr') (hc' : Function.Injective cc')
    (h1 : univ.image rr = univ.image rr') (h2 : univ.image cc = univ.image cc') :
    (jtMat rr' cc').det = (jtMat rr cc).det ∨ (jtMat rr' cc').det = -(jtMat rr cc).det := by
  obtain ⟨f, hf⟩ := exists_equiv_of_image rr rr' hr hr' h1
  obtain ⟨f', hf'⟩ := exists_equiv_of_image cc cc' hc hc' h2
  have e : jtMat rr' cc' = ((jtMat rr cc).submatrix id (f.symm.trans f')).submatrix f f := by
    ext s t; simp [jtMat, hf, hf']
  rw [e, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (f.symm.trans f')) with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

section Block

variable {m : ℕ} {ρ κ : Fin m → ℕ} {g u L : ℕ}

theorem card_bij_val {T : Type*} [Fintype T] (val : T → Fin m) (hv : Function.Injective val)
    (p : Fin m → Prop) [DecidablePred p] (hp : ∀ i, (∃ t, val t = i) ↔ p i)
    (q : Fin m → Prop) [DecidablePred q] :
    (univ.filter fun t => q (val t)).card = (univ.filter fun i => p i ∧ q i).card := by
  refine Finset.card_bij (fun t _ => val t) (fun t ht => ?_) (fun a _ b _ h => hv h)
    (fun i hi => ?_)
  · simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact ⟨(hp _).mp ⟨t, rfl⟩, ht⟩
  · simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨t, rfl⟩ := (hp i).mpr hi.1
    exact ⟨t, by simpa using hi.2, rfl⟩

/-- **A block of a label with a window is nonzero.** -/
theorem block_ne_zero (h : SeamHeights ρ κ g u L) (e : Fin m ≃ Fin m)
    (he : ∀ i, fineC g u L (κ (e i)) = fineR g u L (ρ i)) {c : ℕ} (hc : HasWin L c)
    {T : Type*} [Fintype T] [DecidableEq T] (val : T → Fin m) (hv : Function.Injective val)
    (hrange : ∀ i, (∃ t, val t = i) ↔ fineR g u L (ρ i) = c) :
    (jtMat (fun t => (ρ (val t) : ℤ)) (fun t => (κ (e (val t)) : ℤ))).det ≠ 0 := by
  obtain ⟨hR, hC⟩ := fine_window h.hu h.hu2 h.hL hc
  obtain ⟨hle, h1, -⟩ := win_hgt h hc
  have hiLt := winHi_lt h.hu h.hL hc
  refine jtMat_det_ne_zero (fun s t hst => hv (h.ρinj (by exact_mod_cast hst)))
    (fun s t hst => hv (e.injective (h.κinj (by exact_mod_cast hst)))) fun t => ?_
  -- integer levels below `0` are empty on both sides
  rcases lt_or_ge t 0 with ht | ht
  · have e0 : (univ.filter fun s : T => ((ρ (val s) : ℕ) : ℤ) ≤ t) = ∅ := by
      ext s; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
    rw [e0]; exact Nat.zero_le _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
  have er : (univ.filter fun s : T => ((ρ (val s) : ℕ) : ℤ) ≤ n) =
      univ.filter fun s : T => ρ (val s) ≤ n := filter_congr fun s _ => by omega
  have ec : (univ.filter fun s : T => ((κ (e (val s)) : ℕ) : ℤ) ≤ n) =
      univ.filter fun s : T => κ (e (val s)) ≤ n := filter_congr fun s _ => by omega
  rw [er, ec, card_bij_val val hv _ hrange (fun i => ρ i ≤ n),
    card_bij_val val hv _ hrange (fun i => κ (e i) ≤ n)]
  have r1 : (univ.filter fun i => fineR g u L (ρ i) = c ∧ ρ i ≤ n) =
      univ.filter fun i => (winLo g u L c < ρ i ∧ ρ i ≤ winHi g u L c) ∧ ρ i ≤ n :=
    filter_congr fun i _ => by rw [hR _ (h.ρpos i) (h.ρle i)]
  have r2 : (univ.filter fun i => fineR g u L (ρ i) = c ∧ κ (e i) ≤ n).card =
      (univ.filter fun j => (winLo g u L c < κ j ∧ κ j ≤ winHi g u L c) ∧ κ j ≤ n).card := by
    refine Finset.card_bij (fun i _ => e i) (fun i hi => ?_) (fun a _ b _ hab => e.injective hab)
      (fun j hj => ⟨e.symm j, ?_, by simp⟩)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨(hC _ (h.κlt _)).mp (by rw [he]; exact hi.1), hi.2⟩
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢
      rw [← he, e.apply_symm_apply]
      exact ⟨(hC _ (h.κlt _)).mpr hj.1, hj.2⟩
  rw [r1, r2]
  exact win_dom ρ κ h1 (fun t h1 h2 => h.pos t (by omega)) n

end Block

/-! ### Internal bands are Jacobi–Trudi matrices of their band components -/

open BandBlock in
/-- **An internal block is the Jacobi–Trudi matrix of its band components, up to sign.**  The rows
carry the row betas of `P` in `[a g, a g + u]` and the columns its column betas there. -/
theorem block_cellSchur {n : ℕ} (P : Profile n) (v : ℤ × ℤ) {S : Diagram}
    (hS : S = translate v P.cells) {g u L : ℕ} (hH : HasPHeights S g u) (hL : span S / g = L)
    (hug : u < g) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L) {T : Type*} [Fintype T] [DecidableEq T]
    (rr cc : T → ℤ) (hr : Function.Injective rr) (hc : Function.Injective cc)
    (hrow : univ.image rr = (univ.image P.xi).filter fun x =>
      ((a * g : ℕ) : ℤ) ≤ x ∧ x ≤ ((a * g : ℕ) : ℤ) + u)
    (hcol : univ.image cc = (univ.image P.zeta).filter fun x =>
      ((a * g : ℕ) : ℤ) ≤ x ∧ x ≤ ((a * g : ℕ) : ℤ) + u) :
    (jtMat rr cc).det = ∏ C ∈ bandComponents S g u a, cellSchur C ∨
      (jtMat rr cc).det = -∏ C ∈ bandComponents S g u a, cellSchur C := by
  obtain ⟨hw, k, hk, hdet⟩ := band_block_schur P v hS hH hL hug ha1 haL
  -- the cut conditions, as in `band_block_schur`
  obtain ⟨-, -, hN, -, hsing⟩ := hH
  rw [hL] at hN hsing
  have hg : 0 < g := by omega
  have hsp : P.xi 0 = span S := by rw [hS, span_translate, Profile.span_cells]
  have hξ0 : ((a * g : ℕ) : ℤ) + u < P.xi 0 := by
    rw [hsp, hN]
    have : a * g < L * g := Nat.mul_lt_mul_of_pos_right haL hg
    push_cast at this ⊢; omega
  have hmin : minContent S = content v := by
    rw [hS, minContent_translate P.cells_nonempty, minContent_profile_cells]; ring
  have hcut : ∀ {c : ℤ}, IsSingletonAt S c → NoInterior P c := by
    intro c hc x hx e
    have hx' : x + v ∈ interior S := by
      rw [hS]; unfold interior; rw [filter_interior_translate]
      exact mem_translate.mpr (by rw [add_sub_cancel_right]; exact hx)
    exact noInterior_of_singleton hc _ hx' (by rw [content_add, e, hmin]; ring)
  have hs1 : IsSingletonAt S (((a * g : ℕ) : ℤ) - 1) := by
    have h := (hsing (a - 1) (by omega)).2
    have e1 : (((((a - 1) + 1) * g - 1 : ℕ)) : ℤ) = ((a * g : ℕ) : ℤ) - 1 := by
      have : 1 ≤ a * g := Nat.mul_pos (by omega) hg
      rw [show a - 1 + 1 = a by omega]; push_cast [Nat.cast_sub this]; ring
    rwa [e1] at h
  have hs2 : IsSingletonAt S (((a * g : ℕ) : ℤ) + u) := by
    have h := (hsing a haL).1
    rwa [show (((u + a * g : ℕ)) : ℤ) = ((a * g : ℕ) : ℤ) + u by push_cast; ring] at h
  generalize ((a * g : ℕ) : ℤ) = w at hw hk hdet hrow hcol hξ0 hs1 hs2
  have hlo := hcut hs1
  have hhi := hcut hs2
  have hp1 := one_le_pIdx (P := P) (w := w) (u := (u : ℤ)) hξ0
  have hqn := qIdx_le (P := P) hw
  -- the window lists of `band_block_schur`
  set rr' : Fin k → ℤ := fun s => xiN P (pIdx P w u + s)
  set cc' : Fin k → ℤ := fun t => zetaN P (pIdx P w u - 1 + t)
  have hM : (Matrix.of fun s t : Fin k => SkewGluing.hh (winXi P w u k s - winZeta P w u k t)) =
      jtMat rr' cc' := by
    ext s t
    simp only [Matrix.of_apply, jtMat, winXi, winZeta, rr', cc', hh_eq_complete]
    rw [sub_sub_sub_cancel_right]
  rw [hM] at hdet
  have hr' : Function.Injective rr' := fun s t hst => by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := xiN_anti P (show pIdx P w u + s < pIdx P w u + t by omega)
        (show pIdx P w u + t < n + 1 by have := t.2; omega)
      simp only [rr'] at hst; omega
    · have := xiN_anti P (show pIdx P w u + t < pIdx P w u + s by omega)
        (show pIdx P w u + s < n + 1 by have := s.2; omega)
      simp only [rr'] at hst; omega
  have hc' : Function.Injective cc' := fun s t hst => by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := zetaN_anti P (show pIdx P w u - 1 + s < pIdx P w u - 1 + t by omega)
        (show pIdx P w u - 1 + t < n + 1 by have := t.2; omega)
      simp only [cc'] at hst; omega
    · have := zetaN_anti P (show pIdx P w u - 1 + t < pIdx P w u - 1 + s by omega)
        (show pIdx P w u - 1 + s < n + 1 by have := s.2; omega)
      simp only [cc'] at hst; omega
  have himr : univ.image rr' = (univ.image P.xi).filter fun x => w ≤ x ∧ x ≤ w + u := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_filter, rr']
    constructor
    · rintro ⟨s, rfl⟩
      have hj : pIdx P w u + s < n + 1 := by have := s.2; omega
      refine ⟨⟨⟨_, hj⟩, (xiN_fin P ⟨_, hj⟩).symm⟩, ?_⟩
      exact (xi_window_iff hw (by positivity) hlo hξ0 hj).mpr ⟨by omega, by have := s.2; omega⟩
    · rintro ⟨⟨j, rfl⟩, hx⟩
      rw [← xiN_fin] at hx ⊢
      have := (xi_window_iff hw (by positivity) hlo hξ0 j.2).mp hx
      exact ⟨⟨j - pIdx P w u, by omega⟩, by simp only; rw [show pIdx P w u + (j - pIdx P w u) =
        (j : ℕ) by omega]⟩
  have himc : univ.image cc' = (univ.image P.zeta).filter fun x => w ≤ x ∧ x ≤ w + u := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_filter, cc']
    constructor
    · rintro ⟨s, rfl⟩
      have hj : pIdx P w u - 1 + s < n + 1 := by have := s.2; omega
      refine ⟨⟨⟨_, hj⟩, (zetaN_fin P ⟨_, hj⟩).symm⟩, ?_⟩
      exact (zeta_window_iff hw hhi hj).mpr ⟨by have := s.2; omega, by omega⟩
    · rintro ⟨⟨j, rfl⟩, hx⟩
      rw [← zetaN_fin] at hx ⊢
      have := (zeta_window_iff hw hhi j.2).mp hx
      exact ⟨⟨j + 1 - pIdx P w u, by omega⟩, by simp only; rw [show pIdx P w u - 1 +
        (j + 1 - pIdx P w u) = (j : ℕ) by omega]⟩
  rcases jt_det_of_images rr cc rr' cc' hr hc hr' hc' (hrow.trans himr.symm)
    (hcol.trans himc.symm) with h | h
  · left; rw [← h, hdet]
  · right; rw [← hdet, h, neg_neg]

end SkewRibbonPeriod
