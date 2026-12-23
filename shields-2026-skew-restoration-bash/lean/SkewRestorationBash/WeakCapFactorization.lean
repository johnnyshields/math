/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.IndividualMiddle
import SkewRestorationBash.Exit.SingleHprodTop
import SkewRestorationBash.Exit.SingleInventoryCore
import SkewRestorationBash.Exit.SingleFaithfulBridge

/-!
# The determinant of a weak cap is a product of connected Schur functions and units

A complete weak cap splits at every index where all earlier columns exceed all later rows.  The
determinant is the product of the determinants of the pieces.  A piece with no such index and a
strict diagonal is the Schur function of a connected profile, and a piece of size one with an equal
row and column is a genuine scalar unit.
-/

namespace SkewRestorationBash

open SkewGluing SkewCofactorIndependence
open SkewCoframeRigidity.CapRecognition (WeakCap)

/-- A connected component of a weak cap: a profile.  Its Schur function is a determinant of size
`m + 1`. -/
abbrev CapComponent := Σ m : ℕ, Profile m


theorem weakCap_detA_eq_betaDet {r : ℕ} (B : WeakCap r) : B.detA = betaDet B.X B.Y := by
  simp only [WeakCap.detA, betaBoard, betaDet,
    SkewRibbonRecognition.Endpoints.complete_eq_hh]

theorem betaDet_split {k q : ℕ} (X Y : Fin (k + q) → ℤ)
    (hz : ∀ (i : Fin q) (j : Fin k), X (Fin.natAdd k i) - Y (Fin.castAdd q j) < 0) :
    betaDet X Y = betaDet (fun i : Fin k => X (Fin.castAdd q i)) (fun i : Fin k => Y (Fin.castAdd q i)) *
      betaDet (fun i : Fin q => X (Fin.natAdd k i)) (fun i : Fin q => Y (Fin.natAdd k i)) := by
  have hz' : ∀ (i : Fin q) (j : Fin k), X (Fin.natAdd k i) - (0 + Y (Fin.castAdd q j)) < 0 :=
    fun i j => by have := hz i j; omega
  have := Hprod.det_jt_splice (fun i : Fin k => X (Fin.castAdd q i))
    (fun i : Fin k => Y (Fin.castAdd q i)) (fun i : Fin q => X (Fin.natAdd k i))
    (fun i : Fin q => Y (Fin.natAdd k i)) 0 hz'
  have e1 : (Fin.append (fun i => 0 + X (Fin.castAdd q i)) fun i : Fin q => X (Fin.natAdd k i)) = X := by
    funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  have e2 : (Fin.append (fun j => 0 + Y (Fin.castAdd q j)) fun i : Fin q => Y (Fin.natAdd k i)) = Y := by
    funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  rw [e1, e2] at this
  exact this

/-- The first `k` pieces of a weak cap. -/
def capLead {k q : ℕ} (c : WeakCap (k + q)) : WeakCap k where
  X := fun i => c.X (Fin.castAdd q i)
  Y := fun i => c.Y (Fin.castAdd q i)
  X_anti := c.X_anti.comp_strictMono (fun a b h => by
    rw [Fin.lt_def] at h ⊢; simpa using h)
  Y_anti := c.Y_anti.comp_strictMono (fun a b h => by
    rw [Fin.lt_def] at h ⊢; simpa using h)
  Y_pos i := c.Y_pos _
  Y_le i := c.Y_le _

/-- The last `q` pieces of a weak cap. -/
def capTail {k q : ℕ} (c : WeakCap (k + q)) : WeakCap q where
  X := fun i => c.X (Fin.natAdd k i)
  Y := fun i => c.Y (Fin.natAdd k i)
  X_anti := c.X_anti.comp_strictMono (fun a b h => by
    rw [Fin.lt_def] at h ⊢; simpa using h)
  Y_anti := c.Y_anti.comp_strictMono (fun a b h => by
    rw [Fin.lt_def] at h ⊢; simpa using h)
  Y_pos i := c.Y_pos _
  Y_le i := c.Y_le _

/-- **A weak cap determinant is a product of connected Schur functions and units.**  The sizes
add: each connected component of a profile with `m + 1` rows has size `m + 1`, and each unit has
size one. -/
theorem weakCap_factorization : ∀ (r : ℕ) (c : WeakCap r), ∃ (comp : Multiset CapComponent) (u : ℕ),
    c.detA = (comp.map fun x => x.2.schur).prod ∧ r = (comp.map fun x => x.1 + 1).sum + u := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro c
  by_cases hcut : ∃ k : ℕ, ∃ hk0 : 0 < k, ∃ hkr : k < r,
      c.X ⟨k, hkr⟩ < c.Y ⟨k - 1, by omega⟩
  · obtain ⟨k, hk0, hkr, hlt⟩ := hcut
    obtain ⟨q, rfl⟩ : ∃ q, r = k + q := ⟨r - k, by omega⟩
    have hz : ∀ (i : Fin q) (j : Fin k), c.X (Fin.natAdd k i) - c.Y (Fin.castAdd q j) < 0 := by
      intro i j
      have h1 : c.X (Fin.natAdd k i) ≤ c.X ⟨k, hkr⟩ :=
        c.X_anti.antitone (show (⟨k, hkr⟩ : Fin (k + q)) ≤ Fin.natAdd k i from by
          rw [Fin.le_def]; simp)
      have h2 : c.Y ⟨k - 1, by omega⟩ ≤ c.Y (Fin.castAdd q j) :=
        c.Y_anti.antitone (show Fin.castAdd q j ≤ (⟨k - 1, by omega⟩ : Fin (k + q)) from by
          rw [Fin.le_def]; simp; omega)
      omega
    obtain ⟨comp1, u1, h1, s1⟩ := ih k (by omega) (capLead c)
    obtain ⟨comp2, u2, h2, s2⟩ := ih q (by omega) (capTail c)
    refine ⟨comp1 + comp2, u1 + u2, ?_, ?_⟩
    · rw [weakCap_detA_eq_betaDet, betaDet_split c.X c.Y hz]
      rw [weakCap_detA_eq_betaDet] at h1 h2
      simp only [capLead, capTail] at h1 h2
      rw [h1, h2, Multiset.map_add, Multiset.prod_add]
    · rw [Multiset.map_add, Multiset.sum_add]; omega
  · push Not at hcut
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      exact ⟨0, 0, by simpa using SkewCoframeRigidity.CapRecognition.WeakCap.detA_zero c, by simp⟩
    · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      by_cases hs : ∀ i, c.Y i < c.X i
      · -- one connected profile
        let t := c.Y (Fin.last m)
        let B : Profile.BetaPair m :=
          { xi := fun i => c.X i - t
            zeta := fun i => c.Y i - t
            xi_strictAnti := fun a b h => by
              have := c.X_anti h; show c.X b - t < c.X a - t; omega
            zeta_strictAnti := fun a b h => by
              have := c.Y_anti h; show c.Y b - t < c.Y a - t; omega
            zeta_last := by simp [t]
            zeta_le_xi_succ := fun j => by
              have := hcut (j.val + 1) (by omega) (by have := j.isLt; omega)
              have e1 : (⟨j.val + 1 - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := by
                apply Fin.ext; simp
              have e2 : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (m + 1)) = j.succ := by
                apply Fin.ext; simp
              rw [e1, e2] at this
              show c.Y j.castSucc - t ≤ c.X j.succ - t
              omega
            xi_last_pos := by
              have := hs (Fin.last m)
              simp only [t]; omega }
        let P := Profile.ofBetaPair B
        have hxi : P.xi = B.xi := congrArg Profile.BetaPair.xi
          (Profile.equivBetaPair.right_inv B)
        have hze : P.zeta = B.zeta := congrArg Profile.BetaPair.zeta
          (Profile.equivBetaPair.right_inv B)
        refine ⟨{⟨m, P⟩}, 0, ?_, by simp⟩
        rw [weakCap_detA_eq_betaDet]
        simp only [Multiset.map_singleton, Multiset.prod_singleton]
        rw [schur_eq_det_jtMatrix, hxi, hze]
        unfold betaDet jtMatrix
        congr 2
        ext i j
        simp only [Matrix.of_apply, B]
        congr 1; ring
      · push Not at hs
        obtain ⟨i, hi⟩ := hs
        have hi' : c.Y i = c.X i := le_antisymm (c.Y_le i) hi
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          have hi0 : i = 0 := Fin.ext (by have := i.isLt; omega)
          subst hi0
          refine ⟨0, 1, ?_, by simp⟩
          rw [weakCap_detA_eq_betaDet]
          unfold betaDet
          rw [Matrix.det_fin_one]
          simp only [Matrix.of_apply]
          rw [hi', sub_self, hh_zero]
          simp
        · exfalso
          rcases Nat.eq_zero_or_pos i.val with h0 | h0
          · have h1 := hcut 1 (by omega) (by omega)
            have e0 : i = 0 := Fin.ext h0
            subst e0
            have hlt := c.X_anti (show (0 : Fin (m + 1)) < ⟨1, by omega⟩ from by
              rw [Fin.lt_def]; simp)
            have e1 : (⟨1 - 1, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
            rw [e1] at h1
            omega
          · have hiL := i.isLt
            have h1 := hcut i.val h0 i.isLt
            have hlt := c.Y_anti (show (⟨i.val - 1, by omega⟩ : Fin (m + 1)) < i from by
              rw [Fin.lt_def]; simp only [Fin.val_mk]; omega)
            have hX : c.X ⟨i.val, i.isLt⟩ = c.X i := rfl
            omega

section Multisets

variable {ι : Type*} [DecidableEq ι]

private theorem fsum_prod (s : Finset ι) (a : ι → ℕ) (M : ι → Multiset CompleteRing) :
    (∑ i ∈ s, a i • M i).prod = ∏ i ∈ s, (M i).prod ^ a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.prod_add, ih,
      Multiset.prod_nsmul]

private theorem fsum_map {α β : Type*} (s : Finset ι) (a : ι → ℕ) (M : ι → Multiset α)
    (f : α → β) : (∑ i ∈ s, a i • M i).map f = ∑ i ∈ s, a i • (M i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.map_add, ih,
      Multiset.map_nsmul]

private theorem fsum_sum (s : Finset ι) (a : ι → ℕ) (M : ι → Multiset ℕ) :
    (∑ i ∈ s, a i • M i).sum = ∑ i ∈ s, a i * (M i).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.sum_add, ih,
      Multiset.sum_nsmul, smul_eq_mul]

/-- The Schur function of a profile is irreducible. -/
theorem capComponent_irreducible (x : CapComponent) : Irreducible x.2.schur := by
  rw [← Bridge.profileBetaDiagram_schur' x.2]
  exact SkewCofactorIndependence.BetaDiagram.schur_irreducible _
    (Bridge.profileBetaDiagram_connected _)

/-- Associated profile Schur functions are equal. -/
theorem capComponent_assoc {x y : CapComponent} (h : Associated x.2.schur y.2.schur) :
    x.2.schur = y.2.schur := by
  rw [← Bridge.profileBetaDiagram_schur' x.2, ← Bridge.profileBetaDiagram_schur' y.2] at h ⊢
  exact InvCore.connected_schur_eq_of_associated _ _ (Bridge.profileBetaDiagram_connected _)
    (Bridge.profileBetaDiagram_connected _) h

end Multisets

section Family

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {size : ι → ℕ} {size' : κ → ℕ}

/-- **`a25mixed:determinant-rank`, the identification of components**, from the complete operator
identity.  For any factorizations of the cap determinants into connected components and units, the
complete multisets of component Schur functions, counted with all multiplicities, agree across the
two collections, and so do the total numbers of unit blocks. -/
theorem weak_cap_family_components_of_Q {n : ℕ}
    (s : Finset ι) (t : Finset κ) (a : ι → ℕ) (b : κ → ℕ)
    (B : ∀ i, WeakCap (size i)) (D : ∀ j, WeakCap (size' j))
    (hB : ∀ i x, (B i).X x < ((n + 1 : ℕ) : ℤ)) (hD : ∀ j x, (D j).X x < ((n + 1 : ℕ) : ℤ))
    (hQ : ∑ i ∈ s, a i • (physicalCoframeCapOfWeakCap (B i) (hB i)).normalized =
      ∑ j ∈ t, b j • (physicalCoframeCapOfWeakCap (D j) (hD j)).normalized)
    (comp : ι → Multiset CapComponent) (u : ι → ℕ)
    (comp' : κ → Multiset CapComponent) (u' : κ → ℕ)
    (hF : ∀ i, (B i).detA = ((comp i).map fun x => x.2.schur).prod ∧
      size i = ((comp i).map fun x => x.1 + 1).sum + u i)
    (hF' : ∀ j, (D j).detA = ((comp' j).map fun x => x.2.schur).prod ∧
      size' j = ((comp' j).map fun x => x.1 + 1).sum + u' j) :
    (∑ i ∈ s, a i • ((comp i).map fun x => x.2.schur)) =
        (∑ j ∈ t, b j • ((comp' j).map fun x => x.2.schur)) ∧
      ∑ i ∈ s, a i * u i = ∑ j ∈ t, b j * u' j := by
  classical
  obtain ⟨hdet, hrank⟩ := weak_cap_family_determinant_rank_of_Q s t a b B D hB hD hQ
  let M : ι → Multiset CompleteRing := fun i => (comp i).map fun x => x.2.schur
  let M' : κ → Multiset CompleteRing := fun j => (comp' j).map fun x => x.2.schur
  have e1 : ∏ i ∈ s, (M i).prod ^ a i = ∏ i ∈ s, (B i).detA ^ a i :=
    Finset.prod_congr rfl fun i _ => by rw [(hF i).1]
  have e2 : ∏ j ∈ t, (M' j).prod ^ b j = ∏ j ∈ t, (D j).detA ^ b j :=
    Finset.prod_congr rfl fun j _ => by rw [(hF' j).1]
  have hprod : (∑ i ∈ s, a i • M i).prod = (∑ j ∈ t, b j • M' j).prod := by
    rw [fsum_prod, fsum_prod, e1, e2]; exact hdet
  have hmem : ∀ x ∈ ∑ i ∈ s, a i • M i, ∃ c : CapComponent, c.2.schur = x := by
    intro x hx
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hx
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_nsmul hi)
    exact ⟨c, rfl⟩
  have hmem' : ∀ x ∈ ∑ j ∈ t, b j • M' j, ∃ c : CapComponent, c.2.schur = x := by
    intro x hx
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp hx
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_nsmul hj)
    exact ⟨c, rfl⟩
  have hT : (∑ i ∈ s, a i • M i) = ∑ j ∈ t, b j • M' j := by
    have hrel := UniqueFactorizationMonoid.factors_unique
      (fun x hx => by obtain ⟨c, rfl⟩ := hmem x hx; exact capComponent_irreducible c)
      (fun x hx => by obtain ⟨c, rfl⟩ := hmem' x hx; exact capComponent_irreducible c)
      (by rw [hprod]; exact Associated.refl _)
    have hrel' := hrel.mono (p := (· = ·)) (fun x hx y hy hxy => by
      obtain ⟨c, rfl⟩ := hmem x hx
      obtain ⟨d, rfl⟩ := hmem' y hy
      exact capComponent_assoc hxy)
    exact Multiset.rel_eq.mp hrel'
  refine ⟨hT, ?_⟩
  -- the row counts are functions of the Schur functions
  let g : CompleteRing → ℕ := fun f =>
    if hf : ∃ x : CapComponent, x.2.schur = f then (Classical.choose hf).1 + 1 else 0
  have hg : ∀ x : CapComponent, x.1 + 1 = g x.2.schur := by
    intro x
    have hex : ∃ y : CapComponent, y.2.schur = x.2.schur := ⟨x, rfl⟩
    simp only [g, dif_pos hex]
    have := Bridge.profile_r_eq_of_schur_eq (Classical.choose hex).2 x.2 (Classical.choose_spec hex)
    omega
  have hrows : ∀ i, ((comp i).map fun x => x.1 + 1).sum = ((M i).map g).sum := by
    intro i
    simp only [M, Multiset.map_map]
    rw [Multiset.map_congr rfl fun x _ => hg x]
    rfl
  have hrows' : ∀ j, ((comp' j).map fun x => x.1 + 1).sum = ((M' j).map g).sum := by
    intro j
    simp only [M', Multiset.map_map]
    rw [Multiset.map_congr rfl fun x _ => hg x]
    rfl
  have hR : ∑ i ∈ s, a i * ((comp i).map fun x => x.1 + 1).sum =
      ∑ j ∈ t, b j * ((comp' j).map fun x => x.1 + 1).sum := by
    simp only [hrows, hrows']
    have := congrArg (fun m => (m.map g).sum) hT
    simp only [fsum_map, fsum_sum] at this
    exact this
  have hs1 : ∑ i ∈ s, a i * size i =
      ∑ i ∈ s, a i * ((comp i).map fun x => x.1 + 1).sum + ∑ i ∈ s, a i * u i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(hF i).2, mul_add]
  have hs2 : ∑ j ∈ t, b j * size' j =
      ∑ j ∈ t, b j * ((comp' j).map fun x => x.1 + 1).sum + ∑ j ∈ t, b j * u' j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [(hF' j).2, mul_add]
  omega

/-- **`a25mixed:determinant-rank`, the identification of components**, from equal truncated cap
products with multiplicities. -/
theorem weak_cap_family_components {n : ℕ}
    (s : Finset ι) (t : Finset κ) (a : ι → ℕ) (b : κ → ℕ)
    (B : ∀ i, WeakCap (size i)) (D : ∀ j, WeakCap (size' j))
    (hB : ∀ i x, (B i).X x < ((n + 1 : ℕ) : ℤ)) (hD : ∀ j x, (D j).X x < ((n + 1 : ℕ) : ℤ))
    (h : coframeCoefficients (weightedCoframeProduct s a
          (fun i => physicalCoframeCapOfWeakCap (B i) (hB i))) =
        coframeCoefficients (weightedCoframeProduct t b
          (fun j => physicalCoframeCapOfWeakCap (D j) (hD j))))
    (comp : ι → Multiset CapComponent) (u : ι → ℕ)
    (comp' : κ → Multiset CapComponent) (u' : κ → ℕ)
    (hF : ∀ i, (B i).detA = ((comp i).map fun x => x.2.schur).prod ∧
      size i = ((comp i).map fun x => x.1 + 1).sum + u i)
    (hF' : ∀ j, (D j).detA = ((comp' j).map fun x => x.2.schur).prod ∧
      size' j = ((comp' j).map fun x => x.1 + 1).sum + u' j) :
    (∑ i ∈ s, a i • ((comp i).map fun x => x.2.schur)) =
        (∑ j ∈ t, b j • ((comp' j).map fun x => x.2.schur)) ∧
      ∑ i ∈ s, a i * u i = ∑ j ∈ t, b j * u' j :=
  weak_cap_family_components_of_Q s t a b B D hB hD
    (weighted_normalized_eq_of_two_coframe_products s t a b
      (fun i => physicalCoframeCapOfWeakCap (B i) (hB i))
      (fun j => physicalCoframeCapOfWeakCap (D j) (hD j)) h) comp u comp' u' hF hF'

end Family

end SkewRestorationBash
