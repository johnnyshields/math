/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.NecessityReduction.Presentation
import SkewRestorationBash.PackedOrbit
import SkewRestorationBash.PackedWords
import SkewRestorationBash.SelfRotation
import SkewRestorationBash.Statement
import SkewRibbonPeriod.Reduction.LowCornerHeights

/-!
# The connected class of a packed pure-cell outer

Actual component intervals, not a surrogate sequence of Schur labels, give the
packed coarse words. The literal outer is self-turned and therefore has a
singleton connected Schur class. In the returned prescribed fiber this leaves
exactly the source composite and its whole half-turn, up to translation
(`rs:packed-orbit`).
-/

open scoped BigOperators

namespace SkewRestorationBash

open SkewGluing
open SkewRibbonPeriod (interior)

/-- The positive components of the actual proper corner are cells and exhaust
its packed interval budget. Genuine weak units are not positive components. -/
def PackedPureCellInterior (D : Diagram) : Prop :=
  (∀ C ∈ edgeComponents (interior D), C.card = 1) ∧
    (span D : ℤ) - (∑ C ∈ edgeComponents (interior D), (span C : ℤ)) =
      ((edgeComponents (interior D)).card : ℤ) + 1

private theorem actual_cell_interval_words {D : Diagram} (hD : IsConnectedSkew D)
    {x : ℤ × ℤ} (hC : ({x} : Diagram) ∈ edgeComponents (interior D)) :
    let a := content x - minContent D
    (Xw D a = 0 ∧ Xw D (a + 1) = 1) ∧ (Yw D a = 1 ∧ Yw D (a + 1) = 0) := by
  let a := content x - minContent D
  have hx : x ∈ interior D := component_subset hC (Finset.mem_singleton_self x)
  have hstrict := CornerGluing.interior_content_strict hD hx
  change minContent D < content x ∧ content x < maxContent D at hstrict
  have hspan := span_eq_of_isConnectedSkew hD
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hb : a + 1 < (span D : ℤ) := by dsimp [a]; omega
  have hmin : minContent ({x} : Diagram) = content x := by simp [minContent, contents]
  have hmax : maxContent ({x} : Diagram) = content x := by simp [maxContent, contents]
  have hcut := proper_cut_charges_at_component hD hC
  rw [hmin, hmax] at hcut
  have ha₀ : hwd D (a - 1) = 1 := hcut.1
  have ha₁ : hwd D (a + 1) = 1 := by
    rw [show a + 1 = content x + 1 - minContent D by dsimp [a]; omega]
    exact hcut.2
  have hcent : 2 ≤ hwd D a := by
    rw [hwd_eq_height hD (by omega) (by omega),
      show minContent D + a = content x by dsimp [a]; omega]
    exact SkewRibbonPeriod.height_ge_two_of_interior hx
  have hup := hwd_succ D (k := a - 1) (by omega)
  rw [show a - 1 + 1 = a by omega] at hup
  have hdown := hwd_succ D (k := a) (by omega)
  have hleft : Xw D a = 0 ∧ Yw D a = 1 := by
    rcases Xw_bit hD (k := a) (by omega) (by omega) with hX | hX <;>
      rcases Yw_bit hD (k := a) (by omega) (by omega) with hY | hY <;>
      constructor <;> omega
  have hright : Xw D (a + 1) = 1 ∧ Yw D (a + 1) = 0 := by
    rcases Xw_bit hD (k := a + 1) (by omega) (by omega) with hX | hX <;>
      rcases Yw_bit hD (k := a + 1) (by omega) (by omega) with hY | hY <;>
      constructor <;> omega
  exact ⟨⟨hleft.1, hright.1⟩, hleft.2, hright.2⟩

private theorem min_content_injOn_components {D : Diagram} (hD : IsSkew D) :
    Set.InjOn minContent (↑(edgeComponents (interior D)) : Set Diagram) := by
  intro C hC B hB h
  by_contra hne
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hC))
  obtain ⟨y, hy, hf⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hB))
  rcases Plan.two_le_content_of_components (CornerGluing.IsSkew.interior hD)
      hC hB hne hx hy with hlt | hlt <;> omega

/-- The actual packed cell components force every literal coarse flag in
`rs:packed-orbit`, including both extreme flags in the closed words. -/
theorem packed_pure_cell_words_of_geometry {D : Diagram} (hD : IsConnectedSkew D)
    (hproper : 2 ≤ D.card) (hpack : PackedPureCellInterior D) :
    PackedPureCellWords D (edgeComponents (interior D)).card := by
  classical
  let Cs := edgeComponents (interior D)
  have hone (C : Diagram) (hC : C ∈ Cs) : span C = 1 := by
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hpack.1 C hC)
    simp [span, contents]
  have hsum : (∑ C ∈ Cs, (span C : ℤ)) = (Cs.card : ℤ) := by
    calc
      _ = ∑ C ∈ Cs, (1 : ℤ) := Finset.sum_congr rfl fun C hC => by rw [hone C hC, Nat.cast_one]
      _ = _ := by simp
  have hspan : span D = 2 * Cs.card + 1 := by
    have h := hpack.2
    change (span D : ℤ) - (∑ C ∈ Cs, (span C : ℤ)) = (Cs.card : ℤ) + 1 at h
    rw [hsum] at h
    omega
  let r := Cs.card - 1
  have hsize : Cs.card = r + 1 := by
    have h := two_le_span_of_two_le_card hD hproper
    dsimp [r]
    omega
  have hN : (span D : ℤ) = (2 * (r : ℤ) + 3) * 1 + 0 := by omega
  let S := Cs.image minContent
  have hS : S.card = r + 1 := by
    rw [show S = Cs.image minContent from rfl,
      Finset.card_image_of_injOn (min_content_injOn_components hD.1), hsize]
  let b (i : ℕ) : ℤ :=
    if hi : i < r + 1 then S.orderEmbOfFin hS ⟨i, hi⟩ else 0
  have hchoose (i : ℕ) : ∃ C : Diagram, i ≤ r → C ∈ Cs ∧ minContent C = b i := by
    by_cases hi : i ≤ r
    · have hib : b i ∈ S := by
        dsimp [b]
        rw [dite_eq_left (Nat.lt_succ_of_le hi)]
        exact S.orderEmbOfFin_mem hS _
      obtain ⟨C, hC, hCeq⟩ := Finset.mem_image.mp hib
      exact ⟨C, fun _ => ⟨hC, hCeq⟩⟩
    · exact ⟨∅, fun h => (hi h).elim⟩
  choose C hC using hchoose
  have horder (i : ℕ) (hi : i < r) : minContent (C i) < minContent (C (i + 1)) := by
    rw [(hC i hi.le).2, (hC (i + 1) (Nat.succ_le_of_lt hi)).2]
    dsimp [b]
    rw [dite_eq_left (show i < r + 1 by omega), dite_eq_left (show i + 1 < r + 1 by omega)]
    apply (S.orderEmbOfFin hS).strictMono
    change i < i + 1
    omega
  let a (i : ℕ) := minContent (C i) - minContent D
  have hpos := packed_child_positions hD (p := 1) (w := 0) (by omega) (by omega) (by omega)
    r hN C a (fun i hi => (hC i hi).1)
    (fun i hi => by rw [hone (C i) (hC i hi).1, Nat.cast_one, add_zero])
    (fun i _ => by dsimp [a]; omega) horder
  have hstart (i : ℕ) (hi : i ≤ r) : a i = 2 * (i : ℤ) + 1 := by
    simpa only [mul_one] using (hpos i hi).1
  have hflags (i : ℕ) (hi : i ≤ r) :
      (Xw D (a i) = 0 ∧ Xw D (a i + 1) = 1) ∧
        (Yw D (a i) = 1 ∧ Yw D (a i + 1) = 0) := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hpack.1 (C i) (hC i hi).1)
    have hcx : ({x} : Diagram) ∈ edgeComponents (interior D) := hx ▸ (hC i hi).1
    have hax : a i = content x - minContent D := by simp [a, hx, minContent, contents]
    rw [hax]
    exact actual_cell_interval_words hD hcx
  have hp : PackedPureCellWords D (r + 1) :=
    packed_pure_cell_words_of_intervals a (by simpa using hstart 0 (Nat.zero_le r))
      (fun i hi => by have := hstart i hi.le; have := hstart (i + 1) (by omega); omega)
      (by have := hstart r le_rfl; omega)
      (fun i hi => (hflags i hi).1) (fun i hi => (hflags i hi).2)
  change PackedPureCellWords D Cs.card
  rwa [hsize]

/-- The packed prescribed fiber contains only the two whole orientations of its
actual composite. The singleton input is discharged for every coarse rank. -/
theorem rotation_mates_of_actual_packed_fiber {F H : Diagram} {χ : Chart} {r : ℕ}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) (hwords : PackedPureCellWords χ.D r)
    (hH : H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) : RotationMates F H :=
  rotation_mates_of_packed_fiber hχ hF hwords
    (fun hturn _ hA hs => self_rotation_singleton hχ.1 hA hturn hs.symm) hH

/-- The original `rs:packed-orbit` conclusion after the prescribed fiber has
been returned. Both whole orientations belong to the original connected class. -/
theorem packed_orbit_of_returned_fiber {F : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) (hpack : PackedPureCellInterior χ.D)
    (hreturn : fiberClass cellSchur χ.ω (cellSchur χ.D) = connectedClass (cellSchur F)) :
    connectedClass (cellSchur F) = {H | RotationMates F H} := by
  have hwords := packed_pure_cell_words_of_geometry hχ.1 hχ.2.1 hpack
  have hconn : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]
    exact isConnectedSkew_translate t (hχ.2.2.2.isConnectedSkew_compose hχ.1)
  ext H
  constructor
  · intro hH
    change connectedClass (cellSchur F) H at hH
    rw [← hreturn] at hH
    exact rotation_mates_of_actual_packed_fiber hχ hF hwords hH
  · intro hH
    change RotationMates F H at hH
    refine ⟨?_, hH.cellSchur_eq⟩
    rcases hH with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact isConnectedSkew_translate t hconn
    · exact isConnectedSkew_translate t (isConnectedSkew_rotate hconn)

/-- The packed orbit for the prescribed source minimum under the restoration
hypothesis at its original occupied area. -/
theorem packed_orbit_of_restoration {m : ℕ} (hrest : SpecifiedMateRestorationAt m)
    {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hm : F.card = m)
    (hpack : PackedPureCellInterior χ.D) :
    connectedClass (cellSchur F) = {H | RotationMates F H} :=
  packed_orbit_of_returned_fiber hχ.1 hχ.2.1 hpack
    (prescribed_fiber_eq_connected_class_of_restoration hrest hχ hm)

end SkewRestorationBash
