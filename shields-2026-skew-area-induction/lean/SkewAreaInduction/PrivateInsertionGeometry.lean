import SkewAreaInduction.AlignedCover
import SkewGluing.MarkTransfer

/-!
# Mark windows after private flag insertion

An inserted column and its later row change the two independent diagonal counts.
Outside the private band they leave the lower end fixed and translate the upper end
by one diagonal step per pair. The full legal-mark transfer applies to these cell windows.
-/

namespace SkewAreaInduction

open SkewGluing

/-- The actual native flag insertions leave the lower mark window fixed and translate the
upper mark window by `(-a, -a)`, where `a` counts the inserted pairs. -/
private theorem end_windows_of_private_pairs {E E' : Diagram} {N w : ℕ}
    (hE : IsConnectedSkew E) (hE' : IsConnectedSkew E')
    (hsw : sw E = (0, 0)) (hsw' : sw E' = (0, 0))
    {S : Finset (ℤ × ℤ)}
    (hS : ∀ e ∈ S, (w : ℤ) + 1 ≤ e.2 ∧ e.2 < e.1 ∧ e.1 < (N : ℤ) - w)
    (hir : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)))
    (hic : Set.InjOn Prod.snd (S : Set (ℤ × ℤ)))
    (hdr : Disjoint (closedRows E) (S.image Prod.fst))
    (hdc : Disjoint (closedCols E) (S.image Prod.snd))
    (hrows : closedRows E' = closedRows E ∪ S.image Prod.fst)
    (hcols : closedCols E' = closedCols E ∪ S.image Prod.snd) :
    (∀ x, 0 ≤ content x → content x ≤ w → (x ∈ E ↔ x ∈ E')) ∧
    (∀ x, (N : ℤ) - w - 1 ≤ content x → content x ≤ N - 1 →
      (x ∈ E' ↔ x ∈ SkewGluing.translate (-(S.card : ℤ), -(S.card : ℤ)) E)) := by
  have hnorm : SkewGluing.normalize E = E := by
    rw [SkewGluing.normalize, hsw]
    change SkewGluing.translate 0 E = E
    exact SkewGluing.translate_zero
  have hnorm' : SkewGluing.normalize E' = E' := by
    rw [SkewGluing.normalize, hsw']
    change SkewGluing.translate 0 E' = E'
    exact SkewGluing.translate_zero
  have hdiag (i k : ℤ) := normalized_diagonal hE i k
  have hdiag' (i k : ℤ) := normalized_diagonal hE' i k
  simp only [hnorm] at hdiag
  simp only [hnorm'] at hdiag'
  have hr (k : ℤ) : before (closedRows E') k =
      before (closedRows E) k + before (S.image Prod.fst) k := by
    rw [hrows, before_union hdr]
  have hc (k : ℤ) : before (closedCols E') k =
      before (closedCols E) k + before (S.image Prod.snd) k := by
    rw [hcols, before_union hdc]
  have hrCard : (S.image Prod.fst).card = S.card := Finset.card_image_of_injOn hir
  have hcCard : (S.image Prod.snd).card = S.card := Finset.card_image_of_injOn hic
  constructor
  · rintro ⟨i, j⟩ _ hk
    change j - i ≤ (w : ℤ) at hk
    let k := j - i
    have hk' : k ≤ w := hk
    have hzr : before (S.image Prod.fst) k = 0 := before_none (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hlo, hlt, _⟩ := hS e he
      omega)
    have hzc : before (S.image Prod.snd) k = 0 := before_none (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hlo, _, _⟩ := hS e he
      omega)
    rw [show (i, j) = (i, i + k) by simp [k], hdiag, hdiag', hr, hc, hzr, hzc, add_zero, add_zero]
  · rintro ⟨i, j⟩ hk _
    change (N : ℤ) - w - 1 ≤ j - i at hk
    let k := j - i
    have hk' : (N : ℤ) - w - 1 ≤ k := hk
    have hcr : before (S.image Prod.fst) k = S.card := by
      rw [before_all ?_, hrCard]
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, _, hhi⟩ := hS e he
      omega
    have hcc : before (S.image Prod.snd) k = S.card := by
      rw [before_all ?_, hcCard]
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hlt, hhi⟩ := hS e he
      omega
    rw [mem_translate, show (i, j) = (i, i + k) by simp [k], hdiag', hr, hc, hcr, hcc]
    have he : (i, i + k) - (-(S.card : ℤ), -(S.card : ℤ)) =
        (i + (S.card : ℤ), i + (S.card : ℤ) + k) := by
      simp only [Prod.mk_sub_mk, sub_neg_eq_add, Prod.mk.injEq, true_and]
      omega
    rw [he, hdiag]
    omega

private theorem diagonal_extrema_eq {D E : Diagram} {a : ℤ} (ha : a ∈ contents D)
    (h : ∀ i : ℤ, (i, i + a) ∈ D ↔ (i, i + a) ∈ E) :
    diagLo E a = diagLo D a ∧ diagHi E a = diagHi D a :=
  ⟨diagLo_eq_of ((h _).mp (diagLo_mem ha)) (fun _ hi => diagLo_le ((h _).mpr hi) (by ring)),
    diagHi_eq_of ((h _).mp (diagHi_mem ha)) (fun _ hi => le_diagHi ((h _).mpr hi) (by ring))⟩

/-- Matching both end windows with the displaced upper copy preserves the actual two phases. -/
theorem phases_of_mark_windows {E E' W : Diagram} {v u : ℤ × ℤ}
    {N w : ℕ} {cs : AttachCase} {s t : ℤ}
    (M : MarkWindows E E' u N w) (L : LocalMark E N w W v)
    (hw : span W = w) (hs : (⟨E, W, v, cs⟩ : MarkedInner).HasPhases s t) :
    (⟨E', W, v + u, cs⟩ : MarkedInner).HasPhases s t := by
  let old : MarkedInner := ⟨E, W, v, cs⟩
  let new : MarkedInner := ⟨E', W, v + u, cs⟩
  have hmin : minContent E = 0 := by
    have h := content_sw M.conn.2.1
    rw [M.sw_eq] at h
    simpa [content] using h.symm
  have hmin' : minContent E' = 0 := by
    have h := content_sw M.conn'.2.1
    rw [M.sw_eq'] at h
    simpa [content] using h.symm
  have hN := M.two_mul_lt
  have hmem (a : ℤ) (ha : 0 ≤ a) (hb : a < (N : ℤ)) : a ∈ contents E := by
    obtain ⟨x, hx, he⟩ := (range_of_sw M.conn M.sw_eq M.span_eq).2 a ha (by omega)
    rw [← he]
    exact content_mem_contents hx
  have hper : new.period = old.period := by
    change content (v + u) = content v
    rw [content_add, M.content_tau, add_zero]
  have hp : old.period = (N : ℤ) - w := L.content_v
  have hwidth : old.widthZ = (w : ℤ) := congrArg (fun x : ℕ => (x : ℤ)) hw
  have hwidth' : new.widthZ = old.widthZ := rfl
  have hrel (a : ℤ) (ha : 0 ≤ a) (hb : a ≤ old.widthZ - 1) :
      new.dLo a = old.dLo a ∧ new.dHi a = old.dHi a := by
    rw [hwidth] at hb
    have hlow := diagonal_extrema_eq (hmem a ha (by omega)) (fun i => by
      apply M.lower
      · simpa [content] using ha
      · have hh : a ≤ (w : ℤ) := by omega
        simpa [content] using hh)
    let b := a + old.period
    have hblo : (N : ℤ) - w - 1 ≤ b := by dsimp [b]; rw [hp]; omega
    have hbhi : b ≤ (N : ℤ) - 1 := by dsimp [b]; rw [hp]; omega
    have hbm : b ∈ contents E := hmem b (by omega) (by omega)
    have hbt : b ∈ contents (SkewGluing.translate u E) := by
      rw [mem_contents_translate, M.content_tau, sub_zero]
      exact hbm
    have hu := diagonal_extrema_eq hbt (fun i => by
      symm
      apply M.upper
      · simpa [content] using hblo
      · simpa [content] using hbhi)
    have hlu := diagLo_translate u b hbm
    have hhu := diagHi_translate u b hbm
    rw [M.content_tau, add_zero] at hlu hhu
    rcases hlow with ⟨hlo, hhi⟩
    rcases hu with ⟨hlo', hhi'⟩
    change diagLo E' b = diagLo (SkewGluing.translate u E) b at hlo'
    change diagHi E' b = diagHi (SkewGluing.translate u E) b at hhi'
    rw [hlu] at hlo'
    rw [hhu] at hhi'
    simp only [MarkedInner.dLo, MarkedInner.dHi, MarkedInner.lo, MarkedInner.hi, hper]
    change (diagLo E' (minContent E' + b) - (v.1 + u.1) - diagLo E' (minContent E' + a) =
      diagLo E (minContent E + b) - v.1 - diagLo E (minContent E + a)) ∧
      (diagHi E' (minContent E' + b) - (v.1 + u.1) - diagHi E' (minContent E' + a) =
      diagHi E (minContent E + b) - v.1 - diagHi E (minContent E + a))
    rw [hmin, hmin']
    simp only [zero_add, hlo, hhi, hlo', hhi']
    constructor <;> ring
  rcases hs with he | hn
  · exact Or.inl he
  · refine Or.inr ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, ?_, ?_⟩
    · intro a ha hb
      obtain ⟨hl, hh⟩ := hrel a ha (by rwa [hwidth'] at hb)
      exact (show new.TailLower a ↔ old.TailLower a by
        simp only [MarkedInner.TailLower, hl, hh]).trans (hn.2.2.2.2.2.1 a ha hb)
    · intro a ha hb
      obtain ⟨hl, hh⟩ := hrel a ha (by rwa [hwidth'] at hb)
      exact (show new.TailUpper a ↔ old.TailUpper a by
        simp only [MarkedInner.TailUpper, hl, hh]).trans (hn.2.2.2.2.2.2 a ha hb)

/-- The new displacement is forced by the actual inserted pairs. Legality, including connected
complements and integer-hat clearance, follows from the two exact end windows. -/
theorem legal_mark_with_phases_of_private_pairs {ω : MarkedInner} {E' : Diagram} {s t : ℤ}
    (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hE' : IsConnectedSkew E')
    (hsw : sw ω.E = (0, 0)) (hsw' : sw E' = (0, 0))
    (hN : span E' = span ω.E)
    {S : Finset (ℤ × ℤ)}
    (hS : ∀ e ∈ S, ω.widthZ + 1 ≤ e.2 ∧ e.2 < e.1 ∧ e.1 < ω.period)
    (hir : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)))
    (hic : Set.InjOn Prod.snd (S : Set (ℤ × ℤ)))
    (hdr : Disjoint (closedRows ω.E) (S.image Prod.fst))
    (hdc : Disjoint (closedCols ω.E) (S.image Prod.snd))
    (hrows : closedRows E' = closedRows ω.E ∪ S.image Prod.fst)
    (hcols : closedCols E' = closedCols ω.E ∪ S.image Prod.snd) :
    let ν : MarkedInner := ⟨E', ω.W, ω.v - ((S.card : ℤ), (S.card : ℤ)), ω.case⟩
    ν.IsLegal ∧ ν.HasPhases s t := by
  let N := span ω.E
  let w := ω.width
  let u : ℤ × ℤ := (-(S.card : ℤ), -(S.card : ℤ))
  have hu : content u = 0 := by simp [u, content]
  have hsp : (N : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
  have hwidth : (w : ℤ) = ω.widthZ := rfl
  have hlt : ω.widthZ < ω.period := hω.2.2.1.2
  have hNw : 2 * w < N := by omega
  obtain ⟨hlo, hhi⟩ := end_windows_of_private_pairs (N := N) (w := w)
    hω.1.1 hE' hsw hsw' (fun e he => by have := hS e he; omega)
    hir hic hdr hdc hrows hcols
  by_cases hw : 1 ≤ w
  · let M : MarkWindows ω.E E' u N w :=
      ⟨hω.1.1, hE', hsw, hsw', rfl, hN, hw, hNw, hlo, hhi, hu⟩
    have hlocal := MarkedInner.localMark_of_legal hω.1.1 hsw rfl rfl hw hω
    exact ⟨by simpa only [u, sub_eq_add_neg, Prod.neg_mk] using M.isLegal_transfer hlocal hω,
      by simpa only [u, sub_eq_add_neg, Prod.neg_mk] using
        phases_of_mark_windows M hlocal rfl hph⟩
  · have hw₀ : w = 0 := by omega
    obtain ⟨hW, hv, hcase⟩ := (MarkedInner.legal_width_zero_iff hω.1.1 hw₀).mp hω
    have hmin : minContent ω.E = 0 := by
      have h := content_sw hω.1.1.2.1
      rw [hsw] at h
      simpa [content] using h.symm
    have hmin' : minContent E' = 0 := by
      have h := content_sw hE'.2.1
      rw [hsw'] at h
      simpa [content] using h.symm
    have hm := span_eq_of_isConnectedSkew hω.1.1
    have hm' := span_eq_of_isConnectedSkew hE'
    have ha : maxContent ω.E = (N : ℤ) - 1 := by omega
    have ha' : maxContent E' = (N : ℤ) - 1 := by omega
    have haMem : (N : ℤ) - 1 ∈ contents ω.E := ha ▸ maxContent_mem hω.1.1.2.1
    have htMem : (N : ℤ) - 1 ∈ contents (SkewGluing.translate u ω.E) := by
      rwa [mem_contents_translate, hu, sub_zero]
    have hterminal := (diagonal_extrema_eq htMem (fun i => by
      symm
      apply hhi
      · rw [hw₀]; simp [content]
      · simp [content])).1
    have huLo := diagLo_translate u ((N : ℤ) - 1) haMem
    rw [hu, add_zero] at huLo
    have hne : ne E' = ne ω.E + u := by
      simp only [ne, ha, ha', hterminal, huLo, u, Prod.mk_add_mk, Prod.mk.injEq, true_and]
      omega
    have hdisp : ω.v - ((S.card : ℤ), (S.card : ℤ)) = vH E' := by
      rw [hv, vH, vH, hsw, hsw', hne]
      ext <;> simp [u] <;> ring
    constructor
    · rw [hW, hcase, hdisp]
      exact MarkedInner.isLegal_emptyMark hE'
    · rcases hph with he | hn
      · exact Or.inl he
      · exact (hn.1.ne_empty hW).elim

/-- Reinsert the actual private and variable flags in the named original. A connected realization
of the enlarged inner is enough: its legal mark, displacement and phases are derived from its
two native lists, not assumed. The original chart has two strictly smaller factors. -/
theorem proper_chart_of_private_flag_insertion {F C E' : Diagram} {ω : MarkedInner}
    {m : ℕ} {s t : ℤ} {S : Finset (ℤ × ℤ)} {X Y : Finset ℤ}
    (hF : IsConnectedSkew F) (hω : ω.IsLegal) (hph : ω.HasPhases s t)
    (hE' : IsConnectedSkew E') (hsw : sw ω.E = (0, 0)) (hsw' : sw E' = (0, 0))
    (hN : span E' = span ω.E) (hf : 2 ≤ ω.period) (hm : 2 ≤ m)
    (hS : ∀ e ∈ S, ω.widthZ + 1 ≤ e.2 ∧ e.2 < e.1 ∧ e.1 < ω.period)
    (hir : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)))
    (hic : Set.InjOn Prod.snd (S : Set (ℤ × ℤ)))
    (hdr : Disjoint (closedRows ω.E) (S.image Prod.fst))
    (hdc : Disjoint (closedCols ω.E) (S.image Prod.snd))
    (hrows : closedRows E' = closedRows ω.E ∪ S.image Prod.fst)
    (hcols : closedCols E' = closedCols ω.E ∪ S.image Prod.snd)
    (hX : ∀ k ∈ X, k % ω.period ∈ holesB ω.case s t)
    (hY : ∀ k ∈ Y, k % ω.period ∈ holesA ω.case s t)
    (hspan : (span F : ℤ) = (m : ℤ) * ω.period + ω.widthZ)
    (hFr : closedRows F = (closedRows C ∪ periodicPrivateFlags ω.period m (S.image Prod.fst)) ∪ X)
    (hFc : closedCols F = (closedCols C ∪ periodicPrivateFlags ω.period m (S.image Prod.snd)) ∪ Y)
    {A : Diagram} (hA : IsConnectedSkew A) (hspanA : span A = m)
    (hC : (⟨A, ω⟩ : Chart).IsChartOf C) :
    ∃ χ : Chart,
      χ.ω = ⟨E', ω.W, ω.v - ((S.card : ℤ), (S.card : ℤ)), ω.case⟩ ∧
      χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.D.card < F.card ∧ χ.ω.E.card < F.card := by
  let ν : MarkedInner := ⟨E', ω.W, ω.v - ((S.card : ℤ), (S.card : ℤ)), ω.case⟩
  obtain ⟨hl, hp⟩ := legal_mark_with_phases_of_private_pairs hω hph hE' hsw hsw' hN
    hS hir hic hdr hdc hrows hcols
  let G : BufferedPrivateInsertion F C ω ν m s t :=
    { pairs := S
      variableRows := X
      variableCols := Y
      connectedF := hF
      legalOld := hω
      legalNew := hl
      phasesOld := hph
      phasesNew := hp
      sameCase := rfl
      samePeriod := by dsimp [ν, MarkedInner.period, content]; omega
      sameWidth := rfl
      displacement := rfl
      lowerMark := rfl
      privatePairs := hS
      distinctRows := hir
      distinctCols := hic
      innerRows := hrows
      innerCols := hcols
      variableRowTypes := hX
      variableColTypes := hY
      parentSpan := hspan
      parentRows := hFr
      parentCols := hFc }
  exact G.proper_chart hf hm hA hspanA hC

private def flagBit (X : Finset ℤ) (k : ℕ) : ℤ := if (k : ℤ) ∈ X then 1 else 0

private theorem before_succ (X : Finset ℤ) (k : ℕ) :
    before X ((k + 1 : ℕ) : ℤ) = before X k + flagBit X (k + 1) := by
  let a : ℤ := (k : ℤ) + 1
  have ha : ((k + 1 : ℕ) : ℤ) = a := by simp [a]
  rw [ha]
  by_cases h : a ∈ X
  · have he : X.filter (· ≤ a) = insert a (X.filter (· ≤ (k : ℤ))) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hz, hza⟩
        by_cases he : z = a
        · exact Or.inl he
        · exact Or.inr ⟨hz, by dsimp [a] at *; omega⟩
      · rintro (rfl | ⟨hz, hzk⟩)
        · exact ⟨h, le_rfl⟩
        · exact ⟨hz, by dsimp [a]; omega⟩
    rw [before, he, Finset.card_insert_of_notMem (by simp [a]), Nat.cast_add, Nat.cast_one]
    simp only [flagBit, ha, ite_eq_left h, before]
  · have he : X.filter (· ≤ a) = X.filter (· ≤ (k : ℤ)) := by
      ext z
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hz, hza⟩
        have hn : z ≠ a := fun h' => h (h' ▸ hz)
        exact ⟨hz, by dsimp [a] at *; omega⟩
      · exact fun ⟨hz, hzk⟩ => ⟨hz, by dsimp [a]; omega⟩
    simp only [before, he, flagBit, ha, ite_eq_right h, add_zero]

private theorem heightWord_flagBits (X Y : Finset ℤ) (hX : before X 0 = 0)
    (hY : before Y 0 = 1) (k : ℕ) :
    heightWord (flagBit Y) (flagBit X) k = before Y k - before X k := by
  induction k with
  | zero => simp [heightWord, hX, hY]
  | succ k ih =>
    rw [heightWord_succ, ih, before_succ, before_succ]
    ring

private theorem closed_flags_before_zero (D : Diagram) :
    before (closedRows D) 0 = 0 ∧ before (closedCols D) 0 = 1 := by
  have hx : (closedRows D).filter (· ≤ (0 : ℤ)) = ∅ := by
    ext z
    simp only [closedRows, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
    rintro ⟨⟨⟨h₀, _⟩, hx⟩, hz⟩
    rw [le_antisymm hz h₀, Xw_zero] at hx
    omega
  have hy : (closedCols D).filter (· ≤ (0 : ℤ)) = {0} := by
    ext z
    simp only [closedCols, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · exact fun ⟨⟨⟨h₀, _⟩, _⟩, hz⟩ => le_antisymm hz h₀
    · rintro rfl
      simp [Yw_zero]
  simp [before, hx, hy]

private theorem closed_flagBits_height {D : Diagram} (hD : IsConnectedSkew D)
    (k : ℕ) (hk : k < span D) :
    heightWord (flagBit (closedCols D)) (flagBit (closedRows D)) k =
      heightWord (fun j => bitA D (minContent D + j)) (fun j => bitB D (minContent D + j)) k := by
  have he (j : ℕ) (hj : 1 ≤ j) (hj' : j < span D) :
      flagBit (closedCols D) j = bitA D (minContent D + j) ∧
      flagBit (closedRows D) j = bitB D (minContent D + j) := by
    have h₀ : (1 : ℤ) ≤ j := by exact_mod_cast hj
    have h₁ : (j : ℤ) < span D := by exact_mod_cast hj'
    have h₂ : (0 : ℤ) ≤ j := by omega
    have h₃ : (j : ℤ) ≤ span D := h₁.le
    have hA : Yw D j = bitA D (minContent D + j) := Yw_of_mem h₀ h₁
    have hB : Xw D j = bitB D (minContent D + j) := Xw_of_mem h₀ h₁
    have eqCol : flagBit (closedCols D) j = Yw D j := by
      rcases Yw_bit hD h₂ h₃ with hz | ho
      · simp [flagBit, closedCols, hz]
      · simp [flagBit, closedCols, ho, h₂, h₃]
    have eqRow : flagBit (closedRows D) j = Xw D j := by
      rcases Xw_bit hD h₂ h₃ with hz | ho
      · simp [flagBit, closedRows, hz]
      · simp [flagBit, closedRows, ho, h₂, h₃]
    exact ⟨eqCol.trans hA, eqRow.trans hB⟩
  unfold heightWord
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [(he (j + 1) (by omega) (by omega)).1, (he (j + 1) (by omega) (by omega)).2]

/-- Fresh, distinct private flag pairs with column before row have an actual connected
realization. The height increases by the number of inserted intervals containing the cut,
and the first and last diagonals keep height one. -/
theorem exists_inner_of_private_flag_insertion {D : Diagram} (hD : IsConnectedSkew D)
    {S : Finset (ℤ × ℤ)}
    (hS : ∀ e ∈ S, 1 ≤ e.2 ∧ e.2 < e.1 ∧ e.1 < (span D : ℤ))
    (hir : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)))
    (hic : Set.InjOn Prod.snd (S : Set (ℤ × ℤ)))
    (hdr : Disjoint (closedRows D) (S.image Prod.fst))
    (hdc : Disjoint (closedCols D) (S.image Prod.snd)) :
    ∃ E : Diagram, IsConnectedSkew E ∧ sw E = (0, 0) ∧ span E = span D ∧
      closedRows E = closedRows D ∪ S.image Prod.fst ∧
      closedCols E = closedCols D ∪ S.image Prod.snd := by
  let N := span D
  let R := S.image Prod.fst
  let C := S.image Prod.snd
  let X := closedRows D ∪ R
  let Y := closedCols D ∪ C
  have hN : 0 < N := by have := span_pos hD; omega
  have hR : ∀ x ∈ R, 1 ≤ x ∧ x < (N : ℤ) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h₁, h₂, h₃⟩ := hS e he
    exact ⟨by omega, h₃⟩
  have hC : ∀ y ∈ C, 1 ≤ y ∧ y < (N : ℤ) := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h₁, h₂, h₃⟩ := hS e he
    exact ⟨h₁, by omega⟩
  have hbefore (a : ℤ) : before R a ≤ before C a := by
    have hsub : S.filter (fun e => e.1 ≤ a) ⊆ S.filter (fun e => e.2 ≤ a) := by
      intro e he
      obtain ⟨heS, hea⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heS, (hS e heS).2.1.le.trans hea⟩
    have hr' : Set.InjOn Prod.fst (S.filter (fun e => e.1 ≤ a) : Finset (ℤ × ℤ)) :=
      hir.mono (Finset.filter_subset _ _)
    have hc' : Set.InjOn Prod.snd (S.filter (fun e => e.2 ≤ a) : Finset (ℤ × ℤ)) :=
      hic.mono (Finset.filter_subset _ _)
    change before (S.image Prod.fst) a ≤ before (S.image Prod.snd) a
    rw [before, before, Finset.filter_image, Finset.filter_image,
      Finset.card_image_of_injOn hr', Finset.card_image_of_injOn hc']
    exact_mod_cast Finset.card_le_card hsub
  obtain ⟨hx₀, hy₀⟩ := closed_flags_before_zero D
  have hX₀ : before X 0 = 0 := by
    change before (closedRows D ∪ R) 0 = 0
    rw [before_union hdr, hx₀, before_none (fun x hx => by have := hR x hx; omega), add_zero]
  have hY₀ : before Y 0 = 1 := by
    change before (closedCols D ∪ C) 0 = 1
    rw [before_union hdc, hy₀, before_none (fun x hx => by have := hC x hx; omega), add_zero]
  have hdiff (k : ℕ) (hk : k < N) :
      heightWord (flagBit Y) (flagBit X) k =
        heightWord (fun j => bitA D (minContent D + j)) (fun j => bitB D (minContent D + j)) k +
          (before C k - before R k) := by
    rw [heightWord_flagBits X Y hX₀ hY₀, ← closed_flagBits_height hD k hk,
      heightWord_flagBits _ _ hx₀ hy₀]
    change before (closedCols D ∪ C) k - before (closedRows D ∪ R) k = _
    rw [before_union hdc, before_union hdr]
    ring
  have hend : before C ((N - 1 : ℕ) : ℤ) = before R ((N - 1 : ℕ) : ℤ) := by
    rw [before_all (fun x hx => by have := (hC x hx).2; omega),
      before_all (fun x hx => by have := (hR x hx).2; omega)]
    exact congrArg (fun x : ℕ => (x : ℤ))
      ((Finset.card_image_of_injOn hic).trans (Finset.card_image_of_injOn hir).symm)
  have hdata := isBitData_of_isConnectedSkew hD
  have hb : IsBitData N (flagBit Y) (flagBit X) := by
    refine ⟨hN, fun k _ _ => ⟨?_, ?_⟩, ?_, ?_⟩
    · unfold flagBit; split_ifs <;> simp
    · unfold flagBit; split_ifs <;> simp
    · intro k hk
      rw [hdiff k hk]
      have := hdata.2.2.1 k hk
      have := hbefore k
      omega
    · rw [hdiff (N - 1) (by omega), hend, sub_self, add_zero]
      exact hdata.2.2.2
  let E := fromBits N (flagBit Y) (flagBit X)
  have hE : IsConnectedSkew E := isConnectedSkew_fromBits hb
  have hspan : span E = N := span_fromBits hb
  have hY (j : ℕ) (h₀ : 1 ≤ j) (h₁ : j < N) : Yw E j = flagBit Y j := by
    rw [Yw_of_mem (by exact_mod_cast h₀) (by rw [hspan]; exact_mod_cast h₁)]
    exact bitA_fromBits hb h₀ h₁
  have hX (j : ℕ) (h₀ : 1 ≤ j) (h₁ : j < N) : Xw E j = flagBit X j := by
    rw [Xw_of_mem (by exact_mod_cast h₀) (by rw [hspan]; exact_mod_cast h₁)]
    exact bitB_fromBits hb h₀ h₁
  have oldSpan : (0 : ℤ) ≤ span D := by positivity
  have flags (P : Finset ℤ) (p : Diagram → ℤ → ℤ) (T : Finset ℤ)
      (hT : ∀ x ∈ T, 1 ≤ x ∧ x < (N : ℤ))
      (hP : P = (Finset.Icc 0 (span D : ℤ)).filter (p D · = 1))
      (hp0 : p E 0 = p D 0) (hpN : p E (N : ℤ) = p D (N : ℤ))
      (hpi : ∀ j : ℕ, 1 ≤ j → j < N → p E j = flagBit (P ∪ T) j) :
      (Finset.Icc 0 (span E : ℤ)).filter (p E · = 1) = P ∪ T := by
    ext a
    have inP : a ∈ P ∪ T → 0 ≤ a ∧ a ≤ (N : ℤ) := by
      rw [hP]
      rintro ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      · exact ⟨by have := (hT a ha).1; omega, (hT a ha).2.le⟩
    rw [Finset.mem_filter, Finset.mem_Icc, hspan]
    by_cases h : 0 ≤ a ∧ a ≤ (N : ℤ)
    · rw [and_iff_right h]
      obtain ⟨a0, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
      rcases eq_or_ne a0 0 with rfl | h0
      · have hnot : (0 : ℤ) ∉ T := fun hh => by have := (hT 0 hh).1; omega
        simp [hP, hp0, hnot, oldSpan]
      rcases eq_or_ne a0 N with rfl | hNt
      · have hnot : (N : ℤ) ∉ T := fun hh => lt_irrefl _ (hT _ hh).2
        simp [hP, hpN, hnot, N, oldSpan]
      · have hlt : a0 < N := by omega
        rw [hpi a0 (by omega) hlt]
        by_cases hh : (a0 : ℤ) ∈ P ∪ T <;> simp [flagBit, hh]
    · exact iff_of_false (fun ha => h ha.1) (fun ha => h (inP ha))
  refine ⟨E, hE, sw_fromBits hb, hspan, ?_, ?_⟩
  · exact flags (closedRows D) Xw R hR rfl (by rw [Xw_zero, Xw_zero]) (by
      rw [← hspan, Xw_span (span_pos hE), hspan, Xw_span (span_pos hD)]) hX
  · exact flags (closedCols D) Yw C hC rfl (by rw [Yw_zero, Yw_zero]) (by
      rw [← hspan, Yw_span (span_pos hE), hspan, Yw_span (span_pos hD)]) hY

/-- The complete periodic insertion returns a proper chart of the original from the charted
child and the actual fresh flags. Neither the inflated inner nor its legal mark is supplied. -/
theorem proper_chart_of_periodic_private_pairs {F C : Diagram} {ω : MarkedInner}
    {m : ℕ} {s t : ℤ} {S : Finset (ℤ × ℤ)} {X Y : Finset ℤ}
    (hF : IsConnectedSkew F) (hω : ω.IsLegal) (hph : ω.HasPhases s t)
    (hsw : sw ω.E = (0, 0)) (hf : 2 ≤ ω.period) (hm : 2 ≤ m)
    (hS : ∀ e ∈ S, ω.widthZ + 1 ≤ e.2 ∧ e.2 < e.1 ∧ e.1 < ω.period)
    (hir : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)))
    (hic : Set.InjOn Prod.snd (S : Set (ℤ × ℤ)))
    (hdr : Disjoint (closedRows ω.E) (S.image Prod.fst))
    (hdc : Disjoint (closedCols ω.E) (S.image Prod.snd))
    (hX : ∀ k ∈ X, k % ω.period ∈ holesB ω.case s t)
    (hY : ∀ k ∈ Y, k % ω.period ∈ holesA ω.case s t)
    (hspan : (span F : ℤ) = (m : ℤ) * ω.period + ω.widthZ)
    (hFr : closedRows F = (closedRows C ∪ periodicPrivateFlags ω.period m (S.image Prod.fst)) ∪ X)
    (hFc : closedCols F = (closedCols C ∪ periodicPrivateFlags ω.period m (S.image Prod.snd)) ∪ Y)
    {A : Diagram} (hA : IsConnectedSkew A) (hspanA : span A = m)
    (hC : (⟨A, ω⟩ : Chart).IsChartOf C) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.D.card < F.card ∧ χ.ω.E.card < F.card ∧
      χ.ω.W = ω.W ∧ χ.ω.case = ω.case ∧
      χ.ω.v = ω.v - ((S.card : ℤ), (S.card : ℤ)) ∧
      closedRows χ.ω.E = closedRows ω.E ∪ S.image Prod.fst ∧
      closedCols χ.ω.E = closedCols ω.E ∪ S.image Prod.snd := by
  have hwidth : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hspanE : (span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
  obtain ⟨E, hEc, hEsw, hEs, hEr, hEy⟩ :=
    exists_inner_of_private_flag_insertion hω.1.1 (fun e he => by have := hS e he; omega)
      hir hic hdr hdc
  obtain ⟨χ, hχ, hl, hc, ha, hb⟩ := proper_chart_of_private_flag_insertion hF hω hph
    hEc hsw hEsw hEs hf hm hS hir hic hdr hdc hEr hEy hX hY hspan hFr hFc hA hspanA hC
  refine ⟨χ, hl, hc, ha, hb, ?_⟩
  rw [hχ]
  exact ⟨rfl, rfl, rfl, hEr, hEy⟩

end SkewAreaInduction
