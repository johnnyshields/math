-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/ContentWindow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/ContentWindow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/ContentWindow.lean (dependency closure of the cell admission)
import SkewGluing.MainTheorems
import SkewGluing.MarkTransfer
import SkewRibbonRecognition.Comparison.EndpointData

/-!
# Content windows of connected diagrams

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The restriction of a connected skew diagram to a window of consecutive contents whose two extreme
diagonals are singletons is again a connected skew diagram, with the same diagonals on the window.
This is the connectedness of the caps `B = W|_{[0, δ-1]}` and `D = W|_{[w, v-1]}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing

/-- The cells of `D` whose content lies in `[lo, hi]`. -/
def window (D : Diagram) (lo hi : ℤ) : Diagram := D.filter fun x => lo ≤ content x ∧ content x ≤ hi

variable {D : Diagram} {lo hi : ℤ}

theorem mem_window {x : ℤ × ℤ} : x ∈ window D lo hi ↔ x ∈ D ∧ lo ≤ content x ∧ content x ≤ hi := by
  unfold window; simp

theorem mem_contents_window (k : ℤ) :
    k ∈ contents (window D lo hi) ↔ k ∈ contents D ∧ lo ≤ k ∧ k ≤ hi := by
  rw [mem_contents_iff, mem_contents_iff]
  constructor
  · rintro ⟨i, hi'⟩
    rw [mem_window] at hi'
    exact ⟨⟨i, hi'.1⟩, by simpa [content] using hi'.2.1, by simpa [content] using hi'.2.2⟩
  · rintro ⟨⟨i, hi'⟩, h1, h2⟩
    exact ⟨i, mem_window.mpr ⟨hi', by simpa [content] using h1, by simpa [content] using h2⟩⟩

theorem diagLo_window {k : ℤ} (hk : k ∈ contents (window D lo hi)) :
    diagLo (window D lo hi) k = diagLo D k := by
  have hk' := (mem_contents_window k).mp hk
  apply diagLo_eq_of
  · rw [mem_window]
    exact ⟨diagLo_mem hk'.1, by simpa [content] using hk'.2.1, by simpa [content] using hk'.2.2⟩
  · intro i hi
    exact diagLo_le (mem_window.mp hi).1 (by ring)

theorem diagHi_window {k : ℤ} (hk : k ∈ contents (window D lo hi)) :
    diagHi (window D lo hi) k = diagHi D k := by
  have hk' := (mem_contents_window k).mp hk
  apply diagHi_eq_of
  · rw [mem_window]
    have := diagHi_mem hk'.1
    exact ⟨this, by simpa [content] using hk'.2.1, by simpa [content] using hk'.2.2⟩
  · intro i hi
    exact le_diagHi (mem_window.mp hi).1 (by ring)

/-- A window of a connected skew diagram whose two extreme diagonals are singletons is a connected
skew diagram. -/
theorem isConnectedSkew_window (hD : IsConnectedSkew D) (hlo : lo ∈ contents D)
    (hhi : hi ∈ contents D) (hle : lo ≤ hi) (hl1 : diagLo D lo = diagHi D lo)
    (hh1 : diagLo D hi = diagHi D hi) : IsConnectedSkew (window D lo hi) := by
  have hS := isConnectedSkew_iff_diagonal.mp hD
  obtain ⟨hne, hint, hdiag, hbit, hend⟩ := hS
  rw [isConnectedSkew_iff_diagonal]
  have hlo' : lo ∈ contents (window D lo hi) := (mem_contents_window lo).mpr ⟨hlo, le_rfl, hle⟩
  have hhi' : hi ∈ contents (window D lo hi) := (mem_contents_window hi).mpr ⟨hhi, hle, le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi'⟩ := mem_contents_iff.mp hlo'
    exact ⟨_, hi'⟩
  · intro x hx y hy k hk
    rw [Finset.mem_Icc] at hk
    have hx' := mem_window.mp hx
    have hy' := mem_window.mp hy
    exact (mem_contents_window k).mpr ⟨hint x hx'.1 y hy'.1 k (Finset.mem_Icc.mpr hk),
      by omega, by omega⟩
  · intro x hx y hy hc i hi
    have hx' := mem_window.mp hx
    have hy' := mem_window.mp hy
    have := hdiag x hx'.1 y hy'.1 hc i hi
    exact mem_window.mpr ⟨this, by simpa [content] using hx'.2.1, by simpa [content] using hx'.2.2⟩
  · intro k hk hk1
    rw [mem_contents_window] at hk hk1
    have := hbit k hk.1 hk1.1
    unfold bitA bitB at this ⊢
    rw [diagLo_window ((mem_contents_window k).mpr hk), diagLo_window ((mem_contents_window _).mpr hk1),
      diagHi_window ((mem_contents_window k).mpr hk), diagHi_window ((mem_contents_window _).mpr hk1)]
    exact this
  · intro k hk hnb
    have hk' := (mem_contents_window k).mp hk
    rw [diagLo_window hk, diagHi_window hk]
    rcases hnb with h | h
    · by_cases hlk : k - 1 < lo
      · have : k = lo := by omega
        subst this; exact hl1
      · exact hend k hk'.1 (Or.inl (fun hc => h ((mem_contents_window _).mpr ⟨hc, by omega, by omega⟩)))
    · by_cases hkh : hi < k + 1
      · have : k = hi := by omega
        subst this; exact hh1
      · exact hend k hk'.1 (Or.inr (fun hc => h ((mem_contents_window _).mpr ⟨hc, by omega, by omega⟩)))

/-- The span of a window of a connected diagram with both ends in the contents. -/
theorem span_window (hD : IsConnectedSkew D) (hlo : lo ∈ contents D) (hhi : hi ∈ contents D)
    (hle : lo ≤ hi) (hl1 : diagLo D lo = diagHi D lo) (hh1 : diagLo D hi = diagHi D hi) :
    (span (window D lo hi) : ℤ) = hi - lo + 1 := by
  have hc := isConnectedSkew_iff_diagonal.mp hD
  have hcD := hc.contents_eq
  have : contents (window D lo hi) = Finset.Icc lo hi := by
    ext k
    rw [mem_contents_window, Finset.mem_Icc, hcD, Finset.mem_Icc]
    rw [hcD, Finset.mem_Icc] at hlo hhi
    omega
  unfold span; rw [this, Int.card_Icc]; omega

open SkewRibbonRecognition.Comparison in
/-- A window of the southwest normalization, normalized again, is connected of span `hi - lo + 1`
when its two extreme heights are one. -/
theorem contentWindow_connected {W : Diagram} (hW : IsConnectedSkew W) {lo hi : ℤ} (h0 : 0 ≤ lo)
    (hle : lo ≤ hi) (hhi : hi < (span W : ℤ)) (hl : heightAt W lo = 1) (hh : heightAt W hi = 1) :
    IsConnectedSkew (contentWindow W lo hi) ∧ (span (contentWindow W lo hi) : ℤ) = hi - lo + 1 := by
  have hN := isConnectedSkew_normalize hW
  have hcN := (isConnectedSkew_iff_diagonal.mp hN).contents_eq
  have hmax := MarkedInner.maxContent_normalize hW
  have hmin : minContent (normalize W) = 0 := by
    have h1 := content_sw hN.2.1
    rw [MarkedInner.sw_normalize_eq hW] at h1
    simpa [content] using h1.symm
  have hlo : lo ∈ contents (normalize W) := by
    rw [hcN, Finset.mem_Icc]; omega
  have hhi' : hi ∈ contents (normalize W) := by
    rw [hcN, Finset.mem_Icc]; omega
  have hl' : diagLo (normalize W) lo = diagHi (normalize W) lo := by
    unfold heightAt height at hl; omega
  have hh' : diagLo (normalize W) hi = diagHi (normalize W) hi := by
    unfold heightAt height at hh; omega
  have hw := isConnectedSkew_window hN hlo hhi' hle hl' hh'
  unfold contentWindow
  refine ⟨isConnectedSkew_normalize hw, ?_⟩
  have := span_window hN hlo hhi' hle hl' hh'
  rw [MarkedInner.span_normalize]
  exact this

end SkewRibbonRecognition.Endpoints
