#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
# Section C.6 (a22repeat:actual-links): the index conventions of the links of repeated occurrences.
python3 check_link_inequalities.py
# Section C.28.1 (subsec:maximal-words-aj): the slot residuals of the long native row probe.
python3 check_slot_residual_cut.py
# Section E.11 (rs:asymmetric-two-tail): the double-zero residue tensor.
python3 check_double_zero_residue_tensor.py
# Section E.18 (rs:two-window-cutoff): the index arithmetic of the source upper bound.
python3 check_start_cutoff.py
# Section E.11 (rs:regular-end-seed): the diagonal of the native central inverse difference at a gap window.
python3 check_gap_run_diagonal.py
# Section E.11 (rs:regular-end-seed): the pivot weight of a gap spectator lies in the lower field.
python3 check_pivot_weight_lower.py
# Section E.11 (rs:regular-end-seed): windows along a native probe match by an index shift.
python3 check_window_shift_match.py
# Section rs:packed-intervals (coarse-only product): index and degree bookkeeping of the raw-letter chain.
python3 check_coarse_only_bookkeeping.py
# Section rs:interior-cap-separation (all-east): the inputs of the commutant pipeline hold together on literal sources.
python3 check_all_east_chain.py
python3 check_all_east_bias.py
python3 check_cap_class_counts.py
python3 check_span_d_class_lists.py
python3 check_cap_classes_above_d.py
python3 check_marked_change_poles.py
# Section rs:interior-cap-separation (all-east): coequal mates of the all-east composite sources.
python3 check_all_east_mates.py 8 16
# Section rs:two-cap-traces (all-east): the cap-to-first-band edge, ceiling and energy identities.
python3 check_cap_edge_ceiling.py
# Section rs:interior-cap-separation (two-tail all-east): the source side of a two-tail spanning all-east sector.
python3 check_two_tail_all_east_source.py
# Sections rs:observations and rs:regular-end-seed: the half-turn of the negative embedded inverse and the reflection of defects.
python3 check_rotation_inverse_reflection.py
# Section a25mixed:full-identities and rs:two-window-cutoff: the interior components of composed marks have irreducible Schur functions.
python3 check_selected_vs_placed.py
# rs:two-or-zero-starts (case m < L): a weak board whose last inverse column starts at the shared interval has a strict cut there.
python3 check_last_column_cut.py
# Section rs:two-window-cutoff: the multiplicity of a prime in an actual cap equals its placed count in the cap window.
python3 check_cap_multiplicity_placed.py
# Section rs:two-window-cutoff: the private reflection and the head/cap relation of the source start lists.
python3 check_cap_head_suffix.py
python3 check_spectator_flat_instance.py
# Section subsec:two-mixed-tails-e51: the first-cap surgery of the mixed split zero and the cutoff at a square cut.
python3 check_mixed_first_cap_surgery.py
# Sections rs:packed-intervals and rs:inventory: the smallest concrete packed multiple-noncell chart.
python3 check_packed_chart_instance.py
python3 check_run_window_defect.py
# The true first windows of a mate (hi:margins), a20energy:initial-periods: a cap board is determined by its first w+1 coframe coefficients.
python3 check_cap_recognition.py
# Sections rs:endpoint-polarity, rs:equal-end-middle: literal equal-start split-zero entrances (distinct and equal end primes).
python3 check_equal_start_entrance.py
# Sections rs:extreme-mixed-contacts, rs:private-square-cuts: the all-east mixed (c) class with extreme contacts t = 0, s = w.
python3 check_mixed_t0e_shape.py
# Sections rs:one-mixed-tail, rs:straight-contacts: the all-east mixed (c) class with one genuine tail t = 0 < s < w.
python3 check_mixed_t0a_shape.py
# Sections rs:extreme-mixed-contacts, rs:one-mixed-tail: the classes of the case-(c) charts outside the covered shape, counted on literal marks.
python3 check_mixed_uncovered_classes.py
# Section rs:equal-end-middle: the middle band at the cap against the first pin, on literal and synthetic equal-start entrances.
python3 check_middle_cap_band.py
# Sections rs:mixed-private, rs:coframe-birth: the scalar-unit starts of a composed source.
python3 check_mixed_unit_starts.py
# Section rs:equal-end-middle: placed starts of a span-b prime in the first marked windows.
python3 check_marked_pin_window_counts.py
# Section rs:equal-end-middle, same-prime branch: both branches of the gradient sum occur at literal same-prime equal-start entrances, and the first-row difference is the cap log-gradient.
python3 check_same_prime_branches.py
# Section rs:equal-end-middle, same-prime branch: entrances with a nonempty middle block (w = 6, 7) satisfy the cap-split clause hlead_mid and exhibit both gradient branches.
python3 check_equal_start_entrance_wide.py
# Sections rs:two-mixed-tails, subsec:two-mixed-tails-e50, subsec:one-mixed-tail-e48 (every head live): the flag-level conclusion of the native data is satisfiable and consistent.
python3 check_mixed_native_sat.py
# Sections rs:two-mixed-tails, subsec:two-mixed-tails-e50 (every head live): literal all-live charts satisfy the word and cap-shape clauses of the live pin data.
python3 check_mixed_all_live_chart.py
# Sections rs:two-mixed-tails, subsec:one-mixed-tail-e48 (one observed bit): the non-live window of a mixed source is regular at the live root.
python3 check_mixed_asymmetric_corner.py
# Sections rs:two-mixed-tails, subsec:two-mixed-tails-e50, rs:mixed-private (live and non-live steps): the band clauses of the decomposition hold for the literal mixed source.
python3 check_mixed_source_bands.py
# Sections rs:mixed-private, rs:cap-log-gradients, rs:two-mixed-tails (symmetric live bits): the first-row connection difference of the bands is the cap log-gradient of caps of ranks r and r + 1.
python3 check_mixed_gradient_link.py
# Sections rs:two-mixed-tails, rs:mixed-private (live and non-live steps): the reading that carries the native data of a mixed source is the half-turn, with the live set read at the mirror pin.
python3 check_mixed_native_turn.py
# Section rs:mixed-zero-ends (all-east, connected spanning zero): the window words, the cap shapes relative to the heads and the area of the zero board.
python3 check_mixed_spanning_chart.py
# render_figures.py regenerates the figures PDF with pdflatex; it checks no claim and is not run here.
printf 'ALL PASS\n'
