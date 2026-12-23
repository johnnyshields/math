-- TODO-COPIED: skew-corner-descent/lean/SkewCornerDescent/ResiduePrimeAxioms.lean
import SkewCornerDescent.Matrix.ActualResiduePrimes

/-! Axiom footprints for triangular primes in the actual residue polynomial algebra. -/

/-- info: 'SkewCornerDescent.triangular_correction_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.triangular_correction_notMem

/-- info: 'SkewCornerDescent.triangular_pderiv_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.triangular_pderiv_top

/-- info: 'SkewCornerDescent.triangular_pderiv_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.triangular_pderiv_above

/-- info: 'SkewCornerDescent.monicTriangularPolynomial_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.monicTriangularPolynomial_prime

/-- info: 'SkewCornerDescent.monicTriangularPolynomial_associated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.monicTriangularPolynomial_associated_iff

/-- info: 'SkewCornerDescent.Matrix.residue_higher_generators_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.Matrix.residue_higher_generators_independent

/-- info: 'SkewCornerDescent.Matrix.residueHigherEval_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.Matrix.residueHigherEval_injective

/-- info: 'SkewCornerDescent.Matrix.residuePolynomialBand_representative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.Matrix.residuePolynomialBand_representative

/-- info: 'SkewCornerDescent.Matrix.residue_monic_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.Matrix.residue_monic_prime

/-- info: 'SkewCornerDescent.Matrix.actualResidue_monic_associated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.Matrix.actualResidue_monic_associated_iff

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalLocalResponse_residue_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.Matrix.SelectedCoordinate.originalLocalResponse_residue_prime
