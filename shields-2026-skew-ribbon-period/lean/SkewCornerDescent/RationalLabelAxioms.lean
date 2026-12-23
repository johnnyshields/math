-- TODO-COPIED: skew-corner-descent/lean/SkewCornerDescent/RationalLabelAxioms.lean
import SkewCornerDescent.Matrix.ResidueRationalLabels

/-! Axiom footprints for rational constants and actual plane labels. -/

/-- info: 'SkewCornerDescent.algebraic_constant_of_mem_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.algebraic_constant_of_mem_adjoin

/-- info: 'SkewCornerDescent.irreducible_rational_generator_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.irreducible_rational_generator_root

/-- info: 'SkewCornerDescent.Matrix.residue_lower_generators_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.Matrix.residue_lower_generators_independent

/-- info: 'SkewCornerDescent.Matrix.residueLowerField_algebraic_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.Matrix.residueLowerField_algebraic_constant

/-- info: 'SkewCornerDescent.Matrix.residueLowerField_irreducible_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.Matrix.residueLowerField_irreducible_root

/-- info: 'SkewCornerDescent.Matrix.residue_plane_linear_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.Matrix.residue_plane_linear_divisor
