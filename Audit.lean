import TreeVariance
import Lean.Util.CollectAxioms

#print TV.pathGap
#print TV.starGap
#print TV.claw
#print TV.twin
#print TV.valence
#print TV.slope
#print TV.rho
#print TV.gain
#print TV.Jet.var
#print TV.chain
#print TV.pathVal
#print TV.Thin
#print TV.independent
#print TV.sets
#print TV.variance
#print TV.starVal
#print TV.IsStar
#print TV.GapLE
#print TV.H
#print TV.extra
#print TV.lowerForest
#print TV.upperForest
#print TV.penalty
#print TV.pathPartitionGap
#print TV.starPartitionGap
#check TV.tree_variance
#print axioms TV.tree_variance
#check TV.stability
#print axioms TV.stability
#check TV.sharpness
#print axioms TV.sharpness
#check TV.path_witness
#print axioms TV.path_witness
#check TV.star_witness
#print axioms TV.star_witness
#check TV.minimum
#print axioms TV.minimum
#check TV.maximum
#print axioms TV.maximum
#check TV.nonpath_gap
#print axioms TV.nonpath_gap
#check TV.nonstar_gap
#print axioms TV.nonstar_gap
#check TV.path_formula
#print axioms TV.path_formula
#check TV.star_variance
#print axioms TV.star_variance
#check TV.thin_iff
#print axioms TV.thin_iff
#check TV.forest_variance
#print axioms TV.forest_variance
#check TV.forest_bounds
#print axioms TV.forest_bounds
#check TV.forest_gap
#print axioms TV.forest_gap
#check TV.forest_stability
#print axioms TV.forest_stability
#check TV.partition_gaps
#print axioms TV.partition_gaps
#check TV.partition_witness
#print axioms TV.partition_witness

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``TV.tree_variance,
               ``TV.stability,
               ``TV.sharpness,
               ``TV.path_witness,
               ``TV.star_witness,
               ``TV.minimum,
               ``TV.maximum,
               ``TV.nonpath_gap,
               ``TV.nonstar_gap,
               ``TV.path_formula,
               ``TV.star_variance,
               ``TV.thin_iff,
               ``TV.forest_variance,
               ``TV.forest_bounds,
               ``TV.forest_gap,
               ``TV.forest_stability,
               ``TV.partition_gaps,
               ``TV.partition_witness] do
    for dep in (← collectAxioms name) do
      unless allowed.contains dep do
        throwError "Unexpected dependency {dep} for {name}"
