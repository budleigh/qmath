module

public import Lean
import Proofs

-- Load the defining modules with proof bodies for the theorem-kind check.
import all Proofs.TwoServer
import all Proofs.Triangle345
import all Proofs.Work
import all Proofs.Metric
import all Proofs.Online
import all Proofs.Potential
import all Proofs.Bridge
import all Proofs.Lower
import all Proofs.Sharp
import all Proofs.Converse
import all Proofs.General
import all Proofs.Speed
import all Proofs.Chart
import all Proofs.Formulas
import all Proofs.RampBuild
import all Proofs.ExpBound
import all Proofs.Reflect
import all Proofs.Split
import all Proofs.Cones
import all Proofs.Certificate
import all Proofs.Finish
import all Proofs.Result
import all Proofs.Optimal
import all Proofs.Coupling
import all Proofs.Marginals
import all Proofs.EpochLimit
import all Proofs.Strategy
import all Proofs.Miss
import all Proofs.Sampling

open Lean

-- Public results and their supporting theorems, grouped by the paper's proof.
public meta def publicationClaims : List Name := [
  ``TwoServer.threePoint,
  ``TwoServer.noSmaller,
  ``TwoServer.noSmallerGeneral,
  ``TwoServer.Metric3.star,
  ``TwoServer.dominate,
  ``TwoServer.Online.Valid.kernel_next,
  ``TwoServer.Online.Valid.expected_eq_cost,
  ``TwoServer.expectedTravel_kernel,
  ``TwoServer.metric_of_star,
  ``TwoServer.Admissible.le_update,
  ``TwoServer.Admissible.updated,
  ``TwoServer.update_twice,
  ``TwoServer.update_inf,
  ``TwoServer.Horizon.horizon_shape,
  ``TwoServer.Horizon.drift_diff_tendsto,
  ``TwoServer.Horizon.Shape.cross,
  ``TwoServer.Horizon.drift_limit,
  ``TwoServer.existsPotential,
  ``TwoServer.Potential.valid,
  ``TwoServer.Potential.cost_identity,
  ``TwoServer.Potential.feasible,
  ``TwoServer.Legal.valid,
  ``TwoServer.Legal.marginal_cost,
  ``TwoServer.lift_trace,
  ``TwoServer.Competitive.feasible,
  ``TwoServer.Motion.total,
  ``TwoServer.Motion.miss_total,
  ``TwoServer.Motion.increment,
  ``TwoServer.Potential.necessaryCost,
  ``TwoServer.CompetitiveGeneral.necessary,
  ``TwoServer.Potential.necessary,
  ``TwoServer.Isosceles.speed,
  ``TwoServer.slowStar,
  ``TwoServer.sharp,
  ``TwoServer.Admissible.ready_update,
  ``TwoServer.HasSub.compare,
  ``TwoServer.Charts.hasSub,
  ``TwoServer.ordered_from_ramp,
  ``TwoServer.Alternation.full_eq,
  ``TwoServer.Alternation.first,
  ``TwoServer.Alternation.nonneg,
  ``TwoServer.Alternation.lower_endpoint,
  ``TwoServer.Alternation.adjusted_nonneg,
  ``TwoServer.Alternation.step,
  ``TwoServer.Alternation.terminal,
  ``TwoServer.exp_bracket,
  ``TwoServer.exp_bound,
  ``TwoServer.Poly.checked,
  ``TwoServer.Poly.ofLeaves,
  ``TwoServer.Poly.test_affine,
  ``TwoServer.Poly.ofCones,
  ``TwoServer.Poly.certified,
  ``TwoServer.finish,
  ``TwoServer.endCondition,
  ``TwoServer.driftBound,
  ``TwoServer.speed_lower,
  ``TwoServer.speedFloor,
  ``TwoServer.Online.extend,
  ``TwoServer.fromSpeed,
  ``TwoServer.starUpper,
  ``TwoServer.exists_covering_schedule,
  ``TwoServer.motion_nonempty,
  ``TwoServer.Online.Valid.legal,
  ``TwoServer.Online.Valid.travel_bound,
  ``TwoServer.Potential.policy_bound,
  ``TwoServer.competitive_iff_speed,
  ``TwoServer.leastRatio,
  ``TwoServer.sorted_labels,
  ``TwoServer.Labels.rate_bounds,
  ``TwoServer.Labels.tick_balance,
  ``TwoServer.Labels.synchronize,
  ``TwoServer.Labels.difference_bound,
  ``TwoServer.Labels.scale_bound,
  ``TwoServer.Labels.ratio_bound,
  ``TwoServer.Labels.certify_policy,
  ``TwoServer.Labels.radius_zero,
  ``TwoServer.Labels.extend_certificate,
  ``TwoServer.Labels.certified_plan,
  ``TwoServer.numericalStrategy,
  ``TwoServer.Labels.marginal_bounds,
  ``TwoServer.Labels.miss_bounds,
  ``TwoServer.Labels.marginal_bounds_tendsto,
  ``TwoServer.Labels.miss_bounds_tendsto,
  ``TwoServer.Labels.kernel_pair,
  ``TwoServer.Labels.sampling_iff,
  ``TwoServer.Labels.sampling_volume,
  ``TwoServer.telescope,
  ``TwoServer.Triangle345.startsAt,
  ``TwoServer.Triangle345.valid,
  ``TwoServer.Triangle345.bounds,
  ``TwoServer.Triangle345.allTraces
]

run_cmd do
  if publicationClaims.isEmpty then
    throwError "No publication theorems listed in Audit.lean"
  for name in publicationClaims do
    let some (.thmInfo thm) := (← getEnv).find? name
      | throwError "{name} is not a theorem"
    let axioms ← collectAxioms name
    logInfo m!"{name} : {thm.type}\nAxioms: {axioms}"
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on disallowed axiom {ax}"
