module

/-
Axiom audit for the 59 mapped declarations and the smooth-truncation witness.

Run from the repository root after `lake build`:

    lake env lean audit/Axioms.lean

For each exported result this prints `#print axioms` and an independent walk of
every constant reachable from its type and value. Expected for every result:
`[propext, Classical.choice, Quot.sound]` and `sorryAx=false`. The final lines
list every axiom present in the environment, and those declared in a
`KineticRiesz` module or namespace (expected: none) and confirm that each listed result
is present.
-/
import KineticRiesz

open Lean

def faConsts (ci : ConstantInfo) : Array Name :=
  let t := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => t ++ v.value.getUsedConstants
  | .thmInfo v => t ++ v.value.getUsedConstants
  | .opaqueInfo v => t ++ v.value.getUsedConstants
  | .inductInfo v => t ++ v.ctors.toArray
  | _ => t

def faWalk (env : Environment) (root : Name) : NameSet × Array Name × Nat := Id.run do
  let mut seen : NameSet := {}
  let mut axs : Array Name := #[]
  let mut stack : Array Name := #[root]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => continue
    | some ci =>
      if let .axiomInfo _ := ci then axs := axs.push n
      for c in faConsts ci do
        unless seen.contains c do stack := stack.push c
  return (seen, axs, seen.size)

def auditExports : Array Name := #[`KineticRiesz.Fluct.borelSpace_tagSpace, `KineticRiesz.Fluct.secondCountable_tagSpace, `KineticRiesz.Fluct.standardBorel_tagSpace, `KineticRiesz.LaneC.Sec2.lem_fieldder_v2, `KineticRiesz.LaneC.Sec2.lem_pair, `KineticRiesz.LaneC.Sec2.prop_gradient, `KineticRiesz.LaneF.cor_equal, `KineticRiesz.LaneF.exists_dyadicPartition, `KineticRiesz.LaneF.exists_smooth_step, `KineticRiesz.LaneF.extra_four_iff, `KineticRiesz.LaneF.extra_iff_poly, `KineticRiesz.LaneF.extra_of_lt_two_div, `KineticRiesz.LaneF.lem_est, `KineticRiesz.LaneF.lem_powers, `KineticRiesz.LaneF.lem_restore, `KineticRiesz.LaneF.pr_continuum, `KineticRiesz.LaneF.pr_many, `KineticRiesz.LaneF.th_class, `KineticRiesz.LaneF.th_main, `KineticRiesz.LaneG.cor_cov, `KineticRiesz.LaneG.lem_perturb, `KineticRiesz.LaneG.th_contrast, `KineticRiesz.LaneG.th_failure, `KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3, `KineticRiesz.LaneH.lem_gavg_literal_v3, `KineticRiesz.LaneH.lem_gavg_v3, `KineticRiesz.LaneH.lem_packet, `KineticRiesz.LaneH.pr_gibbs_failure, `KineticRiesz.LaneH.pr_gibbs_round, `KineticRiesz.LaneH.pr_gibbs_slow, `KineticRiesz.LaneH.pr_gibbs_slow_budget, `KineticRiesz.LaneH.pr_gibbs_slow_budget_part1, `KineticRiesz.LaneH.pr_gibbs_slow_budget_part2, `KineticRiesz.LaneH.pr_gibbs_slow_part1, `KineticRiesz.LaneH.pr_gibbs_slow_part2, `KineticRiesz.LaneH.th_round, `KineticRiesz.LaneH.th_round_oddN_patch, `KineticRiesz.LaneH.th_slow, `KineticRiesz.LaneH.th_slow_part1, `KineticRiesz.LaneH.th_slow_part2, `KineticRiesz.cor_contig, `KineticRiesz.cor_global, `KineticRiesz.cor_weak, `KineticRiesz.cor_weak_L2, `KineticRiesz.cor_weak_conclusions, `KineticRiesz.exists_isPhaseCutoff, `KineticRiesz.exists_isRadialCutoff, `KineticRiesz.exists_isSmoothTruncation, `KineticRiesz.exists_isTestFamily, `KineticRiesz.kernel_locallyIntegrable, `KineticRiesz.lem_local, `KineticRiesz.lem_mom, `KineticRiesz.lem_stats, `KineticRiesz.linBackward_existsUnique, `KineticRiesz.prodLaw_isProbabilityMeasure, `KineticRiesz.prop_criterion, `KineticRiesz.thm_fluct, `KineticRiesz.thm_main, `KineticRiesz.thm_main_easy_implies_length, `KineticRiesz.thm_tagged]

def auditWalk (root : Name) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? root | throwError "AUDIT_MISSING {root}"
  let kind := match ci with
    | .thmInfo _ => "thm" | .defnInfo _ => "defn" | .axiomInfo _ => "AXIOM" | .opaqueInfo _ => "opaque" | _ => "other"
  let (seen, axs, n) := faWalk env root
  unless kind == "thm" && !seen.contains ``sorryAx && axs.qsort Name.lt == (#[`propext, `Classical.choice, `Quot.sound] : Array Name).qsort Name.lt do
    throwError "Invalid theorem or unexpected axioms: {root} {axs}"
  logInfo m!"AUDIT_WALK {root} kind={kind} consts={n} axioms={axs.qsort Name.lt} sorryAx={seen.contains ``sorryAx}"

#print axioms KineticRiesz.Fluct.borelSpace_tagSpace
run_cmd auditWalk `KineticRiesz.Fluct.borelSpace_tagSpace

#print axioms KineticRiesz.Fluct.secondCountable_tagSpace
run_cmd auditWalk `KineticRiesz.Fluct.secondCountable_tagSpace

#print axioms KineticRiesz.Fluct.standardBorel_tagSpace
run_cmd auditWalk `KineticRiesz.Fluct.standardBorel_tagSpace

#print axioms KineticRiesz.LaneC.Sec2.lem_fieldder_v2
run_cmd auditWalk `KineticRiesz.LaneC.Sec2.lem_fieldder_v2

#print axioms KineticRiesz.LaneC.Sec2.lem_pair
run_cmd auditWalk `KineticRiesz.LaneC.Sec2.lem_pair

#print axioms KineticRiesz.LaneC.Sec2.prop_gradient
run_cmd auditWalk `KineticRiesz.LaneC.Sec2.prop_gradient

#print axioms KineticRiesz.LaneF.cor_equal
run_cmd auditWalk `KineticRiesz.LaneF.cor_equal

#print axioms KineticRiesz.LaneF.exists_dyadicPartition
run_cmd auditWalk `KineticRiesz.LaneF.exists_dyadicPartition

#print axioms KineticRiesz.LaneF.exists_smooth_step
run_cmd auditWalk `KineticRiesz.LaneF.exists_smooth_step

#print axioms KineticRiesz.LaneF.extra_four_iff
run_cmd auditWalk `KineticRiesz.LaneF.extra_four_iff

#print axioms KineticRiesz.LaneF.extra_iff_poly
run_cmd auditWalk `KineticRiesz.LaneF.extra_iff_poly

#print axioms KineticRiesz.LaneF.extra_of_lt_two_div
run_cmd auditWalk `KineticRiesz.LaneF.extra_of_lt_two_div

#print axioms KineticRiesz.LaneF.lem_est
run_cmd auditWalk `KineticRiesz.LaneF.lem_est

#print axioms KineticRiesz.LaneF.lem_powers
run_cmd auditWalk `KineticRiesz.LaneF.lem_powers

#print axioms KineticRiesz.LaneF.lem_restore
run_cmd auditWalk `KineticRiesz.LaneF.lem_restore

#print axioms KineticRiesz.LaneF.pr_continuum
run_cmd auditWalk `KineticRiesz.LaneF.pr_continuum

#print axioms KineticRiesz.LaneF.pr_many
run_cmd auditWalk `KineticRiesz.LaneF.pr_many

#print axioms KineticRiesz.LaneF.th_class
run_cmd auditWalk `KineticRiesz.LaneF.th_class

#print axioms KineticRiesz.LaneF.th_main
run_cmd auditWalk `KineticRiesz.LaneF.th_main

#print axioms KineticRiesz.LaneG.cor_cov
run_cmd auditWalk `KineticRiesz.LaneG.cor_cov

#print axioms KineticRiesz.LaneG.lem_perturb
run_cmd auditWalk `KineticRiesz.LaneG.lem_perturb

#print axioms KineticRiesz.LaneG.th_contrast
run_cmd auditWalk `KineticRiesz.LaneG.th_contrast

#print axioms KineticRiesz.LaneG.th_failure
run_cmd auditWalk `KineticRiesz.LaneG.th_failure

#print axioms KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3
run_cmd auditWalk `KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3

#print axioms KineticRiesz.LaneH.lem_gavg_literal_v3
run_cmd auditWalk `KineticRiesz.LaneH.lem_gavg_literal_v3

#print axioms KineticRiesz.LaneH.lem_gavg_v3
run_cmd auditWalk `KineticRiesz.LaneH.lem_gavg_v3

#print axioms KineticRiesz.LaneH.lem_packet
run_cmd auditWalk `KineticRiesz.LaneH.lem_packet

#print axioms KineticRiesz.LaneH.pr_gibbs_failure
run_cmd auditWalk `KineticRiesz.LaneH.pr_gibbs_failure

#print axioms KineticRiesz.LaneH.pr_gibbs_round
run_cmd auditWalk `KineticRiesz.LaneH.pr_gibbs_round

#print axioms KineticRiesz.LaneH.pr_gibbs_slow
run_cmd auditWalk `KineticRiesz.LaneH.pr_gibbs_slow

#print axioms KineticRiesz.LaneH.pr_gibbs_slow_budget
run_cmd auditWalk `KineticRiesz.LaneH.pr_gibbs_slow_budget

#print axioms KineticRiesz.LaneH.pr_gibbs_slow_budget_part1
run_cmd auditWalk `KineticRiesz.LaneH.pr_gibbs_slow_budget_part1

#print axioms KineticRiesz.LaneH.pr_gibbs_slow_budget_part2
run_cmd auditWalk `KineticRiesz.LaneH.pr_gibbs_slow_budget_part2

#print axioms KineticRiesz.LaneH.pr_gibbs_slow_part1
run_cmd auditWalk `KineticRiesz.LaneH.pr_gibbs_slow_part1

#print axioms KineticRiesz.LaneH.pr_gibbs_slow_part2
run_cmd auditWalk `KineticRiesz.LaneH.pr_gibbs_slow_part2

#print axioms KineticRiesz.LaneH.th_round
run_cmd auditWalk `KineticRiesz.LaneH.th_round

#print axioms KineticRiesz.LaneH.th_round_oddN_patch
run_cmd auditWalk `KineticRiesz.LaneH.th_round_oddN_patch

#print axioms KineticRiesz.LaneH.th_slow
run_cmd auditWalk `KineticRiesz.LaneH.th_slow

#print axioms KineticRiesz.LaneH.th_slow_part1
run_cmd auditWalk `KineticRiesz.LaneH.th_slow_part1

#print axioms KineticRiesz.LaneH.th_slow_part2
run_cmd auditWalk `KineticRiesz.LaneH.th_slow_part2

#print axioms KineticRiesz.cor_contig
run_cmd auditWalk `KineticRiesz.cor_contig

#print axioms KineticRiesz.cor_global
run_cmd auditWalk `KineticRiesz.cor_global

#print axioms KineticRiesz.cor_weak
run_cmd auditWalk `KineticRiesz.cor_weak

#print axioms KineticRiesz.cor_weak_L2
run_cmd auditWalk `KineticRiesz.cor_weak_L2

#print axioms KineticRiesz.cor_weak_conclusions
run_cmd auditWalk `KineticRiesz.cor_weak_conclusions

#print axioms KineticRiesz.exists_isPhaseCutoff
run_cmd auditWalk `KineticRiesz.exists_isPhaseCutoff

#print axioms KineticRiesz.exists_isRadialCutoff
run_cmd auditWalk `KineticRiesz.exists_isRadialCutoff

#print axioms KineticRiesz.exists_isSmoothTruncation
run_cmd auditWalk `KineticRiesz.exists_isSmoothTruncation

#print axioms KineticRiesz.exists_isTestFamily
run_cmd auditWalk `KineticRiesz.exists_isTestFamily

#print axioms KineticRiesz.kernel_locallyIntegrable
run_cmd auditWalk `KineticRiesz.kernel_locallyIntegrable

#print axioms KineticRiesz.lem_local
run_cmd auditWalk `KineticRiesz.lem_local

#print axioms KineticRiesz.lem_mom
run_cmd auditWalk `KineticRiesz.lem_mom

#print axioms KineticRiesz.lem_stats
run_cmd auditWalk `KineticRiesz.lem_stats

#print axioms KineticRiesz.linBackward_existsUnique
run_cmd auditWalk `KineticRiesz.linBackward_existsUnique

#print axioms KineticRiesz.prodLaw_isProbabilityMeasure
run_cmd auditWalk `KineticRiesz.prodLaw_isProbabilityMeasure

#print axioms KineticRiesz.prop_criterion
run_cmd auditWalk `KineticRiesz.prop_criterion

#print axioms KineticRiesz.thm_fluct
run_cmd auditWalk `KineticRiesz.thm_fluct

#print axioms KineticRiesz.thm_main
run_cmd auditWalk `KineticRiesz.thm_main

#print axioms KineticRiesz.thm_main_easy_implies_length
run_cmd auditWalk `KineticRiesz.thm_main_easy_implies_length

#print axioms KineticRiesz.thm_tagged
run_cmd auditWalk `KineticRiesz.thm_tagged

run_cmd do
  let env ← getEnv
  let mut ks : Array Name := #[]
  let mut kr : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let .axiomInfo _ := ci then
      ks := ks.push n
      let fromKR := match env.getModuleIdxFor? n with
        | some i => (`KineticRiesz).isPrefixOf env.header.moduleNames[i.toNat]!
        | none => true
      if (`KineticRiesz).isPrefixOf n || fromKR then kr := kr.push n
  logInfo m!"AUDIT_ENV all_axioms_in_env={ks.qsort Name.lt}"
  logInfo m!"AUDIT_ENV kineticriesz_axioms={kr.qsort Name.lt} count={kr.size}"
  unless kr.isEmpty && auditExports.all (fun e => (env.find? e).isSome) do
    throwError "Unexpected project axioms or missing export"
  logInfo m!"AUDIT_ENV exports_present={(auditExports.filter (fun e => (env.find? e).isSome)).size}/{auditExports.size}"
