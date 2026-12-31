import YesMetaZFC.Model.SetTheory.Supertasks
import Lean.Util.CollectAxioms

/-! 独立审计标准入口，包含私有和自动生成的定理。
在分支根目录先构建，再用 lake env lean --trust=0 -DwarningAsError=true 检查本文件。 -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  for src in mods do
    if (`YesMetaZFC.Model.SetTheory.Multiverse).isPrefixOf src ||
       (`YesMetaZFC.Model.Forcing).isPrefixOf src then
      throwError m!"nonstandard application dependency in standard import {src}"
  let mut cnt : Nat := 0
  let mut total : Nat := 0
  let mut ax : NameSet := {}
  let mut sources : NameSet := {}
  for (nm, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? nm | continue
    let src := mods[i.toNat]!
    if !(`YesMetaZFC.Model.SetTheory.Supertasks).isPrefixOf src then continue
    total := total+1
    if !ci.isTheorem then continue
    cnt := cnt+1
    sources := sources.insert src
    let deps ← collectAxioms nm
    for d in deps do
      ax := ax.insert d
      unless [`propext,`Classical.choice,`Quot.sound].contains d do
        throwError m!"{nm} uses unexpected axiom {d}"
  if cnt == 0 then throwError "no proofs found in the requested modules"
  logInfo m!"{cnt} theorem declarations of {total} declarations across {sources.toList.length} modules. Axioms {ax.toList}"
