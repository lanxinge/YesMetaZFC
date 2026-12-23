import Lake
import Lake.CLI.Main
import Lake.CLI.Build

open Lake

/-- 只读取 Lake 已解析的文件头。各层共用同一批输入作业，导入语法由 Lean 解释。 -/
partial def collectHeaders (mods : Array Module) (seen : Lean.NameSet := {})
    (rows : Array (Lean.Name × Array Lean.Name) := #[]) : FetchM (Array (Lean.Name × Array Lean.Name)) := do
  if mods.isEmpty then return rows
  let mut seen := seen
  let mut jobs := #[]
  for m in mods do
    unless seen.contains m.name do
      seen := seen.insert m.name
      jobs := jobs.push (m.name, ← m.input.fetch)
  let mut next := #[]
  let mut rows := rows
  for (name, job) in jobs do
    let input ← job.await
    rows := rows.push (name, input.imports.map (·.module))
    for dep in input.imports do
      if let some m := dep.module? then
        unless seen.contains m.name do next := next.push m
  collectHeaders next seen rows

def moduleName? : BuildKey → Option Lean.Name
  | .facet k _ => moduleName? k
  | .module m | .packageModule _ m => some m
  | _ => none

def schedule (ws : Workspace) (specs : Array BuildSpec) (graph : System.FilePath) : FetchM (Job Unit) := do
  let modules := specs.filterMap fun s => (moduleName? s.info.key).bind ws.findModule?
  let headers ← collectHeaders modules
  IO.FS.writeFile graph (Lean.toJson headers).compress
  buildSpecs specs

/-- 只在本次构建中选用批量前端。目标图、失效、诊断和产物记录都由 Lake 管理。 -/
def main (args : List String) : IO Unit := do
  let [root, client, file, graph] := args | throw <| IO.userError "缺少前端与目标清单"
  let lean ← LeanInstall.get root (collocated := true)
  let opts : LakeOptions := {
    elanInstall? := ← findElanInstall?
    leanInstall? := some {lean with lean := client}
    lakeInstall? := some (LakeInstall.ofLean lean)
  }
  let cfg ← opts.mkLoadConfig.toIO (IO.userError ∘ toString)
  let some ws ← (loadWorkspace cfg).toBaseIO | throw <| IO.userError "无法读取工作区"
  let names ← IO.FS.lines file
  let specs ← (parseTargetSpecs ws names.toList).toIO (IO.userError ∘ toString)
  ws.runBuild (schedule ws specs graph) {failLv := .warning, showSuccess := true, out := .stdout}
