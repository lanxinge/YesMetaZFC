module
import Lean
import Lean.Compiler.InitAttr
import Lean.Compiler.ModPkgExt
import Lean.Linter.PersistentLintLog
import all Lean.Shell

/-! # 同一轮 Lake 构建中的有限批量前端

复用实际导入顺序的公共前缀。命令状态、诊断、实例、声明和输出各自独立。
仅接受本项目普通数学模块的标准 Lake 命令。遇到诊断或不支持的配置时由单文件 Lean 重跑。
-/

open Lean Lean.Elab Lean.Language System

namespace Batch

structure Request where
  file : String
  setup : String
  ordered : Array Name
  target : String
  deriving FromJson

/-- 版本属于本次 Lake 任务图。复用前再次检查共享对象的实际路径、修改时间和长度。 -/
abbrev Stamp := FilePath × IO.FS.SystemTime × UInt64

def stamp (p : FilePath) : IO Stamp := do
  let m ← p.metadata
  return (p, m.modified, m.byteSize)

structure Cache where
  cfg : ModuleSetup
  order : Array Name
  files : Array (Option Stamp)
  libs : Array Stamp
  seeds : Array (Nat × ImportState)
  base : Environment
  initializers : Array Name

def checkIO (p : Bool) (msg : String) : IO Unit := do
  unless p do throw <| IO.userError msg

def implicitInit : Array Import := #[{module := `Init}, {module := `Init, isMeta := true}]

def plain (modules : Array Name) : Array Import :=
  implicitInit ++ modules.map fun n => {module := n}

def settings (cfg : ModuleSetup) : Options :=
  Elab.async.setIfNotSet (_root_.Lean.internal.cmdlineSnapshots.setIfNotSet cfg.options.toOptions true) true

/-- 第一份文件分段导入。之后只延续真实公共前缀，并保留刚发现的分叉点。 -/
def extendPrefix (cfg : ModuleSetup) (order : Array Name) (limit : Nat)
    (steps : Array (Nat × ImportState)) : IO (Array (Nat × ImportState)) := do
  let mut steps := steps
  let (prev, state) := steps.back?.getD (0, default)
  let mut state := state
  let mut prev := prev
  let cuts := if steps.isEmpty then #[16, 64, 192, 512, 1024, limit] else #[limit]
  for n in cuts do
    if n > limit || n ≤ prev then continue
    let imports := plain (order.extract prev n)
    state := (← (importModulesCore imports (globalLevel := .private) cfg.importArts).run state).2
    steps := steps.push (n, state)
    prev := n
  return steps

/-- 顺序建议仅用于分组。以实际导入文件的元数据从头重建后序，拒绝多余依赖与重排。 -/
partial def replay (env : Environment) (imports : Array Import)
    (seen : NameSet) (idx : Nat) : IO (NameSet × Nat) := do
  let mut seen := seen
  let mut idx := idx
  for i in imports do
    if seen.contains i.module then continue
    let some k := env.getModuleIdx? i.module | throw <| IO.userError "缺少导入"
    let (s, n) ← replay env env.header.moduleData[k]!.imports (seen.insert i.module) idx
    checkIO (n == k) s!"{i.module} 的导入顺序不符"
    seen := s
    idx := n + 1
  return (seen, idx)

unsafe def loadEnv (cfg : ModuleSetup) (r : Request) (imports : Array Import)
    (cache : Option Cache) : IO (Environment × Cache × Nat) := do
  let libs ← cfg.dynlibs.mapM stamp
  let files ← r.ordered.mapM fun m => do
    if m.getRoot != `YesMetaZFC then return none
    let some a := cfg.importArts.find? m | throw <| IO.userError "缺少本地导入"
    let some p := a.olean? | throw <| IO.userError "缺少对象文件"
    checkIO (a.oleanParts (inServer := true) == #[p] && a.irParts.isEmpty) "分段对象交回 Lean"
    return some (← stamp p)
  let mut steps := #[]
  let mut n := 0
  if let some c := cache then
    checkIO (libs == c.libs && cfg.package? == c.cfg.package? &&
      cfg.options.toOptions == c.cfg.options.toOptions) "编译配置已改变"
    for a in c.order, b in r.ordered do
      unless a == b do break
      checkIO (files[n]! == c.files[n]!) "依赖版本已改变"
      n := n + 1
    if n == r.ordered.size && n == c.order.size && imports == c.base.header.imports then
      return (c.base, c, n)
    steps := c.seeds.takeWhile (·.1 ≤ n)
  else
    cfg.dynlibs.forM loadDynlib
  let used := (steps.back?.map (·.1)).getD 0
  let limit := if cache.isSome then n else r.ordered.size
  steps ← withImporting <| extendPrefix cfg r.ordered limit steps
  enableInitializersExecution
  let (env, actual) ← withImporting do
    let seed := (steps.back?.map (·.2)).getD default
    let (_, actual) ← (importModulesCore imports (globalLevel := .private) cfg.importArts).run seed
    let env ← finalizeImport actual imports (settings cfg) Lean.defaultTrustLevel false true .private
    return (env, actual)
  let (_, count) ← replay env imports {} 0
  checkIO (count == env.header.moduleNames.size &&
    env.header.moduleNames.filter (·.getRoot == `YesMetaZFC) ==
      r.ordered.filter (·.getRoot == `YesMetaZFC)) "导入不符"
  let initializers := (getRegularInitAttrModIdxs env).map (env.header.moduleNames[·]!)
  if let some c := cache then
    checkIO (initializers == c.initializers) "初始化器次序不同"
  if r.ordered.size > limit then steps := steps.push (r.ordered.size, actual)
  return (env, {cfg, order := r.ordered, files, libs, seeds := steps, base := env, initializers}, used)

private partial def lints (tree : SnapshotTree) (stx : Option Syntax)
    (acc : Array (Option Syntax × MessageLog)) : Array (Option Syntax × MessageLog) :=
  let l := acc.push (stx,tree.element.diagnostics.msgLog)
  tree.children.foldl (fun a t => lints t.get (t.stx? <|> stx) a) l

/-- 用 Lean 的语言处理器处理完整正文，包含异步检查和诊断。 -/
def elaborate (ctx : Parser.InputContext) (h : HeaderSyntax) (ps : Parser.ModuleParserState)
    (cfg : ModuleSetup) (init : Environment) (messages : MessageLog) :
    IO (Environment × SnapshotTree) := do
  let opt := settings cfg
  let env := (init.setMainModule cfg.name).setModulePackage cfg.package?
  let h₀ : HeaderSyntax := ⟨h.raw.unsetTrailing⟩
  let msg := checkDeprecatedImports env h.imports opt ctx h.startPos messages (some h₀) (some h)
  let msg := checkModuleNamePortability cfg.name ctx h.startPos msg
  let opts ← Language.Lean.reparseOptions opt
  let s := Command.mkState env msg opts
  let headInfo := Elab.InfoTree.context (.commandCtx {
      env, fileMap := ctx.fileMap, ngen := { namePrefix := `_import }
    }) (Elab.InfoTree.node (.ofCommandInfo {elaborator := `header, stx := h₀})
      (h₀.raw[2].getArgs.toList.map fun a =>
        Elab.InfoTree.node (.ofCommandInfo {elaborator := `import, stx := a}) #[].toPArray').toPArray')
  let s := {s with infoState := {enabled := true, trees := #[headInfo].toPArray'}}
  let first ← Language.Lean.processCommands ctx ps s
  let body : Language.Lean.HeaderProcessedSnapshot := {
    diagnostics := .empty
    metaSnap := .finished h₀ {diagnostics := ← Snapshot.Diagnostics.ofMessageLog msg, infoTree? := some headInfo}
    result? := some {cmdState := s, firstCmdSnap := {task := first, stx? := none, cancelTk? := none}}
  }
  let snap : Language.Lean.InitialSnapshot := {
    ictx := ctx, stx := h, diagnostics := .empty
    metaSnap := .finished h {diagnostics := .empty}
    result? := some {parserState := ps, processedSnap := .finished h body}
  }
  let tree := toSnapshotTree snap
  if ← tree.runAndReport opt true then throw <| IO.userError s!"{cfg.name} 正文检查失败"
  for d in tree.getAll do
    if !d.diagnostics.msgLog.toList.isEmpty then
      throw <| IO.userError s!"{cfg.name} 产生诊断"
  let some st := Language.Lean.waitForFinalCmdState? snap | throw <| IO.userError "缺少命令状态"
  let mut complete := st.env
  let pending := Language.Lean.foldCmdSnaps? snap #[] (· ++ ·.elabSnap.resultSnap.get.codeQualityEntryTasks) |>.getD #[]
  for p in pending do
    complete := Linter.codeQualityLogExt.modifyState complete (· ++ p.get)
  return (complete,tree)

def emit (ctx : Parser.InputContext) (h : HeaderSyntax) (target : String)
    (env : Environment) (tree : SnapshotTree) : IO Unit := do
  let saved ← Linter.recordLints ctx.fileMap env (lints tree none #[])
  writeModule saved (target ++ ".olean")
  let trees := tree.getAll.flatMap (match ·.infoTree? with | some t => #[t] | none => #[])
  let refs := Server.findModuleRefs ctx.fileMap trees (localVars := false)
  let (references,decls) ← refs.toLspModuleRefs
  let il : Server.Ilean := {module := env.mainModule, directImports := Server.collectImports h, references, decls}
  IO.FS.writeFile (target ++ ".ilean") (toJson il).compress
  let code ← Compiler.LCNF.emitC env.mainModule |>.toIO' {fileName := ctx.fileName, fileMap := default} {env}
  IO.FS.writeBinFile (target ++ ".c") code.toUTF8

unsafe def process (r : Request) (cache : Option Cache) : IO (Cache × Nat) := do
  let cfg ← ModuleSetup.load r.setup
  let text ← IO.FS.readFile r.file
  let ctx := Parser.mkInputContext text r.file
  let (stx, ps, msgs) ← Parser.parseHeader ctx
  let h : HeaderSyntax := stx
  checkIO (msgs.toList.isEmpty && !h.isModule && !cfg.isModule && cfg.name.getRoot == `YesMetaZFC &&
    cfg.imports?.isNone && cfg.plugins.isEmpty && !cfg.dynlibs.isEmpty) "仅支持普通数学模块"
  let localNames := r.ordered.filter (·.getRoot == `YesMetaZFC)
  checkIO (h.imports == plain ((h.imports.extract 2 h.imports.size).map (·.module)) &&
    localNames.size == cfg.importArts.size && localNames.all cfg.importArts.contains) "导入集合不符"
  let (env, c, n) ← loadEnv cfg r h.imports cache
  let (result, tree) ← elaborate ctx h ps cfg env msgs
  emit ctx h r.target result tree
  return (c, n)

/-- 同一进程最多处理六份源文件，不跨构建缓存环境。 -/
unsafe def worker (sysroot : FilePath) : IO Unit := do
  initSearchPath sysroot
  let input ← IO.getStdin
  let mut cache := none
  for _ in [:6] do
    let line ← input.getLine
    if line.isEmpty then break
    let r ← IO.ofExcept <| Json.parse line >>= fromJson? (α := Request)
    let (c, n) ← process r cache
    cache := some c
    let loaded := (c.files.extract n c.files.size).foldl (fun size f =>
      size + (f.map (·.2.2.toNat)).getD 0) 0
    IO.println s!"done {n} {loaded}"
    (← IO.getStdout).flush

end Batch

public unsafe def main (args : List String) : IO Unit := do
  let [root] := args | throw <| IO.userError "需要 Lean 工具链目录"
  Batch.worker root
