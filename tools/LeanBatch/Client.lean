/-! # Lake 的单文件编译入口

这个进程只转交任务。无需在每个文件上重新初始化完整的 Lean 前端。
-/

open System

/-- Lake 仍为每个作业等待退出码。只有完整写好的三份输出才能交回 Lake。 -/
def submit (dir : FilePath) (args : List String) : IO Bool := do
  let [src, "-o", o, "-i", i, "-c", c, "--setup", setup, "--json"] := args | return false
  let ticket := dir / s!"{← IO.Process.getPID}-{← IO.monoNanosNow}"
  let tmp := ticket.addExtension "tmp"
  let reply := ticket.addExtension "reply"
  if [src, setup].any (fun s => s.contains '\n' || s.contains '\r') then return false
  IO.FS.writeFile tmp (src ++ "\n" ++ setup)
  IO.FS.rename tmp (ticket.addExtension "request")
  let start ← IO.monoMsNow
  repeat
    if ← reply.pathExists then break
    if (← IO.monoMsNow) - start > 65000 || !(← dir.isDir) then return false
    IO.sleep 8
  let answer ← IO.FS.readFile reply
  IO.FS.removeFile reply
  unless answer == "ok" do return false
  for (ext, dest) in [("olean", o), ("ilean", i), ("c", c)] do
    IO.FS.rename (ticket.addExtension ext) dest
  return true

def main (args : List String) : IO UInt32 := do
  let some lean ← IO.getEnv "YMZFC_LEAN" | throw <| IO.userError "请用批量构建命令运行"
  if let some dir ← IO.getEnv "YMZFC_BATCH" then
    try
      if ← submit dir args then return 0
    catch _ => pure ()
  -- 由原版 Lean 完整保留诊断、退出码和不支持的编译选项。
  let child ← IO.Process.spawn {cmd := lean, args := args.toArray}
  child.wait
