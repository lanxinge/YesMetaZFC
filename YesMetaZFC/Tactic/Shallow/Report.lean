import YesMetaZFC.Tactic.Shallow.Layout

/-! # 给调用方展示实际的载体、守卫和公理使用位置 -/
namespace YesMetaZFC.Tactic.Shallow
open SetTheory.Shallow

private def objectName (p : Plan) (i : Nat) := toString (p.label (p.reference i))

private def renderAtom (p : Plan) (a : Atom) : String := Id.run do
  let name := fun (i : Nat) => objectName p a.ids[i]!
  return match a.rel with
  | .plainPred n _ =>
    if n == ``Sets_d then s!"{name 0} 是 {name 1} 的子集族"
    else s!"{name 0} = {if n == ``Join_d then "⋃₀" else "⋂₀"} {name 1}（在 {name 2} 中）"
  | .selected n _ =>
    if n == ``Graphs_d then s!"{name 0} 是从 {name 1} 到 {name 2} 的函数图族"
    else if n == ``Seq_d then s!"{name 0} 是 {name 1} 各函数在 {name 2} 上所有值的集合"
    else if n == ``Submap_d then s!"∃ G ∶ {name 1} → {name 2}，G 是 {name 0} 的限制"
    else if n == ``OntoSubmap_d then s!"∃ U ⊇ {name 2}，∃ 满射 G ∶ {name 1} → U，G 是 {name 0} 的限制"
    else if n == ``HasLeft_d then s!"∃ G ∶ {name 2} → {name 1}，G 是 {name 0} 的左逆（有界分离）"
    else if n == ``HasRight_d then s!"∃ G ∶ {name 2} → {name 1}，G 是 {name 0} 的右逆（选择）"
    else if n == ``HasInverse_d then s!"∃ G ∶ {name 2} → {name 1}，G = {name 0}⁻¹（反向图）"
    else if n == ``Covers_d then s!"∃ U ⊆ {name 1}，{name 0} '' U = {name 2}（有界分离）"
    else if n == ``Extending_d then s!"∃ {name 1} ⊆ U ⊆ {name 2}，{name 0} 在 U 上双射到 {name 3}（保留旧代表）"
    else s!"∃ U ⊆ {name 1}，{name 0} 在 U 上双射到 {name 2}（选择）"
  | .mem => s!"{name 0} ∈ {name 1}"
  | .sub => s!"{name 0} ⊆ {name 1}"
  | .disj => s!"Disjoint({name 0}, {name 1})"
  | .eq => s!"{name 0} = {name 1}"
  | .nonempty => s!"{name 0} 非空"
  | .fn => s!"{name 0} ∶ {name 1} → {name 2}"
  | .inj => s!"{name 0} 单射"
  | .surj => s!"{name 0} 将 {name 1} 映满 {name 2}"
  | .binary => s!"{name 0} ∶ {name 1} × {name 1} → {name 1}"
  | .assoc => s!"{name 0} 满足结合律"
  | .comm => s!"{name 0} 满足交换律"
  | .unit => s!"{name 2} 是 {name 0} 的单位元"
  | .leftInv => s!"{name 3} 给出 {name 0} 的左逆元"
  | .eval₂ => s!"{name 0}({name 1}, {name 2}) = {name 3}"
  | .preserves => s!"{name 0} 从 {name 1} 到 {name 2} 保序"
  | .reflects => s!"{name 0} 保持并反射 {name 1} 和 {name 2} 之间的关系"
  | .rel => s!"{name 0} ⊆ {name 1} × {name 2}"
  | .pre => s!"{name 1} 上的预序 {name 0}"
  | .part => s!"{name 1} 上的偏序 {name 0}"
  | .edge =>
    match p.nodes[a.ids[2]!]!.sort with
    | .map .. | .emb .. | .equiv .. | .orderMap .. => s!"{name 2}({name 0}) = {name 1}"
    | _ => s!"{name 2}({name 0}, {name 1})"
  | .inter => s!"{name 0} = {name 1} ∩ {name 2}"
  | .union => s!"{name 0} = {name 1} ∪ {name 2}"
  | .diff => s!"{name 0} = {name 1} ∖ {name 2}"
  | .power => s!"{name 0} = 𝒫({name 1})"
  | .image => s!"{name 0} = {name 1} '' {name 2}"
  | .preimage => s!"{name 0} = {name 1} ⁻¹' {name 2}"
  | .singleton => s!"{name 0} 是以 {name 1} 为唯一元素的集合"
  | .empty => s!"{name 0} = ∅"
  | .identity => s!"{name 1} 上的恒等图"
  | .constant => s!"恒取 {name 2}"
  | .inverse => s!"{name 0} = {name 1}⁻¹"
  | .comp => s!"{name 0} = {name 1} ∘ {name 2}"

private def render (p : Plan) : Statement → String
  | .atom a => renderAtom p a
  | .neg r => "¬(" ++ render p r ++ ")"
  | .conj r s => "(" ++ render p r ++ " ∧ " ++ render p s ++ ")"
  | .disj r s => "(" ++ render p r ++ " ∨ " ++ render p s ++ ")"
  | .imp r s => "(" ++ render p r ++ " → " ++ render p s ++ ")"
  | .iff r s => "(" ++ render p r ++ " ↔ " ++ render p s ++ ")"
  | .plain all x r =>
    (if all then "(∀ " else "(∃ ") ++ objectName p x ++ ", " ++ render p r ++ ")"
  | .quant all x a r =>
    (if all then "(∀ " else "(∃ ") ++ objectName p x ++ " ∈ " ++ objectName p a ++ ", " ++ render p r ++ ")"
  | .value y e r =>
    "(∃ " ++ objectName p y ++ ", " ++ renderAtom p e ++ " ∧ " ++ render p r ++ ")"

private def routes (p : Plan) : Claim → Array String
  | .fiber w _ _ m q =>
    let why := match m with
      | .separate | .predicate => "逐点检验成员条件，作内部分离"
      | .choose => "将逐点关系单值化，使用模型中的选择公理"
      | .graph => "以规格本身的关系图实现唯一函数"
      | .input | .output => "逐点等式确定唯一函数值"
      | .unique _ => "由原定理的唯一存在前提得到单值性"
      | .descend .. => "在值域外补同一个默认值"
    #[s!"  {objectName p w}  {why}"] ++ routes p q
  | .within _ i h q =>
    #[s!"  {objectName p i}  只遍历内部族 {objectName p h} 的成员"] ++ routes p q
  | .neg q | .post _ _ q | .packed _ _ q | .quant _ _ q => routes p q
  | .conj q r | .imp q r | .disjunction q r | .iff q r | .propEq q r => routes p q ++ routes p r
  | _ => #[]

def Plan.report (p : Plan) : String := Id.run do
  let mut lines := #[s!"{p.source}   所用理论 {p.strength.title}"]
  if !p.lifts.isEmpty then lines := lines.push "  分别提升各载体的单点表示，再由小模型导出闭句"
  else if let some u := p.fixed then lines := lines.push s!"  先在 Type {u} 中解释载体，再经同构导出闭句"
  for arg in p.args do
    if let .proof _ ids := arg then
      if !ids.isEmpty then lines := lines.push ("  从存在前提引入 " ++ String.intercalate "、" (ids.map (objectName p)).toList)
    if let .bundle d b := arg then
      lines := lines.push s!"  依赖族由关系 {objectName p d} 的纤维解释，共同上界 {objectName p b}"
  for i in p.inputs do
    if p.direct then lines := lines.push s!"  参数 {objectName p i} ∈ 模型域"
    if let .query a mode := p.nodes[i]!.sort then
      lines := lines.push s!"  参数 {objectName p i} 用作 {objectName p a} 的子集谓词（{if mode == some true then "全称" else "存在"}）"
    if p.nodes[i]!.sort == .carrier then
      let extra := (p.lifts.get? i).map (fun k => s!" ∶ Type {k}") |>.getD ""
      lines := lines.push s!"  载体 {objectName p i}{extra}"
    for a in p.conditions i do lines := lines.push s!"  参数 {renderAtom p a}"
  for j in p.premises false do
    lines := lines.push s!"  前提 {render p (p.statement p.assumptions[j]!)}"
  for i in p.witnesses do
    let why := match p.nodes[i]!.op with
      | .reuse => "复用模型中的对象"
      | .power | .wholeFamily => "幂集"
      | .identity | .constant | .comp => "KP 函数图构造"
      | .inverse => "笛卡尔积与有界分离"
      | .join | .meet | .seq | .inter | .image | .diff | .preimage | .range | .compl => "有界分离"
      | .singleton => "配对"
      | .union => "配对与并集"
      | .empty => "空集"
      | .value | .product => "函数全定义性"
      | _ => "已有证据"
    let r := String.intercalate "，" ((p.conditions i).map (renderAtom p)).toList
    let origin := if p.explicitIds.contains i then "原证明显式见证" else "构造"
    lines := lines.push s!"  {origin} {r}  （{why}）"
  for j in p.premises true do
    lines := lines.push s!"  前提 {render p (p.statement p.assumptions[j]!)}"
  for q in p.assumptions.push p.goal do lines := lines ++ routes p q
  lines := lines.push s!"  结论 {render p (p.statement p.goal)}"
  return String.intercalate "\n" lines.toList

end YesMetaZFC.Tactic.Shallow
