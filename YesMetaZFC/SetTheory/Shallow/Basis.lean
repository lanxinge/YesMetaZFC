/-! # 浅反射可以选择的对象理论 -/
namespace YesMetaZFC.SetTheory.Shallow

/-- 可选背景的穷尽枚举。自动出口不能接收任意外部理论谓词。 -/
inductive Basis where
  | ext | pair | kp | zf | zfc | inaccOmega
  deriving DecidableEq, Repr, Inhabited

def Basis.title : Basis → String
  | .ext => "外延性"
  | .pair => "外延性与配对"
  | .kp => "KP"
  | .zf => "ZF"
  | .zfc => "ZFC"
  | .inaccOmega => "ZFC 加一列强不可达基数，按内部 ω 严格递增"

/-- 对象理论按语义蕴涵强度排列，用于用户指定更低的上限。 -/
def Basis.level : Basis → Nat
  | .ext => 0
  | .pair => 1
  | .kp => 2
  | .zf => 3
  | .zfc => 4
  | .inaccOmega => 5

end YesMetaZFC.SetTheory.Shallow
