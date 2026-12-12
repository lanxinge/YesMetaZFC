import YesMetaZFC.Model.Interpretation.RelationalInheritance
import YesMetaZFC.Model.Interpretation.ModelClosure

/-! # 定义扩张的合成与继承

固定载体和排序映射。每个阶段只验证本次新增的定义，后继步骤保留旧图及其覆盖。
按扩张链归纳可一次传输原公理，故守卫、量词和递归方程均无须在后继阶段重证。
-/
namespace YesMetaZFC.Automation.RelationalTranslation
open Logic Logic.FirstOrder
set_option autoImplicit false
attribute [local implicit_reducible] Expansion.model
universe x
variable {σ τ : Signature.{0,0,0}}

/-- 同一目标模型上的实在扩张，覆盖表标明可供后续定义使用的符号。 -/
structure Stage (σ : Signature.{0,0,0}) {τ : Signature.{0,0,0}}
    (ρ : σ.SortSymbol → τ.SortSymbol) (M : Structure.{0,0,0,x} τ) where
  fn : (f : σ.FuncSymbol) → Formula τ [] (ρ (σ.funcCodomain f) :: (σ.funcDomain f).map ρ)
  rel : (r : σ.RelSymbol) → Formula τ [] ((σ.relDomain r).map ρ)
  fc : σ.FuncSymbol → Bool
  rc : σ.RelSymbol → Bool
  model : Expansion (⟨ρ, fn, rel⟩ : Interpretation σ τ) M
  valid : Realizes model

variable {ρ : σ.SortSymbol → τ.SortSymbol} {M : Structure.{0,0,0,x} τ}
variable {A B C : Stage σ ρ M}

abbrev Stage.Ext (A B : Stage σ ρ M) : Prop :=
  CoveredExtension (⟨ρ, A.fn, A.rel⟩ : Interpretation σ τ) B.fn B.rel A.fc A.rc B.fc B.rc

/-- 由相邻扩张形成的链。新图可以由显式定义、总化或共同不动点给出。 -/
inductive Chain : Stage σ ρ M → Stage σ ρ M → Prop
  | done (A : Stage σ ρ M) : Chain A A
  | step {A B C : Stage σ ρ M} : A.Ext B → Chain B C → Chain A C

namespace Chain

theorem extension (p : Chain A B) : A.Ext B := by
  induction p with
  | done => exact ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩
  | step h _ ih => exact CoveredExtension.trans h ih

theorem transfer (p : Chain A B) {free : SortContext σ} (φ : Formula σ [] free)
    (h : formulaCovered A.fc A.rc φ = true) (a : Values A.model.model.Carrier free) :
    φ.satisfies (templateEnv a : Env A.model.model [] free) ↔
      φ.satisfies (templateEnv a : Env B.model.model [] free) :=
  p.extension.transfer _ A.valid _ B.valid φ h a

theorem closed (p : Chain A B) (φ : Sentence σ) (h : formulaCovered A.fc A.rc φ = true) :
    φ.satisfies (Env.empty : Env A.model.model [] []) ↔
      φ.satisfies (Env.empty : Env B.model.model [] []) := by
  simpa only [ModelClosure.templateEnv_nil (ℳ := A.model.model),
    ModelClosure.templateEnv_nil (ℳ := B.model.model)] using p.transfer φ h .nil

theorem value (p : Chain A B) (f : σ.FuncSymbol) (h : A.fc f = true)
    (a : Values A.model.model.Carrier (σ.funcDomain f)) : B.model.function f a = A.model.function f a :=
  function_regraph _ _ _ _ A.valid _ B.valid f (p.extension.function f h).2 a

end Chain

/-! ## 按依赖顺序编译关系定义 -/

/-- 同一层中的定义只引用先前各层。每个正文的槽由相应的关系符号决定。 -/
abbrev RelBlock (σ : Signature.{0,0,0}) :=
  (r : σ.RelSymbol) → Option (Formula σ [] (σ.relDomain r))

namespace RelBlock

/-- 同层共用进入该层前的解释，因而查找一个旧关系只需逐层回退。 -/
noncomputable def add (I : Interpretation σ τ) (D : RelBlock σ) : Interpretation σ τ :=
  { I with relation := fun r => match D r with
    | some φ => openFormula I φ
    | none => I.relation r }

noncomputable def compile (I : Interpretation σ τ) (ds : List (RelBlock σ)) : Interpretation σ τ :=
  ds.foldl add I

noncomputable def cover (rc : σ.RelSymbol → Bool) (ds : List (RelBlock σ)) (r : σ.RelSymbol) : Bool :=
  ds.any (fun d => (d r).isSome) || rc r

end RelBlock
end YesMetaZFC.Automation.RelationalTranslation
