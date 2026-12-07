import YesMetaZFC.Model.SetTheory.ProjectSemantics
import YesMetaZFC.Model.SetTheory.ClosedFormula

/-! # 类型化纯公式到 Project 公式的反向桥

两类变量均映入显式的有限参数槽，量词只在槽前压入新变量。此翻译生成自由闭合
的 Project 正文，使当前纯语言的任意公式可以使用已有 ZF 公理模式。
-/
namespace YesMetaZFC.SetTheory.Definitional.Project.FromFirstOrder
open Logic.FirstOrder
set_option autoImplicit false
attribute [local implicit_reducible] SetTheory.signature
universe x

noncomputable abbrev Slots (context : SortContext ℒ) (depth : Nat) :=
  {sort : SetSort} → Variable context sort → Fin depth

noncomputable def lift {context : SortContext ℒ} {depth : Nat} (slots : Slots context depth) (introduced : SetSort) :
    Slots (introduced :: context) (depth + 1)
  | _, .here => 0
  | _, .there previous => (slots previous).succ

noncomputable def termIndex {bound free : SortContext ℒ} {depth : Nat}
    (bs : Slots bound depth) (fs : Slots free depth) :
    {sort : SetSort} → Logic.FirstOrder.Term ℒ bound free sort → Fin depth
  | _, .bvar entry => bs entry
  | _, .fvar entry => fs entry
  | _, .app symbol _ => nomatch symbol

/-- 分离和替换所用的纯语言编译器直接产生闭正文。 -/
noncomputable def translate {b f : SortContext ℒ} {d} (bs : Slots b d) (fs : Slots f d) :
    Logic.FirstOrder.Formula ℒ b f → ClosedFormula Project.coreSignature 1 d
  | .falsum => .falsum
  | .truth => .truth
  | .equal a c => .atom .extensionalEq (by decide) ⟨#[termIndex bs fs a, termIndex bs fs c], rfl⟩
  | .rel .membership (.cons a (.cons c .nil)) => .mem (termIndex bs fs a) (termIndex bs fs c)
  | .neg p => .neg (translate bs fs p)
  | .conj p q => .conj (translate bs fs p) (translate bs fs q)
  | .disj p q => .disj (translate bs fs p) (translate bs fs q)
  | .imp p q => .imp (translate bs fs p) (translate bs fs q)
  | .iff p q => .iff (translate bs fs p) (translate bs fs q)
  | .forallE s p => .forallE (translate (lift bs s) (fun i => (fs i).succ) p)
  | .existsE s p => .existsE (translate (lift bs s) (fun i => (fs i).succ) p)

private theorem slot_eval {ℳ : Logic.FirstOrder.Structure.{0,0,0,x} ℒ}
    {b f : SortContext ℒ} {d} (bs : Slots b d) (fs : Slots f d)
    (ρ : Logic.FirstOrder.Env ℳ b f) (a : Fin d → ℳ.Carrier .set)
    (hb : ∀ i : Variable b SetSort.set, a (bs i) = ρ.boundVal i)
    (hf : ∀ i : Variable f SetSort.set, a (fs i) = ρ.freeVal i)
    (t : Logic.FirstOrder.Term ℒ b f .set) : a (termIndex bs fs t) = t.eval ρ := by
  match t with
  | .bvar i => exact hb i
  | .fvar i => exact hf i
  | .app s _ => exact nomatch s

/-- 只有把外延等同读作宿主等号时才使用模型外延性。 -/
theorem correct {ℳ : Logic.FirstOrder.Structure.{0,0,0,x} ℒ}
    (he : Extensional (Project.FirstOrderSemantics.reduct ℳ)) {b f : SortContext ℒ} {d}
    (p : Logic.FirstOrder.Formula ℒ b f) (bs : Slots b d) (fs : Slots f d)
    (ρ : Logic.FirstOrder.Env ℳ b f) (a : Fin d → ℳ.Carrier .set)
    (hb : ∀ i : Variable b SetSort.set, a (bs i) = ρ.boundVal i)
    (hf : ∀ i : Variable f SetSort.set, a (fs i) = ρ.freeVal i) :
    ClosedFormula.denote (M := Project.FirstOrderSemantics.reduct ℳ) (translate bs fs p) a ↔ p.satisfies ρ := by
  induction p generalizing d with
  | falsum | truth => rfl
  | @equal _ _ s t r =>
    cases s
    change (∀ z, (Project.FirstOrderSemantics.reduct ℳ).mem z (a (termIndex bs fs t)) ↔
      (Project.FirstOrderSemantics.reduct ℳ).mem z (a (termIndex bs fs r))) ↔ t.eval ρ = r.eval ρ
    rw [slot_eval bs fs ρ a hb hf t, slot_eval bs fs ρ a hb hf r]
    exact ⟨he.eq_of_same_members _ _, fun e => e ▸ fun _ => Iff.rfl⟩
  | rel r ts =>
    cases r
    match ts with
    | .cons t (.cons r .nil) =>
      change (Project.FirstOrderSemantics.reduct ℳ).mem (a (termIndex bs fs t)) (a (termIndex bs fs r)) ↔ _
      rw [slot_eval bs fs ρ a hb hf t, slot_eval bs fs ρ a hb hf r]
      rfl
  | neg p ih => exact not_congr (ih bs fs ρ a hb hf)
  | conj p q ih jh => exact and_congr (ih bs fs ρ a hb hf) (jh bs fs ρ a hb hf)
  | disj p q ih jh => exact or_congr (ih bs fs ρ a hb hf) (jh bs fs ρ a hb hf)
  | imp p q ih jh => exact imp_congr (ih bs fs ρ a hb hf) (jh bs fs ρ a hb hf)
  | iff p q ih jh => exact iff_congr (ih bs fs ρ a hb hf) (jh bs fs ρ a hb hf)
  | forallE s p ih | existsE s p ih =>
    cases s
    first | apply forall_congr' | apply exists_congr
    intro x
    apply ih _ _ (ρ.pushBound x) (fin_cases x a)
    · intro i
      cases i with
      | here => rfl
      | there i => exact hb i
    · exact hf


end YesMetaZFC.SetTheory.Definitional.Project.FromFirstOrder
