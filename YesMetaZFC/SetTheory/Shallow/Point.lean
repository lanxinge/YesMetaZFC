import YesMetaZFC.Model.SetTheory.FunctionSemantics

/-! # 内部函数图在单点谓词上的作用
本层只依赖 YesMetaZFC。下游可在此载体上调用原生 Lean 或 mathlib 定理。
-/

namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project
/-- 单点谓词只在证明中打开。第二个宇宙参数用于在较高的宿主类型上解释同一个集合。 -/
structure Point.{u,v} {M : Structure.{u}} (A : M.Domain) : Type (max u v) where
  val : M.Domain → Prop
  property : ∃ a, M.mem a A ∧ val = fun x => x = a

universe u uA uB uC

variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
variable {A B C F G H : M.Domain}

theorem Point.ext {x y : Point.{u,uA} A} (h : x.val = y.val) : x = y := by
  cases x; cases y
  cases h
  rfl

def pt {a : M.Domain} (ha : M.mem a A) : Point.{u,uA} A :=
  ⟨fun x => x = a, a, ha, rfl⟩

theorem pt_eq_l {a b} (ha : M.mem a A) (hb : M.mem b A) :
    pt.{u,uA} ha = pt hb ↔ a = b := by
  constructor
  · intro e
    exact (congrArg (fun p : Point.{u,uA} A => p.val a) e).mp rfl
  · rintro rfl
    rfl

theorem pt_cases_l (p : Point.{u,uA} A) : ∃ a, ∃ ha : M.mem a A, p = pt ha := by
  obtain ⟨a, ha, h⟩ := p.property
  exact ⟨a, ha, Point.ext h⟩

variable (f : M.IsSetFunctionFromTo I F A B) (g : M.IsSetFunctionFromTo I G B C)
  (k : M.IsSetFunctionFromTo I H A C)

private theorem image_l {a b} (e : M.PairMember I a b F)
    (f : M.IsSetFunctionFromTo I F A B) :
    (fun y => ∃ x, x = a ∧ M.PairMember I x y F) = (fun y => y = b) := by
  funext y
  apply propext
  simp only [exists_eq_left]
  exact ⟨fun h => f.1.2 a y b h e, fun h => h.symm ▸ e⟩

/-- 数据只用关系像。全定义性与单值性保证它仍是单点。 -/
def act (f : M.IsSetFunctionFromTo I F A B) (p : Point.{u,uA} A) : Point.{u,uB} B := by
  refine ⟨fun y => ∃ x, p.val x ∧ M.PairMember I x y F, ?_⟩
  obtain ⟨a, ha, h⟩ := p.property
  obtain ⟨b, hb, e⟩ := f.2.2 a ha
  rw [h]
  exact ⟨b, hb, image_l e f⟩

theorem edge_l {a b} (ha : M.mem a A) (hb : M.mem b B) :
    M.PairMember I a b F ↔ act.{u,uA,uB} f (pt ha) = pt hb := by
  constructor
  · exact fun e => Point.ext (image_l e f)
  · intro h
    obtain ⟨c, hc, e⟩ := f.2.2 a ha
    have eq : pt.{u,uB} hc = pt hb := (Point.ext (image_l e f) : act.{u,uA,uB} f (pt ha) = pt hc).symm.trans h
    exact (pt_eq_l hc hb).mp eq ▸ e

/-- 通过原生函数的单射性，读回内部图的单射性。 -/
theorem inj_l : M.IsSetInjective I F ↔ Function.Injective (act.{u,uA,uB} f) := by
  constructor
  · intro hi p q h
    obtain ⟨a, ha, rfl⟩ := pt_cases_l p
    obtain ⟨a', ha', rfl⟩ := pt_cases_l q
    obtain ⟨b, hb, e⟩ := f.2.2 a ha
    have e' := (edge_l f ha' hb).mpr (h.symm.trans ((edge_l f ha hb).mp e))
    exact (pt_eq_l ha ha').mpr (hi a a' b e e')
  · intro hi a a' b e e'
    have ha := f.input_mem_of_pairMember e
    have ha' := f.input_mem_of_pairMember e'
    have hb := f.output_mem_of_pairMember e
    exact (pt_eq_l ha ha').mp (hi (((edge_l f ha hb).mp e).trans ((edge_l f ha' hb).mp e').symm))

/-- 这里的陪域是 B 的全部单点，包含空集时也不需要选择默认值。 -/
theorem surj_l : M.IsSetSurjectiveOnto I F A B ↔ Function.Surjective (act.{u,uA,uB} f) := by
  constructor
  · intro hs q
    obtain ⟨b, hb, rfl⟩ := pt_cases_l q
    obtain ⟨a, ha, e⟩ := hs b hb
    exact ⟨pt ha, (edge_l f ha hb).mp e⟩
  · intro hs b hb
    obtain ⟨p, hp⟩ := hs (pt hb)
    obtain ⟨a, ha, rfl⟩ := pt_cases_l p
    exact ⟨a, ha, (edge_l f ha hb).mpr hp⟩

/-- 比较复合只需给定的图边刻画。这里没有 ZF 前提。 -/
theorem comp_l (e : ∀ x z, M.PairMember I x z H ↔ M.mem x A ∧
    ∃ y, M.PairMember I x y F ∧ M.PairMember I y z G) :
    act.{u,uA,uC} k = act.{u,uB,uC} g ∘ act.{u,uA,uB} f := by
  funext p
  obtain ⟨a, ha, rfl⟩ := pt_cases_l p
  obtain ⟨b, hb, ab⟩ := f.2.2 a ha
  obtain ⟨c, hc, bc⟩ := g.2.2 b hb
  have ac := (e a c).mpr ⟨ha, b, ab, bc⟩
  rw [Function.comp_apply, (edge_l f ha hb).mp ab, (edge_l g hb hc).mp bc, (edge_l k ha hc).mp ac]

end YesMetaZFC.SetTheory.Shallow
