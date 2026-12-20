import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameLanguage
import YesMetaZFC.Model.SetTheory.Internal.DefinableRange

/-! # 将部分选值编为带失败标记的全函数

成功时返回单点集 {x}，失败时返回 ∅。故成员测试精确读取返回值，
取并可去掉成功标记，返回值本身为空集时也不会和失败混淆。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {X o x q : M.Domain} {P : M.Domain → Prop}

def Ra_answer_d (X o : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∀ y, M.mem y o ↔ M.mem y X ∧ P y

theoremₛ Ra_answer_d.fail_l (h : Ra_answer_d X o P) :
    (∀ y, ¬ M.mem y o) ↔ ¬ ∃ y, M.mem y X ∧ P y :=
  ⟨fun empty ⟨y,hy⟩ => empty y ((h y).mpr hy),fun no y hy => no ⟨y,(h y).mp hy⟩⟩

theoremₛ Ra_answer_d.success_l (h : Ra_answer_d X o P)
    (one : ∀ ⦃x y⦄, M.mem x X → M.mem y X → P x → P y → x = y)
    (xx : M.mem x X) (px : P x) : M.IsSingletonOf o x :=
  fun y => (h y).trans ⟨fun yp => one yp.1 xx yp.2 px,fun e => e.symm ▸ And.intro xx px⟩

theoremₛ ra_answer_exists_l (k : M.Models KP) (cl : Rd_closed_d X) (qx : M.mem q X)
    (one : ∀ ⦃x y⦄, M.mem x X → M.mem y X → P x → P y → x = y) :
    ∃ o, M.mem o X ∧ Ra_answer_d X o P := by
  by_cases yes : ∃ x, M.mem x X ∧ P x
  · obtain_dep ⟨x,hx,px⟩ := yes
    obtain_dep ⟨o,ox,pair⟩ := cl.exists_l k .pair hx hx hx
    refine ⟨o,ox,fun y => (pair y).trans ⟨?_,fun h => .inl (one h.1 hx h.2 px)⟩⟩
    rintro (rfl | rfl) <;> exact ⟨hx,px⟩
  · obtain_dep ⟨o,ox,diff⟩ := cl.exists_l k .diff qx qx qx
    exact ⟨o,ox,fun y => (diff y).trans (iff_of_false (fun h => h.2 h.1) (fun h => yes ⟨y,h⟩))⟩

variable (Z : M.Models ZF) {b : Idf_base_m I} {c A : M.Domain}
include Z

/-- 在底层把一个可定义的全函数从其判定程序分离出来。 -/
theoremₛ ra_idf_function_l {D : M.Domain → M.Domain → Prop} (test : b.test D)
    (total : ∀ q, M.mem q b.X → ∃ y, M.mem y b.X ∧ D q y)
    (unique : ∀ ⦃q y z⦄, M.mem q b.X → M.mem y b.X → M.mem z b.X → D q y → D q z → y = z) :
    ∃ G, Idf_rel_d I b.ω b.X b.R b.E G ∧ M.IsSetFunctionFromTo I G b.X b.X ∧
      ∀ q y, M.PairMember I q y G → D q y := by
  obtain_dep ⟨G,defG,rel,edge⟩ := Idf_base_m.defines.relation_l Z (P := D) test
  have read q y (h : M.PairMember I q y G) := (edge q y (rel.2 q y h).1 (rel.2 q y h).2).mp h
  have all q (qx : M.mem q b.X) : ∃ y, M.mem y b.X ∧ M.PairMember I q y G := by
    obtain_dep ⟨y,yx,d⟩ := total q qx
    exact ⟨y,yx,(edge q y qx yx).mpr d⟩
  refine ⟨G,defG,⟨⟨rel.1,?_⟩,?_,all⟩,read⟩
  · intro q y z qy qz
    exact unique (rel.2 q y qy).1 (rel.2 q y qy).2 (rel.2 q z qz).2 (read q y qy) (read q z qz)
  · intro q
    refine ⟨fun qx => ?_,fun ⟨y,h⟩ => (rel.2 q y h).1⟩
    obtain_dep ⟨y,_,h⟩ := all q qx
    exact ⟨y,h⟩

/-- 对旧程序可读的单值关系，编译并构造所有输入的带标记回答图。 -/
theoremₛ ra_idf_answer_l (tr : M.TransitiveSet b.X) (cl : Rd_closed_d b.X)
    (hs : Spred_d I c b.X A b.R) {D : M.Domain → M.Domain → Prop} (test : b.test D)
    (one : ∀ ⦃q x y⦄, M.mem q b.X → M.mem x b.X → M.mem y b.X → D q x → D q y → x = y) :
    ∃ G, Idf_rel_d I b.ω b.X b.R b.E G ∧ M.IsSetFunctionFromTo I G b.X b.X ∧
      ∀ q y, M.PairMember I q y G → Ra_answer_d b.X y (D q) := by
  have mem := ra_idf_mem_l Z (b := b) tr hs (0 : Fin 3) 2
  have ans : b.test (fun q y => Ra_answer_d b.X y (D q)) := by
    refine ((mem.iff_l Z (test.use_l 1 0)).all_l Z).congr_l ?_
    intro v hv
    exact ⟨fun h x => ⟨fun xy => ⟨tr _ (hv 1) _ xy,(h x (tr _ (hv 1) _ xy)).mp xy⟩,
      fun p => (h x p.1).mpr p.2⟩,fun h x xx => (h x).trans (and_iff_right xx)⟩
  exact ra_idf_function_l Z ans
    (fun _ qx => ra_answer_exists_l (ZF.modelsKP Z) cl qx (fun _ _ hx hy => one qx hx hy))
    (fun _ y z _ _ _ hy hz => Z.1.eq_of_same_members y z fun x => (hy x).trans (hz x).symm)

end YesMetaZFC.SetTheory.InnerModel
