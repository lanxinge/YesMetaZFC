import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestGrade

/-! # 任意良序上的测试运算

在背景模型中收集各项的返回值。一级查询和后继选择均以空集表示失败，
以单点集表示成功。良序只负责选值，此处不要求它在被测试的结构中可定义。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω A X L G H : M.Domain}
variable (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (wo : M.IsSetCodedWellOrder I L X)

include tr cl in
private theoremₛ ra_tm_collect_l (fn : M.IsSetFunctionFromTo I G X X) :
    ∃ H, Ra_tm_graph_d k X G H := by
  obtainₛ (point) H,hf,read := ⟪q ∈ X ↦ y ∈ X | Ra_tm_at_d(X,G,q,y)⟫ using I
  case value => exact ra_tm_at_total_l Z tr cl fn
  exact ⟨H,hf,fun q y qy => ((read q y).mp qy).2⟩

include cl wo in
private theoremₛ ra_sw_collect_l (A : M.Domain) : ∃ G, Ra_sw_flag_d k A X L G := by
  obtainₛ (point) G,gf,read := ⟪q ∈ X ↦ y ∈ X | ∀ x, x ∈ y ↔ x ∈ X ∧ Ra_sw_query_d(A,X,L,q,x)⟫ using I
  case value =>
    intro q qx
    obtain_dep ⟨o,ox,val⟩ := ra_answer_exists_l k cl qx
      (P := Ra_sw_query_d k A X L q) (fun _ _ _ _ v w => v.unique_l w wo)
    exact ⟨o,ox,val,fun y h => Z.1.eq_of_same_members o y fun x => (val x).trans (h x).symm⟩
  exact ⟨G,gf,fun q y qy => ((read q y).mp qy).2⟩

include cl wo in
private theoremₛ ra_jump_collect_l (fn : M.IsSetFunctionFromTo I H X X) : ∃ G, Ra_jump_d k X L H G := by
  obtainₛ (point) G,gf,read := ⟪q ∈ X ↦ y ∈ X | ∀ x, x ∈ y ↔ x ∈ X ∧ Ra_next_d(X,L,H,q,x)⟫ using I
  case value =>
    intro q qx
    obtain_dep ⟨o,ox,val⟩ := ra_answer_exists_l k cl qx
      (P := Ra_next_d X L H q) (fun _ _ xx yx v w => v.unique_l k wo fn xx yx w)
    exact ⟨o,ox,val,fun y h => Z.1.eq_of_same_members o y fun x => (val x).trans (h x).symm⟩
  exact ⟨G,gf,fun q y qy => ((read q y).mp qy).2⟩

include tr cl wo in
/-- 同一个外部良序和任意测试谓词确定所有内部有限等级的求值图。 -/
theoremₛ ra_grade_total_l (hw : M.IsOmega ω) (A : M.Domain) :
    ∀ n, M.mem n ω → ∃ G H, Ra_grade_d k ω A X L n G H := by
  apply hw.induction (fun i => ∃ G H, Ra_grade_d k ω A X L i G H)
  · obtainₛ D,read := ⟪i ∈ ω | ∃ g h, Ra_grade_d(ω,A,X,L,i,g,h)⟫
    exact ⟨D,read⟩
  · intro e empty
    obtain_dep ⟨G,flag⟩ := ra_sw_collect_l Z cl wo A
    obtain_dep ⟨H,ev⟩ := ra_tm_collect_l Z tr cl flag.1
    exact ⟨G,H,ra_grade_zero_l Z (hw.empty_mem_l Z.1 empty) empty flag ev⟩
  · rintro i iw ⟨S,T,g⟩ j ij
    obtain_dep ⟨j',ij',jw⟩ := hw.1.2 i iw
    obtain rfl := ij'.eq Z.1 ij
    obtain_dep ⟨G,jump⟩ := ra_jump_collect_l Z cl wo g.functions_l.2
    obtain_dep ⟨H,ev⟩ := ra_tm_collect_l Z tr cl jump.1
    exact ⟨G,H,g.next_l Z ij jw jump ev⟩

end YesMetaZFC.SetTheory.InnerModel
