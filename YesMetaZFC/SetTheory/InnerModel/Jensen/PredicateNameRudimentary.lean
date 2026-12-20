import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameExtension
import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationRudimentary

/-! # 相对 Jensen 后继的每个元素都有名字

截面族由实际集合编码，故“第 i 个微层有名字”可在背景模型内分离。
构造只要参数 A 已在原层中，底层结构也可以带另一个谓词 U。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω X R E A a c U Y x : M.Domain} (Z : M.Models ZF)
  (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lev : Ja_value_d A a X)
  (hs : Spred_d I c X U R) (space : M.IsFunctionSpace I E ω X)
include Z hw oa lev hs space

theoremₛ ra_chart_family_l : Rj_family_d (Ra_chart_d I ω X R E) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro B h φ hd cl T spec
  obtain_dep ⟨C,hc,inc,all⟩ := h.extend_l Z oa lev hs space hw φ cl hd spec
  refine ⟨C,hc,inc,?_⟩
  intro x y z v xb yb zb vb hv
  obtain_dep ⟨w,wc,read⟩ := all xb yb zb
  have eq := Z.1.eq_of_same_members w v fun t => (read t).trans
    ⟨fun r => (hv t r.1).mpr r.2,fun r => ⟨vb t r,(hv t (vb t r)).mp r⟩⟩
  exact eq ▸ wc

theoremₛ ra_named_step_l (ax : M.mem A X) (step : Ja_step_d A X Y) (xy : M.mem x Y) :
    Ra_named_d I ω X R E x := by
  have family := ra_chart_family_l Z hw oa lev hs space
  refine family.cover_l Z hw (ja_value_trans_l (ZF.models_kpi_l Z) lev)
    (ra_named_base_l Z hw oa lev hs space) ?_ ?_ step xy
  · intro B S h sb _
    exact ⟨B,A,h,sb,h.2.1 A ax,fun _ _ => Iff.rfl⟩
  · intro F
    obtainₛ P,sep := ⟪i ∈ ω | ∀ S, rd_entry0_sat_l(i,S,F) → Ra_named_d(ω,X,R,E,S)⟫ using I
    exact ⟨P,sep⟩

end YesMetaZFC.SetTheory.InnerModel
