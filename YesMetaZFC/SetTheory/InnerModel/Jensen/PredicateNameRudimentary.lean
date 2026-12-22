import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameExtension
import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationRudimentary

/-! # 相对 Jensen 后继的每个元素都有名字

截面族由实际集合编码，故“第 i 个微层有名字”可在背景模型内分离。
若初始名字表同时含原载体与下一层所读的谓词，则每轮都保留二者。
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

/-- 后继所用的谓词 P 可以不同于原层上的谓词 U。
    只要 P 已可命名，所有微层的名字表都可继续容纳 P。 -/
theoremₛ Ra_chart_d.cover_l {B P} (h : Ra_chart_d I ω X R E B) (xb : M.mem X B)
    (pb : M.mem P B) (step : Ja_step_d P X Y) (xy : M.mem x Y) : Ra_named_d I ω X R E x := by
  have family := ra_chart_family_l Z hw oa lev hs space
  let C : M.Domain → Prop := fun D => Ra_chart_d I ω X R E D ∧ M.mem P D
  have keep : Rj_family_d C := by
    refine ⟨fun _ cd => family.trans cd.1,?_⟩
    intro D cd φ hd cl T spec
    obtain_dep ⟨V,cv,sub,all⟩ := family.form cd.1 hd cl T spec
    exact ⟨V,⟨cv,sub P cd.2⟩,sub,all⟩
  have sep (F : M.Domain) : ∃ Q, ∀ i, M.mem i Q ↔ M.mem i ω ∧
      ∀ S, Rd_entry_d i S F → ∃ D, C D ∧ M.mem S D := by
    obtainₛ Q,read := ⟪i ∈ ω | ∀ S, rd_entry0_sat_l(i,S,F) →
      ∃ D, (Ra_chart_d(ω,X,R,E,D) ∧ P ∈ D) ∧ S ∈ D⟫ using I
    exact ⟨Q,read⟩
  obtain_dep ⟨D,cd,xd⟩ := keep.cover_l Z hw (ja_value_trans_l (ZF.models_kpi_l Z) lev)
    ⟨B,⟨h,pb⟩,xb⟩ (fun T _ ct st _ => ⟨T,P,ct,st,ct.2,fun _ _ => Iff.rfl⟩) sep step xy
  exact ⟨D,cd.1,xd⟩

theoremₛ ra_named_step_l (step : Ja_step_d U X Y) (xy : M.mem x Y) :
    Ra_named_d I ω X R E x := by
  obtain_dep ⟨B,h,xb,ub⟩ := ra_named_base_l Z hw oa lev hs space
  exact h.cover_l Z hw oa lev hs space xb ub step xy

end YesMetaZFC.SetTheory.InnerModel
