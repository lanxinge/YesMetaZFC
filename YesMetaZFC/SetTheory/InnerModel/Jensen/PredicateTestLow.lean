import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEnumeration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestRudimentary
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestMinimum

/-! # 最小测试等级以下的低表引理

低层中的单射 f 把 D 编入 v。先在 v 上执行逆项和原测试，再沿 f 取原像。
逆项在值域外的值不影响原像。在极限层内对包含 D 的较早层取编号，
便能处理任意旧定义域。解释谓词与构造两个层所用的谓词互相独立。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A η L α X B P O c R n G H m S T v f D W : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (lev : Ja_value_d A η L)
  (oa : M.IsOrdinal α) (lx : Ja_value_d B α X) (sub : M.MemberSubset L X)
  (closed : Ra_closed_d P X) (well : M.IsSetCodedWellOrder I O X)
  (hs : Spred_d I c X P R) (d : Ra_degree_d k ω P X O η L n G H)
include hw oa lx closed well hs in
/-- 沿层内单射编成同级的序数测试。值域之外无须约定返回值。 -/
theoremₛ Ra_grade_d.encode_l (h : Ra_grade_d k ω P X O m S T) (fx : M.mem f X)
    (inj : M.IsSetInjectionFromTo I f D v) (test : Ra_test_d X T D W) :
    ∃ E, Ra_test_d X T v E ∧ ∀ x, M.mem x W ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y f := by
  have t := ja_base_l K oa lx hs.1.2.1
  obtain_dep ⟨p,px,cut⟩ := test
  obtain_dep ⟨q,qx,inv⟩ := h.inverse_l Z hw oa lx closed well hs fx inj
  obtain_dep ⟨r,rx,read⟩ := h.unfold_l.2.1.precomp_l Z t h.functions_l.1 qx px
  obtainₛ B,bound := ⟪y ∈ v | Ra_pos_d(X,T,r,y)⟫
  refine ⟨B,⟨r,rx,bound⟩,?_⟩
  chaseₛ

include hw lev oa lx sub closed well hs d

/-- D 只需有一张在 Jη 中的低编号图。 -/
theoremₛ Ra_degree_d.table_l (oe : M.IsOrdinal η)
    (mn : M.mem m n) (h : Ra_grade_d k ω P X O m S T) (ve : M.mem v η)
    (fl : M.mem f L) (inj : M.IsSetInjectionFromTo I f D v) (test : Ra_test_d X T D W) : M.mem W L := by
  obtain_dep ⟨E,check,read⟩ := h.encode_l Z hw oa lx closed well hs (sub _ fl) inj test
  exact ja_preimage_mem_l Z oe lev fl (d.low_l mn h ve check) read

/-- 旧层给所有小序数编号时，首个缺失截面也可以取在统一的 κ 上。 -/
theoremₛ Ra_degree_d.missing_l {κ} (oe : M.IsOrdinal η) (num : Ra_local_size_d κ η L) :
    ∃ E, Ra_test_d X H κ E ∧ ¬ M.mem E L := by
  obtain_dep ⟨v,ve,W,out,test⟩ := d.2.1
  obtain_dep ⟨f,fl,inj⟩ := num v ve
  obtain_dep ⟨E,check,read⟩ := d.1.encode_l Z hw oa lx closed well hs (sub _ fl)
    ((co_inj0_iff_l k).mp inj) test
  exact ⟨E,check,fun el => out (ja_preimage_mem_l Z oe lev fl el read)⟩

variable (lim : M.IsLimitOrdinal η) (ht : Ra_height_d η L)
include lim ht

/-- 每个真低级的全部测试对任意旧集合都满足分离。 -/
theoremₛ Ra_degree_d.separate_l (mn : M.mem m n) (h : Ra_grade_d k ω P X O m S T)
    (dl : M.mem D L) (test : Ra_test_d X T D W) : M.mem W L := by
  obtain_dep ⟨U,v,g,_,tr,du,ve,gl,gi⟩ := ja_earlier_number_l Z hw lim lev ht dl
  obtain_dep ⟨f,fl,fi⟩ := ja_restrict_injection_l Z lim.1 lev gl dl ((ht v).mp ve).1 gi (tr D du)
  exact d.table_l Z hw lev oa lx sub closed well hs lim.1 mn h ve fl fi test

/-- 有限串长度取自模型自身的 ω。 -/
theoremₛ Ra_degree_d.power_l {b} (ve : M.mem v η) (bw : M.mem b ω) :
    ∃ E, M.mem E L ∧ M.IsFunctionSpace I E b v ∧
      ∀ ⦃m S T W⦄, M.mem m n → Ra_grade_d k ω P X O m S T → Ra_test_d X T E W → M.mem W L := by
  obtain_dep ⟨u,ue,lu,vu⟩ := ja_inner_limit_l Z lim lev ht ve
  obtain_dep ⟨E,_,el,_,space,_⟩ := ja_finite_into_l Z lim.1 lev hw lu ((ht u).mp ue).1
    ((ht v).mp ve).1 (lu.1.transitive v vu) bw
  exact ⟨E,el,space,fun _ _ _ _ mn h => d.separate_l Z hw lev oa lx sub closed well hs lim ht mn h el⟩

/-- 两个变支撑代表的比较域允许使用任意旧集合的笛卡尔积。 -/
theoremₛ Ra_degree_d.product_l {w} (vl : M.mem v L) (wl : M.mem w L)
    (sq : M.IsCartesianProduct I D v w) (mn : M.mem m n) (h : Ra_grade_d k ω P X O m S T)
    (test : Ra_test_d X T D W) : M.mem W L := by
  refine d.separate_l Z hw lev oa lx sub closed well hs lim ht mn h ?_ test
  refine (ja_value_closed_l K lim.1 lev).1 .prod v w v vl wl vl D ?_
  intro z
  exact (sq z).trans ⟨fun ⟨a,av,b,bw,p⟩ => ⟨a,b,av,bw,p⟩,fun ⟨a,b,av,bw,p⟩ => ⟨a,av,b,bw,p⟩⟩

end YesMetaZFC.SetTheory.InnerModel
