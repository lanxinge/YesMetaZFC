import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestRudimentary
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestMinimum

/-! # 最小测试等级以下的低表引理

低层中的单射 f 把 D 编入 v。先在 v 上执行逆项和原测试，再沿 f 取原像。
逆项在值域之外返回什么都无关紧要，所以此处不需判定编码的合法性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A η L α X Y γ O c R n G H m S T v f D W : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (lev : Ja_value_d A η L)
  (gap : Ra_first_gap_d A η L α X Y) (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X O)
  (hs : Spred_d I c X A R) (d : Ra_degree_d k ω A X O η L n G H)
include hw lev gap og ord hs d

/-- D 只需有一张在 Jη 中的低编号图。 -/
theoremₛ Ra_degree_d.table_l (oe : M.IsOrdinal η)
    (mn : M.mem m n) (h : Ra_grade_d k ω A X O m S T) (ve : M.mem v η)
    (fl : M.mem f L) (inj : M.IsSetInjectionFromTo I f D v) (test : Ra_test_d X T D W) : M.mem W L := by
  have t := ja_base_l K gap.ordinal gap.level hs.1.2.1
  have fx := ja_value_mono_l K gap.above lev gap.level f fl
  obtain_dep ⟨p,px,cut⟩ := test
  obtain_dep ⟨q,qx,inv⟩ := h.inverse_l Z hw gap.ordinal gap.level og ord hs fx inj
  obtain_dep ⟨r,rx,read⟩ := h.unfold_l.2.1.precomp_l Z t h.functions_l.1 qx px
  obtainₛ B,bound := ⟪y ∈ v | Ra_pos_d(X,T,r,y)⟫
  have bl := d.low_l mn h ve (show Ra_test_d X T v B from ⟨r,rx,bound⟩)
  apply ja_preimage_mem_l Z oe lev fl bl
  intro x
  rw [cut x]
  constructor
  · rintro ⟨xd,hit⟩
    obtain_dep ⟨y,yv,xy⟩ := inj.1.2.2 x xd
    exact ⟨y,(bound y).mpr ⟨yv,(read (inv xy)).mpr hit⟩,xy⟩
  · rintro ⟨y,yb,xy⟩
    exact ⟨inj.1.input_mem_of_pairMember xy,(read (inv xy)).mp ((bound y).mp yb).2⟩

variable (lim : M.IsLimitOrdinal η) (ht : Ra_height_d η L)
include lim ht

/-- §3。有限幂允许模型内任意长度，并可限制到低层中给定的子域。 -/
theoremₛ Ra_degree_d.power_l {b} (ve : M.mem v η) (bw : M.mem b ω) :
    ∃ E, M.mem E L ∧ M.IsFunctionSpace I E b v ∧
      ∀ ⦃m S T D W⦄, M.mem m n → Ra_grade_d k ω A X O m S T →
        M.mem D L → M.MemberSubset D E → Ra_test_d X T D W → M.mem W L := by
  obtain_dep ⟨u,ue,lu,vu⟩ := ja_inner_limit_l Z lim lev ht ve
  have ul := ((ht u).mp ue).1
  obtain_dep ⟨E,f,el,fl,space,inj⟩ := ja_finite_into_l Z lim.1 lev hw lu ul
    ((ht v).mp ve).1 (lu.1.transitive v vu) bw
  refine ⟨E,el,space,?_⟩
  intro m S T D W mn h dl de test
  obtain_dep ⟨g,gl,gi⟩ := ja_restrict_injection_l Z lim.1 lev fl dl ul inj de
  exact d.table_l Z hw lev gap og ord hs lim.1 mn h ue gl gi test

/-- 两个变支撑代表的比较域可直接取不同序数的笛卡尔积。 -/
theoremₛ Ra_degree_d.product_l {w} (ve : M.mem v η) (we : M.mem w η)
    (sq : M.IsCartesianProduct I D v w) (mn : M.mem m n) (h : Ra_grade_d k ω A X O m S T)
    (test : Ra_test_d X T D W) : M.mem W L := by
  obtain_dep ⟨u,ue,lu,vu,wu⟩ := ja_inner_limit_pair_l Z lim lev ht ve we
  have ul := ((ht u).mp ue).1
  obtain_dep ⟨Q,f,ql,fl,square,inj⟩ := ja_square_into_l Z hw lim.1 lev lu ul
  have dl : M.mem D L := by
    have cl := (ja_value_closed_l K lim.1 lev).1
    refine cl .prod v w v ((ht v).mp ve).1 ((ht w).mp we).1 ((ht v).mp ve).1 D ?_
    intro z
    exact (sq z).trans ⟨fun ⟨a,av,b,bw,p⟩ => ⟨a,b,av,bw,p⟩,fun ⟨a,b,av,bw,p⟩ => ⟨a,av,b,bw,p⟩⟩
  have sub : M.MemberSubset D Q := by
    intro z zd
    obtain_dep ⟨a,av,b,bw,p⟩ := (sq z).mp zd
    exact (square z).mpr ⟨a,lu.1.transitive _ vu _ av,b,lu.1.transitive _ wu _ bw,p⟩
  obtain_dep ⟨g,gl,gi⟩ := ja_restrict_injection_l Z lim.1 lev fl dl ul inj sub
  exact d.table_l Z hw lev gap og ord hs lim.1 mn h ue gl gi test

end YesMetaZFC.SetTheory.InnerModel
