import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestFormula
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDefinability

/-! # 内部可定义子集恰是有限等级的测试截面

截断赋值只需覆盖原程序的全部读写槽。把这份截断和见证槽作为常量编入项，
留下被测试的对象作为唯一输入。反方向只编译所用等级的一张求值图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R n G H D U : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_test_d / ra_test_m (X H D U) in M using e :=
  ⟪∃ p ∈ X, ∀ x, x ∈ U ↔ x ∈ D ∧ Ra_pos_d(X,H,p,x)⟫

theoremₛ Ra_test_d.sub_l (h : Ra_test_d X H D U) : M.MemberSubset U D := by
  obtain_dep ⟨_,_,read⟩ := h
  exact fun x hx => ((read x).mp hx).1

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
include hw oa

/-- 把测试的项码本身当作定义参数。 -/
theoremₛ Ra_test_d.def_l (lev : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L) (hs : Spred_d I c X A R)
    (dx : M.MemberSubset D X) (g : Ra_grade_d k ω A X L n G H) (test : Ra_test_d X H D U) :
    Ra_def_subset_d I ω c X D U := by
  obtainₛ E,space := ⟪ω ⟶ X⟫ using I
  obtain_dep ⟨p,px,cut⟩ := test
  obtain_dep ⟨_,defH⟩ := g.defines_l Z hw oa lev og ord hs space
  obtain_dep ⟨b,rfl,rfl,rfl,rfl,read⟩ := Idf_rel_d.unpack_l I hw space defH
  have pos := ra_idf_pos_l Z (ja_value_trans_l K lev) hs read
  obtain_dep ⟨Q,defQ,_,edge⟩ := Idf_base_m.defines.relation_l Z
    (P := fun x y => Ra_pos_d b.X H y x) (pos.use_l 1 0)
  exact ra_def_section_l Z hw hs.1 space defQ px dx fun x =>
    (cut x).trans (and_congr_right fun xd => (edge x p (dx x xd) px).symm)

/-- 计算一个内部定义只需要解释谓词的截取封闭性，以及载体上给定的良序。 -/
theoremₛ Ra_def_subset_d.test_l {B} (lev : Ja_value_d B α X)
    (closed : Ra_closed_d A X) (well : M.IsSetCodedWellOrder I L X)
    (hs : Spred_d I c X A R) (dx : M.MemberSubset D X) (h : Ra_def_subset_d I ω c X D U) :
    ∃ n G H, Ra_grade_d k ω A X L n G H ∧ Ra_test_d X H D U := by
  obtain_dep ⟨a,m,F,r,d,s,u,i,ha,dw,sn,ux,iw,read⟩ := h
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨b,bw,bound,ib,_⟩ := sbound_above_l I Z hw ha.2.1 iw dw
  obtainₛ E,space := ⟪b ⟶ X⟫ using I
  obtainₛ W,full := ⟪ω ⟶ X⟫ using I
  obtain_dep ⟨n,G,H,g,p,px,val⟩ := ra_computed_l Z hw oa lev closed well hs bw space ha.2.1 bound ha.2.2
  -- 把填充后的赋值限制到程序会访问的区间。
  obtain_dep ⟨f,fill,fn⟩ := senv_fill_exists_l I Z sn ux (ω := ω)
  obtainₛ h,cut := ⟪f ↾ b⟫ using I
  have sub := (hw.isOrdinal k).transitive b bw
  have hn := cut.isSetFunctionFromTo fn sub
  have hx := rd_finite_seq_mem_l Z hw t.closed ux bw hn
  have ix := ja_nat_subset_l Z hw lev ux i iw
  have agree : Senv_agree_d I b f h := fun j y jb =>
    ⟨fun jy => (cut.2 j y).mpr ⟨jb,jy⟩,fun jy => ((cut.2 j y).mp jy).2⟩
  -- 实际项 x ↦ p(h[i ↦ x])。
  obtain_dep ⟨v,vx,var⟩ := t.var_l k
  obtain_dep ⟨l,lx,con⟩ := t.const_l k hx
  obtain_dep ⟨z,zx,pair⟩ := t.pair_l k vx lx
  obtain_dep ⟨j,jx,tag⟩ := t.prefix_l k ix zx
  obtain_dep ⟨w,wx,upd⟩ := g.update_l Z hw oa lev closed well hs
  obtain_dep ⟨q,qx,comp⟩ := t.comp_l k jx wx
  obtain_dep ⟨o,ox,test⟩ := g.unfold_l.2.1.precomp_l Z t g.functions_l.1 qx px
  refine ⟨n,G,H,g,o,ox,fun x => (read x).trans (and_congr_right fun xd => ?_)⟩
  have xx := dx x xd
  obtain_dep ⟨f',ff',fn'⟩ := senv_update_exists_l I Z fn iw xx
  obtain_dep ⟨h',hh',hn'⟩ := senv_update_exists_l I Z hn ib xx
  obtain_dep ⟨m',xh⟩ := I.total x h
  obtain_dep ⟨v',iv⟩ := I.total i m'
  have run := comp (tag (pair (var xx) (con xx) xh) iv) (upd bw ib xx hn ⟨m',xh,iv⟩ hh')
  have he := (space h').mpr hn'
  rw [ssk_wit_decode_l I Z.1 dw sn fill ff',satisfies_decode_l I Z.1 hs.1 ha full,
    test run,val h' he]
  exact ssat_spaces_l I Z ha.2.1 bound full space sub (fun _ v => v) ha.2.2
    ((full f').mpr fn') he (agree.update_l I ff' hh')

end YesMetaZFC.SetTheory.InnerModel
