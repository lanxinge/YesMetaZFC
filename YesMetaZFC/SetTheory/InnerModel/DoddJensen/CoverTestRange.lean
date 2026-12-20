import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateRange
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestGraphs

/-! # 有限级生成层的像有核心模型中的小覆盖

把本级操作图作为一个参数放入宏后继的普通规范壳，再与原层相交。
由此在 K 中得到对该操作封闭的小集，无需在 K 中重算整个测试层级。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ A X Y c R d S j g G F η u s p a b α L n T V : M.Domain}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
include hw inf

/-- 在宏后继上取通常的规范壳。操作图 F 只作为单个元素加入。 -/
theoremₛ Dj_envelope_d.test_l (ca : Dj_core_d k ω A)
    (ob : M.IsOrdinal b) (ly : Ja_value_d A b Y) (sy : Spred_d I d Y A S)
    (oα : M.IsOrdinal α) (ord : Ra_order_value_d A α Y L)
    (grade : Ra_grade_d k ω A Y L n F T) (v : Dj_envelope_d k ω μ Y V) :
    ∃ U, Dj_envelope_d k ω μ Y U ∧ M.MemberSubset V U ∧ Ra_tclosed_d Y F U := by
  obtain_dep ⟨b',ob',bb⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨W,lw⟩ := ja_value_exists_l K A b'
  have step := ja_successor_l K ob bb ly lw
  have yw := (ja_step_spec_l K step).2.1
  have cut := ra_cut_iff_l.mpr fun x => (and_iff_right_of_imp (sy.2.1 x)).symm
  have fw := (grade.mem_l Z hw ob ly sy step cut oα ord).1
  have cw := ca.jensen_l Z hw ob' lw
  have seed : Dj_envelope_d k ω μ W V := ⟨v.core,v.size,fun x xv => yw x (v.sub x xv)⟩
  obtain_dep ⟨D,small,vd,fd⟩ := seed.insert_l Z hw inf cw fw
  obtain_dep ⟨β,Q,oβ,order⟩ := ja_order_rep_l Z ob' lw
  obtain_dep ⟨H,h,hull⟩ := small.hull_l C hw inf ca cw oβ order
  have fh := hull.1 F fd
  have closed := hull.2.1
  obtain_dep ⟨e,P,sw⟩ := spred_exists_l I Z ⟨F,fw⟩ (fun y ya => yw y (sy.2.1 y ya))
  obtainₛ U,read := ⟪x ∈ H | x ∈ Y⟫
  have sub : M.MemberSubset U Y := fun x xu => ((read x).mp xu).2
  have cy := ca.jensen_l Z hw ob ly
  have cu := cy.cut_l Z hw h.core (ra_cut_iff_l.mpr read)
  obtainₛ _,inj := ⟪U ↪ H⟫ using I via (show M.MemberSubset U H from fun x xu => ((read x).mp xu).1)
  obtain_dep ⟨_,smallH⟩ := h.size
  have size : M.CardinalLessOrEqual I U μ := ZF.exists_compositionInjection Z I inj smallH
  refine ⟨U,⟨cu,size,sub⟩,fun x xv => (read x).mpr ⟨hull.1 _ (vd x xv),v.sub x xv⟩,⟨sub,?_,?_⟩⟩
  · have ch := closed.rud_l Z hw ob' lw oβ order sw fh
    have cl := (ja_value_closed_l K ob ly).1
    intro o x y z xu yu zu w val
    exact (read w).mpr ⟨ch o x y z ((read x).mp xu).1 ((read y).mp yu).1 ((read z).mp zu).1 w val,
      cl o x y z (sub x xu) (sub y yu) (sub z zu) w val⟩
  · intro x xu y xy
    have fn := grade.functions_l.1
    exact (read y).mpr ⟨closed.apply_l Z hw ob' lw sw oβ order fh ((read x).mp xu).1 fn.1 xy,
      fn.output_mem_of_pairMember xy⟩

/-- 式 (6.1)。提升只须保持本级操作。高阶参数、常量和端点都只贡献有限多个元素。 -/
theoremₛ Dj_hit_d.test_generated_l (oe : M.IsOrdinal η) (ue : M.mem u η) (us : M.SuccessorOf s u)
    (ca : Dj_core_d k ω A) (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (ob : M.IsOrdinal b) (ly : Ja_value_d A b Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y A S)
    (f : Spred_s0map_d I c R d S g sx.1 sy.1) (gen : Ra_thull_d X G s A p X)
    (oα : M.IsOrdinal α) (ord : Ra_order_value_d A α Y L)
    (grade : Ra_grade_d k ω A Y L n F T) (comm : Ra_comm_d g G F)
    (agree : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j ↔ Rd_entry_d x y g)
    (hit : Dj_hit_d k ω μ j u) : Dj_hit_d k ω μ j η := by
  have cy := ca.jensen_l Z hw ob ly
  have fn := f.inject.1
  obtain_dep ⟨D,small,cover⟩ := hit.boundary_l Z hw inf cy (oe.transitive u ue) us gen.1 fn agree
  obtain_dep ⟨r,ry,ar⟩ := fn.2.2 A gen.2.1
  obtain_dep ⟨q,qy,pq⟩ := fn.2.2 p gen.2.2.1
  obtain_dep ⟨B,sb,db,rb⟩ := small.insert_l Z hw inf cy ry
  obtain_dep ⟨V,sv,bv,qv⟩ := sb.insert_l Z hw inf cy qy
  obtain_dep ⟨U,bound,vu,cl⟩ := sv.test_l C hw inf ca ob ly sy oα ord grade
  refine ⟨U,bound.core,bound.size,?_⟩
  -- 逆像含有所有种子，因而覆盖源层。
  obtainₛ W,read := ⟪x ∈ X | ∃ y ∈ U, rd_entry0_sat_l(x,y,g)⟫
  have pre x : M.mem x W ↔ ∃ y, M.mem y U ∧ Rd_entry_d x y g :=
    (read x).trans ⟨And.right,fun ⟨y,yu,xy⟩ => ⟨fn.input_mem_of_pairMember xy,y,yu,xy⟩⟩
  have closed := cl.preimage_l Z sx sy f (ja_value_trans_l K lx) (ja_value_trans_l K ly)
    comm (ja_value_closed_l K oa lx).1 grade.functions_l.1 pre
  have sw : M.MemberSubset s W := by
    intro x xs
    obtain_dep ⟨y,yd,xy⟩ := cover x xs
    exact (pre x).mpr ⟨y,vu _ (bv _ (db _ yd)),xy⟩
  have all := gen.2.2.2.2 W sw ((pre A).mpr ⟨r,vu _ (bv _ rb),ar⟩) ((pre p).mpr ⟨q,vu _ qv,pq⟩) closed
  intro x xe y xy
  have map := (agree x xe y).mp xy
  obtain_dep ⟨z,zu,xz⟩ := (pre x).mp (all x (fn.input_mem_of_pairMember map))
  exact fn.1.2 _ _ _ xz map ▸ zu

end YesMetaZFC.SetTheory.InnerModel
