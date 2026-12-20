import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProgramCopy
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredOperations

/-! # 早期站生成的每个程序都在高站重现

按早期运算表归纳。先在高站构造实际运算，把答复图读回较早站，
用图的唯一性辨认输入。这样不需要高站的每个实参都有原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω b A J θ T V R W Y P e m F G : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {t : Ra_measured_m k ω θ V W Y P} (p : Dj_program_copy_m b A J T R e t)
include p

namespace Dj_program_copy_m

theoremₛ large_l (mf : Rd_entry_d m F p.Q) : ∃ g, Rd_entry_d m g P ∧ Rd_entry_d F g e := by
  let Q := p.Q
  obtainₛ S,join := ⟪ω ∪ A⟫
  apply p.ops.induction_l (fun i f => ∃ g, Rd_entry_d i g P ∧ Rd_entry_d f g e) ?_ ?_ mf
  · obtainₛ D,_rel,read := ⟪i,f ∈ S | rd_entry0_sat_l(i,f,Q) ∧
      ∃ g, rd_entry0_sat_l(i,g,P) ∧ rd_entry0_sat_l(f,g,e)⟫ using I
    refine ⟨D,fun i f => (read i f).trans ⟨fun r => r.2.2,fun v => ?_⟩⟩
    obtain ⟨iw,fa,_⟩ := p.ops.bound_l v.1
    exact ⟨(join i).mpr (.inl iw),(join f).mpr (.inr fa),v⟩
  intro D read i f row rule
  have iw := (p.ops.bound_l row).1
  have coord {left} (q : Ra_coord_graph_d left R f) : ∃ g, Rd_entry_d i g P ∧ Rd_entry_d f g e := by
    obtain_dep ⟨g,ig,c⟩ := t.coord_l Z iw left
    obtain_dep ⟨u,ug⟩ := p.range ig
    have c' : Ra_coord_graph_d left R u := by
      transferₛ from c via (p.map.delta_l Z) using [p.carrier,ug,ra_coord_graph_delta_l]
        reading ra_coord_graph_sat_l
    exact ⟨g,ig,c'.unique_l Z.1 q ▸ ug⟩
  rcases rule with rfl | id | left | right | ⟨u,_,a,op⟩ | ⟨j,ji,old⟩
  · exact ⟨t.H,t.eval_l Z iw,p.eval⟩
  · obtain_dep ⟨g,ig,hg⟩ := t.identity_l Z iw
    obtain_dep ⟨v,vg⟩ := p.range ig
    have big : Ra_id_graph_d W g := ⟨t.bound_l Z ig,hg⟩
    have small : Ra_id_graph_d R v := by
      transferₛ from big via (p.map.delta_l Z) using [p.carrier,vg,ra_id_graph_delta_l]
    have eq := small.1.ext_l Z.1 id.1 fun x xr => ⟨x,small.2 x xr,id.2 x xr⟩
    exact ⟨g,ig,eq ▸ vg⟩
  · exact coord left
  · exact coord right
  · obtain_dep ⟨iu,x,ix,ux⟩ := (read i u).mp a
    rcases op with q | ret | ⟨v,_,v',op⟩
    · obtain_dep ⟨g,ig,hg⟩ := t.quant_l Z ix
      obtain_dep ⟨v,vg⟩ := p.range ig
      have small := p.map.quant_graph_l Z p.carrier ux vg hg
      have eq := small.1.answer_eq_l Z.1 q.1 (D := fun x y => y = x ∧ Ra_quant_d b J R u x) small.2 q.2
      exact ⟨g,ig,eq ▸ vg⟩
    · obtain_dep ⟨g,ig,hg⟩ := t.return_l Z ix
      obtain_dep ⟨v,vg⟩ := p.range ig
      have small := p.map.return_graph_l Z p.carrier ux vg hg
      have eq := small.1.answer_eq_l Z.1 ret.1 (D := Ra_return_d b J R u) small.2 ret.2
      exact ⟨g,ig,eq ▸ vg⟩
    obtain_dep ⟨iv,y,iy,vy⟩ := (read i v).mp v'
    obtain ⟨_,xy,fn⟩ := t.ops.bound_l ix
    obtain ⟨_,yy,gn⟩ := t.ops.bound_l iy
    have un := (p.ops.bound_l iu).2.2
    have vn := (p.ops.bound_l iv).2.2
    rcases op with zip | comp
    · obtain_dep ⟨g,gy,hg⟩ := (t.tables_l Z).zip_l k xy yy fn gn
      have ig := t.ops.closed_l i iw g gy hg.1 (.inr (.inr (.inr (.inr
        (.inl ⟨x,xy,ix,.inr (.inr ⟨y,yy,iy,.inl hg⟩)⟩)))))
      obtain_dep ⟨z,zg⟩ := p.range ig
      have small : Ra_zip_d R u v z := by
        transferₛ from hg via (p.map.delta_l Z) using [p.carrier,ux,vy,zg,ra_zip_delta_l] reading ra_zip_sat_l
      exact ⟨g,ig,small.unique_l k un vn zip ▸ zg⟩
    · obtain_dep ⟨g,gy,hg⟩ := (t.tables_l Z).comp_l k xy yy fn gn
      have ig := t.ops.closed_l i iw g gy hg.1 (.inr (.inr (.inr (.inr
        (.inl ⟨x,xy,ix,.inr (.inr ⟨y,yy,iy,.inr hg⟩)⟩)))))
      obtain_dep ⟨z,zg⟩ := p.range ig
      have small : Cp0_d R R R u v z := by
        transferₛ from hg via (p.map.delta_l Z) using [p.carrier,ux,vy,zg,cp0_delta_l] reading cp0_sat_l
      exact ⟨g,ig,cp0_unique_l Z.1 un vn small comp ▸ zg⟩
  · rcases old with lift | ⟨u,_,a,min⟩
    · obtain_dep ⟨_,g,jg,fg⟩ := (read j f).mp lift
      exact ⟨g,t.ops.lift_l jg iw ji,fg⟩
    obtain_dep ⟨_,x,jx,ux⟩ := (read j u).mp a
    obtain_dep ⟨g,ig,hg⟩ := t.minimum_l Z jx iw ji
    obtain_dep ⟨z,zg⟩ := p.range ig
    have small : Ra_mgraph_d R p.L u z := by
      transferₛ from hg via (p.map.delta_l Z) using [p.carrier,p.order,ux,zg,ra_mgraph_delta_l]
        reading ra_mgraph_sat_l
    have eq := small.1.answer_eq_l Z.1 min.1 (D := Ra_win_d R p.L u) small.2 min.2
    exact ⟨g,ig,eq ▸ zg⟩

end Dj_program_copy_m
end YesMetaZFC.SetTheory.InnerModel
