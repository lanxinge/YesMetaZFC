import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveFiberImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClosedImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalOperations

/-! # 把高站的程序逐张读回较早站

只要求载体 W 是某个 R 的像。规范序、解释器以及所有无参数程序都在
同一箭头的值域中。较早站用自己的整层作图的容器，故无须假设它
含有自己的末个宏后继作为元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω b A J θ T V R W Y P e m F G : M.Domain}

structure Dj_program_copy_m {k : M.Models KP} (b A J T R e : M.Domain)
    (t : Ra_measured_m k ω θ V W Y P) where
  L : M.Domain
  H : M.Domain
  Q : M.Domain
  map : Dj_base_d k b A J θ T V e
  carrier : Rd_entry_d R W e
  order : Rd_entry_d L t.L e
  eval : Rd_entry_d H t.H e
  ops : Ra_finite_ops_d ω b J R A L H Q
  range : ∀ ⦃i f⦄, Rd_entry_d i f P → ∃ g, Rd_entry_d g f e

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {t : Ra_measured_m k ω θ V W Y P} (p : Dj_program_copy_m b A J T R e t)
include p

omit p in
theoremₛ Dj_base_d.program_copy_l (g : Dj_base_d k b A J θ T V e)
    (rw : Rd_entry_d R W e) (t : Ra_measured_m k ω θ V W Y P) :
    Nonempty (Dj_program_copy_m b A J T R e t) := by
  obtain_dep ⟨_,oa,lev⟩ := g.level
  obtain_dep ⟨_,_,_,_,s,u,f⟩ := g.graph
  have fin := f.fin_map_l k s u (ja_value_trans_l K lev) g.trans
  obtainₛ C,ran := ⟪ranₛ(e)⟫ via f.inject.1
  have cl := fin.closed_image_l Z (ja_value_closed_l K oa lev) ran
  have wc := (ran W).mpr ⟨R,rw⟩
  have tc := (ran θ).mpr ⟨b,g.move⟩
  have b' := t.base_l Z
  have h : Rd_local_d W C := ⟨b'.trans,b'.closed,wc,cl.1⟩
  have vc := cl.2 W wc t.V t.cut
  obtain_dep ⟨L,order⟩ := (ran _).mp (t.local_order_l Z h vc).1
  obtain_dep ⟨H,eval⟩ := (ran _).mp (t.local_eval_l Z h vc)
  obtain_dep ⟨Q,q⟩ := ra_finite_ops_l Z ω b J R A L H
  exact ⟨L,H,Q,g,rw,order,eval,q,fun _ _ row => (ran _).mp (t.local_l Z cl wc tc row)⟩

namespace Dj_program_copy_m

theoremₛ bound_l (fg : Rd_entry_d F G e) (fn : Fn0_d W W G) : Fn0_d R R F := by
  transferₛ from fn via (p.map.delta_l Z) using [p.carrier,fg,fn0_delta_l] reading fn0_sat_l

theoremₛ small_l (mf : Rd_entry_d m F P) : ∃ g, Rd_entry_d m g p.Q ∧ Rd_entry_d g F e := by
  let Q := p.Q
  apply t.ops.induction_l (fun i f => ∃ g, Rd_entry_d i g Q ∧ Rd_entry_d g f e) ?_ ?_ mf
  · obtainₛ D,_rel,read := ⟪i,f ∈ Y | rd_entry0_sat_l(i,f,P) ∧
      ∃ g, rd_entry0_sat_l(i,g,Q) ∧ rd_entry0_sat_l(g,f,e)⟫ using I
    refine ⟨D,fun i f => (read i f).trans ⟨fun r => r.2.2,fun v => ?_⟩⟩
    obtain ⟨iw,fy,_⟩ := t.ops.bound_l v.1
    exact ⟨(ja_step_spec_l K t.step).2.1 _ ((t.base_l Z).trans ω t.index i iw),fy,v⟩
  intro D read i f row rule
  obtain_dep ⟨g,gf⟩ := p.range row
  have src {x y} (xy : Rd_entry_d x y e) := (p.map.inject_l Z).1.input_mem_of_pairMember xy
  refine ⟨g,p.ops.closed_l i (t.ops.bound_l row).1 g (src gf) (p.bound_l Z gf (t.bound_l Z row)) ?_,gf⟩
  rcases rule with rfl | id | left | right | ⟨u,_,a,op⟩ | ⟨j,ji,old⟩
  · exact .inl ((p.map.inject_l Z).2 _ _ _ gf p.eval)
  · exact .inr (.inl (by
      transferₛ from id via (p.map.delta_l Z) using [p.carrier,gf,ra_id_graph_delta_l]))
  · exact .inr (.inr (.inl (by
      transferₛ from left via (p.map.delta_l Z) using [p.carrier,gf,ra_coord_graph_delta_l]
        reading ra_coord_graph_sat_l)))
  · exact .inr (.inr (.inr (.inl (by
      transferₛ from right via (p.map.delta_l Z) using [p.carrier,gf,ra_coord_graph_delta_l]
        reading ra_coord_graph_sat_l))))
  · obtain_dep ⟨_,x,ix,xu⟩ := (read i u).mp a
    refine .inr (.inr (.inr (.inr (.inl ⟨x,src xu,ix,?_⟩))))
    rcases op with q | ret | ⟨v,_,b,op⟩
    · exact .inl (p.map.quant_graph_l Z p.carrier xu gf q)
    · exact .inr (.inl (p.map.return_graph_l Z p.carrier xu gf ret))
    obtain_dep ⟨_,y,iy,yv⟩ := (read i v).mp b
    refine .inr (.inr ⟨y,src yv,iy,?_⟩)
    rcases op with zip | comp
    · exact .inl (by
        transferₛ from zip via (p.map.delta_l Z) using [p.carrier,xu,yv,gf,ra_zip_delta_l] reading ra_zip_sat_l)
    · exact .inr (by
        transferₛ from comp via (p.map.delta_l Z) using [p.carrier,xu,yv,gf,cp0_delta_l] reading cp0_sat_l)
  · refine .inr (.inr (.inr (.inr (.inr ⟨j,ji,?_⟩))))
    rcases old with jf | ⟨u,_,ju,win⟩
    · obtain_dep ⟨_,x,jx,xf⟩ := (read j f).mp jf
      exact .inl ((p.map.inject_l Z).2 x g f xf gf ▸ jx)
    obtain_dep ⟨_,x,jx,xu⟩ := (read j u).mp ju
    refine .inr ⟨x,src xu,jx,?_⟩
    transferₛ from win via (p.map.delta_l Z) using [p.carrier,p.order,xu,gf,ra_mgraph_delta_l]
      reading ra_mgraph_sat_l

end Dj_program_copy_m
end YesMetaZFC.SetTheory.InnerModel
