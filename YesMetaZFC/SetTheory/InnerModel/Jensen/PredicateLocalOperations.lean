import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEvaluation

/-! # 非传递闭集包含每一张有限运算图

给定 W 和端点 d，按程序的最小闭性归纳。归纳结论是每个无参数运算
分别属于 C，不要求整族在 C 内能收集为集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω d U W Y P C n m F G A B : M.Domain}

/-- 逐个回答的成员相同，所以整张函数图相同。 -/
theoremₛ Fn0_d.answer_eq_l (e : Extensional M) (f : Fn0_d W W F) (g : Fn0_d W W G)
    {D : M.Domain → M.Domain → Prop}
    (left : ∀ x y, Rd_entry_d x y F → Ra_answer_d W y (D x))
    (right : ∀ x y, Rd_entry_d x y G → Ra_answer_d W y (D x)) : F = G := by
  apply f.ext_l e g
  intro x xw
  obtain_dep ⟨y,_,xy⟩ := f.2.1 x xw
  obtain_dep ⟨z,_,xz⟩ := g.2.1 x xw
  have eq := e.eq_of_same_members z y fun t => (right x z xz t).trans (left x y xy t).symm
  exact ⟨y,xy,eq ▸ xz⟩

theoremₛ Ra_coord_graph_d.unique_l (e : Extensional M) {left}
    (a : Ra_coord_graph_d left W F) (b : Ra_coord_graph_d left W G) : F = G := by
  apply a.1.ext_l e b.1
  intro x xw
  obtain_dep ⟨y,_,xy⟩ := a.1.2.1 x xw
  obtain_dep ⟨z,_,xz⟩ := b.1.2.1 x xw
  exact ⟨y,xy,(b.2 x z xz).unique_l (a.2 x y xy) ▸ xz⟩

theoremₛ Ra_zip_d.unique_l (k : M.Models KP) (a : Fn0_d W W A) (b : Fn0_d W W B)
    (f : Ra_zip_d W A B F) (g : Ra_zip_d W A B G) : F = G := by
  apply f.1.ext_l k.1 g.1
  intro x xw
  obtain_dep ⟨p,_,xp⟩ := f.1.2.1 x xw
  obtain_dep ⟨_,_,_,_,xa,xb,pair⟩ := f.2 x p xp
  exact ⟨p,xp,g.value_l k a b xa xb pair⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (t : Ra_measured_m k ω d U W Y P)

include t in
theoremₛ Ra_measured_m.local_l (cl : Ra_closed_d U C) (wc : M.mem W C) (dc : M.mem d C)
    (nf : Rd_entry_d n F P) : M.mem F C := by
  have b := t.base_l Z
  have h : Rd_local_d W C := ⟨b.trans,b.closed,wc,cl.1⟩
  have vc := cl.2 W wc t.V t.cut
  have coord {left G} (v : Ra_coord_graph_d left W G) : M.mem G C := by
    obtain_dep ⟨H,hc,defH⟩ := h.coord_l k left
    exact defH.unique_l Z.1 v ▸ hc
  apply t.ops.induction_l (fun _ G => M.mem G C) ?_ ?_ nf
  · obtainₛ Q,_rel,read := ⟪i,G ∈ Y | rd_entry0_sat_l(i,G,P) ∧ G ∈ C⟫ using (kp_pair_l k)
    refine ⟨Q,fun i G => (read i G).trans ⟨fun v => v.2.2,fun v => ?_⟩⟩
    obtain ⟨iw,gy,_⟩ := t.ops.bound_l v.1
    exact ⟨(ja_step_spec_l K t.step).2.1 _ (b.trans ω t.index i iw),gy,v⟩
  intro Q read i G _ rule
  have prev {j A} (ja : Rd_entry_d j A Q) : M.mem A C ∧ Fn0_d W W A := by
    obtain ⟨a,ac⟩ := (read j A).mp ja
    exact ⟨ac,t.bound_l Z a⟩
  rcases rule with rfl | id | left | right | ⟨A,_,a,op⟩ | ⟨j,_,less⟩
  · exact t.local_eval_l Z h vc
  · obtain_dep ⟨H,hc,defH⟩ := h.id_graph_l k
    have eq := defH.1.ext_l Z.1 id.1 fun x xw => ⟨x,defH.2 x xw,id.2 x xw⟩
    exact eq ▸ hc
  · exact coord left
  · exact coord right
  · obtain ⟨ac,fn⟩ := prev a
    have ae := h.graph_l k ac fn
    rcases op with q | r | ⟨B,_,bb,op⟩
    · obtain_dep ⟨H,hc,v⟩ := h.quant_graph_l k cl.2 t.tall dc ae
      exact v.1.answer_eq_l Z.1 q.1 (D := fun x z => z = x ∧ Ra_quant_d d U W A x) v.2 q.2 ▸ hc
    · obtain_dep ⟨H,hc,v⟩ := h.return_graph_l k cl.2 t.tall dc ae t.meet fn
      exact v.1.answer_eq_l Z.1 r.1 (D := Ra_return_d d U W A) v.2 r.2 ▸ hc
    · obtain ⟨bc,gn⟩ := prev bb
      rcases op with zip | comp
      · obtain_dep ⟨H,hc,v⟩ := h.zip_l k ac bc fn gn
        exact v.unique_l k fn gn zip ▸ hc
      · obtain_dep ⟨H,hc,v⟩ := h.comp_l k ac bc fn gn
        exact cp0_unique_l Z.1 fn gn v comp ▸ hc
  · rcases less with old | ⟨A,_,a,min⟩
    · exact (prev old).1
    obtain ⟨ac,fn⟩ := prev a
    obtain_dep ⟨H,hc,v⟩ := h.min_graph_l k (t.local_order_l Z h vc) (t.well_l Z) (h.graph_l k ac fn)
    exact v.1.answer_eq_l Z.1 min.1 (D := Ra_win_d W t.L A) v.2 min.2 ▸ hc

end YesMetaZFC.SetTheory.InnerModel
