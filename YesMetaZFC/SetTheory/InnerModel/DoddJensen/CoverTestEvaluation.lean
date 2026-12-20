import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestExecution

/-! # 高阶商中测试和统一求值的逐点读法 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {R η L a X N r Ξ c E d A Q : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {t : Dj_collapse_m k R η L a X N r Ξ} {src : Spred_d I c X R E} {dst : Spred_d I d t.U A Q}
  (law : Dj_pred_los_d t src dst) {s : Dj_site_m t}
local_alias "Src" => smdl_structure_l I (R := E) src.1.2.1
local_alias "Dst" => smdl_structure_l I (R := Q) dst.1.2.1
variable {G H S T : M.Domain}

def Dj_positive_d {l : M.Models KP} (t : Dj_collapse_m l R η L a X N r Ξ) (H T : M.Domain) : Prop :=
  ∀ ⦃s : Dj_site_m t⦄ (p x : Dj_val_m s),
    p.two_d x (fun b v => Ra_pos_d X H b v ↔ Ra_pos_d t.U T p.val x.val)

theoremₛ Dj_collapse_m.base_l (t : Dj_collapse_m k R η L a X N r Ξ) : Ra_base_d X := by
  obtain_dep ⟨v,ve⟩ := t.family.limit.2.1
  exact ja_base_l K t.family.ordinal t.family.level ⟨v,t.family.inside _ ve⟩

include law in
theoremₛ Dj_pred_los_d.target_l : Ra_base_d t.U :=
  ⟨t.iso.transitive,(law.closed_l Z).1,dst.1.2.1⟩

namespace Dj_tracks_d
variable (tr : Dj_tracks_d η X Ξ r t.F t.B G S)
  (call : Dj_callable_d t G) (fn : M.IsSetFunctionFromTo I G X X)
  (sn : M.IsSetFunctionFromTo I S t.U t.U)
  (fromGraph : Ra_tm_graph_d k X G H) (toGraph : Ra_tm_graph_d k t.U S T)
include law tr call fn sn fromGraph toGraph

/-- 对代表参数同时保持测试的两个方向，项码和输入都可随坐标变化。 -/
theoremₛ pos_l : Dj_positive_d t H T := by
  intro s p x
  obtain_dep ⟨y,eval,rows⟩ := tr.run_l Z law call p x
  have ok := s.win.inter_l Z (s.win.principal_l Z s.coord) (s.win.inter_l Z rows (y.nonempty_l Z))
  refine ok.mono_l ?_
  rintro i ⟨iv,run,hit⟩ b v ib iv'
  obtain_dep ⟨w,_,iw⟩ := y.row_l iv
  exact (fromGraph.pos_l Z (t.base_l Z) fn (run b v w ib iv' iw)).trans
    ((hit w iw).trans (toGraph.pos_l Z (law.target_l Z) sn eval).symm)

/-- 即使目标输入不是序对，统一求值的返回约定也逐点保持。 -/
theoremₛ evaluator_l : Dj_tracks_d η X Ξ r t.F t.B H T := by
  apply dj_tracks_l Z t
  intro s q y hit
  have whole := s.win.inter_l Z (s.win.principal_l Z s.coord) hit
  by_cases good : ∃ a b, KPair_d M q.val a b
  · obtain_dep ⟨a,b,ab⟩ := good
    obtain_dep ⟨p,x,pa,xb⟩ := q.unpack_l Z law ab
    subst a b
    obtain_dep ⟨z,eval,rows⟩ := tr.run_l Z law call p x
    have compare := s.win.inter_l Z (q.pair_l Z p x) (z.eq_l Z y)
    obtain_dep ⟨i,⟨iv,call⟩,run,pair,eq⟩ := s.win.realize_l Z whole (s.win.inter_l Z rows compare)
    obtain_dep ⟨c,_,ic⟩ := q.row_l iv
    obtain_dep ⟨d,_,id'⟩ := p.row_l iv
    obtain_dep ⟨u,_,iu⟩ := x.row_l iv
    obtain_dep ⟨v,_,iv'⟩ := z.row_l iv
    obtain_dep ⟨w,_,iw⟩ := y.row_l iv
    have cv := fromGraph.entry_l Z (t.base_l Z) fn ((pair _ _ _ ic id' iu).mpr ab) (run _ _ _ id' iu iv')
    have same := (eq _ _ iv' iw).mp (fromGraph.1.1.2 c v w cv (call c w ic iw))
    exact same ▸ toGraph.entry_l Z (law.target_l Z) sn ab eval
  · obtain_dep ⟨i,⟨iv,call⟩,pair,eq⟩ := s.win.realize_l Z whole (s.win.inter_l Z (q.is_pair_l Z) (q.eq_l Z y))
    obtain_dep ⟨c,_,ic⟩ := q.row_l iv
    obtain_dep ⟨w,_,iw⟩ := y.row_l iv
    have same : q.val = y.val := by
      apply (eq c w ic iw).mp
      rcases fromGraph.2 c w (call c w ic iw) with ⟨a,_,b,_,a',_⟩ | no
      · exact (good ((pair c ic).mp ⟨a,b,a'⟩)).elim
      · exact no.2
    obtain_dep ⟨v,_,qv⟩ := toGraph.1.2.2 q.val q.inside_l
    rcases toGraph.2 _ _ qv with ⟨a,_,b,_,ab,_⟩ | no
    · exact (good ⟨a,b,ab⟩).elim
    · exact (no.2.symm.trans same) ▸ qv

end Dj_tracks_d
end YesMetaZFC.SetTheory.InnerModel
