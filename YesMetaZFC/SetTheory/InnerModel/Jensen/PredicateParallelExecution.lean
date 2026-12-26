import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelInternalGraph

/-! # 从内部程序核验移位函数图
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f f' g i a r A n z h F q p u v : M.Domain}
variable {w B B' s W W' A' K C l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 内部接受的任一程序都给出两边的同一个外部定义。
程序长度可为模型内部自然数，无需从外部递归拆解其指令。 -/
theoremₛ Rji_graph_d.external_l (hw : M.IsOmega ω)
    (lx : Ra_level_d A' X) (ly : Ra_level_d B' Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S) (cx : Ra_closed_d A X) (cy : Ra_closed_d B Y)
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    (left : Rj_args_d X g W) (right : Rj_args_d Y h W')
    (graph : Rji_graph_d k ω c X W e Y W' j C f f') :
    Rj_graph_d sx sy j g h C f f' := by
  haveₛ⟨a,n,F,r,i,iw,s,p,q,code,ss,pq,src,dst⟩ := graph
  obtain ⟨_,oa,ax⟩ := lx
  obtain ⟨_,ob,by'⟩ := ly
  have sm := lang.map.inject.1.input_mem_of_pairMember ss
  have sn := lang.map.inject.1.output_mem_of_pairMember ss
  have aa := lang.map.fixed_program_l Z hw lang.tx lang.cx sm code.1
  have ii := lang.map.natural_l Z hw lang.tx iw (lang.cx.naturals_l Z hw sm _ iw)
  have first := (rj_parallel_eval_l Z sx sy lang.tx lang.ty).bind_l aa
  have second := first.put_l Z lang.tx lang.ty lang.cx lang.map ii
  have third := second.put_l Z lang.tx lang.ty lang.cx lang.map ss
  have full := third.put_l Z lang.tx lang.ty lang.cx lang.map pq
  have test : Rj_open_d sx sy j (l := 3)
      (fun v => Rj_cell_d k ω c X a i s p (v 0) (v 1) (v 2))
      (fun v => Rj_cell_d k ω e Y a i s q (v 0) (v 1) (v 2)) := by
    refine full.congr_l (fun v inside => ?_) (fun v inside => ?_)
    · exact exists_congr fun z => and_congr_right fun _ => exists_congr fun u => and_congr_right fun ux =>
        and_congr_right fun _ => rs_run_iff_l Z sx hw oa ax cx (inside 1) ux code iw sm
    exact exists_congr fun z => and_congr_right fun _ => exists_congr fun u => and_congr_right fun uy =>
      and_congr_right fun _ => rs_run_iff_l Z sy hw ob by' cy (inside 1) uy code iw sn
  refine ⟨Rj_answer_d k ω e Y W' a i s q,⟨_,_,test,fun v inside => ?_,fun v _ => ?_⟩,dst⟩
  · exact (src _ (inside 0) _ (inside 1)).trans (exists_congr fun w => and_congr (left w) Iff.rfl)
  exact exists_congr fun w => and_congr (right w) Iff.rfl

end YesMetaZFC.SetTheory.InnerModel
