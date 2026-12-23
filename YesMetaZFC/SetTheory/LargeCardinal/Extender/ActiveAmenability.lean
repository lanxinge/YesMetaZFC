import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveWindow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentOccurrence

/-! # 原始活动谓词的可顺从性

包含待截集合的早期层 W 界住了记录的全部坐标。片段出现高度的
共尾性给出一个低测试池 U，使所有在 W 中有见证的记录都只查 U。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}


theoremₛ Eg_active_d.amenable_l (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X) (ht : Ra_height_d β X)
    (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d B α Y) (same : Ra_agree_d χ X Y)
    (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (bb : M.mem b β) (agree : Ra_agree_d d V X)
    (cv : M.mem C V) (dc : M.MemberSubset d C) (ce : Rd_entry_d C E j) (xe : M.MemberSubset X E)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d') (cd : M.MemberSubset χ d')
    (cb : M.mem χ β) (bound : Eg_bound_d ω X j d β χ)
    (span : Eg_hull_d ω X j d β Y) (trace : Eg_trace_d ω d β X j F)
    (act : Eg_active_d ω A X d b χ β F H) : Ra_closed_d H X := by
  have ob := lim.1
  have wx := ((ht ω).mp (KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z emb)) ob.transitive ((ht d).mpr ⟨crit.source,crit.ordinal⟩))).1
  have cl := ob.transitive χ cb
  refine ⟨(ja_value_closed_l K ob lx).1,?_⟩
  intro D dx Q cut
  haveₛ⟨δ,W,db,wX,⟨s,os,lw,hW⟩,dw,_⟩ := ja_layer_pair_l Z lim lx ht dx same.index
  have sb := ra_level_lt_l K ob os lx lw wX
  haveₛ⟨i,U,ib,lu,out⟩ := span.occurrence_l Z hw lim lx lb lv (ja_value_mem_l K bb lv lx)
    agree cv dc ce xe wx same.index same.small emb crit (ja_value_trans_l K ly) cd cl ob bound trace wX
  have uv := ja_value_mem_l K ib lu lv
  haveₛ⟨R,rx,left⟩ := trace.piece_l Z emb crit hw lim lx oy ly same same.index cl agree.sub agree.small uv
  haveₛ⟨S,sx,right⟩ := trace.piece_l Z emb crit hw lim lx oy ly same ((ht δ).mp db).1
    (ob.transitive δ db) agree.sub agree.small uv
  exact act.window_l Z ob lx wx crit.source (.inl bb) db sb lw hW (lb.1.mem ib) lu
    (agree.sub _ uv) (.inr out) rx left sx right dw cut

/-- 测试层达到整层高度时，窗口本身就是允许的测试池。
在窗口内只需比较它的真实序数高度，不用把整层高度作为层内参数。 -/
theoremₛ Eg_active_d.full_amenable_l (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X) (ht : Ra_height_d β X)
    (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d B α Y) (same : Ra_agree_d χ X Y)
    (small : Ra_enumerable_d d X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (cb : M.mem χ β) (trace : Eg_trace_d ω d β X j F)
    (act : Eg_active_d ω A X d β χ β F H) : Ra_closed_d H X := by
  have ob := lim.1
  have wx := ((ht ω).mp (KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z emb)) ob.transitive ((ht d).mpr ⟨crit.source,crit.ordinal⟩))).1
  have sub : M.MemberSubset X X := fun _ h => h
  refine ⟨(ja_value_closed_l K ob lx).1,?_⟩
  intro D dx Q cut
  haveₛ⟨δ,W,db,wX,⟨s,os,lw,hW⟩,dw,_⟩ := ja_layer_pair_l Z lim lx ht dx same.index
  have sb := ra_level_lt_l K ob os lx lw wX
  haveₛ⟨R,rx,left⟩ := trace.piece_l Z emb crit hw lim lx oy ly same same.index
    (ob.transitive _ cb) sub small wX
  haveₛ⟨S,sx,right⟩ := trace.piece_l Z emb crit hw lim lx oy ly same ((ht δ).mp db).1
    (ob.transitive _ db) sub small wX
  exact act.window_l Z ob lx wx crit.source (.inr rfl) db sb lw hW os lw wX
    (.inl rfl) rx left sx right dw cut

end YesMetaZFC.SetTheory.LargeCardinal
