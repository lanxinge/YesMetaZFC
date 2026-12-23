import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonRows

/-! # 反射表与共同赋值都在同一个载体内
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S d f g P i x y a δ A V n t H D F p : M.Domain}
variable {α β μ E B C J Q T U W G O K : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d P β X) (acc : Ra_acceptable_d k P β)
include root lim lx acc
variable (ord : M.IsOrdinal δ) (cof : Itv_unbounded_d ω T O G R δ)
    (common : Itv_common_d ω T O G R δ C)
include cof common
variable (sv : Itv_stable_d ω T O G R δ d V) (sw : Itv_stable_d ω T O G R δ μ W)
include sw

/-- 在更高的稳定站中，输入、输出都是其基数层上的有限列集。
这层对有序对封闭，整张表因而是它的一个子集。 -/
theoremₛ Itv_stable_d.table_l (dm : M.mem d μ)
    (table : Ek_table_d ω d μ V W E) (ew : M.mem E W) : M.mem E C := by
  haveₛ⟨U,J,K,S,cut⟩ := sw.window_l CM tree models root lim lx acc cof common
  haveₛ⟨_,_,src⟩ := sw.source_l CM tree models
  haveₛ⟨A,a,oa,lw,aw⟩ := sw.2.1.level_l CM tree models root lim lx acc
  have card := sw.2.2.2.1
  have eu := table.transport_l Z tree.omega oa lw aw sw.2.2.1 card dm src cut.source cut.same.subset_l ew
  apply cut.small _ eu
  intro p pe
  haveₛ⟨D,F,ds,fs,fn⟩ := table
  haveₛ⟨x,xd,y,yf,key⟩ := fn.1 p pe
  haveₛ⟨xu,yu⟩ := rd_entry_transitive_l cut.source.transitive eu
    (show Rd_entry_d x y E from ⟨p,key,pe⟩)
  have space := cut.source.finite_l k
  have xj := cut.power x xu (by
    intro t tx
    haveₛ⟨n,nw,ft⟩ := ((ds _).mp xd).2 _ tx
    exact (space _).mpr ⟨n,nw,fn0_function_l k (ft.mono_target_l (card.2.1.transitive _ dm))⟩)
  have yj := cut.power y yu (((Ek_test_d.word_l k space).mp ((fs _).mp yf)).2)
  exact cut.closed .opair x y x xj yj xj p (rd_opair_value_l Z.1 key)

include ord sv

/-- 共同载体中给出的测试列和位置串先送回 V。对像列的任一共同赋值，
在 W 中读回它，再在 V 中得到一份指派。这两条赋值都属于共同载体。 -/
theoremₛ Ek_countable_d.common_l (cc : Ek_countable_d ω d μ V W E) :
    Ek_countable_d ω d μ C C E := by
  intro B H bc hc
  have bv := (sv.list_l CM tree models root lim lx acc ord cof common).mpr bc
  have hv := (sv.positions_l CM tree models root lim lx acc ord cof common).mpr hc
  haveₛ⟨_,D,dw,send,back⟩ := cc _ _ bv hv
  refine ⟨hc,D,(sw.list_l CM tree models root lim lx acc ord cof common).mp dw,send,?_⟩
  intro f fc sol
  have fw := (sw.line_l CM tree models root lim lx acc ord cof common sol.1).mpr fc
  haveₛ⟨g,gv,eval⟩ := back f fw sol
  exact ⟨g,(sv.line_l CM tree models root lim lx acc ord cof common eval.1).mp gv,eval⟩

/-- 原表本身在共同载体内满足全部反射条件，参数 A 可以仍在载体之外。 -/
theoremₛ Ek_reflect_d.common_l (reflect : Ek_reflect_d ω A d μ V W E) (ew : M.mem E W) :
    M.mem E C ∧ Ek_reflect_d ω A d μ C C E := by
  haveₛ⟨dm,om,t,typed,bool,sub,p,l,e,const,section',rel,cc⟩ := reflect
  have ec := sw.table_l CM tree models root lim lx acc cof common dm t ew
  refine ⟨ec,dm,om,?_,typed,bool,sub,p,l,e,const,section',rel,
    cc.common_l CM tree models root lim lx acc ord cof common sv sw⟩
  haveₛ⟨D,F,ds,fs,fn⟩ := t
  exact ⟨D,F,fun _ => (ds _).trans (sv.tests_l CM tree models root lim lx acc ord cof common),
    fun _ => (fs _).trans (sw.tests_l CM tree models root lim lx acc ord cof common),fn⟩

end YesMetaZFC.SetTheory.LargeCardinal
