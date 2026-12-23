import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradePacking

/-! # 两份纯理论输入的共同扩张
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c f i x y a b A V n t h H D q p u v α E Q : M.Domain}
variable {s T σ κ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 一对输入界可以同时置于一个更早的 Jensen 层。以该层的真实高度
作为共同理论界，层内编号无需再扩大这个界。 -/
theoremₛ Rg_level_d.container_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (layer : Rg_level_d k ω c X θ n D σ) (as' : M.mem a σ) (bs : M.mem b σ) :
    ∃ T κ h, M.mem T X ∧ Rd_closed_d T ∧ M.MemberSubset ω T ∧
      M.mem κ σ ∧ M.mem κ X ∧ M.mem h X ∧ M.IsSetInjectionFromTo I h T κ ∧
      M.mem a κ ∧ M.mem b κ ∧ M.MemberSubset a T ∧ M.MemberSubset b T := by
  haveₛ⟨_,_,V,lim,lv,ht,sub⟩ := layer.initial
  have os := layer.theory.unfold_l.2.1.ordinal_l ot
  have cv := (ja_value_closed_l K lim.1 lv).1
  haveₛ⟨p,pv,pair⟩ := cv.pair_l k ((ht a).mp as').1 ((ht b).mp bs).1
  haveₛ⟨i,iv,T,lt,pt⟩ := (ja_limit_l K lim lv p).mp pv
  have oi := lim.1.mem iv
  have tv := ja_value_mem_l K iv lt lv
  have tr := ja_value_trans_l K lt
  obtain ⟨at',bt⟩ := pair.mem_l M tr pt
  haveₛ⟨κ,kv,height⟩ := ja_ordinal_part_l Z lim.1 lv tv
  have height : Ra_height_d κ T := height
  have lk := height.nonempty_limit_l Z oi lt at'
  haveₛ⟨h,hv,inj⟩ := ja_level_number_l Z hw oi lt lk height lim.1 lv tv
  exact ⟨T,κ,h,sub _ tv,(ja_value_closed_l K oi lt).1,ja_nat_subset_l Z hw lt at',
    (ht _).mpr ⟨kv,lk.1⟩,sub _ kv,sub _ hv,inj,(height a).mpr ⟨at',os.mem as'⟩,
    (height b).mpr ⟨bt,os.mem bs⟩,tr _ at',tr _ bt⟩

/-- 两份合法的理论输入可由一份合法输入同时解出。合并时只对低层条目
作编号，所查的高参数仅用作标签，不要求它们有低编号。 -/
theoremₛ Rg_level_d.join_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ) (tx : M.MemberSubset θ X)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (layer : Rg_level_d k ω c X θ n D σ)
    (plot : Rth_plot_d k ω c X θ n H) (read : Rth_reader_d X θ D H v)
    (left : Rg_input_d X D σ x) (right : Rg_input_d X D σ y) :
    ∃ u, Rg_input_d X D σ u ∧ Rg_part_d ω X v u x ∧ Rg_part_d ω X v u y := by
  obtain ⟨a,as',p,px,t,tX,hit,key⟩ := left
  obtain ⟨b,bs,q,qx,s,sx,hit',key'⟩ := right
  have lev := layer.theory
  have incl : M.MemberSubset σ X := fun _ h => tx _ (lev.unfold_l.2.1.sub_l ot _ h)
  haveₛ⟨T,κ,h,tx',ct,wt,ks,kx,hx,inj,ak,bk,at',bt⟩ := layer.container_l Z hw ot as' bs
  have ax := incl _ as'
  have bx := incl _ bs
  haveₛ⟨E,f,ex,fx,code,all,all'⟩ := rg_pack_l Z oa lx tx' ct kx hx inj ax px bx qx
  haveₛ⟨Q,qX,line⟩ := lev.unfold_l.2.1.2 _ ks _ fx
  haveₛ⟨u,tag⟩ := pc_triple_exists_l k κ f Q
  have tr := ja_value_trans_l K lx
  have tab := ((lev.entry_l Z hw ot).mp hit).2.2.2
  have tab' := ((lev.entry_l Z hw ot).mp hit').2.2.2
  exact ⟨u,⟨κ,ks,f,fx,Q,qX,line,tag⟩,
    ⟨κ,kx,f,fx,Q,qX,a,ax,p,px,t,tX,T,tx',E,ex,tag,key,
      rg_fragment_l Z hw ot tr plot read lev ks fx line ex ak ct wt at' code all tab⟩,
    ⟨κ,kx,f,fx,Q,qX,b,bx,q,qx,s,sx,T,tx',E,ex,tag,key',
      rg_fragment_l Z hw ot tr plot read lev ks fx line ex bk ct wt bt code all' tab'⟩⟩

end YesMetaZFC.SetTheory.InnerModel
