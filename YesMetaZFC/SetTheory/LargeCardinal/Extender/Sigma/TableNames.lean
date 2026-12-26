import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTables
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLast
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Master

/-! # 各正次数的变参数理论零次代表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d P i x y a b r δ A V n t h H D : M.Domain}
variable {F q p u β m E B J L Q U G b' ρ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable {kind : Ru_kind M}
variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
variable (top : Ru_top_d k ω c X θ d n E ρ kind)
include Z top

/-- 投射层含有临界点的全部有限幂。 -/
theoremₛ _root_.YesMetaZFC.SetTheory.InnerModel.Ru_top_d.initial_l (hw : M.IsOmega ω) :
    ∃ A β V, M.IsLimitOrdinal β ∧ InnerModel.Ja_value_d A β V ∧ Ra_height_d ρ V ∧
      M.MemberSubset V X ∧ Eg_source_d ω d V := by
  haveₛ⟨A,β,V,lim,lv,ht,vx⟩ := top.layer.initial
  exact ⟨A,β,V,lim,lv,ht,vx,ja_generated_source_l Z hw lim.1 lv ((ht d).mp top.low).1⟩

include uq
/-- 变参数理论表在投射以下有界时，其名字使用一张属于源层的实际函数。
该名字既能用于本次商，也能用于零次商。 -/
theoremₛ Eu_quot_d.table_name_l (ds : M.mem δ ρ)
    (np : Eg_word_d ω P d L X p) (nq : Eg_word_d ω P d L X q) :
    ∃ r, Eg_word_d ω X d L X r ∧ ∀ e, Fn0_d L d e → ∀ i y t,
      Ew_value_d d L p e i → Ew_value_d d L q e y → Ew_value_d d L r e t →
        (M.mem i δ ∨ i = δ) → Rth_at_d E i y t := by
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨_,_,V,lb,lv,ht,vx,small⟩ := top.initial_l Z hw
  haveₛ⟨x,xx⟩ := uq.source.model.1.2.1
  have ot := (top.height.nonempty_limit_l Z oa lx xx).1
  let ps : Fin 2 → M.Domain := Fin.cases p (fun _ => q)
  have nodes : ∀ i, Eg_word_d ω P d L X (ps i) := by rowₛ
  haveₛ⟨m,b',_,_,mw,key,_⟩ := id np
  haveₛ⟨n,a,D,nw,inj,_,_,sp,_,fs,rep⟩ := uq.source.common_l Z nodes mw key
  haveₛ⟨E,ev,sq⟩ := small.space n nw
  have dv : M.mem D V := Z.1.eq_of_same_members E D (fun t => (sq t).trans (sp t).symm) ▸ ev
  haveₛ⟨h,hx,fh,tab⟩ := top.prior.table_family_l Z hw oa lx uq.source.model uq.source.amenable ot top.layer.theory
    lb lv ht vx dv ds ((uq.source.pool _).mp (rep 0).1) ((uq.source.pool _).mp (rep 1).1)
    ((rep 0).2.1.at_l Z.1 sp) ((rep 1).2.1.at_l Z.1 sp)
  haveₛ⟨r,tag⟩ := pc_triple_exists_l k n a h
  refine ⟨r,⟨n,a,h,tag,nw,inj,hx,D,sp,fh⟩,fun e fe i y t pi qy rt => ?_⟩
  haveₛ⟨u,cu,ut⟩ := (Ew_value_d.read_l tag).mp rt
  exact tab _ _ _ _ (((rep 0).read_l Z np fe cu).mp pi) (((rep 1).read_l Z nq fe cu).mp qy) ut

end YesMetaZFC.SetTheory.LargeCardinal
