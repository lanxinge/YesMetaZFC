import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.FirstSeparation

/-! # 由理论表的保持确定投射的像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i x y a b r A n z h H D F q : M.Domain}
variable {p β m E B J L Q T U W G ρ σ τ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 作用所查的一行及此前每一行都给出实际投射层。 -/
theoremₛ Eu_action_d.lower_layer_l (lev : Rth_level_d k ω c X θ n A ρ)
    (nm : M.MemberSubset n m) : Rg_level_d k ω c X θ n A ρ := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨ht,stage⟩ := uq.source.ready
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨x,xx⟩ := uq.source.model.1.2.1
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  have on' := hw.members_areOrdinals k n lev.unfold_l.1
  have om := hw.members_areOrdinals k m stage.layer.theory.unfold_l.1
  rcases KP.ordinal_trichotomy_l k on' om with eq | lt | gt
  · subst n
    obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw ot stage.layer.theory
    exact stage.layer
  · exact lev.layer_l Z hw oa lx ht uq.source.model uq.source.amenable old
      (fun i h => stage.previous _ (nm i h)) (stage.previous _ lt _ _ lev)
  exact (KP.mem_irrefl_d k m (nm _ gt)).elim

/-- 从实际初段读出极限性，故不必另外假定各级投射是基数。 -/
theoremₛ Eu_action_d.lower_limit_l (lev : Rth_level_d k ω c X θ n A ρ)
    (nm : M.MemberSubset n m) : M.IsLimitOrdinal ρ ∧ M.mem ω ρ := by
  have layer := act.lower_layer_l Z lev nm
  haveₛ⟨_,_,_,lim,lv,hv,_⟩ := layer.initial
  exact ⟨hv.nonempty_limit_l Z lim.1 lv ((hv _).mp layer.wide).1,layer.wide⟩

/-- 逐点整表的正确性决定本行投射。低于像的各界都有全部表。
界等于对象像时，缺表由首处分歧传递。等于高度时，已没有更高的候选值。 -/
theoremₛ Eu_action_d.projection_image_l (ht : Ra_height_d β Y)
    (lev : Rth_level_d k ω c X θ n A ρ) (nm : M.MemberSubset n m)
    (dst : Rth_level_d k ω b Y β n E τ) (keep : Eu_preserve_d ω d L F J A θ E) :
    Eu_image_d ω X Y d L F J j ρ τ := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨⟨_,_,⟨_,oa,lx⟩,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  haveₛ⟨x,xx⟩ := uq.source.model.1.2.1
  haveₛ⟨y,yy⟩ := uq.target.1.2.1
  have ot := (uq.source.ready.1.nonempty_limit_l Z oa lx xx).1
  have oh := (ht.nonempty_limit_l Z ob ly yy).1
  haveₛ⟨lim,wr⟩ := act.lower_limit_l Z lev nm
  have sub := lev.unfold_l.2.1.sub_l ot
  have sx : M.MemberSubset ρ X := fun _ h => ((uq.source.ready.1 _).mp (sub _ h)).1
  haveₛ⟨ν,img⟩ := act.ordinal_image_l Z lim.1 sx
  have cut := keep.restrict_l sub
  have proj : Rth_project_d β Y E ν := by
    constructor
    · rcases img.value with rv | ⟨_,height⟩
      · have fn := act.elementary.inject.1
        have rx := fn.input_mem_of_pairMember rv
        have rt := (uq.source.ready.1 _).mpr ⟨rx,lim.1⟩
        refine .inr ⟨(ht _).mpr ⟨fn.output_mem_of_pairMember rv,img.ordinal⟩,fun full => ?_⟩
        haveₛ⟨p,px,T,hi,miss⟩ := lev.missing_l Z hw ot rt
        haveₛ⟨q,qy,pq⟩ := fn.2.2 _ px
        haveₛ⟨W,wy,hit⟩ := full _ qy
        exact act.missing_l Z oh lev nm dst cut img lim (sx _ wr) rx pq hi miss
          ((dst.entry_l Z hw oh).mp hit).2.2.2 wy
      exact .inl (Z.1.eq_of_same_members ν β fun i => (height i).trans (ht i).symm)
    intro a av z zy
    haveₛ⟨p,_,pa⟩ := uq.collapse.onto _ (img.sub _ av)
    haveₛ⟨q,_,qz⟩ := uq.collapse.onto _ zy
    haveₛ⟨r,T,rt,hit,_⟩ := uq.query_l Z lev nm img cut av pa qz
    exact ⟨T,(uq.collapse.function.bound_l rt).2,hit⟩
  exact proj.unique_l k oh dst.unfold_l.2.1 ▸ img

end YesMetaZFC.SetTheory.LargeCardinal
