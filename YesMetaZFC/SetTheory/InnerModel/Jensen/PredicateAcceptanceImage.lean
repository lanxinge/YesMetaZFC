import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptanceHistory
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCardinal

/-! # 可接受性沿共尾有界嵌入保持

先在可见的整层上同时搬运谓词迹、历史和可接受性检查表。
源为极限层时，每一个目标初段都严格低于这样的整层像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_no_drop_d / ra_no_drop_m (a W) in M using e :=
  ⟪∀ i ∈ a, ∀ f ∈ W, ¬ Co_inj0_d(a,i,f)⟫

theoremₛ ra_no_drop_delta_l {n} (a W : Term n) : (ra_no_drop_m a W).IsDelta0 :=
  .forallMem _ (.forallMem _ (.neg (co_inj0_delta_l ..)))

variable (emb : Ra_delta_map_d k X Y j)
include emb

/-- 传递初段的整份历史沿有界嵌入搬运，两侧只截取各自的谓词迹。 -/
theoremₛ Ra_delta_map_d.history_l (fin : Ra_fin_map_d k X A Y B j)
    (tx : M.TransitiveSet X) (cl : Ra_closed_d A X) (or' : M.IsOrdinal r)
    (lu : Ja_value_d A r U) (rt : Rd_entry_d r t j) (uv : Rd_entry_d U V j) :
    ∃ H G, Ra_history_d A r U H ∧ Ra_history_d B t V G ∧ Rd_entry_d H G j ∧
      (Ra_acceptable_d k A r ↔ Ra_acceptable_d k B t) := by
  have ux := emb.inject.1.input_mem_of_pairMember uv
  obtain_dep ⟨H,hx,hist⟩ := ra_history_local_l Z or' lu ux tx cl
  obtain_dep ⟨P,cut⟩ := ra_cut_exists_l k A U
  obtain_dep ⟨Q,_,pq⟩ := emb.inject.1.2.2 P (cl.2 U ux P cut)
  obtain_dep ⟨G,_,hg⟩ := emb.inject.1.2.2 H hx
  have cut' := fin.cut uv pq cut
  have src := ra_history_congr_l Z hist (B := P)
    (fun x xu => ⟨cut.2 x xu,fun xp => (cut.1 x xp).2⟩)
  have dst : Ra_history_d Q t V G := by
    transferₛ from src via emb.delta using [pq,rt,uv,hg,k,ra_history_delta_l] reading ra_history_sat_l
  have dst' := ra_history_congr_l Z dst (B := B)
    (fun y yv => ⟨fun yq => (cut'.1 y yq).2,cut'.2 y yv⟩)
  refine ⟨H,G,hist,dst',hg,?_⟩
  rw [hist.acceptable_iff_l Z,dst'.acceptable_iff_l Z]
  transferₛ via emb.delta using [rt,uv,hg,k,ra_accept_table_delta_l] reading ra_accept_table_sat_l

/-- 低层即使含有未落在逐点像中的层号，整张表仍逐项给出可接受性。 -/
theoremₛ Ra_delta_map_d.initial_acceptable_l (fin : Ra_fin_map_d k X A Y B j)
    (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (acc : Ra_acceptable_d k A a)
    (or' : M.IsOrdinal r) (lu : Ja_value_d A r U) (rt : Rd_entry_d r t j) (uv : Rd_entry_d U V j) :
    M.IsOrdinal t ∧ Ja_value_d B t V ∧ Ra_acceptable_d k B t := by
  have ra := ra_level_lt_l K oa or' lx lu (emb.inject.1.input_mem_of_pairMember uv)
  obtain_dep ⟨_,_,_,dst,_,ok⟩ := fillₛ emb.history_l via [ja_value_trans_l K lx, ja_value_closed_l K oa lx]
  exact ⟨dst.1,(ra_history_sound_l Z dst).1,ok.mp fun i ir => acc i (oa.transitive r ra i ir)⟩

/-- 不需预设目标层是极限层。给定的每个目标初段都落入更高的一份可接受像。 -/
theoremₛ Ra_delta_map_d.acceptable_l (fin : Ra_fin_map_d k X A Y B j)
    (co : Ra_cofinal_d Y j) (lim : M.IsLimitOrdinal a) (lx : Ja_value_d A a X)
    (ob : M.IsOrdinal b) (ly : Ja_value_d B b Y) (acc : Ra_acceptable_d k A a) :
    Ra_acceptable_d k B b := by
  intro i ib W D lw step
  obtain_dep ⟨x,y,xy,wy⟩ := co W (ja_value_mem_l K ib lw ly)
  obtain_dep ⟨r,ra,U,lu,xu⟩ := (ja_limit_l K lim lx x).mp (emb.inject.1.input_mem_of_pairMember xy)
  obtain_dep ⟨t,_,rt⟩ := emb.inject.1.2.2 r (ja_value_ordinals_l K lim.1 lx r ra)
  obtain_dep ⟨V,_,uv⟩ := emb.inject.1.2.2 U (ja_value_mem_l K ra lu lx)
  obtain ⟨ot,lv,av⟩ := emb.initial_acceptable_l Z fin lim.1 lx acc (lim.1.mem ra) lu rt uv
  have wv := ja_value_trans_l K lv y ((fin.member xy uv).mp xu) W wy
  exact av i (ra_level_lt_l K ot (ob.mem ib) lv lw wv) W D lw step

/-- 目标若含降阶单射，把它放入一个像界即可在源中见证同样的坍缩。 -/
theoremₛ Ra_delta_map_d.card_l (tx : M.TransitiveSet X) (co : Ra_cofinal_d Y j)
    (ab : Rd_entry_d a b j) (card : Ra_card_d a X) : Ra_card_d b Y := by
  have oa := card.2.1
  have ob : M.IsOrdinal b := by
    transferₛ from oa via emb.delta using [ab,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  refine ⟨emb.inject.1.output_mem_of_pairMember ab,ob,?_⟩
  rintro i ib ⟨f,fy,inj⟩
  obtain_dep ⟨U,V,uv,fv⟩ := co f fy
  have ux := emb.inject.1.input_mem_of_pairMember uv
  have no : Ra_no_drop_d a U := fun t ta g gu hg => card.2.2 t ta ⟨g,tx _ ux _ gu,hg⟩
  have no' : Ra_no_drop_d b V := by
    transferₛ from no via emb.delta using [ab,uv,ra_no_drop_delta_l] reading ra_no_drop_sat_l
  exact no' i ib f fv inj

end YesMetaZFC.SetTheory.InnerModel
