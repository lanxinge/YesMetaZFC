import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemCertificate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemHullImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal

/-! # 含共尾像的 rud 闭集对规范 Skolem 函数封闭 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R j γ P i x a b r A V t h H F p : M.Domain}
variable {u α β B J L Q s T v q y n : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z
variable (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d B γ Y L) (model : Spred_d I c Y B R)
    (map : Ra_delta_map_d k X Y j) (fin : Ra_fin_map_d k X A Y B j) (co : Ra_cofinal_d Y j)
    (sub : M.MemberSubset H Y) (cl : Rd_closed_d H) (im : ∀ x y, Rd_entry_d x y j → M.mem y H)
include oa lx ob ly og ord model map fin co sub cl im

/-- 任一包含共尾像的 rud 闭集都保留目标的规范选值。四个参数可以
只在闭集内。用旧像盖住完整的见证与全部证书，随后在有界图上求值。 -/
theoremₛ Ra_fin_map_d.closed_value_l
    (uh : M.mem u H) (ah : M.mem a H) (ih : M.mem i H) (sh : M.mem s H)
    (xy : M.mem x Y) (val : Ra_sw_val_d k B Y L u a i s x) : M.mem x H := by
  haveₛ⟨v,hv,cert⟩ := (ra_sw_cert_value_l Z ob ly og ord model (fun _ _ => Iff.rfl)
    xy (sub _ uh) (sub _ ah) (sub _ ih) (sub _ sh)).mpr val
  haveₛ⟨p,ph,key⟩ := cl.pair_l k ih sh
  haveₛ⟨r,rh,pair⟩ := cl.pair_l k ah ph
  haveₛ⟨q,qh,tag⟩ := cl.pair_l k uh rh
  let J := [q,x] ++ List.ofFn v
  have entries t (h : t ∈ J) : M.mem t Y := by
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact sub _ qh
      exact (List.mem_singleton.mp h).symm ▸ xy
    haveₛ⟨i,eq⟩ := List.mem_ofFn.mp h
    exact eq ▸ hv i
  haveₛ⟨T,V,tv,_,tr,inside⟩ := fin.cover_l Z ⟨_,oa,lx⟩ co J entries ⟨x,xy⟩
  have qv := inside q (by simp [J])
  have xv := inside x (by simp [J])
  have ⟨uv,rv⟩ := tag.mem_l M tr qv
  have ⟨av,pv⟩ := pair.mem_l M tr rv
  have ⟨iv,sv⟩ := key.mem_l M tr pv
  have vv b := inside (v b) (List.mem_append_right _ (List.mem_ofFn.mpr ⟨b,rfl⟩))
  haveₛ⟨P,cap⟩ := ra_cut_exists_l k A T
  have px := (ja_value_closed_l K oa lx).2 _ (fin.inject.1.input_mem_of_pairMember tv) _ cap
  haveₛ⟨Q,_,pq⟩ := fin.inject.1.2.2 _ px
  have cut := fin.cut tv pq cap
  have agree b y (yv : M.mem y (v b)) : M.mem y B ↔ M.mem y Q :=
    ⟨cut.2 _ (tr _ (vv _) _ yv),fun h => (cut.1 _ h).2⟩
  have code : Rd_triple_d q u a p := ⟨r,pair,tag⟩
  have box : Ra_sw_box_d k Q V q x :=
    ⟨u,uv,a,av,i,iv,s,sv,p,pv,v 0,vv 0,v 1,vv 1,v 2,vv 2,v 3,vv 3,v 4,vv 4,v 5,vv 5,v 6,vv 6,
      v 7,vv 7,key,code,(ra_sw_cert_trace_l (v := v) (agree 1) (agree 6)).mp cert⟩
  haveₛ⟨y,yh,yv,ok⟩ := map.sw_select_l Z oa lx cl im tv pq qh qv xv box
  have good := ok.sound_l Z ob ly og ord model tr
    (ja_value_trans_l K ly _ (map.inject.1.output_mem_of_pairMember tv)) cut ⟨p,key,code⟩ yv
  exact good.unique_l val (ra_order_coherence_l K og ord).2.1 ▸ yh

theoremₛ Ra_fin_map_d.skolem_closed_l (hw : M.IsOmega ω) : Ra_sw_closed_d k ω B Y L H := by
  refine ⟨sub,?_⟩
  intro u uh a n F r code i iw b bw s fn x xy val
  have low := cl.naturals_l Z hw uh
  have ah := rd_sformula_mem_l Z hw cl low code.1
  have sh := rd_finite_seq_mem_l Z hw cl uh bw fn
  exact fin.closed_value_l Z oa lx ob ly og ord model map co sub cl im uh ah (low i iw) sh xy val

end YesMetaZFC.SetTheory.InnerModel
