import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ClubAmbient

/-! # 使用最大可迭代层的代表函数作传递扩张
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j Q : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Dj_ambient_d
variable (hw : M.IsOmega ω) (sq : M.IsCartesianProduct I Q κ κ)
  (agree : Dj_agree_d k ω κ Q X) (d : Dj_ambient_d k ω κ X U δ Y V j Λ)
include d

theoremₛ stages_l : Dj_stage_d κ X U ∧ Dj_stage_d δ Y V := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,rec,_,src,dst,_⟩ := d.leg
  have h := (dj_history0_iff_l k).mp rec
  exact ⟨(h.stages _ _ _ _ _ _ src).1,(h.stages _ _ _ _ _ _ dst).1⟩

include hw sq agree

theoremₛ power_l (R : M.Domain) (rk : M.MemberSubset R κ) (rl : M.mem R Λ) : M.mem R X :=
  agree R (d.low_l Z hw sq rl (.inl rk)) (.inl rk)

theoremₛ square_l {P} (pp : M.IsCartesianProduct I P κ κ)
    (R) (rp : M.MemberSubset R P) (rl) : M.mem R X := by
  have eq := Z.1.eq_of_same_members P Q fun x => (pp x).trans (sq x).symm
  exact agree R (d.low_l Z hw pp rl (.inr rp)) (.inr (eq ▸ rp))

theoremₛ extension_l {L D W p A G T F}
    (present : Dj_present_d k Λ κ L U δ D W p A) (pool : Dj_pool_d Λ κ A G)
    (raw : Dj_ext_raw_d k κ δ j G T F) : Dj_extension_d k ω κ X U δ Y V j A G T F := by
  have base := (d.leg.base_l Z d.orig).1
  obtain ⟨s, ld, cd, cw, _, ran⟩ := present.base_l Z
  have ad : M.MemberSubset A D := fun y ya => ((ran y).mp ya).elim fun _ xy =>
    (s.inject_l Z).1.output_mem_of_pairMember xy
  have lim := (d.stages_l Z).1.limit_l
  have cq := d.host.product_l Z d.host.1 d.host.1 sq
  have stock := pool.stock_l Z
  have ext := stock.extender_l Z (base.frame_l Z) (δ := δ) (fun _ h => h) ⟨κ,d.index⟩
    (fun _ _ => base.directed_l Z hw lim) sq cq (d.square_l Z hw sq agree sq) cd ad
  exact ⟨⟨ext,stock.reindex_l Z cd ad (fun _ => d.projection_l Z),
    s.distinguish_l Z ld cd cw ran pool,raw⟩,base,hw,lim⟩

end Dj_ambient_d

section
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j Q : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Dj_ambient_d
variable (hw : M.IsOmega ω) (sq : M.IsCartesianProduct I Q κ κ)
  (agree : Dj_agree_d k ω κ Q X) (d : Dj_ambient_d k ω κ X U δ Y V j Λ)
include d hw sq agree

theoremₛ extend_l {L D W p A} (cc : Dj_cc_d ω κ U) (present : Dj_present_d k Λ κ L U δ D W p A) :
    ∃ G T F, Dj_pool_d Λ κ A G ∧ Dj_extension_d k ω κ X U δ Y V j A G T F := by
  obtain_dep ⟨G, pool⟩ := dj_pool_exists_l Z d.host A
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,hist,zero,first,last,map⟩ := d.leg
  obtain_dep ⟨T,F,raw⟩ := ((dj_history0_iff_l k).mp hist).external_map_l C hw zero first last map
    cc (fun g hg => ((pool.2 g).mp hg).1)
  exact ⟨G,T,F,pool,d.extension_l Z hw sq agree present pool raw⟩

end Dj_ambient_d

end
end YesMetaZFC.SetTheory.InnerModel
