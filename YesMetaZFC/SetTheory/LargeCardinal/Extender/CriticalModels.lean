import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedNames
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateElementaryLevel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedHereditary

/-! # 临界点层与其像的模型公理
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' f P i x r A h D q α T K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
include Z hw emb crit

/-- 临界点是非零极限序数，且 ω 的有界定义排除了等号。 -/
theoremₛ Wd_crit_d.above_omega_l : M.mem ω d := by
  have sub := hw.subset_limitOrdinal k (crit.limit_l Z emb)
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) crit.ordinal with eq | lt | gt
  · subst d
    have q : Omega0_d d' := by
      transferₛ from ((omega0_iff_l K hw).mpr rfl) via emb.delta using [crit.image,omega0_delta_l] reading omega0_sat_l
    have move := crit.moves_l Z emb
    rw [(omega0_iff_l K hw).mp q] at move
    exact (KP.mem_irrefl_d k ω move).elim
  · exact lt
  exact (KP.mem_irrefl_d k d (sub _ gt)).elim

variable (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (ty : M.TransitiveSet Y) (co : Ra_cofinal_d Y j)
include oa lx ty co

/-- J_d 中每个对象都属于一个由 d 以下某序数编号的传递集。
用其实际编号逐点固定这个集合。 -/
theoremₛ Wd_crit_d.level_fixed_l (ld : InnerModel.Ja_value_d A d D)
    (hd : Ra_height_d d D) (dx : M.mem D X) :
    ∀ x, M.mem x D → Rd_entry_d x x j := by
  have tx := ja_value_trans_l K lx
  haveₛ⟨P,cut⟩ := ra_cut_exists_l k A X
  have lp := ja_value_trace_l K oa lx cut
  haveₛ⟨_,_,_,⟨_,_,_,_,sx,sy,map⟩,_⟩ := emb.active_l Z oa lp ty co hw ⟨d,crit.source⟩
    (fun x h => (cut.1 x h).1)
  intro x xd
  haveₛ⟨T,r,f,td,tr,xt,rd,fd,num⟩ := ja_earlier_number_l Z hw (crit.limit_l Z emb) ld hd xd
  have rr := crit.fixed _ rd
  have fix := fun i h => crit.fixed i (crit.ordinal.transitive _ rd i h)
  exact ((map.s0_l I).fixed_container_l Z sx sy tx ty ⟨α,oa,lp⟩ rr fix tr
    (tx _ dx _ td) (tx _ dx _ fd) ((co_inj0_iff_l k).mpr num)).2 x xt

/-- 目标中的子集先由一致性回到源，再由内部基数 d 的可接受性回到 D。
D 作为元素落在它的像中时，已经足够推出两层的完整 ZFC。 -/
theoremₛ Wd_crit_d.critical_models_l (acc : Ra_acceptable_d k A α)
    (agree : Ra_agree_d χ X Y) (ld : InnerModel.Ja_value_d A d D)
    (de : Rd_entry_d D E j) (inside : M.mem D E) :
    Ra_height_d d D ∧ ∃ nd ne, (rt_model_l D nd).Models ZFC ∧ (rt_model_l E ne).Models ZFC := by
  haveₛ⟨da,D₀,E₀,B,old,hd,img,_,_,⟨γ,og,ly⟩,_,le⟩ := crit.critical_level_l Z hw emb ty co oa lx
  obtain rfl := ja_value_unique_l K old ld
  obtain rfl := emb.inject.1.1.2 _ _ _ img de
  have dx := emb.inject.1.input_mem_of_pairMember de
  have ey := emb.inject.1.output_mem_of_pairMember de
  have tx := ja_value_trans_l K lx
  have card := crit.card_l Z emb (fun _ h => h) crit.source
  have fixed := crit.level_fixed_l Z hw emb oa lx ty co ld hd dx
  have wd := crit.above_omega_l Z hw emb
  refine ⟨hd,emb.level_models_l Z hw crit.ordinal ld crit.ordinal_image le
    ((hd ω).mp wd).1 inside de fixed ?_⟩
  intro a ad u ue ua
  have ux := agree.subset_l k (ja_value_closed_l K oa lx).1 (ja_value_closed_l K og ly).1
    (tx _ dx _ ad) (ty _ ey _ ue) ua
  exact card.subset_l Z hw oa lx da (crit.limit_l Z emb) ld hd acc ad ux ua

end YesMetaZFC.SetTheory.LargeCardinal
