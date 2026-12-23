import YesMetaZFC.SetTheory.LargeCardinal.Extender.HereditaryTransfer
import YesMetaZFC.SetTheory.LargeCardinal.Extender.PowerDiagonal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ParallelEdges
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.PresentationAgreement

/-! # 内部整行给出供体的后继基数
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S d γ f g r A V n z h H F α L Q T N H' : M.Domain}
variable {θ K : M.Domain}

variable {E : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在内部幂集的上方选一个可编号的较早层。若它的编号序数能压到 d，
复合便与层内对角论证矛盾。于是有真正的首个不能压到 d 的序数。 -/
theoremₛ It_local_d.successor_card_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d)
    (lim : M.IsLimitOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (code : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    (loc : It_local_d I ω X R d L F) :
    ∃ θ, M.mem d θ ∧ Ra_card_d θ X ∧ Ra_local_size_d d θ X := by
  have tr := ja_value_trans_l K lx
  have dx := loc.2.1
  haveₛ⟨z,zero,zw⟩ := hw.1.1
  haveₛ⟨n,step,nw⟩ := hw.1.2 z zw
  have zx := tr _ dx _ (hw.subset_limitOrdinal k ld z zw)
  haveₛ⟨S,sx,space⟩ := (ja_generated_source_l Z hw lim.1 lx dx).space n nw
  haveₛ⟨Q,qx,power⟩ := loc.finite_power_l Z tr code hw theory nw sx space
  haveₛ⟨γ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω lim.1
  have ht := ja_height_l Z hw lim.1 mul lx
  haveₛ⟨T,r,g,tx,tt,qt,rg,gx,num⟩ := ja_earlier_number_l Z hw lim lx ht qx
  haveₛ⟨rx,ord⟩ := (ht _).mp rg
  have no : ¬ Ra_number_d d X r := by
    rintro ⟨f,fx,inj⟩
    haveₛ⟨h,hx,small⟩ := ja_comp_inj_l Z lim.1 lx tx rx dx gx fx num ((co_inj0_iff_l k).mp inj)
    haveₛ⟨B,bx,bs,miss⟩ := ep_diagonal_l Z lim.1 lx dx zx step.predecessor_mem sx space qx (tt _ qt) hx small
    exact miss ((power B).mpr ⟨bx,bs⟩)
  haveₛ⟨θ,dt,_,card,small⟩ := ja_internal_next_l Z lim.1 lx ld.1 dx ord rx no
  exact ⟨θ,dt,card,small⟩

/-- 用供体的后继基数截取共同低层。只向真实前驱要求有限幂测试相同，
不要求前驱已含有 θ，亦不要求两层用同一谓词生成。 -/
theoremₛ It_local_d.common_l (ld : M.IsLimitOrdinal d) (lim : M.IsLimitOrdinal α)
    (lx : InnerModel.Ja_value_d A α X) (acc : Ra_acceptable_d k A α)
    (owner : Ep_source_d I ω d H X R) (src : Ep_source_d I ω d H' N S)
    (lev : Ra_level_d E N) (agree : Ea_agree_d ω d X N) (loc : It_local_d I ω X R d L F) :
    ∃ θ V, M.mem d θ ∧ M.mem θ α ∧ Ra_card_d θ X ∧ Ra_local_size_d d θ X ∧
      InnerModel.Ja_value_d A θ V ∧ Ra_height_d θ V ∧
      Ra_agree_d d V X ∧ Ra_agree_d d V N ∧ ∀ x, Ra_hered_d d N x → M.mem x V := by
  haveₛ⟨c,code⟩ := owner.code
  haveₛ⟨θ,dt,card,num⟩ := loc.successor_card_l Z owner.omega ld lim lx code owner.theory
  haveₛ⟨ta,lt,V,lv,ht,small,cut⟩ := card.successor_level_l Z owner.omega ld lim.1 lx dt num acc
  have low := cut.agree_l Z owner.omega lt lv ht dt small
  refine ⟨θ,V,dt,ta,card,num,lv,ht,low,agree.low_level_l Z owner src low,?_⟩
  intro x h
  have back : Ea_subset_d ω d N X := fun _ _ _ nw sp sub => (agree _ _ _ nw sp sub).mpr
  haveₛ⟨β,ob,ln⟩ := lev
  haveₛ⟨T,tx,tr,xt,f,fx,idx⟩ := back.hered_l Z src owner ob ln lim.1 lx h
  exact (cut.hereditary_l Z owner.omega ld lt lv ht dt small).mpr
    ⟨T,tx,tr,xt,f,fx,(co_inj0_iff_l k).mp idx⟩

end YesMetaZFC.SetTheory.LargeCardinal
