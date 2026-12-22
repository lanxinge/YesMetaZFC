import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreGeneration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHullBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEnumeration

/-! # 单参数生成层的递增部分枚举

把旧层中较早的一整层作名字域并注入 d。每个元素至少有一个单值名字。
每个编号只保留最早成功的见证包，因此所得部分图单值。截取见证序的初段，
就得到每一站都属于作用源的递增枚举。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (lb : M.IsLimitOrdinal b) (lv : Ja_value_d A b V)
    (ht : Ra_height_d b V) (db : M.mem d b) (num : Ra_local_size_d d b V)
    (cut : Ra_power_cut_d A b V d β X)
include hw lb lv ht db num cut

theoremₛ Ra_generated_d.enumeration_l (rv : M.mem r V) (gen : Ra_generated_d k ω A X r p) :
    ∃ L, Ra_chain_d k d b X L ∧
      ∀ y, M.mem y X → ∃ h, M.mem h L ∧ ∃ i, M.mem i d ∧ Rd_entry_d i y h := by
  have vx := ja_value_mono_l K cut.above lv cut.level
  have tx := ja_value_trans_l K cut.level
  obtain_dep ⟨B,γ,J,T,cap,og,ord,seed,hull⟩ := gen
  have px := hull.1 p ((seed p).mpr (.inr rfl))
  have lx := ja_value_trace_l K cut.ordinal cut.level cap
  have cl := ja_value_closed_l K cut.ordinal lx
  obtain_dep ⟨c,R,hs⟩ := spred_exists_l I Z ⟨p,px⟩ (fun y h => (cap.1 y h).1)
  obtain_dep ⟨a,ab,D,ld,rd⟩ := (ja_limit_l K lb lv r).mp rv
  have dv := ja_value_mem_l K ab ld lv
  have dx : M.MemberSubset D X := fun _ h => vx _ (ja_value_trans_l K lv _ dv _ h)
  have name y (yx : M.mem y X) := hull.names_l Z hw cut.ordinal lx hs (fun _ _ => Iff.rfl)
    og ord seed (ja_value_closed_l K (lb.1.mem ab) ld).1 (ja_value_trans_l K ld r rd)
    (ja_nat_subset_l Z hw ld rd) dx yx
  obtain_dep ⟨U,f,_,tr,du,fv,inj⟩ := ja_container_l Z hw lb lv ht db num dv
  obtain_dep ⟨H,ch,read⟩ := rnm_packets_l Z hs hw cut.ordinal lx cl px (vx _ fv)
  obtain_dep ⟨P,G,_,cp,proj,fn,actual,has⟩ := ch.choose_witness_l Z cut.ordinal lx
  have cover y (yx : M.mem y X) : ∃ i, M.mem i d ∧ Rd_entry_d i y G := by
    obtain_dep ⟨w,wd,nm⟩ := name y yx
    obtain_dep ⟨i,id',wi⟩ := inj.1.2.2 w (tr D du w wd)
    have ix := vx _ ((ht i).mp (lb.1.transitive _ db _ id')).1
    obtain_dep ⟨s,sx,sh,pack⟩ := (read i y ix yx).mpr ⟨w,dx _ wd,wi,nm.1⟩
    obtain_dep ⟨z,iz⟩ := has i y s sx sh pack
    obtain_dep ⟨t,tt,th,choose⟩ := actual i z iz
    have zx := (choose.local_l tx tt).2.1
    obtain_dep ⟨u,_,ui,val⟩ := (read i z ix zx).mp ⟨t,tt,th,choose⟩
    obtain rfl := inj.2 w u i wi ui
    exact ⟨i,id',nm.2 z zx val ▸ iz⟩
  have un : Ra_unbounded_d d b G := by
    intro x xb
    obtain_dep ⟨y,yb,xy⟩ := lb.2.2 x xb
    obtain_dep ⟨i,id',iy⟩ := cover y (vx _ ((ht y).mp yb).1)
    exact ⟨i,id',y,yb,iy,xy⟩
  obtain_dep ⟨L,chain,union⟩ := ja_witness_chain_l Z cut.ordinal lx cp proj fn un
  refine ⟨L,chain,fun y yx => ?_⟩
  obtain_dep ⟨i,id',w,tag,wg⟩ := cover y yx
  obtain_dep ⟨h,hl,wh⟩ := (union w).mp wg
  exact ⟨h,hl,i,id',w,tag,wh⟩

end YesMetaZFC.SetTheory.InnerModel
