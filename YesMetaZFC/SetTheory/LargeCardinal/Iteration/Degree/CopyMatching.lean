import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyInterval
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyInduction

/-! # 同序复制的后继判据 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R j d P i x a r V t F p u α m B L : M.Domain}
variable {Q s T U G N π O τ v y δ η ξ κ : M.Domain}
variable {A₀ E₀ F' G' O' P' Q' R' T' U' V' X₀ Y₀ c' δ' δ₀ κ' : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (src : It_tree_d Z ω c α T O G R)
    (dst : It_tree_d Z ω c' α T' O' G' R')
    (sync : Ilc_parallel_d k ω α T O G R T' O' G' R' L)
    (left : It_limit_extension_d Z ω c α T O G R B δ U V F)
    (right : It_limit_extension_d Z ω c' α T' O' G' R' B δ' U' V' F')
    (target : ∀ i e, Rd_entry_d i e V' → It_mem_d I e)
include CM src sync left right target

/-- 在实际复制中，临界点和支撑两项界比较直接排除后继处的障碍。 -/
theoremₛ Ilc_parallel_d.match_l (ta : M.mem t α)
    (first : Ilc_link_d L r r π) (last : Ilc_link_d L t t τ)
    (edge : Itp_edge_d k ω U V F R P r t X₀ A₀ Y₀ E₀ j d κ Q) :
    ¬ Ilc_obstacle_d k ω U' V' F' R' P' d κ r t π τ := by
  haveₛ⟨ξ,p,su,xp,pay⟩ := edge.used
  have ra := src.diagram.order.ordinal.transitive _ ta _ edge.pred.1
  have keep := left.prefix_l Z
  have pred : It_pred_d T r t := ⟨edge.pred.1,fun a =>
    (keep.order a _ ta).symm.trans ((edge.pred.2 a).trans (or_congr Iff.rfl (keep.order a _ ra)))⟩
  have use : Itp_use_d T R t r ξ d κ Q := ⟨su,pred,p,xp,pay⟩
  haveₛ⟨δ₀,κ',Q',⟨_,next',work⟩,crit,bound⟩ := sync.step use first last
  have keep' := right.prefix_l Z
  have lifted : Itp_use_d U' R' t r ξ δ₀ κ' Q' :=
    ⟨su,⟨next'.1,fun a => (keep'.order a _ ta).trans
      ((next'.2 a).trans (or_congr Iff.rfl (keep'.order a _ ra).symm))⟩,work⟩
  rintro (empty | ⟨_,_,_,_,_,_,_,_,next,bad⟩)
  · haveₛ⟨_,_,_,_,_,actual⟩ := lifted.edge_l CM right.tree target P'
    exact empty ⟨_,_,_,_,_,_,_,_,actual⟩
  haveₛ⟨η,u,st,eu,act⟩ := next.used
  haveₛ⟨_,_,rfl,rfl,_⟩ := lifted.unique_l Z right.tree ⟨st,next.pred,u,eu,act⟩
  rcases bad with ⟨v,dv,lt⟩ | ⟨x,y,xk,xy,fail⟩
  · exact crit v dv lt
  exact fail (bound _ _ xk xy)

/-- 在同序复制上，若有第一张未能搬运的表，它必已出现在起点。 -/
theoremₛ Ilc_parallel_d.first_l (sub : M.MemberSubset N α)
    (bad : Ilc_failure_d k ω m U N V F R P i U' V' F' R' P' L) :
    ∃ τ, Ilc_link_d L i i τ ∧ Ilc_miss_d k ω V P V' P' m i i τ := by
  haveₛ⟨t,v,τ,tn,link,miss,_,why⟩ := bad
  obtain rfl := sync.index link
  rcases why with rfl | ⟨r,_,_,_,_,_,_,_,_,rn,edge,_,issue⟩
  · exact ⟨τ,link,miss⟩
  haveₛ⟨s,π,mark⟩ := sync.raw.total _ (sub _ rn)
  obtain rfl := sync.index mark
  exact (sync.match_l CM src left right target (sub _ tn) mark link edge (issue _ _ mark)).elim

end YesMetaZFC.SetTheory.LargeCardinal
