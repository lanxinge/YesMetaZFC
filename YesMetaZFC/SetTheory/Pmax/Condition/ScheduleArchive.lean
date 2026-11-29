import YesMetaZFC.SetTheory.Pmax.Condition.ScheduledSuccessor

/-! # 单模型历史中逐行可检查的调度档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 后继滤子、临界点运动与种子成员判据共享同一实际箭头。 -/
set_predicate Co_seed_leg_d / co_seed_leg_m (S E G H i ξ a J X g) in M using Z.1 :=
  ⟪∃ U b, rd_entry0_sat_l(i,U,H) ∧ rd_entry0_sat_l(a,b,g) ∧ a ∈ b ∧
    (∀ x ∈ a, rd_entry0_sat_l(x,x,g)) ∧
    (∀ A, Co_seed_request_d(S,E,G,ξ,a,J,A) → A ∈ U) ∧
    ∀ A y, A ∈ X → A ⊆ a → rd_entry0_sat_l(A,y,g) → (a ∈ y ↔ A ∈ U)⟫

/-- 前缀中每个后继使用原表上的结构、根箭头及后继箭头。 -/
set_predicate Co_scheduled_d / co_scheduled_m (α Q G z κ₀ J₀ H E S) in M using I, Z.1 :=
  ⟪∀ i ξ, i ∈ α → KP.succ0_sat_l(i,ξ) → ∀ p a J c X R g,
    It_map_d(G,z,ξ,p) → rd_entry0_sat_l(κ₀,a,p) → rd_entry0_sat_l(J₀,J,p) →
    rd_entry0_sat_l(ξ,c,Q) → Smem_d(c,X,R) → It_map_d(G,ξ,i,g) → Co_seed_leg_d(S,E,G,H,i,ξ,a,J,X,g)⟫

/-- 原前缀的调度请求由目标行截断，扩展模型和枚举表不会改变其候选集合。 -/
theorem co_seed_request_prefix_l {ω α T Q G G' E E' S ξ a J A : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (ξα : M.mem ξ α)
    (arrows : ∀ i j f, M.mem j α → (It_map_d G' i j f ↔ It_map_d G i j f))
    (rows : ∀ i e, M.mem i α → (Rd_entry_d i e E' ↔ Rd_entry_d i e E)) :
    Co_seed_request_d S E' G' ξ a J A ↔ Co_seed_request_d S E G ξ a J A := by
  refine ⟨?_,?_⟩
  · rintro ⟨sub,pos,i,n,t,C,e,B,f,key,hC,aC,ie,nB,if',bA⟩
    have ig := (arrows i ξ f ξα).mp if'
    have iα := (diag.order.bound i ξ (diag.map_bound_l Z ig)).1
    exact ⟨sub,pos,i,n,t,C,e,B,f,key,hC,aC,(rows i e iα).mp ie,nB,ig,bA⟩
  · rintro ⟨sub,pos,i,n,t,C,e,B,f,key,hC,aC,ie,nB,ig,bA⟩
    have iα := (diag.order.bound i ξ (diag.map_bound_l Z ig)).1
    exact ⟨sub,pos,i,n,t,C,e,B,f,key,hC,aC,(rows i e iα).mpr ie,nB,(arrows i ξ f ξα).mpr ig,bA⟩

/-- 保留全部旧记录并加入本次后继。从原图的函数性恢复证书参数的唯一性。 -/
theorem co_scheduled_append_l {ω α β T T' Q Q' G G' z κ₀ J₀ H H' E E' S : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (out : It_diagram_d I ω β T' Q' G') (hβ : M.SuccessorOf β α)
    (old : Co_scheduled_d Z α Q G z κ₀ J₀ H E S)
    (modelRows : ∀ i c, M.mem i α → (Rd_entry_d i c Q' ↔ Rd_entry_d i c Q))
    (arrows : ∀ i j f, M.mem j α → (It_map_d G' i j f ↔ It_map_d G i j f))
    (enums : ∀ i e, M.mem i α → (Rd_entry_d i e E' ↔ Rd_entry_d i e E))
    (filters : ∀ i U, M.mem i α → Rd_entry_d i U H → Rd_entry_d i U H')
    (tip : ∀ ξ, M.SuccessorOf α ξ → ∃ p a J c X R g,
      It_map_d G z ξ p ∧ Rd_entry_d κ₀ a p ∧ Rd_entry_d J₀ J p ∧ Rd_entry_d ξ c Q ∧
      Smem_d I c X R ∧ It_map_d G' ξ α g ∧ Co_seed_leg_d S E' G' H' α ξ a J X g) :
    Co_scheduled_d Z β Q' G' z κ₀ J₀ H' E' S := by
  intro i ξ iβ sk p a J c X R g zp ka jJ ξc src ig
  rcases ((hβ i).mp iβ).imp id (Z.1.eq_of_same_members i α) with iα | eq
  · have ξα := diag.order.ordinal.transitive i iα ξ sk.predecessor_mem
    obtain ⟨U,b,iU,ab,lt,fix,request,trace⟩ := old i ξ iα sk p a J c X R g
      ((arrows z ξ p ξα).mp zp) ka jJ ((modelRows ξ c ξα).mp ξc) src ((arrows ξ i g iα).mp ig)
    exact ⟨U,b,filters i U iα iU,ab,lt,fix,
      fun A hA => request A ((co_seed_request_prefix_l Z diag ξα arrows enums).mp hA),trace⟩
  · subst i
    obtain ⟨q,b,K,d,Y,W,f,zq,kb,jK,ξd,dst,if',archive⟩ := tip ξ sk
    have ξα := sk.predecessor_mem
    have eq := diag.map_unique_l Z zq ((arrows z ξ p ξα).mp zp)
    subst q
    have id := out.model_function.2 ξ d c ((modelRows ξ d ξα).mpr ξd) ξc
    subst d
    obtain ⟨eY,eW⟩ := smdl_unique_l I dst.1 src.1
    subst Y W
    obtain ⟨c₀,X₀,R₀,zc,root⟩ := out.model_l Z (out.order.bound z ξ (out.map_bound_l Z zp)).1
    have fp := out.elementary z ξ p c₀ X₀ R₀ c X R zp zc ξc root src.1
    have ba := fp.1.1.1.2 κ₀ b a kb ka
    have KJ := fp.1.1.1.2 J₀ K J jK jJ
    have fg := out.map_unique_l Z if' ig
    subst b K f
    exact archive

/-- 将已兑现的这一任务写成新历史上的证书，允许用旧前缀查找其种子。 -/
theorem co_seed_leg_append_l {ω α T Q G G' H' E E' S ξ a J X g U b : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (ξα : M.mem ξ α)
    (arrows : ∀ i j f, M.mem j α → (It_map_d G' i j f ↔ It_map_d G i j f))
    (rows : ∀ i e, M.mem i α → (Rd_entry_d i e E' ↔ Rd_entry_d i e E))
    (αU : Rd_entry_d α U H') (ab : Rd_entry_d a b g) (lt : M.mem a b)
    (fix : ∀ x, M.mem x a → Rd_entry_d x x g)
    (request : ∀ A, Co_seed_request_d S E G ξ a J A → M.mem A U)
    (trace : ∀ A y, M.mem A X → M.MemberSubset A a → Rd_entry_d A y g → (M.mem a y ↔ M.mem A U)) :
    Co_seed_leg_d S E' G' H' α ξ a J X g :=
  ⟨U,b,αU,ab,lt,fix,fun A hA => request A ((co_seed_request_prefix_l Z diag ξα arrows rows).mp hA),trace⟩

end YesMetaZFC.SetTheory.Pmax
