import YesMetaZFC.SetTheory.Pmax.Condition.RowParameters

section _merged_0_ScheduledSuccessor
/-! # 由实际平稳调度驱动的传递后继 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在同一份历史内选种子、兑现任务、追加实际泛型和新行的全枚举。 -/
theorem co_history_scheduled_successor_l
    {ω Ω α ξ T Q G z c₀ X₀ R₀ κ₀ J₀ P₀ H E S d X R : M.Domain}
    {policy : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (oΩ : M.IsOrdinal Ω) (αΩ : M.mem α Ω)
    (iterable : Co_iterable_d Z ω Ω z c₀ κ₀ J₀) (zero : ∀ x, ¬ M.mem x z)
    (hα : M.SuccessorOf α ξ) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (limits : Il_input_limits_d Z α Q G)
    (zc : Rd_entry_d z c₀ Q) (root : Co_row_d Z ω c₀ X₀ R₀ κ₀ J₀ P₀)
    (xd : Rd_entry_d ξ d Q) (tr : M.TransitiveSet X) (src : Smem_d I d X R)
    (count : M.CardinalLessOrEqual I X ω) (ef : M.IsSetFunction I E)
    (choose : ∀ p k J P, It_map_d G z ξ p → Rd_entry_d κ₀ k p → Rd_entry_d J₀ J p →
      Co_row_d Z ω d X R k J P → ∃ A, M.mem A P ∧ ¬ M.mem A J ∧
        (∀ B, Co_seed_request_d S E G ξ k J B → B = A) ∧ policy p k J A) :
    ∃ β T' Q' G' H' E' U Y a W g k k' J p e A,
      M.SuccessorOf β α ∧ It_diagram_d I ω β T' Q' G' ∧
      (∀ i j, M.mem j β → M.mem i j → Rd_entry_d i j T') ∧
      Il_input_successors_d Z ω β Q' G' z κ₀ J₀ H' ∧ Il_input_limits_d Z β Q' G' ∧
      (∀ i b, Rd_entry_d i b Q' ↔ Rd_entry_d i b Q ∨ (i = α ∧ b = a)) ∧
      (∀ i j f, M.mem j α → (It_map_d G' i j f ↔ It_map_d G i j f)) ∧
      (∀ i u, Rd_entry_d i u H' ↔ (M.mem i α ∧ Rd_entry_d i u H) ∨ (i = α ∧ u = U)) ∧
      M.IsSetFunction I E' ∧
      (∀ i b, Rd_entry_d i b E' ↔ (M.mem i α ∧ Rd_entry_d i b E) ∨ (i = α ∧ b = e)) ∧
      Rd_entry_d α a Q' ∧ It_map_d G' ξ α g ∧
      M.TransitiveSet Y ∧ Smem_d I a Y W ∧ M.CardinalLessOrEqual I Y ω ∧
      M.IsSetFunctionFromTo I e ω Y ∧ M.IsRangeOf I Y e ∧
      It_map_d G z ξ p ∧ Rd_entry_d κ₀ k p ∧ Rd_entry_d J₀ J p ∧
      Rd_entry_d k k' g ∧ M.mem k k' ∧ (∀ x, M.mem x k → Rd_entry_d x x g) ∧
      policy p k J A ∧ M.mem A U ∧
      (∀ B, Co_seed_request_d S E G ξ k J B → M.mem B U) ∧
      ∀ B y, M.mem B X → M.MemberSubset B k → Rd_entry_d B y g → (M.mem k y ↔ M.mem B U) := by
  obtain_dep ⟨p,zp⟩ := diag.map_l Z (diag.order.root_l Z zero ξ hα.predecessor_mem)
  have map := diag.elementary z ξ p c₀ X₀ R₀ d X R zp zc xd root.model.1 src.1
  obtain_dep ⟨k,J,P,kk,jj,_,row⟩ := root.image_l Z hw tr src map
  obtain_dep ⟨A,Ap,Aj,only,selected⟩ := choose p k J P zp kk jj row
  obtain_dep ⟨β,T',Q',G',H',U,Y,a,W,g,k',hβ,out,lin,ss,ll,qr,gr,hr,qa,ga,AU,yt,tgt,cy,kg,grow,fix,read⟩ :=
    co_history_seed_successor_l Z hw dc oΩ αΩ iterable hα diag linear steps limits zc zp kk jj xd tr src
      row.kp count row.kappa_mem row.power_mem row.ideal_mem row.limit row.bounded row.theory row.uniform
      row.power row.ideal row.normal Ap Aj
  obtain_dep ⟨b,bY⟩ := tgt.1.2.1
  obtain_dep ⟨e,en,onto⟩ := co_stage_enum_l Z cy bY
  obtain_dep ⟨E',ef',er⟩ := co_table_append_l Z (α := α) (U := e) ef
  exact_pack ⟨β,T',Q',G',H',E',U,Y,a,W,g,k,k',J,p,e,A,hβ,out,lin,ss,ll,qr,gr,hr,ef',er,qa,ga,yt,tgt,cy,en,onto,
    zp,kk,jj,kg,grow,fix,selected,AU,fun B hB => (only B hB).symm ▸ AU,
    fun B y BX sub By => read B y ((row.power B).mpr ⟨BX,sub⟩) By⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_ScheduledSuccessor

section _merged_1_ScheduleArchive
/-! # 单模型历史中逐行可检查的调度档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
    exact_pack ⟨sub,pos,i,n,t,C,e,B,f,key,hC,aC,(rows i e iα).mp ie,nB,ig,bA⟩
  · rintro ⟨sub,pos,i,n,t,C,e,B,f,key,hC,aC,ie,nB,ig,bA⟩
    have iα := (diag.order.bound i ξ (diag.map_bound_l Z ig)).1
    exact_pack ⟨sub,pos,i,n,t,C,e,B,f,key,hC,aC,(rows i e iα).mpr ie,nB,(arrows i ξ f ξα).mpr ig,bA⟩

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
    obtain_dep ⟨U,b,iU,ab,lt,fix,request,trace⟩ := old i ξ iα sk p a J c X R g
      ((arrows z ξ p ξα).mp zp) ka jJ ((modelRows ξ c ξα).mp ξc) src ((arrows ξ i g iα).mp ig)
    exact_pack ⟨U,b,filters i U iα iU,ab,lt,fix,
      fun A hA => request A ((co_seed_request_prefix_l Z diag ξα arrows enums).mp hA),trace⟩
  · subst i
    obtain_dep ⟨q,b,K,d,Y,W,f,zq,kb,jK,ξd,dst,if',archive⟩ := tip ξ sk
    have ξα := sk.predecessor_mem
    have eq := diag.map_unique_l Z zq ((arrows z ξ p ξα).mp zp)
    subst q
    have id := out.model_function.2 ξ d c ((modelRows ξ d ξα).mpr ξd) ξc
    subst d
    obtain_dep ⟨eY,eW⟩ := smdl_unique_l I dst.1 src.1
    subst Y W
    obtain_dep ⟨c₀,X₀,R₀,zc,root⟩ := out.model_l Z (out.order.bound z ξ (out.map_bound_l Z zp)).1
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
end _merged_1_ScheduleArchive
