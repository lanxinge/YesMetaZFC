import YesMetaZFC.SetTheory.Pmax.Condition.HistoryRoot
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.LimitDiagram
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CountableLimit

/-! # 单模型历史的实际极限行与全部极限腿 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

theorem co_linear_full_l {α T : M.Domain} (E : Extensional M) (ord : It_order_d α T)
    (linear : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T) : It_branch_d α T α := by
  refine ⟨fun _ h => h,?_,fun i j h _ => (ord.bound i j h).1,fun i hi => ⟨i,hi,.inl rfl⟩⟩
  intro i j iα jα
  rcases ord.ordinal.wellOrder.linear.compare i iα j jα with eq | ij | ji
  · have h := E.eq_of_same_members i j eq
    subst j
    exact .inl (ord.refl i iα)
  · exact .inl (linear i j jα ij)
  · exact .inr (linear j i iα ji)

/-- 极限腿的满覆盖直接写入输入历史的极限条款，之前的滤子表逐项保留。 -/
theorem co_history_add_limit_l {ω α T Q G z κ₀ J₀ H d Y S P : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α)
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (limits : Il_input_limits_d Z α Q G)
    (cone : It_cone_d I ω α Q G d Y S P) :
    ∃ β T' Q' G', M.SuccessorOf β α ∧ It_diagram_d I ω β T' Q' G' ∧
      (∀ i k, M.mem k β → M.mem i k → Rd_entry_d i k T') ∧
      Il_input_successors_d Z ω β Q' G' z κ₀ J₀ H ∧ Il_input_limits_d Z β Q' G' ∧
      (∀ i b, Rd_entry_d i b Q' ↔ Rd_entry_d i b Q ∨ (i = α ∧ b = d)) ∧
      (∀ i k f, M.mem k α → (It_map_d G' i k f ↔ It_map_d G i k f)) ∧
      (∀ i f, M.mem i α → (It_map_d G' i α f ↔ Rd_entry_d i f P)) ∧ Rd_entry_d α d Q' := by
  have branch := co_linear_full_l Z.1 diag.order linear
  obtain_dep ⟨β,T',Q',G',e,hβ,next,ord,models,maps⟩ := it_limit_diagram_l Z hw diag lim branch cone
  have no := KP.mem_irrefl_d kp α
  have split i (iβ : M.mem i β) : M.mem i α ∨ i = α :=
    ((hβ i).mp iβ).imp id (Z.1.eq_of_same_members i α)
  have mOld i a (iα : M.mem i α) : Rd_entry_d i a Q' → Rd_entry_d i a Q := fun h =>
    ((models i a).mp h).elim id (fun h => (no (h.1 ▸ iα)).elim)
  have old i k f (kα : M.mem k α) : It_map_d G' i k f ↔ It_map_d G i k f :=
    (maps i k f).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ kα)).elim),Or.inl⟩
  have tip i f (iα : M.mem i α) : It_map_d G' i α f ↔ Rd_entry_d i f P :=
    (maps i α f).trans ⟨fun h => h.elim (fun h => (no (diag.order.bound i α (diag.map_bound_l Z h)).2).elim)
      (fun h => h.2.elim (fun eq => (no (eq.1 ▸ iα)).elim) id),
      fun h => .inr ⟨rfl,.inr h⟩⟩
  have newSteps : Il_input_successors_d Z ω β Q' G' z κ₀ J₀ H := by
    refine ⟨steps.1,fun i k hi sk => ?_⟩
    rcases split i hi with iα | eq
    · have kα := diag.order.ordinal.transitive i iα k sk.predecessor_mem
      obtain_dep ⟨u,iu,step⟩ := steps.2 i k iα sk
      exact ⟨u,iu,fun p κ J c D R d B S f zp pk pj kc src id dst kf =>
        step p κ J c D R d B S f ((old z k p kα).mp zp) pk pj (mOld k c kα kc) src
          (mOld i d iα id) dst ((old k i f iα).mp kf)⟩
    · subst i
      exact (it_successor_not_limit_l Z.1 (lim.1.mem sk.predecessor_mem) sk lim).elim
  have newLimits : Il_input_limits_d Z β Q' G' := by
    intro i a B R hi il ia sa x xB
    rcases split i hi with iα | eq
    · obtain_dep ⟨k,ki,f,u,kf,ux⟩ := limits i a B R iα il (mOld i a iα ia) sa x xB
      exact_pack ⟨k,ki,f,u,(old k i f iα).mpr kf,ux⟩
    · subst i
      have ad := ((models α a).mp ia).elim (fun h => (no ((diag.model_domain α).mpr ⟨a,h⟩)).elim) And.right
      subst a
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I sa cone.model
      obtain_dep ⟨k,f,u,kf,ux⟩ := cone.cover x xB
      have kα := (cone.domain k).mpr ⟨f,kf⟩
      exact_pack ⟨k,kα,f,u,(tip k f kα).mpr kf,ux⟩
  refine_pack ⟨β,T',Q',G',hβ,next,?_,newSteps,newLimits,models,old,tip,(models α d).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro i k kβ ik
  rcases split k kβ with kα | eq
  · exact (ord i k).mpr (.inl (linear i k kα ik))
  · exact (ord i k).mpr (.inr ⟨eq,.inr (eq ▸ ik)⟩)

end YesMetaZFC.SetTheory.Pmax

namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 对全序数枝形成原直极限，应用普通可迭代性，再从同一商重读传递极限的全部腿。
    可数阶段保持可数，Ω 末端也在同一构造范围内。 -/
theorem co_history_limit_l {ω Ω α T Q G z c₀ D₀ R₀ κ₀ J₀ H : M.Domain}
    (hw : M.IsOmega ω) (oΩ : M.IsOrdinal Ω) (αΩ : α = Ω ∨ M.mem α Ω)
    (iterable : Co_iterable_d Z ω Ω z c₀ κ₀ J₀)
    (lim : M.IsLimitOrdinal α) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (limits : Il_input_limits_d Z α Q G)
    (zc : Rd_entry_d z c₀ Q) (tr₀ : M.TransitiveSet D₀) (root : Smem_d I c₀ D₀ R₀) :
    ∃ β T' Q' G' d Y S P, M.SuccessorOf β α ∧ It_diagram_d I ω β T' Q' G' ∧
      (∀ i k, M.mem k β → M.mem i k → Rd_entry_d i k T') ∧
      Il_input_successors_d Z ω β Q' G' z κ₀ J₀ H ∧ Il_input_limits_d Z β Q' G' ∧
      (∀ i b, Rd_entry_d i b Q' ↔ Rd_entry_d i b Q ∨ (i = α ∧ b = d)) ∧
      (∀ i k f, M.mem k α → (It_map_d G' i k f ↔ It_map_d G i k f)) ∧
      (∀ i f, M.mem i α → (It_map_d G' i α f ↔ Rd_entry_d i f P)) ∧
      Rd_entry_d α d Q' ∧ M.TransitiveSet Y ∧ Smem_d I d Y S ∧ It_cone_d I ω α Q G d Y S P ∧
      (M.CardinalLessOrEqual I α ω →
        (∀ i c X R, M.mem i α → Rd_entry_d i c Q → KPair_d M c X R → M.CardinalLessOrEqual I X ω) →
        M.CardinalLessOrEqual I Y ω) := by
  have branch := co_linear_full_l Z.1 diag.order linear
  obtain_dep ⟨L,A,p,D,R,q,c,C,V,ls,system,elem,lim₀,model⟩ := it_branch_data_l Z hw diag branch lim.2.1
  obtain_dep ⟨e,ident,read⟩ := smap_identity_l I Z (X := C) (c := c) hw
  obtain_dep ⟨P,_,cone,_,_,_⟩ := it_limit_cone_l Z hw diag branch.subset system elem lim₀ model model ident
    (fun y hy => ⟨y,hy,(read y y).mpr ⟨hy,rfl⟩⟩)
  obtain_dep ⟨γ,T₀,Q₀,G₀,hγ,raw,lin,hs,hl,modelRows,_,_,ac⟩ := co_history_add_limit_l Z hw lim diag linear steps limits cone
  have bounded i (iγ : M.mem i γ) : i = Ω ∨ M.mem i Ω := by
    rcases ((hγ i).mp iγ).imp id (Z.1.eq_of_same_members i α) with iα | eq
    · exact .inr (αΩ.elim (fun eq => eq ▸ iα) (fun lt => oΩ.transitive α lt i iα))
    · subst i
      exact αΩ
  have wf := iterable γ T₀ Q₀ G₀ H bounded raw lin ((modelRows z c₀).mpr (.inl zc)) hs hl α c C V ac model
  obtain_dep ⟨u,zu⟩ := (cone.domain z).mp ((diag.model_domain z).mpr ⟨c₀,zc⟩)
  have ext : Rf_ext_d I D₀ R₀ := fun x hx y hy agree => congrArg Subtype.val
    ((smem_ext_l I root.1 root.2 tr₀ Z.1).eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun v => agree v.val v.property))
  have wext : Wc_ext_d C V := (cone.elementary z u c₀ D₀ R₀ zu zc root.1).extensional_l Z hw root.1 model ext
  obtain_dep ⟨Y,h,k,d,S,trY,_,bij,smem,collapse,_,_,_⟩ :=
    wc_smaps_l Z hw model (co_internal_wf_l Z model wf) wext
  obtain_dep ⟨P',_,target,_,_,_⟩ := it_limit_cone_l Z hw diag branch.subset system elem lim₀ model smem.1 collapse bij.2
  obtain_dep ⟨β,T',Q',G',hβ,next,ln,ss,ll,mrows,arrows,tip,ad⟩ := co_history_add_limit_l Z hw lim diag linear steps limits target
  exact_pack ⟨β,T',Q',G',d,Y,S,P',hβ,next,ln,ss,ll,mrows,arrows,tip,ad,trY,smem,target,
    fun hc count => target.countable_l CM hw diag branch.subset hc count⟩

end YesMetaZFC.SetTheory.Pmax
