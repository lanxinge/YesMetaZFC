import YesMetaZFC.SetTheory.Pmax.Condition.SeedCollapse
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step

/-! # 单模型历史的实际后继延长 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 保留原前缀的表项，把实际新值写在唯一新阶段。 -/
theorem co_table_append_l {α H U : M.Domain} (hf : M.IsSetFunction I H) :
    ∃ V, M.IsSetFunction I V ∧ ∀ i u, Rd_entry_d i u V ↔
      (M.mem i α ∧ Rd_entry_d i u H) ∨ (i = α ∧ u = U) := by
  obtain ⟨A,cut⟩ := ZF.exists_restriction Z I H α
  obtain ⟨p,pair⟩ := (I).total α U
  obtain ⟨V,add⟩ := KP.exists_insert kp A p
  have read i u : Rd_entry_d i u V ↔ (M.mem i α ∧ Rd_entry_d i u H) ∨ (i = α ∧ u = U) := by
    constructor
    · rintro ⟨q,qu,qV⟩
      rcases (add q).mp qV with qa | rfl
      · exact .inl ((cut.2 i u).mp ⟨q,qu,qa⟩)
      · exact .inr (kpair_injective_l M qu pair)
    · rintro (old | ⟨rfl,rfl⟩)
      · obtain ⟨q,qu,qa⟩ := (cut.2 i u).mpr old
        exact ⟨q,qu,(add q).mpr (.inl qa)⟩
      · exact ⟨p,pair,(add p).mpr (.inr rfl)⟩
  refine ⟨V,⟨fun q qV => ?_,fun i u v iu iv => ?_⟩,read⟩
  · rcases (add q).mp qV with qa | rfl
    · exact cut.1 q qa
    · exact ⟨α,U,pair⟩
  · rcases (read i u).mp iu with ⟨iα,iu⟩ | ⟨eq,hU⟩
    · rcases (read i v).mp iv with ⟨_,iv⟩ | ⟨eq,_⟩
      · exact hf.2 i u v iu iv
      · exact (KP.mem_irrefl_d kp α (eq ▸ iα)).elim
    · subst i u
      rcases (read α v).mp iv with ⟨h,_⟩ | ⟨_,rfl⟩
      · exact (KP.mem_irrefl_d kp α h).elim
      · rfl

/-- 将带种子的原超幂直接写入可迭代性量化的同一套模型图、过渡图和滤子表。 -/
theorem co_history_add_successor_l {ω α ξ T Q G z κ₀ J₀ H p κ J c X R d Y S U j : M.Domain}
    (hw : M.IsOmega ω) (hα : M.SuccessorOf α ξ)
    (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (limits : Il_input_limits_d Z α Q G)
    (zp : It_map_d G z ξ p) (kκ : Rd_entry_d κ₀ κ p) (jJ : Rd_entry_d J₀ J p)
    (xc : Rd_entry_d ξ c Q) (src : Smdl_d I c X R)
    (succ : Il_succ_d I ω c X R κ J U d Y S j) :
    ∃ β T' Q' G' H', M.SuccessorOf β α ∧ It_diagram_d I ω β T' Q' G' ∧
      (∀ i k, M.mem k β → M.mem i k → Rd_entry_d i k T') ∧
      Il_input_successors_d Z ω β Q' G' z κ₀ J₀ H' ∧ Il_input_limits_d Z β Q' G' ∧
      (∀ i b, Rd_entry_d i b Q' ↔ Rd_entry_d i b Q ∨ (i = α ∧ b = d)) ∧
      (∀ i k f, M.mem k α → (It_map_d G' i k f ↔ It_map_d G i k f)) ∧
      (∀ i u, Rd_entry_d i u H' ↔ (M.mem i α ∧ Rd_entry_d i u H) ∨ (i = α ∧ u = U)) ∧
      Rd_entry_d α d Q' ∧ It_map_d G' ξ α j := by
  obtain ⟨dst,map⟩ := succ.arrow_l Z
  obtain ⟨β,T',Q',G',e,hβ,new,order,models,maps,edge⟩ := it_diagram_extend_l Z hw diag hα xc src dst map
  obtain ⟨H',hfun,filters⟩ := co_table_append_l Z steps.1
  have no := KP.mem_irrefl_d kp α
  have split i (hi : M.mem i β) : M.mem i α ∨ i = α :=
    ((hβ i).mp hi).imp id (Z.1.eq_of_same_members i α)
  have mOld i a (iα : M.mem i α) : Rd_entry_d i a Q' → Rd_entry_d i a Q := fun h =>
    ((models i a).mp h).elim id (fun h => (no (h.1 ▸ iα)).elim)
  have mapOld i k f (kα : M.mem k α) : It_map_d G' i k f ↔ It_map_d G i k f :=
    (maps i k f).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ kα)).elim),Or.inl⟩
  obtain ⟨c₀,D₀,R₀,zc₀,root⟩ := diag.model_l Z (diag.order.bound z ξ (diag.map_bound_l Z zp)).1
  have rootMap := diag.elementary z ξ p c₀ D₀ R₀ c X R zp zc₀ xc root src
  have newSteps : Il_input_successors_d Z ω β Q' G' z κ₀ J₀ H' := by
    refine ⟨hfun,fun i k hi sk => ?_⟩
    rcases split i hi with iα | eq
    · have kα := diag.order.ordinal.transitive i iα k sk.predecessor_mem
      obtain ⟨V,iv,step⟩ := steps.2 i k iα sk
      exact ⟨V,(filters i V).mpr (.inl ⟨iα,iv⟩),fun p κ J c C R d B S f zp pk pj kc src id dst kf =>
        step p κ J c C R d B S f ((mapOld z k p kα).mp zp) pk pj (mOld k c kα kc) src
          (mOld i d iα id) dst ((mapOld k i f iα).mp kf)⟩
    · subst i
      have eq : k = ξ := by
        rcases (hα k).mp sk.predecessor_mem with kξ | eq
        · rcases (sk ξ).mp hα.predecessor_mem with ξk | eq
          · exact (KP.mem_irrefl_d kp ξ ((diag.order.ordinal.mem hα.predecessor_mem).transitive k kξ ξ ξk)).elim
          · exact (Z.1.eq_of_same_members ξ k eq).symm
        · exact Z.1.eq_of_same_members k ξ eq
      subst k
      refine ⟨U,(filters α U).mpr (.inr ⟨rfl,rfl⟩),?_⟩
      intro r ζ K a C A b B V f zr kr jr ka sa ib sb jf
      have eR := diag.map_unique_l Z ((mapOld z ξ r hα.predecessor_mem).mp zr) zp
      subst r
      have eκ := rootMap.1.1.1.2 κ₀ ζ κ kr kκ
      have eJ := rootMap.1.1.1.2 J₀ K J jr jJ
      have eC := diag.model_function.2 ξ a c (mOld ξ a hα.predecessor_mem ka) xc
      have eB := ((models α b).mp ib).elim (fun old => (no ((diag.model_domain α).mpr ⟨b,old⟩)).elim) And.right
      have ej := new.map_unique_l Z jf edge
      subst ζ K a b f
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I sa src
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I sb dst
      exact succ
  have newLimits : Il_input_limits_d Z β Q' G' := by
    intro i a B S hi lim ia sa y yB
    rcases split i hi with iα | eq
    · obtain ⟨k,ki,f,x,kf,xy⟩ := limits i a B S iα lim (mOld i a iα ia) sa y yB
      exact ⟨k,ki,f,x,(mapOld k i f iα).mpr kf,xy⟩
    · subst i
      obtain ⟨k,kα,ξk⟩ := lim.2.2 ξ hα.predecessor_mem
      rcases (hα k).mp kα with kξ | eq
      · exact (KP.mem_irrefl_d kp ξ ((lim.1.mem hα.predecessor_mem).transitive k kξ ξ ξk)).elim
      · exact (KP.mem_irrefl_d kp ξ ((Z.1.eq_of_same_members k ξ eq) ▸ ξk)).elim
  refine ⟨β,T',Q',G',H',hβ,new,?_,newSteps,newLimits,models,mapOld,filters,
    (models α d).mpr (.inr ⟨rfl,rfl⟩),edge⟩
  intro i k kβ ik
  rcases split k kβ with kα | eq
  · exact (order i k).mpr (.inl (linear i k kα ik))
  · subst k
    rcases (hα i).mp ik with iξ | eq
    · exact (order i α).mpr (.inr ⟨rfl,.inr (linear i ξ hα.predecessor_mem iξ)⟩)
    · exact (order i α).mpr (.inr ⟨rfl,.inr (Z.1.eq_of_same_members i ξ eq ▸
        diag.order.refl ξ hα.predecessor_mem)⟩)

end YesMetaZFC.SetTheory.Pmax
