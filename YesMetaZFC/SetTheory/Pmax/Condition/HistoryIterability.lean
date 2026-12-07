import YesMetaZFC.SetTheory.Pmax.Condition.SeedCollapse
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step

section _merged_0_HistorySuccessor
/-! # 单模型历史的实际后继延长 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 保留原前缀的表项，把实际新值写在唯一新阶段。 -/
theorem co_table_append_l {α H U : M.Domain} (hf : M.IsSetFunction I H) :
    ∃ V, M.IsSetFunction I V ∧ ∀ i u, Rd_entry_d i u V ↔
      (M.mem i α ∧ Rd_entry_d i u H) ∨ (i = α ∧ u = U) := by
  obtain_dep ⟨A,cut⟩ := ZF.exists_restriction Z I H α
  obtain_dep ⟨p,pair⟩ := (I).total α U
  obtain_dep ⟨V,add⟩ := KP.exists_insert kp A p
  have read i u : Rd_entry_d i u V ↔ (M.mem i α ∧ Rd_entry_d i u H) ∨ (i = α ∧ u = U) := by
    constructor
    · rintro ⟨q,qu,qV⟩
      rcases (add q).mp qV with qa | rfl
      · exact .inl ((cut.2 i u).mp ⟨q,qu,qa⟩)
      · exact .inr (kpair_injective_l M qu pair)
    · rintro (old | ⟨rfl,rfl⟩)
      · obtain_dep ⟨q,qu,qa⟩ := (cut.2 i u).mpr old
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
  obtain_dep ⟨dst,map⟩ := succ.arrow_l Z
  obtain_dep ⟨β,T',Q',G',e,hβ,new,order,models,maps,edge⟩ := it_diagram_extend_l Z hw diag hα xc src dst map
  obtain_dep ⟨H',hfun,filters⟩ := co_table_append_l Z steps.1
  have no := KP.mem_irrefl_d kp α
  have split i (hi : M.mem i β) : M.mem i α ∨ i = α :=
    ((hβ i).mp hi).imp id (Z.1.eq_of_same_members i α)
  have mOld i a (iα : M.mem i α) : Rd_entry_d i a Q' → Rd_entry_d i a Q := fun h =>
    ((models i a).mp h).elim id (fun h => (no (h.1 ▸ iα)).elim)
  have mapOld i k f (kα : M.mem k α) : It_map_d G' i k f ↔ It_map_d G i k f :=
    (maps i k f).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ kα)).elim),Or.inl⟩
  obtain_dep ⟨c₀,D₀,R₀,zc₀,root⟩ := diag.model_l Z (diag.order.bound z ξ (diag.map_bound_l Z zp)).1
  have rootMap := diag.elementary z ξ p c₀ D₀ R₀ c X R zp zc₀ xc root src
  have newSteps : Il_input_successors_d Z ω β Q' G' z κ₀ J₀ H' := by
    refine ⟨hfun,fun i k hi sk => ?_⟩
    rcases split i hi with iα | eq
    · have kα := diag.order.ordinal.transitive i iα k sk.predecessor_mem
      obtain_dep ⟨V,iv,step⟩ := steps.2 i k iα sk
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
    · obtain_dep ⟨k,ki,f,x,kf,xy⟩ := limits i a B S iα lim (mOld i a iα ia) sa y yB
      exact_pack ⟨k,ki,f,x,(mapOld k i f iα).mpr kf,xy⟩
    · subst i
      obtain_dep ⟨k,kα,ξk⟩ := lim.2.2 ξ hα.predecessor_mem
      rcases (hα k).mp kα with kξ | eq
      · exact (KP.mem_irrefl_d kp ξ ((lim.1.mem hα.predecessor_mem).transitive k kξ ξ ξk)).elim
      · exact (KP.mem_irrefl_d kp ξ ((Z.1.eq_of_same_members k ξ eq) ▸ ξk)).elim
  refine_pack ⟨β,T',Q',G',H',hβ,new,?_,newSteps,newLimits,models,mapOld,filters,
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
end _merged_0_HistorySuccessor

section _merged_1_HistoryIterability
/-! # 普通可迭代性兑现带种子的同一个实际后继 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 普通可迭代性量化带原滤子表和原极限覆盖的实际历史，允许 Ω 末端。 -/
noncomputable def Co_iterable_d (ω Ω z c₀ κ₀ J₀ : M.Domain) : Prop :=
  ∀ α T Q G H, (∀ i, M.mem i α → i = Ω ∨ M.mem i Ω) →
    It_diagram_d I ω α T Q G → (∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T) →
    Rd_entry_d z c₀ Q → Il_input_successors_d Z ω α Q G z κ₀ J₀ H → Il_input_limits_d Z α Q G →
    ∀ i b B S, Rd_entry_d i b Q → ∀ dst : Smdl_d I b B S,
      WellFounded (smdl_structure_l I (R := S) dst.2.1).mem

theorem co_internal_wf_l {b B S : M.Domain} (dst : Smdl_d I b B S)
    (wf : WellFounded (smdl_structure_l I (R := S) dst.2.1).mem) : Wf_rel_d B S := by
  classical
  intro A sub ne
  obtain_dep ⟨x,xA⟩ := ne
  let N := smdl_structure_l I (R := S) dst.2.1
  have minimum (x : N.Domain) :
      M.mem x.val A → ∃ y, M.mem y A ∧ ∀ t, M.mem t A → ¬ Rd_entry_d t y S := by
    induction x using wf.induction with
    | h x ih =>
      intro xA
      by_cases h : ∃ t, M.mem t A ∧ Rd_entry_d t x.val S
      · obtain_dep ⟨t,tA,tx⟩ := h
        exact ih ⟨t,sub t tA⟩ tx tA
      · exact ⟨x.val,xA,fun t tA tx => h ⟨t,tA,tx⟩⟩
  exact minimum ⟨x,sub x xA⟩ xA

/-- 用原始后继延长见证触发普通可迭代性，再用同一滤子和坍塌箭头产生传递前缀。 -/
theorem co_history_seed_successor_l
    {ω Ω α ξ T Q G z c₀ κ₀ J₀ H p κ J D c R P A : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (oΩ : M.IsOrdinal Ω) (αΩ : M.mem α Ω)
    (iterable : Co_iterable_d Z ω Ω z c₀ κ₀ J₀)
    (hα : M.SuccessorOf α ξ) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (limits : Il_input_limits_d Z α Q G)
    (zc : Rd_entry_d z c₀ Q) (zp : It_map_d G z ξ p) (kκ : Rd_entry_d κ₀ κ p) (jJ : Rd_entry_d J₀ J p)
    (xc : Rd_entry_d ξ c Q) (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (count : M.CardinalLessOrEqual I D ω) (κD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D)
    (lim : M.IsLimitOrdinal κ) (bound : Id_bounded_d κ J)
    (th : Sc_theory_d I ω D R) (unif : Sc_uniform_d I ω D R κ)
    (power : FilterZF.Source_d D κ P)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (normal : Id_normal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (ap : M.mem A P) (aj : ¬ M.mem A J) :
    ∃ β T' Q' G' H' U Y a S j κ', M.SuccessorOf β α ∧ It_diagram_d I ω β T' Q' G' ∧
      (∀ i k, M.mem k β → M.mem i k → Rd_entry_d i k T') ∧
      Il_input_successors_d Z ω β Q' G' z κ₀ J₀ H' ∧ Il_input_limits_d Z β Q' G' ∧
      (∀ i b, Rd_entry_d i b Q' ↔ Rd_entry_d i b Q ∨ (i = α ∧ b = a)) ∧
      (∀ i k f, M.mem k α → (It_map_d G' i k f ↔ It_map_d G i k f)) ∧
      (∀ i u, Rd_entry_d i u H' ↔ (M.mem i α ∧ Rd_entry_d i u H) ∨ (i = α ∧ u = U)) ∧
      Rd_entry_d α a Q' ∧ It_map_d G' ξ α j ∧ M.mem A U ∧
      M.TransitiveSet Y ∧ Smem_d I a Y S ∧ M.CardinalLessOrEqual I Y ω ∧
      Rd_entry_d κ κ' j ∧ M.mem κ κ' ∧ (∀ x, M.mem x κ → Rd_entry_d x x j) ∧
      ∀ B y, M.mem B P → Rd_entry_d B y j → (M.mem κ y ↔ M.mem B U) := by
  obtain_dep ⟨q,U,t,o,F,π,B,S,j,d,aU,bcount,raw,archive,succ,coord⟩ :=
    co_seed_raw_successor_l Z hw dc tr src kD count κD pD jD lim bound th unif power ideal normal ap aj
  obtain_dep ⟨γ,T₀,Q₀,G₀,H₀,hγ,orig,lin,st,lm,qr,_,_,ao,_⟩ :=
    co_history_add_successor_l Z hw hα diag linear steps limits zp kκ jJ xc src.1 succ
  have bounded i (iγ : M.mem i γ) : i = Ω ∨ M.mem i Ω := .inr
    (((hγ i).mp iγ).elim (oΩ.transitive α αΩ i) (fun eq => (Z.1.eq_of_same_members i α eq).symm ▸ αΩ))
  have wf := iterable γ T₀ Q₀ G₀ H₀ bounded orig lin ((qr z c₀).mpr (.inl zc)) st lm α o B S ao
    (succ.arrow_l Z).1
  obtain_dep ⟨Y,a,S₁,j₁,κ',trY,sy,cy,mj,step,kj,klt,fix,read⟩ :=
    co_seed_collapse_l Z hw tr src κD lim.1 bcount raw archive coord (co_internal_wf_l Z (succ.arrow_l Z).1 wf)
  obtain_dep ⟨β,T',Q',G',H',hβ,out,ln,st',lm',qr',gr',hr',aq,jg⟩ :=
    co_history_add_successor_l Z hw hα diag linear steps limits zp kκ jJ xc src.1 step
  exact_pack ⟨β,T',Q',G',H',U,Y,a,S₁,j₁,κ',hβ,out,ln,st',lm',qr',gr',hr',aq,jg,aU,trY,sy,cy,kj,klt,fix,read⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_HistoryIterability
