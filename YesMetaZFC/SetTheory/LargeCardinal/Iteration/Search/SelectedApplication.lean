import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.IndexSelection
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.FrameUnion

/-! # 按旧行计算前驱并构造有索引约束的超幂后继
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S d d' f i x a b A V n z h H D F F' q : M.Domain}
variable {p α β C J L Q T U G N ξ T' S₀ R₀ L' G' T₀ R' p' O : M.Domain}

/-- 所有节点用真实隶属关系呈示。后继的前驱选取与行号约束都只读已有操作列。 -/
structure Itp_tree_d (Z : M.Models ZF) (ω c α T O G R : M.Domain) : Prop where
  tree : It_tree_d Z ω c α T O G R
  models : ∀ i e, Rd_entry_d i e O → It_mem_d (kp_pair_l (ZF.modelsKP Z)) e
  selected : Itp_selected_parent_d ω α T O G R
  indexed : Itp_indexed_d ω T O G R

theoremₛ itp_root_l (Z : M.Models ZF) (ready : It_source_d Z ω c)
    (literal : It_mem_d (kp_pair_l (ZF.modelsKP Z)) c) :
    ∃ z α T O G, (∀ x, ¬ M.mem x z) ∧ M.SuccessorOf α z ∧ Itp_tree_d Z ω c α T O G z ∧
      ∀ d L N, Itp_admit_d ω T O G z z N d L := by
  haveₛ⟨z,α,T,O,G,empty,succ,tree⟩ := it_root_l Z ready
  refine ⟨z,α,T,O,G,empty,succ,⟨tree,?_,Itp_selected_parent_d.empty_l empty,
    Itp_indexed_d.empty_l empty⟩,fun _ _ _ x xz => (empty x xz).elim⟩
  intro i e ie
  have ia := (tree.diagram.model_domain _).mpr ⟨e,ie⟩
  have eq := ((succ i).mp ia).elim (fun h => (empty i h).elim) (Z.1.eq_of_same_members _ _)
  subst i
  exact tree.diagram.model_function.2 _ _ _ (tree.root _ empty) ie ▸ literal

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (stage : Itp_tree_d Z ω c α T O G R)
include stage
variable (succ : M.SuccessorOf α ξ) (xa : Rd_entry_d ξ a O) (mn : Smem_d I a N S)
    (loc : It_local_d I ω N S d L F) (check : Itp_admit_d ω T O G R ξ N d L)
include succ xa mn loc check

/-- 直接从当前末节点的内部扩张子计算前驱，并尝试无下降的实际作用。
两处的测试域若不同，就给出一项不一致的有限幂子集。若商不良基，则给出下降列。 -/
theoremₛ Itp_tree_d.apply_l :
    ∃ i b V Q, Itp_parent_d ω T O G R ξ d i ∧ Rd_entry_d i b O ∧ Smem_d I b V Q ∧
    ((∃ n D A, M.mem n ω ∧ Ep_space_d d n D ∧ M.MemberSubset A D ∧ ¬ (M.mem A N ↔ M.mem A V)) ∨
    (∃ J U H A p T₀ R₀ q e C S₀ f, Ep_system_d I ω d L V Q F J U H A p T₀ R₀ ∧
      Di_limit_d A p T₀ R₀ q C S₀ ∧ Smdl_d I e C S₀ ∧ Fn0_d ω C f ∧ Wf_desc_d S₀ f) ∨
    ∃ β T' O' G' R' e h p, Itp_tree_d Z ω c β T' O' G' R' ∧
      It_extension_d α ξ i T O G R β T' O' G' R' ∧
      Rd_entry_d α e O' ∧ It_map_d G' i α h ∧ It_ultra_d I ω d L F b e h ∧
      Rd_entry_d ξ p R' ∧ It_payload_d p d L F) := by
  obtain ⟨tree,models,sel,idx⟩ := stage
  have oa := tree.diagram.order.ordinal
  haveₛ⟨i,chosen⟩ := itp_parent_l Z ω T O G R d (oa.mem succ.predecessor_mem)
  have ia := chosen.1.elim (fun eq => eq.symm ▸ succ.predecessor_mem)
    fun h => oa.transitive _ succ.predecessor_mem _ h.1
  haveₛ⟨b,ib⟩ := (tree.diagram.model_domain i).mp ia
  haveₛ⟨V,Q,_,mv,parent⟩ := (tree.sources _ _ ib).mem_l Z (models _ _ ib)
  refine ⟨i,b,V,Q,chosen,ib,mv,Classical.or_iff_not_imp_left.mpr ?_⟩
  intro match'
  have agree : Ea_agree_d ω d N V := fun n D A nw sp sub =>
    Classical.byContradiction fun miss => match' ⟨n,D,A,nw,sp,sub,miss⟩
  haveₛ⟨_,_,_,code,owner⟩ := (tree.sources _ _ xa).mem_l Z (models _ _ xa)
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mn.1 code.1
  have od := (loc.ordinals_l k owner.transitive owner.code).1
  have ⟨_,dn,_,_,pre⟩ := (it_local_mem_l I owner.code).mp loc
  simp only [ex_short_m,ex_pre_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff] at pre
  haveₛ⟨_,own⟩ := owner.rebase_l dn (od.transitive _ pre.1.2.2.1)
    (sc_ordinal_small_l Z tree.omega owner.transitive mn owner.theory dn od)
  haveₛ⟨_,source⟩ := agree.subset_l.alphabet_l Z own parent od
  haveₛ⟨J,U,H,A,p,T₀,R₀,q,e,C,S₀,sys,lim,model,elem⟩ := loc.apply_l CM source own agree
  refine Classical.or_iff_not_imp_left.mpr ?_
  intro good
  have wf := wf_of_no_desc_l Z (ZFC.dc_l I CM tree.omega) (X := C) (R := S₀)
    fun f fn bad => good ⟨J,U,H,A,p,T₀,R₀,q,e,C,S₀,f,sys,lim,model,fn,bad⟩
  have fs := own.read_source_l Z
  have measures := (loc.measures_l Z own.omega fs own.code own.theory).transfer_l agree
  have coh := (loc.coherent_l Z fs own.code).transfer_l Z agree
  have built : Ep_limit_d Z ω d L V Q F := ⟨J,U,H,A,p,T₀,R₀,q,e,C,S₀,sys,lim,model,wf,elem,
    ep_collapse_l Z source measures sys lim model elem wf⟩
  haveₛ⟨e',h,ultra,next⟩ := it_ultra_exists_l Z mv built
  haveₛ⟨p',pay,active⟩ := ultra.active_l Z fs mn own.theory source mv loc agree measures coh
  haveₛ⟨β,T',O',G',R',new,ext,ae,arrow,xp,_⟩ := it_apply_l Z active tree succ xa ib next
  have sel' := (ext.selection_l Z tree new succ ia sel xp).mpr (by
    intro d' L' F' other
    obtain ⟨rfl,rfl,rfl⟩ := pay.unique_l other
    exact chosen)
  have idx' := (ext.indexed_l Z tree new idx xp xa mn.1.1).mpr (by
    intro d' L' F' other
    obtain ⟨rfl,rfl,rfl⟩ := pay.unique_l other
    exact check)
  have literal := ext.membership_l Z tree new models ae (ultra.target_mem_l Z)
  exact ⟨β,T',O',G',R',e',h,p',⟨new,literal,sel',idx'⟩,ext,ae,arrow,ultra,xp,pay⟩

end YesMetaZFC.SetTheory.LargeCardinal
