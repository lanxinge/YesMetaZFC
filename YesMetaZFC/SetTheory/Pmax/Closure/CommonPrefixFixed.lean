import YesMetaZFC.SetTheory.Pmax.Closure.CommonSeed

/-! # 同一共同坍塌固定原档案的严格早期传递载体 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 工作行内可数的旧传递域及全部成员，由实际共同常值图逐点固定。 -/
theorem cl_common_counted_fixed_l {ω δ X U R G c P C T V e j A m : M.Domain}
    (hw : M.IsOmega ω) (cover : Cl_work_cover_d Z ω δ X) (kp : Cl_kp_cover_d Z X)
    (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (tail : ∃ H, M.mem H U ∧ ∀ i, M.mem i H → M.mem ω i) (ord : M.IsOrdinal δ) (ωδ : M.mem ω δ)
    (δX : M.mem δ X) (aX : M.mem A X) (mX : M.mem m X)
    (count : M.IsSetInjectionFromTo I m A ω) (tr : M.TransitiveSet A)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R c G P C T) (iso : Wc_iso_d C T V e)
    (read : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e) :
    Rd_entry_d A A j ∧ ∀ x, M.mem x A → Rd_entry_d x x j := by
  obtain_dep ⟨g,gX,gf,gc⟩ := cl_constant_cover_l Z kp δX aX
  have gg := (pool g).mpr ⟨gX,gf⟩
  obtain_dep ⟨q,qC,gq⟩ := model.map.projection.2.2 g gg
  have cA : Cl_const0_d δ G P A q := ⟨g,gg,gq,fun i hi => (gc i A).mpr ⟨hi,rfl⟩⟩
  obtain_dep ⟨D,F,below,old,entry⟩ := cl_constant_section_l Z hw cover u.base u.proper sub norm tail ord ωδ
    rel δX aX mX count tr pool model gq gc
  have init : Cl_initial_d D C T := by
    refine ⟨fun x hx => ((below x).mp hx).1,fun x xd y yc yx => ?_⟩
    obtain_dep ⟨a,ha,_⟩ := old.function.2.1 x xd
    obtain_dep ⟨g',q',D',g'q',gc',below',init',_⟩ := cl_member_row_l Z kp u.base rel pool model δX aX tr ⟨a,ha⟩
    have cA' : Cl_const0_d δ G P A q' := ⟨g',model.map.projection.input_mem_of_pairMember g'q',g'q',
      fun i hi => (gc' i A).mpr ⟨hi,rfl⟩⟩
    have eq := cl_const_unique_l K model.map cA cA'
    have eq' := Z.1.eq_of_same_members D D' fun t => (below t).trans (eq.symm ▸ below' t).symm
    exact eq'.symm ▸ init'.2 x (eq' ▸ xd) y yc yx
  obtain_dep ⟨qe,keep⟩ := cl_collapse_section_l Z (R := T) ⟨q,qC⟩
    ⟨fun _ h => h,fun _ _ _ h _ => h⟩ iso init old ⟨q,qC⟩ qC below
  refine ⟨(read A A).mpr ⟨aX,q,cA,qe⟩,fun x xa => ?_⟩
  obtain_dep ⟨r,_,rx⟩ := old.onto x xa
  obtain_dep ⟨_,_,f,fr,hit⟩ := (entry r x).mp rx
  obtain_dep ⟨W,_,_,into,own,trW,_,_,_⟩ := kp [A] (by simpa using aX)
  exact (read x x).mpr ⟨into x (trW A (own A (by simp)) x xa),r,
    ⟨f,model.map.projection.input_mem_of_pairMember fr,fr,hit⟩,keep r x rx⟩

variable (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z₀)

/-- 原下降链中每份档案的严格早期阶段，载体及其中的全部点在共同坍塌中固定。 -/
theorem Cl_limit_row_table_d.archive_carriers_fixed_l
    {ω Ω z δ a E F N J X U R G c P C T V e j i l Y W L J₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I₀ E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (avoid : ∀ A, M.mem A J₀ → ¬ M.mem A U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I₀ δ X U R c G P C T) (iso : Wc_iso_d C T V e)
    (read : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e)
    (il : M.mem i l) (iy : Rd_entry_d i Y N) (ij₀ : Rd_entry_d i L J)
    (lw : Rd_entry_d l W N) (lj : Rd_entry_d l J₀ J) :
    ∃ p r, ∃ _root : Co_pmax_condition_d Z₀ ω Ω z p, ∃ v : Fin 19 → M.Domain,
      Rd_entry_d i p E ∧ M.mem r W ∧ Rt_tuple_d v r ∧ Cl_limit_record_d ω z δ a p v ∧ v 12 = Y ∧ v 15 = L ∧
      ∀ t b D S, M.mem t δ → Rd_entry_d t b (v 3) → Smdl_d I₀ b D S →
        Rd_entry_d D D j ∧ ∀ x, M.mem x D → Rd_entry_d x x j := by
  obtain_dep ⟨_,_,_,p,r,v,ip,hc,rW,tuple,cert,vy,vj⟩ := h.link il iy ij₀ lw lj
  obtain_dep ⟨p',root,_,_,ip',_,_,_,_,_⟩ := h.row i Y L iy ij₀
  have pp := ef.2 i p' p ip' ip
  subst p'
  obtain_dep ⟨d,S,Q,work,sep,wW,nw,height⟩ := h.theory l W J₀ lw lj
  have lω := (h.models.2 l).mpr ⟨W,lw⟩
  have into : M.MemberSubset W X := fun x hx => (h.union x).mpr ⟨l,lω,W,lw,hx⟩
  have own := Rt_tuple_d.members_l tuple work.transitive rW
  have count := (cl_archive_early_count_l Z₀ wf hw zero root cert work own hc work.kappa_mem wW sep nw height).1
  obtain ⟨ωδ,tail⟩ := cl_work_omega_tail_l Z₀ hw work wW nw height into u avoid
  obtain ⟨_,r₀⟩ := root.row_l Z₀ wf hw
  obtain_dep ⟨_,succ,_,_,_,_,_,_,_,eval⟩ := cl_limit_record_read_l Z₀ hw root r₀ cert
  refine_pack ⟨p,r,root,v,ip,rW,tuple,cert,vy,vj,fun t b D S td tb sm => ?_⟩
  obtain_dep ⟨A,_,R',_,chart,_⟩ := eval.2.1 t ((succ t).mpr (.inl td)) b (eval.1.2.1.bound_l tb).2 tb
  obtain_dep ⟨tr,sm'⟩ := (co_member0_iff_l (ZF.modelsKP Z₀)).mp chart
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I₀ sm sm'.1
  have bW := (rd_entry_transitive_l work.transitive (own 3) tb).2
  have dW := (sm.1.mem_l M work.transitive bW).1
  obtain_dep ⟨f,fW,fn⟩ := count t b D S td tb sm
  exact cl_common_counted_fixed_l Z₀ hw (cl_work_cover_chain_l CM hw h) (h.kp_cover_l CM hw) u sub norm tail
    work.limit.1 ωδ (into δ work.kappa_mem) (into D dW) (into f fW) fn tr rel pool model iso read

end YesMetaZFC.SetTheory.Pmax
