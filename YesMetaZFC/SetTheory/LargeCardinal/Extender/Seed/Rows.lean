import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Cylinder

/-! # 把可数族逐项提升到递增长度的支撑
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e S j d d' f P i x a r A n z t h D F p α : M.Domain}
variable {B L s T U G K : M.Domain}

variable (e : Extensional M) in
/-- 第 n 行同时记录正性和前驱坐标的要求，零行没有前驱。 -/
set_predicate Eo_row_d / eo_row_m (ω d L F G f z n A) in M using e :=
  ⟪Eg_arity_d(d,n,A) ∧ (∃ a, Fn0_d(n,L,a) ∧ a ⊆ f ∧ Eg_hit_d(F,a,A)) ∧
    ∀ i ∈ ω, Formula.satisfies_isSuccessor_iff(n,i) → ∀ B, rd_entry0_sat_l(i,B,G) →
      ∀ s ∈ A, ∃ x ∈ B, rd_entry0_sat_l(z,x,s)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (seed : Ed_filter_d I j d d U)
include Z oa lx emb crit seed
variable (hw : M.IsOmega ω) (trace : Eg_trace_d ω d L X j F)
    (sub : M.MemberSubset L d')
include hw trace sub

/-- 取共同坐标列的第 n 段。后继位使用指定柱集，无前驱时用整个有限幂。 -/
theoremₛ Ed_filter_d.row_l (zero : ∀ x, ¬ M.mem x z) (line : M.IsSetInjectionFromTo I f ω L)
    (mark : Rd_entry_d z d f) (fg : Fn0_d ω U G) (nw : M.mem n ω) :
    ∃ A, M.mem A X ∧ Eo_row_d ω d L F G f z n A := by
  obtainₛ a,res := ⟪f ↾ n⟫ using I
  have fn := res.isSetFunctionFromTo line.1 ((hw.isOrdinal k).transitive _ nw)
  have inj : Co_inj0_d n L a := (co_inj0_iff_l k).mpr
    ⟨fn,fun i r x ix rx => line.2 _ _ _ ((res.2 _ _).mp ix).2 ((res.2 _ _).mp rx).2⟩
  have af : M.MemberSubset a f := by
    intro p pa
    haveₛ⟨i,x,tag,ix⟩ := res.1.mem_iff_pairMember.mp pa
    exact line.1.1.1.mem_iff_pairMember.mpr ⟨i,x,tag,((res.2 _ _).mp ix).2⟩
  by_cases succ : ∃ i, M.mem i ω ∧ M.SuccessorOf n i
  · haveₛ⟨i,iw,s⟩ := succ
    have zn := (hw.members_areOrdinals k _ nw).empty_mem_of_nonempty k ⟨i,s.predecessor_mem⟩ zero
    have zd := crit.ordinal.empty_mem_of_nonempty k (crit.limit_l Z emb).2.1 zero
    haveₛ⟨B,bu,ib⟩ := fg.2.1 i iw
    haveₛ⟨A,ax,ar,pos,all⟩ := seed.cylinder_l Z oa lx emb crit hw trace sub nw inj zd
      ((res.2 _ _).mpr ⟨zn,mark⟩) bu
    refine ⟨A,ax,ar,⟨a,inj.1,af,pos⟩,?_⟩
    intro r _ t D rd
    obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 (hw.members_areOrdinals k _ iw) s t
    exact (fn0_function_l k fg).1.2 _ _ _ ib rd ▸ all
  have src := ja_generated_source_l Z hw oa lx crit.source
  haveₛ⟨S,T,sx,sp,st,new⟩ := src.spaces_l Z hw emb crit.image nw
  have ar : Eg_arity_d d n S := fun s ss => (sp _).mp ss
  exact ⟨S,sx,ar,⟨a,inj.1,af,(trace _ nw _ inj _ sx).mpr
    ⟨ar,T,st,(new a).mpr (inj.1.mono_target_l sub)⟩⟩,fun _ h t => (succ ⟨_,h,t⟩).elim⟩

end YesMetaZFC.SetTheory.LargeCardinal
