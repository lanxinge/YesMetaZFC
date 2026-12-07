import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessor
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationGenericSyntax
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationCopyPull
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember

/-! # 原理想泛型超幂及指定后继箭头的一阶证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate_rule il_rel_ultrafilter := FilterZF.rel_ultra_sat_l

section
variable (I : kpair_convention_l.Interpretation M)

/-- 坐标覆盖全部内部指标。超滤和代表族分别精确记录原滤子的子集迹和源所拥有的函数。 -/
set_predicate Il_rel_ultra_d / il_rel_ultra_m (ω c X R κ H E t A U a F p B T j) in M using I, (Extensional M) :=
  ⟪fn0_sat_l(E,X,t) ∧
    (∀ s x, rd_entry0_sat_l(s,x,t) → rd_entry0_sat_l(x,κ,R)) ∧
    (∀ x, rd_entry0_sat_l(x,κ,R) → ∃ s, rd_entry0_sat_l(s,x,t)) ∧
    (∀ V, V ∈ A ↔ ∃ x ∈ X, rt_trace_sat_l(E,t,R,x,V)) ∧
    il_rel_ultrafilter(E,A,U) ∧
    (∀ V, V ∈ U ↔ ∃ x ∈ H, rt_trace_sat_l(E,t,R,x,V)) ∧
    rc_family_sat_l(X,R,E,κ,t,F) ∧ rp_model_sat_l(E,X,U,R,a,F,p,B,T) ∧
    smap_sat_l(ω,c,a,X,B,j) ∧
    ∀ x y, rd_entry0_sat_l(x,y,j) ↔
      x ∈ X ∧ (∃ f ∈ F, rs_const_sat_l(E,x,f) ∧ rd_entry0_sat_l(f,y,p))⟫

/-- 保留给定的目标及其原箭头。归一化商到给定表示的同构也由实际图记录。 -/
set_predicate Il_succ_d / il_succ_m (ω c X R κ J H a₀ B₀ T₀ j₀) in M using I, (Extensional M) :=
  ⟪∃ q E t A U a F p B T j ν,
    Il_pos_generic_d(X,R,κ,J,q,H) ∧ Il_rel_ultra_d(ω,c,X,R,κ,H,E,t,A,U,a,F,p,B,T,j) ∧
    Smdl_d(a₀,B₀,T₀) ∧ Formula.satisfies_isBijectionFromTo_iff(ν,B,B₀) ∧
    smap_sat_l(ω,a,a₀,B,B₀,ν) ∧ It_comp_d(j,ν,j₀)⟫

end

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 对象语言中的商证书恢复全部内部公式码的 Łoś 等式。 -/
theorem il_rel_ultra_read_l {ω c X R κ H E t A U a F p B T j : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (k : M.mem κ X)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (unif : Sc_uniform_d I ω X R κ)
    (h : Il_rel_ultra_d I ω c X R κ H E t A U a F p B T j) :
    Fn0_d E X t ∧ (∀ s x, Rd_entry_d s x t → Rd_entry_d x κ R) ∧
    (∀ x, Rd_entry_d x κ R → ∃ s, Rd_entry_d s x t) ∧
    FilterZF.Rel_ultra_d E A U ∧ (∀ V, M.mem V U ↔ ∃ x, M.mem x H ∧ Rt_trace_d I E t R x V) ∧
    Il_rel_ult_d Z ω E t U src k a F p B T j := by
  obtain_dep ⟨ft,bd,onto,source,ultra,trace,rep,model,map,rows⟩ := h
  let N := smdl_structure_l I (R := R) src.2.1
  let d : N.Domain := ⟨κ,k⟩
  have repr := (rc_family_native_l I src.2.1 kp.1 d ft).mp rep
  have family : Il_rel_family_d (E := E) (t := t) Z src k F := fun g =>
    (repr g).trans (and_congr_right fun fg => exists_congr fun _ => exists_congr fun f =>
      and_congr_right fun _ => (rc_graph_native_l I src.2.1 kp.1 ft fg f).symm)
  have ext : Rf_ext_d I X R := fun x hx y hy eq => congrArg Subtype.val
    (kp.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun z => eq z.val z.property))
  exact_pack ⟨ft,bd,onto,ultra,trace,⟨family,model,map,rows,fun _ K _ _ _ codes hk hs hv ev hz =>
    rc_satisfies_l Z hw src ext th d unif ft bd (show Rt_source_d I X R E t A from source)
      ultra repr model (E := K) hk codes hs hv ev hz⟩⟩

/-- 归档时只保存实际超幂数据。全内部 Łoś 等式由相同的代表族重新读取。 -/
theorem Il_rel_ult_d.archive_l {ω c X R κ H E t A U a F p B T j : M.Domain}
    {src : Smdl_d I c X R} {k : M.mem κ X}
    (h : Il_rel_ult_d Z ω E t U src k a F p B T j)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (ft : Fn0_d E X t) (bd : ∀ s x, Rd_entry_d s x t → Rd_entry_d x κ R)
    (onto : ∀ x, Rd_entry_d x κ R → ∃ s, Rd_entry_d s x t)
    (source : Rt_source_d I X R E t A) (ultra : FilterZF.Rel_ultra_d E A U)
    (trace : ∀ V, M.mem V U ↔ ∃ x, M.mem x H ∧ Rt_trace_d I E t R x V) :
    Il_rel_ultra_d I ω c X R κ H E t A U a F p B T j := by
  let N := smdl_structure_l I (R := R) src.2.1
  let d : N.Domain := ⟨κ,k⟩
  have rep := (rc_family_native_l I src.2.1 kp.1 d ft).mpr fun g =>
    (h.family g).trans (and_congr_right fun fg => exists_congr fun _ => exists_congr fun f =>
      and_congr_right fun _ => rc_graph_native_l I src.2.1 kp.1 ft fg f)
  exact_pack ⟨ft,bd,onto,source,ultra,trace,rep,h.model,h.elementary,h.rows⟩

/-- 归一化商的常值图与实际换码复合，精确给出输入箭头的初等性。 -/
theorem Il_succ_d.arrow_l {ω c X R κ J H a₀ B₀ T₀ j₀ : M.Domain}
    (h : Il_succ_d I ω c X R κ J H a₀ B₀ T₀ j₀) :
    Smdl_d I a₀ B₀ T₀ ∧ Smap_d I ω c a₀ X B₀ j₀ := by
  obtain_dep ⟨q,E,t,A,U,a,F,p,B,T,j,ν,gen,power,pres,b,e,comp⟩ := h
  obtain_dep ⟨l,el,cl⟩ := it_comp_elementary_l Z power.2.2.2.2.2.2.2.2.1 e
  exact ⟨pres,It_comp_d.unique_l Z.1 cl comp ▸ el⟩

end YesMetaZFC.SetTheory.Pmax
