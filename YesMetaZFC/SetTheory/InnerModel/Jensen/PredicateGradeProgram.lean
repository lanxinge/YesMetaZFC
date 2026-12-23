import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeRelation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 存在块的统一查询列
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d i x a r n t p u v w B s ρ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R)
local_alias "M₁" => smdl_structure_l I (R := R) hs.1.2.1
include Z hs

/-- 将理论条目按“程序号、槽号、固定赋值”和一份表输入拆开，再执行该程序。
查询列 t 与程序和表的内容均无关。 -/
theoremₛ rg_column_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X) :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t
      (fun x u => ∃ p v a i s, KPair_d M u p v ∧ Rd_triple_d p a i s ∧ Rs_run_d hs x v a i s) := by
  haveₛ⟨d,dx⟩ := hs.1.2.1
  let tag : Formula 1 7 := set! (p v a i s _ u)
    ⟪⌜kpair0_m⌝ₚ(u,p,v) ∧ ⌜rd_triple0_m⌝ₚ(p,a,i,s)⟫
  have dt : tag.IsDelta0 := .conj (kpair0_delta_l ..) (rd_triple0_delta_l ..)
  have ct : tag.FreeClosed := by closedₛ
  let arg : Fin 5 → Fin 7 := fun j => [5,1,2,3,4].get j
  haveₛ⟨ψ,pr,hc,read⟩ := pr_s1_guard_l (.pure dt) (pr_base_closed_l _ ct)
    (pr_swt_sigma1_l.bind_l fun j => .bound (arg j))
    ((Definitional.Formula.freeClosed_rename arg pr_swt_m).mpr pr_swt_closed_l)
  refine rth_query_l Z hw tr cl (cl.naturals_l Z hw dx) hs (φ := rt_exists_m 5 ψ)
    (pr.rt_exists_l (n := 5)) ((rt_exists_closed_l _).mpr hc) ?_
  intro ρ
  have eval (w : Fin 5 → M₁.Domain) :
      Formula.satisfies (rt_push_d ρ 5 w) ψ ↔
        (KPair_d M (ρ.bound 1).val (w 0).val (w 1).val ∧
         Rd_triple_d (w 0).val (w 2).val (w 3).val (w 4).val) ∧
        Rs_run_d hs (ρ.bound 0).val (w 1).val (w 2).val (w 3).val (w 4).val := by
    refine (read _).trans (and_congr ((pr_base_sat_l I k hs tr _ _ dt).trans ?_) ?_)
    · exact (Formula.satisfies_conj_iff ..).trans (and_congr (kpair0_sat_l Z.1 ..) (rd_triple0_sat_l Z.1 ..))
    change Formula.satisfies (rt_push_d ρ 5 w) (pr_swt_m.rename arg) ↔ _
    rw [Formula.satisfies_rename]
    refine (rs_sat_iff_l hs pr_swt_closed_l _).symm.trans (iff_of_eq ?_)
    unfold Rs_run_d
    apply congrArg (Rs_sat_d hs pr_swt_m)
    rowₛ
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨w,ok⟩
    haveₛ⟨⟨uv,key⟩,run⟩ := (eval w).mp ok
    exact ⟨_,_,_,_,_,uv,key,run⟩
  rintro ⟨p,v,a,i,s,uv,key,run⟩
  obtain ⟨px,vx⟩ := uv.mem_l M tr (ρ.bound 1).property
  haveₛ⟨r,is',ar⟩ := id key
  obtain ⟨ax,rx⟩ := ar.mem_l M tr px
  obtain ⟨ix,sx⟩ := is'.mem_l M tr rx
  let w : Fin 5 → M₁.Domain := fun j => [⟨p,px⟩,⟨v,vx⟩,⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩].get j
  exact ⟨w,(eval w).mpr ⟨⟨uv,key⟩,run⟩⟩

end YesMetaZFC.SetTheory.InnerModel
