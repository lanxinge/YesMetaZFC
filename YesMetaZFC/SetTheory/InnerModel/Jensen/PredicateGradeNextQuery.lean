import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryImage

/-! # 把任意实参的问题压到固定序数槽
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d i x a n t p u v w B s ρ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R)
local_alias "M₁" => smdl_structure_l I (R := R) hs.1.2.1
include Z hs

/-- 将查询对象也编入参数。这样即使 x 不在低序数域，
仍能用 ω 上的一条固定记录判定这个问题。 -/
theoremₛ rg_sentence_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X) :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t
      (fun _ u => ∃ p v x a i s, KPair_d M u p v ∧ Se_quad_d p x a i s ∧ Rs_run_d hs x v a i s) := by
  haveₛ⟨d,dx⟩ := hs.1.2.1
  let tag : Formula 1 8 := set! (p v x a i s _ u)
    ⟪⌜kpair0_m⌝ₚ(u,p,v) ∧ ⌜se_quad_m⌝ₚ(p,x,a,i,s)⟫
  have dt : tag.IsDelta0 := .conj (kpair0_delta_l ..) (se_quad_delta_l ..)
  have ct : tag.FreeClosed := by closedₛ
  let arg : Fin 5 → Fin 8 := fun j => [2,1,3,4,5].get j
  haveₛ⟨ψ,pr,hc,read⟩ := pr_s1_guard_l (.pure dt) (pr_base_closed_l _ ct)
    (pr_swt_sigma1_l.bind_l fun j => .bound (arg j))
    ((Definitional.Formula.freeClosed_rename arg pr_swt_m).mpr pr_swt_closed_l)
  refine rth_query_l Z hw tr cl (cl.naturals_l Z hw dx) hs (φ := rt_exists_m 6 ψ)
    (pr.rt_exists_l (n := 6)) ((rt_exists_closed_l _).mpr hc) ?_
  intro ρ
  have eval (w : Fin 6 → M₁.Domain) :
      Formula.satisfies (rt_push_d ρ 6 w) ψ ↔
        (KPair_d M (ρ.bound 1).val (w 0).val (w 1).val ∧
         Se_quad_d (w 0).val (w 2).val (w 3).val (w 4).val (w 5).val) ∧
        Rs_run_d hs (w 2).val (w 1).val (w 3).val (w 4).val (w 5).val := by
    refine (read _).trans (and_congr ((pr_base_sat_l I k hs tr _ _ dt).trans ?_) ?_)
    · exact (Formula.satisfies_conj_iff ..).trans (and_congr (kpair0_sat_l Z.1 ..) (se_quad_sat_l Z.1 ..))
    change Formula.satisfies (rt_push_d ρ 6 w) (pr_swt_m.rename arg) ↔ _
    rw [Formula.satisfies_rename]
    refine (rs_sat_iff_l hs pr_swt_closed_l _).symm.trans (iff_of_eq ?_)
    unfold Rs_run_d
    apply congrArg (Rs_sat_d hs pr_swt_m)
    rowₛ
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨w,ok⟩
    haveₛ⟨⟨uv,key⟩,run⟩ := (eval w).mp ok
    exact ⟨_,_,_,_,_,_,uv,key,run⟩
  rintro ⟨p,v,x,a,i,s,uv,key,run⟩
  obtain ⟨px,vx⟩ := uv.mem_l M tr (ρ.bound 1).property
  obtain ⟨xx,ax,ix,sx⟩ := (se_quad_l.mp key).mem_l tr px
  let w : Fin 6 → M₁.Domain := fun j => [⟨p,px⟩,⟨v,vx⟩,⟨x,xx⟩,⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩].get j
  exact ⟨w,(eval w).mpr ⟨⟨uv,key⟩,run⟩⟩

end YesMetaZFC.SetTheory.InnerModel
