import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeProgram

/-! # 带可变参数的统一查询列
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d i x a r n z t h p u v w B s ρ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R)
local_alias "M₁" => smdl_structure_l I (R := R) hs.1.2.1
include Z hs

/-- 在表的参数里同时保存固定程序和可变参数 v。
读下一行时把 v 与低级整表 w 配对，作为程序的默认值。 -/
theoremₛ rk_column_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X) :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t
      (fun x u => ∃ p w z v a i s h, KPair_d M u p w ∧ KPair_d M p z v ∧
        Rd_triple_d z a i s ∧ KPair_d M h v w ∧ Rs_run_d hs x h a i s) := by
  haveₛ⟨d,dx⟩ := hs.1.2.1
  let tag : Formula 1 10 := set! (p w z v a i s h _ u)
    ⟪⌜kpair0_m⌝ₚ(u,p,w) ∧ ⌜kpair0_m⌝ₚ(p,z,v) ∧ ⌜rd_triple0_m⌝ₚ(z,a,i,s) ∧ ⌜kpair0_m⌝ₚ(h,v,w)⟫
  have dt : tag.IsDelta0 := .conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..)
    (.conj (rd_triple0_delta_l ..) (kpair0_delta_l ..)))
  have ct : tag.FreeClosed := by closedₛ
  let arg : Fin 5 → Fin 10 := fun j => [8,7,4,5,6].get j
  haveₛ⟨ψ,pr,hc,read⟩ := pr_s1_guard_l (.pure dt) (pr_base_closed_l _ ct)
    (pr_swt_sigma1_l.bind_l fun j => .bound (arg j))
    ((Definitional.Formula.freeClosed_rename arg pr_swt_m).mpr pr_swt_closed_l)
  refine rth_query_l Z hw tr cl (cl.naturals_l Z hw dx) hs (φ := rt_exists_m 8 ψ)
    (pr.rt_exists_l (n := 8)) ((rt_exists_closed_l _).mpr hc) ?_
  intro ρ
  have eval (w : Fin 8 → M₁.Domain) :
      Formula.satisfies (rt_push_d ρ 8 w) ψ ↔
        (KPair_d M (ρ.bound 1).val (w 0).val (w 1).val ∧
         KPair_d M (w 0).val (w 2).val (w 3).val ∧
         Rd_triple_d (w 2).val (w 4).val (w 5).val (w 6).val ∧
         KPair_d M (w 7).val (w 3).val (w 1).val) ∧
        Rs_run_d hs (ρ.bound 0).val (w 7).val (w 4).val (w 5).val (w 6).val := by
    refine (read _).trans (and_congr ((pr_base_sat_l I k hs tr _ _ dt).trans ?_) ?_)
    · simp only [tag,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,rd_triple0_sat_l Z.1]
      rfl
    change Formula.satisfies (rt_push_d ρ 8 w) (pr_swt_m.rename arg) ↔ _
    rw [Formula.satisfies_rename]
    refine (rs_sat_iff_l hs pr_swt_closed_l _).symm.trans (iff_of_eq ?_)
    unfold Rs_run_d
    apply congrArg (Rs_sat_d hs pr_swt_m)
    rowₛ
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨w,ok⟩
    haveₛ⟨⟨pw,zv,key,vw⟩,run⟩ := (eval w).mp ok
    exact ⟨_,_,_,_,_,_,_,_,pw,zv,key,vw,run⟩
  rintro ⟨p,w,z,v,a,i,s,h,pw,zv,key,vw,run⟩
  obtain ⟨px,wx⟩ := pw.mem_l M tr (ρ.bound 1).property
  obtain ⟨zx,vx⟩ := zv.mem_l M tr px
  haveₛ⟨r,is',ar⟩ := id key
  obtain ⟨ax,rx⟩ := ar.mem_l M tr zx
  obtain ⟨ix,sx⟩ := is'.mem_l M tr rx
  have hx := cl .opair v w v vx wx vx h (rd_opair_value_l Z.1 vw)
  let args : Fin 8 → M₁.Domain := fun j =>
    [⟨p,px⟩,⟨w,wx⟩,⟨z,zx⟩,⟨v,vx⟩,⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩,⟨h,hx⟩].get j
  exact ⟨args,(eval args).mpr ⟨⟨pw,zv,key,vw⟩,run⟩⟩

end YesMetaZFC.SetTheory.InnerModel
