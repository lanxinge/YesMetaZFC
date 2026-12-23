import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Theory
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSyntax
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCompositeName

/-! # 单值内部程序在正次数商中的提升
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r n z t h H F F' : M.Domain}
variable {q p u w m B J L Q s U G k' K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
local_alias "M₁" => smdl_structure_l I (R := R) act.quot.source.model.1.2.1
local_alias "M₂" => smdl_structure_l I (R := S) act.quot.target.1.2.1

/-- 同一个内部程序在各个输入点上恰好给出名字 r 的值。
将程序搬到商中后，任意候选输出都可取回源名字，因此唯一性也保留。 -/
theoremₛ Eu_action_d.program_l (code : Ss1_formula_d I ω a n F' w)
    (iw : M.mem i ω) (pu : Rd_entry_d p u J) (qs : Rd_entry_d q s J) (ry : Rd_entry_d r y J)
    (run : ∀ e, Fn0_d L d e → ∀ t h x, Ew_value_d d L p e t → Ew_value_d d L q e h → M.mem x X →
      (Ssk_wit_d I ω c X t a i h x ↔ Ew_value_d d L r e x)) :
    ∀ z, M.mem z Y → (Rs_run_d act.quot.target z u a i s ↔ z = y) := by
  have u1 := act.quot
  have hw := u1.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := u1.order
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,cl⟩ := u1.level_l Z
  have tr := ja_value_trans_l K lx
  have cx := u1.source.amenable.1
  have sep := u1.source.separates_l Z u1.measures oa lx old
  have el : Spred_s1_emb_d I X B Y U j := ⟨c,R,b,S,u1.source.model,u1.target,act.elementary⟩
  have map := el.bounded_l k tr u1.collapse.transitive
  haveₛ⟨x,xx⟩ := u1.source.model.1.2.1
  have aa := map.fixed_program_l Z hw tr cx xx code.1
  have ii := map.natural_l Z hw tr iw (cx.naturals_l Z hw xx _ iw)
  haveₛ⟨m,ma,cm⟩ := act.diagonal aa
  haveₛ⟨k',ki,ck⟩ := act.diagonal ii
  have node {h z} (hz : Rd_entry_d h z J) := (u1.raw.node h).mp (u1.collapse.function.bound_l hz).1
  have out {h z} (hz : Rd_entry_d h z J) := (u1.collapse.function.bound_l hz).2
  intro z zy
  haveₛ⟨t,_,tz⟩ := u1.collapse.onto _ zy
  let ps : Fin 5 → M.Domain := fun l => [t,p,m,k',q].get l
  let η : Env M₂ 5 := envₛ[⟨z,zy⟩,⟨u,out pu⟩,⟨a,out ma⟩,⟨i,out ki⟩,⟨s,out qs⟩]
  have vals : ∀ l, Rd_entry_d (ps l) (η.bound l).val J := by rowₛ
  have agr := u1.agree_l Z vals pr_swt_sigma1_l pr_swt_closed_l
  have dst : Formula.satisfies η pr_swt_m ↔ Rs_run_d u1.target z u a i s :=
    (pr_swt_read_l Z hw ob ly u1.target cl η code iw).trans
      (rs_run_iff_l Z u1.target hw ob ly cl zy (out pu) code iw (out qs)).symm
  have eval e (fe : Fn0_d L d e) (ρ : Env M₁ 5)
      (env : Ew_env_d d L ps e (pr_env_l I (hs := u1.source.model) ρ)) :
      Formula.satisfies ρ pr_swt_m ↔ Ew_value_d d L r e (ρ.bound 0).val := by
    have eq : (ρ.bound 2).val = a := (node ma).unique_l k fe (env 2) (cm e fe)
    have eq' : (ρ.bound 3).val = i := (node ki).unique_l k fe (env 3) (ck e fe)
    have read := pr_swt_read_l Z hw oa lx u1.source.model u1.source.amenable ρ
      (eq.symm ▸ code) (eq'.symm ▸ iw)
    rw [eq,eq'] at read
    exact read.trans (run _ fe _ _ _ (env 1) (env 4) (ρ.bound 0).property)
  refine dst.symm.trans (Iff.trans ?_ ((u1.raw.equal_l Z hw u1.measures sep
    u1.collapse tz ry).trans (ew_cmp_iff_l true)).symm)
  constructor
  · intro yes
    refine Ew_big_d.mono_l agr fun e fe hit x v tx rv => ?_
    haveₛ⟨ρ,env⟩ := u1.environment_l Z vals fe
    exact ((node tz).unique_l k fe tx (env 0)).trans
      ((node ry).unique_l k fe ((eval e fe ρ env).mp ((hit _ env).mp yes)) rv)
  intro large
  haveₛ⟨e,fe,hit,eq⟩ := Ew_big_d.compatible_l Z u1.measures hw agr large
  haveₛ⟨ρ,env⟩ := u1.environment_l Z vals fe
  haveₛ⟨v,_,rv,_⟩ := (node ry).value_l k fe
  have same : (ρ.bound 0).val = v := eq _ _ (env 0) rv
  exact (hit _ env).mpr ((eval e fe ρ env).mpr (same.symm ▸ rv))

end YesMetaZFC.SetTheory.LargeCardinal
