import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.CriticalOmission
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalModels

/-! # 最早缺失参数对决定固定低段上的值域
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d g g' P i x y b r t h H D F q p : M.Domain}
variable {u m B J L Q U W G ζ σ θ q' K l ζ' : M.Domain}

/-- 给定最早参数 p 和取像后的参数包 q'，逐个检验可能的生成界 r。
源的本行投射 σ 与生成界 r 分开，允许 σ 严格小于 r。 -/
def Eu_range_d (l : M.Models KP) (ω d j θ D σ h p ζ ζ' q' : M.Domain)
    (hs : Spred_d (kp_pair_l l) c X B R) (sy : Spred_d (kp_pair_l l) b Y U S)
    (g g' : Ru_kind M) : Prop :=
  M.mem d Y ∧ ¬ Rp_term_d ω d sy g' q' d ∧
    ∀ r W u, M.IsLimitOrdinal r → M.MemberSubset r d → Rp_param_d l ω θ r W →
      Rp_solid_d D W h → KPair_d M u W h → Rp_gen_d ω r hs g u →
        Rmp_high_d r p W ∧ M.MemberSubset σ ζ ∧ M.MemberSubset ζ r ∧ ζ' = ζ ∧
        (r = σ → p = W ∧ ζ = r) ∧
        ∀ y, M.mem y Y → ((∃ x, Rd_entry_d x y j) ↔ Rp_term_d ω r sy g' q' y)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 恢复源的高部、末界和图的整个值域。r 可以等于临界点。 -/
theoremₛ Eu_action_d.fixed_range_l (ht : Ra_height_d θ X) (lev : Rth_level_d k ω c X θ m D σ)
    {g g' : Ru_kind M} (row : Ru_row_d k ω c X θ D g) (low : g.low X)
    (pres : Rp_map_d act.quot.source.model act.quot.target g g' j)
    (first : Rmp_first_d k ω θ D h p ζ)
    (lim : M.IsLimitOrdinal ζ) (move : Ra_image_union_d j ζ ζ')
    (key : KPair_d M q p h) (qq : Rd_entry_d q q' j) :
    Eu_range_d k ω d j θ D σ h p ζ ζ' q' act.quot.source.model act.quot.target g g' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,crit,_⟩ := act.critical
  have dx := crit.source
  have wx := tr _ dx _ (crit.above_omega_l Z hw (act.bounded_l Z))
  have dt := (ht _).mpr ⟨dx,crit.ordinal⟩
  have ot := (ht.nonempty_limit_l Z oa lx dx).1
  have hx := (key.mem_l M tr (act.elementary.inject.1.input_mem_of_pairMember qq)).2
  haveₛ⟨dy,out⟩ := act.omits_l Z pres qq
  refine ⟨dy,out,fun r W u lr rd valid solid tag gen => ?_⟩
  have bound : M.MemberSubset r θ := fun _ t => ot.transitive _ dt _ (rd _ t)
  haveₛ⟨high,sz,zr,_,names⟩ := first.generated_l Z hw oa lx ht uq.source.model wx lev low row lr
    bound valid solid hx tag key gen
  have same := act.fixed_limit_l Z lim (fun _ t => rd _ (zr _ t)) move
  refine ⟨high,sz,zr,same,fun eq => first.exact_l Z high (eq.symm ▸ sz) zr,?_⟩
  exact fun _ yy => names.range_l Z hw uq.source.model uq.target tr uq.collapse.transitive
    uq.source.amenable.1 (act.elementary.s0_l I) pres (fun i ir => crit.fixed _ (rd _ ir)) qq yy

end YesMetaZFC.SetTheory.LargeCardinal
