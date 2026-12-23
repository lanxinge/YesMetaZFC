import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportFactor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRangeFixed

/-! # 局部生成元上界与因子图的固定段
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' f i x b r t u χ B U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (map : Ra_delta_map_d k X Y j) (ty : M.TransitiveSet Y)
    (crit : Wd_crit_d I X j d d') (cd : M.MemberSubset χ d')
    (cut : Eg_cut_d k ω X Y j d χ U i f)
include Z hw src map ty crit cd cut

/-- 只需控制 r 内的生成元。r 以上仍可有新的生成元。 -/
theoremₛ Eg_cut_d.fixed_l (ord : M.IsOrdinal r) (bound : Eg_bound_d ω X j d r χ) :
    ∀ t, M.mem t r → Rd_entry_d t t f := by
  haveₛ⟨B,hull⟩ := eg_hull_l Z hw src map crit ty cd
  have sub := hull.generators_l Z hw src map crit ord bound
  exact cut.next.fixed_range_l Z cut.target ord.transitive
    (fun t tr => (cut.range t).mpr ((hull.read t).mp (sub t tr)))

/-- 短商中 d 的像不低于 r。若因子把一个更小的序数送到 d'，
它也必须固定该序数，违背 r ≤ d'。 -/
theoremₛ Eg_cut_d.critical_l (dr : M.mem d r) (ord : M.IsOrdinal r)
    (rd : M.MemberSubset r d') (bound : Eg_bound_d ω X j d r χ) :
    ∃ b, Wd_crit_d I X i d b ∧ M.MemberSubset r b ∧ Rd_entry_d b d' f := by
  have fix := cut.fixed_l Z hw src map ty crit cd ord bound
  haveₛ⟨b,_,db⟩ := cut.first.inject.1.2.2 _ crit.source
  have bf := (cut.comp.value_l (fn0_of_function_l k cut.first.inject.1)
    (fn0_of_function_l k cut.next.inject.1) db).mp crit.image
  have ob : M.IsOrdinal b := by
    transferₛ from crit.ordinal via cut.first.delta using [db,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  have rb : M.MemberSubset r b := by
    intro x xr
    have xd := rd x xr
    transferₛ from xd via cut.next.delta using [fix x xr,bf] reading Formula.satisfies_mem_iff
  refine ⟨b,⟨crit.ordinal,crit.source,ob,db,?_,?_⟩,rb,bf⟩
  · intro eq
    exact KP.mem_irrefl_d k _ (eq ▸ rb d dr)
  intro t td
  haveₛ⟨u,_,tu⟩ := cut.first.inject.1.2.2 _ (src.transitive _ crit.source _ td)
  have ut := (cut.comp.value_l (fn0_of_function_l k cut.first.inject.1)
    (fn0_of_function_l k cut.next.inject.1) tu).mp (crit.fixed _ td)
  exact cut.next.inject.2 _ _ _ ut (fix t (ord.transitive _ dr _ td)) ▸ tu

end YesMetaZFC.SetTheory.LargeCardinal
