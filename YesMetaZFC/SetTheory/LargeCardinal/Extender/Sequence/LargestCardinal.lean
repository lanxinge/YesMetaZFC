import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CutEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UnboundedCofinality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTopCofinality

/-! # 共同后继与作用段的最大基数
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω e d f g i x a r V h H D μ B L N θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (hw : M.IsOmega ω) (floor : Eg_floor_d D B N d a V θ H) (ld : M.IsLimitOrdinal d)
include Z hw floor

/-- 在作用段内若有整行的行号，则它也包含供体的 d⁺，且不能将 d⁺ 压到 d。
因此作用段的任何最大基数都至少有这么大。 -/
theoremₛ Eg_floor_d.largest_l (ol : M.IsOrdinal L) (lv : M.mem L V)
    (large : ¬ Ra_number_d d N L) (top : Ra_largest_d μ V) :
    M.mem θ V ∧ M.MemberSubset θ μ := by
  have cut := floor.cut
  have tr := ja_value_trans_l K cut.level
  have tv : M.mem θ V := by
    rcases KP.ordinal_trichotomy_l k floor.limit.1 ol with eq | tl | lt
    · exact eq.symm ▸ lv
    · exact tr _ lv _ tl
    haveₛ⟨f,fh,inj⟩ := floor.size _ lt
    exact (large ⟨f,floor.low.sub _ fh,inj⟩).elim
  refine ⟨tv,?_⟩
  rcases KP.ordinal_trichotomy_l k floor.limit.1 top.1.2.1 with eq | tm | mt
  · exact eq ▸ fun _ h => h
  · exact top.1.2.1.transitive _ tm
  have dv := floor.agree.sub _ floor.agree.index
  haveₛ⟨f,fv,tm⟩ := top.2 _ tv
  haveₛ⟨g,gh,md⟩ := floor.size _ mt
  haveₛ⟨h,hv,inj⟩ := ja_comp_inj_l Z cut.ordinal cut.level tv top.1.1 dv fv
    (floor.agree.sub _ gh) ((co_inj0_iff_l k).mp tm) ((co_inj0_iff_l k).mp md)
  haveₛ⟨e,ev,fn,onto,_⟩ := ja_retract_l Z cut.ordinal cut.level dv tv floor.limit.2.1 hv inj
  exact (cut.no_collapse_l Z hw floor.limit.1 floor.source floor.limit floor.height
    floor.above ev fn onto).elim

include ld in
/-- 临界点长度的内部共尾图也不能恰好穿过共同后继。 -/
theoremₛ Eg_floor_d.above_successor_l (sub : M.MemberSubset θ μ)
    (cf : Ra_cf_d d μ V) : M.mem θ μ := by
  rcases KP.ordinal_trichotomy_l k floor.limit.1 cf.2.2.2.1.1 with eq | tm | mt
  · subst μ
    haveₛ⟨g,gv,fn,co⟩ := cf.2.2.2.2.1
    haveₛ⟨r,rt,bd⟩ := floor.cut.bounded_l Z hw ld floor.limit.1 floor.source floor.limit
      floor.height floor.above floor.size gv (fn0_function_l k fn).1
    haveₛ⟨i,id',x,xt,ix,rx⟩ := co _ rt
    exact (KP.mem_irrefl_d k r ((floor.limit.1.mem rt).transitive _ (bd _ _ id' xt ix) _ rx)).elim
  · exact tm
  exact (KP.mem_irrefl_d k μ (sub _ mt)).elim

end YesMetaZFC.SetTheory.LargeCardinal
