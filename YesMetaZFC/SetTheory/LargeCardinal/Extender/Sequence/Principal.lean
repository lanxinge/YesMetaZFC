import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedFamily
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorGap

/-! # 按支撑坐标判别派生测度的主性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω e S j d i x a A V n t h D F q α m B L s T U : M.Domain}
variable {W K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (src : Eg_source_d ω d V)
    (map : Ra_delta_map_d k V W j) (crit : Wd_crit_d I V j d e)
    (fam : Es_family_d I j d L S F)
include Z hw src map crit fam

/-- 临界点以下的支撑逐点固定，因此其上的测度只判断该支撑是否属于测试。 -/
theoremₛ Es_family_d.principal_l (ol : M.IsOrdinal L) (dl : M.mem d L)
    (nw : M.mem n ω) (fa : Fn0_d n d a) (au : Rd_entry_d a U F) (av : M.mem A V) :
    M.mem A U ↔ (∀ s, M.mem s A → Fn0_d n d s) ∧ M.mem a A := by
  haveₛ⟨D,dv,sp⟩ := src.space n nw
  have filter := fam.filter_l Z sp (fa.mono_target_l (ol.transitive _ dl)) au
  have nd := (hw.subset_limitOrdinal k (crit.limit_l Z map)) n nw
  have aa := crit.fixed_seq_l Z map nd (src.transitive _ dv _ ((sp a).mpr fa)) fa
  haveₛ⟨B,_,ab⟩ := map.inject.1.2.2 A av
  have mem : M.mem a A ↔ M.mem a B := by
    transferₛ via map.delta using [aa,ab] reading Formula.satisfies_mem_iff
  rw [filter]
  constructor
  · rintro ⟨ad,C,ac,hit⟩
    obtain rfl := map.inject.1.1.2 _ _ _ ab ac
    exact ⟨fun _ h => (sp _).mp (ad _ h),mem.mpr hit⟩
  exact fun ⟨ar,hit⟩ => ⟨fun _ h => (sp _).mpr (ar _ h),B,ab,mem.mp hit⟩

/-- 若支撑有一个坐标越过临界点，就不可能命中单点集。
单点的唯一成员是一个短列，连同单点集本身都为索引图固定。 -/
theoremₛ Es_family_d.nonprincipal_l (seq : Fseq_space_d I ω L S)
    (au : Rd_entry_d a U F) (ia : Rd_entry_d i α a) (outside : ¬ M.mem α d) :
    Ed_nonprincipal_d U := by
  haveₛ⟨as',n,D,fa,sp,meas⟩ := (fam.2.2 _ _).mp au
  haveₛ⟨m,mw,fn⟩ := (seq _).mp as'
  obtain rfl := fa.domain_eq_l Z.1 (fn0_of_function_l k fn)
  intro x s single hit
  haveₛ⟨sd,T,st,at'⟩ := (meas s).mp hit
  have xs := (single x).mpr rfl
  have fx := (sp _).mp (sd _ xs)
  have xv := src.transitive _ (map.inject.1.input_mem_of_pairMember st) _ xs
  have xx := crit.fixed_seq_l Z map (hw.subset_limitOrdinal k (crit.limit_l Z map) _ mw) xv fx
  have old : Rd_fun_d .pair x x x s := fun t =>
    (single t).trans ⟨Or.inl,fun q => q.elim id id⟩
  have high : Rd_fun_d .pair x x x T := by
    transferₛ from old via map.delta using [xx,st,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l
  have eq : a = x := ((high _).mp at').elim id id
  subst a
  exact outside (fx.bound_l ia).2

end YesMetaZFC.SetTheory.LargeCardinal
