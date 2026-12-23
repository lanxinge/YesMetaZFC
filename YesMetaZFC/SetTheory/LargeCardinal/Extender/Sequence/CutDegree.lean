import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.NewEntries
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TestSegment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCutDegree

/-! # 最大测试一致段的作用次数
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d γ P i x a δ A V n t H D q p α χ E : M.Domain}
variable {B Q T U W G N ρ θ K : M.Domain}

/-- 作用次数采用从零起算的纯理论行号。若读到顶行，旧层的实际高度
等于行号，并且在这一高度以下存在统一编号界。 -/
structure Eg_degree_d (l : M.Models KP) (ω D a U W d θ H δ P T B c R n G ρ : M.Domain) : Prop where
  limit : M.IsLimitOrdinal δ
  height : Ra_height_d δ U
  split : Ra_split_d D a U W δ P T B
  degree : Rth_degree_d l ω d θ H U δ T B c R n G ρ
  active : (∀ t, ¬ M.mem t T) ∨ (a = δ ∧ (∃ χ, M.mem χ a ∧ Ra_local_size_d χ a U) ∧
    ∃ ne, (rt_model_l U ne).Models ZFCMinus)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 极限前驱里的最大一致段有真正的缺失理论。若根上没有编码错误，
每个新记录都以旧层的序数高度为第一坐标，整个新行可以还原，且其每个截面都在作用段内。 -/
theoremₛ Eg_floor_d.degree_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X) (acc : Ra_acceptable_d k A α)
    (fin : Ra_fin_map_d k X A V D j) (co : Ra_cofinal_d V j)
    (lim : M.IsLimitOrdinal γ) (lv : InnerModel.Ja_value_d D γ V)
    (floor : Eg_floor_d D B N d a U θ H) (uv : M.mem U V)
    (step : Ja_step_d D U W) (fresh : ∃ E, M.mem E W ∧ M.MemberSubset E d ∧ ¬ M.mem E U) :
    Eg_unreadable_d k ω A α ∨
      ∃ δ P T Q c R n G ρ, Eg_degree_d k ω D a U W d θ H δ P T Q c R n G ρ := by
  refine Classical.or_iff_not_imp_left.mpr fun good => ?_
  have ord := floor.cut.ordinal
  have lu := floor.cut.level
  have ag := ra_level_lt_l K lim.1 ord lv lu uv
  haveₛ⟨δ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω ord
  have ht := ja_height_l Z hw ord mul lu
  have du := floor.agree.sub _ floor.agree.index
  have ld := ht.nonempty_limit_l Z ord lu du
  have tag p (pd : M.mem p D) (pw : M.mem p W) (out : ¬ M.mem p U) :
      a = δ ∧ (∃ t, M.mem t U ∧ KPair_d M p δ t) ∧ Eg_row_cuts_d U δ D := by
    haveₛ⟨ht',⟨t,tu,pt⟩,cuts⟩ :=
      (eg_new_entry_l Z hw oa lx acc fin co lim lv ag lu step pd pw out).resolve_left good
    have eq := Z.1.eq_of_same_members a δ fun i => (ht' i).trans (ht i).symm
    exact ⟨eq,⟨t,tu,eq ▸ pt⟩,eq ▸ cuts⟩
  haveₛ⟨P,T,Q,split⟩ := ja_split_l Z ord lu step ld.1 ht fun p pd pw out => (tag p pd pw out).2.1
  have cl := (ja_value_closed_l K ord lu).1
  have row : Ra_closed_d T U ∧ ((∀ t, ¬ M.mem t T) ∨ (a = δ ∧
      (∃ χ, M.mem χ a ∧ Ra_local_size_d χ a U) ∧ ∃ ne, (rt_model_l U ne).Models ZFCMinus)) := by
    by_cases active : ∃ t, M.mem t T
    case neg =>
      refine ⟨⟨cl,fun x xu E cap => cl .diff x x x xu xu xu E ?_⟩,.inl fun t tt => active ⟨t,tt⟩⟩
      exact fun y => ⟨fun ye => (active ⟨y,(cap.1 _ ye).2⟩).elim,fun h => (h.2 h.1).elim⟩
    haveₛ⟨t,tt⟩ := active
    haveₛ⟨tu,p,pt,pd⟩ := (split.row _).mp tt
    haveₛ⟨q,qu,qt⟩ := (ja_value_closed_l K ord lu).1.tag_l k 1 tu
    have pp := (split.append p).mpr (.inr ⟨t,tu,pt,q,(split.pair q).mpr
      ⟨qu,.inr ⟨t,tu,qt,tt⟩⟩,qt⟩)
    have pw := (split.trace.1 _ pp).1
    have out : ¬ M.mem p U := fun pu => KP.mem_irrefl_d k δ
      ((ht δ).mpr ⟨(pt.mem_l M (ja_value_trans_l K lu) pu).1,ld.1⟩)
    have ne : Nonempty {x // M.mem x U} := ⟨⟨d,du⟩⟩
    haveₛ⟨small,minus⟩ := (eg_change_model_l Z hw oa acc fin co lx lim lv ag
      ⟨lu,W,p,step,pd,pw,out⟩ ne).resolve_left good
    haveₛ⟨eq,_,cuts⟩ := tag p pd pw out
    refine ⟨⟨cl,?_⟩,.inr ⟨eq,small,ne,minus⟩⟩
    intro x xu E cap
    haveₛ⟨R,ru,rx,read⟩ := cuts x xu
    have er : E = R := by
      apply Z.1.eq_of_same_members
      intro y
      rw [ra_cut_iff_l.mp cap,split.row]
      exact ⟨fun h => (read y h.1).mpr h.2.2,fun yr =>
        ⟨rx _ yr,ja_value_trans_l K lu _ xu _ (rx _ yr),(read y (rx _ yr)).mp yr⟩⟩
    exact er.symm ▸ ru
  haveₛ⟨c,R,n,G,ρ,degree⟩ := split.degree_l Z hw floor.limit floor.source floor.height
    floor.above floor.size floor.cut ld.1 ht row.1 fresh
  exact ⟨δ,P,T,Q,c,R,n,G,ρ,ld,ht,split,degree,row.2⟩

end YesMetaZFC.SetTheory.LargeCardinal
