import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentOmission
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowTrace

/-! # 低片段的正次数对角集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d d' γ P i x y b r z h H F p B J : M.Domain}
variable {L Q T U W G N K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 完整片段进入 r 可编号层后产生一个旧子集，它连正次数
低支撑代表在 r 上的迹都不是。 -/
theoremₛ Eu_action_d.omitted_trace_l (rl : M.MemberSubset r L)
    (hw : M.MemberSubset H W) (piece : Eg_piece_d ω r F W T)
    (lim : M.IsLimitOrdinal γ) (ln : InnerModel.Ja_value_d C γ N) (small : Ra_enumerable_d r N)
    (rn : M.mem r N) (hn : M.mem H N) (inside : M.mem T N) :
    ∃ x, M.mem x N ∧ M.MemberSubset x r ∧
      ∀ p y, Rd_entry_d p y J → Eg_word_d ω P d r X p →
        (∀ i, M.mem i r → (M.mem i y ↔ M.mem i x)) → False := by
  have uq := act.quot
  haveₛ⟨_,_,_,lb,lh,ht,dt,_,cut⟩ := uq.source.levels
  haveₛ⟨d',crit,ld⟩ := act.critical
  have hx := ja_value_mono_l K cut.above lh cut.level
  have src := ja_generated_source_l Z uq.source.omega cut.ordinal cut.level crit.source
  have rd : M.MemberSubset r d' := fun _ h => ld _ (rl _ h)
  haveₛ⟨x,xn,xr,miss⟩ := piece.omit_l Z uq.source.omega src (act.bounded_l Z) crit rd rl act.trace
    lb.1 lh ((ht _).mp dt).1 hx hw lim ln small rn hn inside
  refine ⟨x,xn,xr,fun p y py name eq => ?_⟩
  haveₛ⟨z,low,clip⟩ := act.low_trace_l Z crit.image rl py name
  exact miss z low fun i ir => (ra_cut_iff_l.mp clip i).trans ((and_iff_right (rd _ ir)).trans (eq i ir))

end YesMetaZFC.SetTheory.LargeCardinal
