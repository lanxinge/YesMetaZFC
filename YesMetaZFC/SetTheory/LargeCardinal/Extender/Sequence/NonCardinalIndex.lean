import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentInjection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.PassiveFragment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalSuccessor

/-! # 被动行号的基数障碍
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d γ i b A t h H F χ μ L T N X' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 若一条被动行的行号严格高于供体的测试层界，
则在供体中实际给出该行号到更小序数的单射。 -/
theoremₛ Eg_record_d.index_number_l (hw : M.IsOmega ω)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d A γ N)
    (row : Eg_record_d k ω A L d F X) (acc : Ra_acceptable_d k A L)
    (ll : M.mem L N) (lh : InnerModel.Ja_value_d A b H)
    (old : Ra_agree_d d H N) (bl : M.mem b L) :
    ∃ μ, M.mem μ L ∧ Ra_number_d μ N L := by
  haveₛ⟨ol,lx,ht,valid⟩ := row.level_l Z
  haveₛ⟨_,xn⟩ := ht.inside_l Z ol lx ol og ln ll
  haveₛ⟨X',Y,j,_,_,lx',_,edge,_,_,_,_,_,χ,cl,bound⟩ := valid.edge_l Z hw
  have eq := ja_value_unique_l K lx' lx
  subst X'
  haveₛ⟨_,crit,_⟩ := edge.critical
  have wl := ol.transitive _ edge.above _ (crit.above_omega_l Z hw edge.map)
  have hx := ja_value_mem_l K bl lh lx
  have sub := ja_value_trans_l K ln _ xn
  have same : Ra_agree_d d H X := ⟨old.index,edge.src.transitive _ hx,old.small,
    fun _ h => old.power _ (sub _ h)⟩
  haveₛ⟨T,tn,piece⟩ := row.fragment_l Z hw acc og ln ll wl ll (sub _ hx)
  exact edge.index_number_l Z hw bound cl lx ht (ol.mem bl) lh hx same og ln ll xn tn piece

/-- 若一条行出现于内部基数 L，必有 L ≤ d⁺。
进一步，L 以下每个序数在供体中确实都可由 d 编号。 -/
theoremₛ Eg_record_d.first_cardinal_l (hw : M.IsOmega ω)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d A γ N) (acc : Ra_acceptable_d k A γ)
    (row : Eg_record_d k ω A L d F X) (card : Ra_card_d L N) :
    Ra_local_size_d d L N := by
  haveₛ⟨ol,lx,ht,valid⟩ := row.level_l Z
  haveₛ⟨_,_,_,_,_,_,_,edge,_⟩ := valid.edge_l Z hw
  haveₛ⟨_,crit,_⟩ := edge.critical
  haveₛ⟨lg,xn⟩ := ht.inside_l Z ol lx ol og ln card.1
  have dn := ja_value_trans_l K ln _ xn _ ((ht _).mp edge.above).1
  haveₛ⟨b,db,_,bc,size⟩ := ja_internal_next_l Z og ln crit.ordinal dn ol card.1 (card.2.2 d edge.above)
  intro t tl
  by_cases tb : M.mem t b
  · exact size _ tb
  have bl : M.mem b L := by
    rcases KP.ordinal_trichotomy_l k bc.2.1 (ol.mem tl) with eq | lt | gt
    · exact eq.symm ▸ tl
    · exact ol.transitive _ tl _ lt
    exact (tb gt).elim
  haveₛ⟨_,lb,H,lh,hb,sm,cut⟩ := bc.successor_level_l Z hw (crit.limit_l Z edge.map) og ln db size acc
  have agree := cut.agree_l Z hw lb lh hb db sm
  haveₛ⟨μ,ml,num⟩ := row.index_number_l Z hw og ln (fun i h => acc i (og.transitive _ lg _ h))
    card.1 lh agree bl
  exact (card.2.2 _ ml num).elim

end YesMetaZFC.SetTheory.LargeCardinal
