import YesMetaZFC.SetTheory.LargeCardinal.Extender.CommonGenerators
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Owner
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CoherentRow
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.NaturalCut

/-! # 行号全部被命中的精确条件
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ f g P i x a b r A V h D F : M.Domain}
variable {q α χ E B L T U W G N ξ X' ν θ N' K O : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

/-- 旧操作在 L 以下处处命中，恰好是行号层自己把 L 以下全部序数
压到了 d。转移生成元界时比较共同 d⁺ 层，两个作用段无需相同。 -/
theoremₛ Itp_edge_d.full_reach_iff_l (step : Itp_edge_d k ω T O G R P i j V D W E h d L F)
    (sj : M.SuccessorOf j ξ) (node : Itp_node_d O P ξ N B)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N) (acc : Ra_acceptable_d k B γ)
    (row : Eg_record_d k ω B L d F X) :
    (∀ x, M.mem x L → Itp_reach_d ω T O G R ξ x) ↔ Ra_local_size_d d L X := by
  have graph := tree.diagram
  have hw := tree.omega
  have ja := (graph.order.bound _ _ (graph.map_bound_l Z step.map)).2
  haveₛ⟨r,_,b,N',S,_,_,_,sr,_,_,xb,mn,own,src,agree,loc,_⟩ := step.owner_l Z tree models
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1
    ((graph.order.ordinal.mem ja).mem sj.predecessor_mem) sj sr
  haveₛ⟨_,family⟩ := graph.family_l Z
  obtain rfl := Z.1.eq_of_same_members N N' fun x =>
    (node.domain x).trans (ep_at_read_l family xb mn.1.1)
  haveₛ⟨ol,lx,_,valid⟩ := row.level_l Z
  have large := valid.large_l Z hw og ln mn loc
  haveₛ⟨_,xn,_,cd,θ,U,lt,tl,lu,ux,low,_,dt,card,num⟩ :=
    row.owner_l Z hw og ln acc loc.2.2.1 large
  haveₛ⟨ν,supp,_⟩ := step.action.support_l Z hw
  have read := step.reach_iff_l Z tree sj xb mn supp
  have sub := own.transitive _ xn
  constructor
  · intro full
    haveₛ⟨X',Y,g,_,_,lx',_,edge,_,_,_,_,_,χ,cl,gen⟩ := valid.edge_l Z hw
    obtain rfl := ja_value_unique_l K lx lx'
    have own' : Ra_agree_d d U X :=
      ⟨low.index,ux,low.small,fun A ax => low.power _ (sub _ ax)⟩
    have same := edge.generator_iff_l Z hw lt.1 lu step.action own' (agree.low_level_l Z own src low)
    have bound : M.MemberSubset ν χ := by
      intro x xv
      haveₛ⟨a,al,point,le⟩ := (supp.read x).mp xv
      have ac := gen a al ((same a).mpr point)
      exact le.elim (fun xa => (ol.mem cl).transitive _ ac _ xa) fun eq => eq.symm ▸ ac
    have cannot {x} (xl : M.mem x L) (tx : M.MemberSubset θ x)
        (cx : M.MemberSubset χ x) : False := by
      rcases ((read x).mp (full _ xl)).2 with ⟨f,fn,inj⟩ | xv
      · haveₛ⟨q,qn,id'⟩ := ja_restrict_injection_l Z og ln fn card.1 cd.1 ((co_inj0_iff_l k).mp inj) tx
        exact card.2.2 _ dt ⟨q,qn,(co_inj0_iff_l k).mpr id'⟩
      exact KP.mem_irrefl_d k _ (cx _ (bound _ xv))
    have eq : θ = L := by
      rcases KP.ordinal_trichotomy_l k lt.1 ol with eq | small | gt
      · exact eq
      · rcases KP.ordinal_trichotomy_l k lt.1 (ol.mem cl) with rfl | tc | ct
        · exact (cannot cl (fun _ h => h) (fun _ h => h)).elim
        · exact (cannot cl ((ol.mem cl).transitive _ tc) (fun _ h => h)).elim
        exact (cannot small (fun _ h => h) (lt.1.transitive _ ct)).elim
      exact (KP.mem_irrefl_d k L (tl _ gt)).elim
    subst θ
    exact fun x xl => (num _ xl).imp fun a h => ⟨ux _ h.1,h.2⟩
  intro small x xl
  exact (read x).mpr ⟨xl,.inl ((small _ xl).imp fun f h => ⟨sub _ h.1,h.2⟩)⟩

end YesMetaZFC.SetTheory.LargeCardinal
