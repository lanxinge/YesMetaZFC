import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Admissible
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightInclusion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRankCardinal

/-! # 行号的局部编号与不可达秩段不相容 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X j d γ f g i x A h D F u β L W N K η : M.Domain}
variable {χ μ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 较小的序数不能在层内同时给所有更小的秩段编号。若 χ 可以，
取高于 χ 的一个秩段，把其枚举压到 χ 上，在原层中作有界对角分离。 -/
theoremₛ ra_local_not_rank_l (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d A γ N)
    (ln' : M.mem L N) (lim : M.IsLimitOrdinal L) (low : M.mem χ L)
    (size : Ra_local_size_d χ L N) (rank : Sc_rank_size_d I N L) : False := by
  have tn := ja_value_trans_l K ln
  have xn := tn _ ln' _ low
  haveₛ⟨β,bl,xb⟩ := lim.2.2 _ low
  haveₛ⟨W,μ,f,wn,rw,ml,fn,bij⟩ := rank.lower _ bl
  have mn := tn _ ln' _ ml
  haveₛ⟨g,gn,num⟩ := size _ ml
  have inj := (co_inj0_iff_l k).mp num
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (x μ W g f) ⟪∃ i ∈ μ, ∃ u ∈ W,
      ⌜rd_entry0_m⌝ₚ(i,x,g) ∧ ⌜rd_entry0_m⌝ₚ(i,u,f) ∧ x ∉ u⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.neg (.mem ..))))) }
  let η := envₛ[μ,W,g,f]
  have sat x : φ.denote η x ↔ ∃ i, M.mem i μ ∧ ∃ u, M.mem u W ∧
      Rd_entry_d i x g ∧ Rd_entry_d i u f ∧ ¬ M.mem x u := by
    simp only [φ,η,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
    rfl
  haveₛ⟨D,dn,sep⟩ := ja_separation_l Z og ln xn φ η (by rowₛ)
  have xw := rw.ordinal_subset_l Z tn wn _ xb
  have dw := rw.subset_mem_l tn wn xw dn (fun _ h => ((sep _).mp h).1)
  haveₛ⟨i,im,id'⟩ := bij.2 _ dw
  chaseₛ [inj.1] at i as ⟨x,xx,ix⟩
  have no (xd : M.mem x D) : False := by
    haveₛ⟨j,_,u,_,jx,ju,miss⟩ := (sat x).mp ((sep x).mp xd).2
    obtain rfl := inj.2 _ _ _ ix jx
    obtain rfl := bij.1.1.1.2 _ _ _ id' ju
    exact miss xd
  exact no ((sep x).mpr ⟨xx,(sat x).mpr ⟨i,im,D,dw,ix,id',no⟩⟩)

/-- 可接受的供体中，已用行号是内部后继型，不能同时满足不可达秩段枚举。 -/
theoremₛ Eg_record_d.not_rank_l (hw : M.IsOmega ω) (og : M.IsOrdinal γ)
    (ln : InnerModel.Ja_value_d A γ N) (acc : Ra_acceptable_d k A γ)
    (row : Eg_record_d k ω A L d F X) (inside : M.mem L N)
    (lim : M.IsLimitOrdinal L) : ¬ Sc_rank_size_d I N L := by
  haveₛ⟨ol,lx,ht,_⟩ := row.level_l Z
  haveₛ⟨lg,xn⟩ := ht.inside_l Z ol lx ol og ln inside
  haveₛ⟨⟨χ,cl,size⟩,_⟩ := row.model_l Z hw (fun _ h => acc _ (og.transitive _ lg _ h))
  apply ra_local_not_rank_l Z og ln inside lim cl
  intro μ ml
  haveₛ⟨f,fx,num⟩ := size μ ml
  exact ⟨f,ja_value_trans_l K ln X xn f fx,num⟩

end YesMetaZFC.SetTheory.LargeCardinal
