import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportGenerators
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge

/-! # 短商的平凡补全与生成元上界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d γ f g i y a b A n t h u v α χ E L : M.Domain}
variable {U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 增大允许的支撑不改变旧代表的值。 -/
theoremₛ Eg_span_d.widen_l (sub : M.MemberSubset χ L) (hit : Eg_span_d ω X j d χ y) :
    Eg_span_d ω X j d L y := by
  haveₛ⟨n,nw,a,inj,rep⟩ := hit
  exact ⟨n,nw,a,(co_inj0_iff_l k).mpr
    ⟨fn0_function_l k (inj.1.mono_target_l sub),((co_inj0_iff_l k).mp inj).2⟩,rep⟩

/-- 保持短商的图不变，把测度表平凡补全到 α。
短商的每个元素仍有 χ 以下的名字，故补出的坐标都不是新生成元。 -/
theoremₛ Eg_cut_d.completion_l (hw : M.IsOmega ω)
    (og : M.IsOrdinal γ) (lx : InnerModel.Ja_value_d A γ X)
    (cut : Eg_cut_d k ω X Y j d χ U i f)
    (crit : Wd_crit_d I X i d b) (fix : ∀ t, M.mem t χ → Rd_entry_d t t f)
    (oc : M.IsOrdinal χ) (oa : M.IsOrdinal α) (da : M.mem d α)
    (ca : M.MemberSubset χ α) (ab : M.MemberSubset α b) :
    ∃ E S, Fseq_space_d I ω α S ∧ Es_family_d I i d α S E ∧
      Eg_edge_d k ω X U i d α E ∧ Eg_bound_d ω X i d α χ := by
  have src := ja_generated_source_l Z hw og lx crit.source
  haveₛ⟨_,_,_,_,⟨_,ou,lu⟩,_⟩ := cut.first.passive_l Z hw og lx cut.target cut.cofinal ⟨d,crit.source⟩
  have closed := (ja_value_closed_l K ou lu).1
  have bu := cut.first.inject.1.output_mem_of_pairMember crit.image
  have generate (u : M.Domain) (uu : M.mem u U) : Eg_span_d ω X i d χ u := by
    haveₛ⟨v,_,uv⟩ := cut.next.inject.1.2.2 _ uu
    haveₛ⟨n,nw,a,inj,g,gx,fn,hit⟩ := (cut.range v).mp ⟨u,uv⟩
    have aa := cut.next.fixed_tuple_l Z hw cut.target closed bu fix nw inj.1
    exact ⟨n,nw,a,inj,g,gx,fn,(cut.value_l Z gx aa uv).mpr hit⟩
  have low : M.MemberSubset α U := fun _ h => cut.target _ bu _ (ab _ h)
  have hull : Eg_hull_d ω X i d α U := by
    refine ⟨fun u => ⟨fun uu => (generate _ uu).widen_l Z ca,
      fun h => h.mem_l Z hw src cut.first crit.image cut.target⟩,closed,?_,low⟩
    exact fun _ _ h => cut.first.inject.1.output_mem_of_pairMember h
  haveₛ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw α
  haveₛ⟨E,fam⟩ := es_family_exists_l I Z hw seq i d
  refine ⟨E,S,seq,fam,⟨src,cut.target,cut.first,oa,da,⟨b,crit,ab⟩,hull,fam.trace_l Z seq X⟩,?_⟩
  intro t ta gen
  have no (sub : M.MemberSubset χ t) : False :=
    ((generate _ (low _ ta)).widen_l Z sub).not_generator_l Z hw src cut.first crit (ab _ ta) gen
  rcases KP.ordinal_trichotomy_l k oc (oa.mem ta) with eq | lt | gt
  · exact (no (eq ▸ fun _ h => h)).elim
  · exact (no ((oa.mem ta).transitive _ lt)).elim
  exact gt

end YesMetaZFC.SetTheory.LargeCardinal
