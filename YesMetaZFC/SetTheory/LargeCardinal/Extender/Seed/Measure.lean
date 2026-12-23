import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Countable
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Homogeneous

/-! # 单种子的外部可数交与内部齐次性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d d' P A n t h H F p α χ B L s U K : M.Domain}

/-- 有限支撑项所用的三项性质。齐次性只检验 X 已有的关系，
可数交则对外部任意一列正集成立。 -/
structure Eo_seed_d (I : kpair_convention_l.Interpretation M) (ω d X U : M.Domain) : Prop where
  base : FilterZF.Base_d d U
  sample : Nm_sample_d I ω d U
  same : ∀ n, M.mem n ω → ∀ A, M.mem A X → ∃ H, M.mem H U ∧
    ∀ s t, Fn0_d n H s → Fn0_d n H t → M.IsIncreasingOrdinalSequence I s n →
      M.IsIncreasingOrdinalSequence I t n → (M.mem s A ↔ M.mem t A)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include CM in
/-- 用同一个一元测度的外部可数完备性和低层子集一致性得到齐次种子。 -/
theoremₛ Ed_filter_d.seed_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : InnerModel.Ja_value_d P α X) (ly : Ra_level_d A Y)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (agree : Ra_agree_d χ X Y) (seed : Ed_filter_d I j d d U)
    (count : Dj_cc_d ω d U) : Eo_seed_d I ω d X U := by
  have cl := (ja_value_closed_l K oa lx).1
  have base := (seed.source_l Z emb cl crit.image (crit.moves_l Z emb)).base
  have tails := seed.tail_l Z oa lx emb crit
  refine ⟨base,count.sample_l CM hw crit.ordinal base tails,?_⟩
  intro n nw R rx
  have wd := crit.above_omega_l Z hw emb
  have ww := crit.fixed _ wd
  haveₛ⟨B,bx,prod⟩ := ja_prod_l k cl rx (emb.inject.1.input_mem_of_pairMember ww)
  haveₛ⟨H,hu,uniform⟩ := seed.uniform_l Z oa lx emb crit hw ly agree ww
    (fun _ h => crit.fixed _ (crit.ordinal.transitive _ wd _ h)) nw bx
  have read s : Rd_entry_d s n B ↔ M.mem s R := by
    constructor
    · rintro ⟨p,tag,pb⟩
      haveₛ⟨t,tr,_,_,pair⟩ := (prod p).mp pb
      exact (kpair_injective_l M pair tag).1 ▸ tr
    intro sr
    haveₛ⟨p,tag⟩ := I.total s n
    exact ⟨p,tag,(prod _).mpr ⟨s,sr,n,nw,tag⟩⟩
  exact ⟨H,hu,fun s t fs ft is' it => (read s).symm.trans
    ((uniform s t fs ft is' it n nw).trans (read t))⟩

end YesMetaZFC.SetTheory.LargeCardinal
