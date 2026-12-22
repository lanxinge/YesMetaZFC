import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedNames
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptanceImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryCut

/-! # 从生成元界计算超幂中的索引

源为可接受的极限层。先用共尾性把可接受性和临界点的基数性送到目标，
在 χ 与 j(d) 之间取首个不能单射到 χ 的序数 θ。
对应的被动初段由 J_{j(d)} 内的遗传大小判据精确选出。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {θ W : M.Domain}

theoremₛ Eg_cofinal_d.limit_l (oc : M.IsOrdinal χ) (dc : M.mem d χ)
    (high : Eg_cofinal_d ω X j d χ) : M.IsLimitOrdinal χ :=
  ⟨oc,⟨d,dc⟩,fun i ic => (high i ic).imp fun _ h => ⟨h.1,h.2.1⟩⟩

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (acc : Ra_acceptable_d k A α) (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (ty : M.TransitiveSet Y) (span : Eg_hull_d ω X j d L Y)
    (ol : M.IsOrdinal L) (dc : M.mem d χ) (cl : M.mem χ L)
    (high : Eg_cofinal_d ω X j d χ) (bound : Eg_bound_d ω X j d L χ)
include hw lim lx acc emb crit ty span ol dc cl high bound

/-- 索引、目标谓词和被动初段由同一个嵌入得到。这里尚未要求源等于此初段。 -/
theoremₛ Eg_hull_d.index_l :
    Ra_card_d χ Y ∧ M.mem χ d' ∧ ∃ D E B η θ W,
      InnerModel.Ja_value_d A d D ∧ Ra_height_d d D ∧ Rd_entry_d D E j ∧
      InnerModel.Ja_value_d B d' E ∧ Ra_height_d d' E ∧
      M.IsOrdinal η ∧ InnerModel.Ja_value_d B η Y ∧ Ra_acceptable_d k B η ∧
      M.mem χ θ ∧ M.MemberSubset θ d' ∧ Ra_card_d θ Y ∧ Ra_local_size_d χ θ Y ∧
      M.IsLimitOrdinal θ ∧ InnerModel.Ja_value_d B θ W ∧ Ra_height_d θ W ∧
      Ra_agree_d χ W Y ∧ M.MemberSubset W E ∧ ∀ x, M.mem x W ↔ Ra_hered_d χ E x := by
  have base := ja_generated_source_l Z hw lim.1 lx crit.source
  have co := span.cofinal_l Z hw base emb crit.image
  have cy := span.cardinal_l Z hw base emb crit ty high ol cl bound
  have cd := bound.below_l Z hw base emb crit cl
  have dx := crit.card_l Z emb lim.1 lx (fun _ h => h) crit.source
  have big := emb.card_l Z base.transitive co crit.image dx
  obtain_dep ⟨_,D,E,B,ld,hd,de,he,_,⟨η,oy,ly⟩,fin,le⟩ :=
    crit.critical_level_l Z hw emb ty co lim.1 lx
  have ay := emb.acceptable_l Z fin co lim lx oy ly acc
  obtain_dep ⟨θ,W,ct,td,card,small,lt,lw,ht,agree,we,read⟩ :=
    big.hereditary_cut_l Z hw (high.limit_l cy.2.1 dc) oy ly ay cd le
      (ty E (emb.inject.1.output_mem_of_pairMember de))
  exact ⟨cy,cd,D,E,B,η,θ,W,ld,hd,de,le,he,oy,ly,ay,ct,td,card,small,lt,lw,ht,agree,we,read⟩

end YesMetaZFC.SetTheory.LargeCardinal
