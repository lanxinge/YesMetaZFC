import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMapTrace

/-! # 从高度的原像恢复整层

只需目标层的指标有原像。存在对应谓词 Jensen 层是一个 Σ₁ 断言，
把它反射回去后，由宏层唯一性认出其实际像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (cn : Ra_closed_d D N) (cw : Ra_closed_d B W)
    (emb : Spred_s1_emb_d I N D W B σ)
include tn tw cn cw emb

theoremₛ Spred_s1_emb_d.level_preimage_l (bt : Rd_entry_d b θ σ)
    (ot : M.IsOrdinal θ) (lu : Ja_value_d B θ U) (uw : M.mem U W) :
    ∃ V, M.mem V N ∧ M.IsOrdinal b ∧ Ja_value_d D b V ∧ Rd_entry_d V U σ := by
  obtain_dep ⟨c,R,d,S,sn,sw,map⟩ := emb
  let p : Formula 1 1 := .existsE (pr_level_at_m (.bound 1) .newest)
  let ρ : Env (smdl_structure_l I (R := R) sn.1.2.1) 1 :=
    ⟨fun _ => ⟨b,map.inject.1.input_mem_of_pairMember bt⟩,fun _ => ⟨b,map.inject.1.input_mem_of_pairMember bt⟩⟩
  let η : Env (smdl_structure_l I (R := S) sw.1.2.1) 1 :=
    ⟨fun _ => ⟨θ,map.inject.1.output_mem_of_pairMember bt⟩,fun _ => ⟨U,uw⟩⟩
  have law := map.source p (pr_level_at_closed_l _ _ rfl rfl)
    (.existsE (pr_level_at_sigma1_l ..)) ρ η (fun _ => bt)
  have up : Formula.satisfies η p := (Formula.satisfies_exists_iff ..).mpr
    ⟨⟨U,uw⟩,(pr_level_at_sat_l I Z sw tw cw (η.push ⟨U,uw⟩) (.bound 1) .newest).mpr ⟨ot,lu⟩⟩
  obtain_dep ⟨v,hit⟩ := (Formula.satisfies_exists_iff ..).mp (law.mpr up)
  have ⟨ob,lv⟩ := (pr_level_at_sat_l I Z sn tn cn (ρ.push v) (.bound 1) .newest).mp hit
  obtain_dep ⟨T,_,vt⟩ := map.inject.1.2.2 v.val v.property
  have lt := (map.s0_l.level_l I Z sn sw tn tw cn bt vt ob lv).2
  exact ⟨v.val,v.property,ob,lv,ja_value_unique_l K lt lu ▸ vt⟩

omit cn cw in
theoremₛ Spred_s1_emb_d.section_l (vu : Rd_entry_d V U σ) (res : M.IsRestrictionOf I j σ V) :
    Ra_delta_map_d k V U j ∧ Ra_fin_map_d k V D U B j := by
  obtain_dep ⟨_,_,_,_,sn,sw,map⟩ := emb
  have fin := (map.s0_l.fin_map_l k sn sw tn tw).restrict_l Z tn vu res
  exact ⟨⟨fin.inject,fun hd hc ρ η val => map.s0_l.base_l I k sn sw tn tw hd hc ρ η
    (fun i => ((res.2 _ _).mp (val i)).2)⟩,fin⟩

end YesMetaZFC.SetTheory.InnerModel
