import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalModel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage
import YesMetaZFC.SetTheory.InnerModel.OrdinalPresentation
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallModel

/-! # 低层良基关系的像

传递源内有 KP 和分离时，把关系在源内坍塌。坍塌方程是有界的，
故像关系在背景模型中良基。目标只需有界初等图，不需子集封闭。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

open Model.Forcing.Internal

/-- 只需源模型自己断言良基。将它的坍塌图送出，就得到外部良基性。 -/
theoremₛ Ra_delta_map_d.inner_wf_l (tr : M.TransitiveSet V) (ne : Nonempty {x // M.mem x V})
    (l : (rt_model_l V ne).Models KP) (sep : Sep_schema_d (rt_model_l V ne))
    (map : Ra_delta_map_d k V W j) (de : Rd_entry_d D E j) (rs : Rd_entry_d R S j)
    (inner : Wf_rel_d (M := rt_model_l V ne) ⟨D,map.inject.1.input_mem_of_pairMember de⟩
      ⟨R,map.inject.1.input_mem_of_pairMember rs⟩) : Wf_rel_d E S := by
  let N := rt_model_l V ne
  let a : N.Domain := ⟨D,map.inject.1.input_mem_of_pairMember de⟩
  let r : N.Domain := ⟨R,map.inject.1.input_mem_of_pairMember rs⟩
  haveₛ⟨B,g,fn,graph,onto,tb⟩ := wc_collapse_l l sep inner
  have col : Wc_map_d a r B g := ⟨tb,fn,fun x hx =>
    ((onto x).mp hx).imp fun q h => ⟨(fn.bound_l h).1,h⟩,
    fun p _ x _ px y _ => (graph.2 p x px).2.2 y⟩
  have old : Wc_map_d D R B.val g.val :=
    wc_image_l l.1 Z.1 Subtype.val (fun _ _ e => Subtype.ext e) (rt_model_full_l tr ne) col
  haveₛ⟨U,_,bu⟩ := map.inject.1.2.2 B.val B.property
  haveₛ⟨f,_,gf⟩ := map.inject.1.2.2 g.val g.property
  have new : Wc_map_d E S U f := by
    transferₛ from old via map.delta using [de,rs,bu,gf,wc_map_delta_l] reading wc_map_sat_l
  exact new.well_founded_l k

theoremₛ Ra_delta_map_d.well_founded_l (tr : M.TransitiveSet V) (ne : Nonempty {x // M.mem x V})
    (l : (rt_model_l V ne).Models KP) (sep : Sep_schema_d (rt_model_l V ne))
    (map : Ra_delta_map_d k V W j) (de : Rd_entry_d D E j) (rs : Rd_entry_d R S j)
    (wf : Wf_rel_d D R) : Wf_rel_d E S := by
  exact map.inner_wf_l Z tr ne l sep de rs (image_wf_reflect_l Subtype.val (rt_model_full_l tr ne) wf)

theoremₛ Ra_power_cut_d.well_founded_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d)
    (lb : M.IsLimitOrdinal b) (lv : Ja_value_d A b V) (ht : Ra_height_d b V)
    (db : M.mem d b) (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
    (vx : M.mem V X) (map de rs wf) : Wf_rel_d E S := by
  have ne : Nonempty {x // M.mem x V} := ⟨⟨d,((ht d).mp db).1⟩⟩
  have l := ZFCMinus.models_kp_l (cut.model_l Z hw ld lb lv ht db num vx ne)
  exact map.well_founded_l Z (ja_value_trans_l K lv) ne l
    (fun φ => cut.separation_l Z hw lb lv ht db num vx ne φ) de rs wf

end YesMetaZFC.SetTheory.InnerModel
