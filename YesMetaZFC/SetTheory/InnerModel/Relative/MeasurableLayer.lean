import YesMetaZFC.SetTheory.InnerModel.Relative.TransitiveRecognition
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalSupport
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer

/-! # 可测高度处的原相对评价层 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 从不可达秩段取得相对构造层，保留完整序数截口及内部的相对构造性。 -/
theorem ja_inaccessible_layer_l {ω B S κ : M.Domain} (hw : M.IsOmega ω)
    (tc : Tc_d B S) (reals : ∀ x, M.mem x B → Fn0_d ω ω x) (wκ : M.mem ω κ)
    (reg : M.IsRegularCardinal I κ) (strong : M.IsStrongLimitCardinal I κ) :
    ∃ X, Ja_value_d S κ X ∧
      (∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a) ∧
      ∃ nx : Nonempty {x // M.mem x X}, (rt_model_l X nx).Models ZF ∧
        ∃ s : (rt_model_l X nx).Domain, s.val = S ∧ ∀ x : (rt_model_l X nx).Domain, La_d s x := by
  let oκ := reg.isCardinal.1
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z oκ
  have wV := ZF.v_ordinal_mem_l I Z rank wκ
  obtain_dep ⟨A,space⟩ := ZF.exists_functionSpace Z I ω ω
  have AV := ZF.v_function_space_mem_l I Z rank reg.isLimitOrdinal wV (fun _ h => h) space
  have BV := v_subset_mem_l I rank AV (fun x hx => (space x).mpr (fn0_function_l (ZF.modelsKP Z) (reals x hx)))
  obtain_dep ⟨β,U,βκ,rU,sub⟩ := (ZF.v_unfold_l I Z rank B).mp BV
  obtain_dep ⟨γ,γκ,βγ⟩ := reg.isLimitOrdinal.2.2 β βκ
  obtain_dep ⟨W,rW⟩ := ZF.v_exists_l I Z (oκ.mem γκ)
  have BW := (ZF.v_unfold_l I Z rW B).mpr ⟨β,U,βγ,rU,sub⟩
  have SV := v_subset_mem_l I rank (ZF.v_mem_l I Z rW rank γκ) (tc.2.2 W (v_transitive_l I rW) BW)
  let nv : Nonempty {a // M.mem a V} := ⟨⟨ω,wV⟩⟩
  obtain_dep ⟨_,_,model,theory⟩ := zc_inaccessible_l CM hw wκ reg strong rank
  have zV := ZFC.models_zf_l (theory.membership_l I Z hw model nv)
  have cutV a : M.mem a κ ↔ M.mem a V ∧ M.IsOrdinal a :=
    ⟨fun ha => ⟨ZF.v_ordinal_mem_l I Z rank ha,oκ.mem ha⟩,fun h => ZF.v_ordinal_height_l Z rank h.2 h.1⟩
  let sV : (rt_model_l V nv).Domain := ⟨S,SV⟩
  obtain_dep ⟨X,lev⟩ := ja_value_exists_l S (ZF.models_kpi_l Z) κ
  have subV := (ja_level_class_l Z (v_transitive_l I rank) nv zV sV oκ cutV lev).1
  have subX := ja_ordinal_subset_l (ZF.models_kpi_l Z) tc.1 oκ lev
  exact ⟨X,lev,fun a => ⟨fun h => ⟨subX a h,oκ.mem h⟩,fun h => (cutV a).mpr ⟨subV a h.1,h.2⟩⟩,
    ja_level_zf_l Z (v_transitive_l I rank) nv zV sV tc.1 oκ cutV lev⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
