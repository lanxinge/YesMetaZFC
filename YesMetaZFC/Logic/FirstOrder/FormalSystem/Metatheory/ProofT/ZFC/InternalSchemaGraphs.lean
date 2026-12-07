import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectTransformRanking
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaTable
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaObjectGraph
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.InternalHornRanking

section _merged_0_SchemaReflectionPlans
/-! # 模式正文、重命名与重命名表的实际分层秩 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaReflectionPlans
open _root_.YesMetaZFC.Automation ObjectHornRanking
set_option autoImplicit false

noncomputable def bodyPlan : Plan where
  tags := [0, 1]
  width := fun _ => 2
  slot := fun _ => 1
  phase := fun _ => 0

theorem body_valid : Valid bodyPlan SchemaObjectGraph.Body.rules :=
  check_sound _ _ (by decide +kernel)

noncomputable def renamePlan : Plan where
  tags := [0, 1, 2, 3, 4, 5]
  width := fun tag => if tag = 0 then 3 else if tag = 4 then 2 else 4
  slot := fun tag => if h : tag = 0 then ⟨0, by simp [h]⟩
    else if h4 : tag = 4 then ⟨1, by simp [h4]⟩
    else if h1 : tag = 1 then ⟨1, by simp [h, h4]⟩ else ⟨2, by simp [h, h4]⟩
  phase := fun tag => match tag with
    | 0 | 4 => 0
    | 1 => 1
    | 3 => 2
    | 2 => 3
    | _ => 4

theorem rename_valid : Valid renamePlan SchemaObjectGraph.Rename.rules :=
  check_sound _ _ (by decide +kernel)

noncomputable def tablePlan : Plan where
  tags := [0, 1]
  width := fun _ => 3
  slot := fun _ => 1
  phase := fun tag => tag

theorem table_valid : Valid tablePlan (ObjectRangeTable.rules SchemaTable.program) :=
  check_sound _ _ (by decide +kernel)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaReflectionPlans
end _merged_0_SchemaReflectionPlans

section _merged_1_InternalSchemaGraphs
/-! # 模式查询所用递归图的内部正反射 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceTraceComposition
open _root_.YesMetaZFC.Automation
set_option autoImplicit false
universe x
variable {𝒩 : Structure.{0,0,0,x} signature}

theorem schema_body_positive (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {root : 𝒩.Carrier .set} (hr : mem 𝒩 root (w 𝒩))
    (hg : Witness (ObjectHorn.step SchemaObjectGraph.Body.rules) root) :
    HornProv 𝒩 SchemaObjectGraph.Body.rules root :=
  horn_valid_positive h𝒩 _ _ SchemaReflectionPlans.body_valid hr hg

theorem schema_rename_positive (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {root : 𝒩.Carrier .set} (hr : mem 𝒩 root (w 𝒩))
    (hg : Witness (ObjectHorn.step SchemaObjectGraph.Rename.rules) root) :
    HornProv 𝒩 SchemaObjectGraph.Rename.rules root :=
  horn_valid_positive h𝒩 _ _ SchemaReflectionPlans.rename_valid hr hg

theorem schema_table_positive (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {root : 𝒩.Carrier .set} (hr : mem 𝒩 root (w 𝒩))
    (hg : Witness (ObjectHorn.step (ObjectRangeTable.rules SchemaTable.program)) root) :
    HornProv 𝒩 (ObjectRangeTable.rules SchemaTable.program) root :=
  horn_valid_positive h𝒩 _ _ SchemaReflectionPlans.table_valid hr hg

theorem iteration_positive (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {root : 𝒩.Carrier .set} (hr : mem 𝒩 root (w 𝒩))
    (hg : Witness (ObjectHorn.step ObjectUnaryIteration.rules) root) :
    HornProv 𝒩 ObjectUnaryIteration.rules root :=
  horn_valid_positive h𝒩 _ _ ObjectHornRanking.iteration_valid hr hg

theorem project_quotation_positive (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {root : 𝒩.Carrier .set} (hr : mem 𝒩 root (w 𝒩))
    (hg : Witness (ObjectHorn.step ObjectProjectQuotation.rules) root) :
    HornProv 𝒩 ObjectProjectQuotation.rules root :=
  horn_valid_positive h𝒩 _ _ ObjectHornRanking.project_valid hr hg

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_1_InternalSchemaGraphs
