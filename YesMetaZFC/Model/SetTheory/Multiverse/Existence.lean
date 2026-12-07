import YesMetaZFC.Model.SetTheory.Multiverse.SetForcingClosure
import YesMetaZFC.Model.SetTheory.Multiverse.Mirage
import YesMetaZFC.Model.SetTheory.Multiverse.ClassForcingClosure

/-! # Gitman–Hamkins 模型存在定理

将论文的家族呈现在良基小图背景中。内部 ZFC 证书覆盖全部背景公式码，
可计算饱和与可数性则相对于外部自然数和公式。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Model.SmallGraph
universe u

/-- 若 ZFC 一致，则全部外部可数且可计算饱和的 ZFC 世界组成一个复宇宙。 -/
theorem gh_model_exists_l (h : Consistent ZFC) :
    ∃ (ω : SG_set.{u}) (hw : sg_structure.IsOmega ω),
      Mv_axioms_d (gh_sg_m hw) (Gh_family_d (gh_sg_m hw)) := by
  obtain ⟨ω,hw⟩ := ZF.exists_omega (ZFC.models_zf_l sg_project_zfc)
  refine ⟨ω,hw,{
    inhabited := gh_family_inhabited_l hw h
    worlds := fun c hc => ?_
    realizability := fun M z hM N hN => gh_sg_realizability_l hw M N z hM hN
    countability := fun M hM => ?_
    reverse_embedding := gh_sg_reverse_embedding_l hw
    forcing := fun M hM D R z O p => by
      obtain_dep ⟨G,N,hN,h,_⟩ := gh_sg_forcing_l hw M hM D R z O p
      exact ⟨G,N,hN,h⟩
    class_forcing := fun M hM P pres => by
      obtain_dep ⟨G,N,hN,g,h,_⟩ := gh_sg_class_forcing_l hw M hM P pres
      exact ⟨G,N,hN,g,h⟩
    mirage := fun M hM =>
      let z := (gh_family_code_l M hM).1
      ⟨M,z,hM,gh_sg_mirage_l hw M z hM⟩
    reverse_ultrapower := gh_sg_reverse_ultrapower_l hw
    strong_reverse_ultrapower := fun M hM D U hU => ?_
  }⟩
  · obtain_dep ⟨M,hm,z,_,_⟩ := hc
    exact ⟨M,hm,z⟩
  · obtain_dep ⟨z,s,c⟩ := gh_family_code_l M hM
    exact ⟨M,z,hM,gh_sg_countability_l hw M z s c⟩
  · obtain_dep ⟨q,z,h,hu⟩ := gh_sg_strong_reverse_ultrapower_l hw M hM D U hU
    exact_pack ⟨M,z,D,U,q,hM,h,hu⟩

end YesMetaZFC.SetTheory.Multiverse
