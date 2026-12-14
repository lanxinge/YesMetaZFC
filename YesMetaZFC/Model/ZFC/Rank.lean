import YesMetaZFC.Model.ZF.Quotient
import YesMetaZFC.Model.SetTheory.ProjectSoundness
import YesMetaZFC.Model.ZFC.Pure.PureModel
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Choice

/-! # 良基树秩模型的 Jensen 内模型

取秩模型的外延商为 ZF 地模型。在该商内部取 Jensen 构造层级，
由其可定义全局良序验证选择公理。最终结构使用原一阶签名与原生等号。
-/
namespace YesMetaZFC.Model.RankModel
open SetTheory SetTheory.Definitional.Project
open Logic.FirstOrder Logic.FirstOrder.FormalSystem.ProofT.ZFC
universe u

/-- 只保留地模型内可构造的商元素，沿用地模型的隶属关系。 -/
noncomputable def rk_constructible : SetTheory.Structure.{u+1} :=
  InnerModel.l_model_l (ZF.models_kpi_l rk_ground_zf.{u})

theoremₛ rk_constructible_zfc : rk_constructible.{u}.Models SetTheory.ZFC :=
  InnerModel.l_model_zfc_l rk_ground_zf

/-- 新的纯隶属语言 ZFC 模型。 -/
noncomputable def rk_zfc_model : Logic.FirstOrder.Structure.{0,0,0,u+1} ℒ :=
  FirstOrderSemantics.model_l rk_constructible

theoremₛ rk_models_zfc : Theory.Models rk_zfc_model.{u} PureModel.theory :=
  FirstOrderSemantics.model_models_l rk_constructible_zfc

end YesMetaZFC.Model.RankModel
