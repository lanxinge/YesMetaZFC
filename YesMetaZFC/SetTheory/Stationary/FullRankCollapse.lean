import YesMetaZFC.SetTheory.Stationary.FullExtensionRank
import YesMetaZFC.SetTheory.Collapse.RelationExistence

/-! # 真实泛型扩张中的目标秩片段坍塌

两张地面编译表、扩张内实际代表商、严格下降的实际秩函数以及坍塌图依次
实际构造。最终 P 是扩张的对象且扩张证明其传递；此处没有宣称原始 N 整体
外部良基，也没有将 N 内部的传递集直接认作扩张中的字面传递集。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
include hω rank carrier order generic

/-- 实际秩表把关系拉回扩张内的地面序数序，从而在扩张中坍塌。 -/
theorem fe_rank_collapse_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m) (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {A q C L : E.Domain} (quot : Fe_quotient_d Z (G := G) e V A q C L) :
    Wf_rel_d C L ∧ ∃ U f, Fn0_d C U f ∧ Wc_graph_d C L f ∧
      (∀ x, E.mem x U ↔ ∃ a, Rd_entry_d a x f) ∧ E.TransitiveSet U := by
  have limit := regular.isLimitOrdinal
  obtain_dep ⟨F,fn,read⟩ := ft_rank_table_exists_l hZFC hω above regular strong rank carrier
  obtain_dep ⟨T,fnT,readT⟩ := fo_table_exists_l Z limit rank
  have wf := fe_quotient_wf_l hZFC hω limit rank carrier order generic hE e inj full quot fn read fnT readT
    above regular strong cofinal
  exact ⟨wf,wc_collapse_l (ZF.modelsKP hE) (ZF.separates_l hE) wf⟩

/-- 全部构造在真实名字商扩张中实现，输出真正的传递坍塌集合与坍塌图。 -/
theorem fe_extension_collapse_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m) (O : Cond_order_d M P R P) :
    let E := extension_l M Z P R P G
    ∃ e : M.Domain → E.Domain, Function.Injective e ∧
      (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ a, Gval_d M P R P G a (e a)) ∧
      ∃ A q C L U f, Fe_quotient_d Z (G := G) e V A q C L ∧ Wf_rel_d C L ∧
        Fn0_d C U f ∧ Wc_graph_d C L f ∧
        (∀ x, E.mem x U ↔ ∃ a, Rd_entry_d a x f) ∧ E.TransitiveSet U := by
  obtain_dep ⟨e,inj,full,ground,A,q,C,L,quot⟩ := fe_extension_quotient_l Z order generic O V
  have hE := ZFC.models_zf_l (preserves_zfc_l O hZFC generic)
  obtain_dep ⟨wf,U,f,fn,graph,range,transitive⟩ := fe_rank_collapse_l hZFC hω rank carrier order generic
    above regular strong cofinal hE e inj full quot
  exact_pack ⟨e,inj,full,ground,A,q,C,L,U,f,quot,wf,fn,graph,range,transitive⟩

end YesMetaZFC.SetTheory.Stationary
