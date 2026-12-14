import YesMetaZFC.SetTheory.Stationary.FullNamePool

/-! # 共同 P 中的有界泛型资料与真实名字求值

统一入口保留 O10 的同一个传递模型，同时给 O11 的全部低秩泛型迹、
每个低秩名字支撑上的实际统一求值图，以及任意低秩名字的值覆盖。
所有集合均由前面的构造取得，不把内部求值或跨模型正确性列作前提。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
include hω rank carrier order generic

/-- O10、O11 与低秩名字求值在同一个实际 P 中同时成立。 -/
theoremₛ fe_extension_bounded_l (measurable : Measurable_d I m) :
    let E := extension_l M Z P R P G
    ∃ e : M.Domain → E.Domain, Function.Injective e ∧
      (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ a, Gval_d M P R P G a (e a)) ∧
      ∃ U, E.TransitiveSet U ∧ E.MemberSubset (e V) U ∧
        (∀ x, E.mem x U ∧ E.IsOrdinal x ↔ E.mem x (e m)) ∧
        ∃ nU : Nonempty {x // E.mem x U}, (rt_model_l U nU).Models ZFC ∧
          (∀ D, M.mem D V → ∃ H, E.mem H U ∧
            ∀ y, E.mem y H ↔ ∃ a, M.mem a D ∧ G a ∧ e a = y) ∧
          (∀ S, M.mem S V → Supp_d M P S → ∃ K, E.mem K U ∧ Fn0_d (e S) U K ∧
            ∀ a y, Rd_entry_d a y K ↔ ∃ t, M.mem t S ∧ e t = a ∧ Qval_d M P R P G t y) ∧
          (∀ t y, M.mem t V → Qval_d M P R P G t y → E.mem y U) ∧
          ∃ A q C L f, Fe_quotient_d Z (G := G) e V A q C L ∧ Wc_iso_d C L U f := by
  obtain_dep ⟨e,inj,full,ground,U,trans,cover,height,nU,model,A,q,C,L,f,quot,iso⟩ :=
    fe_extension_p_l hZFC hω rank carrier order generic measurable
  have hE := preserves_zf_l (ft_order_l Z carrier order) Z generic
  exact_pack ⟨e,inj,full,ground,U,trans,cover,height,nU,model,
    fun _ hD => fe_bounded_generic_l hZFC hω rank carrier order generic measurable hE e inj full quot iso hD,
    fun _ hS supp => fe_name_pool_l hZFC hω rank carrier order generic measurable e inj full ground quot iso nU (ZFC.models_zf_l model) hS supp,
    fun _ _ ht val => fe_small_name_value_l hZFC hω rank carrier order generic measurable e inj full ground quot iso nU (ZFC.models_zf_l model) ht val,
    A,q,C,L,f,quot,iso⟩

end YesMetaZFC.SetTheory.Stationary
