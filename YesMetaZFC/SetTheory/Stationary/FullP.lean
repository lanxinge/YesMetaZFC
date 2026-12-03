import YesMetaZFC.SetTheory.Stationary.FullPHeight
import YesMetaZFC.SetTheory.Stationary.FullExtensionGround

/-! # 上方全平稳塔的实际共同传递模型 P

从原始可测性与真实全塔泛型直接构造扩张内的集合 P。它是原始塔
V_{J(m)} 的实际坍塌，满足 ZFC，序数高度为 check(m)，并包含整个地面 V_m。
输出同时保留实际内部商与坍塌图，供后续有界泛型和下方塔比较使用。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
include hω rank carrier order generic

/-- O10 的实际构造入口；无需另供良基性、固定高度或地面覆盖证明。 -/
theorem fe_extension_p_l (measurable : Measurable_d I m) :
    let E := extension_l M Z P R P G
    ∃ e : M.Domain → E.Domain, Function.Injective e ∧
      (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ a, Gval_d M P R P G a (e a)) ∧
      ∃ U, E.TransitiveSet U ∧ E.MemberSubset (e V) U ∧
        (∀ x, E.mem x U ∧ E.IsOrdinal x ↔ E.mem x (e m)) ∧
        ∃ nU : Nonempty {x // E.mem x U}, (rt_model_l U nU).Models ZFC ∧
          ∃ A q C L f, Fe_quotient_d Z (G := G) e V A q C L ∧ Wc_iso_d C L U f := by
  have O := ft_order_l Z carrier order
  have fj := measurable_fully_jonsson_l hZFC hω measurable
  obtain ⟨e,inj,full,ground,A,q,C,L,U,f,quot,iso,nU,model⟩ :=
    fe_extension_model_l hZFC hω rank carrier order generic fj.2.1 fj.2.2.1 fj.2.2.2.1
      (ft_jonsson_measurable_l hZFC hω measurable) O
  have hE := preserves_zf_l O Z generic
  refine ⟨e,inj,full,ground,U,iso.transitive,?_,
    fe_p_height_l hZFC hω rank carrier order generic hE e inj full quot iso measurable,
    nU,model,A,q,C,L,f,quot,iso⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (full V y).mp hy
  exact fe_ground_cover_l hZFC hω rank carrier order generic fj.2.1 fj.2.2.1 fj.2.2.2.1 hE e inj full quot iso hx

end YesMetaZFC.SetTheory.Stationary
