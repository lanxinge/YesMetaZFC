import YesMetaZFC.SetTheory.Stationary.FullTowerSetlike
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.CumulativeFunction
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

/-! # 塔高以下的真实代表界

不可达层内的条件具有严格小于塔高的大小。正则性把条件上的序数值域界在
塔高以下，也把 V_m 值函数的实际图收回 V_m。这两种界分别服务 J(m) 的前驱
识别与扩张内部的集合商构造；没有限制整个原始超幂的代表。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
include order generic

/-- 属于常值像 J(B) 的元素确有一个以 B 为值域界的地面代表图。 -/
theorem ft_image_representative_l {B : M.Domain} {p q : Ft_raw_m hZF order generic}
    (image : Ft_image_d hZF order generic B q) (member : ft_member_d hZF order generic p q) :
    ∃ r : Ft_rep_m I G, ft_class_l hZF order generic r = p ∧ M.IsSetFunctionFromTo I r.graph r.condition B := by
  obtain ⟨c, constant, rfl⟩ := image
  induction p using Quotient.inductionOn with
  | h s =>
    obtain_dep ⟨r, eq, fn⟩ := ft_bounded_representative_l hZF (fun a y x edge hxy => by
      have ha := (c.domain a).mpr ⟨y, edge⟩
      exact c.function.2 a y B edge (constant a ha) ▸ hxy) member
    exact ⟨r, ((ft_class_eq_l hZF order generic s r).mpr eq).symm, fn⟩

/-- 已有真实值域界的代表，在商中属于该界的常值像。 -/
theorem ft_representative_member_l {B : M.Domain} (r : Ft_rep_m I G)
    (fn : M.IsSetFunctionFromTo I r.graph r.condition B) : ∃ q,
    Ft_image_d hZF order generic B q ∧ ft_member_d hZF order generic (ft_class_l hZF order generic r) q := by
  obtain_dep ⟨c, constant⟩ := ft_const_rep_l hZF generic B
  obtain_dep ⟨a, ha, ar, ac⟩ := ft_generic_common_l order generic r.generic c.generic
  refine_pack ⟨ft_class_l hZF order generic c, ⟨c, constant, rfl⟩, a, ha, ar, ac, fun z hz => ?_⟩
  obtain_dep ⟨x, hx⟩ := r.eval_total_l I hZF.1 ar hz
  have hB : M.mem x B := hx.elim fun _ h => fn.output_mem_of_pairMember h.2
  exact ⟨x, B, hx, constant.eval_l hZF ac hz, hB⟩

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (above : M.mem ω m)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
include hω above regular strong rank carrier order generic

/-- J(m) 的每个前驱已经落在某个严格较低的常值序数像以下。 -/
theorem ft_height_bound_l {p jm : Ft_raw_m Z order generic}
    (image : Ft_image_d Z order generic m jm) (member : ft_member_d Z order generic p jm) :
    ∃ β q, M.mem β m ∧ Ft_image_d Z order generic β q ∧ ft_member_d Z order generic p q := by
  obtain_dep ⟨r, eq, fn⟩ := ft_image_representative_l Z order generic image member
  have hA := ((carrier r.condition).mp (generic.proper r.condition r.generic).1).1
  obtain_dep ⟨μ,hμ,small⟩ := ZFC.inaccessible_member_small_l hZFC hω above regular strong rank hA
  obtain_dep ⟨β,hβ,bounded⟩ := ZF.ord_range_bound_l I Z regular hμ small fn
  obtain_dep ⟨q, jq, below⟩ := ft_representative_member_l Z order generic r bounded
  exact ⟨β, q, hβ, jq, eq ▸ below⟩

/-- 目标秩片段 J(V_m) 的每个元素都有整张图属于 V_m 的实际代表。 -/
theorem ft_rank_representative_l {p jV : Ft_raw_m Z order generic}
    (image : Ft_image_d Z order generic V jV) (member : ft_member_d Z order generic p jV) :
    ∃ r : Ft_rep_m I G, ft_class_l Z order generic r = p ∧
      M.mem r.condition V ∧ M.mem r.graph V ∧ M.IsSetFunctionFromTo I r.graph r.condition V := by
  obtain_dep ⟨r, eq, fn⟩ := ft_image_representative_l Z order generic image member
  have hA := ((carrier r.condition).mp (generic.proper r.condition r.generic).1).1
  obtain_dep ⟨μ, hμ, small⟩ := ZFC.inaccessible_member_small_l hZFC hω above regular strong rank hA
  obtain_dep ⟨_, _, _, graph⟩ := ZF.v_small_function_l Z regular hμ small hA rank fn
  exact ⟨r, eq, hA, graph, fn⟩

end YesMetaZFC.SetTheory.Stationary
