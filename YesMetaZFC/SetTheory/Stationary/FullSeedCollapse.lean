import YesMetaZFC.SetTheory.Stationary.FullTowerSeed
import YesMetaZFC.SetTheory.Stationary.FullTowerLos
import YesMetaZFC.SetTheory.Collapse.Mostowski

/-! # 传递地面集合的真实内部坍塌副本

种子的成员已精确识别为 J``X。若 X 传递，地面外延性与 J 的原子反映给出
种子诱导结构的外延性。原始商的已证 ZFC 模型性允许实际执行 Mostowski 坍塌，
并证明副本的全部前驱恰对应地面成员；不假设原始塔商整体良基。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (hV : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l Z order generic
include hω hV order generic

section Refine
variable (refines : Ft_refines_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
include refines

omit hω hV order in
private theorem ft_points_l (a : M.Domain) (ha : G a) : ∃ z, M.mem z a := by
  obtain_dep ⟨_,_,_,_,stat⟩ := refines.valid a (generic.proper a ha).1
  exact stat.2.2.1

theorem ft_seed_extensional_l {X : M.Domain} {s : Ft_rep_m I G} (seed : Ft_seed_d I X s)
    (transitive : M.TransitiveSet X) :
    Mc_ext_d (M := ft_structure_l Z order generic) (ft_class_l Z order generic s) := by
  intro a ha b hb same
  have exactSeed := ft_seed_refine_exact_l hZFC hω hV order generic refines seed
  have points := ft_points_l hZFC generic refines
  obtain_dep ⟨x, hx, jx⟩ := (exactSeed a).mp ha
  obtain_dep ⟨y, hy, jy⟩ := (exactSeed b).mp hb
  apply (ft_image_eq_l Z order generic points jx jy).mpr
  have agree z (hz : M.mem z X) : M.mem z x ↔ M.mem z y := by
    obtain_dep ⟨c, jc⟩ := ft_image_total_l Z order generic z
    have hc := (exactSeed c).mpr ⟨z, hz, jc⟩
    exact (ft_image_member_l Z order generic points jc jx).symm.trans
      ((same c hc).trans (ft_image_member_l Z order generic points jc jy))
  exact Z.1.eq_of_same_members x y (fun z =>
    ⟨fun hz => (agree z (transitive x hx z hz)).mp hz,
      fun hz => (agree z (transitive y hy z hz)).mpr hz⟩)

/-- 常值像再经真实内部坍塌图得到地面对象的副本。 -/
noncomputable def Ft_copy_d (F : Ft_raw_m Z order generic) (x : M.Domain)
    (q : Ft_raw_m Z order generic) : Prop :=
  ∃ p, Ft_image_d Z order generic x p ∧ Rd_entry_d (M := N) p q F

/-- 实际种子同构的地面读取；用于原商及其真实秩子模型中构造的坍塌。 -/
theorem ft_seed_iso_copy_l {X : M.Domain} {s : Ft_rep_m I G} {B F : (N).Domain}
    (seed : Ft_seed_d I X s) (trans : (N).TransitiveSet B)
    (iso : Mc_iso_d (M := N) (ft_class_l Z order generic s) B F) :
    (∀ x, M.mem x X → ∃ q, (N).mem q B ∧ Ft_copy_d hZFC order generic F x q) ∧
    (∀ q, (N).mem q B → ∃ x, M.mem x X ∧ Ft_copy_d hZFC order generic F x q) ∧
    (∀ x q, Ft_copy_d hZFC order generic F x q → ∀ v,
      (N).mem v q ↔ ∃ y, M.mem y x ∧ Ft_copy_d hZFC order generic F y v) := by
  have exactSeed := ft_seed_refine_exact_l hZFC hω hV order generic refines seed
  have points := ft_points_l hZFC generic refines
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain_dep ⟨p, image⟩ := ft_image_total_l Z order generic x
    have hp := (exactSeed p).mpr ⟨x, hx, image⟩
    obtain_dep ⟨q, hq, edge⟩ := iso.function.2.1 p hp
    exact ⟨q, hq, p, image, edge⟩
  · intro q hq
    obtain_dep ⟨p, edge⟩ := iso.onto q hq
    obtain_dep ⟨x, hx, image⟩ := (exactSeed p).mp
      (iso.function.bound_l edge).1
    exact ⟨x, hx, p, image, edge⟩
  · rintro x q ⟨p, image, edge⟩ v
    constructor
    · intro hvq
      have hvB := trans q (iso.function.bound_l edge).2 v hvq
      obtain_dep ⟨p', edge'⟩ := iso.onto v hvB
      have hp' := (iso.function.bound_l edge').1
      obtain_dep ⟨y, _, image'⟩ := (exactSeed p').mp hp'
      have member := (iso.member p' p v q edge' edge).mpr hvq
      exact ⟨y, (ft_image_member_l Z order generic points image' image).mp member, p', image', edge'⟩
    · rintro ⟨y, hyx, p', image', edge'⟩
      exact (iso.member p' p v q edge' edge).mp
        ((ft_image_member_l Z order generic points image' image).mpr hyx)

/-- 真正执行种子坍塌；副本的所有前驱都由地面成员穷尽。 -/
theorem ft_seed_copy_l {X : M.Domain} {s : Ft_rep_m I G} (seed : Ft_seed_d I X s)
    (transitive : M.TransitiveSet X) : ∃ B F : (N).Domain,
    (N).TransitiveSet B ∧ Mc_iso_d (M := N) (ft_class_l Z order generic s) B F ∧
    (∀ x, M.mem x X → ∃ q, (N).mem q B ∧ Ft_copy_d hZFC order generic F x q) ∧
    (∀ q, (N).mem q B → ∃ x, M.mem x X ∧ Ft_copy_d hZFC order generic F x q) ∧
    (∀ x q, Ft_copy_d hZFC order generic F x q → ∀ v,
      (N).mem v q ↔ ∃ y, M.mem y x ∧ Ft_copy_d hZFC order generic F y v) := by
  obtain_dep ⟨B, F, trans, iso, _⟩ := mc_collapse_l
    (ft_models_kpi_l hZFC hω hV refines order generic)
    (ft_seed_extensional_l hZFC hω hV order generic refines seed transitive)
  exact ⟨B, F, trans, iso, ft_seed_iso_copy_l hZFC hω hV order generic refines seed trans iso⟩

end Refine

include carrier

/-- 每个低秩传递地面集合都有实际内部传递副本，不再输入坍塌存在性。 -/
theorem ft_rank_copy_l (hδ : M.IsLimitOrdinal δ) {X : M.Domain}
    (hX : M.mem X V) (transitive : M.TransitiveSet X) : ∃ B F : (N).Domain,
    (N).TransitiveSet B ∧
    (∀ x, M.mem x X → ∃ q, (N).mem q B ∧ Ft_copy_d hZFC order generic F x q) ∧
    (∀ q, (N).mem q B → ∃ x, M.mem x X ∧ Ft_copy_d hZFC order generic F x q) ∧
    (∀ x q, Ft_copy_d hZFC order generic F x q → ∀ v,
      (N).mem v q ↔ ∃ y, M.mem y x ∧ Ft_copy_d hZFC order generic F y v) ∧
    (∀ x, Acc M.mem x → ∀ q, Ft_copy_d hZFC order generic F x q → Acc (N).mem q) ∧
    (Acc M.mem X → Acc (N).mem B) := by
  obtain_dep ⟨A, Y, hA, hY, sub⟩ := ft_generic_support_l hZFC hω hδ hV carrier order generic hX
  obtain_dep ⟨s, _, _, seed⟩ := ft_seed_rep_l I Z hA hY sub
  obtain_dep ⟨B, F, trans, _, total, onto, pred⟩ :=
    ft_seed_copy_l hZFC hω hV order generic (Ft_carrier_d.refines_l I carrier) seed transitive
  have transfer : ∀ x, Acc M.mem x → ∀ q, Ft_copy_d hZFC order generic F x q → Acc (N).mem q := by
    intro x accessible
    induction accessible with
    | intro x _ ih =>
      intro q copy
      refine Acc.intro q (fun v hv => ?_)
      obtain_dep ⟨y, hyx, image⟩ := (pred x q copy v).mp hv
      exact ih y hyx v image
  refine_pack ⟨B, F, trans, total, onto, pred, transfer, fun accessible => ?_⟩
  refine Acc.intro B (fun q hq => ?_)
  obtain_dep ⟨x, hx, copy⟩ := onto q hq
  exact transfer x (accessible.inv hx) q copy

end YesMetaZFC.SetTheory.Stationary
