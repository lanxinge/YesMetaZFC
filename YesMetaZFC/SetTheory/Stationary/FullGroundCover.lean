import YesMetaZFC.SetTheory.Stationary.FullRankModel
import YesMetaZFC.SetTheory.Stationary.FullSeedCollapse
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # 地面低秩集合在实际目标秩模型中的覆盖

种子 J``T 是 J(T) 的实际子集，因而属于 J(Vm)。在这个已证明满足 ZFC 的
真实秩子模型中执行 Mostowski 坍塌，得到仍属于 J(Vm) 的图与值域。
通过传递性把图读回原始商，再给出地面副本的全部前驱；无需整体良基性。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 传递子模型中已有的实际成员同构，在背景中仍是同一张完整同构图。 -/
theorem gc_iso_up_l (hE : Extensional M) {W : M.Domain} (trans : M.TransitiveSet W)
    (nw : Nonempty {x // M.mem x W}) (A B F : (rt_model_l W nw).Domain)
    (iso : Mc_iso_d A B F) : Mc_iso_d A.val B.val F.val := by
  have fn := (rt_fn_l trans nw hE A B F).mp iso.function
  refine ⟨⟨fn, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain_dep ⟨a, edge⟩ := iso.onto ⟨y, trans B.val B.property y hy⟩ hy
    exact ⟨a.val, (rt_entry_l trans nw hE a _ F).mp edge⟩
  · intro a b x y ax by'
    have ha := rd_entry_transitive_l trans F.property ax
    have hb := rd_entry_transitive_l trans F.property by'
    exact iso.member ⟨a, ha.1⟩ ⟨b, hb.1⟩ ⟨x, ha.2⟩ ⟨y, hb.2⟩
      ((rt_entry_l trans nw hE _ _ F).mpr ax) ((rt_entry_l trans nw hE _ _ F).mpr by')
  · intro a b y ay by'
    have ha := rd_entry_transitive_l trans F.property ay
    have hb := rd_entry_transitive_l trans F.property by'
    exact congrArg Subtype.val (iso.injective ⟨a, ha.1⟩ ⟨b, hb.1⟩ ⟨y, ha.2⟩
      ((rt_entry_l trans nw hE _ _ F).mpr ay) ((rt_entry_l trans nw hE _ _ F).mpr by'))

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l Z order generic
local_alias "NZ" => ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)
local_alias "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)))
include hω rank carrier order generic

/-- 地面传递 T 的真实坍塌在 J(Vm) 内完成，保留原种子与完整同构图。 -/
theorem ft_ground_transitive_collapse_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m)
    {k W : (N).Domain} (hk : Ft_image_d Z order generic m k) (hW : Ft_image_d Z order generic V W)
    {T : M.Domain} (hT : M.mem T V) (transT : M.TransitiveSet T) :
    ∃ (s : Ft_rep_m I G) (B F : (N).Domain), Ft_seed_d I T s ∧
      (N).mem (ft_class_l Z order generic s) W ∧ (N).mem B W ∧ (N).mem F W ∧
      (N).TransitiveSet B ∧ Mc_iso_d (ft_class_l Z order generic s) B F := by
  have limit := regular.isLimitOrdinal
  obtain_dep ⟨rankW, transW, nw, modelW⟩ := ft_inacc_rank_model_l hZFC hω rank carrier order generic above regular strong hk hW
  obtain_dep ⟨A, Y, hA, hY, sub⟩ := ft_generic_support_l hZFC hω limit rank carrier order generic hT
  obtain_dep ⟨s, _, _, seed⟩ := ft_seed_rep_l I Z hA hY sub
  obtain_dep ⟨t, imageT⟩ := ft_image_total_l Z order generic T
  have htW : (N).mem t W := (ft_image_member_l Z order generic (fun _ hq => ft_generic_point_l Z carrier generic hq) imageT hW).mpr hT
  have subset : (N).MemberSubset (ft_class_l Z order generic s) t := by
    intro p hp
    obtain_dep ⟨x, hx, image⟩ := (ft_seed_exact_l hZFC hω rank carrier order generic seed p).mp hp
    exact (ft_image_member_l Z order generic (fun _ hq => ft_generic_point_l Z carrier generic hq) image imageT).mpr hx
  have hsW := v_subset_mem_l NI rankW htW subset
  let K := rt_model_l W nw
  let S : K.Domain := ⟨ft_class_l Z order generic s, hsW⟩
  have ext : Mc_ext_d (M := K) S := by
    intro a ha b hb same
    apply Subtype.ext
    exact ft_seed_extensional_l hZFC hω rank order generic (Ft_carrier_d.refines_l _ carrier) seed transT a.val ha b.val hb
      (fun z hz => same ⟨z, transW _ hsW z hz⟩ hz)
  obtain_dep ⟨B, F, transB, iso, _⟩ := mc_collapse_l (ZF.models_kpi_l (ZFC.models_zf_l modelW)) ext
  have transB' : (N).TransitiveSet B.val := fun x hx y hy =>
    transB ⟨x, transW B.val B.property x hx⟩ hx
      ⟨y, transW x (transW B.val B.property x hx) y hy⟩ hy
  have iso' := gc_iso_up_l NZ.1 transW nw S B F iso
  exact_pack ⟨s,B.val,F.val,seed,hsW,B.property,F.property,transB',iso'⟩

/-- 同一实际图给出全体地面副本，并穷尽每个副本的全部前驱。 -/
theorem ft_ground_transitive_cover_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m)
    {k W : (N).Domain} (hk : Ft_image_d Z order generic m k) (hW : Ft_image_d Z order generic V W)
    {T : M.Domain} (hT : M.mem T V) (transT : M.TransitiveSet T) : ∃ B F : (N).Domain,
    (N).mem B W ∧ (N).mem F W ∧ (N).TransitiveSet B ∧
    (∀ x, M.mem x T → ∃ q, (N).mem q B ∧ Ft_copy_d hZFC order generic F x q) ∧
    (∀ q, (N).mem q B → ∃ x, M.mem x T ∧ Ft_copy_d hZFC order generic F x q) ∧
    (∀ x q, Ft_copy_d hZFC order generic F x q → ∀ v,
      (N).mem v q ↔ ∃ y, M.mem y x ∧ Ft_copy_d hZFC order generic F y v) := by
  obtain_dep ⟨s,B,F,seed,_,hB,hF,trans,iso⟩ :=
    ft_ground_transitive_collapse_l hZFC hω rank carrier order generic above regular strong hk hW hT transT
  exact_pack ⟨B,F,hB,hF,trans,ft_seed_iso_copy_l hZFC hω rank order generic (Ft_carrier_d.refines_l _ carrier) seed trans iso⟩

/-- 每个地面 x∈Vm 都有目标秩模型内的真实副本及穷尽全部前驱的同一图。 -/
theorem ft_ground_cover_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m)
    {k W : (N).Domain} (hk : Ft_image_d Z order generic m k) (hW : Ft_image_d Z order generic V W)
    {x : M.Domain} (hx : M.mem x V) : ∃ F q : (N).Domain,
    (N).mem F W ∧ (N).mem q W ∧ Ft_copy_d hZFC order generic F x q ∧
    ∀ y r, Ft_copy_d hZFC order generic F y r → ∀ v,
      (N).mem v r ↔ ∃ z, M.mem z y ∧ Ft_copy_d hZFC order generic F z v := by
  have limit := regular.isLimitOrdinal
  obtain_dep ⟨α, A, hα, rankA, sub⟩ := (ZF.v_unfold_l I Z rank x).mp hx
  obtain_dep ⟨β, hβ, hαβ⟩ := limit.2.2 α hα
  obtain_dep ⟨T, rankT⟩ := ZF.v_exists_l I Z (limit.1.mem hβ)
  have hxT := (ZF.v_unfold_l I Z rankT x).mpr ⟨α, A, hαβ, rankA, sub⟩
  obtain_dep ⟨B, F, hBW, hFW, _, total, _, predecessors⟩ :=
    ft_ground_transitive_cover_l hZFC hω rank carrier order generic above regular strong hk hW
      (ZF.v_mem_l I Z rankT rank hβ) (v_transitive_l I rankT)
  obtain_dep ⟨q, hqB, copy⟩ := total x hxT
  have transW := (ft_inacc_rank_model_l hZFC hω rank carrier order generic above regular strong hk hW).2.1
  exact_pack ⟨F, q, hFW, transW B hBW q hqB, copy, predecessors⟩

end YesMetaZFC.SetTheory.Stationary
