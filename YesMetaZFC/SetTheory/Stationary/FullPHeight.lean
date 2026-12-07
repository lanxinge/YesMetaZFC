import YesMetaZFC.SetTheory.Stationary.FullRankCollapse
import YesMetaZFC.SetTheory.Stationary.FullExtensionRecursion
import YesMetaZFC.SetTheory.Stationary.FullPModel
import YesMetaZFC.SetTheory.Stationary.FullPCorrespondence

section _merged_0_FullExtensionOrdinal
/-! # 坍塌对真实旧序数恒等

规范序数表先在扩张中经商图得到实际 check(m)→C 图。它精确保留全部前驱，
故再与坍塌图复合满足成员递归方程。扩张内的递归唯一性将此图与恒等图识别；
证明不对地模型序数进行外部良基归纳。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal m)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
  (hE : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
  (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  {A q C L : E.Domain} (quot : Fe_quotient_d (ZFC.models_zf_l hZFC) (G := G) e V A q C L)

noncomputable def Fe_ordinal_map_d (H : E.Domain) : Prop := Fn0_d (e m) C H ∧
  ∀ β, M.mem β m → ∀ B, Rd_entry_d (e β) B H →
    ∃ r : Ft_rep_m I G, Fe_bounded_d Z V r ∧ Rd_entry_d (e r.graph) B q ∧
      Ft_ordinal_d hZFC order generic β (ft_class_l Z order generic r)

include hω limit rank carrier order generic hE inj full quot

theorem fe_ordinal_map_exists_l : ∃ H,
    Fe_ordinal_map_d hZFC order generic e (m := m) (V := V) (q := q) (C := C) H := by
  obtain_dep ⟨T,fn,read⟩ := fo_table_exists_l Z limit rank
  have fnE := (fe_fn_image_l Z.1 hE.1 e inj full m V T).mp (fn0_of_function_l (ZF.modelsKP Z) fn)
  have fnA : Fn0_d (e m) A (e T) := fnE.retarget_l (fun {x} {y} xy => by
    obtain_dep ⟨β,f,bf,rfl,rfl⟩ := (image_entries_l e full fn.1.1 x y).mp xy
    obtain ⟨hβ,code⟩ := (read β f).mp bf
    obtain_dep ⟨r,eq,hr,_⟩ := fe_ordinal_bounded_l hZFC hω limit rank carrier order generic hβ code
    exact (quot.representatives _).mpr ⟨r,hr,congrArg e eq⟩)
  obtain_dep ⟨H,comp⟩ := cp0_exists_l (ZF.modelsKP hE) fnA quot.function
  refine ⟨H,comp.1,fun β hβ B bB => ?_⟩
  obtain_dep ⟨f,_,bf⟩ := fn.2.2 β hβ
  obtain_dep ⟨r,eq,hr,copy⟩ := fe_ordinal_bounded_l hZFC hω limit rank carrier order generic hβ ((read β f).mp bf).2
  have bfE := (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1 β f T).mp bf
  exact ⟨r,hr,eq.symm ▸ (comp.value_l fnA quot.function bfE).mp bB,copy⟩

variable {H : E.Domain}
  (map : Fe_ordinal_map_d hZFC order generic e (m := m) (V := V) (q := q) (C := C) H)
include map

omit hE in
/-- 规范序数图在实际集合商中精确枚举全部前驱。 -/
theorem fe_ordinal_map_pred_l {β B D : E.Domain} (βB : Rd_entry_d β B H) (hD : E.mem D C) :
    Rd_entry_d D B L ↔ ∃ α, E.mem α β ∧ Rd_entry_d α D H := by
  obtain ⟨b,hb,rfl⟩ := (full m β).mp (map.1.bound_l βB).1
  obtain_dep ⟨r,hr,rB,copyb⟩ := map.2 b hb B βB
  obtain_dep ⟨f,fD⟩ := (quot.range D).mp hD
  obtain ⟨s,hs,rfl⟩ := (quot.representatives f).mp (quot.function.bound_l fD).1
  constructor
  · intro DB
    have sr := (quot.membership s r D B hs hr fD rB).mp DB
    obtain_dep ⟨a,ab,copya⟩ := (ft_ordinal_pred_l hZFC hω rank carrier order generic copyb
      (ft_class_l Z order generic s)).mp sr
    have ha := limit.1.transitive b hb a ab
    obtain_dep ⟨D',_,aD⟩ := map.1.2.1 (e a) ((image_member_l e inj full).mpr ha)
    obtain_dep ⟨t,ht,tD,copyt⟩ := map.2 a ha D' aD
    have st := ft_ordinal_unique_l hZFC hω rank carrier order generic copya copyt
    have DD := (quot.equality s t D D' hs ht fD tD).mpr ((ft_class_eq_l Z order generic s t).mp st)
    exact ⟨e a,(image_member_l e inj full).mpr ab,DD.symm ▸ aD⟩
  · rintro ⟨α,αb,αD⟩
    obtain ⟨a,ab,rfl⟩ := (full b α).mp αb
    have ha := limit.1.transitive b hb a ab
    obtain_dep ⟨t,ht,tD,copyt⟩ := map.2 a ha D αD
    have tr := (ft_ordinal_member_l hZFC hω rank carrier order generic copyt copyb).mpr ab
    exact (quot.membership t r D B ht hr tD rB).mpr tr

/-- 将实际序数图与实际坍塌图复合；其每个值满足原成员递归方程。 -/
theorem fe_ordinal_collapse_identity_l {U f : E.Domain} (collapse : Fn0_d C U f)
    (graph : Wc_graph_d C L f) :
    ∀ β B x, Rd_entry_d β B H → Rd_entry_d B x f → x = β := by
  obtain_dep ⟨K,comp⟩ := cp0_exists_l (ZF.modelsKP hE) map.1 collapse
  have trans : E.TransitiveSet (e m) := by
    intro x hx y hy
    obtain ⟨b,hb,rfl⟩ := (full m x).mp hx
    obtain ⟨a,ha,rfl⟩ := (full b y).mp hy
    exact (image_member_l e inj full).mpr (limit.1.transitive b hb a ha)
  have equation β x (βx : Rd_entry_d β x K) : ∀ y,
      E.mem y x ↔ ∃ α, E.mem α β ∧ Rd_entry_d α y K := by
    obtain_dep ⟨B,hB,βB⟩ := map.1.2.1 β (comp.1.bound_l βx).1
    have Bx := (comp.value_l map.1 collapse βB).mp βx
    intro y
    apply ((graph.2 B x Bx).2.2 y).trans
    constructor
    · rintro ⟨D,hD,DB,Dy⟩
      obtain_dep ⟨α,αβ,αD⟩ := (fe_ordinal_map_pred_l hZFC hω limit rank carrier order generic e inj full quot map βB hD).mp DB
      exact ⟨α,αβ,(comp.value_l map.1 collapse αD).mpr Dy⟩
    · rintro ⟨α,αβ,αy⟩
      obtain_dep ⟨D,hD,αD⟩ := map.1.2.1 α (comp.1.bound_l αy).1
      have DB := (fe_ordinal_map_pred_l hZFC hω limit rank carrier order generic e inj full quot map βB hD).mpr ⟨α,αβ,αD⟩
      exact ⟨D,hD,DB,(comp.value_l map.1 collapse αD).mp αy⟩
  intro β B x βB Bx
  exact fe_recursion_identity_l hE trans comp.1 equation β x ((comp.value_l map.1 collapse βB).mpr Bx)

/-- 每个 β<m 的规范副本在实际坍塌中恰为 check(β)。 -/
theorem fe_ordinal_collapse_value_l {U f : E.Domain} (collapse : Fn0_d C U f)
    (graph : Wc_graph_d C L f) {β : M.Domain} (hβ : M.mem β m)
    {r : Ft_rep_m I G} (hr : Fe_bounded_d Z V r)
    (copy : Ft_ordinal_d hZFC order generic β (ft_class_l Z order generic r))
    {B x : E.Domain} (rB : Rd_entry_d (e r.graph) B q) (Bx : Rd_entry_d B x f) : x = e β := by
  obtain_dep ⟨D,_,βD⟩ := map.1.2.1 (e β) ((image_member_l e inj full).mpr hβ)
  obtain_dep ⟨s,hs,sD,copys⟩ := map.2 β hβ D βD
  have eq := ft_ordinal_unique_l hZFC hω rank carrier order generic copy copys
  have BD := (quot.equality r s B D hr hs rB sD).mpr ((ft_class_eq_l Z order generic r s).mp eq)
  exact fe_ordinal_collapse_identity_l hZFC hω limit rank carrier order generic hE e inj full quot map
    collapse graph (e β) B x (BD.symm ▸ βD) Bx

omit map in
/-- 自动取得规范序数图，真实坍塌覆盖 check(m) 的每个成员。 -/
theorem fe_collapse_ordinals_l {U f : E.Domain} (collapse : Fn0_d C U f) (graph : Wc_graph_d C L f) :
    E.MemberSubset (e m) U ∧
    ∀ (β : M.Domain) (r : Ft_rep_m I G), M.mem β m → Fe_bounded_d Z V r →
      Ft_ordinal_d hZFC order generic β (ft_class_l Z order generic r) →
      ∀ B x, Rd_entry_d (e r.graph) B q → Rd_entry_d B x f → x = e β := by
  obtain_dep ⟨H,map⟩ := fe_ordinal_map_exists_l hZFC hω limit rank carrier order generic hE e inj full quot
  constructor
  · intro β hβ
    obtain_dep ⟨B,hB,βB⟩ := map.1.2.1 β hβ
    obtain_dep ⟨x,hx,Bx⟩ := collapse.2.1 B hB
    exact fe_ordinal_collapse_identity_l hZFC hω limit rank carrier order generic hE e inj full quot map
      collapse graph β B x βB Bx ▸ hx
  · intro β r hβ hr copy B x rB Bx
    exact fe_ordinal_collapse_value_l hZFC hω limit rank carrier order generic hE e inj full quot map
      collapse graph hβ hr copy rB Bx

omit map in
/-- 实际坍塌对应把任意低序数副本识别为同一个规范旧序数。 -/
theorem Fe_collapse_d.ordinal_value_l {U f : E.Domain} (iso : Wc_iso_d C L U f)
    {β : M.Domain} {p : Ft_raw_m Z order generic} {x : E.Domain}
    (hβ : M.mem β m) (copy : Ft_ordinal_d hZFC order generic β p)
    (value : Fe_collapse_d Z order generic e V q f p x) : x = e β := by
  obtain_dep ⟨B,⟨r,hr,rfl,rB⟩,Bx⟩ := value
  exact (fe_collapse_ordinals_l hZFC hω limit rank carrier order generic hE e inj full quot
    iso.function iso.graph_l).2 β r hβ hr copy B x rB Bx

end YesMetaZFC.SetTheory.Stationary
end _merged_0_FullExtensionOrdinal

section _merged_1_FullPHeight
/-! # 目标传递模型的精确序数高度

原始塔中 V_{J(m)} 的序数恰为 J(m) 的前驱。完整低序数识别与扩张内部
坍塌递归恒等性相接，得到 Ord∩P=check(m)，并排除任何额外的非标准高度。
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
  (hE : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
  (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  {A q C L U f : E.Domain}
  (quot : Fe_quotient_d (ZFC.models_zf_l hZFC) (G := G) e V A q C L)
  (iso : Wc_iso_d C L U f)
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
include hω rank carrier order generic hE inj full quot iso

theorem fe_p_height_cofinal_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m) :
    ∀ x, E.mem x U ∧ E.IsOrdinal x ↔ E.mem x (e m) := by
  have limit := regular.isLimitOrdinal
  have ordinals := (fe_collapse_ordinals_l hZFC hω limit rank carrier order generic hE e inj full quot
    iso.function iso.graph_l).1
  have hEm : E.IsOrdinal (e m) := by
    let ρ : Env M 1 := ⟨fun _ => m,fun _ => m⟩
    exact (KP.ord0_sat_l (ZF.modelsKP hE) (image_env_l e ρ) .newest).mp
      ((delta0_image_l e inj full (KP.ord0_delta_l .newest) ρ).mp
        ((KP.ord0_sat_l (ZF.modelsKP Z) ρ .newest).mpr limit.1))
  obtain_dep ⟨k,hk⟩ := ft_image_total_l Z order generic m
  obtain_dep ⟨W,hW⟩ := ft_image_total_l Z order generic V
  obtain_dep ⟨target,trans,_,_⟩ := ft_inacc_rank_model_l hZFC hω rank carrier order generic above regular strong hk hW
  have height := (ft_height_exact_l hZFC hω rank carrier order generic above regular strong cofinal hk).2.1
  intro x
  constructor
  · rintro ⟨hx,ordx⟩
    obtain_dep ⟨p,hp,px⟩ := fe_collapse_backward_l Z order generic quot iso carrier hW hx
    have ordp : (N).IsOrdinal p := (px.ordinal_l hZFC hω above regular strong
      rank carrier order generic quot iso hW trans (ZF.modelsKP hE)).mpr ordx
    have pk := ZF.v_ordinal_height_l (ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)) target ordp hp
    obtain_dep ⟨β,hβ,copy⟩ := (height p).mp pk
    have eq := px.ordinal_value_l hZFC hω limit rank carrier order generic hE e inj full quot iso hβ copy
    exact eq.symm ▸ (image_member_l e inj full).mpr hβ
  · intro hx
    exact ⟨ordinals x hx,hEm.mem hx⟩

theorem fe_p_height_l (measurable : Measurable_d I m) :
    ∀ x, E.mem x U ∧ E.IsOrdinal x ↔ E.mem x (e m) := by
  have fj := measurable_fully_jonsson_l hZFC hω measurable
  exact fe_p_height_cofinal_l hZFC hω rank carrier order generic hE e inj full quot iso
    fj.2.1 fj.2.2.1 fj.2.2.2.1 (ft_jonsson_measurable_l hZFC hω measurable)

end YesMetaZFC.SetTheory.Stationary
end _merged_1_FullPHeight
