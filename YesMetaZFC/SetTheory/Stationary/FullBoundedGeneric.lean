import YesMetaZFC.SetTheory.Stationary.FullP
import YesMetaZFC.SetTheory.Stationary.FullGenericSeparation

/-! # P 内的实际有界泛型初段

先在地面把给定低秩集合限制到真实条件，再于同一个低秩种子副本上分离
泛型迹。分离结果的秩界由副本的秩界继承，最终坍塌将其全部成员精确
识别为 check(a)，从而在已构造的同一个 P 内得到 G∩D。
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
  (measurable : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (hE : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
  (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  {A q C L U f : E.Domain}
  (quot : Fe_quotient_d (ZFC.models_zf_l hZFC) (G := G) e V A q C L)
  (iso : Wc_iso_d C L U f)
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
local_alias "NZ" => ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)
local_alias "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)))
include hω rank carrier order generic hE inj full quot iso

/-- 任意地面低秩集合上的泛型迹都是 P 的实际元素；不要求它本身由条件组成。 -/
theorem fe_inacc_bounded_generic_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) {D : M.Domain} (hD : M.mem D V) :
    ∃ H, E.mem H U ∧ ∀ y, E.mem y H ↔ ∃ a, M.mem a D ∧ G a ∧ e a = y := by
  let ρ : Env M 1 := ⟨fun _ => P,fun _ => P⟩
  let φ : UnarySchema 1 := {code := .mem 0 1}
  obtain ⟨D₀,readD⟩ := ZF.separation_exists_d Z φ ρ D
  have readD : ∀ a, M.mem a D₀ ↔ M.mem a D ∧ M.mem a P := readD
  have hD₀ := v_subset_mem_l I rank hD (fun a ha => ((readD a).mp ha).1)
  have limit := regular.isLimitOrdinal
  obtain_dep ⟨α,B₀,hα,rank₀,sub₀⟩ := (ZF.v_unfold_l I Z rank D₀).mp hD₀
  obtain_dep ⟨β,hβ,hαβ⟩ := limit.2.2 α hα
  obtain_dep ⟨T,rankT⟩ := ZF.v_exists_l I Z (limit.1.mem hβ)
  have hT := ZF.v_mem_l I Z rankT rank hβ
  have transT := v_transitive_l I rankT
  have hD₀T := (ZF.v_unfold_l I Z rankT D₀).mpr ⟨α,B₀,hαβ,rank₀,sub₀⟩
  obtain_dep ⟨k,W,hk,hW,rankW,transW,_,_⟩ := ft_rank_model_exists_l hZFC hω rank carrier order generic above regular strong
  obtain_dep ⟨s,B,F,seed,hsW,hBW,hFW,transB,mc⟩ :=
    ft_ground_transitive_collapse_l hZFC hω rank carrier order generic above regular strong hk hW hT transT
  have total := (ft_seed_iso_copy_l hZFC hω rank order generic (Ft_carrier_d.refines_l _ carrier) seed transB mc).1
  obtain_dep ⟨d,hd,copyD⟩ := total D₀ hD₀T
  obtain_dep ⟨g,subg,readg⟩ := ft_generic_separation_l hZFC hω rank carrier order generic transT hD₀T
    (fun a ha => ((readD a).mp ha).2) seed transB mc copyD
  have hgW := v_subset_mem_l NI rankW (transW B hBW d hd) subg
  obtain_dep ⟨H,hH,gH⟩ := fe_collapse_forward_l hZFC hω above regular strong
    rank carrier order generic quot iso hW hgW
  have identity := fe_ground_copy_identity_l hZFC hω rank carrier order generic above regular strong hE e inj full quot iso
    hT transT hW seed hsW hBW hFW transB mc
  refine ⟨H,hH,fun y => ?_⟩
  constructor
  · intro hy
    obtain_dep ⟨p,pg,py⟩ := (gH.predecessors_l Z order generic quot iso carrier hW y).mp hy
    obtain_dep ⟨a,ha,hG,copy⟩ := (readg p).mp pg
    exact ⟨a,((readD a).mp ha).1,hG,(identity a p y (transT D₀ hD₀T a ha) copy py).symm⟩
  · rintro ⟨a,ha,hG,rfl⟩
    have ha₀ := (readD a).mpr ⟨ha,(generic.proper a hG).1⟩
    have haT := transT D₀ hD₀T a ha₀
    obtain_dep ⟨p,_,copy⟩ := total a haT
    have pg := (readg p).mpr ⟨a,ha₀,hG,copy⟩
    obtain_dep ⟨y,_,py⟩ := fe_collapse_forward_l hZFC hω above regular strong
      rank carrier order generic quot iso hW (transW g hgW p pg)
    have eq := identity a p y haT copy py
    exact eq ▸ (py.member_l Z order generic quot iso gH).mp pg

include measurable

theorem fe_bounded_generic_l {D : M.Domain} (hD : M.mem D V) :
    ∃ H, E.mem H U ∧ ∀ y, E.mem y H ↔ ∃ a, M.mem a D ∧ G a ∧ e a = y := by
  have fj := measurable_fully_jonsson_l hZFC hω measurable
  exact fe_inacc_bounded_generic_l hZFC hω rank carrier order generic hE e inj full quot iso
    fj.2.1 fj.2.2.1 fj.2.2.2.1 hD

/-- O11：每个 θ<m 的实际地面秩层都给出属于同一个 P 的 G∩Vθ。 -/
theorem fe_rank_generic_l {θ D : M.Domain} (hθ : M.mem θ m) (rankD : V_d I θ D) :
    ∃ H, E.mem H U ∧ ∀ y, E.mem y H ↔ ∃ a, M.mem a D ∧ G a ∧ e a = y :=
  fe_bounded_generic_l hZFC hω rank carrier order generic measurable hE e inj full quot iso
    (ZF.v_mem_l I Z rankD rank hθ)

end YesMetaZFC.SetTheory.Stationary
