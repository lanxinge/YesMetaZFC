import YesMetaZFC.SetTheory.Stationary.CountableMeet
import YesMetaZFC.SetTheory.Stationary.FullBoundedGeneric

/-! # 同一个全塔泛型的真实低可数塔限制迹

低塔载体与限制集合均实际构造。限制迹向上封闭且任意两成员有低塔内
共同加强；因此非空时确为滤子。额外的 SH14 条件下，CountableGeneric 已用
真实种子证明稠密集命中；本模块的任意限制仍只给滤子运算。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω η V W Q P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal η)
  (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) η V)
  (small : Ct_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V Q)
  (large : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω W P)
  (sub : M.MemberSubset V W)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
include hω limit rank small large sub order generic

/-- 共同加强由低支撑的真实平稳交迹产生，而非假设低塔继承有向性。 -/
theorem ct_restriction_common_l {a b : M.Domain} (ha : M.mem a Q) (hb : M.mem b Q)
    (ga : G a) (gb : G b) : ∃ c, M.mem c Q ∧ G c ∧ Ft_le_d (M := M) c a ∧ Ft_le_d (M := M) c b := by
  obtain_dep ⟨d,gd,da,db⟩ := ft_generic_common_l order generic ga gb
  obtain_dep ⟨c,hc,dc,ca,cb⟩ := ct_common_refine_l I hZF hω limit rank ((small a).mp ha) ((small b).mp hb)
    ((large d).mp (generic.proper d gd).1) da db
  have hcQ := (small c).mpr hc
  have hcP := small.full_subset_l I large sub c hcQ
  exact ⟨c,hcQ,generic.upward d c gd hcP ((order d c).mpr ⟨(generic.proper d gd).1,hcP,dc⟩),ca,cb⟩

end YesMetaZFC.SetTheory.Stationary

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
include hω rank carrier order generic measurable hE inj full quot iso

/-- 真实低塔及其实际限制迹在同一个 P 中取得，保留全部滤子运算。 -/
theorem fe_countable_trace_l {η W : M.Domain} (hη : M.mem η m) (limit : M.IsLimitOrdinal η)
    (rankW : V_d I η W) : ∃ Q S,
    Ct_carrier_d I ω W Q ∧
    (∀ a b, Entry_d M a b S ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b) ∧
    Cond_order_d M Q S Q ∧ E.mem (e Q) U ∧ ∃ H, E.mem H U ∧
      (∀ y, E.mem y H ↔ ∃ a, M.mem a Q ∧ G a ∧ e a = y) ∧
      E.MemberSubset H (e Q) ∧
      (∀ a b, E.mem a H → E.mem b (e Q) → Entry_d E a b (e S) → E.mem b H) ∧
      (∀ a b, E.mem a H → E.mem b H → ∃ c, E.mem c H ∧ Entry_d E c a (e S) ∧ Entry_d E c b (e S)) := by
  obtain_dep ⟨Q,S,small,read,valid,_⟩ := ct_rank_exists_l hZFC hω limit rankW
  have hW := ZF.v_mem_l I Z rankW rank hη
  have hQ := v_subset_mem_l I rank hW (fun a ha => ((small a).mp ha).1.1)
  have WV := ZF.v_mono_l I Z rankW rank (measurable.1.1.transitive η hη)
  obtain_dep ⟨H,hH,trace⟩ := fe_bounded_generic_l hZFC hω rank carrier order generic measurable hE e inj full quot iso hQ
  have entries := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1
  have fj := measurable_fully_jonsson_l hZFC hω measurable
  refine_pack ⟨Q,S,small,read,valid,
    fe_ground_cover_l hZFC hω rank carrier order generic fj.2.1 fj.2.2.1 fj.2.2.2.1 hE e inj full quot iso hQ,
    H,hH,trace,?_,?_,?_⟩
  · intro y hy
    obtain_dep ⟨a,ha,_,rfl⟩ := (trace y).mp hy
    exact (image_member_l e inj full).mpr ha
  · intro x y hx hy xy
    obtain_dep ⟨a,ha,ga,rfl⟩ := (trace x).mp hx
    obtain ⟨b,hb,rfl⟩ := (full Q y).mp hy
    have ab := ((read a b).mp ((entries a b S).mpr xy)).2.2
    have aP := small.full_subset_l I carrier WV a ha
    have bP := small.full_subset_l I carrier WV b hb
    exact (trace (e b)).mpr ⟨b,hb,generic.upward a b ga bP ((order a b).mpr ⟨aP,bP,ab⟩),rfl⟩
  · intro x y hx hy
    obtain_dep ⟨a,ha,ga,rfl⟩ := (trace x).mp hx
    obtain_dep ⟨b,hb,gb,rfl⟩ := (trace y).mp hy
    obtain_dep ⟨c,hc,gc,ca,cb⟩ := ct_restriction_common_l Z hω limit rankW small carrier WV order generic ha hb ga gb
    exact ⟨e c,(trace (e c)).mpr ⟨c,hc,gc,rfl⟩,
      (entries c a S).mp ((read c a).mpr ⟨hc,ha,ca⟩),(entries c b S).mp ((read c b).mpr ⟨hc,hb,cb⟩)⟩

end YesMetaZFC.SetTheory.Stationary
