import YesMetaZFC.SetTheory.Stationary.FullTowerValue
import YesMetaZFC.SetTheory.Stationary.FullGenericNormal
import YesMetaZFC.SetTheory.Stationary.FullGenericFine
import YesMetaZFC.SetTheory.Stationary.FullSupportDense

/-! # 原始全塔商中的真实种子及其全部成员

实际交迹函数图给出任意低秩集合的种子。正向由泛型细锥把每个常值像放入种子；反向把任意
种子成员的代表在一个共同条件上实际改写成回归函数，再由泛型正规性压为常值。
整个证明发生在未坍塌商中，不假设整体良基或种子成员已经穷尽。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def Ft_seed_d {G : M.Domain → Prop} (X : M.Domain) (s : Ft_rep_m I G) : Prop :=
  M.MemberSubset X s.support ∧ ∀ a, M.mem a s.condition → ∀ x,
    M.PairMember I a x s.graph ↔ Sp_inter_d X a x

/-- 源条件上的交迹图在 ZF 中实际构造，不挑选商代表。 -/
theorem ft_seed_rep_l (hZF : M.Models ZF) {G : M.Domain → Prop} {A X Y}
    (hA : G A) (hY : M.IsUnionOf Y A) (sub : M.MemberSubset X Y) : ∃ s : Ft_rep_m I G,
    s.condition = A ∧ s.support = Y ∧ Ft_seed_d I X s := by
  obtain_dep ⟨Q, power⟩ := ZF.exists_powerSet hZF X
  obtain_dep ⟨f, hf, graph⟩ := sp_projection_exists_l I hZF power A
  refine ⟨⟨A, Y, hY, f, hf.1, hf.2.1, hA⟩, rfl, rfl, sub, ?_⟩
  exact fun a ha x => (graph a x).trans ⟨And.right, fun h => ⟨ha, h⟩⟩

theorem Ft_seed_d.eval_l (hE : Extensional M) {G : M.Domain → Prop} {s : Ft_rep_m I G}
    {X q z : M.Domain} (seed : Ft_seed_d I X s)
    (below : Ft_le_d (M := M) q s.condition) (hz : M.mem z q) (x : M.Domain) :
    Ft_eval_d I s z x ↔ Sp_inter_d X z x := by
  constructor
  · rintro ⟨t, cap, edge⟩
    have ht := (s.domain t).mpr ⟨x, edge⟩
    exact cap.comp_l seed.1 ((seed.2 t ht x).mp edge)
  · intro cap
    obtain_dep ⟨y, t, ht, edge⟩ := s.eval_total_l I hE below hz
    have ha := (s.domain t).mpr ⟨y, edge⟩
    exact ⟨t, ht, (seed.2 t ha x).mpr (ht.restrict_l seed.1 cap)⟩

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 种子成员在共同条件上给出实际回归函数图。 -/
theorem ft_seed_regressive_l (hZF : M.Models ZF) {G : M.Domain → Prop} {q X Y : M.Domain}
    {r s : Ft_rep_m (kp_pair_l (ZF.modelsKP hZF)) G}
    (seed : Ft_seed_d (kp_pair_l (ZF.modelsKP hZF)) X s)
    (hY : M.IsUnionOf Y q) (below : Ft_le_d (M := M) q s.condition)
    (values : Ft_at_d (kp_pair_l (ZF.modelsKP hZF)) M.mem q r s) :
    ∃ F, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) F q Y ∧
      (∀ z x, M.PairMember (kp_pair_l (ZF.modelsKP hZF)) z x F ↔
        M.mem z q ∧ Ft_eval_d (kp_pair_l (ZF.modelsKP hZF)) r z x) ∧
      (∀ z x, M.PairMember (kp_pair_l (ZF.modelsKP hZF)) z x F → M.mem x z) ∧
      (∀ z x, M.PairMember (kp_pair_l (ZF.modelsKP hZF)) z x F → M.mem x X) := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have bound z x (hz : M.mem z q) (hx : Ft_eval_d I r z x) : M.mem x z ∧ M.mem x X := by
    obtain_dep ⟨v, w, hv, hw, vw⟩ := values z hz
    have eq := r.eval_unique_l I hZF.1 hv hx
    have cap := (seed.eval_l I hZF.1 below hz w).mp hw
    exact eq ▸ (cap v).mp vw
  obtain_dep ⟨F, hf, spec⟩ := ft_eval_function_l I hZF
    (fun z hz => by
      obtain_dep ⟨x, _, hx, _, _⟩ := values z hz
      exact ⟨x, hx⟩)
    (fun z x hz hx => (hY x).mpr ⟨z, hz, (bound z x hz hx).1⟩)
  exact ⟨F, hf, spec,
    fun z x edge => (bound z x ((spec z x).mp edge).1 ((spec z x).mp edge).2).1,
    fun z x edge => (bound z x ((spec z x).mp edge).1 ((spec z x).mp edge).2).2⟩

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 每个支撑元素的常值像都属于种子；此方向只需 ZF 及泛型细性。 -/
private theorem ft_seed_image_member_l (hZF : M.Models ZF) {ω δ V P R : M.Domain} {G : M.Domain → Prop}
    (hω : M.IsOmega ω) (hV : V_d (kp_pair_l (ZF.modelsKP hZF)) δ V)
    (carrier : Ft_refines_d (kp_pair_l (ZF.modelsKP hZF)) ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (generic : Generic_d M P R P G)
    {r s : Ft_rep_m (kp_pair_l (ZF.modelsKP hZF)) G} {x X : M.Domain}
    (seed : Ft_seed_d (kp_pair_l (ZF.modelsKP hZF)) X s) (hx : M.mem x X)
    (constant : Ft_const_d (kp_pair_l (ZF.modelsKP hZF)) x r) :
    Ft_mem_d (kp_pair_l (ZF.modelsKP hZF)) r s := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨T, hT, Ts, fine⟩ := ft_generic_fine_l hZF hω hV carrier order generic s.generic s.union (seed.1 x hx)
  obtain_dep ⟨a, ha, aT, ar⟩ := ft_generic_common_l order generic hT r.generic
  have aS := ft_le_trans_l hZF.1 aT Ts
  obtain_dep ⟨_, Y, _, hY, _⟩ := carrier.valid T (generic.proper T hT).1
  obtain_dep ⟨_, _, _, hu, _⟩ := carrier.valid a (generic.proper a ha).1
  have trace := (ft_le_read_l hZF.1 hu hY aT).2
  refine ⟨a, ha, ar, aS, fun z hz => ?_⟩
  obtain_dep ⟨t, ht, cap⟩ := trace z hz
  have xz := ((cap x).mp (fine t ht)).1
  obtain_dep ⟨w, hw⟩ := s.eval_total_l I hZF.1 aS hz
  have sw := (seed.eval_l I hZF.1 aS hz w).mp hw
  exact ⟨x, w, constant.eval_l hZF ar hz, hw, (sw x).mpr ⟨xz, hx⟩⟩

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (hV : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
include hZFC hω hV order generic

section Refine
variable (admissible : Ft_refines_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
include admissible

/-- 每个原始种子成员都等于一个真实地面常值像。 -/
private theorem ft_seed_member_image_l {X : M.Domain} {r s : Ft_rep_m I G} (seed : Ft_seed_d I X s)
    (member : Ft_mem_d I r s) : ∃ x, M.mem x X ∧
      Ft_image_d Z order generic x (ft_class_l Z order generic r) := by
  obtain_dep ⟨q, hq, qr, qs, values⟩ := member
  obtain_dep ⟨_, Y, _, hY, _⟩ := admissible.valid q (generic.proper q hq).1
  obtain_dep ⟨F, hf, graph, reg, bound⟩ := ft_seed_regressive_l Z seed hY qs values
  obtain_dep ⟨T, hT, Tq, x, _, constant⟩ := ft_generic_normal_l hZFC hω hV admissible order generic hq hY hf reg
  have rY := (ft_le_read_l Z.1 hY r.union qr).1
  have all z (hz : M.mem z T) : Ft_eval_d I r z x := by
    obtain_dep ⟨a, _, cap, hax⟩ := constant z hz
    exact (r.eval_trace_l I rY cap).mpr ((graph a x).mp hax).2
  obtain_dep ⟨_, YT, _, unionT, stationary⟩ := admissible.valid T (generic.proper T hT).1
  obtain_dep ⟨z, hz⟩ := stationary.2.2.1
  obtain_dep ⟨a, _, _, hax⟩ := constant z hz
  have hx := bound a x hax
  obtain_dep ⟨c, hcT, hc⟩ := ft_const_on_rep_l Z hT unionT x
  have Tc : Ft_le_d (M := M) T c.condition := by rw [hcT]; exact ft_le_refl_l unionT
  have equal : Ft_eq_d I r c := ⟨T, hT, ft_le_trans_l Z.1 Tq qr, Tc,
    fun z hz => ⟨x, x, all z hz, hc.eval_l Z Tc hz, rfl⟩⟩
  exact ⟨x, hx, c, hc, ((ft_class_eq_l Z order generic r c).mpr equal).symm⟩

/-- 原始商内种子的全部成员恰是 J 在支撑上的像，无多余成员。 -/
theorem ft_seed_refine_exact_l {X : M.Domain} {s : Ft_rep_m I G} (seed : Ft_seed_d I X s)
    (q : Ft_raw_m Z order generic) :
    ft_member_d Z order generic q (ft_class_l Z order generic s) ↔
      ∃ x, M.mem x X ∧ Ft_image_d Z order generic x q := by
  refine Quotient.inductionOn q (fun r => ?_)
  change Ft_mem_d I r s ↔ _
  constructor
  · exact ft_seed_member_image_l hZFC hω hV order generic admissible seed
  · rintro ⟨x, hx, c, hc, eq⟩
    have member := ft_seed_image_member_l Z hω hV admissible order generic seed hx hc
    exact member.left_l Z order generic ((ft_class_eq_l Z order generic c r).mp eq)

end Refine

include carrier

theorem ft_seed_exact_l {X : M.Domain} {s : Ft_rep_m I G} (seed : Ft_seed_d I X s)
    (q : Ft_raw_m Z order generic) :
    ft_member_d Z order generic q (ft_class_l Z order generic s) ↔
      ∃ x, M.mem x X ∧ Ft_image_d Z order generic x q :=
  ft_seed_refine_exact_l hZFC hω hV order generic (Ft_carrier_d.refines_l I carrier) seed q

/-- 在已有较大支撑上，实际构造任意子支撑的像种子。 -/
theorem ft_seed_exists_l {A X Y : M.Domain} (hA : G A) (hY : M.IsUnionOf Y A)
    (sub : M.MemberSubset X Y) :
    ∃ s : Ft_raw_m Z order generic, ∀ q,
      ft_member_d Z order generic q s ↔ ∃ x, M.mem x X ∧ Ft_image_d Z order generic x q := by
  obtain_dep ⟨s, _, _, seed⟩ := ft_seed_rep_l I Z hA hY sub
  exact ⟨ft_class_l Z order generic s, ft_seed_exact_l hZFC hω hV carrier order generic seed⟩

/-- 所有点包含 X 时，交迹代表就是 X 的常值代表，因而其成员全为地面常值像。 -/
theorem ft_full_seed_l {A X Y : M.Domain} (hA : G A) (hY : M.IsUnionOf Y A)
    (all : ∀ z, M.mem z A → M.MemberSubset X z) {p : Ft_raw_m Z order generic}
    (image : Ft_image_d Z order generic X p) (q : Ft_raw_m Z order generic) :
    ft_member_d Z order generic q p ↔ ∃ x, M.mem x X ∧ Ft_image_d Z order generic x q := by
  have point := fun a ha => ft_generic_point_l Z carrier generic (a := a) ha
  obtain_dep ⟨z,hz⟩ := point A hA
  obtain_dep ⟨s,eq,_,seed⟩ := ft_seed_rep_l I Z hA hY (fun x hx => (hY x).mpr ⟨z,hz,all z hz x hx⟩)
  have constant : Ft_image_d Z order generic X (ft_class_l Z order generic s) :=
    ⟨s,fun z hz => (seed.2 z hz X).mpr (fun x => ⟨fun h => ⟨all z (eq ▸ hz) x h,h⟩,And.right⟩),rfl⟩
  exact (ft_image_eq_l Z order generic point constant image).mpr rfl ▸
    ft_seed_exact_l hZFC hω hV carrier order generic seed q

/-- 每个低秩地面集合都有实际像种子；支撑由泛型命中已证明的稠密集取得。 -/
theorem ft_rank_seed_l (hδ : M.IsLimitOrdinal δ) {X : M.Domain} (hX : M.mem X V) :
    ∃ s : Ft_raw_m Z order generic, ∀ q,
      ft_member_d Z order generic q s ↔ ∃ x, M.mem x X ∧ Ft_image_d Z order generic x q := by
  obtain_dep ⟨A, Y, hA, hY, sub⟩ := ft_generic_support_l hZFC hω hδ hV carrier order generic hX
  exact ft_seed_exists_l hZFC hω hV carrier order generic hA hY sub

end YesMetaZFC.SetTheory.Stationary

