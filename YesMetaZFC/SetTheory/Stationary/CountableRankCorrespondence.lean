import YesMetaZFC.SetTheory.Stationary.CountableRankRepresentative
import YesMetaZFC.SetTheory.Stationary.CountableStageLimit

/-! # 两层直极限在目标秩段上的满对应

内部极限通过因子读取上商中的有界代表。正向保留原低塔条件，
反向从实际阶段像读取同一条件和函数图；相等与成员由同一个上商反射。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local notation "N" => cr_structure_l hZFC h
local notation "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

def Cr_rank_rel_d (e : M.Domain → E.Domain) (q j : E.Domain) (p : (N).Domain) (x : E.Domain) : Prop :=
  ∃ y, Rd_entry_d x y j ∧ Fe_corresponds_d Z h.order h.generic e W q ((k) p) y

theorem cr_rank_correspondence_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ b y, E.mem y (e b) ↔ ∃ x, M.mem x b ∧ e x = y)
    (above : M.mem ω m) (regular : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    {A q C S V f : E.Domain}
    (quot : Fe_quotient_d Z (G := G) e W A q C S) (iso : Wc_iso_d C S V f)
    {b : (N).Domain} (image : Cr_image_d hZFC h W b) :
    ∃ B F D T J O X p H S₀ π C₀ S₁ j,
      M.IsSetFunctionFromTo I F ω B ∧
      (∀ i Q, Rd_entry_d i Q F ↔ ∃ δ V, Rd_entry_d i δ η ∧ V_d I δ V ∧ Ct_carrier_d I ω V Q) ∧
      Fn0_d (e ω) D T ∧
      (∀ i Y, Rd_entry_d i Y T ↔ ∃ Q, Rd_entry_d i Q (e F) ∧ Fe_stage_d (e W) A q Q Y) ∧
      (∀ Y, E.mem Y J ↔ ∃ i, Rd_entry_d i Y T) ∧
      Di_system_d J O X p H S₀ ∧ Di_limit_d X p H S₀ π C₀ S₁ ∧ Wf_rel_d C₀ S₁ ∧
      E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hE)) j C₀ C ∧
      (∀ p, (N).mem p b ↔ ∃ x, Cr_rank_rel_d hZFC h e q j p x) ∧
      (∀ x, E.mem x C₀ ↔ ∃ p, Cr_rank_rel_d hZFC h e q j p x) ∧
      ∀ p r x y, Cr_rank_rel_d hZFC h e q j p x → Cr_rank_rel_d hZFC h e q j r y →
        (p = r ↔ x = y) ∧ ((N).mem p r ↔ Rd_entry_d x y S₁) := by
  obtain ⟨B,F,D,T,J,O,X,p,H,S₀,π,C₀,S₁,j,_,fn,read,_,fnT,readT,range,system,limit,wf,map,
    _,_,onto,relation,_⟩ := ct_stage_limit_l Z hE e inj full h.heights h.boundRank h.bound quot iso
  have entries := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1
  have decode {y} (hy : ∃ x, Rd_entry_d x y j) : ∃ r : Cr_rep_m Z ω η G,
      Fe_bounded_d Z W r.val ∧ Rd_entry_d (e r.val.graph) y q := by
    obtain ⟨Y,hY,hy⟩ := (onto y).mp hy
    obtain ⟨l,edge⟩ := (range Y).mp hY
    obtain ⟨Q,hQ,stage⟩ := (readT l Y).mp edge
    obtain ⟨i,Q₀,edge₀,_,rfl⟩ := (image_entries_l e full fn.1.1 l Q).mp hQ
    obtain ⟨δ,V,eδ,rank,carrier⟩ := (read i Q₀).mp edge₀
    obtain ⟨r,hr,hc,edge⟩ := (fe_stage_read_l Z hE.1 e inj full quot stage y).mp hy
    exact ⟨⟨r,i,δ,V,eδ,rank,(carrier _).mp hc⟩,hr,edge⟩
  refine ⟨B,F,D,T,J,O,X,p,H,S₀,π,C₀,S₁,j,fn,read,fnT,readT,range,system,limit,wf,map,?_,?_,?_⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨s,r,hr,graph,rf,eq⟩ := cr_rank_rep_l hZFC h above regular strong image (fun _ hx => hx) hp
      have bounded : Fe_bounded_d Z W r := ⟨graph,rf⟩
      have fi := (read s.index s.conditions).mpr ⟨s.height,s.set,s.edge,s.rank,s.carrier⟩
      obtain ⟨Y,_,edge⟩ := fnT.2.1 (e s.index) ((image_member_l e inj full).mpr (fn.input_mem_of_pairMember fi))
      obtain ⟨Q,hQ,stage⟩ := (readT _ _).mp edge
      have same := (fn0_function_l (ZF.modelsKP hE)
        ((fe_fn_image_l Z.1 hE.1 e inj full ω B F).mp (fn0_of_function_l (ZF.modelsKP Z) fn))).1.2
        (e s.index) Q (e s.conditions) hQ ((entries _ _ _).mp fi)
      subst Q
      obtain ⟨y,_,edgeq⟩ := quot.function.2.1 (e r.graph) ((quot.representatives _).mpr ⟨r,bounded,rfl⟩)
      have hy := (fe_stage_read_l Z hE.1 e inj full quot stage y).mpr ⟨r,bounded,hr,edgeq⟩
      obtain ⟨x,hx⟩ := (onto y).mpr ⟨Y,(range Y).mpr ⟨e s.index,edge⟩,hy⟩
      exact ⟨x,y,hx,r,bounded,eq,edgeq⟩
    · rintro ⟨x,y,_,rel⟩
      exact (cr_to_high_member_l Z h.order h.generic ω η p b).mp
        (rel.source_l Z h.order h.generic h.carrier image)
  · intro x
    constructor
    · intro hx
      obtain ⟨y,_,edge⟩ := map.1.2.2 x hx
      obtain ⟨r,bounded,hr⟩ := decode ⟨x,edge⟩
      exact ⟨Quotient.mk (cr_setoid_l Z h.order h.generic ω η) r,y,edge,r.val,bounded,rfl,hr⟩
    · rintro ⟨p,y,edge,_⟩
      exact map.1.input_mem_of_pairMember edge
  · intro p r x y hp hr
    obtain ⟨B,xB,pB⟩ := hp
    obtain ⟨D,yD,rD⟩ := hr
    refine ⟨?_, (cr_to_high_member_l Z h.order h.generic ω η p r).symm.trans
      ((pB.member_l Z h.order h.generic quot rD).trans (relation x y B D xB yD).symm)⟩
    constructor
    · intro eq
      exact map.2 x y D (((pB.equality_l Z h.order h.generic quot rD).mp (congrArg (k) eq)) ▸ xB) yD
    · intro eq
      have eqBD := map.1.1.2 y B D (eq ▸ xB) yD
      exact cr_to_high_injective_l Z h.order h.generic ω η
        ((pB.equality_l Z h.order h.generic quot rD).mpr eqBD)

end YesMetaZFC.SetTheory.Stationary
