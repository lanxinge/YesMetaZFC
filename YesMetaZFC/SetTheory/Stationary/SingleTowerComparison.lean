import YesMetaZFC.SetTheory.Stationary.SingleTowerRepresentatives
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureTowerQuotientTable
open scoped YesMetaZFC.Tactic.Slim

/-! # 低塔的代表匹配保持序数商的严格次序 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega ω)
  (woodin : Woodin_d I δ) (rank : V_d I δ V)
  (carrier : Ct_carrier_d I ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic
local_alias "E" => extension_l M (ZFC.models_zf_l zC) P R P G
variable (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y)
    (copies : ∀ p, Ct_copy_d zC order generic e p (π p))
variable {j : M.Domain → (N).Domain} (image : ∀ x, Ft_image_d Z order generic x (j x))
local_alias "ZE" => preserves_zf_l (ct_order_l Z carrier order) Z generic
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)

include zC in
/-- 把商上严格比较的真值化为一个测度一集上的逐点真值。 -/
private theoremₛ ct_cut_l {D U θ H q f g a b}
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (h : Rq_ordinal_quotient_d Z D θ U H θ q)
    (fa : Rd_entry_d f a q) (gb : Rd_entry_d g b q) :
    ∃ C, M.mem C U ∧ ∀ x, M.mem x C → (M.mem a b ↔ Rq_point_d θ f g x) := by
  classical
  have law := (h.read _ _ _ _ fa gb).2
  by_cases ab : M.mem a b
  · obtain ⟨C,cu,all⟩ := law.mp ab
    exact ⟨C,cu,fun x hx => iff_of_true ab (all x hx)⟩
  obtainₛ A, sep := ⟪x ∈ D | Rq_point_d(θ,f,g,x)⟫
  obtainₛ C, comp := ⟪x ∈ D | x ∉ A⟫
  obtainₛ B, pow := ⟪𝒫(D)⟫
  have cu := (FilterZF.maximal_decides_d (ZF.modelsKP Z) pow ultra (fun x hx => ((sep x).mp hx).1)
    comp).resolve_left (fun au => ab (law.mpr ⟨A,au,fun x hx => ((sep x).mp hx).2⟩))
  refine ⟨C,cu,fun x hx => iff_of_false ab (fun h => ?_)⟩
  exact ((comp x).mp hx).2 ((sep x).mpr ⟨((comp x).mp hx).1,h⟩)

include zC in
private theoremₛ ct_point_l {D θ f g x y z}
    (ff : Fn0_d D θ f) (gf : Fn0_d D θ g) (xy : Rd_entry_d x y f) (xz : Rd_entry_d x z g) :
    Rq_point_d θ f g x ↔ M.mem y z := by
  refine ⟨?_,fun h => ⟨y,(ff.bound_l xy).2,z,(gf.bound_l xz).2,xy,xz,h⟩⟩
  rintro ⟨u,_,v,_,xu,xv,uv⟩
  obtain rfl := (fn0_function_l (ZF.modelsKP Z) ff).1.2 _ _ _ xu xy
  obtain rfl := (fn0_function_l (ZF.modelsKP Z) gf).1.2 _ _ _ xv xz
  exact uv

include hw rank carrier image in
theoremₛ ct_quotient_image_l {D U θ H q}
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (h : Rq_ordinal_quotient_d Z D θ U H θ q) :
    FilterZF.Maximal_d (ℳ := N) (j D) (j U) ∧
      Rq_ordinal_quotient_d ZN (j D) (j θ) (j U) (j H) (j θ) (j q) := by
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  refine ⟨?_,(rq_ordinal_spec_l ZN).mp ?_⟩
  · transferₛ from ultra via elem reading FilterZF.maximal_sat_d
  · transferₛ from ((rq_ordinal_spec_l Z).mpr h) via elem using [Z,ZN] reading rq_ordinal_spec_sat_l

include hw woodin rank carrier ei ef pi pf image in
/-- 两个商之间的比较只需在四个原测度一集的共同细化中取一个点。 -/
theoremₛ ct_match_order_l {D U β θ H q f g a b}
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (complete : Ed_complete_d β D U) (low : M.mem δ β)
    (h : Rq_ordinal_quotient_d Z D θ U H θ q)
    {f' g' a' b'} (fa : Rd_entry_d f a q) (gb : Rd_entry_d g b q)
    (fa' : Rd_entry_d f' a' (j q)) (gb' : Rd_entry_d g' b' (j q))
    (mf : Ct_match_d j π e U f f') (mg : Ct_match_d j π e U g g') :
    (E).mem (e a) (e b) ↔ (E).mem (π a') (π b') := by
  let k := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  obtain ⟨un,h'⟩ := ct_quotient_image_l zC hw rank carrier order generic image ultra h
  obtain ⟨C,cu,test⟩ := ct_cut_l zC ultra h fa gb
  obtain ⟨C',cu',test'⟩ := ct_cut_l
    (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic) un h' fa' gb'
  obtain ⟨A,au,trace⟩ := ct_measure_trace_l zC hw woodin rank carrier order generic image ultra
    complete low (un.1.1 C' cu')
  obtain ⟨B,bu,bc,ba⟩ := ultra.1.2.2.2 _ _ cu au
  obtain ⟨S,su,sm⟩ := mf
  obtain ⟨T,tu,tm⟩ := mg
  obtain ⟨L,lu,ls,lt⟩ := ultra.1.2.2.2 _ _ su tu
  obtain ⟨Y,yu,yb,yl⟩ := ultra.1.2.2.2 _ _ bu lu
  obtain ⟨x,xy⟩ := ultra.2.1 Y yu
  have ff := fn0_of_function_l k ((h.space _).mp (h.function.input_mem_of_pairMember fa))
  have gf := fn0_of_function_l k ((h.space _).mp (h.function.input_mem_of_pairMember gb))
  have ff' := fn0_of_function_l kn ((h'.space _).mp (h'.function.input_mem_of_pairMember fa'))
  have gf' := fn0_of_function_l kn ((h'.space _).mp (h'.function.input_mem_of_pairMember gb'))
  obtain ⟨v,_,xv⟩ := ff.2.1 x (ultra.1.1 _ yu x xy)
  obtain ⟨w,_,xw⟩ := gf.2.1 x (ultra.1.1 _ yu x xy)
  obtain ⟨v',xv',ev⟩ := sm x v (ls x (yl x xy)) xv
  obtain ⟨w',xw',ew⟩ := tm x w (lt x (yl x xy)) xw
  have old := (test x (bc x (yb x xy))).trans (ct_point_l zC ff gf xv xw)
  have new := (test' _ ((trace x (ba x (yb x xy))).mpr cu')).trans
    (ct_point_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic) ff' gf' xv' xw')
  rw [image_member_l e ei ef,image_member_l π pi pf,old,new,← image_member_l e ei ef,← ev,← ew,
    image_member_l π pi pf]

end YesMetaZFC.SetTheory.Stationary
