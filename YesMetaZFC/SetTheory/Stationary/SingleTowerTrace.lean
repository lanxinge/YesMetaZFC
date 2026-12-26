import YesMetaZFC.SetTheory.Stationary.SingleTowerMeasure
open scoped YesMetaZFC.Tactic.Slim

/-! # 塔商的常值表与高完备测度下的地面代表 -/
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

/-- 代表在测度一侧匹配。只在原底集的常值像上作逐点断言。 -/
noncomputable def Ct_match_d {A B C : Structure.{u}} (i : A.Domain → B.Domain)
    (t : B.Domain → C.Domain) (k : A.Domain → C.Domain) (U f : A.Domain) (g : B.Domain) : Prop :=
  ∃ L, A.mem L U ∧ ∀ x y, A.mem x L → Rd_entry_d x y f →
    ∃ w, Rd_entry_d (i x) w g ∧ t w = k y

include carrier image in
theoremₛ ct_image_mem_l {x y} : (N).mem (j x) (j y) ↔ M.mem x y :=
  ft_image_member_l Z order generic (fun b hb => by
    balance via [((carrier b).mp (generic.proper b hb).1).1]) (image x) (image y)

include hw woodin rank carrier ei ef ground pf copies image in
/-- 在扩张内形成限制在任一地面集合上的常值像函数图。 -/
theoremₛ ct_trace_table_l (D : M.Domain) :
    ∃ H, Fn0_d (e D) (π (j D)) H ∧ ∀ x, M.mem x D → Rd_entry_d (e x) (π (j x)) H := by
  have mem : ∀ {x y}, (N).mem (j x) (j y) ↔ M.mem x y :=
    fun {_ _} => ct_image_mem_l zC carrier order generic image
  obtain ⟨d,gd⟩ := generic.inhabited
  obtain ⟨θ,W,jW,dθ,reg,rW,im,hu,_⟩ := ct_rank_pair_cover_l zC hw woodin carrier order generic (j D) (j D)
  obtain ⟨A,q,C,L,U,f,qu,is,fw,bk⟩ := ct_rank_collapse_l zC hw woodin rank carrier order generic e
    ei ef ground dθ reg rW im
  have tr := ct_image_transitive_l zC hw rank carrier order generic (v_transitive_l I rW) im
  have ne (a : M.Domain) (ha : G a) : ∃ x, M.mem x a := by
    balance via [((carrier a).mp (generic.proper a ha).1).1]
  have d₀ := (ft_image_member_l Z order generic ne (image D) im).mp hu
  obtain ⟨dV,S,T,un,_⟩ := ((carrier d).mp (generic.proper d gd).1).1
  have dW := ZF.v_mono_l I Z rank rW (reg.isCardinal.1.transitive.memberSubset dθ) d dV
  obtain ⟨H,h,readH⟩ := ct_constant_table_l zC order generic e ZE ei ef reg.isLimitOrdinal rW d₀ dW gd un qu is
  have read x y (xy : Rd_entry_d (e x) y H) : π (j x) = y := by
    obtain ⟨p,ip,py⟩ := readH x y xy
    obtain rfl := (ft_image_eq_l Z order generic ne ip (image x)).mpr rfl
    exact (copies _).unique_l zC order generic e ZE
      ⟨θ,W,jW,A,q,C,L,U,f,rW,im,tr,qu,is,fun r hr => (fw r hr).imp fun _ hy => hy.2,bk,py⟩
  refine ⟨H,h.retarget_l ?_,fun x hx => ?_⟩
  · intro x y xy
    obtain ⟨x,hx,rfl⟩ := (ef D x).mp (h.bound_l xy).1
    exact (read x y xy) ▸ ((pf (j D) _).mpr ⟨j x,mem.mpr hx,rfl⟩)
  · obtain ⟨y,_,xy⟩ := h.2.1 (e x) ((image_member_l e ei ef).mpr hx)
    exact (read x y xy).symm ▸ xy

include hw woodin rank carrier order generic ei ef ground in
/-- 塔的条件集包含在 Vδ，故可沿用一般小强迫的测度归一化。 -/
theoremₛ ct_normalize_l {D U β Q} (ultra : FilterZF.Maximal_d (ℳ := M) D U)
    (complete : Ed_complete_d β D U) (low : M.mem δ β)
    {f} (fn : Fn0_d (e D) (e Q) f) :
    ∃ g L, Fn0_d D Q g ∧ M.mem L U ∧
      ∀ x y, M.mem x L → Rd_entry_d x y g → Rd_entry_d (e x) (e y) f := by
  let O := ct_order_l Z carrier order
  obtain ⟨k,ki⟩ := ct_level_size_l zC hw woodin rank (A := P) (fun p hp => ((carrier p).mp hp).1.1)
  obtain ⟨b,hb⟩ := generic.inhabited
  have check x t (c : Check_d M b x t) : Qval_d M P R P G t (e x) := by
    have name := check_name_l M (check_range_l M Z) (generic.proper b hb).1 c
    obtain ⟨a,va⟩ := name_value_l (R := R) (z := P) (U := G) name
    exact ((ground x).unique_l O Z generic ⟨b,t,hb,c,va⟩).symm ▸ va
  obtain ⟨g,L,h,hu,read⟩ := sm_normalize_l zC O generic hb ei ef check low ki ultra complete
    (fn0_function_l (ZF.modelsKP ZE) fn)
  exact ⟨g,L,fn0_of_function_l (ZF.modelsKP Z) h,hu,read⟩

include hw woodin rank carrier ei ef ground pi pf copies image in
/-- 先在扩张中沿常值表限制，再在测度一集上换成地面函数。 -/
theoremₛ ct_match_ground_l {D U β θ} (ultra : FilterZF.Maximal_d (ℳ := M) D U)
    (complete : Ed_complete_d β D U) (low : M.mem δ β) (fix : π (j θ) = e θ)
    {g} (gf : Fn0_d (j D) (j θ) g) : ∃ f, Fn0_d D θ f ∧ Ct_match_d j π e U f g := by
  obtain ⟨H,h,atH⟩ := ct_trace_table_l zC hw woodin rank carrier order generic e ei ef ground π pf copies image D
  have im := (fe_fn_image_l ZN.1 ZE.1 π pi pf _ _ _).mp gf
  rw [fix] at im
  obtain ⟨F,cp⟩ := cp0_exists_l (ZF.modelsKP ZE) h im
  obtain ⟨f,L,ff,lu,read⟩ := ct_normalize_l zC hw woodin rank carrier order generic e ei ef ground
    ultra complete low cp.1
  refine ⟨f,ff,L,lu,fun x y xl xy => ?_⟩
  have xd := ultra.1.1 L lu x xl
  have jx := (ct_image_mem_l zC carrier order generic image).mpr xd
  obtain ⟨w,_,xw⟩ := gf.2.1 _ jx
  have edge := (image_entry_iff_l π pi pf (KP.exists_pair (ZF.modelsKP ZN)) ZE.1 _ _ _).mp xw
  exact ⟨w,xw,(fn0_function_l (ZF.modelsKP ZE) im).1.2 _ _ _ edge
    ((cp.value_l h im (atH x xd)).mp (read x y xl xy))⟩

end YesMetaZFC.SetTheory.Stationary
