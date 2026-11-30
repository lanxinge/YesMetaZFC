import YesMetaZFC.SetTheory.Pmax.Closure.CriticalHeightBound
import YesMetaZFC.SetTheory.Pmax.Condition.CircleCode
import YesMetaZFC.SetTheory.InnerModel.Relative.CountableLevel
import YesMetaZFC.SetTheory.InnerModel.Relative.RealCapture
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedCollapse

/-! # 相对 Jensen 层读取根实码并控制实际原史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 对实际可数传递原根选出一个二值实码，以其单点集的传递闭包作为相对构造种子。 -/
theorem cl_root_real_seed_l {ω c X R : M.Domain} (hw : M.IsOmega ω) (tr : M.TransitiveSet X)
    (model : Smdl_d I c X R) (size : M.CardinalLessOrEqual I X ω) :
    ∃ x B S, Rc_read_d I ω x c ∧ (∀ y, M.mem y B ↔ y = x) ∧ Tc_d B S ∧ M.CardinalLessOrEqual I S ω := by
  obtain ⟨f,id⟩ := ZF.exists_identityBijection Z I ω
  have inf : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I Z hw,⟨f,id.1⟩⟩
  obtain ⟨A,tA,cA,xA,pA⟩ := ZF.h_pair_container_l Z hw inf tr size
  have rA : M.MemberSubset R A := by
    intro p pr
    obtain ⟨a,b,pair⟩ := model.2.2.1 p pr
    have ab := model.2.2.2 a b ⟨p,pair,pr⟩
    exact pA p a b ab.1 ab.2 pair
  obtain ⟨D,add⟩ := KP.exists_insert K A X
  obtain ⟨E,add'⟩ := KP.exists_insert K D R
  have tD : M.TransitiveSet D := fun a ad b ab => (add b).mpr (.inl
    (((add a).mp ad).elim (fun h => tA a h b ab) (fun e => xA b (e ▸ ab))))
  have tE : M.TransitiveSet E := fun a ae b ab => (add' b).mpr (.inl
    (((add' a).mp ae).elim (fun h => tD a h b ab) (fun e => (add b).mpr (.inl (rA b (e ▸ ab))))))
  have cnt := ZF.countable_insert_l I Z hw (ZF.countable_insert_l I Z hw cA add) add'
  obtain ⟨T,tT,cT,_,pT⟩ := ZF.h_pair_container_l Z hw inf tE cnt
  have cT' := pT c X R ((add' X).mpr (.inl ((add X).mpr (.inr rfl)))) ((add' R).mpr (.inr rfl)) model.1
  obtain ⟨x,code⟩ := rc_read_exists_l Z hw tT cT' cT
  obtain ⟨B,single⟩ := KP.exists_singleton K x
  obtain ⟨o,empty⟩ := KP.exists_empty K
  have bω := ZF.countable_insert_l I Z hw (ZF.exists_inclusionInjection Z I (fun y hy => (empty y hy).elim))
    (fun y => (single y).trans (or_iff_right (empty y)).symm)
  obtain ⟨S,tc⟩ := ZF.tc_exists_l I Z B
  have sω := tc_reals_bound_l CM hw inf (fun y hy => (single y).mp hy ▸ rc_read_binary_l Z code) bω tc
  exact ⟨x,B,S,code,single,tc,sω⟩

/-- 实码随种子进入相对层以后，原成员模型的根码通过同一良基数字关系在层内恢复。
    层的可数性来自种子和层号；原生 ZFC 从真实成员结构运输到仓库使用的关系呈示。 -/
theorem cl_relative_source_l {ω x c S α D : M.Domain} (hw : M.IsOmega ω)
    (code : Rc_read_d I ω x c) (xS : M.mem x S) (trS : M.TransitiveSet S)
    (smallS : M.CardinalLessOrEqual I S ω) (oa : M.IsOrdinal α) (smallα : M.CardinalLessOrEqual I α ω)
    (lev : Ja_value_d S α D) {dn : Nonempty {y // M.mem y D}} (native : (rt_model_l D dn).Models ZFC) :
    M.TransitiveSet D ∧ M.CardinalLessOrEqual I D ω ∧ M.mem c D ∧
      ∃ d R, ∃ src : Smem_d I d D R, (smdl_structure_l I (R := R) src.1.2.1).Models ZFC := by
  have H := ZF.models_kpi_l Z
  have tr := ja_transitive_l S H trS lev
  have xD := ja_seed_l S H lev x xS
  obtain ⟨d,R,p,m⟩ := smdl_membership_l I Z ⟨x,xD⟩
  let src : Smem_d I d D R := ⟨p,m⟩
  let N := smdl_structure_l I (R := R) src.1.2.1
  let f : (rt_model_l D dn).Domain → N.Domain := fun a => a
  have ext := smem_ext_l I src.1 src.2 tr Z.1
  have nZ := co_native_models_image_l f (fun a => ⟨a,rfl⟩)
    (fun a b => (smem_member_l I src.1 src.2 (f a) (f b)).symm) ext native
  let W := ZFC.models_zf_l nZ
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := smem_full_l I src tr
  obtain ⟨w,ow⟩ := ZF.exists_omega W
  have ww : M.IsOmega (e w) := image_omega_l (hEN := Z.1) e ei ef W
    (fun _ => KP.mem_minimal_exists_d K) ow (fun t => KP.difference_exists_d K t (e w))
  have ew := Z.1.eq_of_same_members (e w) ω (fun t => ⟨ww.2 ω hw.1 t,hw.2 _ ww.1 t⟩)
  let b : N.Domain := ⟨x,xD⟩
  have rc : Rc_read_d I (e w) (e b) c := ew.symm ▸ code
  obtain ⟨y,_,ey⟩ := rc_read_pull_l W Z e ei ef (b := b) ow rc
  exact ⟨tr,ja_countable_l CM hw trS oa smallS smallα lev,ey ▸ y.property,d,R,src,nZ⟩

/-- 用相对层的实码恢复原根，再对同一历史应用实际小坍缩及解析秩。 -/
theorem cl_relative_critical_l {ω Ω z c X R κ J P α T Q G H γ x S η D : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (iter : Co_iterable_d Z ω Ω z c κ J)
    (code : Rc_read_d I ω x c) (xS : M.mem x S) (trS : M.TransitiveSet S)
    (smallS : M.CardinalLessOrEqual I S ω) (oη : M.IsOrdinal η) (smallη : M.CardinalLessOrEqual I η ω)
    (lev : Ja_value_d S η D) {dn : Nonempty {y // M.mem y D}} (native : (rt_model_l D dn).Models ZFC)
    (height : ∀ δ, M.IsOrdinal δ → (M.mem δ D ↔ M.mem δ γ))
    (hist : Co_trans_history_d Z ω z c κ J α T Q G H)
    (γα : M.mem γ α) (lim : M.IsLimitOrdinal γ) (γΩ : M.MemberSubset γ Ω) :
    ∃ f, It_map_d G z γ f ∧ Rd_entry_d κ γ f := by
  obtain ⟨tr,small,cD,d,R',src,nZ⟩ := cl_relative_source_l CM hw code xS trS smallS oη smallη lev native
  exact cl_history_height_model_fixed_l CM wf hw zero root iter tr src nZ small cD height hist γα lim γΩ

/-- 用较高的相对层界定指定行的整个真实序数截口。 -/
theorem cl_relative_stage_below_l {ω Ω z c X R κ J P α T Q G H i γ x S η D a Y R₁ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (iter : Co_iterable_d Z ω Ω z c κ J)
    (code : Rc_read_d I ω x c) (xS : M.mem x S) (trS : M.TransitiveSet S)
    (smallS : M.CardinalLessOrEqual I S ω) (oη : M.IsOrdinal η) (smallη : M.CardinalLessOrEqual I η ω)
    (lev : Ja_value_d S η D) {dn : Nonempty {y // M.mem y D}} (native : (rt_model_l D dn).Models ZFC)
    (height : ∀ δ, M.IsOrdinal δ → (M.mem δ D ↔ M.mem δ γ))
    (hist : Co_trans_history_d Z ω z c κ J α T Q G H)
    (iα : M.mem i α) (lim : M.IsLimitOrdinal γ) (iγ : M.mem i γ) (γΩ : M.MemberSubset γ Ω)
    (ia : Rd_entry_d i a Q) (dst : Smem_d I a Y R₁) (trY : M.TransitiveSet Y) :
    ∃ β, M.IsOrdinal β ∧ M.mem β γ ∧ ∀ y, M.mem y β ↔ M.mem y Y ∧ M.IsOrdinal y := by
  obtain ⟨tr,small,cD,d,R',src,nZ⟩ := cl_relative_source_l CM hw code xS trS smallS oη smallη lev native
  obtain ⟨δ,_,δγ,lt⟩ := cl_history_height_model_below_l CM wf hw zero root iter tr src nZ small cD height hist iα lim iγ
    (fun j hj => .inr (γΩ j hj))
  let φ : Delta0UnarySchema 0 := {code := closedₛ KP.ord0_m .newest,delta0 := deltaₛ KP.ord0_delta_l _}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => Y⟩
  obtain ⟨β,r⟩ := KP.separation_exists_d K φ ρ Y
  have cut y : M.mem y β ↔ M.mem y Y ∧ M.IsOrdinal y := (r y).trans
    (and_congr_right fun _ => readₛ KP.ord0_sat_l K _ .newest)
  have oβ : M.IsOrdinal β := KP.ordinal_of_transitive_l K
    (fun x hx y hy => (cut y).mpr ⟨trY x ((cut x).mp hx).1 y hy,((cut x).mp hx).2.mem hy⟩)
    (fun y hy => ((cut y).mp hy).2)
  exact ⟨β,oβ,lim.1.transitive δ δγ β (lt a Y R₁ ia dst trY β oβ (fun y hy => ((cut y).mp hy).1)),cut⟩

end YesMetaZFC.SetTheory.Pmax
