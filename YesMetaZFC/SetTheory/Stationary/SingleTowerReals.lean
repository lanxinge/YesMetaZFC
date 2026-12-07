import YesMetaZFC.SetTheory.Stationary.SingleTowerConstants
import YesMetaZFC.SetTheory.Stationary.FullExtensionRecursion
import YesMetaZFC.SetTheory.Descriptive.Topology.Space

/-! # 单 Woodin 塔的坍塌包含原扩张的全部真实 Baire 实数 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega ω)
  (woodin : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ V)
  (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic
local_alias "E" => extension_l M (ZFC.models_zf_l zC) P R P G

include hw woodin rank carrier in
/-- 同一传递坍塌固定全部内部自然数，并逐个实现原扩张内任意实数的实际函数图。 -/
theorem ct_reals_l
    (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a)) :
    ∃ π : (N).Domain → (E).Domain, Function.Injective π ∧
      (∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y) ∧
      (∀ p, Ct_copy_d zC order generic e p (π p)) ∧
      ∃ u, Ft_image_d Z order generic ω u ∧ (N).IsOmega u ∧ π u = e ω ∧
        (∀ n p, M.mem n ω → Ft_image_d Z order generic n p → π p = e n) ∧
        (∀ y, Fn0_d (e ω) (e ω) y ↔ ∃ f, Fn0_d u u f ∧ π f = y) ∧
        ∃ B C, (N).IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l
          (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)))) B u u ∧
          (E).IsFunctionSpace (kp_pair_l (ZF.modelsKP
            (preserves_zf_l (ct_order_l Z carrier order) Z generic))) C (e ω) (e ω) ∧ π B = C := by
  classical
  let O := ct_order_l Z carrier order
  let ZE := preserves_zf_l O Z generic
  let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)
  obtain_dep ⟨total,pred,comp⟩ := ct_collapse_l zC order generic hw woodin rank carrier e ei ef ground
  let π : (N).Domain → (E).Domain := fun p => Classical.choose (total p)
  have copies p : Ct_copy_d zC order generic e p (π p) := Classical.choose_spec (total p)
  have pi : Function.Injective π := fun _ _ eq => (comp _ _ _ _ (copies _) (copies _)).1.mpr eq
  have pf a y : (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y := by
    refine (pred a (π a) (copies a) y).trans ⟨?_,?_⟩
    · rintro ⟨b,ba,by'⟩
      exact ⟨b,ba,(copies b).unique_l zC order generic e ZE by'⟩
    · rintro ⟨b,ba,rfl⟩
      exact ⟨b,ba,copies b⟩
  have wd₀ := woodin
  obtain_dep ⟨w,_,hw',wd,regδ,_,_,_⟩ := wd₀
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  have hwV := ZF.v_ordinal_mem_l I Z rank wd
  obtain_dep ⟨u,iu,ωN,old⟩ := ct_generic_omega_l zC hw regδ.isLimitOrdinal rank carrier order generic hwV
  obtain_dep ⟨θ,W,jW,dθ,reg,rW,image,hu,_⟩ := ct_rank_pair_cover_l zC hw woodin carrier order generic u u
  obtain_dep ⟨A,q,C,L,U,f,qu,is,fw,bk⟩ := ct_rank_collapse_l zC hw woodin rank carrier order generic
    e ei ef ground dθ reg rW image
  have tr := ct_image_transitive_l zC hw rank carrier order generic (v_transitive_l I rW) image
  have cf (p : (N).Domain) (x : (E).Domain) (px : Fe_collapse_d Z order generic e W q f p x) : π p = x :=
    (copies p).unique_l zC order generic e ZE
      ⟨θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,fun r hr => (fw r hr).imp fun _ h => h.2,bk,px⟩
  obtain_dep ⟨D,gD⟩ := generic.inhabited
  obtain_dep ⟨dV,X,S,un,_⟩ := ((carrier D).mp (generic.proper D gD).1).1
  have wθ := reg.isCardinal.1.transitive δ dθ ω wd
  have hwW := ZF.v_ordinal_mem_l I Z rW wθ
  have dW := ZF.v_mono_l I Z rank rW (reg.isCardinal.1.transitive.memberSubset dθ) D dV
  obtain_dep ⟨H,h,readH⟩ := ct_constant_table_l zC order generic e ZE ei ef reg.isLimitOrdinal rW hwW dW gD un qu is
  have ne (a : M.Domain) (ha : G a) : ∃ x, M.mem x a := by
    obtain_dep ⟨_,_,_,_,stat⟩ := ((carrier a).mp (generic.proper a ha).1).1
    exact stat.2.2.1
  have row n (hn : M.mem n ω) p (ip : Ft_image_d Z order generic n p) y :
      Rd_entry_d (e n) y H ↔ π p = y := by
    have forward (y : (E).Domain) (ny : Rd_entry_d (e n) y H) : π p = y := by
      obtain_dep ⟨r,ir,ry⟩ := readH n y ny
      exact cf p y (((ft_image_eq_l Z order generic ne ir ip).mpr rfl) ▸ ry)
    refine ⟨forward y,?_⟩
    rintro rfl
    obtain_dep ⟨y,_,ny⟩ := h.2.1 (e n) ((image_member_l e ei ef).mpr hn)
    exact (forward y ny).symm ▸ ny
  have equivalence a y (ay : Rd_entry_d a y H) x :
      (E).mem x y ↔ ∃ b, (E).mem b a ∧ Rd_entry_d b x H := by
    obtain ⟨n,hn,rfl⟩ := (ef ω a).mp (h.bound_l ay).1
    obtain_dep ⟨p,ip⟩ := ft_image_total_l Z order generic n
    have py := (row n hn p ip y).mp ay
    constructor
    · intro xy
      obtain_dep ⟨v,vp,vx⟩ := (pf p x).mp (py.symm ▸ xy)
      obtain_dep ⟨m,hm,im⟩ := (old v).mp ((ft_image_member_l Z order generic ne ip iu).mpr hn |> fun pu =>
        ωN.transitive (ZF.modelsKP ZN) p pu v vp)
      exact ⟨e m,(image_member_l e ei ef).mpr ((ft_image_member_l Z order generic ne im ip).mp vp),
        (row m hm v im x).mpr vx⟩
    · rintro ⟨b,bn,bx⟩
      obtain ⟨m,mn,rfl⟩ := (ef n b).mp bn
      obtain_dep ⟨v,im⟩ := ft_image_total_l Z order generic m
      have hm := hw.transitive (ZF.modelsKP Z) n hn m mn
      exact py ▸ (pf p x).mpr ⟨v,(ft_image_member_l Z order generic ne im ip).mpr mn,
        (row m hm v im x).mp bx⟩
  have transω : (E).TransitiveSet (e ω) := by
    intro a ha b hb
    obtain ⟨n,hn,rfl⟩ := (ef ω a).mp ha
    obtain ⟨m,hm,rfl⟩ := (ef n b).mp hb
    exact (ef ω (e m)).mpr ⟨m,hw.transitive (ZF.modelsKP Z) n hn m hm,rfl⟩
  have fixed (n : M.Domain) (p : (N).Domain) (hn : M.mem n ω) (ip : Ft_image_d Z order generic n p) :
      π p = e n := by
    obtain_dep ⟨y,_,ny⟩ := h.2.1 (e n) ((image_member_l e ei ef).mpr hn)
    exact ((row n hn p ip y).mp ny).trans
      (fe_recursion_identity_l ZE transω h equivalence (e n) y ny)
  have omega : π u = e ω := ZE.1.eq_of_same_members _ _ (fun x => by
    rw [pf,ef]
    exact ⟨fun ⟨p,pu,px⟩ => (old p).mp pu |>.elim fun n hn =>
      ⟨n,hn.1,(fixed n p hn.1 hn.2).symm.trans px⟩,
      fun ⟨n,hn,nx⟩ => (ft_image_total_l Z order generic n).elim fun p ip =>
        ⟨p,(old p).mpr ⟨n,hn,ip⟩,(fixed n p hn ip).trans nx⟩⟩)
  have reals (y : (E).Domain) : Fn0_d (e ω) (e ω) y ↔ ∃ f, Fn0_d u u f ∧ π f = y := by
    constructor
    · intro hy
      obtain_dep ⟨g,gg⟩ := ct_named_function_l zC hw woodin rank carrier order generic e ei ef ground hy
      obtain_dep ⟨fn,read⟩ := gg u u iu iu
      refine ⟨g,fn,?_⟩
      have fy : Fn0_d (e ω) (e ω) (π g) := by
        rw [← omega]
        exact (fe_fn_image_l ZN.1 ZE.1 π pi pf u u g).mp fn
      apply fy.ext_l ZE.1 hy
      intro n hn
      obtain ⟨a,ha,rfl⟩ := (ef ω n).mp hn
      obtain_dep ⟨b,hb,ab⟩ := fy.2.1 (e a) hn
      obtain ⟨c,hc,rfl⟩ := (ef ω b).mp hb
      obtain_dep ⟨p,ip⟩ := ft_image_total_l Z order generic a
      obtain_dep ⟨s,js⟩ := ft_image_total_l Z order generic c
      let ρ : Env (N) 3 := ⟨fun i => [p,s,g].get i,fun _ => p⟩
      have readE : Rd_entry_d p s g ↔ Rd_entry_d (π p) (π s) (π g) :=
        (rd_entry0_sat_l ZN.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
          ((delta0_image_l π pi pf (rd_entry0_delta_l ..) ρ).trans (rd_entry0_sat_l ZE.1 _ _ _ _))
      have rowN := readE.mpr (by simpa only [fixed a p ha ip,fixed c s hc js] using ab)
      exact ⟨e c,ab,(read a c p s ha hc ip js).mp rowN⟩
    · rintro ⟨g,fn,rfl⟩
      rw [← omega]
      exact (fe_fn_image_l ZN.1 ZE.1 π pi pf u u g).mp fn
  obtain_dep ⟨B,b⟩ := ZF.exists_functionSpace ZN (kp_pair_l (ZF.modelsKP ZN)) u u
  obtain_dep ⟨C,c⟩ := ZF.exists_functionSpace ZE (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e ω)
  refine_pack ⟨π,pi,pf,copies,u,iu,ωN,omega,fixed,reals,B,C,b,c,ZE.1.eq_of_same_members _ _ ?_⟩
  intro x
  exact (pf B x).trans ((exists_congr fun g => and_congr_left fun _ =>
    (b g).trans ⟨fn0_of_function_l (ZF.modelsKP ZN),fn0_function_l (ZF.modelsKP ZN)⟩).trans
    ((reals x).symm.trans ⟨fun h => (c x).mpr (fn0_function_l (ZF.modelsKP ZE) h),
      fun h => fn0_of_function_l (ZF.modelsKP ZE) ((c x).mp h)⟩))

end YesMetaZFC.SetTheory.Stationary
