import YesMetaZFC.SetTheory.Pmax.Iteration.GenericIdeal
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorBudget
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationNormalize
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism

/-! # 原理想后继超幂的全部内部 Łoś 方程与交换图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任意实际内部公式码的 Łoś 方程，代表赋值和商赋值都使用整个内部 ω。 -/
noncomputable def Il_los_d (ω κ X c R U o p B : M.Domain) : Prop :=
  ∀ A E a e z, Scode_d I ω A → M.IsFunctionSpace I E ω X → M.mem a E →
    M.IsSetFunctionFromTo I e ω B → Rs_eval_d I ω κ X R p a e → M.mem z A →
    (Satisfies_d I ω o z e ↔ ∃ W, M.mem W U ∧ ∀ v, M.mem v W →
      ∃ f, M.mem f E ∧ Pe_assign_d I ω κ X R a f v ∧ Satisfies_d I ω c z f)

/-- 交付真实后继使用的商、常值初等图及其对全部代表赋值的 Łoś 方程。 -/
structure Il_ult_d (ω κ X c R U o F p B T j : M.Domain) : Prop where
  representatives : ∀ f, M.mem f F ↔ M.mem f X ∧ Fn0_d κ X f
  model : Rp_model_d I κ X U R o F p B T
  elementary : Smap_d I ω c o X B j
  rows : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧
    ∃ f, M.mem f F ∧ Rs_const_d κ x f ∧ Rd_entry_d f y p
  los : Il_los_d Z ω κ X c R U o p B

/-- 从原理想与共用实际幂集产生偏序。任何小模型泛型都给出两侧全公式超幂与精确交换图。 -/
theorem il_successor_l {ω κ D N c R d S P J : M.Domain} (hw : M.IsOmega ω)
    (trD : M.TransitiveSet D) (trN : M.TransitiveSet N) (dN : M.mem D N) (κD : M.mem κ D)
    (src : Smem_d I c D R) (dst : Smem_d I d N S)
    (kpD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := S) dst.1.2.1).Models KP)
    (thD : Sc_theory_d I ω D R) (thN : Sc_theory_d I ω N S)
    (uD : Sc_uniform_d I ω D R κ) (uN : Sc_uniform_d I ω N S κ)
    (closed : ∀ f, M.mem f N → M.IsSetFunctionFromTo I f κ D → M.mem f D)
    (subsets : ∀ Q, M.mem Q D → ∀ A, M.mem A N → M.MemberSubset A Q → M.mem A D)
    (pD : M.mem P D) (jD : M.mem J D) (powD : FilterZF.Source_d D κ P) (powN : FilterZF.Source_d N κ P)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩) :
    ∃ Q T, M.mem Q D ∧ M.mem T D ∧ M.mem κ Q ∧
      (∀ p, M.mem p Q ↔ M.mem p P ∧ ¬ M.mem p J) ∧
      (∀ p q, Entry_d M p q T ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q) ∧
      Cond_order_d M Q T Q ∧ ∀ U, Gset_d Q T Q D U →
      Gset_d Q T Q N U ∧ FilterZF.Rel_ultra_d (ℳ := M) κ P U ∧
      ∃ F G a b p q B C R₀ S₀ j k l m,
        Il_ult_d Z ω κ D c R U a F p B R₀ k ∧ Il_ult_d Z ω κ N d S U b G q C S₀ l ∧
        Sc_theory_d I ω B R₀ ∧ Sc_theory_d I ω C S₀ ∧
        M.IsSetInjectionFromTo I j B C ∧
        (∀ f x y, Rd_entry_d f x p → Rd_entry_d f y q → Rd_entry_d x y j) ∧
        (∀ x y x' y', Rd_entry_d x x' j → Rd_entry_d y y' j →
          (Rd_entry_d x y R₀ ↔ Rd_entry_d x' y' S₀)) ∧
        Rd_entry_d D m l ∧
        (∃ κ' P', Rd_entry_d κ κ' l ∧ Rd_entry_d P P' l ∧
          ∃ h : Smdl_d I b C S₀,
          let L := smdl_structure_l I (R := S₀) h.2.1
          ∃ (u v w : L.Domain), u.val = κ' ∧ v.val = m ∧ w.val = P' ∧ Il_budget_d u v w) ∧
        (∃ A h H, (∀ y, M.mem y A ↔ Rd_entry_d y m S₀) ∧ Ssub_d I b h C S₀ A H ∧
          M.IsSetBijectionFromTo I j B A ∧ Smap_d I ω a h B A j) ∧
        (∀ x v w, Rd_entry_d x v k → Rd_entry_d x w l → Rd_entry_d v w j) := by
  obtain_dep ⟨Q,T,qD,tD,top,positive,order,O,ultra⟩ := il_ideal_generic_l Z trD src kpD κD pD jD powD ideal
  refine_pack ⟨Q,T,qD,tD,top,positive,order,O,fun U g => ?_⟩
  have rel := ultra U g
  have bound p (pq : M.mem p Q) := ((powD p).mp ((positive p).mp pq).1).2
  obtain_dep ⟨gn,F,G,a,b,p,q,B,C,R₀,S₀,j,m,hF,hG,rp,rq,ji,rows,member,⟨lm,lG,lc,lmq⟩,cover,_⟩ :=
    il_successor_raw_l Z trD trN dN κD src dst kpD kpN closed qD top (subsets Q qD) bound order g
  have κN := trN D dN κ κD
  obtain_dep ⟨k,ke,kr⟩ := rs_constant_embedding_l Z hw trD src thD uD κD powD rel hF rp
  obtain_dep ⟨l,le,lr⟩ := rs_constant_embedding_l Z hw trN dst thN uN κN powN rel hG rq
  have losD : Il_los_d Z ω κ D c R U a p B :=
    fun _ _ _ _ _ hc space f e eval z =>
      rs_satisfies_l Z hw trD src thD uD κD powD rel hF rp space hc f e eval z
  have losN : Il_los_d Z ω κ N d S U b q C :=
    fun _ _ _ _ _ hc space f e eval z =>
      rs_satisfies_l Z hw trN dst thN uN κN powN rel hG rq space hc f e eval z
  have thB := thD.map_l I Z hw src.1 rp.code ke
  have thC := thN.map_l I Z hw dst.1 rq.code le
  have md := (lr D m).mpr ⟨dN,lm,lG,lc,lmq⟩
  obtain_dep ⟨κ',_,kk⟩ := le.1.1.2.2 κ κN
  obtain_dep ⟨P',_,pp⟩ := le.1.1.2.2 P (trN D dN P pD)
  have budget := il_budget_image_l Z hw dst rq.code trN trD dN κD pD powN subsets closed le kk md pp
  -- 原大商中常值小模型的成员集合带诱导关系，因子在这个实际结构上是全公式同构。
  let ξ : Env M 2 := ⟨Fin.cases m (fun _ => S₀),fun _ => m⟩
  let φ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z φ ξ C
  have cut y : M.mem y A ↔ Rd_entry_d y m S₀ :=
    (sep y).trans ((and_congr_right fun _ => rd_entry0_sat_l Z.1 (ξ.push y) .newest (.bound 1) (.bound 2)).trans
      ⟨And.right,fun e => ⟨(rq.code.2.2.2 y m e).1,e⟩⟩)
  have fn : M.IsSetFunctionFromTo I j B A := ⟨ji.1.1,ji.1.2.1,fun x hx => by
    obtain_dep ⟨y,_,xy⟩ := ji.1.2.2 x hx
    exact ⟨y,(cut y).mpr ((cover y).mpr ⟨x,xy⟩),xy⟩⟩
  have bij : M.IsSetBijectionFromTo I j B A := ⟨⟨fn,ji.2⟩,fun y hy => by
    obtain_dep ⟨x,xy⟩ := (cover y).mp ((cut y).mp hy)
    exact ⟨x,fn.input_mem_of_pairMember xy,xy⟩⟩
  obtain_dep ⟨x,xB⟩ := rp.code.2.1
  obtain_dep ⟨y,yA,_⟩ := fn.2.2 x xB
  obtain_dep ⟨h,H,sub⟩ := smdl_substructure_l I Z rq.code (fun y hy => (rq.code.2.2.2 y m ((cut y).mp hy)).1) ⟨y,yA⟩
  have iso := smap_of_iso_l I Z hw rp.code sub.target bij (fun x y x' y' xx yy =>
    (member x y x' y' xx yy).trans ((sub.relation x' y').trans
      ((and_iff_right (fn.output_mem_of_pairMember xx)).trans (and_iff_right (fn.output_mem_of_pairMember yy)))).symm)
  refine_pack ⟨gn,rel,F,G,a,b,p,q,B,C,R₀,S₀,j,k,l,m,⟨hF,rp,ke,kr,losD⟩,⟨hG,rq,le,lr,losN⟩,
    thB,thC,ji,rows,member,md,⟨κ',P',kk,pp,rq.code,_,_,_,rfl,rfl,rfl,budget⟩,
    ⟨A,h,H,cut,sub,bij,iso⟩,?_⟩
  intro x v w xv xw
  obtain_dep ⟨_,f,fF,fc,fv⟩ := (kr x v).mp xv
  obtain_dep ⟨_,g,gG,gc,gw⟩ := (lr x w).mp xw
  have eq := rs_const_unique_l Z.1 ((hF f).mp fF).2 ((hG g).mp gG).2 fc gc
  exact rows f v w fv (eq.symm ▸ gw)

end YesMetaZFC.SetTheory.Pmax
