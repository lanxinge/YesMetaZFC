import YesMetaZFC.SetTheory.Stationary.SingleTowerUniverse

/-! # 单塔坍塌中的真正常值像表 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G) (e : M.Domain → E.Domain)
local notation "N" => ft_structure_l (ZFC.models_zf_l zC) order generic

/-- 用固定的实际泛型条件为整个地面集合编译常值图，再与真实商图和坍塌复合。 -/
theorem ct_constant_table_l (ZE : E.Models ZF) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {θ W T D X : M.Domain} (lim : M.IsLimitOrdinal θ) (rW : V_d I θ W)
    (tW : M.mem T W) (dW : M.mem D W) (gD : G D) (un : M.IsUnionOf X D)
    {A q C L U f : E.Domain} (qu : Fe_quotient_d Z (G := G) e W A q C L) (is : Wc_iso_d C L U f) :
    ∃ H, Fn0_d (e T) U H ∧ ∀ x y, Rd_entry_d (e x) y H → ∃ p,
      Ft_image_d Z order generic x p ∧ Fe_collapse_d Z order generic e W q f p y := by
  let η : Env M 2 := ⟨Fin.cases D (fun _ => W),fun _ => W⟩
  let ψ : Formula 1 4 := .conj (fn0_m (.bound 2) (.bound 3) .newest)
    (Formula.forallMem (.bound 2) (rd_entry0_m .newest (.bound 2) (.bound 1)))
  let φ : BinarySchema 2 := { body := ψ, freeClosed := by decide }
  have law x g : φ.denote η x g ↔ Fn0_d D W g ∧
      ∀ p, M.mem p D → Rd_entry_d p x g := by
    simp only [φ,ψ,BinarySchema.denote,Formula.satisfies_conj_iff,fn0_sat_l Z.1,
      Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨B,bW,dB,tB⟩ := v_joint_bound_l I rW dW tW
  obtain ⟨K,kFn,kLaw⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ η (source := T) (target := W)
    (fun x hx => by
      obtain ⟨g,gf,read⟩ := ZF.exists_constantFunction Z I (source := D) (v_transitive_l I rW T tW x hx)
      exact ⟨g,(law x g).mpr ⟨fn0_of_function_l (ZF.modelsKP Z) gf,fun p hp => (read p x).mpr ⟨hp,rfl⟩⟩⟩)
    (fun x _ g g' hg hg' =>
      ((law x g).mp hg).1.ext_l Z.1 ((law x g').mp hg').1
        (fun p hp => ⟨x,((law x g).mp hg).2 p hp,((law x g').mp hg').2 p hp⟩))
    (fun x g hx hg => by
      obtain ⟨fn,read⟩ := (law x g).mp hg
      refine v_relation_mem_l I rW lim bW (fun p hp => ?_)
      obtain ⟨a,ha,b,hb,code⟩ := fn.1 p hp
      have ab : Rd_entry_d a b g := ⟨p,code,hp⟩
      have eq := (fn0_function_l (ZF.modelsKP Z) fn).1.2 a b x ab (read a ha)
      exact ⟨a,dB a ha,b,eq.symm ▸ tB x hx,code⟩)
  have rep x g (xg : M.PairMember I x g K) :
      ∃ r : Ft_rep_m I G, r.graph = g ∧ Fe_bounded_d Z W r ∧ Ft_const_d I x r := by
    obtain ⟨fn,read⟩ := (law x g).mp ((kLaw x g).mp xg).2
    have gf := fn0_function_l (ZF.modelsKP Z) fn
    let r : Ft_rep_m I G := ⟨D,X,un,g,gf.1,gf.2.1,gD⟩
    exact ⟨r,rfl,⟨kFn.output_mem_of_pairMember xg,fn⟩,read⟩
  have kE := (fe_fn_image_l Z.1 ZE.1 e ei ef T W K).mp (fn0_of_function_l (ZF.modelsKP Z) kFn)
  have kA : Fn0_d (e T) A (e K) := kE.retarget_l (fun {a b} ab => by
    obtain ⟨x,g,xg,rfl,rfl⟩ := (image_entries_l e ef kFn.1.1 a b).mp ab
    obtain ⟨r,rg,rb,_⟩ := rep x g xg
    exact (qu.representatives _).mpr ⟨r,rb,congrArg e rg⟩)
  obtain ⟨J,j⟩ := cp0_exists_l (ZF.modelsKP ZE) kA qu.function
  obtain ⟨H,h⟩ := cp0_exists_l (ZF.modelsKP ZE) j.1 is.function
  refine ⟨H,h.1,fun x y xy => ?_⟩
  have hx := (image_member_l e ei ef).mp (h.1.bound_l xy).1
  obtain ⟨g,_,xg⟩ := kFn.2.2 x hx
  obtain ⟨r,rfl,rb,ir⟩ := rep x g xg
  have xgE := (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZE.1 x r.graph K).mp xg
  obtain ⟨b,_,gb⟩ := qu.function.2.1 (e r.graph) ((qu.representatives _).mpr ⟨r,rb,rfl⟩)
  exact ⟨_,⟨r,ir,rfl⟩,b,⟨r,rb,rfl,gb⟩,(h.value_l j.1 is.function ((j.value_l kA qu.function xgE).mpr gb)).mp xy⟩

end YesMetaZFC.SetTheory.Stationary
