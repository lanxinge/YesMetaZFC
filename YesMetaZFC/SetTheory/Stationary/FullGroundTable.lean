import YesMetaZFC.SetTheory.Stationary.FullPowerGeneric
import YesMetaZFC.SetTheory.Stationary.FullExtensionCorrespondence
import YesMetaZFC.SetTheory.FunctionSpaceAlgebra

/-! # 地面传递集合的真实常值代表表

固定完整幂集条件 P(T)，把每个 x∈T 映为以此条件为定义域的常值函数。
传递性保证 x∈P(T)，故全部常值图均落在原极限秩层。该表完全在地面构造，
随后在扩张中与实际商图合成，得到 check(T) 到常值塔像的真实集合图。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

noncomputable def Fg_code_d (A x f : M.Domain) : Prop := M.IsSetFunctionFromTo I f A A ∧
  ∀ z y, M.PairMember I z y f ↔ M.mem z A ∧ y = x

theorem fg_table_exists_l {m V T A : M.Domain} (limit : M.IsLimitOrdinal m)
    (rank : V_d I m V) (hT : M.mem T V) (trans : M.TransitiveSet T)
    (power : M.IsPowerSetOf A T) : ∃ K, M.IsSetFunctionFromTo I K T V ∧
      ∀ x f, M.PairMember I x f K ↔ M.mem x T ∧ Fg_code_d hZF A x f := by
  let ρ : Env M 2 := ⟨fun _ => A, fun _ => T⟩
  let φ := BinarySchema.constantFunctionValue kpair_convention_l
  have sat x f : φ.denote ρ x f ↔ Fg_code_d hZF A x f :=
    Formula.denote_constantFunctionValue_iff I hZF.1 ρ x f
  obtain_dep ⟨K,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := T) (target := V)
    (fun x hx => by
      obtain_dep ⟨f,fn,read⟩ := ZF.exists_constantFunction hZF I (source := A) ((power x).mpr (trans x hx))
      exact ⟨f,(sat x f).mpr ⟨fn,read⟩⟩)
    (fun x _ f g hf hg => by
      obtain_dep ⟨ff,ef⟩ := (sat x f).mp hf
      obtain_dep ⟨fg,eg⟩ := (sat x g).mp hg
      exact ff.1.1.eq_of_pairMember_iff hZF.1 fg.1.1 (fun z y => (ef z y).trans (eg z y).symm))
    (fun x f _ hf => v_relation_mem_l I rank limit (v_power_mem_l I rank limit hT power)
      (fn0_of_function_l (ZF.modelsKP hZF) ((sat x f).mp hf).1).1)
  exact ⟨K,fn,fun x f => (read x f).trans (and_congr_right fun _ => sat x f)⟩

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal m)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
include hω limit rank carrier order generic

theorem fg_code_bounded_l {T A x f : M.Domain} (hT : M.mem T V)
    (power : M.IsPowerSetOf A T) (code : Fg_code_d Z A x f) :
    ∃ r : Ft_rep_m I G, r.graph = f ∧ Fe_bounded_d Z V r ∧
      Ft_image_d Z order generic x (ft_class_l Z order generic r) := by
  have hA := ft_power_generic_l hZFC hω limit rank carrier order generic hT power
  let r : Ft_rep_m I G := ⟨A,T,ft_power_union_l power,f,code.1.1,code.1.2.1,hA⟩
  have hAV := v_power_mem_l I rank limit hT power
  have fn := fn0_of_function_l (ZF.modelsKP Z) code.1
  exact_pack ⟨r,rfl,⟨v_relation_mem_l I rank limit hAV fn.1,
    fn.mono_target_l (v_transitive_l I rank A hAV)⟩,r,
    (fun z hz => (code.2 z x).mpr ⟨hz,rfl⟩),rfl⟩

variable (hE : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
  (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  {A q C L : E.Domain} (quot : Fe_quotient_d (ZFC.models_zf_l hZFC) (G := G) e V A q C L)
include hE inj full quot

/-- 扩张中的常值像由两张实际函数图合成，不以外部类映射替代集合图。 -/
theorem fe_ground_image_map_l {T : M.Domain} (hT : M.mem T V) (trans : M.TransitiveSet T) :
    ∃ H, Fn0_d (e T) C H ∧ ∀ x, M.mem x T → ∀ B, Rd_entry_d (e x) B H →
      ∃ p, Ft_image_d Z order generic x p ∧ Fe_corresponds_d Z order generic e V q p B := by
  obtain_dep ⟨D,power⟩ := ZF.exists_powerSet Z T
  obtain_dep ⟨K,fn,read⟩ := fg_table_exists_l Z limit rank hT trans power
  have fnE := (fe_fn_image_l Z.1 hE.1 e inj full T V K).mp (fn0_of_function_l (ZF.modelsKP Z) fn)
  have fnA : Fn0_d (e T) A (e K) := fnE.retarget_l (fun {x} {y} xy => by
    obtain_dep ⟨z,f,zf,rfl,rfl⟩ := (image_entries_l e full fn.1.1 x y).mp xy
    obtain_dep ⟨r,eq,bounded,_⟩ := fg_code_bounded_l hZFC hω limit rank carrier order generic hT power ((read z f).mp zf).2
    exact (quot.representatives _).mpr ⟨r,bounded,congrArg e eq⟩)
  obtain_dep ⟨H,comp⟩ := cp0_exists_l (ZF.modelsKP hE) fnA quot.function
  refine ⟨H,comp.1,fun x hx B xB => ?_⟩
  obtain_dep ⟨f,_,xf⟩ := fn.2.2 x hx
  obtain_dep ⟨r,eq,bounded,image⟩ := fg_code_bounded_l hZFC hω limit rank carrier order generic hT power ((read x f).mp xf).2
  have xfE := (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1 x f K).mp xf
  exact_pack ⟨_,image,r,bounded,rfl,eq.symm ▸ (comp.value_l fnA quot.function xfE).mp xB⟩

end YesMetaZFC.SetTheory.Stationary
