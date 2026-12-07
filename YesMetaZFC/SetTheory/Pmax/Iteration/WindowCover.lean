import YesMetaZFC.SetTheory.Pmax.Hull.RegularCover
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorBudget
import YesMetaZFC.SetTheory.HereditaryFunction

/-! # 坏窗口所需的遗传片段与共同后继预算 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel FilterZF
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Il_window_cover_d / il_window_cover_m (ω κ η J χ D P) in M using (kp_pair_l k), k.1 :=
  ⟪Formula.satisfies_isRegularCardinal_iff(χ) ∧ ω ∈ χ ∧ κ ∈ χ ∧ η ∈ χ ∧
    H_d(χ,D) ∧ J ∈ D ∧ η ∈ D ∧ Il_budget_d(κ,D,P)⟫

variable (k : M.Models KP) in
/-- 对任意临界点、坏窗口序数及理想存在同一个带实际提升预算的遗传根。 -/
set_predicate Il_window_covers_d / il_window_covers_m () in M using k, k.1 :=
  ⟪∀ w κ η J, Formula.satisfies_isOmega_iff(w) → KP.ord0_sat_l(κ) → KP.ord0_sat_l(η) →
    ∃ χ D P, il_window_cover_sat_l(w,κ,η,J,χ,D,P)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 在整个实际大壳中构造一个遗传根，同时为其与大壳的共同后继准备幂集和函数封闭。 -/
theorem il_window_cover_large_l {ω θ K c R κ η J : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (wθ : M.mem ω θ) (strong : M.IsStrongLimitCardinal I θ) (hK : H_d I θ K) (src : Smem_d I c K R)
    (κK : M.mem κ K) (ηK : M.mem η K) (JK : M.mem J K) (oκ : M.IsOrdinal κ) (oη : M.IsOrdinal η)
    (kL : (smdl_structure_l I (R := R) src.1.2.1).Models KP) :
    let L := smdl_structure_l I (R := R) src.1.2.1
    ∃ χ D P : L.Domain, Il_window_cover_d kL ⟨ω,ZF.h_ordinal_l I Z lim hK wθ⟩ ⟨κ,κK⟩ ⟨η,ηK⟩ ⟨J,JK⟩ χ D P := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  have tr := ZF.h_transitive_l I Z hK
  have wK := ZF.h_ordinal_l I Z lim hK wθ
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet Z κ
  have pK := mh_power_hmem_l Z lim strong hK κK pow
  let a : Fin 4 → M.Domain := Fin.cases κ (Fin.cases η (Fin.cases J (fun _ => P)))
  have aK : ∀ i, M.mem (a i) K := Fin.cases κK (Fin.cases ηK (Fin.cases JK (fun _ => pK)))
  obtain_dep ⟨χ,D,χθ,reg,wχ,dK,hD,memD,below⟩ := mh_regular_cover_l CM hw lim wθ strong hK src a aK
  have kχ := below 0 oκ
  have ηχ := below 1 oη
  have χK := ZF.h_ordinal_l I Z lim hK χθ
  have trD := ZF.h_transitive_l I Z hD
  have pD : M.mem P D := memD 3
  have kD : M.mem κ D := memD 0
  have carrier : FilterZF.Source_d K κ P := fun A => (pow A).trans
    ⟨fun h => ⟨tr P pK A ((pow A).mpr h),h⟩,And.right⟩
  have budget := il_budget_source_l Z src tr trD dK kD pD carrier
    (fun _ bD A _ sub => ZF.h_subsets_l I Z reg.isLimitOrdinal hD bD A sub)
    (fun _ _ fn => ZFC.h_function_l CM hw reg wχ hD kD fn)
  let w : L.Domain := ⟨ω,wK⟩
  let x : L.Domain := ⟨χ,χK⟩
  let d : L.Domain := ⟨D,dK⟩
  let nK : Nonempty {x // M.mem x K} := ⟨w⟩
  let ρ : Env (rt_model_l K nK) 1 := ⟨fun _ => x,fun _ => x⟩
  let ζ : Env (rt_model_l K nK) 2 := ⟨Fin.cases x (fun _ => d),fun _ => x⟩
  have nativeReg := (Formula.satisfies_isRegularCardinal_iff (kp_pair_l kL) kL.1 ⟨ρ.bound,ρ.free⟩ .newest).mp
    ((smem_formula_l I src nK _ ρ).mp ((mh_h_regular_absolute_l Z hw lim wθ hK nK x).mpr reg))
  have nativeH := (h_sat_l (kp_pair_l kL) kL.1 ⟨ζ.bound,ζ.free⟩ (.bound 0) (.bound 1)).mp
    ((smem_formula_l I src nK _ ζ).mp ((mh_h_absolute_l Z hw lim wθ hK nK ζ (.bound 0) (.bound 1) χθ).mpr hD))
  have mem (x y : L.Domain) := smem_member_l I src.1 src.2 x y
  exact_pack ⟨x,d,⟨P,pK⟩,nativeReg,(mem w x).mpr wχ,(mem ⟨κ,κK⟩ x).mpr kχ,(mem ⟨η,ηK⟩ x).mpr ηχ,
    nativeH,(mem ⟨J,JK⟩ d).mpr (memD 2),(mem ⟨η,ηK⟩ d).mpr (memD 1),budget⟩

end YesMetaZFC.SetTheory.Pmax
