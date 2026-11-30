import YesMetaZFC.SetTheory.Descriptive.Coding.RootedCollapse
import YesMetaZFC.SetTheory.Stationary.CountableRankTaskCodes
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsoluteness

/-! # 初始 sharp 树的实际实数查询 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)

set_predicate Cr_real_query_d / cr_real_query_m (ω α b) in M using Z, Z.1, (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ A x, baire_sat_l(ω,A) ∧ Rc_read_d(ω,b,x) ∧ Cr_sharp_d(ω,A,α,x)⟫

end

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 所有实参数任务均有实际二值码。任一可解码实数按该唯一任务读取地面集合，
    未解码实数由正判定的存在量词归入补集。 -/
theorem cr_real_sharp_exists_l {ω A α D : M.Domain} (ba : Baire_d I ω A)
    (reg : M.IsRegularCardinal I α) (sharp : Cr_sharp_club_d Z ω A α D) :
    ∃ J C, Cr_task_domain_d I ω A J ∧ M.MemberSubset C A ∧
      (∀ x, M.mem x J → ∃ b, M.mem b A ∧ Rc_read_d I ω b x) ∧
      ∀ b, M.mem b C ↔ Cr_real_query_d Z ω α b := by
  obtain ⟨H,g,S,X,c,R,J,hw,above,tc,_,_,lev,src,task,club,_,_,bp,ind⟩ := sharp
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => α),fun _ => ω⟩
  let φ : UnarySchema 2 := {code := closedₛ cr_real_query_m (.bound 1) (.bound 2) .newest}
  obtain ⟨C,sep⟩ := ZF.separation_exists_d Z φ ρ A
  have actual b : Cr_real_query_d Z ω α b ↔ ∃ x, Rc_read_d I ω b x ∧ M.mem x D := by
    have read := cr_sharp_read_l Z hw above reg tc lev src club ind task bp
    exact ⟨fun ⟨B,x,ba',code,h⟩ => by
      have eq := baire_unique_l I Z.1 ba' ba
      exact ⟨x,code,(read x).mp (eq ▸ h)⟩,
      fun ⟨x,code,h⟩ => ⟨A,x,ba,code,(read x).mpr h⟩⟩
  have bA b x (h : Rc_read_d I ω b x) : M.mem b A :=
    (ba.2 b).mpr (fn0_function_l (ZF.modelsKP Z) (rc_read_binary_l Z h))
  refine ⟨J,C,task,fun b hb => ((sep b).mp hb).1,?_,?_⟩
  · intro x hx
    obtain ⟨T,tc,small⟩ := cr_task_tc_countable_l CM hw ba task hx
    obtain ⟨b,read⟩ := rc_read_exists_l Z hw tc.1 tc.2.1 small
    exact ⟨b,bA b x read,read⟩
  · intro b
    have read : φ.denote ρ b ↔ Cr_real_query_d Z ω α b := readₛ cr_real_query_sat_l Z (ρ.push b) ..
    exact (sep b).trans ((and_congr_right fun _ => read).trans
      ⟨And.right,fun h => ⟨((actual b).mp h).elim (fun x hx => bA b x hx.1),h⟩⟩)

end YesMetaZFC.SetTheory.Stationary
