import YesMetaZFC.SetTheory.Stationary.CountableSharpTargetPredicate
import YesMetaZFC.Model.Forcing.Truth.PredicateCode
import YesMetaZFC.Model.Forcing.Ground.Inaccessible
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 实际小泛型扩张保持 Woodin 高度 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 任意扩张谓词由实际地面名字编码。对同一个临界点和任意窗口，
    原滤子给出的提升图见证扩张内部的完整带谓词强性。 -/
theorem cr_small_woodin_l {ω δ X Q T z b : M.Domain}
    (hw : M.IsOmega ω) (wd : Woodin_d I δ) (rank : V_d I δ X) (ad : Acc M.mem δ)
    (qX : M.mem Q X) (tX : M.mem T X) (zX : M.mem z X) (O : Cond_order_d M Q T z)
    {G : M.Domain → Prop} (g : Generic_d M Q T z G) (gb : G b)
    (e : M.Domain → (extension_l M Z Q T z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z Q T z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M Q T z G t (e a)) :
    Woodin_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (e δ) := by
  classical
  let E := extension_l M Z Q T z G
  let ZE := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  have ⟨w,_,hw',wδ,reg,strong,_,_⟩ := wd
  have eq : w = ω := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  obtain_dep ⟨θ,V₀,θδ,r₀,h₀⟩ := ZF.v_list_bound_l I Z rank reg.isLimitOrdinal [Q,T,z]
    (fun x hx => by
      rcases (by simpa using hx : x = Q ∨ x = T ∨ x = z) with rfl | rfl | rfl
      · exact qX
      · exact tX
      · exact zX)
  obtain_dep ⟨μ,μδ,size⟩ := ZFC.inaccessible_member_small_l CM hw wδ reg strong rank qX
  obtain_dep ⟨regE,strongE⟩ := small_inaccessible_l CM hw wδ size μδ reg strong O g gb e ei ef ec
  have ωE := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z g) hw
    (fun x => KP.difference_exists_d (ZF.modelsKP ZE) x (e ω))
  have em {a b : M.Domain} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have std : Omega_std_d (e ω) := by
    intro y hy
    obtain ⟨x,xω,rfl⟩ := (ef ω y).mp hy
    obtain_dep ⟨n,hn⟩ := std_of_acc_l (ZF.modelsKP Z) hw ((ad.inv wδ).inv xω) xω
    exact ⟨n,image_num_l e ei ef Z.1 ZE.1 hn⟩
  obtain_dep ⟨X',rX⟩ := ZF.v_exists_l J ZE regE.isCardinal.1
  refine_pack ⟨e ω,X',ωE,em.mpr wδ,regE,strongE,rX,fun A sa => ?_⟩
  obtain_dep ⟨D,κ,_,_,κδ,windows⟩ :=
    cr_woodin_target_l CM hw wd rank θδ r₀ (h₀ Q (by simp)) (h₀ T (by simp))
      (h₀ z (by simp)) O g gb e ei ef ec (A := A)
  refine ⟨e κ,em.mpr κδ,fun ν hν => ?_⟩
  obtain ⟨ν,νδ,rfl⟩ := (ef δ ν).mp hν
  obtain_dep ⟨L,V,R,N,S,B,i,k,_,_,νL,_,_,_,strong,W,Y,U,F,rW,tr,win,high,ord,pred,agree,_,X'',j,rX',hj,crit,_,lift⟩ :=
    windows ν νδ
  cases ZF.v_unique_l J ZE rX' rX
  obtain_dep ⟨H,rH⟩ := ZF.v_exists_l J ZE (regE.isCardinal.1.mem hν)
  have hwY : Nonempty {y // E.mem y Y} := ⟨e ω,ord _ (em.mpr wδ)⟩
  have hwX : Nonempty {x // E.mem x X'} := ⟨e ω,ZF.v_ordinal_mem_l J ZE rX (em.mpr wδ)⟩
  obtain_dep ⟨f,_,graph,el⟩ := lift hwX hwY
  have sp := pf_spred_l J ZE ωE std sa (fun y hy => ((pred y).mp hy).1) hwX hwY hj f graph el
  have hHW := ZF.v_mono_l J ZE rH rW ((v_ordinal_l J rW).transitive.memberSubset (em.mpr νL))
  exact_pack ⟨Y,U,j,H,e k,tr,high X' rX,ord,rH,fun x hx => win x (hHW x hx),sp,crit,
    em.mpr (strong.above ν νL),fun x hx => agree x (hHW x hx)⟩

end YesMetaZFC.SetTheory.Stationary
