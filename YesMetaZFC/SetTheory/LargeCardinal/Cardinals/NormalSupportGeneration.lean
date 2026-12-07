import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportComponent
import YesMetaZFC.SetTheory.CumulativeFunction

/-! # 后继项在真目标模型中的前缀代表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任意后继支撑项的单坐标截面都是原真目标拥有的函数。
因此把截面作为取值，可在同一个实际旧支撑上构造前驱项。 -/
theorem nm_support_sections_l {ω κ θ X S G α β t : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (regular : M.IsRegularCardinal I θ) (rank : V_d I θ X) (κX : M.mem κ X)
    (oa : M.IsOrdinal α) (succ : M.SuccessorOf β α)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X) (term : Nm_term_d Z ω β G t) :
    ∃ A B n m e v D E f g u,
      M.MemberSubset A α ∧ M.mem n ω ∧ M.SuccessorOf m n ∧
      (∀ a, M.mem a B ↔ M.mem a A ∨ a = α) ∧
      M.IsSetBijectionFromTo I e n A ∧ Nm_append_d Z n e α v ∧ M.IsSetBijectionFromTo I v m B ∧
      M.IsIncreasingOrdinalSequence I e n ∧ M.IsIncreasingOrdinalSequence I v m ∧
      (∀ s, M.mem s D ↔ Fn0_d n κ s) ∧ (∀ z, M.mem z E ↔ Fn0_d m κ z) ∧
      M.IsSetFunctionFromTo I f E X ∧ M.IsSetFunctionFromTo I g D X ∧ Nm_term_d Z ω α G u ∧
      Nm_supported_d B t ∧ Nm_supported_d A u ∧
      (∀ z x, Rd_entry_d z x f ↔ M.mem z E ∧ Nm_component_d κ B v t z x) ∧
      (∀ s h, Rd_entry_d s h g ↔ M.mem s D ∧ Nm_component_d κ A e u s h) ∧
      ∀ s h, Rd_entry_d s h g ↔ M.mem s D ∧ Nm_curry_value_d Z n κ X f s h := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨A,B,n,m,e,v,aα,hn,hm,bs,ae,app,bv,ei,vi,cover⟩ :=
    nm_support_successor_chart_l Z hw oa succ (fun _ : Fin 1 => t) (fun _ => term)
  obtain_dep ⟨D,hd⟩ := ZF.exists_functionSpace Z I n κ
  obtain_dep ⟨E,he⟩ := ZF.exists_functionSpace Z I m κ
  have fd s := (hd s).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  have fe z := (he z).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  obtain_dep ⟨f,ff,tf⟩ := nm_component_rep_l Z space funs term bv fe (cover 0)
  obtain_dep ⟨H,hh⟩ := ZF.exists_functionSpace Z I κ X
  obtain_dep ⟨g,fg,split⟩ := nm_curry_l Z (hw.members_areOrdinals kp n hn) hm fd fe (fn0_of_function_l kp ff) hh
  have κθ := ZF.v_ordinal_height_l Z rank hκ κX
  obtain_dep ⟨_,id⟩ := ZF.exists_identityBijection Z I κ
  have owned h (hm : M.mem h H) : M.mem h X :=
    (ZF.v_small_function_l Z regular κθ ⟨_,id.1⟩ κX rank ((hh h).mp hm)).choose_spec.2.2
  have gx := fg.mono_target_l I owned
  obtain_dep ⟨u,h,ht,ue,read⟩ := nm_component_term_l Z space funs κX hn ae ei aα fd gx
  obtain_dep ⟨k,s,_,ts,_,_⟩ := term
  exact_pack ⟨A,B,n,m,e,v,D,E,f,g,u,aα,hn,hm,bs,ae,app,bv,ei,vi,fd,fe,ff,gx,ht,
    ⟨k,s,ts,cover 0 k s ts⟩,⟨h,e,ue,fun _ _ ia => ae.1.1.output_mem_of_pairMember ia⟩,tf,read,split⟩

end YesMetaZFC.SetTheory.LargeCardinal
