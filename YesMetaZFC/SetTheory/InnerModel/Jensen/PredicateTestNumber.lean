import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestGraphs
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Evaluation

/-! # 在同一个宏后继内给测试生成的层编号

把谓词与测试参数打包为一个常量。项语言对测试操作图封闭，
每条成功的求值记录都在旧层中。宏后继只需取编号的最小值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r s j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}
variable {O d n m : M.Domain}

theoremₛ Ra_thull_d.number_l (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (ob : M.IsOrdinal b) (ly : Ja_value_d A b Y) (xy : M.mem X Y)
    (ky : M.mem κ Y) (low : M.MemberSubset κ X)
    (gy : M.mem G Y) (fn : M.IsSetFunctionFromTo I G X X)
    (bound : ∀ i, M.mem i s → M.mem i κ ∨ i = κ)
    (hull : Ra_thull_d X G s A p X) : ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f X κ := by
  have cl := (ja_value_closed_l K oa lx).1
  have tr := ja_value_trans_l K lx
  obtain_dep ⟨d,dx,pack⟩ := cl.pair_l k hull.2.1 hull.2.2.1
  obtain_dep ⟨Q,h,qy,hy,sq,inj⟩ := ja_square_into_l Z hw ob ly lk ky
  have pair : Ra_pairing_d k κ Q h := ⟨sq,inj⟩
  have wk := hw.subset_limitOrdinal k lk
  obtain_dep ⟨S,read,rud,op,start⟩ := ra_term_set_l Z hw wk low cl pair tr G d
  obtain ⟨as',ps⟩ := rud.unpair_l k (start dx (.inr (.inr rfl))) pack
  have closed : Ra_tclosed_d X G S := ⟨fun _ h => ((read _).mp h).1,rud,
    fun x xs y xy => op x xs y (fn.output_mem_of_pairMember xy) xy⟩
  have all := hull.2.2.2.2 S (fun i ih => start (hull.1 i ih)
    ((bound i ih).imp_right Or.inl)) as' ps closed
  exact ja_term_number_l Z ob ly xy ky gy (ja_value_trans_l K ly X xy d dx)
    qy hy pair fn.1 (fun x xx => ((read x).mp (all x xx)).2)

/-- 新的 κ 子集使旧层在紧接着的宏后继中可编号。只要求谓词是 κ 上的关系。 -/
theoremₛ ja_new_subset_number_l (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (step : Ja_step_d A X Y)
    (rel : M.IsSetRelationOn I A κ) (kx : M.mem κ X)
    (wy : M.mem W Y) (wk : M.MemberSubset W κ) (out : ¬ M.mem W X) :
    ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f X κ := by
  have tr := ja_value_trans_l K lx
  have ax := (ja_value_closed_l K oa lx).relation_l k kx rel
  obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨U,lu⟩ := ja_value_exists_l K A b
  obtain rfl := ja_step_unique_l K step (ja_successor_l K oa ab lx lu)
  have xy := (ja_step_spec_l K step).2.2
  have ky := (ja_step_spec_l K step).2.1 κ kx
  have sub := tr κ kx
  obtain_dep ⟨d,R,model⟩ := spred_exists_l I Z ⟨κ,kx⟩ (tr A ax)
  have cut := ra_cut_iff_l.mpr fun z => (and_iff_right_of_imp (tr A ax z)).symm
  have def' := (ja_step_def_iff_l Z hw oa lx step model ky sub wk).mp wy
  obtain_dep ⟨γ,L,og,ord⟩ := ja_order_rep_l Z oa lx
  obtain_dep ⟨n,G,H,grade,test⟩ := def'.test_l Z hw oa lx
      (ja_value_closed_l K oa lx) (ra_order_coherence_l K og ord).2.1 model sub
  obtain_dep ⟨s,os,ks⟩ := KP.ordinal_successor_l k lk.1
  have ks' := os.transitive κ ks.predecessor_mem
  have bound i (hi : M.mem i s) := ((ks i).mp hi).imp_right (Z.1.eq_of_same_members i κ)
  have sx : M.MemberSubset s X := fun i hi =>
    (bound i hi).elim (sub i) (fun e => e.symm ▸ kx)
  obtain_dep ⟨p,hull⟩ := test.generated_l Z hw oa lx og ord model grade os
    (fun i iw => ks' i (hw.subset_limitOrdinal k lk i iw)) sx ks' rel ax ks.predecessor_mem out
  have gy := (grade.mem_l Z hw oa lx model step cut og ord).1
  exact hull.number_l Z hw lk oa lx ob lu xy ky sub gy grade.functions_l.1 bound

end YesMetaZFC.SetTheory.InnerModel
