import YesMetaZFC.SetTheory.Pmax.Closure.LimitRowTable

/-! # 原极限档案的严格前段在工作行内逐行可数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 从档案、根条件的行内计数和工作行的 Hartogs 高度同时构造实际计数图及原生断言。 -/
theorem cl_archive_early_count_l {ω Ω z δ a p d W S κ J Q : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) {v : Fin 19 → M.Domain}
    (cert : Cl_limit_record_d ω z δ a p v) (work : Co_row_d Z ω d W S κ J Q)
    (owned : ∀ l, M.mem (v l) W) (hc : Kh_counted_in_d W ω p)
    (δW : M.mem δ W) (ωW : M.mem ω W)
    (sep : Sep_schema_d (smdl_structure_l I (R := S) work.model.1.2.1))
    (nw : (smdl_structure_l I (R := S) work.model.1.2.1).IsOmega ⟨ω,ωW⟩)
    (height : (smdl_structure_l I (R := S) work.model.1.2.1).IsHartogsNumber
      (kp_pair_l work.kp) ⟨δ,δW⟩ ⟨ω,ωW⟩) :
    (∀ i c A R, M.mem i δ → Rd_entry_d i c (v 3) → Smdl_d I c A R →
      ∃ f, M.mem f W ∧ M.IsSetInjectionFromTo I f A ω) ∧
    Co_history_counted0_d (M := smdl_structure_l I (R := S) work.model.1.2.1)
      ⟨v 0,owned 0⟩ ⟨v 3,owned 3⟩ ⟨ω,ωW⟩ ⟨δ,δW⟩ := by
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨hist,ha,_,_,_,_,_,_,_,eval⟩ := cl_limit_record_read_l Z hw P root cert
  let D := smdl_structure_l I (R := S) work.model.1.2.1
  let e : D.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I work.model work.transitive
  have ord := cl_native_height_l Z work.model work.transitive work.kp height
  have small k (hk : M.mem k δ) : ∃ f, M.mem f W ∧ M.IsSetInjectionFromTo I f k ω := by
    obtain_dep ⟨f,fw,ff⟩ := (ord.2.2.2 k (work.transitive δ δW k hk) (ord.2.2.1.mem hk)).mp hk
    exact ⟨f,fw,(co_inj0_iff_l K).mp ff⟩
  obtain_dep ⟨A,C,square,packing⟩ := co_ad_nat_index_l Z work.kp sep e ei full nw hw
  have prod : M.IsCartesianProduct I A.val ω ω :=
    image_product_l e ei full ((oc_grid_read_l work.kp.1 (KP.exists_pair work.kp)).mp square)
  have num : M.IsSetInjectionFromTo I C.val A.val ω := image_injection_l e ei full packing
  obtain_dep ⟨g,gw,gf⟩ := co_hc_root_count_l Z P work.model work.transitive work.kp ωW hc
  have count := co_history_rows_counted_l Z wf hw zero work.model work.transitive work.kp
    (work.theory.algebra_l I K work.transitive work.model) ωW A.property C.property prod num
    (owned 1) (owned 3) (owned 4) (owned 0) hist.diagram eval hist.first P.src.1 gw gf ord.2.2.1 small
  have counts i c A R (hi : M.mem i δ) (ic : Rd_entry_d i c (v 3)) (sm : Smdl_d I c A R) :=
    count i c A R ((ha i).mpr (.inl hi)) hi ic sm
  refine ⟨counts,co_history_counted_native_l Z work.model work.transitive work.kp
    (owned 0) (owned 3) ωW δW (fun i hi => ?_)⟩
  have ia := (ha i).mpr (.inl hi)
  obtain_dep ⟨c,A,R,ic,sm⟩ := hist.diagram.model_l Z ia
  have cb := (eval.1.2.1.bound_l ic).2
  obtain_dep ⟨A',ab,R',rb,chart,_⟩ := eval.2.1 i ia c cb ic
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I sm ((co_member0_iff_l K).mp chart).2.1
  obtain_dep ⟨f,fw,inj⟩ := counts i c A R hi ic sm
  exact_pack ⟨f,c,A,R,fw,cb,ab,rb,ic,sm.1,inj⟩

end YesMetaZFC.SetTheory.Pmax
