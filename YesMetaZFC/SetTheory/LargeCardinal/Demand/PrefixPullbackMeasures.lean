import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedRepresentation

/-! # 拉回逐层保存原截面、原测度及原完备塔 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 拉回保持每个维数的整个截面集合，并保留原测度序列及其线程。 -/
theorem Tp_prefix_pull_d.measured_l {ω P Q F K g T R U x y : M.Domain}
    (pull : Tp_prefix_pull_d ω P Q F g T R) (r : Pf_map_d I ω K g) (hw : M.IsOmega ω)
    (real : Fseq_space_d I ω ω K) (space : Fseq_space_d I ω Q F)
    (pair : M.IsCartesianProduct I Q ω P) (fx : Fn0_d ω ω x) (fy : Fn0_d ω ω y)
    (ev : Pf_eval_d g x y) : Td_measured_projection_d ω P Q R U x ↔ Td_measured_projection_d ω P Q T U y := by
  let kp := ZF.modelsKP z
  have test {N n E : M.Domain} (nw : M.mem n ω) :
      Td_section_test_d ω P Q R x N n E ↔ Td_section_test_d ω P Q T y N n E := by
    obtain_dep ⟨s,t,fs,ft,sx,ty,st⟩ := r.cut_l z hw real fx ev nw
    have move {X : M.Domain} (dom : ∀ v, M.mem v X ↔ Fn0_d n P v) :
        Td_tag_section_d n Q X R s E ↔ Td_tag_section_d n Q X T t E :=
      forall_congr' fun v => iff_congr Iff.rfl (and_congr_right fun vX =>
        pull.fiber_l z r.function.1 space pair nw fs ft ((dom v).mp vX) st)
    have same {b b' w : M.Domain} (fb : Fn0_d n ω b) (fb' : Fn0_d n ω b')
        (fw : Fn0_d ω ω w) (bw : M.MemberSubset b w) (bw' : M.MemberSubset b' w) : b = b' :=
      ((ds_restrict_iff_l I (fn0_function_l kp fb) (fn0_function_l kp fw).1).mpr bw).eq z.1
        ((ds_restrict_iff_l I (fn0_function_l kp fb') (fn0_function_l kp fw).1).mpr bw')
    constructor
    · rintro ⟨V,X,b,nV,eV,dom,fb,bx,sec⟩
      exact_pack ⟨V,X,t,nV,eV,dom,ft,ty,(move dom).mp ((same fb fs fx bx sx) ▸ sec)⟩
    · rintro ⟨V,X,b,nV,eV,dom,fb,by₀,sec⟩
      exact_pack ⟨V,X,s,nV,eV,dom,fs,sx,(move dom).mpr ((same fb ft fy by₀ ty) ▸ sec)⟩
  constructor
  · rintro ⟨N,fn,sec,coh,thread⟩
    exact ⟨N,fn,fun n nw => (sec n nw).imp fun _ h => (test nw).mp h,coh,thread⟩
  · rintro ⟨N,fn,sec,coh,thread⟩
    exact ⟨N,fn,fun n nw => (sec n nw).imp fun _ h => (test nw).mpr h,coh,thread⟩

end YesMetaZFC.SetTheory.LargeCardinal
